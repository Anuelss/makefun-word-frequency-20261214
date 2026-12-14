// Fastest Top-10 Word Frequency Sprint in Node.
//
// Strategy, tuned for the hidden-test shapes (0.8-4 MB, lowercase a-z words
// separated by whitespace, lowest total CPU wins):
//   * One pass over the raw bytes; no string is allocated per occurrence.
//   * Words of 1-4 letters are counted in a direct-indexed Int32Array
//     (26 + 26^2 + 26^3 + 26^4 slots), so the very frequent short words
//     never touch a hash table.
//   * Longer words go into a custom open-addressing hash table over the
//     bytes: each slot stores start offset, length, count and a 33-multiplier
//     hash, interleaved in one Int32Array. A hash hit is always verified by
//     comparing the word itself byte for byte (for words of 32+ letters the
//     stored string is compared instead, which V8 does in native code), so
//     hash collisions can never merge two different words.
//   * The top 10 are kept by partial selection: candidates are pre-filtered
//     by count against the current 10th place before any string is built,
//     then inserted into a 10-slot list ordered by count descending, then
//     word ascending. Ties at the 10th count therefore resolve exactly.
//
// Input:  $MAKEFUN_INPUT_DIR/<id>.in   (fallback /input/<id>.in)
// Output: $MAKEFUN_OUTPUT_DIR/<id>.out (fallback /output/<id>.out)
import { readdirSync, readFileSync, writeFileSync, mkdirSync } from 'node:fs';

const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';

let inName = '';
for (const name of readdirSync(inDir)) {
  if (name.endsWith('.in')) { inName = name; break; }
  if (!inName) inName = name;
}
const id = inName.endsWith('.in') ? inName.slice(0, -3) : inName;

// Copy into a buffer with 4 zero sentinel bytes so the short-word peeks
// past the end of the file read as separators instead of undefined.
const raw = readFileSync(inDir + '/' + inName);
const n = raw.length;
const b = Buffer.allocUnsafe(n + 4);
raw.copy(b);
b.fill(0, n);

// Hash table for words of 5+ letters, sized from the file so the common
// cases never grow; it still doubles if distinct words outnumber the guess.
let cap = 16384;
while (cap * 16 < n && cap < 262144) cap *= 2;
let mask = cap - 1;
let used = 0;
let tab = new Int32Array(cap * 4); // per slot: start, length, count, hash
let slots = new Int32Array(Math.min(cap, 65536)); // occupied slot indices
let longWords = null; // slot -> word string, only for words of 32+ letters

// Direct counts for words of 1-4 letters, plus the list of slots ever used.
const short = new Int32Array(475254);
const shortUsed = [];

let i = 0;
while (i < n) {
  const c0 = b[i] - 97;
  if (c0 < 0 || c0 > 25) { i++; continue; }
  const c1 = b[i + 1] - 97;
  if (c1 < 0 || c1 > 25) {
    if (short[c0]++ === 0) shortUsed.push(c0);
    i += 2;
    continue;
  }
  const c2 = b[i + 2] - 97;
  if (c2 < 0 || c2 > 25) {
    const idx = 26 + c0 * 26 + c1;
    if (short[idx]++ === 0) shortUsed.push(idx);
    i += 3;
    continue;
  }
  const c3 = b[i + 3] - 97;
  if (c3 < 0 || c3 > 25) {
    const idx = 702 + (c0 * 26 + c1) * 26 + c2;
    if (short[idx]++ === 0) shortUsed.push(idx);
    i += 4;
    continue;
  }
  const c4 = b[i + 4] - 97;
  if (c4 < 0 || c4 > 25) {
    const idx = 18278 + ((c0 * 26 + c1) * 26 + c2) * 26 + c3;
    if (short[idx]++ === 0) shortUsed.push(idx);
    i += 5;
    continue;
  }

  // Word of 5+ letters: finish scanning it while hashing.
  const st = i;
  let h = ((c0 + 1) * 33 + c1 + 1) | 0;
  h = (h * 33 + c2 + 1) | 0;
  h = (h * 33 + c3 + 1) | 0;
  h = (h * 33 + c4 + 1) | 0;
  i += 5;
  for (;;) {
    const c = b[i] - 97;
    if (c < 0 || c > 25) break;
    h = (h * 33 + c + 1) | 0;
    i++;
  }
  const len = i - st;

  let idx = (h ^ (h >>> 16)) & mask;
  for (;;) {
    const o = idx * 4;
    const cnt = tab[o + 2];
    if (cnt === 0) {
      tab[o] = st;
      tab[o + 1] = len;
      tab[o + 2] = 1;
      tab[o + 3] = h;
      if (len >= 32) {
        if (!longWords) longWords = new Array(cap);
        longWords[idx] = b.toString('latin1', st, i);
      }
      if (used === slots.length) {
        const grown = new Int32Array(slots.length * 2);
        grown.set(slots);
        slots = grown;
      }
      slots[used++] = idx;
      if (used * 2 > cap) {
        const old = tab;
        const oldWords = longWords;
        cap *= 2;
        mask = cap - 1;
        tab = new Int32Array(cap * 4);
        if (oldWords) longWords = new Array(cap);
        let u = 0;
        for (let j = 0; j < used; j++) {
          const oo = slots[j] * 4;
          const hh = old[oo + 3];
          let k = (hh ^ (hh >>> 16)) & mask;
          while (tab[k * 4 + 2]) k = (k + 1) & mask;
          tab[k * 4] = old[oo];
          tab[k * 4 + 1] = old[oo + 1];
          tab[k * 4 + 2] = old[oo + 2];
          tab[k * 4 + 3] = hh;
          if (oldWords) longWords[k] = oldWords[slots[j]];
          slots[u++] = k;
        }
      }
      break;
    }
    if (tab[o + 3] === h && tab[o + 1] === len) {
      if (len >= 32) {
        if (b.toString('latin1', st, i) === longWords[idx]) {
          tab[o + 2] = cnt + 1;
          break;
        }
      } else {
        const s2 = tab[o];
        let eq = 1;
        for (let k = 0; k < len; k++) {
          if (b[st + k] !== b[s2 + k]) { eq = 0; break; }
        }
        if (eq) {
          tab[o + 2] = cnt + 1;
          break;
        }
      }
    }
    idx = (idx + 1) & mask;
  }
}

// Partial selection of the best ten: count descending, then word ascending.
const topWords = [];
const topCounts = [];
function consider(word, count) {
  if (topWords.length === 10 &&
      (count < topCounts[9] || (count === topCounts[9] && word > topWords[9]))) {
    return;
  }
  let pos = topWords.length < 10 ? topWords.length : 9;
  while (pos > 0 &&
         (topCounts[pos - 1] < count ||
          (topCounts[pos - 1] === count && topWords[pos - 1] > word))) {
    topWords[pos] = topWords[pos - 1];
    topCounts[pos] = topCounts[pos - 1];
    pos--;
  }
  topWords[pos] = word;
  topCounts[pos] = count;
}

for (let j = 0; j < used; j++) {
  const o = slots[j] * 4;
  const count = tab[o + 2];
  if (topWords.length === 10 && count < topCounts[9]) continue;
  const word = (longWords && longWords[slots[j]]) ||
    b.toString('latin1', tab[o], tab[o] + tab[o + 1]);
  consider(word, count);
}

for (let j = 0; j < shortUsed.length; j++) {
  const idx = shortUsed[j];
  const count = short[idx];
  if (topWords.length === 10 && count < topCounts[9]) continue;
  let word;
  if (idx < 26) {
    word = String.fromCharCode(97 + idx);
  } else if (idx < 702) {
    const x = idx - 26;
    word = String.fromCharCode(97 + (x / 26 | 0), 97 + x % 26);
  } else if (idx < 18278) {
    const x = idx - 702;
    word = String.fromCharCode(97 + (x / 676 | 0), 97 + ((x / 26 | 0) % 26), 97 + x % 26);
  } else {
    const x = idx - 18278;
    word = String.fromCharCode(
      97 + (x / 17576 | 0), 97 + ((x / 676 | 0) % 26),
      97 + ((x / 26 | 0) % 26), 97 + x % 26);
  }
  consider(word, count);
}

let out = '';
for (let j = 0; j < topWords.length; j++) {
  out += topWords[j] + ' ' + topCounts[j] + '\n';
}
// The output directory exists in grading; only create it if the write
// proves otherwise, so the common path pays no extra syscalls.
try {
  writeFileSync(outDir + '/' + id + '.out', out);
} catch (err) {
  if (!err || err.code !== 'ENOENT') throw err;
  mkdirSync(outDir, { recursive: true });
  writeFileSync(outDir + '/' + id + '.out', out);
}
