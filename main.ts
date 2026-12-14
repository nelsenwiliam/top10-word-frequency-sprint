// Fastest Top-10 Word Frequency Sprint in Node
//
// Reads the single /input/<id>.in file (ASCII, lowercase a-z words separated
// by whitespace) and writes the ten most frequent words to
// /output/<id>.out, one "word count" line each, highest count first and
// ties in ascending lexicographic (byte) order.
//
// Strategy, tuned for the 0.8-4 MB inputs of this bounty:
//  - One pass over the raw bytes. No string is allocated per word.
//  - Words of up to 4 letters are packed base-26 into an index into a
//    flat Int32Array of counters (26 + 26^2 + 26^3 + 26^4 slots), so the
//    short-word-heavy texts never touch a hash table.
//  - Longer words go into a custom open-addressing hash table keyed by
//    their position in the buffer: parallel Int32Arrays hold each distinct
//    word's start offset, length, count and full 32-bit hash. The hash is
//    seeded with the packed first four letters and rolled over the rest
//    while scanning. A probe only compares bytes when the stored hash and
//    length both match, and then compares the whole word, so hash
//    collisions (including the crafted ones) can never merge two words.
//  - The table is pre-sized from the file size and doubles if the load
//    factor passes 0.7. Distinct slot indices are remembered so the final
//    selection scans distinct words only, not the whole table.
//  - Selection keeps the best ten in a tiny sorted array. A candidate is
//    rejected by count alone when possible; on a count tie with the 10th
//    place it is compared byte-by-byte against the 10th word without
//    materialising a string. Strings are built only for words that
//    actually enter the top ten (and for short words that pass the count
//    filter).

// CommonJS require on purpose: an import line makes Node reparse this .ts
// file as an ES module, which measurably slows startup.
const fs = require('node:fs');

const inputDir = process.env.MAKEFUN_INPUT_DIR || '/input';
const outputDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';

let inputName = '';
for (const name of fs.readdirSync(inputDir)) {
  if (name.endsWith('.in')) { inputName = name; break; }
}
const buf = fs.readFileSync(inputDir + '/' + inputName);
const n = buf.length;

// Short-word counters: offsets of the length-1..4 blocks.
const OFF1 = 0;
const OFF2 = 26;
const OFF3 = 26 + 676;
const OFF4 = 26 + 676 + 17576;
const shortCounts = new Int32Array(OFF4 + 456976);
const distinctShort = [];

// Hash table for words of 5+ letters.
let cap = 1024;
while (cap < n / 6) cap *= 2;
let mask = cap - 1;
let starts = new Int32Array(cap).fill(-1);
let lens = new Int32Array(cap);
let cnts = new Int32Array(cap);
let hashes = new Int32Array(cap);
let size = 0;
const slots = [];

function grow() {
  const oldStarts = starts, oldLens = lens, oldCnts = cnts, oldHashes = hashes;
  cap *= 2;
  mask = cap - 1;
  starts = new Int32Array(cap).fill(-1);
  lens = new Int32Array(cap);
  cnts = new Int32Array(cap);
  hashes = new Int32Array(cap);
  slots.length = 0;
  for (let k = 0; k < oldStarts.length; k++) {
    const s = oldStarts[k];
    if (s < 0) continue;
    let idx = oldHashes[k] & mask;
    while (starts[idx] >= 0) idx = (idx + 1) & mask;
    starts[idx] = s;
    lens[idx] = oldLens[k];
    cnts[idx] = oldCnts[k];
    hashes[idx] = oldHashes[k];
    slots.push(idx);
  }
}

let i = 0;
while (i < n) {
  // Skip whitespace (anything that is not a-z).
  while (i < n && ((buf[i] - 97) >>> 0) >= 26) i++;
  if (i >= n) break;
  const start = i;
  // Pack up to the first four letters base-26.
  let v = buf[i] - 97;
  i++;
  let len = 1;
  while (len < 4 && i < n && ((buf[i] - 97) >>> 0) < 26) {
    v = v * 26 + buf[i] - 97;
    i++;
    len++;
  }
  if (i >= n || ((buf[i] - 97) >>> 0) >= 26) {
    // Short word: count it in the flat array.
    const key = (len === 1 ? OFF1 : len === 2 ? OFF2 : len === 3 ? OFF3 : OFF4) + v;
    if (shortCounts[key] === 0) distinctShort.push(key);
    shortCounts[key]++;
    continue;
  }
  // Long word: roll the hash over the remaining letters.
  let h = v;
  while (i < n && ((buf[i] - 97) >>> 0) < 26) {
    h = (Math.imul(h, 31) + buf[i]) | 0;
    i++;
  }
  const wlen = i - start;
  if (size > cap * 0.7) grow();
  let idx = h & mask;
  for (;;) {
    const s = starts[idx];
    if (s < 0) {
      starts[idx] = start;
      lens[idx] = wlen;
      cnts[idx] = 1;
      hashes[idx] = h;
      size++;
      slots.push(idx);
      break;
    }
    if (hashes[idx] === h && lens[idx] === wlen) {
      let eq = true;
      for (let j = 0; j < wlen; j++) {
        if (buf[s + j] !== buf[start + j]) { eq = false; break; }
      }
      if (eq) { cnts[idx]++; break; }
    }
    idx = (idx + 1) & mask;
  }
}

// Keep the best ten, sorted by count descending then word ascending.
const bestWords = [];
const bestCounts = [];

function offer(word, count) {
  const m = bestWords.length;
  if (m === 10) {
    const worstCount = bestCounts[9];
    if (count < worstCount || (count === worstCount && word >= bestWords[9])) return;
  }
  let k = m < 10 ? m : 9;
  while (k > 0 && (bestCounts[k - 1] < count ||
         (bestCounts[k - 1] === count && bestWords[k - 1] > word))) k--;
  bestWords.splice(k, 0, word);
  bestCounts.splice(k, 0, count);
  if (bestWords.length > 10) {
    bestWords.length = 10;
    bestCounts.length = 10;
  }
}

function decodeShort(key) {
  let len;
  if (key >= OFF4) { len = 4; key -= OFF4; }
  else if (key >= OFF3) { len = 3; key -= OFF3; }
  else if (key >= OFF2) { len = 2; key -= OFF2; }
  else len = 1;
  const chars = new Array(len);
  for (let k = len - 1; k >= 0; k--) {
    chars[k] = String.fromCharCode(97 + (key % 26));
    key = (key / 26) | 0;
  }
  return chars.join('');
}

// Long words first, so a high threshold filters most short words by count.
for (let t = 0; t < slots.length; t++) {
  const k = slots[t];
  const count = cnts[k];
  if (bestWords.length === 10) {
    if (count < bestCounts[9]) continue;
    if (count === bestCounts[9]) {
      // Tie with 10th place: compare bytes against the 10th word and
      // keep the candidate only if it sorts strictly before it.
      const s = starts[k];
      const l = lens[k];
      const worst = bestWords[9];
      const m = l < worst.length ? l : worst.length;
      let cmp = 0;
      for (let j = 0; j < m; j++) {
        const d = buf[s + j] - worst.charCodeAt(j);
        if (d !== 0) { cmp = d; break; }
      }
      if (cmp === 0) cmp = l - worst.length;
      if (cmp >= 0) continue;
    }
  }
  offer(buf.toString('latin1', starts[k], starts[k] + lens[k]), count);
}
for (let t = 0; t < distinctShort.length; t++) {
  const key = distinctShort[t];
  const count = shortCounts[key];
  if (bestWords.length === 10 && count < bestCounts[9]) continue;
  offer(decodeShort(key), count);
}

let out = '';
for (let k = 0; k < bestWords.length; k++) {
  out += bestWords[k] + ' ' + bestCounts[k] + '\n';
}
fs.writeFileSync(outputDir + '/' + inputName.slice(0, -3) + '.out', out);
