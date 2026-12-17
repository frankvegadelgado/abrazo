import assert from "node:assert/strict";

// Types are the truth tables of variables on witnesses for 100, 010, 001,
// and 111, in that bit order. The three original variables come first.
const types = [9, 10, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15];
const inputPatterns = [1, 2, 4, 7];
const witnessWeights = [105, 105, 105, 60];
const witnesses = inputPatterns.map((input, index) => {
  const mask = types.reduce((bits, type, j) => bits | (((type >> index) & 1) << j), 0);
  assert.equal(mask & 7, input);
  return [mask, witnessWeights[index]];
});

// Each mask represents an assignment to the 16 types, in the ordering above.
// Its weight is an integer multiplier of the corresponding score upper bound.
const upperBounds = [
  [13648, 6], [13653, 3], [54822, 20], [36963, 14], [58245, 10],
  [63296, 33], [46419, 17], [46357, 25], [62982, 11], [44437, 2],
  [61062, 10], [62531, 24], [58757, 18], [50758, 10], [42960, 18],
  [54883, 10], [59141, 10], [54886, 10], [63136, 12], [40019, 7],
  [62832, 18], [47429, 7], [51846, 10], [55395, 6], [22368, 6],
  [47187, 6], [59653, 10], [59270, 10], [61958, 6], [32144, 6],
  [64773, 2], [22128, 6], [55016, 12], [48203, 3], [47373, 3],
  [64014, 3], [38768, 6], [59264, 12], [5451, 3],
];

function satisfied(assignment, first, second, polarity) {
  return ((assignment >> first) & 1) === polarity ||
    ((assignment >> second) & 1) === polarity;
}

function weightedSatisfaction(rows, first, second, polarity) {
  return rows.reduce((total, [assignment, weight]) =>
    total + (satisfied(assignment, first, second, polarity) ? weight : 0), 0);
}

// A unit is the same as a binary clause with both indices equal.
// Every allowed clause contributes at least as much to the upper-bound
// combination as it contributes to the witness combination.
let clauseTypes = 0;
for (let first = 0; first < types.length; first++) {
  for (let second = first; second < types.length; second++) {
    for (const polarity of [0, 1]) {
      const upper = weightedSatisfaction(upperBounds, first, second, polarity);
      const lower = weightedSatisfaction(witnesses, first, second, polarity);
      assert(upper >= lower, [first, second, polarity, upper, lower].join(","));
      clauseTypes++;
    }
  }
}
assert.equal(clauseTypes, 272);

// For any strict gadget, write B for the score on 000 and B + D for the
// score on satisfying inputs. Choose four attaining witnesses and replace
// every variable by its type. This identification preserves the four
// witnesses and never increases the other inputs' optimum scores.
// The verified inequality gives 135 B + 270(B + D) >= 375(B + D),
// hence B >= (7/2) D for any number of private variables.
const falseWeight = upperBounds.filter(([mask]) => (mask & 7) === 0)
  .reduce((total, [, weight]) => total + weight, 0);
const trueWeight = upperBounds.filter(([mask]) => (mask & 7) !== 0)
  .reduce((total, [, weight]) => total + weight, 0);
assert.equal(falseWeight, 135);
assert.equal(trueWeight, 270);
assert.equal(witnessWeights.reduce((total, weight) => total + weight, 0), 375);

// Unweighted clause multiset attaining the bound. Each row is
// [first variable, second variable, common polarity, multiplicity].
// Variables 0, 1, 2, 3, 4 are x, y, z, a, b.
const gadget = [
  [0, 1, 1, 1], [0, 1, 0, 1],
  [0, 4, 1, 1], [0, 4, 0, 1],
  [1, 4, 1, 1], [1, 4, 0, 1],
  [2, 3, 1, 2], [3, 4, 0, 2],
];

// With source weight W, the integer score is measured in units of W/2.
// Reversing the source polarity also reverses the sign of every literal.
for (const negative of [0, 1]) {
  for (let input = 0; input < 8; input++) {
    let maximum = 0;
    for (let privateBits = 0; privateBits < 4; privateBits++) {
      const assignment = input | (privateBits << 3);
      const score = gadget.reduce((total, [first, second, polarity, multiplicity]) =>
        total + (satisfied(assignment, first, second, polarity ^ negative) ? multiplicity : 0), 0);
      maximum = Math.max(maximum, score);
    }
    assert.equal(maximum, input === 7 * negative ? 7 : 9);
  }
}

console.log("Verified all 272 certificate inequalities and all 64 gadget assignments.");
console.log("The optimal strict baseline-to-gap ratio is 7/2.");

// Unrestricted target. Each of the first six clauses has weight W/2,
// and the mixed clause z ∨ ¬b has weight W.
for (const negative of [0, 1]) {
  for (let input = 0; input < 8; input++) {
    let maximum = 0;
    for (const b of [0, 1]) {
      const assignment = input | (b << 4);
      const triangle = gadget.slice(0, 6).reduce((total, [first, second, polarity]) =>
        total + Number(satisfied(assignment, first, second, polarity ^ negative)), 0);
      const z = (input >> 2) & 1;
      const mixed = z === (1 ^ negative) || b === negative;
      maximum = Math.max(maximum, triangle + 2 * Number(mixed));
    }
    assert.equal(maximum, input === 7 * negative ? 5 : 7);
  }
}

console.log("Verified all 32 unrestricted assignments and the baseline-to-gap ratio 5/2.");
