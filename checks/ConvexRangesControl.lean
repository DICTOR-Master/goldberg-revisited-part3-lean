module

public import GoldbergRevisited.ConvexRanges
/-! Failing controls for the exact convex ranges: perturbed ranges, each "proved" by the true theorem. Every `example`
below must be REJECTED (seven errors). Run: `lake env lean checks/ConvexRangesControl.lean`. The library module
`ConvexRangesControls` refutes each perturbed range by one member, evaluated exactly. -/
open GoldbergRevisited

-- type 6 with the paper's lower end dropped (t > 0 instead of t > 2 − √3)
example (t : ℝ) : ConvexPos5 (t6A t) (t6B t) (t6C t) (t6D t) (t6E t) ↔ 0 < t ∧ t < 1 := t6_convex_iff t

-- type 7 with the upper end 1/2 instead of √(√5 − 2) ≈ 0.4859
example (t : ℝ) : ConvexPos5 (t7A t) (t7B t) (t7C t) (t7D t) (t7E t) ↔ 0 < t ∧ t < 1 / 2 := t7_convex_iff t

-- type 8 with the end point t = 1 included
example (t : ℝ) : ConvexPos5 (t8A t) (t8B t) (t8C t) (t8D t) (t8E t) ↔ 0 < t ∧ t ≤ 1 := t8_convex_iff t

-- type 9: convex only on the family range (false: −2 − √5 < w < −(1 + √5)/2 is convex too)
example (w : ℝ) : ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w) ↔
    0 < w ^ 2 + 4 * w - 1 ∧ 0 < 1 - w - w ^ 2 := t9_convex_iff w

-- type 9 on the closed family range (the end points are degenerate)
example {w : ℝ} (h1 : Real.sqrt 5 - 2 ≤ w) (h2 : w ≤ (Real.sqrt 5 - 1) / 2) :
    ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w) := t9_convex h1 h2

-- type 2 without the condition a₂ < b₂
example (a2 b1 b2 l : ℝ) :
    ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l) ↔
      0 < l ∧ l < 1 ∧ 0 < (1 - l) * (a2 - b2 * (1 + 2 * b1)) + l * (b2 - a2 * (1 + 2 * b1)) ∧
      0 < (1 - l) * (a2 + b2 * (3 + 2 * b1)) + l * (a2 * (5 + 2 * b1) - b2) := t2_convex_iff a2 b1 b2 l

-- type 2 with l ≤ 1 allowed
example (a2 b1 b2 l : ℝ) :
    ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l) ↔
      0 < l ∧ l ≤ 1 ∧ a2 < b2 ∧ 0 < (1 - l) * (a2 - b2 * (1 + 2 * b1)) + l * (b2 - a2 * (1 + 2 * b1)) ∧
      0 < (1 - l) * (a2 + b2 * (3 + 2 * b1)) + l * (a2 * (5 + 2 * b1) - b2) := t2_convex_iff a2 b1 b2 l
