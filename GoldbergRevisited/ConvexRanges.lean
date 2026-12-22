module

public import GoldbergRevisited.Hepta7II
public import GoldbergRevisited.Hepta7VI
public import GoldbergRevisited.Hepta7VII
public import GoldbergRevisited.Hepta7VIII
public import GoldbergRevisited.Hepta7IX
public import GoldbergRevisited.PentaCover  -- lane import (scripts/chain_all.py)

@[expose] public section

/-! The exact convex ranges of the pentagon types 2 and 6 to 9 in the normal forms of Section 4 of paper #135
(22 Dec 2026). `ConvexPos5` is the convexity hypothesis of `goldberg7II_fillsSpace`, `goldberg7VI_fillsSpace`, ...,
`goldberg7IX_fillsSpace`: each corner strictly to the left of every side it is not on (fifteen signs).

* `t6_convex_iff`: type 6 is convex exactly for `2 − √3 < t < 1` (the paper's float scan: `0.268 < t < 1`);
* `t7_convex_iff`: type 7 exactly for `0 < t < √(√5 − 2)` (paper: `0 < t < 0.4858`);
* `t8_convex_iff`: type 8 exactly for `0 < t < 1` (paper: `0 < t < 1`);
* `t9_convex_iff`, `t9_convex`: James's pentagon (type 9) exactly when `(w² + 4w − 1)(1 − w − w²) > 0`; so on the
  whole family range `√5 − 2 < w < (√5 − 1)/2` it is convex (paper: "the whole range of w"); the other interval,
  `−2 − √5 < w < −(1 + √5)/2`, lies outside the family (`w² + 4w − 1 < 0`);
* `t2_convex_iff`: type 2 (four parameters; the paper states no range) is convex exactly when `0 < l < 1`, `a₂ < b₂`
  and two more polynomial signs hold (`B` left of `EA`, `E` left of `CD`); the other signs follow.

Method: each of the fifteen signs is factored over ℚ (identities proved by `ring`); on the range every factor has a
fixed sign (`nlinarith`); conversely a few of the factored signs force the range. With Claude (Anthropic). -/

namespace GoldbergRevisited

open Set

lemma pos_of_mul_pos' {a b : ℝ} (h : 0 < a * b) (hb : 0 < b) : 0 < a := (pos_iff_pos_of_mul_pos h).2 hb

theorem t6_conds (t : ℝ) : ConvexPos5 (t6A t) (t6B t) (t6C t) (t6D t) (t6E t) ↔
    0 < (-8) * (t)^1 * (t^2 - 4*t + 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < (-32) * (t)^3 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 ∧
    0 < 32 * (t)^3 * (t^2 + 1)^1 * (t^2 + 5)^1 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < (-8) * (t)^1 * (t^2 - 4*t + 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < (-16) * (t)^1 * (t^2 + 1)^1 * (t^4 - 8*t^2 - 1)^1 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 ∧
    0 < 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < 64 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 ∧
    0 < (-8) * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 * (3*t^4 - 14*t^2 - 1)^1 ∧
    0 < 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 := by
  have e0 : cr2 (t6B t - t6A t) (t6C t - t6A t) = (-8) * (t)^1 * (t^2 - 4*t + 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6B, t6A, t6C, Prod.fst_sub, Prod.snd_sub]; ring
  have e1 : cr2 (t6B t - t6A t) (t6D t - t6A t) = (-32) * (t)^3 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6B, t6A, t6D, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : cr2 (t6B t - t6A t) (t6E t - t6A t) = (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6B, t6A, t6E, Prod.fst_sub, Prod.snd_sub]; ring
  have e3 : cr2 (t6C t - t6B t) (t6D t - t6B t) = 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 := by
    simp only [cr2, t6C, t6B, t6D, Prod.fst_sub, Prod.snd_sub]; ring
  have e4 : cr2 (t6C t - t6B t) (t6E t - t6B t) = 32 * (t)^3 * (t^2 + 1)^1 * (t^2 + 5)^1 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6C, t6B, t6E, Prod.fst_sub, Prod.snd_sub]; ring
  have e5 : cr2 (t6C t - t6B t) (t6A t - t6B t) = (-8) * (t)^1 * (t^2 - 4*t + 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6C, t6B, t6A, Prod.fst_sub, Prod.snd_sub]; ring
  have e6 : cr2 (t6D t - t6C t) (t6E t - t6C t) = 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6D, t6C, t6E, Prod.fst_sub, Prod.snd_sub]; ring
  have e7 : cr2 (t6D t - t6C t) (t6A t - t6C t) = (-16) * (t)^1 * (t^2 + 1)^1 * (t^4 - 8*t^2 - 1)^1 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6D, t6C, t6A, Prod.fst_sub, Prod.snd_sub]; ring
  have e8 : cr2 (t6D t - t6C t) (t6B t - t6C t) = 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 := by
    simp only [cr2, t6D, t6C, t6B, Prod.fst_sub, Prod.snd_sub]; ring
  have e9 : cr2 (t6E t - t6D t) (t6A t - t6D t) = 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6E, t6D, t6A, Prod.fst_sub, Prod.snd_sub]; ring
  have e10 : cr2 (t6E t - t6D t) (t6B t - t6D t) = 64 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6E, t6D, t6B, Prod.fst_sub, Prod.snd_sub]; ring
  have e11 : cr2 (t6E t - t6D t) (t6C t - t6D t) = 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6E, t6D, t6C, Prod.fst_sub, Prod.snd_sub]; ring
  have e12 : cr2 (t6A t - t6E t) (t6B t - t6E t) = (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6A, t6E, t6B, Prod.fst_sub, Prod.snd_sub]; ring
  have e13 : cr2 (t6A t - t6E t) (t6C t - t6E t) = (-8) * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 * (3*t^4 - 14*t^2 - 1)^1 := by
    simp only [cr2, t6A, t6E, t6C, Prod.fst_sub, Prod.snd_sub]; ring
  have e14 : cr2 (t6A t - t6E t) (t6D t - t6E t) = 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 := by
    simp only [cr2, t6A, t6E, t6D, Prod.fst_sub, Prod.snd_sub]; ring
  unfold ConvexPos5
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem t6_conds_of_I (t : ℝ) (h1 : 0 < t) (h2 : t < 1) (h3 : t^2 - 4*t + 1 < 0) : ConvexPos5 (t6A t) (t6B t) (t6C t) (t6D t) (t6E t) := by
  have g0 : 0 < t := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g1 : 0 < -t^2 + 4*t - 1 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g2 : 0 < t^2 + 1 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g3 : 0 < t^2 + 4*t + 1 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g4 : 0 < t^4 + 18*t^2 + 1 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g5 : 0 < 3 - t^2 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g6 : 0 < 1 - t := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g7 : 0 < t + 1 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g8 : 0 < t^2 + 5 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g9 : 0 < 5*t^2 + 1 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g10 : 0 < -t^4 + 8*t^2 + 1 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  have g11 : 0 < -3*t^4 + 14*t^2 + 1 := by nlinarith [h1, h2, h3, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), pow_pos h1 3, pow_pos h1 4, mul_pos (mul_pos h1 h1) (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t^2)]
  rw [t6_conds]
  exact ⟨(show 0 < (-8) * (t)^1 * (t^2 - 4*t + 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 by rw [show (-8) * (t)^1 * (t^2 - 4*t + 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 = 8 * (t)^1 * (-t^2 + 4*t - 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g2 1)) (pow_pos g3 1)) (pow_pos g4 1)),
    (show 0 < (-32) * (t)^3 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 by rw [show (-32) * (t)^3 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 = 32 * (t)^3 * (3 - t^2)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 32)) (pow_pos g0 3)) (pow_pos g5 1)) (pow_pos g2 1)) (pow_pos g4 1)),
    (show 0 < (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 by rw [show (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 = 64 * (1 - t)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 64)) (pow_pos g6 1)) (pow_pos g7 1)) (pow_pos g0 3)) (pow_pos g2 1)) (pow_pos g4 1)),
    (show 0 < 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 by rw [show 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 = 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g2 1)) (pow_pos g4 2)),
    (show 0 < 32 * (t)^3 * (t^2 + 1)^1 * (t^2 + 5)^1 * (t^4 + 18*t^2 + 1)^1 by rw [show 32 * (t)^3 * (t^2 + 1)^1 * (t^2 + 5)^1 * (t^4 + 18*t^2 + 1)^1 = 32 * (t)^3 * (t^2 + 1)^1 * (t^2 + 5)^1 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 32)) (pow_pos g0 3)) (pow_pos g2 1)) (pow_pos g8 1)) (pow_pos g4 1)),
    (show 0 < (-8) * (t)^1 * (t^2 - 4*t + 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 by rw [show (-8) * (t)^1 * (t^2 - 4*t + 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 = 8 * (t)^1 * (-t^2 + 4*t - 1)^1 * (t^2 + 1)^1 * (t^2 + 4*t + 1)^1 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g2 1)) (pow_pos g3 1)) (pow_pos g4 1)),
    (show 0 < 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by rw [show 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 = 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g9 1)) (pow_pos g2 2)) (pow_pos g4 1)),
    (show 0 < (-16) * (t)^1 * (t^2 + 1)^1 * (t^4 - 8*t^2 - 1)^1 * (t^4 + 18*t^2 + 1)^1 by rw [show (-16) * (t)^1 * (t^2 + 1)^1 * (t^4 - 8*t^2 - 1)^1 * (t^4 + 18*t^2 + 1)^1 = 16 * (t)^1 * (t^2 + 1)^1 * (-t^4 + 8*t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g0 1)) (pow_pos g2 1)) (pow_pos g10 1)) (pow_pos g4 1)),
    (show 0 < 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 by rw [show 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 = 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^2 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g2 1)) (pow_pos g4 2)),
    (show 0 < 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by rw [show 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 = 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 32)) (pow_pos g0 3)) (pow_pos g2 2)) (pow_pos g4 1)),
    (show 0 < 64 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by rw [show 64 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 = 64 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 64)) (pow_pos g0 3)) (pow_pos g2 2)) (pow_pos g4 1)),
    (show 0 < 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by rw [show 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 = 8 * (t)^1 * (5*t^2 + 1)^1 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g9 1)) (pow_pos g2 2)) (pow_pos g4 1)),
    (show 0 < (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 by rw [show (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 = 64 * (1 - t)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 64)) (pow_pos g6 1)) (pow_pos g7 1)) (pow_pos g0 3)) (pow_pos g2 1)) (pow_pos g4 1)),
    (show 0 < (-8) * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 * (3*t^4 - 14*t^2 - 1)^1 by rw [show (-8) * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 * (3*t^4 - 14*t^2 - 1)^1 = 8 * (t)^1 * (t^2 + 1)^1 * (t^4 + 18*t^2 + 1)^1 * (-3*t^4 + 14*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g2 1)) (pow_pos g4 1)) (pow_pos g11 1)),
    (show 0 < 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by rw [show 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 = 32 * (t)^3 * (t^2 + 1)^2 * (t^4 + 18*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 32)) (pow_pos g0 3)) (pow_pos g2 2)) (pow_pos g4 1))⟩

theorem t7_conds (t : ℝ) : ConvexPos5 (t7A t) (t7B t) (t7C t) (t7D t) (t7E t) ↔
    0 < 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 ∧
    0 < 16 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 ∧
    0 < 16 * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (t^4 + 4*t^2 - 1)^1 ∧
    0 < (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 ∧
    0 < (-16) * (t)^1 * (t - 1)^3 * (t + 1)^3 * (t^2 + 1)^3 ∧
    0 < 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 ∧
    0 < (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 ∧
    0 < (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 ∧
    0 < (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 ∧
    0 < (-128) * (t)^3 * (3*t^2 - 1)^1 * (t^2 + 1)^2 ∧
    0 < 128 * (t - 1)^2 * (t + 1)^2 * (t)^3 * (t^2 + 1)^2 ∧
    0 < (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 ∧
    0 < 16 * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (t^4 + 4*t^2 - 1)^1 ∧
    0 < (-8) * (t)^1 * (t^2 + 1)^3 * (t^6 - t^4 + 11*t^2 - 3)^1 ∧
    0 < (-128) * (t)^3 * (3*t^2 - 1)^1 * (t^2 + 1)^2 := by
  have e0 : cr2 (t7B t - t7A t) (t7C t - t7A t) = 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 := by
    simp only [cr2, t7B, t7A, t7C, Prod.fst_sub, Prod.snd_sub]; ring
  have e1 : cr2 (t7B t - t7A t) (t7D t - t7A t) = 16 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 := by
    simp only [cr2, t7B, t7A, t7D, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : cr2 (t7B t - t7A t) (t7E t - t7A t) = 16 * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (t^4 + 4*t^2 - 1)^1 := by
    simp only [cr2, t7B, t7A, t7E, Prod.fst_sub, Prod.snd_sub]; ring
  have e3 : cr2 (t7C t - t7B t) (t7D t - t7B t) = (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 := by
    simp only [cr2, t7C, t7B, t7D, Prod.fst_sub, Prod.snd_sub]; ring
  have e4 : cr2 (t7C t - t7B t) (t7E t - t7B t) = (-16) * (t)^1 * (t - 1)^3 * (t + 1)^3 * (t^2 + 1)^3 := by
    simp only [cr2, t7C, t7B, t7E, Prod.fst_sub, Prod.snd_sub]; ring
  have e5 : cr2 (t7C t - t7B t) (t7A t - t7B t) = 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 := by
    simp only [cr2, t7C, t7B, t7A, Prod.fst_sub, Prod.snd_sub]; ring
  have e6 : cr2 (t7D t - t7C t) (t7E t - t7C t) = (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 := by
    simp only [cr2, t7D, t7C, t7E, Prod.fst_sub, Prod.snd_sub]; ring
  have e7 : cr2 (t7D t - t7C t) (t7A t - t7C t) = (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 := by
    simp only [cr2, t7D, t7C, t7A, Prod.fst_sub, Prod.snd_sub]; ring
  have e8 : cr2 (t7D t - t7C t) (t7B t - t7C t) = (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 := by
    simp only [cr2, t7D, t7C, t7B, Prod.fst_sub, Prod.snd_sub]; ring
  have e9 : cr2 (t7E t - t7D t) (t7A t - t7D t) = (-128) * (t)^3 * (3*t^2 - 1)^1 * (t^2 + 1)^2 := by
    simp only [cr2, t7E, t7D, t7A, Prod.fst_sub, Prod.snd_sub]; ring
  have e10 : cr2 (t7E t - t7D t) (t7B t - t7D t) = 128 * (t - 1)^2 * (t + 1)^2 * (t)^3 * (t^2 + 1)^2 := by
    simp only [cr2, t7E, t7D, t7B, Prod.fst_sub, Prod.snd_sub]; ring
  have e11 : cr2 (t7E t - t7D t) (t7C t - t7D t) = (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 := by
    simp only [cr2, t7E, t7D, t7C, Prod.fst_sub, Prod.snd_sub]; ring
  have e12 : cr2 (t7A t - t7E t) (t7B t - t7E t) = 16 * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (t^4 + 4*t^2 - 1)^1 := by
    simp only [cr2, t7A, t7E, t7B, Prod.fst_sub, Prod.snd_sub]; ring
  have e13 : cr2 (t7A t - t7E t) (t7C t - t7E t) = (-8) * (t)^1 * (t^2 + 1)^3 * (t^6 - t^4 + 11*t^2 - 3)^1 := by
    simp only [cr2, t7A, t7E, t7C, Prod.fst_sub, Prod.snd_sub]; ring
  have e14 : cr2 (t7A t - t7E t) (t7D t - t7E t) = (-128) * (t)^3 * (3*t^2 - 1)^1 * (t^2 + 1)^2 := by
    simp only [cr2, t7A, t7E, t7D, Prod.fst_sub, Prod.snd_sub]; ring
  unfold ConvexPos5
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem t7_conds_of_I (t : ℝ) (h1 : 0 < t) (h2 : t^4 + 4*t^2 - 1 < 0) : ConvexPos5 (t7A t) (t7B t) (t7C t) (t7D t) (t7E t) := by
  have g0 : 0 < t := by nlinarith [h1, h2, mul_pos h1 h1, pow_pos h1 3, pow_pos h1 4, pow_pos h1 6, sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^2 - 5/22), mul_pos (pow_pos h1 2) (neg_pos.2 h2)]
  have g1 : 0 < t^2 + 1 := by nlinarith [h1, h2, mul_pos h1 h1, pow_pos h1 3, pow_pos h1 4, pow_pos h1 6, sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^2 - 5/22), mul_pos (pow_pos h1 2) (neg_pos.2 h2)]
  have g2 : 0 < t^6 + 11*t^4 - 5*t^2 + 1 := by nlinarith [h1, h2, mul_pos h1 h1, pow_pos h1 3, pow_pos h1 4, pow_pos h1 6, sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^2 - 5/22), mul_pos (pow_pos h1 2) (neg_pos.2 h2)]
  have g3 : 0 < 1 - t := by nlinarith [h1, h2, mul_pos h1 h1, pow_pos h1 3, pow_pos h1 4, pow_pos h1 6, sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^2 - 5/22), mul_pos (pow_pos h1 2) (neg_pos.2 h2)]
  have g4 : 0 < t + 1 := by nlinarith [h1, h2, mul_pos h1 h1, pow_pos h1 3, pow_pos h1 4, pow_pos h1 6, sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^2 - 5/22), mul_pos (pow_pos h1 2) (neg_pos.2 h2)]
  have g5 : 0 < -t^4 - 4*t^2 + 1 := by nlinarith [h1, h2, mul_pos h1 h1, pow_pos h1 3, pow_pos h1 4, pow_pos h1 6, sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^2 - 5/22), mul_pos (pow_pos h1 2) (neg_pos.2 h2)]
  have g6 : 0 < 3 - t^2 := by nlinarith [h1, h2, mul_pos h1 h1, pow_pos h1 3, pow_pos h1 4, pow_pos h1 6, sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^2 - 5/22), mul_pos (pow_pos h1 2) (neg_pos.2 h2)]
  have g7 : 0 < 1 - 3*t^2 := by nlinarith [h1, h2, mul_pos h1 h1, pow_pos h1 3, pow_pos h1 4, pow_pos h1 6, sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^2 - 5/22), mul_pos (pow_pos h1 2) (neg_pos.2 h2)]
  have g8 : 0 < -t^6 + t^4 - 11*t^2 + 3 := by nlinarith [h1, h2, mul_pos h1 h1, pow_pos h1 3, pow_pos h1 4, pow_pos h1 6, sq_nonneg t, sq_nonneg (t^2), sq_nonneg (t^3), sq_nonneg (t^2 - 5/22), mul_pos (pow_pos h1 2) (neg_pos.2 h2)]
  rw [t7_conds]
  exact ⟨(show 0 < 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by rw [show 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 = 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g1 3)) (pow_pos g2 1)),
    (show 0 < 16 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by rw [show 16 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 = 16 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g0 1)) (pow_pos g1 3)) (pow_pos g2 1)),
    (show 0 < 16 * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (t^4 + 4*t^2 - 1)^1 by rw [show 16 * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (t^4 + 4*t^2 - 1)^1 = 16 * (1 - t)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (-t^4 - 4*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g3 1)) (pow_pos g0 1)) (pow_pos g4 1)) (pow_pos g1 3)) (pow_pos g5 1)),
    (show 0 < (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by rw [show (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 = 16 * (1 - t)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g3 1)) (pow_pos g0 1)) (pow_pos g4 1)) (pow_pos g1 2)) (pow_pos g2 1)),
    (show 0 < (-16) * (t)^1 * (t - 1)^3 * (t + 1)^3 * (t^2 + 1)^3 by rw [show (-16) * (t)^1 * (t - 1)^3 * (t + 1)^3 * (t^2 + 1)^3 = 16 * (t)^1 * (1 - t)^3 * (t + 1)^3 * (t^2 + 1)^3 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g0 1)) (pow_pos g3 3)) (pow_pos g4 3)) (pow_pos g1 3)),
    (show 0 < 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by rw [show 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 = 8 * (t)^1 * (t^2 + 1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g1 3)) (pow_pos g2 1)),
    (show 0 < (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 by rw [show (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 = 64 * (1 - t)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 64)) (pow_pos g3 1)) (pow_pos g4 1)) (pow_pos g0 3)) (pow_pos g1 3)),
    (show 0 < (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by rw [show (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 = 8 * (t)^1 * (3 - t^2)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g6 1)) (pow_pos g1 2)) (pow_pos g2 1)),
    (show 0 < (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by rw [show (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 = 16 * (1 - t)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^2 * (t^6 + 11*t^4 - 5*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g3 1)) (pow_pos g0 1)) (pow_pos g4 1)) (pow_pos g1 2)) (pow_pos g2 1)),
    (show 0 < (-128) * (t)^3 * (3*t^2 - 1)^1 * (t^2 + 1)^2 by rw [show (-128) * (t)^3 * (3*t^2 - 1)^1 * (t^2 + 1)^2 = 128 * (t)^3 * (1 - 3*t^2)^1 * (t^2 + 1)^2 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 128)) (pow_pos g0 3)) (pow_pos g7 1)) (pow_pos g1 2)),
    (show 0 < 128 * (t - 1)^2 * (t + 1)^2 * (t)^3 * (t^2 + 1)^2 by rw [show 128 * (t - 1)^2 * (t + 1)^2 * (t)^3 * (t^2 + 1)^2 = 128 * (1 - t)^2 * (t + 1)^2 * (t)^3 * (t^2 + 1)^2 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 128)) (pow_pos g3 2)) (pow_pos g4 2)) (pow_pos g0 3)) (pow_pos g1 2)),
    (show 0 < (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 by rw [show (-64) * (t - 1)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 = 64 * (1 - t)^1 * (t + 1)^1 * (t)^3 * (t^2 + 1)^3 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 64)) (pow_pos g3 1)) (pow_pos g4 1)) (pow_pos g0 3)) (pow_pos g1 3)),
    (show 0 < 16 * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (t^4 + 4*t^2 - 1)^1 by rw [show 16 * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (t^4 + 4*t^2 - 1)^1 = 16 * (1 - t)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^3 * (-t^4 - 4*t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g3 1)) (pow_pos g0 1)) (pow_pos g4 1)) (pow_pos g1 3)) (pow_pos g5 1)),
    (show 0 < (-8) * (t)^1 * (t^2 + 1)^3 * (t^6 - t^4 + 11*t^2 - 3)^1 by rw [show (-8) * (t)^1 * (t^2 + 1)^3 * (t^6 - t^4 + 11*t^2 - 3)^1 = 8 * (t)^1 * (t^2 + 1)^3 * (-t^6 + t^4 - 11*t^2 + 3)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g1 3)) (pow_pos g8 1)),
    (show 0 < (-128) * (t)^3 * (3*t^2 - 1)^1 * (t^2 + 1)^2 by rw [show (-128) * (t)^3 * (3*t^2 - 1)^1 * (t^2 + 1)^2 = 128 * (t)^3 * (1 - 3*t^2)^1 * (t^2 + 1)^2 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 128)) (pow_pos g0 3)) (pow_pos g7 1)) (pow_pos g1 2))⟩

theorem t8_conds (t : ℝ) : ConvexPos5 (t8A t) (t8B t) (t8C t) (t8D t) (t8E t) ↔
    0 < (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 ∧
    0 < 8 * (t)^1 * (t^2 - 7)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 ∧
    0 < 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 ∧
    0 < (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 ∧
    0 < (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 ∧
    0 < (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 ∧
    0 < (-32) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 ∧
    0 < 16 * (t)^1 * (t^2 - 2*t + 3)^1 * (t^2 + 1)^1 * (t^2 + 2*t + 3)^1 ∧
    0 < (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 ∧
    0 < 96 * (t)^1 * (t^2 + 1)^2 ∧
    0 < (-64) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 ∧
    0 < (-32) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 ∧
    0 < 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 ∧
    0 < 16 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 ∧
    0 < 96 * (t)^1 * (t^2 + 1)^2 := by
  have e0 : cr2 (t8B t - t8A t) (t8C t - t8A t) = (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 := by
    simp only [cr2, t8B, t8A, t8C, Prod.fst_sub, Prod.snd_sub]; ring
  have e1 : cr2 (t8B t - t8A t) (t8D t - t8A t) = 8 * (t)^1 * (t^2 - 7)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 := by
    simp only [cr2, t8B, t8A, t8D, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : cr2 (t8B t - t8A t) (t8E t - t8A t) = 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 := by
    simp only [cr2, t8B, t8A, t8E, Prod.fst_sub, Prod.snd_sub]; ring
  have e3 : cr2 (t8C t - t8B t) (t8D t - t8B t) = (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 := by
    simp only [cr2, t8C, t8B, t8D, Prod.fst_sub, Prod.snd_sub]; ring
  have e4 : cr2 (t8C t - t8B t) (t8E t - t8B t) = (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 := by
    simp only [cr2, t8C, t8B, t8E, Prod.fst_sub, Prod.snd_sub]; ring
  have e5 : cr2 (t8C t - t8B t) (t8A t - t8B t) = (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 := by
    simp only [cr2, t8C, t8B, t8A, Prod.fst_sub, Prod.snd_sub]; ring
  have e6 : cr2 (t8D t - t8C t) (t8E t - t8C t) = (-32) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 := by
    simp only [cr2, t8D, t8C, t8E, Prod.fst_sub, Prod.snd_sub]; ring
  have e7 : cr2 (t8D t - t8C t) (t8A t - t8C t) = 16 * (t)^1 * (t^2 - 2*t + 3)^1 * (t^2 + 1)^1 * (t^2 + 2*t + 3)^1 := by
    simp only [cr2, t8D, t8C, t8A, Prod.fst_sub, Prod.snd_sub]; ring
  have e8 : cr2 (t8D t - t8C t) (t8B t - t8C t) = (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 := by
    simp only [cr2, t8D, t8C, t8B, Prod.fst_sub, Prod.snd_sub]; ring
  have e9 : cr2 (t8E t - t8D t) (t8A t - t8D t) = 96 * (t)^1 * (t^2 + 1)^2 := by
    simp only [cr2, t8E, t8D, t8A, Prod.fst_sub, Prod.snd_sub]; ring
  have e10 : cr2 (t8E t - t8D t) (t8B t - t8D t) = (-64) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 := by
    simp only [cr2, t8E, t8D, t8B, Prod.fst_sub, Prod.snd_sub]; ring
  have e11 : cr2 (t8E t - t8D t) (t8C t - t8D t) = (-32) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 := by
    simp only [cr2, t8E, t8D, t8C, Prod.fst_sub, Prod.snd_sub]; ring
  have e12 : cr2 (t8A t - t8E t) (t8B t - t8E t) = 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 := by
    simp only [cr2, t8A, t8E, t8B, Prod.fst_sub, Prod.snd_sub]; ring
  have e13 : cr2 (t8A t - t8E t) (t8C t - t8E t) = 16 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 := by
    simp only [cr2, t8A, t8E, t8C, Prod.fst_sub, Prod.snd_sub]; ring
  have e14 : cr2 (t8A t - t8E t) (t8D t - t8E t) = 96 * (t)^1 * (t^2 + 1)^2 := by
    simp only [cr2, t8A, t8E, t8D, Prod.fst_sub, Prod.snd_sub]; ring
  unfold ConvexPos5
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem t8_conds_of_I (t : ℝ) (h1 : 0 < t) (h2 : t < 1) : ConvexPos5 (t8A t) (t8B t) (t8C t) (t8D t) (t8E t) := by
  have g0 : 0 < 1 - t := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  have g1 : 0 < t := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  have g2 : 0 < t + 1 := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  have g3 : 0 < t^2 + 1 := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  have g4 : 0 < t^2 + 9 := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  have g5 : 0 < 7 - t^2 := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  have g6 : 0 < 3 - t^2 := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  have g7 : 0 < t^2 + 5 := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  have g8 : 0 < t^2 - 2*t + 3 := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  have g9 : 0 < t^2 + 2*t + 3 := by nlinarith [h1, h2, mul_pos h1 h1, mul_pos h1 (sub_pos.2 h2), sq_nonneg t, sq_nonneg (t - 1)]
  rw [t8_conds]
  exact ⟨(show 0 < (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 by rw [show (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 = 16 * (1 - t)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g2 1)) (pow_pos g3 1)) (pow_pos g4 1)),
    (show 0 < 8 * (t)^1 * (t^2 - 7)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 by rw [show 8 * (t)^1 * (t^2 - 7)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 = 8 * (t)^1 * (7 - t^2)^1 * (3 - t^2)^1 * (t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g1 1)) (pow_pos g5 1)) (pow_pos g6 1)) (pow_pos g3 1)),
    (show 0 < 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 by rw [show 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 = 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g1 1)) (pow_pos g4 1)) (pow_pos g3 2)),
    (show 0 < (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 by rw [show (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 = 8 * (t)^1 * (3 - t^2)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g1 1)) (pow_pos g6 1)) (pow_pos g3 1)) (pow_pos g7 1)),
    (show 0 < (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 by rw [show (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 = 8 * (t)^1 * (3 - t^2)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g1 1)) (pow_pos g6 1)) (pow_pos g3 1)) (pow_pos g4 1)),
    (show 0 < (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 by rw [show (-16) * (t - 1)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 = 16 * (1 - t)^1 * (t)^1 * (t + 1)^1 * (t^2 + 1)^1 * (t^2 + 9)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g2 1)) (pow_pos g3 1)) (pow_pos g4 1)),
    (show 0 < (-32) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 by rw [show (-32) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 = 32 * (t)^1 * (3 - t^2)^1 * (t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 32)) (pow_pos g1 1)) (pow_pos g6 1)) (pow_pos g3 1)),
    (show 0 < 16 * (t)^1 * (t^2 - 2*t + 3)^1 * (t^2 + 1)^1 * (t^2 + 2*t + 3)^1 by rw [show 16 * (t)^1 * (t^2 - 2*t + 3)^1 * (t^2 + 1)^1 * (t^2 + 2*t + 3)^1 = 16 * (t)^1 * (t^2 - 2*t + 3)^1 * (t^2 + 1)^1 * (t^2 + 2*t + 3)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g1 1)) (pow_pos g8 1)) (pow_pos g3 1)) (pow_pos g9 1)),
    (show 0 < (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 by rw [show (-8) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 = 8 * (t)^1 * (3 - t^2)^1 * (t^2 + 1)^1 * (t^2 + 5)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g1 1)) (pow_pos g6 1)) (pow_pos g3 1)) (pow_pos g7 1)),
    (show 0 < 96 * (t)^1 * (t^2 + 1)^2 by rw [show 96 * (t)^1 * (t^2 + 1)^2 = 96 * (t)^1 * (t^2 + 1)^2 by ring]; exact mul_pos (mul_pos ((by norm_num : (0:ℝ) < 96)) (pow_pos g1 1)) (pow_pos g3 2)),
    (show 0 < (-64) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 by rw [show (-64) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 = 64 * (t)^1 * (3 - t^2)^1 * (t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 64)) (pow_pos g1 1)) (pow_pos g6 1)) (pow_pos g3 1)),
    (show 0 < (-32) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 by rw [show (-32) * (t)^1 * (t^2 - 3)^1 * (t^2 + 1)^1 = 32 * (t)^1 * (3 - t^2)^1 * (t^2 + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 32)) (pow_pos g1 1)) (pow_pos g6 1)) (pow_pos g3 1)),
    (show 0 < 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 by rw [show 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 = 8 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g1 1)) (pow_pos g4 1)) (pow_pos g3 2)),
    (show 0 < 16 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 by rw [show 16 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 = 16 * (t)^1 * (t^2 + 9)^1 * (t^2 + 1)^2 by ring]; exact mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 16)) (pow_pos g1 1)) (pow_pos g4 1)) (pow_pos g3 2)),
    (show 0 < 96 * (t)^1 * (t^2 + 1)^2 by rw [show 96 * (t)^1 * (t^2 + 1)^2 = 96 * (t)^1 * (t^2 + 1)^2 by ring]; exact mul_pos (mul_pos ((by norm_num : (0:ℝ) < 96)) (pow_pos g1 1)) (pow_pos g3 2))⟩

theorem t9_conds (w : ℝ) : ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w) ↔
    0 < 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 ∧
    0 < (-1) * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 - 4*w^3 - 6*w^2 + 4*w + 1)^1 ∧
    0 < 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 ∧
    0 < 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 ∧
    0 < 6 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 ∧
    0 < 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 ∧
    0 < (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 ∧
    0 < (-2) * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 4*w^3 - 6*w^2 - 4*w + 1)^1 ∧
    0 < 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 ∧
    0 < 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 ∧
    0 < (-2) * (w)^1 * (3*w^2 + 2*w - 3)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 ∧
    0 < (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 ∧
    0 < 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 ∧
    0 < (-1) * (w - 1)^1 * (w + 1)^1 * (w^2 + 6*w - 1)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 ∧
    0 < 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 := by
  have e0 : cr2 (t9P0B w - t9P0A w) (t9P0C w - t9P0A w) = 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 := by
    simp only [cr2, t9P0B, t9P0A, t9P0C, Prod.fst_sub, Prod.snd_sub]; ring
  have e1 : cr2 (t9P0B w - t9P0A w) (t9P0D w - t9P0A w) = (-1) * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 - 4*w^3 - 6*w^2 + 4*w + 1)^1 := by
    simp only [cr2, t9P0B, t9P0A, t9P0D, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : cr2 (t9P0B w - t9P0A w) (t9P0E w - t9P0A w) = 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 := by
    simp only [cr2, t9P0B, t9P0A, t9P0E, Prod.fst_sub, Prod.snd_sub]; ring
  have e3 : cr2 (t9P0C w - t9P0B w) (t9P0D w - t9P0B w) = 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 := by
    simp only [cr2, t9P0C, t9P0B, t9P0D, Prod.fst_sub, Prod.snd_sub]; ring
  have e4 : cr2 (t9P0C w - t9P0B w) (t9P0E w - t9P0B w) = 6 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 := by
    simp only [cr2, t9P0C, t9P0B, t9P0E, Prod.fst_sub, Prod.snd_sub]; ring
  have e5 : cr2 (t9P0C w - t9P0B w) (t9P0A w - t9P0B w) = 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 := by
    simp only [cr2, t9P0C, t9P0B, t9P0A, Prod.fst_sub, Prod.snd_sub]; ring
  have e6 : cr2 (t9P0D w - t9P0C w) (t9P0E w - t9P0C w) = (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 := by
    simp only [cr2, t9P0D, t9P0C, t9P0E, Prod.fst_sub, Prod.snd_sub]; ring
  have e7 : cr2 (t9P0D w - t9P0C w) (t9P0A w - t9P0C w) = (-2) * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 4*w^3 - 6*w^2 - 4*w + 1)^1 := by
    simp only [cr2, t9P0D, t9P0C, t9P0A, Prod.fst_sub, Prod.snd_sub]; ring
  have e8 : cr2 (t9P0D w - t9P0C w) (t9P0B w - t9P0C w) = 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 := by
    simp only [cr2, t9P0D, t9P0C, t9P0B, Prod.fst_sub, Prod.snd_sub]; ring
  have e9 : cr2 (t9P0E w - t9P0D w) (t9P0A w - t9P0D w) = 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 := by
    simp only [cr2, t9P0E, t9P0D, t9P0A, Prod.fst_sub, Prod.snd_sub]; ring
  have e10 : cr2 (t9P0E w - t9P0D w) (t9P0B w - t9P0D w) = (-2) * (w)^1 * (3*w^2 + 2*w - 3)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 := by
    simp only [cr2, t9P0E, t9P0D, t9P0B, Prod.fst_sub, Prod.snd_sub]; ring
  have e11 : cr2 (t9P0E w - t9P0D w) (t9P0C w - t9P0D w) = (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 := by
    simp only [cr2, t9P0E, t9P0D, t9P0C, Prod.fst_sub, Prod.snd_sub]; ring
  have e12 : cr2 (t9P0A w - t9P0E w) (t9P0B w - t9P0E w) = 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 := by
    simp only [cr2, t9P0A, t9P0E, t9P0B, Prod.fst_sub, Prod.snd_sub]; ring
  have e13 : cr2 (t9P0A w - t9P0E w) (t9P0C w - t9P0E w) = (-1) * (w - 1)^1 * (w + 1)^1 * (w^2 + 6*w - 1)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 := by
    simp only [cr2, t9P0A, t9P0E, t9P0C, Prod.fst_sub, Prod.snd_sub]; ring
  have e14 : cr2 (t9P0A w - t9P0E w) (t9P0D w - t9P0E w) = 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 := by
    simp only [cr2, t9P0A, t9P0E, t9P0D, Prod.fst_sub, Prod.snd_sub]; ring
  unfold ConvexPos5
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem t9_conds_of_A (w : ℝ) (h1 : 0 < w^2 + 4*w - 1) (h2 : 0 < 1 - w - w^2) : ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w) := by
  have w0 : 0 < w := by nlinarith
  have lo : (59/250 : ℝ) < w := by nlinarith
  have hi : w < (619/1000 : ℝ) := by nlinarith
  have g0 : 0 < 1 - w := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g1 : 0 < w + 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g2 : 0 < w^2 + 4*w - 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g3 : 0 < w^2 + 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g4 : 0 < -w^4 - 8*w^3 - 2*w^2 + 8*w - 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g5 : 0 < -w^2 + 2*w + 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g6 : 0 < w^4 - 4*w^3 - 6*w^2 + 4*w + 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g7 : 0 < w := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g8 : 0 < -w^2 - w + 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g9 : 0 < -w^4 - 4*w^3 + 6*w^2 + 4*w - 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g10 : 0 < -3*w^2 - 2*w + 3 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g11 : 0 < w^2 + 6*w - 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos h1 h2, mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  rw [t9_conds]
  exact ⟨(show 0 < 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 1 * (1 - w)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g2 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < (-1) * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 - 4*w^3 - 6*w^2 + 4*w + 1)^1 by rw [show (-1) * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 - 4*w^3 - 6*w^2 + 4*w + 1)^1 = 1 * (-w^2 + 2*w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 - 4*w^3 - 6*w^2 + 4*w + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g5 1)) (pow_pos g2 1)) (pow_pos g3 6)) (pow_pos g6 1)),
    (show 0 < 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 by rw [show 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 = 4 * (1 - w)^1 * (w)^1 * (w + 1)^1 * (-w^2 + 2*w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 4)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g5 1)) (pow_pos g2 1)) (pow_pos g3 6)),
    (show 0 < 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 4 * (w)^1 * (-w^2 - w + 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 4)) (pow_pos g7 1)) (pow_pos g8 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < 6 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 6 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 6 * (1 - w)^1 * (w)^1 * (w + 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 6)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 1 * (1 - w)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g2 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 by rw [show (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 = 8 * (1 - w)^1 * (w)^1 * (w + 1)^1 * (-w^2 + 2*w + 1)^1 * (-w^2 - w + 1)^1 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g5 1)) (pow_pos g8 1)) (pow_pos g3 6)),
    (show 0 < (-2) * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 4*w^3 - 6*w^2 - 4*w + 1)^1 by rw [show (-2) * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 4*w^3 - 6*w^2 - 4*w + 1)^1 = 2 * (-w^2 + 2*w + 1)^1 * (-w^2 - w + 1)^1 * (w^2 + 1)^6 * (-w^4 - 4*w^3 + 6*w^2 + 4*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 2)) (pow_pos g5 1)) (pow_pos g8 1)) (pow_pos g3 6)) (pow_pos g9 1)),
    (show 0 < 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 4 * (w)^1 * (-w^2 - w + 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 4)) (pow_pos g7 1)) (pow_pos g8 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 by rw [show 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 = 1 * (-w^2 + 2*w + 1)^2 * (w^2 + 1)^8 by ring]; exact mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g5 2)) (pow_pos g3 8)),
    (show 0 < (-2) * (w)^1 * (3*w^2 + 2*w - 3)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 by rw [show (-2) * (w)^1 * (3*w^2 + 2*w - 3)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 = 2 * (w)^1 * (-3*w^2 - 2*w + 3)^1 * (-w^2 + 2*w + 1)^2 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 2)) (pow_pos g7 1)) (pow_pos g10 1)) (pow_pos g5 2)) (pow_pos g3 6)),
    (show 0 < (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 by rw [show (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 = 8 * (1 - w)^1 * (w)^1 * (w + 1)^1 * (-w^2 + 2*w + 1)^1 * (-w^2 - w + 1)^1 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g5 1)) (pow_pos g8 1)) (pow_pos g3 6)),
    (show 0 < 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 by rw [show 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 = 4 * (1 - w)^1 * (w)^1 * (w + 1)^1 * (-w^2 + 2*w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 4)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g5 1)) (pow_pos g2 1)) (pow_pos g3 6)),
    (show 0 < (-1) * (w - 1)^1 * (w + 1)^1 * (w^2 + 6*w - 1)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 by rw [show (-1) * (w - 1)^1 * (w + 1)^1 * (w^2 + 6*w - 1)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 = 1 * (1 - w)^1 * (w + 1)^1 * (w^2 + 6*w - 1)^1 * (-w^2 + 2*w + 1)^2 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g11 1)) (pow_pos g5 2)) (pow_pos g3 6)),
    (show 0 < 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 by rw [show 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 = 1 * (-w^2 + 2*w + 1)^2 * (w^2 + 1)^8 by ring]; exact mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g5 2)) (pow_pos g3 8))⟩

theorem t9_conds_of_B (w : ℝ) (h1 : w^2 + 4*w - 1 < 0) (h2 : 1 - w - w^2 < 0) : ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w) := by
  have w0 : w < 0 := by nlinarith
  have lo : (-4237/1000 : ℝ) < w := by nlinarith
  have hi : w < (-809/500 : ℝ) := by nlinarith
  have g0 : 0 < 1 - w := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g1 : 0 < -w - 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g2 : 0 < -w^2 - 4*w + 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g3 : 0 < w^2 + 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g4 : 0 < -w^4 - 8*w^3 - 2*w^2 + 8*w - 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g5 : 0 < w^2 - 2*w - 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g6 : 0 < w^4 - 4*w^3 - 6*w^2 + 4*w + 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g7 : 0 < -w := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g8 : 0 < w^2 + w - 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g9 : 0 < -w^4 - 4*w^3 + 6*w^2 + 4*w - 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g10 : 0 < 3*w^2 + 2*w - 3 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  have g11 : 0 < -w^2 - 6*w + 1 := by nlinarith [h1, h2, lo, hi, mul_pos (sub_pos.2 lo) (sub_pos.2 hi), mul_pos (neg_pos.2 h1) (neg_pos.2 h2), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 lo), mul_pos (mul_pos (sub_pos.2 lo) (sub_pos.2 hi)) (sub_pos.2 hi), mul_pos (sub_pos.2 lo) (sub_pos.2 lo), mul_pos (sub_pos.2 hi) (sub_pos.2 hi), sq_nonneg w, sq_nonneg (w^2)]
  rw [t9_conds]
  exact ⟨(show 0 < 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 1 * (1 - w)^1 * (-w - 1)^1 * (-w^2 - 4*w + 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g2 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < (-1) * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 - 4*w^3 - 6*w^2 + 4*w + 1)^1 by rw [show (-1) * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 - 4*w^3 - 6*w^2 + 4*w + 1)^1 = 1 * (w^2 - 2*w - 1)^1 * (-w^2 - 4*w + 1)^1 * (w^2 + 1)^6 * (w^4 - 4*w^3 - 6*w^2 + 4*w + 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g5 1)) (pow_pos g2 1)) (pow_pos g3 6)) (pow_pos g6 1)),
    (show 0 < 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 by rw [show 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 = 4 * (1 - w)^1 * (-w)^1 * (-w - 1)^1 * (w^2 - 2*w - 1)^1 * (-w^2 - 4*w + 1)^1 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 4)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g5 1)) (pow_pos g2 1)) (pow_pos g3 6)),
    (show 0 < 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 4 * (-w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 4)) (pow_pos g7 1)) (pow_pos g8 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < 6 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 6 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 6 * (1 - w)^1 * (-w)^1 * (-w - 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 6)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 1 * (w - 1)^1 * (w + 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 1 * (1 - w)^1 * (-w - 1)^1 * (-w^2 - 4*w + 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g2 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 by rw [show (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 = 8 * (1 - w)^1 * (-w)^1 * (-w - 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g5 1)) (pow_pos g8 1)) (pow_pos g3 6)),
    (show 0 < (-2) * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 4*w^3 - 6*w^2 - 4*w + 1)^1 by rw [show (-2) * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 4*w^3 - 6*w^2 - 4*w + 1)^1 = 2 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (-w^4 - 4*w^3 + 6*w^2 + 4*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 2)) (pow_pos g5 1)) (pow_pos g8 1)) (pow_pos g3 6)) (pow_pos g9 1)),
    (show 0 < 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 by rw [show 4 * (w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (w^4 + 8*w^3 + 2*w^2 - 8*w + 1)^1 = 4 * (-w)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 * (-w^4 - 8*w^3 - 2*w^2 + 8*w - 1)^1 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 4)) (pow_pos g7 1)) (pow_pos g8 1)) (pow_pos g3 6)) (pow_pos g4 1)),
    (show 0 < 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 by rw [show 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 = 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 by ring]; exact mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g5 2)) (pow_pos g3 8)),
    (show 0 < (-2) * (w)^1 * (3*w^2 + 2*w - 3)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 by rw [show (-2) * (w)^1 * (3*w^2 + 2*w - 3)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 = 2 * (-w)^1 * (3*w^2 + 2*w - 3)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 2)) (pow_pos g7 1)) (pow_pos g10 1)) (pow_pos g5 2)) (pow_pos g3 6)),
    (show 0 < (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 by rw [show (-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 = 8 * (1 - w)^1 * (-w)^1 * (-w - 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 8)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g5 1)) (pow_pos g8 1)) (pow_pos g3 6)),
    (show 0 < 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 by rw [show 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 = 4 * (1 - w)^1 * (-w)^1 * (-w - 1)^1 * (w^2 - 2*w - 1)^1 * (-w^2 - 4*w + 1)^1 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 4)) (pow_pos g0 1)) (pow_pos g7 1)) (pow_pos g1 1)) (pow_pos g5 1)) (pow_pos g2 1)) (pow_pos g3 6)),
    (show 0 < (-1) * (w - 1)^1 * (w + 1)^1 * (w^2 + 6*w - 1)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 by rw [show (-1) * (w - 1)^1 * (w + 1)^1 * (w^2 + 6*w - 1)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 = 1 * (1 - w)^1 * (-w - 1)^1 * (-w^2 - 6*w + 1)^1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^6 by ring]; exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g0 1)) (pow_pos g1 1)) (pow_pos g11 1)) (pow_pos g5 2)) (pow_pos g3 6)),
    (show 0 < 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 by rw [show 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 = 1 * (w^2 - 2*w - 1)^2 * (w^2 + 1)^8 by ring]; exact mul_pos (mul_pos ((by norm_num : (0:ℝ) < 1)) (pow_pos g5 2)) (pow_pos g3 8))⟩

theorem t2_conds (a2 b1 b2 l : ℝ) : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l) ↔
    0 < -2*l*(a2 - b2) ∧
    0 < -2*a2*b1 - a2 + b2 ∧
    0 < -2*a2*b1*l - 2*a2*l + a2 + 2*b1*b2*l - 2*b1*b2 + 2*b2*l - b2 ∧
    0 < l*(2*a2*b1 + 3*a2 + b2) ∧
    0 < l*(2*a2*b1*l + 4*a2*l - a2 - 2*b1*b2*l + 2*b1*b2 - 4*b2*l + 5*b2) ∧
    0 < -2*l*(a2 - b2) ∧
    0 < -(l - 1)*(2*a2*b1*l + 4*a2*l + a2 - 2*b1*b2*l + 2*b1*b2 - 4*b2*l + 3*b2) ∧
    0 < 2*a2*b1*l - 2*a2*b1 + 5*a2*l - a2 - b2*l + b2 ∧
    0 < l*(2*a2*b1 + 3*a2 + b2) ∧
    0 < -(l - 1)*(2*a2*b1 + 3*a2 + b2) ∧
    0 < -(l - 1)*(a2 + 2*b1*b2 + 3*b2) ∧
    0 < -(l - 1)*(2*a2*b1*l + 4*a2*l + a2 - 2*b1*b2*l + 2*b1*b2 - 4*b2*l + 3*b2) ∧
    0 < -2*a2*b1*l - 2*a2*l + a2 + 2*b1*b2*l - 2*b1*b2 + 2*b2*l - b2 ∧
    0 < 2*a2*b1*l^2 - 2*a2*b1*l + 4*a2*l^2 - a2*l + a2 - 2*b1*b2*l^2 + 4*b1*b2*l - 2*b1*b2 - 4*b2*l^2 + 5*b2*l - b2 ∧
    0 < -(l - 1)*(2*a2*b1 + 3*a2 + b2) := by
  have e0 : cr2 (t2B a2 b1 b2 l - t2A a2 b1 b2 l) (t2C a2 b1 b2 l - t2A a2 b1 b2 l) = -2*l*(a2 - b2) := by
    simp only [cr2, t2B, t2A, t2C, Prod.fst_sub, Prod.snd_sub]; ring
  have e1 : cr2 (t2B a2 b1 b2 l - t2A a2 b1 b2 l) (t2D a2 b1 b2 l - t2A a2 b1 b2 l) = -2*a2*b1 - a2 + b2 := by
    simp only [cr2, t2B, t2A, t2D, Prod.fst_sub, Prod.snd_sub]; ring
  have e2 : cr2 (t2B a2 b1 b2 l - t2A a2 b1 b2 l) (t2E a2 b1 b2 l - t2A a2 b1 b2 l) = -2*a2*b1*l - 2*a2*l + a2 + 2*b1*b2*l - 2*b1*b2 + 2*b2*l - b2 := by
    simp only [cr2, t2B, t2A, t2E, Prod.fst_sub, Prod.snd_sub]; ring
  have e3 : cr2 (t2C a2 b1 b2 l - t2B a2 b1 b2 l) (t2D a2 b1 b2 l - t2B a2 b1 b2 l) = l*(2*a2*b1 + 3*a2 + b2) := by
    simp only [cr2, t2C, t2B, t2D, Prod.fst_sub, Prod.snd_sub]; ring
  have e4 : cr2 (t2C a2 b1 b2 l - t2B a2 b1 b2 l) (t2E a2 b1 b2 l - t2B a2 b1 b2 l) = l*(2*a2*b1*l + 4*a2*l - a2 - 2*b1*b2*l + 2*b1*b2 - 4*b2*l + 5*b2) := by
    simp only [cr2, t2C, t2B, t2E, Prod.fst_sub, Prod.snd_sub]; ring
  have e5 : cr2 (t2C a2 b1 b2 l - t2B a2 b1 b2 l) (t2A a2 b1 b2 l - t2B a2 b1 b2 l) = -2*l*(a2 - b2) := by
    simp only [cr2, t2C, t2B, t2A, Prod.fst_sub, Prod.snd_sub]; ring
  have e6 : cr2 (t2D a2 b1 b2 l - t2C a2 b1 b2 l) (t2E a2 b1 b2 l - t2C a2 b1 b2 l) = -(l - 1)*(2*a2*b1*l + 4*a2*l + a2 - 2*b1*b2*l + 2*b1*b2 - 4*b2*l + 3*b2) := by
    simp only [cr2, t2D, t2C, t2E, Prod.fst_sub, Prod.snd_sub]; ring
  have e7 : cr2 (t2D a2 b1 b2 l - t2C a2 b1 b2 l) (t2A a2 b1 b2 l - t2C a2 b1 b2 l) = 2*a2*b1*l - 2*a2*b1 + 5*a2*l - a2 - b2*l + b2 := by
    simp only [cr2, t2D, t2C, t2A, Prod.fst_sub, Prod.snd_sub]; ring
  have e8 : cr2 (t2D a2 b1 b2 l - t2C a2 b1 b2 l) (t2B a2 b1 b2 l - t2C a2 b1 b2 l) = l*(2*a2*b1 + 3*a2 + b2) := by
    simp only [cr2, t2D, t2C, t2B, Prod.fst_sub, Prod.snd_sub]; ring
  have e9 : cr2 (t2E a2 b1 b2 l - t2D a2 b1 b2 l) (t2A a2 b1 b2 l - t2D a2 b1 b2 l) = -(l - 1)*(2*a2*b1 + 3*a2 + b2) := by
    simp only [cr2, t2E, t2D, t2A, Prod.fst_sub, Prod.snd_sub]; ring
  have e10 : cr2 (t2E a2 b1 b2 l - t2D a2 b1 b2 l) (t2B a2 b1 b2 l - t2D a2 b1 b2 l) = -(l - 1)*(a2 + 2*b1*b2 + 3*b2) := by
    simp only [cr2, t2E, t2D, t2B, Prod.fst_sub, Prod.snd_sub]; ring
  have e11 : cr2 (t2E a2 b1 b2 l - t2D a2 b1 b2 l) (t2C a2 b1 b2 l - t2D a2 b1 b2 l) = -(l - 1)*(2*a2*b1*l + 4*a2*l + a2 - 2*b1*b2*l + 2*b1*b2 - 4*b2*l + 3*b2) := by
    simp only [cr2, t2E, t2D, t2C, Prod.fst_sub, Prod.snd_sub]; ring
  have e12 : cr2 (t2A a2 b1 b2 l - t2E a2 b1 b2 l) (t2B a2 b1 b2 l - t2E a2 b1 b2 l) = -2*a2*b1*l - 2*a2*l + a2 + 2*b1*b2*l - 2*b1*b2 + 2*b2*l - b2 := by
    simp only [cr2, t2A, t2E, t2B, Prod.fst_sub, Prod.snd_sub]; ring
  have e13 : cr2 (t2A a2 b1 b2 l - t2E a2 b1 b2 l) (t2C a2 b1 b2 l - t2E a2 b1 b2 l) = 2*a2*b1*l^2 - 2*a2*b1*l + 4*a2*l^2 - a2*l + a2 - 2*b1*b2*l^2 + 4*b1*b2*l - 2*b1*b2 - 4*b2*l^2 + 5*b2*l - b2 := by
    simp only [cr2, t2A, t2E, t2C, Prod.fst_sub, Prod.snd_sub]; ring
  have e14 : cr2 (t2A a2 b1 b2 l - t2E a2 b1 b2 l) (t2D a2 b1 b2 l - t2E a2 b1 b2 l) = -(l - 1)*(2*a2*b1 + 3*a2 + b2) := by
    simp only [cr2, t2A, t2E, t2D, Prod.fst_sub, Prod.snd_sub]; ring
  unfold ConvexPos5
  rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14]

theorem t8_convex_iff (t : ℝ) : ConvexPos5 (t8A t) (t8B t) (t8C t) (t8D t) (t8E t) ↔ 0 < t ∧ t < 1 := by
  refine ⟨fun hc => ?_, fun h => t8_conds_of_I t h.1 h.2⟩
  obtain ⟨h0, -, -, -, -, -, -, -, -, h9, -⟩ := (t8_conds t).1 hc
  have ht : 0 < t := pos_of_mul_pos' (show 0 < t * (96 * (t^2+1)^2) by linear_combination h9) (by positivity)
  refine ⟨ht, ?_⟩
  have := pos_of_mul_pos' (show 0 < (1 - t) * (16 * t * (t+1) * (t^2+1) * (t^2+9)) by linear_combination h0)
    (by have : 0 < t + 1 := by linarith
        positivity)
  linarith

theorem t6_convex_iff (t : ℝ) : ConvexPos5 (t6A t) (t6B t) (t6C t) (t6D t) (t6E t) ↔ 2 - Real.sqrt 3 < t ∧ t < 1 := by
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < Real.sqrt 3 := by positivity
  constructor
  · intro hc
    obtain ⟨h0, -, h2, h3, -⟩ := (t6_conds t).1 hc
    have ht : 0 < t := pos_of_mul_pos' (show 0 < t * (8 * (t^2+1) * (t^4+18*t^2+1)^2) by linear_combination h3)
      (by positivity)
    have h1 : t < 1 := by
      have := pos_of_mul_pos' (show 0 < (1 - t) * (64 * (t+1) * t^3 * (t^2+1) * (t^4+18*t^2+1)) by
        linear_combination h2) (by have : 0 < t + 1 := by linarith
                                   positivity)
      linarith
    have hq := pos_of_mul_pos' (show 0 < (-(t^2 - 4*t + 1)) * (8 * t * (t^2+1) * (t^2+4*t+1) * (t^4+18*t^2+1)) by
      linear_combination h0) (by have : 0 < t^2+4*t+1 := by positivity
                                 positivity)
    exact ⟨by nlinarith, h1⟩
  · rintro ⟨h1, h2⟩
    exact t6_conds_of_I t (by nlinarith) h2 (by nlinarith)

theorem t7_convex_iff (t : ℝ) :
    ConvexPos5 (t7A t) (t7B t) (t7C t) (t7D t) (t7E t) ↔ 0 < t ∧ t < Real.sqrt (Real.sqrt 5 - 2) := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s5l : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have r2 : Real.sqrt (Real.sqrt 5 - 2) ^ 2 = Real.sqrt 5 - 2 := Real.sq_sqrt (by linarith)
  have r0 : 0 < Real.sqrt (Real.sqrt 5 - 2) := Real.sqrt_pos.2 (by linarith)
  have key : ∀ t : ℝ, 0 < t → (t^4 + 4*t^2 - 1 < 0 ↔ t < Real.sqrt (Real.sqrt 5 - 2)) := by
    intro t ht
    constructor
    · intro h
      have : t^2 + 2 < Real.sqrt 5 := by nlinarith [sq_nonneg (t^2 + 2 - Real.sqrt 5)]
      nlinarith
    · intro h
      have : t^2 < Real.sqrt 5 - 2 := by nlinarith
      nlinarith
  constructor
  · intro hc
    obtain ⟨h0, -, h2, -, -, -, h6, -⟩ := (t7_conds t).1 hc
    have g : 0 < t^6 + 11*t^4 - 5*t^2 + 1 := by nlinarith [sq_nonneg (t^2 - 5/22), sq_nonneg (t^3), sq_nonneg t]
    have ht : 0 < t := pos_of_mul_pos' (show 0 < t * (8 * (t^2+1)^3 * (t^6 + 11*t^4 - 5*t^2 + 1)) by
      linear_combination h0) (by positivity)
    have hs := pos_of_mul_pos' (show 0 < (1 - t^2) * (64 * t^3 * (t^2+1)^3) by linear_combination h6)
      (by positivity)
    have hq := pos_of_mul_pos' (show 0 < (-(t^4 + 4*t^2 - 1)) * (16 * (1 - t^2) * t * (t^2+1)^3) by
      linear_combination h2) (by positivity)
    exact ⟨ht, (key t ht).1 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    exact t7_conds_of_I t h1 ((key t h1).2 h2)

theorem t9_convex_iff (w : ℝ) :
    ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w) ↔ 0 < (w^2 + 4*w - 1) * (1 - w - w^2) := by
  constructor
  · intro hc
    obtain ⟨-, -, h2, -, -, -, h6, -⟩ := (t9_conds w).1 hc
    by_contra hn
    push_neg at hn
    have hm := mul_pos h2 h6
    rw [show 4 * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + 4*w - 1)^1 * (w^2 + 1)^6 *
        ((-8) * (w - 1)^1 * (w)^1 * (w + 1)^1 * (w^2 - 2*w - 1)^1 * (w^2 + w - 1)^1 * (w^2 + 1)^6) =
        32 * ((w - 1) * w * (w + 1) * (w^2 - 2*w - 1) * (w^2 + 1)^6)^2 * ((w^2 + 4*w - 1) * (1 - w - w^2)) by ring] at hm
    nlinarith [mul_nonneg (sq_nonneg ((w - 1) * w * (w + 1) * (w^2 - 2*w - 1) * (w^2 + 1)^6)) (neg_nonneg.2 hn)]
  · intro h
    rcases lt_or_gt_of_ne (show w^2 + 4*w - 1 ≠ 0 by rintro h0; rw [h0, zero_mul] at h; exact lt_irrefl 0 h) with hp | hp
    · exact t9_conds_of_B w hp (by nlinarith)
    · exact t9_conds_of_A w hp (by nlinarith)

theorem t9_convex {w : ℝ} (h1 : Real.sqrt 5 - 2 < w) (h2 : w < (Real.sqrt 5 - 1) / 2) :
    ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w) := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s5l : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  exact t9_conds_of_A w (by nlinarith) (by nlinarith)

theorem t2_convex_iff (a2 b1 b2 l : ℝ) :
    ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l) ↔
      0 < l ∧ l < 1 ∧ a2 < b2 ∧ 0 < (1 - l) * (a2 - b2 * (1 + 2 * b1)) + l * (b2 - a2 * (1 + 2 * b1)) ∧
      0 < (1 - l) * (a2 + b2 * (3 + 2 * b1)) + l * (a2 * (5 + 2 * b1) - b2) := by
  rw [t2_conds]
  constructor
  · rintro ⟨h0, -, h2, h3, -, -, h6, -, -, h9, -⟩
    have hl : 0 < l * (1 - l) := by
      have := mul_pos h3 h9
      nlinarith [sq_nonneg (2*a2*b1 + 3*a2 + b2), mul_nonneg (sq_nonneg (2*a2*b1 + 3*a2 + b2)) (sq_nonneg l)]
    have hl0 : 0 < l := by nlinarith
    have hl1 : l < 1 := by nlinarith
    refine ⟨hl0, hl1, ?_, by linear_combination h2, ?_⟩
    · nlinarith
    · exact pos_of_mul_pos' (show 0 < _ * (1 - l) by linear_combination h6) (sub_pos.2 hl1)
  · rintro ⟨hl0, hl1, h0', h2, h5⟩
    have hm := sub_pos.2 hl1
    have h0 : 0 < b2 - a2 := sub_pos.2 h0'
    have h1 : 0 < b2 - a2 * (1 + 2 * b1) := by
      nlinarith [mul_pos hl0 h0, mul_pos hm h0, mul_pos hl0 h2, mul_pos hl0 h5, mul_pos hm h2, mul_pos hm h5,
        mul_pos h0 h2, mul_pos h0 h5, mul_pos h2 h5]
    have h3 : 0 < b2 + a2 * (3 + 2 * b1) := by
      nlinarith [mul_pos hl0 h0, mul_pos hm h0, mul_pos hl0 h2, mul_pos hl0 h5, mul_pos hm h2, mul_pos hm h5,
        mul_pos h0 h2, mul_pos h0 h5, mul_pos h2 h5]
    have h7 : 0 < a2 + b2 * (3 + 2 * b1) := by
      nlinarith [mul_pos hl0 h0, mul_pos hm h0, mul_pos hl0 h2, mul_pos hl0 h5, mul_pos hm h2, mul_pos hm h5,
        mul_pos h0 h2, mul_pos h0 h5, mul_pos h2 h5]
    have h6 : 0 < b2 - a2 * (1 + 2 * b1) + l * (a2 * (5 + 2 * b1) - b2) := by
      nlinarith [mul_pos hl0 h0, mul_pos hm h0, mul_pos hl0 h2, mul_pos hl0 h5, mul_pos hm h2, mul_pos hm h5,
        mul_pos h0 h2, mul_pos h0 h5, mul_pos h2 h5]
    refine ⟨by nlinarith [mul_pos hl0 h0], by linear_combination h1, by linear_combination h2,
      by nlinarith [mul_pos hl0 h3], by nlinarith [mul_pos hl0 h0, mul_pos hl0 h5], by nlinarith [mul_pos hl0 h0],
      by nlinarith [mul_pos hm h5], by linear_combination h6, by nlinarith [mul_pos hl0 h3],
      by nlinarith [mul_pos hm h3], by nlinarith [mul_pos hm h7], by nlinarith [mul_pos hm h5],
      by linear_combination h2, by nlinarith [mul_pos hl0 h5], by nlinarith [mul_pos hm h3]⟩

end GoldbergRevisited
