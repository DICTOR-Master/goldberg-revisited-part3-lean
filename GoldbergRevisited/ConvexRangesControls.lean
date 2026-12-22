module

public import GoldbergRevisited.ConvexRanges
public import GoldbergRevisited.PentaStrip  -- lane import (scripts/chain_all.py)

@[expose] public section

/-!
# Negative controls for the exact convex ranges (`ConvexRanges`)

Each perturbed range of `checks/ConvexRangesControl.lean` is refuted here by one member, evaluated exactly:

* `t6_control_quarter`: type 6 at `t = 1/4` (in `0 < t < 1` but below `2 − √3`) is not convex;
* `t7_control_049`: type 7 at `t = 49/100` (below `1/2` but above `√(√5 − 2) ≈ 0.48587`) is not convex;
* `t8_control_one`: type 8 at `t = 1` is not convex;
* `t9_control_outside`: James's pentagon at `w = −3` (outside the family range) is convex, so convexity alone does not
  give the family range;
* `t9_control_endpoint`: at the end point `w = √5 − 2` it is not convex (degenerate);
* `t2_control_a2b2`: type 2 at `(a₂, b₁, b₂, l) = (1, −1/2, 0, 1/2)` meets every condition of `t2_convex_iff` except
  `a₂ < b₂` and is not convex;
* `t2_control_l1`: type 2 at `l = 1` is never convex.

With Claude (Anthropic).
-/

namespace GoldbergRevisited

theorem t6_control_quarter : ¬ ConvexPos5 (t6A (1/4)) (t6B (1/4)) (t6C (1/4)) (t6D (1/4)) (t6E (1/4)) := by
  rw [t6_convex_iff]
  rintro ⟨h, -⟩
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

theorem t7_control_049 : ¬ ConvexPos5 (t7A (49/100)) (t7B (49/100)) (t7C (49/100)) (t7D (49/100)) (t7E (49/100)) := by
  unfold ConvexPos5
  simp only [t7A, t7B, t7C, t7D, t7E, cr2, Prod.fst_sub, Prod.snd_sub]
  norm_num

theorem t8_control_one : ¬ ConvexPos5 (t8A 1) (t8B 1) (t8C 1) (t8D 1) (t8E 1) := by
  rw [t8_convex_iff]
  norm_num

theorem t9_control_outside : ConvexPos5 (t9P0A (-3)) (t9P0B (-3)) (t9P0C (-3)) (t9P0D (-3)) (t9P0E (-3)) ∧
    ¬ (0 < (-3 : ℝ) ^ 2 + 4 * (-3) - 1) := by
  refine ⟨(t9_convex_iff (-3)).2 (by norm_num), by norm_num⟩

theorem t9_control_endpoint : ¬ ConvexPos5 (t9P0A (Real.sqrt 5 - 2)) (t9P0B (Real.sqrt 5 - 2)) (t9P0C (Real.sqrt 5 - 2))
    (t9P0D (Real.sqrt 5 - 2)) (t9P0E (Real.sqrt 5 - 2)) := by
  rw [t9_convex_iff]
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : (Real.sqrt 5 - 2) ^ 2 + 4 * (Real.sqrt 5 - 2) - 1 = 0 := by nlinarith
  rw [h0, zero_mul]
  exact lt_irrefl 0

theorem t2_control_a2b2 : ¬ ConvexPos5 (t2A 1 (-1/2) 0 (1/2)) (t2B 1 (-1/2) 0 (1/2)) (t2C 1 (-1/2) 0 (1/2))
      (t2D 1 (-1/2) 0 (1/2)) (t2E 1 (-1/2) 0 (1/2)) ∧
    (0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 1 ∧ 0 < (1 - 1/2) * (1 - 0 * (1 + 2 * (-1/2))) + 1/2 * (0 - 1 * (1 + 2 * (-1/2 : ℝ))) ∧
    0 < (1 - 1/2) * (1 + 0 * (3 + 2 * (-1/2))) + 1/2 * (1 * (5 + 2 * (-1/2)) - (0 : ℝ)) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [t2_convex_iff]
  norm_num

theorem t2_control_l1 (a2 b1 b2 : ℝ) :
    ¬ ConvexPos5 (t2A a2 b1 b2 1) (t2B a2 b1 b2 1) (t2C a2 b1 b2 1) (t2D a2 b1 b2 1) (t2E a2 b1 b2 1) := by
  rw [t2_convex_iff]
  rintro ⟨-, h, -⟩
  exact lt_irrefl 1 h

end GoldbergRevisited
