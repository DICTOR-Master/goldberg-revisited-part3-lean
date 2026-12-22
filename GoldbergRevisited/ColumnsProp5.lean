module

public import GoldbergRevisited.ColumnsTypes
public import GoldbergRevisited.Hepta7Vp53  -- lane import (scripts/chain_all.py)

@[expose] public section

/-! The inclined prisms of Proposition 5 (Goldberg Revisited Part III, Version 2 of the paper, Section 4.8), by columns
(20 Dec 2026).

Proposition 5(b) of the paper: "P′ of another type, for one lean (and its mirror image): 7-III at e = 1/φ and 1/φ²,
type 5; 7-IV at (b1, b2) = (6/13, −4/13) and its mirror (7/13, −4/13), type 5; 7-V at (c1, c) = (5/4, −3/4), type 4;
7-V at ((7 + √5)/8, −(3 + √5)/8), type 3." (The paper's c is the second parameter of the Lean pentagon divided by √3.)

Each theorem here gives the member, the lateral vector `v = t (e₁, e₂, h)` (every `t > 0`, so every height), and proves
that the prism over the member with that lateral vector fills space, by Proposition 3 (`columns_fillsSpace_of_affine`):
an affine map `p ↦ M p + t₀` takes the corners of the member onto the corners of a pentagon of the named type in the
normal form of this entry (which tiles the plane, `ColumnsTypes`), and `Mᵀ M = μ (I − e eᵀ / |v|²)`, so `M P` is similar
to the projection of `P` along `v`. The leans are those of the paper (the squeeze `S = [[1, q], [q, r]]` there, after
the scaling of the second coordinate by 1/√3 for types 3 and 5, has the same ratio of eigenvalues, `cos θ`, and the
same axis); the numbers were found by exact computer algebra (study scripts) and every identity is proved here.
`prop5c_7II_example` is the example of Proposition 5(c). With Claude (Anthropic). -/

namespace GoldbergRevisited

open Set


/-- **Proposition 5(b), 7-V to type 4**: the prism over the type-5 pentagon `(c₁, c₂) = (5/4, −3√3/4)` with lateral vector `t (√3, −1, √2)` (`cos θ = 1/√3`) fills space: the squeezed pentagon is the type-4 pentagon `(b₁, b₂) = (7/13, −4/13)` -/
theorem prop5b_7V_type4 {t : ℝ} (ht : 0 < t) :
    FillsSpace (inclPrism (t5S (5/4) (-(3*sq3/4))) ((sq3) * t) ((-1) * t) ((Real.sqrt 2) * t)) := by
  obtain ⟨s2, h2d⟩ : ∃ x : ℝ, x = Real.sqrt 2 := ⟨_, rfl⟩
  rw [← h2d]
  have h2 : s2 * s2 = 2 := by rw [h2d]; exact Real.mul_self_sqrt (by norm_num)
  have h2p : 0 < s2 := by rw [h2d]; exact Real.sqrt_pos.mpr (by norm_num)
  have h2lo : (1414/1000 : ℝ) < s2 := by nlinarith [h2, h2p]
  have h2hi : s2 < (1415/1000 : ℝ) := by nlinarith [h2, h2p]
  have h3 : sq3 * sq3 = 3 := sq3_mul
  have h3p : 0 < sq3 := sq3_pos
  have h3lo : (1732/1000 : ℝ) < sq3 := by nlinarith [h3, h3p]
  have h3hi : sq3 < (1733/1000 : ℝ) := by nlinarith [h3, h3p]
  have hT : TilesPlane (toPl '' convexHull ℝ (t4S (7/13) (-4/13))) :=
    t4_tilesPlane (by norm_num)
      (by norm_num)
      (by norm_num)
  refine columns_fillsSpace_of_affine (T := t4S (7/13) (-4/13)) (μ := 8/13)
    (m11 := -6/13) (m12 := 2*sq3/39) (m21 := -4/13) (m22 := -(16*sq3/39)) (t1 := 1) (t2 := 0)
    (by simp [t5S]) (by nlinarith [ht, mul_pos h2p ht, mul_pos (sub_pos.mpr h2lo) ht, mul_pos h3p ht, mul_pos (sub_pos.mpr h3lo) ht]) (by norm_num) ?_ ?_ ?_ ?_ hT
  · linear_combination (-4*t^2/13) * h2 + (4*t^2/13) * h3
  · linear_combination (4*sq3*t^2/39) * h2 + (4*sq3*t^2/39) * h3
  · linear_combination (20*sq3^2*t^2/117 - 8*t^2/13) * h2 + (20*sq3^2*t^2/117 + 16*t^2/39) * h3
  · refine image5_perm _ (1, 0) ((-4/13) + 1, 1 - (7/13)) (-(-4/13), (7/13)) (0, 0) ((7/13), (-4/13)) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (-1/39) * h3
      · linear_combination (8/39) * h3
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (-1/26) * h3
      · linear_combination (4/13) * h3
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (-31/156) * h3
      · linear_combination (7/78) * h3
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · unfold t4S; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- **Proposition 5(b), 7-V to type 3**: the prism over the type-5 pentagon `(c₁, c₂) = ((7 + √5)/8, −√3 (3 + √5)/8)` with lateral vector `t (2√3, −2, √2)` (`cos θ = 1/3`) fills space: the squeezed pentagon is the type-3 pentagon `e = (√5 − 1)/2 = 1/φ` -/
theorem prop5b_7V_type3 {t : ℝ} (ht : 0 < t) :
    FillsSpace (inclPrism (t5S ((7+Real.sqrt 5)/8) (-(sq3*(3+Real.sqrt 5)/8))) ((2*sq3) * t) ((-2) * t) ((Real.sqrt 2) * t)) := by
  obtain ⟨s2, h2d⟩ : ∃ x : ℝ, x = Real.sqrt 2 := ⟨_, rfl⟩
  rw [← h2d]
  have h2 : s2 * s2 = 2 := by rw [h2d]; exact Real.mul_self_sqrt (by norm_num)
  have h2p : 0 < s2 := by rw [h2d]; exact Real.sqrt_pos.mpr (by norm_num)
  have h2lo : (1414/1000 : ℝ) < s2 := by nlinarith [h2, h2p]
  have h2hi : s2 < (1415/1000 : ℝ) := by nlinarith [h2, h2p]
  have h3 : sq3 * sq3 = 3 := sq3_mul
  have h3p : 0 < sq3 := sq3_pos
  have h3lo : (1732/1000 : ℝ) < sq3 := by nlinarith [h3, h3p]
  have h3hi : sq3 < (1733/1000 : ℝ) := by nlinarith [h3, h3p]
  obtain ⟨s5, h5d⟩ : ∃ x : ℝ, x = Real.sqrt 5 := ⟨_, rfl⟩
  rw [← h5d]
  have h5 : s5 * s5 = 5 := by rw [h5d]; exact Real.mul_self_sqrt (by norm_num)
  have h5p : 0 < s5 := by rw [h5d]; exact Real.sqrt_pos.mpr (by norm_num)
  have h5lo : (2236/1000 : ℝ) < s5 := by nlinarith [h5, h5p]
  have h5hi : s5 < (2237/1000 : ℝ) := by nlinarith [h5, h5p]
  have hT : TilesPlane (toPl '' convexHull ℝ (t3S ((s5-1)/2))) :=
    t3_tilesPlane (by
      have hr : ((s5-1)/2) = s5/2 - 1/2 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h5, h5p, h5lo, h5hi])
      (by
      have hr : 1 - ((s5-1)/2) = 3/2 - s5/2 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h5, h5p, h5lo, h5hi])
  refine columns_fillsSpace_of_affine (T := t3S ((s5-1)/2)) (μ := 9-3*s5)
    (m11 := (1+s5)/4) (m12 := sq3*(11-s5)/12) (m21 := -(sq3*(3-s5)/4)) (m22 := (3*s5-5)/4) (t1 := 0) (t2 := 0)
    (by simp [t5S]) (by nlinarith [ht, mul_pos h2p ht, mul_pos (sub_pos.mpr h2lo) ht, mul_pos h3p ht, mul_pos (sub_pos.mpr h3lo) ht, mul_pos h5p ht, mul_pos (sub_pos.mpr h5lo) ht]) (by
      have hr : 9-3*s5 = 9 - 3*s5 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h5, h5p, h5lo, h5hi]) ?_ ?_ ?_ ?_ hT
  · linear_combination (sq3^2*s5^2*t^2/16 - 3*sq3^2*s5*t^2/8 + 9*sq3^2*t^2/16 + s5^2*t^2/16 + 25*s5*t^2/8 - 143*t^2/16) * h2 + (sq3^2*s5^2*t^2/4 - 3*sq3^2*s5*t^2/2 + 9*sq3^2*t^2/4 + 11*s5^2*t^2/8 - 25*s5*t^2/4 + 83*t^2/8) * h3 + (9*t^2/2) * h5
  · linear_combination (sq3*s5^2*t^2/6 - 2*sq3*s5*t^2/3 + 7*sq3*t^2/6) * h2 + (2*sq3*s5^2*t^2/3 - 8*sq3*s5*t^2/3 + 14*sq3*t^2/3) * h3 + (3*sq3*t^2) * h5
  · linear_combination (sq3^2*s5^2*t^2/144 - 11*sq3^2*s5*t^2/72 + 121*sq3^2*t^2/144 + 9*s5^2*t^2/16 + 9*s5*t^2/8 - 119*t^2/16) * h2 + (sq3^2*s5^2*t^2/36 - 11*sq3^2*s5*t^2/18 + 121*sq3^2*t^2/36 + 19*s5^2*t^2/8 + 7*s5*t^2/4 - 117*t^2/8) * h3 + (21*t^2/2) * h5
  · refine image5_perm _ (0, 0) (((s5-1)/2)/2 - 1, -sq3*((s5-1)/2)/2) (-1/2, -sq3/2) (1/2, -sq3/2) (((s5-1)/2)/2 + 1/2, sq3*((s5-1)/2)/2 - sq3/2) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (s5/24 - 11/24) * h3
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (s5^2/96 - s5/12 - 11/32) * h3 + (1/16) * h5
      · linear_combination (-sq3/16) * h5
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (5*s5^2/192 - s5/24 - 13/192) * h3 + (1/8) * h5
      · linear_combination (sq3*s5^2/64 - 9*sq3/64) * h3
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · rfl

/-- **Proposition 5(b), 7-IV to type 5**: the prism over the type-4 pentagon `(b₁, b₂) = (6/13, −4/13)` with lateral vector `t (1, −5, √13)` (`cos θ = 1/√3`) fills space: the squeezed pentagon is the type-5 pentagon `(c₁, c₂) = (5/4, −3√3/4)` -/
theorem prop5b_7IV_type5 {t : ℝ} (ht : 0 < t) :
    FillsSpace (inclPrism (t4S (6/13) (-4/13)) ((1) * t) ((-5) * t) ((Real.sqrt 13) * t)) := by
  obtain ⟨s13, h13d⟩ : ∃ x : ℝ, x = Real.sqrt 13 := ⟨_, rfl⟩
  rw [← h13d]
  have h13 : s13 * s13 = 13 := by rw [h13d]; exact Real.mul_self_sqrt (by norm_num)
  have h13p : 0 < s13 := by rw [h13d]; exact Real.sqrt_pos.mpr (by norm_num)
  have h13lo : (3605/1000 : ℝ) < s13 := by nlinarith [h13, h13p]
  have h13hi : s13 < (3606/1000 : ℝ) := by nlinarith [h13, h13p]
  have h3 : sq3 * sq3 = 3 := sq3_mul
  have h3p : 0 < sq3 := sq3_pos
  have h3lo : (1732/1000 : ℝ) < sq3 := by nlinarith [h3, h3p]
  have h3hi : sq3 < (1733/1000 : ℝ) := by nlinarith [h3, h3p]
  have hT : TilesPlane (toPl '' convexHull ℝ (t5S (5/4) (-(3*sq3/4)))) :=
    t5_tilesPlane (by
      have hr : sq3 * (5/4) + (-(3*sq3/4)) = sq3/2 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h3, h3p, h3lo, h3hi])
      (by
      have hr : -(sq3 * (5/4) + 3 * (-(3*sq3/4))) = sq3 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h3, h3p, h3lo, h3hi])
      (by
      have hr : sq3 * ((5/4) ^ 2 - (5/4) + (-(3*sq3/4)) ^ 2) + (-(3*sq3/4)) = 5*sq3/4 := by linear_combination (9*sq3/16) * h3
      nlinarith [hr, h3, h3p, h3lo, h3hi])
  refine columns_fillsSpace_of_affine (T := t5S (5/4) (-(3*sq3/4))) (μ := 39/8)
    (m11 := 2) (m12 := -1/4) (m21 := -(sq3/2)) (m22 := -(3*sq3/4)) (t1 := 0) (t2 := 0)
    (by simp [t4S]) (by nlinarith [ht, mul_pos h13p ht, mul_pos (sub_pos.mpr h13lo) ht, mul_pos h3p ht, mul_pos (sub_pos.mpr h3lo) ht]) (by norm_num) ?_ ?_ ?_ ?_ hT
  · linear_combination (sq3^2*t^2/4 - 7*t^2/8) * h13 + (39*t^2/4) * h3
  · linear_combination (3*sq3^2*t^2/8 - t^2/2) * h13 + (117*t^2/8) * h3
  · linear_combination (9*sq3^2*t^2/16 - 77*t^2/16) * h13 + (351*t^2/16) * h3
  · refine image5_perm _ (0, 0) (1, 0) (3*(5/4)/2 - sq3*(-(3*sq3/4))/2 - 1, sq3*(5/4)/2 + 3*(-(3*sq3/4))/2) ((5/4), (-(3*sq3/4))) (1/2, -sq3/2) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (-3/8) * h3
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · unfold t5S; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- **Proposition 5(b), 7-IV to type 5, the mirror member**: the prism over the type-4 pentagon `(b₁, b₂) = (7/13, −4/13)` with lateral vector `t (1, 5, √13)` fills space -/
theorem prop5b_7IV_type5_mirror {t : ℝ} (ht : 0 < t) :
    FillsSpace (inclPrism (t4S (7/13) (-4/13)) ((1) * t) ((5) * t) ((Real.sqrt 13) * t)) := by
  obtain ⟨s13, h13d⟩ : ∃ x : ℝ, x = Real.sqrt 13 := ⟨_, rfl⟩
  rw [← h13d]
  have h13 : s13 * s13 = 13 := by rw [h13d]; exact Real.mul_self_sqrt (by norm_num)
  have h13p : 0 < s13 := by rw [h13d]; exact Real.sqrt_pos.mpr (by norm_num)
  have h13lo : (3605/1000 : ℝ) < s13 := by nlinarith [h13, h13p]
  have h13hi : s13 < (3606/1000 : ℝ) := by nlinarith [h13, h13p]
  have h3 : sq3 * sq3 = 3 := sq3_mul
  have h3p : 0 < sq3 := sq3_pos
  have h3lo : (1732/1000 : ℝ) < sq3 := by nlinarith [h3, h3p]
  have h3hi : sq3 < (1733/1000 : ℝ) := by nlinarith [h3, h3p]
  have hT : TilesPlane (toPl '' convexHull ℝ (t5S (5/4) (-(3*sq3/4)))) :=
    t5_tilesPlane (by
      have hr : sq3 * (5/4) + (-(3*sq3/4)) = sq3/2 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h3, h3p, h3lo, h3hi])
      (by
      have hr : -(sq3 * (5/4) + 3 * (-(3*sq3/4))) = sq3 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h3, h3p, h3lo, h3hi])
      (by
      have hr : sq3 * ((5/4) ^ 2 - (5/4) + (-(3*sq3/4)) ^ 2) + (-(3*sq3/4)) = 5*sq3/4 := by linear_combination (9*sq3/16) * h3
      nlinarith [hr, h3, h3p, h3lo, h3hi])
  refine columns_fillsSpace_of_affine (T := t5S (5/4) (-(3*sq3/4))) (μ := 39/8)
    (m11 := -2) (m12 := -1/4) (m21 := sq3/2) (m22 := -(3*sq3/4)) (t1 := 2) (t2 := -(sq3/2))
    (by simp [t4S]) (by nlinarith [ht, mul_pos h13p ht, mul_pos (sub_pos.mpr h13lo) ht, mul_pos h3p ht, mul_pos (sub_pos.mpr h3lo) ht]) (by norm_num) ?_ ?_ ?_ ?_ hT
  · linear_combination (sq3^2*t^2/4 - 7*t^2/8) * h13 + (39*t^2/4) * h3
  · linear_combination (-3*sq3^2*t^2/8 + t^2/2) * h13 + (-117*t^2/8) * h3
  · linear_combination (9*sq3^2*t^2/16 - 77*t^2/16) * h13 + (351*t^2/16) * h3
  · refine image5_perm _ (3*(5/4)/2 - sq3*(-(3*sq3/4))/2 - 1, sq3*(5/4)/2 + 3*(-(3*sq3/4))/2) (1, 0) (0, 0) (1/2, -sq3/2) ((5/4), (-(3*sq3/4))) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (-3/8) * h3
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · unfold t5S; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- **Proposition 5(b), 7-III to type 5, `e = 1/φ²`**: the prism over the type-3 pentagon `e = (3 − √5)/2` with lateral vector `t (2√3, 4 − 2√5, √5 − 1)` (`cos θ = 1/3`) fills space: the squeezed pentagon is the type-5 pentagon `(c₁, c₂) = ((7 + √5)/8, −√3 (3 + √5)/8)` -/
theorem prop5b_7III_type5 {t : ℝ} (ht : 0 < t) :
    FillsSpace (inclPrism (t3S ((3-Real.sqrt 5)/2)) ((2*sq3) * t) ((4-2*Real.sqrt 5) * t) ((Real.sqrt 5-1) * t)) := by
  have h3 : sq3 * sq3 = 3 := sq3_mul
  have h3p : 0 < sq3 := sq3_pos
  have h3lo : (1732/1000 : ℝ) < sq3 := by nlinarith [h3, h3p]
  have h3hi : sq3 < (1733/1000 : ℝ) := by nlinarith [h3, h3p]
  obtain ⟨s5, h5d⟩ : ∃ x : ℝ, x = Real.sqrt 5 := ⟨_, rfl⟩
  rw [← h5d]
  have h5 : s5 * s5 = 5 := by rw [h5d]; exact Real.mul_self_sqrt (by norm_num)
  have h5p : 0 < s5 := by rw [h5d]; exact Real.sqrt_pos.mpr (by norm_num)
  have h5lo : (2236/1000 : ℝ) < s5 := by nlinarith [h5, h5p]
  have h5hi : s5 < (2237/1000 : ℝ) := by nlinarith [h5, h5p]
  have hT : TilesPlane (toPl '' convexHull ℝ (t5S ((7+s5)/8) (-(sq3*(3+s5)/8)))) :=
    t5_tilesPlane (by
      have hr : sq3 * ((7+s5)/8) + (-(sq3*(3+s5)/8)) = sq3/2 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h3, h3p, h3lo, h3hi, h5, h5p, h5lo, h5hi, mul_pos h3p h5p, mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5lo), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5lo)])
      (by
      have hr : -(sq3 * ((7+s5)/8) + 3 * (-(sq3*(3+s5)/8))) = sq3*s5/4 + sq3/4 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h3, h3p, h3lo, h3hi, h5, h5p, h5lo, h5hi, mul_pos h3p h5p, mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5lo), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5lo)])
      (by
      have hr : sq3 * (((7+s5)/8) ^ 2 - ((7+s5)/8) + (-(sq3*(3+s5)/8)) ^ 2) + (-(sq3*(3+s5)/8)) = sq3*s5/4 + sq3/4 := by linear_combination (sq3*s5^2/64 + 3*sq3*s5/32 + 9*sq3/64) * h3 + (sq3/16) * h5
      nlinarith [hr, h3, h3p, h3lo, h3hi, h5, h5p, h5lo, h5hi, mul_pos h3p h5p, mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5lo), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5lo)])
  refine columns_fillsSpace_of_affine (T := t5S ((7+s5)/8) (-(sq3*(3+s5)/8))) (μ := (9+3*s5)/4)
    (m11 := -(s5/4)) (m12 := -(7*sq3/12) - sq3*s5/6) (m21 := -(sq3/4)) (m22 := 1/2 + s5/4) (t1 := 0) (t2 := 0)
    (by simp [t3S]) (by nlinarith [ht, mul_pos h3p ht, mul_pos (sub_pos.mpr h3lo) ht, mul_pos h5p ht, mul_pos (sub_pos.mpr h5lo) ht]) (by
      have hr : (9+3*s5)/4 = 3*s5/4 + 9/4 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h5, h5p, h5lo, h5hi]) ?_ ?_ ?_ ?_ hT
  · linear_combination (sq3^2*t^2/4 + 9*s5^2*t^2/16 - 9*s5*t^2/8 + 29*t^2/16) * h3 + (5*s5^2*t^2/16 - 39*s5*t^2/8 + 105*t^2/16) * h5
  · linear_combination (sq3*s5^2*t^2/6 + sq3*s5*t^2/3 - sq3*t^2/2) * h3 + (5*sq3*s5^2*t^2/24 - sq3*s5*t^2/3 - 23*sq3*t^2/8) * h5
  · linear_combination (sq3^2*s5^2*t^2/9 + 7*sq3^2*s5*t^2/9 + 49*sq3^2*t^2/36 + 5*s5^4*t^2/36 + 17*s5^3*t^2/36 - 107*s5^2*t^2/144 - 179*s5*t^2/72 + 269*t^2/144) * h3 + (35*s5^2*t^2/48 + 19*s5*t^2/24 - 73*t^2/48) * h5
  · refine image5_perm _ (0, 0) (1, 0) (3*((7+s5)/8)/2 - sq3*(-(sq3*(3+s5)/8))/2 - 1, sq3*((7+s5)/8)/2 + 3*(-(sq3*(3+s5)/8))/2) (((7+s5)/8), (-(sq3*(3+s5)/8))) (1/2, -sq3/2) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (-s5^2/24 - s5/48 + 7/16) * h3 + (-1/16) * h5
      · linear_combination (sq3/16) * h5
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (s5/48 + 5/48) * h3
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (s5/12 + 7/24) * h3
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (s5^2/24 + 5*s5/48 - 7/48) * h3 + (3/16) * h5
      · linear_combination (-sq3/16) * h5
    · unfold t5S; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

/-- **Proposition 5(b), 7-III to type 5, `e = 1/φ`**: the prism over the type-3 pentagon `e = (√5 − 1)/2` with lateral vector `t (2√3, 2√5 − 4, √5 − 1)` fills space (the mirror of `prop5b_7III_type5`) -/
theorem prop5b_7III_type5_mirror {t : ℝ} (ht : 0 < t) :
    FillsSpace (inclPrism (t3S ((Real.sqrt 5-1)/2)) ((2*sq3) * t) ((2*Real.sqrt 5-4) * t) ((Real.sqrt 5-1) * t)) := by
  have h3 : sq3 * sq3 = 3 := sq3_mul
  have h3p : 0 < sq3 := sq3_pos
  have h3lo : (1732/1000 : ℝ) < sq3 := by nlinarith [h3, h3p]
  have h3hi : sq3 < (1733/1000 : ℝ) := by nlinarith [h3, h3p]
  obtain ⟨s5, h5d⟩ : ∃ x : ℝ, x = Real.sqrt 5 := ⟨_, rfl⟩
  rw [← h5d]
  have h5 : s5 * s5 = 5 := by rw [h5d]; exact Real.mul_self_sqrt (by norm_num)
  have h5p : 0 < s5 := by rw [h5d]; exact Real.sqrt_pos.mpr (by norm_num)
  have h5lo : (2236/1000 : ℝ) < s5 := by nlinarith [h5, h5p]
  have h5hi : s5 < (2237/1000 : ℝ) := by nlinarith [h5, h5p]
  have hT : TilesPlane (toPl '' convexHull ℝ (t5S ((7+s5)/8) (-(sq3*(3+s5)/8)))) :=
    t5_tilesPlane (by
      have hr : sq3 * ((7+s5)/8) + (-(sq3*(3+s5)/8)) = sq3/2 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h3, h3p, h3lo, h3hi, h5, h5p, h5lo, h5hi, mul_pos h3p h5p, mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5lo), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5lo)])
      (by
      have hr : -(sq3 * ((7+s5)/8) + 3 * (-(sq3*(3+s5)/8))) = sq3*s5/4 + sq3/4 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h3, h3p, h3lo, h3hi, h5, h5p, h5lo, h5hi, mul_pos h3p h5p, mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5lo), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5lo)])
      (by
      have hr : sq3 * (((7+s5)/8) ^ 2 - ((7+s5)/8) + (-(sq3*(3+s5)/8)) ^ 2) + (-(sq3*(3+s5)/8)) = sq3*s5/4 + sq3/4 := by linear_combination (sq3*s5^2/64 + 3*sq3*s5/32 + 9*sq3/64) * h3 + (sq3/16) * h5
      nlinarith [hr, h3, h3p, h3lo, h3hi, h5, h5p, h5lo, h5hi, mul_pos h3p h5p, mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5lo), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3lo) (sub_pos.mpr h5hi), mul_pos (sub_pos.mpr h3hi) (sub_pos.mpr h5lo)])
  refine columns_fillsSpace_of_affine (T := t5S ((7+s5)/8) (-(sq3*(3+s5)/8))) (μ := (9+3*s5)/4)
    (m11 := s5/4) (m12 := -(7*sq3/12) - sq3*s5/6) (m21 := sq3/4) (m22 := 1/2 + s5/4) (t1 := 0) (t2 := 0)
    (by simp [t3S]) (by nlinarith [ht, mul_pos h3p ht, mul_pos (sub_pos.mpr h3lo) ht, mul_pos h5p ht, mul_pos (sub_pos.mpr h5lo) ht]) (by
      have hr : (9+3*s5)/4 = 3*s5/4 + 9/4 := by linear_combination (0 : ℝ) * sq3_mul
      nlinarith [hr, h5, h5p, h5lo, h5hi]) ?_ ?_ ?_ ?_ hT
  · linear_combination (sq3^2*t^2/4 + 9*s5^2*t^2/16 - 9*s5*t^2/8 + 29*t^2/16) * h3 + (5*s5^2*t^2/16 - 39*s5*t^2/8 + 105*t^2/16) * h5
  · linear_combination (-sq3*s5^2*t^2/6 - sq3*s5*t^2/3 + sq3*t^2/2) * h3 + (-5*sq3*s5^2*t^2/24 + sq3*s5*t^2/3 + 23*sq3*t^2/8) * h5
  · linear_combination (sq3^2*s5^2*t^2/9 + 7*sq3^2*s5*t^2/9 + 49*sq3^2*t^2/36 + 5*s5^4*t^2/36 + 17*s5^3*t^2/36 - 107*s5^2*t^2/144 - 179*s5*t^2/72 + 269*t^2/144) * h3 + (35*s5^2*t^2/48 + 19*s5*t^2/24 - 73*t^2/48) * h5
  · refine image5_perm _ (0, 0) (1/2, -sq3/2) (((7+s5)/8), (-(sq3*(3+s5)/8))) (3*((7+s5)/8)/2 - sq3*(-(sq3*(3+s5)/8))/2 - 1, sq3*((7+s5)/8)/2 + 3*(-(sq3*(3+s5)/8))/2) (1, 0) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (s5^2/24 + 5*s5/48 - 7/48) * h3 + (3/16) * h5
      · linear_combination (-sq3/16) * h5
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (s5/12 + 7/24) * h3
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (s5/48 + 5/48) * h3
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> dsimp only
      · linear_combination (-s5^2/24 - s5/48 + 7/16) * h3 + (-1/16) * h5
      · linear_combination (sq3/16) * h5
    · rfl

/-- **Proposition 5(c), the example**: the type-2 pentagon `(a₂, b₁, b₂, l) = (1/3, −3/5, 1, 2/3)` leaning off its glide axes. An affine map (the squeeze `q = 1/2`, `r = 3/8 + √305/40` of the paper followed by a similarity) takes it onto the type-2 pentagon `(1/8 − √305/72, −22/27, −13/24 + 13√305/216, 1/4)` in normal form (the corners in another order); `K = Mᵀ M`, and the lateral vector is the one of `columns_fillsSpace_of_affine_image`, any positive multiple -/
theorem prop5c_7II_example {s : ℝ} (hs : 0 < s) :
    FillsSpace (inclPrism (t2S (1/3) (-3/5) (1) (2/3))
      (s * (topEig (625/288 - 25*Real.sqrt 305/288) (535/576 - 5*Real.sqrt 305/192) (235/384 - Real.sqrt 305/128) - (625/288 - 25*Real.sqrt 305/288))) (s * (-(535/576 - 5*Real.sqrt 305/192)))
      (s * Real.sqrt ((topEig (625/288 - 25*Real.sqrt 305/288) (535/576 - 5*Real.sqrt 305/192) (235/384 - Real.sqrt 305/128) - (625/288 - 25*Real.sqrt 305/288)) * ((625/288 - 25*Real.sqrt 305/288) + (235/384 - Real.sqrt 305/128) - topEig (625/288 - 25*Real.sqrt 305/288) (535/576 - 5*Real.sqrt 305/192) (235/384 - Real.sqrt 305/128))))) := by
  obtain ⟨s305, h305d⟩ : ∃ x : ℝ, x = Real.sqrt 305 := ⟨_, rfl⟩
  rw [← h305d]
  have h305 : s305 * s305 = 305 := by rw [h305d]; exact Real.mul_self_sqrt (by norm_num)
  have h305p : 0 < s305 := by rw [h305d]; exact Real.sqrt_pos.mpr (by norm_num)
  have h305lo : (17464249/1000000 : ℝ) < s305 := by nlinarith [h305, h305p]
  have h305hi : s305 < (17464250/1000000 : ℝ) := by nlinarith [h305, h305p]
  have hc : ConvexPos5 (t2A (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) (t2B (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) (t2C (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) (t2D (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) (t2E (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) := by
    unfold ConvexPos5
    simp only [t2A, t2B, t2C, t2D, t2E, cr2, Prod.fst_sub, Prod.snd_sub]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [h305, h305p, h305lo, h305hi]
  have hT : TilesPlane (toPl '' convexHull ℝ (t2S (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4))) :=
    t2_tilesPlane (by norm_num) (by norm_num) hc
  refine columns_fillsSpace_of_affine_image (T := t2S (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4))
    (m11 := 5/9) (m12 := 2/3) (m21 := 5/8 - 5*s305/72) (m22 := 3/16 - s305/48) (t1 := -1/3) (t2 := 5/16 - 5*s305/144)
    (by simp [t2S]) (ne_of_gt (by nlinarith [h305, h305p, h305lo, h305hi])) ?_ ?_ ?_ (Or.inl (ne_of_gt (by nlinarith [h305, h305p, h305lo, h305hi]))) ?_ hT hs
  · linear_combination (-25/5184) * h305
  · linear_combination (-5/3456) * h305
  · linear_combination (-1/2304) * h305
  · refine image5_perm _ (t2E (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) (t2A (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) (t2B (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) (t2C (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) (t2D (1/8 - s305/72) (-22/27) (-13/24 + 13*s305/216) (1/4)) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Prod.ext ?_ ?_ <;> simp only [t2A, t2B, t2C, t2D, t2E]
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> simp only [t2A, t2B, t2C, t2D, t2E]
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> simp only [t2A, t2B, t2C, t2D, t2E]
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> simp only [t2A, t2B, t2C, t2D, t2E]
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · refine Prod.ext ?_ ?_ <;> simp only [t2A, t2B, t2C, t2D, t2E]
      · linear_combination (0 : ℝ) * sq3_mul
      · linear_combination (0 : ℝ) * sq3_mul
    · unfold t2S; ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto

end GoldbergRevisited
