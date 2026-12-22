module

public import GoldbergRevisited.Hepta7IIi
public import GoldbergRevisited.PrismVolume  -- lane import (scripts/chain_all.py)

@[expose] public section

/-! Columns: an inclined prism fills space when its squeezed base tiles the plane (Goldberg Revisited Part III,
Version 2 of the paper, Section 4.8, Proposition 3; 20 Dec 2026).

The paper: "Let Π be the prism over a convex pentagon P in the plane z = 0 with lateral vector v = (e, h), h > 0, and
let P′ be the projection of P along v onto the plane normal to v. P′ is P squeezed by the factor cos θ along the
direction of e, where θ is the angle between v and the vertical; up to similarity, every affine image of P is a P′ for
some lean. **Proposition 3 (columns; Goldberg's prismatic fibres).** If P′ tiles the plane, Π fills space."

Here:
* `TilesPlane Q` is the plane analogue of `FillsSpace`: countably many isometric copies of the convex body `Q` cover the
  plane, with pairwise disjoint interiors, locally finite.
* `inclPrism S e₁ e₂ h` is the prism over the polygon with corner set `S` (in the plane `z = 0`) with lateral vector
  `(e₁, e₂, h)`.
* `squeeze e₁ e₂ h` is the squeeze of the paper: `p ↦ p − (p · e) e / (N (N + h))`, `N = |v|`, which multiplies the
  component of `p` along `e` by `cos θ = h / N` and keeps the component across it.
* `columns_fillsSpace` is Proposition 3 with the squeeze; `columns_fillsSpace_of_frame` is the same for the projection
  of `P` along `v` written in any orthonormal frame of the plane normal to `v` (a matrix `M` with
  `Mᵀ M = I − e eᵀ / |v|²`); `columns_fillsSpace_similar` allows a similar copy of `P′` (`Mᵀ M = μ (I − e eᵀ / |v|²)`).
  The statements hold for every finite corner set `S` (every convex polygon), not only pentagons.
* `tilesPlane_of_rightPrism` goes the other way for a tiling of space by right prisms whose motions keep the vertical
  direction and the heights up to a shift: a generic horizontal slice is a tiling of the plane by the base.

With Claude (Anthropic). -/

namespace GoldbergRevisited

open Set

/-! ## The plane and its tilings -/

/-- the Euclidean plane -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- a convex body in the plane: compact, convex, with non-empty interior -/
def IsConvexBody2 (Q : Set Plane) : Prop :=
  IsCompact Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty

/-- the copies `g i '' Q` tile the plane (the plane analogue of `IsTiling`) -/
def IsTiling2 {ι : Type} (Q : Set Plane) (g : ι → Plane ≃ᵃⁱ[ℝ] Plane) : Prop :=
  IsConvexBody2 Q ∧ Countable ι ∧ (⋃ i, g i '' Q) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' Q)) (interior (g j '' Q))) ∧
    ∀ B : Set Plane, Bornology.IsBounded B → {i | (g i '' Q ∩ B).Nonempty}.Finite

/-- **`Q` tiles the plane**: by isometric copies (reflections allowed) -/
def TilesPlane (Q : Set Plane) : Prop :=
  ∃ (ι : Type) (g : ι → Plane ≃ᵃⁱ[ℝ] Plane), IsTiling2 Q g

/-! ## Horizontal part and height -/

/-- the horizontal part of a point of space -/
noncomputable def hor (w : Space) : Plane := !₂[w 0, w 1]

/-- the point over `p` at height `z` -/
noncomputable def up (p : Plane) (z : ℝ) : Space := !₂[p 0, p 1, z]

@[simp] theorem hor_zero (w : Space) : hor w 0 = w 0 := by simp [hor]
@[simp] theorem hor_one (w : Space) : hor w 1 = w 1 := by simp [hor]
@[simp] theorem up_zero (p : Plane) (z : ℝ) : up p z 0 = p 0 := by simp [up]
@[simp] theorem up_one (p : Plane) (z : ℝ) : up p z 1 = p 1 := by simp [up]
@[simp] theorem up_two (p : Plane) (z : ℝ) : up p z 2 = z := by simp [up]

@[simp] theorem hor_up (p : Plane) (z : ℝ) : hor (up p z) = p := by
  ext i; fin_cases i <;> simp [hor, up]

@[simp] theorem up_hor (w : Space) : up (hor w) (w 2) = w := by
  ext i; fin_cases i <;> simp [hor, up]

theorem up_hor_of {w : Space} {p : Plane} {z : ℝ} (h1 : hor w = p) (h2 : w 2 = z) : w = up p z := by
  rw [← h1, ← h2, up_hor]

theorem dsq3 (x y : Space) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

theorem dsq2 (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem le_of_sq_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  have := Real.abs_le_sqrt h
  rwa [abs_of_nonneg ha, Real.sqrt_sq hb] at this

theorem abs_le_of_sq' {t b : ℝ} (hb : 0 ≤ b) (h : t ^ 2 ≤ b ^ 2) : |t| ≤ b := by
  have := Real.abs_le_sqrt h
  rwa [Real.sqrt_sq hb] at this

theorem eq_of_sq_eq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b :=
  le_antisymm (le_of_sq_le' ha hb h.le) (le_of_sq_le' hb ha h.ge)

theorem dist_hor_sq (x y : Space) : dist x y ^ 2 = dist (hor x) (hor y) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dsq3, dsq2]; simp

theorem dist_up_sq (p q : Plane) (z z' : ℝ) : dist (up p z) (up q z') ^ 2 = dist p q ^ 2 + (z - z') ^ 2 := by
  rw [dsq3, dsq2]; simp

theorem dist_hor_le (x y : Space) : dist (hor x) (hor y) ≤ dist x y :=
  le_of_sq_le' dist_nonneg dist_nonneg (by rw [dist_hor_sq x y]; nlinarith [sq_nonneg (x 2 - y 2)])

theorem abs_height_le (x y : Space) : |x 2 - y 2| ≤ dist x y :=
  abs_le_of_sq' dist_nonneg (by rw [dist_hor_sq x y]; nlinarith [sq_nonneg (dist (hor x) (hor y))])

theorem dist_up_level (p q : Plane) (z : ℝ) : dist (up p z) (up q z) = dist p q :=
  eq_of_sq_eq' dist_nonneg dist_nonneg (by rw [dist_up_sq]; simp)

theorem dist_up_same (p : Plane) (z z' : ℝ) : dist (up p z) (up p z') = |z - z'| :=
  eq_of_sq_eq' dist_nonneg (abs_nonneg _) (by rw [dist_up_sq, sq_abs]; simp)

theorem lipschitz_hor : LipschitzWith 1 hor :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_hor_le x y

theorem continuous_hor : Continuous hor := lipschitz_hor.continuous

theorem continuous_height : Continuous fun w : Space => w 2 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using abs_height_le x y).continuous

theorem isometry_up (z : ℝ) : Isometry fun p : Plane => up p z :=
  Isometry.of_dist_eq fun p q => dist_up_level p q z

theorem continuous_plane0 : Continuous fun q : Plane => q 0 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    have h : |x 0 - y 0| ≤ dist x y :=
      abs_le_of_sq' dist_nonneg (by rw [dsq2 x y]; nlinarith [sq_nonneg (x 1 - y 1)])
    simpa [Real.dist_eq] using h).continuous

theorem continuous_plane1 : Continuous fun q : Plane => q 1 :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    have h : |x 1 - y 1| ≤ dist x y :=
      abs_le_of_sq' dist_nonneg (by rw [dsq2 x y]; nlinarith [sq_nonneg (x 0 - y 0)])
    simpa [Real.dist_eq] using h).continuous

/-! ## A motion of the plane, extended along the vertical -/

/-- the motion `γ` of the plane, extended by the shift `c` along the vertical -/
noncomputable def colExt (γ : Plane ≃ᵃⁱ[ℝ] Plane) (c : ℝ) : Space ≃ᵃⁱ[ℝ] Space :=
  IsometryEquiv.toRealAffineIsometryEquiv
    { toFun := fun w => up (γ (hor w)) (w 2 + c)
      invFun := fun w => up (γ.symm (hor w)) (w 2 - c)
      left_inv := fun w => by simp
      right_inv := fun w => by simp
      isometry_toFun := Isometry.of_dist_eq fun x y =>
        eq_of_sq_eq' dist_nonneg dist_nonneg (by
          rw [dist_up_sq, dist_hor_sq x y, γ.dist_map]; ring) }

theorem colExt_apply (γ : Plane ≃ᵃⁱ[ℝ] Plane) (c : ℝ) (w : Space) :
    colExt γ c w = up (γ (hor w)) (w 2 + c) := rfl

/-! ## The column lemma (the lateral direction vertical) -/

/-- **columns**: if `Q` tiles the plane by the motions `γ i`, the solid over `Q` between the graphs of `a` and `a + L`
(`a` continuous, `L > 0`) tiles space by the motions `γ i`, extended along the vertical, and the shifts `k L` -/
theorem column_tiling {ι : Type} {Q : Set Plane} {γ : ι → Plane ≃ᵃⁱ[ℝ] Plane} (hQ : IsTiling2 Q γ)
    {a : Plane → ℝ} (ha : Continuous a) {L : ℝ} (hL : 0 < L) {C : Set Space}
    (hC : ∀ w, w ∈ C ↔ hor w ∈ Q ∧ a (hor w) ≤ w 2 ∧ w 2 ≤ a (hor w) + L)
    (hCc : IsCompact C) (hCv : Convex ℝ C) :
    IsTiling C (fun p : ι × ℤ => colExt (γ p.1) ((p.2 : ℝ) * L)) := by
  obtain ⟨⟨hQc, hQv, hQi⟩, hcount, hcov, hdis, hfin⟩ := hQ
  have hmem : ∀ (i : ι) (c : ℝ) (w : Space), w ∈ colExt (γ i) c '' C ↔
      ∃ q ∈ Q, γ i q = hor w ∧ a q + c ≤ w 2 ∧ w 2 ≤ a q + c + L := by
    intro i c w
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (hC u).mp hu
      refine ⟨hor u, h1, by simp [colExt_apply], ?_, ?_⟩ <;> simp [colExt_apply] <;> linarith
    · rintro ⟨q, hq, h1, h2, h3⟩
      refine ⟨up q (w 2 - c), (hC _).mpr ⟨by simpa using hq, by simp; linarith, by simp; linarith⟩, ?_⟩
      rw [colExt_apply]
      simp [h1]
  have hint : ∀ (i : ι) (c : ℝ) (w : Space), w ∈ interior (colExt (γ i) c '' C) →
      hor w ∈ interior (γ i '' Q) ∧ ∀ q, γ i q = hor w → a q + c < w 2 ∧ w 2 < a q + c + L := by
    intro i c w hw
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w hw
    have hball' : Metric.ball w r ⊆ colExt (γ i) c '' C := hball.trans interior_subset
    refine ⟨mem_interior.mpr ⟨Metric.ball (hor w) r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩, ?_⟩
    · intro x hx
      have hx' : up x (w 2) ∈ Metric.ball w r := by
        rw [Metric.mem_ball, ← up_hor w, up_two, dist_up_level]; exact hx
      obtain ⟨q, hq, h1, -, -⟩ := (hmem i c _).mp (hball' hx')
      exact ⟨q, hq, by simpa using h1⟩
    · intro q hq
      have hp : up (hor w) (w 2 + r / 2) ∈ Metric.ball w r := by
        have e := dist_up_same (hor w) (w 2 + r / 2) (w 2)
        rw [up_hor] at e
        rw [Metric.mem_ball, e, abs_lt]
        constructor <;> linarith
      have hm : up (hor w) (w 2 - r / 2) ∈ Metric.ball w r := by
        have e := dist_up_same (hor w) (w 2 - r / 2) (w 2)
        rw [up_hor] at e
        rw [Metric.mem_ball, e, abs_lt]
        constructor <;> linarith
      obtain ⟨q1, -, e1, -, u1⟩ := (hmem i c _).mp (hball' hp)
      obtain ⟨q2, -, e2, l2, -⟩ := (hmem i c _).mp (hball' hm)
      have hq1 : q1 = q := (γ i).injective (by rw [e1, hq]; simp)
      have hq2 : q2 = q := (γ i).injective (by rw [e2, hq]; simp)
      subst hq1; subst hq2
      simp only [up_two] at u1 l2
      constructor <;> linarith
  refine ⟨⟨hCc, hCv, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q0, hq0⟩ := hQi
    have hopen : IsOpen {w : Space | hor w ∈ interior Q ∧ a (hor w) < w 2 ∧ w 2 < a (hor w) + L} :=
      (isOpen_interior.preimage continuous_hor).inter
        ((isOpen_lt (ha.comp continuous_hor) continuous_height).inter
          (isOpen_lt continuous_height ((ha.comp continuous_hor).add continuous_const)))
    have hsub : {w : Space | hor w ∈ interior Q ∧ a (hor w) < w 2 ∧ w 2 < a (hor w) + L} ⊆ C :=
      fun w hw => (hC w).mpr ⟨interior_subset hw.1, hw.2.1.le, hw.2.2.le⟩
    exact ⟨up q0 (a q0 + L / 2), interior_maximal hsub hopen
      ⟨by simpa using hq0, by simp; linarith, by simp; linarith⟩⟩
  · have := hcount; infer_instance
  · refine eq_univ_iff_forall.mpr fun w => ?_
    have hw : hor w ∈ ⋃ i, γ i '' Q := hcov ▸ mem_univ _
    obtain ⟨i, q, hq, hqe⟩ := mem_iUnion.mp hw
    refine mem_iUnion.mpr ⟨(i, ⌊(w 2 - a q) / L⌋), (hmem i _ w).mpr ⟨q, hq, hqe, ?_, ?_⟩⟩
    · have := (le_div_iff₀ hL).mp (Int.floor_le ((w 2 - a q) / L))
      linarith
    · have := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one ((w 2 - a q) / L))
      linarith
  · rintro ⟨i, k⟩ ⟨j, m⟩ hne
    refine Set.disjoint_left.mpr ?_
    intro w hw hw'
    obtain ⟨h1, h2⟩ := hint i _ w hw
    obtain ⟨h1', h2'⟩ := hint j _ w hw'
    by_cases hij : i = j
    · subst hij
      obtain ⟨q, -, hqe, -, -⟩ := (hmem i _ w).mp (interior_subset hw)
      obtain ⟨l1, u1⟩ := h2 q hqe
      obtain ⟨l2, u2⟩ := h2' q hqe
      have hkm : k ≠ m := fun h => hne (by rw [h])
      rcases lt_or_gt_of_ne hkm with h | h
      · have h' : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
        nlinarith [mul_nonneg (sub_nonneg.mpr h') hL.le]
      · have h' : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
        nlinarith [mul_nonneg (sub_nonneg.mpr h') hL.le]
    · exact Set.disjoint_left.mp (hdis hij) h1 h1'
  · intro B hB
    have hB' : Bornology.IsBounded (hor '' B) := lipschitz_hor.isBounded_image hB
    obtain ⟨R, hR⟩ := hB.subset_closedBall (0 : Space)
    obtain ⟨A, hA⟩ := hQc.exists_bound_of_continuousOn ha.continuousOn
    refine (((hfin _ hB').prod (Set.finite_Icc ⌊(-R - A - L) / L⌋ ⌈(R + A) / L⌉)).subset ?_)
    rintro ⟨i, k⟩ ⟨w, hwI, hwB⟩
    obtain ⟨q, hq, hqe, h2, h3⟩ := (hmem i _ w).mp hwI
    have hwR : |w 2| ≤ R := by
      have h1 := abs_height_le w 0
      have h2 : dist w 0 ≤ R := Metric.mem_closedBall.mp (hR hwB)
      have h3 : (0 : Space) 2 = 0 := rfl
      rw [h3, sub_zero] at h1
      exact h1.trans h2
    have hAq := abs_le.mp ((Real.norm_eq_abs (a q)).symm ▸ hA q hq)
    have hw2 := abs_le.mp hwR
    refine ⟨⟨hor w, ⟨q, hq, hqe⟩, w, hwB, rfl⟩, ?_, ?_⟩
    · have hx : (-R - A - L) / L ≤ (k : ℝ) := by
        rw [div_le_iff₀ hL]; linarith
      exact_mod_cast (Int.floor_le _).trans hx
    · have hx : (k : ℝ) ≤ (R + A) / L := by
        rw [le_div_iff₀ hL]; linarith
      exact_mod_cast hx.trans (Int.le_ceil _)

/-! ## Slices of a tiling by right prisms -/

/-- the plane part of a motion of space that shifts every height by `c` and keeps vertical lines vertical -/
noncomputable def planePart (g : Space ≃ᵃⁱ[ℝ] Space) {c : ℝ} (hz : ∀ w, (g w) 2 = w 2 + c)
    (hh : ∀ w w', hor w = hor w' → hor (g w) = hor (g w')) : Plane ≃ᵃⁱ[ℝ] Plane :=
  IsometryEquiv.toRealAffineIsometryEquiv
    { toFun := fun p => hor (g (up p 0))
      invFun := fun p => hor (g.symm (up p 0))
      left_inv := fun p => by
        have e : g (up p (-c)) = up (hor (g (up p 0))) 0 :=
          up_hor_of (hh _ _ (by simp)) (by rw [hz]; simp)
        show hor (g.symm (up (hor (g (up p 0))) 0)) = p
        rw [← e, g.symm_apply_apply]; simp
      right_inv := fun q => by
        show hor (g (up (hor (g.symm (up q 0))) 0)) = q
        rw [hh _ (g.symm (up q 0)) (by simp), g.apply_symm_apply]; simp
      isometry_toFun := Isometry.of_dist_eq fun p q =>
        eq_of_sq_eq' dist_nonneg dist_nonneg (by
          have h := dist_hor_sq (g (up p 0)) (g (up q 0))
          rw [g.dist_map, hz, hz, dist_up_level] at h
          simp only [up_two] at h
          rw [h]; ring) }

theorem planePart_spec (g : Space ≃ᵃⁱ[ℝ] Space) {c : ℝ} (hz : ∀ w, (g w) 2 = w 2 + c)
    (hh : ∀ w w', hor w = hor w' → hor (g w) = hor (g w')) (w : Space) :
    g w = up (planePart g hz hh (hor w)) (w 2 + c) :=
  up_hor_of (hh _ _ (by simp)) (hz w)

/-- **slices**: if the solid `Pr` over `Q` between the heights `0` and `H` tiles space by motions that shift the heights
and keep vertical lines vertical, then `Q` tiles the plane -/
theorem tilesPlane_of_slab {ι : Type} {Pr : Set Space} {g : ι → Space ≃ᵃⁱ[ℝ] Space} (hT : IsTiling Pr g)
    {Q : Set Plane} {H : ℝ} (hPr : ∀ w, w ∈ Pr ↔ hor w ∈ Q ∧ 0 ≤ w 2 ∧ w 2 ≤ H)
    (hQc : IsCompact Q) (hQv : Convex ℝ Q)
    (hz : ∀ i, ∃ c : ℝ, ∀ w, (g i w) 2 = w 2 + c)
    (hh : ∀ i (w w' : Space), hor w = hor w' → hor (g i w) = hor (g i w')) : TilesPlane Q := by
  obtain ⟨⟨-, -, hPi⟩, hcount, hcov, hdis, hfin⟩ := hT
  have := hcount
  choose c hc using hz
  have hS : (range c ∪ range fun i => c i + H).Countable := (countable_range _).union (countable_range _)
  obtain ⟨z0, hz0⟩ := (hS.dense_compl ℝ).nonempty
  have hz1 : ∀ i, z0 ≠ c i := fun i h => hz0 (Or.inl ⟨i, h.symm⟩)
  have hz2 : ∀ i, z0 ≠ c i + H := fun i h => hz0 (Or.inr ⟨i, h.symm⟩)
  let J := {i : ι // c i < z0 ∧ z0 < c i + H}
  let γ : J → Plane ≃ᵃⁱ[ℝ] Plane := fun j => planePart (g j.1) (hc j.1) (hh j.1)
  have hspec : ∀ (j : J) (w : Space), g j.1 w = up (γ j (hor w)) (w 2 + c j.1) :=
    fun j w => planePart_spec (g j.1) (hc j.1) (hh j.1) w
  -- a point over a copy of `Q`, at a height inside the slab of the copy, lies in the copy of `Pr`
  have hin : ∀ (j : J) (w : Space), hor w ∈ γ j '' Q → c j.1 ≤ w 2 → w 2 ≤ c j.1 + H → w ∈ g j.1 '' Pr := by
    rintro j w ⟨q, hq, hqe⟩ h1 h2
    refine ⟨up q (w 2 - c j.1), (hPr _).mpr ⟨by simpa using hq, by simp; linarith, by simp; linarith⟩, ?_⟩
    rw [hspec]; simp [hqe]
  refine ⟨J, γ, ⟨hQc, hQv, ?_⟩, inferInstance, ?_, ?_, ?_⟩
  · obtain ⟨w0, hw0⟩ := hPi
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior w0 hw0
    refine ⟨hor w0, mem_interior.mpr ⟨Metric.ball (hor w0) r, ?_, Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩
    intro x hx
    have hx' : up x (w0 2) ∈ Metric.ball w0 r := by
      rw [Metric.mem_ball, ← up_hor w0, up_two, dist_up_level]; exact hx
    simpa using ((hPr _).mp (interior_subset (hball hx'))).1
  · refine eq_univ_iff_forall.mpr fun x => ?_
    have hw : up x z0 ∈ ⋃ i, g i '' Pr := hcov ▸ mem_univ _
    obtain ⟨i, u, hu, hue⟩ := mem_iUnion.mp hw
    obtain ⟨hu1, hu2, hu3⟩ := (hPr u).mp hu
    have hzz : z0 = u 2 + c i := by rw [← hc i u, hue]; simp
    have hj : c i < z0 ∧ z0 < c i + H :=
      ⟨lt_of_le_of_ne (by linarith) (Ne.symm (hz1 i)), lt_of_le_of_ne (by linarith) (hz2 i)⟩
    refine mem_iUnion.mpr ⟨⟨i, hj⟩, hor u, hu1, ?_⟩
    have := hspec ⟨i, hj⟩ u
    rw [hue] at this
    have h2 := congrArg hor this
    simpa using h2.symm
  · intro j j' hne
    have hne' : j.1 ≠ j'.1 := fun h => hne (Subtype.ext h)
    refine Set.disjoint_left.mpr ?_
    intro x hx hx'
    have key : ∀ j : J, x ∈ interior (γ j '' Q) → up x z0 ∈ interior (g j.1 '' Pr) := by
      intro j hxj
      have hopen : IsOpen {w : Space | hor w ∈ interior (γ j '' Q) ∧ c j.1 < w 2 ∧ w 2 < c j.1 + H} :=
        (isOpen_interior.preimage continuous_hor).inter
          ((isOpen_lt continuous_const continuous_height).inter (isOpen_lt continuous_height continuous_const))
      have hsub : {w : Space | hor w ∈ interior (γ j '' Q) ∧ c j.1 < w 2 ∧ w 2 < c j.1 + H} ⊆ g j.1 '' Pr :=
        fun w hw => hin j w (interior_subset hw.1) hw.2.1.le hw.2.2.le
      exact interior_maximal hsub hopen ⟨by simpa using hxj, by simpa using j.2.1, by simpa using j.2.2⟩
    exact Set.disjoint_left.mp (hdis hne') (key j hx) (key j' hx')
  · intro B hB
    have hB' : Bornology.IsBounded ((fun p : Plane => up p z0) '' B) :=
      (isometry_up z0).lipschitzWith.isBounded_image hB
    refine ((hfin _ hB').preimage (Subtype.val_injective.injOn (s := _))).subset ?_
    rintro j ⟨x, hxI, hxB⟩
    exact ⟨up x z0, hin j _ (by simpa using hxI) (by simpa using j.2.1.le) (by simpa using j.2.2.le),
      x, hxB, rfl⟩

/-! ## Similar copies of a plane tiling -/

/-- the motion `D g D⁻¹` for the similarity `D x = t + s x` -/
noncomputable def simConj (g : Plane ≃ᵃⁱ[ℝ] Plane) {s : ℝ} (hs : s ≠ 0) (t : Plane) : Plane ≃ᵃⁱ[ℝ] Plane :=
  IsometryEquiv.toRealAffineIsometryEquiv
    { toFun := fun x => t + s • g (s⁻¹ • (x - t))
      invFun := fun x => t + s • g.symm (s⁻¹ • (x - t))
      left_inv := fun x => by simp [smul_smul, inv_mul_cancel₀ hs, mul_inv_cancel₀ hs]
      right_inv := fun x => by simp [smul_smul, inv_mul_cancel₀ hs, mul_inv_cancel₀ hs]
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_add_left, dist_smul₀, g.dist_map, dist_smul₀, dist_sub_right, ← mul_assoc, ← norm_mul,
          mul_inv_cancel₀ hs, norm_one, one_mul] }

theorem simConj_apply (g : Plane ≃ᵃⁱ[ℝ] Plane) {s : ℝ} (hs : s ≠ 0) (t x : Plane) :
    simConj g hs t (t + s • x) = t + s • g x := by
  show t + s • g (s⁻¹ • (t + s • x - t)) = t + s • g x
  simp [smul_smul, inv_mul_cancel₀ hs]

/-- **a similar copy of a tile of the plane tiles the plane** -/
theorem TilesPlane.similar {Q : Set Plane} (hQ : TilesPlane Q) {s : ℝ} (hs : s ≠ 0) (t : Plane) :
    TilesPlane ((fun x => t + s • x) '' Q) := by
  obtain ⟨ι, g, ⟨hQc, hQv, hQi⟩, hcount, hcov, hdis, hfin⟩ := hQ
  let D : Plane ≃ₜ Plane := (Homeomorph.smulOfNeZero s hs).trans (Homeomorph.addLeft t)
  have hD : ∀ x, D x = t + s • x := fun x => rfl
  have hDf : (fun x => t + s • x) = D := funext fun x => (hD x).symm
  have himg : ∀ i, simConj (g i) hs t '' (D '' Q) = D '' (g i '' Q) := by
    intro i
    rw [image_image, image_image]
    exact image_congr fun z _ => by rw [hD, hD, simConj_apply]
  have hint : ∀ X : Set Plane, interior (D '' X) = D '' interior X := fun X => (D.image_interior X).symm
  have hDsymm : ∀ x, D.symm x = s⁻¹ • (x - t) := by
    intro x
    apply D.injective
    rw [D.apply_symm_apply, hD]
    simp [smul_smul, mul_inv_cancel₀ hs]
  have hlip : LipschitzWith ‖s⁻¹‖₊ D.symm := LipschitzWith.of_dist_le_mul fun x y => by
    rw [hDsymm, hDsymm, dist_smul₀, dist_sub_right]; rfl
  rw [hDf]
  refine ⟨ι, fun i => simConj (g i) hs t, ⟨hQc.image D.continuous, ?_, ?_⟩, hcount, ?_, ?_, ?_⟩
  · rw [← hDf]; exact hQv.affinity t s
  · rw [hint]; exact hQi.image _
  · simp only [himg, ← image_iUnion, hcov]
    exact image_univ_of_surjective D.surjective
  · intro i j hij
    show Disjoint _ _
    rw [himg, himg, hint, hint]
    exact (disjoint_image_iff D.injective).mpr (hdis hij)
  · intro B hB
    refine (hfin _ (hlip.isBounded_image hB)).subset ?_
    rintro i ⟨z, hz1, hz2⟩
    rw [himg] at hz1
    obtain ⟨w, hw, rfl⟩ := hz1
    exact ⟨w, hw, D w, hz2, D.symm_apply_apply w⟩

/-! ## Proposition 3 -/

/-- the prism over the polygon with corner set `S` in the plane `z = 0`, with lateral vector `(e₁, e₂, h)` -/
def inclPrism (S : Set (ℝ × ℝ)) (e₁ e₂ h : ℝ) : Set Space :=
  convexHull ℝ (liftP 0 '' S ∪ (fun p : ℝ × ℝ => !₂[p.1 + e₁, p.2 + e₂, h]) '' S)

/-- the linear map of the plane with matrix `[[m11, m12], [m21, m22]]` -/
noncomputable def linP (m11 m12 m21 m22 : ℝ) : ℝ × ℝ →ₗ[ℝ] Plane where
  toFun p := !₂[m11 * p.1 + m12 * p.2, m21 * p.1 + m22 * p.2]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem linP_zero (m11 m12 m21 m22 : ℝ) (p : ℝ × ℝ) :
    linP m11 m12 m21 m22 p 0 = m11 * p.1 + m12 * p.2 := by simp [linP]
@[simp] theorem linP_one (m11 m12 m21 m22 : ℝ) (p : ℝ × ℝ) :
    linP m11 m12 m21 m22 p 1 = m21 * p.1 + m22 * p.2 := by simp [linP]

/-- the plane `ℝ × ℝ` as the Euclidean plane -/
noncomputable abbrev toPl : ℝ × ℝ →ₗ[ℝ] Plane := linP 1 0 0 1

/-- the inclined prism is the right prism sheared: its points -/
theorem inclPrism_mem {S : Set (ℝ × ℝ)} {e₁ e₂ h : ℝ} (hh : 0 < h) (y : Space) :
    y ∈ inclPrism S e₁ e₂ h ↔
      (y 0 - e₁ / h * y 2, y 1 - e₂ / h * y 2) ∈ convexHull ℝ S ∧ 0 ≤ y 2 ∧ y 2 ≤ h := by
  have hsh : inclPrism S e₁ e₂ h = shearL (e₁ / h) (e₂ / h) '' convexHull ℝ (liftP 0 '' S ∪ liftP h '' S) := by
    unfold inclPrism
    rw [show (shearL (e₁ / h) (e₂ / h) : Space → Space) =
        ((shearL (e₁ / h) (e₂ / h) : Space →L[ℝ] Space) : Space →ₗ[ℝ] Space) from rfl,
      LinearMap.image_convexHull]
    congr 1
    simp only [image_union, image_image]
    congr 1 <;> refine image_congr fun p _ => ?_ <;> ext i <;> fin_cases i <;>
      simp [shearL_coord, liftP] <;> field_simp
  rw [hsh]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, h3⟩ := prism_proj hh.le hx
    simp only [shearL_coord]
    refine ⟨?_, by simpa using h2, by simpa using h3⟩
    convert h1 using 2 <;> simp
  · rintro ⟨h1, h2, h3⟩
    refine ⟨!₂[y 0 - e₁ / h * y 2, y 1 - e₂ / h * y 2, y 2], prism_mem hh h1 h2 h3, ?_⟩
    ext i; fin_cases i <;> simp [shearL_coord]

set_option maxHeartbeats 1000000 in
/-- **Proposition 3 (columns), in any frame of the plane normal to the lateral vector.** `S` is the corner set of the
polygon `P` in the plane `z = 0`, `v = (e₁, e₂, h)` with `h > 0` the lateral vector, and `M = [[m11, m12], [m21, m22]]`
a matrix with `Mᵀ M = I − e eᵀ / |v|²`: the projection of `P` along `v` onto the plane normal to `v`, written in an
orthonormal frame of that plane. If `P′ = M P` tiles the plane, the prism over `P` with lateral vector `v` fills
space. -/
theorem columns_fillsSpace_of_frame {S : Set (ℝ × ℝ)} (hS : S.Finite) {e₁ e₂ h : ℝ} (hh : 0 < h)
    {m11 m12 m21 m22 : ℝ}
    (h11 : m11 ^ 2 + m21 ^ 2 = 1 - e₁ ^ 2 / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2))
    (h12 : m11 * m12 + m21 * m22 = -(e₁ * e₂) / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2))
    (h22 : m12 ^ 2 + m22 ^ 2 = 1 - e₂ ^ 2 / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2))
    (ht : TilesPlane (linP m11 m12 m21 m22 '' convexHull ℝ S)) : FillsSpace (inclPrism S e₁ e₂ h) := by
  have hD : 0 < e₁ ^ 2 + e₂ ^ 2 + h ^ 2 := by positivity
  set N : ℝ := Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) with hNdef
  have hN : 0 < N := Real.sqrt_pos.mpr hD
  have hNN : N * N = e₁ ^ 2 + e₂ ^ 2 + h ^ 2 := Real.mul_self_sqrt hD.le
  -- the unit lateral vector `(u, v, k)` and the third column `(r1, r2, k)` of the rotation
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = e₁ / N := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = e₂ / N := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = h / N := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have huN : u * N = e₁ := by rw [hu]; field_simp
  have hvN : v * N = e₂ := by rw [hv]; field_simp
  have hkN : k * N = h := by rw [hk]; field_simp
  have F0 : u ^ 2 + v ^ 2 + k ^ 2 = 1 := by
    have : (u ^ 2 + v ^ 2 + k ^ 2) * (N * N) = N * N := by
      linear_combination (u * N + e₁) * huN + (v * N + e₂) * hvN + (k * N + h) * hkN - hNN
    exact (mul_right_cancel₀ (mul_pos hN hN).ne' (by rw [this, one_mul]))
  have g11 : m11 ^ 2 + m21 ^ 2 = 1 - u ^ 2 := by
    rw [h11, ← hNN, hu]; field_simp
  have g12 : m11 * m12 + m21 * m22 = -(u * v) := by
    rw [h12, ← hNN, hu, hv]; field_simp
  have g22 : m12 ^ 2 + m22 ^ 2 = 1 - v ^ 2 := by
    rw [h22, ← hNN, hv]; field_simp
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ : ℝ, κ = e₁ / h := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ : ℝ, κ = e₂ / h := ⟨_, rfl⟩
  have hκ1k : κ₁ * k = u := by rw [hκ₁, hk, hu]; field_simp
  have hκ2k : κ₂ * k = v := by rw [hκ₂, hk, hv]; field_simp
  obtain ⟨r1, hr1d⟩ : ∃ r : ℝ, r = -(m11 * κ₁ + m12 * κ₂) := ⟨_, rfl⟩
  obtain ⟨r2, hr2d⟩ : ∃ r : ℝ, r = -(m21 * κ₁ + m22 * κ₂) := ⟨_, rfl⟩
  have hr1 : r1 * k = -(m11 * u + m12 * v) := by rw [hr1d]; linear_combination (-m11) * hκ1k + (-m12) * hκ2k
  have hr2 : r2 * k = -(m21 * u + m22 * v) := by rw [hr2d]; linear_combination (-m21) * hκ1k + (-m22) * hκ2k
  have E02 : m11 * r1 + m21 * r2 + u * k = 0 := by
    have : k * (m11 * r1 + m21 * r2 + u * k) = 0 := by
      linear_combination m11 * hr1 + m21 * hr2 - u * g11 - v * g12 + u * F0
    exact (mul_eq_zero.mp this).resolve_left hk0.ne'
  have E12 : m12 * r1 + m22 * r2 + v * k = 0 := by
    have : k * (m12 * r1 + m22 * r2 + v * k) = 0 := by
      linear_combination m12 * hr1 + m22 * hr2 - u * g12 - v * g22 + v * F0
    exact (mul_eq_zero.mp this).resolve_left hk0.ne'
  have E22 : r1 * r1 + r2 * r2 + k * k = 1 := by
    have : k ^ 2 * (r1 * r1 + r2 * r2 + k * k - 1) = 0 := by
      linear_combination (r1 * k - (m11 * u + m12 * v)) * hr1 + (r2 * k - (m21 * u + m22 * v)) * hr2
        + u ^ 2 * g11 + 2 * u * v * g12 + v ^ 2 * g22 + (k ^ 2 - u ^ 2 - v ^ 2) * F0
    have := (mul_eq_zero.mp this).resolve_left (pow_pos hk0 2).ne'
    linarith
  have hA : OrthoR ![![m11, m12, r1], ![m21, m22, r2], ![u, v, k]] := by
    unfold OrthoR
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
    · linear_combination g11
    · linear_combination g22
    · exact E22
    · linear_combination g12
    · exact E02
    · exact E12
  -- the rotation taking the lateral direction to the vertical
  set Rot : Space ≃ᵃⁱ[ℝ] Space := isoR ![![m11, m12, r1], ![m21, m22, r2], ![u, v, k]] hA 0 with hRot
  have hR0 : ∀ y : Space, Rot y 0 = m11 * y 0 + m12 * y 1 + r1 * y 2 := fun y => by
    simp [hRot, isoR_coord]
  have hR1 : ∀ y : Space, Rot y 1 = m21 * y 0 + m22 * y 1 + r2 * y 2 := fun y => by
    simp [hRot, isoR_coord]
  have hR2 : ∀ y : Space, Rot y 2 = u * y 0 + v * y 1 + k * y 2 := fun y => by
    simp [hRot, isoR_coord]
  -- the bottom of the rotated prism over the point `q` of `P′`
  let a : Plane → ℝ := fun q => -(r1 * q 0 + r2 * q 1) / k
  have ha : Continuous a :=
    (((continuous_const.mul continuous_plane0).add (continuous_const.mul continuous_plane1)).neg).div_const k
  have haM : ∀ p : ℝ × ℝ, a (linP m11 m12 m21 m22 p) = u * p.1 + v * p.2 := by
    intro p
    show -(r1 * linP m11 m12 m21 m22 p 0 + r2 * linP m11 m12 m21 m22 p 1) / k = u * p.1 + v * p.2
    rw [div_eq_iff hk0.ne', linP_zero, linP_one]
    linear_combination (-p.1) * E02 + (-p.2) * E12
  have hslope : u * κ₁ + v * κ₂ + k = N / h := by
    rw [hκ₁, hκ₂, hu, hv, hk]
    field_simp
    nlinarith [hNN]
  have hG : (liftP 0 '' S ∪ (fun p : ℝ × ℝ => !₂[p.1 + e₁, p.2 + e₂, h]) '' S).Finite :=
    (hS.image _).union (hS.image _)
  have hC : ∀ w, w ∈ Rot '' inclPrism S e₁ e₂ h ↔
      hor w ∈ linP m11 m12 m21 m22 '' convexHull ℝ S ∧ a (hor w) ≤ w 2 ∧ w 2 ≤ a (hor w) + N := by
    intro w
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2, h3⟩ := (inclPrism_mem hh y).mp hy
      rw [← hκ₁, ← hκ₂] at h1
      have hhor : hor (Rot y) = linP m11 m12 m21 m22 (y 0 - κ₁ * y 2, y 1 - κ₂ * y 2) := by
        ext i; fin_cases i
        · simp [hR0, hr1d]; ring
        · simp [hR1, hr2d]; ring
      have hz : Rot y 2 - a (hor (Rot y)) = N / h * y 2 := by
        rw [hhor, haM, hR2, ← hslope]; simp; ring
      have hNh : 0 < N / h := div_pos hN hh
      refine ⟨⟨_, h1, hhor.symm⟩, ?_, ?_⟩
      · linarith [mul_nonneg hNh.le h2]
      · have : N / h * y 2 ≤ N / h * h := mul_le_mul_of_nonneg_left h3 hNh.le
        have e : N / h * h = N := by field_simp
        linarith
    · rintro ⟨⟨p, hp, hpe⟩, h2, h3⟩
      have hap : a (hor w) = u * p.1 + v * p.2 := by rw [← hpe, haM]
      obtain ⟨t, htd⟩ : ∃ t : ℝ, t = (w 2 - a (hor w)) * h / N := ⟨_, rfl⟩
      have htN : N / h * t = w 2 - a (hor w) := by rw [htd]; field_simp
      have ht0 : 0 ≤ t := by rw [htd]; exact div_nonneg (mul_nonneg (by linarith) hh.le) hN.le
      have hth : t ≤ h := by
        rw [htd, div_le_iff₀ hN]
        nlinarith [mul_nonneg (sub_nonneg.mpr h3) hh.le]
      refine ⟨!₂[p.1 + κ₁ * t, p.2 + κ₂ * t, t], (inclPrism_mem hh _).mpr ⟨?_, by simpa using ht0, by simpa using hth⟩, ?_⟩
      · rw [← hκ₁, ← hκ₂]
        convert hp using 1
        ext <;> simp
      · have h0 := congrFun (congrArg (fun q : Plane => (q : Fin 2 → ℝ)) hpe) 0
        have h1 := congrFun (congrArg (fun q : Plane => (q : Fin 2 → ℝ)) hpe) 1
        simp only [linP_zero, linP_one, hor_zero, hor_one] at h0 h1
        ext i; fin_cases i
        · simp [hR0, hr1d]; linarith
        · simp [hR1, hr2d]; linarith
        · simp [hR2]
          have : (u * κ₁ + v * κ₂ + k) * t = w 2 - (u * p.1 + v * p.2) := by rw [hslope, htN, hap]
          linarith
  obtain ⟨ι, γ, hγ⟩ := ht
  have hfill : FillsSpace (Rot '' inclPrism S e₁ e₂ h) :=
    ⟨_, _, column_tiling hγ ha hN hC ((hG.isCompact_convexHull (𝕜 := ℝ)).image Rot.continuous)
      ((convex_convexHull ℝ _).affine_image Rot.toAffineEquiv.toAffineMap)⟩
  have := fillsSpace_image Rot.symm hfill
  rwa [image_image, show (fun x => Rot.symm (Rot x)) = id from funext fun x => Rot.symm_apply_apply x,
    image_id] at this

/-- the constant of the squeeze: `1 / (N (N + h))`, `N = |v|` -/
noncomputable def squeezeC (e₁ e₂ h : ℝ) : ℝ :=
  (Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) * (Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) + h))⁻¹

/-- **the squeeze of the paper**: `p ↦ p − (p · e) e / (N (N + h))`: the component of `p` along `e = (e₁, e₂)` is
multiplied by `cos θ = h / N`, the component across `e` is kept (`squeeze_along`, `squeeze_across`) -/
noncomputable def squeeze (e₁ e₂ h : ℝ) : ℝ × ℝ →ₗ[ℝ] Plane :=
  linP (1 - squeezeC e₁ e₂ h * e₁ ^ 2) (-(squeezeC e₁ e₂ h * (e₁ * e₂))) (-(squeezeC e₁ e₂ h * (e₁ * e₂)))
    (1 - squeezeC e₁ e₂ h * e₂ ^ 2)

theorem squeezeC_spec {e₁ e₂ h : ℝ} (hh : 0 < h) :
    1 - squeezeC e₁ e₂ h * (e₁ ^ 2 + e₂ ^ 2) = h / Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) := by
  have hD : 0 < e₁ ^ 2 + e₂ ^ 2 + h ^ 2 := by positivity
  have hN : 0 < Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) := Real.sqrt_pos.mpr hD
  have hNN := Real.mul_self_sqrt hD.le
  unfold squeezeC
  generalize Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) = N at hN hNN
  have hNh : 0 < N + h := by linarith
  field_simp
  nlinarith [hNN]

/-- the squeeze multiplies the vector `e` by `cos θ = h / N` -/
theorem squeeze_along {e₁ e₂ h : ℝ} (hh : 0 < h) :
    squeeze e₁ e₂ h (e₁, e₂) = (h / Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2)) • toPl (e₁, e₂) := by
  have := squeezeC_spec (e₁ := e₁) (e₂ := e₂) hh
  ext i; fin_cases i
  · simp [squeeze]; rw [← this]; ring
  · simp [squeeze]; rw [← this]; ring

/-- the squeeze keeps the vectors across `e` -/
theorem squeeze_across (e₁ e₂ h : ℝ) : squeeze e₁ e₂ h (-e₂, e₁) = toPl (-e₂, e₁) := by
  ext i; fin_cases i
  · simp [squeeze]; ring
  · simp [squeeze]; ring

/-- **Proposition 3 (columns; Goldberg's prismatic fibres).** "Let Π be the prism over a convex pentagon P in the plane
z = 0 with lateral vector v = (e, h), h > 0, and let P′ be the projection of P along v onto the plane normal to v. P′ is
P squeezed by the factor cos θ along the direction of e, where θ is the angle between v and the vertical. If P′ tiles
the plane, Π fills space." Here for every finite corner set `S` (every convex polygon). -/
theorem columns_fillsSpace {S : Set (ℝ × ℝ)} (hS : S.Finite) {e₁ e₂ h : ℝ} (hh : 0 < h)
    (ht : TilesPlane (squeeze e₁ e₂ h '' convexHull ℝ S)) : FillsSpace (inclPrism S e₁ e₂ h) := by
  have hD : 0 < e₁ ^ 2 + e₂ ^ 2 + h ^ 2 := by positivity
  have hN : 0 < Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) := Real.sqrt_pos.mpr hD
  have hNN := Real.mul_self_sqrt hD.le
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = squeezeC e₁ e₂ h := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (e₁ ^ 2 + e₂ ^ 2 + h ^ 2)⁻¹ := ⟨_, rfl⟩
  have hyD : y * (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) = 1 := by rw [hy]; exact inv_mul_cancel₀ hD.ne'
  have hT : y - 2 * d + (e₁ ^ 2 + e₂ ^ 2) * d ^ 2 = 0 := by
    rw [hd, hy]
    unfold squeezeC
    generalize Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) = N at hN hNN
    have hNh : 0 < N + h := by linarith
    rw [← hNN]
    have he : e₁ ^ 2 + e₂ ^ 2 = N * N - h ^ 2 := by linarith
    rw [he]
    field_simp
    ring
  unfold squeeze at ht
  rw [← hd] at ht
  refine columns_fillsSpace_of_frame hS hh ?_ ?_ ?_ ht
  · rw [div_eq_mul_inv, ← hy]; linear_combination e₁ ^ 2 * hT
  · rw [div_eq_mul_inv, ← hy]; linear_combination e₁ * e₂ * hT
  · rw [div_eq_mul_inv, ← hy]; linear_combination e₂ ^ 2 * hT

/-- **Proposition 3 for a similar copy of `P′`**: `Mᵀ M = μ (I − e eᵀ / |v|²)` with `μ > 0` -/
theorem columns_fillsSpace_similar {S : Set (ℝ × ℝ)} (hS : S.Finite) {e₁ e₂ h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ)
    {m11 m12 m21 m22 : ℝ}
    (h11 : m11 ^ 2 + m21 ^ 2 = μ * (1 - e₁ ^ 2 / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2)))
    (h12 : m11 * m12 + m21 * m22 = μ * (-(e₁ * e₂) / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2)))
    (h22 : m12 ^ 2 + m22 ^ 2 = μ * (1 - e₂ ^ 2 / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2)))
    (ht : TilesPlane (linP m11 m12 m21 m22 '' convexHull ℝ S)) : FillsSpace (inclPrism S e₁ e₂ h) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (Real.sqrt μ)⁻¹ := ⟨_, rfl⟩
  have hsμ : s ^ 2 * μ = 1 := by
    rw [hs, inv_pow, Real.sq_sqrt hμ.le]; exact inv_mul_cancel₀ hμ.ne'
  have hs0 : s ≠ 0 := by rw [hs]; exact inv_ne_zero (Real.sqrt_pos.mpr hμ).ne'
  have himg : (fun x : Plane => (0 : Plane) + s • x) '' (linP m11 m12 m21 m22 '' convexHull ℝ S) =
      linP (s * m11) (s * m12) (s * m21) (s * m22) '' convexHull ℝ S := by
    rw [image_image]
    refine image_congr fun p _ => ?_
    ext i; fin_cases i <;> simp <;> ring
  have ht' := ht.similar hs0 0
  rw [himg] at ht'
  refine columns_fillsSpace_of_frame hS hh ?_ ?_ ?_ ht'
  · linear_combination s ^ 2 * h11 + (1 - e₁ ^ 2 / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2)) * hsμ
  · linear_combination s ^ 2 * h12 + (-(e₁ * e₂) / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2)) * hsμ
  · linear_combination s ^ 2 * h22 + (1 - e₂ ^ 2 / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2)) * hsμ

/-! ## From a tiling of space by right prisms to a tiling of the plane, and affine images -/

/-- **slices of right prisms**: if the right prism of height `H` over the polygon with corner set `S` tiles space by
motions that shift the heights and keep vertical lines vertical, the polygon tiles the plane -/
theorem tilesPlane_of_rightPrism {S : Set (ℝ × ℝ)} (hS : S.Finite) {H : ℝ} (hH : 0 < H) {ι : Type}
    {g : ι → Space ≃ᵃⁱ[ℝ] Space} (hT : IsTiling (convexHull ℝ (liftP 0 '' S ∪ liftP H '' S)) g)
    (hz : ∀ i, ∃ c : ℝ, ∀ w, (g i w) 2 = w 2 + c)
    (hh : ∀ i (w w' : Space), hor w = hor w' → hor (g i w) = hor (g i w')) :
    TilesPlane (toPl '' convexHull ℝ S) := by
  have hmem : ∀ w : Space, hor w ∈ toPl '' convexHull ℝ S ↔ (w 0, w 1) ∈ convexHull ℝ S := by
    intro w
    constructor
    · rintro ⟨p, hp, hpe⟩
      have h0 := congrFun (congrArg (fun q : Plane => (q : Fin 2 → ℝ)) hpe) 0
      have h1 := congrFun (congrArg (fun q : Plane => (q : Fin 2 → ℝ)) hpe) 1
      simp only [linP_zero, linP_one, hor_zero, hor_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
      rw [← h0, ← h1]; exact hp
    · intro hw
      refine ⟨_, hw, ?_⟩
      ext i; fin_cases i <;> simp
  refine tilesPlane_of_slab hT (H := H) (fun w => ?_) ?_ ?_ hz hh
  · rw [hmem]
    exact ⟨fun hw => prism_proj hH.le hw, fun ⟨h1, h2, h3⟩ => by
      have := prism_mem (S := S) hH h1 h2 h3
      convert this using 1
      ext i; fin_cases i <;> simp⟩
  · exact (hS.isCompact_convexHull (𝕜 := ℝ)).image (LinearMap.continuous_of_finiteDimensional _)
  · exact (convex_convexHull ℝ S).linear_image _

/-- **an affine image of the polygon that is a tile**: if the affine map `p ↦ M p + t` takes the corner set `S` onto
the corner set `T` of a polygon that tiles the plane, then `M P` tiles the plane -/
theorem tilesPlane_linP_of_affine {S T : Set (ℝ × ℝ)} {m11 m12 m21 m22 t1 t2 : ℝ}
    (hST : (fun p : ℝ × ℝ => (m11 * p.1 + m12 * p.2 + t1, m21 * p.1 + m22 * p.2 + t2)) '' S = T)
    (hT : TilesPlane (toPl '' convexHull ℝ T)) : TilesPlane (linP m11 m12 m21 m22 '' convexHull ℝ S) := by
  have h1 : toPl '' convexHull ℝ T = (fun x : Plane => (!₂[t1, t2] : Plane) + (1 : ℝ) • x) ''
      (linP m11 m12 m21 m22 '' convexHull ℝ S) := by
    rw [LinearMap.image_convexHull, LinearMap.image_convexHull, ← hST, image_image]
    have e : (fun p : ℝ × ℝ => toPl (m11 * p.1 + m12 * p.2 + t1, m21 * p.1 + m22 * p.2 + t2)) =
        fun p => (!₂[t1, t2] : Plane) +ᵥ linP m11 m12 m21 m22 p := by
      funext p; ext i; fin_cases i <;> simp [vadd_eq_add] <;> ring
    rw [e, ← image_image (fun w : Plane => (!₂[t1, t2] : Plane) +ᵥ w) (linP m11 m12 m21 m22), image_vadd,
      convexHull_vadd, ← image_vadd]
    refine image_congr fun x _ => ?_
    simp [vadd_eq_add]
  have h2 := hT.similar (one_ne_zero (α := ℝ)) (-(!₂[t1, t2] : Plane))
  rw [h1, image_image] at h2
  convert h2 using 1
  simp

/-- the image of a five-point set, corner by corner (the corners of the target in any order) -/
theorem image5_perm {α β : Type*} (f : α → β) {a0 a1 a2 a3 a4 : α} {T : Set β} (b0 b1 b2 b3 b4 : β)
    (h0 : f a0 = b0) (h1 : f a1 = b1) (h2 : f a2 = b2) (h3 : f a3 = b3) (h4 : f a4 = b4)
    (hT : ({b0, b1, b2, b3, b4} : Set β) = T) : f '' {a0, a1, a2, a3, a4} = T := by
  rw [← hT]
  simp [image_insert_eq, h0, h1, h2, h3, h4]

/-- **Proposition 3 for an affine image that is a tile.** `S`: the corners of `P`; `v = (e₁, e₂, h)`, `h > 0`: the
lateral vector; `p ↦ M p + t` an affine map taking `S` onto the corner set `T` of a polygon that tiles the plane, with
`Mᵀ M = μ (I − e eᵀ / |v|²)`, `μ > 0` (so `M P` is similar to the projection `P′` of `P` along `v`; the three equations
are multiplied by `|v|²`). Then the prism over `P` with lateral vector `v` fills space. -/
theorem columns_fillsSpace_of_affine {S T : Set (ℝ × ℝ)} (hS : S.Finite) {e₁ e₂ h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ)
    {m11 m12 m21 m22 t1 t2 : ℝ}
    (h11 : (m11 ^ 2 + m21 ^ 2) * (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) = μ * (e₂ ^ 2 + h ^ 2))
    (h12 : (m11 * m12 + m21 * m22) * (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) = -(μ * (e₁ * e₂)))
    (h22 : (m12 ^ 2 + m22 ^ 2) * (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) = μ * (e₁ ^ 2 + h ^ 2))
    (hST : (fun p : ℝ × ℝ => (m11 * p.1 + m12 * p.2 + t1, m21 * p.1 + m22 * p.2 + t2)) '' S = T)
    (hT : TilesPlane (toPl '' convexHull ℝ T)) : FillsSpace (inclPrism S e₁ e₂ h) := by
  have hD : 0 < e₁ ^ 2 + e₂ ^ 2 + h ^ 2 := by positivity
  refine columns_fillsSpace_similar hS hh hμ ?_ ?_ ?_ (tilesPlane_linP_of_affine hST hT)
  · rw [eq_comm, ← div_eq_iff hD.ne'] at h11
    rw [← h11]; field_simp; ring
  · rw [eq_comm, ← div_eq_iff hD.ne'] at h12
    rw [← h12]; field_simp
  · rw [eq_comm, ← div_eq_iff hD.ne'] at h22
    rw [← h22]; field_simp; ring

/-- the larger eigenvalue of the symmetric matrix `[[k11, k12], [k12, k22]]` -/
noncomputable def topEig (k11 k12 k22 : ℝ) : ℝ :=
  (k11 + k22 + Real.sqrt ((k11 - k22) ^ 2 + 4 * k12 ^ 2)) / 2

/-- **Proposition 3 for every affine image that is a tile, the lean written out** ("up to similarity, every affine
image of P is a P′ for some lean"). `S`: the corners of `P`; `p ↦ M p + t` an invertible affine map taking `S` onto
the corner set `T` of a polygon that tiles the plane; `K = Mᵀ M = [[k11, k12], [k12, k22]]`, not a multiple of the
identity with the lean direction lost (`k12 ≠ 0` or `k11 < k22`), `μ` its larger eigenvalue. Then the prism over `P`
with lateral vector any positive multiple of `(μ − k11, −k12, √((μ − k11)(k11 + k22 − μ)))` fills space. -/
theorem columns_fillsSpace_of_affine_image {S T : Set (ℝ × ℝ)} (hS : S.Finite) {m11 m12 m21 m22 t1 t2 : ℝ}
    (hdet : m11 * m22 - m12 * m21 ≠ 0) {k11 k12 k22 : ℝ} (hk11 : k11 = m11 ^ 2 + m21 ^ 2)
    (hk12 : k12 = m11 * m12 + m21 * m22) (hk22 : k22 = m12 ^ 2 + m22 ^ 2) (hk : k12 ≠ 0 ∨ k11 < k22)
    (hST : (fun p : ℝ × ℝ => (m11 * p.1 + m12 * p.2 + t1, m21 * p.1 + m22 * p.2 + t2)) '' S = T)
    (hT : TilesPlane (toPl '' convexHull ℝ T)) {s : ℝ} (hs : 0 < s) :
    FillsSpace (inclPrism S (s * (topEig k11 k12 k22 - k11)) (s * (-k12))
      (s * Real.sqrt ((topEig k11 k12 k22 - k11) * (k11 + k22 - topEig k11 k12 k22)))) := by
  have hdisc : 0 ≤ (k11 - k22) ^ 2 + 4 * k12 ^ 2 := by positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt ((k11 - k22) ^ 2 + 4 * k12 ^ 2) := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; exact Real.sqrt_nonneg _
  have hR2 : R * R = (k11 - k22) ^ 2 + 4 * k12 ^ 2 := by rw [hR]; exact Real.mul_self_sqrt hdisc
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = topEig k11 k12 k22 := ⟨_, rfl⟩
  have hμR : μ = (k11 + k22 + R) / 2 := by rw [hμ, hR]; rfl
  have hC : (μ - k11) * (μ - k22) = k12 ^ 2 := by rw [hμR]; linear_combination (1 / 4) * hR2
  have hx : 0 < μ - k11 := by
    rw [hμR]
    rcases hk with h | h
    · have h4 : 0 < 4 * k12 ^ 2 := by positivity
      by_contra hneg
      have h1 : R ≤ k11 - k22 := by linarith
      nlinarith [mul_le_mul h1 h1 hR0 (hR0.trans h1)]
    · linarith
  have hk11' : 0 ≤ k11 := by rw [hk11]; positivity
  have hμ0 : 0 < μ := by linarith
  have hdetK : k11 * k22 - k12 ^ 2 = (m11 * m22 - m12 * m21) ^ 2 := by rw [hk11, hk12, hk22]; ring
  have hlam : 0 < k11 + k22 - μ := by
    have h1 : (k11 + k22 - μ) * μ = (m11 * m22 - m12 * m21) ^ 2 := by rw [← hdetK]; linear_combination -hC
    have h2 : 0 < (m11 * m22 - m12 * m21) ^ 2 := by positivity
    rw [← h1] at h2
    by_contra hneg
    nlinarith [mul_nonneg (by linarith : 0 ≤ μ - (k11 + k22)) hμ0.le]
  obtain ⟨h0, hh0d⟩ : ∃ h0 : ℝ, h0 = Real.sqrt ((μ - k11) * (k11 + k22 - μ)) := ⟨_, rfl⟩
  have hprod : 0 < (μ - k11) * (k11 + k22 - μ) := mul_pos hx hlam
  have hh0 : h0 * h0 = (μ - k11) * (k11 + k22 - μ) := by rw [hh0d]; exact Real.mul_self_sqrt hprod.le
  have hh0p : 0 < h0 := by rw [hh0d]; exact Real.sqrt_pos.mpr hprod
  rw [← hμ, ← hh0d]
  subst hk11 hk12 hk22
  refine columns_fillsSpace_of_affine hS (mul_pos hs hh0p) hμ0 ?_ ?_ ?_ hST hT
  · linear_combination s ^ 2 * (μ - (m11 ^ 2 + m21 ^ 2)) * hC + s ^ 2 * (m11 ^ 2 + m21 ^ 2 - μ) * hh0
  · linear_combination -(m11 * m12 + m21 * m22) * s ^ 2 * hC + (m11 * m12 + m21 * m22) * s ^ 2 * hh0
  · linear_combination -(m12 ^ 2 + m22 ^ 2) * s ^ 2 * hC + (m12 ^ 2 + m22 ^ 2 - μ) * s ^ 2 * hh0

/-- the inclined 7-II prism of this entry is the prism of this file over the type-2 corners -/
theorem goldberg7IIi_eq_inclPrism (a2 b1 b2 l H κ₁ κ₂ : ℝ) :
    goldberg7IIi a2 b1 b2 l H κ₁ κ₂ = inclPrism (t2S a2 b1 b2 l) (κ₁ * H) (κ₂ * H) H := rfl

end GoldbergRevisited
