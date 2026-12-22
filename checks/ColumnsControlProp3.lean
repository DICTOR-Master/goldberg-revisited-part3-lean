module

public import GoldbergRevisited.ColumnsTypes
/-! Failing controls for Proposition 3 (columns) and its lemmas: perturbed statements, each "proved" by the true
theorem. Every `example` below must be REJECTED (five errors). Run: `lake env lean checks/ColumnsControlProp3.lean`. -/
open GoldbergRevisited Set

-- Proposition 3 with the base itself, not the squeezed base, tiling the plane
example {S : Set (ℝ × ℝ)} (hS : S.Finite) {e₁ e₂ h : ℝ} (hh : 0 < h)
    (ht : TilesPlane (toPl '' convexHull ℝ S)) : FillsSpace (inclPrism S e₁ e₂ h) :=
  columns_fillsSpace hS hh ht

-- Proposition 3 in a frame whose first Gram equation is wrong (no squeeze along the first axis)
example {S : Set (ℝ × ℝ)} (hS : S.Finite) {e₁ e₂ h : ℝ} (hh : 0 < h) {m11 m12 m21 m22 : ℝ}
    (h11 : m11 ^ 2 + m21 ^ 2 = 1)
    (h12 : m11 * m12 + m21 * m22 = -(e₁ * e₂) / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2))
    (h22 : m12 ^ 2 + m22 ^ 2 = 1 - e₂ ^ 2 / (e₁ ^ 2 + e₂ ^ 2 + h ^ 2))
    (ht : TilesPlane (linP m11 m12 m21 m22 '' convexHull ℝ S)) : FillsSpace (inclPrism S e₁ e₂ h) :=
  columns_fillsSpace_of_frame hS hh h11 h12 h22 ht

-- Proposition 3 without the height being positive
example {S : Set (ℝ × ℝ)} (hS : S.Finite) {e₁ e₂ h : ℝ} (hh : 0 ≤ h)
    (ht : TilesPlane (squeeze e₁ e₂ h '' convexHull ℝ S)) : FillsSpace (inclPrism S e₁ e₂ h) :=
  columns_fillsSpace hS hh ht

-- the column lemma with the stacking period not positive
example {ι : Type} {Q : Set Plane} {γ : ι → Plane ≃ᵃⁱ[ℝ] Plane} (hQ : IsTiling2 Q γ)
    {a : Plane → ℝ} (ha : Continuous a) {L : ℝ} (hL : 0 ≤ L) {C : Set Space}
    (hC : ∀ w, w ∈ C ↔ hor w ∈ Q ∧ a (hor w) ≤ w 2 ∧ w 2 ≤ a (hor w) + L)
    (hCc : IsCompact C) (hCv : Convex ℝ C) :
    IsTiling C (fun p : ι × ℤ => colExt (γ p.1) ((p.2 : ℝ) * L)) :=
  column_tiling hQ ha hL hC hCc hCv

-- a type-4 pentagon outside the normal form (b₂ > 0)
example : TilesPlane (toPl '' convexHull ℝ (t4S (7/13) (1/13))) :=
  t4_tilesPlane (by norm_num) (by norm_num) (by norm_num)
