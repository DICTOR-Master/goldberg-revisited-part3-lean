module

public import GoldbergRevisited.Columns
public import GoldbergRevisited.Hepta7IIIC
public import GoldbergRevisited.Hepta7VT
public import GoldbergRevisited.Hepta7Vp52  -- lane import (scripts/chain_all.py)

@[expose] public section

/-! The pentagons of types 2, 3, 4 and 5 tile the plane (Goldberg Revisited Part III, 20 Dec 2026).

The tilings of space by the right prisms 7-II, 7-III, 7-IV and 7-V of this entry use motions that keep the vertical
direction (a motion of the plane, and a lattice whose third vector is vertical). A horizontal slice
(`tilesPlane_of_rightPrism`) is a tiling of the plane by the pentagon: every convex pentagon of type 2, 3, 4, 5 in the
normal form of the entry tiles the plane (`t2_tilesPlane`, `t3_tilesPlane`, `t4_tilesPlane`, `t5_tilesPlane`), in the
sense of `TilesPlane`. These are the tiles that Proposition 3 (columns) needs. With Claude (Anthropic). -/

namespace GoldbergRevisited

open Set

theorem hor_eq_iff {w w' : Space} : hor w = hor w' ↔ w 0 = w' 0 ∧ w 1 = w' 1 := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun q : Plane => q 0) h, by simpa using congrArg (fun q : Plane => q 1) h⟩
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i <;> simp [h0, h1]

/-- a motion that keeps the heights and vertical lines, followed by a translation, shifts the heights and keeps
vertical lines -/
theorem slab_trans (f : Space ≃ᵃⁱ[ℝ] Space) (t : Space) (h2 : ∀ w, (f w) 2 = w 2)
    (hh : ∀ w w', hor w = hor w' → hor (f w) = hor (f w')) :
    (∃ c : ℝ, ∀ w, ((f.trans (AffineIsometryEquiv.constVAdd ℝ Space t)) w) 2 = w 2 + c) ∧
      ∀ w w', hor w = hor w' →
        hor ((f.trans (AffineIsometryEquiv.constVAdd ℝ Space t)) w) =
          hor ((f.trans (AffineIsometryEquiv.constVAdd ℝ Space t)) w') := by
  refine ⟨⟨t 2, fun w => by simp [vadd_eq_add, h2, add_comm]⟩, fun w w' h => ?_⟩
  obtain ⟨h0, h1⟩ := hor_eq_iff.mp (hh w w' h)
  ext i; fin_cases i <;> simp [vadd_eq_add, h0, h1]

/-! ### Type 2 -/

section T2
variable {a2 b1 b2 l : ℝ}

/-- **every convex type-2 pentagon in normal form tiles the plane** -/
theorem t2_tilesPlane (hl0 : 0 < l) (hl1 : l < 1)
    (hc : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l)) :
    TilesPlane (toPl '' convexHull ℝ (t2S a2 b1 b2 l)) := by
  have hσ : ∀ k : Fin 4, (fun _ : Fin 4 => (1 : ℝ)) k = 1 ∨ (fun _ : Fin 4 => (1 : ℝ)) k = -1 := fun _ => Or.inl rfl
  have hT := t2_tilingS (σ := fun _ => 1) hσ hl0 hl1 one_pos hc
  have key : ∀ p : Fin 4 × (Fin 3 → ℤ), _ := fun p =>
    slab_trans (t2cellS a2 b1 b2 1 (fun _ => 1) hσ p.1) (latR (t2b a2 b2 1) p.2)
      (fun w => by simp [t2cellS, isoR_coord, dg])
      (fun w w' h => by
        obtain ⟨h0, h1⟩ := hor_eq_iff.mp h
        ext i; fin_cases i <;> simp [t2cellS, isoR_coord, dg, h0, h1])
  exact tilesPlane_of_rightPrism (by simp [t2S]) one_pos hT (fun p => (key p).1) (fun p => (key p).2)

end T2

/-! ### Type 3 -/

section T3
variable {e : ℝ}

/-- the corners of the type-3 pentagon in normal form -/
def t3S (e : ℝ) : Set (ℝ × ℝ) :=
  {(0, 0), (e/2 - 1, -sq3*e/2), (-1/2, -sq3/2), (1/2, -sq3/2), (e/2 + 1/2, sq3*e/2 - sq3/2)}

theorem t3_eq_prism (e h : ℝ) : t3 e h = convexHull ℝ (liftP 0 '' t3S e ∪ liftP h '' t3S e) := by
  unfold t3
  congr 1
  ext z
  simp only [t3Pts, t3S, liftP, image_insert_eq, image_singleton, mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

/-- **every type-3 pentagon in normal form (`0 < e < 1`) tiles the plane** -/
theorem t3_tilesPlane (he0 : 0 < e) (he1 : 0 < 1 - e) : TilesPlane (toPl '' convexHull ℝ (t3S e)) := by
  have hT := t3_isTiling he0 he1 one_pos
  rw [t3_eq_prism] at hT
  have key : ∀ p : Fin 3 × (Fin 3 → ℤ), _ := fun p =>
    slab_trans (t3Fam p.1) (latR (t3B 1) p.2)
      (fun w => by
        obtain ⟨k, x⟩ := p
        fin_cases k <;> simp [t3Fam, tt0_apply, tt1_apply, tt2_apply])
      (fun w w' h => by
        obtain ⟨h0, h1⟩ := hor_eq_iff.mp h
        obtain ⟨k, x⟩ := p
        fin_cases k <;> (ext i; fin_cases i <;> simp [t3Fam, tt0_apply, tt1_apply, tt2_apply, h0, h1]))
  exact tilesPlane_of_rightPrism (by simp [t3S]) one_pos hT (fun p => (key p).1) (fun p => (key p).2)

end T3

/-! ### Type 4 -/

section T4
variable {b1 b2 : ℝ}

/-- the corners of the type-4 pentagon in normal form -/
def t4S (b1 b2 : ℝ) : Set (ℝ × ℝ) := {(0, 0), (b1, b2), (1, 0), (b2 + 1, 1 - b1), (-b2, b1)}

theorem t4_eq_prism (b1 b2 h : ℝ) : t4 b1 b2 h = convexHull ℝ (liftP 0 '' t4S b1 b2 ∪ liftP h '' t4S b1 b2) := by
  unfold t4
  congr 1
  ext z
  simp only [t4Pts, t4S, liftP, image_insert_eq, image_singleton, mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

/-- **every type-4 pentagon in normal form tiles the plane** -/
theorem t4_tilesPlane (hb2 : 0 ≤ -b2) (hb12 : 0 < b1 + b2) (hb3 : 0 < 1 - b1 + b2) :
    TilesPlane (toPl '' convexHull ℝ (t4S b1 b2)) := by
  have hT := t4_isTiling hb2 hb12 hb3 one_pos
  rw [t4_eq_prism] at hT
  have key : ∀ p : Fin 4 × (Fin 3 → ℤ), _ := fun p =>
    slab_trans (t4Fam p.1) (latR (t4B 1) p.2)
      (fun w => by
        obtain ⟨k, x⟩ := p
        fin_cases k <;> simp [t4Fam, tm0_apply, tm1_apply, tm2_apply, tm3_apply])
      (fun w w' h => by
        obtain ⟨h0, h1⟩ := hor_eq_iff.mp h
        obtain ⟨k, x⟩ := p
        fin_cases k <;>
          (ext i; fin_cases i <;> simp [t4Fam, tm0_apply, tm1_apply, tm2_apply, tm3_apply, h0, h1]))
  exact tilesPlane_of_rightPrism (by simp [t4S]) one_pos hT (fun p => (key p).1) (fun p => (key p).2)

end T4

/-! ### Type 5 -/

section T5
variable {c1 c2 : ℝ}

/-- the corners of the type-5 pentagon in normal form -/
def t5S (c1 c2 : ℝ) : Set (ℝ × ℝ) :=
  {(0, 0), (1/2, -sq3/2), (c1, c2), (3*c1/2 - sq3*c2/2 - 1, sq3*c1/2 + 3*c2/2), (1, 0)}

theorem t5_eq_prism (c1 c2 h : ℝ) : t5 c1 c2 h = convexHull ℝ (liftP 0 '' t5S c1 c2 ∪ liftP h '' t5S c1 c2) := by
  unfold t5
  congr 1
  ext z
  simp only [t5Pts, t5S, liftP, image_insert_eq, image_singleton, mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

/-- **every type-5 pentagon in normal form tiles the plane** -/
theorem t5_tilesPlane (hB : 0 < sq3 * c1 + c2) (hE : 0 < -(sq3 * c1 + 3 * c2))
    (hD : 0 < sq3 * (c1 ^ 2 - c1 + c2 ^ 2) + c2) : TilesPlane (toPl '' convexHull ℝ (t5S c1 c2)) := by
  have hT := t5_isTiling hB hE hD one_pos
  rw [t5_eq_prism] at hT
  have key : ∀ p : Fin 6 × (Fin 3 → ℤ), _ := fun p =>
    slab_trans (t5Fam p.1) (latR (t5B c1 c2 1) p.2)
      (fun w => by
        obtain ⟨k, x⟩ := p
        fin_cases k <;> simp [t5Fam, tf0_apply, tf1_apply, tf2_apply, tf3_apply, tf4_apply, tf5_apply])
      (fun w w' h => by
        obtain ⟨h0, h1⟩ := hor_eq_iff.mp h
        obtain ⟨k, x⟩ := p
        fin_cases k <;>
          (ext i; fin_cases i <;>
            simp [t5Fam, tf0_apply, tf1_apply, tf2_apply, tf3_apply, tf4_apply, tf5_apply, h0, h1]))
  exact tilesPlane_of_rightPrism (by simp [t5S]) one_pos hT (fun p => (key p).1) (fun p => (key p).2)

end T5

end GoldbergRevisited
