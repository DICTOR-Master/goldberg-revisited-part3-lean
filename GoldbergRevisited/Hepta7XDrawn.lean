module

public import GoldbergRevisited.HeptaHex
public import GoldbergRevisited.Hepta7III

@[expose] public section

/-!
# Goldberg's 7-X and 7-X-0 as he drew them: halves of the symmetric type-3 prism

M. Goldberg, On the space-filling heptahedra, Geom. Dedicata 7 (1978), table p. 176: "7-X, Ungulated pentagonal prism,
F20, 15 edges, ½ of pentagonal prism" and "7-X-0, Ungulated pentagonal prism, F22, 14 edges, ½ of pentagonal prism"
(drawings only). His Section 4 halves a prism on a plane-filling pentagon with an axis of symmetry by a plane through
that axis; the text names no pentagon for 7-X. Both drawings show an upright prism on a mirror-symmetric pentagon whose
walls are not parallel. Written as `D = α u + β v` from the midpoint of the back edge (`u` along the back edge, `v` to the
apex; ratios along parallel lines survive his parallel projection), the drawn pentagons give `α` = 1.52, 1.57, 1.53, 1.59
(7-X-0, top and bottom) and 1.50, 1.59, 1.51, 1.64 (7-X), as the symmetric type-3 pentagon (`α = 3/2`, `β = 1/2`) and
neither the house (`α = 1`) nor the type-1 pentagon of `goldberg7X0` (`α = 2`). The 7-X-0 cut passes a top and a bottom
corner of the back edge and the middle of the apex edge, and meets the near top edge at 0.26 of its length and the near
bottom edge at 0.67: the type-3 half below predicts 1/3 and 2/3, the type-1 half 1/2 and 1/2. The 7-X drawing is a sketch
(its five cut points lie within 14 px of a plane in a 500 px drawing): they cross the apex edge at 0.45 of the height and
give slopes `m` from 1.5 h to 3.3 h, all in the 7-X range `m > h` below. That pentagon is Part III's type-3 pentagon at
`e = 1/2` (`t3Pts`), with its mirror `x = 0` and its apex at the origin.

The right prism `t3 (1/2) h` has the half-turn `sigA h 0 : (x, y, z) ↦ (-x, y, h - z)` about the line `x = 0`, `z = h/2`.
Every plane `m x + z = h/2` through that line halves the prism into two congruent space-fillers (`fillsSpace_half`, with
`goldberg7III_fillsSpace`). Computed exactly (the study's x7x_exact.py, frame `(x, y/√3, z)`): `m = h`, the plane through
the corners `(-1/2, -√3/2, h)` and `(1/2, -√3/2, 0)`, gives 9 corners, 14 edges, faces 3 pentagons, 1 quadrilateral and 3
triangles (Goldberg's 7-X-0, F22); every `m > h` gives 10 corners, 15 edges, 3 pentagons, 3 quadrilaterals and 1 triangle
(Goldberg's 7-X, F20); `2h/3 < m < h` gives octahedra and `m < 2h/3` the truncated prisms 7-III-s.
-/

namespace GoldbergRevisited

open Set

section Type3Half

variable {h : ℝ}

/-- picks the listed corner of the type-3 prism equal to the goal's point -/
macro "pick_t3" : tactic => `(tactic| (
  simp only [t3Pts, mem_insert_iff, mem_singleton_iff, true_or, or_true]
  all_goals repeat (first
    | (left; ext i; fin_cases i <;> simp [isoR_coord, halfTurnY, dL] <;> ring1)
    | right)
  all_goals (ext i; fin_cases i <;> simp [isoR_coord, halfTurnY, dL] <;> ring1)))

theorem sigA_t3_sub : sigA h 0 '' t3 (1 / 2) h ⊆ t3 (1 / 2) h := by
  rw [t3, image_hull]
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨v, hv, rfl⟩
  simp only [t3Pts, mem_insert_iff, mem_singleton_iff] at hv
  apply subset_convexHull
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [t3Pts, sigA] <;> pick_t3

/-- **every plane through the 2-fold axis halves the symmetric type-3 prism into space-fillers** -/
theorem t3Half_fillsSpace (hh : 0 < h) (m : ℝ) :
    FillsSpace (t3 (1 / 2) h ∩ {z | inner ℝ (!₂[m, 0, 1] : Space) z ≤ h / 2}) := by
  have hQ : FillsSpace (t3 (1 / 2) h) := goldberg7III_fillsSpace (by norm_num) (by norm_num) hh
  refine fillsSpace_half hQ (isCompact_t3 _ _) (convex_t3 _ _) (sigA h 0)
    (image_eq_of_invol (sigA_sigA (L := h) 0) sigA_t3_sub) (sigA_sigA (L := h) 0) ?_ (h / 2) ?_
  · intro h0
    have := congrArg (fun z : Space => z 2) h0
    simp at this
  · intro z; simp [inner3, sigA, isoR_coord, halfTurnY, dL]; ring

variable (h)

/-- **Goldberg's 7-X as drawn** (`m > h`): the half of the right prism on the symmetric type-3 pentagon below the plane
`m x + z = h/2` through its 2-fold axis -/
def goldberg7Xdrawn (m : ℝ) : Set Space := t3 (1 / 2) h ∩ {z | inner ℝ (!₂[m, 0, 1] : Space) z ≤ h / 2}

/-- **Goldberg's 7-X-0 as drawn**: the same prism halved by the plane through its axis and the corners
`(-1/2, -√3/2, h)` and `(1/2, -√3/2, 0)` (`m = h`) -/
def goldberg7X0drawn : Set Space := goldberg7Xdrawn h h

variable {h}

/-- for every slope `m` (Goldberg's 7-X is `m > h`) -/
theorem goldberg7Xdrawn_fillsSpace (hh : 0 < h) (m : ℝ) : FillsSpace (goldberg7Xdrawn h m) :=
  t3Half_fillsSpace hh m

theorem goldberg7X0drawn_fillsSpace (hh : 0 < h) : FillsSpace (goldberg7X0drawn h) :=
  t3Half_fillsSpace hh h

end Type3Half

end GoldbergRevisited
