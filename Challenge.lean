module
public import Mathlib
@[expose] public section
/-!
# Goldberg Revisited, Part III: Goldberg's space-filling heptahedra fill space, for all parameters in the stated ranges (statements)

**What "fills space" means here** (as in Parts I and II). `IsTiling P g` (for a family `g : ι → Space ≃ᵃⁱ[ℝ] Space` of
isometries of Euclidean 3-space) says: `P` is a convex body (compact, convex, with non-empty interior); the index type
is countable; the copies `g i '' P` cover space; they have pairwise disjoint interiors; and they are locally finite.
`FillsSpace P` says that some such family exists.

**The pieces.** M. Goldberg, "On the space-filling heptahedra", Geom. Dedicata 7 (1978) 175–184 (table pp. 176–180),
fifty-six symbols in thirty-five classes, 7-I to 7-XXXV. Each piece is the convex hull of its corners, or the part of a
parent solid cut off by planes, rebuilt from Goldberg's constructions, each family with its free parameters
(definitions in the namespace `GoldbergRevisited.Heptahedra` below). The pentagonal prisms 7-I to 7-IX are stated for
right prisms over every convex pentagon of the type in a normal form (7-I also inclined, 7-II also inclined along or
across the glide axis of its tiling, types 3 and 4 also turned and scaled in the plane about a corner; 7-II-s over every symmetric type-2 base); the forms with suffix -0, -1, -2
and -s-0 are members of the family theorems or have their own. Version 2 adds Proposition 3 (columns, every convex
polygon) and the exact convex ranges of the normal forms of types 2 and 6 to 9 (`t2_convex_iff` ... `t9_convex`). 7-X-0, 7-XV and 7-XV-0 are reconstructions (the text gives no
construction for them); 7-X and 7-X-0 are also stated as Goldberg drew them (`goldberg7Xdrawn`, `goldberg7X0drawn`). The definitions block begins with the Part I and Part II definitions, unchanged, because the
Part III statements use `Space`, `FillsSpace` and helpers from them.
-/
namespace GoldbergRevisited
open Set
abbrev Space := EuclideanSpace ℝ (Fin 3)
def IsConvexBody (P : Set Space) : Prop :=
  IsCompact P ∧ Convex ℝ P ∧ (interior P).Nonempty
def IsTiling {ι : Type} (P : Set Space) (g : ι → Space ≃ᵃⁱ[ℝ] Space) : Prop :=
  IsConvexBody P ∧ Countable ι ∧ (⋃ i, g i '' P) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' P)) (interior (g j '' P))) ∧
    ∀ B : Set Space, Bornology.IsBounded B → {i | (g i '' P ∩ B).Nonempty}.Finite
def FillsSpace (P : Set Space) : Prop :=
  ∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g
noncomputable def intShift (x : Fin 3 → ℤ) : Space ≃ᵃⁱ[ℝ] Space :=
  AffineIsometryEquiv.constVAdd ℝ Space (WithLp.toLp 2 fun i => (x i : ℝ))
def cubePyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, 0], !₂[1, 1, 0], !₂[0, 1, 0], !₂[1 / 2, 1 / 2, 1 / 2]}
def goldberg5II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 3 * (s * p)], !₂[0, q, 2 * (s * p)]}
def goldberg5III (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r, s, s], !₂[r + s, r + s, 2 * s], !₂[s, r, s],
    !₂[(r + 2 * s) / 2, (r + 2 * s) / 2, (r + 2 * s) / 2]}
def trdTrapezoidPyramid : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, -(√3 / 3), -(√6 / 12)], !₂[0, -(√3 / 3), √6 / 12],
    !₂[1 / 2, -(√3 / 6), -(√6 / 6)], !₂[1 / 2, -(√3 / 6), √6 / 6]}
def goldberg5IV (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[r + 2 * s, r + 2 * s, r + 2 * s], !₂[r + s, 2 * s, r + s], !₂[s, s, r],
    !₂[2 * s, r + s, r + s]}
def goldberg5V : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1 / 2, -1 / 2, 1 / 2]}
def goldberg5VI0 : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[1 / 2, 1 / 2, 1 / 2]}
def goldberg5VII : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 0, 1 / 2], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[1, 0, 0],
    !₂[1 / 2, 0, 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2]}
def goldberg5I (b₁ c₁ c₂ d₁ d₂ d₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, d₃], !₂[b₁ + d₁, d₂, d₃],
    !₂[c₁ + d₁, c₂ + d₂, d₃]}
def goldberg5II1 (p q s h₀ : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[-p, 0, 2 * h₀ + s * p], !₂[0, q, 2 * h₀],
    !₂[p, 0, 2 * h₀ - s * p]}
def goldberg5VI1 (k : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, 0, 0],
    !₂[k / 2, 1 / 2, 1 / 2], !₂[-(k / 2), -1 / 2, 1 / 2]}
def goldberg5VIII1 (h c W : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[W / 2 - h * c / 2, 0, 0],
    !₂[W / 2 + h * c / 2, h, 0], !₂[W / 2 - h * c / 2, 0, h]}
def goldberg5VIII0 (h c : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, h, 0], !₂[h * c, 0, h], !₂[h * c, 0, 0], !₂[2 * (h * c), h, 0]}
def goldberg5IX (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 1 - a, -1], !₂[1, a - 1, -1], !₂[0, 0, 0], !₂[-1, -1, -1], !₂[1, -1, -1]}
def goldberg5X (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1 - t, 1 + t, 1 - t], !₂[1 + t, 1 - t, t - 1], !₂[0, 0, 0], !₂[0, 2, 0], !₂[1, 1, -1]}
def goldberg5XI (a l : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[(1 - l) / 2, (1 - l) * √3 / 2, 2 * a * (1 - l)], !₂[0, 0, 3 * a / 2],
    !₂[1, 0, a], !₂[3 / 4, √3 / 4, 3 * a / 2], !₂[1 - l, 0, a + 2 * a * l]}
def goldberg5XII (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, 3 * a + h], !₂[1, 0, a + h],
    !₂[1 / 2, √3 / 2, 2 * a + h]}
def goldberg5XIII1 (a h k : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2],
    !₂[1, 0, a + h - k], !₂[1 / 2, √3 / 2, 2 * a + k]}
def goldberg5XIII0 (a h : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, a], !₂[1 / 2, √3 / 2, 2 * a], !₂[0, 0, (3 * a + h) / 2], !₂[1, 0, a + h]}
def goldberg5XIV1 (p q f : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q + f],
    !₂[1, 0, 2 * p + 2 * q + f], !₂[1 / 2, √3 / 2, p + q + f]}
def goldberg5XIV0 (p q : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[1, 0, p], !₂[1 / 2, √3 / 2, p + q], !₂[0, 0, 2 * p + q], !₂[1, 0, 2 * p + 2 * q]}
def goldberg6I (b₁ c₁ c₂ d₁ d₂ e₁ e₂ e₃ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[b₁, 0, 0], !₂[c₁, c₂, 0], !₂[d₁, d₂, 0], !₂[e₁, e₂, e₃], !₂[b₁ + e₁, e₂, e₃],
    !₂[c₁ + e₁, c₂ + e₂, e₃], !₂[d₁ + e₁, d₂ + e₂, e₃]}
def goldberg6II0 (p q s : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, 3 * (s * p)],
    !₂[0, q, 2 * (s * p)], !₂[0, -q, 2 * (s * p)]}
def goldberg6II1 (p q s h : ℝ) : Set Space :=
  convexHull ℝ {!₂[-p, 0, -(s * p)], !₂[0, q, 0], !₂[p, 0, s * p], !₂[0, -q, 0], !₂[-p, 0, h + s * p],
    !₂[0, q, h], !₂[p, 0, h - s * p], !₂[0, -q, h]}
def goldberg6III1 (X x₀ H m k : ℝ) : Set Space :=
  convexHull ℝ {!₂[k * m, m, 0], !₂[-(k * m), -m, 0], !₂[-(k * m), -m, H], !₂[k * m, m, H], !₂[x₀, m, 0],
    !₂[x₀, -m, 0], !₂[X, -m, H], !₂[X, m, H]}
def goldberg6III0 (X x₀ H m : ℝ) : Set Space :=
  convexHull ℝ {!₂[x₀, m, 0], !₂[-x₀, -m, 0], !₂[-x₀, -m, H], !₂[x₀, m, H], !₂[x₀, -m, 0], !₂[X, -m, H],
    !₂[X, m, H]}
def goldberg6IV1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, α - β + t],
    !₂[-1, 1, α + β + t], !₂[-1, -1, -α + β + t], !₂[1, -1, -α - β + t]}
def goldberg6IV0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β], !₂[1, 1, 3 * α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, α + β]}
def goldberg6V1 (α β t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[1, 1, -α - β + 2 * t], !₂[-1, 1, α - β + 2 * t], !₂[-1, -1, α + β + 2 * t], !₂[1, -1, -α + β + 2 * t]}
def goldberg6V0 (α β : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, α + β], !₂[-1, 1, -α + β], !₂[-1, -1, -α - β], !₂[1, -1, α - β],
    !₂[-1, 1, 3 * α + β], !₂[-1, -1, 3 * α + 3 * β], !₂[1, -1, α + 3 * β]}
def goldberg6XVIII (w b c L dx : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-w, 0, 0], !₂[w, b, 0], !₂[dx + w, b, L], !₂[-w, b, 0],
    !₂[0, b + c, 0], !₂[dx / 2, b + c, L / 2]}
def goldberg6VI : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1], !₂[0, 0, 0]}
def goldberg6VII (r s : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r, s, s], !₂[r + s / 2, r / 2 + s, 3 * s / 2],
    !₂[r / 2 + s, r + s / 2, 3 * s / 2], !₂[r + s / 2, r / 4 + 5 * s / 4, r / 4 + 5 * s / 4],
    !₂[r / 4 + 5 * s / 4, r + s / 2, r / 4 + 5 * s / 4], !₂[r / 2 + s, r / 2 + s, r / 2 + s]}
def goldberg6X (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r + s, r + s, 2 * s],
    !₂[(a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2), 3 * s * (a + 1) / (a + 2)],
    !₂[r + 2 * s, r + 2 * s, r + 2 * s],
    !₂[3 * s * (a + 1) / (a + 2), (a * r + 2 * a * s + 2 * r + s) / (a + 2), (2 * a * r + a * s + r + 2 * s) / (a + 2)]}
def goldberg6VIII (r s a : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[s, r, s], !₂[r / 2 + s, r + s / 2, 3 * s / 2],
    !₂[(a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1), 3 * s / 2],
    !₂[3 * s / 2, r + s / 2, r / 2 + s],
    !₂[3 * s / 2, (a * r / 2 + a * s + r + s / 2) / (a + 1), (a * r + a * s / 2 + r / 2 + s) / (a + 1)],
    !₂[r / 2 + s, r / 2 + s, r / 2 + s]}
def goldberg6IX : Set Space :=
  convexHull ℝ {!₂[1, 1, 1], !₂[1, 1, -1], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 0]}
def goldberg6XI (m : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 1, 0], !₂[1, m, 0], !₂[0, 0, 1], !₂[0, 0, -1], !₂[-m, 1, 0]}
def goldberg6XII : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 1, 2], !₂[0, 0, 2], !₂[1, 1, 1], !₂[-1, 1, 1], !₂[1 / 2, 1 / 2, 2],
    !₂[-1 / 2, 1 / 2, 2], !₂[0, 3 / 2, 3 / 2]}
def goldberg6XIII : Set Space :=
  convexHull ℝ {!₂[1 / 2, 3 / 2, -1 / 2], !₂[-1 / 2, 3 / 2, 1 / 2], !₂[1, 1, -1 / 2], !₂[-1 / 2, 1, 1],
    !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[-1, 1, 1], !₂[0, 0, 0]}
def goldberg6XIV (a : ℝ) : Set Space :=
  convexHull ℝ {!₂[3 / 2, 1 / 2, -1 / 2], !₂[3 / 2, a + 1 / 2, -a - 1 / 2], !₂[1 / 2, 3 / 2, -1 / 2],
    !₂[-a - 1 / 2, 3 / 2, a + 1 / 2], !₂[1 / 2, 1 / 2, 1 / 2], !₂[1, 1, -1], !₂[0, 0, 0]}
def goldberg6XV (a h ζ : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[0, 0, (3 * a + h) / 2], !₂[1 / 2, √3 / 2, 2 * a], !₂[1 / 2, √3 / 2, 2 * a + h],
    !₂[(3 * a + h) / (2 * ζ - a - h) / 2, √3 / 2 * ((3 * a + h) / (2 * ζ - a - h)),
      (3 * a + h) / (2 * ζ - a - h) * (2 * ζ - 2 * a - h)],
    !₂[(3 * a + h) / (2 * ζ - a - h), 0, a * ((3 * a + h) / (2 * ζ - a - h))],
    !₂[(2 * a - ζ) / (4 * a + h - 2 * ζ) + (2 * a + h - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a + h - ζ) / (4 * a + h - 2 * ζ)), a * (6 * a + 2 * h - 3 * ζ) / (4 * a + h - 2 * ζ)],
    !₂[(2 * a + h - ζ) / (4 * a + h - 2 * ζ) + (2 * a - ζ) / (4 * a + h - 2 * ζ) / 2,
      √3 / 2 * ((2 * a - ζ) / (4 * a + h - 2 * ζ)),
      (a * (3 * a + h - ζ) + (a + h) * (3 * a + h - 2 * ζ)) / (4 * a + h - 2 * ζ)]}
def goldberg6XVI : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 1], !₂[0, 0, 1 / 2], !₂[0, 1 / 2, 0]}
def goldberg6XVII (t : ℝ) : Set Space :=
  convexHull ℝ {!₂[1, 0, 0], !₂[0, 0, 0], !₂[t / (t + 2), 0, 1 / (t + 2)], !₂[0, 1 / 2, 0],
    !₂[-t / (t + 2), 1 / (t + 2), 0], !₂[0, 1, 1]}
def goldberg6XIX (w c L dx e : ℝ) : Set Space :=
  convexHull ℝ {!₂[w, 0, 0], !₂[dx + w, 0, L], !₂[-e, 0, 0], !₂[dx + e, 0, L], !₂[0, c, 0], !₂[dx / 2, c, L / 2],
    !₂[dx + e, c * (w - e) / w, L], !₂[-e, c * (w - e) / w, 0]}
def goldberg6XX : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, 1, 1], !₂[0, 1 / 2, 0]}
def goldberg6XX0 (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 0, 1], !₂[0, lam, 1], !₂[0, lam / 2, 0]}
def goldberg6XXI (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[0, 0, 0], !₂[2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3, 2 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 4 / 3],
    !₂[2 * lam / 3 - 2 / 3, 2 * lam / 3 + 4 / 3, 2 * lam / 3 - 2 / 3], !₂[lam, lam, lam],
    !₂[4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3, 4 * lam / 3 - 1 / 3],
    !₂[5 * lam / 3 + 1 / 3, 5 * lam / 3 + 1 / 3, 5 * lam / 3 - 2 / 3],
    !₂[4 * lam / 3 - 1 / 3, 4 * lam / 3 + 2 / 3, 4 * lam / 3 - 1 / 3]}
namespace Heptahedra
open Set MeasureTheory
open scoped Pointwise
section
noncomputable def rdet (u v w : Space) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)
end
section
variable (f₁ : Space) (f₂ : Space) (f₃ : Space) (E : Space) (o : Space)
def hexPt (x₁ x₂ x₃ t : ℝ) : Space := o + x₁ • f₁ + x₂ • f₂ + x₃ • f₃ + t • E
end
section
variable (f₁ : Space) (f₂ : Space) (f₃ : Space) (E : Space) (o : Space) (s : ℝ)
def goldberg7I : Set Space :=
  convexHull ℝ {hexPt f₁ f₂ f₃ E o s (-1/2) (-1/2) 0, hexPt f₁ f₂ f₃ E o (1/2) (-1/2) (-1/2) 0,
    hexPt f₁ f₂ f₃ E o (1/2) (1/2) (-1/2) 0, hexPt f₁ f₂ f₃ E o (1/2) (1/2) (1/2) 0,
    hexPt f₁ f₂ f₃ E o (-s) (1/2) (1/2) 0,
    hexPt f₁ f₂ f₃ E o s (-1/2) (-1/2) 1, hexPt f₁ f₂ f₃ E o (1/2) (-1/2) (-1/2) 1,
    hexPt f₁ f₂ f₃ E o (1/2) (1/2) (-1/2) 1, hexPt f₁ f₂ f₃ E o (1/2) (1/2) (1/2) 1,
    hexPt f₁ f₂ f₃ E o (-s) (1/2) (1/2) 1}
end
section
variable (a : ℝ) (p : ℝ) (q : ℝ) (r : ℝ) (dx : ℝ) (L : ℝ)
def splPts : Set Space :=
  {!₂[-p, q, 0], !₂[-a, 0, 0], !₂[a, 0, 0], !₂[p, q, 0], !₂[0, r, 0],
    !₂[-p + dx, q, L], !₂[-a + dx, 0, L], !₂[a + dx, 0, L], !₂[p + dx, q, L], !₂[dx, r, L]}
end
section
variable (a : ℝ) (p : ℝ) (q : ℝ) (r : ℝ) (dx : ℝ) (L : ℝ)
def goldberg7Is (m : ℝ) : Set Space :=
  convexHull ℝ (splPts a p q r dx L) ∩ {z | inner ℝ (!₂[-m, 0, 1] : Space) z ≤ L / 2 - m * dx / 2}
end
section
def cr2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
end
section
def ConvexPos5 (A B C D E : ℝ × ℝ) : Prop :=
  0 < cr2 (B - A) (C - A) ∧ 0 < cr2 (B - A) (D - A) ∧ 0 < cr2 (B - A) (E - A) ∧
  0 < cr2 (C - B) (D - B) ∧ 0 < cr2 (C - B) (E - B) ∧ 0 < cr2 (C - B) (A - B) ∧
  0 < cr2 (D - C) (E - C) ∧ 0 < cr2 (D - C) (A - C) ∧ 0 < cr2 (D - C) (B - C) ∧
  0 < cr2 (E - D) (A - D) ∧ 0 < cr2 (E - D) (B - D) ∧ 0 < cr2 (E - D) (C - D) ∧
  0 < cr2 (A - E) (B - E) ∧ 0 < cr2 (A - E) (C - E) ∧ 0 < cr2 (A - E) (D - E)
end
section
def t2A (a2 _b1 _b2 _l : ℝ) : ℝ × ℝ := (0, a2)
end
section
def t2B (_a2 b1 b2 _l : ℝ) : ℝ × ℝ := (b1, b2)
end
section
def t2C (a2 b1 b2 l : ℝ) : ℝ × ℝ := (b1 - l * (2 + b1), b2 + l * (a2 - b2))
end
section
def t2D (a2 _b1 _b2 _l : ℝ) : ℝ × ℝ := (-1, -a2)
end
section
def t2E (a2 b1 b2 l : ℝ) : ℝ × ℝ := (b1 - l * (2 + b1) + 1, -(b2 + l * (a2 - b2)))
end
section
noncomputable def liftP (c : ℝ) (p : ℝ × ℝ) : Space := !₂[p.1, p.2, c]
end
section
def t2S (a2 b1 b2 l : ℝ) : Set (ℝ × ℝ) := {t2A a2 b1 b2 l, t2B a2 b1 b2 l, t2C a2 b1 b2 l, t2D a2 b1 b2 l, t2E a2 b1 b2 l}
end
section
def goldberg7II (a2 b1 b2 l H : ℝ) : Set Space :=
  convexHull ℝ (liftP 0 '' t2S a2 b1 b2 l ∪ liftP H '' t2S a2 b1 b2 l)
end
section
variable {a2 : ℝ} {b1 : ℝ} {b2 : ℝ} {l : ℝ} (H : ℝ) {c : ℝ} {s : ℝ} {o1 : ℝ} {o2 : ℝ}
def goldberg7IIs (k : ℝ) : Set Space :=
  goldberg7II (3/8) (-1/4) (5/8) (1/2) H ∩ {z | inner ℝ (!₂[k, -k, 1] : Space) z ≤ H / 2 - 5 / 8 * k}
end
section
def goldberg7IIi (a2 b1 b2 l H κ₁ κ₂ : ℝ) : Set Space :=
  convexHull ℝ (liftP 0 '' t2S a2 b1 b2 l ∪ (fun p : ℝ × ℝ => !₂[p.1 + κ₁ * H, p.2 + κ₂ * H, H]) '' t2S a2 b1 b2 l)
end
section
noncomputable def sq3 : ℝ := Real.sqrt 3
end
section
variable (e : ℝ) (h : ℝ)
def t3Pts : Set Space :=
  {!₂[0, 0, 0], !₂[e/2 - 1, -sq3*e/2, 0], !₂[-1/2, -sq3/2, 0], !₂[1/2, -sq3/2, 0], !₂[e/2 + 1/2, sq3*e/2 - sq3/2, 0],
    !₂[0, 0, h], !₂[e/2 - 1, -sq3*e/2, h], !₂[-1/2, -sq3/2, h], !₂[1/2, -sq3/2, h], !₂[e/2 + 1/2, sq3*e/2 - sq3/2, h]}
end
section
variable (e : ℝ) (h : ℝ)
def t3 : Set Space := convexHull ℝ (t3Pts e h)
end
section
variable (e : ℝ) (h : ℝ)
def goldberg7III : Set Space := t3 e h
end
section
variable (e : ℝ) (h : ℝ)
def t3CPts (c1 c2 : ℝ) : Set Space :=
  {!₂[0, 0, 0], !₂[c1*e/2 - c1 + sq3*c2*e/2, -sq3*c1*e/2 + c2*e/2 - c2, 0], !₂[-c1/2 + sq3*c2/2, -sq3*c1/2 - c2/2, 0], !₂[c1/2 + sq3*c2/2, -sq3*c1/2 + c2/2, 0], !₂[c1*e/2 + c1/2 - sq3*c2*e/2 + sq3*c2/2, sq3*c1*e/2 - sq3*c1/2 + c2*e/2 + c2/2, 0],
    !₂[0, 0, h], !₂[c1*e/2 - c1 + sq3*c2*e/2, -sq3*c1*e/2 + c2*e/2 - c2, h], !₂[-c1/2 + sq3*c2/2, -sq3*c1/2 - c2/2, h], !₂[c1/2 + sq3*c2/2, -sq3*c1/2 + c2/2, h], !₂[c1*e/2 + c1/2 - sq3*c2*e/2 + sq3*c2/2, sq3*c1*e/2 - sq3*c1/2 + c2*e/2 + c2/2, h]}
end
section
variable (h : ℝ)
def goldberg7IIIs (m : ℝ) : Set Space :=
  t3 (1 / 2) h ∩ {z | inner ℝ (!₂[-m, 0, 1] : Space) z ≤ h / 2}
end
section
variable (b1 : ℝ) (b2 : ℝ) (h : ℝ)
def t4Pts : Set Space :=
  {!₂[0, 0, 0], !₂[b1, b2, 0], !₂[1, 0, 0], !₂[b2 + 1, 1 - b1, 0], !₂[-b2, b1, 0],
    !₂[0, 0, h], !₂[b1, b2, h], !₂[1, 0, h], !₂[b2 + 1, 1 - b1, h], !₂[-b2, b1, h]}
end
section
variable (b1 : ℝ) (b2 : ℝ) (h : ℝ)
def t4 : Set Space := convexHull ℝ (t4Pts b1 b2 h)
end
section
variable (b1 : ℝ) (b2 : ℝ) (h : ℝ)
def goldberg7IV : Set Space := t4 b1 b2 h
end
section
variable (b1 : ℝ) (b2 : ℝ) (h : ℝ)
def t4CPts (c1 c2 : ℝ) : Set Space :=
  {!₂[0, 0, 0], !₂[c1 * b1 - c2 * b2, c2 * b1 + c1 * b2, 0], !₂[c1, c2, 0],
    !₂[c1 + (c2 * b1 + c1 * b2 - c2), c2 - (c1 * b1 - c2 * b2 - c1), 0], !₂[-(c2 * b1 + c1 * b2), c1 * b1 - c2 * b2, 0],
    !₂[0, 0, h], !₂[c1 * b1 - c2 * b2, c2 * b1 + c1 * b2, h], !₂[c1, c2, h],
    !₂[c1 + (c2 * b1 + c1 * b2 - c2), c2 - (c1 * b1 - c2 * b2 - c1), h], !₂[-(c2 * b1 + c1 * b2), c1 * b1 - c2 * b2, h]}
end
section
variable {b1 : ℝ} (b2 : ℝ) (h : ℝ)
def goldberg7IVs (m : ℝ) : Set Space :=
  t4 (1 / 2) b2 h ∩ {z | inner ℝ (!₂[-m, 0, 1] : Space) z ≤ h / 2 - m / 2}
end
section
variable (c1 : ℝ) (c2 : ℝ) (h : ℝ)
def t5Pts : Set Space :=
  {!₂[0, 0, 0], !₂[1/2, -sq3/2, 0], !₂[c1, c2, 0], !₂[3*c1/2 - sq3*c2/2 - 1, sq3*c1/2 + 3*c2/2, 0], !₂[1, 0, 0],
    !₂[0, 0, h], !₂[1/2, -sq3/2, h], !₂[c1, c2, h], !₂[3*c1/2 - sq3*c2/2 - 1, sq3*c1/2 + 3*c2/2, h], !₂[1, 0, h]}
end
section
variable (c1 : ℝ) (c2 : ℝ) (h : ℝ)
def t5 : Set Space := convexHull ℝ (t5Pts c1 c2 h)
end
section
variable (c1 : ℝ) (c2 : ℝ) (h : ℝ)
def goldberg7V : Set Space := t5 c1 c2 h
end
section
def t6A (t : ℝ) : ℝ × ℝ := (2*t^5 - 28*t^3 + 2*t, t^6 - 15*t^4 - 49*t^2 - 1)
end
section
def t6B (t : ℝ) : ℝ × ℝ := (-2*t^5 + 28*t^3 - 2*t, -3*t^6 - 55*t^4 - 21*t^2 - 1)
end
section
def t6C (t : ℝ) : ℝ × ℝ := (-2*t^5 + 28*t^3 - 2*t, -t^6 - 17*t^4 + 17*t^2 + 1)
end
section
def t6D (t : ℝ) : ℝ × ℝ := (-6*t^5 - 44*t^3 - 6*t, t^6 + 17*t^4 - 17*t^2 - 1)
end
section
def t6E (t : ℝ) : ℝ × ℝ := (-18*t^5 - 52*t^3 - 2*t, -3*t^6 - 7*t^4 - 37*t^2 - 1)
end
section
def t6S (t : ℝ) : Set (ℝ × ℝ) := {t6A t, t6B t, t6C t, t6D t, t6E t}
end
section
def goldberg7VI (t H : ℝ) : Set Space := convexHull ℝ (liftP 0 '' t6S t ∪ liftP H '' t6S t)
end
section
def t7A (t : ℝ) : ℝ × ℝ := (t^6 - 29*t^4 + 3*t^2 + 1, -t^7 - 15*t^5 - 11*t^3 + 3*t)
end
section
def t7B (t : ℝ) : ℝ × ℝ := (7*t^6 - 19*t^4 + 5*t^2 - 1, t^7 - 9*t^5 - 5*t^3 + 5*t)
end
section
def t7C (t : ℝ) : ℝ × ℝ := (-3*t^6 - 25*t^4 + 7*t^2 - 3, -t^7 + t^5 + 5*t^3 + 3*t)
end
section
def t7D (t : ℝ) : ℝ × ℝ := (-t^6 - 35*t^4 - 3*t^2 - 1, t^7 + 15*t^5 + 11*t^3 - 3*t)
end
section
def t7E (t : ℝ) : ℝ × ℝ := (-t^6 - 19*t^4 + 13*t^2 - 1, t^7 - t^5 - 5*t^3 - 3*t)
end
section
def t7S (t : ℝ) : Set (ℝ × ℝ) := {t7A t, t7B t, t7C t, t7D t, t7E t}
end
section
def goldberg7VII (t H : ℝ) : Set Space := convexHull ℝ (liftP 0 '' t7S t ∪ liftP H '' t7S t)
end
section
def t8A (t : ℝ) : ℝ × ℝ := (t^4 - 12*t^2 + 3, -6*t^3 - 6*t)
end
section
def t8B (t : ℝ) : ℝ × ℝ := (-t^4 - 8*t^2 + 9, 2*t^3 + 2*t)
end
section
def t8C (t : ℝ) : ℝ × ℝ := (t^4 + 4*t^2 + 3, 2*t^3 + 18*t)
end
section
def t8D (t : ℝ) : ℝ × ℝ := (-t^4 - 4*t^2 - 3, -2*t^3 + 14*t)
end
section
def t8E (t : ℝ) : ℝ × ℝ := (-t^4 - 20*t^2 - 3, -2*t^3 - 2*t)
end
section
def t8S (t : ℝ) : Set (ℝ × ℝ) := {t8A t, t8B t, t8C t, t8D t, t8E t}
end
section
def goldberg7VIII (t H : ℝ) : Set Space := convexHull ℝ (liftP 0 '' t8S t ∪ liftP H '' t8S t)
end
section
def t9P0A (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 3*w^8 + 8*w^7 - 2*w^6 + 12*w^5 + 2*w^4 + 8*w^3 + 3*w^2 + 2*w + 1, 0)
end
section
def t9P0B (w : ℝ) : ℝ × ℝ := (6*w^9 - 8*w^8 - 8*w^7 - 8*w^6 - 28*w^5 + 8*w^4 - 8*w^3 + 8*w^2 + 6*w, -4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w)
end
section
def t9P0C (w : ℝ) : ℝ × ℝ := (8*w^9 + 8*w^8 + 8*w^6 - 16*w^5 - 8*w^4 - 8*w^2 + 8*w, w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1)
end
section
def t9P0D (w : ℝ) : ℝ × ℝ := (0, -w^10 + 2*w^9 - 3*w^8 + 8*w^7 - 2*w^6 + 12*w^5 + 2*w^4 + 8*w^3 + 3*w^2 + 2*w + 1)
end
section
def t9P0E (w : ℝ) : ℝ × ℝ := (0, 0)
end
section
def t9P1A (w : ℝ) : ℝ × ℝ := (0, w^10 - 2*w^9 + 3*w^8 - 8*w^7 + 2*w^6 - 12*w^5 - 2*w^4 - 8*w^3 - 3*w^2 - 2*w - 1)
end
section
def t9P1B (w : ℝ) : ℝ × ℝ := (-4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w, -6*w^9 + 8*w^8 + 8*w^7 + 8*w^6 + 28*w^5 - 8*w^4 + 8*w^3 - 8*w^2 - 6*w)
end
section
def t9P1C (w : ℝ) : ℝ × ℝ := (w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)
end
section
def t9P1D (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 3*w^8 + 8*w^7 - 2*w^6 + 12*w^5 + 2*w^4 + 8*w^3 + 3*w^2 + 2*w + 1, 0)
end
section
def t9P1E (w : ℝ) : ℝ × ℝ := (0, 0)
end
section
def t9P2A (w : ℝ) : ℝ × ℝ := (10*w^9 - 16*w^8 - 8*w^7 - 16*w^6 - 36*w^5 + 16*w^4 - 8*w^3 + 16*w^2 + 10*w, w^10 - 6*w^9 - 21*w^8 + 8*w^7 - 22*w^6 + 28*w^5 + 22*w^4 + 8*w^3 + 21*w^2 - 6*w - 1)
end
section
def t9P2E (w : ℝ) : ℝ × ℝ := (6*w^9 - 8*w^8 - 8*w^7 - 8*w^6 - 28*w^5 + 8*w^4 - 8*w^3 + 8*w^2 + 6*w, -4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w)
end
section
def t9P2D (w : ℝ) : ℝ × ℝ := (w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)
end
section
def t9P2C (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 19*w^8 - 8*w^7 - 18*w^6 - 20*w^5 + 18*w^4 - 8*w^3 + 19*w^2 + 2*w + 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)
end
section
def t9P2B (w : ℝ) : ℝ × ℝ := (10*w^9 - 16*w^8 - 8*w^7 - 16*w^6 - 36*w^5 + 16*w^4 - 8*w^3 + 16*w^2 + 10*w, -10*w^9 - 24*w^8 - 8*w^7 - 24*w^6 + 4*w^5 + 24*w^4 - 8*w^3 + 24*w^2 - 10*w)
end
section
def t9P3A (w : ℝ) : ℝ × ℝ := (w^10 + 12*w^9 + 3*w^8 - 16*w^7 + 2*w^6 - 56*w^5 - 2*w^4 - 16*w^3 - 3*w^2 + 12*w - 1, w^10 - 29*w^8 - 30*w^6 + 30*w^4 + 29*w^2 - 1)
end
section
def t9P3B (w : ℝ) : ℝ × ℝ := (8*w^9 + 8*w^8 + 8*w^6 - 16*w^5 - 8*w^4 - 8*w^2 + 8*w, w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1)
end
section
def t9P3C (w : ℝ) : ℝ × ℝ := (6*w^9 - 8*w^8 - 8*w^7 - 8*w^6 - 28*w^5 + 8*w^4 - 8*w^3 + 8*w^2 + 6*w, -4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w)
end
section
def t9P3D (w : ℝ) : ℝ × ℝ := (14*w^9 - 8*w^7 - 44*w^5 - 8*w^3 + 14*w, 2*w^10 - 2*w^9 - 26*w^8 - 8*w^7 - 28*w^6 - 12*w^5 + 28*w^4 - 8*w^3 + 26*w^2 - 2*w - 2)
end
section
def t9P3E (w : ℝ) : ℝ × ℝ := (14*w^9 - 8*w^7 - 44*w^5 - 8*w^3 + 14*w, w^10 - 29*w^8 - 30*w^6 + 30*w^4 + 29*w^2 - 1)
end
section
def t9P4A (w : ℝ) : ℝ × ℝ := (-4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w, -w^10 - 10*w^9 + 5*w^8 - 8*w^7 + 6*w^6 + 4*w^5 - 6*w^4 - 8*w^3 - 5*w^2 - 10*w + 1)
end
section
def t9P4E (w : ℝ) : ℝ × ℝ := (-24*w^8 - 24*w^6 + 24*w^4 + 24*w^2, -12*w^9 + 24*w^5 - 12*w)
end
section
def t9P4D (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 19*w^8 - 8*w^7 - 18*w^6 - 20*w^5 + 18*w^4 - 8*w^3 + 19*w^2 + 2*w + 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)
end
section
def t9P4C (w : ℝ) : ℝ × ℝ := (w^10 + 4*w^9 - 13*w^8 - 14*w^6 - 8*w^5 + 14*w^4 + 13*w^2 + 4*w - 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)
end
section
def t9P4B (w : ℝ) : ℝ × ℝ := (-4*w^9 - 16*w^8 - 16*w^6 + 8*w^5 + 16*w^4 + 16*w^2 - 4*w, -6*w^9 + 8*w^8 + 8*w^7 + 8*w^6 + 28*w^5 - 8*w^4 + 8*w^3 - 8*w^2 - 6*w)
end
section
def t9P5A (w : ℝ) : ℝ × ℝ := (6*w^9 - 32*w^8 - 8*w^7 - 32*w^6 - 28*w^5 + 32*w^4 - 8*w^3 + 32*w^2 + 6*w, -w^10 - 14*w^9 - 19*w^8 + 8*w^7 - 18*w^6 + 44*w^5 + 18*w^4 + 8*w^3 + 19*w^2 - 14*w + 1)
end
section
def t9P5B (w : ℝ) : ℝ × ℝ := (10*w^9 - 16*w^8 - 8*w^7 - 16*w^6 - 36*w^5 + 16*w^4 - 8*w^3 + 16*w^2 + 10*w, -10*w^9 - 24*w^8 - 8*w^7 - 24*w^6 + 4*w^5 + 24*w^4 - 8*w^3 + 24*w^2 - 10*w)
end
section
def t9P5C (w : ℝ) : ℝ × ℝ := (-w^10 + 2*w^9 - 19*w^8 - 8*w^7 - 18*w^6 - 20*w^5 + 18*w^4 - 8*w^3 + 19*w^2 + 2*w + 1, -8*w^9 - 8*w^8 - 8*w^6 + 16*w^5 + 8*w^4 + 8*w^2 - 8*w)
end
section
def t9P5D (w : ℝ) : ℝ × ℝ := (w^10 + 4*w^9 - 29*w^8 - 16*w^7 - 30*w^6 - 40*w^5 + 30*w^4 - 16*w^3 + 29*w^2 + 4*w - 1, -16*w^9 - 16*w^8 - 16*w^6 + 32*w^5 + 16*w^4 + 16*w^2 - 16*w)
end
section
def t9P5E (w : ℝ) : ℝ × ℝ := (6*w^9 - 32*w^8 - 8*w^7 - 32*w^6 - 28*w^5 + 32*w^4 - 8*w^3 + 32*w^2 + 6*w, -16*w^9 - 16*w^8 - 16*w^6 + 32*w^5 + 16*w^4 + 16*w^2 - 16*w)
end
section
def t9S (w : ℝ) (k : Fin 6) : Set (ℝ × ℝ) := ![{t9P0A w, t9P0B w, t9P0C w, t9P0D w, t9P0E w}, {t9P1A w, t9P1B w, t9P1C w, t9P1D w, t9P1E w}, {t9P2A w, t9P2E w, t9P2D w, t9P2C w, t9P2B w}, {t9P3A w, t9P3B w, t9P3C w, t9P3D w, t9P3E w}, {t9P4A w, t9P4E w, t9P4D w, t9P4C w, t9P4B w}, {t9P5A w, t9P5B w, t9P5C w, t9P5D w, t9P5E w}] k
end
section
def goldberg7IX (w H : ℝ) : Set Space := convexHull ℝ (liftP 0 '' t9S w 0 ∪ liftP H '' t9S w 0)
end
section
def goldberg7IXs (H m : ℝ) : Set Space := goldberg7Is (1 / 2) 1 (1 / 2) (3 / 2) 0 H m
end
section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
def houseQpts : Set Space :=
  {!₂[w, 0, 0], !₂[w, b, 0], !₂[0, b + c, 0], !₂[-w, b, 0], !₂[-w, 0, 0], !₂[w + dx, 0, L], !₂[w + dx, b, L],
    !₂[dx, b + c, L], !₂[-w + dx, b, L], !₂[-w + dx, 0, L]}
end
section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
def goldberg7X (m : ℝ) : Set Space :=
  convexHull ℝ (houseQpts w b c L dx) ∩ {z | inner ℝ (!₂[-m, 0, 1] : Space) z ≤ L / 2 - m * dx / 2}
end
section
def goldberg7X0 (s t u : ℝ) : Set Space :=
  convexHull ℝ {!₂[-s, 0, 0], !₂[-(2 * s), t, 0], !₂[-s, 2 * t, 0], !₂[s, 0, 2 * u], !₂[-s, 0, 2 * u],
    !₂[0, 3 * t, 2 * u], !₂[s, 2 * t, 2 * u], !₂[-(2 * s), t, 2 * u], !₂[0, 3 * t, u]}
end
section
variable (h : ℝ)
/-- **Goldberg's 7-X as drawn** (`m > h`; the drawings of 7-X and 7-X-0 show the same prism): the half of the right
prism on the symmetric type-3 pentagon (`t3` at `e = 1/2`) below the plane `m x + z = h/2` through its 2-fold axis -/
def goldberg7Xdrawn (m : ℝ) : Set Space := t3 (1 / 2) h ∩ {z | inner ℝ (!₂[m, 0, 1] : Space) z ≤ h / 2}
/-- **Goldberg's 7-X-0 as drawn**: the same prism halved by the plane through its axis and the corners
`(-1/2, -√3/2, h)` and `(1/2, -√3/2, 0)` (`m = h`) -/
def goldberg7X0drawn : Set Space := goldberg7Xdrawn h h
end
section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
def hexPts : Set Space :=
  {!₂[0, b + c, 0], !₂[w, b, 0], !₂[w, -b, 0], !₂[0, -(b + c), 0], !₂[-w, -b, 0], !₂[-w, b, 0],
    !₂[dx, b + c, L], !₂[w + dx, b, L], !₂[w + dx, -b, L], !₂[dx, -(b + c), L], !₂[-w + dx, -b, L],
    !₂[-w + dx, b, L]}
end
section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
def hexQ : Set Space := convexHull ℝ (hexPts w b c L dx)
end
section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ) (dx : ℝ)
def goldberg7XI : Set Space := hexQ w b c L dx ∩ {z | inner ℝ (!₂[L, 0, -(2 * w + dx)] : Space) z ≤ -(w * L)}
end
section
variable (w : ℝ) (b : ℝ) (c : ℝ) (L : ℝ)
def goldberg7XII (t : ℝ) : Set Space := hexQ w b c L 0 ∩ {z | inner ℝ (!₂[0, L, -(2 * t)] : Space) z ≤ -(t * L)}
end
section
variable (H : ℝ) (u : ℝ) (t : ℝ)
def beePts : Set Space :=
  {!₂[0, 0, H + u], !₂[0, 0, -t], !₂[1/2, sq3/2, H], !₂[1/2, sq3/2, t],
    !₂[-1/2, sq3/2, H - u], !₂[-1/2, sq3/2, 0], !₂[-1, 0, H], !₂[-1, 0, t]}
end
section
variable (H : ℝ) (u : ℝ) (t : ℝ)
def bee : Set Space := convexHull ℝ (beePts H u t)
end
section
variable (H : ℝ) (u : ℝ) (t : ℝ)
def goldberg7XIII : Set Space := bee H u t
end
section
variable (H : ℝ) (u : ℝ) {t : ℝ}
def goldberg7XIII0 : Set Space := bee H u H
end
section
variable (g : ℝ)
def augPts : Set Space :=
  {!₂[-1, -(g / 2), 0], !₂[1, -(g / 2), 0], !₂[-1, g / 2, 0], !₂[1, g / 2, 0],
    !₂[0, (1 + g) / 2, 0], !₂[0, -((1 + g) / 2), 0], !₂[0, 1 + g / 2, 1], !₂[0, -(1 + g / 2), 1]}
end
section
variable (g : ℝ)
def augDS : Set Space := convexHull ℝ (augPts g)
end
section
variable (g : ℝ)
def goldberg7XIV : Set Space := augDS g
end
section
def goldberg7XIV0 : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[0, 1 / 2, 0], !₂[0, -1 / 2, 0], !₂[1, 0, 0], !₂[0, 1, 1], !₂[0, -1, 1]}
end
section
variable (A : ℝ) (B : ℝ) (h : ℝ) (L : ℝ)
def rhPts : Set Space :=
  {!₂[A, 0, 0], !₂[0, -B, 0], !₂[0, B, 0], !₂[-A, 0, 0], !₂[A, 0, L], !₂[0, -B, L], !₂[0, B, L], !₂[-A, 0, L],
    !₂[A / 2, -(B / 2), L + h], !₂[-(A / 2), B / 2, L + h], !₂[A / 2, B / 2, L + h], !₂[-(A / 2), -(B / 2), L + h],
    !₂[0, 0, L + 2 * h]}
end
section
variable (A : ℝ) (B : ℝ) (h : ℝ) (L : ℝ)
def rhCell : Set Space := convexHull ℝ (rhPts A B h L)
end
section
variable (A : ℝ) (B : ℝ) (h : ℝ) (L : ℝ)
def goldberg7XV : Set Space := rhCell A B h L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}
end
section
def ppd (o a b e : Space) : Set Space :=
  convexHull ℝ {o, o + a, o + a + b, o + b, o + e, o + a + e, o + a + b + e, o + b + e}
end
section
noncomputable def ppdCentre (o a b e : Space) : Space := o + (1 / 2 : ℝ) • (a + b + e)
end
section
def goldberg7XVI (o a b e n : Space) : Set Space :=
  ppd o a b e ∩ {z | inner ℝ n (z - ppdCentre o a b e) ≤ 0}
end
section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
def t18gPts : Set Space :=
  {!₂[0, 0, H + a], !₂[0, 0, -a], !₂[p, 0, 0], !₂[p, 0, H], !₂[-p, 0, 0], !₂[-p, 0, H],
    !₂[0, q, 0], !₂[0, q, H], !₂[0, -q, 0], !₂[0, -q, H], !₂[p / 2, q / 2, H + u], !₂[p / 2, q / 2, u - a],
    !₂[-p / 2, -q / 2, H + u], !₂[-p / 2, -q / 2, u - a], !₂[p / 2, -q / 2, H + a - u], !₂[p / 2, -q / 2, -u],
    !₂[-p / 2, q / 2, H + a - u], !₂[-p / 2, q / 2, -u]}
end
section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
def t18gen : Set Space := convexHull ℝ (t18gPts p q H a u)
end
section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
def quad18 : Set Space := {z | 0 ≤ z 0 ∧ 0 ≤ z 1}
end
section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
def goldberg7XVIII : Set Space := t18gen p q H a u ∩ quad18
end
section
variable (p : ℝ) (q : ℝ) (H : ℝ) (a : ℝ) (u : ℝ)
def goldberg7XVIII0 (p q a u : ℝ) : Set Space := goldberg7XVIII p q 0 a u
end
section
variable (a : ℝ) (g₁ : ℝ) (g₂ : ℝ)
def gabPts : Set Space :=
  {!₂[1, 1, a], !₂[1, -1, a], !₂[-1, 1, a], !₂[-1, -1, a], !₂[1, 1, -a], !₂[1, -1, -a], !₂[-1, 1, -a],
    !₂[-1, -1, -a], !₂[1, 0, a + g₁], !₂[-1, 0, a + g₁], !₂[0, 1, -a - g₂], !₂[0, -1, -a - g₂]}
end
section
variable (a : ℝ) (g₁ : ℝ) (g₂ : ℝ)
def gab : Set Space := convexHull ℝ (gabPts a g₁ g₂)
end
section
variable (a : ℝ) (g₁ : ℝ) (g₂ : ℝ)
def goldberg7XIX : Set Space := gab a g₁ g₂ ∩ {z | inner ℝ (!₂[1, 1, 0] : Space) z ≤ 0}
end
section
variable (a : ℝ) (b : ℝ) (h : ℝ) (L : ℝ)
def cellPts : Set Space :=
  {!₂[a, b, 0], !₂[a, -b, 0], !₂[-a, b, 0], !₂[-a, -b, 0], !₂[a, b, L], !₂[a, -b, L], !₂[-a, b, L], !₂[-a, -b, L],
    !₂[a, 0, L + h], !₂[-a, 0, L + h], !₂[0, b, L + h], !₂[0, -b, L + h], !₂[0, 0, L + 2 * h]}
end
section
variable (a : ℝ) (b : ℝ) (h : ℝ) (L : ℝ)
def cell : Set Space := convexHull ℝ (cellPts a b h L)
end
section
variable (a : ℝ) (b : ℝ) (h : ℝ) (L : ℝ)
def goldberg7XX : Set Space := cell a b h L ∩ {z | inner ℝ (!₂[1, 0, 0] : Space) z ≤ 0}
end
section
def goldberg7XXI : Set Space :=
  convexHull ℝ {!₂[2, 1, 0], !₂[2, 0, 1], !₂[2, 1 / 2, -1 / 2], !₂[2, -1 / 2, 1 / 2], !₂[3 / 2, 3 / 2, 0], !₂[3 / 2, 0, 3 / 2], !₂[1, 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[0, 0, 0]}
end
section
def toPts : Set Space :=
  {!₂[2, 1, 0], !₂[2, 0, 1], !₂[2, 0, -1], !₂[2, -1, 0], !₂[-2, 1, 0], !₂[-2, 0, 1], !₂[-2, 0, -1], !₂[-2, -1, 0], !₂[1, 2, 0], !₂[0, 2, 1], !₂[0, 2, -1], !₂[-1, 2, 0], !₂[1, -2, 0], !₂[0, -2, 1], !₂[0, -2, -1], !₂[-1, -2, 0], !₂[1, 0, 2], !₂[0, 1, 2], !₂[0, -1, 2], !₂[-1, 0, 2], !₂[1, 0, -2], !₂[0, 1, -2], !₂[0, -1, -2], !₂[-1, 0, -2]}
end
section
def truncOct : Set Space := convexHull ℝ toPts
end
section
def wedge22 (t : ℝ) : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[0, 0, 1] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[-t, 1, 0] : Space) z} ∩
    {z | 0 ≤ inner ℝ (!₂[1, t, 0] : Space) z}
end
section
variable (t : ℝ)
def goldberg7XXII : Set Space := truncOct ∩ wedge22 t
end
section
def goldberg7XXII0 : Set Space :=
  convexHull ℝ {!₂[2, 1, 0], !₂[1, 2, 0], !₂[0, 2, 1], !₂[-1, 2, 0], !₂[0, 1, 2], !₂[2 / 3, 1 / 3, 2], !₂[-1 / 3, 2 / 3, 2], !₂[0, 0, 2], !₂[0, 0, 0]}
end
section
def goldberg7XXIII : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[0, 1 / 2, 0], !₂[0, -1 / 2, 0], !₂[-1 / 2, 1 / 2, 1 / 2], !₂[0, 3 / 4, 1 / 2], !₂[-1 / 2, -1 / 2, 1 / 2], !₂[0, -3 / 4, 1 / 2], !₂[-3 / 4, 0, 1 / 2]}
end
section
def goldberg7XXIV : Set Space :=
  convexHull ℝ {!₂[-1, 0, 0], !₂[0, 1 / 2, 0], !₂[0, -1 / 2, 0], !₂[0, 1, 1], !₂[0, -1, 1], !₂[-1 / 2, 0, 1]}
end
section
def goldberg7XXV (t : ℝ) : Set Space := goldberg7XIV0 ∩ {z | inner ℝ (!₂[1, t, 0] : Space) z ≤ 0}
end
section
variable (g : ℝ)
def goldberg7XXVI (t : ℝ) : Set Space := augDS g ∩ {z | inner ℝ (!₂[1, t, 0] : Space) z ≤ 0}
end
section
variable (f : ℝ) (g : ℝ)
def pinHPts (H : ℝ) : Set Space :=
  {!₂[1 - 2 * f, 1, -H], !₂[1, 2 * f - 1, -H], !₂[0, 0, 0], !₂[1, 1, 0], !₂[1, 1 - 2 * f, H],
    !₂[1, 1, -H - g], !₂[1 - 2 * f, 1, -H - g], !₂[1, 2 * f - 1, -H - g], !₂[0, 0, -H - g]}
end
section
variable (f : ℝ) (g : ℝ)
def pinH (H : ℝ) : Set Space := convexHull ℝ (pinHPts f g H)
end
section
variable (f : ℝ) {g : ℝ}
def goldberg7XXVII (H : ℝ) : Set Space := pinH f 0 H
end
section
variable (f : ℝ) (g : ℝ)
def goldberg7XXVII1 (H : ℝ) : Set Space := pinH f g H
end
section
variable (f : ℝ) (g : ℝ)
def pin6HPts (H : ℝ) : Set Space :=
  {!₂[1 - f / 2, sq3 * f / 2, -H], !₂[1 / 2 + f / 2, -(sq3 / 2) + sq3 * f / 2, -H], !₂[0, 0, 0], !₂[1, 0, 0],
    !₂[1 - f / 2, -(sq3 * f / 2), H], !₂[1, 0, -H - g], !₂[1 - f / 2, sq3 * f / 2, -H - g],
    !₂[1 / 2 + f / 2, -(sq3 / 2) + sq3 * f / 2, -H - g], !₂[0, 0, -H - g]}
end
section
variable (f : ℝ) (g : ℝ)
def pin6H (H : ℝ) : Set Space := convexHull ℝ (pin6HPts f g H)
end
section
variable (f : ℝ) {g : ℝ}
def goldberg7XXVIII (H : ℝ) : Set Space := pin6H f 0 H
end
section
variable (f : ℝ) (g : ℝ)
def goldberg7XXVIII1 (H : ℝ) : Set Space := pin6H f g H
end
section
variable (f : ℝ) (g : ℝ)
def pin3HPts (H : ℝ) : Set Space :=
  {!₂[1 - 3 * f / 2, sq3 * f / 2, -H], !₂[3 * f / 2 - 1 / 2, sq3 * f / 2 - sq3 / 2, -H], !₂[0, 0, 0], !₂[1, 0, 0],
    !₂[1 - 3 * f / 2, -(sq3 * f / 2), H], !₂[1, 0, -H - g], !₂[1 - 3 * f / 2, sq3 * f / 2, -H - g],
    !₂[3 * f / 2 - 1 / 2, sq3 * f / 2 - sq3 / 2, -H - g], !₂[0, 0, -H - g]}
end
section
variable (f : ℝ) (g : ℝ)
def pin3H (H : ℝ) : Set Space := convexHull ℝ (pin3HPts f g H)
end
section
variable (f : ℝ) {g : ℝ}
def goldberg7XXIX (H : ℝ) : Set Space := pin3H f 0 H
end
section
variable (f : ℝ) (g : ℝ)
def goldberg7XXIX1 (H : ℝ) : Set Space := pin3H f g H
end
section
variable (a : ℝ)
def xxxPts : Set Space :=
  {!₂[1/3, 0, a/3], !₂[1/6, sq3/6, 2*a/3], !₂[2/3, 0, 2*a/3], !₂[1/3, sq3/3, 4*a/3],
    !₂[5/6, sq3/6, 4*a/3], !₂[2/3, 0, 5*a/3], !₂[2/3, sq3/3, 5*a/3], !₂[1/3, 0, 7*a/3],
    !₂[1/3, sq3/3, 7*a/3], !₂[1/6, sq3/6, 8*a/3]}
end
section
variable (a : ℝ)
def xxx : Set Space := convexHull ℝ (xxxPts a)
end
section
variable (a : ℝ)
def goldberg7XXX : Set Space := xxx a
end
section
variable (a : ℝ)
def xxxiPts : Set Space :=
  {!₂[1/3, 0, a/3], !₂[1/6, sq3/6, 2*a/3], !₂[2/3, 0, 2*a/3], !₂[2/3, 0, 7*a/6],
    !₂[1/3, 0, 4*a/3], !₂[1/3, sq3/3, 4*a/3], !₂[5/6, sq3/6, 4*a/3], !₂[1/6, sq3/6, 5*a/3],
    !₂[2/3, sq3/3, 5*a/3], !₂[1/3, sq3/3, 11*a/6]}
end
section
variable (a : ℝ)
def xxxi : Set Space := convexHull ℝ (xxxiPts a)
end
section
variable (a : ℝ)
def goldberg7XXXI : Set Space := xxxi a
end
section
def goldberg7XXXII (lam : ℝ) : Set Space :=
  convexHull ℝ {!₂[-1 + (lam - 1) / 3 * (-1 + -1 + -1), -1 + (lam - 1) / 3 * (-1 + -1 + -1), -1 + (lam - 1) / 3 * (-1 + -1 + -1)], !₂[-1 + (lam - 1) / 3 * (-1 + -1 + 1), -1 + (lam - 1) / 3 * (-1 + -1 + 1), 1 + (lam - 1) / 3 * (-1 + -1 + 1)], !₂[-1 + (lam - 1) / 3 * (-1 + 1 + -1), 1 + (lam - 1) / 3 * (-1 + 1 + -1), -1 + (lam - 1) / 3 * (-1 + 1 + -1)], !₂[-1 + (lam - 1) / 3 * (-1 + 1 + 1), 1 + (lam - 1) / 3 * (-1 + 1 + 1), 1 + (lam - 1) / 3 * (-1 + 1 + 1)], !₂[1 + (lam - 1) / 3 * (1 + -1 + -1), -1 + (lam - 1) / 3 * (1 + -1 + -1), -1 + (lam - 1) / 3 * (1 + -1 + -1)], !₂[1 + (lam - 1) / 3 * (1 + -1 + 1), -1 + (lam - 1) / 3 * (1 + -1 + 1), 1 + (lam - 1) / 3 * (1 + -1 + 1)], !₂[0 + (lam - 1) / 3 * (0 + 0 + -2), 0 + (lam - 1) / 3 * (0 + 0 + -2), -2 + (lam - 1) / 3 * (0 + 0 + -2)], !₂[0 + (lam - 1) / 3 * (0 + 0 + 2), 0 + (lam - 1) / 3 * (0 + 0 + 2), 2 + (lam - 1) / 3 * (0 + 0 + 2)]}
end
section
def halfPencil : Set Space :=
  convexHull ℝ {!₂[-1, -1, -1], !₂[-1, -1, 1], !₂[-1, 1, -1], !₂[-1, 1, 1], !₂[1, -1, -1], !₂[1, -1, 1], !₂[0, 0, -2], !₂[0, 0, 2]}
end
section
def goldberg7XXXIII (t : ℝ) : Set Space := halfPencil ∩ {z | inner ℝ (!₂[1, -1, t] : Space) z ≤ 0}
end
section
def capPrism1Pts : Set Space :=
  {!₂[-1, -1, 0], !₂[-1, -1, 1], !₂[-1, 1, 0], !₂[-1, 1, 1], !₂[1, -1, 0], !₂[1, -1, 1], !₂[1, 1, 0], !₂[0, 0, 2], !₂[1, 1, 1]}
end
section
def capPrism1 : Set Space := convexHull ℝ capPrism1Pts
end
section
def wedge34 (t : ℝ) : Set Space :=
  {z | 0 ≤ inner ℝ (!₂[-t, 1, 0] : Space) z} ∩ {z | 0 ≤ inner ℝ (!₂[1, t, 0] : Space) z}
end
section
def goldberg7XXXIV (t : ℝ) : Set Space := capPrism1 ∩ wedge34 t
end
section
def capPrism2Pts : Set Space :=
  {!₂[-1, -1, 0], !₂[-1, -1, 2], !₂[-1, 1, 0], !₂[-1, 1, 2], !₂[1, -1, 0], !₂[1, -1, 2], !₂[1, 1, 0], !₂[0, 0, 3], !₂[1, 1, 2]}
end
section
def capPrism2 : Set Space := convexHull ℝ capPrism2Pts
end
section
def goldberg7XXXIV1 (t : ℝ) : Set Space := capPrism2 ∩ wedge34 t
end
section
def capPrism4Pts : Set Space :=
  {!₂[-1, -1, 0], !₂[-1, -1, 4], !₂[-1, 1, 0], !₂[-1, 1, 4], !₂[1, -1, 0], !₂[1, -1, 4], !₂[1, 1, 0], !₂[0, 0, 5], !₂[1, 1, 4]}
end
section
def capPrism4 : Set Space := convexHull ℝ capPrism4Pts
end
section
def goldberg7XXXIV2 (t : ℝ) : Set Space := capPrism4 ∩ wedge34 t
end
section
def goldberg7XXXV : Set Space :=
  convexHull ℝ {!₂[1, -1, -1], !₂[0, -1, -1], !₂[1, -1, 1], !₂[0, -1, 1], !₂[1, 1, 1], !₂[0, 1, 1], !₂[0, 0, 2]}
end
section
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def IsConvexBody2 (Q : Set Plane) : Prop :=
  IsCompact Q ∧ Convex ℝ Q ∧ (interior Q).Nonempty
def IsTiling2 {ι : Type} (Q : Set Plane) (g : ι → Plane ≃ᵃⁱ[ℝ] Plane) : Prop :=
  IsConvexBody2 Q ∧ Countable ι ∧ (⋃ i, g i '' Q) = univ ∧
    (Pairwise fun i j => Disjoint (interior (g i '' Q)) (interior (g j '' Q))) ∧
    ∀ B : Set Plane, Bornology.IsBounded B → {i | (g i '' Q ∩ B).Nonempty}.Finite
def TilesPlane (Q : Set Plane) : Prop :=
  ∃ (ι : Type) (g : ι → Plane ≃ᵃⁱ[ℝ] Plane), IsTiling2 Q g
def inclPrism (S : Set (ℝ × ℝ)) (e₁ e₂ h : ℝ) : Set Space :=
  convexHull ℝ (liftP 0 '' S ∪ (fun p : ℝ × ℝ => !₂[p.1 + e₁, p.2 + e₂, h]) '' S)
noncomputable def linP (m11 m12 m21 m22 : ℝ) : ℝ × ℝ →ₗ[ℝ] Plane where
  toFun p := !₂[m11 * p.1 + m12 * p.2, m21 * p.1 + m22 * p.2]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c p := by ext i; fin_cases i <;> simp <;> ring
noncomputable def squeezeC (e₁ e₂ h : ℝ) : ℝ :=
  (Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) * (Real.sqrt (e₁ ^ 2 + e₂ ^ 2 + h ^ 2) + h))⁻¹
noncomputable def squeeze (e₁ e₂ h : ℝ) : ℝ × ℝ →ₗ[ℝ] Plane :=
  linP (1 - squeezeC e₁ e₂ h * e₁ ^ 2) (-(squeezeC e₁ e₂ h * (e₁ * e₂))) (-(squeezeC e₁ e₂ h * (e₁ * e₂)))
    (1 - squeezeC e₁ e₂ h * e₂ ^ 2)
end
-- END DEFINITIONS
theorem goldberg7I_fillsSpace {f₁ f₂ f₃ E : Space} (o : Space) {s : ℝ} (h12 : 0 < rdet f₁ f₂ E) (h13 : 0 ≤ rdet f₁ f₃ E) (h23 : 0 ≤ rdet f₂ f₃ E) (h33 : 0 < rdet f₁ f₃ E + rdet f₂ f₃ E) (hs : |s| ≤ 1 / 2) (hcop : rdet f₁ f₂ f₃ = 0) : FillsSpace (goldberg7I f₁ f₂ f₃ E o s) := by
  sorry
theorem goldberg7Is_fillsSpace {a p q r dx L : ℝ} (ha : 0 < a) (hap : a < p) (hq : 0 < q) (hr : (p - a) * r = q * (2 * p - a)) (hL : 0 < L) (m : ℝ) : FillsSpace (goldberg7Is a p q r dx L m) := by
  sorry
theorem goldberg7II_fillsSpace {a2 b1 b2 l H : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hH : 0 < H) (hc : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l)) : FillsSpace (goldberg7II a2 b1 b2 l H) := by
  sorry
theorem goldberg7IIs_fillsSpace {H : ℝ} (hH : 0 < H) (k : ℝ) : FillsSpace (goldberg7IIs H k) := by
  sorry
theorem goldberg7IIs_symmetric {a2 b1 b2 l H c s o1 o2 n0 n1 n2 d : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hH : 0 < H) (hc : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l)) (hcs : c ^ 2 + s ^ 2 = 1) (ho1 : (c + 1) * o1 + s * o2 = 0) (ho2 : s * o1 + (1 - c) * o2 = 0) (hρ : ∀ p ∈ t2S a2 b1 b2 l, (c * p.1 + s * p.2 + o1, s * p.1 - c * p.2 + o2) ∈ t2S a2 b1 b2 l) (hn : ¬ (n0 = 0 ∧ n1 = 0 ∧ n2 = 0)) (hm0 : c * n0 + s * n1 = -n0) (hm1 : s * n0 - c * n1 = -n1) (hd : 2 * d = n0 * o1 + n1 * o2 + n2 * H) : FillsSpace (goldberg7II a2 b1 b2 l H ∩ {z | inner ℝ (!₂[n0, n1, n2] : Space) z ≤ d}) := by
  sorry
theorem goldberg7IIi_along {a2 b1 b2 l H : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hH : 0 < H) (hc : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l)) (κ : ℝ) : FillsSpace (goldberg7IIi a2 b1 b2 l H κ 0) := by
  sorry
theorem goldberg7IIi_across {a2 b1 b2 l H : ℝ} (hl0 : 0 < l) (hl1 : l < 1) (hH : 0 < H) (hc : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l)) (κ : ℝ) : FillsSpace (goldberg7IIi a2 b1 b2 l H 0 κ) := by
  sorry
theorem goldberg7III_fillsSpace {e h : ℝ} (he0 : 0 < e) (he1 : 0 < 1 - e) (hh : 0 < h) : FillsSpace (goldberg7III e h) := by
  sorry
theorem t3C_fillsSpace {e h c1 c2 : ℝ} (hc : c1 ≠ 0 ∨ c2 ≠ 0) (he0 : 0 < e) (he1 : 0 < 1 - e) (hh : 0 < h) : FillsSpace ((convexHull ℝ) (t3CPts e h c1 c2)) := by
  sorry
theorem goldberg7IIIs_fillsSpace {h : ℝ} (hh : 0 < h) (m : ℝ) : FillsSpace (goldberg7IIIs h m) := by
  sorry
theorem goldberg7IV_fillsSpace {b1 b2 h : ℝ} (hb2 : 0 ≤ -b2) (hb12 : 0 < b1 + b2) (hb3 : 0 < 1 - b1 + b2) (hh : 0 < h) : FillsSpace (goldberg7IV b1 b2 h) := by
  sorry
theorem t4C_fillsSpace {b1 b2 h c1 c2 : ℝ} (hc : c1 ≠ 0 ∨ c2 ≠ 0) (hb2 : 0 ≤ -b2) (hb12 : 0 < b1 + b2) (hb3 : 0 < 1 - b1 + b2) (hh : 0 < h) : FillsSpace ((convexHull ℝ) (t4CPts b1 b2 h c1 c2)) := by
  sorry
theorem goldberg7IVs_fillsSpace {b2 h : ℝ} (hb2 : 0 ≤ -b2) (hb : 0 < 1 / 2 + b2) (hh : 0 < h) (m : ℝ) : FillsSpace (goldberg7IVs b2 h m) := by
  sorry
theorem goldberg7V_fillsSpace {c1 c2 h : ℝ} (hB : 0 < sq3 * c1 + c2) (hE : 0 < -(sq3 * c1 + 3 * c2)) (hD : 0 < sq3 * (c1 ^ 2 - c1 + c2 ^ 2) + c2) (hh : 0 < h) : FillsSpace (goldberg7V c1 c2 h) := by
  sorry
theorem goldberg7VI_fillsSpace {t H : ℝ} (hH : 0 < H) (hc : ConvexPos5 (t6A t) (t6B t) (t6C t) (t6D t) (t6E t)) : FillsSpace (goldberg7VI t H) := by
  sorry
theorem goldberg7VII_fillsSpace {t H : ℝ} (hH : 0 < H) (hc : ConvexPos5 (t7A t) (t7B t) (t7C t) (t7D t) (t7E t)) : FillsSpace (goldberg7VII t H) := by
  sorry
theorem goldberg7VIII_fillsSpace {t H : ℝ} (hH : 0 < H) (hc : ConvexPos5 (t8A t) (t8B t) (t8C t) (t8D t) (t8E t)) : FillsSpace (goldberg7VIII t H) := by
  sorry
theorem goldberg7IX_fillsSpace {w H : ℝ} (hH : 0 < H) (hw1 : 0 < w ^ 2 + 4 * w - 1) (hw2 : 0 < 1 - w - w ^ 2) (hc : ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w)) : FillsSpace (goldberg7IX w H) := by
  sorry
theorem goldberg7IXs_fillsSpace {H : ℝ} (hH : 0 < H) (m : ℝ) : FillsSpace (goldberg7IXs H m) := by
  sorry
theorem goldberg7X_fillsSpace {w b c L : ℝ} (dx : ℝ) (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (m : ℝ) : FillsSpace (goldberg7X w b c L dx m) := by
  sorry
theorem goldberg7X0_fillsSpace (s t u : ℝ) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) : FillsSpace (goldberg7X0 s t u) := by
  sorry
theorem goldberg7Xdrawn_fillsSpace {h : ℝ} (hh : 0 < h) (m : ℝ) : FillsSpace (goldberg7Xdrawn h m) := by
  sorry
theorem goldberg7X0drawn_fillsSpace {h : ℝ} (hh : 0 < h) : FillsSpace (goldberg7X0drawn h) := by
  sorry
theorem goldberg7XI_fillsSpace {w b c L : ℝ} (dx : ℝ) (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) : FillsSpace (goldberg7XI w b c L dx) := by
  sorry
theorem goldberg7XII_fillsSpace {w b c L : ℝ} (hw : 0 < w) (hb : 0 < b) (hc : 0 < c) (hL : 0 < L) (t : ℝ) : FillsSpace (goldberg7XII w b c L t) := by
  sorry
theorem goldberg7XIII_fillsSpace {H u t : ℝ} (hu : 0 < u) (ht : 0 < t) (huH : u ≤ H) (htH : t ≤ H) : FillsSpace (goldberg7XIII H u t) := by
  sorry
theorem goldberg7XIII0_fillsSpace {H u : ℝ} (hu : 0 < u) (huH : u ≤ H) : FillsSpace (goldberg7XIII0 H u) := by
  sorry
theorem goldberg7XIV_fillsSpace {g : ℝ} (hg : 0 ≤ g) : FillsSpace (goldberg7XIV g) := by
  sorry
theorem goldberg7XIV0_fillsSpace : FillsSpace goldberg7XIV0 := by
  sorry
theorem goldberg7XV_fillsSpace {A B h L : ℝ} (hA : 0 < A) (hB : 0 < B) (hh : 0 < h) (hL : 0 ≤ L) : FillsSpace (goldberg7XV A B h L) := by
  sorry
theorem goldberg7XVI_fillsSpace (o a b e n : Space) (h : rdet a b e ≠ 0) (hn : n ≠ 0) : FillsSpace (goldberg7XVI o a b e n) := by
  sorry
theorem goldberg7XVII_fillsSpace (o a b e : Space) (h : rdet a b e ≠ 0) : FillsSpace (goldberg7XVI o a b e (a + b + e)) := by
  sorry
theorem goldberg7XVIII_fillsSpace {p q H a u : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hH : 0 ≤ H) (hu : 0 < u) (hua : u < a) : FillsSpace (goldberg7XVIII p q H a u) := by
  sorry
theorem goldberg7XVIII0_fillsSpace {p q a u : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hu : 0 < u) (hua : u < a) : FillsSpace (goldberg7XVIII0 p q a u) := by
  sorry
theorem goldberg7XIX_fillsSpace {a g₁ g₂ : ℝ} (ha : 0 < a) (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) : FillsSpace (goldberg7XIX a g₁ g₂) := by
  sorry
theorem goldberg7XX_fillsSpace {a b h L : ℝ} (ha : 0 < a) (hb : 0 < b) (hh : 0 < h) (hL : 0 ≤ L) : FillsSpace (goldberg7XX a b h L) := by
  sorry
theorem goldberg7XXI_fillsSpace : FillsSpace goldberg7XXI := by
  sorry
theorem goldberg7XXII_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXII t) := by
  sorry
theorem goldberg7XXII0_fillsSpace : FillsSpace goldberg7XXII0 := by
  sorry
theorem goldberg7XXIII_fillsSpace : FillsSpace goldberg7XXIII := by
  sorry
theorem goldberg7XXIV_fillsSpace : FillsSpace goldberg7XXIV := by
  sorry
theorem goldberg7XXV_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXV t) := by
  sorry
theorem goldberg7XXVI_fillsSpace {g : ℝ} (hg : 0 ≤ g) (t : ℝ) : FillsSpace (goldberg7XXVI g t) := by
  sorry
theorem goldberg7XXVII_fillsSpace {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXVII f H) := by
  sorry
theorem goldberg7XXVII1_fillsSpace {f g : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXVII1 f g H) := by
  sorry
theorem goldberg7XXVIII_fillsSpace {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXVIII f H) := by
  sorry
theorem goldberg7XXVIII1_fillsSpace {f g : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXVIII1 f g H) := by
  sorry
theorem goldberg7XXIX_fillsSpace {f : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXIX f H) := by
  sorry
theorem goldberg7XXIX1_fillsSpace {f g : ℝ} (hf0 : 0 ≤ f) (hf1 : f ≤ 1 / 2) (hg : 0 ≤ g) {H : ℝ} (hH : 0 < H) : FillsSpace (goldberg7XXIX1 f g H) := by
  sorry
theorem goldberg7XXX_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (goldberg7XXX a) := by
  sorry
theorem goldberg7XXXI_fillsSpace {a : ℝ} (ha : 0 < a) : FillsSpace (goldberg7XXXI a) := by
  sorry
theorem goldberg7XXXII_fillsSpace (lam : ℝ) (hl : 0 < lam) : FillsSpace (goldberg7XXXII lam) := by
  sorry
theorem goldberg7XXXIII_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXXIII t) := by
  sorry
theorem goldberg7XXXIV_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXXIV t) := by
  sorry
theorem goldberg7XXXIV1_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXXIV1 t) := by
  sorry
theorem goldberg7XXXIV2_fillsSpace (t : ℝ) : FillsSpace (goldberg7XXXIV2 t) := by
  sorry
theorem goldberg7XXXV_fillsSpace : FillsSpace goldberg7XXXV := by
  sorry
theorem t2_member : ConvexPos5 (t2A 1 (-1/2) 3 (1/2)) (t2B 1 (-1/2) 3 (1/2)) (t2C 1 (-1/2) 3 (1/2)) (t2D 1 (-1/2) 3 (1/2)) (t2E 1 (-1/2) 3 (1/2)) := by
  sorry
theorem t6_member : ConvexPos5 (t6A (1/2)) (t6B (1/2)) (t6C (1/2)) (t6D (1/2)) (t6E (1/2)) := by
  sorry
theorem t7_member : ConvexPos5 (t7A (1/4)) (t7B (1/4)) (t7C (1/4)) (t7D (1/4)) (t7E (1/4)) := by
  sorry
theorem t8_member : ConvexPos5 (t8A (1/2)) (t8B (1/2)) (t8C (1/2)) (t8D (1/2)) (t8E (1/2)) := by
  sorry
theorem t9_member : ConvexPos5 (t9P0A (1/3)) (t9P0B (1/3)) (t9P0C (1/3)) (t9P0D (1/3)) (t9P0E (1/3)) := by
  sorry
theorem columns_fillsSpace {S : Set (ℝ × ℝ)} (hS : S.Finite) {e₁ e₂ h : ℝ} (hh : 0 < h) (ht : TilesPlane (squeeze e₁ e₂ h '' convexHull ℝ S)) : FillsSpace (inclPrism S e₁ e₂ h) := by
  sorry
theorem t2_convex_iff (a2 b1 b2 l : ℝ) : ConvexPos5 (t2A a2 b1 b2 l) (t2B a2 b1 b2 l) (t2C a2 b1 b2 l) (t2D a2 b1 b2 l) (t2E a2 b1 b2 l) ↔ 0 < l ∧ l < 1 ∧ a2 < b2 ∧ 0 < (1 - l) * (a2 - b2 * (1 + 2 * b1)) + l * (b2 - a2 * (1 + 2 * b1)) ∧ 0 < (1 - l) * (a2 + b2 * (3 + 2 * b1)) + l * (a2 * (5 + 2 * b1) - b2) := by
  sorry
theorem t6_convex_iff (t : ℝ) : ConvexPos5 (t6A t) (t6B t) (t6C t) (t6D t) (t6E t) ↔ 2 - Real.sqrt 3 < t ∧ t < 1 := by
  sorry
theorem t7_convex_iff (t : ℝ) : ConvexPos5 (t7A t) (t7B t) (t7C t) (t7D t) (t7E t) ↔ 0 < t ∧ t < Real.sqrt (Real.sqrt 5 - 2) := by
  sorry
theorem t8_convex_iff (t : ℝ) : ConvexPos5 (t8A t) (t8B t) (t8C t) (t8D t) (t8E t) ↔ 0 < t ∧ t < 1 := by
  sorry
theorem t9_convex_iff (w : ℝ) : ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w) ↔ 0 < (w ^ 2 + 4 * w - 1) * (1 - w - w ^ 2) := by
  sorry
theorem t9_convex {w : ℝ} (h1 : Real.sqrt 5 - 2 < w) (h2 : w < (Real.sqrt 5 - 1) / 2) : ConvexPos5 (t9P0A w) (t9P0B w) (t9P0C w) (t9P0D w) (t9P0E w) := by
  sorry
end Heptahedra
end GoldbergRevisited
