# Goldberg's Space-Filling Heptahedra in Lean

A Lean 4 / Mathlib formalisation of **Theorem 1 of DICTO's paper #135**, *Goldberg's Space-Fillers Revisited: Knowns
and Unknowns. Part III: The Heptahedra* (Version 1, 14 December 2026,
DICTO DOI: [10.5281/zenodo.25150972](https://doi.org/10.5281/zenodo.25150972); all versions [10.5281/zenodo.25150971](https://doi.org/10.5281/zenodo.25150971)).

**Known, new, and the question answered.** Michael Goldberg tabulated the known convex space-filling heptahedra in
*On the space-filling heptahedra* (Geom. Dedicata 7 (1978) 175–184): fifty-six symbols in thirty-five classes, 7-I to
7-XXXV, most of them infinite families, with constructions in the text for all but the pentagonal prisms 7-I to 7-IX,
which he bases on the plane-filling pentagons of Kershner and of James, and 7-X-0, 7-XV and 7-XV-0, for which his
text gives no construction: these three are our reconstructions. New: a machine-checked proof that **every member
of every one of the fifty-six families fills space** (the pentagonal prisms 7-II to 7-IX as right prisms; 7-I right or
inclined; inclined 7-II leaning along or across the glide axis of its tiling), under the strict definition of filling
space of Parts I and II (compact convex body with non-empty interior, countably many isometric copies, cover, pairwise
disjoint interiors, locally finite). The prisms over the pentagons of types 2 and 6 to 9, whose tilings are not
tile-transitive and in two cases not edge-to-edge, are proved by a covering argument from local charts; James's tiling of
his pentagon (7-IX) is made exact in one parameter w, for √5 − 2 < w < (√5 − 1)/2 with the pentagon convex. We found no earlier machine-checked proof that
Goldberg's heptahedra fill space (sources in the paper, Section 7). Question answered: does every heptahedron of
Goldberg's table fill space, for every member of its family? Yes, with the prisms as stated above.

This entry extends DICTO's Part I entry ([goldberg-revisited-lean](https://github.com/DICTOR-Master/goldberg-revisited-lean),
paper #129, registered on Palomar as PALOMAR-2026-12-06-000062) and DICTO's Part II entry ([goldberg-revisited-part2-lean](https://github.com/DICTOR-Master/goldberg-revisited-part2-lean),
paper #134, registered on Palomar as PALOMAR-2026-12-12-000015 v1): their definitions
and library are carried over unchanged, and the Part III definitions follow them in the same definitions block.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

`Challenge.lean` states 60 theorems in the namespace `GoldbergRevisited.Heptahedra`; `Solution.lean` proves them. Each
heptahedron is defined as the convex hull of the corners of its construction (or the part of a parent solid cut off by
planes), in free parameters, and `FillsSpace P` is Part I's predicate, unchanged:
`∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g`.

## Correspondence with the paper

| Lean theorem (`GoldbergRevisited.Heptahedra.`) | Goldberg symbol(s) |
|---|---|
| `goldberg7I_fillsSpace` | 7-I, right or inclined prism over every type-1 pentagon |
| `goldberg7Is_fillsSpace` | 7-I-s (half of a splayed symmetric type-1 prism through its 2-fold axis) |
| `goldberg7II_fillsSpace` | 7-II, right prisms over type-2 pentagons in the normal form of Section 4 |
| `goldberg7IIs_fillsSpace` | 7-II-s and 7-II-s-0 on one symmetric member (a₂ = 3/8, b₁ = −1/4, b₂ = 5/8, l = 1/2), every slope k |
| `goldberg7IIs_symmetric` | 7-II-s and 7-II-s-0: every half of the right prism over every strictly convex symmetric type-2 pentagon of the normal form (hρ: a reflection p ↦ M p + o, M = [[c, s], [s, −c]], maps its corners to its corners), cut by every plane through the prism's 2-fold axis (hm0, hm1, hd) |
| `goldberg7IIi_along` | inclined 7-II, lateral edges leaning along the glide axis |
| `goldberg7IIi_across` | inclined 7-II, lateral edges leaning across the glide axis |
| `goldberg7III_fillsSpace` | 7-III in normal position |
| `t3C_fillsSpace` | 7-III with its base turned and scaled about its corner at the origin (the base corners multiplied, as complex numbers, by c₁ + i c₂ ≠ 0: a planar rotation and a positive scaling), bases in the horizontal planes z = 0 and z = h |
| `goldberg7IIIs_fillsSpace` | 7-III-s, and 7-III-s-0 at m = ±2h/3, ±h |
| `goldberg7IV_fillsSpace` | 7-IV in normal position |
| `t4C_fillsSpace` | 7-IV with its base turned and scaled about its corner at the origin (the base corners multiplied, as complex numbers, by c₁ + i c₂ ≠ 0: a planar rotation and a positive scaling), bases in the horizontal planes z = 0 and z = h |
| `goldberg7IVs_fillsSpace` | 7-IV-s |
| `goldberg7V_fillsSpace` | 7-V in normal position (A = 0, AB = AE = 1) |
| `goldberg7VI_fillsSpace` | 7-VI (normal form, Section 4) |
| `goldberg7VII_fillsSpace` | 7-VII (normal form, Section 4) |
| `goldberg7VIII_fillsSpace` | 7-VIII (normal form, Section 4) |
| `goldberg7IX_fillsSpace` | 7-IX, prisms over James's pentagon, w = tan(D/4), for every w with w² + 4w − 1 > 0 and 1 − w − w² > 0, that is √5 − 2 < w < (√5 − 1)/2, and the pentagon convex (hw1, hw2, hc) |
| `goldberg7IXs_fillsSpace` | 7-IX-s, and 7-IX-s-0 at m = ±H/2, ±H |
| `goldberg7X_fillsSpace` | 7-X: the prism of height L over the house pentagon (corners (±w, 0), (±w, b), (0, b + c)), upper base shifted by dx along x, cut by the plane z − m x = L/2 − m dx/2 through its centre. For m > 0 the plane meets the lower and upper bases on the lines at x = −δ and x = +δ from their axes (x = 0 and x = dx), δ = L/(2m) − dx/2. Unshifted (dx = 0): δ = L/(2m), and the half is 7-X exactly when m w > L/2; for 0 < m w < L/2 the plane meets only the side walls and the half is 7-I-s on the house pentagon. Shifted: 7-X exactly when 0 < |δ| < w; at δ = 0 (dx = L/m) both lines pass through the ridge corner, the cut takes a quadrilateral half of each base and the half has six faces; for |δ| > w it is 7-I-s. m < 0 gives the mirror images. The theorem holds for every m and dx |
| `goldberg7X0_fillsSpace` | 7-X-0 (our reconstruction) |
| `goldberg7XI_fillsSpace` | 7-XI |
| `goldberg7XII_fillsSpace` | 7-XII (0 < t < b) and 7-XII-0 (t = b) |
| `goldberg7XIII_fillsSpace` | 7-XIII |
| `goldberg7XIII0_fillsSpace` | 7-XIII-0 |
| `goldberg7XIV_fillsSpace` | 7-XIV |
| `goldberg7XIV0_fillsSpace` | 7-XIV-0 |
| `goldberg7XV_fillsSpace` | 7-XV (L > 0) and 7-XV-0 (L = 0), our reconstructions |
| `goldberg7XVI_fillsSpace` | 7-XVI |
| `goldberg7XVII_fillsSpace` | 7-XVII |
| `goldberg7XVIII_fillsSpace` | 7-XVIII (quarter of the 1981 cell, as read in Section 5) |
| `goldberg7XVIII0_fillsSpace` | 7-XVIII-0 |
| `goldberg7XIX_fillsSpace` | 7-XIX |
| `goldberg7XX_fillsSpace` | 7-XX (L > 0) and 7-XX-0 (L = 0) |
| `goldberg7XXI_fillsSpace` | 7-XXI |
| `goldberg7XXII_fillsSpace` | 7-XXII |
| `goldberg7XXII0_fillsSpace` | 7-XXII-0 |
| `goldberg7XXIII_fillsSpace` | 7-XXIII |
| `goldberg7XXIV_fillsSpace` | 7-XXIV |
| `goldberg7XXV_fillsSpace` | 7-XXV |
| `goldberg7XXVI_fillsSpace` | 7-XXVI |
| `goldberg7XXVII_fillsSpace` | 7-XXVII |
| `goldberg7XXVII1_fillsSpace` | 7-XXVII-1 |
| `goldberg7XXVIII_fillsSpace` | 7-XXVIII |
| `goldberg7XXVIII1_fillsSpace` | 7-XXVIII-1 |
| `goldberg7XXIX_fillsSpace` | 7-XXIX |
| `goldberg7XXIX1_fillsSpace` | 7-XXIX-1 |
| `goldberg7XXX_fillsSpace` | 7-XXX |
| `goldberg7XXXI_fillsSpace` | 7-XXXI |
| `goldberg7XXXII_fillsSpace` | 7-XXXII |
| `goldberg7XXXIII_fillsSpace` | 7-XXXIII |
| `goldberg7XXXIV_fillsSpace` | 7-XXXIV |
| `goldberg7XXXIV1_fillsSpace` | 7-XXXIV-1 |
| `goldberg7XXXIV2_fillsSpace` | 7-XXXIV-2 |
| `goldberg7XXXV_fillsSpace` | 7-XXXV |

The five extra theorems: `t3C_fillsSpace` and `t4C_fillsSpace` turn and scale the bases of 7-III and 7-IV in their plane
about the corner at the origin (any other placement is an isometric image, and an isometric image of a space-filler
fills space, by the same tiling conjugated; this step is not a separate theorem); `goldberg7IIs_symmetric` extends the fixed symmetric
member of `goldberg7IIs_fillsSpace` to every strictly convex symmetric base of the type-2 normal form (0 < l < 1, a reflection
mapping its corners to its corners) for 7-II-s and 7-II-s-0; `goldberg7IIi_along` and `goldberg7IIi_across` prove the two inclined
7-II cases.

**The pentagons of types 6, 7 and 8** (`t6A … t6E`, `t7A … t7E`, `t8A … t8E`). Each family is a rational
parametrisation of Kershner's conditions by t, placed by a similarity in the frame of its tiling, so the corners are
polynomials in t. Type 6: t = tan(C/2); EA = AB = DE, BC = CD; A = 2C, A + B + D = 2π. Type 7: t = cot(B/2);
EA = AB = BC = CD; 2B + C = 2D + A = 2π. Type 8: t = cot(A/2); EA = AB = BC = CD; 2A + B = 2D + C = 2π. The side
relations are identities between the squared lengths (type 8: the four equal sides have |AB|² = 4(t² + 1)³(t² + 9),
and |DE|² = 256 t²(t² + 1)). For the angles, let q_X = (previous corner − X) · conj(next corner − X), whose argument
is the interior angle at X; the product for each relation (q_A conj(q_C)² for A = 2C, q_A q_B q_D for A + B + D = 2π,
q_B² q_C for 2B + C = 2π, and so on) is a positive real polynomial in t, so the angles agree modulo 2π, and, the
pentagon being convex (angles in (0, π)), exactly; likewise q_C conj((1 + i t)²) > 0 gives t = tan(C/2) for type 6 and
q_B conj((t + i)²) > 0, q_A conj((t + i)²) > 0 give t = cot(B/2), cot(A/2) for types 7 and 8.
`scripts/pentagon_relations.py` checks all of these exactly (sympy, symbolic in t). The theorems take convexity as a
hypothesis (`ConvexPos5`); `t6_member` (t = 1/2), `t7_member` (t = 1/4) and `t8_member` (t = 1/2) meet it. The paper's Table 1 lists the construction and the
library module of every class; its Table 2 compares Goldberg's printed Federico numbers and edge counts with the exact pieces.

## Scope

Not formalised: the inclined prisms 7-III to 7-IX and the other leans of 7-II (left open in the paper, Section 4.8);
whether Goldberg's list is complete (open); the check of his table and text (Section 5 of the paper, by exact computation);
Dehn invariants. 7-X-0, 7-XV and 7-XV-0 are our reconstructions (the text gives no construction); 7-XVIII and 7-XVIII-0
follow our reading of the cell of Goldberg's 1981 paper. FillsSpace allows any isometries, reflections included.

The theorems for 7-II (right and inclined), 7-VI, 7-VII, 7-VIII and 7-IX assume that the pentagon is strictly convex (`ConvexPos5`); 7-IX also assumes √5 − 2 < w < (√5 − 1)/2 (`hw1`, `hw2`), which convexity alone does not give. This is shown satisfiable among the compared theorems: `t2_member` (type 2 at a₂ = 1, b₁ = −1/2, b₂ = 3, l = 1/2), `t6_member` (t = 1/2), `t7_member` (t = 1/4), `t8_member` (t = 1/2) and `t9_member` (w = 1/3); the library also has `t2s_convex` (a symmetric type-2 member). The exact convex ranges are not formalised. Members are covered up to similarity: for types 3 and 4, `t3C_fillsSpace` and `t4C_fillsSpace` add every planar rotation and positive scaling of the base about its corner at the origin, with the bases horizontal; every other placement is an isometric image (an isometric image of a space-filler fills space, by the conjugated tiling; not a separate theorem). The other prisms are stated in their normal forms (7-V in normal position, A = 0, AB = AE = 1). Several theorems hold on a larger set than the heptahedral members (all slopes and cuts, closed ranges); the extra members are other convex solids (for example the 8-faced halves of Section 4.7). `goldberg7XIII0`, `goldberg7XIV0`, `goldberg7XVIII0` and `goldberg7XXII0` are special cases of the family theorems.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

The definitions block of `Challenge.lean` is a verbatim copy of `GoldbergRevisited/Statement.lean` (Parts I and II,
then the Part III definitions in namespace `Heptahedra`), in one module; `scripts/compare_statements.py` checks it. Axioms: `propext`, `Classical.choice`,
`Quot.sound` only. The three kernels (Lean, NanoDa, con-ron) are run on the 60 theorems by the official Palomar workflow.
Control: a copy of `Challenge.lean` with the 7-I hypothesis |s| ≤ 1/2 changed to |s| ≤ 1 is rejected by the statement
check. `CLAIMS.md` maps every claim of the paper to the theorems that prove it.

The statements and proofs were written with an AI agent (Claude Code, Opus); no independent human line-by-line audit; the
paper has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
