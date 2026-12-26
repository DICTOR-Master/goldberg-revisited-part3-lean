# Goldberg's Space-Filling Heptahedra in Lean

A Lean 4 / Mathlib formalisation of **Theorem 1 and Propositions 2, 3 and 4 of DICTO's paper #135**, *Goldberg's
Space-Fillers Revisited: Knowns and Unknowns. Part III: The Heptahedra* (Version 2, 17 December 2026,
DICTO DOI: [10.5281/zenodo.25306905](https://doi.org/10.5281/zenodo.25306905); all versions [10.5281/zenodo.25150971](https://doi.org/10.5281/zenodo.25150971)),
in the normal forms and parameter ranges stated below, with the exact convex ranges of the pentagon types 2 and 6 to 9.

**Known, new, and the question answered.** Michael Goldberg tabulated the known convex space-filling heptahedra in
*On the space-filling heptahedra* (Geom. Dedicata 7 (1978) 175–184): fifty-six symbols in thirty-five classes, 7-I to
7-XXXV, most of them infinite families, with constructions in the text for all but the pentagonal prisms 7-I to 7-IX,
which he bases on the plane-filling pentagons of Kershner and of Richard E. James III (1975; Goldberg's "type 9", type
10 in the current numbering; see Schattschneider, Math. Mag. 51 (1978) 29–44), and 7-X-0, 7-XV and 7-XV-0, for which his
text gives no construction: these three are our reconstructions. 7-X and 7-X-0 are also stated as he drew them (`goldberg7Xdrawn`, `goldberg7X0drawn`): both drawings show one prism, on the symmetric type-3 pentagon (read from the drawings by its affine shape), and `goldberg7X0` is our earlier reconstruction on a type-1 pentagon, not the drawn one. New: a machine-checked proof that **each of the fifty-six symbols fills space, for all parameters in the stated
ranges** (7-III-s and 7-IX-s on one fixed symmetric member each, 7-IV-s on the symmetric members b₁ = 1/2), in the normal forms stated below (the
pentagonal prisms 7-II to 7-IX as right prisms; 7-I right or inclined; inclined 7-II leaning along or across the glide
axis of its tiling), under the strict definition of filling
space of Parts I and II (compact convex body with non-empty interior, countably many isometric copies, cover, pairwise
disjoint interiors, locally finite). The prisms over the pentagons of types 2 and 6 to 9, whose tilings are not
tile-transitive and in two cases not edge-to-edge, are proved by a covering argument from local charts; James's tiling of
his pentagon (7-IX) is made exact in one parameter w, for √5 − 2 < w < (√5 − 1)/2. Version 2 of this entry adds
Proposition 3 of the paper (columns, after Goldberg's prismatic fibres, J. Combin. Theory Ser. A 16 (1974) 348–354: an inclined prism fills space when its base, squeezed along the lean, tiles the
plane), for every convex polygon, and the exact convex ranges of the normal forms of types 2 and 6 to 9, which the
paper gives only from float scans, as the exact sets where ConvexPos5 holds (the pentagon strictly convex, corners A, B,
C, D, E in counterclockwise order; for t < 0 the normal forms of types 6, 7 and 8 do not meet it: they are clockwise;
that they are the mirror images of the forms at −t is not a Lean statement): type 6 exactly for 2 − √3 < t < 1, type 7 for 0 < t < √(√5 − 2), type 8
for 0 < t < 1, James's pentagon (type 9) on the whole family range, and type 2 exactly when 0 < l < 1, a₂ < b₂ and two
more polynomial signs hold. We found no earlier machine-checked proof that Goldberg's heptahedra fill space (sources in
the paper, Section 7). Question answered: does every heptahedron of Goldberg's table fill space, for all parameters in the stated
ranges? Yes, with the prisms and the fixed symmetric members as stated above and under Scope.

This entry extends DICTO's Part I entry ([goldberg-revisited-lean](https://github.com/DICTOR-Master/goldberg-revisited-lean),
paper #129, registered on Palomar as PALOMAR-2026-12-06-000062) and DICTO's Part II entry ([goldberg-revisited-part2-lean](https://github.com/DICTOR-Master/goldberg-revisited-part2-lean),
paper #134, registered on Palomar as PALOMAR-2026-12-12-000015 v1): their definitions
and library are carried over unchanged, and the Part III definitions follow them in the same definitions block.

Author and maintainer: DICTO. The Lean code was written with an AI agent (Claude Code, Opus); see `formalization.yaml`,
section `automation`.

## The result

`Challenge.lean` states 67 theorems in the namespace `GoldbergRevisited.Heptahedra`; `Solution.lean` proves them. Each
heptahedron is defined as the convex hull of the corners of its construction (or the part of a parent solid cut off by
planes), in free parameters, and `FillsSpace P` is Part I's predicate, unchanged:
`∃ (ι : Type) (g : ι → Space ≃ᵃⁱ[ℝ] Space), IsTiling P g`.

## Correspondence with the paper

| Lean theorem (`GoldbergRevisited.Heptahedra.`) | Goldberg symbol(s) |
|---|---|
| `goldberg7I_fillsSpace` | 7-I, right or inclined prism over every type-1 pentagon |
| `goldberg7Is_fillsSpace` | 7-I-s (half of a splayed symmetric type-1 prism through its 2-fold axis) |
| `goldberg7II_fillsSpace` | 7-II, right prisms of every height H > 0 over every convex type-2 pentagon in the normal form of Section 4 (0 < l < 1, `hc`) |
| `goldberg7IIs_fillsSpace` | 7-II-s and 7-II-s-0 on one symmetric member (a₂ = 3/8, b₁ = −1/4, b₂ = 5/8, l = 1/2), every slope k |
| `goldberg7IIs_symmetric` | 7-II-s and 7-II-s-0: every half of the right prism over every strictly convex (`hc`) symmetric type-2 pentagon of the normal form, 0 < l < 1 (hρ: a reflection p ↦ M p + o, M = [[c, s], [s, −c]], maps its corners to its corners), cut by every plane through the prism's 2-fold axis (hm0, hm1, hd) |
| `goldberg7IIi_along` | Proposition 4: inclined 7-II over every convex type-2 pentagon of the normal form (0 < l < 1, `hc`), every height H > 0, lateral vector (κH, 0, H), every real κ (leaning along the glide axis) |
| `goldberg7IIi_across` | Proposition 4: the same with lateral vector (0, κH, H) (leaning across the glide axis) |
| `goldberg7III_fillsSpace` | 7-III in normal position |
| `t3C_fillsSpace` | 7-III with its base turned and scaled about its corner at the origin (the base corners multiplied, as complex numbers, by c₁ + i c₂ ≠ 0: a planar rotation and a positive scaling), bases in the horizontal planes z = 0 and z = h |
| `goldberg7IIIs_fillsSpace` | 7-III-s on the fixed symmetric member e = 1/2, every slope m (7-III-s-0 at m = ±2h/3, ±h) |
| `goldberg7IV_fillsSpace` | 7-IV in normal position |
| `t4C_fillsSpace` | 7-IV with its base turned and scaled about its corner at the origin (the base corners multiplied, as complex numbers, by c₁ + i c₂ ≠ 0: a planar rotation and a positive scaling), bases in the horizontal planes z = 0 and z = h |
| `goldberg7IVs_fillsSpace` | 7-IV-s on the symmetric members b₁ = 1/2, −1/2 < b₂ ≤ 0, every slope m |
| `goldberg7V_fillsSpace` | 7-V in normal position (A = 0, AB = AE = 1) |
| `goldberg7VI_fillsSpace` | 7-VI (normal form, Section 4) |
| `goldberg7VII_fillsSpace` | 7-VII (normal form, Section 4) |
| `goldberg7VIII_fillsSpace` | 7-VIII (normal form, Section 4) |
| `goldberg7IX_fillsSpace` | Proposition 2, 7-IX: prisms over James's pentagon, w = tan(D/4), for every w with w² + 4w − 1 > 0 and 1 − w − w² > 0, that is √5 − 2 < w < (√5 − 1)/2, and the pentagon convex (hw1, hw2, hc; hc holds on the whole range, `t9_convex`) |
| `goldberg7IXs_fillsSpace` | 7-IX-s on the fixed symmetric member D = π/2 (w = √2 − 1), every slope m (7-IX-s-0 at m = ±H/2, ±H) |
| `goldberg7X_fillsSpace` | 7-X: the prism of height L over the house pentagon (corners (±w, 0), (±w, b), (0, b + c)), upper base shifted by dx along x, cut by the plane z − m x = L/2 − m dx/2 through its centre. For m > 0 the plane meets the lower and upper bases on the lines at x = −δ and x = +δ from their axes (x = 0 and x = dx), δ = L/(2m) − dx/2. Unshifted (dx = 0): δ = L/(2m), and the half is 7-X exactly when m w > L/2; for 0 < m w < L/2 the plane meets only the side walls and the half is 7-I-s on the house pentagon. Shifted: 7-X exactly when 0 < |δ| < w; at δ = 0 (dx = L/m) both lines pass through the ridge corner, the cut takes a quadrilateral half of each base and the half has six faces; for |δ| > w it is 7-I-s. m < 0 gives the mirror images. The theorem holds for every m and dx |
| `goldberg7X0_fillsSpace` | 7-X-0, our earlier reconstruction on a type-1 pentagon (not the pentagon of Goldberg's drawing; see `goldberg7X0drawn_fillsSpace`) |
| `goldberg7Xdrawn_fillsSpace` | 7-X as Goldberg drew it: the right prism of height h on the symmetric type-3 pentagon (`t3` at e = 1/2), halved by the plane m x + z = h/2 through its 2-fold axis; 7-X exactly when m > h. The theorem holds for every m |
| `goldberg7X0drawn_fillsSpace` | 7-X-0 as Goldberg drew it: the same prism halved by the plane through its axis and the corners (−1/2, −√3/2, h), (1/2, −√3/2, 0) (m = h) |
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
| `columns_fillsSpace` | Proposition 3 (columns): for every finite corner set S (every convex polygon), every lateral vector (e₁, e₂, h) with h > 0: if the squeezed base `squeeze e₁ e₂ h '' convexHull ℝ S` tiles the plane, the prism `inclPrism S e₁ e₂ h` fills space |
| `t2_convex_iff` | type 2: `ConvexPos5` exactly when 0 < l < 1, a₂ < b₂, (1 − l)(a₂ − b₂(1 + 2b₁)) + l(b₂ − a₂(1 + 2b₁)) > 0 (B left of EA) and (1 − l)(a₂ + b₂(3 + 2b₁)) + l(a₂(5 + 2b₁) − b₂) > 0 (E left of CD) |
| `t6_convex_iff` | type 6: `ConvexPos5` exactly for 2 − √3 < t < 1 (paper: 0.268 < t < 1) |
| `t7_convex_iff` | type 7: exactly for 0 < t < √(√5 − 2) ≈ 0.48587 (paper: 0 < t < 0.4858) |
| `t8_convex_iff` | type 8: exactly for 0 < t < 1 (paper: 0 < t < 1) |
| `t9_convex_iff` | type 9 (James): exactly when (w² + 4w − 1)(1 − w − w²) > 0, that is √5 − 2 < w < (√5 − 1)/2 (the family) or −2 − √5 < w < −(1 + √5)/2 (outside the family, w² + 4w − 1 < 0) |
| `t9_convex` | type 9: convex on the whole family range √5 − 2 < w < (√5 − 1)/2 (paper: "the whole range of w") |

The extra prism theorems: `t3C_fillsSpace` and `t4C_fillsSpace` turn and scale the bases of 7-III and 7-IV in their plane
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
`scripts/pentagon_relations.py` checks all of these exactly (sympy, symbolic in t). The prism theorems take convexity
as a hypothesis (`ConvexPos5`); `t6_member` (t = 1/2), `t7_member` (t = 1/4) and `t8_member` (t = 1/2) meet it, and
`t6_convex_iff`, `t7_convex_iff`, `t8_convex_iff` give the exact set of t where it holds.

**The exact convex ranges** (`GoldbergRevisited/ConvexRanges.lean`). Each of the fifteen signs of `ConvexPos5` is a
polynomial in the parameters; it is factored over ℚ (identities proved by `ring`), every factor has a fixed sign on the
stated range (`nlinarith`), and conversely a few of the factored signs force the range (for type 9, the product of two
signs is 32 X² (w² + 4w − 1)(1 − w − w²) for a polynomial X). For type 2 the other ten distinct signs follow from the
four of `t2_convex_iff` by `nlinarith`. The paper's Table 1 lists the construction and the
library module of every class; its Table 2 compares Goldberg's printed Federico numbers and edge counts with the exact pieces.

## Scope

Formalised: Theorem 1 (all 56 symbols, in the normal forms and parameter ranges of the hypotheses), Proposition 2
(7-IX), Proposition 3 (columns, for every convex polygon) and Proposition 4 (inclined 7-II along and across the glide
axis), and the exact convex ranges of the normal forms of types 2 and 6 to 9.

Not formalised (one list; the same in `CLAIMS.md` and `formalization.yaml`): the inclined prisms 7-III to 7-IX and the
leans of 7-II off its glide axes (the paper's Proposition 5 finds some by Proposition 3 and Proposition 6 shows that
the column route gives no others if the known list of tiling pentagons is complete; both are exact computer algebra,
not Lean; the library module `ColumnsProp5` proves the Proposition 5(b) prisms and the 5(c) example from
`columns_fillsSpace`, outside the compared theorems); whether Goldberg's list is complete (open); the check of his table
and text (Section 5 and Table 2 of the paper, by exact computation); the exact shape counts of the halves at every
slope; that the normal forms of types 2 and 6 to 9 reach
every pentagon of the type; the identification of each rebuilt solid with Goldberg's drawing (Table 1 and Section 5 give
the reading; 7-XV and 7-XV-0 are our reconstructions, and so is `goldberg7X0`, while 7-X and 7-X-0 as drawn read the pentagon from the drawings by its affine shape; 7-XVIII and 7-XVIII-0 follow our reading of the cell of
Goldberg's 1981 paper). FillsSpace allows any isometries, reflections included.

The theorems for 7-II (right, symmetric halves and inclined), 7-VI, 7-VII, 7-VIII and 7-IX assume that the pentagon is
strictly convex with its corners A to E in counterclockwise order (`ConvexPos5`: every corner strictly to the left of
every side not through it; the convexity hypothesis appears only for types 2 and 6 to 9); 7-II also assumes
0 < l < 1 and 7-IX √5 − 2 < w < (√5 − 1)/2 (`hw1`, `hw2`). The exact sets where `ConvexPos5` holds are
`t2_convex_iff`, `t6_convex_iff`, `t7_convex_iff`, `t8_convex_iff` and `t9_convex_iff`; on the 7-IX range it always
holds (`t9_convex`). `t2_member`, `t6_member`, `t7_member`, `t8_member` and `t9_member` give one convex member each;
the library also has `t2s_convex` (a symmetric type-2 member). Members are covered up to similarity: for types 3 and 4,
`t3C_fillsSpace` and `t4C_fillsSpace` add every planar rotation and positive scaling of the base about its corner at
the origin, with the bases horizontal; every other placement is an isometric image (an isometric image of a
space-filler fills space, by the conjugated tiling; not a separate theorem). The other prisms are stated in their normal
forms (7-V, type 5, in normal position, A = 0, AB = AE = 1). 7-III-s, 7-IX-s and 7-II-s (`goldberg7IIs_fillsSpace`) are
proved on fixed symmetric members (e = 1/2; D = π/2; a₂ = 3/8, b₁ = −1/4, b₂ = 5/8, l = 1/2), 7-IV-s on the symmetric
members b₁ = 1/2, and 7-II-s also on every symmetric base (`goldberg7IIs_symmetric`). Several theorems hold on a larger
set than the heptahedral members (all slopes and cuts, closed ranges); the extra members are other convex solids (for
example the 8-faced halves of Section 4.7). `goldberg7XIII0` and `goldberg7XVIII0` are defined as members of the
families of `goldberg7XIII` and `goldberg7XVIII`; `goldberg7XIV0` and `goldberg7XXII0` are separate hulls with their
own theorems.

## Checking

Toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`.

```
lake exe cache get
lake build
bash scripts/verify-comparator.sh
```

The definitions block of `Challenge.lean` is a verbatim copy of `GoldbergRevisited/Statement.lean` (Parts I and II,
then the Part III definitions in namespace `Heptahedra`), in one module; `scripts/compare_statements.py` checks it. Axioms: `propext`, `Classical.choice`,
`Quot.sound` only. The three kernels (Lean, NanoDa, con-ron) are run on the 67 theorems.
Controls: the comparator control (a copy of `Challenge.lean` with the 7-I hypothesis |s| ≤ 1/2 changed to |s| ≤ 1 is
rejected: theorem statements do not match); `checks/ConvexRangesControl.lean` (seven perturbed convex ranges, each
rejected), refuted in the library by single exact members (`GoldbergRevisited/ConvexRangesControls.lean`: type 6 at
t = 1/4, type 7 at t = 49/100 and type 8 at t = 1 are not convex; James's pentagon at w = −3 is convex and at
w = √5 − 2 is not; type 2 at (a₂, b₁, b₂, l) = (1, −1/2, 0, 1/2) and at l = 1 is not convex), and `checks/ColumnsControlProp3.lean` (five perturbed claims, each rejected: three forms of Proposition 3, the column lemma
with a period not positive, a pentagon outside the type-4 normal form);
`checks/ConvexRangesAxioms.lean` and `checks/ColumnsAxioms.lean` print the axioms of the new theorems. `CLAIMS.md` maps
every formalised claim of the paper to the theorems that prove it.

The statements and proofs were written with an AI agent (Claude Code, Opus); no independent human line-by-line audit; the
paper has not had human peer review.

Submission, when the author decides: <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0 (code). The paper is CC BY-SA 4.0.
