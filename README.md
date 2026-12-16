# GaussLinking

Two continuous loops in Euclidean three-space with disjoint images have an integer linking number, the degree of their Gauss map. This Lean library defines it with Mathlib's singular homology, proves its standard properties, and computes it for the Hopf link. The loops need not be embedded, smooth or piecewise linear.

## The statement

Let a, b : ℝ/ℤ → ℝ³ be continuous with a(u) ≠ b(v) for all u and v. In Lean they are elements of `C(UnitAddCircle, EuclideanSpace ℝ (Fin 3))`. The Gauss map

$$
g(u,v) = \frac{a(u)-b(v)}{\lVert a(u)-b(v)\rVert}
$$

goes from the torus to the unit sphere. The homology groups below are those of Mathlib's `singularHomologyFunctor` with coefficients ℤ in the category of abelian groups. The library constructs an isomorphism `sphereEquiv` from H₂(S²) to ℤ and an explicit class `torusClass` in H₂(T²), and sets

`linkingNumber a b = sphereEquiv (g_* torusClass)`.

The cycle of `torusClass` consists of two singular triangles, (t₀, t₁, t₂) ↦ (t₁ + t₂, t₂) with sign +1 and (t₀, t₁, t₂) ↦ (t₂, t₁ + t₂) with sign −1.

## What is proved

- **Homology of the sphere.** `sphereEquiv : H 2 UnitSphere ≃+ ℤ`. The notation `H n X` abbreviates Mathlib's functor, and [the main module](GaussLinking.lean) repeats the statement without project definitions in `nonempty_homology_unitSphere_addEquiv`. The antipodal map acts on H₂(S²) by −1. Hence S² is not contractible (`not_contractibleSpace_unitSphere`) and its antipodal map is not homotopic to the identity.
- **Link homotopy.** If A is a homotopy from a to a′ and B a homotopy from b to b′ with A(t,u) ≠ B(t,v) for all t, u, v, then the linking numbers of (a, b) and (a′, b′) agree (`linkingNumber_eq_of_homotopy`). Each loop may cross itself during the motion. More generally it is enough to deform the map (u, v) ↦ (a(u), b(v)) through maps from the torus to pairs of distinct points (`linkingNumber_eq_of_pair_homotopy`). In particular the linking number is invariant under ambient isotopies (`linkingNumber_comp_eq_of_isotopy`).
- **Homology of the complement.** For every loop b there is a homomorphism `linkingHom b` from H₁(ℝ³ ∖ b) to ℤ whose value at the class of a loop a is the linking number of a and b (`linkingHom_loopInComplement`). Consequently the linking number is additive: if c misses b, runs through a during its first half and through a′ during its second half, then the linking number of (c, b) is the sum of those of (a, b) and (a′, b) (`linkingNumber_of_halves`).
- **Symmetry and signs.** The linking numbers of (a, b) and (b, a) agree (`linkingNumber_comm`). Reversing one loop changes the sign, and so does reflecting both loops in the horizontal coordinate plane. Translating both loops by the same vector changes nothing, and scaling both by a real number r multiplies the linking number by the sign of r (`linkingNumber_add_const`, `linkingNumber_smul_smul`). Precomposing one loop with a self map of the circle multiplies the linking number by the degree of that map (`linkingNumber_comp_left`, `linkingNumber_comp_right`). These rules hold for all pairs of loops, disjoint or not.
- **Vanishing.** The linking number is 0 if one loop is constant or can be contracted in the complement of the other, if one loop lies in a convex set that the other misses, and if one loop can be translated to infinity in a fixed direction without meeting the other. The theorems for the first loop are `linkingNumber_const_left`, `linkingNumber_eq_zero_of_nullhomotopic`, `linkingNumber_eq_zero_of_convex` and `linkingNumber_eq_zero_of_translate`. Each is also given for the second loop, under a name ending in `_right`.
- **The Hopf link.** The circles t ↦ (1 + cos 2πt, 0, sin 2πt) and t ↦ (cos 2πt, sin 2πt, 0) have linking number 1 in the sign convention explained below (`linkingNumber_hopf`). Consequently every integer is a linking number, the first circle cannot be contracted in the complement of the second, no link homotopy ends with the first loop in a convex set that the second one misses, and the Hopf link is not link homotopic to its mirror image if the order and the orientations of the circles are kept (`hopf_not_homotopic_mirror`).

## Orientation

An isomorphism from H₂(S²) to ℤ is determined up to sign. The sign is fixed here by the Mayer-Vietoris construction, and `eq_sphereEquiv_of_hopf` shows that it is equivalently fixed by the value 1 for the Hopf link above. `natAbs_addEquiv_apply` shows that the absolute value does not depend on the choice.

The Gauss map uses a(u) − b(v), not b(v) − a(u). With the orientations above, the first circle crosses the disk bounded by the second one downwards, at the origin. The intersection number with that disk, oriented by the right-hand rule, is therefore −1. Signed crossings and the classical Gauss integral (1/4π)∬ (a − b)·(a′ × b′)/‖a − b‖³ du dv also give −1 for this pair. Thus **`linkingNumber a b` is the negative of the usual linking number**, and `-linkingNumber a b` is the usual one. The latter is the degree of the opposite map (u, v) ↦ (b(v) − a(u))/‖b(v) − a(u)‖, which is proved in `sphereEquiv_opposite_gaussMap`. The comparisons with intersection numbers, crossings and the integral are remarks and are not formalized.

## What is not proved

- There is no comparison with signs of crossings in a diagram, with intersection numbers, or with the Gauss integral.
- Linking number 0 is not claimed to imply that two loops can be separated. For ambient isotopies this is false, as the Whitehead link shows. For link homotopies, where a loop may cross itself, it is a classical theorem of Milnor that is not treated here. The homomorphism `linkingHom b` is not shown to be an isomorphism when b is embedded.
- The class `torusClass` is shown to generate an infinite cyclic direct summand of H₂(T²). The group H₂(T²) itself is not computed.
- Only the part of the Mayer-Vietoris sequence that is needed here is proved: for a cover of X by two contractible open sets U and V, the connecting homomorphism Hₙ₊₂(X) → Hₙ₊₁(U ∩ V) is an isomorphism.
- Homology is only treated for spaces in the universe `Type` and with integer coefficients.

## Modules

- [Chains](GaussLinking/Chains.lean) identifies Mathlib's integral singular chains with finitely supported functions on singular simplices and describes homology classes by explicit cycles. Homotopy invariance is taken from Mathlib.
- [Subdivision](GaussLinking/Subdivision.lean) defines barycentric subdivision of affine simplices and its chain homotopy to the identity.
- [SmallChains](GaussLinking/SmallChains.lean) transports subdivision to singular chains and proves that a chain becomes small for an open cover by two sets after finitely many steps.
- [MayerVietoris](GaussLinking/MayerVietoris.lean) constructs the connecting homomorphism from Hₙ₊₂(X) to Hₙ₊₁(U ∩ V).
- [Circle](GaussLinking/Circle.lean) proves that H₁(ℝ/ℤ) is freely generated by the class of t ↦ t, using lifts to the line, and that the class of a loop made up of two loops is the sum of their classes.
- [Sphere](GaussLinking/Sphere.lean) computes H₂(S²) and the action of a reflection and of the antipodal map.
- [Torus](GaussLinking/Torus.lean) defines the product of a class of degree one with the circle, and the class of the torus.
- [LinkingNumber](GaussLinking/LinkingNumber.lean) contains the definition and the general properties of the linking number.
- [Hopf](GaussLinking/Hopf.lean) and [the main module](GaussLinking.lean) treat the Hopf link and its consequences.

## How the proof works

The sphere is covered by the complements of its two poles. Both are contractible and they meet in a band around the equator, so the connecting homomorphism identifies H₂(S²) with H₁ of the band, which is measured by the winding number about the axis. The reflection in the equatorial plane exchanges the two open sets and is homotopic to the identity on the band, hence it acts by −1. The antipodal map differs from it by a half turn. Exchanging the two factors of the torus exchanges its two triangles and gives another sign. The two signs cancel in the proof of symmetry.

For the Hopf link the first circle is cut into its upper and its lower half. The Gauss map sends the corresponding halves of the torus to the two open sets, and the connecting homomorphism returns the difference of two loops in the band. One of them runs once around the equator and the other one is contractible.

## Boundary cases

The function `linkingNumber` is total. For two loops that meet, the Gauss map is not defined and the value is set to 0. This convention carries no information, and `linkingNumber_eq` requires the loops to be disjoint. In particular the value for a loop and itself is 0 and is not a framing number. Constant loops and loops with self-intersections are allowed. A loop traversed zero times is constant and has linking number 0 with every other loop.

## Example

```lean
import GaussLinking

open GaussLinking

-- The order of the loops does not matter, and reversing one of them changes the sign.
example (a b : C(UnitAddCircle, EuclideanSpace ℝ (Fin 3))) :
    linkingNumber (b.comp ⟨fun u => -u, by fun_prop⟩) a = -linkingNumber a b := by
  rw [linkingNumber_reverse_left, linkingNumber_comm]

-- A continuous family of injective maps of three-space that starts at the identity preserves the
-- linking number.
example (a b : C(UnitAddCircle, EuclideanSpace ℝ (Fin 3)))
    (g : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)))
    (F : (ContinuousMap.id _).Homotopy g) (hF : ∀ t, Function.Injective fun x => F (t, x)) :
    linkingNumber (g.comp a) (g.comp b) = linkingNumber a b :=
  (linkingNumber_comp_eq_of_isotopy F hF a b).symm

-- Two loops on different sides of a horizontal plane are not linked.
example (a b : C(UnitAddCircle, EuclideanSpace ℝ (Fin 3))) (ha : ∀ u, a u 2 < 0)
    (hb : ∀ v, 0 ≤ b v 2) : linkingNumber a b = 0 :=
  linkingNumber_eq_zero_of_convex (K := {x | x 2 < 0})
    (convex_halfSpace_lt (EuclideanSpace.proj 2).toLinearMap.isLinear 0) ha
    fun v => not_lt.mpr (hb v)

-- A loop that runs twice along one circle of the Hopf link has linking number two with the other.
example : linkingNumber (hopfVertical.comp ⟨fun u => (2 : ℤ) • u, by fun_prop⟩)
    hopfHorizontal = 2 := by
  rw [linkingNumber_zsmul_left, linkingNumber_hopf, mul_one]
```

## Related work

The definition of the linking number as the degree of the Gauss map is classical, see Rolfsen, *Knots and Links*, Chapter 5.

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/KnotTheory/PDCode/LinkingNumber/Basic.lean#L188) defines linking numbers combinatorially, from the signed crossings of an oriented planar diagram code. Here the input is a pair of continuous loops in space and the definition uses singular homology; the two definitions are not compared. Self-maps of spheres of every degree on singular homology are available in [TauCeti](https://github.com/TauCetiProject/TauCeti/blob/b1f62893dc0edf54f08fcd82ee0a71ad9ed3fd70/TauCeti/AlgebraicTopology/Sphere/SelfMapDegree.lean), and a Mayer–Vietoris sequence for binary open covers in [sphere-six-complex](https://github.com/deancureton/sphere-six-complex/blob/b783b990d46c5f5ce02a4ecbbb2c02408b452cde/ForMathlib/AlgebraicTopology/SingularHomology/MayerVietoris/ExactSequence.lean). The subdivision of ordered tuples, its chain homotopy and the factor n/(n+1) also appear in the author's [OrderedSubdivision](https://github.com/DINGCHUAN-ZHENG/OrderedSubdivision), without a comparison with singular homology. The supporting homology in this library overlaps with these developments and is included to keep the repository self-contained. None of these projects is a dependency.

## Build and verification

Use Git, Python 3.9 or later, and elan with the pinned Lean 4.36.0 toolchain. Mathlib is locked at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in [lake-manifest.json](lake-manifest.json). Run these commands at the root of a fresh checkout.

```sh
lake exe cache get
python3 scripts/audit.py
lake env python3 scripts/audit.py --negative
```

For ordinary development run `lake build`. The audit builds the project itself. Start with no project directory at `.lake/build/lib/lean`. A populated dependency cache is allowed. The Mathlib cache is optional and building from source may take substantially longer.

[The audit](scripts/audit.py) checks the Lean version and commit, compares the sources, build inputs, audit scripts, README, workflow, license, citation and Git metadata files with [reviewed hashes](scripts/reviewed.json), checks dependency revisions and Git status, and requires all three object parts for each module. The hashes detect changes relative to this revision. Review intentional edits and update the corresponding hashes before repeating the checks.

[Inspection](scripts/Inspect.lean.in) loads the package root at the private level. It compares actual module membership with the [inventory](scripts/declarations.json), rejects local axioms and unsafe or partial constants, then visits dependencies of all local constants, including generated and private ones. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also prints explicit types and individual axiom reports for 65 named declarations and compiles the Lean example above.

The pinned toolchain's `replayFromImports` in `$(lean --print-prefix)/src/lean/LeanChecker.lean` runs in a separate process for each project module. It uses Lean's kernel and trusts the imported environments. The underlying replay skips unsafe and partial constants, hence the separate check. The optional `--fresh` requests a larger replay including imports. It can be expensive and is outside the default checks. Neither replay authenticates the compiler or the dependency cache.

The negative tests distinguish several checks. Removing a name from the pinned list triggers a digest mismatch. Requesting a nonexistent declaration separately exercises membership in the compiled project. Disposable source mutations cover unlisted modules, incomplete proofs, extra axioms, compilation errors, native evaluation, partial definitions and failed subprocesses. The source guard includes comments. Separate compiled controls test the object checker on native evaluation, a partial definition and a nonrecursive unsafe definition without the source guard. The two declaration flags have distinct diagnostics. Additional controls delete a private object part, add a stray object and change the citation and workflow files on disposable copies. The review hash file itself must be checked against the intended Git commit.

## Author, license and citation

This library grew out of earlier Lean proofs and was adapted for independent use with Mathlib. Many proofs were rewritten and further results were added on the way. The novelty of this formalization has not yet been established.

Claude (Anthropic) carried out the extraction, the rewritten and added Lean proofs, the documentation and the local verification. The earlier project was developed with the assistance of other AI agents; its records mention Astra and Gemini-based agents. The contribution of each tool to individual proofs has not been determined. Local verification is described above. Human mathematical review and a hosted CI run require separate confirmation.

Copyright (c) 2026 Dingchuan Zheng. [Apache License 2.0](LICENSE). Dependencies retain their respective licenses.

Please cite Dingchuan Zheng, **GaussLinking**, together with the commit and Lean declaration used. See [CITATION.cff](CITATION.cff).
