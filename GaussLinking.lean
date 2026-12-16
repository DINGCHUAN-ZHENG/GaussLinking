/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GaussLinking.Hopf

/-!
# The integer linking number as the degree of the Gauss map

Two continuous loops `a`, `b` in Euclidean three-space with disjoint images have a linking number
`linkingNumber a b : ℤ`, the degree of the map `(u, v) ↦ (a u - b v) / ‖a u - b v‖` from the torus
to the unit sphere. Homology is Mathlib's integral singular homology. The library proves

* `sphereEquiv`: the second homology of the unit sphere is isomorphic to `ℤ`;
* `linkingNumber_eq_of_homotopy`, `linkingNumber_comp_eq_of_isotopy`: invariance under link homotopy
  and under ambient isotopy;
* `linkingHom_loopInComplement`: for fixed `b` the linking number is a homomorphism on the first
  homology of the complement of `b`;
* `linkingNumber_of_halves`: additivity when the first loop is made up of two loops;
* `linkingNumber_comm`, `linkingNumber_reverse_left`, `linkingNumber_spaceReflection`: symmetry and
  the two sign rules;
* `linkingNumber_eq_zero_of_convex`, `linkingNumber_eq_zero_of_translate`: vanishing for separated
  loops.

This file contains the computation for the Hopf link, whose linking number is `1`, and its
consequences. In particular every integer is a linking number and the two circles of the Hopf link
cannot be pulled apart.

The sign is opposite to the one given by signed crossings and the right-hand rule, see
`linkingNumber`.
-/

@[expose] public section
noncomputable section

open Set

namespace GaussLinking

/-! ### The Hopf link -/

/-- **The Hopf link.** The linking number of the two round circles
`t ↦ (1 + cos 2πt, 0, sin 2πt)` and `t ↦ (cos 2πt, sin 2πt, 0)` is `1`. With the right-hand rule the
same pair has linking number `-1`; see the remark on signs at `linkingNumber`. -/
theorem linkingNumber_hopf : linkingNumber hopfVertical hopfHorizontal = 1 := by
  rw [linkingNumber_eq hopf_disjoint]
  exact sphereEquiv_hopfGaussMap

/-- Every integer is the linking number of two disjoint loops: run `k` times along one circle of the
Hopf link. -/
theorem exists_linkingNumber_eq (k : ℤ) :
    ∃ a b : C(UnitAddCircle, Space), (∀ u v, a u ≠ b v) ∧ linkingNumber a b = k :=
  ⟨hopfVertical.comp ⟨fun u => k • u, by fun_prop⟩, hopfHorizontal,
    fun u v => hopf_disjoint (k • u) v, by
      rw [linkingNumber_zsmul_left, linkingNumber_hopf, mul_one]⟩

/-- The homomorphism `H₁(ℝ³ \ b) → ℤ` defined by a round circle `b` is surjective. -/
theorem linkingHom_hopf_surjective : Function.Surjective (linkingHom hopfHorizontal) := fun k =>
  ⟨k • homologyMap 1 (loopInComplement hopfVertical hopfHorizontal hopf_disjoint) circleClass, by
    rw [map_zsmul, linkingHom_loopInComplement, linkingNumber_hopf, smul_eq_mul, mul_one]⟩

/-- One circle of the Hopf link cannot be contracted in the complement of the other one. -/
theorem hopf_not_nullhomotopic :
    ¬(loopInComplement hopfVertical hopfHorizontal hopf_disjoint).Nullhomotopic := fun h => by
  have h' := linkingNumber_eq_zero_of_nullhomotopic hopf_disjoint h
  rw [linkingNumber_hopf] at h'
  exact one_ne_zero h'

/-- No link homotopy carries the Hopf link to a pair of loops separated by a convex set: if the
first loop ends up in a convex set `K`, then the second loop meets `K`. -/
theorem hopf_not_separable {a b : C(UnitAddCircle, Space)} (A : hopfVertical.Homotopy a)
    (B : hopfHorizontal.Homotopy b) (h : ∀ t u v, A (t, u) ≠ B (t, v)) {K : Set Space}
    (hK : Convex ℝ K) (ha : ∀ u, a u ∈ K) : ∃ v, b v ∈ K := by
  by_contra! hb
  have e := linkingNumber_eq_of_homotopy A B h
  rw [linkingNumber_hopf, linkingNumber_eq_zero_of_convex hK ha hb] at e
  exact one_ne_zero e

/-- The Hopf link is not link homotopic to its mirror image if the order and the orientations of the
two circles are kept: in every motion to the mirror image the two loops meet. -/
theorem hopf_not_homotopic_mirror
    (A : hopfVertical.Homotopy (spaceReflection.comp hopfVertical))
    (B : hopfHorizontal.Homotopy (spaceReflection.comp hopfHorizontal)) :
    ∃ t u v, A (t, u) = B (t, v) := by
  by_contra! h
  have e := linkingNumber_eq_of_homotopy A B h
  rw [linkingNumber_spaceReflection, linkingNumber_hopf] at e
  norm_num at e

/-- The explicit class of the torus generates an infinite cyclic direct summand of the second
homology of the torus: some homomorphism to `ℤ` sends it to `1`. -/
theorem exists_hom_torusClass : ∃ φ : H 2 Torus →+ ℤ, φ torusClass = 1 :=
  ⟨sphereEquiv.toAddMonoidHom.comp (homologyMap 2 hopfGaussMap), sphereEquiv_hopfGaussMap⟩

/-! ### The second homology of the sphere and its generator -/

/-- The second integral singular homology of the unit sphere is infinite cyclic, stated with
Mathlib's definitions only. -/
theorem nonempty_homology_unitSphere_addEquiv :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor AddCommGrpCat.{0} 2).obj
      (AddCommGrpCat.of ℤ)).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : AddCommGrpCat.{0}) ≃+ ℤ) :=
  ⟨sphereEquiv⟩

/-- The choice of the isomorphism `H₂(S²) ≃ ℤ` only matters up to sign. -/
theorem natAbs_addEquiv_apply (e : H 2 UnitSphere ≃+ ℤ) (x : H 2 UnitSphere) :
    (e x).natAbs = (sphereEquiv x).natAbs := by
  have h : e x = sphereEquiv x * e (sphereEquiv.symm 1) := by
    rw [← smul_eq_mul, ← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one, AddEquiv.symm_apply_apply]
  have h1 : IsUnit (e (sphereEquiv.symm 1)) := by
    refine IsUnit.of_mul_eq_one (sphereEquiv (e.symm 1)) ?_
    have h2 : sphereEquiv (e.symm 1) * e (sphereEquiv.symm 1) = 1 := by
      rw [← smul_eq_mul, ← map_zsmul, ← map_zsmul, smul_eq_mul, mul_one, AddEquiv.symm_apply_apply,
        AddEquiv.apply_symm_apply]
    rw [mul_comm, h2]
  rw [h, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp h1, mul_one]

/-- The sign is fixed by the Hopf link: `sphereEquiv` is the only isomorphism `H₂(S²) ≃ ℤ` for which
the Gauss map of the Hopf link has degree `1`. -/
theorem eq_sphereEquiv_of_hopf (e : H 2 UnitSphere ≃+ ℤ)
    (he : e (homologyMap 2 (gaussMap hopfVertical hopfHorizontal hopf_disjoint) torusClass) = 1) :
    e = sphereEquiv := by
  have h1 : homologyMap 2 (gaussMap hopfVertical hopfHorizontal hopf_disjoint) torusClass =
      sphereEquiv.symm 1 := by
    rw [AddEquiv.eq_symm_apply]
    exact sphereEquiv_hopfGaussMap
  ext x
  have h : x = sphereEquiv x • sphereEquiv.symm 1 := by
    rw [← map_zsmul, smul_eq_mul, mul_one, AddEquiv.symm_apply_apply]
  rw [h1] at he
  conv_lhs => rw [h, map_zsmul, he, smul_eq_mul, mul_one]

end GaussLinking
