/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GaussLinking.Circle
public import GaussLinking.MayerVietoris
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The second homology of the two-sphere

The unit sphere of `EuclideanSpace ℝ (Fin 3)` is covered by the complements of its two poles. Both
are contractible and their intersection retracts to the equator, a circle. The Mayer-Vietoris
isomorphism therefore gives `sphereEquiv : H 2 UnitSphere ≃+ ℤ`.

The reflection in the equatorial plane exchanges the two open sets and is homotopic to the identity
on their intersection, so it acts by `-1` (`homologyMap_reflection`). The antipodal map is this
reflection followed by a half turn about the axis, so it acts by `-1` as well
(`homologyMap_antipode`).
-/

@[expose] public section
noncomputable section

open Metric Set
open scoped unitInterval

namespace GaussLinking

/-- Euclidean three-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere in Euclidean three-space. -/
abbrev UnitSphere : Type := sphere (0 : Space) 1

/-- A map to three-space is continuous if its three coordinates are. -/
theorem continuous_vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => (!₂[f x, g x, h x] : Space) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

/-- The equation of the unit sphere. -/
theorem mem_unitSphere_iff (v : Space) :
    v ∈ sphere (0 : Space) 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow]

/-- The coordinates of a point of the unit sphere satisfy its equation. -/
theorem sq_add_sq_add_sq (x : UnitSphere) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 :=
  (mem_unitSphere_iff x.1).mp x.2

/-- Division by the norm, from nonzero vectors to the unit sphere. -/
def toUnitSphere : C({v : Space // v ≠ 0}, UnitSphere) where
  toFun v := ⟨‖v.1‖⁻¹ • v.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.norm.inv₀ fun v => norm_ne_zero_iff.mpr v.2).smul
      continuous_subtype_val

/-- The vector underlying a normalized vector. -/
@[simp]
theorem toUnitSphere_val (v : {v : Space // v ≠ 0}) : (toUnitSphere v).1 = ‖v.1‖⁻¹ • v.1 := rfl

/-- The north pole `(0, 0, 1)`. -/
def northPole : UnitSphere := ⟨!₂[0, 0, 1], (mem_unitSphere_iff _).mpr (by simp)⟩

/-- The complement of the south pole. -/
def upperCap : Set UnitSphere := {-northPole}ᶜ

/-- The complement of the north pole. -/
def lowerCap : Set UnitSphere := {northPole}ᶜ

/-- The complement of the south pole is open. -/
theorem isOpen_upperCap : IsOpen upperCap := isOpen_compl_singleton

/-- The complement of the north pole is open. -/
theorem isOpen_lowerCap : IsOpen lowerCap := isOpen_compl_singleton

/-- The south pole is the only point of height `-1`. -/
theorem mem_upperCap_iff (x : UnitSphere) : x ∈ upperCap ↔ x.1 2 ≠ -1 := by
  have hx := sq_add_sq_add_sq x
  refine not_congr ⟨?_, fun h => ?_⟩
  · rintro rfl
    simp [northPole]
  · have h0 : x.1 0 = 0 := by rw [h] at hx; nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
    have h1 : x.1 1 = 0 := by rw [h] at hx; nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [northPole, h, h0, h1]

/-- The north pole is the only point of height `1`. -/
theorem mem_lowerCap_iff (x : UnitSphere) : x ∈ lowerCap ↔ x.1 2 ≠ 1 := by
  have hx := sq_add_sq_add_sq x
  refine not_congr ⟨?_, fun h => ?_⟩
  · rintro rfl
    simp [northPole]
  · have h0 : x.1 0 = 0 := by rw [h] at hx; nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
    have h1 : x.1 1 = 0 := by rw [h] at hx; nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [northPole, h, h0, h1]

/-- The complements of the two poles cover the sphere. -/
theorem upperCap_union_lowerCap : upperCap ∪ lowerCap = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases h : x.1 2 = -1
  · exact Or.inr ((mem_lowerCap_iff x).mpr (by rw [h]; norm_num))
  · exact Or.inl ((mem_upperCap_iff x).mpr h)

/-- The complement of a point of the sphere is contractible, by stereographic projection. -/
theorem contractibleSpace_compl_singleton (v : UnitSphere) :
    ContractibleSpace ({v}ᶜ : Set UnitSphere) := by
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp⟩
  let e := stereographic' 2 v
  have hs : e.source = {v}ᶜ := stereographic'_source v
  have ht : e.target = univ := stereographic'_target v
  exact ((Homeomorph.setCongr hs.symm).trans (e.toHomeomorphSourceTarget.trans
    ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))).contractibleSpace

/-- The complement of the south pole is contractible. -/
instance contractibleSpace_upperCap : ContractibleSpace upperCap :=
  contractibleSpace_compl_singleton _

/-- The complement of the north pole is contractible. -/
instance contractibleSpace_lowerCap : ContractibleSpace lowerCap :=
  contractibleSpace_compl_singleton _

/-- The sphere without its two poles. -/
abbrev Band : Type := (upperCap ∩ lowerCap : Set UnitSphere)

/-- The band consists of the points of the sphere off the vertical axis. -/
theorem mem_band_iff (x : UnitSphere) : x ∈ upperCap ∩ lowerCap ↔ 0 < x.1 0 ^ 2 + x.1 1 ^ 2 := by
  have hx := sq_add_sq_add_sq x
  rw [mem_inter_iff, mem_upperCap_iff, mem_lowerCap_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h : x.1 2 ^ 2 ≠ 1 := fun h => (mul_self_eq_one_iff.mp (by rwa [← sq])).elim h2 h1
    have : x.1 2 ^ 2 < 1 := lt_of_le_of_ne (by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]) h
    linarith
  · intro h
    constructor <;> intro h' <;> rw [h'] at hx <;> linarith

/-! ### The equatorial band -/

/-- The coordinates of a normalized vector. -/
theorem toUnitSphere_apply (v : {v : Space // v ≠ 0}) (i : Fin 3) :
    (toUnitSphere v).1 i = ‖v.1‖⁻¹ * v.1 i := rfl

/-- Vectors off the axis are sent to points of the band. -/
theorem toUnitSphere_mem_band {v : {v : Space // v ≠ 0}} (h : 0 < v.1 0 ^ 2 + v.1 1 ^ 2) :
    toUnitSphere v ∈ upperCap ∩ lowerCap := by
  rw [mem_band_iff, toUnitSphere_apply, toUnitSphere_apply, mul_pow, mul_pow, ← mul_add]
  have : 0 < ‖v.1‖ := norm_pos_iff.mpr v.2
  positivity

/-- A vector off the vertical axis is nonzero. -/
theorem ne_zero_of_sq_add_sq_pos {v : Space} (h : 0 < v 0 ^ 2 + v 1 ^ 2) : v ≠ 0 := by
  rintro rfl
  simp at h

/-- The vector `(x₀, x₁, s x₂)` attached to a point of the band. -/
def squashVector (p : ℝ × Band) : {v : Space // v ≠ 0} :=
  ⟨!₂[p.2.1.1 0, p.2.1.1 1, p.1 * p.2.1.1 2],
    ne_zero_of_sq_add_sq_pos (by simpa using (mem_band_iff p.2.1).mp p.2.2)⟩

/-- Multiplication of the height by `s`, followed by normalization. -/
def squashFamily : C(ℝ × Band, Band) where
  toFun p := ⟨toUnitSphere (squashVector p), toUnitSphere_mem_band (by
    simpa [squashVector] using (mem_band_iff p.2.1).mp p.2.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (toUnitSphere.continuous.comp (Continuous.subtype_mk ?_ _)) _
    exact continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

/-- The self map of the band that multiplies the height by `s` and normalizes. -/
def squash (s : ℝ) : C(Band, Band) :=
  squashFamily.comp ((ContinuousMap.const _ s).prodMk (ContinuousMap.id _))

/-- All maps `squash s` are homotopic. -/
theorem squash_homotopic (s t : ℝ) : (squash s).Homotopic (squash t) :=
  ⟨{ toFun := fun p => squashFamily ((1 - p.1) * s + p.1 * t, p.2)
     continuous_toFun := squashFamily.continuous.comp (by fun_prop)
     map_zero_left := fun x => by simp [squash]
     map_one_left := fun x => by simp [squash] }⟩

/-- A unit vector is its own normalization. -/
theorem toUnitSphere_of_norm_eq_one {v : {v : Space // v ≠ 0}} (h : ‖v.1‖ = 1) :
    (toUnitSphere v).1 = v.1 := by
  rw [toUnitSphere_val, h, inv_one, one_smul]

/-- `squash 1` is the identity. -/
theorem squash_one : squash 1 = ContinuousMap.id _ := by
  ext x : 1
  apply Subtype.ext
  apply Subtype.ext
  have e : (squashVector (1, x)).1 = x.1.1 := by
    ext i
    fin_cases i <;> simp [squashVector]
  have h : ‖(squashVector (1, x)).1‖ = 1 := by
    rw [e]
    exact mem_sphere_zero_iff_norm.mp x.1.2
  exact (toUnitSphere_of_norm_eq_one h).trans e

/-- The horizontal part of a point, as a complex number. -/
def horizontal (x : Space) : ℂ := ⟨x 0, x 1⟩

/-- The horizontal part depends continuously on the point. -/
theorem continuous_horizontal : Continuous horizontal := by
  have e : horizontal = fun x : Space => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
    funext x
    exact (Complex.re_add_im (horizontal x)).symm
  rw [e]
  fun_prop

/-- The squared norm of the horizontal part. -/
theorem norm_horizontal_sq (x : Space) : ‖horizontal x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, horizontal, Complex.normSq_mk]
  ring

/-- The horizontal part of a point of the band is nonzero. -/
theorem norm_horizontal_pos (x : Band) : 0 < ‖horizontal x.1.1‖ := by
  have h := (mem_band_iff x.1).mp x.2
  rw [← norm_horizontal_sq] at h
  exact (sq_pos_iff.mp h).lt_of_le' (norm_nonneg _)

/-- The direction of the horizontal part of a point of the band. -/
def bandDirection : C(Band, Circle) where
  toFun x := ⟨horizontal x.1.1 / ‖horizontal x.1.1‖, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
    simp [(norm_horizontal_pos x).ne']⟩
  continuous_toFun := by
    have h : Continuous fun x : Band => horizontal x.1.1 :=
      continuous_horizontal.comp (by fun_prop)
    exact Continuous.subtype_mk (h.div (by fun_prop) fun x => by
      simpa using (norm_horizontal_pos x).ne') _

/-- The angle of a point of the band, measured in full turns. -/
def bandAngle : C(Band, UnitAddCircle) :=
  ((AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm : C(Circle, UnitAddCircle)).comp
    bandDirection

/-- The angle of a point of the band determines its direction. -/
theorem toCircle_bandAngle (x : Band) : (bandAngle x).toCircle = bandDirection x := by
  rw [← AddCircle.homeomorphCircle_apply (one_ne_zero (α := ℝ))]
  exact Homeomorph.apply_symm_apply _ _

/-- The coordinates of a point of the unit circle satisfy its equation. -/
theorem re_sq_add_im_sq (u : UnitAddCircle) :
    (u.toCircle : ℂ).re ^ 2 + (u.toCircle : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe u.toCircle
  rw [Complex.normSq_apply] at h
  linear_combination h

/-- The equator `u ↦ (cos 2πu, sin 2πu, 0)`. -/
def equator : C(UnitAddCircle, Band) where
  toFun u := ⟨⟨!₂[(u.toCircle : ℂ).re, (u.toCircle : ℂ).im, 0], (mem_unitSphere_iff _).mpr (by
    simpa using re_sq_add_im_sq u)⟩, (mem_band_iff _).mpr (by
    simp [re_sq_add_im_sq u])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

/-- The equator in coordinates. -/
theorem equator_val (u : UnitAddCircle) :
    (equator u).1.1 = !₂[(u.toCircle : ℂ).re, (u.toCircle : ℂ).im, 0] := rfl

/-- The angle of a point of the equator is its parameter. -/
theorem bandAngle_equator (u : UnitAddCircle) : bandAngle (equator u) = u := by
  apply AddCircle.injective_toCircle (one_ne_zero (α := ℝ))
  rw [toCircle_bandAngle]
  apply Circle.ext
  have e : horizontal (equator u).1.1 = (u.toCircle : ℂ) := by
    apply Complex.ext <;> simp [horizontal, equator_val]
  change horizontal (equator u).1.1 / ‖horizontal (equator u).1.1‖ = _
  rw [e, Circle.norm_coe]
  simp

/-- The point of the equator with the same angle is obtained by `squash 0`. -/
theorem equator_bandAngle (x : Band) : equator (bandAngle x) = squash 0 x := by
  apply Subtype.ext
  apply Subtype.ext
  rw [equator_val, toCircle_bandAngle]
  have hn : ‖(squashVector (0, x)).1‖ = ‖horizontal x.1.1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_horizontal_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [squashVector]
  change _ = ‖(squashVector (0, x)).1‖⁻¹ • (squashVector (0, x)).1
  rw [hn]
  have hc : ((bandDirection x : Circle) : ℂ) =
      ((‖horizontal x.1.1‖⁻¹ : ℝ) : ℂ) * horizontal x.1.1 := by
    change horizontal x.1.1 / ‖horizontal x.1.1‖ = _
    push_cast
    ring
  rw [hc, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ext i
  fin_cases i <;> simp [squashVector, horizontal]

/-- The band is homotopy equivalent to the circle, through its angle and the equator. -/
def bandHomotopyEquiv : ContinuousMap.HomotopyEquiv Band UnitAddCircle where
  toFun := bandAngle
  invFun := equator
  left_inv := by
    have e : equator.comp bandAngle = squash 0 := ContinuousMap.ext equator_bandAngle
    rw [e, ← squash_one]
    exact squash_homotopic 0 1
  right_inv := by
    have e : bandAngle.comp equator = ContinuousMap.id _ := ContinuousMap.ext bandAngle_equator
    rw [e]

/-! ### The second homology of the sphere -/

/-- **The second homology of the two-sphere.** For Mathlib's singular homology with integral
coefficients, `H₂(S²) ≃ ℤ`. The isomorphism is the Mayer-Vietoris isomorphism for the complements of
the poles, followed by the winding number around the axis. -/
def sphereEquiv : H 2 UnitSphere ≃+ ℤ :=
  ((connectingEquiv 0 isOpen_upperCap isOpen_lowerCap upperCap_union_lowerCap).trans
    (homologyEquiv 1 bandHomotopyEquiv)).trans circleEquiv

/-- The definition of `sphereEquiv`, spelled out. -/
theorem sphereEquiv_apply (x : H 2 UnitSphere) :
    sphereEquiv x = circleEquiv (homologyMap 1 bandAngle
      (connecting 0 isOpen_upperCap isOpen_lowerCap upperCap_union_lowerCap x)) := rfl

/-- The reflection in the equatorial plane. -/
def reflection : C(UnitSphere, UnitSphere) where
  toFun x := ⟨!₂[x.1 0, x.1 1, -x.1 2], (mem_unitSphere_iff _).mpr (by
    simpa using sq_add_sq_add_sq x)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)) _

/-- The reflection in coordinates. -/
theorem reflection_val (x : UnitSphere) : (reflection x).1 = !₂[x.1 0, x.1 1, -x.1 2] := rfl

/-- The reflection sends the complement of the south pole to that of the north pole. -/
theorem mapsTo_reflection_upperCap : MapsTo reflection upperCap lowerCap := fun x hx => by
  rw [mem_upperCap_iff] at hx
  rw [mem_lowerCap_iff, reflection_val]
  exact fun h => hx (by simpa [neg_eq_iff_eq_neg] using h)

/-- The reflection sends the complement of the north pole to that of the south pole. -/
theorem mapsTo_reflection_lowerCap : MapsTo reflection lowerCap upperCap := fun x hx => by
  rw [mem_lowerCap_iff] at hx
  rw [mem_upperCap_iff, reflection_val]
  exact fun h => hx (by simpa using h)

/-- The reflection preserves the band. -/
theorem mapsTo_reflection_band :
    MapsTo reflection (upperCap ∩ lowerCap) (upperCap ∩ lowerCap) :=
  fun _ hx => ⟨mapsTo_reflection_lowerCap hx.2, mapsTo_reflection_upperCap hx.1⟩

/-- On the band the reflection is `squash (-1)`. -/
theorem restrict_reflection : restrictMap reflection mapsTo_reflection_band = squash (-1) := by
  ext x : 1
  apply Subtype.ext
  apply Subtype.ext
  have e : (squashVector (-1, x)).1 = (reflection x.1).1 := by
    rw [reflection_val]
    ext i
    fin_cases i <;> simp [squashVector]
  have h : ‖(squashVector (-1, x)).1‖ = 1 := by
    rw [e]
    exact mem_sphere_zero_iff_norm.mp (reflection x.1).2
  exact ((toUnitSphere_of_norm_eq_one h).trans e).symm

/-- The reflection in the equatorial plane acts by `-1` on the second homology of the sphere. -/
theorem homologyMap_reflection (x : H 2 UnitSphere) : homologyMap 2 reflection x = -x := by
  apply (connectingEquiv 0 isOpen_upperCap isOpen_lowerCap upperCap_union_lowerCap).injective
  have h := connecting_swap (n := 0) isOpen_upperCap isOpen_lowerCap upperCap_union_lowerCap
    isOpen_upperCap isOpen_lowerCap upperCap_union_lowerCap reflection mapsTo_reflection_upperCap
    mapsTo_reflection_lowerCap mapsTo_reflection_band x
  refine Eq.trans h ?_
  have e : (restrictMap reflection mapsTo_reflection_band).Homotopic (ContinuousMap.id _) := by
    rw [restrict_reflection, ← squash_one]
    exact squash_homotopic _ _
  rw [map_neg, homologyMap_congr 1 e]
  exact congrArg Neg.neg (homologyMap_id 1 _)

/-- The rotation of the sphere about its axis through the angle `t`. -/
def rotationFamily : C(ℝ × UnitSphere, UnitSphere) where
  toFun p := ⟨!₂[Real.cos p.1 * p.2.1 0 - Real.sin p.1 * p.2.1 1,
      Real.sin p.1 * p.2.1 0 + Real.cos p.1 * p.2.1 1, p.2.1 2],
    (mem_unitSphere_iff _).mpr (by
      have h := sq_add_sq_add_sq p.2
      have h' := Real.sin_sq_add_cos_sq p.1
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination h + (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) * h')⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)) _

/-- The rotation in coordinates. -/
theorem rotationFamily_val (t : ℝ) (x : UnitSphere) : (rotationFamily (t, x)).1 =
    !₂[Real.cos t * x.1 0 - Real.sin t * x.1 1, Real.sin t * x.1 0 + Real.cos t * x.1 1, x.1 2] :=
  rfl

/-- The antipodal map of the sphere. -/
def antipode : C(UnitSphere, UnitSphere) := ⟨fun x => -x, continuous_neg⟩

/-- The antipodal map is homotopic to the reflection in the equatorial plane. -/
theorem antipode_homotopic_reflection : antipode.Homotopic reflection := by
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p => rotationFamily (p.1 * Real.pi, reflection p.2)
    continuous_toFun := rotationFamily.continuous.comp (by fun_prop)
    map_zero_left := fun x => ?_
    map_one_left := fun x => ?_ }⟩
  · apply Subtype.ext
    rw [rotationFamily_val]
    ext i
    fin_cases i <;> simp
  · apply Subtype.ext
    rw [rotationFamily_val]
    ext i
    fin_cases i <;> simp [reflection_val, antipode]

/-- **The antipodal map of the two-sphere has degree `-1`.** -/
theorem homologyMap_antipode (x : H 2 UnitSphere) : homologyMap 2 antipode x = -x := by
  rw [homologyMap_congr 2 antipode_homotopic_reflection, homologyMap_reflection]

/-- The two-sphere is not contractible. -/
theorem not_contractibleSpace_unitSphere : ¬ContractibleSpace UnitSphere := fun _ => by
  have h := sphereEquiv.apply_symm_apply 1
  rw [homology_eq_zero 1 (sphereEquiv.symm 1), map_zero] at h
  exact zero_ne_one h

/-- The antipodal map of the two-sphere is not homotopic to the identity. -/
theorem not_homotopic_antipode_id : ¬antipode.Homotopic (ContinuousMap.id _) := fun h => by
  have e := congrArg sphereEquiv (homologyMap_antipode (sphereEquiv.symm 1))
  rw [homologyMap_congr 2 h, homologyMap_id, map_neg, AddEquiv.apply_symm_apply] at e
  norm_num at e

end GaussLinking
