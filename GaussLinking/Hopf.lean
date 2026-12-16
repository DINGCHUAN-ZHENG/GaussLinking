/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GaussLinking.LinkingNumber

/-!
# The Hopf link

The standard Hopf link consists of two round unit circles, one in the horizontal coordinate plane
with center at the origin and one in a vertical coordinate plane with center `(1, 0, 0)`, so that
each passes through the center of the other. This file computes its linking number with the
orientations below and the generator of `H₂(S²)` chosen in `GaussLinking.Sphere`: it is `1`.

The computation cuts the first circle into its upper and its lower half. The Gauss map sends the
upper half of the torus to the complement of the south pole and the lower half to the complement of
the north pole. The connecting homomorphism therefore returns the difference of two loops of the
equatorial band, one of which runs once around the axis while the other one can be contracted.
-/

@[expose] public section
noncomputable section

open Set
open scoped unitInterval

namespace GaussLinking

/-! ### The two circles -/

/-- The first circle of the Hopf link, `t ↦ (1 + cos 2πt, 0, sin 2πt)`. -/
def hopfVertical : C(UnitAddCircle, Space) :=
  ⟨fun u => !₂[1 + (u.toCircle : ℂ).re, 0, (u.toCircle : ℂ).im],
    continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)⟩

/-- The second circle of the Hopf link, `t ↦ (cos 2πt, sin 2πt, 0)`. -/
def hopfHorizontal : C(UnitAddCircle, Space) :=
  ⟨fun v => !₂[(v.toCircle : ℂ).re, (v.toCircle : ℂ).im, 0],
    continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)⟩

/-- The real part of the point of the unit circle at the angle `2πt`. -/
theorem toCircle_re (t : ℝ) :
    (AddCircle.toCircle (t : UnitAddCircle) : ℂ).re = Real.cos (2 * Real.pi * t) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, div_one]

/-- The imaginary part of the point of the unit circle at the angle `2πt`. -/
theorem toCircle_im (t : ℝ) :
    (AddCircle.toCircle (t : UnitAddCircle) : ℂ).im = Real.sin (2 * Real.pi * t) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, div_one]

/-- The first circle in terms of cosine and sine. -/
theorem hopfVertical_coe (t : ℝ) : hopfVertical (t : UnitAddCircle) =
    !₂[1 + Real.cos (2 * Real.pi * t), 0, Real.sin (2 * Real.pi * t)] := by
  rw [← toCircle_re, ← toCircle_im]
  rfl

/-- The second circle in terms of cosine and sine. -/
theorem hopfHorizontal_coe (t : ℝ) : hopfHorizontal (t : UnitAddCircle) =
    !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t), 0] := by
  rw [← toCircle_re, ← toCircle_im]
  rfl

/-- The two circles of the Hopf link are disjoint. -/
theorem hopf_disjoint (u v : UnitAddCircle) : hopfVertical u ≠ hopfHorizontal v := by
  intro h
  have h0 : 1 + (u.toCircle : ℂ).re = (v.toCircle : ℂ).re := congrArg (fun x : Space => x 0) h
  have h1 : 0 = (v.toCircle : ℂ).im := congrArg (fun x : Space => x 1) h
  have h2 : (u.toCircle : ℂ).im = 0 := congrArg (fun x : Space => x 2) h
  have hu := re_sq_add_im_sq u
  have hv := re_sq_add_im_sq v
  rw [h2] at hu
  rw [← h1, ← h0] at hv
  nlinarith

/-- The Gauss map of the Hopf link. -/
def hopfGaussMap : C(Torus, UnitSphere) := gaussMap hopfVertical hopfHorizontal hopf_disjoint

/-- The difference vector of the two circles in coordinates. -/
theorem hopf_sub (u v : UnitAddCircle) : hopfVertical u - hopfHorizontal v =
    !₂[1 + (u.toCircle : ℂ).re - (v.toCircle : ℂ).re, -(v.toCircle : ℂ).im,
      (u.toCircle : ℂ).im] := by
  ext i
  fin_cases i <;> simp [hopfVertical, hopfHorizontal]

/-- The height of the Gauss map of the Hopf link. -/
theorem hopfGaussMap_height (u v : UnitAddCircle) : (hopfGaussMap (u, v)).1 2 =
    ‖hopfVertical u - hopfHorizontal v‖⁻¹ * (u.toCircle : ℂ).im := by
  change ‖hopfVertical u - hopfHorizontal v‖⁻¹ * (hopfVertical u - hopfHorizontal v) 2 = _
  rw [hopf_sub]
  rfl

/-- The Gauss map sends the upper half of the first circle away from the south pole. -/
theorem hopfGaussMap_mem_upperCap {u : UnitAddCircle} (hu : 0 ≤ (u.toCircle : ℂ).im)
    (v : UnitAddCircle) : hopfGaussMap (u, v) ∈ upperCap := by
  rw [mem_upperCap_iff, hopfGaussMap_height]
  have := mul_nonneg (inv_nonneg.mpr (norm_nonneg (hopfVertical u - hopfHorizontal v))) hu
  linarith

/-- The Gauss map sends the lower half of the first circle away from the north pole. -/
theorem hopfGaussMap_mem_lowerCap {u : UnitAddCircle} (hu : (u.toCircle : ℂ).im ≤ 0)
    (v : UnitAddCircle) : hopfGaussMap (u, v) ∈ lowerCap := by
  rw [mem_lowerCap_iff, hopfGaussMap_height]
  have := mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (norm_nonneg (hopfVertical u - hopfHorizontal v))) hu
  linarith

/-! ### The two boundary loops -/

/-- The loop `v ↦ hopfGaussMap (u, v)` for a point `u` where the first circle crosses the horizontal
plane. -/
def hopfBoundaryLoop (u : UnitAddCircle) (hu : (u.toCircle : ℂ).im = 0) : C(UnitAddCircle, Band) :=
  ⟨fun v => ⟨hopfGaussMap (u, v), hopfGaussMap_mem_upperCap hu.ge v,
    hopfGaussMap_mem_lowerCap hu.le v⟩, by fun_prop⟩

/-- The point of the circle at half a turn. -/
def halfTurn : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

/-- Half a turn is the point `-1` of the unit circle. -/
theorem toCircle_halfTurn : (halfTurn.toCircle : ℂ) = -1 := by
  apply Complex.ext
  · rw [halfTurn, toCircle_re, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp
  · rw [halfTurn, toCircle_im, show 2 * Real.pi * (1 / 2) = Real.pi by ring]
    simp

/-- The first circle of the Hopf link crosses the horizontal plane at half a turn. -/
theorem toCircle_halfTurn_im : (halfTurn.toCircle : ℂ).im = 0 := by
  simp [toCircle_halfTurn]

/-- The first circle of the Hopf link crosses the horizontal plane at the parameter `0`. -/
theorem toCircle_zero_im : ((0 : UnitAddCircle).toCircle : ℂ).im = 0 := by
  simp

/-- The loop over the crossing at the origin is the equator, with a phase shift of half a turn. -/
theorem hopfBoundaryLoop_halfTurn : hopfBoundaryLoop halfTurn toCircle_halfTurn_im =
    equator.comp ⟨fun v => v + halfTurn, by fun_prop⟩ := by
  ext v : 1
  apply Subtype.ext
  apply Subtype.ext
  have e : hopfVertical halfTurn - hopfHorizontal v = (equator (v + halfTurn)).1.1 := by
    rw [hopf_sub, equator_val, AddCircle.toCircle_add, Circle.coe_mul, toCircle_halfTurn]
    ext i
    fin_cases i <;> simp
  have hn : ‖hopfVertical halfTurn - hopfHorizontal v‖ = 1 := by
    rw [e]
    exact mem_sphere_zero_iff_norm.mp (equator _).1.2
  change ‖hopfVertical halfTurn - hopfHorizontal v‖⁻¹ •
    (hopfVertical halfTurn - hopfHorizontal v) = _
  rw [hn, inv_one, one_smul, e]
  rfl

/-- The loop over the other crossing stays on one side of the axis and can be contracted. -/
theorem hopfBoundaryLoop_zero : (hopfBoundaryLoop 0 toCircle_zero_im).Nullhomotopic := by
  have hpos (s : I) (v : UnitAddCircle) :
      0 < 2 - (σ s : ℝ) * (v.toCircle : ℂ).re := by
    have h := re_sq_add_im_sq v
    have h1 : (v.toCircle : ℂ).re ≤ 1 := by nlinarith [sq_nonneg (v.toCircle : ℂ).im]
    nlinarith [(σ s).2.1, (σ s).2.2]
  let f (s : I) (v : UnitAddCircle) : Space :=
    !₂[2 - (σ s : ℝ) * (v.toCircle : ℂ).re, -((σ s : ℝ) * (v.toCircle : ℂ).im), 0]
  have hf (s : I) (v : UnitAddCircle) : 0 < f s v 0 ^ 2 + f s v 1 ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (hpos s v) 2) (sq_nonneg _)
  let K : C(I × UnitAddCircle, Band) :=
    ⟨fun p => ⟨toUnitSphere ⟨f p.1 p.2, ne_zero_of_sq_add_sq_pos (hf p.1 p.2)⟩,
      toUnitSphere_mem_band (hf p.1 p.2)⟩, by
      refine Continuous.subtype_mk (toUnitSphere.continuous.comp (Continuous.subtype_mk ?_ _)) _
      exact continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)⟩
  refine ⟨K (1, 0), ⟨{
    toFun := K
    continuous_toFun := K.continuous
    map_zero_left := fun v => ?_
    map_one_left := fun v => ?_ }⟩⟩
  · apply Subtype.ext
    refine congrArg toUnitSphere (Subtype.ext ?_)
    change f 0 v = hopfVertical 0 - hopfHorizontal v
    rw [hopf_sub]
    ext i
    fin_cases i <;> simp [f]
    norm_num
  · apply Subtype.ext
    refine congrArg toUnitSphere (Subtype.ext ?_)
    simp [f]

/-! ### The decomposition of the torus cycle -/

/-- The product of a point with the fundamental cycle is the circle over that point. -/
theorem cross₀_point (u : UnitAddCircle) :
    cross₀ UnitAddCircle (Finsupp.single (pointSimplex u) 1) =
      push 1 ((ContinuousMap.const _ u).prodMk (ContinuousMap.id _))
        (Finsupp.single circleEdge 1) := by
  rw [cross₀_single, push_single]
  congr 1
  ext t : 1
  rw [prismSimplex_apply]
  simp [pointSimplex, circleEdge_apply, Fin.sum_univ_two]

/-- The image of the part of the torus over an arc lies in `A` if the Gauss map sends all points
over the arc to `A`. -/
theorem push_cross₁_arc_mem {A : Set UnitSphere} {x y : ℝ} (hxy : x ≤ y)
    (h : ∀ r ∈ Icc x y, ∀ v, hopfGaussMap ((r : UnitAddCircle), v) ∈ A) :
    push 2 hopfGaussMap (cross₁ UnitAddCircle (arc x y)) ∈ LinearMap.range (push 2 (incl A)) := by
  have key (a : Fin 3 → Fin 2) (k : Fin 3 → ℤ) :
      Finsupp.single (hopfGaussMap.comp
        (prismSimplex (circleProj.comp (segmentSimplex x y)) a k)) (1 : ℤ) ∈
          LinearMap.range (push 2 (incl A)) := by
    refine mem_range_push_incl.mpr (Finsupp.single_mem_supported ℤ _ fun t => h _ ?_ _)
    change segmentSimplex x y (Convexity.StdSimplex.map a t) ∈ Icc x y
    generalize Convexity.StdSimplex.map a t = s
    have h0 := s.weights_nonneg 0
    have h1 := s.weights_nonneg 1
    have h2 := s.total_fin_two
    have h3 := mul_nonneg h0 (sub_nonneg.mpr hxy)
    have h4 := mul_nonneg h1 (sub_nonneg.mpr hxy)
    change s.weights 0 * x + s.weights 1 * y ∈ Icc x y
    constructor
    · linear_combination h4 - x * h2
    · linear_combination h3 + y * h2
  rw [arc, cross₁_single, map_sub, push_single, push_single]
  exact Submodule.sub_mem _ (key _ _) (key _ _)

/-- The two loops over the crossings of the first circle with the horizontal plane, as a cycle of
the band. -/
def hopfBoundaryCycle : SingularCycle 0 Band :=
  pushCycle 0 (hopfBoundaryLoop halfTurn toCircle_halfTurn_im) circleCycle -
    pushCycle 0 (hopfBoundaryLoop 0 toCircle_zero_im) circleCycle

/-- The decomposition of the torus over the two halves of the first circle computes the connecting
homomorphism on the image of the torus class. -/
theorem isConnectingPair_hopf :
    IsConnectingPair upperCap lowerCap (pushCycle 1 hopfGaussMap torusCycle) hopfBoundaryCycle := by
  obtain ⟨A, hA⟩ := push_cross₁_arc_mem (A := upperCap) (x := 0) (y := 1 / 2) (by norm_num)
    fun r hr v => hopfGaussMap_mem_upperCap (by
      rw [toCircle_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by have := hr.1; positivity)
        (by nlinarith [hr.2, Real.pi_pos])) v
  obtain ⟨B, hB⟩ := push_cross₁_arc_mem (A := lowerCap) (x := 1 / 2) (y := 1) (by norm_num)
    fun r hr v => hopfGaussMap_mem_lowerCap (by
      rw [toCircle_im, ← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [hr.2, Real.pi_pos])
        (by nlinarith [hr.1, Real.pi_pos])) v
  obtain ⟨w, hw⟩ := exists_boundary_circle_sub_arcs
  refine ⟨A, B, ⟨push 3 hopfGaussMap (cross₂ _ w), ?_⟩, ?_⟩
  · rw [push_boundary, boundary_cross₂, hw, map_sub, map_add, map_sub, map_add, hA, hB,
      cross₁_circleCycle]
    rfl
  · rw [← push_boundary, hA, push_boundary, boundary_cross₁, arc, boundary_edge,
      ContinuousMap.comp_apply, ContinuousMap.comp_apply, segmentSimplex_zero,
      segmentSimplex_one, map_sub, map_sub, cross₀_point, cross₀_point, ← push_comp, ← push_comp]
    simp only [hopfBoundaryCycle, Submodule.coe_sub, pushCycle_val, map_sub, ← push_comp]
    rfl

/-- The loop over the crossing at the origin runs once around the axis. -/
theorem bandAngle_hopfBoundaryLoop_halfTurn :
    homologyMap 1 bandAngle
      (homologyMap 1 (hopfBoundaryLoop halfTurn toCircle_halfTurn_im) circleClass) =
        circleClass := by
  have e : bandAngle.comp equator = ContinuousMap.id _ := ContinuousMap.ext bandAngle_equator
  rw [hopfBoundaryLoop_halfTurn, ← homologyMap_comp, ← ContinuousMap.comp_assoc, e,
    ContinuousMap.id_comp, homologyMap_add_const]

/-- The Gauss map of the Hopf link sends the torus class to the generator of the second homology of
the sphere. -/
theorem sphereEquiv_hopfGaussMap : sphereEquiv (homologyMap 2 hopfGaussMap torusClass) = 1 := by
  have h : homologyMap 1 bandAngle (homologyClass 0 _ hopfBoundaryCycle) = circleClass := by
    rw [hopfBoundaryCycle, map_sub, map_sub, ← homologyMap_homologyClass,
      ← homologyMap_homologyClass]
    refine Eq.trans ?_ (sub_zero circleClass)
    exact congrArg₂ _ bandAngle_hopfBoundaryLoop_halfTurn
      ((congrArg _ (homologyMap_eq_zero 0 hopfBoundaryLoop_zero circleClass)).trans (map_zero _))
  rw [torusClass, homologyMap_homologyClass, sphereEquiv_apply,
    isConnectingPair_hopf.connecting_eq, h, circleEquiv_circleClass]

end GaussLinking
