/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GaussLinking.SmallChains
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The first homology of the circle

The circle is `UnitAddCircle = ℝ ⧸ ℤ`. Its fundamental cycle is the single singular simplex
`t ↦ t`. The file proves that its class `circleClass` freely generates the first integral singular
homology, which gives the isomorphism `circleEquiv : H 1 UnitAddCircle ≃+ ℤ`.

The proof uses the covering `ℝ → UnitAddCircle`. The total change of the lifts of the edges of a
cycle (`angleChange`) detects the class, and every cycle is homologous to a multiple of the
fundamental cycle because cycles in `ℝ` are boundaries. The last section shows that the class of a
loop made up of two loops is the sum of their classes (`homologyMap_circleClass_of_halves`).
-/

@[expose] public section
noncomputable section

open Convexity Set
open scoped unitInterval

namespace GaussLinking

/-! ### Lifting simplices through the covering of the circle -/

/-- The standard simplex is contractible. -/
instance contractibleSpace_simplex (n : ℕ) : ContractibleSpace (Simplex n) := by
  rw [contractible_iff_id_nullhomotopic]
  let a : Simplex n := StdSimplex.single 0
  refine ⟨a, ⟨{
    toFun := fun p => convexCombPair (R := ℝ) (σ p.1) p.1 (unitInterval.nonneg _)
      (unitInterval.nonneg _) (by simp) p.2 a
    continuous_toFun := ?_
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp }⟩⟩
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
  refine continuous_pi fun k => ?_
  simp only [Function.comp_apply, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unitInterval.coe_symm_eq]
  fun_prop

/-- The covering projection from the line to the circle. -/
def circleProj : C(ℝ, UnitAddCircle) := ⟨fun t => (t : UnitAddCircle), AddCircle.continuous_mk' 1⟩

/-- The covering projection is the quotient map. -/
@[simp]
theorem circleProj_apply (t : ℝ) : circleProj t = (t : UnitAddCircle) := rfl

/-- Every singular simplex of the circle lifts to the line. -/
theorem exists_lift_simplex {n : ℕ} (τ : C(Simplex n, UnitAddCircle)) :
    ∃ F : C(Simplex n, ℝ), circleProj.comp F = τ := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨a, ⟨K⟩⟩ := id_nullhomotopic (Simplex n)
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (τ a)
  let G : C(I × Simplex n, UnitAddCircle) := τ.comp K.symm.toContinuousMap
  have hG (x : Simplex n) :
      G (0, x) = ((ContinuousMap.const (Simplex n) r x : ℝ) : UnitAddCircle) := by
    change τ (K.symm (0, x)) = (r : UnitAddCircle)
    rw [ContinuousMap.Homotopy.apply_zero]
    exact hr.symm
  let L := cov.liftHomotopy G (ContinuousMap.const _ r) hG
  refine ⟨L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), ?_⟩
  ext x
  have h := congrFun (cov.liftHomotopy_lifts G (ContinuousMap.const _ r) hG) (1, x)
  refine Eq.trans h ?_
  change τ (K.symm (1, x)) = τ x
  rw [ContinuousMap.Homotopy.apply_one]
  rfl

/-- Two lifts of the same simplex change by the same amount. -/
theorem lift_sub_eq {n : ℕ} {F G : C(Simplex n, ℝ)} (h : circleProj.comp F = circleProj.comp G)
    (x y : Simplex n) : F y - F x = G y - G x := by
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hx (z : Simplex n) : ((F z : ℝ) : UnitAddCircle) = (G z : UnitAddCircle) :=
    congrArg (fun f : C(Simplex n, UnitAddCircle) => f z) h
  have h0 : ((F x - G x : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hx, sub_self]
  have e : (F : Simplex n → ℝ) = fun z => G z + (F x - G x) := by
    refine cov.eq_of_comp_eq F.continuous (by fun_prop) ?_ x (by ring)
    funext z
    change ((F z : ℝ) : UnitAddCircle) = ((G z + (F x - G x) : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add, h0, add_zero, hx]
  rw [congrFun e y, congrFun e x]
  ring

/-! ### Edges and their endpoints -/

section Edges

variable {X : Type} [TopologicalSpace X]

/-- A point, as a singular `0`-simplex. -/
def pointSimplex (x : X) : C(Simplex 0, X) := ContinuousMap.const _ x

/-- The vertices of a face of the standard simplex. -/
theorem face_vertices {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    face i (vertices n j) = vertices (n + 1) (i.succAbove j) :=
  StdSimplex.map_single _ _

/-- The boundary of a singular `1`-simplex is its final point minus its initial point. -/
theorem boundary_edge (τ : C(Simplex 1, X)) :
    boundary 0 X (Finsupp.single τ 1) = Finsupp.single (pointSimplex (τ (vertices 1 1))) 1 -
      Finsupp.single (pointSimplex (τ (vertices 1 0))) 1 := by
  have h (i : Fin 2) : τ.comp (face i) = pointSimplex (τ (vertices 1 (i.succAbove 0))) := by
    ext t
    rw [Subsingleton.elim t (vertices 0 0)]
    exact congrArg τ (face_vertices i 0)
  simp [boundary_single, Fin.sum_univ_two, h, sub_eq_add_neg]

end Edges

/-- The straight segment from `x` to `y` in the line. -/
def segmentSimplex (x y : ℝ) : C(Simplex 1, ℝ) :=
  ⟨fun t => t.weights 0 * x + t.weights 1 * y, by fun_prop⟩

/-- The initial point of a segment. -/
@[simp]
theorem segmentSimplex_zero (x y : ℝ) : segmentSimplex x y (vertices 1 0) = x := by
  simp [segmentSimplex, vertices]

/-- The final point of a segment. -/
@[simp]
theorem segmentSimplex_one (x y : ℝ) : segmentSimplex x y (vertices 1 1) = y := by
  simp [segmentSimplex, vertices]

/-! ### The angle change of a chain on the circle -/

/-- The total change of lifts of the edges of a chain on the circle. -/
def angleChange : Chain 1 UnitAddCircle →ₗ[ℤ] ℝ :=
  Finsupp.linearCombination ℤ fun τ =>
    (exists_lift_simplex τ).choose (vertices 1 1) - (exists_lift_simplex τ).choose (vertices 1 0)

/-- The angle change of an edge can be computed from any lift. -/
theorem angleChange_single (F : C(Simplex 1, ℝ)) :
    angleChange (Finsupp.single (circleProj.comp F) 1) = F (vertices 1 1) - F (vertices 1 0) := by
  rw [angleChange, Finsupp.linearCombination_single, one_smul]
  exact lift_sub_eq (exists_lift_simplex (circleProj.comp F)).choose_spec _ _

/-- The angle change of a boundary is zero. -/
@[simp]
theorem angleChange_boundary (w : Chain 2 UnitAddCircle) :
    angleChange (boundary 1 UnitAddCircle w) = 0 := by
  have h : angleChange.comp (boundary 1 UnitAddCircle) = 0 := chain_hom_ext fun τ => by
    obtain ⟨F, rfl⟩ := exists_lift_simplex τ
    have e (i : Fin 3) : angleChange (Finsupp.single ((circleProj.comp F).comp (face i)) 1) =
        F (vertices 2 (i.succAbove 1)) - F (vertices 2 (i.succAbove 0)) := by
      rw [ContinuousMap.comp_assoc, angleChange_single, ContinuousMap.comp_apply,
        ContinuousMap.comp_apply, face_vertices, face_vertices]
    rw [LinearMap.comp_apply, boundary_single, Fin.sum_univ_three, map_add, map_add, map_smul,
      map_smul, map_smul, e, e, e]
    have h0 : (0 : Fin 3).succAbove 0 = 1 ∧ (0 : Fin 3).succAbove 1 = 2 := by decide
    have h1 : (1 : Fin 3).succAbove 0 = 0 ∧ (1 : Fin 3).succAbove 1 = 2 := by decide
    have h2 : (2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1 := by decide
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    simp
  exact LinearMap.congr_fun h w

/-! ### The fundamental class -/

/-- The fundamental edge `t ↦ t` of the circle. -/
def circleEdge : C(Simplex 1, UnitAddCircle) :=
  ⟨fun t => ((t.weights 1 : ℝ) : UnitAddCircle),
    (AddCircle.continuous_mk' 1).comp (StdSimplex.continuous_weights_apply ℝ 1)⟩

/-- The fundamental edge in coordinates. -/
theorem circleEdge_apply (t : Simplex 1) : circleEdge t = ((t.weights 1 : ℝ) : UnitAddCircle) := rfl

/-- The fundamental edge is the image of the unit segment. -/
theorem circleEdge_eq : circleEdge = circleProj.comp (segmentSimplex 0 1) := by
  ext t
  simp [circleEdge_apply, segmentSimplex]

/-- The fundamental edge starts at the base point. -/
theorem circleEdge_zero : circleEdge (vertices 1 0) = 0 := by
  simp [circleEdge_apply, vertices]

/-- The fundamental edge ends at the base point. -/
theorem circleEdge_one : circleEdge (vertices 1 1) = 0 := by
  simp [circleEdge_apply, vertices]

/-- The fundamental cycle of the circle, a single edge. -/
def circleCycle : SingularCycle 0 UnitAddCircle :=
  ⟨Finsupp.single circleEdge 1, by
    rw [LinearMap.mem_ker, boundary_edge, circleEdge_zero, circleEdge_one, sub_self]⟩

/-- The fundamental class of the circle in Mathlib's integral singular homology. -/
def circleClass : H 1 UnitAddCircle := homologyClass 0 _ circleCycle

/-- The angle change, as a homomorphism on homology. -/
def angleChangeHom : H 1 UnitAddCircle →+ ℝ :=
  homologyLift 0 (angleChange.toAddMonoidHom.comp
    (LinearMap.ker (boundary 0 UnitAddCircle)).subtype.toAddMonoidHom) fun z ⟨w, hw⟩ => by
      change angleChange z.1 = 0
      rw [← hw, angleChange_boundary]

/-- The angle change of the class of a cycle. -/
theorem angleChangeHom_class (z : SingularCycle 0 UnitAddCircle) :
    angleChangeHom (homologyClass 0 _ z) = angleChange z.1 :=
  homologyLift_homologyClass _ _ _ _

/-- The angle change of the image of the fundamental class under a map of the circle that lifts to a
map of the line. -/
theorem angleChangeHom_map (f : C(UnitAddCircle, UnitAddCircle)) (F : C(ℝ, ℝ))
    (h : ∀ t : ℝ, ((F t : ℝ) : UnitAddCircle) = f (t : UnitAddCircle)) :
    angleChangeHom (homologyMap 1 f circleClass) = F 1 - F 0 := by
  have e : f.comp circleEdge = circleProj.comp (F.comp (segmentSimplex 0 1)) := by
    rw [circleEdge_eq]
    ext t
    exact (h _).symm
  rw [circleClass, homologyMap_homologyClass, angleChangeHom_class, pushCycle_val, circleCycle,
    push_single, e, angleChange_single]
  simp

/-- The angle change of the fundamental class is one full turn. -/
theorem angleChangeHom_circleClass : angleChangeHom circleClass = 1 := by
  have h := angleChangeHom_map (ContinuousMap.id _) (ContinuousMap.id _) fun _ => rfl
  simpa using h

/-- Rotations of the circle act trivially on homology. -/
theorem homologyMap_add_const (n : ℕ) (c : UnitAddCircle) (x : H n UnitAddCircle) :
    homologyMap n (⟨fun u => u + c, by fun_prop⟩ : C(UnitAddCircle, UnitAddCircle)) x = x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective c
  let T : C(UnitAddCircle, UnitAddCircle) := ⟨fun u => u + (r : UnitAddCircle), by fun_prop⟩
  have h : T.Homotopic (ContinuousMap.id _) := by
    refine ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p => p.2 + (((p.1 : ℝ) * r : ℝ) : UnitAddCircle)
      continuous_toFun := continuous_snd.add ((AddCircle.continuous_mk' 1).comp (by fun_prop))
      map_zero_left := fun u => by simp
      map_one_left := fun u => by simp [T] }⟩
  exact (congrArg (fun φ => φ x) (homologyMap_congr n h)).trans (homologyMap_id n x)

/-! ### Every cycle is a multiple of the fundamental cycle -/

/-- The boundaries in the group of `1`-chains of the circle. -/
def circleBoundaries : Submodule ℤ (Chain 1 UnitAddCircle) :=
  LinearMap.range (boundary 1 UnitAddCircle)

/-- The image in the circle of the segment from `0` to `y`. -/
def ray (y : ℝ) : Chain 1 UnitAddCircle :=
  Finsupp.single (circleProj.comp (segmentSimplex 0 y)) 1

/-- A chain on the line without boundary projects to a boundary on the circle. -/
theorem push_circleProj_mem {c : Chain 1 ℝ} (hc : boundary 0 ℝ c = 0) :
    push 1 circleProj c ∈ circleBoundaries := by
  obtain ⟨w, hw⟩ := exists_boundary_eq 0 c hc
  exact ⟨push 2 circleProj w, by rw [push_boundary, hw]⟩

/-- An edge with lift `F` is homologous to the difference of the rays to its endpoints. -/
theorem single_sub_ray_mem (F : C(Simplex 1, ℝ)) :
    Finsupp.single (circleProj.comp F) 1 - ray (F (vertices 1 1)) + ray (F (vertices 1 0)) ∈
      circleBoundaries := by
  have h := push_circleProj_mem (c := Finsupp.single F 1 -
    Finsupp.single (segmentSimplex 0 (F (vertices 1 1))) 1 +
      Finsupp.single (segmentSimplex 0 (F (vertices 1 0))) 1) (by
    simp only [map_add, map_sub, boundary_edge, segmentSimplex_zero, segmentSimplex_one]
    abel)
  simpa [ray] using h

/-- Going once more around the circle adds the fundamental cycle. -/
theorem ray_add_one_mem (y : ℝ) :
    ray (y + 1) - ray y - Finsupp.single circleEdge 1 ∈ circleBoundaries := by
  let T : C(UnitAddCircle, UnitAddCircle) := ⟨fun u => u + (y : UnitAddCircle), by fun_prop⟩
  have h1 : Finsupp.single (circleProj.comp (segmentSimplex y (y + 1))) 1 - ray (y + 1) + ray y ∈
      circleBoundaries := by
    simpa using single_sub_ray_mem (segmentSimplex y (y + 1))
  have h2 : Finsupp.single (T.comp circleEdge) 1 - Finsupp.single circleEdge 1 ∈
      circleBoundaries := by
    have h := homologyMap_add_const 1 (y : UnitAddCircle) circleClass
    rw [circleClass, homologyMap_homologyClass, homologyClass_eq_iff] at h
    obtain ⟨w, hw⟩ := h
    refine ⟨w, hw.trans ?_⟩
    simp [circleCycle, T]
  have e : circleProj.comp (segmentSimplex y (y + 1)) = T.comp circleEdge := by
    ext t
    change ((t.weights 0 * y + t.weights 1 * (y + 1) : ℝ) : UnitAddCircle) =
      ((t.weights 1 : ℝ) : UnitAddCircle) + (y : UnitAddCircle)
    rw [← AddCircle.coe_add]
    congr 1
    linear_combination y * t.total_fin_two
  rw [e] at h1
  convert! circleBoundaries.sub_mem h2 h1 using 1
  abel

/-- Going `k` more times around the circle adds `k` times the fundamental cycle. -/
theorem ray_add_int_mem (y : ℝ) (k : ℤ) :
    ray (y + k) - ray y - k • Finsupp.single circleEdge 1 ∈ circleBoundaries := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    convert! circleBoundaries.add_mem ih (ray_add_one_mem (y + k)) using 1
    push_cast
    rw [add_smul, one_smul, add_assoc]
    abel
  | pred k ih =>
    convert! circleBoundaries.sub_mem ih (ray_add_one_mem (y + (-(k : ℤ) - 1 : ℤ))) using 1
    have e : y + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = y + ((-(k : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [e, sub_smul, one_smul]
    abel

/-- A lift of a point of the circle to the line. -/
def pointLift (u : UnitAddCircle) : ℝ := (QuotientAddGroup.mk_surjective u).choose

/-- `pointLift u` is a lift of `u`. -/
theorem coe_pointLift (u : UnitAddCircle) : ((pointLift u : ℝ) : UnitAddCircle) = u :=
  (QuotientAddGroup.mk_surjective u).choose_spec

/-- The chain of rays to the points of a `0`-chain. -/
def rays : Chain 0 UnitAddCircle →ₗ[ℤ] Chain 1 UnitAddCircle :=
  Finsupp.linearCombination ℤ fun s => ray (pointLift (s (vertices 0 0)))

/-- The ray to a single point. -/
theorem rays_point (u : UnitAddCircle) :
    rays (Finsupp.single (pointSimplex u) 1) = ray (pointLift u) := by
  rw [rays, Finsupp.linearCombination_single, one_smul]
  rfl

/-- Every real number differs by an integer from the chosen lift of its class. -/
theorem exists_int_eq_pointLift_add (r : ℝ) : ∃ k : ℤ, r = pointLift (r : UnitAddCircle) + k := by
  have h : ((r - pointLift (r : UnitAddCircle) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, coe_pointLift, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
  refine ⟨k, ?_⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  linarith

/-- Modulo boundaries, a chain is determined by its boundary and a multiple of the fundamental
cycle. -/
theorem sub_rays_mem (c : Chain 1 UnitAddCircle) :
    c - rays (boundary 0 _ c) ∈
      circleBoundaries ⊔ Submodule.span ℤ {Finsupp.single circleEdge 1} := by
  refine map_mem_of_mem_supported (S := univ) (LinearMap.id - rays.comp (boundary 0 _))
    (fun τ _ => ?_) (by simp)
  obtain ⟨F, rfl⟩ := exists_lift_simplex τ
  have hray (r : ℝ) : ray r - ray (pointLift (r : UnitAddCircle)) ∈
      circleBoundaries ⊔ Submodule.span ℤ {Finsupp.single circleEdge 1} := by
    obtain ⟨k, hk⟩ := exists_int_eq_pointLift_add r
    have h := ray_add_int_mem (pointLift (r : UnitAddCircle)) k
    rw [← hk] at h
    convert! Submodule.add_mem_sup h (Submodule.smul_mem _ k (Submodule.mem_span_singleton_self _))
      using 1
    abel
  have h := Submodule.add_mem _ (Submodule.mem_sup_left (single_sub_ray_mem F))
    (Submodule.sub_mem _ (hray (F (vertices 1 1))) (hray (F (vertices 1 0))))
  rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, boundary_edge, map_sub,
    rays_point, rays_point]
  convert! h using 1
  simp only [ContinuousMap.comp_apply, circleProj_apply]
  abel

/-- Every class in the first homology of the circle is a multiple of the fundamental class. -/
theorem exists_zsmul_circleClass (x : H 1 UnitAddCircle) : ∃ k : ℤ, k • circleClass = x := by
  obtain ⟨z, rfl⟩ := exists_homologyClass 0 x
  have h := sub_rays_mem z.1
  rw [z.2, map_zero, sub_zero] at h
  obtain ⟨_, ⟨w, rfl⟩, e, he, hwe⟩ := Submodule.mem_sup.mp h
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp he
  refine ⟨k, Eq.symm ?_⟩
  rw [circleClass, ← map_zsmul, homologyClass_eq_iff]
  exact ⟨w, by rw [← hwe]; simp [circleCycle]⟩

/-- **The first homology of the circle.** The isomorphism with `ℤ` that sends the fundamental class
to `1`. -/
def circleEquiv : H 1 UnitAddCircle ≃+ ℤ :=
  (AddEquiv.ofBijective (zmultiplesHom (H 1 UnitAddCircle) circleClass) ⟨by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have h := congrArg angleChangeHom hk
    rw [zmultiplesHom_apply, map_zsmul, angleChangeHom_circleClass, map_zero] at h
    simpa using h,
    exists_zsmul_circleClass⟩).symm

/-- The inverse of `circleEquiv` sends `k` to `k` times the fundamental class. -/
@[simp]
theorem circleEquiv_symm_apply (k : ℤ) : circleEquiv.symm k = k • circleClass := rfl

/-- `circleEquiv` is normalized by the fundamental class. -/
@[simp]
theorem circleEquiv_circleClass : circleEquiv circleClass = 1 := by
  rw [← circleEquiv.symm_apply_eq.mp ((circleEquiv_symm_apply 1).trans (one_zsmul _))]

/-- The integer attached to a class of the circle is its angle change. -/
theorem circleEquiv_cast (x : H 1 UnitAddCircle) : (circleEquiv x : ℝ) = angleChangeHom x := by
  obtain ⟨k, rfl⟩ := exists_zsmul_circleClass x
  rw [map_zsmul, map_zsmul, circleEquiv_circleClass, angleChangeHom_circleClass]
  simp

/-- The map `u ↦ k • u` multiplies the fundamental class by `k`. -/
theorem homologyMap_zsmul_circleClass (k : ℤ) :
    homologyMap 1 (⟨fun u => k • u, by fun_prop⟩ : C(UnitAddCircle, UnitAddCircle)) circleClass =
      k • circleClass := by
  apply circleEquiv.injective
  have h := angleChangeHom_map (⟨fun u => k • u, by fun_prop⟩) (⟨fun t => k * t, by fun_prop⟩)
    fun t => by
      change (((k : ℝ) * t : ℝ) : UnitAddCircle) = k • (t : UnitAddCircle)
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  rw [← circleEquiv_cast] at h
  rw [map_zsmul, circleEquiv_circleClass]
  have h' : ((k : ℝ) * 1 - k * 0) = ((k • (1 : ℤ) : ℤ) : ℝ) := by simp
  exact_mod_cast h.trans h'

/-! ### Concatenation of loops -/

/-- The arc of the circle from the angle `x` to the angle `y`, measured in turns. -/
def arc (x y : ℝ) : Chain 1 UnitAddCircle :=
  Finsupp.single (circleProj.comp (segmentSimplex x y)) 1

/-- The circle is the union of its two halves, up to a boundary. -/
theorem exists_boundary_circle_sub_arcs :
    ∃ w, boundary 1 UnitAddCircle w = circleCycle.1 - (arc 0 (1 / 2) + arc (1 / 2) 1) := by
  obtain ⟨w, hw⟩ := exists_boundary_eq 0 (X := ℝ)
    (Finsupp.single (segmentSimplex 0 1) 1 - (Finsupp.single (segmentSimplex 0 (1 / 2)) 1 +
      Finsupp.single (segmentSimplex (1 / 2) 1) 1)) (by
    simp only [map_add, map_sub, boundary_edge, segmentSimplex_zero, segmentSimplex_one]
    abel)
  refine ⟨push 2 circleProj w, ?_⟩
  rw [push_boundary, hw, map_sub, map_add, push_single, push_single, push_single, ← circleEdge_eq]
  rfl

/-- **Concatenation.** If the loop `c` runs through the loop `a` during its first half and through
the loop `a'` during its second half, then the class of `c` in the first homology is the sum of the
classes of `a` and `a'`. -/
theorem homologyMap_circleClass_of_halves {X : Type} [TopologicalSpace X]
    {c a a' : C(UnitAddCircle, X)}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c ((t / 2 : ℝ) : UnitAddCircle) = a (t : UnitAddCircle))
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, c (((1 + t) / 2 : ℝ) : UnitAddCircle) = a' (t : UnitAddCircle)) :
    homologyMap 1 c circleClass = homologyMap 1 a circleClass + homologyMap 1 a' circleClass := by
  have e : push 1 c (arc 0 (1 / 2)) = push 1 a circleCycle.1 := by
    rw [arc, circleCycle, push_single, push_single]
    congr 1
    ext t
    refine Eq.trans ?_ (h _ ⟨t.weights_nonneg 1, t.weights_apply_le_one 1⟩)
    change c ((t.weights 0 * 0 + t.weights 1 * (1 / 2) : ℝ) : UnitAddCircle) = _
    congr 2
    ring
  have e' : push 1 c (arc (1 / 2) 1) = push 1 a' circleCycle.1 := by
    rw [arc, circleCycle, push_single, push_single]
    congr 1
    ext t
    refine Eq.trans ?_ (h' _ ⟨t.weights_nonneg 1, t.weights_apply_le_one 1⟩)
    change c ((t.weights 0 * (1 / 2) + t.weights 1 * 1 : ℝ) : UnitAddCircle) = _
    congr 2
    linear_combination (1 / 2) * t.total_fin_two
  obtain ⟨w, hw⟩ := exists_boundary_circle_sub_arcs
  rw [circleClass, homologyMap_homologyClass, homologyMap_homologyClass, homologyMap_homologyClass,
    ← map_add, homologyClass_eq_iff]
  refine ⟨push 2 c w, ?_⟩
  rw [push_boundary, hw, map_sub, map_add, e, e']
  rfl

end GaussLinking
