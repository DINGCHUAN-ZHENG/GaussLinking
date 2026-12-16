/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GaussLinking.Chains
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology

/-!
# Barycentric subdivision of affine simplices

An affine simplex in a convex space is recorded by the tuple of its vertices. The file defines
barycentric subdivision of formal integer combinations of such tuples by recursion on the dimension:
the subdivided boundary is coned from the barycenter.

The main statements are `tupleBoundary_subdivide` (subdivision is a chain map),
`tupleBoundary_homotopy` (it is chain homotopic to the identity) and `tupleMap_subdivide` (it
commutes with affine maps). Singular chains and the theorem on small chains are treated in
`GaussLinking.SmallChains`.
-/

@[expose] public section
noncomputable section

open Convexity

namespace GaussLinking

/-! ### Affine simplices as tuples of vertices -/

/-- Formal integer combinations of ordered `(n + 1)`-tuples of points. -/
abbrev TupleChain (n : ℕ) (Y : Type) : Type := (Fin (n + 1) → Y) →₀ ℤ

variable {Y Z : Type}

/-- Two linear maps out of a group of tuple chains agree if they agree on all tuples. -/
theorem tuple_hom_ext {n : ℕ} {A : Type*} [AddCommGroup A] {f g : TupleChain n Y →ₗ[ℤ] A}
    (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) : f = g :=
  Finsupp.lhom_ext' fun v => LinearMap.ext_ring (h v)

/-- The alternating sum of the faces of a tuple. -/
def tupleBoundary (n : ℕ) (Y : Type) : TupleChain (n + 1) Y →ₗ[ℤ] TupleChain n Y :=
  Finsupp.linearCombination ℤ
    fun v => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) 1

/-- The map induced on tuple chains by a map of points. -/
def tupleMap (n : ℕ) (f : Y → Z) : TupleChain n Y →ₗ[ℤ] TupleChain n Z :=
  Finsupp.lmapDomain ℤ ℤ (f ∘ ·)

/-- The cone operator, which adds a new initial vertex. -/
def tupleCone (n : ℕ) (b : Y) : TupleChain n Y →ₗ[ℤ] TupleChain (n + 1) Y :=
  Finsupp.lmapDomain ℤ ℤ fun v => Fin.cons (α := fun _ => Y) b v

/-- The boundary of a single tuple. -/
theorem tupleBoundary_single (n : ℕ) (v : Fin (n + 2) → Y) :
    tupleBoundary n Y (Finsupp.single v 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (v ∘ i.succAbove) 1 := by
  simp [tupleBoundary]

/-- The image of a single tuple. -/
@[simp]
theorem tupleMap_single (n : ℕ) (f : Y → Z) (v : Fin (n + 1) → Y) (k : ℤ) :
    tupleMap n f (Finsupp.single v k) = Finsupp.single (f ∘ v) k := by
  simp [tupleMap]

/-- The cone over a single tuple. -/
@[simp]
theorem tupleCone_single (n : ℕ) (b : Y) (v : Fin (n + 1) → Y) (k : ℤ) :
    tupleCone n b (Finsupp.single v k) = Finsupp.single (Fin.cons b v) k := by
  simp [tupleCone]

/-- The faces of a cone not opposite to the new vertex are cones over faces. -/
theorem cons_comp_succAbove_succ {n : ℕ} (b : Y) (v : Fin (n + 2) → Y) (i : Fin (n + 2)) :
    (Fin.cons b v : Fin (n + 3) → Y) ∘ i.succ.succAbove = Fin.cons b (v ∘ i.succAbove) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

/-- The face of a cone opposite to the new vertex is the base. -/
theorem cons_comp_succAbove_zero {n : ℕ} (b : Y) (v : Fin (n + 1) → Y) :
    (Fin.cons b v : Fin (n + 2) → Y) ∘ (0 : Fin (n + 2)).succAbove = v := by
  funext j
  simp

/-- The boundary of a cone, in positive degrees. -/
theorem tupleBoundary_cone (n : ℕ) (b : Y) (c : TupleChain (n + 1) Y) :
    tupleBoundary (n + 1) Y (tupleCone (n + 1) b c) =
      c - tupleCone n b (tupleBoundary n Y c) := by
  have h : (tupleBoundary (n + 1) Y).comp (tupleCone (n + 1) b) =
      LinearMap.id - (tupleCone n b).comp (tupleBoundary n Y) :=
    tuple_hom_ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, tupleCone_single,
        tupleBoundary_single, map_sum, map_smul]
      rw [Fin.sum_univ_succ, cons_comp_succAbove_zero]
      simp only [cons_comp_succAbove_succ, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
        mul_neg_one, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  exact LinearMap.congr_fun h c

/-- The sum of the coefficients of a chain of points. -/
def augmentation (Y : Type) : TupleChain 0 Y →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

/-- The boundary of a cone over a chain of points. -/
theorem tupleBoundary_cone_zero (b : Y) (c : TupleChain 0 Y) :
    tupleBoundary 0 Y (tupleCone 0 b c) =
      c - augmentation Y c • Finsupp.single (fun _ => b) 1 := by
  have h : (tupleBoundary 0 Y).comp (tupleCone 0 b) =
      LinearMap.id - (augmentation Y).smulRight (Finsupp.single (fun _ => b) 1) :=
    tuple_hom_ext fun v => by
      have e : (Fin.cons b v : Fin 2 → Y) ∘ (1 : Fin 2).succAbove = fun _ => b := by
        funext j
        fin_cases j
        rfl
      simp [tupleBoundary_single, Fin.sum_univ_two, e, augmentation, sub_eq_add_neg]
  exact LinearMap.congr_fun h c

/-- The coefficients of a boundary add up to zero. -/
@[simp]
theorem augmentation_boundary (c : TupleChain 1 Y) :
    augmentation Y (tupleBoundary 0 Y c) = 0 := by
  have h : (augmentation Y).comp (tupleBoundary 0 Y) = 0 :=
    tuple_hom_ext fun v => by
      simp [tupleBoundary_single, Fin.sum_univ_two, augmentation]
  exact LinearMap.congr_fun h c

/-- The boundary of a boundary is zero. -/
@[simp]
theorem tupleBoundary_boundary (n : ℕ) (c : TupleChain (n + 2) Y) :
    tupleBoundary n Y (tupleBoundary (n + 1) Y c) = 0 := by
  induction n with
  | zero =>
    have h : (tupleBoundary 0 Y).comp (tupleBoundary 1 Y) = 0 :=
      tuple_hom_ext fun v => by
        rw [LinearMap.comp_apply, ← Fin.cons_self_tail v, ← tupleCone_single, tupleBoundary_cone,
          map_sub, tupleBoundary_cone_zero]
        simp
    exact LinearMap.congr_fun h c
  | succ n ih =>
    have h : (tupleBoundary (n + 1) Y).comp (tupleBoundary (n + 2) Y) = 0 :=
      tuple_hom_ext fun v => by
        rw [LinearMap.comp_apply, ← Fin.cons_self_tail v, ← tupleCone_single, tupleBoundary_cone,
          map_sub, tupleBoundary_cone, ih]
        simp
    exact LinearMap.congr_fun h c

/-- A map of points induces a chain map. -/
theorem tupleMap_boundary (n : ℕ) (f : Y → Z) (c : TupleChain (n + 1) Y) :
    tupleBoundary n Z (tupleMap (n + 1) f c) = tupleMap n f (tupleBoundary n Y c) := by
  have h : (tupleBoundary n Z).comp (tupleMap (n + 1) f) =
      (tupleMap n f).comp (tupleBoundary n Y) :=
    tuple_hom_ext fun v => by
      simp [tupleBoundary_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

/-- A map of points commutes with the cone operator. -/
theorem tupleMap_cone (n : ℕ) (f : Y → Z) (b : Y) (c : TupleChain n Y) :
    tupleMap (n + 1) f (tupleCone n b c) = tupleCone n (f b) (tupleMap n f c) := by
  have h : (tupleMap (n + 1) f).comp (tupleCone n b) = (tupleCone n (f b)).comp (tupleMap n f) :=
    tuple_hom_ext fun v => by
      have e : f ∘ (Fin.cons b v : Fin (n + 2) → Y) = Fin.cons (f b) (f ∘ v) := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j <;> simp
      simp [e]
  exact LinearMap.congr_fun h c

/-! ### Barycentric subdivision of tuples -/

variable [ConvexSpace ℝ Y] [ConvexSpace ℝ Z]

/-- The barycenter of the affine simplex with the given vertices. -/
def barycenterOf {n : ℕ} (v : Fin (n + 1) → Y) : Y :=
  iConvexComb (StdSimplex.barycenter (K := ℝ) (M := Fin (n + 1))) v

/-- Affine maps preserve barycenters. -/
theorem map_barycenterOf {n : ℕ} (f : ConvexSpace.AffineMap ℝ Y Z) (v : Fin (n + 1) → Y) :
    f (barycenterOf v) = barycenterOf (f ∘ v) :=
  f.isAffineMap.map_iConvexComb _ _

/-- Barycentric subdivision: cone the subdivided boundary from the barycenter. -/
noncomputable def tupleSubdivide (Y : Type) [ConvexSpace ℝ Y] :
    (n : ℕ) → TupleChain n Y →ₗ[ℤ] TupleChain n Y
  | 0 => LinearMap.id
  | n + 1 => Finsupp.linearCombination ℤ fun v =>
      tupleCone n (barycenterOf v) (tupleSubdivide Y n (tupleBoundary n Y (Finsupp.single v 1)))

/-- The chain homotopy between the identity and barycentric subdivision. -/
noncomputable def tupleHomotopy (Y : Type) [ConvexSpace ℝ Y] :
    (n : ℕ) → TupleChain n Y →ₗ[ℤ] TupleChain (n + 1) Y
  | 0 => 0
  | n + 1 => Finsupp.linearCombination ℤ fun v =>
      tupleCone (n + 1) (barycenterOf v)
        (Finsupp.single v 1 - tupleHomotopy Y n (tupleBoundary n Y (Finsupp.single v 1)))

/-- The recursive formula for the subdivision of a tuple. -/
theorem tupleSubdivide_single (n : ℕ) (v : Fin (n + 2) → Y) :
    tupleSubdivide Y (n + 1) (Finsupp.single v 1) =
      tupleCone n (barycenterOf v)
        (tupleSubdivide Y n (tupleBoundary n Y (Finsupp.single v 1))) := by
  simp [tupleSubdivide]

/-- The recursive formula for the subdivision homotopy of a tuple. -/
theorem tupleHomotopy_single (n : ℕ) (v : Fin (n + 2) → Y) :
    tupleHomotopy Y (n + 1) (Finsupp.single v 1) =
      tupleCone (n + 1) (barycenterOf v)
        (Finsupp.single v 1 - tupleHomotopy Y n (tupleBoundary n Y (Finsupp.single v 1))) := by
  rw [tupleHomotopy, Finsupp.linearCombination_single, one_smul]

/-- Subdivision of tuples is a chain map. -/
theorem tupleBoundary_subdivide (n : ℕ) (c : TupleChain (n + 1) Y) :
    tupleBoundary n Y (tupleSubdivide Y (n + 1) c) =
      tupleSubdivide Y n (tupleBoundary n Y c) := by
  have h : (tupleBoundary n Y).comp (tupleSubdivide Y (n + 1)) =
      (tupleSubdivide Y n).comp (tupleBoundary n Y) := by
    induction n with
    | zero =>
      refine tuple_hom_ext fun v => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tupleSubdivide_single,
        tupleBoundary_cone_zero]
      simp [tupleSubdivide]
    | succ n ih =>
      refine tuple_hom_ext fun v => ?_
      have e := LinearMap.congr_fun (ih 0) (tupleBoundary (n + 1) Y (Finsupp.single v 1))
      simp only [LinearMap.comp_apply, tupleBoundary_boundary, map_zero] at e
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tupleSubdivide_single, tupleBoundary_cone, e,
        map_zero, sub_zero]
  exact LinearMap.congr_fun h c

/-- The homotopy formula in degree zero. -/
theorem tupleBoundary_homotopy_zero (c : TupleChain 0 Y) :
    tupleBoundary 0 Y (tupleHomotopy Y 0 c) = c - tupleSubdivide Y 0 c := by
  simp [tupleHomotopy, tupleSubdivide]

/-- Subdivision of tuples is chain homotopic to the identity. -/
theorem tupleBoundary_homotopy (n : ℕ) (c : TupleChain (n + 1) Y) :
    tupleBoundary (n + 1) Y (tupleHomotopy Y (n + 1) c) +
      tupleHomotopy Y n (tupleBoundary n Y c) = c - tupleSubdivide Y (n + 1) c := by
  have key (m : ℕ)
      (hb : ∀ v, tupleBoundary m Y (tupleHomotopy Y m (tupleBoundary m Y (Finsupp.single v 1))) =
        tupleBoundary m Y (Finsupp.single v 1) -
          tupleSubdivide Y m (tupleBoundary m Y (Finsupp.single v 1))) (v : Fin (m + 2) → Y) :
      tupleBoundary (m + 1) Y (tupleHomotopy Y (m + 1) (Finsupp.single v 1)) +
        tupleHomotopy Y m (tupleBoundary m Y (Finsupp.single v 1)) =
          Finsupp.single v 1 - tupleSubdivide Y (m + 1) (Finsupp.single v 1) := by
    rw [tupleHomotopy_single, tupleSubdivide_single, tupleBoundary_cone, map_sub, hb,
      sub_sub_cancel]
    abel
  have h : (tupleBoundary (n + 1) Y).comp (tupleHomotopy Y (n + 1)) +
      (tupleHomotopy Y n).comp (tupleBoundary n Y) =
        LinearMap.id - tupleSubdivide Y (n + 1) := by
    induction n with
    | zero =>
      exact tuple_hom_ext (key 0 fun v => tupleBoundary_homotopy_zero _)
    | succ n ih =>
      refine tuple_hom_ext (key (n + 1) fun v => ?_)
      have e := LinearMap.congr_fun (ih 0) (tupleBoundary (n + 1) Y (Finsupp.single v 1))
      simpa using e
  exact LinearMap.congr_fun h c

/-- Subdivision commutes with affine maps. -/
theorem tupleMap_subdivide (n : ℕ) (f : ConvexSpace.AffineMap ℝ Y Z) (c : TupleChain n Y) :
    tupleMap n f (tupleSubdivide Y n c) = tupleSubdivide Z n (tupleMap n f c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (tupleMap (n + 1) f).comp (tupleSubdivide Y (n + 1)) =
        (tupleSubdivide Z (n + 1)).comp (tupleMap (n + 1) f) :=
      tuple_hom_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, tupleMap_single, tupleSubdivide_single,
          tupleSubdivide_single, tupleMap_cone, ih, map_barycenterOf, ← tupleMap_single,
          tupleMap_boundary]
    exact LinearMap.congr_fun h c

/-- The subdivision homotopy commutes with affine maps. -/
theorem tupleMap_homotopy (n : ℕ) (f : ConvexSpace.AffineMap ℝ Y Z) (c : TupleChain n Y) :
    tupleMap (n + 1) f (tupleHomotopy Y n c) = tupleHomotopy Z n (tupleMap n f c) := by
  induction n with
  | zero => simp [tupleHomotopy]
  | succ n ih =>
    have h : (tupleMap (n + 2) f).comp (tupleHomotopy Y (n + 1)) =
        (tupleHomotopy Z (n + 1)).comp (tupleMap (n + 1) f) :=
      tuple_hom_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, tupleMap_single, tupleHomotopy_single,
          tupleHomotopy_single, tupleMap_cone, map_sub, ih, map_barycenterOf, ← tupleMap_boundary,
          tupleMap_single]
    exact LinearMap.congr_fun h c

end GaussLinking
