/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Integral singular chains as finitely supported functions

Mathlib defines singular homology through coproducts in a preadditive category. For explicit
geometry it is convenient to work with honest finite sums of simplices. Here `Chain n X` is the
group of finitely supported integer valued functions on the singular `n`-simplices of `X`, with its
usual boundary. The file compares it with Mathlib's singular chain complex.

The comparison is only used through the following interface for `H (n + 1) X`, the integral singular
homology of Mathlib in positive degrees:

* `homologyClass` sends a cycle to its class, and every class arises this way
  (`exists_homologyClass`);
* a class vanishes exactly when the cycle is a boundary (`homologyClass_eq_zero_iff`);
* classes are compatible with continuous maps (`homologyMap_homologyClass`);
* homotopic maps induce the same map (`homologyMap_congr`), a fact taken from Mathlib.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicTopology Convexity Opposite
open scoped Simplicial

namespace GaussLinking

/-- The standard topological `n`-simplex used by Mathlib in the definition of singular homology. -/
abbrev Simplex (n : ℕ) : Type := StdSimplex ℝ (Fin (n + 1))

/-- The group of integral singular `n`-chains of `X`. -/
abbrev Chain (n : ℕ) (X : Type) [TopologicalSpace X] : Type := C(Simplex n, X) →₀ ℤ

/-- The inclusion of the `i`-th face of the standard `(n + 1)`-simplex. -/
def face {n : ℕ} (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map ℝ _⟩

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The boundary of a singular chain, the alternating sum of the faces. -/
def boundary (n : ℕ) (X : Type) [TopologicalSpace X] : Chain (n + 1) X →ₗ[ℤ] Chain n X :=
  Finsupp.linearCombination ℤ
    fun σ => ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comp (face i)) 1

/-- The chain map induced by a continuous map. -/
def push (n : ℕ) (f : C(X, Y)) : Chain n X →ₗ[ℤ] Chain n Y :=
  Finsupp.lmapDomain ℤ ℤ f.comp

/-- The boundary of a single simplex. -/
theorem boundary_single (n : ℕ) (σ : C(Simplex (n + 1), X)) :
    boundary n X (Finsupp.single σ 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (σ.comp (face i)) 1 := by
  simp [boundary]

/-- The image of a single simplex is the composite simplex. -/
@[simp]
theorem push_single (n : ℕ) (f : C(X, Y)) (σ : C(Simplex n, X)) (k : ℤ) :
    push n f (Finsupp.single σ k) = Finsupp.single (f.comp σ) k := by
  simp [push]

/-- Two linear maps out of a chain group agree if they agree on all simplices. -/
theorem chain_hom_ext {n : ℕ} {A : Type*} [AddCommGroup A] {f g : Chain n X →ₗ[ℤ] A}
    (h : ∀ σ, f (Finsupp.single σ 1) = g (Finsupp.single σ 1)) : f = g :=
  Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (h σ)

/-- Pushforward is a chain map. -/
theorem push_boundary (n : ℕ) (f : C(X, Y)) (c : Chain (n + 1) X) :
    boundary n Y (push (n + 1) f c) = push n f (boundary n X c) := by
  have h : (boundary n Y).comp (push (n + 1) f) = (push n f).comp (boundary n X) :=
    chain_hom_ext fun σ => by
      simp only [LinearMap.comp_apply, push_single, boundary_single, map_sum, map_smul]
      rfl
  exact LinearMap.congr_fun h c

/-- Pushforward is functorial. -/
theorem push_comp (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) (c : Chain n X) :
    push n (g.comp f) c = push n g (push n f c) := by
  have h : push n (g.comp f) = (push n g).comp (push n f) :=
    chain_hom_ext fun σ => by simp [ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun h c

/-- Pushforward along the identity is the identity. -/
@[simp]
theorem push_id (n : ℕ) (c : Chain n X) : push n (ContinuousMap.id X) c = c := by
  have h : push n (ContinuousMap.id X) = LinearMap.id :=
    chain_hom_ext fun σ => by simp
  exact LinearMap.congr_fun h c

/-! ### Comparison with Mathlib's singular chain complex -/

/-- Mathlib's integral singular chain complex of `X`. -/
abbrev mathlibComplex (X : Type) [TopologicalSpace X] : ChainComplex AddCommGrpCat.{0} ℕ :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (AddCommGrpCat.of ℤ)

/-- The singular simplex of Mathlib's singular simplicial set attached to a continuous map. -/
def toSSetSimplex (n : ℕ) (σ : C(Simplex n, X)) : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ :=
  ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm σ

/-- The map from finitely supported functions to Mathlib's singular chains. -/
def toMathlib (n : ℕ) (X : Type) [TopologicalSpace X] : Chain n X →ₗ[ℤ] (mathlibComplex X).X n :=
  Finsupp.linearCombination ℤ fun σ =>
    (SSet.ιChainComplex _ (R := AddCommGrpCat.of ℤ) (toSSetSimplex n σ)).hom (1 : ℤ)

/-- The image of a single simplex in Mathlib's singular chain complex. -/
theorem toMathlib_single (n : ℕ) (σ : C(Simplex n, X)) :
    toMathlib n X (Finsupp.single σ 1) =
      (SSet.ιChainComplex _ (R := AddCommGrpCat.of ℤ) (toSSetSimplex n σ)).hom (1 : ℤ) := by
  rw [toMathlib, Finsupp.linearCombination_single, one_smul]

/-- The inverse of `toMathlib`, defined by the universal property of the coproduct. -/
def ofMathlib (n : ℕ) (X : Type) [TopologicalSpace X] :
    (mathlibComplex X).X n ⟶ AddCommGrpCat.of (Chain n X) :=
  Limits.Cofan.IsColimit.desc
    (SSet.isColimitChainComplexXCofan (TopCat.toSSet.obj (TopCat.of X)) (AddCommGrpCat.of ℤ) n)
    fun s => AddCommGrpCat.ofHom
      (zmultiplesHom (Chain n X) (Finsupp.single ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) 1))

/-- `ofMathlib` sends the generator of the summand of a simplex to that simplex. -/
theorem ofMathlib_ι (n : ℕ) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (ofMathlib n X).hom ((SSet.ιChainComplex _ (R := AddCommGrpCat.of ℤ) s).hom (1 : ℤ)) =
      Finsupp.single ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) 1 := by
  have h := Limits.Cofan.IsColimit.fac
    (SSet.isColimitChainComplexXCofan (TopCat.toSSet.obj (TopCat.of X)) (AddCommGrpCat.of ℤ) n)
    (fun s => AddCommGrpCat.ofHom
      (zmultiplesHom (Chain n X) (Finsupp.single ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) s) 1))) s
  have h' := ConcreteCategory.congr_hom h (1 : ℤ)
  refine Eq.trans h' ?_
  simp

/-- The faces of Mathlib's singular simplicial set are composites with `face`. -/
theorem toSSetSimplex_face (n : ℕ) (σ : C(Simplex (n + 1), X)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (toSSetSimplex (n + 1) σ) =
      toSSetSimplex n (σ.comp (face i)) := by
  rfl

/-- `ofMathlib` is a left inverse of `toMathlib`. -/
theorem ofMathlib_toMathlib (n : ℕ) (c : Chain n X) :
    (ofMathlib n X).hom (toMathlib n X c) = c := by
  have h : (ofMathlib n X).hom.toIntLinearMap.comp (toMathlib n X) = LinearMap.id :=
    chain_hom_ext fun σ => by
      change (ofMathlib n X).hom (toMathlib n X (Finsupp.single σ 1)) = _
      rw [toMathlib_single, ofMathlib_ι]
      simp [toSSetSimplex]
  exact LinearMap.congr_fun h c

/-- `ofMathlib` is a right inverse of `toMathlib`. -/
theorem toMathlib_ofMathlib (n : ℕ) (c : (mathlibComplex X).X n) :
    toMathlib n X ((ofMathlib n X).hom c) = c := by
  have h : ofMathlib n X ≫ AddCommGrpCat.ofHom (toMathlib n X).toAddMonoidHom = 𝟙 _ := by
    apply SSet.chainComplex_hom_ext
    intro s
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext_int ?_)
    change toMathlib n X ((ofMathlib n X).hom
      ((SSet.ιChainComplex _ (R := AddCommGrpCat.of ℤ) s).hom (1 : ℤ))) =
        (SSet.ιChainComplex _ (R := AddCommGrpCat.of ℤ) s).hom (1 : ℤ)
    rw [ofMathlib_ι, toMathlib_single]
    simp [toSSetSimplex]
  exact ConcreteCategory.congr_hom h c

/-- Evaluation at `1` of homomorphisms out of the integers. -/
def evalOne (A : AddCommGrpCat.{0}) : (AddCommGrpCat.of ℤ ⟶ A) →+ A where
  toFun f := f.hom (1 : ℤ)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `toMathlib` commutes with the boundary maps. -/
theorem toMathlib_boundary (n : ℕ) (c : Chain (n + 1) X) :
    toMathlib n X (boundary n X c) =
      ((mathlibComplex X).d (n + 1) n).hom (toMathlib (n + 1) X c) := by
  have h : (toMathlib n X).comp (boundary n X) =
      ((mathlibComplex X).d (n + 1) n).hom.toIntLinearMap.comp (toMathlib (n + 1) X) :=
    chain_hom_ext fun σ => by
      change _ = ((mathlibComplex X).d (n + 1) n).hom (toMathlib (n + 1) X (Finsupp.single σ 1))
      rw [LinearMap.comp_apply, boundary_single, toMathlib_single]
      simp only [map_sum, map_smul, toMathlib_single]
      have h := ConcreteCategory.congr_hom (SSet.ιChainComplex_d (TopCat.toSSet.obj (TopCat.of X))
        (AddCommGrpCat.of ℤ) (toSSetSimplex (n + 1) σ)) (1 : ℤ)
      refine Eq.trans ?_ h.symm
      simp only [toSSetSimplex_face]
      change _ = evalOne _ _
      rw [map_sum]
      simp only [map_zsmul]
      rfl
  exact LinearMap.congr_fun h c

/-- `toMathlib` commutes with the maps induced by continuous maps. -/
theorem toMathlib_push (n : ℕ) (f : C(X, Y)) (c : Chain n X) :
    toMathlib n Y (push n f c) =
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (AddCommGrpCat.of ℤ)).f n).hom
        (toMathlib n X c) := by
  have h : (toMathlib n Y).comp (push n f) =
      ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
        (AddCommGrpCat.of ℤ)).f n).hom.toIntLinearMap.comp (toMathlib n X) :=
    chain_hom_ext fun σ => by
      change toMathlib n Y (push n f (Finsupp.single σ 1)) =
        ((SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f))
          (AddCommGrpCat.of ℤ)).f n).hom (toMathlib n X (Finsupp.single σ 1))
      rw [push_single, toMathlib_single, toMathlib_single]
      have h := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f _ _
        (TopCat.toSSet.map (TopCat.ofHom f)) (AddCommGrpCat.of ℤ) (toSSetSimplex n σ)) (1 : ℤ)
      exact h.symm
  exact LinearMap.congr_fun h c

/-- `toMathlib` is injective. -/
theorem toMathlib_injective (n : ℕ) : Function.Injective (toMathlib n X) :=
  Function.LeftInverse.injective (ofMathlib_toMathlib n)

/-- The boundary of a boundary is zero. -/
@[simp]
theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) X) :
    boundary n X (boundary (n + 1) X c) = 0 := by
  apply toMathlib_injective
  rw [toMathlib_boundary, toMathlib_boundary, map_zero]
  exact ConcreteCategory.congr_hom ((mathlibComplex X).d_comp_d (n + 2) (n + 1) n)
    (toMathlib (n + 2) X c)

/-! ### Homology classes of explicit cycles -/

/-- Integral singular homology of `X` in degree `n`, as defined in Mathlib. -/
abbrev H (n : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  ((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of X)

/-- The map induced by a continuous map on integral singular homology, as defined in Mathlib. -/
def homologyMap (n : ℕ) (f : C(X, Y)) : H n X →+ H n Y :=
  (((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of ℤ)).map
    (TopCat.ofHom f)).hom

/-- The group of singular cycles of degree `n + 1`. -/
abbrev SingularCycle (n : ℕ) (X : Type) [TopologicalSpace X] : Type := LinearMap.ker (boundary n X)

/-- The inclusion of cycles, as a morphism to Mathlib's group of cycles. -/
def cycleHom (n : ℕ) (X : Type) [TopologicalSpace X] :
    AddCommGrpCat.of (SingularCycle n X) ⟶ (mathlibComplex X).cycles (n + 1) :=
  (mathlibComplex X).liftCycles
    (AddCommGrpCat.ofHom ((toMathlib (n + 1) X).comp
      (LinearMap.ker (boundary n X)).subtype).toAddMonoidHom) n
    (ChainComplex.next_nat_succ n) (by
      ext z
      change ((mathlibComplex X).d (n + 1) n).hom (toMathlib (n + 1) X z.1) = 0
      rw [← toMathlib_boundary, z.2, map_zero])

/-- The homology class of a singular cycle in positive degree. -/
def homologyClass (n : ℕ) (X : Type) [TopologicalSpace X] : SingularCycle n X →+ H (n + 1) X :=
  (cycleHom n X ≫ (mathlibComplex X).homologyπ (n + 1)).hom

/-- The underlying chain of the image of a cycle in Mathlib's group of cycles. -/
theorem iCycles_cycleHom (n : ℕ) (z : SingularCycle n X) :
    ((mathlibComplex X).iCycles (n + 1)).hom ((cycleHom n X).hom z) = toMathlib (n + 1) X z.1 :=
  ConcreteCategory.congr_hom ((mathlibComplex X).liftCycles_i
    (AddCommGrpCat.ofHom ((toMathlib (n + 1) X).comp
      (LinearMap.ker (boundary n X)).subtype).toAddMonoidHom) n _ _) z

/-- A cycle of Mathlib's complex is determined by its underlying chain. -/
theorem iCycles_injective (n : ℕ) :
    Function.Injective ((mathlibComplex X).iCycles n).hom :=
  (AddCommGrpCat.mono_iff_injective _).mp inferInstance

/-- Every cycle of Mathlib's complex comes from an explicit cycle. -/
theorem cycleHom_surjective (n : ℕ) : Function.Surjective (cycleHom n X).hom := by
  intro c
  let c' := ((mathlibComplex X).iCycles (n + 1)).hom c
  have hc : boundary n X ((ofMathlib (n + 1) X).hom c') = 0 := by
    apply toMathlib_injective
    rw [toMathlib_boundary, toMathlib_ofMathlib, map_zero]
    exact ConcreteCategory.congr_hom ((mathlibComplex X).iCycles_d (n + 1) n) c
  refine ⟨⟨(ofMathlib (n + 1) X).hom c', hc⟩, iCycles_injective _ ?_⟩
  rw [iCycles_cycleHom, toMathlib_ofMathlib]

/-- Every homology class of positive degree is represented by an explicit cycle. -/
theorem exists_homologyClass (n : ℕ) : Function.Surjective (homologyClass n X) := by
  have h : Function.Surjective ((mathlibComplex X).homologyπ (n + 1)).hom :=
    (AddCommGrpCat.epi_iff_surjective _).mp inferInstance
  exact h.comp (cycleHom_surjective n)

/-- A cycle has class zero if and only if it is a boundary. -/
theorem homologyClass_eq_zero_iff (n : ℕ) (z : SingularCycle n X) :
    homologyClass n X z = 0 ↔ ∃ w, boundary (n + 1) X w = z.1 := by
  let K := mathlibComplex X
  have hex : (ShortComplex.mk (K.toCycles (n + 2) (n + 1)) (K.homologyπ (n + 1))
      (by simp)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      (K.homologyIsCokernel (n + 2) (n + 1) (ChainComplex.prev ℕ (n + 1)))
  have hto (w : Chain (n + 2) X) : (K.iCycles (n + 1)).hom
      ((K.toCycles (n + 2) (n + 1)).hom (toMathlib (n + 2) X w)) =
        toMathlib (n + 1) X (boundary (n + 1) X w) := by
    rw [toMathlib_boundary]
    exact ConcreteCategory.congr_hom (K.toCycles_i (n + 2) (n + 1)) (toMathlib (n + 2) X w)
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (ShortComplex.ab_exact_iff _).mp hex ((cycleHom n X).hom z) h
    refine ⟨(ofMathlib (n + 2) X).hom w, toMathlib_injective _ ?_⟩
    rw [← hto, toMathlib_ofMathlib, ← iCycles_cycleHom]
    exact congrArg _ hw
  · rintro ⟨w, hw⟩
    have e : (cycleHom n X).hom z = (K.toCycles (n + 2) (n + 1)).hom (toMathlib (n + 2) X w) := by
      apply iCycles_injective
      rw [iCycles_cycleHom, ← hw]
      exact (hto w).symm
    change (K.homologyπ (n + 1)).hom ((cycleHom n X).hom z) = 0
    rw [e]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (n + 2) (n + 1))
      (toMathlib (n + 2) X w)

/-- Two cycles have the same class if and only if their difference is a boundary. -/
theorem homologyClass_eq_iff (n : ℕ) (z z' : SingularCycle n X) :
    homologyClass n X z = homologyClass n X z' ↔ ∃ w, boundary (n + 1) X w = z.1 - z'.1 := by
  rw [← sub_eq_zero, ← map_sub, homologyClass_eq_zero_iff]
  rfl

/-- The image of a cycle under a continuous map. -/
def pushCycle (n : ℕ) (f : C(X, Y)) : SingularCycle n X →+ SingularCycle n Y :=
  AddMonoidHom.mk' (fun z => ⟨push (n + 1) f z.1, by
    rw [LinearMap.mem_ker, push_boundary, z.2, map_zero]⟩) fun _ _ => Subtype.ext (map_add _ _ _)

/-- The underlying chain of the image of a cycle. -/
@[simp]
theorem pushCycle_val (n : ℕ) (f : C(X, Y)) (z : SingularCycle n X) :
    (pushCycle n f z).1 = push (n + 1) f z.1 := rfl

/-- Mathlib's induced map on homology is given on explicit cycles by pushing forward simplices. -/
theorem homologyMap_homologyClass (n : ℕ) (f : C(X, Y)) (z : SingularCycle n X) :
    homologyMap (n + 1) f (homologyClass n X z) = homologyClass n Y (pushCycle n f z) := by
  let φ := SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (AddCommGrpCat.of ℤ)
  have h1 : (HomologicalComplex.cyclesMap φ (n + 1)).hom ((cycleHom n X).hom z) =
      (cycleHom n Y).hom (pushCycle n f z) := by
    apply iCycles_injective
    rw [iCycles_cycleHom, pushCycle_val, toMathlib_push, ← iCycles_cycleHom]
    exact ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ (n + 1)) _
  have h2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ (n + 1))
    ((cycleHom n X).hom z)
  refine Eq.trans h2 ?_
  exact congrArg ((mathlibComplex Y).homologyπ (n + 1)).hom h1

/-- Functoriality of singular homology. -/
theorem homologyMap_comp (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) (x : H n X) :
    homologyMap n (g.comp f) x = homologyMap n g (homologyMap n f x) :=
  ConcreteCategory.congr_hom (((singularHomologyFunctor AddCommGrpCat.{0} n).obj
    (AddCommGrpCat.of ℤ)).map_comp (TopCat.ofHom f) (TopCat.ofHom g)) x

/-- The identity induces the identity on singular homology. -/
@[simp]
theorem homologyMap_id (n : ℕ) (x : H n X) : homologyMap n (ContinuousMap.id X) x = x :=
  ConcreteCategory.congr_hom (((singularHomologyFunctor AddCommGrpCat.{0} n).obj
    (AddCommGrpCat.of ℤ)).map_id (TopCat.of X)) x

/-- Homotopy invariance of singular homology, from Mathlib. -/
theorem homologyMap_congr (n : ℕ) {f g : C(X, Y)} (h : f.Homotopic g) :
    homologyMap n f = homologyMap n g := by
  obtain ⟨F⟩ := h
  have e := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) F (AddCommGrpCat.of ℤ) n
  exact congrArg AddCommGrpCat.Hom.hom e

/-- A homotopy equivalence induces an isomorphism on singular homology. -/
def homologyEquiv (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y) : H n X ≃+ H n Y where
  __ := homologyMap n e.toFun
  invFun := homologyMap n e.invFun
  left_inv x := by
    have h := homologyMap_congr n e.left_inv
    exact (homologyMap_comp n _ _ x).symm.trans
      ((congrArg (fun φ => φ x) h).trans (homologyMap_id n x))
  right_inv y := by
    have h := homologyMap_congr n e.right_inv
    exact (homologyMap_comp n _ _ y).symm.trans
      ((congrArg (fun φ => φ y) h).trans (homologyMap_id n y))

/-- A constant map induces zero on homology in positive degrees. -/
theorem homologyMap_const (n : ℕ) (y : Y) (x : H (n + 1) X) :
    homologyMap (n + 1) (ContinuousMap.const X y) x = 0 := by
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat.{0} (n + 1)
    (AddCommGrpCat.of ℤ) (TopCat.of Unit) n.succ_ne_zero
  have hs : Subsingleton (H (n + 1) Unit) := ⟨fun a b =>
    ((ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) a).trans
      (ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) b).symm)⟩
  have e : ContinuousMap.const X y =
      (ContinuousMap.const Unit y).comp (ContinuousMap.const X ()) := rfl
  rw [e, homologyMap_comp, Subsingleton.elim (homologyMap (n + 1) (ContinuousMap.const X ()) x) 0,
    map_zero]

/-- A map homotopic to a constant induces zero on homology in positive degrees. -/
theorem homologyMap_eq_zero (n : ℕ) {f : C(X, Y)} (h : f.Nullhomotopic) (x : H (n + 1) X) :
    homologyMap (n + 1) f x = 0 := by
  obtain ⟨y, hy⟩ := h
  rw [homologyMap_congr _ hy, homologyMap_const]

/-- The homology of a contractible space vanishes in positive degrees. -/
theorem homology_eq_zero [ContractibleSpace X] (n : ℕ) (x : H (n + 1) X) : x = 0 := by
  rw [← homologyMap_id (n + 1) x]
  exact homologyMap_eq_zero n (id_nullhomotopic X) x

/-- In a contractible space every cycle of positive degree is a boundary. -/
theorem exists_boundary_eq [ContractibleSpace X] (n : ℕ) (z : Chain (n + 1) X)
    (hz : boundary n X z = 0) : ∃ w, boundary (n + 1) X w = z :=
  (homologyClass_eq_zero_iff n ⟨z, hz⟩).mp (homology_eq_zero n _)

/-- A homomorphism on cycles that vanishes on boundaries descends to homology. -/
def homologyLift {A : Type*} [AddCommGroup A] (n : ℕ) (φ : SingularCycle n X →+ A)
    (h : ∀ z : SingularCycle n X, (∃ w, boundary (n + 1) X w = z.1) → φ z = 0) : H (n + 1) X →+ A :=
  (homologyClass n X).liftOfSurjective (exists_homologyClass n)
    ⟨φ, fun z hz => h z ((homologyClass_eq_zero_iff n z).mp hz)⟩

/-- The value of `homologyLift` at the class of a cycle. -/
@[simp]
theorem homologyLift_homologyClass {A : Type*} [AddCommGroup A] (n : ℕ) (φ : SingularCycle n X →+ A)
    (h : ∀ z : SingularCycle n X, (∃ w, boundary (n + 1) X w = z.1) → φ z = 0)
    (z : SingularCycle n X) :
    homologyLift n φ h (homologyClass n X z) = φ z :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

end GaussLinking
