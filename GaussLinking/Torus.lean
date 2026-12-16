/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GaussLinking.Circle

/-!
# The torus class and the product with the circle

The unit square with opposite sides identified is the union of two triangles. With the signs `+1`
and `-1` they form the fundamental cycle `torusCycle` of the torus `UnitAddCircle × UnitAddCircle`.

The same two triangles, placed over an arbitrary singular `1`-simplex, define the product with the
circle `crossCircle : H 1 X →+ H 2 (X × UnitAddCircle)`. It is natural in `X`, and it sends the
fundamental class of the circle to the class of the torus (`crossCircle_circleClass`). The exchange
of the two factors of the torus exchanges the two triangles, hence reverses the torus class
(`homologyMap_swap_torusClass`).
-/

@[expose] public section
noncomputable section

open Convexity

namespace GaussLinking

/-- The standard torus `(ℝ ⧸ ℤ) × (ℝ ⧸ ℤ)`. -/
abbrev Torus : Type := UnitAddCircle × UnitAddCircle

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Boundaries in low degrees -/

/-- The boundary of a singular `1`-simplex in terms of its faces. -/
theorem boundary_segment (τ : C(Simplex 1, X)) : boundary 0 X (Finsupp.single τ 1) =
    Finsupp.single (τ.comp (face 0)) 1 - Finsupp.single (τ.comp (face 1)) 1 := by
  simp [boundary_single, Fin.sum_univ_two, sub_eq_add_neg]

/-- The boundary of a singular `2`-simplex in terms of its faces. -/
theorem boundary_triangle (τ : C(Simplex 2, X)) : boundary 1 X (Finsupp.single τ 1) =
    Finsupp.single (τ.comp (face 0)) 1 - Finsupp.single (τ.comp (face 1)) 1 +
      Finsupp.single (τ.comp (face 2)) 1 := by
  rw [boundary_single, Fin.sum_univ_three]
  simp [sub_eq_add_neg]

/-- The boundary of a singular `3`-simplex in terms of its faces. -/
theorem boundary_tetrahedron (τ : C(Simplex 3, X)) : boundary 2 X (Finsupp.single τ 1) =
    Finsupp.single (τ.comp (face 0)) 1 - Finsupp.single (τ.comp (face 1)) 1 +
      Finsupp.single (τ.comp (face 2)) 1 - Finsupp.single (τ.comp (face 3)) 1 := by
  have h3 : (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) = -1 := by decide
  rw [boundary_single, Fin.sum_univ_four, h3]
  simp [sub_eq_add_neg]

/-! ### Simplices in a product with the circle -/

/-- The affine simplex in `Simplex n × ℝ` whose `i`-th vertex is the vertex `a i` of the first
factor at height `h i`, projected to the circle and composed with a singular simplex of `X`. -/
def prismSimplex {m n : ℕ} (τ : C(Simplex n, X)) (a : Fin (m + 1) → Fin (n + 1))
    (h : Fin (m + 1) → ℤ) : C(Simplex m, X × UnitAddCircle) :=
  (τ.comp ⟨StdSimplex.map a, StdSimplex.continuous_map ℝ a⟩).prodMk
    (circleProj.comp ⟨fun t => ∑ i, t.weights i * h i, by fun_prop⟩)

/-- The two coordinates of `prismSimplex`. -/
theorem prismSimplex_apply {m n : ℕ} (τ : C(Simplex n, X)) (a : Fin (m + 1) → Fin (n + 1))
    (h : Fin (m + 1) → ℤ) (t : Simplex m) : prismSimplex τ a h t =
      (τ (StdSimplex.map a t), ((∑ i, t.weights i * h i : ℝ) : UnitAddCircle)) := rfl

/-- A linear function on a face is given by the values at the vertices of the face. -/
theorem sum_weights_face {n : ℕ} (i : Fin (n + 2)) (t : Simplex n) (h : Fin (n + 2) → ℤ) :
    ∑ j, (face i t).weights j * (h j : ℝ) = ∑ j, t.weights j * (h (i.succAbove j) : ℝ) := by
  have e (j : Fin (n + 1)) : (face i t).weights (i.succAbove j) = t.weights j :=
    Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _
  have e0 : (face i t).weights i = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [Fin.sum_univ_succAbove _ i, e0, zero_mul, zero_add]
  simp only [e]

/-- The faces of a simplex in the product are obtained by omitting a vertex. -/
theorem prismSimplex_face {m n : ℕ} (τ : C(Simplex n, X)) (a : Fin (m + 2) → Fin (n + 1))
    (h : Fin (m + 2) → ℤ) (i : Fin (m + 2)) : (prismSimplex τ a h).comp (face i) =
      prismSimplex τ (a ∘ i.succAbove) (h ∘ i.succAbove) := by
  ext t : 1
  rw [ContinuousMap.comp_apply, prismSimplex_apply, prismSimplex_apply, sum_weights_face]
  exact Prod.ext (congrArg τ (StdSimplex.map_comp t _ _).symm) rfl

/-- A simplex over a face of `τ` is a simplex over `τ`. -/
theorem prismSimplex_comp_face {m n : ℕ} (τ : C(Simplex (n + 1), X)) (k : Fin (n + 2))
    (a : Fin (m + 1) → Fin (n + 1)) (h : Fin (m + 1) → ℤ) :
    prismSimplex (τ.comp (face k)) a h = prismSimplex τ (k.succAbove ∘ a) h := by
  ext t : 1
  rw [prismSimplex_apply, prismSimplex_apply]
  exact Prod.ext (congrArg τ (StdSimplex.map_comp t _ _).symm) rfl

/-- Raising all vertices by one full turn does not change the simplex. -/
theorem prismSimplex_add_one {m n : ℕ} (τ : C(Simplex n, X)) (a : Fin (m + 1) → Fin (n + 1))
    (h : Fin (m + 1) → ℤ) : prismSimplex τ a (fun i => h i + 1) = prismSimplex τ a h := by
  ext t : 1
  rw [prismSimplex_apply, prismSimplex_apply]
  congr 1
  have e : ∑ i, t.weights i * ((h i + 1 : ℤ) : ℝ) = ∑ i, t.weights i * (h i : ℝ) + 1 := by
    push_cast
    simp only [mul_add, mul_one, Finset.sum_add_distrib, StdSimplex.total_of_fintype]
  rw [e, AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- `prismSimplex` is natural in the space. -/
theorem prodMap_comp_prismSimplex {m n : ℕ} (f : C(X, Y)) (τ : C(Simplex n, X))
    (a : Fin (m + 1) → Fin (n + 1)) (h : Fin (m + 1) → ℤ) :
    (f.prodMap (ContinuousMap.id UnitAddCircle)).comp (prismSimplex τ a h) =
      prismSimplex (f.comp τ) a h := rfl

/-! ### The product of a chain with the fundamental cycle of the circle -/

/-- The product of a `0`-chain with the fundamental cycle of the circle. -/
def cross₀ (X : Type) [TopologicalSpace X] : Chain 0 X →ₗ[ℤ] Chain 1 (X × UnitAddCircle) :=
  Finsupp.linearCombination ℤ fun τ => Finsupp.single (prismSimplex τ ![0, 0] ![0, 1]) 1

/-- The product of a `1`-chain with the fundamental cycle of the circle. The square over an edge is
the triangle below the diagonal minus the triangle above the diagonal. -/
def cross₁ (X : Type) [TopologicalSpace X] : Chain 1 X →ₗ[ℤ] Chain 2 (X × UnitAddCircle) :=
  Finsupp.linearCombination ℤ fun τ =>
    Finsupp.single (prismSimplex τ ![0, 1, 1] ![0, 0, 1]) 1 -
      Finsupp.single (prismSimplex τ ![0, 0, 1] ![0, 1, 1]) 1

/-- The product of a `2`-chain with the fundamental cycle of the circle. The prism over a triangle
is divided into three tetrahedra. -/
def cross₂ (X : Type) [TopologicalSpace X] : Chain 2 X →ₗ[ℤ] Chain 3 (X × UnitAddCircle) :=
  Finsupp.linearCombination ℤ fun τ =>
    Finsupp.single (prismSimplex τ ![0, 0, 1, 2] ![0, 1, 1, 1]) 1 -
      Finsupp.single (prismSimplex τ ![0, 1, 1, 2] ![0, 0, 1, 1]) 1 +
        Finsupp.single (prismSimplex τ ![0, 1, 2, 2] ![0, 0, 0, 1]) 1

/-- The product of a point with the circle. -/
theorem cross₀_single (τ : C(Simplex 0, X)) : cross₀ X (Finsupp.single τ 1) =
    Finsupp.single (prismSimplex τ ![0, 0] ![0, 1]) 1 := by
  simp [cross₀]

/-- The product of an edge with the circle. -/
theorem cross₁_single (τ : C(Simplex 1, X)) : cross₁ X (Finsupp.single τ 1) =
    Finsupp.single (prismSimplex τ ![0, 1, 1] ![0, 0, 1]) 1 -
      Finsupp.single (prismSimplex τ ![0, 0, 1] ![0, 1, 1]) 1 := by
  rw [cross₁, Finsupp.linearCombination_single, one_smul]

/-- The product of a triangle with the circle. -/
theorem cross₂_single (τ : C(Simplex 2, X)) : cross₂ X (Finsupp.single τ 1) =
    Finsupp.single (prismSimplex τ ![0, 0, 1, 2] ![0, 1, 1, 1]) 1 -
      Finsupp.single (prismSimplex τ ![0, 1, 1, 2] ![0, 0, 1, 1]) 1 +
        Finsupp.single (prismSimplex τ ![0, 1, 2, 2] ![0, 0, 0, 1]) 1 := by
  rw [cross₂, Finsupp.linearCombination_single, one_smul]

/-- The boundary of the product of an edge with the circle. -/
theorem boundary_cross₁ (c : Chain 1 X) :
    boundary 1 _ (cross₁ X c) = cross₀ X (boundary 0 X c) := by
  have h : (boundary 1 _).comp (cross₁ X) = (cross₀ X).comp (boundary 0 X) :=
    chain_hom_ext fun τ => by
      have e : prismSimplex τ ![0, 1] ![1, 1] = prismSimplex τ ![0, 1] ![0, 0] := by
        rw [← prismSimplex_add_one τ _ ![0, 0]]
        congr 1
        decide
      have f0 (i : Fin 3) (a : Fin 3 → Fin 2) (h : Fin 3 → ℤ) (a' : Fin 2 → Fin 2)
          (h' : Fin 2 → ℤ) (ha : a ∘ i.succAbove = a') (hh : h ∘ i.succAbove = h') :
          (prismSimplex τ a h).comp (face i) = prismSimplex τ a' h' := by
        rw [prismSimplex_face, ha, hh]
      have g0 (k : Fin 2) (a' : Fin 2 → Fin 2) (ha : k.succAbove ∘ ![0, 0] = a') :
          prismSimplex (τ.comp (face k)) ![0, 0] ![0, 1] = prismSimplex τ a' ![0, 1] := by
        rw [prismSimplex_comp_face, ha]
      simp only [LinearMap.comp_apply, cross₁_single, map_sub, boundary_triangle, boundary_segment,
        cross₀_single]
      rw [f0 0 _ _ ![1, 1] ![0, 1] (by decide) (by decide),
        f0 1 _ _ ![0, 1] ![0, 1] (by decide) (by decide),
        f0 2 _ _ ![0, 1] ![0, 0] (by decide) (by decide),
        f0 0 _ _ ![0, 1] ![1, 1] (by decide) (by decide),
        f0 1 _ _ ![0, 1] ![0, 1] (by decide) (by decide),
        f0 2 _ _ ![0, 0] ![0, 1] (by decide) (by decide),
        g0 0 ![1, 1] (by decide), g0 1 ![0, 0] (by decide), e]
      abel
  exact LinearMap.congr_fun h c

/-- The boundary of the product of a triangle with the circle. -/
theorem boundary_cross₂ (c : Chain 2 X) :
    boundary 2 _ (cross₂ X c) = cross₁ X (boundary 1 X c) := by
  have h : (boundary 2 _).comp (cross₂ X) = (cross₁ X).comp (boundary 1 X) :=
    chain_hom_ext fun τ => by
      have e : prismSimplex τ ![0, 1, 2] ![1, 1, 1] = prismSimplex τ ![0, 1, 2] ![0, 0, 0] := by
        rw [← prismSimplex_add_one τ _ ![0, 0, 0]]
        congr 1
        decide
      have f0 (i : Fin 4) (a : Fin 4 → Fin 3) (h : Fin 4 → ℤ) (a' : Fin 3 → Fin 3)
          (h' : Fin 3 → ℤ) (ha : a ∘ i.succAbove = a') (hh : h ∘ i.succAbove = h') :
          (prismSimplex τ a h).comp (face i) = prismSimplex τ a' h' := by
        rw [prismSimplex_face, ha, hh]
      have g0 (k : Fin 3) (a : Fin 3 → Fin 2) (a' : Fin 3 → Fin 3) (h : Fin 3 → ℤ)
          (ha : k.succAbove ∘ a = a') :
          prismSimplex (τ.comp (face k)) a h = prismSimplex τ a' h := by
        rw [prismSimplex_comp_face, ha]
      simp only [LinearMap.comp_apply, cross₂_single, map_sub, map_add, boundary_tetrahedron,
        boundary_triangle, cross₁_single]
      rw [f0 0 ![0, 0, 1, 2] _ ![0, 1, 2] ![1, 1, 1] (by decide) (by decide),
        f0 1 ![0, 0, 1, 2] _ ![0, 1, 2] ![0, 1, 1] (by decide) (by decide),
        f0 2 ![0, 0, 1, 2] _ ![0, 0, 2] ![0, 1, 1] (by decide) (by decide),
        f0 3 ![0, 0, 1, 2] _ ![0, 0, 1] ![0, 1, 1] (by decide) (by decide),
        f0 0 ![0, 1, 1, 2] _ ![1, 1, 2] ![0, 1, 1] (by decide) (by decide),
        f0 1 ![0, 1, 1, 2] _ ![0, 1, 2] ![0, 1, 1] (by decide) (by decide),
        f0 2 ![0, 1, 1, 2] _ ![0, 1, 2] ![0, 0, 1] (by decide) (by decide),
        f0 3 ![0, 1, 1, 2] _ ![0, 1, 1] ![0, 0, 1] (by decide) (by decide),
        f0 0 ![0, 1, 2, 2] _ ![1, 2, 2] ![0, 0, 1] (by decide) (by decide),
        f0 1 ![0, 1, 2, 2] _ ![0, 2, 2] ![0, 0, 1] (by decide) (by decide),
        f0 2 ![0, 1, 2, 2] _ ![0, 1, 2] ![0, 0, 1] (by decide) (by decide),
        f0 3 ![0, 1, 2, 2] _ ![0, 1, 2] ![0, 0, 0] (by decide) (by decide),
        g0 0 ![0, 1, 1] ![1, 2, 2] _ (by decide), g0 1 ![0, 1, 1] ![0, 2, 2] _ (by decide),
        g0 2 ![0, 1, 1] ![0, 1, 1] _ (by decide), g0 0 ![0, 0, 1] ![1, 1, 2] _ (by decide),
        g0 1 ![0, 0, 1] ![0, 0, 2] _ (by decide), g0 2 ![0, 0, 1] ![0, 0, 1] _ (by decide), e]
      abel
  exact LinearMap.congr_fun h c

/-- The product with the circle is natural on chains. -/
theorem push_cross₁ (f : C(X, Y)) (c : Chain 1 X) :
    push 2 (f.prodMap (ContinuousMap.id UnitAddCircle)) (cross₁ X c) = cross₁ Y (push 1 f c) := by
  have h : (push 2 (f.prodMap (ContinuousMap.id UnitAddCircle))).comp (cross₁ X) =
      (cross₁ Y).comp (push 1 f) :=
    chain_hom_ext fun τ => by
      simp only [LinearMap.comp_apply, push_single, cross₁_single, map_sub,
        prodMap_comp_prismSimplex]
  exact LinearMap.congr_fun h c

/-! ### The product on homology -/

/-- The product of a `1`-cycle with the fundamental cycle of the circle. -/
def crossCycle (X : Type) [TopologicalSpace X] :
    SingularCycle 0 X →+ SingularCycle 1 (X × UnitAddCircle) :=
  AddMonoidHom.mk' (fun z => ⟨cross₁ X z.1, by
    rw [LinearMap.mem_ker, boundary_cross₁, z.2, map_zero]⟩) fun _ _ => Subtype.ext (map_add _ _ _)

/-- The product of a homology class of degree one with the fundamental class of the circle. -/
def crossCircle (X : Type) [TopologicalSpace X] : H 1 X →+ H 2 (X × UnitAddCircle) :=
  homologyLift 0 ((homologyClass 1 _).comp (crossCycle X)) fun z ⟨w, hw⟩ =>
    (homologyClass_eq_zero_iff 1 _).mpr ⟨cross₂ X w, by rw [boundary_cross₂, hw]; rfl⟩

/-- The product with the circle on the class of a cycle. -/
theorem crossCircle_homologyClass (z : SingularCycle 0 X) :
    crossCircle X (homologyClass 0 X z) = homologyClass 1 _ (crossCycle X z) :=
  homologyLift_homologyClass _ _ _ _

/-- The product with the circle is natural. -/
theorem homologyMap_crossCircle (f : C(X, Y)) (x : H 1 X) :
    homologyMap 2 (f.prodMap (ContinuousMap.id UnitAddCircle)) (crossCircle X x) =
      crossCircle Y (homologyMap 1 f x) := by
  obtain ⟨z, rfl⟩ := exists_homologyClass 0 x
  rw [crossCircle_homologyClass, homologyMap_homologyClass, homologyMap_homologyClass,
    crossCircle_homologyClass]
  exact congrArg _ (Subtype.ext (push_cross₁ f z.1))

/-! ### The fundamental class of the torus -/

/-- The triangle below the diagonal, `(t₀, t₁, t₂) ↦ (t₁ + t₂, t₂)`. -/
def lowerTriangle : C(Simplex 2, Torus) :=
  (circleProj.comp ⟨fun t => t.weights 1 + t.weights 2, by fun_prop⟩).prodMk
    (circleProj.comp ⟨fun t => t.weights 2, by fun_prop⟩)

/-- The triangle above the diagonal, `(t₀, t₁, t₂) ↦ (t₂, t₁ + t₂)`. -/
def upperTriangle : C(Simplex 2, Torus) :=
  (circleProj.comp ⟨fun t => t.weights 2, by fun_prop⟩).prodMk
    (circleProj.comp ⟨fun t => t.weights 1 + t.weights 2, by fun_prop⟩)

/-- The product of the fundamental cycle with itself consists of the two triangles. -/
theorem cross₁_circleCycle : cross₁ UnitAddCircle circleCycle.1 =
    Finsupp.single lowerTriangle 1 - Finsupp.single upperTriangle 1 := by
  have hw (a : Fin 3 → Fin 2) (t : Simplex 2) :
      (StdSimplex.map a t).weights 1 = ∑ i, if a i = 1 then t.weights i else 0 := by
    rw [StdSimplex.weights_map, Finsupp.mapDomain_fintype]
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  have h1 : prismSimplex circleEdge ![0, 1, 1] ![0, 0, 1] = lowerTriangle := by
    ext t : 1
    rw [prismSimplex_apply, circleEdge_apply, hw]
    simp [lowerTriangle, Fin.sum_univ_three]
  have h2 : prismSimplex circleEdge ![0, 0, 1] ![0, 1, 1] = upperTriangle := by
    ext t : 1
    rw [prismSimplex_apply, circleEdge_apply, hw]
    simp [upperTriangle, Fin.sum_univ_three]
  rw [circleCycle, cross₁_single, h1, h2]

/-- The fundamental cycle of the torus: the triangle below the diagonal minus the triangle above the
diagonal. -/
def torusCycle : SingularCycle 1 Torus :=
  ⟨Finsupp.single lowerTriangle 1 - Finsupp.single upperTriangle 1, by
    rw [← cross₁_circleCycle, LinearMap.mem_ker, boundary_cross₁, circleCycle.2, map_zero]⟩

/-- The fundamental class of the torus in Mathlib's integral singular homology. -/
def torusClass : H 2 Torus := homologyClass 1 _ torusCycle

/-- The torus class is the product of the fundamental classes of the two circles. -/
theorem crossCircle_circleClass : crossCircle UnitAddCircle circleClass = torusClass := by
  rw [circleClass, crossCircle_homologyClass, torusClass]
  exact congrArg _ (Subtype.ext cross₁_circleCycle)

/-- **Orientation of the torus.** The exchange of the two circles reverses the torus class. -/
theorem homologyMap_swap_torusClass :
    homologyMap 2 (ContinuousMap.prodSwap : C(Torus, Torus)) torusClass = -torusClass := by
  rw [torusClass, homologyMap_homologyClass, ← map_neg]
  congr 1
  apply Subtype.ext
  have h1 : (ContinuousMap.prodSwap : C(Torus, Torus)).comp lowerTriangle = upperTriangle := rfl
  have h2 : (ContinuousMap.prodSwap : C(Torus, Torus)).comp upperTriangle = lowerTriangle := rfl
  rw [pushCycle_val, Submodule.coe_neg, torusCycle, map_sub, push_single, push_single, h1, h2,
    neg_sub]

end GaussLinking
