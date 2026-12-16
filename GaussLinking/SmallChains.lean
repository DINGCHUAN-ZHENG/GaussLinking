/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GaussLinking.Subdivision
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Subdivision of singular chains and the theorem on small chains

Barycentric subdivision of affine simplices is transported to singular chains by naturality. For a
cover of a space by two open sets, `exists_small` shows that a suitable iterate of subdivision turns
a given chain into a sum of a chain in the first set and a chain in the second set. Together with
the chain homotopy `boundary_subdivideHomotopy` this replaces a cycle by a homologous small one.
-/

@[expose] public section
noncomputable section

open Convexity Set

namespace GaussLinking

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Affine simplices inside a standard simplex -/

/-- The barycentric coordinates of a point of an affine simplex. -/
theorem weights_affineMapMk {n m : ℕ} (v : Fin (n + 1) → Simplex m) (t : Simplex n)
    (k : Fin (m + 1)) :
    (StdSimplex.affineMapMk v t).weights k = ∑ i, t.weights i * (v i).weights k := by
  have h := (StdSimplex.isAffineMap_weights ℝ (Fin (m + 1))).map_iConvexComb t v
  rw [StdSimplex.affineMapMk_apply, h, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp [Finsupp.finsetSum_apply]

/-- The affine singular simplex in a standard simplex with prescribed vertices. -/
def affineSimplex {n m : ℕ} (v : Fin (n + 1) → Simplex m) : C(Simplex n, Simplex m) where
  toFun := StdSimplex.affineMapMk v
  continuous_toFun := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous_iff]
    refine continuous_pi fun k => ?_
    simp only [Function.comp_apply, weights_affineMapMk]
    fun_prop

/-- The singular chain attached to a formal combination of affine simplices. -/
def realize (n m : ℕ) : TupleChain n (Simplex m) →ₗ[ℤ] Chain n (Simplex m) :=
  Finsupp.lmapDomain ℤ ℤ affineSimplex

/-- The singular chain of a single affine simplex. -/
@[simp]
theorem realize_single (n m : ℕ) (v : Fin (n + 1) → Simplex m) (k : ℤ) :
    realize n m (Finsupp.single v k) = Finsupp.single (affineSimplex v) k := by
  simp [realize]

/-- The vertices of the standard simplex, in their order. -/
def vertices (n : ℕ) : Fin (n + 1) → Simplex n := StdSimplex.single

/-- The affine simplex on the standard vertices is the identity. -/
theorem affineSimplex_vertices (n : ℕ) : affineSimplex (vertices n) = ContinuousMap.id _ := by
  have h : StdSimplex.affineMapMk (R := ℝ) (vertices n) = ConvexSpace.AffineMap.id _ := by
    ext i
    simp [vertices]
  exact ContinuousMap.ext fun t => congrArg (fun f => f t) h

/-- Composites of affine simplices are affine. -/
theorem affineSimplex_comp {n m l : ℕ} (w : Fin (m + 1) → Simplex l) (v : Fin (n + 1) → Simplex m) :
    (affineSimplex w).comp (affineSimplex v) = affineSimplex (affineSimplex w ∘ v) :=
  ContinuousMap.ext fun t => congrArg (fun f => f t)
    (StdSimplex.comp_affineMapMk (StdSimplex.affineMapMk (R := ℝ) w) v)

/-- The face inclusions are affine simplices. -/
theorem face_eq_affineSimplex {n : ℕ} (i : Fin (n + 2)) :
    face i = affineSimplex (vertices (n + 1) ∘ i.succAbove) := by
  have h : StdSimplex.affineMap (R := ℝ) i.succAbove =
      StdSimplex.affineMapMk (vertices (n + 1) ∘ i.succAbove) := by
    ext j
    simp [vertices]
  exact ContinuousMap.ext fun t => congrArg (fun f => f t) h

/-- The faces of an affine simplex are obtained by omitting a vertex. -/
theorem affineSimplex_face {n m : ℕ} (v : Fin (n + 2) → Simplex m) (i : Fin (n + 2)) :
    (affineSimplex v).comp (face i) = affineSimplex (v ∘ i.succAbove) := by
  rw [face_eq_affineSimplex, affineSimplex_comp]
  congr 1
  funext j
  simp [affineSimplex, vertices]

/-- `realize` is a chain map. -/
theorem boundary_realize (n m : ℕ) (c : TupleChain (n + 1) (Simplex m)) :
    boundary n (Simplex m) (realize (n + 1) m c) = realize n m (tupleBoundary n _ c) := by
  have h : (boundary n (Simplex m)).comp (realize (n + 1) m) =
      (realize n m).comp (tupleBoundary n _) :=
    tuple_hom_ext fun v => by
      simp [boundary_single, tupleBoundary_single, affineSimplex_face]
  exact LinearMap.congr_fun h c

/-- `realize` commutes with affine maps between standard simplices. -/
theorem push_realize (n : ℕ) {m l : ℕ} (w : Fin (m + 1) → Simplex l)
    (c : TupleChain n (Simplex m)) :
    push n (affineSimplex w) (realize n m c) =
      realize n l (tupleMap n (StdSimplex.affineMapMk w) c) := by
  have h : (push n (affineSimplex w)).comp (realize n m) =
      (realize n l).comp (tupleMap n (StdSimplex.affineMapMk w)) :=
    tuple_hom_ext fun v => by
      simp only [LinearMap.comp_apply, realize_single, push_single, tupleMap_single,
        affineSimplex_comp]
      rfl
  exact LinearMap.congr_fun h c

/-! ### Subdivision of singular chains -/

/-- Barycentric subdivision of singular chains. -/
def subdivide (n : ℕ) (X : Type) [TopologicalSpace X] : Chain n X →ₗ[ℤ] Chain n X :=
  Finsupp.linearCombination ℤ fun σ =>
    push n σ (realize n n (tupleSubdivide _ n (Finsupp.single (vertices n) 1)))

/-- The chain homotopy between the identity and barycentric subdivision of singular chains. -/
def subdivideHomotopy (n : ℕ) (X : Type) [TopologicalSpace X] : Chain n X →ₗ[ℤ] Chain (n + 1) X :=
  Finsupp.linearCombination ℤ fun σ =>
    push (n + 1) σ (realize (n + 1) n (tupleHomotopy _ n (Finsupp.single (vertices n) 1)))

/-- The subdivision of a single singular simplex. -/
theorem subdivide_single (n : ℕ) (σ : C(Simplex n, X)) :
    subdivide n X (Finsupp.single σ 1) =
      push n σ (realize n n (tupleSubdivide _ n (Finsupp.single (vertices n) 1))) := by
  simp [subdivide]

/-- The subdivision homotopy on a single singular simplex. -/
theorem subdivideHomotopy_single (n : ℕ) (σ : C(Simplex n, X)) :
    subdivideHomotopy n X (Finsupp.single σ 1) =
      push (n + 1) σ (realize (n + 1) n (tupleHomotopy _ n (Finsupp.single (vertices n) 1))) := by
  simp [subdivideHomotopy]

/-- Subdivision is natural. -/
theorem push_subdivide (n : ℕ) (f : C(X, Y)) (c : Chain n X) :
    push n f (subdivide n X c) = subdivide n Y (push n f c) := by
  have h : (push n f).comp (subdivide n X) = (subdivide n Y).comp (push n f) :=
    chain_hom_ext fun σ => by
      simp only [LinearMap.comp_apply, push_single, subdivide_single, push_comp]
  exact LinearMap.congr_fun h c

/-- The subdivision homotopy is natural. -/
theorem push_subdivideHomotopy (n : ℕ) (f : C(X, Y)) (c : Chain n X) :
    push (n + 1) f (subdivideHomotopy n X c) = subdivideHomotopy n Y (push n f c) := by
  have h : (push (n + 1) f).comp (subdivideHomotopy n X) =
      (subdivideHomotopy n Y).comp (push n f) :=
    chain_hom_ext fun σ => by
      simp only [LinearMap.comp_apply, push_single, subdivideHomotopy_single, push_comp]
  exact LinearMap.congr_fun h c

/-- Every tuple is the image of the standard vertices under an affine map. -/
theorem tupleMap_vertices {n m : ℕ} (v : Fin (n + 1) → Simplex m) :
    tupleMap n (StdSimplex.affineMapMk (R := ℝ) v) (Finsupp.single (vertices n) 1) =
      Finsupp.single v 1 := by
  rw [tupleMap_single]
  congr 1
  funext i
  simp [vertices]

/-- Singular subdivision extends the subdivision of affine simplices. -/
theorem subdivide_realize (n m : ℕ) (c : TupleChain n (Simplex m)) :
    subdivide n _ (realize n m c) = realize n m (tupleSubdivide _ n c) := by
  have h : (subdivide n _).comp (realize n m) = (realize n m).comp (tupleSubdivide _ n) :=
    tuple_hom_ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_single, subdivide_single,
        push_realize, tupleMap_subdivide, tupleMap_vertices]
  exact LinearMap.congr_fun h c

/-- The singular subdivision homotopy extends the one for affine simplices. -/
theorem subdivideHomotopy_realize (n m : ℕ) (c : TupleChain n (Simplex m)) :
    subdivideHomotopy n _ (realize n m c) = realize (n + 1) m (tupleHomotopy _ n c) := by
  have h : (subdivideHomotopy n _).comp (realize n m) =
      (realize (n + 1) m).comp (tupleHomotopy _ n) :=
    tuple_hom_ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_single, subdivideHomotopy_single,
        push_realize, tupleMap_homotopy, tupleMap_vertices]
  exact LinearMap.congr_fun h c

/-- Every singular simplex is the image of the identity simplex, an affine one. -/
theorem single_eq_push (n : ℕ) (σ : C(Simplex n, X)) :
    Finsupp.single σ (1 : ℤ) = push n σ (realize n n (Finsupp.single (vertices n) 1)) := by
  simp [affineSimplex_vertices]

/-- Subdivision is a chain map. -/
theorem boundary_subdivide (n : ℕ) (c : Chain (n + 1) X) :
    boundary n X (subdivide (n + 1) X c) = subdivide n X (boundary n X c) := by
  have h : (boundary n X).comp (subdivide (n + 1) X) = (subdivide n X).comp (boundary n X) :=
    chain_hom_ext fun σ => by
      rw [single_eq_push, LinearMap.comp_apply, LinearMap.comp_apply, ← push_subdivide,
        push_boundary, push_boundary, ← push_subdivide, subdivide_realize, boundary_realize,
        tupleBoundary_subdivide, boundary_realize, subdivide_realize]
  exact LinearMap.congr_fun h c

/-- Subdivision is chain homotopic to the identity. -/
theorem boundary_subdivideHomotopy (n : ℕ) (c : Chain (n + 1) X) :
    boundary (n + 1) X (subdivideHomotopy (n + 1) X c) +
      subdivideHomotopy n X (boundary n X c) = c - subdivide (n + 1) X c := by
  have h : (boundary (n + 1) X).comp (subdivideHomotopy (n + 1) X) +
      (subdivideHomotopy n X).comp (boundary n X) = LinearMap.id - subdivide (n + 1) X :=
    chain_hom_ext fun σ => by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply]
      rw [single_eq_push, ← push_subdivide, ← push_subdivideHomotopy, push_boundary, push_boundary,
        ← push_subdivideHomotopy, subdivide_realize, subdivideHomotopy_realize, boundary_realize,
        boundary_realize, subdivideHomotopy_realize, ← map_add, ← map_add, ← map_sub, ← map_sub,
        tupleBoundary_homotopy]
  exact LinearMap.congr_fun h c

/-! ### The size of the simplices in a subdivision -/

/-- A linear map sends chains supported in a set of basis elements into any submodule containing the
images of these basis elements. -/
theorem map_mem_of_mem_supported {α A : Type*} [AddCommGroup A] {S : Set α} {M : Submodule ℤ A}
    (T : (α →₀ ℤ) →ₗ[ℤ] A) (h : ∀ v ∈ S, T (Finsupp.single v 1) ∈ M) {c : α →₀ ℤ}
    (hc : c ∈ Finsupp.supported ℤ ℤ S) : T c ∈ M := by
  rw [Finsupp.supported_eq_span_single] at hc
  have h' : Submodule.span ℤ ((fun v => Finsupp.single v (1 : ℤ)) '' S) ≤ M.comap T :=
    Submodule.span_le.mpr (by rintro _ ⟨v, hv, rfl⟩; exact h v hv)
  exact h' hc

section Mesh

variable {E : Type} [ConvexSpace ℝ E] {f : E → ℝ}

/-- The value of an affine function at the barycenter is the mean of its vertex values. -/
theorem apply_barycenterOf (hf : IsAffineMap ℝ f) {n : ℕ} (v : Fin (n + 1) → E) :
    f (barycenterOf v) = ∑ i, ((n : ℝ) + 1)⁻¹ * f (v i) := by
  rw [barycenterOf, hf.map_iConvexComb, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp [StdSimplex.weights_barycenter_apply]

/-- An affine function at the barycenter exceeds a vertex value by at most `(n + 1) / (n + 2)` times
the oscillation over the vertices. -/
theorem apply_barycenterOf_sub_le (hf : IsAffineMap ℝ f) {n : ℕ} (v : Fin (n + 2) → E) {r : ℝ}
    (hr : ∀ i j, f (v i) - f (v j) ≤ r) (p : Fin (n + 2)) :
    f (barycenterOf v) - f (v p) ≤ ((n : ℝ) + 1) / (n + 2) * r := by
  have e : f (barycenterOf v) - f (v p) = ((n : ℝ) + 2)⁻¹ * ∑ i, (f (v i) - f (v p)) := by
    rw [apply_barycenterOf hf, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have b : ∑ i, (f (v i) - f (v p)) ≤ ((n : ℝ) + 1) * r := by
    rw [Fin.sum_univ_succAbove _ p, sub_self, zero_add]
    refine (Finset.sum_le_card_nsmul _ _ r fun i _ => hr _ _).trans (le_of_eq ?_)
    simp
  rw [e, div_mul_eq_mul_div, div_eq_inv_mul]
  gcongr

/-- The barycenter value of an affine function is at most the value at some vertex. -/
theorem exists_apply_barycenterOf_le (hf : IsAffineMap ℝ f) {n : ℕ} (v : Fin (n + 1) → E) :
    ∃ p, f (barycenterOf v) ≤ f (v p) := by
  obtain ⟨p, hp⟩ := Finite.exists_max fun i => f (v i)
  refine ⟨p, ?_⟩
  rw [apply_barycenterOf hf, ← Finset.mul_sum]
  have h := Finset.sum_le_card_nsmul Finset.univ (fun i => f (v i)) _ fun i _ => hp i
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h

/-- All vertices of the subdivision lie, for every affine function, below some original vertex. -/
theorem tupleSubdivide_le (hf : IsAffineMap ℝ f) (n : ℕ) (v : Fin (n + 1) → E) :
    tupleSubdivide E n (Finsupp.single v 1) ∈
      Finsupp.supported ℤ ℤ {w | ∀ j, ∃ p, f (w j) ≤ f (v p)} := by
  induction n with
  | zero => exact Finsupp.single_mem_supported ℤ _ fun j => ⟨j, le_rfl⟩
  | succ n ih =>
    rw [tupleSubdivide_single]
    refine map_mem_of_mem_supported (S := {w | ∀ j, ∃ p, f (w j) ≤ f (v p)}) _ (fun w hw => ?_) ?_
    · rw [tupleCone_single]
      refine Finsupp.single_mem_supported ℤ _ fun j => ?_
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa using exists_apply_barycenterOf_le hf v
      · simpa using hw j
    · rw [tupleBoundary_single, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Finsupp.supported_mono ?_ (ih (v ∘ i.succAbove)))
      exact fun w hw j => (hw j).imp' i.succAbove fun _ h => h

/-- Subdivision multiplies the oscillation of an affine function over the vertices of an `n`-simplex
by at most `n / (n + 1)`. -/
theorem tupleSubdivide_mesh (hf : IsAffineMap ℝ f) (n : ℕ) (v : Fin (n + 1) → E) {r : ℝ}
    (hr : ∀ i j, f (v i) - f (v j) ≤ r) :
    tupleSubdivide E n (Finsupp.single v 1) ∈
      Finsupp.supported ℤ ℤ {w | ∀ i j, f (w i) - f (w j) ≤ (n : ℝ) / (n + 1) * r} := by
  have hr0 : 0 ≤ r := by simpa using hr 0 0
  induction n with
  | zero =>
    refine Finsupp.single_mem_supported ℤ _ fun i j => ?_
    have e : i = j := Subsingleton.elim (α := Fin 1) i j
    simp [e]
  | succ n ih =>
    have hfac : (n : ℝ) / (n + 1) * r ≤ ((n : ℝ) + 1) / (n + 2) * r := by
      refine mul_le_mul_of_nonneg_right ?_ hr0
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [tupleSubdivide_single]
    refine map_mem_of_mem_supported (S := {w | ∀ j, ∃ p, f (w j) ≤ f (v p)} ∩
      {w | ∀ j, ∃ p, -f (w j) ≤ -f (v p)} ∩
      {w | ∀ i j, f (w i) - f (w j) ≤ (n : ℝ) / (n + 1) * r}) _ (fun w hw => ?_) ?_
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hw
      rw [tupleCone_single]
      refine Finsupp.single_mem_supported ℤ _ fun i j => ?_
      have e : ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) + 1) * r = ((n : ℝ) + 1) / (n + 2) * r := by
        push_cast
        ring
      rw [e]
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp only [sub_self]
        positivity
      · obtain ⟨p, hp⟩ := h2 j
        have := apply_barycenterOf_sub_le hf v hr p
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith
      · obtain ⟨p, hp⟩ := h1 i
        have := apply_barycenterOf_sub_le hf.fun_neg v (r := r)
          (fun i j => by linarith [hr j i]) p
        simp only [Fin.cons_zero, Fin.cons_succ]
        linarith
      · simpa using (h3 i j).trans hfac
    · rw [tupleBoundary_single, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [Finsupp.supported_inter, Finsupp.supported_inter]
      refine ⟨⟨Finsupp.supported_mono ?_ (tupleSubdivide_le hf n (v ∘ i.succAbove)),
        Finsupp.supported_mono ?_ (tupleSubdivide_le hf.fun_neg n (v ∘ i.succAbove))⟩,
        ih (v ∘ i.succAbove) fun _ _ => hr _ _⟩
      · exact fun w hw j => (hw j).imp' i.succAbove fun _ h => h
      · exact fun w hw j => (hw j).imp' i.succAbove fun _ h => h

/-- The oscillation over the simplices of an iterated subdivision decays geometrically. -/
theorem tupleSubdivide_pow_mesh (hf : IsAffineMap ℝ f) (n : ℕ) (v : Fin (n + 1) → E) {r : ℝ}
    (hr : ∀ i j, f (v i) - f (v j) ≤ r) (k : ℕ) :
    (tupleSubdivide E n ^ k) (Finsupp.single v 1) ∈
      Finsupp.supported ℤ ℤ {w | ∀ i j, f (w i) - f (w j) ≤ ((n : ℝ) / (n + 1)) ^ k * r} := by
  induction k with
  | zero => exact Finsupp.single_mem_supported ℤ _ fun i j => by simpa using hr i j
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_assoc]
    exact map_mem_of_mem_supported _ (fun w hw => tupleSubdivide_mesh hf n w hw) ih

end Mesh

/-! ### Small chains -/

/-- The inclusion of a subset. -/
def incl (A : Set X) : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Chains of a subset inject into the chains of the whole space. -/
theorem push_incl_injective (n : ℕ) (A : Set X) : Function.Injective (push n (incl A)) := by
  refine Finsupp.mapDomain_injective fun σ τ h => ?_
  ext t
  exact congrArg (fun ρ : C(Simplex n, X) => ρ t) h

/-- The chains coming from a subset are those all of whose simplices lie in it. -/
theorem mem_range_push_incl {n : ℕ} {A : Set X} {c : Chain n X} :
    c ∈ LinearMap.range (push n (incl A)) ↔ c ∈ Finsupp.supported ℤ ℤ {σ | ∀ t, σ t ∈ A} := by
  constructor
  · rintro ⟨a, rfl⟩
    refine map_mem_of_mem_supported (S := univ) _ (fun σ _ => ?_) (by simp)
    rw [push_single]
    exact Finsupp.single_mem_supported ℤ _ fun t => (σ t).2
  · intro hc
    refine map_mem_of_mem_supported LinearMap.id (fun σ hσ => ?_) hc
    let τ : C(Simplex n, A) := ⟨fun t => ⟨σ t, hσ t⟩, σ.continuous.subtype_mk _⟩
    exact ⟨Finsupp.single τ 1, push_single n (incl A) τ 1⟩

/-- Iterated singular subdivision extends the iterated subdivision of affine simplices. -/
theorem subdivide_pow_realize (n m k : ℕ) (c : TupleChain n (Simplex m)) :
    (subdivide n _ ^ k) (realize n m c) = realize n m ((tupleSubdivide _ n ^ k) c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih,
      subdivide_realize]

/-- Iterated subdivision is natural. -/
theorem push_subdivide_pow (n k : ℕ) (f : C(X, Y)) (c : Chain n X) :
    push n f ((subdivide n X ^ k) c) = (subdivide n Y ^ k) (push n f c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih,
      push_subdivide]

/-- Points of an affine simplex have coordinates close to those of its first vertex if the vertices
are close to each other. -/
theorem abs_weights_sub_le {n m : ℕ} (w : Fin (n + 1) → Simplex m) {ε : ℝ} (k : Fin (m + 1))
    (h : ∀ i j, (w i).weights k - (w j).weights k ≤ ε) (t : Simplex n) :
    |(StdSimplex.affineMapMk w t).weights k - (w 0).weights k| ≤ ε := by
  have e : (StdSimplex.affineMapMk w t).weights k - (w 0).weights k =
      ∑ i, t.weights i * ((w i).weights k - (w 0).weights k) := by
    simp only [weights_affineMapMk, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      StdSimplex.total_of_fintype, one_mul]
  rw [e]
  calc |∑ i, t.weights i * ((w i).weights k - (w 0).weights k)|
      ≤ ∑ i, |t.weights i * ((w i).weights k - (w 0).weights k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, t.weights i * ε := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.weights_nonneg i)]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [h 0 i], h i 0⟩)
          (t.weights_nonneg i)
    _ = ε := by rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]

/-- A singular simplex becomes small after finitely many subdivisions. -/
theorem exists_small_simplex {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (n : ℕ) (σ : C(Simplex n, X)) :
    ∃ k, (subdivide n X ^ k) (Finsupp.single σ 1) ∈
      LinearMap.range (push n (incl U)) ⊔ LinearMap.range (push n (incl V)) := by
  let _ : MetricSpace (Simplex n) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).comapMetricSpace _
  have hdist (x y : Simplex n) : dist x y = dist (x.weights : Fin (n + 1) → ℝ) y.weights := rfl
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := univ)
    (c := fun i : Bool => σ ⁻¹' (if i then U else V)) isCompact_univ
    (fun i => by cases i <;> simp [hU.preimage σ.continuous, hV.preimage σ.continuous])
    (fun x _ => by
      have hx : σ x ∈ U ∪ V := hUV ▸ mem_univ _
      rcases hx with hx | hx
      · exact mem_iUnion.mpr ⟨true, by simpa using hx⟩
      · exact mem_iUnion.mpr ⟨false, by simpa using hx⟩)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ
    (show (n : ℝ) / (n + 1) < 1 by rw [div_lt_one (by positivity)]; linarith)
  refine ⟨k, ?_⟩
  rw [single_eq_push, ← push_subdivide_pow, subdivide_pow_realize]
  have hmesh : (tupleSubdivide _ n ^ k) (Finsupp.single (vertices n) 1) ∈ Finsupp.supported ℤ ℤ
      {w : Fin (n + 1) → Simplex n | ∀ l i j, (w i).weights l - (w j).weights l ≤
        ((n : ℝ) / (n + 1)) ^ k} := by
    rw [Finsupp.mem_supported]
    intro w hw l
    have hl : IsAffineMap ℝ fun x : Simplex n => x.weights l :=
      (IsAffineMap.linearMap (Finsupp.lapply (R := ℝ) l)).comp (StdSimplex.isAffineMap_weights ℝ _)
    have h := (Finsupp.mem_supported ℤ _).mp (tupleSubdivide_pow_mesh hl n (vertices n) (r := 1)
      (fun i j => by linarith [(vertices n i).weights_apply_le_one l,
        (vertices n j).weights_nonneg l]) k) hw
    simpa using h
  refine map_mem_of_mem_supported ((push n σ).comp (realize n n)) (fun w hw => ?_) hmesh
  rw [LinearMap.comp_apply, realize_single, push_single]
  obtain ⟨i, hi⟩ := hball (w 0) (mem_univ _)
  have hmem (t : Simplex n) : σ (affineSimplex w t) ∈ (if i then U else V) := by
    refine hi ?_
    rw [Metric.mem_ball, hdist]
    refine lt_of_le_of_lt ((dist_pi_le_iff (by positivity)).mpr fun l => ?_) hk
    rw [Real.dist_eq]
    exact abs_weights_sub_le w l (hw l) t
  cases i
  · exact Submodule.mem_sup_right (mem_range_push_incl.mpr
      (Finsupp.single_mem_supported ℤ _ (by simpa using hmem)))
  · exact Submodule.mem_sup_left (mem_range_push_incl.mpr
      (Finsupp.single_mem_supported ℤ _ (by simpa using hmem)))

/-- **Small chains.** If two open sets cover `X`, every singular chain becomes, after finitely many
barycentric subdivisions, the sum of a chain in the first set and a chain in the second set. -/
theorem exists_small {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ)
    (c : Chain n X) :
    ∃ k, ∃ a : Chain n U, ∃ b : Chain n V,
      push n (incl U) a + push n (incl V) b = (subdivide n X ^ k) c := by
  let S := LinearMap.range (push n (incl U)) ⊔ LinearMap.range (push n (incl V))
  have hS (l : ℕ) {x : Chain n X} (hx : x ∈ S) : (subdivide n X ^ l) x ∈ S := by
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, ← push_subdivide_pow, ← push_subdivide_pow]
    exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  have h : ∃ k, (subdivide n X ^ k) c ∈ S := by
    induction c using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      refine ⟨k + l, ?_⟩
      rw [map_add]
      refine Submodule.add_mem _ ?_ ?_
      · rw [pow_add, pow_mul_comm, mul_apply_eq_comp]
        exact hS l hk
      · rw [pow_add, mul_apply_eq_comp]
        exact hS k hl
    | single σ m =>
      obtain ⟨k, hk⟩ := exists_small_simplex hU hV hUV n σ
      refine ⟨k, ?_⟩
      have e : Finsupp.single σ m = m • Finsupp.single σ (1 : ℤ) := by simp
      rw [e, map_smul]
      exact Submodule.smul_mem _ _ hk
  obtain ⟨k, hk⟩ := h
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hk
  exact ⟨k, a, b, hab⟩

end GaussLinking
