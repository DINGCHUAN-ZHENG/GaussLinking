/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GaussLinking.SmallChains

/-!
# The Mayer-Vietoris connecting homomorphism

Let `X` be covered by two open sets `U` and `V`. For every `n` we construct the connecting
homomorphism `connecting : H (n + 2) X →+ H (n + 1) (U ∩ V)` of the Mayer-Vietoris sequence for
Mathlib's integral singular homology. It is pinned down by the usual recipe, recorded in the
relation `IsConnectingPair`: if a cycle is homologous to `a + b` with `a` in `U` and `b` in `V`,
then its image is the class of the boundary of `a`.

Only the part of the exact sequence needed later is proved: the connecting homomorphism is an
isomorphism when `U` and `V` are contractible (`connectingEquiv`), and it changes sign under a map
that exchanges the two open sets (`connecting_swap`).
-/

@[expose] public section
noncomputable section

open Set

namespace GaussLinking

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The restriction of a continuous map to a subset of the source and a subset of the target. -/
def restrictMap (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) : C(A, B) :=
  ⟨h.restrict, f.continuous.restrict h⟩

/-- A restricted map, followed by the inclusion of its target. -/
theorem incl_comp_restrictMap (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) :
    (incl B).comp (restrictMap f h) = f.comp (incl A) := rfl

/-- Pushforward along a restricted map, seen in the ambient spaces. -/
theorem push_incl_restrictMap (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B)
    (c : Chain n A) :
    push n (incl B) (push n (restrictMap f h) c) = push n f (push n (incl A) c) := by
  rw [← push_comp, ← push_comp, incl_comp_restrictMap]

/-- The inclusion of a subset in a larger subset. -/
def inclOfSubset {A B : Set X} (h : A ⊆ B) : C(A, B) :=
  restrictMap (ContinuousMap.id X) fun _ hx => h hx

/-- Pushforward along the inclusion of nested subsets, seen in the ambient space. -/
theorem push_incl_inclOfSubset {A B : Set X} (h : A ⊆ B) (c : Chain n A) :
    push n (incl B) (push n (inclOfSubset h) c) = push n (incl A) c :=
  (push_comp n (incl B) (inclOfSubset h) c).symm

/-- Iterated subdivision is a chain map. -/
theorem boundary_subdivide_pow (k : ℕ) (c : Chain (n + 1) X) :
    boundary n X ((subdivide (n + 1) X ^ k) c) = (subdivide n X ^ k) (boundary n X c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      boundary_subdivide, ih]

/-- A cycle is homologous to each of its iterated subdivisions. -/
theorem exists_boundary_sub_subdivide_pow (k : ℕ) (c : Chain (n + 1) X) (hc : boundary n X c = 0) :
    ∃ w, boundary (n + 1) X w = c - (subdivide (n + 1) X ^ k) c := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    have h := boundary_subdivideHomotopy n ((subdivide (n + 1) X ^ k) c)
    rw [boundary_subdivide_pow, hc, map_zero, map_zero, add_zero] at h
    refine ⟨w + subdivideHomotopy (n + 1) X ((subdivide (n + 1) X ^ k) c), ?_⟩
    rw [map_add, hw, h, pow_succ', mul_apply_eq_comp]
    abel

/-- A chain which lies both in `U` and in `V` comes from `U ∩ V`. -/
theorem exists_push_inter {U V : Set X} (x : Chain n U) (y : Chain n V)
    (h : push n (incl U) x = push n (incl V) y) :
    ∃ c : Chain n (U ∩ V : Set X), push n (incl (U ∩ V)) c = push n (incl U) x := by
  have hx := mem_range_push_incl.mp (LinearMap.mem_range_self (push n (incl U)) x)
  have hy := mem_range_push_incl.mp (LinearMap.mem_range_self (push n (incl V)) y)
  rw [← h] at hy
  refine mem_range_push_incl.mpr ?_
  have e : {σ : C(Simplex n, X) | ∀ t, σ t ∈ U ∩ V} =
      {σ | ∀ t, σ t ∈ U} ∩ {σ | ∀ t, σ t ∈ V} := by
    ext σ
    exact forall_and
  rw [e, Finsupp.supported_inter]
  exact ⟨hx, hy⟩

/-- The recipe for the connecting homomorphism. The cycle `z` of `X` is homologous to the sum of a
chain `a` in `U` and a chain `b` in `V`, and `c` is the boundary of `a`, seen in `U ∩ V`. -/
def IsConnectingPair (U V : Set X) (z : SingularCycle (n + 1) X)
    (c : SingularCycle n (U ∩ V : Set X)) : Prop :=
  ∃ a : Chain (n + 2) U, ∃ b : Chain (n + 2) V,
    (∃ w, boundary (n + 2) X w = z.1 - (push (n + 2) (incl U) a + push (n + 2) (incl V) b)) ∧
      push (n + 1) (incl (U ∩ V)) c.1 = push (n + 1) (incl U) (boundary (n + 1) U a)

namespace IsConnectingPair

variable {U V : Set X}

/-- Partners can be added. -/
theorem add {z z' : SingularCycle (n + 1) X} {c c' : SingularCycle n (U ∩ V : Set X)}
    (h : IsConnectingPair U V z c) (h' : IsConnectingPair U V z' c') :
    IsConnectingPair U V (z + z') (c + c') := by
  obtain ⟨a, b, ⟨w, hw⟩, hc⟩ := h
  obtain ⟨a', b', ⟨w', hw'⟩, hc'⟩ := h'
  refine ⟨a + a', b + b', ⟨w + w', ?_⟩, ?_⟩
  · simp only [map_add, hw, hw', Submodule.coe_add]
    abel
  · simp only [map_add, hc, hc', Submodule.coe_add]

/-- Partners can be negated. -/
theorem neg {z : SingularCycle (n + 1) X} {c : SingularCycle n (U ∩ V : Set X)}
    (h : IsConnectingPair U V z c) : IsConnectingPair U V (-z) (-c) := by
  obtain ⟨a, b, ⟨w, hw⟩, hc⟩ := h
  refine ⟨-a, -b, ⟨-w, ?_⟩, ?_⟩
  · simp only [map_neg, hw, Submodule.coe_neg]
    abel
  · simp only [map_neg, hc, Submodule.coe_neg]

/-- The chain `b` in `V` has the opposite boundary. -/
theorem push_boundary_right {z : SingularCycle (n + 1) X} {c : SingularCycle n (U ∩ V : Set X)}
    {a : Chain (n + 2) U} {b : Chain (n + 2) V} {w : Chain (n + 3) X}
    (hw : boundary (n + 2) X w =
      z.1 - (push (n + 2) (incl U) a + push (n + 2) (incl V) b))
    (hc : push (n + 1) (incl (U ∩ V)) c.1 = push (n + 1) (incl U) (boundary (n + 1) U a)) :
    push (n + 1) (incl V) (boundary (n + 1) V b) = -push (n + 1) (incl (U ∩ V)) c.1 := by
  have h := congrArg (boundary (n + 1) X) hw
  rw [boundary_boundary, map_sub, z.2, map_add, push_boundary, push_boundary, ← hc, zero_sub,
    eq_comm, neg_eq_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Every cycle of `X` has a partner. -/
theorem exists_right (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (z : SingularCycle (n + 1) X) : ∃ c, IsConnectingPair U V z c := by
  obtain ⟨k, a, b, hab⟩ := exists_small hU hV hUV (n + 2) z.1
  have h : push (n + 1) (incl U) (boundary (n + 1) U a) =
      push (n + 1) (incl V) (boundary (n + 1) V (-b)) := by
    have h := congrArg (boundary (n + 1) X) hab
    rw [map_add, push_boundary, push_boundary, boundary_subdivide_pow, z.2, map_zero] at h
    rw [map_neg, map_neg]
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨c, hc⟩ := exists_push_inter _ _ h
  refine ⟨⟨c, ?_⟩, a, b, ?_, hc⟩
  · apply push_incl_injective
    rw [← push_boundary, hc, push_boundary, boundary_boundary]
    simp
  · rw [hab]
    exact exists_boundary_sub_subdivide_pow k z.1 z.2

/-- The partner of a boundary is a boundary. -/
theorem boundary_of_boundary (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {z : SingularCycle (n + 1) X} {c : SingularCycle n (U ∩ V : Set X)}
    (h : IsConnectingPair U V z c) (hz : ∃ w, boundary (n + 2) X w = z.1) :
    homologyClass n _ c = 0 := by
  obtain ⟨a, b, ⟨w, hw⟩, hc⟩ := h
  obtain ⟨w₀, hw₀⟩ := hz
  obtain ⟨k, a', b', hab⟩ := exists_small hU hV hUV (n + 3) (w₀ - w)
  have h1 : push (n + 2) (incl U) ((subdivide (n + 2) U ^ k) a - boundary (n + 2) U a') =
      push (n + 2) (incl V) (boundary (n + 2) V b' - (subdivide (n + 2) V ^ k) b) := by
    have h := congrArg (boundary (n + 2) X) hab
    rw [boundary_subdivide_pow, map_sub (boundary (n + 2) X), hw₀, hw, sub_sub_cancel, map_add,
      map_add, push_boundary, push_boundary] at h
    rw [map_sub, map_sub, push_subdivide_pow, push_subdivide_pow, sub_eq_sub_iff_add_eq_add, ← h]
    abel
  obtain ⟨e, he⟩ := exists_push_inter _ _ h1
  have h2 : boundary (n + 1) _ e = (subdivide (n + 1) _ ^ k) c.1 := by
    apply push_incl_injective
    rw [← push_boundary, he, push_boundary, map_sub, boundary_boundary, sub_zero,
      boundary_subdivide_pow, push_subdivide_pow, ← hc, push_subdivide_pow]
  obtain ⟨w', hw'⟩ := exists_boundary_sub_subdivide_pow k c.1 c.2
  refine (homologyClass_eq_zero_iff n c).mpr ⟨w' + e, ?_⟩
  rw [map_add, hw', h2, sub_add_cancel]

/-- A map exchanging the two open sets changes the sign of the partner. -/
theorem swap {U' V' : Set Y} {z : SingularCycle (n + 1) X} {c : SingularCycle n (U ∩ V : Set X)}
    (h : IsConnectingPair U V z c) (f : C(X, Y)) (hfU : MapsTo f U V') (hfV : MapsTo f V U')
    (hf : MapsTo f (U ∩ V) (U' ∩ V')) :
    IsConnectingPair U' V' (pushCycle (n + 1) f z) (-pushCycle n (restrictMap f hf) c) := by
  obtain ⟨a, b, ⟨w, hw⟩, hc⟩ := h
  refine ⟨push _ (restrictMap f hfV) b, push _ (restrictMap f hfU) a, ⟨push _ f w, ?_⟩, ?_⟩
  · rw [push_boundary, hw, push_incl_restrictMap, push_incl_restrictMap, pushCycle_val]
    simp only [map_sub, map_add]
    abel
  · rw [push_boundary, push_incl_restrictMap, push_boundary_right hw hc, Submodule.coe_neg,
      pushCycle_val, map_neg, map_neg, push_incl_restrictMap]

end IsConnectingPair

/-! ### The connecting homomorphism -/

variable {U V : Set X}

/-- The connecting homomorphism of the Mayer-Vietoris sequence of an open cover, in degrees at least
two. -/
def connecting (n : ℕ) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) :
    H (n + 2) X →+ H (n + 1) (U ∩ V : Set X) :=
  homologyLift (n + 1)
    (AddMonoidHom.mk'
      (fun z => homologyClass n _ (IsConnectingPair.exists_right hU hV hUV z).choose)
      fun z z' => by
        have h := ((IsConnectingPair.exists_right hU hV hUV (z + z')).choose_spec.add
          (((IsConnectingPair.exists_right hU hV hUV z).choose_spec.add
            (IsConnectingPair.exists_right hU hV hUV z').choose_spec).neg)).boundary_of_boundary
              hU hV hUV ⟨0, by simp⟩
        rw [← map_add]
        rw [map_add, map_neg, add_neg_eq_zero] at h
        exact h)
    fun z hz =>
      (IsConnectingPair.exists_right hU hV hUV z).choose_spec.boundary_of_boundary hU hV hUV hz

/-- The connecting homomorphism is computed by any decomposition as in `IsConnectingPair`. -/
theorem IsConnectingPair.connecting_eq (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {z : SingularCycle (n + 1) X} {c : SingularCycle n (U ∩ V : Set X)}
    (h : IsConnectingPair U V z c) :
    connecting n hU hV hUV (homologyClass (n + 1) X z) = homologyClass n _ c := by
  have h' := ((IsConnectingPair.exists_right hU hV hUV z).choose_spec.add
    h.neg).boundary_of_boundary hU hV hUV ⟨0, by simp⟩
  rw [map_add, map_neg, add_neg_eq_zero] at h'
  exact (homologyLift_homologyClass _ _ _ _).trans h'

/-- The connecting homomorphism anticommutes with a map that exchanges the two open sets. -/
theorem connecting_swap {U' V' : Set Y} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hU' : IsOpen U') (hV' : IsOpen V') (hUV' : U' ∪ V' = univ) (f : C(X, Y))
    (hfU : MapsTo f U V') (hfV : MapsTo f V U') (hf : MapsTo f (U ∩ V) (U' ∩ V'))
    (x : H (n + 2) X) :
    connecting n hU' hV' hUV' (homologyMap (n + 2) f x) =
      -homologyMap (n + 1) (restrictMap f hf) (connecting n hU hV hUV x) := by
  obtain ⟨z, rfl⟩ := exists_homologyClass (n + 1) x
  obtain ⟨c, hc⟩ := IsConnectingPair.exists_right hU hV hUV z
  rw [homologyMap_homologyClass, (hc.swap f hfU hfV hf).connecting_eq, hc.connecting_eq,
    homologyMap_homologyClass, map_neg]

/-- If `U` and `V` are contractible, the connecting homomorphism is injective. -/
theorem connecting_injective [ContractibleSpace U] [ContractibleSpace V] (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) : Function.Injective (connecting n hU hV hUV) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨z, rfl⟩ := exists_homologyClass (n + 1) x
  obtain ⟨c, hzc⟩ := IsConnectingPair.exists_right hU hV hUV z
  rw [hzc.connecting_eq, homologyClass_eq_zero_iff] at hx
  obtain ⟨e, he⟩ := hx
  obtain ⟨a, b, ⟨w, hw⟩, hc⟩ := hzc
  have hb := IsConnectingPair.push_boundary_right hw hc
  obtain ⟨a', ha'⟩ := exists_boundary_eq (n + 1)
    (a - push (n + 2) (inclOfSubset inter_subset_left) e) (by
      apply push_incl_injective
      rw [map_sub, map_sub, push_boundary, push_incl_inclOfSubset, he, hc, sub_self, map_zero])
  obtain ⟨b', hb'⟩ := exists_boundary_eq (n + 1)
    (b + push (n + 2) (inclOfSubset inter_subset_right) e) (by
      apply push_incl_injective
      rw [map_add, map_add, push_boundary, push_incl_inclOfSubset, he, hb, neg_add_cancel,
        map_zero])
  refine (homologyClass_eq_zero_iff (n + 1) z).mpr
    ⟨w + push (n + 3) (incl U) a' + push (n + 3) (incl V) b', ?_⟩
  rw [map_add, map_add, push_boundary, push_boundary, ha', hb', hw, map_sub, map_add,
    push_incl_inclOfSubset, push_incl_inclOfSubset]
  abel

/-- If `U` and `V` are contractible, the connecting homomorphism is surjective. -/
theorem connecting_surjective [ContractibleSpace U] [ContractibleSpace V] (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) : Function.Surjective (connecting n hU hV hUV) := by
  intro y
  obtain ⟨c, rfl⟩ := exists_homologyClass n y
  obtain ⟨a, ha⟩ := exists_boundary_eq n
    (push (n + 1) (inclOfSubset (inter_subset_left (t := V))) c.1)
    (by rw [push_boundary, c.2, map_zero])
  obtain ⟨b, hb⟩ := exists_boundary_eq n
    (push (n + 1) (inclOfSubset (inter_subset_right (s := U))) c.1)
    (by rw [push_boundary, c.2, map_zero])
  let z : SingularCycle (n + 1) X := ⟨push (n + 2) (incl U) a + push (n + 2) (incl V) (-b), by
    rw [LinearMap.mem_ker, map_add, push_boundary, push_boundary, map_neg, map_neg, ha, hb,
      push_incl_inclOfSubset, push_incl_inclOfSubset, add_neg_cancel]⟩
  refine ⟨homologyClass (n + 1) X z, IsConnectingPair.connecting_eq hU hV hUV ⟨a, -b, ⟨0, ?_⟩, ?_⟩⟩
  · rw [map_zero, sub_self]
  · rw [ha, push_incl_inclOfSubset]

/-- **Mayer-Vietoris for two contractible open sets.** If `X` is covered by two contractible open
sets `U` and `V`, the homology of `X` in degree `n + 2` is that of `U ∩ V` in degree `n + 1`. -/
def connectingEquiv (n : ℕ) [ContractibleSpace U] [ContractibleSpace V] (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) : H (n + 2) X ≃+ H (n + 1) (U ∩ V : Set X) :=
  AddEquiv.ofBijective (connecting n hU hV hUV)
    ⟨connecting_injective hU hV hUV, connecting_surjective hU hV hUV⟩

end GaussLinking
