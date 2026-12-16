/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import GaussLinking.Sphere
public import GaussLinking.Torus
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The linking number of two disjoint loops

Let `a` and `b` be continuous loops in Euclidean three-space, parametrized by `UnitAddCircle`, with
disjoint images. Neither loop has to be embedded or smooth. The Gauss map sends `(u, v)` to the unit
vector from `b v` to `a u`, and the linking number is the integer by which it carries the class of
the torus to the generator of the second homology of the sphere. To keep the statements short, the
linking number of two loops that meet is defined to be `0`; this value has no meaning.

The file proves

* invariance under homotopies of the pair `(a u, b v)` through pairs of distinct points, in
  particular under link homotopy (`linkingNumber_eq_of_homotopy`), where each loop may cross itself,
  and under isotopies of the ambient space (`linkingNumber_comp_eq_of_isotopy`);
* that for a fixed loop `b` the linking number is the restriction to loops of a homomorphism
  `linkingHom b` on the first homology of the complement of `b`, and that it is therefore additive
  when a loop is made up of two loops (`linkingNumber_of_halves`);
* symmetry, the effect of reparametrization, the sign change under reflections, and the behaviour
  under translations and scalings;
* vanishing when one loop is constant, lies in a convex set that the other loop misses, or can be
  translated to infinity without meeting the other loop.
-/

@[expose] public section
noncomputable section

open Set
open scoped unitInterval

namespace GaussLinking

/-! ### Definition -/

/-- The Gauss map of two loops with disjoint images, `(u, v) ↦ (a u - b v) / ‖a u - b v‖`. -/
def gaussMap (a b : C(UnitAddCircle, Space)) (h : ∀ u v, a u ≠ b v) : C(Torus, UnitSphere) :=
  toUnitSphere.comp ⟨fun p => ⟨a p.1 - b p.2, sub_ne_zero.mpr (h _ _)⟩, by fun_prop⟩

/-- The Gauss map in coordinates. -/
theorem gaussMap_val (a b : C(UnitAddCircle, Space)) (h : ∀ u v, a u ≠ b v) (p : Torus) :
    (gaussMap a b h p).1 = ‖a p.1 - b p.2‖⁻¹ • (a p.1 - b p.2) := rfl

open Classical in
/-- The linking number of two continuous loops in three-space with disjoint images: the degree of
the Gauss map, that is, the image of the class of the torus in `H₂(S²) ≃ ℤ`. If the loops meet, the
Gauss map is not defined and the value is set to `0`.

**Sign.** With the generator of `H₂(S²)` chosen in `sphereEquiv` the value is the negative of the
linking number that is computed from signed crossings, from the intersection with an oriented
surface bounded by `b` (right-hand rule) or from the classical Gauss integral. These comparisons are
not formalized. The usual sign is that of the opposite map `(u, v) ↦ (b v - a u) / ‖b v - a u‖`, see
`sphereEquiv_opposite_gaussMap`. -/
def linkingNumber (a b : C(UnitAddCircle, Space)) : ℤ :=
  if h : ∀ u v, a u ≠ b v then sphereEquiv (homologyMap 2 (gaussMap a b h) torusClass) else 0

variable {a a' b b' : C(UnitAddCircle, Space)}

/-- The linking number of disjoint loops is the degree of their Gauss map. -/
theorem linkingNumber_eq (h : ∀ u v, a u ≠ b v) :
    linkingNumber a b = sphereEquiv (homologyMap 2 (gaussMap a b h) torusClass) :=
  dite_eq_left h

/-- The value assigned to loops that meet. -/
theorem linkingNumber_of_not (h : ¬∀ u v, a u ≠ b v) : linkingNumber a b = 0 :=
  dite_eq_right h

/-- A loop meets itself, so the convention for loops that meet applies. This is not a framing
number. -/
@[simp]
theorem linkingNumber_self (a : C(UnitAddCircle, Space)) : linkingNumber a a = 0 :=
  linkingNumber_of_not fun h => h 0 0 rfl

/-- The unit vector in the opposite direction, `(u, v) ↦ (b v - a u) / ‖b v - a u‖`, has the
opposite degree. This is the usual sign of the linking number, see `linkingNumber`. -/
theorem sphereEquiv_opposite_gaussMap (h : ∀ u v, a u ≠ b v) (G : C(Torus, UnitSphere))
    (hG : ∀ u v, (G (u, v)).1 = ‖b v - a u‖⁻¹ • (b v - a u)) :
    sphereEquiv (homologyMap 2 G torusClass) = -linkingNumber a b := by
  have e : G = antipode.comp (gaussMap a b h) := by
    ext p : 1
    apply Subtype.ext
    refine (hG p.1 p.2).trans ?_
    change _ = -(‖a p.1 - b p.2‖⁻¹ • (a p.1 - b p.2))
    rw [norm_sub_rev, ← smul_neg, neg_sub]
  rw [e, homologyMap_comp, homologyMap_antipode, map_neg, linkingNumber_eq h]

/-! ### Homotopy invariance -/

/-- The linking number only depends on the homotopy class of the map `(u, v) ↦ (a u, b v)` among
maps from the torus to pairs of distinct points of three-space. The intermediate maps need not be
products of two loops. -/
theorem linkingNumber_eq_of_pair_homotopy (F : C(I × Torus, Space × Space))
    (hF : ∀ p, (F p).1 ≠ (F p).2) (h0 : ∀ u v, F (0, u, v) = (a u, b v))
    (h1 : ∀ u v, F (1, u, v) = (a' u, b' v)) : linkingNumber a b = linkingNumber a' b' := by
  have h (u v) : a u ≠ b v := by simpa [h0] using hF (0, u, v)
  have h' (u v) : a' u ≠ b' v := by simpa [h1] using hF (1, u, v)
  have e : (gaussMap a b h).Homotopic (gaussMap a' b' h') :=
    ⟨{ toFun := fun p => toUnitSphere ⟨(F p).1 - (F p).2, sub_ne_zero.mpr (hF p)⟩
       continuous_toFun := toUnitSphere.continuous.comp (by fun_prop)
       map_zero_left := fun p => congrArg toUnitSphere (Subtype.ext (by simp [h0]))
       map_one_left := fun p => congrArg toUnitSphere (Subtype.ext (by simp [h1])) }⟩
  rw [linkingNumber_eq h, linkingNumber_eq h', homologyMap_congr 2 e]

/-- **Link homotopy invariance.** The linking number does not change when the two loops move
continuously without meeting each other. During the motion each loop may cross itself. -/
theorem linkingNumber_eq_of_homotopy (A : a.Homotopy a') (B : b.Homotopy b')
    (h : ∀ t u v, A (t, u) ≠ B (t, v)) : linkingNumber a b = linkingNumber a' b' :=
  linkingNumber_eq_of_pair_homotopy ⟨fun p => (A (p.1, p.2.1), B (p.1, p.2.2)), by fun_prop⟩
    (fun p => h p.1 p.2.1 p.2.2) (fun u v => by simp) (fun u v => by simp)

/-- The same invariance for loops in any space `X` that is injectively and continuously mapped to
three-space, for instance the complement of a point of the three-sphere. A homotopy of pairs of
distinct points of `X` preserves the linking number of the image loops. -/
theorem linkingNumber_comp_eq_of_pair_homotopy {X : Type*} [TopologicalSpace X] (e : C(X, Space))
    (he : Function.Injective e) (F : C(I × Torus, X × X)) (hF : ∀ p, (F p).1 ≠ (F p).2)
    {α β α' β' : C(UnitAddCircle, X)} (h0 : ∀ u v, F (0, u, v) = (α u, β v))
    (h1 : ∀ u v, F (1, u, v) = (α' u, β' v)) :
    linkingNumber (e.comp α) (e.comp β) = linkingNumber (e.comp α') (e.comp β') :=
  linkingNumber_eq_of_pair_homotopy ((e.prodMap e).comp F) (fun p => he.ne (hF p))
    (fun u v => by simp [h0]) (fun u v => by simp [h1])

/-- **Isotopy invariance.** If `f` and `g` are joined by a continuous family of injective maps to
three-space, then the images of two loops under `f` and under `g` have the same linking number. For
`f = id` this is invariance under ambient isotopies. The loops need not be disjoint. -/
theorem linkingNumber_comp_eq_of_isotopy {X : Type*} [TopologicalSpace X] {f g : C(X, Space)}
    (F : f.Homotopy g) (hF : ∀ t, Function.Injective fun x => F (t, x))
    (α β : C(UnitAddCircle, X)) :
    linkingNumber (f.comp α) (f.comp β) = linkingNumber (g.comp α) (g.comp β) := by
  have hf : Function.Injective f := by simpa using hF 0
  have hg : Function.Injective g := by simpa using hF 1
  by_cases h : ∀ u v, α u ≠ β v
  · exact linkingNumber_eq_of_pair_homotopy
      ⟨fun p => (F (p.1, α p.2.1), F (p.1, β p.2.2)), by fun_prop⟩
      (fun p => (hF p.1).ne (h p.2.1 p.2.2)) (fun u v => by simp) (fun u v => by simp)
  · rw [linkingNumber_of_not fun h' => h fun u v e => h' u v (congrArg f e),
      linkingNumber_of_not fun h' => h fun u v e => h' u v (congrArg g e)]

/-! ### The homomorphism on the first homology of the complement -/

/-- The unit vector from the point `b v` to the point `x` of the complement of the loop `b`. -/
def complementGaussMap (b : C(UnitAddCircle, Space)) :
    C(((range b)ᶜ : Set Space) × UnitAddCircle, UnitSphere) :=
  toUnitSphere.comp ⟨fun p => ⟨p.1.1 - b p.2, sub_ne_zero.mpr fun e => p.1.2 ⟨p.2, e.symm⟩⟩,
    by fun_prop⟩

/-- The homomorphism `H₁(ℝ³ \ b) → ℤ` defined by a loop `b`. No regularity of `b` is assumed. -/
def linkingHom (b : C(UnitAddCircle, Space)) : H 1 ((range b)ᶜ : Set Space) →+ ℤ :=
  (sphereEquiv.toAddMonoidHom.comp (homologyMap 2 (complementGaussMap b))).comp (crossCircle _)

/-- A loop that misses `b`, as a loop in the complement of `b`. -/
def loopInComplement (a b : C(UnitAddCircle, Space)) (h : ∀ u v, a u ≠ b v) :
    C(UnitAddCircle, ((range b)ᶜ : Set Space)) :=
  ⟨fun u => ⟨a u, by rintro ⟨v, hv⟩; exact h u v hv.symm⟩, by fun_prop⟩

/-- **The linking number with a fixed loop factors through homology.** The linking number of `a` and
`b` is the value of `linkingHom b` at the homology class of `a` in the complement of `b`. -/
theorem linkingHom_loopInComplement (a b : C(UnitAddCircle, Space)) (h : ∀ u v, a u ≠ b v) :
    linkingHom b (homologyMap 1 (loopInComplement a b h) circleClass) = linkingNumber a b := by
  change sphereEquiv (homologyMap 2 (complementGaussMap b) (crossCircle _ _)) = _
  rw [← homologyMap_crossCircle, crossCircle_circleClass, ← homologyMap_comp, linkingNumber_eq h]
  rfl

/-- Loops that are homologous in the complement of `b` have the same linking number with `b`. -/
theorem linkingNumber_eq_of_homologous (h : ∀ u v, a u ≠ b v) (h' : ∀ u v, a' u ≠ b v)
    (e : homologyMap 1 (loopInComplement a b h) circleClass =
      homologyMap 1 (loopInComplement a' b h') circleClass) :
    linkingNumber a b = linkingNumber a' b := by
  rw [← linkingHom_loopInComplement a b h, ← linkingHom_loopInComplement a' b h', e]

/-- **Concatenation.** If a loop `c` that misses `b` runs through `a` during its first half and
through `a'` during its second half, then its linking number with `b` is the sum of those of `a` and
`a'`. -/
theorem linkingNumber_of_halves {c : C(UnitAddCircle, Space)} (hc : ∀ u v, c u ≠ b v)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, c ((t / 2 : ℝ) : UnitAddCircle) = a (t : UnitAddCircle))
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, c (((1 + t) / 2 : ℝ) : UnitAddCircle) = a' (t : UnitAddCircle)) :
    linkingNumber c b = linkingNumber a b + linkingNumber a' b := by
  have ha (u v) : a u ≠ b v := by
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico u
    exact h t (Ico_subset_Icc_self ht) ▸ hc _ v
  have ha' (u v) : a' u ≠ b v := by
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico u
    exact h' t (Ico_subset_Icc_self ht) ▸ hc _ v
  rw [← linkingHom_loopInComplement c b hc, ← linkingHom_loopInComplement a b ha,
    ← linkingHom_loopInComplement a' b ha', ← map_add]
  exact congrArg _ (homologyMap_circleClass_of_halves (fun t ht => Subtype.ext (h t ht))
    fun t ht => Subtype.ext (h' t ht))

/-! ### Vanishing for a first loop that can be contracted -/

/-- The linking number vanishes if the first loop can be contracted in the complement of the
second. -/
theorem linkingNumber_eq_zero_of_nullhomotopic (h : ∀ u v, a u ≠ b v)
    (ha : (loopInComplement a b h).Nullhomotopic) : linkingNumber a b = 0 := by
  rw [← linkingHom_loopInComplement a b h, homologyMap_eq_zero 0 ha, map_zero]

/-- The linking number vanishes if the first loop lies in a convex set that the second loop does not
meet. This covers loops separated by a plane or by a round sphere. -/
theorem linkingNumber_eq_zero_of_convex {K : Set Space} (hK : Convex ℝ K) (ha : ∀ u, a u ∈ K)
    (hb : ∀ v, b v ∉ K) : linkingNumber a b = 0 := by
  have hmem (t : I) (u : UnitAddCircle) : (1 - (t : ℝ)) • a u + (t : ℝ) • a 0 ∈ K :=
    hK (ha u) (ha 0) (by linarith [t.2.2]) t.2.1 (by ring)
  refine linkingNumber_eq_zero_of_nullhomotopic (fun u v e => hb v (e ▸ ha u))
    ⟨⟨a 0, fun ⟨v, hv⟩ => hb v (hv ▸ ha 0)⟩, ⟨{
      toFun := fun p => ⟨(1 - (p.1 : ℝ)) • a p.2 + (p.1 : ℝ) • a 0,
        fun ⟨v, hv⟩ => hb v (hv ▸ hmem p.1 p.2)⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun u => Subtype.ext (by simp [loopInComplement])
      map_one_left := fun u => Subtype.ext (by simp) }⟩⟩

/-- The linking number vanishes if the first loop is constant. -/
@[simp]
theorem linkingNumber_const_left (p : Space) (b : C(UnitAddCircle, Space)) :
    linkingNumber (ContinuousMap.const _ p) b = 0 := by
  by_cases h : ∀ v, b v ≠ p
  · exact linkingNumber_eq_zero_of_convex (convex_singleton p) (fun _ => rfl) h
  · exact linkingNumber_of_not fun h' => h fun v => (h' 0 v).symm

/-! ### Symmetry, reparametrization and reflection -/

/-- **Symmetry.** The linking number does not depend on the order of the two loops. -/
theorem linkingNumber_comm (a b : C(UnitAddCircle, Space)) :
    linkingNumber a b = linkingNumber b a := by
  by_cases h : ∀ u v, a u ≠ b v
  · have h' (v u) : b v ≠ a u := (h u v).symm
    have e := sphereEquiv_opposite_gaussMap h ((gaussMap b a h').comp ContinuousMap.prodSwap)
      fun _ _ => rfl
    rw [homologyMap_comp, homologyMap_swap_torusClass, map_neg, map_neg, ← linkingNumber_eq h',
      neg_inj] at e
    exact e.symm
  · rw [linkingNumber_of_not h, linkingNumber_of_not fun h' => h fun u v => (h' v u).symm]

/-- A self map of the circle that is not surjective can be contracted inside its image. -/
theorem exists_homotopy_const_of_not_surjective {f : C(UnitAddCircle, UnitAddCircle)}
    (hf : ¬Function.Surjective f) :
    ∃ F : f.Homotopy (ContinuousMap.const _ (f 0)), ∀ p, F p ∈ range f := by
  obtain ⟨q, hq⟩ := not_forall.mp hf
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) r
  have he (u) : f u ∈ e.target := fun h => hq ⟨u, h⟩
  let L : C(UnitAddCircle, ℝ) :=
    ⟨fun u => e.symm (f u), e.continuousOn_symm.comp_continuous f.continuous he⟩
  have hL (u) : ((L u : ℝ) : UnitAddCircle) = f u := e.right_inv (he u)
  have hr : (range L).OrdConnected := (isPreconnected_range L.continuous).ordConnected
  refine ⟨{
    toFun := fun p => (((1 - (p.1 : ℝ)) * L p.2 + p.1 * L 0 : ℝ) : UnitAddCircle)
    continuous_toFun := (AddCircle.continuous_mk' 1).comp (by fun_prop)
    map_zero_left := fun u => by simp [hL]
    map_one_left := fun u => by simp [hL] }, fun p => ?_⟩
  have hp : (1 - (p.1 : ℝ)) * L p.2 + p.1 * L 0 ∈ range L :=
    hr.convex ⟨p.2, rfl⟩ ⟨0, rfl⟩ (by linarith [p.1.2.2]) p.1.2.1 (by ring)
  obtain ⟨u, hu⟩ := hp
  exact ⟨u, (hL u).symm.trans (congrArg _ hu)⟩

/-- Precomposition of the first loop with a self map of the circle multiplies the linking number by
the degree of that map. The loops need not be disjoint. -/
theorem linkingNumber_comp_left (a b : C(UnitAddCircle, Space))
    (f : C(UnitAddCircle, UnitAddCircle)) : linkingNumber (a.comp f) b =
      circleEquiv (homologyMap 1 f circleClass) * linkingNumber a b := by
  by_cases h : ∀ u v, a u ≠ b v
  swap
  · rw [linkingNumber_of_not h, mul_zero]
    by_cases hf : Function.Surjective f
    · exact linkingNumber_of_not fun h' => h fun u v => by
        obtain ⟨w, rfl⟩ := hf u
        exact h' w v
    · by_cases h' : ∀ u v, a.comp f u ≠ b v
      · obtain ⟨F, hF⟩ := exists_homotopy_const_of_not_surjective hf
        rw [← linkingNumber_const_left (a (f 0)) b]
        refine linkingNumber_eq_of_pair_homotopy
          ⟨fun p => (a (F (p.1, p.2.1)), b p.2.2), by fun_prop⟩ (fun p => ?_)
          (fun u v => by simp) (fun u v => by simp)
        obtain ⟨w, hw⟩ := hF (p.1, p.2.1)
        change a (F (p.1, p.2.1)) ≠ b p.2.2
        exact hw ▸ h' w p.2.2
      · exact linkingNumber_of_not h'
  obtain ⟨k, hk⟩ := exists_zsmul_circleClass (homologyMap 1 f circleClass)
  have h' (u v) : a.comp f u ≠ b v := h (f u) v
  have e : loopInComplement (a.comp f) b h' = (loopInComplement a b h).comp f := rfl
  rw [← linkingHom_loopInComplement _ _ h', e, homologyMap_comp, ← hk, map_zsmul, map_zsmul,
    map_zsmul, linkingHom_loopInComplement, circleEquiv_circleClass, smul_eq_mul, smul_eq_mul,
    mul_one]

/-- Precomposition of the second loop with a self map of the circle multiplies the linking number by
the degree of that map. The loops need not be disjoint. -/
theorem linkingNumber_comp_right (a b : C(UnitAddCircle, Space))
    (f : C(UnitAddCircle, UnitAddCircle)) : linkingNumber a (b.comp f) =
      circleEquiv (homologyMap 1 f circleClass) * linkingNumber a b := by
  rw [linkingNumber_comm, linkingNumber_comp_left, linkingNumber_comm]

/-- Running `k` times along the first loop multiplies the linking number by `k`. -/
theorem linkingNumber_zsmul_left (a b : C(UnitAddCircle, Space)) (k : ℤ) :
    linkingNumber (a.comp ⟨fun u => k • u, by fun_prop⟩) b = k * linkingNumber a b := by
  rw [linkingNumber_comp_left, homologyMap_zsmul_circleClass, map_zsmul, circleEquiv_circleClass,
    smul_eq_mul, mul_one]

/-- Running `k` times along the second loop multiplies the linking number by `k`. -/
theorem linkingNumber_zsmul_right (a b : C(UnitAddCircle, Space)) (k : ℤ) :
    linkingNumber a (b.comp ⟨fun v => k • v, by fun_prop⟩) = k * linkingNumber a b := by
  rw [linkingNumber_comm, linkingNumber_zsmul_left, linkingNumber_comm]

/-- **Reversal.** Reversing the first loop changes the sign of the linking number. -/
theorem linkingNumber_reverse_left (a b : C(UnitAddCircle, Space)) :
    linkingNumber (a.comp ⟨fun u => -u, by fun_prop⟩) b = -linkingNumber a b := by
  have e : (⟨fun u => -u, by fun_prop⟩ : C(UnitAddCircle, UnitAddCircle)) =
      ⟨fun u => (-1 : ℤ) • u, by fun_prop⟩ := by
    ext u
    simp
  rw [e, linkingNumber_zsmul_left, neg_one_mul]

/-- Reversing the second loop changes the sign of the linking number. -/
theorem linkingNumber_reverse_right (a b : C(UnitAddCircle, Space)) :
    linkingNumber a (b.comp ⟨fun v => -v, by fun_prop⟩) = -linkingNumber a b := by
  rw [linkingNumber_comm, linkingNumber_reverse_left, linkingNumber_comm]

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of three-space. -/
def spaceReflection : C(Space, Space) :=
  ⟨fun x => !₂[x 0, x 1, -x 2], continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)⟩

/-- The reflection of three-space in coordinates. -/
theorem spaceReflection_apply (x : Space) : spaceReflection x = !₂[x 0, x 1, -x 2] := rfl

/-- The reflection of three-space is injective. -/
theorem spaceReflection_injective : Function.Injective spaceReflection := fun x y h => by
  have h' (i : Fin 3) := congrArg (fun z : Space => z i) h
  ext i
  fin_cases i
  · exact h' 0
  · exact h' 1
  · exact neg_injective (h' 2)

/-- **Mirror images.** Reflecting both loops in the horizontal coordinate plane changes the sign of
the linking number. -/
theorem linkingNumber_spaceReflection (a b : C(UnitAddCircle, Space)) :
    linkingNumber (spaceReflection.comp a) (spaceReflection.comp b) = -linkingNumber a b := by
  by_cases h : ∀ u v, a u ≠ b v
  · have h' (u v) : spaceReflection.comp a u ≠ spaceReflection.comp b v :=
      spaceReflection_injective.ne (h u v)
    have e : gaussMap _ _ h' = reflection.comp (gaussMap a b h) := by
      ext p : 1
      apply Subtype.ext
      have hs : spaceReflection (a p.1) - spaceReflection (b p.2) =
          spaceReflection (a p.1 - b p.2) := by
        ext i
        fin_cases i <;> simp [spaceReflection_apply]
        ring
      have hn : ‖spaceReflection (a p.1 - b p.2)‖ = ‖a p.1 - b p.2‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three,
          spaceReflection_apply]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq]
      change ‖spaceReflection (a p.1) - spaceReflection (b p.2)‖⁻¹ •
        (spaceReflection (a p.1) - spaceReflection (b p.2)) = (reflection (gaussMap a b h p)).1
      rw [hs, hn, reflection_val, gaussMap_val, spaceReflection_apply]
      ext i
      fin_cases i
      · simp
      · simp
      · simp only [PiLp.smul_apply, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val, smul_eq_mul]
        ring
    rw [linkingNumber_eq h, linkingNumber_eq h', e, homologyMap_comp, homologyMap_reflection,
      map_neg]
  · rw [linkingNumber_of_not h, linkingNumber_of_not, neg_zero]
    exact fun h' => h fun u v e => h' u v (congrArg spaceReflection e)

/-- The point reflection `x ↦ -x` changes the sign of the linking number. -/
theorem linkingNumber_neg_neg (a b : C(UnitAddCircle, Space)) :
    linkingNumber (-a) (-b) = -linkingNumber a b := by
  by_cases h : ∀ u v, a u ≠ b v
  · have h' (u v) : (-a) u ≠ (-b) v := fun e => h u v (neg_injective e)
    rw [linkingNumber_eq h']
    refine sphereEquiv_opposite_gaussMap h _ fun u v => ?_
    rw [gaussMap_val, ContinuousMap.neg_apply, ContinuousMap.neg_apply, neg_sub_neg]
  · rw [linkingNumber_of_not h, linkingNumber_of_not, neg_zero]
    exact fun h' => h fun u v e => h' u v (congrArg Neg.neg e)

/-- Translating both loops by the same vector does not change the linking number. -/
theorem linkingNumber_add_const (a b : C(UnitAddCircle, Space)) (p : Space) :
    linkingNumber (a + ContinuousMap.const _ p) (b + ContinuousMap.const _ p) =
      linkingNumber a b := by
  let F : (ContinuousMap.id Space).Homotopy ⟨fun x => x + p, by fun_prop⟩ := {
    toFun := fun q => q.2 + (q.1 : ℝ) • p
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp }
  refine (linkingNumber_comp_eq_of_isotopy F (fun t x y e => ?_) a b).symm
  exact add_right_cancel (b := (t : ℝ) • p) e

/-- Scaling both loops by a real number multiplies the linking number by the sign of that
number. -/
theorem linkingNumber_smul_smul (r : ℝ) (a b : C(UnitAddCircle, Space)) :
    linkingNumber (r • a) (r • b) = (SignType.sign r : ℤ) * linkingNumber a b := by
  have key (s : ℝ) (hs : 0 < s) (a b : C(UnitAddCircle, Space)) :
      linkingNumber (s • a) (s • b) = linkingNumber a b := by
    let F : (ContinuousMap.id Space).Homotopy ⟨fun x => s • x, by fun_prop⟩ := {
      toFun := fun q => (1 - (q.1 : ℝ) + q.1 * s) • q.2
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp }
    refine (linkingNumber_comp_eq_of_isotopy F (fun t x y e => ?_) a b).symm
    have ht : 1 - (t : ℝ) + t * s ≠ 0 := by
      rcases t.2.1.eq_or_lt with ht | ht
      · simp [← ht]
      · exact (add_pos_of_nonneg_of_pos (by linarith [t.2.2]) (mul_pos ht hs)).ne'
    exact smul_right_injective Space ht e
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h := key (-r) (neg_pos.mpr hr) (-a) (-b)
    rw [neg_smul_neg, neg_smul_neg, linkingNumber_neg_neg] at h
    rw [h, sign_neg hr]
    simp
  · have e : (0 : ℝ) • a = ContinuousMap.const _ 0 := by
      ext u : 1
      exact zero_smul ℝ (a u)
    rw [e, linkingNumber_const_left, sign_zero]
    simp
  · rw [key r hr, sign_pos hr]
    simp

/-! ### Further vanishing results -/

/-- The linking number vanishes if the second loop can be contracted in the complement of the
first. -/
theorem linkingNumber_eq_zero_of_nullhomotopic_right (h : ∀ v u, b v ≠ a u)
    (hb : (loopInComplement b a h).Nullhomotopic) : linkingNumber a b = 0 := by
  rw [linkingNumber_comm, linkingNumber_eq_zero_of_nullhomotopic h hb]

/-- The linking number vanishes if the second loop lies in a convex set that the first loop does not
meet. -/
theorem linkingNumber_eq_zero_of_convex_right {K : Set Space} (hK : Convex ℝ K)
    (hb : ∀ v, b v ∈ K) (ha : ∀ u, a u ∉ K) : linkingNumber a b = 0 := by
  rw [linkingNumber_comm, linkingNumber_eq_zero_of_convex hK hb ha]

/-- The linking number vanishes if the second loop is constant. -/
@[simp]
theorem linkingNumber_const_right (a : C(UnitAddCircle, Space)) (p : Space) :
    linkingNumber a (ContinuousMap.const _ p) = 0 := by
  rw [linkingNumber_comm, linkingNumber_const_left]

/-- The linking number vanishes if the first loop can be translated to infinity in some direction
without meeting the second loop. -/
theorem linkingNumber_eq_zero_of_translate {w : Space} (hw : w ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ u v, a u + t • w ≠ b v) : linkingNumber a b = 0 := by
  obtain ⟨r, hr⟩ := (isCompact_range a.continuous).isBounded.exists_norm_le
  obtain ⟨s, hs⟩ := (isCompact_range b.continuous).isBounded.exists_norm_le
  have hr' (u) : ‖a u‖ ≤ r := hr _ ⟨u, rfl⟩
  have hs' (v) : ‖b v‖ ≤ s := hs _ ⟨v, rfl⟩
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr' 0)
  have hs0 : 0 ≤ s := (norm_nonneg _).trans (hs' 0)
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let T : ℝ := (r + s + 1) / ‖w‖
  have hT : 0 ≤ T := by positivity
  let a₁ : C(UnitAddCircle, Space) := ⟨fun u => a u + T • w, by fun_prop⟩
  let A : a.Homotopy a₁ := {
    toFun := fun p => a p.2 + ((p.1 : ℝ) * T) • w
    continuous_toFun := by fun_prop
    map_zero_left := fun u => by simp
    map_one_left := fun u => by simp [a₁] }
  rw [linkingNumber_eq_of_homotopy A (ContinuousMap.Homotopy.refl b)
    fun t u v => h _ (mul_nonneg t.2.1 hT) u v]
  refine linkingNumber_eq_zero_of_convex (convex_closedBall (T • w) r) (fun u => ?_) fun v hv => ?_
  · simpa [a₁] using hr' u
  · rw [mem_closedBall_iff_norm] at hv
    have h1 : ‖T • w‖ = r + s + 1 := by
      rw [norm_smul, Real.norm_of_nonneg hT]
      exact div_mul_cancel₀ _ hw0.ne'
    have h2 : ‖T • w‖ ≤ ‖b v - T • w‖ + ‖b v‖ := by
      rw [norm_sub_rev]
      simpa using norm_add_le (T • w - b v) (b v)
    linarith [hs' v]

/-- The linking number vanishes if the second loop can be translated to infinity in some direction
without meeting the first loop. -/
theorem linkingNumber_eq_zero_of_translate_right {w : Space} (hw : w ≠ 0)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ v u, b v + t • w ≠ a u) : linkingNumber a b = 0 := by
  rw [linkingNumber_comm, linkingNumber_eq_zero_of_translate hw h]

end GaussLinking
