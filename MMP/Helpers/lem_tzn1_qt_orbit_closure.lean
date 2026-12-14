module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_orbit_closure`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_orbit_closure` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_orbit_closure

open AlgebraicGeometry



lemma exists_algHom_ker_eq {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (m : Ideal A) [hm : m.IsMaximal] :
    ∃ α : A →ₐ[k] k, RingHom.ker α = m := by
  letI : Field (A ⧸ m) := Ideal.Quotient.field m
  haveI : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  haveI : Algebra.IsIntegral k (A ⧸ m) := Algebra.IsIntegral.of_finite k _
  have hb := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)
  let e : k ≃ₐ[k] (A ⧸ m) := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m)) hb
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), ?_⟩
  ext x
  simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

lemma exists_unit_pow_ne_one (k : Type*) [Field k] [IsAlgClosed k] {m : ℕ} (hm : m ≠ 0) :
    ∃ l : kˣ, l ^ m ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have hP : (Polynomial.X ^ m - Polynomial.C 1 : Polynomial k) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) 1
  have hsub : (Set.univ : Set k) ⊆
      ((Polynomial.X ^ m - Polynomial.C 1 : Polynomial k).roots.toFinset : Set k) ∪ {0} := by
    intro x _
    by_cases hx : x = 0
    · simp [hx]
    · left
      have := h (Units.mk0 x hx)
      have h2 : x ^ m = 1 := by simpa using congrArg Units.val this
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
      simp [h2]
  exact Set.infinite_univ (((Finset.finite_toSet _).union (Set.finite_singleton _)).subset hsub)

lemma exists_addChar_ne {k : Type*} [Field k] [IsAlgClosed k] {G : Type*} [AddCommGroup G]
    [AddGroup.FG G] [HasUniqueDiv G] {g : G} (hg : g ≠ 0) :
    ∃ t : AddChar G kˣ, t g ≠ 1 := by
  classical
  haveI : Module.Finite ℤ G := inferInstance
  haveI : Module.IsTorsionFree ℤ G :=
    ⟨fun r hr => zsmul_right_injective hr.ne_zero⟩
  haveI : Module.Free ℤ G := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ G
  obtain ⟨i, hi⟩ : ∃ i, b.repr g i ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    apply b.repr.injective
    ext j
    simp [h j]
  obtain ⟨l, hl⟩ := exists_unit_pow_ne_one k (Int.natAbs_ne_zero.mpr hi)
  refine ⟨{ toFun := fun x => l ^ (b.repr x i)
            map_zero_eq_one' := by simp
            map_add_eq_mul' := by intro x y; simp [zpow_add] }, ?_⟩
  intro h
  apply hl
  change l ^ (b.repr g i) = 1 at h
  rcases Int.natAbs_eq (b.repr g i) with h1 | h1
  · rw [h1] at h; simpa using h
  · rw [h1] at h; simpa [zpow_neg] using h

lemma exists_addChar_ne_of_ne {k : Type*} [Field k] [IsAlgClosed k] {Q : Type*}
    [AddCommMonoid Q] [IsAffineAddMonoid Q] {p q : Q} (h : p ≠ q) :
    ∃ t : AddChar Q kˣ, t p ≠ t q := by
  have hne : Algebra.GrothendieckAddGroup.of p - Algebra.GrothendieckAddGroup.of q ≠ 0 := by
    intro h0
    exact h (Algebra.GrothendieckAddGroup.of_injective (sub_eq_zero.mp h0))
  obtain ⟨t, ht⟩ := exists_addChar_ne (k := k) hne
  refine ⟨t.compAddMonoidHom Algebra.GrothendieckAddGroup.of, fun h' => ht ?_⟩
  rw [AddChar.map_sub_eq_div]
  have : t (Algebra.GrothendieckAddGroup.of p) = t (Algebra.GrothendieckAddGroup.of q) := h'
  rw [this, div_self']

lemma eq_zero_of_sum_addChar_eq_zero {k : Type*} [Field k] [IsAlgClosed k] {Q : Type*}
    [AddCommMonoid Q] [IsAffineAddMonoid Q] (s : Finset Q) (c : Q → k)
    (h : ∀ t : AddChar Q kˣ, ∑ q ∈ s, c q * ((t q : kˣ) : k) = 0) : ∀ q ∈ s, c q = 0 := by
  classical
  let ev : Q → (AddChar Q kˣ →* k) := fun q =>
    { toFun := fun t => ((t q : kˣ) : k)
      map_one' := by simp
      map_mul' := by intro t u; simp [AddChar.mul_apply] }
  have hli : LinearIndependent k (fun q => ⇑(ev q)) := by
    have := linearIndependent_monoidHom (AddChar Q kˣ) k
    refine this.comp ev ?_
    intro p q hpq
    by_contra hne
    obtain ⟨t, ht⟩ := exists_addChar_ne_of_ne (k := k) hne
    apply ht
    have := congrArg (fun f : AddChar Q kˣ →* k => f t) hpq
    exact Units.ext this
  rw [linearIndependent_iff'] at hli
  apply hli s c _
  funext t
  rw [Finset.sum_apply]
  exact h t

end Helpers_lem_tzn1_qt_orbit_closure
