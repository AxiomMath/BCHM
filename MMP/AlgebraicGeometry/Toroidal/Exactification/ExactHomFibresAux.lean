module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.SharpChart.FaceGroupSplittingAux

/-!
Helpers of card `lem_tzn1_or_exact_fibres`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_exact_fibres` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_exact_fibres

open Algebra

/-- The inclusion `ℕ^ι → ℤ^ι`. -/
noncomputable def ncast (ι : Type*) : (ι →₀ ℕ) →+ (ι →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

theorem ncast_apply {ι : Type*} (r : ι →₀ ℕ) (i : ι) : ncast ι r i = (r i : ℤ) := rfl



/-- Dickson's lemma: an up-closed subset of `ℕ^ι` is a finite union of translates of `ℕ^ι`. -/
theorem dickson_aux {ι : Type*} [Finite ι] (S : Set (ι →₀ ℕ))
    (hS : ∀ p ∈ S, ∀ r : ι →₀ ℕ, p + r ∈ S) :
    ∃ M : Finset (ι →₀ ℕ), S = ⋃ m ∈ M, {p | ∃ r, p = m + r} := by
  classical
  have hwf : WellFounded ((· < ·) : (ι →₀ ℕ) → (ι →₀ ℕ) → Prop) := wellFounded_lt
  let Mn : Set (ι →₀ ℕ) := {m | m ∈ S ∧ ∀ p ∈ S, ¬ p < m}
  have hanti : IsAntichain (· ≤ ·) Mn := by
    rw [isAntichain_iff_forall_not_lt]
    intro a ha b hb hab
    exact hb.2 a ha.1 hab
  have hfin : Mn.Finite := hanti.finite_of_wellQuasiOrdered (wellQuasiOrdered_le)
  refine ⟨hfin.toFinset, ?_⟩
  ext p
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Set.Finite.mem_toFinset, exists_prop]
  constructor
  · intro hp
    obtain ⟨m, hm, hmin⟩ := hwf.has_min {x | x ∈ S ∧ x ≤ p} ⟨p, hp, le_rfl⟩
    refine ⟨m, ⟨hm.1, fun x hx hxm => hmin x ⟨hx, hxm.le.trans hm.2⟩ hxm⟩, p - m, ?_⟩
    ext i
    have := hm.2 i
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    omega
  · rintro ⟨m, hm, r, rfl⟩
    exact hS m hm.1 r

/-- An up-closed subset of `ℤ^ι` which is bounded below is a finite union of translates of
`ℕ^ι`. -/
theorem exists_finset_eq_biUnion_of_bddBelow {ι : Type*} [Finite ι] (S : Set (ι →₀ ℤ))
    (b : ι →₀ ℤ) (hb : ∀ y ∈ S, b ≤ y) (hS : ∀ y ∈ S, ∀ r : ι →₀ ℕ, y + ncast ι r ∈ S) :
    ∃ T : Finset (ι →₀ ℤ), S = ⋃ t ∈ T, {y | ∃ r : ι →₀ ℕ, y = t + ncast ι r} := by
  classical
  obtain ⟨M, hM⟩ := dickson_aux {p : ι →₀ ℕ | b + ncast ι p ∈ S} (fun p hp r => by
    simpa [map_add, add_assoc] using hS _ hp r)
  refine ⟨M.image (fun m => b + ncast ι m), ?_⟩
  ext y
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_image, exists_prop]
  constructor
  · intro hy
    have hyb := hb y hy
    set p : ι →₀ ℕ := Finsupp.mapRange Int.toNat rfl (y - b) with hp
    have hpy : b + ncast ι p = y := by
      ext i
      have := hyb i
      simp [ncast_apply, hp]
      omega
    have : p ∈ {p : ι →₀ ℕ | b + ncast ι p ∈ S} := by
      show b + ncast ι p ∈ S
      rw [hpy]; exact hy
    rw [hM] at this
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop] at this
    obtain ⟨m, hm, r, hr⟩ := this
    refine ⟨b + ncast ι m, ⟨m, hm, rfl⟩, r, ?_⟩
    rw [← hpy, hr, map_add]; abel
  · rintro ⟨_, ⟨m, hm, rfl⟩, r, rfl⟩
    have : m ∈ {p : ι →₀ ℕ | b + ncast ι p ∈ S} := by
      rw [hM]
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
      exact ⟨m, hm, 0, by simp⟩
    exact hS _ this r

theorem map_eq_sum_mul {ι G : Type*} [Fintype ι] [AddCommGroup G] (Ψ : (ι →₀ ℤ) →+ G)
    (ℓ : G →+ ℤ) (y : ι →₀ ℤ) :
    ℓ (Ψ y) = ∑ i, y i * ℓ (Ψ (Finsupp.single i 1)) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single y, Finsupp.sum_fintype _ _ (by simp)]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, smul_eq_mul]


/-- The torsion of the quotient of a finitely generated abelian group by a subgroup is finite: there
are finitely many cosets of `Λ` in the saturation of `Λ`. -/
theorem exists_finset_torsion_reps {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    (Λ : AddSubgroup G) :
    ∃ R : Finset G, (∀ r ∈ R, ∃ n : ℕ, n ≠ 0 ∧ n • r ∈ Λ) ∧
      ∀ x : G, (∃ n : ℕ, n ≠ 0 ∧ n • x ∈ Λ) → ∃ r ∈ R, x - r ∈ Λ := by
  classical
  haveI : Module.Finite ℤ (G ⧸ Λ) := Module.Finite.of_surjective
    (QuotientAddGroup.mk' Λ).toIntLinearMap (QuotientAddGroup.mk'_surjective Λ)
  have hfin : Finite (Submodule.torsion ℤ (G ⧸ Λ)) :=
    Module.finite_of_fg_torsion (Submodule.torsion ℤ (G ⧸ Λ)) (Submodule.torsion_isTorsion)
  have hT : ((Submodule.torsion ℤ (G ⧸ Λ) : Submodule ℤ (G ⧸ Λ)) : Set (G ⧸ Λ)).Finite :=
    Set.finite_coe_iff.1 hfin
  have hmem : ∀ m : G ⧸ Λ, m ∈ Submodule.torsion ℤ (G ⧸ Λ) ↔ ∃ n : ℕ, n ≠ 0 ∧ n • m = 0 := by
    intro m
    rw [Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, h⟩
      refine ⟨a.natAbs, Int.natAbs_ne_zero.2 (nonZeroDivisors.ne_zero ha), ?_⟩
      rcases Int.natAbs_eq a with h' | h'
      · rw [← natCast_zsmul, ← h']; exact h
      · rw [← natCast_zsmul, show ((a.natAbs : ℕ) : ℤ) = -a by omega, neg_smul]
        have : a • m = 0 := h
        rw [this, neg_zero]
    · rintro ⟨n, hn, h⟩
      refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩, ?_⟩
      show (n : ℤ) • m = 0
      rw [natCast_zsmul]; exact h
  have hR : ((fun m : G ⧸ Λ => Quotient.out m) ''
      ((Submodule.torsion ℤ (G ⧸ Λ) : Submodule ℤ (G ⧸ Λ)) : Set (G ⧸ Λ))).Finite := hT.image _
  refine ⟨hR.toFinset, ?_, ?_⟩
  · intro r hr
    rw [Set.Finite.mem_toFinset] at hr
    obtain ⟨m, hm, rfl⟩ := hr
    obtain ⟨n, hn, h⟩ := (hmem m).1 hm
    refine ⟨n, hn, ?_⟩
    rw [← QuotientAddGroup.eq_zero_iff]
    have : (QuotientAddGroup.mk (Quotient.out m) : G ⧸ Λ) = m := Quotient.out_eq' m
    rw [QuotientAddGroup.mk_nsmul, this]; exact h
  · rintro x ⟨n, hn, h⟩
    have hx : (QuotientAddGroup.mk x : G ⧸ Λ) ∈ Submodule.torsion ℤ (G ⧸ Λ) := by
      rw [hmem]
      refine ⟨n, hn, ?_⟩
      rw [← QuotientAddGroup.mk_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).2 h
    refine ⟨Quotient.out (QuotientAddGroup.mk x : G ⧸ Λ), ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]; exact ⟨_, hx, rfl⟩
    · rw [← QuotientAddGroup.eq_iff_sub_mem]
      exact (Quotient.out_eq' _).symm

/-- The group completion `ℤ^ι → Qᵍᵖ` of `θ`, defined on `ι →₀ ℤ`. -/
noncomputable def psi {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q) :
    (ι →₀ ℤ) →+ GrothendieckAddGroup Q :=
  Finsupp.liftAddHom fun i => zmultiplesHom _ (GrothendieckAddGroup.of (θ (Finsupp.single i 1)))

theorem psi_ncast {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q) (r : ι →₀ ℕ) :
    psi θ (ncast ι r) = GrothendieckAddGroup.of (θ r) := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add f h hf hh => rw [map_add, map_add, hf, hh, map_add, map_add]
  | single i m =>
    have : ncast ι (Finsupp.single i m) = Finsupp.single i (m : ℤ) := by
      ext j
      by_cases h : i = j <;> simp [ncast_apply, Finsupp.single_apply, h]
    rw [this, psi, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, natCast_zsmul,
      ← map_nsmul, ← map_nsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem exists_ncast_sub {ι : Type*} (y : ι →₀ ℤ) :
    ∃ a b : ι →₀ ℕ, y = ncast ι a - ncast ι b := by
  refine ⟨Finsupp.mapRange Int.toNat rfl y, Finsupp.mapRange (fun z => (-z).toNat) (by simp) y, ?_⟩
  ext i
  simp only [Finsupp.coe_sub, Pi.sub_apply, ncast_apply, Finsupp.mapRange_apply]
  omega

theorem psi_sub {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q) (a b : ι →₀ ℕ) :
    psi θ (ncast ι a - ncast ι b) = GrothendieckAddGroup.lift
      ((GrothendieckAddGroup.of (M := Q)).comp θ)
        (GrothendieckAddGroup.of a - GrothendieckAddGroup.of b) := by
  rw [map_sub, map_sub, psi_ncast, psi_ncast, Helpers_lem_tzn1_or_face_splitting.lift_of',
    Helpers_lem_tzn1_or_face_splitting.lift_of']
  rfl

theorem range_lift_eq_range_psi {Q ι : Type*} [AddCommMonoid Q] (θ : (ι →₀ ℕ) →+ Q) :
    Set.range (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ)) =
      Set.range (psi θ) := by
  ext x
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨a, b, rfl⟩ := Helpers_lem_tzn1_or_face_splitting.exists_of_sub d
    exact ⟨_, psi_sub θ a b⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨a, b, rfl⟩ := exists_ncast_sub y
    exact ⟨_, (psi_sub θ a b).symm⟩

theorem psi_injective {Q ι : Type*} [AddCommMonoid Q] [IsCancelAdd Q] (θ : (ι →₀ ℕ) →+ Q)
    (hinj : Function.Injective
      (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ))) :
    Function.Injective (psi θ) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨a, b, rfl⟩ := exists_ncast_sub y
  rw [psi_sub, ← map_zero
    (GrothendieckAddGroup.lift ((GrothendieckAddGroup.of (M := Q)).comp θ))] at hy
  have := hinj hy
  rw [sub_eq_zero] at this
  have h2 := GrothendieckAddGroup.of_injective this
  rw [h2, sub_self]

end Helpers_lem_tzn1_or_exact_fibres
