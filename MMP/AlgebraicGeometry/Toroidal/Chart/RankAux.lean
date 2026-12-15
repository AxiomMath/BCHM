module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_log_derivations_chart_rank`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_derivations_chart_rank` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_derivations_chart_rank

universe u v

open AlgebraicGeometry




theorem finrank_addMonoidHom_quotient_add_finrank {A : Type*} [AddCommGroup A]
    [Module.Free ℤ A] [Module.Finite ℤ A]
    (S : AddSubgroup A) (K : Type*) [Field K] [CharZero K] :
    Module.finrank K ((A ⧸ S) →+ K) + Module.finrank ℤ S.toIntSubmodule =
      Module.finrank ℤ A := by
  classical
  let b := Module.Free.chooseBasis ℤ A
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm b S.toIntSubmodule
  have hS : Module.finrank ℤ S.toIntSubmodule = n :=
    Module.finrank_eq_card_basis snf.bN |>.trans (by simp)
  have hA : Module.finrank ℤ A = Fintype.card (Module.Free.ChooseBasisIndex ℤ A) :=
    Module.finrank_eq_card_basis snf.bM
  have ha : ∀ j, (snf.a j : K) ≠ 0 := by
    intro j h
    have h0 : snf.a j = 0 := by exact_mod_cast h
    apply snf.bN.ne_zero j
    apply Subtype.ext
    rw [snf.snf j, h0, zero_smul]; rfl
  let L : ((A ⧸ S) →+ K) →ₗ[K] (Module.Free.ChooseBasisIndex ℤ A → K) :=
    { toFun := fun φ i => φ (QuotientAddGroup.mk (snf.bM i))
      map_add' := fun φ ψ => by ext i; rfl
      map_smul' := fun c φ => by ext i; rfl }
  have hLinj : Function.Injective L := by
    intro φ ψ h
    refine QuotientAddGroup.addMonoidHom_ext S ?_
    have := snf.bM.ext (f₁ := (φ.comp (QuotientAddGroup.mk' S)).toIntLinearMap)
      (f₂ := (ψ.comp (QuotientAddGroup.mk' S)).toIntLinearMap) (fun i => congrFun h i)
    ext x
    exact DFunLike.congr_fun this x
  have hmemS : ∀ j, ((snf.bN j : S.toIntSubmodule) : A) ∈ S := fun j => (snf.bN j).2
  have hrange : LinearMap.range L = LinearMap.ker (LinearMap.funLeft K K snf.f) := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨φ, rfl⟩
      ext j
      have h1 : φ (QuotientAddGroup.mk ((snf.bN j : S.toIntSubmodule) : A)) = 0 := by
        rw [(QuotientAddGroup.eq_zero_iff _).2 (hmemS j)]; exact map_zero _
      rw [snf.snf j] at h1
      have h2 : (snf.a j : K) * φ (QuotientAddGroup.mk (snf.bM (snf.f j))) = 0 := by
        rw [← zsmul_eq_mul, ← map_zsmul]
        rw [← h1]; rfl
      exact (mul_eq_zero.1 h2).resolve_left (ha j)
    · intro hv
      let ψ : A →ₗ[ℤ] K := snf.bM.constr ℤ v
      have hψ : ∀ i, ψ (snf.bM i) = v i := fun i => snf.bM.constr_basis ℤ v i
      have hv' : ∀ j, v (snf.f j) = 0 := fun j => congrFun hv j
      have hψS : ∀ s ∈ S, ψ.toAddMonoidHom s = 0 := by
        intro s hs
        have hrep := snf.bN.sum_repr ⟨s, hs⟩
        have : s = ∑ j, (snf.bN.repr ⟨s, hs⟩ j) • ((snf.bN j : S.toIntSubmodule) : A) := by
          have h3 := congrArg Subtype.val hrep
          simp only [Submodule.coe_sum, Submodule.coe_smul] at h3
          exact h3.symm
        rw [this]
        simp only [LinearMap.toAddMonoidHom_coe, map_sum, map_smul]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [snf.snf j, map_smul, hψ, hv', smul_zero, smul_zero]
      refine ⟨QuotientAddGroup.lift S ψ.toAddMonoidHom hψS, ?_⟩
      ext i
      exact hψ i
  have h1 : Module.finrank K ((A ⧸ S) →+ K) =
      Module.finrank K (LinearMap.ker (LinearMap.funLeft K K snf.f)) := by
    rw [← hrange, LinearMap.finrank_range_of_inj hLinj]
  have hsurj := LinearMap.funLeft_surjective_of_injective K K snf.f snf.f.injective
  have h2 := LinearMap.finrank_range_add_finrank_ker (LinearMap.funLeft K K snf.f)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h2
  simp at h2
  rw [h1, hS, hA]
  omega

lemma lift_of_aux {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A) (m : M) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of m) = f m := by
  have := Algebra.GrothendieckAddGroup.lift.symm_apply_apply f
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at this
  exact DFunLike.congr_fun this m

lemma exists_of_sub_aux {M : Type*} [AddCommMonoid M]
    (x : Algebra.GrothendieckAddGroup M) :
    ∃ a b : M, x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b := by
  induction x using AddLocalization.induction_on with
  | _ y =>
    obtain ⟨a, s⟩ := y
    refine ⟨a, s, ?_⟩
    have : (Algebra.GrothendieckAddGroup.of a : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk a 0 := rfl
    have h2 : (Algebra.GrothendieckAddGroup.of (s : M) : Algebra.GrothendieckAddGroup M) =
        AddLocalization.mk (s : M) 0 := rfl
    rw [this, h2, Algebra.GrothendieckAddGroup.mk_sub_mk]
    simp

lemma lift_injective_aux {M A : Type*} [AddCommMonoid M] [AddCommGroup A] (f : M →+ A)
    (hf : Function.Injective f) : Function.Injective (Algebra.GrothendieckAddGroup.lift f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub_aux x
  rw [map_sub, lift_of_aux, lift_of_aux, sub_eq_zero] at hx
  rw [hf hx, sub_self]

/-- The group completion of `ι →₀ ℕ` has rank `|ι|`. -/
lemma finrank_grothendieck_finsupp_nat (ι : Type*) [Fintype ι] :
    Module.finrank ℤ (Algebra.GrothendieckAddGroup (ι →₀ ℕ)) = Fintype.card ι := by
  let π : Algebra.GrothendieckAddGroup (ι →₀ ℕ) →+ (ι →₀ ℤ) :=
    Algebra.GrothendieckAddGroup.lift (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))
  have hπ : ∀ m, π (Algebra.GrothendieckAddGroup.of m) =
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) m := lift_of_aux _
  have hinj : Function.Injective π :=
    lift_injective_aux _ (Finsupp.mapRange_injective _ (map_zero _) Nat.cast_injective)
  have hsurj : Function.Surjective π := by
    intro y
    induction y using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add f g hf hg =>
      obtain ⟨a, rfl⟩ := hf
      obtain ⟨b, rfl⟩ := hg
      exact ⟨a + b, map_add _ _ _⟩
    | single i n =>
      refine ⟨n • Algebra.GrothendieckAddGroup.of (Finsupp.single i 1), ?_⟩
      rw [map_zsmul, hπ]
      ext j
      by_cases h : i = j <;> simp [Finsupp.single_apply, h]
  let e : Algebra.GrothendieckAddGroup (ι →₀ ℕ) ≃ₗ[ℤ] (ι →₀ ℤ) :=
    LinearEquiv.ofBijective π.toIntLinearMap ⟨hinj, hsurj⟩
  rw [e.finrank_eq, Module.finrank_finsupp_self]


end Helpers_lem_tzn1_log_derivations_chart_rank
