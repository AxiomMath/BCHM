module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_drop_units_lift_point`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_drop_units_lift_point` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_drop_units_lift_point

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

  AlgebraicGeometry



lemma exists_of_sub {M : Type*} [AddCommMonoid M]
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



/-- The map `Pᵍᵖ → Pᵍᵖ ⊗ ℚ`. -/
def jhom (P : Type*) [AddCommMonoid P] :
    Algebra.GrothendieckAddGroup P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom


/-- The map `P → Pᵍᵖ ⊗ ℚ`. -/
def iota (P : Type*) [AddCommMonoid P] :
    P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
  (jhom P).comp Algebra.GrothendieckAddGroup.of



lemma exists_zpow_eq {k : Type*} [Field k] [IsAlgClosed k] (a : kˣ) {n : ℤ} (hn : n ≠ 0) :
    ∃ b : kˣ, b ^ n = a := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · have hm : 0 < m := by omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hm
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hz
      exact a.ne_zero hz.symm
    exact ⟨Units.mk0 z hz0, by rw [zpow_natCast]; ext; simpa using hz⟩
  · have hm : 0 < m := by omega
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hm
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hm.ne'] at hz
      exact a.ne_zero hz.symm
    exact ⟨(Units.mk0 z hz0)⁻¹, by rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]; ext; simpa using hz⟩

lemma baer_units (k : Type*) [Field k] [IsAlgClosed k] : Module.Baer ℤ (Additive kˣ) := by
  letI : DivisibleBy (Additive kˣ) ℤ :=
    { div := fun a n => if h : n = 0 then 0 else
        Additive.ofMul (Classical.choose (exists_zpow_eq (Additive.toMul a) h))
      div_zero := fun a => by simp
      div_cancel := fun {n} a hn => by
        simp only [dif_neg hn]
        have := Classical.choose_spec (exists_zpow_eq (Additive.toMul a) hn)
        rw [← ofMul_zpow, this]; rfl }
  exact Module.Baer.of_divisible _

/-- The submonoid `P' = P + (1/n)Θ` of `Pᵍᵖ ⊗ ℚ`. -/
abbrev Psup (P : Type*) [AddCommMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) (n : ℕ) :
    AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
  AddMonoidHom.mrange (iota P) ⊔ (Θ.comap (nsmulAddMonoidHom n)).toAddSubmonoid

/-- The inclusion `P → P'`. -/
abbrev jP (P : Type*) [AddCommMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) (n : ℕ) : P →+ Psup P Θ n :=
  (AddSubmonoid.inclusion (le_sup_left : AddMonoidHom.mrange (iota P) ≤ Psup P Θ n)).comp
    (iota P).mrangeRestrict


/-- A ring homomorphism `k[P] → k` and a character of `Q` extending its restriction to the
monomials give a ring homomorphism `k[Q] → k` whose composite with `k[j]` is the given one. -/
lemma liftNCRingHom_comp_mapDomainRingHom {k P Q : Type*} [CommRing k] [AddCommMonoid P]
    [AddCommMonoid Q] (j : P →+ Q) (Fy : AddMonoidAlgebra k P →+* k) (φ' : Multiplicative Q →* k)
    (hφ' : ∀ p : P, φ' (Multiplicative.ofAdd (j p)) = Fy (AddMonoidAlgebra.of' k P p)) :
    (AddMonoidAlgebra.liftNCRingHom (Fy.comp (algebraMap k (AddMonoidAlgebra k P))) φ'
      (fun _ _ => Commute.all _ _)).comp (AddMonoidAlgebra.mapDomainRingHom k j) = Fy := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    simp [AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
  · intro q
    simp [AddMonoidAlgebra.liftNCRingHom_single, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
    have := hφ' q
    simp [AddMonoidAlgebra.of'] at this
    rw [this, ← AddMonoidAlgebra.one_def, map_one, one_mul]


end Helpers_lem_tzn1_qt_drop_units_lift_point
