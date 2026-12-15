module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Slc.NormalizationConductorFormula

/-!
Helpers of card `lem_tzn1_qt_torific_quotient_charts_normalization`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_torific_quotient_charts_normalization` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_torific_quotient_charts_normalization

universe u

open AlgebraicGeometry Stacks.AlgebraicGeometry.Normalization




/-- The residue field of the stalk at a point whose local ring is a localization of a domain at
the zero ideal is a fraction ring of the domain. -/
lemma isFractionRing_residueField_aux {A S : Type u} [CommRing A] [IsDomain A]
    [CommRing S] [IsLocalRing S] [Algebra A S] (P : Ideal A) [P.IsPrime]
    (hloc : IsLocalization.AtPrime S P) (hP : P = ⊥) :
    IsFractionRing A (IsLocalRing.ResidueField S) := by
  subst hP
  let e := residueFieldEquivOfIsLocalizationAtPrime (⊥ : Ideal A) S
  have hA : IsFractionRing A (⊥ : Ideal A).ResidueField := inferInstance
  let e' : (⊥ : Ideal A).ResidueField ≃ₐ[A] IsLocalRing.ResidueField S :=
    AlgEquiv.ofRingEquiv (f := e.symm) (fun r => by
      apply e.injective
      simp only [RingEquiv.apply_symm_apply]
      have : algebraMap A (IsLocalRing.ResidueField S) r =
          IsLocalRing.residue S (algebraMap A S r) := rfl
      rw [this]
      exact (residueFieldEquivOfIsLocalizationAtPrime_residue (⊥ : Ideal A) S r).symm)
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors A) e'

lemma eq_bot_of_mem_minimalPrimes {A : Type*} [CommRing A] [IsDomain A] {P : Ideal A}
    (h : P ∈ minimalPrimes A) : P = ⊥ :=
  le_bot_iff.mp (h.2 (y := ⊥) ⟨inferInstance, bot_le⟩ bot_le)

lemma primeIdealOf_eq_bot {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(X, U)] (η : {η : ↑(genericPoints X) // (η : X) ∈ U}) :
    (hU.primeIdealOf ⟨η.1.1, η.2⟩).asIdeal = ⊥ := by
  rw [← genericPointsInOpenEquivMinimalPrimes_asIdeal hU η]
  exact eq_bot_of_mem_minimalPrimes (genericPointsInOpenEquivMinimalPrimes hU η).2

lemma subsingleton_genericPointsIn {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(X, U)] : Subsingleton {η : ↑(genericPoints X) // (η : X) ∈ U} := by
  refine ⟨fun a b => (genericPointsInOpenEquivMinimalPrimes hU).injective (Subtype.ext ?_)⟩
  rw [eq_bot_of_mem_minimalPrimes (genericPointsInOpenEquivMinimalPrimes hU a).2,
    eq_bot_of_mem_minimalPrimes (genericPointsInOpenEquivMinimalPrimes hU b).2]

lemma bot_mem_minimalPrimes' (A : Type*) [CommRing A] [IsDomain A] :
    (⊥ : Ideal A) ∈ minimalPrimes A :=
  ⟨⟨inferInstance, le_rfl⟩, fun _ hy _ => hy.2⟩

lemma nonempty_genericPointsIn {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(X, U)] : Nonempty {η : ↑(genericPoints X) // (η : X) ∈ U} :=
  ⟨(genericPointsInOpenEquivMinimalPrimes hU).symm ⟨⊥, bot_mem_minimalPrimes' _⟩⟩

/-- A product over a type with a unique element is its single factor, as an algebra. -/
noncomputable def piUniqueAlgEquiv (R : Type*) {ι : Type*} (f : ι → Type*) [CommSemiring R]
    [∀ i, Semiring (f i)] [∀ i, Algebra R (f i)] [Unique ι] :
    (∀ i, f i) ≃ₐ[R] f default :=
  AlgEquiv.ofBijective (Pi.evalAlgHom R f default) (Equiv.piUnique f).bijective

lemma isFractionRing_residueField {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(X, U)] (η : {η : ↑(genericPoints X) // (η : X) ∈ U}) :
    letI := (X.evaluation U η.1.1 η.2).hom.toAlgebra
    IsFractionRing Γ(X, U) (X.residueField η.1.1) := by
  have hloc := hU.isLocalization_stalk ⟨η.1.1, η.2⟩
  have h := @isFractionRing_residueField_aux Γ(X, U) _ _ _ _ _ _ _ _ hloc
    (primeIdealOf_eq_bot hU η)
  exact h

end Helpers_lem_tzn1_qt_torific_quotient_charts_normalization
