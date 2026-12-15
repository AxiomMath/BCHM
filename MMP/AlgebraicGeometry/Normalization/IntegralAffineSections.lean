module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Normalization.IsIntegralHom
public import MMP.AlgebraicGeometry.Singularities.Slc.NormalizationConductorFormula

/-!
# Sections of the normalization over an integral affine open

Let `X` be a scheme every quasi-compact open of which has finitely many irreducible components,
and let `ν : Xᵛ → X` be its normalization (Stacks, Tag 035E). If `W ⊆ X` is an affine open
whose ring of sections `A = 𝒪_X(W)` is a domain, then `ν⁻¹(W)` is affine and
`𝒪_{Xᵛ}(ν⁻¹(W))` is the integral closure `A'` of `A` in its fraction field, the map
`ν^* : A → 𝒪_{Xᵛ}(ν⁻¹(W))` corresponding to the inclusion `A ⊆ A'`.

## Main results

* `IsAffineOpen.exists_normalization_ringEquiv_integralClosure`: `ν⁻¹(W)` is affine and its ring
  of sections is the integral closure of `𝒪_X(W)` in its fraction field, over `𝒪_X(W)`.

## Implementation notes

The normalization is `Stacks.AlgebraicGeometry.Normalization.normalization X hX`, as in
`normalizedBlowUp`; `hX` is the finiteness hypothesis under which it is defined. The
identification with `A'` is a ring isomorphism `e` onto `integralClosure A (FractionRing A)`
such that `e (ν^* r)` is `r ∈ A ⊆ FractionRing A`. No reducedness of `X` is assumed: only the
domain hypothesis on `𝒪_X(W)`.

## References

* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  §4.2.1
-/

universe u

open AlgebraicGeometry Stacks.AlgebraicGeometry.Normalization

namespace MMP

/-- The residue field of the stalk at a point whose local ring is a localization of a domain at
the zero ideal is a fraction ring of the domain. -/
private lemma isFractionRing_residueField_aux {A S : Type u} [CommRing A] [IsDomain A]
    [CommRing S] [IsLocalRing S] [Algebra A S] (P : Ideal A) [P.IsPrime]
    (hloc : IsLocalization.AtPrime S P) (hP : P = ⊥) :
    IsFractionRing A (IsLocalRing.ResidueField S) := by
  subst hP
  let e := residueFieldEquivOfIsLocalizationAtPrime (⊥ : Ideal A) S
  let e' : (⊥ : Ideal A).ResidueField ≃ₐ[A] IsLocalRing.ResidueField S :=
    AlgEquiv.ofRingEquiv (f := e.symm) (fun r => by
      apply e.injective
      simp only [RingEquiv.apply_symm_apply]
      have : algebraMap A (IsLocalRing.ResidueField S) r =
          IsLocalRing.residue S (algebraMap A S r) := rfl
      rw [this]
      exact (residueFieldEquivOfIsLocalizationAtPrime_residue (⊥ : Ideal A) S r).symm)
  exact IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors A) e'

private lemma eq_bot_of_mem_minimalPrimes {A : Type*} [CommRing A] [IsDomain A] {P : Ideal A}
    (h : P ∈ minimalPrimes A) : P = ⊥ := by
  rwa [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at h

private lemma primeIdealOf_eq_bot {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(X, U)] (η : {η : ↑(genericPoints X) // (η : X) ∈ U}) :
    (hU.primeIdealOf ⟨η.1.1, η.2⟩).asIdeal = ⊥ := by
  rw [← genericPointsInOpenEquivMinimalPrimes_asIdeal hU η]
  exact eq_bot_of_mem_minimalPrimes (genericPointsInOpenEquivMinimalPrimes hU η).2

private lemma subsingleton_genericPointsIn {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(X, U)] : Subsingleton {η : ↑(genericPoints X) // (η : X) ∈ U} := by
  refine ⟨fun a b => (genericPointsInOpenEquivMinimalPrimes hU).injective (Subtype.ext ?_)⟩
  rw [eq_bot_of_mem_minimalPrimes (genericPointsInOpenEquivMinimalPrimes hU a).2,
    eq_bot_of_mem_minimalPrimes (genericPointsInOpenEquivMinimalPrimes hU b).2]

private lemma nonempty_genericPointsIn {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(X, U)] : Nonempty {η : ↑(genericPoints X) // (η : X) ∈ U} :=
  ⟨(genericPointsInOpenEquivMinimalPrimes hU).symm
    ⟨⊥, by rw [IsDomain.minimalPrimes_eq_singleton_bot]; exact Set.mem_singleton _⟩⟩

/-- A product over a type with a unique element is its single factor, as an algebra. -/
private noncomputable def piUniqueAlgEquiv (R : Type*) {ι : Type*} (f : ι → Type*) [CommSemiring R]
    [∀ i, Semiring (f i)] [∀ i, Algebra R (f i)] [Unique ι] :
    (∀ i, f i) ≃ₐ[R] f default :=
  AlgEquiv.ofBijective (Pi.evalAlgHom R f default) (Equiv.piUnique f).bijective

private lemma isFractionRing_residueField {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    [IsDomain Γ(X, U)] (η : {η : ↑(genericPoints X) // (η : X) ∈ U}) :
    letI := (X.evaluation U η.1.1 η.2).hom.toAlgebra
    IsFractionRing Γ(X, U) (X.residueField η.1.1) := by
  have hloc := hU.isLocalization_stalk ⟨η.1.1, η.2⟩
  exact @isFractionRing_residueField_aux Γ(X, U) _ _ _ _ _ _ _ _ hloc (primeIdealOf_eq_bot hU η)

/-- **Sections of the normalization over an integral affine open.** Let `X` be a scheme whose
quasi-compact opens have finitely many irreducible components, `ν : Xᵛ → X` its normalization,
and `W ⊆ X` an affine open with `A = Γ(X, W)` a domain. Then `ν⁻¹ W` is affine, and there is a
ring isomorphism `e : Γ(Xᵛ, ν⁻¹ W) ≃+* A'` onto the integral closure `A'` of `A` in its fraction
field with `e (ν^* r) = r` for all `r ∈ A`. -/
@[mmp "lem_tzn1_qt_torific_quotient_charts_normalization"]
public theorem IsAffineOpen.exists_normalization_ringEquiv_integralClosure {X : Scheme.{u}}
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    {W : X.Opens} (hW : IsAffineOpen W) [IsDomain Γ(X, W)] :
    IsAffineOpen (normalization X hX ⁻¹ᵁ W) ∧
      ∃ e : Γ(normalizationScheme X hX, normalization X hX ⁻¹ᵁ W) ≃+*
          integralClosure Γ(X, W) (FractionRing Γ(X, W)),
        ∀ r : Γ(X, W), (e ((normalization X hX).app W r) : FractionRing Γ(X, W)) =
          algebraMap Γ(X, W) (FractionRing Γ(X, W)) r := by
  refine ⟨?_, ?_⟩
  · haveI : IsIntegralHom (normalization X hX) := isIntegralHom_normalization X hX
    exact hW.preimage (normalization X hX)
  · letI : Algebra Γ(X, W) Γ(X.normalizationScheme hX, X.normalization hX ⁻¹ᵁ W) :=
      ((X.normalization hX).app W).hom.toAlgebra
    let E := normalizationSectionsAlgEquivIntegralClosurePiResidueField hX W hW
    haveI := subsingleton_genericPointsIn hW
    obtain ⟨i0⟩ := nonempty_genericPointsIn hW
    letI : Unique {η : ↑(genericPoints X) // (η : X) ∈ W} := ⟨⟨i0⟩, fun a => Subsingleton.elim _ _⟩
    letI : ∀ η : {η : ↑(genericPoints X) // (η : X) ∈ W}, Algebra Γ(X, W) (X.residueField η.1.1) :=
      fun η => (X.evaluation W η.1.1 η.2).hom.toAlgebra
    haveI := isFractionRing_residueField hW (default : {η : ↑(genericPoints X) // (η : X) ∈ W})
    let F1 := piUniqueAlgEquiv Γ(X, W)
      (fun η : {η : ↑(genericPoints X) // (η : X) ∈ W} => (X.residueField η.1.1 : Type u))
    let F2 : X.residueField (default : {η : ↑(genericPoints X) // (η : X) ∈ W}).1.1
        ≃ₐ[Γ(X, W)] FractionRing Γ(X, W) :=
      IsLocalization.algEquiv (nonZeroDivisors Γ(X, W)) _ _
    let R := E.trans (F1.trans F2).mapIntegralClosure
    refine ⟨R.toRingEquiv, fun r => ?_⟩
    exact congrArg (fun z : integralClosure Γ(X, W) (FractionRing Γ(X, W)) =>
      (z : FractionRing Γ(X, W))) (R.commutes r)

end MMP
