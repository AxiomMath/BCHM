module
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward

/-!
# Pull-back of adjoint divisors along a birational morphism contracting no divisor

For a proper birational morphism `ν : X' ⟶ X` of normal varieties which maps every prime divisor
of `X'` onto a prime divisor of `X`, a divisor `K` on `X`, a divisor `K'` on `X'` with
`ν_* K' = K`, and an `ℝ`-divisor `Θ` on `X` with `K + Θ` `ℝ`-Cartier, the pull-back of `K + Θ`
along `ν` is `K' + ν⁻¹_* Θ`.

## Main results

* `isRCartierPullback_add_birationalInverseTransform`: `ν^*(K + Θ) = K' + ν⁻¹_* Θ`.

## Implementation notes

The equation `ν^*(K + Θ) = K' + ν⁻¹_* Θ` is stated as the predicate
`IsRCartierPullback ν (K + Θ) (K' + ν⁻¹_* Θ)`; by uniqueness of pull-backs
(`IsRCartierPullback.eq`) this determines `ν^*(K + Θ)`. The hypothesis that `ν(P')` is a prime
divisor for every prime divisor `P'` of `X'` is that the birational transform of `P'` under `ν` is
defined.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- If `ν : X' ⟶ X` is a proper birational morphism of normal varieties which sends every prime
divisor `E'` of `X'` onto a prime divisor, then `E'` is the unique prime divisor over its image
`P`, and `P`-coefficients of `ν_* D` are `E'`-coefficients of `D`. -/
private theorem exists_forall_transformDivisor_apply_eq {k : Type u} [Field k]
    {X X' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian X'] [IsNormal X'] (hX : IsNormalVariety k sX) {ν : X' ⟶ X}
    (hX' : IsNormalVariety k (ν ≫ sX)) [IsProper ν] (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X', RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none)
    (E' : Mori.PrimeDivisor X') :
    ∃ P : Mori.PrimeDivisor X, ν E'.genericPoint = P.genericPoint ∧
      ∀ {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R X'),
        RationalMap.transformDivisor (X := X') ν.toRationalMap D P = D E' := by
  classical
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.mp (hne E')
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsIntegral X' := hX'.1.toIsIntegral
  have : IsReduced X' := inferInstance
  have : IsSeparated (X ↘ Limits.terminal Scheme) := by
    rw [show (X ↘ Limits.terminal Scheme) = sX ≫ (Spec (.of k) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hEP : ν E'.genericPoint = P.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ν E' P).mp hP
  obtain ⟨E, hE, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hX hX' hν P
  have hEE : E = E' := by
    have h1 := htr (Finsupp.single E' (1 : ℤ))
    rw [RationalMap.transformDivisor_single_of_eq_some hP] at h1
    by_contra hne'
    have h0 : (Finsupp.single E' (1 : ℤ)) E = 0 := by
      rw [Finsupp.single_apply, if_neg (fun h => hne' h.symm)]
    rw [h0] at h1
    simp at h1
  subst hEE
  exact ⟨P, hEP, htr⟩

/-- The strict transform of `D` along a proper birational morphism has, along a prime divisor
`E` over `P`, the coefficient of `D` along `P`. -/
private theorem coeff_birationalInverseTransform_of_map_eq {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety k sX) {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor X) (hEP : f E.genericPoint = P.genericPoint) :
    (birationalInverseTransform f hf D) E = D P := by
  have htr := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hEP
  have huniq : ∀ Q' : Mori.PrimeDivisor X,
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q' = some E →
        Q' = P := by
    intro Q' h'
    obtain ⟨E', hE', -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hY hf Q'
    have h'' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE'
    rw [h'] at h''
    obtain rfl := Option.some.inj h''
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hEP)
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq htr huniq D

/-- **Adjoint divisors along a small modification of the source.** Let `ν : X' ⟶ X` be a proper
birational morphism of normal varieties such that `ν(P')` is a prime divisor for every prime
divisor `P'` of `X'`, let `K'` be a divisor on `X'` with `ν_* K' = K`, and let `Θ` be an
`ℝ`-divisor on `X` with `K + Θ` `ℝ`-Cartier. Then `ν^*(K + Θ) = K' + ν⁻¹_* Θ`. -/
@[mmp "lem_bfm_small_crepant"]
public theorem isRCartierPullback_add_birationalInverseTransform {k : Type u} [Field k]
    {X X' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian X'] [IsNormal X'] (hX : IsNormalVariety k sX) {ν : X' ⟶ X}
    (hX' : IsNormalVariety k (ν ≫ sX)) [IsProper ν] (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X', RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none)
    {K : Divisor X} {K' : Divisor X'}
    (hK : RationalMap.transformDivisor (X := X') ν.toRationalMap K' = K) {Θ : RDivisor X}
    (hKΘ : IsCartierCombination (Divisor.toRDivisor K + Θ)) :
    IsRCartierPullback ν (Divisor.toRDivisor K + Θ)
      (Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ) := by
  classical
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral X' := hX'.1.toIsIntegral
  haveI : IsDominant ν := hν.isDominant
  haveI : CompactSpace X' := by
    haveI := hX'.1.toQuasiCompact
    have h := QuasiCompact.isCompact_preimage (f := ν ≫ sX) Set.univ isOpen_univ isCompact_univ
    exact ⟨by simpa using h⟩
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback ν hKΘ
  have hpush : RationalMap.transformDivisor (X := X') ν.toRationalMap G =
      Divisor.toRDivisor K + Θ := transformDivisor_of_isRCartierPullback hX hX' hν hG
  suffices hGeq : G = Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ by
    rw [← hGeq]; exact hG
  refine Finsupp.ext fun E' => ?_
  obtain ⟨P, hEP, hc⟩ := exists_forall_transformDivisor_apply_eq hX hX' hν hne E'
  have h1 : G E' = Divisor.toRDivisor K P + Θ P := by
    rw [← hc G, hpush]; rfl
  have h2 : K P = K' E' := by
    rw [← hK]; exact (hc K')
  have h3 : (birationalInverseTransform ν hν Θ) E' = Θ P :=
    coeff_birationalInverseTransform_of_map_eq hX Θ hX' hν E' P hEP
  rw [h1, Finsupp.add_apply, h3]
  have : Divisor.toRDivisor K P = Divisor.toRDivisor K' E' := by
    change (K P : ℝ) = (K' E' : ℝ)
    rw [h2]
  rw [this]

end MMP.Flips
