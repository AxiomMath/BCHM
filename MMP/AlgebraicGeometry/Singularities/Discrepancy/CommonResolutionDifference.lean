module
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionLogDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution

/-!
# Discrepancies on a common resolution

Let `φ : X ⤏ Y` be a birational contraction over `U`, `K_X` a canonical divisor of `X` and `Δ`
an `ℝ`-divisor on `X` with `K_X + Δ` `ℝ`-Cartier, and put `K_Y = φ_* K_X`, `Γ = φ_* Δ`, so that
`K_Y + Γ = φ_*(K_X + Δ)`; suppose `K_Y + Γ` is `ℝ`-Cartier. Let `(W, p, q)` be a common
resolution of `φ`, `h : V ⟶ W` a proper birational morphism from a normal variety and `G` a prime
divisor of `V`. Then `ord_G` is a divisor of `k(X) = k(Y)` with nonempty centre on both `X` and
`Y`, and `coeff_G (h^*(p^*(K_X + Δ) - q^*(K_Y + Γ))) = a_ℓ(ord_G, Y, Γ) - a_ℓ(ord_G, X, Δ)`.

For a rational top form `ω` with `K_X = div_X(ω)` one has `K_Y = div_Y(ω)`, and
`a_ℓ(ord_G, X, Δ)` and `a_ℓ(ord_G, Y, Γ)` are, up to the shift by `1`, the coefficients along `G`
of `div_V(ω) - (p ∘ h)^*(K_X + Δ)` and `div_V(ω) - (q ∘ h)^*(K_Y + Γ)`, so that
`a_ℓ(ord_G, Y, Γ) - a_ℓ(ord_G, X, Δ)` is the coefficient along `G` of `h^* E` for
`E = p^*(K_X + Δ) - q^*(K_Y + Γ)`.

## Main results

* `Mori.IsCommonResolution.coeff_pullback_eq_sub_of_isLogDiscrepancy`: the coefficient of
  `h^*(p^*(K_X + Δ) - q^*(K_Y + Γ))` along `G` is `a_ℓ(ord_G, Y, Γ) - a_ℓ(ord_G, X, Δ)`.

## Implementation notes

The pull-backs `p^*(K_X + Δ)`, `q^*(K_Y + Γ)` and `h^* E` are `ℝ`-divisors related to their
arguments by `Flips.IsRCartierPullback`, which records in particular that the divisor pulled back
is `ℝ`-Cartier; the divisor `K_Y + Γ` is written `φ_*(K_X + Δ)`. Log discrepancies are values `b`
with `Flips.IsLogDiscrepancy`, for the valuation `ord_G` regarded as a valuation of `k(X)` through
`p ∘ h` and of `k(Y)` through `q ∘ h` (`Mori.PrimeDivisor.valuationOver`). The hypothesis
`Flips.IsLogDiscrepancy` contains that `X` and `Y` are normal varieties, that `K_X` and `K_Y` are
canonical divisors and that `K_X + Δ` and `K_Y + Γ` are `ℝ`-Cartier.

[BCHM] state the equality `coeff_G (h^* E) = a_ℓ(ord_G, Y, Γ) - a_ℓ(ord_G, X, Δ)` for a log pair
`(X, Δ)` of quasi-projective varieties; neither the effectivity of `Δ` nor quasi-projectivity is
used, and they are not assumed.
[BCHM] work over `ℂ`; here the base field is an arbitrary perfect field `k`. Perfectness is needed:
the order of a rational top form along a prime divisor is only meaningful where the divisor is
generically smooth over `k`, which holds for every prime divisor of a normal variety over a perfect
field. Over an imperfect field two forms `ω` and `c • ω` may define the same canonical divisor
while `ord_G c ≠ 0` for a prime divisor `G` over `X`, and the log discrepancy along `G` then
depends on the form chosen.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.IsCommonResolution

open MMP.Mori MMP.Flips MMP.BCHM.RationalMap
open scoped WithZero

section Helpers

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_dd {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty centre on `X`. -/
private theorem hasNonemptyCenter_valuation_dd {k : Type u} [Field k] {X' : Scheme.{u}}
    {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] (E : ProperDivisorOver k sX') :
    HasNonemptyCenter k sX' E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  refine ⟨⟨E.Y, E.f ≫ sX', E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX' E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

section Forms

variable {k : Type u} [Field k] [PerfectField k] {X' Y' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']
  [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y']

open MMP.Positivity in
/-- For a proper birational morphism `f : Y → X` of normal varieties of dimension `n` and a
canonical divisor `K_Y` of `Y`, there is a nonzero rational top form `ω` on `X` with
`div_Y(f^*ω) = K_Y` and `div_X(ω) = f_* K_Y`. -/
private theorem exists_divisorOfForm_eq_transformDivisor_dd (hX : IsNormalVariety k sX')
    {f : Y' ⟶ X'} [LocallyOfFiniteType (f ≫ sX')] (hY : IsNormalVariety k (f ≫ sX')) [IsProper f]
    (hf : IsBirationalMorphism f) [IsDominant f] {n : ℕ} (hn : topologicalKrullDim X' = n)
    {KY : Divisor Y'} (hKY : KY.IsCanonicalDivisor (f ≫ sX') n) :
    ∃ ω : RationalPluriForms sX' n 1, ω ≠ 0 ∧
      divisorOfForm ω = Mori.RationalMap.transformDivisor (X := Y') f.toRationalMap KY ∧
      divisorOfForm (pullbackRationalPluriForms sX' f ω) = KY := by
  have hbij := hf.functionFieldMap_bijective
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX') hn
  obtain ⟨ω₁, hω₁0, hω₁⟩ := IsCanonicalDivisor.exists_ordForm_eq hY hKY
  let := functionFieldAlgebra sX'
  let := functionFieldAlgebra (f ≫ sX')
  let := functionFieldMapAlgebra f
  have := isScalarTower_functionFieldMap sX' f
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_bijective sX' f hbij hd
  obtain ⟨g, hg⟩ := hbij.2
    ((ZTensorPower.basis (basisOfSpanSingleton hω.2.1 hω.2.2) 1).repr ω₁ ())
  let τ : RationalPluriForms sX' n 1 :=
    g • ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) 1 ()
  have hpull : pullbackRationalPluriForms sX' f τ = ω₁ := by
    change pullbackForms (K := X'.functionField) (K' := Y'.functionField) 1 τ = ω₁
    rw [pullbackForms_eq hω, pullbackFormsAlong]
    simp only [τ, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    change functionFieldMap f g • _ = ω₁
    rw [hg]
    exact basis_unit_repr_smul _ ω₁
  refine ⟨τ, fun h0 => hω₁0 ?_, Finsupp.ext fun P => ?_, Finsupp.ext fun Γ => ?_⟩
  · rw [← hpull, h0]
    change pullbackForms (K := X'.functionField) (K' := Y'.functionField) 1 0 = 0
    rw [pullbackForms_eq hω, pullbackFormsAlong]
    simp
  · obtain ⟨E, heq, hiso, htr⟩ := exists_isIso_stalkMap_forall_transformDivisor_apply hX hY hf P
    rw [htr]
    change P.ordForm τ = KY.coeff E
    rw [← ordForm_pullbackRationalPluriForms_of_isIso f hbij hd E P heq τ, hpull, hω₁]
  · change Γ.ordForm _ = KY.coeff Γ
    rw [hpull, hω₁]

/-- **Compatible forms on a common resolution.** Let `φ : X ⤏ Y` be a birational contraction of
normal varieties of dimension `n` over a perfect field, `(W, p, q)` a common resolution and `K` a
canonical divisor of `X`. Then there are nonzero rational top forms `ω_X`, `ω_Y` with
`K = div ω_X`, `φ_* K = div ω_Y` a canonical divisor of `Y`, and
`div (p^* ω_X) = div (q^* ω_Y)`. -/
private theorem exists_forms_of_isCommonResolution_dd {U W : Scheme.{u}} {sY : Y' ⟶ Spec (.of k)}
    [LocallyOfFiniteType sY] [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {p : W ⟶ X'} {q : W ⟶ Y'} [LocallyOfFiniteType (p ≫ sX')] [LocallyOfFiniteType (q ≫ sY)]
    (hX : IsNormalVariety k sX') (hY : IsNormalVariety k sY) {π : X' ⟶ U} {πY : Y' ⟶ U}
    {φ : X'.RationalMap Y'} (hφ : IsBirationalContractionOver π πY φ)
    (hpq : IsCommonResolution sX' sY φ p q) {n : ℕ} {K : Divisor X'}
    (hK : K.IsCanonicalDivisor sX' n) :
    haveI := hpq.isBirationalMorphism_fst.isDominant
    haveI := hpq.isBirationalMorphism_snd.isDominant
    ∃ (ωX : RationalPluriForms sX' n 1) (ωY : RationalPluriForms sY n 1), ωX ≠ 0 ∧ ωY ≠ 0 ∧
      divisorOfForm ωX = K ∧ divisorOfForm ωY = Mori.RationalMap.transformDivisor φ K ∧
      (divisorOfForm ωY).IsCanonicalDivisor sY n ∧
      divisorOfForm (pullbackRationalPluriForms sX' p ωX) =
        divisorOfForm (pullbackRationalPluriForms sY q ωY) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety k (p ≫ sX') := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX' := hpq.comp_eq_comp
  have hWq : IsNormalVariety k (q ≫ sY) := by rwa [hss]
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : divisorOfForm ω = K := Finsupp.ext hω
  rw [← hKω] at hK
  obtain ⟨hKWc, hpush⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hX hω0 hK p hWp hpq.isBirationalMorphism_fst
  have hKWq : (divisorOfForm (pullbackRationalPluriForms sX' p ω)).IsCanonicalDivisor
      (q ≫ sY) n := by rwa [hss]
  have hn : topologicalKrullDim X' = n := hK.topologicalKrullDim_eq
  have hdW : topologicalKrullDim W = n := by
    haveI := hX.1
    haveI := hWp.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX' (p ≫ sX')
      hpq.isBirationalMorphism_fst).symm.trans hn
  have hnY : topologicalKrullDim Y' = n := by
    haveI := hY.1
    haveI := hWq.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨ωY, hωY0, hωYdiv, hωYpb⟩ := exists_divisorOfForm_eq_transformDivisor_dd hY hWq
    hpq.isBirationalMorphism_snd hnY hKWq
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  have hcanY : (divisorOfForm ωY).IsCanonicalDivisor sY n :=
    hK₀.of_linearlyEquivalent (by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hωY0)
  have hKY : divisorOfForm ωY = Mori.RationalMap.transformDivisor φ K := by
    apply Divisor.toRDivisor_injective
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX' p ω)))
    rw [transformDivisor_toRDivisor_dd, transformDivisor_toRDivisor_dd, hpush, hKω] at h1
    rw [hωYdiv, h1, transformDivisor_toRDivisor_dd]
  exact ⟨ω, ωY, hω0, hωY0, hKω, hKY, hcanY, hωYpb.symm⟩

end Forms

end Helpers

/-- **Discrepancies on a common resolution.** Let `φ : X ⤏ Y` be a birational contraction over
`U`, `(W, p, q)` a common resolution of `φ`, `h : V ⟶ W` a proper birational morphism from a
normal variety and `G` a prime divisor of `V`. Let `K_X` be a canonical divisor of `X`, `Δ` an
`ℝ`-divisor on `X`, `K_Y = φ_* K_X` and `Γ = φ_* Δ`. If `b_X = a_ℓ(ord_G, X, Δ)` and
`b_Y = a_ℓ(ord_G, Y, Γ)`, then the coefficient along `G` of the pull-back
`h^*(p^*(K_X + Δ) - q^*(K_Y + Γ))` is `b_Y - b_X`. -/
@[mmp "lem_bcv_model_discrepancy_difference"]
public theorem coeff_pullback_eq_sub_of_isLogDiscrepancy
    {k : Type u} [Field k] [PerfectField k] {X Y U W V : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    {h : V ⟶ W} [IsProper h] (hV : IsNormalVariety k (h ≫ p ≫ sX))
    (hh : IsBirationalMorphism h)
    {K : Divisor X} {Δ : RDivisor X} {pD qD : RDivisor W} {E : RDivisor V}
    (hpD : IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD)
    (hqD : IsRCartierPullback q
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD)
    (hE : IsRCartierPullback h (pD - qD) E) (G : Mori.PrimeDivisor V) {n : ℕ} {bX bY : ℝ}
    (hbX : haveI := hh.isDominant
      haveI := hpq.isBirationalMorphism_fst.isDominant
      IsLogDiscrepancy sX n K Δ (G.valuationOver (h ≫ p)) bX)
    (hbY : haveI := hh.isDominant
      haveI := hpq.isBirationalMorphism_snd.isDominant
      IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
        (Mori.RationalMap.transformDivisor φ Δ) (G.valuationOver (h ≫ q)) bY) :
    E.coeff G = bY - bX := by
  classical
  have hWp : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety k (q ≫ sY) := by rwa [hss]
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : CompactSpace W := by
    haveI := hWp.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsDominant h := hh.isDominant
  have hbX' : IsLogDiscrepancy sX n K Δ (G.valuationOver (h ≫ p)) bX := hbX
  have hbY' : IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ Δ) (G.valuationOver (h ≫ q)) bY := hbY
  obtain ⟨aX, haX, rfl⟩ := hbX'
  obtain ⟨aY, haY, rfl⟩ := hbY'
  obtain ⟨hK, hKΔ, -, EX, ωX', mX, rX, LX, -, -, hwX⟩ := id haX
  obtain ⟨-, -, -, EY, ωY', mY, rY, LY, -, -, hwY⟩ := id haY
  have hX : IsNormalVariety k sX := hwX.1
  have hY : IsNormalVariety k sY := hwY.1
  obtain ⟨ωX, ωY, hωX0, hωY0, hωXK, hKY, hKYc, hωpq⟩ :=
    exists_forms_of_isCommonResolution_dd hX hY hφ hpq hK
  subst hωXK
  have hsumY : Divisor.toRDivisor (divisorOfForm ωY) + Mori.RationalMap.transformDivisor φ Δ =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor (divisorOfForm ωX) + Δ) := by
    rw [map_add, transformDivisor_toRDivisor_dd, hKY]
  rw [← hsumY] at hqD
  rw [← hKY] at haY
  let EW : ProperDivisorOver k (p ≫ sX) := ⟨⟨V, h, hV, hh, G⟩, inferInstance⟩
  have hvalp : G.valuationOver (h ≫ p) = (G.valuationOver h).comap (functionFieldMap p) :=
    Valuation.ext fun t => congrArg _
      (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply h p t).symm
  have hvalq : G.valuationOver (h ≫ q) = (G.valuationOver h).comap (functionFieldMap q) :=
    Valuation.ext fun t => congrArg _
      (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply h q t).symm
  have hEW : EW.valuation = G.valuationOver h := rfl
  obtain ⟨m, r, L, L', hLc, hD, hpb, hG⟩ := id hE
  have hμ : IsMultiplicityAlong (p ≫ sX) (pD - qD) r L (G.valuationOver h) EW (E.coeff G) :=
    ⟨hWp, hEW ▸ hasNonemptyCenter_valuation_dd EW, hEW, hLc, hD, L', hpb,
      by rw [hG]; exact coeff_sum_smul_toRDivisor r L' G⟩
  rw [hvalp] at haX
  rw [hvalq] at haY
  have hiff := (MMP.Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add hX hY hpq
    hωX0 hωY0 hK hKYc hωpq hpD hqD hμ (1 + aX)).mp ⟨aX, haX, rfl⟩
  obtain ⟨a₂, ha₂, hb₂⟩ := hiff
  linarith [haY.eq ha₂]

end MMP.Mori.IsCommonResolution
