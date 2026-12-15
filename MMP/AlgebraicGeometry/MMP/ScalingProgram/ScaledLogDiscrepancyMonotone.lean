module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepCommonResolution
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepDescent
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepQFactorial
public import MMP.AlgebraicGeometry.Singularities.Dlt.QFactorialKltPerturbation
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionLogDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Log discrepancies of the scaled pair do not decrease along a minimal model program step

Let `(X, Δ)` be a dlt pair, `C` an `ℝ`-divisor on `X`, `φ : X ⤏ Y` a step of the minimal model
program for `K_X + Δ` over `U` with ray `R`, and `μ ≥ 0` a real number with
`(K_X + Δ + μ C) · R = 0`. Then for `0 ≤ t ≤ μ` and every divisor `ν` of `k(X) = k(Y)`,
`a_ℓ(ν, X, Δ + t C) ≤ a_ℓ(ν, Y, φ_* Δ + t φ_* C)`.

For `μ = 0` this is the case `t = 0`, i.e. `BCHM.IsMMPStep.le_of_isLogDiscrepancy`. For
`μ > 0` put `s = t / μ ∈ [0, 1]` and `G = K_X + Δ + μ C`. On a common resolution `(W, p, q)` of
`φ` the divisor `E = p^*(K_X + Δ) - q^*(K_Y + φ_* Δ)` is effective, and since `G · R = 0` the
divisor `G` descends to the base `Z` of the contraction, so that `p^* G = q^* φ_* G`. As
`K_X + Δ + t C = (1 - s)(K_X + Δ) + s G`, this gives
`p^*(K_X + Δ + t C) - q^*(K_Y + φ_* Δ + t φ_* C) = (1 - s) E ≥ 0`, and comparing log
discrepancies on `W` gives the claim.

## Main results

* `BCHM.IsMMPStep.le_of_isLogDiscrepancy_add_smul`:
  `a_ℓ(ν, X, Δ + t C) ≤ a_ℓ(ν, Y, φ_* Δ + t φ_* C)`.

## Implementation notes

The condition `(K_X + Δ + μ C) · R = 0` is given, as in `BCHM.IsMMPStep`, by a presentation
`K_X + Δ + μ C = ∑ⱼ rⱼ Lⱼ` by Cartier divisors `Lⱼ` with `∑ⱼ rⱼ deg_u 𝒪_X(Lⱼ) = 0` for every
`u ∈ R`; here `K_X` is the canonical divisor `K` of the step.

The function fields are identified through the field homomorphism `θ : k(Y) → k(X)` induced by
`φ`: `Spec θ` followed by the generic point of `Y` is the generic point of `φ`. A divisor `ν` of
`k(X)` is then the divisor `ν ∘ θ` of `k(Y)`.

Log discrepancies are the predicate `Flips.IsLogDiscrepancy` on their value, and the
statement compares any two values. Each value carries that `ν` has nonempty centre on the variety
and that the adjoint divisor is `ℝ`-Cartier for the canonical divisor it is computed with. The
log discrepancy on `Y` is computed with an arbitrary canonical divisor `K_Y`, as log
discrepancies do not depend on the canonical divisor chosen.

As in [BCHM], the varieties are over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

universe u

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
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

/-- Scaling `t = s μ` writes `K + Δ + t C` as the convex combination of `K + Δ` and
`K + Δ + μ C`, compatibly with the push-forward along a rational map. -/
private theorem toRDivisor_add_smul_eq_aux {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') (Δ C : RDivisor X') {s t μ : ℝ} (hts : t = s * μ) :
    Divisor.toRDivisor D + (Δ + t • C) =
        (1 - s) • (Divisor.toRDivisor D + Δ) + s • (Divisor.toRDivisor D + Δ + μ • C) ∧
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) +
          (Mori.RationalMap.transformDivisor φ Δ + t • Mori.RationalMap.transformDivisor φ C) =
        (1 - s) • (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) +
          Mori.RationalMap.transformDivisor φ Δ) +
          s • Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D + Δ + μ • C) := by
  subst hts
  have hφG : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D + Δ + μ • C) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) +
        Mori.RationalMap.transformDivisor φ Δ + μ • Mori.RationalMap.transformDivisor φ C := by
    rw [map_add, map_add, transformDivisor_toRDivisor_aux]
    congr 1
    exact (Mori.RationalMap.transformDivisorₗ ℝ φ).map_smul μ C
  exact ⟨by module, by rw [hφG]; module⟩

/-- `toRDivisor` is injective. -/
private theorem toRDivisor_injective_aux {X' : Scheme.{u}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty centre on `X`. -/
private theorem hasNonemptyCenter_valuation_aux {k : Type u} [Field k] {X' : Scheme.{u}}
    {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] (E : ProperDivisorOver k sX') :
    HasNonemptyCenter k sX' E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  refine ⟨⟨E.Y, E.f ≫ sX', E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX' E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

section Presentation

variable {k : Type u} [Field k] {X' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']

/-- Every presentation `G = ∑ r_j L_j` by Cartier divisors and every divisor `E` over `X`
realizing `F` compute some multiplicity `mult_F(G)`: the pull-backs of the `L_j` to `E.Y` exist. -/
private theorem exists_isMultiplicityAlong_aux {G : RDivisor X'} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X'} {F : Valuation X'.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX'}
    (hX : IsNormalVariety k sX') (hF : HasNonemptyCenter k sX' F) (hE : E.valuation = F)
    (hc : ∀ j, (L j).IsCartier) (hG : G = ∑ j, r j • Divisor.toRDivisor (L j)) :
    ∃ μ, IsMultiplicityAlong sX' G r L F E μ := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : IsProper E.f := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose M hM using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hc j)
  exact ⟨_, hX, hF, hE, hc, hG, M, fun j => ⟨_, hM j⟩, rfl⟩

end Presentation

section Forms

variable {k : Type u} [Field k] [PerfectField k] {X' Y' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']
  [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y']

open MMP.Positivity in
/-- For a proper birational morphism `f : Y → X` of normal varieties of dimension `n` and a
canonical divisor `K_Y` of `Y`, there is a nonzero rational top form `ω` on `X` with
`div_Y(f^*ω) = K_Y` and `div_X(ω) = f_* K_Y`. -/
private theorem exists_divisorOfForm_eq_transformDivisor_aux (hX : IsNormalVariety k sX')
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
private theorem exists_forms_of_isCommonResolution_aux {U W : Scheme.{u}} {sY : Y' ⟶ Spec (.of k)}
    [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {p : W ⟶ X'} {q : W ⟶ Y'} [LocallyOfFiniteType (p ≫ sX')] [LocallyOfFiniteType (q ≫ sY)]
    (hX : IsNormalVariety k sX') (hY : IsNormalVariety k sY) {π : X' ⟶ U} {πY : Y' ⟶ U}
    {φ : X'.RationalMap Y'} (hφ : RationalMap.IsBirationalContractionOver π πY φ)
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
      (q ≫ sY) n := by rw [hss]; exact hKWc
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
  obtain ⟨ωY, hωY0, hωYdiv, hωYpb⟩ := exists_divisorOfForm_eq_transformDivisor_aux hY hWq
    hpq.isBirationalMorphism_snd hnY hKWq
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  have hcanY : (divisorOfForm ωY).IsCanonicalDivisor sY n :=
    hK₀.of_linearlyEquivalent (by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hωY0)
  have hKY : divisorOfForm ωY = Mori.RationalMap.transformDivisor φ K := by
    apply toRDivisor_injective_aux
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX' p ω)))
    rw [transformDivisor_toRDivisor_aux, transformDivisor_toRDivisor_aux, hpush, hKω] at h1
    rw [hωYdiv, h1, transformDivisor_toRDivisor_aux]
  exact ⟨ω, ωY, hω0, hωY0, hKω, hKY, hcanY, hωYpb.symm⟩

end Forms

/-- A real number `0 ≤ t ≤ μ` is `s * μ` for some `s ∈ [0, 1]`. -/
public theorem exists_scaling_parameter {t μ : ℝ} (hμ : 0 ≤ μ) (ht₀ : 0 ≤ t) (htμ : t ≤ μ) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ t = s * μ := by
  rcases hμ.eq_or_lt with h0 | hpos
  · have : t = 0 := le_antisymm (h0 ▸ htμ) ht₀
    exact ⟨0, le_rfl, zero_le_one, by simp [this]⟩
  · exact ⟨t / μ, div_nonneg ht₀ hμ, (div_le_one hpos).2 htμ, by field_simp⟩

end Aux

section Pullbacks

variable {X Y W : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
  [IsNormal Y] [IsLocallyNoetherian W] [IsNormal W]

/-- Two `ℝ`-divisors `A` on `X` and `B` on `Y` have a *common pull-back* to `W` along `p` and `q`
if there is one `ℝ`-divisor on `W` which is `p^* A` and `q^* B`. -/
private def HasCommonPullback (p : W ⟶ X) (q : W ⟶ Y) (A : RDivisor X) (B : RDivisor Y) : Prop :=
  ∃ G : RDivisor W, IsRCartierPullback p A G ∧ IsRCartierPullback q B G

private theorem HasCommonPullback.zero (p : W ⟶ X) (q : W ⟶ Y) : HasCommonPullback p q 0 0 :=
  ⟨0, ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun j => j.elim0, by simp⟩,
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun j => j.elim0, by simp⟩⟩

private theorem HasCommonPullback.add {p : W ⟶ X} {q : W ⟶ Y} {A A' : RDivisor X}
    {B B' : RDivisor Y} (h : HasCommonPullback p q A B) (h' : HasCommonPullback p q A' B') :
    HasCommonPullback p q (A + A') (B + B') := by
  obtain ⟨G, h1, h2⟩ := h
  obtain ⟨G', h1', h2'⟩ := h'
  refine ⟨G + G', ?_, ?_⟩
  · simpa using h1.smul_add_smul h1' 1 1
  · simpa using h2.smul_add_smul h2' 1 1

private theorem HasCommonPullback.smul {p : W ⟶ X} {q : W ⟶ Y} {A : RDivisor X} {B : RDivisor Y}
    (h : HasCommonPullback p q A B) (a : ℝ) : HasCommonPullback p q (a • A) (a • B) := by
  obtain ⟨G, h1, h2⟩ := h
  refine ⟨a • G, ?_, ?_⟩
  · simpa using h1.smul_add_smul h1 a 0
  · simpa using h2.smul_add_smul h2 a 0

private theorem HasCommonPullback.sum {p : W ⟶ X} {q : W ⟶ Y} {ι : Type*} (s : Finset ι)
    {A : ι → RDivisor X} {B : ι → RDivisor Y} (h : ∀ i ∈ s, HasCommonPullback p q (A i) (B i)) :
    HasCommonPullback p q (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasCommonPullback.zero p q
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- If `A` and `B` are the pull-backs of one `ℝ`-Cartier divisor `D` along `f` and `f_Y`, and
`p ≫ f = q ≫ f_Y`, then `A` and `B` have a common pull-back along `p` and `q`. -/
private theorem hasCommonPullback_of_isRCartierPullback {X Y W Z : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [CompactSpace W] {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {fY : Y ⟶ Z}
    [IsDominant p] [IsDominant q] [IsDominant f] [IsDominant fY] (hh : p ≫ f = q ≫ fY)
    {D : RDivisor Z} {A : RDivisor X} {B : RDivisor Y} (hA : IsRCartierPullback f D A)
    (hB : IsRCartierPullback fY D B) : HasCommonPullback p q A B := by
  have hc : IsCartierCombination A := by
    obtain ⟨m, r, L, L', hLc, -, hpb, rfl⟩ := hA
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hLc j), rfl⟩
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback p hc
  have h1 := IsRCartierPullback.comp hA hG
  rw [hh] at h1
  exact ⟨G, hG, (IsRCartierPullback.comp_iff hB).1 h1⟩

/-- The pull-back of a principal divisor is the principal divisor of the pulled-back function. -/
private theorem isRCartierPullback_toRDivisor_principalDivisor {X Z : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Z] [IsLocallyNoetherian Z]
    [IsNormal Z] [CompactSpace X] [CompactSpace Z] {f : X ⟶ Z} [IsDominant f]
    (χ : (RationalFunctions Z)ˣ)
    {ψ : (RationalFunctions X)ˣ} (h : ∃ h, pullbackRationalFunction f χ h = ψ) :
    IsRCartierPullback f (Divisor.toRDivisor (Mori.principalDivisor χ))
      (Divisor.toRDivisor (Mori.principalDivisor ψ)) := by
  obtain ⟨hB, rfl⟩ := h
  exact ⟨1, fun _ => 1, fun _ => Mori.principalDivisor χ, fun _ => Mori.principalDivisor _,
    fun _ => Divisor.isCartier_principalDivisor χ, by simp,
    fun _ => ⟨hB, Divisor.isPullback_principalDivisor χ hB⟩, by simp⟩

/-- Two `ℝ`-divisors differing from pull-backs of one `ℝ`-Cartier divisor on `Z` by the same
combination of principal divisors have a common pull-back along `p` and `q`. -/
private theorem hasCommonPullback_add_sum_smul_principalDivisor {X Y W Z : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {fY : Y ⟶ Z}
    [IsDominant p] [IsDominant q] [IsDominant f] [IsDominant fY] (hh : p ≫ f = q ≫ fY)
    {D : RDivisor Z} {GX : RDivisor X} {GY : RDivisor Y} {m : ℕ} {c : Fin m → ℝ}
    {χ : Fin m → (RationalFunctions Z)ˣ} {ψ : Fin m → (RationalFunctions X)ˣ}
    {ψY : Fin m → (RationalFunctions Y)ˣ} (hGX : IsRCartierPullback f D GX)
    (hGY : IsRCartierPullback fY D GY)
    (hψ : ∀ i, ∃ h, pullbackRationalFunction f (χ i) h = ψ i)
    (hψY : ∀ i, ∃ h, pullbackRationalFunction fY (χ i) h = ψY i) :
    HasCommonPullback p q (GX + ∑ i, c i • Divisor.toRDivisor (Mori.principalDivisor (ψ i)))
      (GY + ∑ i, c i • Divisor.toRDivisor (Mori.principalDivisor (ψY i))) :=
  (hasCommonPullback_of_isRCartierPullback hh hGX hGY).add
    (HasCommonPullback.sum Finset.univ fun i _ =>
      (hasCommonPullback_of_isRCartierPullback hh
        (isRCartierPullback_toRDivisor_principalDivisor (χ i) (hψ i))
        (isRCartierPullback_toRDivisor_principalDivisor (χ i) (hψY i))).smul (c i))

/-- A pull-back of an `ℝ`-Cartier divisor is a combination of Cartier divisors. -/
private theorem isCartierCombination_of_isRCartierPullback_aux {X W : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian W] [IsNormal W] {g : W ⟶ X}
    {G : RDivisor X} {G' : RDivisor W} (h : IsRCartierPullback g G G') :
    IsCartierCombination G' := by
  obtain ⟨m, r, L, L', hLc, -, hpb, rfl⟩ := h
  exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hLc j), rfl⟩

/-- A difference of `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_sub_aux {W : Scheme.{0}} [IsLocallyNoetherian W]
    [IsNormal W] {G₁ G₂ : RDivisor W} (h₁ : IsCartierCombination G₁)
    (h₂ : IsCartierCombination G₂) : IsCartierCombination (G₁ - G₂) := by
  obtain ⟨m₁, r₁, L₁, hL₁, rfl⟩ := h₁
  obtain ⟨m₂, r₂, L₂, hL₂, rfl⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append r₁ (-r₂), Fin.append L₁ L₂, fun j => ?_, ?_⟩
  · refine Fin.addCases (motive := fun j => (Fin.append L₁ L₂ j).IsCartier) (fun i => ?_)
      (fun i => ?_) j
    · simpa using hL₁ i
    · simpa using hL₂ i
  · simp [Fin.sum_univ_add, sub_eq_add_neg, neg_smul, Finset.sum_neg_distrib]

/-- Interpolating between two pairs of pull-backs along `p` and `q`, the second pair sharing the
pull-back `pG`, gives pull-backs whose difference is `ℝ`-Cartier, and effective if the
difference of the first pair is. -/
public theorem isRCartierPullback_interpolate {p : W ⟶ X} {q : W ⟶ Y} {A₀ A₁ : RDivisor X}
    {B₀ B₁ : RDivisor Y} {pD qD pG : RDivisor W} (hpD : IsRCartierPullback p A₀ pD)
    (hqD : IsRCartierPullback q B₀ qD) (hpG : IsRCartierPullback p A₁ pG)
    (hqG : IsRCartierPullback q B₁ pG) {s : ℝ} (hs : s ≤ 1) (hE : 0 ≤ pD - qD) :
    IsRCartierPullback p ((1 - s) • A₀ + s • A₁) ((1 - s) • pD + s • pG) ∧
      IsRCartierPullback q ((1 - s) • B₀ + s • B₁) ((1 - s) • qD + s • pG) ∧
      0 ≤ ((1 - s) • pD + s • pG) - ((1 - s) • qD + s • pG) ∧
      IsCartierCombination (((1 - s) • pD + s • pG) - ((1 - s) • qD + s • pG)) := by
  have hp := hpD.smul_add_smul hpG (1 - s) s
  have hq := hqD.smul_add_smul hqG (1 - s) s
  refine ⟨hp, hq, ?_, isCartierCombination_sub_aux (isCartierCombination_of_isRCartierPullback_aux hp)
    (isCartierCombination_of_isRCartierPullback_aux hq)⟩
  have hdiff : ((1 - s) • pD + s • pG) - ((1 - s) • qD + s • pG) = (1 - s) • (pD - qD) := by
    module
  rw [hdiff]
  exact smul_nonneg (by linarith) hE

end Pullbacks

/-- Both `f` and `fY` of a step of the minimal model program are dominant. -/
public theorem IsMMPStep.isDominant_and_isDominant
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral Z] [IsNormal Z] [LocallyOfFiniteType sZ] [IsLocallyNoetherian Z]
    [QuasiCompact sX] [QuasiCompact sY] [QuasiCompact sZ] [CompactSpace Z]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) :
    IsDominant f ∧ IsDominant fY := by
  rcases h.divisorial_or_flip with ⟨hdv, hiso, -⟩ | hfl
  · haveI := hiso
    have hbf : IsBirationalMorphism f := (IsBirationalContraction.surjective_and_isBirational
      (k := ℂ) hdv.isBirationalContraction).2
    exact ⟨hbf.isDominant, inferInstance⟩
  · have hbf : IsBirationalMorphism f :=
      IsSmall.isBirationalMorphism sZ sX hfl.isFlippingContraction.isSmall
    have hbfY : IsBirationalMorphism fY :=
      IsSmall.isBirationalMorphism sZ sY hfl.isFlip.isSmall
    exact ⟨hbf.isDominant, hbfY.isDominant⟩

/-- A divisor over `X` is realized on a common resolution `W` of a rational map `φ : X ⤏ Y`
compatibly with the identification `θ : k(Y) → k(X)` of function fields. -/
private theorem exists_properDivisorOver_valuation_comap_eq {X Y W : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {φ : X.RationalMap Y}
    [IsIntegral X] [IsIntegral Y] [IsIntegral W] {p : W ⟶ X} {q : W ⟶ Y}
    [IsProper p] [IsDominant p] [IsDominant q]
    (hXv : AlgebraicGeometry.IsVariety ℂ sX) (hWv : AlgebraicGeometry.IsVariety ℂ (p ≫ sX))
    (hpq : IsCommonResolution sX sY φ p q) (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) {ν : Valuation X.functionField ℤᵐ⁰} (E₀ : ProperDivisorOver ℂ sX)
    (hE₀ : E₀.valuation = ν) :
    ∃ D₁ : ProperDivisorOver ℂ (p ≫ sX), D₁.valuation.comap (functionFieldMap p) = ν ∧
      D₁.valuation.comap (functionFieldMap q) = ν.comap θ := by
  obtain ⟨-, -, hpb, -, -, -, h', hinv, hq⟩ := id hpq
  obtain ⟨D₁, hD₁, -⟩ :=
    ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hXv p hWv hpb E₀
  have hDν : D₁.valuation.comap (functionFieldMap p) = ν := hD₁.trans hE₀
  refine ⟨D₁, hDν, ?_⟩
  ext y
  have hy := Helpers_lem_voc_sections_non_positive.functionFieldMap_apply_eq_of_ht φ p q h' hinv
    hq θ hθ y
  rw [← hDν]
  change D₁.valuation (functionFieldMap q y) = D₁.valuation (functionFieldMap p (θ y))
  rw [hy]

/-- Two log discrepancies of the same valuation with respect to the same `ℝ`-divisor agree. -/
private theorem eq_of_isLogDiscrepancy_aux {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {n n' : ℕ} {K₁ K₂ : Divisor Y} {Γ : RDivisor Y} {ν : Valuation Y.functionField ℤᵐ⁰}
    {b₁ b₂ : ℝ} (h₁ : IsLogDiscrepancy sY n' K₁ Γ ν b₁) (h₂ : IsLogDiscrepancy sY n K₂ Γ ν b₂) :
    b₁ = b₂ := by
  obtain ⟨a₁, ⟨-, -, -, E₁, ω₁, m₁', r₁', L₁'', hE₁, -, hw₁⟩, hb₁⟩ := h₁
  obtain ⟨a₂, ⟨-, -, -, E₂, ω₂, m₂', r₂', L₂'', hE₂, -, hw₂⟩, hb₂⟩ := h₂
  have hnn : n' = n := by exact_mod_cast hw₁.2.1.symm.trans hw₂.2.1
  subst hnn
  have := hw₁.eq hw₂ (hE₁.trans hE₂.symm)
  linarith

/-- Let `(X, Δ)` be a dlt pair with canonical divisor `K`, `C` an `ℝ`-divisor on `X`,
`φ : X ⤏ Y` a step of the minimal model program for `K + Δ` over `U` with extremal ray `R`,
and `μ ≥ 0` with `(K + Δ + μ C) · R = 0`. For `0 ≤ t ≤ μ`, `θ : k(Y) → k(X)` the
identification of function fields induced by `φ` and `ν` a divisor of `k(X)`,
`a_ℓ(ν, X, Δ + t C) ≤ a_ℓ(ν, Y, φ_* Δ + t φ_* C)`, the log discrepancy on `Y` being computed
with any canonical divisor `K_Y` for which it is defined. -/
@[mmp "lem_bsl_scaling_step_monotone"]
public theorem IsMMPStep.le_of_isLogDiscrepancy_add_smul
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hΔ : IsDivisoriallyLogTerminal sX Δ) {C : RDivisor X} {μ : ℝ} (hμ : 0 ≤ μ)
    (hG : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor K + Δ + μ • C = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R,
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) = 0)
    {t : ℝ} (ht₀ : 0 ≤ t) (htμ : t ≤ μ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n' : ℕ} {KY : Divisor Y} {ν : Valuation X.functionField ℤᵐ⁰} {b b' : ℝ}
    (hb : IsLogDiscrepancy sX n K (Δ + t • C) ν b)
    (hb' : IsLogDiscrepancy sY n' KY
      (Mori.RationalMap.transformDivisor φ Δ + t • Mori.RationalMap.transformDivisor φ C)
      (ν.comap θ) b') :
    b ≤ b' := by
  classical
  have hc := h.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hZn : IsNormalVariety ℂ sZ := hc.isNormalVariety_target
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hYn.1
  have hZv : AlgebraicGeometry.IsVariety ℂ sZ := hZn.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : IsNormal Z := hZn.2
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  obtain ⟨s, hs0, hs1, hts⟩ := exists_scaling_parameter hμ ht₀ htμ
  obtain ⟨a, ⟨hK, hKΔ, hcen, E₀, -, -, -, -, hE₀, -, -⟩, -⟩ := id hb
  have hklt := hΔ.isKawamataLogTerminal_sub_smul_roundDown h.isQFactorial hK one_pos le_rfl
  have hYq := h.isQFactorial_target hklt
  have hKYcc : IsCartierCombination (Divisor.toRDivisor
      (Mori.RationalMap.transformDivisor φ K) + Mori.RationalMap.transformDivisor φ Δ) :=
    hYq.isCartierCombination _
  obtain ⟨W, p, q, hpq, hsm, hh, hWln, hWn, hWc, pD, qD, ZE, hpD, hqD, heff, -, -, -, -⟩ :=
    h.exists_isCommonResolution hKYcc
  haveI := hWln
  haveI := hWn
  haveI := hWc
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hW.1.toLocallyOfFiniteType
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hpq.comp_eq_comp]
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  obtain ⟨hdf, hdfY⟩ := h.isDominant_and_isDominant
  haveI := hdf
  haveI := hdfY
  obtain ⟨ωX, ωY, hωX0, hωY0, hωXK, hKY, hKYc, hωpq⟩ :=
    exists_forms_of_isCommonResolution_aux hXn hYn h.isBirationalContractionOver hpq hK
  subst hωXK
  obtain ⟨Dz, GX, GY, m, c, χ, ψ, ψY, hGX, hGY, hψ, hψY, hGeq, hGYeq⟩ :=
    h.exists_isRCartierPullback_add_sum_smul_principalDivisor hklt hG
  have hcpG := hasCommonPullback_add_sum_smul_principalDivisor hh hGX hGY hψ hψY (c := c)
  rw [← hGeq, ← hGYeq] at hcpG
  obtain ⟨pG, hpG, hqG⟩ := hcpG
  obtain ⟨hA, hB⟩ := toRDivisor_add_smul_eq_aux φ (divisorOfForm ωX) Δ C hts
  obtain ⟨hpD₀, hqD₀, hE, hCC⟩ := isRCartierPullback_interpolate hpD hqD hpG hqG hs1
    (DivisorWithCoeffs.isEffective_iff_nonneg.1 heff)
  have hpD' : IsRCartierPullback p
      (Divisor.toRDivisor (divisorOfForm ωX) + (Δ + t • C)) ((1 - s) • pD + s • pG) := by
    rwa [hA]
  have hqD' : IsRCartierPullback q
      (Divisor.toRDivisor (divisorOfForm ωY) +
        (Mori.RationalMap.transformDivisor φ Δ + t • Mori.RationalMap.transformDivisor φ C))
      ((1 - s) • qD + s • pG) := by
    rwa [hKY, hB]
  obtain ⟨D₁, hDν, hDθ⟩ := exists_properDivisorOver_valuation_comap_eq hXv hW.1 hpq θ hθ E₀ hE₀
  have hcenW : HasNonemptyCenter ℂ (p ≫ sX) D₁.valuation := hasNonemptyCenter_valuation_aux D₁
  obtain ⟨m₃, r₃, L₃, hL₃, hCCeq⟩ := hCC
  obtain ⟨μ', hμ'⟩ := exists_isMultiplicityAlong_aux
    (G := ((1 - s) • pD + s • pG) - ((1 - s) • qD + s • pG)) (r := r₃) (L := L₃) (E := D₁) hW
    hcenW rfl hL₃ (by simpa only [toRDivisor_eq_mapCoeffs] using hCCeq)
  have hμ0 : 0 ≤ μ' := hμ'.nonneg hE
  have hb2 : IsLogDiscrepancy sX n (divisorOfForm ωX) (Δ + t • C)
      (D₁.valuation.comap (functionFieldMap p)) b := by
    rwa [hDν]
  have h3 := (MMP.Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add hXn hYn hpq
    hωX0 hωY0 hK hKYc hωpq hpD' hqD' hμ' b).mp hb2
  rw [hDθ] at h3
  linarith [eq_of_isLogDiscrepancy_aux hb' h3]

end MMP.BCHM
