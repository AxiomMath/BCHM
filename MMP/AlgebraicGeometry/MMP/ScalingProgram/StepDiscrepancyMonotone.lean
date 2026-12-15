module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionLogDiscrepancy
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepBirationalContraction
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepTargetProjective
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Morphisms.Birational.ResolveFinitelyManyMaps
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Divisor.Negativity.ProperBirational
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.MMP.Flip.FlippedCurveDiscrepancy
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfForm
public import MMP.AlgebraicGeometry.Singularities.DivisorOverRealization
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Log discrepancies do not decrease along a step of the minimal model program

Let `φ : X ⤏ Y` be a step of the minimal model program for `K_X + Δ` over `U`
(`BCHM.IsMMPStep`) such that `K_Y + φ_* Δ` is `ℝ`-Cartier, and let `ν` be a divisor of
`k(X) = k(Y)`. Then `a_ℓ(ν, X, Δ) ≤ a_ℓ(ν, Y, φ_* Δ)`.

On a common resolution `(W, p, q)` of `φ`, the `ℝ`-divisor
`E = p^*(K_X + Δ) - q^*(K_Y + φ_* Δ)` is effective, by the negativity lemma: `-E` is nef over
`Y`, because `-(K_X + Δ)` is nef over the base `Z` of the contraction and `K_Y + φ_* Δ` is nef over
`Z`, and `q_* E = 0`. The divisor `ν` has a model on `W`, and
`a_ℓ(ν, Y, φ_* Δ) = a_ℓ(ν, X, Δ) + mult_ν(E)` with `mult_ν(E) ≥ 0`.

## Main results

* `BCHM.IsMMPStep.le_of_isLogDiscrepancy`: `a_ℓ(ν, X, Δ) ≤ a_ℓ(ν, Y, φ_* Δ)`.

## Implementation notes

The function fields are identified through the field homomorphism `θ : k(Y) → k(X)` induced by
`φ`: `Spec θ` followed by the generic point of `Y` is the generic point of `φ`,
`AlgebraicGeometry.Scheme.RationalMap.fromFunctionField`. A divisor `ν` of `k(X)` is then the
divisor `ν ∘ θ` of `k(Y)`.

Log discrepancies are the predicate `Flips.IsLogDiscrepancy` on their value, and the
statement compares any two values. Each value carries that `ν` has nonempty centre on the
variety (so that `ν` is a divisor of the function field) and that `K + Δ` is `ℝ`-Cartier for the
canonical divisor it is computed with; in particular the hypothesis that `K_Y + φ_* Δ` is
`ℝ`-Cartier is part of the hypothesis on the value `a_ℓ(ν, Y, φ_* Δ)`. The log discrepancy on
`X` is computed with the canonical divisor `K` of the step; the canonical divisor `K_Y` of `Y`
is arbitrary, not necessarily `φ_* K`, as log discrepancies do not depend on the canonical
divisor chosen.

The common resolution is a normal one, with proper birational morphisms to `X` and `Y`: the
negativity lemma holds over any field for proper birational morphisms of normal varieties, so no
smoothness of the resolution is needed.

The base field is a perfect field `k`, over which log discrepancies are well defined; [BCHM]
works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6 and §3.10
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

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
  have hWq : IsNormalVariety k (q ≫ sY) := by rw [hss]; exact hWp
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

section Nef

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X]

/-- A presentation of a divisor by Cartier divisors computes some intersection number. -/
private theorem exists_isRIntersectionNumber_aux {D : RDivisor X} {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sX) :
    ∃ x, IsRIntersectionNumber k sX D r L C x := by
  choose d hd using fun j =>
    exists_isCartierIntersectionNumber (k := k) (sX := sX) C (L j) (hL j)
  exact ⟨_, hL, d, hD, hd, rfl⟩

/-- A sum of divisors nef over `g` is nef over `g`. -/
private theorem isRelativelyNef_add_aux {g : X ⟶ Y} {D₁ D₂ : RDivisor X}
    (h₁ : IsRelativelyNef k sX g D₁) (h₂ : IsRelativelyNef k sX g D₂) :
    IsRelativelyNef k sX g (D₁ + D₂) := by
  obtain ⟨m₁, r₁, L₁, hL₁, hD₁, hn₁⟩ := h₁
  obtain ⟨m₂, r₂, L₂, hL₂, hD₂, hn₂⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append r₁ r₂, Fin.append L₁ L₂,
    Fin.addCases (fun i => by simpa using hL₁ i) (fun i => by simpa using hL₂ i), ?_,
    fun C hC x hx => ?_⟩
  · rw [Fin.sum_univ_add, hD₁, hD₂]
    simp only [Fin.append_left, Fin.append_right]
  · obtain ⟨x₁, e₁⟩ := exists_isRIntersectionNumber_aux r₁ L₁ hL₁ hD₁ C
    obtain ⟨x₂, e₂⟩ := exists_isRIntersectionNumber_aux r₂ L₂ hL₂ hD₂ C
    have hsum := (IsRIntersectionNumber.eq_and_linear k sX C).2 D₁ D₂ r₁ L₁ r₂ L₂ _ _ 1 1 e₁ e₂
    simp only [one_smul, one_mul] at hsum
    rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx hsum]
    exact add_nonneg (hn₁ C hC _ e₁) (hn₂ C hC _ e₂)

/-- A proper curve has a point in its closure other than its generic point. -/
private theorem exists_mem_closure_ne_of_properCurve_aux (C : ProperCurve sX) :
    ∃ y ∈ closure ({C.point} : Set X), y ≠ C.point := by
  by_contra hcon
  push Not at hcon
  have : Subsingleton C.scheme := ⟨fun a b => C.ι.isEmbedding.injective (by
    have ha : C.ι a ∈ closure ({C.point} : Set X) := by rw [← C.range_ι]; exact ⟨a, rfl⟩
    have hb : C.ι b ∈ closure ({C.point} : Set X) := by rw [← C.range_ι]; exact ⟨b, rfl⟩
    rw [hcon _ ha, hcon _ hb])⟩
  have h0 := topologicalKrullDim_zero_of_discreteTopology C.scheme
  rw [C.dim_eq] at h0
  exact absurd h0 (by decide)

/-- Every `ℝ`-Cartier divisor is nef over an isomorphism: no proper curve is contracted. -/
private theorem isRelativelyNef_of_isIso_aux {D : RDivisor X} (hD : IsCartierCombination D)
    (g : X ⟶ Y) [IsIso g] : IsRelativelyNef k sX g D := by
  obtain ⟨m, r, L, hL, hDe⟩ := hD
  refine ⟨m, r, L, hL, by simpa only [toRDivisor_eq_mapCoeffs] using hDe, fun C hC x _ => ?_⟩
  exfalso
  obtain ⟨y, hy, hne⟩ := exists_mem_closure_ne_of_properCurve_aux C
  exact hne (g.isOpenEmbedding.injective (hC y hy))

end Nef

section Cartier

variable {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]

/-- A sum of `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_add_aux {D₁ D₂ : RDivisor Y} (h₁ : IsCartierCombination D₁)
    (h₂ : IsCartierCombination D₂) : IsCartierCombination (D₁ + D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Changing a canonical divisor by a linearly equivalent one preserves `ℝ`-Cartierness of
`K + D`. -/
private theorem isCartierCombination_of_linearlyEquivalent_aux [CompactSpace Y] {K K' : Divisor Y}
    {D : RDivisor Y} (hlin : K.LinearlyEquivalent K')
    (h : IsCartierCombination (Divisor.toRDivisor K + D)) :
    IsCartierCombination (Divisor.toRDivisor K' + D) := by
  obtain ⟨φ, hφ⟩ := hlin
  have hc : (principalDivisor φ).IsCartier := Divisor.isCartier_principalDivisor φ
  have e : Divisor.toRDivisor K' + D = (Divisor.toRDivisor K + D) +
      (-1 : ℝ) • Divisor.toRDivisor (principalDivisor φ) := by
    rw [← hφ, map_sub]
    simp only [neg_smul, one_smul]
    abel
  rw [e]
  refine isCartierCombination_add_aux h ⟨1, fun _ => -1, fun _ => principalDivisor φ,
    fun _ => hc, ?_⟩
  simp [toRDivisor_eq_mapCoeffs]

end Cartier

section Pullback

/-- A pull-back of a Cartier divisor along a dominant morphism is Cartier. -/
private theorem isCartier_of_isPullback_aux {W X' : Scheme.{u}} [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] (f : W ⟶ X') [IsDominant f] {L : Divisor X'} (hL : L.IsCartier)
    {L' : Divisor W} (h : ∃ hB, L.IsPullback f hB L') : L'.IsCartier := by
  obtain ⟨hB, hp⟩ := h
  rw [← Divisor.IsPullback.pullback_eq hL hp]
  exact Divisor.IsCartier.isCartier_pullback hL f hB

/-- The multiplicity of `p^* D - q^* D'` along a divisor over `W` is computed by a presentation
of `p^* D - q^* D'` by Cartier divisors. -/
private theorem exists_isMultiplicityAlong_sub_aux {k : Type u} [Field k] {W X' Y' : Scheme.{u}}
    {sX' : X' ⟶ Spec (.of k)} [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y'] [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] {p : W ⟶ X'} {q : W ⟶ Y'}
    [IsDominant p] [IsDominant q] [LocallyOfFiniteType (p ≫ sX')] {D : RDivisor X'}
    {D' : RDivisor Y'} {pD qD : RDivisor W} (hpD : IsRCartierPullback p D pD)
    (hqD : IsRCartierPullback q D' qD) (hW : IsNormalVariety k (p ≫ sX'))
    (E : ProperDivisorOver k (p ≫ sX')) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor W) (μ : ℝ),
      IsMultiplicityAlong (p ≫ sX') (pD - qD) r L E.valuation E μ := by
  obtain ⟨m₁, r₁, L₁, L₁', hL₁, -, hpb₁, hG₁⟩ := id hpD
  obtain ⟨m₂, r₂, L₂, L₂', hL₂, -, hpb₂, hG₂⟩ := id hqD
  obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_aux (G := pD - qD) (r := Fin.append r₁ (-r₂))
    (L := Fin.append L₁' L₂') (E := E) hW (hasNonemptyCenter_valuation_aux E) rfl
    (Fin.addCases (fun j => by simpa using isCartier_of_isPullback_aux p (hL₁ j) (hpb₁ j))
      (fun j => by simpa using isCartier_of_isPullback_aux q (hL₂ j) (hpb₂ j))) (by
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib, ← hG₁, ← hG₂]
      exact sub_eq_add_neg _ _)
  exact ⟨_, _, _, μ, hμ⟩

/-- A valuation of `k(W)` restricted along `q` is its restriction along `p` composed with `θ`. -/
private theorem comap_functionFieldMap_eq_aux {X' Y' W : Scheme.{u}} [IsIntegral X']
    [IsIntegral Y'] [IsIntegral W] (φ : X'.RationalMap Y') (p : W ⟶ X') (q : W ⟶ Y')
    (h : X'.RationalMap W) [IsDominant p] [IsDominant q]
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) (hcomp : h.compHom q = φ)
    (θ : Y'.functionField →+* X'.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y'.fromSpecStalk (genericPoint Y') =
      φ.fromFunctionField)
    (v : Valuation W.functionField ℤᵐ⁰) :
    v.comap (functionFieldMap q) = (v.comap (functionFieldMap p)).comap θ := by
  ext y
  have hy := Helpers_lem_voc_sections_non_positive.functionFieldMap_apply_eq_of_ht φ p q h hinv
    hcomp θ hθ y
  change v (functionFieldMap q y) = v (functionFieldMap p (θ y))
  rw [hy]

end Pullback

section Step

variable {k : Type u} [Field k] [PerfectField k] {X U Z Y : Scheme.{u}}
  {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
  {sY : Y ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
  {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
  {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
  {φ : X.RationalMap Y}

/-- For an `IsMMPStep`, the base `Z` of the contraction is an integral normal scheme of finite type
over `k`, the structure morphisms are separated and quasi-compact, `f` and `fY` are proper, and
`sY` is proper. -/
private theorem step_instances_aux (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) :
    IsIntegral Z ∧ IsNormal Z ∧ LocallyOfFiniteType sZ ∧ IsLocallyNoetherian Z ∧
      QuasiCompact sX ∧ QuasiCompact sY ∧ QuasiCompact sZ ∧ CompactSpace Z ∧
      IsSeparated sX ∧ IsSeparated sY ∧ IsSeparated sZ ∧ IsProper f ∧ IsProper fY ∧
      IsSeparated sU ∧ U.IsSeparated ∧ Z.IsSeparated ∧ IsProper sY := by
  have hc := h.isContractionOfExtremalRay
  have hXv : AlgebraicGeometry.IsVariety k sX := hc.isNormalVariety_source.1
  have hYv : AlgebraicGeometry.IsVariety k sY := h.isNormalVariety.1
  have hZn : IsNormalVariety k sZ := hc.isNormalVariety_target
  have hZv : AlgebraicGeometry.IsVariety k sZ := hZn.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : IsNormal Z := hZn.2
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsSeparated sX := hXv.toIsSeparated
  haveI : IsSeparated sY := hYv.toIsSeparated
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : IsProper f := hc.isContraction.isProper
  haveI : IsProper fY := h.isGrothendieckProjective.isProper
  have hUp := h.isProjectiveVariety_base
  haveI : IsSeparated sU := inferInstance
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : Z.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sZ]; infer_instance⟩
  have hYproj : MMP.Mori.IsProjectiveVariety k sY :=
    (IsMMPStep.isNormalVariety_and_isProjectiveVariety h).2
  haveI : IsProper sY := by haveI := hYproj; infer_instance
  and_intros <;> infer_instance

/-- An `IsMMPStep` admits an `IsCommonResolution` `p : W ⟶ X`, `q : W ⟶ Y` of `φ` with
`p ≫ f = q ≫ fY`. -/
private theorem exists_commonResolution_of_isMMPStep_aux
    (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) :
    ∃ (W : Scheme.{u}) (p : W ⟶ X) (q : W ⟶ Y),
      IsCommonResolution sX sY φ p q ∧ p ≫ f = q ≫ fY := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := step_instances_aux h
  have hc := h.isContractionOfExtremalRay
  have hXv : AlgebraicGeometry.IsVariety k sX := hc.isNormalVariety_source.1
  have hbc := h.isBirationalContractionOver
  have hπYs : (fY ≫ πZ) ≫ sU = sY := by
    rw [Category.assoc, hc.comp_eq_target, h.comp_eq]
  haveI : IsSeparated (fY ≫ πZ) := by
    haveI : IsSeparated ((fY ≫ πZ) ≫ sU) := by rw [hπYs]; infer_instance
    exact IsSeparated.of_comp (fY ≫ πZ) sU
  have hmod : MMP.Flips.RationalMap.IsOver f fY φ := by
    rcases h.divisorial_or_flip with ⟨-, -, hmod⟩ | hfl
    · exact hmod.2
    · exact hfl.isFlip.isModificationOf.2
  have hover : MMP.Flips.RationalMap.IsOver sX sY φ := by
    change φ.compHom sY = sX.toRationalMap
    rw [← hπYs, ← Scheme.RationalMap.compHom_compHom, hbc.isOver,
      ← Scheme.Hom.toRationalMap_comp, hc.comp_eq_source]
  obtain ⟨W, p, hWn, hp, hpb, h', hinv, hres⟩ :=
    MMP.BCHM.RationalMap.exists_isNormalVariety_isBirationalMorphism_compHom_eq (k := k) hXv
      (ι := Unit) (Xi := fun _ => Y) (si := fun _ => sY) (fun _ => inferInstance)
      (fun _ => φ) (fun _ => hover)
  obtain ⟨q, hqs, hq⟩ := hres ()
  haveI : IsIntegral W := hWn.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hWn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
  haveI : QuasiCompact (p ≫ sX) := hWn.1.toQuasiCompact
  haveI : IsNormal W := hWn.2
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsDominant p := hpb.isDominant
  have hbase : p ≫ π = q ≫ (fY ≫ πZ) :=
    Helpers_lem_voc_sections_non_positive.comp_eq_comp_of_isOver φ p q h' hinv hq hbc.isOver
  have hqproj : IsGrothendieckProjective q :=
    IsProjective.of_comp_eq_comp p π q (fY ≫ πZ) hp hbc.isGrothendieckProjective hbase
  have hqb : IsBirationalMorphism q := .of_isInverse_of_compHom_eq hinv hbc.isBirational hq
  exact ⟨W, p, q, ⟨hWn, hp, hpb, hqproj, hqb, hqs, h', hinv, hq⟩,
    Helpers_lem_voc_sections_non_positive.comp_eq_comp_of_isOver φ p q h' hinv hq hmod⟩

section Resolution

variable {W : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y} [IsIntegral W] [IsLocallyNoetherian W]
  [IsNormal W] [CompactSpace W] [IsProper p] [IsProper q] [IsDominant p] [IsDominant q]
  [LocallyOfFiniteType (p ≫ sX)] [LocallyOfFiniteType (q ≫ sY)] [QuasiCompact (p ≫ sX)]

/-- **Negativity lemma for an `IsMMPStep`.** If `p : W ⟶ X`, `q : W ⟶ Y` is an
`IsCommonResolution` of `φ` with `p ≫ f = q ≫ fY`, and `pD`, `qD` are the `ℝ`-Cartier pullbacks of
`K + Δ` along `p` and of `K' + φ_* Δ` along `q`, where `K'` is the transform of `K`, then `pD - qD`
is effective. -/
private theorem isEffective_pullback_sub_aux (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hpq : IsCommonResolution sX sY φ p q) (hhZ : p ≫ f = q ≫ fY) {K' : Divisor Y}
    (hK' : K' = Mori.RationalMap.transformDivisor φ K)
    (hD : IsCartierCombination
      (Divisor.toRDivisor K' + Mori.RationalMap.transformDivisor φ Δ))
    {pD qD : RDivisor W} (hpD : IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD)
    (hqD : IsRCartierPullback q
      (Divisor.toRDivisor K' + Mori.RationalMap.transformDivisor φ Δ) qD) :
    (pD - qD).IsEffective := by
  subst hK'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := step_instances_aux h
  have hXn : IsNormalVariety k sX := h.isContractionOfExtremalRay.isNormalVariety_source
  have hYn : IsNormalVariety k sY := h.isNormalVariety
  have hbc := h.isBirationalContractionOver
  have hWn := hpq.isNormalVariety
  have hqs := hpq.comp_eq_comp
  have hqb := hpq.isBirationalMorphism_snd
  have hWq : IsNormalVariety k (q ≫ sY) := by rwa [hqs]
  have hsumY : Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Δ =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) := by
    rw [map_add, transformDivisor_toRDivisor_aux]
  have hq0 : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap (pD - qD) = 0 := by
    have h1 := MMP.BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_of_isRCartierPullback
      hXn hYn hbc hpq hpD
    have h2 := MMP.Flips.transformDivisor_of_isRCartierPullback hYn hWq hqb hqD
    rw [map_sub, h1, ← hsumY, h2, sub_self]
  have hanti : IsRelativelyAntiAmple f (Divisor.toRDivisor K + Δ) := by
    rcases h.divisorial_or_flip with ⟨hdv, -, -⟩ | hfl
    · exact hdv.isRelativelyAntiAmple
    · exact hfl.isFlippingContraction.isRelativelyAntiAmple
  have hnefX : IsRelativelyNef k sX f (-(Divisor.toRDivisor K + Δ)) :=
    IsRelativelyAmple.isRelativelyNef sX hanti
  have hDYnef : IsRelativelyNef k sY fY
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        Mori.RationalMap.transformDivisor φ Δ) := by
    rcases h.divisorial_or_flip with ⟨-, hiso, -⟩ | hfl
    · haveI := hiso
      exact isRelativelyNef_of_isIso_aux hD fY
    · have hamp := hfl.isFlip.isRelativelyAmple_transform
      rw [← hsumY] at hamp
      exact IsRelativelyAmple.isRelativelyNef sY hamp
  have hpD_neg : IsRCartierPullback p (-(Divisor.toRDivisor K + Δ)) (-pD) := by
    have := hpD.smul_add_smul hpD (-1) 0
    simp only [zero_smul, add_zero, neg_one_smul] at this
    exact this
  have hnefq1 : IsRelativelyNef k (p ≫ sX) q (-pD) := by
    have hnef1 : IsRelativelyNef k (p ≫ sX) (p ≫ f) (-pD) :=
      IsRCartierPullback.isRelativelyNef_of_isRelativelyNef rfl rfl hpD_neg hnefX
    rw [hhZ] at hnef1
    exact hnef1.of_comp
  have hnefq2 : IsRelativelyNef k (p ≫ sX) q qD :=
    (IsRCartierPullback.isRelativelyNef_of_isRelativelyNef hpq.comp_eq_comp rfl hqD
      hDYnef).of_comp
  have hnefE : IsRelativelyNef k (p ≫ sX) q (-(pD - qD)) := by
    have := isRelativelyNef_add_aux hnefq1 hnefq2
    rwa [show -pD + qD = -(pD - qD) by abel] at this
  exact isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor_of_isProper sY
    (p ≫ sX) hYn hWn q hqs hqb hnefE (DivisorWithCoeffs.isEffective_iff_nonneg.2 hq0.ge)

end Resolution

end Step

end Aux

/-- **Log discrepancies do not decrease along a step of the minimal model program.** Let
`φ : X ⤏ Y` be a step of the minimal model program for `K + Δ` over `U` (`IsMMPStep`),
`θ : k(Y) → k(X)` the identification of function fields induced by `φ`, and `ν` a divisor of
`k(X)`. Then `a_ℓ(ν, X, Δ) ≤ a_ℓ(ν, Y, φ_* Δ)`, the log discrepancy on `Y` being computed with
any canonical divisor `K_Y` with `K_Y + φ_* Δ` `ℝ`-Cartier. -/
@[mmp "lem_bcv_scaling_step_discrepancy_le"]
public theorem IsMMPStep.le_of_isLogDiscrepancy {k : Type u} [Field k] [PerfectField k]
    {X U Z Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    {sZ : Z ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n' : ℕ} {KY : Divisor Y} {ν : Valuation X.functionField ℤᵐ⁰} {b b' : ℝ}
    (hb : IsLogDiscrepancy sX n K Δ ν b)
    (hb' : IsLogDiscrepancy sY n' KY (Mori.RationalMap.transformDivisor φ Δ) (ν.comap θ) b') :
    b ≤ b' := by
  classical
  have hXn : IsNormalVariety k sX := h.isContractionOfExtremalRay.isNormalVariety_source
  have hYn : IsNormalVariety k sY := h.isNormalVariety
  obtain ⟨W, p, q, hpq, hhZ⟩ := exists_commonResolution_of_isMMPStep_aux h
  have hWn := hpq.isNormalVariety
  have hWq : IsNormalVariety k (q ≫ sY) := by rwa [hpq.comp_eq_comp]
  haveI : IsIntegral W := hWn.1.toIsIntegral
  haveI : LocallyOfFiniteType (p ≫ sX) := hWn.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
  haveI : QuasiCompact (p ≫ sX) := hWn.1.toQuasiCompact
  haveI : IsNormal W := hWn.2
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  obtain ⟨a, ⟨hK, hKΔ, hcen, E₀, -, -, -, -, hE₀, -, -⟩, -⟩ := id hb
  obtain ⟨ωX, ωY, hωX0, hωY0, hωXK, hKY, hKYc, hωpq⟩ :=
    exists_forms_of_isCommonResolution_aux hXn hYn h.isBirationalContractionOver hpq hK
  subst hωXK
  obtain ⟨a', ⟨hKY', hCCY, -⟩, -⟩ := id hb'
  have hDYcc := isCartierCombination_of_linearlyEquivalent_aux
    (MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor sY hYn hKY' hKYc) hCCY
  obtain ⟨pD, hpD, -⟩ := existsUnique_isRCartierPullback p hKΔ
  obtain ⟨qD, hqD, -⟩ := existsUnique_isRCartierPullback q hDYcc
  have heff := isEffective_pullback_sub_aux h hpq hhZ hKY hDYcc hpD hqD
  obtain ⟨D₁, hD₁, -⟩ := ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hXn.1 p
    hWn.1 hpq.isBirationalMorphism_fst E₀
  have hDν : D₁.valuation.comap (functionFieldMap p) = ν := hD₁.trans hE₀
  obtain ⟨h', hinv, hq⟩ := hpq.exists_isInverse_compHom
  have hDθ : D₁.valuation.comap (functionFieldMap q) = ν.comap θ := by
    rw [← hDν]
    exact comap_functionFieldMap_eq_aux φ p q h' hinv hq θ hθ _
  obtain ⟨m, r, L, μ, hμ⟩ := exists_isMultiplicityAlong_sub_aux hpD hqD hWn D₁
  have hμ0 : 0 ≤ μ := hμ.nonneg (DivisorWithCoeffs.isEffective_iff_nonneg.1 heff)
  have hb2 : IsLogDiscrepancy sX n (divisorOfForm ωX) Δ
      (D₁.valuation.comap (functionFieldMap p)) b := by rwa [hDν]
  have h3 := (MMP.Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add hXn hYn hpq
    hωX0 hωY0 hK hKYc hωpq hpD hqD hμ b).mp hb2
  rw [hDθ] at h3
  obtain ⟨a₁, ⟨-, -, -, E₁, ω₁, m₁', r₁', L₁'', hE₁, -, hw₁⟩, hb₁⟩ := hb'
  obtain ⟨a₂, ⟨-, -, -, E₂, ω₂, m₂', r₂', L₂'', hE₂, -, hw₂⟩, hb₂⟩ := h3
  obtain rfl : n' = n := by exact_mod_cast hw₁.2.1.symm.trans hw₂.2.1
  have := hw₁.eq hw₂ (hE₁.trans hE₂.symm)
  linarith

end MMP.BCHM
