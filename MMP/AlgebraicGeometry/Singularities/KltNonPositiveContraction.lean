module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionLogDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfForm
public import MMP.AlgebraicGeometry.Singularities.DivisorOverRealization
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback

/-!
# Klt is preserved by a non-positive birational contraction

Let `φ : X ⤏ Y` be a birational contraction over `U` of normal varieties, `(X, Δ)` a klt pair
with canonical divisor `K_X`, and put `K_Y = φ_* K_X`. If `φ` is `(K_X + Δ)`-non-positive, then
`(Y, φ_* Δ)` is a klt pair, with canonical divisor `K_Y`.

On a common resolution `(W, p, q)` write `p^*(K_X + Δ) = q^*(K_Y + φ_* Δ) + E` with `E ≥ 0`. For a
divisor `F` of the common function field with nonempty centre on `Y`, the log discrepancies satisfy
`a_ℓ(F, Y, φ_* Δ) = a_ℓ(F, W, Γ) ≥ a_ℓ(F, W, Γ + E) = a_ℓ(F, X, Δ) > 0`.

## Main results

* `BCHM.RationalMap.IsNonPositive.isKawamataLogTerminal_transformDivisor`: if `(X, Δ)` is klt and
  `φ` is `(K_X + Δ)`-non-positive, then `(Y, φ_* Δ)` is klt with canonical divisor `φ_* K_X`.

## Implementation notes

A klt pair is `Flips.IsKawamataLogTerminal`, which contains that the pair is a log pair
(`BCHM.IsLogPair`): the variety is normal, the boundary effective and `K + Δ` is `ℝ`-Cartier.

The hypothesis that `K_Y + φ_* Δ` is `ℝ`-Cartier is not separate: `BCHM.RationalMap.IsNonPositive`
contains a pull-back of `φ_*(K_X + Δ) = K_Y + φ_* Δ` to the common resolution, and such a pull-back
comes with a presentation of the divisor as a real combination of Cartier divisors.

The base field `k` is any perfect field, where [BCHM] works over `ℂ`. Over a perfect field the
smooth locus of a normal variety has complement of codimension at least two, so every canonical
divisor is the divisor of a rational top form and log discrepancies are computed with it. Over an
imperfect field the smooth locus can miss divisors, a canonical divisor need not be the divisor of
a form, and the klt condition on `X` can hold vacuously while failing on `Y`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Helpers

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor' {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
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

/-- An `ℝ`-divisor with a pull-back is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_of_isRCartierPullback' {X' Y' : Scheme.{u}}
    [IsLocallyNoetherian X'] [IsNormal X'] [IsLocallyNoetherian Y'] [IsNormal Y']
    {f : Y' ⟶ X'} {D : RDivisor X'} {G : RDivisor Y'} (h : IsRCartierPullback f D G) :
    IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs]⟩

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty centre on `X`. -/
private theorem hasNonemptyCenter_valuation' {k : Type u} [Field k] {X' : Scheme.{u}}
    {sX' : X' ⟶ Spec (.of k)} [IsIntegral X'] (E : ProperDivisorOver k sX') :
    HasNonemptyCenter k sX' E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  refine ⟨⟨E.Y, E.f ≫ sX', E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX' E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

/-- A divisor over `W` with respect to one structure morphism is one with respect to an equal
structure morphism, with the same valuation. -/
private theorem exists_properDivisorOver_of_eq' {k : Type u} [Field k] {W : Scheme.{u}}
    [IsIntegral W] {s s' : W ⟶ Spec (.of k)} (h : s = s') (E : ProperDivisorOver k s) :
    ∃ E' : ProperDivisorOver k s', E'.valuation = E.valuation := by
  subst h
  exact ⟨E, rfl⟩

section Presentation

variable {k : Type u} [Field k] {X' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']

/-- With a presentation of `div(ω) + D` by Cartier divisors, every divisor over `X` (with proper
model) has a discrepancy computed with these choices. -/
private theorem exists_isDiscrepancyWith_of_presentation' (hX : IsNormalVariety k sX') {n : ℕ}
    (hn : topologicalKrullDim X' = n) {D : RDivisor X'} {ω : RationalPluriForms sX' n 1}
    (hω : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X'} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + D = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver k sX') : ∃ b, IsDiscrepancyWith sX' n D ω r L E b := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hn, hω, hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- A divisor over `X` has a discrepancy with respect to every `D` with `K + D` `ℝ`-Cartier. -/
private theorem exists_isDiscrepancy_of_isCartierCombination' (hX : IsNormalVariety k sX')
    {n : ℕ} {ω : RationalPluriForms sX' n 1} (hω : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX' n) {D : RDivisor X'}
    (hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D))
    (E : ProperDivisorOver k sX') :
    ∃ a, IsDiscrepancy sX' n (divisorOfForm ω) D E.valuation a := by
  obtain ⟨m, r, L, hLc, hsum⟩ := id hKD
  obtain ⟨a₀, ha₀⟩ := exists_isDiscrepancyWith_of_presentation' hX hK.topologicalKrullDim_eq
    hω hLc hsum E
  exact ⟨a₀, hK, hKD, hasNonemptyCenter_valuation' E, E, ω, m, r, L, rfl,
    rfl, ha₀⟩

/-- Every presentation `G = ∑ r_j L_j` by Cartier divisors and every divisor `E` over `X`
realizing `F` compute some multiplicity `mult_F(G)`: the pull-backs of the `L_j` to `E.Y` exist. -/
private theorem exists_isMultiplicityAlong' {G : RDivisor X'} {m : ℕ} {r : Fin m → ℝ}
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

/-- A difference `G₁ - G₂ ≥ 0` of two `ℝ`-Cartier pull-backs has a presentation by Cartier divisors
and a nonnegative multiplicity along every divisor `E` over `X` realizing `F`. -/
private theorem exists_isMultiplicityAlong_nonneg_sub' {A B : Scheme.{u}} [IsLocallyNoetherian A]
    [IsNormal A] [IsLocallyNoetherian B] [IsNormal B] {f : X' ⟶ A} {g : X' ⟶ B}
    {D₁ : RDivisor A} {D₂ : RDivisor B} {G₁ G₂ : RDivisor X'}
    {F : Valuation X'.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX'}
    (hX : IsNormalVariety k sX') (hF : HasNonemptyCenter k sX' F) (hE : E.valuation = F)
    (h₁ : IsRCartierPullback f D₁ G₁) (h₂ : IsRCartierPullback g D₂ G₂) (hle : 0 ≤ G₁ - G₂) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X') (μ : ℝ),
      IsMultiplicityAlong sX' (G₁ - G₂) r L F E μ ∧ 0 ≤ μ := by
  obtain ⟨m₁, r₁, L₁, L₁', hL₁, -, hpb₁, hG₁⟩ := h₁
  obtain ⟨m₂, r₂, L₂, L₂', hL₂, -, hpb₂, hG₂⟩ := h₂
  have hL₁c : ∀ j, (L₁' j).IsCartier := fun j =>
    Divisor.IsPullback.isCartier (hpb₁ j).2 (hL₁ j)
  have hL₂c : ∀ j, (L₂' j).IsCartier := fun j =>
    Divisor.IsPullback.isCartier (hpb₂ j).2 (hL₂ j)
  obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong' (G := G₁ - G₂) (r := Fin.append r₁ (-r₂))
    (L := Fin.append L₁' L₂') hX hF hE
    (Fin.addCases (fun j => by simpa using hL₁c j) (fun j => by simpa using hL₂c j)) (by
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib, ← hG₁, ← hG₂]
      exact sub_eq_add_neg _ _)
  exact ⟨_, _, _, μ, hμ, hμ.nonneg hle⟩

/-- A divisor `D` over `W` gives a divisor over `X` along a proper birational morphism `p : W → X`,
with valuation `ord_D ∘ p^*`. -/
private theorem exists_properDivisorOver_valuation_eq_comap' {X W : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {p : W ⟶ X} [IsIntegral X] [IsIntegral W] [IsDominant p]
    [IsProper p] (hp : IsBirationalMorphism p) (D : ProperDivisorOver k (p ≫ sX)) :
    ∃ DX : ProperDivisorOver k sX, DX.valuation = D.valuation.comap (functionFieldMap p) := by
  haveI := D.isIntegral
  haveI := D.isDominant
  haveI : IrreducibleSpace D.Y := inferInstance
  haveI : IrreducibleSpace W := inferInstance
  haveI : IrreducibleSpace X := inferInstance
  have hDXn : IsNormalVariety k ((D.f ≫ p) ≫ sX) := by
    rw [Category.assoc]; exact D.isNormalVariety
  have hDXb : IsBirationalMorphism (D.f ≫ p) :=
    MMP.Mori.IsPair.isBirationalMorphism_comp D.isBirationalMorphism hp
  haveI : IsProper (D.f ≫ p) := by
    haveI := D.isProper
    infer_instance
  refine ⟨⟨⟨D.Y, D.f ≫ p, hDXn, hDXb, D.E⟩, inferInstance⟩, ?_⟩
  ext t
  exact congrArg _ (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply
    D.f p t).symm

end Presentation

section Forms

variable {k : Type u} [Field k] [PerfectField k] {X' Y' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']
  [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y']

open MMP.Positivity in
/-- For a proper birational morphism `f : Y → X` of normal varieties of dimension `n` and a
canonical divisor `K_Y` of `Y`, there is a nonzero rational top form `ω` on `X` with
`div_Y(f^*ω) = K_Y` and `div_X(ω) = f_* K_Y`. -/
private theorem exists_divisorOfForm_eq_transformDivisor' (hX : IsNormalVariety k sX')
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

/-- **Compatible forms on a common resolution.** Let `φ : X ⤏ Y` be a birational contraction
of normal varieties of dimension `n` over a perfect field, `(W, p, q)` a common resolution and `K`
a canonical divisor of `X`. Then there are nonzero rational top forms `ω_X`, `ω_Y` with
`K = div ω_X`, `φ_* K = div ω_Y` a canonical divisor of `Y`, and
`div (p^* ω_X) = div (q^* ω_Y)`. -/
private theorem exists_forms_of_isCommonResolution {U W : Scheme.{u}} {sY : Y' ⟶ Spec (.of k)}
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
  obtain ⟨ωY, hωY0, hωYdiv, hωYpb⟩ := exists_divisorOfForm_eq_transformDivisor' hY hWq
    hpq.isBirationalMorphism_snd hnY hKWq
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  have hcanY : (divisorOfForm ωY).IsCanonicalDivisor sY n :=
    hK₀.of_linearlyEquivalent (by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hωY0)
  have hKY : divisorOfForm ωY = Mori.RationalMap.transformDivisor φ K := by
    apply Divisor.toRDivisor_injective
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX' p ω)))
    rw [transformDivisor_toRDivisor', transformDivisor_toRDivisor', hpush, hKω] at h1
    rw [hωYdiv, h1, transformDivisor_toRDivisor']
  exact ⟨ω, ωY, hω0, hωY0, hKω, hKY, hcanY, hωYpb.symm⟩

end Forms

/-- The push-forward of a boundary under a birational contraction of normal varieties is a
boundary. -/
private theorem isBoundary_transformDivisor' {k : Type u} [Field k] {X Y U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {Δ : RDivisor X}
    (hφ : IsBirationalContractionOver π πY φ) (hX : IsNormalVariety k sX)
    (hY : IsNormalVariety k sY) (hΔ : IsBoundary Δ) :
    IsBoundary (Mori.RationalMap.transformDivisor φ Δ) := fun Q => by
  obtain ⟨P, hPQ⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
    by_contra hcon
    exact hφ.not_isInverseExceptional Q fun P hP => hcon ⟨P, hP⟩
  rw [hφ.coeff_transformDivisor hX.1 hY hPQ Δ]
  exact hΔ P

end Helpers

/-- **Klt is preserved by a non-positive birational contraction.** Let `φ : X ⤏ Y` be a
birational contraction over `U` of normal varieties and `(X, Δ)` a klt pair with canonical
divisor `K`. If `φ` is `(K + Δ)`-non-positive, then `(Y, φ_* Δ)` is a klt pair with canonical
divisor `φ_* K`. -/
@[mmp "lem_bqp_klt_non_positive"]
public theorem IsNonPositive.isKawamataLogTerminal_transformDivisor {k : Type u} [Field k]
    [PerfectField k] {X Y U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hφ : IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ))
    (hΔ : IsKawamataLogTerminal sX n K Δ) (hY : IsNormalVariety k sY) :
    IsKawamataLogTerminal sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ Δ) := by
  classical
  obtain ⟨hlv, hK, hKΔ, hall⟩ := hΔ
  have hXv : IsNormalVariety k sX := hlv.isNormalVariety
  have hφbc := hφ.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, hWlN, hWN, pD, qD', hpD, hqD', hle, -⟩ := hφ.exists_commonResolution
  haveI := hWlN
  haveI := hWN
  have hWp : IsNormalVariety k (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety k (q ≫ sY) := by rw [hss]; exact hWp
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
  obtain ⟨ωX, ωY, hωX0, hωY0, hωXK, hKY, hKYc, hωpq⟩ :=
    exists_forms_of_isCommonResolution hXv hY hφbc hpq hK
  subst hωXK
  have hbd := isBoundary_transformDivisor' hφbc hXv hY hlv.isBoundary
  have hsumY : Divisor.toRDivisor (divisorOfForm ωY) + Mori.RationalMap.transformDivisor φ Δ =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor (divisorOfForm ωX) + Δ) := by
    rw [map_add, transformDivisor_toRDivisor', hKY]
  rw [← hKY]
  have hqD : IsRCartierPullback q (Divisor.toRDivisor (divisorOfForm ωY) +
      Mori.RationalMap.transformDivisor φ Δ) qD' := by
    rw [hsumY]; exact hqD'
  have hCC : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ωY) +
      Mori.RationalMap.transformDivisor φ Δ) := by
    rw [hsumY]; exact isCartierCombination_of_isRCartierPullback' hqD'
  refine ⟨⟨hY, hbd⟩, hKYc, hCC, ?_⟩
  intro F hF b hb
  obtain ⟨E, hE⟩ := hF.2
  obtain ⟨D₁, hD₁, -⟩ :=
    ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hY.1 q hWq.1
      hpq.isBirationalMorphism_snd E
  have hFν : D₁.valuation.comap (functionFieldMap q) = F := hD₁.trans hE
  obtain ⟨D₂, hD₂⟩ := exists_properDivisorOver_of_eq' hss D₁
  have hcenW : HasNonemptyCenter k (p ≫ sX) D₁.valuation := by
    rw [← hD₂]; exact hasNonemptyCenter_valuation' D₂
  obtain ⟨_, _, _, μ, hμ, hμ0⟩ :=
    exists_isMultiplicityAlong_nonneg_sub' hWp hcenW hD₂ hpD hqD' hle
  obtain ⟨DX, hDXval⟩ := exists_properDivisorOver_valuation_eq_comap'
    (hpq.isBirationalMorphism_fst) D₂
  rw [hD₂] at hDXval
  obtain ⟨a, ha⟩ := exists_isDiscrepancy_of_isCartierCombination' hXv hωX0 hK hKΔ DX
  rw [hDXval] at ha
  have hpos : 0 < 1 + a := hall _ (by rw [← hDXval]; exact hasNonemptyCenter_valuation' DX) _
    ⟨a, ha, rfl⟩
  have hiff := (MMP.Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add hXv hY hpq
    hωX0 hωY0 hK hKYc hωpq hpD hqD hμ (1 + a)).mp ⟨a, ha, rfl⟩
  rw [hFν] at hiff
  obtain ⟨a₁, ha₁, hb₁⟩ := hb
  obtain ⟨a₂, ha₂, hb₂⟩ := hiff
  have := ha₁.eq ha₂
  linarith

end MMP.BCHM.RationalMap
