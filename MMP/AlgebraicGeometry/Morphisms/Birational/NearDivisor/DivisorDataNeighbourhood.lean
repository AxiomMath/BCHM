module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.IsoNear
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogCanonicalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallBirationalMap
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Morphisms.Birational.NearDivisor.IsIsoNearOfLinearSystem
public import MMP.AlgebraicGeometry.MMP.AmpleModel.BirationalAmpleModelSemiample
public import MMP.AlgebraicGeometry.MMP.AmpleModel.BirationalAmpleModelPushforward
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleNumericalInvariance
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentChoiceFree
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas

/-!
# The data on a divisor determine a neighbourhood of it

Let `U` be a normal projective variety, `π : X ⟶ U` a projective morphism of normal varieties,
and `(X, Δ₁)`, `(X, Δ₂)` plt log pairs with `⌊Δ₁⌋ = ⌊Δ₂⌋ = S` a prime divisor. For `i = 1, 2`
let `φᵢ : X ⤏ Yᵢ` be a log canonical model of `K_X + Δᵢ` over `U`, with `Yᵢ` `ℚ`-factorial and
`Tᵢ = φᵢ_* S` a prime divisor, and let `Φᵢ = Diff_{Tᵢ}(0)`. Suppose that `χ = φ₂ ∘ φ₁⁻¹` is a
small birational map over `U`, that the induced map `σ : T₁ ⤏ T₂` is an isomorphism, that
`σ^* Φ₂ = Φ₁`, and that `(φ₁_* B)|_{T₁} = σ^* ((φ₂_* B)|_{T₂})` for every prime divisor `B ≠ S`
which is a component of `Δ₁` or of `Δ₂`. Then `χ` is an isomorphism near `T₁`.

Writing `Γᵢ = φᵢ_* Δᵢ`, the pairs `(Yᵢ, Γᵢ)` are plt with `⌊Γᵢ⌋ = Tᵢ`, `K_{Yᵢ} + Γᵢ` is ample
over `U`, and the linearity of differents in the boundary gives
`Diff_{Tᵢ}(φᵢ_* Δⱼ - Tᵢ) = Φᵢ + ∑_B c_{j,B} (φᵢ_* B)|_{Tᵢ}`. The hypotheses then say that `σ`
identifies the differents of `Γ₂` and of `(χ⁻¹)_* Γ₂`, and of `χ_* Γ₁` and of `Γ₁`, which is
what is needed to extend `χ` and `χ⁻¹` to inverse isomorphisms near `T₁` and `T₂`.

## Main results

* `BCHM.RationalMap.IsLogCanonicalModel.isIsoNear_of_isSmallBirationalMapOver`: under these
  hypotheses `χ` is an isomorphism near `T₁`.

## Implementation notes

The varieties are schemes over `ℂ` with structure morphisms `sX`, `sY₁`, `sY₂`, `sU`, and `π`,
`πᵢ : Yᵢ ⟶ U` are morphisms over `ℂ`. The dimension of `X` is written `n + 1`, so that the
canonical divisor `K` of `X` is formed with forms of degree `n + 1` and the different on `Tᵢ` with
forms of degree `n + 1` on `Yᵢ` and `n` on `Tᵢ`. The projectivity of `π` and `πᵢ` is part of
`BCHM.RationalMap.IsLogCanonicalModel`. The round down `⌊Δᵢ⌋ = S` is the equality
`Mori.DivisorWithCoeffs.roundDown Δᵢ = Finsupp.single S 1`, and `Tᵢ = φᵢ_* S ≠ 0` is
`Mori.RationalMap.transformPrimeDivisor φᵢ S = some Tᵢ`.

The composite `χ = φ₂ ∘ φ₁⁻¹` is the rational map `χ : Y₁ ⤏ Y₂` with `χ ∘ φ₁ = φ₂`, written with
Mathlib's `AlgebraicGeometry.Scheme.RationalMap.comp` (in diagrammatic order); since `φ₁` is
birational this determines `χ`. The induced map `σ` is `BCHM.RationalMap.inducedMap χ hχT` on the
reduced subschemes `Tᵢ.idealSheaf.subscheme`, which is formed from the equality `χ_* T₁ = T₂`
(`hχT`); this equality follows from the other hypotheses, and is assumed so that `σ` can be named.
That `σ` is an isomorphism is the existence of an isomorphism `e : T₁ ≅ T₂` of schemes representing
`σ`, and the pull-back `σ^*` of `ℝ`-divisors is the transform under the inverse `e⁻¹`.

The differents `Φᵢ` and the restrictions `(φᵢ_* B)|_{Tᵢ}` are predicates on `ℝ`-divisors of
`Tᵢ` (`Mori.RDivisor.IsFormIndependentDifferent`, `Mori.RDivisor.IsRestriction`), taken along the
inclusion `Tᵢ.idealSheaf.subschemeι`; the condition on restrictions is required of every pair of
restrictions, which are unique. The different is only defined on a normal divisor, so the normality
of `Tᵢ`, a consequence of the other hypotheses, is assumed together with the other instances under
which the different is formed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 4.2
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section ModelAux

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_dn {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- `toRDivisor` is injective. -/
private theorem toRDivisor_injective_dn {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2

/-- **The push-forward of a canonical divisor.** For a common resolution `(W, p, q)` of a
birational contraction `φ : X ⤏ Y` of normal varieties, `φ_* K` is a canonical divisor of `Y` for
every canonical divisor `K` of `X`. -/
private theorem isCanonicalDivisor_transformDivisor_dn {X Y W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ) {p : W ⟶ X} {q : W ⟶ Y}
    (hpq : IsCommonResolution sX sY φ p q) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hdW : topologicalKrullDim W = n := by
    haveI := hX.1
    haveI := hWp.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm.trans hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hY.1
    haveI := hWq.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdW
  obtain ⟨KY₀, hKY₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  obtain ⟨KW, hKW, hpKW⟩ := MMP.Fourfold.TerminalChainComparison.Main.exists_isCanonicalDivisor_transformDivisor_eq
    hX hWp hpq.isBirationalMorphism_fst hK hK₀
  have hKWq : KW.IsCanonicalDivisor (q ≫ sY) n := by rw [hss]; exact hKW
  have hcan := MMP.Fourfold.TerminalChainComparison.Main.isCanonicalDivisor_transformDivisor hY hWq
    hpq.isBirationalMorphism_snd hKY₀ hKWq
  have heq : Mori.RationalMap.transformDivisor φ K =
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW := by
    apply toRDivisor_injective_dn
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ (Divisor.toRDivisor KW)
    rw [transformDivisor_toRDivisor_dn, transformDivisor_toRDivisor_dn, hpKW] at h1
    rw [h1, transformDivisor_toRDivisor_dn]
  rw [heq]
  exact hcan

/-- **The data of a log canonical model.** If `φ : X ⤏ Y` is a log canonical model of `K + Δ` over
a normal projective variety `U`, then `Y` is a normal projective variety of the dimension of `X`,
`π_Y` is projective and `K_Y + φ_* Δ` is ample over `U` for a canonical divisor `K_Y = φ_* K`. -/
private theorem model_aux {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    (hXn : IsNormalVariety ℂ sX)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (hφ : IsLogCanonicalModel sX sY π πY (n + 1) K Δ φ) :
    IsNormalVariety ℂ sY ∧ topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞) ∧
      ∃ K' : Divisor Y, K'.IsCanonicalDivisor sY (n + 1) ∧
        IsRelativelyAmple πY
          (Divisor.toRDivisor K' + Mori.RationalMap.transformDivisor φ Δ) := by
  classical
  obtain ⟨H, hH⟩ := hφ.exists_isAmpleModel
  have hbc := hφ.isBirationalContractionOver
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective hπ
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective_target hπY
  have hYn : IsNormalVariety ℂ sY := ⟨hYp.toIsVariety, inferInstance⟩
  haveI : QuasiCompact sY := hYp.toIsVariety.toQuasiCompact
  haveI : IsProper πY := hbc.isGrothendieckProjective_target.isProper
  have hsemi := hH.isSemiampleModel hXn hXp hUp hπ hπY hbc.isBirational
  have hlin := hH.rLinearlyEquivalentOver_transformDivisor hXn hXp hUn hUp hπ hπY
    hbc.isBirational
  have hnum := hlin.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sY)
  have hamp := IsRelativelyAmple.of_isWeilNumericallyEquivalentOver hYp hUp hπY
    hH.isRelativelyAmple hnum
  obtain ⟨-, hK, -, -⟩ := id hφ.isLogCanonical
  obtain ⟨W, p, q, hpq, hWl, hWnor, -⟩ := hsemi.isNonPositive.exists_commonResolution
  haveI := hWl
  haveI := hWnor
  have hWv : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : CompactSpace W := by
    haveI : QuasiCompact (p ≫ sX) := hWv.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  have hqs : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hqs]; exact hWv
  have hnX : topologicalKrullDim X = (n + 1 : ℕ) := hK.topologicalKrullDim_eq
  have hnY : topologicalKrullDim Y = (n + 1 : ℕ) := by
    haveI := hXn.1
    haveI := hYn.1
    haveI := hWv.1
    haveI := hWq.1
    have hdW : topologicalKrullDim W = (n + 1 : ℕ) :=
      (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
        hpq.isBirationalMorphism_fst).symm.trans hnX
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  refine ⟨hYn, hnY, Mori.RationalMap.transformDivisor φ K,
    isCanonicalDivisor_transformDivisor_dn hXn hYn hbc hpq hK, ?_⟩
  rw [← transformDivisor_toRDivisor_dn, ← map_add]
  exact hamp

end ModelAux

section Different

/-- The birational transform is homogeneous for real scalars. -/
private theorem transformDivisor_smul_dn {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y') (b : ℝ)
    (D : RDivisor X') :
    Mori.RationalMap.transformDivisor φ (b • D) = b • Mori.RationalMap.transformDivisor φ D := by
  exact (Mori.RationalMap.transformDivisorₗ ℝ φ).map_smul b D

/-- The zero divisor is its own restriction. -/
private theorem isRestriction_zero_dn {X S : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ X) (P : Mori.PrimeDivisor X) :
    RDivisor.IsRestriction j P 0 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp,
    fun i => i.elim0, by simp⟩

/-- Restrictions of the transforms of the components of a divisor `D` of `X` along two rational
maps, which correspond under `ρ` for each component, correspond for `D`. -/
private theorem exists_match_dn {X Y₁ Y₂ S₁ S₂ : Scheme.{0}} [IsLocallyNoetherian Y₁]
    [IsNormal Y₁] [IsLocallyNoetherian Y₂] [IsNormal Y₂] [IsLocallyNoetherian S₁] [IsNormal S₁]
    [IsLocallyNoetherian S₂] [IsNormal S₂]
    (φ₁ : X.RationalMap Y₁) (φ₂ : X.RationalMap Y₂) (j₁ : S₁ ⟶ Y₁) (j₂ : S₂ ⟶ Y₂)
    (T₁ : Mori.PrimeDivisor Y₁) (T₂ : Mori.PrimeDivisor Y₂) (S : Mori.PrimeDivisor X)
    (Q : Mori.PrimeDivisor X → Prop)
    (ρ : S₂.RationalMap S₁)
    (hex₁ : ∀ D : RDivisor X, D.coeff S = 0 →
      ∃ G, RDivisor.IsRestriction j₁ T₁ (Mori.RationalMap.transformDivisor φ₁ D) G)
    (hex₂ : ∀ D : RDivisor X, D.coeff S = 0 →
      ∃ G, RDivisor.IsRestriction j₂ T₂ (Mori.RationalMap.transformDivisor φ₂ D) G)
    (hsingle : ∀ B, Q B → B ≠ S → ∀ (G₁ : RDivisor S₁) (G₂ : RDivisor S₂),
      RDivisor.IsRestriction j₁ T₁ (Mori.RationalMap.transformDivisor φ₁ (Finsupp.single B 1))
        G₁ →
      RDivisor.IsRestriction j₂ T₂ (Mori.RationalMap.transformDivisor φ₂ (Finsupp.single B 1))
        G₂ → Mori.RationalMap.transformDivisor ρ G₂ = G₁)
    (D : RDivisor X) (hD : ∀ B ∈ D.support, Q B ∧ B ≠ S) :
    ∃ (G₁ : RDivisor S₁) (G₂ : RDivisor S₂),
      RDivisor.IsRestriction j₁ T₁ (Mori.RationalMap.transformDivisor φ₁ D) G₁ ∧
      RDivisor.IsRestriction j₂ T₂ (Mori.RationalMap.transformDivisor φ₂ D) G₂ ∧
      Mori.RationalMap.transformDivisor ρ G₂ = G₁ := by
  classical
  induction D using Finsupp.induction with
  | zero =>
    refine ⟨0, 0, ?_, ?_, map_zero _⟩ <;> rw [map_zero] <;> exact isRestriction_zero_dn _ _
  | single_add a b f ha hb ih =>
    have hf : ∀ B ∈ f.support, Q B ∧ B ≠ S := by
      intro B hB
      apply hD
      have hBa : B ≠ a := fun h => ha (h ▸ hB)
      rw [Finsupp.mem_support_iff] at hB ⊢
      rwa [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hBa), zero_add]
    have ha' : Q a ∧ a ≠ S := by
      apply hD
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.notMem_support_iff.mp ha, add_zero]
      exact hb
    obtain ⟨G₁', G₂', h₁', h₂', hr'⟩ := ih hf
    have hcoeff : ∀ E : RDivisor X, (∀ B ∈ E.support, B ≠ S) → E.coeff S = 0 := by
      intro E hE
      by_contra h
      exact hE S (Finsupp.mem_support_iff.mpr h) rfl
    have hsa := hcoeff (Finsupp.single a (1 : ℝ)) (by
      intro B hB
      rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hB
      split_ifs at hB with h
      · exact h ▸ ha'.2
      · exact absurd rfl hB)
    obtain ⟨G₁a, hG₁a⟩ := hex₁ _ hsa
    obtain ⟨G₂a, hG₂a⟩ := hex₂ _ hsa
    have hra := hsingle a ha'.1 ha'.2 G₁a G₂a hG₁a hG₂a
    have hsplit : (Finsupp.single a b + f : RDivisor X) =
        b • (Finsupp.single a (1 : ℝ) : RDivisor X) + (1 : ℝ) • f := by
      rw [one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    refine ⟨b • G₁a + (1 : ℝ) • G₁', b • G₂a + (1 : ℝ) • G₂', ?_, ?_, ?_⟩
    · rw [hsplit, map_add, transformDivisor_smul_dn, transformDivisor_smul_dn]
      exact hG₁a.smul_add_smul h₁' b 1
    · rw [hsplit, map_add, transformDivisor_smul_dn, transformDivisor_smul_dn]
      exact hG₂a.smul_add_smul h₂' b 1
    · rw [map_add, transformDivisor_smul_dn, transformDivisor_smul_dn, hra, hr']

/-- An isomorphism of schemes induces mutually inverse push-forwards of divisors. -/
private theorem transformDivisor_hom_inv_dn {A B : Scheme.{0}} [IsReduced A] [IsReduced B]
    [IsSeparated (A ↘ ⊤_ Scheme)] [IsSeparated (B ↘ ⊤_ Scheme)] (e : A ≅ B)
    (D : RDivisor B) :
    Mori.RationalMap.transformDivisor e.hom.toRationalMap
      (Mori.RationalMap.transformDivisor e.inv.toRationalMap D) = D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have hco : Order.coheight (e.inv P.genericPoint) = 1 := by
      rw [Topology.IsOpenEmbedding.coheight_eq _ e.inv.isOpenEmbedding]
      exact P.coheight_genericPoint
    obtain ⟨Q, hQg⟩ : ∃ Q : Mori.PrimeDivisor A, Q.genericPoint = e.inv P.genericPoint :=
      ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hco,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hco⟩
    have h1 : Mori.RationalMap.transformPrimeDivisor e.inv.toRationalMap P = some Q :=
      (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff e.inv P Q).mpr hQg.symm
    have h2 : Mori.RationalMap.transformPrimeDivisor e.hom.toRationalMap Q = some P :=
      (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff e.hom Q P).mpr
        (by rw [hQg]; exact Scheme.inv_hom_apply e _)
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some h1,
      Mori.RationalMap.transformDivisor_single_of_eq_some h2]

/-- A rational map whose inverse is a rational map is dominant. -/
private theorem isDominant_of_isInverse_left_dn {X Y : Scheme.{0}} {f : X.RationalMap Y}
    {h : Y.RationalMap X} (H : Mori.RationalMap.IsInverse f h) : f.IsDominant := by
  obtain ⟨e, rfl, -⟩ := H
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
    e.isDominant_toPartialMap_hom

/-- A birational map is dominant. -/
private theorem isDominant_of_isBirational_dn {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    (hφ : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := hφ
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr
    e.isDominant_toPartialMap_hom

/-- A rational map followed by its inverse is the identity. -/
private theorem comp_eq_id_of_isInverse_dn {X Y : Scheme.{0}} [IsIntegral X] [Nonempty Y]
    {f : X.RationalMap Y} {h : Y.RationalMap X} [f.IsDominant]
    (H : Mori.RationalMap.IsInverse f h) : f.comp h = Scheme.RationalMap.id X := by
  obtain ⟨e, rfl, rfl⟩ := H
  haveI := e.isDominant_toPartialMap_hom
  have h := Scheme.PartialMap.toRationalMap_comp_eq_of_lift e.toPartialMap
    e.symm.toPartialMap (O := e.source) e.dense_source le_rfl e.iso.hom (by
      change e.iso.hom ≫ e.target.ι = (X.homOfLE (le_refl e.source)) ≫ e.iso.hom ≫ e.target.ι
      rw [Scheme.homOfLE_rfl, Category.id_comp])
  refine h.trans ?_
  change _ = (Scheme.PartialMap.id X).toRationalMap
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨e.source, e.dense_source, (le_refl e.source),
    (le_top : e.source ≤ (Scheme.PartialMap.id X).domain), ?_⟩
  simp [Scheme.PartialMap.restrict, Scheme.PartialMap.id]
  change e.iso.hom ≫ e.iso.inv ≫ e.source.ι = _
  rw [Iso.hom_inv_id_assoc]
  exact (Scheme.homOfLE_ι _ _).symm

/-- If the round down of `Δ` is the prime divisor `S`, then `Δ` has coefficient `1` along `S`. -/
private theorem coeff_eq_one_of_roundDown_dn {X : Scheme.{0}} {Δ : RDivisor X}
    (hb : ∀ P, 0 ≤ Δ.coeff P ∧ Δ.coeff P ≤ 1) {S : Mori.PrimeDivisor X}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1) : Δ.coeff S = 1 := by
  have h := congrArg (fun D : Divisor X => D.coeff S) hS
  simp only [DivisorWithCoeffs.coeff_roundDown] at h
  have h1 : ⌊Δ.coeff S⌋ = (Finsupp.single S (1 : ℤ) : Divisor X) S := by
    rw [h, DivisorWithCoeffs.coeff_apply]
  rw [Finsupp.single_eq_same] at h1
  have h2 := Int.floor_eq_iff.mp h1
  have := (hb S).2
  push_cast at h2
  linarith [h2.1]

/-- The support of `Δ - S` lies in the support of `Δ` away from `S`. -/
private theorem mem_support_sub_single_dn {X : Scheme.{0}} {Δ : RDivisor X}
    {S : Mori.PrimeDivisor X} (h : Δ.coeff S = 1) {B : Mori.PrimeDivisor X}
    (hB : B ∈ (Δ - Finsupp.single S (1 : ℝ)).support) : B ≠ S ∧ Δ.coeff B ≠ 0 := by
  classical
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hB
  have hBS : B ≠ S := by
    rintro rfl
    apply hB
    rw [Finsupp.single_eq_same]
    change Δ.coeff B - 1 = 0
    rw [h]; ring
  refine ⟨hBS, fun h0 => hB ?_⟩
  rw [Finsupp.single_apply, if_neg (Ne.symm hBS), sub_zero]
  exact h0

/-- **Linearity of the different.** If `Φ` is the different of `0` on `T` and `G` is a restriction
of `B` to `T`, then `Φ + G` is the different of `B`. -/
private theorem isFormIndependentDifferent_add_dn {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hQ : Fourfold.IsQFactorial sY) (hYn : IsNormalVariety ℂ sY) {T : Mori.PrimeDivisor Y}
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [CompactSpace T.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme]
    {n : ℕ} (hn : topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞))
    {Φ G : RDivisor T.idealSheaf.subscheme}
    (hΦ : RDivisor.IsFormIndependentDifferent sY T.idealSheaf.subschemeι T n 0 Φ)
    {B : RDivisor Y} (hB : B.coeff T = 0)
    (hG : RDivisor.IsRestriction T.idealSheaf.subschemeι T B G) :
    RDivisor.IsFormIndependentDifferent sY T.idealSheaf.subschemeι T n B (Φ + G) := by
  obtain ⟨⟨σ, ρ, hσ, hρ, hres, hcart⟩, huniv⟩ := hΦ
  have hD0 := huniv σ ρ hσ hρ hres hcart
  have hP : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Y) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  have hcartB := hQ.isCartierCombination
    (Divisor.toRDivisor (formDivisor sY σ) + Finsupp.single T 1 + B)
  have h1 := RDivisor.IsRestriction.smul_add_smul
    (hD0 : RDivisor.IsRestriction _ _ _ _) hG 1 1
  simp only [one_smul, add_zero] at h1
  have hdiff : RDivisor.IsDifferent sY T.idealSheaf.subschemeι T σ ρ B (Φ + G) := by
    unfold RDivisor.IsDifferent
    rw [show Φ + G + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ) =
      Φ + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ) + G by abel]
    exact h1
  exact (RDivisor.isDifferent_iff_isFormIndependentDifferent hYn hP hn hσ hρ hres hB hcartB
    (Φ + G)).mp hdiff

end Different

/-- **The data on a divisor determine a neighbourhood of it.** Let `U` be a normal projective
complex variety, `(X, Δ₁)` and `(X, Δ₂)` plt pairs with `⌊Δ₁⌋ = ⌊Δ₂⌋ = S` a prime divisor, and
`φᵢ : X ⤏ Yᵢ` a log canonical model of `K + Δᵢ` over `U` with `Yᵢ` `ℚ`-factorial and
`φᵢ_* S = Tᵢ` a prime divisor, `Φᵢ = Diff_{Tᵢ}(0)`. Let `χ : Y₁ ⤏ Y₂` with `χ ∘ φ₁ = φ₂` be a
small birational map over `U` whose induced map `σ : T₁ ⤏ T₂` is represented by an isomorphism
`e`, with `σ^* Φ₂ = Φ₁` and `(φ₁_* B)|_{T₁} = σ^* ((φ₂_* B)|_{T₂})` for every prime divisor
`B ≠ S` which is a component of `Δ₁` or `Δ₂`. Then `χ` is an isomorphism near `T₁`. -/
@[mmp "lem_bsl_determine_neighbourhood"]
public theorem IsLogCanonicalModel.isIsoNear_of_isSmallBirationalMapOver
    {X Y₁ Y₂ U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY₁ : Y₁ ⟶ Spec (.of ℂ)}
    {sY₂ : Y₂ ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁] [CompactSpace Y₁]
    [LocallyOfFiniteType sY₁]
    [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂] [CompactSpace Y₂]
    [LocallyOfFiniteType sY₂] [Y₂.IsSeparated]
    (hUn : IsNormalVariety ℂ sU) (hUp : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} (hπ : π ≫ sU = sX) (hπ₁ : π₁ ≫ sU = sY₁)
    (hπ₂ : π₂ ≫ sU = sY₂) (hY₁ : Fourfold.IsQFactorial sY₁) (hY₂ : Fourfold.IsQFactorial sY₂)
    {n : ℕ} {K : Divisor X} {Δ₁ Δ₂ : RDivisor X}
    (hΔ₁ : IsPurelyLogTerminal sX Δ₁) (hΔ₂ : IsPurelyLogTerminal sX Δ₂)
    {S : Mori.PrimeDivisor X} (hS₁ : DivisorWithCoeffs.roundDown Δ₁ = Finsupp.single S 1)
    (hS₂ : DivisorWithCoeffs.roundDown Δ₂ = Finsupp.single S 1)
    {φ₁ : X.RationalMap Y₁} {φ₂ : X.RationalMap Y₂} [φ₁.IsDominant]
    (hφ₁ : IsLogCanonicalModel sX sY₁ π π₁ (n + 1) K Δ₁ φ₁)
    (hφ₂ : IsLogCanonicalModel sX sY₂ π π₂ (n + 1) K Δ₂ φ₂)
    {T₁ : Mori.PrimeDivisor Y₁} {T₂ : Mori.PrimeDivisor Y₂}
    (hT₁ : Mori.RationalMap.transformPrimeDivisor φ₁ S = some T₁)
    (hT₂ : Mori.RationalMap.transformPrimeDivisor φ₂ S = some T₂)
    [IsIntegral T₁.idealSheaf.subscheme] [IsLocallyNoetherian T₁.idealSheaf.subscheme]
    [CompactSpace T₁.idealSheaf.subscheme] [IsNormal T₁.idealSheaf.subscheme]
    [IsIntegral T₂.idealSheaf.subscheme] [IsLocallyNoetherian T₂.idealSheaf.subscheme]
    [CompactSpace T₂.idealSheaf.subscheme] [IsNormal T₂.idealSheaf.subscheme]
    {Φ₁ : RDivisor T₁.idealSheaf.subscheme} {Φ₂ : RDivisor T₂.idealSheaf.subscheme}
    (hΦ₁ : RDivisor.IsFormIndependentDifferent sY₁ T₁.idealSheaf.subschemeι T₁ n 0 Φ₁)
    (hΦ₂ : RDivisor.IsFormIndependentDifferent sY₂ T₂.idealSheaf.subschemeι T₂ n 0 Φ₂)
    {χ : Y₁.RationalMap Y₂} (hχφ : φ₁.comp χ = φ₂) (hχ : IsSmallBirationalMapOver π₁ π₂ χ)
    (hχT : Mori.RationalMap.transformPrimeDivisor χ T₁ = some T₂)
    (e : T₁.idealSheaf.subscheme ≅ T₂.idealSheaf.subscheme)
    (he : e.hom.toRationalMap = inducedMap χ hχT)
    (hσΦ : Mori.RationalMap.transformDivisor e.inv.toRationalMap Φ₂ = Φ₁)
    (hσB : ∀ B : Mori.PrimeDivisor X, B ≠ S → (Δ₁.coeff B ≠ 0 ∨ Δ₂.coeff B ≠ 0) →
      ∀ (G₁ : RDivisor T₁.idealSheaf.subscheme) (G₂ : RDivisor T₂.idealSheaf.subscheme),
        RDivisor.IsRestriction T₁.idealSheaf.subschemeι T₁
          (Mori.RationalMap.transformDivisor φ₁ (Finsupp.single B 1)) G₁ →
        RDivisor.IsRestriction T₂.idealSheaf.subschemeι T₂
          (Mori.RationalMap.transformDivisor φ₂ (Finsupp.single B 1)) G₂ →
        Mori.RationalMap.transformDivisor e.inv.toRationalMap G₂ = G₁) :
    Mori.RationalMap.IsIsoNear χ T₁.support := by
  classical
  have hXn : IsNormalVariety ℂ sX := hΔ₁.isNormalVariety
  obtain ⟨hY₁n, hdim₁, K₁, hK₁, hamp₁⟩ := model_aux hUn hUp hXn hπ hπ₁ hφ₁
  obtain ⟨hY₂n, hdim₂, K₂, hK₂, hamp₂⟩ := model_aux hUn hUp hXn hπ hπ₂ hφ₂
  have hbc₁ := hφ₁.isBirationalContractionOver
  have hbc₂ := hφ₂.isBirationalContractionOver
  obtain ⟨ψ, hψ, hψc⟩ := hχ.exists_isInverse
  haveI hdom₂ : φ₂.IsDominant := isDominant_of_isBirational_dn hbc₂.isBirational
  haveI hdomχ : χ.IsDominant := isDominant_of_isInverse_left_dn hψ
  haveI hdomψ : ψ.IsDominant := isDominant_of_isInverse_left_dn hψ.symm
  have hcomp2 : ∀ B : RDivisor X, Mori.RationalMap.transformDivisor φ₂ B =
      Mori.RationalMap.transformDivisor χ (Mori.RationalMap.transformDivisor φ₁ B) := fun B => by
    rw [← hχφ]
    exact IsBirationalContractionOver.transformDivisor_comp hXn hY₁n hY₂n hbc₁
      hχ.isBirationalContractionOver B
  have hφψ : φ₂.comp ψ = φ₁ := by
    subst hχφ
    rw [Scheme.RationalMap.comp_assoc, comp_eq_id_of_isInverse_dn hψ,
      Scheme.RationalMap.comp_id]
  have hcomp1 : ∀ B : RDivisor X, Mori.RationalMap.transformDivisor φ₁ B =
      Mori.RationalMap.transformDivisor ψ (Mori.RationalMap.transformDivisor φ₂ B) := fun B => by
    have := IsBirationalContractionOver.transformDivisor_comp hXn hY₂n hY₁n hbc₂ hψc B
    rwa [hφψ] at this
  have hcoeff₁ : ∀ D : RDivisor X, (Mori.RationalMap.transformDivisor φ₁ D).coeff T₁ =
      D.coeff S := fun D => hbc₁.coeff_transformDivisor hXn.1 hY₁n hT₁ D
  have hcoeff₂ : ∀ D : RDivisor X, (Mori.RationalMap.transformDivisor φ₂ D).coeff T₂ =
      D.coeff S := fun D => hbc₂.coeff_transformDivisor hXn.1 hY₂n hT₂ D
  have hΔ₁S : Δ₁.coeff S = 1 := coeff_eq_one_of_roundDown_dn hΔ₁.isBoundary hS₁
  have hΔ₂S : Δ₂.coeff S = 1 := coeff_eq_one_of_roundDown_dn hΔ₂.isBoundary hS₂
  have hcS : ∀ Δ : RDivisor X, Δ.coeff S = 1 → (Δ - Finsupp.single S (1 : ℝ)).coeff S = 0 := by
    intro Δ h
    rw [DivisorWithCoeffs.coeff_sub, h]
    change (1 : ℝ) - (Finsupp.single S (1 : ℝ) : RDivisor X) S = 0
    simp
  have hsingle₁ : Mori.RationalMap.transformDivisor φ₁ (Finsupp.single S (1 : ℝ)) =
      Finsupp.single T₁ 1 := Mori.RationalMap.transformDivisor_single_of_eq_some hT₁ 1
  have hsingle₂ : Mori.RationalMap.transformDivisor φ₂ (Finsupp.single S (1 : ℝ)) =
      Finsupp.single T₂ 1 := Mori.RationalMap.transformDivisor_single_of_eq_some hT₂ 1
  have hdiv₁ : ∀ Δ : RDivisor X, Mori.RationalMap.transformDivisor φ₁
      (Δ - Finsupp.single S (1 : ℝ)) =
      Mori.RationalMap.transformDivisor φ₁ Δ - Finsupp.single T₁ 1 := fun Δ => by
    rw [map_sub, hsingle₁]
  have hdiv₂ : ∀ Δ : RDivisor X, Mori.RationalMap.transformDivisor φ₂
      (Δ - Finsupp.single S (1 : ℝ)) =
      Mori.RationalMap.transformDivisor φ₂ Δ - Finsupp.single T₂ 1 := fun Δ => by
    rw [map_sub, hsingle₂]
  have hP₁ : Set.range T₁.idealSheaf.subschemeι.base = (T₁.support : Set Y₁) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  have hP₂ : Set.range T₂.idealSheaf.subschemeι.base = (T₂.support : Set Y₂) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
  have hex₁ : ∀ D : RDivisor X, D.coeff S = 0 → ∃ G, RDivisor.IsRestriction
      T₁.idealSheaf.subschemeι T₁ (Mori.RationalMap.transformDivisor φ₁ D) G := fun D hD =>
    (RDivisor.existsUnique_isRestriction T₁.idealSheaf.subschemeι T₁ hP₁ _
      (hY₁.isCartierCombination _) (by rw [hcoeff₁]; exact hD)).exists
  have hex₂ : ∀ D : RDivisor X, D.coeff S = 0 → ∃ G, RDivisor.IsRestriction
      T₂.idealSheaf.subschemeι T₂ (Mori.RationalMap.transformDivisor φ₂ D) G := fun D hD =>
    (RDivisor.existsUnique_isRestriction T₂.idealSheaf.subschemeι T₂ hP₂ _
      (hY₂.isCartierCombination _) (by rw [hcoeff₂]; exact hD)).exists
  obtain ⟨G₁₁, G₂₁, hG₁₁, hG₂₁, hrel₁⟩ := exists_match_dn φ₁ φ₂ T₁.idealSheaf.subschemeι
    T₂.idealSheaf.subschemeι T₁ T₂ S (fun B => Δ₁.coeff B ≠ 0 ∨ Δ₂.coeff B ≠ 0)
    e.inv.toRationalMap hex₁ hex₂ (fun B hQ hBS => hσB B hBS hQ) (Δ₁ - Finsupp.single S 1)
    (fun B hB => by
      obtain ⟨h1, h2⟩ := mem_support_sub_single_dn hΔ₁S hB
      exact ⟨Or.inl h2, h1⟩)
  obtain ⟨G₁₂, G₂₂, hG₁₂, hG₂₂, hrel₂⟩ := exists_match_dn φ₁ φ₂ T₁.idealSheaf.subschemeι
    T₂.idealSheaf.subschemeι T₁ T₂ S (fun B => Δ₁.coeff B ≠ 0 ∨ Δ₂.coeff B ≠ 0)
    e.inv.toRationalMap hex₁ hex₂ (fun B hQ hBS => hσB B hBS hQ) (Δ₂ - Finsupp.single S 1)
    (fun B hB => by
      obtain ⟨h1, h2⟩ := mem_support_sub_single_dn hΔ₂S hB
      exact ⟨Or.inr h2, h1⟩)
  have hA₁₁ := isFormIndependentDifferent_add_dn hY₁ hY₁n hdim₁ hΦ₁
    (B := Mori.RationalMap.transformDivisor φ₁ (Δ₁ - Finsupp.single S 1))
    (by rw [hcoeff₁]; exact hcS _ hΔ₁S) hG₁₁
  have hA₁₂ := isFormIndependentDifferent_add_dn hY₁ hY₁n hdim₁ hΦ₁
    (B := Mori.RationalMap.transformDivisor φ₁ (Δ₂ - Finsupp.single S 1))
    (by rw [hcoeff₁]; exact hcS _ hΔ₂S) hG₁₂
  have hA₂₁ := isFormIndependentDifferent_add_dn hY₂ hY₂n hdim₂ hΦ₂
    (B := Mori.RationalMap.transformDivisor φ₂ (Δ₁ - Finsupp.single S 1))
    (by rw [hcoeff₂]; exact hcS _ hΔ₁S) hG₂₁
  have hA₂₂ := isFormIndependentDifferent_add_dn hY₂ hY₂n hdim₂ hΦ₂
    (B := Mori.RationalMap.transformDivisor φ₂ (Δ₂ - Finsupp.single S 1))
    (by rw [hcoeff₂]; exact hcS _ hΔ₂S) hG₂₂
  rw [hdiv₁] at hA₁₁ hA₁₂
  rw [hdiv₂] at hA₂₁ hA₂₂
  haveI hsep₁ : Y₁.IsSeparated :=
    ⟨by
      haveI := hY₁n.1
      rw [show Limits.terminal.from Y₁ = sY₁ ≫ Limits.terminal.from (Spec (.of ℂ)) from
        Limits.terminal.hom_ext _ _]
      infer_instance⟩
  have hhom : Mori.RationalMap.transformDivisor e.hom.toRationalMap (Φ₁ + G₁₁) = Φ₂ + G₂₁ := by
    rw [← hσΦ, ← hrel₁, ← map_add]
    haveI : T₁.idealSheaf.subscheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from T₁.idealSheaf.subschemeι]; infer_instance⟩
    haveI : T₂.idealSheaf.subscheme.IsSeparated :=
      ⟨by rw [← Limits.terminal.comp_from T₂.idealSheaf.subschemeι]; infer_instance⟩
    rw [transformDivisor_hom_inv_dn]
  refine IsSmallBirationalMapOver.isIsoNear_support hUp hUn hY₁ hY₂
    hbc₁.isGrothendieckProjective_target hbc₂.isGrothendieckProjective_target hπ₁ hπ₂ hχ hψ hχT
    he.symm hK₁ hK₂ (Γ₂ := Mori.RationalMap.transformDivisor φ₂ Δ₂) ?_ hamp₂
    ⟨Φ₂ + G₂₂, hA₂₂, ?_⟩ (Γ'₁ := Mori.RationalMap.transformDivisor φ₁ Δ₁) ?_ hamp₁
    ⟨Φ₁ + G₁₁, hA₁₁, ?_⟩
  · have := hcoeff₂ Δ₂
    rw [hΔ₂S] at this
    exact this
  · rw [← hcomp1 Δ₂, map_add, hσΦ, hrel₂]
    exact hA₁₂
  · have := hcoeff₁ Δ₁
    rw [hΔ₁S] at this
    exact this
  · rw [← hcomp2 Δ₁, hhom]
    exact hA₂₁

end MMP.BCHM.RationalMap
