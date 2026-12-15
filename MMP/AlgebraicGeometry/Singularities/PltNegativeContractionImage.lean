module
public import MMP.AlgebraicGeometry.Singularities.DivisorOverRealization
public import MMP.AlgebraicGeometry.MMP.Contraction.NegativeContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CommonResolutionLogDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.MultiplicityLinearForm

/-!
# The image of a plt pair under a negative birational contraction

If `φ : X ⤏ Y` is a `(K_X + Δ)`-negative birational contraction of normal varieties, `(X, Δ)` is a
purely log terminal pair with canonical divisor `K_X`, and `K_Y + φ_* Δ` is `ℝ`-Cartier for
`K_Y = φ_* K_X`, then `(Y, φ_* Δ)` is a purely log terminal pair.

On a common resolution `(W, p, q)` of `φ` with `E = p^*(K_X + Δ) - q^*(K_Y + φ_* Δ) ≥ 0`, the
log discrepancy of a divisor `F` over `Y` with respect to `(Y, φ_* Δ)` equals the log discrepancy
of `F` with respect to `(X, Δ)` plus the coefficient `mult_F E ≥ 0` of `F` in the pull-back of `E`.
The multiplicity `mult_F E` is positive when the centre of `F` on `X` is a `φ`-exceptional prime
divisor, and the log discrepancy of `F` with respect to `(X, Δ)` is positive when `F` is
exceptional over `X`.

## Main results

* `BCHM.RationalMap.IsNegative.isPurelyLogTerminal_transformDivisor`: if `φ` is
  `(K_X + Δ)`-negative and `(X, Δ)` is plt, then `(Y, φ_* Δ)` is plt.

## Implementation notes

`IsNegative.isPurelyLogTerminal_transformDivisor` is stated for a birational contraction `φ` over
an arbitrary base `U`, with structure morphisms `π : X ⟶ U` and `πY : Y ⟶ U`; [BCHM] takes
`U = Spec ℂ`, with `π` and `πY` the structure morphisms of the projective varieties `X` and `Y`
over `ℂ`. The hypothesis `RationalMap.IsNegative` contains the projectivity of `X` and `Y` over
`U`, through `RationalMap.IsBirationalContractionOver`, and the `ℝ`-Cartier condition on
`K_Y + φ_* Δ = φ_*(K_X + Δ)`, as an `ℝ`-Cartier pull-back `q^*(φ_*(K_X + Δ))` to a common
resolution `(W, p, q)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Helpers

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor' {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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
      rw [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- An `ℝ`-divisor with a pull-back is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_of_isRCartierPullback' {X' Y' : Scheme.{0}}
    [IsLocallyNoetherian X'] [IsNormal X'] [IsLocallyNoetherian Y'] [IsNormal Y']
    {f : Y' ⟶ X'} {D : RDivisor X'} {G : RDivisor Y'} (h : IsRCartierPullback f D G) :
    IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs]⟩

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty centre on `X`. -/
private theorem hasNonemptyCenter_valuation' {X' : Scheme.{0}}
    {sX' : X' ⟶ Spec (.of ℂ)} [IsIntegral X'] (E : ProperDivisorOver ℂ sX') :
    HasNonemptyCenter ℂ sX' E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  refine ⟨⟨E.Y, E.f ≫ sX', E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX' E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

/-- A divisor over `W` with respect to one structure morphism is one with respect to an equal
structure morphism, with the same valuation. -/
private theorem exists_properDivisorOver_of_eq' {W : Scheme.{0}}
    [IsIntegral W] {s s' : W ⟶ Spec (.of ℂ)} (h : s = s') (E : ProperDivisorOver ℂ s) :
    ∃ E' : ProperDivisorOver ℂ s', E'.valuation = E.valuation := by
  subst h
  exact ⟨E, rfl⟩

section Forms

variable {X' Y' : Scheme.{0}} {sX' : X' ⟶ Spec (.of ℂ)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']
  [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y']

open MMP.Positivity in
/-- For a proper birational morphism `f : Y → X` of normal varieties of dimension `n` and a
canonical divisor `K_Y` of `Y`, there is a nonzero rational top form `ω` on `X` with
`div_Y(f^*ω) = K_Y` and `div_X(ω) = f_* K_Y`. -/
private theorem exists_divisorOfForm_eq_transformDivisor' (hX : IsNormalVariety ℂ sX')
    {f : Y' ⟶ X'} [LocallyOfFiniteType (f ≫ sX')] (hY : IsNormalVariety ℂ (f ≫ sX')) [IsProper f]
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
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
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
normal varieties of dimension `n` over `ℂ`, `(W, p, q)` a common resolution and `K` a canonical
divisor of `X`. Then there are nonzero rational top forms `ω_X`, `ω_Y` with `K = div ω_X`,
`φ_* K = div ω_Y` a canonical divisor of `Y`, and `div (p^* ω_X) = div (q^* ω_Y)`. -/
private theorem exists_forms_of_isCommonResolution {U W : Scheme.{0}} {sY : Y' ⟶ Spec (.of ℂ)}
    [LocallyOfFiniteType sY] [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    {p : W ⟶ X'} {q : W ⟶ Y'} [LocallyOfFiniteType (p ≫ sX')] [LocallyOfFiniteType (q ≫ sY)]
    (hX : IsNormalVariety ℂ sX') (hY : IsNormalVariety ℂ sY) {π : X' ⟶ U} {πY : Y' ⟶ U}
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
  have hWp : IsNormalVariety ℂ (p ≫ sX') := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX' := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hss]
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

/-- A prime divisor exceptional over `Y` for `q` has no strict transform under `q`. -/
private theorem transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor' {W Y : Scheme.{0}}
    [IsReduced W] (sY : Y ⟶ Spec (.of ℂ)) [IsIntegral Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] [IsSeparated (Y ↘ ⊤_ Scheme)] (q : W ⟶ Y) {Q : Mori.PrimeDivisor W}
    (h : IsExceptionalPrimeDivisor sY q Q) :
    Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap Q = none := by
  rcases hq : Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap Q with _ | F
  · rfl
  · exact (Helpers_lem_voc_sections_non_positive.false_of_isExceptionalPrimeDivisor sY
      ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q Q F).1 hq) h).elim

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse' {X W : Scheme.{0}} [IsIntegral W] [IsIntegral X]
    [IsSeparated (X ↘ ⊤_ Scheme)] {p : W ⟶ X} {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) (g : X.PartialMap W)
    (hg : g.toRationalMap = h) : g.hom ≫ p = g.domain.ι := by
  have h1 : (g.compHom p).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hinv.compHom_eq_id
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  exact h2.trans (Category.comp_id _)

/-- **A prime divisor without strict transform is exceptional.** Let `p : W ⟶ X` be a proper
birational morphism with inverse `h`, `q : W ⟶ Y` a birational morphism and `φ = q ∘ h`. A prime
divisor `G` of `X` that `φ` does not send to a prime divisor of `Y` is `φ`-exceptional. -/
private theorem isExceptional_of_transformPrimeDivisor_eq_none' {X Y W : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsSeparated (X ↘ ⊤_ Scheme)]
    [IsSeparated (Y ↘ ⊤_ Scheme)]
    {p : W ⟶ X} [IsProper p] [IsDominant p] {q : W ⟶ Y} [IsSeparated q] [IsDominant q]
    (hq : Function.Bijective (functionFieldMap q)) {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) {φ : X.RationalMap Y}
    (hcomp : h.compHom q = φ) {G : Mori.PrimeDivisor X}
    (hG : Mori.RationalMap.transformPrimeDivisor φ G = none) :
    Mori.RationalMap.IsExceptional φ G := by
  subst hcomp
  rw [Mori.RationalMap.isExceptional_iff]
  intro _
  have hdom : G.genericPoint ∈ h.domain :=
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one (𝟙 X) p h
      hinv.compHom_eq_id G.coheight_genericPoint.le
  obtain ⟨g, hgG, hg⟩ := Mori.RationalMap.definedAt_iff.mp hdom
  have hgp := hom_comp_eq_of_isInverse' hinv g hg
  have hrep : (g.compHom q).toRationalMap = h.compHom q := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
  rw [MMP.Flips.le_closedsCodimension_iff_le_coheight,
    MMP.Flips.coe_transform_eq_closure_singleton (g.compHom q) hrep G hgG]
  set w := g.hom ⟨G.genericPoint, hgG⟩ with hw
  have hpw : p w = G.genericPoint := by
    change (g.hom ≫ p) ⟨G.genericPoint, hgG⟩ = _
    rw [hgp]; rfl
  set y := q w with hy
  have hy' : (g.compHom q).hom ⟨G.genericPoint, hgG⟩ = y := rfl
  suffices h2 : 2 ≤ Order.coheight y by
    intro x hx
    have hxy : x ≤ y := specializes_iff_mem_closure.mpr hx
    exact h2.trans (Order.coheight_anti hxy)
  by_contra hlt
  push Not at hlt
  have hy1 : Order.coheight y ≤ 1 := by
    by_contra h
    push Not at h
    exact absurd (Order.add_one_le_of_lt h) (by rw [one_add_one_eq_two]; exact not_le.mpr hlt)
  rcases eq_or_ne (Order.coheight y) 0 with h0 | h0
  · have hmax : IsMax y := Order.coheight_eq_zero.mp h0
    have hgen : y = genericPoint Y := by
      have h1 : y ≤ genericPoint Y :=
        specializes_iff_mem_closure.mpr ((genericPoint_spec Y).specializes trivial).mem_closure
      exact (Specializes.antisymm (hmax h1) h1).eq
    have hqW : q (genericPoint W) = genericPoint Y :=
      map_genericPoint_of_isDominant q
    haveI : ValuationRing (Y.presheaf.stalk (q (genericPoint W))) := by
      rw [hqW]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI : ValuationRing (Y.presheaf.stalk (q w)) := by
      rw [← hy, hgen]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq (genericPoint W)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq w
    have heq : w = genericPoint W :=
      MMP.Positivity.eq_of_isIso_stalkMap q hq (by rw [hqW, ← hy, hgen])
    have h1 := G.coheight_genericPoint
    rw [← hpw, heq, map_genericPoint_of_isDominant p] at h1
    have h0X : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr fun z _ =>
        specializes_iff_mem_closure.mpr ((genericPoint_spec X).specializes trivial).mem_closure
    rw [h0X] at h1
    exact zero_ne_one h1
  · have h1 : Order.coheight y = 1 := le_antisymm hy1 (Order.one_le_iff_ne_zero.mpr h0)
    have hF := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y h1
    rw [MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (g.compHom q) hrep hgG
      (E := AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h1) (hF.trans hy'.symm)] at hG
    exact Option.some_ne_none _ hG

/-- The pull-back of a divisor along the identity is the divisor itself. -/
private theorem isPullback_id' {W : Scheme.{0}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] (M : Divisor W)
    (hB : ∀ Z : irreducibleComponents W, (𝟙 W : W ⟶ W) (componentGenericPoint W Z) ∉ M.supp) :
    M.IsPullback (𝟙 W) hB M := by
  intro U φ hφ E hE
  have hmem := E.map_componentGenericPoint_mem (𝟙 W) hE
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hmem (hB E.component)
    (isGenericPoint_componentGenericPoint W E.component).mem
  rw [pullbackComponent_eq hB hφ hmem (isGenericPoint_componentGenericPoint W E.component).mem a
    ha]
  rw [hφ E hE, PrimeDivisor.ord_eq_ordUnit]
  congr 1
  ext
  change (φ : RationalFunctions W) E.component = _
  rw [← ha]
  unfold stalkToRationalFunctions
  simp [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- A normal variety over `ℂ` is separated over the terminal scheme. -/
private theorem isSeparated_of_isNormalVariety {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}
    (hZ : IsNormalVariety ℂ s) : IsSeparated (Z ↘ ⊤_ Scheme) := by
  have := hZ.1
  rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- Two valuations whose pull-backs along a surjective ring map agree are equal. -/
private theorem valuation_eq_of_comap_eq {R S : Type*} [Ring R] [Ring S] {f : R →+* S}
    (hf : Function.Surjective f) {v v' : Valuation S ℤᵐ⁰} (h : v.comap f = v'.comap f) :
    v = v' := by
  refine Valuation.ext fun t => ?_
  obtain ⟨s, rfl⟩ := hf t
  exact DFunLike.congr_fun h s

/-- The difference of two `ℝ`-divisors with pull-backs is an `ℝ`-combination of Cartier
divisors. -/
private theorem exists_isCartier_sum_of_isRCartierPullback' {X' Y' W' : Scheme.{0}}
    [IsLocallyNoetherian X'] [IsNormal X'] [IsLocallyNoetherian Y'] [IsNormal Y']
    [IsLocallyNoetherian W'] [IsNormal W'] {p : W' ⟶ X'} {q : W' ⟶ Y'} {D : RDivisor X'}
    {D' : RDivisor Y'} {pD qD : RDivisor W'} (hp : IsRCartierPullback p D pD)
    (hq : IsRCartierPullback q D' qD) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor W'), (∀ j, (L j).IsCartier) ∧
      pD - qD = ∑ j, r j • Divisor.toRDivisor (L j) := by
  obtain ⟨m₁, r₁, L₁, L₁', hL₁, -, hpb₁, hG₁⟩ := hp
  obtain ⟨m₂, r₂, L₂, L₂', hL₂, -, hpb₂, hG₂⟩ := hq
  have hL₁c : ∀ j, (L₁' j).IsCartier := fun j =>
    Divisor.IsPullback.isCartier (hpb₁ j).2 (hL₁ j)
  have hL₂c : ∀ j, (L₂' j).IsCartier := fun j =>
    Divisor.IsPullback.isCartier (hpb₂ j).2 (hL₂ j)
  refine ⟨m₁ + m₂, Fin.append r₁ (-r₂), Fin.append L₁' L₂',
    Fin.addCases (fun j => by simpa using hL₁c j) (fun j => by simpa using hL₂c j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul,
    Finset.sum_neg_distrib, ← hG₁, ← hG₂]
  exact sub_eq_add_neg _ _

section Resolution

variable {X Y W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
  [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
  {p : W ⟶ X} {q : W ⟶ Y} [IsProper p] [IsProper q] [IsDominant p] [IsDominant q]
  [LocallyOfFiniteType (p ≫ sX)] [LocallyOfFiniteType (q ≫ sY)]

omit [CompactSpace X] [CompactSpace W] [LocallyOfFiniteType (p ≫ sX)] in
/-- A divisor `D` over `W` pushes forward to a divisor `DX` over `X`. If `DX` is not exceptional,
`ord_D` is the valuation of a prime divisor `G` of `W` whose strict transform is a prime divisor
`P` of `X`. -/
private theorem exists_properDivisorOver_comap_valuation (hXv : IsNormalVariety ℂ sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (hWp : IsNormalVariety ℂ (p ≫ sX))
    (hpb : IsBirationalMorphism p) (D : ProperDivisorOver ℂ (p ≫ sX)) :
    ∃ DX : ProperDivisorOver ℂ sX, DX.valuation = D.valuation.comap (functionFieldMap p) ∧
      (¬ DX.IsExceptional → ∃ (G : Mori.PrimeDivisor W) (P : Mori.PrimeDivisor X),
        Mori.RationalMap.transformPrimeDivisor p.toRationalMap G = some P ∧
        D.valuation = G.divisorialValuation ∧
        G.divisorialValuation.comap (functionFieldMap p) = P.divisorialValuation) := by
  haveI := isSeparated_of_isNormalVariety hXv
  haveI := D.isIntegral
  haveI := D.isDominant
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  have hDXn : IsNormalVariety ℂ ((D.f ≫ p) ≫ sX) := by
    rw [Category.assoc]; exact D.isNormalVariety
  have hDXb : IsBirationalMorphism (D.f ≫ p) :=
    MMP.Mori.IsPair.isBirationalMorphism_comp D.isBirationalMorphism hpb
  haveI : IsProper (D.f ≫ p) := by
    haveI := D.isProper
    infer_instance
  let DX : ProperDivisorOver ℂ sX := ⟨⟨D.Y, D.f ≫ p, hDXn, hDXb, D.E⟩, inferInstance⟩
  have hDXval : DX.valuation = D.valuation.comap (functionFieldMap p) := by
    ext t
    exact congrArg _ (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply
      D.f p t).symm
  refine ⟨DX, hDXval, fun hex => ?_⟩
  have hIE : ¬ IsExceptionalPrimeDivisor sX (D.f ≫ p) D.E := fun ⟨_, _, _, h⟩ => hex h
  obtain ⟨P, -, hvP⟩ :=
    exists_primeDivisor_of_not_isExceptionalPrimeDivisor hXv hn (D.f ≫ p) hDXn hDXb hIE
  have hvP' : DX.valuation = P.divisorialValuation := hvP
  obtain ⟨G, hGη, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hXv hWp hpb P
  have hGnex : ¬ IsExceptionalPrimeDivisor sX p G := by
    intro h
    have := (Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight
      hXv hWp hpb G).mp h
    rw [hGη, P.coheight_genericPoint] at this
    exact absurd this (by norm_num)
  obtain ⟨P', hGη', hvG⟩ :=
    exists_primeDivisor_of_not_isExceptionalPrimeDivisor hXv hn p hWp hpb hGnex
  have hPP : P' = P :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hGη'.symm.trans hGη)
  subst hPP
  have hGval : G.divisorialValuation.comap (functionFieldMap p) = P'.divisorialValuation := hvG
  exact ⟨G, P', (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G P').2 hGη,
    valuation_eq_of_comap_eq hpb.functionFieldMap_bijective.2
      (hDXval.symm.trans (hvP'.trans hGval.symm)), hGval⟩

omit [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [CompactSpace W] [IsProper p] [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] in
/-- The divisor `ord_G` of a prime divisor `G` of `W` has multiplicity `coeff_G R` along `R`, for
every presentation `R = ∑ r_j L_j` of an `ℝ`-Cartier divisor `R`. -/
private theorem exists_isMultiplicityAlong_coeff {R : RDivisor W} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor W} (hWp : IsNormalVariety ℂ (p ≫ sX)) (hLc : ∀ j, (L j).IsCartier)
    (hpres : R = ∑ j, r j • Divisor.toRDivisor (L j)) (G : Mori.PrimeDivisor W) :
    ∃ E : ProperDivisorOver ℂ (p ≫ sX), E.valuation = G.divisorialValuation ∧
      IsMultiplicityAlong (p ≫ sX) R r L E.valuation E (R.coeff G) := by
  let EG : ProperDivisorOver ℂ (p ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor ℂ hWp G, (inferInstance : IsProper (𝟙 W))⟩
  have hEGval : EG.valuation = G.divisorialValuation := Valuation.ext fun g => by
    change G.divisorialValuation (functionFieldMap (𝟙 W) g) = _
    rw [functionFieldMap_id_apply]
  refine ⟨EG, hEGval, ?_⟩
  refine ⟨hWp, hasNonemptyCenter_valuation' EG, rfl, hLc, hpres, L, fun j => ⟨fun Z =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 W) (L j) Z,
    isPullback_id' (L j) _⟩, ?_⟩
  rw [hpres, coeff_sum_smul_toRDivisor]
  rfl

omit [CompactSpace X] [LocallyOfFiniteType sX] [CompactSpace W] [LocallyOfFiniteType (p ≫ sX)]
  [LocallyOfFiniteType (q ≫ sY)] in
/-- If a prime divisor `G` of `W` has a strict transform `P` under `p` and `ord_G` pulls back along
`q` to the valuation of an exceptional divisor `F` over `Y`, then `P` is `φ`-exceptional. -/
private theorem isExceptional_of_comap_valuation_eq {U : Scheme.{0}} {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)]
    (hXv : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    (hφbc : IsBirationalContractionOver π πY φ) (hpq : IsCommonResolution sX sY φ p q)
    (hWq : IsNormalVariety ℂ (q ≫ sY)) (hqb : IsBirationalMorphism q)
    {F : ProperDivisorOver ℂ sY} (hF : F.IsExceptional) {G : Mori.PrimeDivisor W}
    {P : Mori.PrimeDivisor X}
    (hGP : Mori.RationalMap.transformPrimeDivisor p.toRationalMap G = some P)
    (hFG : G.divisorialValuation.comap (functionFieldMap q) = F.valuation) :
    Mori.RationalMap.IsExceptional φ P := by
  let F' : ProperDivisorOver ℂ sY := ⟨⟨W, q, hWq, hqb, G⟩, inferInstance⟩
  have hF'val : F'.valuation = F.valuation := by
    rw [← hFG]; rfl
  have hGq : IsExceptionalPrimeDivisor sY q G := by
    refine ⟨hWq, hqb, inferInstance, ?_⟩
    change F'.IsExceptional
    unfold ProperDivisorOver.IsExceptional at hF ⊢
    rw [ProperDivisorOver.center_eq_of_valuation_eq hY.1 hF'val]
    exact hF
  have hqG := transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor' sY q hGq
  have h1 := Mori.IsCommonResolution.transformDivisor_snd_eq hXv hY hφbc hpq
    (Finsupp.single G (1 : ℝ))
  rw [Mori.RationalMap.transformDivisor_single_of_eq_none hqG,
    Mori.RationalMap.transformDivisor_single_of_eq_some hGP] at h1
  have hφP : Mori.RationalMap.transformPrimeDivisor φ P = none := by
    rcases hφP : Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · rfl
    · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hφP] at h1
      exact absurd h1.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  obtain ⟨h, hinv, hcomp⟩ := hpq.exists_isInverse_compHom
  exact isExceptional_of_transformPrimeDivisor_eq_none' (p := p) (q := q)
    hqb.functionFieldMap_bijective hinv hcomp hφP

omit [LocallyOfFiniteType (q ≫ sY)] in
/-- On a common resolution `(W, p, q)` of `φ`, every exceptional divisor `F` over `Y` is
`ord_E ∘ q^*` for a divisor `E` over `W` whose multiplicity `μ` along
`R = p^*(K_X + Δ) - q^*(K_Y + φ_* Δ) ≥ 0` and log discrepancy `bX` with respect to `(X, Δ)`
satisfy `0 < bX + μ`. -/
private theorem exists_isMultiplicityAlong_pos_of_isExceptional {U : Scheme.{0}} {π : X ⟶ U}
    {πY : Y ⟶ U} {φ : X.RationalMap Y} [IsSeparated (X ↘ ⊤_ Scheme)]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (hXv : IsNormalVariety ℂ sX)
    (hY : IsNormalVariety ℂ sY) (hφbc : IsBirationalContractionOver π πY φ)
    (hpq : IsCommonResolution sX sY φ p q) {n : ℕ} {Δ : RDivisor X}
    (hΔ : IsPurelyLogTerminal sX Δ) {ωX : RationalPluriForms sX n 1} (hωX0 : ωX ≠ 0)
    (hK : (divisorOfForm ωX).IsCanonicalDivisor sX n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ωX) + Δ))
    {R : RDivisor W} (hle : 0 ≤ R) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor W}
    (hLc : ∀ j, (L j).IsCartier) (hpres : R = ∑ j, r j • Divisor.toRDivisor (L j))
    (hstr : ∀ (G : Mori.PrimeDivisor W) (P : Mori.PrimeDivisor X),
      Mori.RationalMap.transformPrimeDivisor p.toRationalMap G = some P →
        Mori.RationalMap.IsExceptional φ P → R.coeff G ≠ 0)
    {F : ProperDivisorOver ℂ sY} (hF : F.IsExceptional) (D : ProperDivisorOver ℂ (p ≫ sX))
    (hD : D.valuation.comap (functionFieldMap q) = F.valuation) :
    ∃ (E : ProperDivisorOver ℂ (p ≫ sX)) (μ bX : ℝ),
      IsMultiplicityAlong (p ≫ sX) R r L E.valuation E μ ∧
      E.valuation.comap (functionFieldMap q) = F.valuation ∧
      IsLogDiscrepancy sX n (divisorOfForm ωX) Δ (E.valuation.comap (functionFieldMap p)) bX ∧
      0 < bX + μ := by
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hpq.comp_eq_comp]
  obtain ⟨DX, hDXval, hDX⟩ := exists_properDivisorOver_comap_valuation hXv
    hK.topologicalKrullDim_eq hWp hpq.isBirationalMorphism_fst D
  by_cases hex : DX.IsExceptional
  · obtain ⟨a, ha⟩ := MMP.Flips.exists_isDiscrepancy_of_isCartierCombination hXv hK hKΔ DX
    have ha' : IsDiscrepancy sX n (divisorOfForm ωX) Δ (D.valuation.comap (functionFieldMap p)) a :=
      hDXval ▸ ha
    have hpos : 0 < 1 + a :=
      hΔ.logDiscrepancy_pos n (divisorOfForm ωX) DX hex (1 + a) ⟨a, ha, rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, IsMultiplicityAlong (p ≫ sX) R r L D.valuation D μ :=
      MMP.Flips.exists_isMultiplicityAlong_of_eq_sum hLc hpres hWp
        (hasNonemptyCenter_valuation' D) rfl
    exact ⟨D, μ, 1 + a, hμ, hD, ⟨a, ha', rfl⟩, by linarith [hμ.nonneg hle]⟩
  · obtain ⟨G, P', hGP, hνG, hGval⟩ := hDX hex
    obtain ⟨EG, hEGval, hμG⟩ := exists_isMultiplicityAlong_coeff hWp hLc hpres G
    have hEGp : EG.valuation.comap (functionFieldMap p) = P'.divisorialValuation := by
      rwa [hEGval]
    have hEGq : EG.valuation.comap (functionFieldMap q) = F.valuation := by
      rwa [hEGval, ← hνG]
    have hbX : IsLogDiscrepancy sX n (divisorOfForm ωX) Δ
        (EG.valuation.comap (functionFieldMap p)) (1 + -Δ.coeff P') :=
      ⟨-Δ.coeff P', by
        rw [hEGp]; exact isDiscrepancy_divisorialValuation hXv (n := n) ωX hωX0 hK hKΔ P', rfl⟩
    have hPexc : Mori.RationalMap.IsExceptional φ P' :=
      isExceptional_of_comap_valuation_eq hXv hY hφbc hpq hWq hpq.isBirationalMorphism_snd hF hGP
        (by rwa [← hνG])
    have hpos : 0 < R.coeff G := lt_of_le_of_ne (hle G) (Ne.symm (hstr G P' hGP hPexc))
    have h1 := (hΔ.isBoundary P').2
    exact ⟨EG, R.coeff G, 1 + -Δ.coeff P', hμG, hEGq, hbX, by linarith⟩

/-- On a common resolution, an exceptional divisor `F` over `Y` has positive log discrepancy with
respect to `(Y, φ_* Δ)`. -/
private theorem pos_of_isLogDiscrepancy_of_isCommonResolution {U : Scheme.{0}} {π : X ⟶ U}
    {πY : Y ⟶ U} {φ : X.RationalMap Y} (hXv : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    (hφbc : IsBirationalContractionOver π πY φ) (hpq : IsCommonResolution sX sY φ p q) {n : ℕ}
    {Δ : RDivisor X} (hΔ : IsPurelyLogTerminal sX Δ) {ωX : RationalPluriForms sX n 1}
    {ωY : RationalPluriForms sY n 1} (hωX0 : ωX ≠ 0) (hωY0 : ωY ≠ 0)
    (hK : (divisorOfForm ωX).IsCanonicalDivisor sX n)
    (hKYc : (divisorOfForm ωY).IsCanonicalDivisor sY n)
    (hωpq : divisorOfForm (pullbackRationalPluriForms sX p ωX) =
      divisorOfForm (pullbackRationalPluriForms sY q ωY))
    {pD qD' : RDivisor W}
    (hpD : IsRCartierPullback p (Divisor.toRDivisor (divisorOfForm ωX) + Δ) pD)
    (hqD : IsRCartierPullback q
      (Divisor.toRDivisor (divisorOfForm ωY) + Mori.RationalMap.transformDivisor φ Δ) qD')
    (hle : 0 ≤ pD - qD')
    (hstr : ∀ (G : Mori.PrimeDivisor W) (P : Mori.PrimeDivisor X),
      Mori.RationalMap.transformPrimeDivisor p.toRationalMap G = some P →
        Mori.RationalMap.IsExceptional φ P → (pD - qD').coeff G ≠ 0)
    {F : ProperDivisorOver ℂ sY} (hF : F.IsExceptional) {n' : ℕ} {K' : Divisor Y} {b : ℝ}
    (hb : IsLogDiscrepancy sY n' K' (Mori.RationalMap.transformDivisor φ Δ) F.valuation b) :
    0 < b := by
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_of_isNormalVariety hXv
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := isSeparated_of_isNormalVariety hY
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hss]
  obtain ⟨m, r, L, hLc, hpres⟩ := exists_isCartier_sum_of_isRCartierPullback' hpD hqD
  obtain ⟨a₁, ⟨-, -, -, E₁, ω₁, m₁', r₁', L₁'', hE₁, -, hw₁⟩, hb₁⟩ := hb
  obtain ⟨D₁, hD₁, -⟩ := ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hY.1 q hWq.1
    hpq.isBirationalMorphism_snd F
  obtain ⟨D₂, hD₂⟩ := exists_properDivisorOver_of_eq' hss D₁
  obtain ⟨E, μ, bX, hμ, hEq, hbX, hpos⟩ :=
    exists_isMultiplicityAlong_pos_of_isExceptional hXv hY hφbc hpq hΔ hωX0 hK
      (isCartierCombination_of_isRCartierPullback' hpD) hle hLc hpres hstr hF D₂ (by rwa [hD₂])
  have h3 := (Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add hXv hY hpq hωX0
    hωY0 hK hKYc hωpq hpD hqD hμ bX).mp hbX
  rw [hEq] at h3
  obtain ⟨a₂, ⟨-, -, -, E₂, ω₂, m₂', r₂', L₂'', hE₂, -, hw₂⟩, hb₂⟩ := h3
  have hnn : n' = n := by exact_mod_cast hw₁.2.1.symm.trans hw₂.2.1
  subst hnn
  have := hw₁.eq hw₂ (hE₁.trans hE₂.symm)
  linarith

end Resolution

end Helpers

/-- **The image of a plt pair under a negative birational contraction is plt.** Let
`φ : X ⤏ Y` be a birational contraction over `U` of normal varieties over `ℂ`, `K_X` a canonical
divisor of `X` and `(X, Δ)` a plt pair. If `φ` is `(K_X + Δ)`-negative, then `(Y, φ_* Δ)` is a
plt pair. -/
@[mmp "lem_bnv_negative_plt"]
public theorem IsNegative.isPurelyLogTerminal_transformDivisor
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hY : IsNormalVariety ℂ sY) {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hΔ : IsPurelyLogTerminal sX Δ)
    (hφ : IsNegative sX sY π πY φ (Divisor.toRDivisor K + Δ)) :
    IsPurelyLogTerminal sY (Mori.RationalMap.transformDivisor φ Δ) := by
  classical
  have hXv : IsNormalVariety ℂ sX := hΔ.isNormalVariety
  have hφbc := hφ.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, hWlN, hWN, pD, qD', hpD, hqD', hle, -, hstr⟩ :=
    hφ.exists_commonResolution
  haveI := hWlN
  haveI := hWN
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rwa [hss]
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
  have hbd : IsBoundary (Mori.RationalMap.transformDivisor φ Δ) := fun Q => by
    obtain ⟨P, hPQ⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
      by_contra hcon
      exact hφbc.not_isInverseExceptional Q fun P hP => hcon ⟨P, hP⟩
    rw [hφbc.coeff_transformDivisor hXv.1 hY hPQ Δ]
    exact hΔ.isBoundary P
  have hsumY : Divisor.toRDivisor (divisorOfForm ωY) + Mori.RationalMap.transformDivisor φ Δ =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor (divisorOfForm ωX) + Δ) := by
    rw [map_add, transformDivisor_toRDivisor', hKY]
  have hqD : IsRCartierPullback q (Divisor.toRDivisor (divisorOfForm ωY) +
      Mori.RationalMap.transformDivisor φ Δ) qD' := by
    rwa [hsumY]
  refine ⟨⟨hY, DivisorWithCoeffs.isEffective_iff_nonneg.2 fun Q => (hbd Q).1, n,
    divisorOfForm ωY, hKYc, isCartierCombination_of_isRCartierPullback' hqD⟩, hbd, ?_⟩
  intro n' K' F hF b hb
  exact pos_of_isLogDiscrepancy_of_isCommonResolution hXv hY hφbc hpq hΔ hωX0 hωY0 hK hKYc hωpq
    hpD hqD hle hstr hF hb

end MMP.BCHM.RationalMap
