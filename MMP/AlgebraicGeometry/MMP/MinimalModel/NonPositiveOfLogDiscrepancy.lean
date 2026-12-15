module
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfEffectivePushforward
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.NonExceptionalLogDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardValuation
public import MMP.AlgebraicGeometry.Singularities.BoundaryComparison
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
# Non-positivity of a birational contraction by log discrepancies

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal quasi-projective varieties,
`φ : X ⤏ Y` a birational contraction over `U`, `(X, Δ)` a log pair and `Γ = φ_* Δ`, such that
`K_Y + Γ` is `ℝ`-Cartier and nef over `U`. Then `φ` is `(K_X + Δ)`-non-positive if and only if
`a_ℓ(ord_F, X, Δ) ≤ a_ℓ(ord_F, Y, Γ)` for every `φ`-exceptional prime divisor `F` of `X`.

On a common resolution `(W, p, q)` of `φ`, with `E = p^*(K_X + Δ) - q^*(K_Y + Γ)`, the
coefficient of `p_* E` along a prime divisor `P` of `X` is `a_ℓ(ord_P, Y, Γ) - a_ℓ(ord_P, X, Δ)`.
It vanishes for the `P` not contracted by `φ`, so `p_* E ≥ 0` exactly when the inequality holds
along the `φ`-exceptional divisors. Since `K_Y + Γ` is nef over `U`,
`BCHM.RationalMap.IsBirationalContractionOver.isNonPositive_of_transformDivisor_nonneg` turns
`p_* E ≥ 0` into the non-positivity of `φ`.

## Main results

* `BCHM.RationalMap.isNonPositive_iff_forall_isExceptional_isLogDiscrepancy_le`: `φ` is
  `(K_X + Δ)`-non-positive if and only if `a_ℓ(ord_F, X, Δ) ≤ a_ℓ(ord_F, Y, Γ)` for every
  `φ`-exceptional prime divisor `F` of `X`.

## Implementation notes

The varieties are over `ℂ`, with structure morphisms `sX`, `sY`, `sU`, and `π`, `π_Y` are
morphisms over `ℂ`. Normality of `U` is not assumed.

The canonical divisor `K_X = K` (of dimension `n`) is an explicit argument, and `K_Y = φ_* K` is
its birational transform `Mori.RationalMap.transformDivisor`. Then `K_Y + Γ = φ_* (K_X + Δ)`, and
the hypothesis that it is `ℝ`-Cartier and nef over `U` is `Flips.IsRelativelyNef`, which contains
a presentation as a real combination of Cartier divisors.

The divisor `ord_F` of `ℂ(X) = ℂ(Y)` is the divisorial valuation of `F` on `ℂ(X)`, and on `ℂ(Y)`
its composite with the identification `θ : ℂ(Y) → ℂ(X)` of function fields induced by `φ`
(`Spec θ` followed by the generic point of `Y` is the restriction of `φ` to the generic point of
`X`). Log discrepancies are the relation `Flips.IsLogDiscrepancy`; the inequality
`a_ℓ(ord_F, X, Δ) ≤ a_ℓ(ord_F, Y, Γ)` says that every value of the first is at most every value of
the second.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.3
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

universe u

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_iii {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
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

section Forms

variable {k : Type u} [Field k] [PerfectField k] {X' Y' : Scheme.{u}} {sX' : X' ⟶ Spec (.of k)}
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']
  [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] [CompactSpace Y']

open MMP.Positivity in
/-- For a proper birational morphism `f : Y → X` of normal varieties of dimension `n` and a
canonical divisor `K_Y` of `Y`, there is a nonzero rational top form `ω` on `X` with
`div_Y(f^*ω) = K_Y` and `div_X(ω) = f_* K_Y`. -/
private theorem exists_divisorOfForm_eq_transformDivisor_iii (hX : IsNormalVariety k sX')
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
private theorem exists_forms_of_isCommonResolution_iii {U W : Scheme.{u}}
    {sY : Y' ⟶ Spec (.of k)}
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
  obtain ⟨ωY, hωY0, hωYdiv, hωYpb⟩ := exists_divisorOfForm_eq_transformDivisor_iii hY hWq
    hpq.isBirationalMorphism_snd hnY hKWq
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  have hcanY : (divisorOfForm ωY).IsCanonicalDivisor sY n :=
    hK₀.of_linearlyEquivalent (by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hωY0)
  have hKY : divisorOfForm ωY = Mori.RationalMap.transformDivisor φ K := by
    apply Divisor.toRDivisor_injective
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX' p ω)))
    rw [transformDivisor_toRDivisor_iii, transformDivisor_toRDivisor_iii, hpush, hKω] at h1
    rw [hωYdiv, h1, transformDivisor_toRDivisor_iii]
  exact ⟨ω, ωY, hω0, hωY0, hKω, hKY, hcanY, hωYpb.symm⟩

end Forms

section NonExceptional

variable {X' Y' : Scheme.{u}}

private theorem isDominant_of_isInverse_left_iii {f : X'.RationalMap Y'} {h : Y'.RationalMap X'}
    (H : Mori.RationalMap.IsInverse f h) : f.IsDominant := by
  obtain ⟨e, rfl, -⟩ := H
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr e.isDominant_toPartialMap_hom

private theorem comp_eq_id_of_isInverse_iii [IsIntegral X'] [Nonempty Y'] {f : X'.RationalMap Y'}
    {h : Y'.RationalMap X'} [f.IsDominant] (H : Mori.RationalMap.IsInverse f h) :
    f.comp h = Scheme.RationalMap.id X' := by
  obtain ⟨e, rfl, rfl⟩ := H
  exact e.toRationalMap_comp_symm_toRationalMap

/-- A representative of a birational map, defined at the generic point of a prime divisor, does
not send it to a point of coheight zero. -/
private theorem coheight_image_ne_zero_iii [IsIntegral X'] [IsIntegral Y'] [X'.IsSeparated]
    {φ : X'.RationalMap Y'} (hφ : Mori.RationalMap.IsBirational φ) (g : X'.PartialMap Y')
    (hg : g.toRationalMap = φ) (P : Mori.PrimeDivisor X') (hP : P.genericPoint ∈ g.domain) :
    Order.coheight (g.hom ⟨P.genericPoint, hP⟩) ≠ 0 := by
  intro h0
  obtain ⟨e, he⟩ := hφ
  have hinv : Mori.RationalMap.IsInverse φ e.symm.toRationalMap := ⟨e, he, rfl⟩
  haveI := isDominant_of_isInverse_left_iii hinv
  haveI : IsDominant g.hom :=
    (Scheme.PartialMap.isDominant_toRationalMap_iff g).mp (hg ▸ inferInstance)
  have hcomp := comp_eq_id_of_isInverse_iii hinv
  subst hg
  set y := g.hom ⟨P.genericPoint, hP⟩ with hy
  have hyη : y = genericPoint Y' := by
    have h1 : genericPoint Y' ⤳ y := genericPoint_specializes y
    have h2 : y ⤳ genericPoint Y' := Scheme.le_iff_specializes.mp
      ((Order.coheight_eq_zero.mp h0) (Scheme.le_iff_specializes.mpr h1))
    exact (h2.antisymm h1).eq
  have hηt : genericPoint Y' ∈ e.target :=
    (genericPoint_specializes _).mem_open e.target.2 e.dense_target.nonempty.choose_spec
  have hyt : y ∈ e.target := hyη ▸ hηt
  obtain ⟨hd, hval⟩ := g.exists_comp_hom_apply e.symm.toPartialMap P.genericPoint hP hyt
  have hc : (g.comp e.symm.toPartialMap).toRationalMap =
      (Scheme.PartialMap.id X').toRationalMap :=
    (Scheme.RationalMap.toRationalMap_comp g e.symm.toPartialMap).symm.trans hcomp
  have hid := MMP.Positivity.PartialMap.hom_apply_eq_of_toRationalMap_eq hc hd
    (show P.genericPoint ∈ (Scheme.PartialMap.id X').domain from trivial)
  have hid' : (Scheme.PartialMap.id X').hom ⟨P.genericPoint, trivial⟩ = P.genericPoint := rfl
  rw [hval, hid'] at hid
  have h1 : Order.coheight (e.symm.toPartialMap.hom ⟨y, hyt⟩) = 0 := by
    let z : e.target.toScheme := ⟨y, hyt⟩
    change Order.coheight (e.source.ι (e.iso.inv z)) = 0
    rw [Topology.IsOpenEmbedding.coheight_eq _ e.source.ι.isOpenEmbedding,
      Topology.IsOpenEmbedding.coheight_eq _ e.iso.inv.isOpenEmbedding]
    have := Topology.IsOpenEmbedding.coheight_eq (x := z) _ e.target.ι.isOpenEmbedding
    rw [← h0]
    exact this.symm
  rw [hid, P.coheight_genericPoint] at h1
  exact absurd h1 (by norm_num)

/-- A non-exceptional prime divisor of a birational map between separated integral schemes has a
transform. -/
private theorem exists_transformPrimeDivisor_eq_some_of_not_isExceptional_iii [IsIntegral X']
    [IsIntegral Y'] [X'.IsSeparated] [Y'.IsSeparated] {φ : X'.RationalMap Y'}
    (hφ : Mori.RationalMap.IsBirational φ) {P : Mori.PrimeDivisor X'}
    (h : ¬ Mori.RationalMap.IsExceptional φ P) :
    ∃ Q, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
  obtain ⟨hdef, hlt⟩ := not_imp.mp (mt Mori.RationalMap.isExceptional_iff.mpr h)
  obtain ⟨g, hP, hg⟩ := Mori.RationalMap.definedAt_iff.mp hdef
  have htr := MMP.Flips.coe_transform_eq_closure_singleton g hg P hP
  set y := g.hom ⟨P.genericPoint, hP⟩ with hy
  have hle : Order.coheight y ≤ 1 := by
    rw [MMP.Flips.le_closedsCodimension_iff_le_coheight] at hlt
    push Not at hlt
    obtain ⟨x, hx, hx2⟩ := hlt
    rw [htr] at hx
    have hxy : x ≤ y := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hx)
    have h3 := Order.coheight_anti hxy
    have h4 : Order.coheight x ≤ 1 := by
      generalize Order.coheight x = t at hx2 ⊢
      induction t using ENat.recTopCoe with
      | top => exact absurd hx2 (by simp)
      | coe n =>
        have h6 : n < 2 := by exact_mod_cast hx2
        have h7 : n ≤ 1 := by omega
        exact_mod_cast h7
    exact h3.trans h4
  have hne := coheight_image_ne_zero_iii hφ g hg P hP
  have h1 : Order.coheight y = 1 := le_antisymm hle (ENat.one_le_iff_ne_zero.mpr hne)
  exact ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h1,
    MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hP
      (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y h1)⟩

end NonExceptional

/-- If `f(η_E) = η_Q` and `f^♯ : 𝒪_{Y,Q} ⟶ 𝒪_{X,E}` is an isomorphism, then `v_E`, seen on
`k(Y)` through `f`, is `v_Q`. -/
private theorem valuationOver_eq_of_isIso_iii {Y X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) [IsDominant f] (E : Mori.PrimeDivisor Y) (Q : Mori.PrimeDivisor X)
    (heq : f E.genericPoint = Q.genericPoint) [IsIso (f.stalkMap E.genericPoint)] :
    E.valuationOver f = Q.divisorialValuation := by
  refine Valuation.ext fun t => ?_
  rw [Mori.PrimeDivisor.valuationOver_apply]
  by_cases ht : t = 0
  · rw [ht, map_zero, map_zero, map_zero]
  rw [Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).mpr ht),
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ht,
    MMP.Positivity.ord_functionFieldMap_of_isIso f E Q heq t]

end Aux

/-- **The difference of log discrepancies along a strict transform.** Let `(W, p, q)` be a common
resolution of a birational contraction `φ : X ⤏ Y` with `ℝ`-Cartier pull-backs `p^*(K + Δ)` and
`q^*(φ_*(K + Δ))`, and let `G` be a prime divisor of `W` with `p_* G = P`. Then `ord_P` has log
discrepancies `a` over `(X, Δ)` and `b` over `(Y, φ_* Δ)` (through `θ`), and the coefficient of
`p^*(K + Δ) - q^*(φ_*(K + Δ))` along `G` is `b - a`. -/
private theorem exists_isLogDiscrepancy_coeff_eq_iii
    {X Y U W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsLocallyNoetherian W] [IsNormal W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    {pD qD : RDivisor W}
    (hpD : IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD)
    (hqD : IsRCartierPullback q
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD)
    {P : Mori.PrimeDivisor X} {G : Mori.PrimeDivisor W}
    (hG : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P) :
    ∃ a b : ℝ, IsLogDiscrepancy sX n K Δ P.divisorialValuation a ∧
      IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
        (Mori.RationalMap.transformDivisor φ Δ) (P.divisorialValuation.comap θ) b ∧
      (pD - qD).coeff G = b - a := by
  classical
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
  haveI : IsSeparated (X ↘ ⊤_ Scheme) :=
    Helpers_thm_bqp_klt_compactification.isSeparated_terminal_of' hX
  have hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ) :=
    Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback_target hpD
  have hbij := hpq.isBirationalMorphism_fst.functionFieldMap_bijective
  obtain ⟨ωX, ωY, hωX0, hωY0, hωXK, hKY, hKYc, hωpq⟩ :=
    exists_forms_of_isCommonResolution_iii hX hY hφ hpq hK
  subst hωXK
  have hsumY : Divisor.toRDivisor (divisorOfForm ωY) + Mori.RationalMap.transformDivisor φ Δ =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor (divisorOfForm ωX) + Δ) := by
    rw [map_add, transformDivisor_toRDivisor_iii, hKY]
  have hqD' : IsRCartierPullback q (Divisor.toRDivisor (divisorOfForm ωY) +
      Mori.RationalMap.transformDivisor φ Δ) qD := by
    rwa [hsumY]
  let EW : ProperDivisorOver ℂ (p ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor ℂ hWp G, (inferInstance : IsProper (𝟙 W))⟩
  have hνG : EW.valuation = G.divisorialValuation := Valuation.ext fun g => by
    change G.divisorialValuation (functionFieldMap (𝟙 W) g) = _
    rw [functionFieldMap_id_apply]
  have hη : p G.genericPoint = P.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G P).1 hG
  haveI : ValuationRing (X.presheaf.stalk (p G.genericPoint)) := by
    have := P.isDiscreteValuationRing_localRing
    rw [hη]; infer_instance
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing p hbij G.genericPoint
  have hvalp : EW.valuation.comap (functionFieldMap p) = P.divisorialValuation := by
    rw [hνG]
    exact valuationOver_eq_of_isIso_iii p G P hη
  have hEc : IsCartierCombination (pD - qD) := by
    have h1 := Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback
      hpD
    have h2 := Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback
      hqD
    have := h1.smul_add_smul h2 1 (-1)
    simpa [sub_eq_add_neg] using this
  obtain ⟨m, r, L, hLc, hsum⟩ := hEc
  have hEsum : pD - qD = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hsum
  have hE : IsRCartierPullback (𝟙 W) (pD - qD) (pD - qD) :=
    Helpers_thm_bqp_klt_compactification.isRCartierPullback_id' hLc hEsum
  obtain ⟨m', r', L', L'', hLc', hD', hpb, hG'⟩ := id hE
  have hμ : IsMultiplicityAlong (p ≫ sX) (pD - qD) r' L' EW.valuation EW
      ((pD - qD).coeff G) := by
    refine ⟨hWp, EW.hasNonemptyCenter, rfl, hLc', hD', L'', hpb, ?_⟩
    rw [hG']
    exact coeff_sum_smul_toRDivisor r' L'' G
  have haP : IsLogDiscrepancy sX n (divisorOfForm ωX) Δ P.divisorialValuation
      (1 + -Δ.coeff P) :=
    ⟨-Δ.coeff P, isDiscrepancy_divisorialValuation hX ωX hωX0 hK hKΔ P, rfl⟩
  have ha : IsLogDiscrepancy sX n (divisorOfForm ωX) Δ
      (EW.valuation.comap (functionFieldMap p)) (1 + -Δ.coeff P) := by
    rwa [hvalp]
  have hiff := (MMP.Mori.IsCommonResolution.isLogDiscrepancy_iff_isLogDiscrepancy_add hX hY hpq
    hωX0 hωY0 hK hKYc hωpq hpD hqD' hμ (1 + -Δ.coeff P)).mp ha
  have hvalq : EW.valuation.comap (functionFieldMap q) = P.divisorialValuation.comap θ := by
    rw [← hvalp]
    obtain ⟨h', hinv, hq⟩ := hpq.exists_isInverse_compHom
    ext y
    have hy := Helpers_lem_voc_sections_non_positive.functionFieldMap_apply_eq_of_ht φ p q h'
      hinv hq θ hθ y
    change EW.valuation (functionFieldMap q y) = EW.valuation (functionFieldMap p (θ y))
    rw [hy]
  refine ⟨1 + -Δ.coeff P, 1 + -Δ.coeff P + (pD - qD).coeff G, haP, ?_, by ring⟩
  rwa [← hvalq, ← hKY]

/-- If `a_ℓ(ord_F, X, Δ) ≤ a_ℓ(ord_F, Y, Γ)` for every `φ`-exceptional prime divisor `F`, then
`p_* (p^*(K + Δ) - q^*(φ_*(K + Δ))) ≥ 0` on a common resolution `(W, p, q)` of `φ`. -/
private theorem transformDivisor_pD_sub_qD_nonneg_iii
    {X Y U W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsLocallyNoetherian W] [IsNormal W] [X.IsSeparated] [Y.IsSeparated]
    (hXn : IsNormalVariety ℂ sX) (hYn : IsNormalVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {p : W ⟶ X} {q : W ⟶ Y} (hpq : IsCommonResolution sX sY φ p q)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ))
    {pD qD : RDivisor W}
    (hpD : IsRCartierPullback p (Divisor.toRDivisor K + Δ) pD)
    (hqD : IsRCartierPullback q
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) qD)
    (H : ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
        ∀ a b : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation a →
          IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
            (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b →
          a ≤ b) :
    0 ≤ Mori.RationalMap.transformDivisor (X := W) p.toRationalMap (pD - qD) := by
  classical
  have hWv : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  have hpb := hpq.isBirationalMorphism_fst
  haveI : IsDominant p := hpb.isDominant
  intro P
  obtain ⟨G, hG, huniq⟩ :=
    MMP.BCHM.existsUnique_transformPrimeDivisor_eq_some hXn hWv.1 hpb P
  have hcoeff : (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap
      (pD - qD)).coeff P = (pD - qD).coeff G :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hG huniq (pD - qD)
  obtain ⟨a, b, ha, hb, hab⟩ :=
    exists_isLogDiscrepancy_coeff_eq_iii hXn hYn hφ hpq θ hθ hK hpD hqD hG
  change (0 : ℝ) ≤ (Mori.RationalMap.transformDivisor (X := W) p.toRationalMap
      (pD - qD)).coeff P
  rw [hcoeff, hab]
  by_cases hexc : Mori.RationalMap.IsExceptional φ P
  · have := H P hexc a b ha hb
    linarith
  · obtain ⟨Q, hQ⟩ := exists_transformPrimeDivisor_eq_some_of_not_isExceptional_iii
      hφ.isBirational hexc
    rw [MMP.Mori.RationalMap.IsBirational.divisorialValuation_comap_eq hφ.isBirational θ hθ
      hQ] at hb
    obtain ⟨b₁, hb₁, rfl⟩ := hb
    obtain ⟨a₁, ha₁, rfl⟩ := ha
    obtain ⟨hKY, hKYΓ, -⟩ := id hb₁
    have hb₂ := (IsBirationalContractionOver.isLogDiscrepancy_divisorialValuation_iff hφ hXn
      hYn hK hKΔ hKY hKYΓ hQ (1 + b₁)).mp ⟨b₁, hb₁, rfl⟩
    obtain ⟨b₂, hb₂, hbb⟩ := hb₂
    have := ha₁.eq hb₂
    linarith

/-- If `a_ℓ(ord_F, X, Δ) ≤ a_ℓ(ord_F, Y, Γ)` for every `φ`-exceptional prime divisor `F`, then
`φ` is `(K + Δ)`-non-positive (the reverse direction of BCHM Lemma 3.6.3). -/
public theorem isNonPositive_of_forall_isExceptional_isLogDiscrepancy_le
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    (sU : U ⟶ Spec (.of ℂ)) [Mori.IsQuasiProjectiveVariety ℂ sU]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] [QuasiCompact sY]
    [X.IsSeparated] [Y.IsSeparated]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hYq : Mori.IsQuasiProjectiveVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hΔ : IsLogPair sX Δ) (hXn : IsNormalVariety ℂ sX) (hYn : IsNormalVariety ℂ sY)
    (hnef : IsRelativelyNef ℂ sY πY
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)))
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    (H : ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
        ∀ a b : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation a →
          IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
            (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b →
          a ≤ b) :
    IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  haveI hYv : AlgebraicGeometry.IsVariety ℂ sY := hYn.1
  obtain ⟨n₀, K₀, hK₀, hc₀⟩ := hΔ.exists_isCanonicalDivisor
  have hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ) :=
    (MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor sX hXn hK₀
      hK).isCartierCombination_toRDivisor_add hc₀
  have hD'c : IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) := by
    obtain ⟨m'', r'', L'', hL'', hD'', -⟩ := id hnef
    exact ⟨m'', r'', L'', hL'', by simpa only [toRDivisor_eq_mapCoeffs] using hD''⟩
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU :=
    ((isQuasiProjectiveVariety_iff ℂ sU).1 inferInstance).1
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  obtain ⟨W, p, q, hpq, -, hLN, hN, hC, F₀, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg
      sU hXn hYn hφ.isGrothendieckProjective hφ.isGrothendieckProjective_target hπs hπYs
      hφ.isBirational hφ.isOver
  haveI := hLN
  haveI := hN
  haveI := hC
  have hWv : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  obtain ⟨pD, hpD, -⟩ := existsUnique_isRCartierPullback p hKΔ
  obtain ⟨qD', hqD', -⟩ := existsUnique_isRCartierPullback q hD'c
  exact (IsBirationalContractionOver.isNonPositive_of_transformDivisor_nonneg hXn hXq hYn hYq
    hφ hpq hpD hqD' hnef
    (transformDivisor_pD_sub_qD_nonneg_iii hXn hYn hφ hpq θ hθ hK hKΔ hpD hqD' H)).1

/-- **Non-positivity by log discrepancies** (BCHM Lemma 3.6.3). Let `π : X ⟶ U` and
`π_Y : Y ⟶ U` be projective morphisms of normal quasi-projective varieties over `ℂ`,
`φ : X ⤏ Y` a birational contraction over `U`, `(X, Δ)` a log pair with canonical divisor `K`,
and `Γ = φ_* Δ`, such that `K_Y + Γ = φ_* (K + Δ)` is `ℝ`-Cartier and nef over `U`. Let
`θ : ℂ(Y) → ℂ(X)` be the identification of function fields induced by `φ`. Then `φ` is
`(K + Δ)`-non-positive if and only if `a_ℓ(ord_F, X, Δ) ≤ a_ℓ(ord_F, Y, Γ)` for every
`φ`-exceptional prime divisor `F` of `X`. -/
@[mmp "lem_bcv_enough_iii"]
public theorem isNonPositive_iff_forall_isExceptional_isLogDiscrepancy_le
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    (sU : U ⟶ Spec (.of ℂ)) [Mori.IsQuasiProjectiveVariety ℂ sU]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] [QuasiCompact sY]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hYq : Mori.IsQuasiProjectiveVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hΔ : IsLogPair sX Δ)
    (hnef : IsRelativelyNef ℂ sY πY
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)))
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) :
    IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ) ↔
      ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
        ∀ a b : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation a →
          IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
            (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b →
          a ≤ b := by
  classical
  have hXn : IsNormalVariety ℂ sX := hΔ.isNormalVariety
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  haveI hYv : AlgebraicGeometry.IsVariety ℂ sY := ((isQuasiProjectiveVariety_iff ℂ sY).1 hYq).1
  have hYn : IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  haveI : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sX]; infer_instance⟩
  haveI : Y.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sY]; infer_instance⟩
  exact ⟨fun hNP F _ a b ha hb => hNP.le_of_isLogDiscrepancy θ hθ ha hb,
    isNonPositive_of_forall_isExceptional_isLogDiscrepancy_le sU hXq hYq hπs hπYs hφ hK hΔ hXn hYn
      hnef θ hθ⟩

end MMP.BCHM.RationalMap
