module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.PolytopeWeakModelsQFactorial
public import MMP.AlgebraicGeometry.MMP.MinimalModel.QFactorialSmallCrepantModel
public import MMP.AlgebraicGeometry.Singularities.SmallBirationalAdjointPullback
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelSmallSource
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinear
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionBig
public import MMP.AlgebraicGeometry.MMP.Contraction.ProjectiveBirationalContraction
public import MMP.Analysis.Convex.Polyhedron.AffineImage
public import MMP.Analysis.Convex.Polyhedron.Vertices
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakModelLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CrepantPullbackInvariance
public import MMP.AlgebraicGeometry.MMP.Compactification.DivisorClosure
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.Intersection.CartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Singularities.Snc.OpenImmersion

/-!
# Finiteness of weak log canonical models for a klt polytope

Assume `BCHM.ExistenceOfLogTerminalModels` and `BCHM.Nonvanishing` in dimension `n`. Let
`π : X ⟶ U` be a surjective morphism of normal projective complex varieties with `dim X = n`, `A`
an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` a rational affine subspace of the `ℝ`-divisors
on `X` and `𝒞 ⊆ 𝓛_A(V)` a rational polytope such that `(X, Δ)` is klt for every `Δ ∈ 𝒞`. Then
there are finitely many birational maps `ψ_j : X ⤏ Z_j` over `U`, onto normal varieties projective
over `U`, such that every weak log canonical model `ψ : X ⤏ Z` of `K_X + Δ` over `U`, for any
`Δ ∈ 𝒞`, is `ξ ∘ ψ_j` for some `j` and some isomorphism `ξ : Z_j ≅ Z`.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.exists_eq_compHom_of_forall_isKawamataLogTerminal`:
  under `ExistenceOfLogTerminalModels` and `Nonvanishing` in dimension `n`, the weak log canonical
  models of the boundaries of a klt rational polytope `𝒞 ⊆ 𝓛_A(V)` are, up to isomorphism,
  finitely many.

## Implementation notes

The setting is that of `BCHM.ExistenceOfLogTerminalModels` and `BCHM.Nonvanishing`: varieties
over `ℂ` in `Scheme.{0}`, the scheme-theoretic properties of `X` as instances, and `π` a morphism
over `ℂ`, `π ≫ s_U = s_X`. The canonical divisor `K` of `X` is explicit, and the weak log
canonical models are those of `K + Δ`; a model `Z` is a variety over `U`, `π_Z ≫ s_U = s_Z`.

That `X` is a normal variety of dimension `n` and `K` a canonical divisor are not separate
hypotheses: they are contained in the klt condition `Flips.IsKawamataLogTerminal` on `K` and `Δ`
for any `Δ ∈ 𝒞`, and the statement is vacuous when `𝒞` is empty.

The `ℚ`-divisor `A` enters `𝓛_A(V)` and ampleness through `Mori.QDivisor.toRDivisor`. The finite
family is indexed by `Fin l`; each `ψ_j` is birational and over `U`, onto a normal variety `Z_j`
with `π_{Z_j}` projective and over `ℂ`. The composite `ξ ∘ ψ_j` of a rational map with an
isomorphism is `AlgebraicGeometry.Scheme.RationalMap.compHom`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 7.2
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section KltTop

/-- An isomorphism is projective. -/
private theorem isProjective_of_isIso_kl {Y Z : Scheme.{0}} (e : Y ⟶ Z) [IsIso e] :
    IsGrothendieckProjective e := by
  obtain ⟨E, h1, h2, h3, i, hi, hie⟩ := AlgebraicGeometry.isProjective_id Z
  haveI := hi
  exact ⟨E, h1, h2, h3, e ≫ i, inferInstance, by rw [Category.assoc, hie, Category.comp_id]⟩

/-- **A non-positive birational contraction from a pull-back.** If `q : Y ⟶ Z` is a projective
birational morphism over `U'` and `D` is the pull-back of `D'`, then `q` is `D`-non-positive. -/
private theorem isNonPositive_of_isRCartierPullback_kl
    {Y Z U' : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    {π : Y ⟶ U'} {πZ : Z ⟶ U'} (hπ : IsGrothendieckProjective π)
    (hπZ : IsGrothendieckProjective πZ)
    (q : Y ⟶ Z) (hqs : q ≫ sZ = sY) (hqp : IsGrothendieckProjective q)
    (hqb : IsBirationalMorphism q) (hqπ : q ≫ πZ = π) (hY : IsNormalVariety ℂ sY)
    (hZ : IsNormalVariety ℂ sZ) {D : RDivisor Y} {D' : RDivisor Z}
    (hpb : IsRCartierPullback q D' D) :
    RationalMap.IsNonPositive sY sZ π πZ q.toRationalMap D := by
  classical
  have hYq : IsNormalVariety ℂ (q ≫ sZ) := hqs ▸ hY
  haveI : IsProper q := hqp.isProper
  haveI : IsProper πZ := hπZ.isProper
  haveI : IsDominant q := hqb.isDominant
  haveI := Helpers_thm_bqp_klt_compactification.isSeparated_terminal_of' hZ
  have hover : MMP.Flips.RationalMap.IsOver π πZ q.toRationalMap := by
    rw [MMP.Flips.RationalMap.IsOver, ← hqπ, Scheme.Hom.toRationalMap,
      ← Scheme.RationalMap.compHom_toRationalMap]
    rfl
  have hcodim := RationalMap.isMorphismInCodimOne_of_isOver hY π πZ q.toRationalMap hover
  have hnotinv : ∀ F, ¬ RationalMap.IsInverseExceptional q.toRationalMap F := by
    intro F hF
    obtain ⟨E, hE, -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hZ hYq hqb F
    exact hF E ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q E F).2 hE)
  have hpush : Mori.RationalMap.transformDivisor q.toRationalMap D = D' :=
    transformDivisor_of_isRCartierPullback hZ hYq hqb hpb
  obtain ⟨m, r, L, L', hL, hD', hpbj, hG⟩ := hpb
  have hL' : ∀ j, (L' j).IsCartier := fun j => (hpbj j).choose_spec.isCartier (hL j)
  have hid : IsRCartierPullback (𝟙 Y) D D :=
    Helpers_thm_bqp_klt_compactification.isRCartierPullback_id' hL' hG
  have hcr : IsCommonResolution sY sZ q.toRationalMap (𝟙 Y) q :=
    { isNormalVariety := by rw [Category.id_comp]; exact hY
      isGrothendieckProjective_fst := AlgebraicGeometry.isProjective_id Y
      isBirationalMorphism_fst := isBirationalMorphism_of_isIso _
      isGrothendieckProjective_snd := hqp
      isBirationalMorphism_snd := hqb
      comp_eq_comp := by rw [Category.id_comp]; exact hqs
      exists_isInverse_compHom := by
        refine ⟨Scheme.Hom.toRationalMap (𝟙 Y), ?_, ?_⟩
        · simpa using Helpers_thm_bqp_klt_compactification.isInverse_of_isIso' (𝟙 Y)
        · rw [Scheme.Hom.toRationalMap, Scheme.Hom.toRationalMap,
            ← Scheme.RationalMap.compHom_toRationalMap]
          simp }
  refine ⟨⟨hπ, hπZ, hqb, hover, hcodim, hnotinv⟩, Y, 𝟙 Y, q, hcr, inferInstance, inferInstance,
    D, D, hid, ?_, by simp, ?_⟩
  · rw [hpush]
    exact ⟨m, r, L, L', hL, hD', hpbj, hG⟩
  · intro P hP
    simp at hP

/-- **Klt transports along an isomorphism.** -/
private theorem klt_of_isIso_kl {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    (e : X ⟶ Z) [IsIso e] (hes : e ≫ sZ = sX) (hZ : IsNormalVariety ℂ sZ) {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} (hΔ : IsKawamataLogTerminal sX n K Δ) :
    IsKawamataLogTerminal sZ n (Mori.RationalMap.transformDivisor e.toRationalMap K)
      (Mori.RationalMap.transformDivisor e.toRationalMap Δ) := by
  have hc : IsCartierCombination (Divisor.toRDivisor K + Δ) := hΔ.2.2.1
  haveI : IsDominant e := inferInstance
  haveI : IsDominant (inv e) := inferInstance
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback (inv e) hc
  have hGc : IsCartierCombination G :=
    Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback hG
  obtain ⟨G', hG', -⟩ := existsUnique_isRCartierPullback e hGc
  have h1 := IsRCartierPullback.comp hG hG'
  rw [IsIso.hom_inv_id] at h1
  obtain ⟨m, r, L, hL, hKΔ⟩ := hc
  have hKΔ' : Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hKΔ
  have h2 := Helpers_thm_bqp_klt_compactification.isRCartierPullback_id' hL hKΔ'
  obtain rfl := IsRCartierPullback.eq (𝟙 X) h1 h2
  have hnp := isNonPositive_of_isRCartierPullback_kl (π := e) (πZ := 𝟙 Z)
    (isProjective_of_isIso_kl e) (AlgebraicGeometry.isProjective_id Z) e hes
    (isProjective_of_isIso_kl e) (isBirationalMorphism_of_isIso e) (Category.comp_id e)
    hΔ.1.isNormalVariety hZ hG'
  exact RationalMap.IsNonPositive.isKawamataLogTerminal_transformDivisor hnp hΔ hZ

/-- The coefficient of the closure of a divisor along the closure of a prime divisor. -/
private theorem coeff_closure_of_genericPoint_eq_kl {X Y : Scheme.{0}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (j : X ⟶ Y) [IsOpenImmersion j] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) {P' : Mori.PrimeDivisor X} {P : Mori.PrimeDivisor Y}
    (h : j P'.genericPoint = P.genericPoint) : (DivisorWithCoeffs.closure j D) P = D P' := by
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j P' P).2 h)
    (fun E' hE' => ?_) D
  have h' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j E' P).1 hE'
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (j.isOpenEmbedding.injective (h'.trans h.symm))

/-- The restriction to `j₀(X)` of the closure of a divisor is its push-forward along the
isomorphism `X ⟶ j₀(X)`. -/
private theorem restrictOpen_closure_eq_transformDivisor_kl {X X0 : Scheme.{0}} [IsReduced X]
    [IsSeparated (X0 ↘ ⊤_ Scheme)] (j0 : X ⟶ X0)
    [IsOpenImmersion j0] (U0 : X0.Opens) [IsSeparated (U0.toScheme ↘ ⊤_ Scheme)]
    (e : X ⟶ U0.toScheme) [IsIso e] (he : e ≫ U0.ι = j0) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) :
    DivisorWithCoeffs.restrictOpen U0 (DivisorWithCoeffs.closure j0 D) =
      Mori.RationalMap.transformDivisor e.toRationalMap D := by
  refine Finsupp.ext fun P' => ?_
  change (DivisorWithCoeffs.restrictOpen U0 (DivisorWithCoeffs.closure j0 D)).coeff P' =
    (DivisorWithCoeffs.closure e D) P'
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  set Q := OpenWeilRestriction.primeDivisorMap (inv e) P' with hQ
  have hQη : Q.genericPoint = (inv e) P'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap (inv e) P'
  have heQ : e Q.genericPoint = P'.genericPoint := by
    rw [hQη, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have hPη : (OpenWeilRestriction.primeDivisorMap U0.ι P').genericPoint = U0.ι P'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap U0.ι P'
  rw [coeff_closure_of_genericPoint_eq_kl e D heQ]
  exact coeff_closure_of_genericPoint_eq_kl j0 D (P' := Q)
    (P := OpenWeilRestriction.primeDivisorMap U0.ι P')
    (Eq.trans (by rw [← he, Scheme.Hom.comp_apply, heQ]) hPη.symm)

/-- The open subset `(𝟙 X).opensRange`, which is all of `X`. -/
private abbrev idOpens (X : Scheme.{0}) : X.Opens := Scheme.Hom.opensRange (𝟙 X : X ⟶ X)

private instance nonempty_idOpens (X : Scheme.{0}) [Nonempty X] : Nonempty (idOpens X) :=
  ⟨⟨(𝟙 X : X ⟶ X) (Classical.arbitrary X), ⟨_, rfl⟩⟩⟩

/-- **Klt on the whole variety, seen as the open subset `(𝟙 X).opensRange`.** -/
private theorem klt_restrict_idOpens_kl {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (h : IsKawamataLogTerminal sX n K Δ) :
    haveI : IsNoetherian X := {}
    haveI : CompactSpace (idOpens X) :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    IsKawamataLogTerminal ((idOpens X).ι ≫ sX) n
      (K.restrictOpen (idOpens X)) (Δ.restrictOpen (idOpens X)) := by
  haveI : IsNoetherian X := {}
  haveI : CompactSpace (idOpens X) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hX : IsNormalVariety ℂ sX := h.1.isNormalVariety
  haveI := Helpers_thm_bqp_klt_compactification.isSeparated_terminal_of' hX
  let V : X.Opens := idOpens X
  haveI hne : Nonempty V := nonempty_idOpens X
  let e : X ⟶ V.toScheme := Scheme.Hom.isoOpensRange (𝟙 X : X ⟶ X) |>.hom
  haveI : IsIso e := inferInstance
  have he : e ≫ V.ι = 𝟙 X := Scheme.Hom.isoOpensRange_hom_ι (𝟙 X : X ⟶ X)
  have hVv : IsNormalVariety ℂ (V.ι ≫ sX) := hX.restrictOpen V
  haveI := hVv.1.toIsIntegral
  haveI := hVv.2
  haveI := hVv.1.toLocallyOfFiniteType
  haveI := Helpers_thm_bqp_klt_compactification.isSeparated_terminal_of' hVv
  have hes : e ≫ V.ι ≫ sX = sX := by rw [← Category.assoc, he, Category.id_comp]
  have hkltV := klt_of_isIso_kl e hes hVv h
  have hK1V : Divisor.IsCanonicalDivisor (V.ι ≫ sX) n (K.restrictOpen V) :=
    Divisor.IsCanonicalDivisor.restrictOpen hX h.2.1 V
  have hΔ1V : DivisorWithCoeffs.restrictOpen V (DivisorWithCoeffs.closure (𝟙 X) Δ) =
      Mori.RationalMap.transformDivisor e.toRationalMap Δ :=
    restrictOpen_closure_eq_transformDivisor_kl (𝟙 X) V e he Δ
  have hcl : DivisorWithCoeffs.closure (𝟙 X) Δ = Δ :=
    Finsupp.ext fun P => coeff_closure_of_genericPoint_eq_kl (𝟙 X) Δ (P' := P) (P := P) rfl
  rw [hcl] at hΔ1V
  rw [hΔ1V]
  exact Helpers_thm_bqp_klt_compactification.isKawamataLogTerminal_of_isCanonicalDivisor hVv
    hkltV.2.1 hK1V hkltV

end KltTop

section SmallMod

/-- If `ν : X' ⟶ X` is a proper birational morphism of normal varieties which sends every prime
divisor `E'` of `X'` onto a prime divisor, then `E'` is the unique prime divisor over its image
`P`, and the `P`-coefficients of `ν_* D` are the `E'`-coefficients of `D`. -/
private theorem exists_over_kl {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : IsNormalVariety ℂ sX) {ν : X' ⟶ X} (hX' : IsNormalVariety ℂ (ν ≫ sX)) [IsProper ν]
    (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none)
    (E' : Mori.PrimeDivisor X') :
    ∃ P : Mori.PrimeDivisor X, ν E'.genericPoint = P.genericPoint ∧
      ∀ {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R X'),
        Mori.RationalMap.transformDivisor (X := X') ν.toRationalMap D P = D E' := by
  classical
  obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.mp (hne E')
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsIntegral X' := hX'.1.toIsIntegral
  have : IsReduced X' := inferInstance
  have : IsSeparated (X ↘ Limits.terminal Scheme) := by
    rw [show (X ↘ Limits.terminal Scheme) = sX ≫ (Spec (.of ℂ) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hEP : ν E'.genericPoint = P.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ν E' P).mp hP
  obtain ⟨E, hE, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hX hX' hν P
  have hEE : E = E' := by
    have h1 := htr (Finsupp.single E' (1 : ℤ))
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some hP] at h1
    by_contra hne'
    have h0 : (Finsupp.single E' (1 : ℤ)) E = 0 := by
      rw [Finsupp.single_apply, if_neg (fun h => hne' h.symm)]
    rw [h0] at h1
    simp at h1
  subst hEE
  exact ⟨P, hEP, fun D => htr D⟩

/-- The strict transform of `D` along a proper birational morphism has, along a prime divisor
`E` over `P`, the coefficient of `D` along `P`. -/
private theorem coeff_inv_kl {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety ℂ sX) {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety ℂ (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor X) (hEP : f E.genericPoint = P.genericPoint) :
    (birationalInverseTransform f hf D) E = D P := by
  have htr := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hEP
  have huniq : ∀ Q' : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) Q' =
        some E → Q' = P := by
    intro Q' h'
    obtain ⟨E', hE', -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hY hf Q'
    have h'' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE'
    rw [h'] at h''
    obtain rfl := Option.some.inj h''
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hEP)
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq htr huniq D

/-- The push-forward of a strict transform is the divisor itself. -/
private theorem transform_inv_kl {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : IsNormalVariety ℂ sX) {ν : X' ⟶ X} (hX' : IsNormalVariety ℂ (ν ≫ sX)) [IsProper ν]
    (hν : IsBirationalMorphism ν) {R : Type} [AddCommMonoid R] (Θ : DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor ν.toRationalMap (birationalInverseTransform ν hν Θ) = Θ := by
  refine Finsupp.ext fun P => ?_
  obtain ⟨E, hE, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX hX' hν P
  rw [htr]
  exact coeff_inv_kl hX Θ hX' hν E P hE

/-- **Klt along a small modification of the source.** -/
private theorem klt_strict_kl {n : ℕ} {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sX' : X' ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    [LocallyOfFiniteType sX']
    (hX : IsNormalVariety ℂ sX) (hX' : IsNormalVariety ℂ sX') {ν : X' ⟶ X} [IsProper ν]
    (hνs : ν ≫ sX = sX') (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none)
    {K : Divisor X} {K' : Divisor X'} (hK' : K'.IsCanonicalDivisor sX' n)
    (hK : Mori.RationalMap.transformDivisor ν.toRationalMap K' = K) {Θ : RDivisor X}
    (hΘ : IsKawamataLogTerminal sX n K Θ) :
    IsRCartierPullback ν (Divisor.toRDivisor K + Θ)
        (Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ) ∧
      IsKawamataLogTerminal sX' n K' (birationalInverseTransform ν hν Θ) := by
  classical
  subst hνs
  haveI hdom := hν.isDominant
  have hpb := isRCartierPullback_add_birationalInverseTransform hX hX' hν hne hK hΘ.2.2.1
  have hlv : IsLogVariety ℂ (ν ≫ sX) (birationalInverseTransform ν hν Θ) := by
    refine ⟨hX', fun E' => ?_⟩
    obtain ⟨P, hEP, -⟩ := exists_over_kl hX hX' hν hne E'
    have := hΘ.1.isBoundary P
    have hc' : (birationalInverseTransform ν hν Θ).coeff E' = Θ.coeff P :=
      coeff_inv_kl hX Θ hX' hν E' P hEP
    rw [hc']
    exact this
  have hKΓ : IsCartierCombination
      (Divisor.toRDivisor K' + birationalInverseTransform ν hν Θ) := by
    obtain ⟨m, r, L, L', hL, -, hpbj, hG⟩ := id hpb
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpbj j).choose_spec (hL j),
      by simpa only [toRDivisor_eq_mapCoeffs] using hG⟩
  refine ⟨hpb, hlv, hK', hKΓ, fun F hF b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hb
  have h1 := (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq ν hν hX hΘ.2.1 hK'
    hK hpb hF a).mpr ha
  exact hΘ.2.2.2 _ h1.2.2.1 (1 + a) ⟨a, h1, rfl⟩

/-- **The strict transform of a `π`-ample divisor is big over `U` for `π ∘ ν`.** -/
private theorem isBigOver_strict_kl {X X' U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sX' : X' ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    [LocallyOfFiniteType sX']
    (hX : Mori.IsProjectiveVariety ℂ sX) (hU : Mori.IsProjectiveVariety ℂ sU)
    (hX' : IsNormalVariety ℂ sX') {ν : X' ⟶ X} (hνp : IsGrothendieckProjective ν)
    (hνs : ν ≫ sX = sX') (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none)
    {π : X ⟶ U} (hπ : π ≫ sU = sX) [IsDominant π] {A : QDivisor X}
    (hAample : IsRelativelyAmple π A.toRDivisor) :
    RDivisor.IsBigOver (ν ≫ π) (birationalInverseTransform ν hν A.toRDivisor) := by
  classical
  subst hνs
  haveI : IsProper ν := hνp.isProper
  have hXn : IsNormalVariety ℂ sX := ⟨hX.toIsVariety, inferInstance⟩
  have hUv := hU.toIsVariety
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : IsSeparated sU := hUv.toIsSeparated
  have hπp : IsGrothendieckProjective π := hX.isProjective_of_comp_eq hπ
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  have hbigA : RDivisor.IsBigOver π A.toRDivisor :=
    RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hπp hAample (le_refl (0 : RDivisor X))
      ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  have hcart : IsCartierCombination (Divisor.toRDivisor (0 : Divisor X) + A.toRDivisor) := by
    rw [map_zero, zero_add]
    exact Helpers_lem_bcv_linear_ample.isCartierCombination_of_isRelativelyAmple hAample
  have hpb := isRCartierPullback_add_birationalInverseTransform hXn hX' hν hne (K := 0) (K' := 0)
    (map_zero _) hcart
  rw [map_zero, zero_add, map_zero, zero_add] at hpb
  have hνπ : IsGrothendieckProjective (ν ≫ π) := MMP.isProjective_comp hνp hπp
  haveI := hX'.1.toIsIntegral
  have hnp := isNonPositive_of_isRCartierPullback_kl (π := ν ≫ π) (πZ := π) hνπ hπp ν rfl hνp hν
    rfl hX' hXn hpb
  exact (RationalMap.IsNonPositive.isBigOver_iff hX' hXn hnp).2
    (by rw [transform_inv_kl hXn hX' hν]; exact hbigA)

/-- Every coefficient of a strict transform is a coefficient of the original divisor. -/
private theorem exists_coeff_inv_kl {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : IsNormalVariety ℂ sX) {ν : X' ⟶ X} (hX' : IsNormalVariety ℂ (ν ≫ sX)) [IsProper ν]
    (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none)
    (E' : Mori.PrimeDivisor X') :
    ∃ P : Mori.PrimeDivisor X, ∀ {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R X),
      (birationalInverseTransform ν hν D) E' = D P := by
  obtain ⟨P, hEP, -⟩ := exists_over_kl hX hX' hν hne E'
  exact ⟨P, fun D => coeff_inv_kl hX D hX' hν E' P hEP⟩

/-- The strict transform is `ℝ`-linear. -/
private theorem exists_invLin_kl {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : IsNormalVariety ℂ sX) {ν : X' ⟶ X} (hX' : IsNormalVariety ℂ (ν ≫ sX)) [IsProper ν]
    (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none) :
    ∃ L : RDivisor X →ₗ[ℝ] RDivisor X', ∀ D, L D = birationalInverseTransform ν hν D := by
  refine ⟨{ toFun := fun D => birationalInverseTransform ν hν D
            map_add' := fun a b => map_add _ a b
            map_smul' := ?_ }, fun D => rfl⟩
  intro r D
  refine Finsupp.ext fun E' => ?_
  obtain ⟨P, hP⟩ := exists_coeff_inv_kl hX hX' hν hne E'
  simp only [RingHom.id_apply]
  change (birationalInverseTransform ν hν (r • D)) E' = (r • birationalInverseTransform ν hν D) E'
  rw [hP, Finsupp.smul_apply, Finsupp.smul_apply, hP]

/-- The strict transform of a `ℚ`-divisor. -/
private theorem inv_toRDivisor_kl {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : IsNormalVariety ℂ sX) {ν : X' ⟶ X} (hX' : IsNormalVariety ℂ (ν ≫ sX)) [IsProper ν]
    (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none) (D : QDivisor X) :
    birationalInverseTransform ν hν D.toRDivisor =
      QDivisor.toRDivisor (birationalInverseTransform ν hν D) := by
  refine Finsupp.ext fun E' => ?_
  obtain ⟨P, hP⟩ := exists_coeff_inv_kl hX hX' hν hne E'
  rw [hP]
  change D.toRDivisor.coeff P = (QDivisor.toRDivisor (birationalInverseTransform ν hν D)).coeff E'
  rw [QDivisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor]
  have := hP D
  change (D P : ℝ) = ((birationalInverseTransform ν hν D) E' : ℝ)
  rw [this]

/-- The strict transform is monotone. -/
private theorem inv_mono_kl {X X' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian X'] [IsNormal X']
    (hX : IsNormalVariety ℂ sX) {ν : X' ⟶ X} (hX' : IsNormalVariety ℂ (ν ≫ sX)) [IsProper ν]
    (hν : IsBirationalMorphism ν)
    (hne : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none) {D D' : RDivisor X}
    (h : D ≤ D') : birationalInverseTransform ν hν D ≤ birationalInverseTransform ν hν D' := by
  refine Finsupp.le_def.2 fun E' => ?_
  obtain ⟨P, hP⟩ := exists_coeff_inv_kl hX hX' hν hne E'
  rw [hP, hP]
  exact Finsupp.le_def.1 h P

end SmallMod

section Hull

/-- A rational polytope of divisors is the convex hull of finitely many divisors. -/
private theorem exists_convexHull_range_kl {X : Scheme.{0}} {C : Set (RDivisor X)}
    (hC : RDivisor.IsRationalPolytope C) :
    ∃ (ι : Type) (_ : Fintype ι) (D : ι → RDivisor X), C = convexHull ℝ (Set.range D) := by
  classical
  obtain ⟨r, E, hEinj, hsupp, hP⟩ := hC
  obtain ⟨V, hV⟩ := MMP.IsRationalPolytope.exists_finset_eq_convexHull hP
  let emb : (Fin r → ℝ) →ₗ[ℝ] RDivisor X :=
    Fintype.linearCombination ℝ (fun i => Finsupp.single (E i) (1 : ℝ))
  have hemb : ∀ x : Fin r → ℝ, ∀ Γ, emb x Γ = ∑ i, if E i = Γ then x i else 0 := by
    intro x Γ
    simp [emb, Fintype.linearCombination_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hemb_crd : ∀ D ∈ C, emb (fun i => D.coeff (E i)) = D := by
    intro D hD
    ext Γ
    change (emb _) Γ = D Γ
    rw [hemb]
    by_cases hΓ : Γ ∈ Set.range E
    · obtain ⟨j, rfl⟩ := hΓ
      rw [Finset.sum_eq_single j]
      · simp [DivisorWithCoeffs.coeff]
      · intro b _ hb
        simp [hEinj.ne hb]
      · simp
    · have h0 : D.coeff Γ = 0 := by
        by_contra h
        exact hΓ (hsupp D hD Γ h)
      rw [Finset.sum_eq_zero]
      · exact h0.symm
      · intro i _
        have : E i ≠ Γ := fun h => hΓ ⟨i, h⟩
        simp [this]
  have hCeq : C = emb '' ((fun D : RDivisor X => fun i => D.coeff (E i)) '' C) := by
    ext D
    constructor
    · intro hD
      exact ⟨_, ⟨D, hD, rfl⟩, hemb_crd D hD⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
      rw [hemb_crd D hD]
      exact hD
  refine ⟨V, inferInstance, fun v => emb (fun i => ((v.1 i : ℚ) : ℝ)), ?_⟩
  rw [hCeq, hV, LinearMap.image_convexHull]
  congr 1
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, rfl⟩

end Hull

section AmpleBoundary

variable {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y]
  [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]

private theorem isLogCanonical_of_klt_kl {n : ℕ} {K : Divisor Y} {Δ : RDivisor Y}
    (h : IsKawamataLogTerminal sY n K Δ) : IsLogCanonical sY n K Δ :=
  (isLogCanonical_iff_logDiscrepancy sY n K Δ).2
    ⟨h.1, h.2.1, h.2.2.1, fun F hF b hb => (h.2.2.2 F hF b hb).le⟩

private theorem isLogPair_of_klt_kl {n : ℕ} {K : Divisor Y} {Δ : RDivisor Y}
    (h : IsKawamataLogTerminal sY n K Δ) : IsLogPair sY Δ :=
  ⟨h.1.isNormalVariety, DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (h.1.isBoundary P).1,
    n, K, h.2.1, h.2.2.1⟩

/-- A klt pair has no non-klt centre. -/
private theorem not_isNonKltCentre_of_klt_kl {n : ℕ} {K : Divisor Y} {Δ : RDivisor Y}
    (h : IsKawamataLogTerminal sY n K Δ) (Z : Set Y) : ¬ IsNonKltCentre sY Δ Z := by
  rintro ⟨-, F, n', K', b, -, hb, hb0⟩
  have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
    h.2.1 h.2.2.1 hb
  exact absurd (h.2.2.2 F.valuation
    (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
    (not_lt.2 hb0)

/-- A log canonical pair without non-klt centres is klt. -/
private theorem klt_of_forall_not_isNonKltCentre_kl {n : ℕ} {K : Divisor Y} {Δ : RDivisor Y}
    (hlc : IsLogCanonical sY n K Δ) (hpair : IsLogPair sY Δ)
    (h : ∀ Z : Set Y, ¬ IsNonKltCentre sY Δ Z) : IsKawamataLogTerminal sY n K Δ := by
  refine ⟨hlc.1, hlc.2.1, hlc.2.2.1, fun F hF b hb => ?_⟩
  by_contra hb0
  obtain ⟨E, rfl⟩ := hF.2
  exact h _ ⟨hpair, E, n, K, b, rfl, hb, not_lt.1 hb0⟩

/-- A divisor in the convex hull of finitely many divisors is supported on their supports. -/
private theorem exists_ne_zero_of_mem_convexHull_kl {ι : Type} (Γ : ι → RDivisor Y)
    {Θ : RDivisor Y} (hΘ : Θ ∈ convexHull ℝ (Set.range Γ)) (P : Mori.PrimeDivisor Y)
    (hP : Θ P ≠ 0) : ∃ i, Γ i P ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hconv : Convex ℝ {D : RDivisor Y | D P = 0} :=
    (Finsupp.lapply (R := ℝ) P).ker.convex
  have hsub : Set.range Γ ⊆ {D : RDivisor Y | D P = 0} := by
    rintro _ ⟨i, rfl⟩
    exact hcon i
  exact hP (convexHull_min hsub hconv hΘ)

/-- A `ℚ`-linearly-trivial divisor is a `ℚ`-divisor, and `ℝ`-linearly trivial. -/
private theorem qlin_facts_kl {U : Scheme.{0}} {π : Y ⟶ U} {T : RDivisor Y}
    (h : RDivisor.QLinearlyEquivalentOver π T 0) :
    (∃ T₀ : QDivisor Y, QDivisor.toRDivisor T₀ = T) ∧ RDivisor.RLinearlyEquivalentOver π T 0 := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := h
  refine ⟨⟨∑ i, r i • Divisor.toQDivisor (principalDivisor (φ i)) +
      ∑ j, s j • Divisor.toQDivisor (L j), ?_⟩, ⟨k, l, fun i => (r i : ℝ), φ,
      fun j => (s j : ℝ), L, hL, e⟩⟩
  rw [sub_zero] at e
  rw [e, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    ext P
    simp [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor,
      Divisor.coeff_toRDivisor]
  · refine Finset.sum_congr rfl fun i _ => ?_
    ext P
    simp [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor,
      Divisor.coeff_toRDivisor]

/-- A general ample `ℚ`-divisor is an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor. -/
private theorem ample_facts_kl {U : Scheme.{0}} {π : Y ⟶ U} {A'' : QDivisor Y}
    (𝔗 : Empty → LogResolutionTriple sY) (h : IsGeneralAmpleDivisor sY π 𝔗 A'') :
    A''.IsEffective ∧ IsRelativelyAmple π (QDivisor.toRDivisor A'') ∧ A''.IsQCartier := by
  obtain ⟨nn, H, h2, heff, hamp, hAH, -⟩ := h
  have hA : A'' = ((nn () : ℚ)⁻¹) • Divisor.toQDivisor (H ()) := hAH ()
  have hn : (2 : ℕ) ≤ nn () := h2 ()
  have hHe := DivisorWithCoeffs.isEffective_iff_nonneg.1 (heff ())
  have hpos : (0 : ℝ) < (nn () : ℝ)⁻¹ := by
    have : (0 : ℝ) < (nn () : ℝ) := by exact_mod_cast (by omega : 0 < nn ())
    positivity
  refine ⟨?_, ?_, ?_⟩
  · refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
    show (0 : ℚ) ≤ A'' P
    rw [hA]
    have h0 : (0 : ℚ) ≤ (Divisor.toQDivisor (H ())) P := by
      show (0 : ℚ) ≤ (((H ()).coeff P : ℤ) : ℚ)
      exact_mod_cast hHe P
    have h1 : (0 : ℚ) ≤ ((nn () : ℚ))⁻¹ := by positivity
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg h1 h0
  · refine ⟨1, fun _ => ((nn () : ℝ)⁻¹), fun _ => H (), le_refl _, fun _ => hpos,
      fun _ => hamp (), ?_⟩
    rw [hA, QDivisor.toRDivisor_smul, QDivisor.toRDivisor_toQDivisor]
    simp
  · refine ⟨nn (), by omega, ⟨H (), ?_, (hamp ()).fst⟩⟩
    ext P
    have : ((nn () : ℚ)) ≠ 0 := by exact_mod_cast (by omega : nn () ≠ 0)
    simp [hA, DivisorWithCoeffs.coeff_smul, this]

/-- **An ample boundary.** Let `Γ_i` be finitely many boundaries, klt together with their convex
hull and all above a divisor `A₁` which is big over `U`. Then there are an effective `π`-ample
`ℚ`-Cartier `ℚ`-divisor `A''` and a `ℚ`-divisor `T ∼_{ℝ,U} 0` such that every `Θ + T`, for `Θ` in
the hull, is a klt boundary in `𝓛_{A''}(W)` for the space `W` of `ℝ`-divisors supported on a fixed
finite set of prime divisors. -/
private theorem exists_ample_boundary_kl {n : ℕ} {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    [IsNormal U] (hY : Mori.IsProjectiveVariety ℂ sY) (hU : Mori.IsProjectiveVariety ℂ sU)
    {π : Y ⟶ U} (hπ : π ≫ sU = sY) {K : Divisor Y} {A₁ : QDivisor Y}
    (hA₁big : RDivisor.IsBigOver π (QDivisor.toRDivisor A₁))
    (hA₁0 : 0 ≤ QDivisor.toRDivisor A₁) {ι : Type} [Fintype ι] (Γ : ι → RDivisor Y)
    (hΓ : ∀ Θ ∈ convexHull ℝ (Set.range Γ),
      IsKawamataLogTerminal sY n K Θ ∧ QDivisor.toRDivisor A₁ ≤ Θ) :
    ∃ (A'' T : QDivisor Y) (S : Finset (Mori.PrimeDivisor Y)),
      A''.IsEffective ∧ IsRelativelyAmple π (QDivisor.toRDivisor A'') ∧ A''.IsQCartier ∧
      RDivisor.RLinearlyEquivalentOver π (QDivisor.toRDivisor T) 0 ∧
      ∀ Θ ∈ convexHull ℝ (Set.range Γ),
        IsKawamataLogTerminal sY n K (Θ + QDivisor.toRDivisor T) ∧
        Θ + QDivisor.toRDivisor T ∈ logCanonicalBoundaries sY n K (QDivisor.toRDivisor A'')
          {B : RDivisor Y | ∀ P, B P ≠ 0 → P ∈ S} := by
  classical
  let V : AffineSubspace ℝ (RDivisor Y) :=
    affineSpan ℝ (Set.range fun i => Γ i - QDivisor.toRDivisor A₁)
  haveI : FiniteDimensional ℝ V.direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ (Set.finite_range _)
  have hΔ : ∀ i, Γ i ∈ logCanonicalBoundaries sY n K (QDivisor.toRDivisor A₁)
      (V : Set (RDivisor Y)) := by
    intro i
    have hk := hΓ (Γ i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
    refine ⟨Set.mem_vadd_set.2 ⟨Γ i - QDivisor.toRDivisor A₁,
      ⟨subset_affineSpan ℝ _ ⟨i, rfl⟩, ?_⟩, ?_⟩, isLogPair_of_klt_kl hk.1,
      isLogCanonical_of_klt_kl hk.1⟩
    · exact DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => by
        have := Finsupp.le_def.1 hk.2 P
        show (0 : ℝ) ≤ (Γ i - QDivisor.toRDivisor A₁) P
        rw [Finsupp.sub_apply]
        linarith
    · rw [vadd_eq_add]; abel
  let 𝔗 : Empty → LogResolutionTriple sY := fun e => e.elim
  obtain ⟨A'', V', T, hgen, -, hT, hTQ, hmain⟩ :=
    exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries hY hU hπ V hA₁0 hA₁big Γ hΔ
      (fun Θ hΘ Z hZ _ => not_isNonKltCentre_of_klt_kl (hΓ Θ hΘ).1 Z hZ) 𝔗
  obtain ⟨hTq, hTr⟩ := qlin_facts_kl (hTQ ⟨A₁, rfl⟩)
  obtain ⟨T₀, rfl⟩ := hTq
  obtain ⟨hAe, hAamp, hAQ⟩ := ample_facts_kl 𝔗 hgen
  have hA0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hAe
  refine ⟨A'', T₀, (Finset.univ.biUnion fun i => (Γ i).support) ∪ T₀.support, hAe, hAamp, hAQ,
    hTr, fun Θ hΘ => ?_⟩
  obtain ⟨hmem, hnc⟩ := hmain Θ hΘ
  obtain ⟨⟨B, ⟨hBV, hBe⟩, hB⟩, hpair, hlc⟩ := hmem
  have hklt : IsKawamataLogTerminal sY n K (Θ + QDivisor.toRDivisor T₀) :=
    klt_of_forall_not_isNonKltCentre_kl hlc hpair fun Z hZ =>
      not_isNonKltCentre_of_klt_kl (hΓ Θ hΘ).1 Z (hnc Z hZ)
  refine ⟨hklt, ⟨B, ⟨?_, hBe⟩, hB⟩, hpair, hlc⟩
  intro P hP
  have hB0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hBe P
  have hsum : (Θ + QDivisor.toRDivisor T₀) P = (QDivisor.toRDivisor A'') P + B P := by
    have hB' : QDivisor.toRDivisor A'' + B = Θ + QDivisor.toRDivisor T₀ := hB
    rw [← hB']; rfl
  have hA0P : (0 : ℝ) ≤ (QDivisor.toRDivisor A'') P := by
    have h : (0 : ℚ) ≤ A'' P := hA0 P
    show (0 : ℝ) ≤ ((A'' P : ℚ) : ℝ)
    exact_mod_cast h
  have hpos : (Θ + QDivisor.toRDivisor T₀) P ≠ 0 := by
    rw [hsum]
    have : (0 : ℝ) < B P := lt_of_le_of_ne hB0 (Ne.symm hP)
    linarith
  rw [Finsupp.add_apply] at hpos
  by_cases hΘP : Θ P = 0
  · have hT : QDivisor.toRDivisor T₀ P ≠ 0 := by
      intro h0; apply hpos; rw [hΘP, h0, add_zero]
    refine Finset.mem_union_right _ (Finsupp.mem_support_iff.2 ?_)
    intro h0
    apply hT
    change ((T₀ P : ℚ) : ℝ) = 0
    rw [h0]; simp
  · obtain ⟨i, hi⟩ := exists_ne_zero_of_mem_convexHull_kl Γ hΘ P hΘP
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finsupp.mem_support_iff.2 hi⟩)

end AmpleBoundary

section RatMaps

private theorem isDominant_of_isBirational_kl {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    (h : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := h
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr e.isDominant_toPartialMap_hom

/-- If `ψ' : X' ⤏ Z` and `ν : X' ⟶ X` is birational, a map `φ : X ⤏ Y` with `φ ∘ ν = ξ ∘ ψ'`
equals `ξ ∘ ψ' ∘ ν⁻¹`. -/
private theorem eq_compHom_inverse_comp_kl {X X' Z Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral X'] {ν : X' ⟶ X} (hν : IsBirationalMorphism ν) {φ : X.RationalMap Y}
    {ψ' : X'.RationalMap Z} (ξ : Z ≅ Y)
    (h : haveI := hν.isDominant; ν.toRationalMap.comp φ = ψ'.compHom ξ.hom) :
    haveI := isDominant_of_isBirational_kl (Mori.RationalMap.IsBirational.isBirational_inverse hν)
    φ = ((Mori.RationalMap.IsBirational.inverse hν).comp ψ').compHom ξ.hom := by
  haveI := hν.isDominant
  haveI := isDominant_of_isBirational_kl (Mori.RationalMap.IsBirational.isBirational_inverse hν)
  rw [Scheme.RationalMap.comp_compHom, ← h, ← Scheme.RationalMap.comp_assoc]
  have hid : (Mori.RationalMap.IsBirational.inverse hν).comp ν.toRationalMap =
      Scheme.RationalMap.id X := by
    rw [Scheme.RationalMap.comp_toRationalMap]
    exact Mori.RationalMap.IsInverse.compHom_eq_id hν.isInverse_inverse
  exact (Scheme.RationalMap.comp_eq_self_of_eq_id φ hid).symm

/-- The composite of two birational maps is birational. -/
private theorem isBirational_comp_kl {X Y Z : Scheme.{0}} [IsIntegral X] [Nonempty Y]
    {ϕ : X.RationalMap Y} [ϕ.IsDominant] {φ : Y.RationalMap Z}
    (h₁ : Mori.RationalMap.IsBirational ϕ) (h₂ : Mori.RationalMap.IsBirational φ) :
    Mori.RationalMap.IsBirational (ϕ.comp φ) := by
  obtain ⟨e₁, rfl⟩ := h₁
  obtain ⟨e₂, rfl⟩ := h₂
  exact ⟨e₁.trans e₂, e₁.toRationalMap_trans e₂⟩

/-- Precomposition with `ν⁻¹` preserves being over the base. -/
private theorem isOver_inverse_comp_kl {X X' Z U : Scheme.{0}} [IsIntegral X] [IsIntegral X']
    {ν : X' ⟶ X} (hν : IsBirationalMorphism ν) {π : X ⟶ U} {π' : X' ⟶ U}
    (hπ' : ν ≫ π = π') {πZ : Z ⟶ U} {ψ' : X'.RationalMap Z}
    (h : Flips.RationalMap.IsOver π' πZ ψ') :
    haveI := isDominant_of_isBirational_kl (Mori.RationalMap.IsBirational.isBirational_inverse hν)
    Flips.RationalMap.IsOver π πZ ((Mori.RationalMap.IsBirational.inverse hν).comp ψ') := by
  haveI := hν.isDominant
  haveI := isDominant_of_isBirational_kl (Mori.RationalMap.IsBirational.isBirational_inverse hν)
  have e : (ν ≫ π).toRationalMap = ν.toRationalMap.compHom π := by
    rw [Scheme.Hom.toRationalMap, Scheme.Hom.toRationalMap,
      ← Scheme.RationalMap.compHom_toRationalMap]
    rfl
  have hid : (Mori.RationalMap.IsBirational.inverse hν).comp ν.toRationalMap =
      Scheme.RationalMap.id X := by
    rw [Scheme.RationalMap.comp_toRationalMap]
    exact Mori.RationalMap.IsInverse.compHom_eq_id hν.isInverse_inverse
  unfold Flips.RationalMap.IsOver at h ⊢
  rw [Scheme.RationalMap.comp_compHom, h, ← hπ', e,
    ← Scheme.RationalMap.comp_toRationalMap, ← Scheme.RationalMap.comp_assoc]
  exact Scheme.RationalMap.comp_eq_self_of_eq_id _ hid

end RatMaps

section Supported

/-- The `ℝ`-divisors supported on `E₁, …, E_r` form a rational affine subspace. -/
private theorem isRationalAffineSubspace_supported_kl {X : Scheme.{0}} {r : ℕ}
    {E : Fin r → Mori.PrimeDivisor X} (hE : Function.Injective E) :
    RDivisor.IsRationalAffineSubspace
      {D : RDivisor X | ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E} := by
  classical
  refine ⟨r, 0, fun i => Finsupp.single (E i) 1, ?_⟩
  have hc : ∀ (t : Fin r → ℝ) (Γ : Mori.PrimeDivisor X),
      (∑ x, t x • QDivisor.toRDivisor (Finsupp.single (E x) (1 : ℚ)) : RDivisor X) Γ =
        ∑ x, if E x = Γ then t x else 0 := by
    intro t Γ
    simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (QDivisor.toRDivisor (Finsupp.single (E x) (1 : ℚ)) : RDivisor X) Γ =
        if E x = Γ then 1 else 0 := by
      rw [← DivisorWithCoeffs.coeff_apply, QDivisor.coeff_toRDivisor]
      by_cases h : E x = Γ
      · subst h; simp [DivisorWithCoeffs.coeff_single_self]
      · simp [DivisorWithCoeffs.coeff_single_of_ne h, h]
    rw [this]; split_ifs <;> simp
  ext D
  simp only [Set.mem_setOf_eq, Set.mem_range, map_zero, zero_add]
  constructor
  · intro hD
    refine ⟨fun i => D (E i), ?_⟩
    ext Γ
    rw [DivisorWithCoeffs.coeff_apply, hc]
    by_cases hΓ : Γ ∈ Set.range E
    · obtain ⟨j, rfl⟩ := hΓ
      rw [Finset.sum_eq_single j]
      · simp; rfl
      · intro i _ hij
        rw [if_neg (fun h => hij (hE h))]
      · simp
    · rw [Finset.sum_eq_zero]
      · by_contra hne
        exact hΓ (hD Γ (Ne.symm hne))
      · intro i _
        rw [if_neg (fun h => hΓ ⟨i, h⟩)]
  · rintro ⟨t, rfl⟩ Γ hΓ
    by_contra hn
    apply hΓ
    rw [DivisorWithCoeffs.coeff_apply, hc]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (fun h => hn ⟨i, h⟩)]

/-- The `ℝ`-divisors supported on a finite set of prime divisors form a rational affine
subspace. -/
private theorem isRationalAffineSubspace_supp_kl {X : Scheme.{0}}
    (S : Finset (Mori.PrimeDivisor X)) :
    RDivisor.IsRationalAffineSubspace {B : RDivisor X | ∀ P, B P ≠ 0 → P ∈ S} := by
  classical
  have h := isRationalAffineSubspace_supported_kl
    (E := fun i : Fin S.card => ((S.equivFin.symm i : S) : Mori.PrimeDivisor X))
    (fun i j hij => S.equivFin.symm.injective (Subtype.ext hij))
  have hset : {B : RDivisor X | ∀ P, B P ≠ 0 → P ∈ S} =
      {D : RDivisor X | ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range
        (fun i : Fin S.card => ((S.equivFin.symm i : S) : Mori.PrimeDivisor X))} := by
    ext D
    simp only [Set.mem_setOf_eq, Set.mem_range]
    refine forall_congr' fun P => imp_congr_right fun _ => ⟨fun hP => ?_, fun ⟨i, hi⟩ => ?_⟩
    · exact ⟨S.equivFin ⟨P, hP⟩, by simp⟩
    · rw [← hi]; exact (S.equivFin.symm i).2
  rw [hset]
  exact h

end Supported

/-- **Finiteness of weak log canonical models for a klt polytope.** Assume
`ExistenceOfLogTerminalModels n` and `Nonvanishing n`. Let `π : X ⟶ U` be a surjective morphism
over `ℂ` of normal projective varieties, `K` a canonical divisor of `X`, `A` an effective `π`-ample
`ℚ`-Cartier `ℚ`-divisor, `V` a rational affine subspace of the `ℝ`-divisors on `X` and
`𝒞 ⊆ 𝓛_A(V)` a rational polytope such that `(X, Δ)` is klt (of dimension `n`) for every `Δ ∈ 𝒞`.
Then there are finitely many birational maps `ψ_j : X ⤏ Z_j` over `U`, onto normal varieties `Z_j`
projective over `U`, such that for every `Δ ∈ 𝒞` every weak log canonical model `ψ : X ⤏ Z` of
`K + Δ` over `U` is `ξ ∘ ψ_j` for some `j` and some isomorphism `ξ : Z_j ≅ Z`. -/
@[mmp "lem_bfm_polyope_klt"]
public theorem ExistenceOfLogTerminalModels.exists_eq_compHom_of_forall_isKawamataLogTerminal
    {n : ℕ} (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} (hUn : IsNormalVariety ℂ sU)
    (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    {π : X ⟶ U} (hπ : π ≫ sU = sX) (hπs : AlgebraicGeometry.Surjective π) {K : Divisor X}
    {A : QDivisor X} (hA : A.IsEffective) (hAample : IsRelativelyAmple π A.toRDivisor)
    (hAQ : A.IsQCartier)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {𝒞 : Set (RDivisor X)} (h𝒞 : RDivisor.IsRationalPolytope 𝒞)
    (h𝒞V : 𝒞 ⊆ logCanonicalBoundaries sX n K A.toRDivisor V)
    (hklt : ∀ Δ ∈ 𝒞, IsKawamataLogTerminal sX n K Δ) :
    ∃ (l : ℕ) (Z : Fin l → Scheme.{0}) (_ : ∀ j, IsLocallyNoetherian (Z j))
      (_ : ∀ j, IsNormal (Z j)) (sZ : ∀ j, Z j ⟶ Spec (.of ℂ)) (πZ : ∀ j, Z j ⟶ U)
      (ψ : ∀ j, X.RationalMap (Z j)),
      (∀ j, IsNormalVariety ℂ (sZ j) ∧ πZ j ≫ sU = sZ j ∧ IsGrothendieckProjective (πZ j) ∧
        Mori.RationalMap.IsBirational (ψ j) ∧ Flips.RationalMap.IsOver π (πZ j) (ψ j)) ∧
      ∀ Δ ∈ 𝒞,
      ∀ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y] [IsNormal Y]
        (πY : Y ⟶ U) (φ : X.RationalMap Y), πY ≫ sU = sY →
        RationalMap.IsWeakLogCanonicalModel sX sY π πY n K Δ φ →
        ∃ (j : Fin l) (ξ : Z j ≅ Y), φ = (ψ j).compHom ξ.hom := by
  classical
  by_cases hne : 𝒞.Nonempty
  swap
  · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun Δ hΔ => absurd ⟨Δ, hΔ⟩ hne⟩⟩
  obtain ⟨Δ₁, hΔ₁⟩ := hne
  haveI : IsNormal U := hUn.2
  have hk₁ := hklt Δ₁ hΔ₁
  have hXn : IsNormalVariety ℂ sX := hk₁.1.isNormalVariety
  haveI : Nonempty X := inferInstance
  haveI : Nonempty (idOpens X) := nonempty_idOpens X
  obtain ⟨X', hI, hLN, hN, hC', sX', hLF, ν, hνs, hX'p, hX'q, hνp, hν, K', Γ₁, hK', hkltΓ, hnef,
    hΓ, hmaps, hpb⟩ :=
    ExistenceOfLogTerminalModels.exists_isQFactorial_crepant_model hC sX hX (idOpens X) K
      hk₁.2.1 Δ₁ (fun P _ => ⟨P.genericPoint, rfl⟩) (klt_restrict_idOpens_kl hk₁)
  haveI := hI
  haveI := hLN
  haveI := hN
  haveI := hC'
  haveI := hLF
  haveI : IsProper ν := hνp.isProper
  haveI : IsDominant ν := hν.isDominant
  have hX'n : IsNormalVariety ℂ sX' := hkltΓ.1.isNormalVariety
  have hK'can : K'.IsCanonicalDivisor sX' n := hkltΓ.2.1
  have hX'n' : IsNormalVariety ℂ (ν ≫ sX) := hνs ▸ hX'n
  haveI hsepX := Helpers_thm_bqp_klt_compactification.isSeparated_terminal_of' hXn
  have hne' : ∀ P' : Mori.PrimeDivisor X',
      Mori.RationalMap.transformPrimeDivisor ν.toRationalMap P' ≠ none := by
    intro P'
    obtain ⟨Q, hQ⟩ := hmaps P' ⟨ν P'.genericPoint, rfl⟩
    rw [(MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff ν P' Q).2 hQ.symm]
    exact Option.some_ne_none _
  obtain ⟨Linv, hLinv⟩ := exists_invLin_kl hXn hX'n' hν hne'
  have hstrict : ∀ Δ ∈ 𝒞, IsKawamataLogTerminal sX' n K' (birationalInverseTransform ν hν Δ) :=
    fun Δ hΔ => (klt_strict_kl hXn hX'n hνs hν hne' hK'can hK' (hklt Δ hΔ)).2
  have hAle : ∀ Δ ∈ 𝒞, QDivisor.toRDivisor A ≤ Δ := by
    intro Δ hΔ
    obtain ⟨B, ⟨-, hBe⟩, hB⟩ := Set.mem_vadd_set.1 (h𝒞V hΔ).1
    have hB0 : 0 ≤ B := DivisorWithCoeffs.isEffective_iff_nonneg.1 hBe
    rw [← hB, vadd_eq_add]
    exact le_add_of_nonneg_right hB0
  have hA0 : (0 : RDivisor X) ≤ QDivisor.toRDivisor A := by
    have h0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hA
    intro P
    have h1 : (0 : ℝ) ≤ ((A P : ℚ) : ℝ) := by exact_mod_cast h0 P
    exact h1
  set A₁ : QDivisor X' := birationalInverseTransform ν hν A with hA₁def
  have hA₁R : QDivisor.toRDivisor A₁ = birationalInverseTransform ν hν (QDivisor.toRDivisor A) :=
    (inv_toRDivisor_kl hXn hX'n' hν hne' A).symm
  haveI : IsDominant π := inferInstance
  have hA₁big : RDivisor.IsBigOver (ν ≫ π) (QDivisor.toRDivisor A₁) := by
    rw [hA₁R]
    exact isBigOver_strict_kl hX hU hX'n hνp hνs hν hne' hπ hAample
  have hA₁0 : 0 ≤ QDivisor.toRDivisor A₁ := by
    rw [hA₁R]
    have := inv_mono_kl hXn hX'n' hν hne' hA0
    rwa [map_zero] at this
  obtain ⟨ι, _, D, hCD⟩ := exists_convexHull_range_kl h𝒞
  let Γ : ι → RDivisor X' := fun i => Linv (D i)
  have hhull : convexHull ℝ (Set.range Γ) = Linv '' 𝒞 := by
    rw [hCD, LinearMap.image_convexHull, ← Set.range_comp]
    rfl
  have hΓ : ∀ Θ ∈ convexHull ℝ (Set.range Γ),
      IsKawamataLogTerminal sX' n K' Θ ∧ QDivisor.toRDivisor A₁ ≤ Θ := by
    intro Θ hΘ
    rw [hhull] at hΘ
    obtain ⟨Δ, hΔ, rfl⟩ := hΘ
    rw [hLinv, hA₁R]
    exact ⟨hstrict Δ hΔ, inv_mono_kl hXn hX'n' hν hne' (hAle Δ hΔ)⟩
  have hπ' : (ν ≫ π) ≫ sU = sX' := by rw [Category.assoc, hπ, hνs]
  obtain ⟨A'', T₀, S, hA''e, hA''amp, hA''Q, hTlin, hmain⟩ :=
    exists_ample_boundary_kl (n := n) (K := K') hX'p hU hπ' hA₁big hA₁0 Γ hΓ
  haveI hinvdom :=
    isDominant_of_isBirational_kl (Mori.RationalMap.IsBirational.isBirational_inverse hν)
  let L : RDivisor X →ᵃ[ℝ] RDivisor X' :=
    Linv.toAffineMap + AffineMap.const ℝ (RDivisor X) (QDivisor.toRDivisor T₀)
  have hLapp : ∀ D, L D = Linv D + QDivisor.toRDivisor T₀ := fun D => by simp [L]
  have hmem : ∀ Δ ∈ 𝒞, Linv Δ ∈ convexHull ℝ (Set.range Γ) := fun Δ hΔ => by
    rw [hhull]; exact ⟨Δ, hΔ, rfl⟩
  have h𝒞₂ : RDivisor.IsRationalPolytope (L '' 𝒞) := by
    refine h𝒞.affine_image L fun D₀ hD₀ => ⟨birationalInverseTransform ν hν D₀ + T₀, ?_⟩
    rw [hLapp, hLinv, map_add, inv_toRDivisor_kl hXn hX'n' hν hne' D₀]
  have h𝒞₂V : L '' 𝒞 ⊆ logCanonicalBoundaries sX' n K' (QDivisor.toRDivisor A'')
      {B : RDivisor X' | ∀ P, B P ≠ 0 → P ∈ S} := by
    rintro _ ⟨Δ, hΔ, rfl⟩
    rw [hLapp]
    exact (hmain _ (hmem Δ hΔ)).2
  have hklt₂ : ∀ Δ₂ ∈ L '' 𝒞, IsKawamataLogTerminal sX' n K' Δ₂ := by
    rintro _ ⟨Δ, hΔ, rfl⟩
    rw [hLapp]
    exact (hmain _ (hmem Δ hΔ)).1
  haveI : Surjective ν :=
    ⟨Helpers_thm_bqp_klt_compactification.surjective_of_isProper_of_isDominant ν⟩
  haveI : Surjective (ν ≫ π) := inferInstance
  obtain ⟨l, Z, i1, i2, sZ, πZ, ψ', hprops, hcover⟩ :=
    ExistenceOfLogTerminalModels.exists_weakLogCanonicalModel_factorization_of_isQFactorial hC hD
      hUn hU hX'p hX'q hπ' inferInstance (K := K') hA''e hA''amp hA''Q
      (isRationalAffineSubspace_supp_kl S) h𝒞₂ h𝒞₂V hklt₂
  refine ⟨l, Z, i1, i2, sZ, πZ,
    fun j => (Mori.RationalMap.IsBirational.inverse hν).comp (ψ' j), ?_, ?_⟩
  · intro j
    obtain ⟨h1, h2, h3, h4, h5⟩ := hprops j
    exact ⟨h2, h1, h3,
      isBirational_comp_kl (Mori.RationalMap.IsBirational.isBirational_inverse hν) h4,
      isOver_inverse_comp_kl hν rfl h5⟩
  · intro Δ hΔ Y sY _ _ πY φ hπY hφ
    haveI hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
      AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
    have hlcΓ := isLogCanonical_of_klt_kl (hstrict Δ hΔ)
    have hφ' : RationalMap.IsWeakLogCanonicalModel sX' sY (ν ≫ π) πY n K'
        (birationalInverseTransform ν hν Δ) (ν.toRationalMap.comp φ) :=
      RationalMap.IsWeakLogCanonicalModel.toRationalMap_comp hX'p hπ hπY hνs hνp hν hne' hK'can
        hK' hφ
    have hlc' : IsLogCanonical sX' n K'
        (birationalInverseTransform ν hν Δ + QDivisor.toRDivisor T₀) := by
      have := hklt₂ _ ⟨Δ, hΔ, rfl⟩
      rw [hLapp, hLinv] at this
      exact isLogCanonical_of_klt_kl this
    have hRLE : RDivisor.RLinearlyEquivalentOver (ν ≫ π)
        (Divisor.toRDivisor K' + (birationalInverseTransform ν hν Δ + QDivisor.toRDivisor T₀))
        ((1 : ℝ) • (Divisor.toRDivisor K' + birationalInverseTransform ν hν Δ)) := by
      obtain ⟨k, l', r, φ', s, L', hL', he⟩ := hTlin
      refine ⟨k, l', r, φ', s, L', hL', ?_⟩
      have : (Divisor.toRDivisor K' + (birationalInverseTransform ν hν Δ + QDivisor.toRDivisor T₀))
          - (1 : ℝ) • (Divisor.toRDivisor K' + birationalInverseTransform ν hν Δ) =
          QDivisor.toRDivisor T₀ - 0 := by
        rw [one_smul, sub_zero]; abel
      rw [this]
      exact he
    have hXq' : Mori.IsQuasiProjectiveVariety ℂ sX' :=
      AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX'
    have hφ'' := (RationalMap.isWeakLogCanonicalModel_iff_of_rLinearlyEquivalentOver hXq' hlcΓ hlc'
      one_pos hRLE _).1 hφ'
    obtain ⟨j, ξ, hξ⟩ := hcover (L Δ) ⟨Δ, hΔ, rfl⟩ Y sY πY (ν.toRationalMap.comp φ) hπY
      (by rw [hLapp, hLinv]; exact hφ'')
    exact ⟨j, ξ, eq_compHom_inverse_comp_kl hν ξ hξ⟩

end MMP.BCHM
