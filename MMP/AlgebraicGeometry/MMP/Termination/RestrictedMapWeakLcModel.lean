module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSetting
public import MMP.AlgebraicGeometry.MMP.Termination.LiftDivisor
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.Termination.LiftedBoundaryKlt
public import MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolutionExists
public import MMP.AlgebraicGeometry.MMP.Termination.LiftDivisorPushforward
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfEffectivePushforward
public import MMP.AlgebraicGeometry.Divisor.Birational.CanonicalPushforward
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.StrictTransformPullback
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentChoiceFree
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidueExists
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Morphisms.Birational.GenericStalkMap
public import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.AlgebraicGeometry.Positivity.RelativeNefSum
public import MMP.AlgebraicGeometry.Positivity.NumericallyTrivialNef
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.TwoOutOfThree
public import MMP.AlgebraicGeometry.Singularities.Adjunction.SmoothDivisorResidueRestriction
public import MMP.AlgebraicGeometry.Singularities.LogResolution.MoriComparison
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveContractionDiscrepancy
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformPrime

/-!
# The restricted map is a weak log canonical model

Let `(π, π_Y, Δ, φ)` be a restriction setting over `U`, with `S = ⌊Δ⌋`, `T = φ_* S`,
`Γ = φ_* Δ` and `Θ = (Δ - S)|_S`, such that `(S, Θ)` is terminal, `T` is normal and the induced
map `τ = φ_S : S ⤏ T` is a birational contraction over `U`. Let `Ψ = Diff_T(Γ - T)` and
`Ξ = Ξ(τ, Θ, Ψ)`. Then for every canonical divisor `K_S` of `S`, the push-forward `τ_* K_S` is a
canonical divisor `K_T` of `T`, and `τ` is a weak log canonical model of `K_S + Ξ` over `U`.

On an adapted resolution the forms defining `K_S` and `K_T` correspond under `τ`, so
`τ_* K_S = K_T` and `τ_*(K_S + Ξ) = K_T + Ψ`. Adjunction identifies `K_T + Ψ` with the
restriction of the `ℝ`-Cartier divisor `K_Y + Γ`, which is nef over `U`, so `K_T + Ψ` is nef over
`U`. Non-positivity is checked on the common resolution of `τ` obtained by restricting the
adapted resolution to the strict transform of `S`.

## Main results

* `BCHM.IsRestrictionSetting.isWeakLogCanonicalModel_inducedMap`: `τ_* K_S` is a canonical divisor
  of `T` and `τ` is a weak log canonical model of `K_S + Ξ(τ, Θ, Ψ)` over `U`.

## Implementation notes

The varieties are schemes over `ℂ` in `Scheme.{0}`, as in
`BCHM.IsRestrictionSetting.isKawamataLogTerminal_liftDivisor`. The prime divisors `S` and `T` are
schemes through their reduced closed subscheme structures, with structure morphisms
`S ⟶ X ⟶ Spec ℂ` and `T ⟶ Y ⟶ Spec ℂ`, and lie over `U` through `π` and `π_Y`. The relation
`T = φ_* S` is `Mori.RationalMap.transformPrimeDivisor φ S = some T`. The dimension of `X` is
written `n + 1`, so that `S` and `T` have dimension `n`.

A weak log canonical model is stated with an explicit canonical divisor of the source variety;
the conclusion holds for every canonical divisor `K_S` of `S`, and the canonical divisor of `T`
is `K_T = τ_* K_S`, which is asserted to be canonical.

In [BCHM] the statement also fixes an effective `ℝ`-divisor `A` on `X`, nef over `U`, with
`Δ - S - A ≥ 0`. It plays no role in the conclusion, and `A = 0` satisfies all its conditions, so
it is omitted.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.IsRestrictionSetting

open MMP.Mori MMP.Flips

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

/-- A closed immersion whose image is a prime divisor sends the generic point to that of the
divisor. -/
private theorem map_genericPoint_eq_of_range_c {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral S] (j : S ⟶ X) (P : Mori.PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) : j (genericPoint S) = P.genericPoint := by
  have hξ : P.genericPoint ∈ Set.range j.base := by
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs⟩ := hξ
  have h1 : j (genericPoint S) ⤳ P.genericPoint := by
    rw [← hs]
    exact j.base.hom.map_specializes ((genericPoint_spec S).specializes (Set.mem_univ s))
  have h2 : j (genericPoint S) ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at h2
  exact (h1.antisymm h2).eq

/-- The strict transform of a prime divisor has the same function field. -/
private theorem functionFieldMap_bijective_of_strictTransform_c {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hQ : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single Q 1)
    {jS : S ⟶ X} [IsClosedImmersion jS] [IsIntegral S]
    (hjS : jS (genericPoint S) = P.genericPoint)
    {jT : T ⟶ Y} [IsClosedImmersion jT] [IsIntegral T]
    (hjT : jT (genericPoint T) = Q.genericPoint)
    {g : T ⟶ S} [IsDominant g] (hg : g ≫ jS = jT ≫ f) :
    Function.Bijective (functionFieldMap g) := by
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal X := hX.2
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : IsDominant f := hf.isDominant
  obtain ⟨-, hiso⟩ :=
    Flips.map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hX f hY hf hQ
  have hgη : g (genericPoint T) = genericPoint S := map_genericPoint_of_isDominant g
  have hfy : f (jT (genericPoint T)) = jS (genericPoint S) := by
    have := congrArg (fun m => m (genericPoint T)) hg
    simpa [hgη] using this.symm
  have hsp : f (jT (genericPoint T)) ⤳ jS (genericPoint S) := hfy ▸ specializes_rfl
  haveI : IsIso (f.stalkMap (jT (genericPoint T))) := by rw [hjT]; exact hiso
  haveI : IsIso (X.presheaf.stalkSpecializes hsp) :=
    MMP.Positivity.isIso_stalkSpecializes_of_eq hfy hsp
  let φ : X.presheaf.stalk (jS (genericPoint S)) ⟶ Y.presheaf.stalk (jT (genericPoint T)) :=
    X.presheaf.stalkSpecializes hsp ≫ f.stalkMap (jT (genericPoint T))
  haveI : IsIso φ := inferInstance
  have hKs : ∀ a : X.presheaf.stalk (jS (genericPoint S)),
      functionFieldMap g ((jS.stalkMap (genericPoint S)).hom a) =
        (jT.stalkMap (genericPoint T)).hom (φ.hom a) := by
    intro a
    have hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S) := by
      have : (g ≫ jS) (genericPoint T) = jS (genericPoint S) := by simp [hgη]
      exact this ▸ specializes_rfl
    rw [functionFieldMap_stalkMap_genericPoint g jS hs a,
      Scheme.Hom.stalkMap_stalkSpecializes_congr hg _ hs hsp a, Scheme.Hom.stalkMap_comp]
    rfl
  refine ⟨(functionFieldMap g).injective, fun b => ?_⟩
  obtain ⟨y, hy⟩ := jT.stalkMap_surjective (genericPoint T) b
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso φ).2 y
  exact ⟨(jS.stalkMap (genericPoint S)).hom a, by rw [hKs, ha, hy]⟩

/-- A dominant morphism of integral schemes, locally of finite type, inducing a bijection of
function fields is a birational morphism. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective_c {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    (hb : Function.Bijective (functionFieldMap f)) : IsBirationalMorphism f := by
  have hη : f (genericPoint X) = genericPoint Y := map_genericPoint_of_isDominant f
  haveI : ValuationRing (Y.presheaf.stalk (f (genericPoint X))) := by
    rw [hη]; exact inferInstanceAs (ValuationRing Y.functionField)
  haveI : IsIso (f.stalkMap (genericPoint X)) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hb _
  have hbir : IsBirational f := by
    refine isBirational_of_bijOn_of_isIso_stalkMap f ?_ fun x hx => ?_
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      exact Set.bijOn_singleton.mpr hη
    · rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst hx
      infer_instance
  haveI : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ :=
    exists_dense_opens_isIso_resLE_of_isBirational f hbir (Or.inl ⟨inferInstance, inferInstance⟩)
  exact Flips.isBirationalMorphism_of_isIso_resLE f U V hU.nonempty hV.nonempty hUV hiso

/-- The coefficient of a divisor with a restriction along the divisor `P` vanishes. -/
private theorem coeff_eq_zero_of_isRestriction_c {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

/-- **The restriction of a proper birational morphism to a strict transform.** -/
private theorem restrict_strictTransform_props_c {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hQ : Mori.RationalMap.transformPrimeDivisor
      (Mori.RationalMap.IsBirational.inverse hf) P = some Q)
    {jS : S ⟶ X} [IsClosedImmersion jS] [IsIntegral S] [IsNormal S]
    (hjS : Set.range jS.base = (P.support : Set X))
    {jT : T ⟶ Y} [IsClosedImmersion jT] [IsIntegral T] [IsNormal T]
    (hjT : Set.range jT.base = (Q.support : Set Y))
    {g : T ⟶ S} [IsDominant g] (hg : g ≫ jS = jT ≫ f) :
    IsNormalVariety k (jS ≫ sX) ∧ IsNormalVariety k (g ≫ jS ≫ sX) ∧ IsProper g ∧
      IsBirationalMorphism g ∧ Function.Bijective (functionFieldMap g) := by
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  have hS : IsNormalVariety k (jS ≫ sX) := hX.comp_isClosedImmersion
  have hcomp : g ≫ jS ≫ sX = jT ≫ f ≫ sX := by
    rw [← Category.assoc, hg, Category.assoc]
  have hT : IsNormalVariety k (g ≫ jS ≫ sX) := by
    rw [hcomp]; exact hY.comp_isClosedImmersion
  haveI : IsProper g := by
    haveI : IsProper (g ≫ jS) := by rw [hg]; infer_instance
    exact IsProper.of_comp g jS
  have hP' : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) =
      Finsupp.single Q 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hQ 1
  have hηS : jS (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range_c jS P hjS
  have hηT : jT (genericPoint T) = Q.genericPoint := map_genericPoint_eq_of_range_c jT Q hjT
  have hbijg : Function.Bijective (functionFieldMap g) :=
    functionFieldMap_bijective_of_strictTransform_c hX hY hf hP' hηS hηT hg
  haveI : LocallyOfFiniteType (g ≫ jS ≫ sX) := hT.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g (jS ≫ sX)
  exact ⟨hS, hT, inferInstance, isBirationalMorphism_of_functionFieldMap_bijective_c g hbijg,
    hbijg⟩

/-- The coefficient of the birational transform of a divisor along the transform of a prime
divisor `Q` under a proper birational morphism of normal varieties is the coefficient along `Q`. -/
private theorem coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some_c {k : Type u}
    [Field k]
    {T R : Scheme.{u}} [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian R] [IsNormal R]
    {sT : T ⟶ Spec (.of k)} (hT : IsNormalVariety k sT) {g : R ⟶ T}
    [IsProper g] (hR : IsNormalVariety k (g ≫ sT)) (hg : IsBirationalMorphism g)
    {Q : Mori.PrimeDivisor R} {QT : Mori.PrimeDivisor T}
    (h : Mori.RationalMap.transformPrimeDivisor g.toRationalMap Q = some QT) (D : RDivisor R) :
    (Mori.RationalMap.transformDivisor g.toRationalMap D).coeff QT = D.coeff Q := by
  obtain ⟨E, -, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hT hR hg QT
  have hEQ : E = Q := by
    have h1 := htr (R := ℝ) (Finsupp.single Q 1)
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some h] at h1
    by_contra hne
    simp [Finsupp.single_apply, hne] at h1
  subst hEQ
  exact htr D

/-- If `ψ : X ⤏ W` is defined at the generic point of a prime divisor `P` of `X`, and a prime
divisor `G` of `Z` lies over `P` for a dominant morphism `f : Z ⟶ X`, then `f.comp ψ` is defined at
the generic point of `G`, with representatives taking the same value there. -/
private theorem exists_partialMaps_comp_c {X Z W : Scheme.{u}} [IsIntegral Z] [IsIntegral X]
    [Nonempty W] {f : Z ⟶ X} [IsDominant f] {ψ : X.RationalMap W}
    {G : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (hGP : f G.genericPoint = P.genericPoint) (hP : Mori.RationalMap.DefinedAt ψ P.genericPoint) :
    ∃ (g' : X.PartialMap W) (g'' : Z.PartialMap W) (hP' : P.genericPoint ∈ g'.domain)
      (hG' : G.genericPoint ∈ g''.domain),
      g'.toRationalMap = ψ ∧ g''.toRationalMap = f.toRationalMap.comp ψ ∧
      g''.hom ⟨G.genericPoint, hG'⟩ = g'.hom ⟨P.genericPoint, hP'⟩ := by
  obtain ⟨g', hP', hg'⟩ := Mori.RationalMap.definedAt_iff.mp hP
  haveI : IsDominant f.toPartialMap.hom := by
    change IsDominant (Z.topIso.hom ≫ f)
    infer_instance
  have hx : G.genericPoint ∈ f.toPartialMap.domain := trivial
  have hy : f.toPartialMap.hom ⟨G.genericPoint, hx⟩ ∈ g'.domain := by
    have : f.toPartialMap.hom ⟨G.genericPoint, hx⟩ = f G.genericPoint := rfl
    rw [this, hGP]
    exact hP'
  obtain ⟨hd, hh⟩ := Scheme.PartialMap.exists_comp_hom_apply
    f.toPartialMap g' G.genericPoint hx hy
  refine ⟨g', f.toPartialMap.comp g', hP', hd, hg', ?_, ?_⟩
  · rw [← hg']
    exact (Scheme.RationalMap.toRationalMap_comp f.toPartialMap g').symm
  · rw [hh]
    have e : f.toPartialMap.hom ⟨G.genericPoint, hx⟩ = P.genericPoint :=
      (show f.toPartialMap.hom ⟨G.genericPoint, hx⟩ = f G.genericPoint from rfl).trans hGP
    exact congrArg g'.hom (Subtype.ext e)

/-- **The transform of a prime divisor through `f.comp ψ`.** -/
private theorem transformPrimeDivisor_comp_eq_c {X Z W : Scheme.{u}} [IsIntegral Z]
    [IsIntegral X]
    [Nonempty W] [IsSeparated (W ↘ ⊤_ Scheme)] {f : Z ⟶ X} [IsDominant f] {ψ : X.RationalMap W}
    {G : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (hGP : f G.genericPoint = P.genericPoint) (hP : Mori.RationalMap.DefinedAt ψ P.genericPoint) :
    Mori.RationalMap.transformPrimeDivisor (X := Z) (f.toRationalMap.comp ψ) G =
      Mori.RationalMap.transformPrimeDivisor ψ P := by
  obtain ⟨g', g'', hP', hG', hg', hg'', hval⟩ := exists_partialMaps_comp_c hGP hP
  rcases h : Mori.RationalMap.transformPrimeDivisor ψ P with _ | E
  · rcases h' : Mori.RationalMap.transformPrimeDivisor (X := Z) (f.toRationalMap.comp ψ) G
      with _ | E'
    · rfl
    · exfalso
      have h1 := genericPoint_eq_of_transformPrimeDivisor_eq_some h' g'' hg'' hG'
      have h2 := transformPrimeDivisor_eq_some_of_genericPoint_eq g' hg' hP'
        (E := E') (by rw [h1, hval])
      rw [h] at h2
      exact absurd h2 (by simp)
  · have h1 := genericPoint_eq_of_transformPrimeDivisor_eq_some h g' hg' hP'
    exact transformPrimeDivisor_eq_some_of_genericPoint_eq g'' hg'' hG' (by rw [hval, h1])

/-- The coefficient function defining `Ξ` has finite support when `τ_*` is injective on the
prime divisors that are not contracted. -/
private theorem finite_support_liftCoeff_c {S T : Scheme.{u}} (τ : S.RationalMap T)
    (Θ : RDivisor S) (Ψ : RDivisor T)
    (hinj : ∀ (Q₁ Q₂ : Mori.PrimeDivisor S) (P : Mori.PrimeDivisor T),
      Mori.RationalMap.transformPrimeDivisor τ Q₁ = some P →
      Mori.RationalMap.transformPrimeDivisor τ Q₂ = some P → Q₁ = Q₂) :
    (Function.support fun Q : Mori.PrimeDivisor S =>
      (Mori.RationalMap.transformPrimeDivisor τ Q).elim (Θ.coeff Q) Ψ.coeff).Finite := by
  classical
  refine Set.Finite.subset ((Θ.support.finite_toSet).union
    (Ψ.support.finite_toSet.biUnion fun P _ => ?_ :
      Set.Finite (⋃ P ∈ (Ψ.support : Set (Mori.PrimeDivisor T)),
        {Q : Mori.PrimeDivisor S | Mori.RationalMap.transformPrimeDivisor τ Q = some P}))) ?_
  · exact (show Set.Subsingleton {Q : Mori.PrimeDivisor S |
      Mori.RationalMap.transformPrimeDivisor τ Q = some P} from
      fun Q₁ h₁ Q₂ h₂ => hinj Q₁ Q₂ P h₁ h₂).finite
  · intro Q hQ
    rw [Function.mem_support] at hQ
    rcases h : Mori.RationalMap.transformPrimeDivisor τ Q with _ | P
    · left
      rw [h] at hQ
      simpa [DivisorWithCoeffs.coeff_apply] using hQ
    · right
      rw [h] at hQ
      simp only [Option.elim] at hQ
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨P, by simpa [DivisorWithCoeffs.coeff_apply] using hQ, h⟩

/-- The coefficients of `Ξ`. -/
private theorem coeff_liftDivisor_c {S T : Scheme.{u}} (τ : S.RationalMap T)
    (Θ : RDivisor S) (Ψ : RDivisor T)
    (hinj : ∀ (Q₁ Q₂ : Mori.PrimeDivisor S) (P : Mori.PrimeDivisor T),
      Mori.RationalMap.transformPrimeDivisor τ Q₁ = some P →
      Mori.RationalMap.transformPrimeDivisor τ Q₂ = some P → Q₁ = Q₂)
    (Q : Mori.PrimeDivisor S) :
    (BCHM.RationalMap.liftDivisor τ Θ Ψ).coeff Q =
      (Mori.RationalMap.transformPrimeDivisor τ Q).elim (Θ.coeff Q) Ψ.coeff := by
  unfold BCHM.RationalMap.liftDivisor
  rw [dif_pos (finite_support_liftCoeff_c τ Θ Ψ hinj)]
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.ofSupportFinite_coe]

/-- The different is unique. -/
private theorem isFormIndependentDifferent_unique_c {k : Type u} [Field k] {X S : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]
    {j : S ⟶ X} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sX)]
    {P : Mori.PrimeDivisor X} (hP : Set.range j.base = (P.support : Set X)) {n : ℕ}
    {B : RDivisor X} {Θ₁ Θ₂ : RDivisor S}
    (h₁ : RDivisor.IsFormIndependentDifferent sX j P n B Θ₁)
    (h₂ : RDivisor.IsFormIndependentDifferent sX j P n B Θ₂) : Θ₁ = Θ₂ := by
  obtain ⟨σ, ρ, hσ, hρ, hres, hc⟩ := h₁.1
  have e1 : RDivisor.IsRestriction j P
      (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + B)
      (Θ₁ + Divisor.toRDivisor (formDivisor (j ≫ sX) ρ)) := h₁.2 σ ρ hσ hρ hres hc
  have e2 : RDivisor.IsRestriction j P
      (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + B)
      (Θ₂ + Divisor.toRDivisor (formDivisor (j ≫ sX) ρ)) := h₂.2 σ ρ hσ hρ hres hc
  obtain ⟨G0, -, huniq⟩ := RDivisor.existsUnique_isRestriction j P hP _ hc
    (coeff_eq_zero_of_isRestriction_c e1)
  exact add_right_cancel ((huniq _ e1).trans (huniq _ e2).symm)

/-- On a scheme all of whose prime divisors are Cartier, every `ℝ`-divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_forall_isCartier_c {X : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] (hcart : ∀ D : Divisor X, D.IsCartier)
    (D : RDivisor X) : IsCartierCombination D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  | add D D' h h' => exact h.add h'
  | single P r =>
    refine ⟨1, fun _ => r, fun _ => Finsupp.single P 1,
      fun _ => hcart _, ?_⟩
    ext Q
    simp only [← MMP.Flips.toRDivisor_eq_mapCoeffs, Fin.sum_univ_one,
      DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    by_cases hQ : P = Q
    · subst hQ
      simp [DivisorWithCoeffs.coeff]
    · simp [DivisorWithCoeffs.coeff, Finsupp.single_apply, hQ]

/-- The pull-back of a Cartier divisor is a pull-back in the sense of `ℝ`-divisors. -/
private theorem isRCartierPullback_of_isPullback_c {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} {L : Divisor X}
    (hL : L.IsCartier) {L' : Divisor Y}
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ L.supp}
    (h : L.IsPullback f hB L') :
    IsRCartierPullback f (Divisor.toRDivisor L) (Divisor.toRDivisor L') :=
  ⟨1, fun _ => 1, fun _ => L, fun _ => L', fun _ => hL, by simp, fun _ => ⟨hB, h⟩, by simp⟩

/-- `toRDivisor` is injective. -/
private theorem toRDivisor_injective_c {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_c {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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

/-- **The push-forward of a canonical divisor.** For a common resolution `(W, p, q)` of a
birational contraction `φ : X ⤏ Y` of normal varieties, `φ_* K` is a canonical divisor of `Y` for
every canonical divisor `K` of `X`. -/
private theorem isCanonicalDivisor_transformDivisor_c {X Y W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : BCHM.RationalMap.IsBirationalContractionOver π πY φ)
    {p : W ⟶ X} {q : W ⟶ Y}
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
  obtain ⟨KW, hKW, hpKW⟩ := MMP.Fourfold.Oai4C1.Main.exists_isCanonicalDivisor_transformDivisor_eq
    hX hWp hpq.isBirationalMorphism_fst hK hK₀
  have hKWq : KW.IsCanonicalDivisor (q ≫ sY) n := by rw [hss]; exact hKW
  have hcan := MMP.Fourfold.Oai4C1.Main.isCanonicalDivisor_transformDivisor hY hWq
    hpq.isBirationalMorphism_snd hKY₀ hKWq
  have heq : Mori.RationalMap.transformDivisor φ K =
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW := by
    apply toRDivisor_injective_c
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ (Divisor.toRDivisor KW)
    rw [transformDivisor_toRDivisor_c, transformDivisor_toRDivisor_c, hpKW] at h1
    rw [h1, transformDivisor_toRDivisor_c]
  rw [heq]
  exact hcan

/-- Assembling `ℝ`-Cartier pull-backs along two morphisms from `Y` by linear combinations. -/
private theorem combine_pullbacks_c {X Y Z : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian Z] [IsNormal Z]
    {f : Y ⟶ X} {g : Y ⟶ Z} {a Θ Ω P₁ D : RDivisor X} {b Ψ P₂ E : RDivisor Z}
    {KR ΘR ΨR pΩ P' : RDivisor Y}
    (hf : IsRCartierPullback f (a + Θ) (KR + ΘR)) (hΩ : IsRCartierPullback f Ω pΩ)
    (hs : IsRCartierPullback g (b + Ψ) (KR + ΨR)) (hP₁ : IsRCartierPullback f P₁ P')
    (hP₂ : IsRCartierPullback g P₂ P') (hD : D = a + Θ - Ω - P₁) (hE : E = b + Ψ - P₂) :
    ∃ pD qD : RDivisor Y, IsRCartierPullback f D pD ∧ IsRCartierPullback g E qD ∧
      pD - qD = ΘR - ΨR - pΩ := by
  have h1 := IsRCartierPullback.smul_add_smul hf hΩ 1 (-1)
  have h2 := IsRCartierPullback.smul_add_smul h1 hP₁ 1 (-1)
  have h3 := IsRCartierPullback.smul_add_smul hs hP₂ 1 (-1)
  refine ⟨(1 : ℝ) • ((1 : ℝ) • (KR + ΘR) + (-1 : ℝ) • pΩ) + (-1 : ℝ) • P',
    (1 : ℝ) • (KR + ΨR) + (-1 : ℝ) • P', ?_, ?_, ?_⟩
  · rw [hD]
    convert h2 using 1
    module
  · rw [hE]
    convert h3 using 1
    module
  · module

/-- Nefness is insensitive to `ℝ`-linear equivalence. -/
private theorem isRelativelyNef_of_rle_c {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] {π : X ⟶ U} {D D' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π D' D) (hD : IsRelativelyNef ℂ sX π D) :
    IsRelativelyNef ℂ sX π D' := by
  have hN := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ)
    (sX := sX) h
  have := hD.add (IsNumericallyTrivialOver.isRelativelyNef hN)
  rwa [add_sub_cancel] at this

/-- **The restricted map is a weak log canonical model.** Let `(π, π_Y, Δ, φ)` be a restriction
setting over `U` with `S = ⌊Δ⌋`, `T = φ_* S`, `Θ = (Δ - S)|_S`, such that `(S, Θ)` is terminal,
`T` is normal and `τ = φ_S : S ⤏ T` is a birational contraction over `U`, and let
`Ψ = Diff_T(φ_* Δ - T)`. Then for every canonical divisor `K_S` of `S`, `τ_* K_S` is a canonical
divisor of `T` and `τ` is a weak log canonical model of `K_S + Ξ(τ, Θ, Ψ)` over `U`. -/
@[mmp "lem_bsl_terminal_negative_c"]
public theorem isWeakLogCanonicalModel_inducedMap
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : IsRestrictionSetting sX sY sU π πY (n + 1) K Δ φ)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    [IsIntegral S.idealSheaf.subscheme] [IsLocallyNoetherian S.idealSheaf.subscheme]
    [IsNormal S.idealSheaf.subscheme] [CompactSpace S.idealSheaf.subscheme]
    [IsIntegral T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
    [IsNormal T.idealSheaf.subscheme] [CompactSpace T.idealSheaf.subscheme]
    {Θ : RDivisor S.idealSheaf.subscheme}
    (hΘ : RDivisor.IsRestriction S.idealSheaf.subschemeι S (Δ - Finsupp.single S 1) Θ)
    (hterm : IsTerminalPair (S.idealSheaf.subschemeι ≫ sX) Θ)
    (hτ : RationalMap.IsBirationalContractionOver (S.idealSheaf.subschemeι ≫ π)
      (T.idealSheaf.subschemeι ≫ πY) (RationalMap.inducedMap φ hST))
    {Ψ : RDivisor T.idealSheaf.subscheme}
    (hΨ : RDivisor.IsFormIndependentDifferent sY T.idealSheaf.subschemeι T n
      (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1) Ψ)
    (K_S : Divisor S.idealSheaf.subscheme)
    (hKS : K_S.IsCanonicalDivisor (S.idealSheaf.subschemeι ≫ sX) n) :
    Divisor.IsCanonicalDivisor (T.idealSheaf.subschemeι ≫ sY) n
        (Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST) K_S) ∧
      RationalMap.IsWeakLogCanonicalModel (S.idealSheaf.subschemeι ≫ sX)
        (T.idealSheaf.subschemeι ≫ sY) (S.idealSheaf.subschemeι ≫ π)
        (T.idealSheaf.subschemeι ≫ πY) n K_S
        (RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ)
        (RationalMap.inducedMap φ hST) := by
  classical
  obtain ⟨W, p, q, R, f, g, Θ_R, Ψ_R, σ, ρ, ρ_T, hAR⟩ := exists_isAdaptedResolution h hS hST
  have hX : IsNormalVariety ℂ sX := h.isLogSmooth.isLogPair.isNormalVariety
  have hYv : IsNormalVariety ℂ sY :=
    ⟨h.isWeakLogCanonicalModel.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  have hφ := h.isWeakLogCanonicalModel.isNonPositive.isBirationalContractionOver
  have hCR := hAR.isCommonResolution
  have hW : IsNormalVariety ℂ (p ≫ sX) := hCR.isNormalVariety
  haveI : IsProper p := hCR.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hCR.isGrothendieckProjective_snd.isProper
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hCR.comp_eq_comp]; exact hW
  haveI : IsDominant f := hAR.isDominant_fst
  haveI : IsDominant g := hAR.isDominant_snd
  haveI : LocallyOfFiniteType (p ≫ sX) := hW.1.toLocallyOfFiniteType
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsNormal W := hW.2
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
  haveI : CompactSpace W := by
    haveI := hW.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsLocallyNoetherian R.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (R.idealSheaf.subschemeι ≫ p ≫ sX)
  haveI : CompactSpace R.idealSheaf.subscheme :=
    R.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsNormal R.idealSheaf.subscheme :=
    haveI := hAR.smooth_subscheme
    isNormal_of_smooth_over_field (R.idealSheaf.subschemeι ≫ p ≫ sX)
  have hjS : Set.range S.idealSheaf.subschemeι.base = (S.support : Set X) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hjT : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hjR : Set.range R.idealSheaf.subschemeι.base = (R.support : Set W) :=
    Scheme.IdealSheafData.range_subschemeι _
  obtain ⟨hSv, hRf, hpf, hbf, hbijf⟩ := restrict_strictTransform_props_c hX hW
    hCR.isBirationalMorphism_fst hAR.transformPrimeDivisor_inverse_fst hjS hjR hAR.comp_fst
  obtain ⟨hTv, hRg, hpg, hbg, hbijg⟩ := restrict_strictTransform_props_c hYv hWq
    hCR.isBirationalMorphism_snd hAR.transformPrimeDivisor_inverse_snd hjT hjR hAR.comp_snd
  haveI : IsDominant p := hCR.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hCR.isBirationalMorphism_snd.isDominant
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : IsProper f := hpf
  haveI : IsProper g := hpg
  have hind : RationalMap.inducedMap φ hST =
      (Mori.RationalMap.IsBirational.inverse hbf).compHom g := by
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [MMP.Flips.RationalMap.fromFunctionField_compHom]
    haveI : IsIso (Spec.map (CommRingCat.ofHom (functionFieldMap f))) := by
      have : IsIso (CommRingCat.ofHom (functionFieldMap f)) :=
        (ConcreteCategory.isIso_iff_bijective _).2 hbijf
      infer_instance
    rw [← cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap f)))]
    have e1 : Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫
        (RationalMap.inducedMap φ hST).fromFunctionField =
        R.idealSheaf.subscheme.fromSpecStalk (genericPoint R.idealSheaf.subscheme) ≫ g := by
      have := congrArg Scheme.RationalMap.fromFunctionField hAR.comp_inducedMap
      rwa [Scheme.RationalMap.fromFunctionField_toRationalMap_comp,
        Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at this
    have e2 := Helpers_lem_voc_sections_non_positive.specMap_comp_fromFunctionField_of_isInverse'
      hbf.isInverse_inverse (functionFieldMap f)
      ((functionFieldMap_fromSpecStalk f).trans
        (Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom' f).symm)
    rw [e1, ← Category.assoc, e2]
  have hpR : IsGrothendieckProjective f := by
    refine IsProjective.of_comp f S.idealSheaf.subschemeι ?_
    rw [hAR.comp_fst]
    exact Stacks.QuasiProjectiveCompactification.isProjective_comp_of_isClosedImmersion _ _
      inferInstance hCR.isGrothendieckProjective_fst
  have hqR : IsGrothendieckProjective g := by
    refine IsProjective.of_comp g T.idealSheaf.subschemeι ?_
    rw [hAR.comp_snd]
    exact Stacks.QuasiProjectiveCompactification.isProjective_comp_of_isClosedImmersion _ _
      inferInstance hCR.isGrothendieckProjective_snd
  have hCRτ : IsCommonResolution (S.idealSheaf.subschemeι ≫ sX) (T.idealSheaf.subschemeι ≫ sY)
      (RationalMap.inducedMap φ hST) f g :=
    ⟨hRf, hpR, hbf, hqR, hbg, by
      rw [← Category.assoc, hAR.comp_snd, Category.assoc, hCR.comp_eq_comp, ← Category.assoc,
        ← hAR.comp_fst, Category.assoc],
      ⟨_, hbf.isInverse_inverse, hind.symm⟩⟩
  have hn1 : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    have := hAR.topologicalKrullDim_eq
    push_cast
    exact this
  have hdimW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective
      sX p hCR.isBirationalMorphism_fst.functionFieldMap_bijective).trans hn1
  have hdimY : topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective
      sY q hCR.isBirationalMorphism_snd.functionFieldMap_bijective).symm.trans hdimW
  have hDcart : MMP.Flips.IsCartierCombination (Δ - Finsupp.single S 1) := by
    obtain ⟨m, r, L, L', hLc, -, hD, -, -⟩ := hΘ
    exact ⟨m, r, L, hLc, by rw [hD]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  have hΘeq : Θ = Mori.RationalMap.transformDivisor f.toRationalMap Θ_R :=
    (RDivisor.existsUnique_isRestriction S.idealSheaf.subschemeι S hjS _ hDcart
      (coeff_eq_zero_of_isRestriction_c hΘ)).unique hΘ hAR.isRestriction
  have hΨeq : Ψ = Mori.RationalMap.transformDivisor g.toRationalMap Ψ_R :=
    isFormIndependentDifferent_unique_c hjT hΨ hAR.isFormIndependentDifferent
  haveI : IsSeparated (S.idealSheaf.subscheme ↘ ⊤_ Scheme) := by
    haveI := hSv.1.toIsSeparated
    rw [show (S.idealSheaf.subscheme ↘ ⊤_ Scheme) =
      (S.idealSheaf.subschemeι ≫ sX) ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (T.idealSheaf.subscheme ↘ ⊤_ Scheme) := by
    haveI := hTv.1.toIsSeparated
    rw [show (T.idealSheaf.subscheme ↘ ⊤_ Scheme) =
      (T.idealSheaf.subschemeι ≫ sY) ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hcomp : f.toRationalMap.comp (RationalMap.inducedMap φ hST) = g.toRationalMap :=
    hAR.comp_inducedMap
  have hstrict : ∀ Q : Mori.PrimeDivisor S.idealSheaf.subscheme,
      ∃ QR : Mori.PrimeDivisor R.idealSheaf.subscheme,
        Mori.RationalMap.transformPrimeDivisor f.toRationalMap QR = some Q := fun Q =>
    (existsUnique_transformPrimeDivisor_eq_some hSv hRf.1 hbf Q).exists
  have hgenf : ∀ (QR : Mori.PrimeDivisor R.idealSheaf.subscheme)
      (Q : Mori.PrimeDivisor S.idealSheaf.subscheme),
      Mori.RationalMap.transformPrimeDivisor f.toRationalMap QR = some Q →
        f QR.genericPoint = Q.genericPoint := fun QR Q hQ =>
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f QR Q).1 hQ
  have htransg : ∀ (QR : Mori.PrimeDivisor R.idealSheaf.subscheme)
      (Q : Mori.PrimeDivisor S.idealSheaf.subscheme)
      (P : Mori.PrimeDivisor T.idealSheaf.subscheme),
      Mori.RationalMap.transformPrimeDivisor f.toRationalMap QR = some Q →
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q = some P →
        Mori.RationalMap.transformPrimeDivisor g.toRationalMap QR = some P := by
    intro QR Q P h1 h2
    rw [← hcomp, transformPrimeDivisor_comp_eq_c (hgenf QR Q h1)
      (Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h2).1]
    exact h2
  have hinj : ∀ (Q₁ Q₂ : Mori.PrimeDivisor S.idealSheaf.subscheme)
      (P : Mori.PrimeDivisor T.idealSheaf.subscheme),
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q₁ = some P →
      Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q₂ = some P →
        Q₁ = Q₂ := by
    intro Q₁ Q₂ P h₁ h₂
    obtain ⟨R₁, hR₁⟩ := hstrict Q₁
    obtain ⟨R₂, hR₂⟩ := hstrict Q₂
    have e := (existsUnique_transformPrimeDivisor_eq_some hTv hRg.1 hbg P).unique
      (htransg R₁ Q₁ P hR₁ h₁) (htransg R₂ Q₂ P hR₂ h₂)
    subst e
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((hgenf R₁ Q₁ hR₁).symm.trans (hgenf R₁ Q₂ hR₂))
  have hcoeffΞ := coeff_liftDivisor_c (RationalMap.inducedMap φ hST) Θ Ψ hinj
  have hΘcoeff : ∀ (QR : Mori.PrimeDivisor R.idealSheaf.subscheme)
      (Q : Mori.PrimeDivisor S.idealSheaf.subscheme),
      Mori.RationalMap.transformPrimeDivisor f.toRationalMap QR = some Q →
        Θ.coeff Q = Θ_R.coeff QR := fun QR Q hQ => by
    rw [hΘeq]
    exact coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some_c hSv hRf hbf hQ Θ_R
  have hΨcoeff : ∀ (QR : Mori.PrimeDivisor R.idealSheaf.subscheme)
      (P : Mori.PrimeDivisor T.idealSheaf.subscheme),
      Mori.RationalMap.transformPrimeDivisor g.toRationalMap QR = some P →
        Ψ.coeff P = Ψ_R.coeff QR := fun QR P hQ => by
    rw [hΨeq]
    exact coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some_c hTv hRg hbg hQ Ψ_R
  have hbd := h.isWeakLogCanonicalModel.isLogCanonical.1.isBoundary
  have hΔS : Δ.coeff S = 1 := by
    have h1 := congrArg (fun D : Divisor X => D.coeff S) hS
    simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_apply,
      Finsupp.single_eq_same] at h1
    have h2 := (Int.floor_eq_iff.mp h1)
    have h3 := (hbd S).2
    have h4 : (1 : ℝ) ≤ Δ.coeff S := by
      have h5 := h2.1
      simp only [Int.cast_one] at h5
      exact h5
    exact le_antisymm h3 h4
  have hsmX : IsSmoothScheme sX := h.isLogSmooth.isSmoothScheme
  haveI : Smooth sX := (isSmoothScheme_iff sX).mp hsmX
  have hsncM : DivisorWithCoeffs.IsSNC sX (∑ E ∈ Δ.support, Finsupp.single E (1 : ℤ)) :=
    MMP.Flips.IsSNCDivisor.isSNC hX.1 hsmX h.isLogSmooth.isSNCDivisor
  have hsmS : IsSmoothScheme (S.idealSheaf.subschemeι ≫ sX) := by
    have hSΔ : S ∈ Δ.support := Finsupp.mem_support_iff.mpr (by
      change Δ.coeff S ≠ 0
      rw [hΔS]; exact one_ne_zero)
    have hmem : S ∈ (∑ E ∈ Δ.support, Finsupp.single E (1 : ℤ) : Divisor X).support := by
      rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply]
      simp [Finsupp.single_apply, hSΔ]
    have h' := MMP.Fourfold.smooth_iSup_idealSheaf_of_isSNC sX hsncM {S}
      (Finset.singleton_subset_iff.2 hmem)
    rw [show (⨆ F ∈ ({S} : Finset (Mori.PrimeDivisor X)), F.idealSheaf) = S.idealSheaf by
      simp] at h'
    exact (isSmoothScheme_iff _).mpr h'
  have hCartS : ∀ D : RDivisor S.idealSheaf.subscheme, IsCartierCombination D := fun D =>
    isCartierCombination_of_forall_isCartier_c (MMP.Fourfold.isCartier_of_isSmoothScheme hsmS) D
  obtain ⟨pΩ, hpΩ, -⟩ := Flips.existsUnique_isRCartierPullback f
    (hCartS (Θ - RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ))
  have hpΩcoeff : ∀ (QR : Mori.PrimeDivisor R.idealSheaf.subscheme)
      (Q : Mori.PrimeDivisor S.idealSheaf.subscheme),
      Mori.RationalMap.transformPrimeDivisor f.toRationalMap QR = some Q →
        pΩ.coeff QR = (Θ - RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ).coeff Q :=
    fun QR Q hQ =>
      MMP.Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hSv hRf hbf hpΩ hQ
  have hM : ∀ (QR : Mori.PrimeDivisor R.idealSheaf.subscheme)
      (Q : Mori.PrimeDivisor S.idealSheaf.subscheme),
      Mori.RationalMap.transformPrimeDivisor f.toRationalMap QR = some Q →
      0 ≤ (Θ_R - Ψ_R - pΩ).coeff QR ∧
        ∀ P, Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q = some P →
          (Θ_R - Ψ_R - pΩ).coeff QR = 0 := by
    intro QR Q hQR
    have hΘQ := hΘcoeff QR Q hQR
    have hle : Ψ_R.coeff QR ≤ Θ_R.coeff QR := Finsupp.le_def.mp hAR.le QR
    have hpΩQ := hpΩcoeff QR Q hQR
    have hsub : (Θ_R - Ψ_R - pΩ).coeff QR = Θ_R.coeff QR - Ψ_R.coeff QR - pΩ.coeff QR := by
      simp only [DivisorWithCoeffs.coeff_sub]
    rcases hτQ : Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q with
      _ | P
    · have hΞQ : (RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ).coeff Q =
          Θ.coeff Q := by
        rw [hcoeffΞ Q, hτQ]; rfl
      have h0 : (Θ - RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ).coeff Q = 0 := by
        rw [DivisorWithCoeffs.coeff_sub, hΞQ]; ring
      refine ⟨?_, fun P hP => by simp at hP⟩
      rw [hsub, hpΩQ, h0]; linarith
    · have hgQ := htransg QR Q P hQR hτQ
      have hΞQ : (RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ).coeff Q =
          Ψ.coeff P := by
        rw [hcoeffΞ Q, hτQ]; rfl
      have hΨP := hΨcoeff QR P hgQ
      have e : (Θ_R - Ψ_R - pΩ).coeff QR = 0 := by
        rw [hsub, hpΩQ, DivisorWithCoeffs.coeff_sub, hΞQ, ← hΘQ, ← hΨP]; ring
      exact ⟨e.symm ▸ le_rfl, fun _ _ => e⟩
  have hMg : Mori.RationalMap.transformDivisor g.toRationalMap (Θ_R - Ψ_R - pΩ) = 0 := by
    refine Finsupp.ext fun P => ?_
    obtain ⟨QR, hQR, -⟩ := existsUnique_transformPrimeDivisor_eq_some hTv hRg.1 hbg P
    obtain ⟨Q, hQ⟩ : ∃ Q, Mori.RationalMap.transformPrimeDivisor
        (RationalMap.inducedMap φ hST) Q = some P := by
      by_contra hne
      exact hτ.not_isInverseExceptional P fun Q hQ => hne ⟨Q, hQ⟩
    obtain ⟨QR', hQR'⟩ := hstrict Q
    have e := (existsUnique_transformPrimeDivisor_eq_some hTv hRg.1 hbg P).unique hQR
      (htransg QR' Q P hQR' hQ)
    subst e
    have h0 := coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some_c hTv hRg hbg hQR
      (Θ_R - Ψ_R - pΩ)
    have h1 := (hM QR Q hQR').2 P hQ
    rw [DivisorWithCoeffs.coeff_apply] at h0
    change (Mori.RationalMap.transformDivisor g.toRationalMap (Θ_R - Ψ_R - pΩ)) P = 0
    rw [h0, h1]
  have hfM : 0 ≤ Mori.RationalMap.transformDivisor f.toRationalMap (Θ_R - Ψ_R - pΩ) := by
    refine Finsupp.le_def.mpr fun Q => ?_
    obtain ⟨QR, hQR⟩ := hstrict Q
    have h0 := coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some_c hSv hRf hbf hQR
      (Θ_R - Ψ_R - pΩ)
    have h1 := (hM QR Q hQR).1
    rw [DivisorWithCoeffs.coeff_apply] at h0
    change (0 : ℝ) ≤ (Mori.RationalMap.transformDivisor f.toRationalMap (Θ_R - Ψ_R - pΩ)) Q
    rw [h0]; exact h1
  have hΞpush := transformDivisor_liftDivisor_inducedMap h hS hST hΘ hterm hτ hΨ
  have hfst := hAR.isRCartierPullback_fst
  have hsnd := hAR.isRCartierPullback_snd
  rw [← hΘeq] at hfst
  rw [← hΨeq] at hsnd
  have hD1 := IsRCartierPullback.smul_add_smul hfst hpΩ 1 (-1)
  have hτD1 := RationalMap.IsBirationalContractionOver.transformDivisor_of_isRCartierPullback
    hSv hTv hτ hCRτ hD1
  have key : ∀ a b c e : RDivisor R.idealSheaf.subscheme,
      ((1 : ℝ) • (a + b) + (-1 : ℝ) • e) = (a + c) + (b - c - e) := fun a b c e => by module
  rw [key _ _ Ψ_R _, map_add, hMg, add_zero,
    MMP.Flips.transformDivisor_of_isRCartierPullback hTv hRg hbg hsnd] at hτD1
  have key2 : ∀ a b c : RDivisor S.idealSheaf.subscheme,
      ((1 : ℝ) • (a + b) + (-1 : ℝ) • (b - c)) = a + c := fun a b c => by module
  rw [key2, map_add, hΞpush] at hτD1
  have hKT : Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST)
      (formDivisor (S.idealSheaf.subschemeι ≫ sX) ρ) = formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ_T := by
    apply toRDivisor_injective_c
    rw [← transformDivisor_toRDivisor_c]
    exact (add_right_cancel hτD1).symm
  haveI : LocallyOfFiniteType (S.idealSheaf.subschemeι ≫ sX) := hSv.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (T.idealSheaf.subschemeι ≫ sY) := hTv.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (f ≫ S.idealSheaf.subschemeι ≫ sX) := hRf.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (g ≫ T.idealSheaf.subschemeι ≫ sY) := hRg.1.toLocallyOfFiniteType
  have hdimS : topologicalKrullDim S.idealSheaf.subscheme = n := hKS.topologicalKrullDim_eq
  have hdimT : topologicalKrullDim T.idealSheaf.subscheme = n :=
    (MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective
      (T.idealSheaf.subschemeι ≫ sY) g hbijg).symm.trans
    ((MMP.Mori.topologicalKrullDim_eq_of_functionFieldMap_bijective
      (S.idealSheaf.subschemeι ≫ sX) f hbijf).trans hdimS)
  obtain ⟨χ, hχ⟩ := MMP.Spreading.CanonExist.linearlyEquivalent_topFormDivisor hSv hdimS
    hAR.ne_zero_fst hKS
  have hKSdecomp : K_S = formDivisor (S.idealSheaf.subschemeι ≫ sX) ρ - principalDivisor χ := by
    rw [← hχ]; abel
  have hex : ∀ ψ0 : (RationalFunctions R.idealSheaf.subscheme)ˣ,
      ∃ χT : (RationalFunctions T.idealSheaf.subscheme)ˣ,
        Units.map ((rationalFunctionsEquivFunctionField R.idealSheaf.subscheme).symm.toRingHom.comp
          ((functionFieldMap g).comp
            (rationalFunctionsEquivFunctionField T.idealSheaf.subscheme).toRingHom)).toMonoidHom
          χT = ψ0 := by
    intro ψ0
    obtain ⟨y, hy⟩ := hbijg.2 (rationalFunctionsEquivFunctionField R.idealSheaf.subscheme
      (ψ0 : RationalFunctions R.idealSheaf.subscheme))
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact ((Units.isUnit ψ0).map
        (rationalFunctionsEquivFunctionField R.idealSheaf.subscheme)).ne_zero hy.symm
    refine ⟨Units.map (rationalFunctionsEquivFunctionField
      T.idealSheaf.subscheme).symm.toRingHom.toMonoidHom (Units.mk0 y hy0), ?_⟩
    ext1
    simp [hy]
  obtain ⟨χT, hχT⟩ := hex (Units.map ((rationalFunctionsEquivFunctionField
    R.idealSheaf.subscheme).symm.toRingHom.comp ((functionFieldMap f).comp
      (rationalFunctionsEquivFunctionField S.idealSheaf.subscheme).toRingHom)).toMonoidHom χ)
  have hpbf := isRCartierPullback_of_isPullback_c
    (Divisor.isCartier_principalDivisor χ)
    (Divisor.isPullback_principalDivisor_functionFieldMap f χ)
  have hpbg := isRCartierPullback_of_isPullback_c
    (Divisor.isCartier_principalDivisor χT)
    (Divisor.isPullback_principalDivisor_functionFieldMap g χT)
  rw [hχT] at hpbg
  have hτP : Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST)
      (Divisor.toRDivisor (principalDivisor χ)) = Divisor.toRDivisor (principalDivisor χT) :=
    (RationalMap.IsBirationalContractionOver.transformDivisor_of_isRCartierPullback
      hSv hTv hτ hCRτ hpbf).symm.trans
      (MMP.Flips.transformDivisor_of_isRCartierPullback hTv hRg hbg hpbg)
  have hKSτ : Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST) K_S =
      formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ_T - principalDivisor χT := by
    apply toRDivisor_injective_c
    rw [← transformDivisor_toRDivisor_c, hKSdecomp, map_sub, map_sub, map_sub,
      transformDivisor_toRDivisor_c, hKT, hτP]
  have hcanT : Divisor.IsCanonicalDivisor (T.idealSheaf.subschemeι ≫ sY) n
      (Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST) K_S) := by
    rw [hKSτ]
    exact (MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor hTv hdimT
      hAR.ne_zero_snd).of_linearlyEquivalent ⟨χT⁻¹, by rw [MMP.Mori.principalDivisor_inv]; abel⟩
  refine ⟨hcanT, ?_⟩
  haveI := h.isProjectiveVariety_base
  haveI : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hUv : AlgebraicGeometry.IsVariety ℂ sU :=
    ((isQuasiProjectiveVariety_iff ℂ sU).1 inferInstance).1
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  have hSq : Mori.IsQuasiProjectiveVariety ℂ (S.idealSheaf.subschemeι ≫ sX) := by
    refine (isQuasiProjectiveVariety_iff ℂ _).2 ⟨hSv.1, ?_⟩
    have := IsQuasiProjective.comp (S.idealSheaf.subschemeι ≫ π) sU
      (isQuasiProjective_of_isProjective hτ.isGrothendieckProjective)
      ((isQuasiProjectiveVariety_iff ℂ sU).1 inferInstance).2
    rwa [Category.assoc, h.comp_eq] at this
  have hTq : Mori.IsQuasiProjectiveVariety ℂ (T.idealSheaf.subschemeι ≫ sY) := by
    refine (isQuasiProjectiveVariety_iff ℂ _).2 ⟨hTv.1, ?_⟩
    have := IsQuasiProjective.comp (T.idealSheaf.subschemeι ≫ πY) sU
      (isQuasiProjective_of_isProjective hτ.isGrothendieckProjective_target)
      ((isQuasiProjectiveVariety_iff ℂ sU).1 inferInstance).2
    rwa [Category.assoc, h.comp_eq_target] at this
  have hklt := (isKawamataLogTerminal_liftDivisor h hS hST hΘ hterm hτ hΨ).2 K_S hKS
  have hlc : IsLogCanonical (S.idealSheaf.subschemeι ≫ sX) n K_S
      (RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ) :=
    ⟨hklt.1, hklt.2.1, hklt.2.2.1, fun F hF a ha => by
      have := hklt.2.2.2 F hF _ ⟨a, ha, rfl⟩
      linarith⟩
  haveI : QuasiCompact sY :=
    h.isWeakLogCanonicalModel.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
  haveI : IsSeparated sY := hYv.1.toIsSeparated
  haveI : QuasiCompact (T.idealSheaf.subschemeι ≫ sY) := hTv.1.toQuasiCompact
  have hnef0 := h.isWeakLogCanonicalModel.isRelativelyNef
  have hKY := isCanonicalDivisor_transformDivisor_c hX hYv hφ hCR
    h.isWeakLogCanonicalModel.isLogCanonical.2.1
  have hgenT : T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme) =
      T.genericPoint := map_genericPoint_eq_of_range_c _ T hjT
  obtain ⟨σ', ρ', hσ', hρ', hres'⟩ :=
    exists_isTopFormResidue sY T.idealSheaf.subschemeι T hgenT hdimY
  obtain ⟨χY, hχY⟩ := MMP.Spreading.CanonExist.linearlyEquivalent_topFormDivisor hYv hdimY
    hσ' hKY
  have hcCY : IsCartierCombination (Divisor.toRDivisor (formDivisor sY σ') + Finsupp.single T 1 +
      (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1)) :=
    MMP.Fourfold.IsQFactorial.isCartierCombination h.isQFactorial_target _
  have hres := hΨ.2 σ' ρ' hσ' hρ' hres' hcCY
  have hD'eq : Divisor.toRDivisor (formDivisor sY σ') + Mori.RationalMap.transformDivisor φ Δ =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) +
        Divisor.toRDivisor (principalDivisor χY) := by
    have : formDivisor sY σ' = Mori.RationalMap.transformDivisor φ K + principalDivisor χY := by
      rw [← hχY]; abel
    rw [this, map_add, map_add, transformDivisor_toRDivisor_c]
    abel
  have hrleD : RDivisor.RLinearlyEquivalentOver πY
      (Divisor.toRDivisor (formDivisor sY σ') + Mori.RationalMap.transformDivisor φ Δ)
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) :=
    ⟨1, 0, fun _ => 1, fun _ => χY, Fin.elim0, Fin.elim0, fun j => j.elim0, by
      rw [hD'eq]; simp⟩
  have hnefD' := isRelativelyNef_of_rle_c hrleD hnef0
  have hpbT : IsRCartierPullback T.idealSheaf.subschemeι
      (Divisor.toRDivisor (formDivisor sY σ') + Mori.RationalMap.transformDivisor φ Δ)
      (Ψ + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ')) := by
    obtain ⟨m, r, L, L', hLc, -, hDe, hpb, hGe⟩ := hres
    have e : Divisor.toRDivisor (formDivisor sY σ') + Finsupp.single T 1 +
        (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1) =
        Divisor.toRDivisor (formDivisor sY σ') + Mori.RationalMap.transformDivisor φ Δ := by abel
    rw [e] at hDe
    exact ⟨m, r, L, L', hLc, hDe, hpb, hGe⟩
  have hnefT0 : IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sY)
      (T.idealSheaf.subschemeι ≫ πY)
      (Ψ + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ')) :=
    IsRCartierPullback.isRelativelyNef_of_isRelativelyNef rfl rfl hpbT hnefD'
  obtain ⟨χ2, hχ2⟩ := MMP.Spreading.CanonExist.linearlyEquivalent_topFormDivisor hTv hdimT
    hρ' hcanT
  have hrleT : RDivisor.RLinearlyEquivalentOver (T.idealSheaf.subschemeι ≫ πY)
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST) K_S) +
        Ψ)
      (Ψ + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ')) :=
    ⟨1, 0, fun _ => -1, fun _ => χ2, Fin.elim0, Fin.elim0, fun j => j.elim0, by
      have : Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST) K_S =
          formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ' - principalDivisor χ2 := by
        rw [← hχ2]; abel
      rw [this, map_sub]
      simp only [Finset.univ_eq_empty, Fin.sum_univ_one, Finset.sum_empty, add_zero, neg_smul,
        one_smul]
      abel⟩
  have hnefD := isRelativelyNef_of_rle_c hrleT hnefT0
  have hτD : Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST)
      (Divisor.toRDivisor K_S + RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST) K_S) +
        Ψ := by
    rw [map_add, transformDivisor_toRDivisor_c, hΞpush]
  obtain ⟨pD, qD, hpD, hqD, hdiff⟩ := combine_pullbacks_c hfst hpΩ hsnd hpbf hpbg
    (D := Divisor.toRDivisor K_S +
      RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ)
    (E := Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST)
      (Divisor.toRDivisor K_S + RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ))
    (by rw [hKSdecomp, map_sub]; abel)
    (by rw [hτD, hKSτ, map_sub]; abel)
  have hnefτ : IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sY) (T.idealSheaf.subschemeι ≫ πY)
      (Mori.RationalMap.transformDivisor (RationalMap.inducedMap φ hST)
        (Divisor.toRDivisor K_S + RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ)) := by
    rw [hτD]; exact hnefD
  have hmain := RationalMap.IsBirationalContractionOver.isNonPositive_of_transformDivisor_nonneg
    hSv hSq hTv hTq hτ hCRτ hpD hqD hnefτ (by rw [hdiff]; exact hfM)
  exact ⟨hlc, hTq, hmain.1, hnefτ⟩

end MMP.BCHM.IsRestrictionSetting
