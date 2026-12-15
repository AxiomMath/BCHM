module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSetting
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair
public import MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.MorphismInCodimOne
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.NoncontractedStrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformLocalRing
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMapBirational
public import MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolutionNonExceptional
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSettingPlt
public import MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolutionExists
public import MMP.AlgebraicGeometry.Morphisms.Birational.IsOverComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.GenericStalkMap
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution

/-!
# The restricted map of a terminal restriction is a birational contraction

Let `(π, π_Y, Δ, φ)` be a restriction setting over `U` (`BCHM.IsRestrictionSetting`), with
`π : X ⟶ U`, `π_Y : Y ⟶ U`, `S = ⌊Δ⌋`, `T = φ_* S` and `Θ = (Δ - S)|_S`. If `(S, Θ)` is a
terminal log pair, then the induced map `φ_S : S ⤏ T` is a birational contraction over `U`: it is
birational, a map over `U`, a morphism in codimension one, and no prime divisor of `T` is
`φ_S⁻¹`-exceptional.

The proof passes through an adapted resolution `(W, p, q, …)` of the restriction setting, with
`R = p⁻¹_* S`, `f = p|_R` and `g = q|_R = φ_S ∘ f`. For a prime divisor `Q_T` of `T`, its strict
transform `Q = g⁻¹_* Q_T` is not `g`-exceptional; terminality of `(S, Θ)` forces `Q` not to be
`f`-exceptional either, so `P = f_* Q` is a prime divisor of `S` with `φ_S` defined at its generic
point and `(φ_S)_* P = Q_T`.

## Main results

* `BCHM.IsRestrictionSetting.isBirationalContractionOver_inducedMap`: the induced map
  `φ_S : S ⤏ T` is a birational contraction over `U`.

## Implementation notes

The varieties are schemes over `ℂ` in `Scheme.{0}`, as in
`BCHM.IsRestrictionSetting.isPurelyLogTerminal_transformDivisor`, which provides the normality of
`T` used in the proof. The prime divisors `S` and `T` are regarded as schemes through their reduced
closed subschemes `S.idealSheaf.subscheme` and `T.idealSheaf.subscheme`; over `U` they map by
`S.idealSheaf.subschemeι ≫ π` and `T.idealSheaf.subschemeι ≫ π_Y`, and `S` is a `ℂ`-scheme by
`S.idealSheaf.subschemeι ≫ sX`.

`S = ⌊Δ⌋` is the equality `Mori.DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1`, and
`T = φ_* S` is `Mori.RationalMap.transformPrimeDivisor φ S = some T`; this is the hypothesis from
which the induced map `BCHM.RationalMap.inducedMap` is built. The restriction `Θ = (Δ - S)|_S` is a
given divisor satisfying `Mori.RDivisor.IsRestriction` along the closed immersion
`S.idealSheaf.subschemeι`; such a restriction is unique. The normality of `S`, part of `(S, Θ)`
being a log pair and needed to form restrictions, is an instance argument; the remaining instances
on `S.idealSheaf.subscheme` (integral, locally Noetherian, quasi-compact) follow from those of `X`
and are supplied inside the hypotheses. `inducedMap` requires `Y` to be separated.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.Mori

/-- A closed immersion whose image is a prime divisor sends the generic point to that of the
divisor. -/
private theorem map_genericPoint_eq_of_range_a {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral S] (j : S ⟶ X) (P : PrimeDivisor X)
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

/-- **The strict transform has the same function field.** Let `f : Y ⟶ X` be a birational
morphism of normal varieties, `P` a prime divisor of `X` with strict transform `Q`, and
`g : T ⟶ S` a dominant morphism of integral schemes lying over `f`, where `S` and `T` embed by
closed immersions with generic points mapping to those of `P` and `Q`. Then `g^* : k(S) → k(T)`
is bijective. -/
private theorem functionFieldMap_bijective_of_strictTransform_a {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : PrimeDivisor X} {Q : PrimeDivisor Y}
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
private theorem isBirationalMorphism_of_functionFieldMap_bijective_a {X Y : Scheme.{u}}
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

/-- **The restriction of a proper birational morphism to a strict transform.** Let `f : Y ⟶ X`
be a proper birational morphism of normal varieties, `P` a prime divisor of `X` with strict
transform `Q = f⁻¹_* P`, and `g : T ⟶ S` a dominant morphism between the reduced prime divisors
`T = Q`, `S = P` lying over `f`. Then `g` is a proper birational morphism of normal varieties. -/
private theorem restrict_strictTransform_props_a {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : PrimeDivisor X} {Q : PrimeDivisor Y}
    (hQ : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) P = some Q)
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
  have hηS : jS (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range_a jS P hjS
  have hηT : jT (genericPoint T) = Q.genericPoint := map_genericPoint_eq_of_range_a jT Q hjT
  have hbijg : Function.Bijective (functionFieldMap g) :=
    functionFieldMap_bijective_of_strictTransform_a hX hY hf hP' hηS hηT hg
  haveI : LocallyOfFiniteType (g ≫ jS ≫ sX) := hT.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g (jS ≫ sX)
  exact ⟨hS, hT, inferInstance, isBirationalMorphism_of_functionFieldMap_bijective_a g hbijg,
    hbijg⟩

/-- If `h : X ⤏ W` sends the prime divisor `P` to `P'`, then `q ∘ h` sends `P` where the
morphism `q` sends `P'`. -/
private theorem transformPrimeDivisor_compHom_a {X W Y : Scheme.{u}} [IsReduced X] [IsReduced W]
    [IsSeparated (W ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)] {h : X.RationalMap W}
    {P : PrimeDivisor X} {P' : PrimeDivisor W}
    (hP : RationalMap.transformPrimeDivisor h P = some P') (q : W ⟶ Y) :
    RationalMap.transformPrimeDivisor (h.compHom q) P =
      RationalMap.transformPrimeDivisor (X := W) q.toRationalMap P' := by
  obtain ⟨hdef, -⟩ := RationalMap.transformPrimeDivisor_eq_some_iff.mp hP
  obtain ⟨g', hg'P, hg'⟩ := RationalMap.definedAt_iff.mp hdef
  have hη := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hP g' hg' hg'P
  have hrep : (g'.compHom q).toRationalMap = h.compHom q := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg']
  refine Option.ext fun F => ?_
  rw [MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff]
  constructor
  · intro h1
    have h2 := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some h1 (g'.compHom q) hrep
      hg'P
    rw [h2, hη]
    rfl
  · intro h1
    refine MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (g'.compHom q) hrep hg'P ?_
    rw [← h1, hη]
    rfl

end MMP.Mori

namespace MMP.BCHM.IsRestrictionSetting

open MMP.Mori

/-- **The restricted map of a terminal restriction is a birational contraction.** Let
`(π, π_Y, Δ, φ)` be a restriction setting over `U` with `S = ⌊Δ⌋`, `T = φ_* S` and
`Θ = (Δ - S)|_S`, such that `(S, Θ)` is a terminal log pair. Then the induced map
`φ_S : S ⤏ T` is a birational contraction over `U`. -/
@[mmp "lem_bsl_terminal_negative_a"]
public theorem isBirationalContractionOver_inducedMap
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated] {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {φ : X.RationalMap Y} (h : IsRestrictionSetting sX sY sU π πY n K Δ φ)
    {S : Mori.PrimeDivisor X} (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1)
    {T : Mori.PrimeDivisor Y} (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    [IsNormal S.idealSheaf.subscheme] {Θ : RDivisor S.idealSheaf.subscheme}
    (hΘ : haveI : IsLocallyNoetherian S.idealSheaf.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian (S.idealSheaf.subschemeι ≫ sX)
      RDivisor.IsRestriction S.idealSheaf.subschemeι S (Δ - Finsupp.single S 1) Θ)
    (hterm : haveI := S.integral
      haveI : IsLocallyNoetherian S.idealSheaf.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian (S.idealSheaf.subschemeι ≫ sX)
      haveI : CompactSpace S.idealSheaf.subscheme :=
        S.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
      IsTerminalPair (S.idealSheaf.subschemeι ≫ sX) Θ) :
    RationalMap.IsBirationalContractionOver (S.idealSheaf.subschemeι ≫ π)
      (T.idealSheaf.subschemeι ≫ πY) (RationalMap.inducedMap φ hST) := by
  classical
  have hK := h.isWeakLogCanonicalModel.isLogCanonical.2.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exfalso
      have h0 : topologicalKrullDim X = ((0 : ℕ) : WithBot ℕ∞) := hK.topologicalKrullDim_eq
      have hdim : topologicalKrullDim X = Order.krullDim X :=
        Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints
      have h1 := Order.coheight_le_krullDim S.genericPoint
      rw [S.coheight_genericPoint, ← hdim, h0] at h1
      norm_num at h1
    · exact ⟨m, rfl⟩
  have hX : IsNormalVariety ℂ sX := h.isLogSmooth.isLogPair.isNormalVariety
  have hYv : IsNormalVariety ℂ sY :=
    ⟨h.isWeakLogCanonicalModel.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  have hφ := h.isWeakLogCanonicalModel.isNonPositive.isBirationalContractionOver
  haveI hTn : IsNormal T.idealSheaf.subscheme := by
    obtain ⟨T', hT', -, -, hTn⟩ := isPurelyLogTerminal_transformDivisor h hS
    have hTT : T' = T := Option.some.inj (hT'.symm.trans hST)
    subst hTT
    exact hTn
  obtain ⟨W, p, q, R, f, g, Θ_R, Ψ_R, σ, ρ, ρ_T, hA⟩ := exists_isAdaptedResolution h hS hST
  have hCR := hA.isCommonResolution
  have hW : IsNormalVariety ℂ (p ≫ sX) := hCR.isNormalVariety
  haveI : IsProper p := hCR.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hCR.isGrothendieckProjective_snd.isProper
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hCR.comp_eq_comp]; exact hW
  haveI : IsDominant f := hA.isDominant_fst
  haveI : IsDominant g := hA.isDominant_snd
  haveI : LocallyOfFiniteType (p ≫ sX) := hW.1.toLocallyOfFiniteType
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsNormal W := hW.2
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
  haveI : CompactSpace W := by
    haveI := hW.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sY)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsLocallyNoetherian R.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (R.idealSheaf.subschemeι ≫ p ≫ sX)
  haveI : CompactSpace R.idealSheaf.subscheme :=
    R.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsNormal R.idealSheaf.subscheme :=
    haveI := hA.smooth_subscheme
    isNormal_of_smooth_over_field (R.idealSheaf.subschemeι ≫ p ≫ sX)
  haveI : IsLocallyNoetherian S.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (S.idealSheaf.subschemeι ≫ sX)
  haveI : CompactSpace S.idealSheaf.subscheme :=
    S.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  have hjS : Set.range S.idealSheaf.subschemeι.base = (S.support : Set X) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hjT : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hjRW : Set.range R.idealSheaf.subschemeι.base = (R.support : Set W) :=
    Scheme.IdealSheafData.range_subschemeι _
  obtain ⟨hSv, hRf, hpf, hbf, hbijf⟩ := restrict_strictTransform_props_a hX hW
    hCR.isBirationalMorphism_fst hA.transformPrimeDivisor_inverse_fst hjS hjRW hA.comp_fst
  obtain ⟨hTv, hRg, hpg, hbg, hbijg⟩ := restrict_strictTransform_props_a hYv hWq
    hCR.isBirationalMorphism_snd hA.transformPrimeDivisor_inverse_snd hjT hjRW hA.comp_snd
  haveI hUsep0 : IsSeparated (U ↘ ⊤_ Scheme) := by
    haveI := h.isNormalVariety_base.1.toIsSeparated
    rw [show (U ↘ ⊤_ Scheme) = sU ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : U.IsSeparated := ⟨hUsep0⟩
  have hπS : IsGrothendieckProjective (S.idealSheaf.subschemeι ≫ π) :=
    Stacks.QuasiProjectiveCompactification.isProjective_comp_of_isClosedImmersion _ _
      inferInstance h.isGrothendieckProjective
  have hπT : IsGrothendieckProjective (T.idealSheaf.subschemeι ≫ πY) :=
    Stacks.QuasiProjectiveCompactification.isProjective_comp_of_isClosedImmersion _ _
      inferInstance hφ.isGrothendieckProjective_target
  have hφk : MMP.Flips.RationalMap.IsOver sX sY φ := by
    have := hφ.isOver.comp_right sU
    rwa [h.comp_eq, h.comp_eq_target] at this
  haveI : IsDominant p := hCR.isBirationalMorphism_fst.isDominant
  have hpπ : p ≫ π = q ≫ πY := by
    obtain ⟨h', hinv, hcomp⟩ := hCR.exists_isInverse_compHom
    exact Helpers_lem_voc_sections_non_positive.comp_eq_comp_of_isOver φ p q h' hinv hcomp
      hφ.isOver
  have hgm : g ≫ T.idealSheaf.subschemeι ≫ πY = f ≫ S.idealSheaf.subschemeι ≫ π := by
    rw [← Category.assoc, hA.comp_snd, Category.assoc, ← hpπ, ← Category.assoc,
      ← hA.comp_fst, Category.assoc]
  have hover : MMP.Flips.RationalMap.IsOver (S.idealSheaf.subschemeι ≫ π)
      (T.idealSheaf.subschemeι ≫ πY) (RationalMap.inducedMap φ hST) := by
    refine MMP.Flips.RationalMap.IsOver.of_toRationalMap_comp hbf ?_
    unfold MMP.Flips.RationalMap.IsOver
    have hc := hA.comp_inducedMap
    rw [hc, ← hgm]
    exact (Scheme.RationalMap.compHom_toRationalMap g.toPartialMap _).symm
  haveI : IsIntegral S.idealSheaf.subscheme := inferInstance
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
      have := congrArg Scheme.RationalMap.fromFunctionField hA.comp_inducedMap
      rwa [Scheme.RationalMap.fromFunctionField_toRationalMap_comp,
        Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at this
    have e2 := Helpers_lem_voc_sections_non_positive.specMap_comp_fromFunctionField_of_isInverse'
      hbf.isInverse_inverse (functionFieldMap f)
      ((functionFieldMap_fromSpecStalk f).trans
        (Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom' f).symm)
    rw [e1, ← Category.assoc, e2]
  refine ⟨hπS, hπT, (RationalMap.isBirational_inducedMap hX.1 hYv hφ.isBirational hφk hST).1,
    hover, RationalMap.isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective hSv hπT hover,
    fun F hF => ?_⟩
  obtain ⟨Q, hQ, -⟩ := existsUnique_transformPrimeDivisor_eq_some hTv hRg.1 hbg F
  have hne : Mori.RationalMap.transformPrimeDivisor g.toRationalMap Q ≠ none := by
    rw [hQ]; exact Option.some_ne_none _
  obtain ⟨P, hfP⟩ := Option.ne_none_iff_exists'.mp
    (IsAdaptedResolution.transformPrimeDivisor_ne_none_of_transformPrimeDivisor_ne_none h hΘ hterm
      hA Q hne)
  have hinvP := Flips.transformPrimeDivisor_inverse_eq_some_of_transformPrimeDivisor_eq_some hSv
    hRf.1 hbf hfP
  haveI : IsSeparated (R.idealSheaf.subscheme ↘ ⊤_ Scheme) := by
    haveI := hRg.1.toIsSeparated
    rw [show (R.idealSheaf.subscheme ↘ ⊤_ Scheme) =
      (g ≫ T.idealSheaf.subschemeι ≫ sY) ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (T.idealSheaf.subscheme ↘ ⊤_ Scheme) := by
    haveI := hTv.1.toIsSeparated
    rw [show (T.idealSheaf.subscheme ↘ ⊤_ Scheme) =
      (T.idealSheaf.subschemeι ≫ sY) ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  refine hF P ?_
  rw [hind, transformPrimeDivisor_compHom_a hinvP g, hQ]

end MMP.BCHM.IsRestrictionSetting
