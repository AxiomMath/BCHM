module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Termination.InducedMap
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSetting
public import MMP.AlgebraicGeometry.MMP.Termination.LiftDivisor
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolutionNonExceptional
public import MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolutionExists
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelFromLogResolution
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentAdditive
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionEffective
public import MMP.AlgebraicGeometry.Divisor.Restriction.StrictTransformPullback
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentChoiceFree
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentEffective
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver

/-!
# Bounds on the divisor `Ξ` of a restriction setting

Let `(π, π_Y, Δ, φ)` be a restriction setting over `U`, with `π : X ⟶ U`, `π_Y : Y ⟶ U`,
`S = ⌊Δ⌋`, `T = φ_* S`, `Γ = φ_* Δ` and `Θ = (Δ - S)|_S`. Suppose that `T` is normal and that the
induced map `τ = φ_S : S ⤏ T` is a birational contraction over `U`, and put
`Ψ = Diff_T(Γ - T)`. If `A ≥ 0` is an `ℝ`-divisor on `X` which is nef over `U` with
`Δ - S - A ≥ 0`, then `A|_S ≤ Ξ(τ, Θ, Ψ) ≤ Θ`.

The upper bound compares `Θ` and `Ψ` on a common resolution adapted to `S`, where the
restriction of the crepant boundary of `Δ` dominates that of `Γ`. The lower bound comes from the
negativity lemma applied to `q^*(φ_* A) - p^*A`, which gives `(φ_* A)|_T ≥ τ_*(A|_S)`, together
with `Ψ = Diff_T(φ_*(Δ - S - A)) + (φ_* A)|_T ≥ (φ_* A)|_T`.

## Main results

* `BCHM.IsRestrictionSetting.le_liftDivisor_and_liftDivisor_le`: in a restriction setting with
  `T` normal and `τ` a birational contraction over `U`, `A|_S ≤ Ξ(τ, Θ, Ψ) ≤ Θ`.

## Implementation notes

The varieties are schemes over `ℂ` in `Scheme.{0}`, as in [BCHM]. The dimension of `X` is written
`n + 1`, so that the different on `T` is computed with forms of degree `n + 1` on `Y` and `n` on
`T`. The prime divisors `S` and `T` are regarded as schemes through their reduced closed subscheme
structures, with inclusions `j_S`, `j_T`, and lie over `U` through `j_S ≫ π` and `j_T ≫ π_Y`. The
condition `⌊Δ⌋ = S` is `Mori.DivisorWithCoeffs.roundDown Δ = S`, and `T = φ_* S` is
`Mori.RationalMap.transformPrimeDivisor φ S = some T`.

The divisors `Θ = (Δ - S)|_S`, `A|_S` and `Ψ = Diff_T(Γ - T)` enter through the predicates
`Mori.RDivisor.IsRestriction` and `Mori.RDivisor.IsFormIndependentDifferent`, which determine them
uniquely. The normality of `S` is an instance argument: it is needed to speak of restrictions to
`S`, and holds since `S` is a component of the simple normal crossings divisor `Supp Δ`. The
separatedness of `Y`, needed to form the induced map, holds since `Y` is quasi-projective.

The coefficient function defining `Ξ` has finite support: the push-forward of prime divisors by
the induced map is injective on the prime divisors that are not contracted, because on an
adapted resolution a prime divisor of `T` has a unique strict transform in `R`, which in turn
has a unique image in `S`. The proof uses an adapted resolution `(W, p, q)` with `R = p⁻¹_* S`,
`f = p|_R` and `g = q|_R`: the coefficients of `Θ = f_* Θ_R` and `Ψ = g_* Ψ_R` at corresponding
prime divisors are compared through `Ψ_R ≤ Θ_R`, and the negativity lemma for
`q^*(φ_* A) - p^*A` is restricted to `R`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.Mori

/-- A closed immersion from a normal integral scheme into a normal variety is a normal variety. -/
private theorem isNormalVariety_comp_of_isClosedImmersion_tb {k : Type u} [Field k]
    {X S : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {j : S ⟶ X}
    [IsClosedImmersion j] [IsIntegral S] [IsNormal S] : IsNormalVariety k (j ≫ sX) := by
  haveI := hX.1.toIsSeparated
  haveI := hX.1.toLocallyOfFiniteType
  haveI := hX.1.toQuasiCompact
  exact ⟨(isVariety_iff k (j ≫ sX)).mpr ⟨inferInstance, inferInstance, inferInstance,
    inferInstance⟩, inferInstance⟩

/-- A closed immersion whose image is a prime divisor sends the generic point to that of the
divisor. -/
private theorem map_genericPoint_eq_of_range_tb {X S : Scheme.{u}} [IsLocallyNoetherian X]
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

private theorem algebraMap_generic_apply_tb {S : Scheme.{u}} [IsIntegral S]
    (b : S.presheaf.stalk (genericPoint S)) :
    (@algebraMap (S.presheaf.stalk (genericPoint S)) S.functionField _ _
      (stalkFunctionFieldAlgebra (X := S) (genericPoint S))) b = b := by
  change (S.presheaf.stalkSpecializes _).hom b = b
  simp

private theorem functionFieldMap_algebraMap_stalkSpecializes_tb {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : Y ⟶ X) [IsDominant f] {x : X} {y : Y}
    (hsp : f y ⤳ x) (r : X.presheaf.stalk x) :
    functionFieldMap f (algebraMap _ X.functionField r) =
      algebraMap _ Y.functionField
        ((f.stalkMap y).hom ((X.presheaf.stalkSpecializes hsp).hom r)) := by
  rw [← functionFieldMap_algebraMap_stalk, algebraMap_stalkSpecializes]

private theorem functionFieldMap_stalkMap_comp_tb {X S T : Scheme.{u}} [IsIntegral S]
    [IsIntegral T] (g : T ⟶ S) [IsDominant g] (jS : S ⟶ X)
    (hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S))
    (a : X.presheaf.stalk (jS (genericPoint S))) :
    functionFieldMap g ((jS.stalkMap (genericPoint S)).hom a) =
      ((g ≫ jS).stalkMap (genericPoint T)).hom ((X.presheaf.stalkSpecializes hs).hom a) := by
  have hx : g (genericPoint T) ⤳ genericPoint S := by rw [map_genericPoint_of_isDominant g]
  have h1 := functionFieldMap_algebraMap_stalkSpecializes_tb g hx
    ((jS.stalkMap (genericPoint S)).hom a)
  rw [algebraMap_generic_apply_tb, algebraMap_generic_apply_tb] at h1
  have h2 := Scheme.Hom.stalkSpecializes_stalkMap jS (g (genericPoint T)) (genericPoint S) hx
  rw [h1, Scheme.Hom.stalkMap_comp]
  have h3 := congrArg (fun m => m.hom a) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  change _ = (g.stalkMap (genericPoint T)).hom ((jS.stalkMap (g (genericPoint T))).hom _)
  rw [← h3]
  rfl

private theorem stalkMap_stalkSpecializes_congr_tb {T X : Scheme.{u}} {m m' : T ⟶ X} (hm : m = m')
    (t : T) {z : X} (h1 : m t ⤳ z) (h2 : m' t ⤳ z) (a : X.presheaf.stalk z) :
    (m.stalkMap t).hom ((X.presheaf.stalkSpecializes h1).hom a) =
      (m'.stalkMap t).hom ((X.presheaf.stalkSpecializes h2).hom a) := by
  subst hm; rfl

/-- The strict transform of a prime divisor has the same function field. -/
private theorem functionFieldMap_bijective_of_strictTransform_tb {k : Type u} [Field k]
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
    rw [functionFieldMap_stalkMap_comp_tb g jS hs a,
      stalkMap_stalkSpecializes_congr_tb hg _ hs hsp a, Scheme.Hom.stalkMap_comp]
    rfl
  refine ⟨(functionFieldMap g).injective, fun b => ?_⟩
  obtain ⟨y, hy⟩ := jT.stalkMap_surjective (genericPoint T) b
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso φ).2 y
  exact ⟨(jS.stalkMap (genericPoint S)).hom a, by rw [hKs, ha, hy]⟩

/-- A dominant morphism of integral schemes, locally of finite type, inducing a bijection of
function fields is a birational morphism. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective_tb {X Y : Scheme.{u}}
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
private theorem coeff_eq_zero_of_isRestriction_tb {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

/-- **The restriction of a proper birational morphism to a strict transform.** Let `f : Y ⟶ X`
be a proper birational morphism of normal varieties, `P` a prime divisor of `X` with strict
transform `Q = f⁻¹_* P`, and `g : T ⟶ S` a dominant morphism between the reduced prime divisors
`T = Q`, `S = P` lying over `f`. Then `g` is a proper birational morphism of normal varieties. -/
private theorem restrict_strictTransform_props_tb {k : Type u} [Field k]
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
  have hS : IsNormalVariety k (jS ≫ sX) := isNormalVariety_comp_of_isClosedImmersion_tb hX
  have hcomp : g ≫ jS ≫ sX = jT ≫ f ≫ sX := by
    rw [← Category.assoc, hg, Category.assoc]
  have hT : IsNormalVariety k (g ≫ jS ≫ sX) := by
    rw [hcomp]; exact isNormalVariety_comp_of_isClosedImmersion_tb hY
  haveI : IsProper g := by
    haveI : IsProper (g ≫ jS) := by rw [hg]; infer_instance
    exact IsProper.of_comp g jS
  have hP' : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) =
      Finsupp.single Q 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hQ 1
  have hηS : jS (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range_tb jS P hjS
  have hηT : jT (genericPoint T) = Q.genericPoint := map_genericPoint_eq_of_range_tb jT Q hjT
  have hbijg : Function.Bijective (functionFieldMap g) :=
    functionFieldMap_bijective_of_strictTransform_tb hX hY hf hP' hηS hηT hg
  haveI : LocallyOfFiniteType (g ≫ jS ≫ sX) := hT.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g (jS ≫ sX)
  exact ⟨hS, hT, inferInstance, isBirationalMorphism_of_functionFieldMap_bijective_tb g hbijg,
    hbijg⟩

/-- The coefficient of the birational transform of a divisor along the transform of a prime
divisor `Q` under a proper birational morphism of normal varieties is the coefficient along `Q`. -/
private theorem coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some_tb {k : Type u}
    [Field k]
    {T R : Scheme.{u}} [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian R] [IsNormal R]
    {sT : T ⟶ Spec (.of k)} (hT : IsNormalVariety k sT) {g : R ⟶ T}
    [IsProper g] (hR : IsNormalVariety k (g ≫ sT)) (hg : IsBirationalMorphism g)
    {Q : PrimeDivisor R} {QT : PrimeDivisor T}
    (h : RationalMap.transformPrimeDivisor g.toRationalMap Q = some QT) (D : RDivisor R) :
    (RationalMap.transformDivisor g.toRationalMap D).coeff QT = D.coeff Q := by
  obtain ⟨E, -, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hT hR hg QT
  have hEQ : E = Q := by
    have h1 := htr (R := ℝ) (Finsupp.single Q 1)
    rw [RationalMap.transformDivisor_single_of_eq_some h] at h1
    by_contra hne
    simp [Finsupp.single_apply, hne] at h1
  subst hEQ
  exact htr D

open MMP.Flips in
/-- If `ψ : X ⤏ W` is defined at the generic point of a prime divisor `P` of `X`, and a prime
divisor `G` of `Z` lies over `P` for a dominant morphism `f : Z ⟶ X`, then `f.comp ψ` is defined at
the generic point of `G`, with representatives taking the same value there. -/
private theorem exists_partialMaps_comp_tb {X Z W : Scheme.{u}} [IsIntegral Z] [IsIntegral X]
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

open MMP.Flips in
/-- **The transform of a prime divisor through `f.comp ψ`.** If `f : Z ⟶ X` is dominant, `G` lies
over `P`, and `ψ` is defined at the generic point of `P`, then `P` and `G` have the same transform
under `ψ` and `f.comp ψ`. -/
private theorem transformPrimeDivisor_comp_eq_tb {X Z W : Scheme.{u}} [IsIntegral Z]
    [IsIntegral X]
    [Nonempty W] [IsSeparated (W ↘ ⊤_ Scheme)] {f : Z ⟶ X} [IsDominant f] {ψ : X.RationalMap W}
    {G : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (hGP : f G.genericPoint = P.genericPoint) (hP : Mori.RationalMap.DefinedAt ψ P.genericPoint) :
    Mori.RationalMap.transformPrimeDivisor (X := Z) (f.toRationalMap.comp ψ) G =
      Mori.RationalMap.transformPrimeDivisor ψ P := by
  obtain ⟨g', g'', hP', hG', hg', hg'', hval⟩ := exists_partialMaps_comp_tb hGP hP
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

open MMP.Flips in
/-- **The negativity lemma, in the form used on a common resolution.** Let `g : V ⟶ X` be a proper
birational morphism of normal varieties, `s : V ⟶ W` a proper morphism over a base `U`, `D` an
`ℝ`-Cartier divisor on `X` and `M` an `ℝ`-Cartier divisor on `W` nef over `U`. If `gD = g^*D` and
`qD = s^*M` have `gD - qD` with nonnegative coefficients along the prime divisors not exceptional
over `X`, then `gD - qD` is effective. -/
private theorem isEffective_sub_of_isRelativelyNef_tb {X V W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sW : W ⟶ Spec (.of ℂ)} [IsLocallyNoetherian W] [IsNormal W]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian V] [IsNormal V]
    [IsSeparated sW] [LocallyOfFiniteType sW] [QuasiCompact sW]
    (hX : IsNormalVariety ℂ sX) {g : V ⟶ X} [IsProper g] (hV : IsNormalVariety ℂ (g ≫ sX))
    (hgb : IsBirationalMorphism g) {s : V ⟶ W} [IsProper s] (hs : s ≫ sW = g ≫ sX)
    {πX : X ⟶ U} {πW : W ⟶ U} (hcomm : g ≫ πX = s ≫ πW)
    {D : RDivisor X} (hD : IsCartierCombination D) {gD : RDivisor V}
    (hgD : IsRCartierPullback g D gD) {M : RDivisor W} (hM : IsRelativelyNef ℂ sW πW M)
    {qD : RDivisor V} (hqD : IsRCartierPullback s M qD)
    (hBG : ∀ G : Mori.PrimeDivisor V, ¬ IsExceptionalPrimeDivisor sX g G →
      0 ≤ (gD - qD).coeff G) :
    (gD - qD).IsEffective := by
  haveI : IsIntegral V := hV.1.toIsIntegral
  haveI : LocallyOfFiniteType (g ≫ sX) := hV.1.toLocallyOfFiniteType
  haveI : QuasiCompact (g ≫ sX) := hV.1.toQuasiCompact
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (g ≫ sX)
  haveI : QuasiCompact (s ≫ sW) := by rw [hs]; infer_instance
  have hV' : IsNormalVariety ℂ (s ≫ sW) := by rw [hs]; exact hV
  have hMnef : IsRelativelyNef ℂ (s ≫ sW) g qD :=
    MMP.Fourfold.isRelativelyNef_of_isRCartierPullback πX πW g s hcomm hM hqD
  have hqcc := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hqD).2
  have hgcc := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hgD).2
  have hBcc := Helpers_lem_bqp_exceptional_contracted.isCartierCombination_sub' hgcc hqcc
  refine isEffective_of_isNumericallyEquivalentOver_pullback ℂ sX (s ≫ sW) hX hV' g hs.symm hgb
    hD hgD hqcc hMnef hBcc hBG ?_
  rw [show qD + (gD - qD) = gD by abel]
  exact ⟨hgcc, hgcc, fun C _ _ r₁ L₁ x₁ _ r₂ L₂ x₂ e₁ e₂ =>
    (IsRIntersectionNumber.eq_and_linear ℂ (s ≫ sW) C).1 gD r₁ L₁ r₂ L₂ x₁ x₂ e₁ e₂⟩

/-- The coefficient function defining `Ξ` has finite support when `τ_*` is injective on the
prime divisors that are not contracted. -/
private theorem finite_support_liftCoeff_tb {S T : Scheme.{u}} (τ : S.RationalMap T)
    (Θ : RDivisor S) (Ψ : RDivisor T)
    (hinj : ∀ (Q₁ Q₂ : PrimeDivisor S) (P : PrimeDivisor T),
      RationalMap.transformPrimeDivisor τ Q₁ = some P →
      RationalMap.transformPrimeDivisor τ Q₂ = some P → Q₁ = Q₂) :
    (Function.support fun Q : PrimeDivisor S =>
      (RationalMap.transformPrimeDivisor τ Q).elim (Θ.coeff Q) Ψ.coeff).Finite := by
  classical
  refine Set.Finite.subset ((Θ.support.finite_toSet).union
    (Ψ.support.finite_toSet.biUnion fun P _ => ?_ :
      Set.Finite (⋃ P ∈ (Ψ.support : Set (PrimeDivisor T)),
        {Q : PrimeDivisor S | RationalMap.transformPrimeDivisor τ Q = some P}))) ?_
  · exact (show Set.Subsingleton {Q : PrimeDivisor S |
      RationalMap.transformPrimeDivisor τ Q = some P} from
      fun Q₁ h₁ Q₂ h₂ => hinj Q₁ Q₂ P h₁ h₂).finite
  · intro Q hQ
    rw [Function.mem_support] at hQ
    rcases h : RationalMap.transformPrimeDivisor τ Q with _ | P
    · left
      rw [h] at hQ
      simpa [DivisorWithCoeffs.coeff_apply] using hQ
    · right
      rw [h] at hQ
      simp only [Option.elim] at hQ
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      exact ⟨P, by simpa [DivisorWithCoeffs.coeff_apply] using hQ, h⟩

/-- The coefficients of `Ξ`. -/
private theorem coeff_liftDivisor_tb {S T : Scheme.{u}} (τ : S.RationalMap T)
    (Θ : RDivisor S) (Ψ : RDivisor T)
    (hinj : ∀ (Q₁ Q₂ : PrimeDivisor S) (P : PrimeDivisor T),
      RationalMap.transformPrimeDivisor τ Q₁ = some P →
      RationalMap.transformPrimeDivisor τ Q₂ = some P → Q₁ = Q₂) (Q : PrimeDivisor S) :
    (BCHM.RationalMap.liftDivisor τ Θ Ψ).coeff Q =
      (RationalMap.transformPrimeDivisor τ Q).elim (Θ.coeff Q) Ψ.coeff := by
  unfold BCHM.RationalMap.liftDivisor
  rw [dif_pos (finite_support_liftCoeff_tb τ Θ Ψ hinj)]
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.ofSupportFinite_coe]

/-- A dominant morphism of varieties inducing a bijection of function fields preserves the
dimension. -/
private theorem topologicalKrullDim_eq_of_functionFieldMap_bijective_tb {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (sX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    (hb : Function.Bijective (functionFieldMap f)) :
    topologicalKrullDim Y = topologicalKrullDim X := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (f ≫ sX)
  rw [← toENat_trdeg_functionField (sX := f ≫ sX), ← toENat_trdeg_functionField (sX := sX),
    trdeg_functionField_eq_of_bijective sX f hb]

/-- The different is unique. -/
private theorem isFormIndependentDifferent_unique_tb {k : Type u} [Field k] {X S : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]
    {j : S ⟶ X} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sX)]
    {P : PrimeDivisor X} (hP : Set.range j.base = (P.support : Set X)) {n : ℕ}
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
    (coeff_eq_zero_of_isRestriction_tb e1)
  exact add_right_cancel ((huniq _ e1).trans (huniq _ e2).symm)

end MMP.Mori

namespace MMP.BCHM.IsRestrictionSetting

open MMP.Mori

/-- **Bounds on `Ξ`.** Let `(π, π_Y, Δ, φ)` be a restriction setting over `U` with `X` of
dimension `n + 1`, `S = ⌊Δ⌋`, `T = φ_* S` normal, `Γ = φ_* Δ`, `Θ = (Δ - S)|_S`, and suppose
that the induced map `τ = φ_S : S ⤏ T` is a birational contraction over `U`. Let
`Ψ = Diff_T(Γ - T)`, and let `A ≥ 0` be an `ℝ`-divisor on `X`, nef over `U`, with
`Δ - S - A ≥ 0`. Then `A|_S ≤ Ξ(τ, Θ, Ψ) ≤ Θ`. -/
@[mmp "lem_bsl_terminal_negative_b"]
public theorem le_liftDivisor_and_liftDivisor_le
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : IsRestrictionSetting sX sY sU π πY (n + 1) K Δ φ) {S : Mori.PrimeDivisor X}
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single S 1) {T : Mori.PrimeDivisor Y}
    (hST : Mori.RationalMap.transformPrimeDivisor φ S = some T)
    [IsNormal S.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme]
    (hτ : RationalMap.IsBirationalContractionOver (S.idealSheaf.subschemeι ≫ π)
      (T.idealSheaf.subschemeι ≫ πY) (RationalMap.inducedMap φ hST))
    {Θ : RDivisor S.idealSheaf.subscheme}
    (hΘ : haveI := LocallyOfFiniteType.isLocallyNoetherian S.idealSheaf.subschemeι
      RDivisor.IsRestriction S.idealSheaf.subschemeι S (Δ - Finsupp.single S 1) Θ)
    {Ψ : RDivisor T.idealSheaf.subscheme}
    (hΨ : haveI := T.integral
      haveI := LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
      haveI : CompactSpace T.idealSheaf.subscheme :=
        T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
      RDivisor.IsFormIndependentDifferent sY T.idealSheaf.subschemeι T n
        (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1) Ψ)
    {A : RDivisor X} (hA : 0 ≤ A) (hAnef : Flips.IsRelativelyNef ℂ sX π A)
    (hAΔ : 0 ≤ Δ - Finsupp.single S 1 - A)
    {C : RDivisor S.idealSheaf.subscheme}
    (hC : haveI := LocallyOfFiniteType.isLocallyNoetherian S.idealSheaf.subschemeι
      RDivisor.IsRestriction S.idealSheaf.subschemeι S A C) :
    C ≤ RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ ∧
      RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ ≤ Θ := by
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
  haveI : IsLocallyNoetherian S.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (S.idealSheaf.subschemeι ≫ sX)
  haveI : CompactSpace S.idealSheaf.subscheme :=
    S.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sY)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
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
  obtain ⟨hSv, hRf, hpf, hbf, hbijf⟩ := restrict_strictTransform_props_tb hX hW
    hCR.isBirationalMorphism_fst hAR.transformPrimeDivisor_inverse_fst hjS hjR hAR.comp_fst
  obtain ⟨hTv, hRg, hpg, hbg, hbijg⟩ := restrict_strictTransform_props_tb hYv hWq
    hCR.isBirationalMorphism_snd hAR.transformPrimeDivisor_inverse_snd hjT hjR hAR.comp_snd
  haveI : IsDominant p := hCR.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hCR.isBirationalMorphism_snd.isDominant
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : IsProper f := hpf
  haveI : IsProper g := hpg
  have hn1 : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    have := hAR.topologicalKrullDim_eq
    push_cast
    exact this
  have hdimW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective_tb sX p
      hCR.isBirationalMorphism_fst.functionFieldMap_bijective).trans hn1
  have hdimY : topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective_tb sY q
      hCR.isBirationalMorphism_snd.functionFieldMap_bijective).symm.trans hdimW
  have hbd := h.isWeakLogCanonicalModel.isLogCanonical.1.isBoundary
  have hΔ0 : 0 ≤ Δ := DivisorWithCoeffs.isEffective_iff_nonneg.mp fun P => (hbd P).1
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
  have hAS : A.coeff S = 0 := by
    have h1 : (Δ - Finsupp.single S 1 - A).coeff S = 0 - A.coeff S := by
      rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_sub, hΔS]
      simp [DivisorWithCoeffs.coeff_apply]
    have h2 : 0 ≤ (Δ - Finsupp.single S 1 - A).coeff S := Finsupp.le_def.mp hAΔ S
    have h3 : 0 ≤ A.coeff S := Finsupp.le_def.mp hA S
    linarith
  have hBS : (Δ - Finsupp.single S 1 - A).coeff S = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_sub, hΔS, hAS]
    simp [DivisorWithCoeffs.coeff_apply]
  have hΘ' : (Δ - Finsupp.single S 1).IsRestriction S.idealSheaf.subschemeι S Θ := hΘ
  have hDcart : MMP.Flips.IsCartierCombination (Δ - Finsupp.single S 1) := by
    obtain ⟨m, r, L, L', hLc, -, hD, -, -⟩ := hΘ'
    exact ⟨m, r, L, hLc, by rw [hD]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  have hΘeq : Θ = Mori.RationalMap.transformDivisor f.toRationalMap Θ_R :=
    (RDivisor.existsUnique_isRestriction S.idealSheaf.subschemeι S hjS _ hDcart
      (coeff_eq_zero_of_isRestriction_tb hΘ')).unique hΘ' hAR.isRestriction
  have hΨ' : RDivisor.IsFormIndependentDifferent sY T.idealSheaf.subschemeι T n
        (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1) Ψ := hΨ
  have hΨeq : Ψ = Mori.RationalMap.transformDivisor g.toRationalMap Ψ_R :=
    isFormIndependentDifferent_unique_tb hjT hΨ' hAR.isFormIndependentDifferent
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
    rw [← hcomp, transformPrimeDivisor_comp_eq_tb (hgenf QR Q h1)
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
  have hcoeffΞ := coeff_liftDivisor_tb (RationalMap.inducedMap φ hST) Θ Ψ hinj
  have hΘcoeff : ∀ (QR : Mori.PrimeDivisor R.idealSheaf.subscheme)
      (Q : Mori.PrimeDivisor S.idealSheaf.subscheme),
      Mori.RationalMap.transformPrimeDivisor f.toRationalMap QR = some Q →
        Θ.coeff Q = Θ_R.coeff QR := fun QR Q hQ => by
    rw [hΘeq]
    exact coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some_tb hSv hRf hbf hQ Θ_R
  have hΨcoeff : ∀ (QR : Mori.PrimeDivisor R.idealSheaf.subscheme)
      (P : Mori.PrimeDivisor T.idealSheaf.subscheme),
      Mori.RationalMap.transformPrimeDivisor g.toRationalMap QR = some P →
        Ψ.coeff P = Ψ_R.coeff QR := fun QR P hQ => by
    rw [hΨeq]
    exact coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some_tb hTv hRg hbg hQ Ψ_R
  have hupper : RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ ≤ Θ := by
    refine Finsupp.le_def.mpr fun Q => ?_
    have h1 := hcoeffΞ Q
    change (RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ).coeff Q ≤ Θ.coeff Q
    rw [h1]
    rcases hτQ : Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q with
      _ | P
    · exact le_rfl
    · obtain ⟨QR, hQR⟩ := hstrict Q
      have hgQ := htransg QR Q P hQR hτQ
      change Ψ.coeff P ≤ Θ.coeff Q
      rw [hΨcoeff QR P hgQ, hΘcoeff QR Q hQR]
      exact Finsupp.le_def.mp hAR.le QR
  refine ⟨?_, hupper⟩
  have hsmX : IsSmoothScheme sX := h.isLogSmooth.isSmoothScheme
  have hC' : A.IsRestriction S.idealSheaf.subschemeι S C := hC
  have hBcart : ∀ Q ∈ (Δ - Finsupp.single S 1 - A).support, ∃ m : ℕ, 0 < m ∧
      Divisor.IsCartier ((m : ℤ) • (Finsupp.single Q 1 : Divisor X)) := fun Q _ =>
    ⟨1, one_pos, by simpa using MMP.Fourfold.isCartier_of_isSmoothScheme hsmX (Finsupp.single Q 1)⟩
  obtain ⟨hBc, hBres⟩ := RDivisor.isCartierCombination_and_isRestriction_nonneg
    S.idealSheaf.subschemeι S hjS (Δ - Finsupp.single S 1 - A) hAΔ hBS hBcart
  obtain ⟨GB, hGB, -⟩ := RDivisor.existsUnique_isRestriction S.idealSheaf.subschemeι S hjS
    (Δ - Finsupp.single S 1 - A) hBc hBS
  have hGB0 : 0 ≤ GB := (hBres GB hGB).1
  have hΘsum : Θ = C + GB := by
    have h3 := RDivisor.IsRestriction.smul_add_smul hC' hGB 1 1
    have e1 : (1 : ℝ) • A + (1 : ℝ) • (Δ - Finsupp.single S 1 - A) =
        Δ - Finsupp.single S 1 := by
      rw [one_smul, one_smul]; abel
    rw [e1, one_smul, one_smul] at h3
    obtain ⟨G0, -, huniq⟩ := RDivisor.existsUnique_isRestriction S.idealSheaf.subschemeι S hjS _
      hDcart (coeff_eq_zero_of_isRestriction_tb hΘ')
    exact (huniq _ hΘ').trans (huniq _ h3).symm
  have hCΘ : ∀ Q, C.coeff Q ≤ Θ.coeff Q := fun Q => by
    have : C ≤ Θ := by rw [hΘsum]; exact le_add_of_nonneg_right hGB0
    exact Finsupp.le_def.mp this Q
  have hAY : MMP.Flips.IsCartierCombination (Mori.RationalMap.transformDivisor φ A) :=
    MMP.Fourfold.IsQFactorial.isCartierCombination h.isQFactorial_target _
  have hAYT : (Mori.RationalMap.transformDivisor φ A).coeff T = 0 := by
    rw [hφ.coeff_transformDivisor hX.1 hYv hST A, hAS]
  have hBY0 : 0 ≤ Mori.RationalMap.transformDivisor φ (Δ - Finsupp.single S 1 - A) :=
    Mori.RationalMap.transformDivisor_nonneg φ hAΔ
  have hBYT : (Mori.RationalMap.transformDivisor φ (Δ - Finsupp.single S 1 - A)).coeff T = 0 := by
    rw [hφ.coeff_transformDivisor hX.1 hYv hST _, hBS]
  have hΓ : Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1 =
      Mori.RationalMap.transformDivisor φ (Δ - Finsupp.single S 1 - A) +
        Mori.RationalMap.transformDivisor φ A := by
    have h1 : Mori.RationalMap.transformDivisor φ (Finsupp.single S (1 : ℝ)) =
        Finsupp.single T 1 := Mori.RationalMap.transformDivisor_single_of_eq_some hST 1
    have h2 : Δ = (Δ - Finsupp.single S 1 - A) + A + Finsupp.single S 1 := by abel
    conv_lhs => rw [h2]
    rw [map_add, map_add, h1]; abel
  rw [hΓ] at hΨ'
  obtain ⟨A', hA'res, -⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hjT
    _ hAY hAYT
  obtain ⟨σ', ρ', hσ', hρ', hres', hc'⟩ := hΨ'.1
  have hdiffres : RDivisor.IsRestriction T.idealSheaf.subschemeι T
      (Divisor.toRDivisor (formDivisor sY σ') + Finsupp.single T 1 +
        (Mori.RationalMap.transformDivisor φ (Δ - Finsupp.single S 1 - A) +
          Mori.RationalMap.transformDivisor φ A))
      (Ψ + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ')) :=
    hΨ'.2 σ' ρ' hσ' hρ' hres' hc'
  have hc1 : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sY σ') + Finsupp.single T 1 +
        Mori.RationalMap.transformDivisor φ (Δ - Finsupp.single S 1 - A)) := by
    have := Helpers_lem_bqp_exceptional_contracted.isCartierCombination_sub' hc' hAY
    convert this using 1
    abel
  have hc1T : (Divisor.toRDivisor (formDivisor sY σ') + Finsupp.single T 1 +
        Mori.RationalMap.transformDivisor φ (Δ - Finsupp.single S 1 - A)).coeff T = 0 := by
    have e := coeff_eq_zero_of_isRestriction_tb hdiffres
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply] at e hAYT ⊢
    linarith
  obtain ⟨G1, hG1, -⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hjT _
    hc1 hc1T
  have hΘ0 : RDivisor.IsFormIndependentDifferent sY T.idealSheaf.subschemeι T n
      (Mori.RationalMap.transformDivisor φ (Δ - Finsupp.single S 1 - A))
      (G1 - Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ')) := by
    refine (RDivisor.isDifferent_iff_isFormIndependentDifferent hYv hjT hdimY hσ' hρ' hres'
      hBYT hc1 _).mp ?_
    show RDivisor.IsRestriction T.idealSheaf.subschemeι T _ _
    rwa [sub_add_cancel]
  have hΘ0nn := RDivisor.IsFormIndependentDifferent.nonneg hYv hjT hdimY hBY0 hBYT hΘ0
  have hΨdec : Ψ = (G1 - Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ')) +
      A' :=
    (RDivisor.IsFormIndependentDifferent.isFormIndependentDifferent_add_iff hjT hΘ0 hA'res Ψ).mp
      hΨ'
  haveI : IsSeparated sU := h.isNormalVariety_base.1.toIsSeparated
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  have hbase : p ≫ π = q ≫ πY := hCR.comp_eq_comp_of_isOver hφ.isOver
  have hAcc : MMP.Flips.IsCartierCombination A := by
    obtain ⟨m, r, L, hL, hD, -⟩ := hAnef
    exact ⟨m, r, L, hL, hD⟩
  obtain ⟨pA, hpA, -⟩ := Flips.existsUnique_isRCartierPullback p hAcc
  obtain ⟨qA, hqA, -⟩ := Flips.existsUnique_isRCartierPullback q hAY
  have hpush1 : Mori.RationalMap.transformDivisor q.toRationalMap qA =
      Mori.RationalMap.transformDivisor φ A :=
    Flips.transformDivisor_of_isRCartierPullback hYv hWq hCR.isBirationalMorphism_snd hqA
  have hpush2 : Mori.RationalMap.transformDivisor q.toRationalMap pA =
      Mori.RationalMap.transformDivisor φ A :=
    RationalMap.IsBirationalContractionOver.transformDivisor_of_isRCartierPullback hX hYv hφ hCR
      hpA
  have hBGq : ∀ G : Mori.PrimeDivisor W, ¬ Flips.IsExceptionalPrimeDivisor sY q G →
      0 ≤ (qA - pA).coeff G := by
    intro G hG
    obtain ⟨P, -, -, htr⟩ :=
      Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
        hYv q hWq hCR.isBirationalMorphism_snd G hG
    have h1 := htr (qA - pA)
    rw [map_sub, hpush1, hpush2, sub_self] at h1
    rw [DivisorWithCoeffs.coeff_apply]
    exact le_of_eq (by simpa using h1)
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  have hMeff : (qA - pA).IsEffective :=
    isEffective_sub_of_isRelativelyNef_tb hYv hWq hCR.isBirationalMorphism_snd
      (s := p) hCR.comp_eq_comp.symm hbase.symm hAY hqA hAnef hpA hBGq
  have hpAR : pA.coeff R = 0 := by
    rw [Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hX hW
      hCR.isBirationalMorphism_fst hpA hAR.transformPrimeDivisor_inverse_fst]
    exact hAS
  have hqAR : qA.coeff R = 0 := by
    rw [Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hYv hWq
      hCR.isBirationalMorphism_snd hqA hAR.transformPrimeDivisor_inverse_snd]
    exact hAYT
  have hpAc := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hpA).2
  have hqAc := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hqA).2
  obtain ⟨GpA, hGpA, -⟩ := RDivisor.existsUnique_isRestriction R.idealSheaf.subschemeι R hjR pA
    hpAc hpAR
  obtain ⟨GqA, hGqA, -⟩ := RDivisor.existsUnique_isRestriction R.idealSheaf.subschemeι R hjR qA
    hqAc hqAR
  have hpbp : Flips.IsRCartierPullback f C GpA :=
    Flips.IsRCartierPullback.isRCartierPullback_of_isRestriction hX hW
      hCR.isBirationalMorphism_fst hAR.transformPrimeDivisor_inverse_fst hjS hjR
      hAR.comp_fst.symm hpA hC' hGpA
  have hpbq : Flips.IsRCartierPullback g A' GqA :=
    Flips.IsRCartierPullback.isRCartierPullback_of_isRestriction hYv hWq
      hCR.isBirationalMorphism_snd hAR.transformPrimeDivisor_inverse_snd hjT hjR
      hAR.comp_snd.symm hqA hA'res hGqA
  have hMres : (qA - pA).IsRestriction R.idealSheaf.subschemeι R (GqA - GpA) := by
    have := RDivisor.IsRestriction.smul_add_smul hGqA hGpA 1 (-1)
    have e1 : (1 : ℝ) • qA + (-1 : ℝ) • pA = qA - pA := by module
    have e2 : (1 : ℝ) • GqA + (-1 : ℝ) • GpA = GqA - GpA := by module
    rwa [e1, e2] at this
  have hsmW : IsSmoothScheme (p ≫ sX) := (isSmoothScheme_iff _).mpr hAR.smooth
  have hcartW : ∀ Q ∈ (qA - pA).support, ∃ m : ℕ, 0 < m ∧
      Divisor.IsCartier ((m : ℤ) • (Finsupp.single Q 1 : Divisor W)) := fun Q _ =>
    ⟨1, one_pos, by simpa using MMP.Fourfold.isCartier_of_isSmoothScheme hsmW (Finsupp.single Q 1)⟩
  have hMR : (qA - pA).coeff R = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hqAR, hpAR]; simp
  have hGM : 0 ≤ GqA - GpA :=
    ((RDivisor.isCartierCombination_and_isRestriction_nonneg R.idealSheaf.subschemeι R hjR
      (qA - pA) (DivisorWithCoeffs.isEffective_iff_nonneg.mp hMeff) hMR hcartW).2 _ hMres).1
  refine Finsupp.le_def.mpr fun Q => ?_
  change C.coeff Q ≤ (RationalMap.liftDivisor (RationalMap.inducedMap φ hST) Θ Ψ).coeff Q
  rw [hcoeffΞ Q]
  rcases hτQ : Mori.RationalMap.transformPrimeDivisor (RationalMap.inducedMap φ hST) Q with
    _ | P
  · exact hCΘ Q
  · obtain ⟨QR, hQR⟩ := hstrict Q
    have hgQ := htransg QR Q P hQR hτQ
    change C.coeff Q ≤ Ψ.coeff P
    have h1 : 0 ≤ (GqA - GpA).coeff QR := Finsupp.le_def.mp hGM QR
    rw [DivisorWithCoeffs.coeff_sub,
      Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hTv hRg hbg hpbq hgQ,
      Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hSv hRf hbf hpbp hQR] at h1
    have h2 : 0 ≤ (G1 - Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sY) ρ')).coeff P :=
      Finsupp.le_def.mp hΘ0nn P
    rw [hΨdec, DivisorWithCoeffs.coeff_add]
    linarith

end MMP.BCHM.IsRestrictionSetting
