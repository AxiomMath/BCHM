module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentWithForms
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidue
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePullback
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.StrictTransformPullback
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformLocalRing
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisorPushforward
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective
public import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection
public import MMP.AlgebraicGeometry.Morphisms.Birational.GenericStalkMap
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms

/-!
# Push-forward of the different from a birational model, for a fixed form

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties over a perfect field `k`,
`S` a normal prime divisor of `X` whose strict transform `T = f⁻¹_* S` is normal, and
`g = f|_T : T ⟶ S`. Let `B` be an `ℝ`-divisor on `X`, `σ` a nonzero rational top form on `X`
and `ρ` a rational top form on `S` (in practice `ρ = Res_S σ`, so that `g^*ρ = Res_T(f^*σ)`).
Let `Γ` be the crepant boundary of `S + B` along `f`, computed with `σ`, so that
`div_Y(f^*σ) + Γ = f^*(div_X(σ) + S + B)`. Then the different of `Γ - T` on `T` computed with
`(f^*σ, g^*ρ)` pushes forward to the different of `B` on `S` computed with `(σ, ρ)`:
`g_* Diff^{f^*σ, g^*ρ}_T(Γ - T) = Diff^{σ,ρ}_S(B)`.

Indeed `(f^*D_σ)|_T = g^*(D_σ|_S)` for `D_σ = div_X(σ) + S + B`, and `g` is a proper birational
morphism of normal varieties, so `g_* g^*(D_σ|_S) = D_σ|_S` and `g_* div_T(g^*ρ) = div_S(ρ)`.

## Main results

* `Mori.RDivisor.IsDifferent.transformDivisor_of_isCrepantBoundaryWith`: if
  `Ψ = Diff^{f^*σ, g^*ρ}_T(Γ - T)`, then `g_* Ψ = Diff^{σ,ρ}_S(B)`.

## Implementation notes

The different is the predicate `Mori.RDivisor.IsDifferent`, so the equality
`g_* Diff^{f^*σ, g^*ρ}_T(Γ - T) = Diff^{σ,ρ}_S(B)` is stated as: every `Ψ` with
`Ψ = Diff^{f^*σ, g^*ρ}_T(Γ - T)` has `g_* Ψ = Diff^{σ,ρ}_S(B)`; this includes the existence of
the different on `S`. The push-forward `g_*` is the birational transform
`Mori.RationalMap.transformDivisor` of `g`.

The prime divisors `S` and `T` are closed immersions `j_S : S ⟶ X`, `j_T : T ⟶ Y` with images the
prime divisors `P` of `X` and `Q` of `Y`, where `Q` is the strict transform of `P`
(`Mori.RationalMap.transformPrimeDivisor` of the inverse of `f`), and `g` is a dominant morphism
with `g ≫ j_S = j_T ≫ f`. The pull-backs `f^*σ` and `g^*ρ` are the images of the forms under the
maps of top forms induced by `f^* : k(X) → k(Y)` and `g^* : k(S) → k(T)`, as in
`Mori.IsTopFormResidue.pullback_strictTransform`.

The statement in [BCHM] assumes `ρ = Res_S σ`, `coeff_S B = 0` and that `D_σ = div_X(σ) + S + B`
is `ℝ`-Cartier. The last is part of the crepant boundary `Flips.IsCrepantBoundaryWith`, which also
records `σ ≠ 0` and `dim X = n + 1`. The first two are only used to see that `coeff_S D_σ = 0`, so
that `D_σ|_S` exists; this follows as well from the existence of `Ψ = Diff^{f^*σ, g^*ρ}_T(Γ - T)`,
which forces `coeff_T f^*D_σ = 0`, and `coeff_T f^*D_σ = coeff_S D_σ` since `T` is the strict
transform of `S`. They are therefore omitted. [BCHM] works over `ℂ`; the statement here is made
over a perfect field, where the top forms of a function field form a line and `f^*σ` is the
pull-back of `σ` as a rational canonical form.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition–Lemma on adjunction
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Aux

/-- A closed immersion whose image is a prime divisor sends the generic point to that of the
divisor. -/
private theorem map_genericPoint_eq_of_range {X S : Scheme.{u}} [IsLocallyNoetherian X]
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
private theorem functionFieldMap_bijective_of_strictTransform {k : Type u} [Field k]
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
private theorem isBirationalMorphism_of_functionFieldMap_bijective {X Y : Scheme.{u}}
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

/-- The dimension of a prime divisor `S` of an `(n + 1)`-dimensional normal variety is `n`. -/
private theorem topologicalKrullDim_eq_of_genericPoint_eq {k : Type u} [Field k] [PerfectField k]
    {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral S]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (j : S ⟶ X) [IsClosedImmersion j]
    (P : PrimeDivisor X) (hP : j (genericPoint S) = P.genericPoint) {n : ℕ}
    (hX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞)) : topologicalKrullDim S = n := by
  have h1 := MMP.Fourfold.trdeg_add_one_of_eq_genericPoint (sY := sX) (j := j) P hP
  have h2 := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hX
  letI := functionFieldAlgebra (j ≫ sX)
  have h3 : (Algebra.trdeg k S.functionField).toNat = n := by omega
  have hlt : Algebra.trdeg k S.functionField < Cardinal.aleph0 := by
    haveI := essFiniteType_functionField (sX := j ≫ sX)
    exact trdeg_lt_aleph0 (K := k) (L := S.functionField)
  have h4 := toENat_trdeg_functionField (sX := j ≫ sX)
  rw [← h4]
  have : Cardinal.toENat (Algebra.trdeg k S.functionField) = n := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hlt, h3]
    exact Cardinal.toENat_nat n
  rw [this]
  rfl

/-- The divisor of the zero top form is zero. -/
private theorem formDivisor_zero {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (sX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] {n : ℕ} : formDivisor sX (0 : RationalTopForms sX n) = 0 := by
  ext P
  change P.ordForm ((0 : RationalTopForms sX n).toPluriForms sX) = 0
  have h0 : (0 : RationalTopForms sX n).toPluriForms sX = 0 := by
    letI := functionFieldAlgebra sX
    exact (PiTensorProduct.tprod X.functionField).map_coord_zero (m := fun _ => 0) 0 rfl
  rw [h0]
  exact P.ordForm_zero

/-- The coefficient of a divisor with a restriction along the divisor `P` vanishes. -/
private theorem coeff_eq_zero_of_isRestriction {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

/-- The birational transform commutes with a change of coefficients along an additive monoid
homomorphism. -/
private theorem transformDivisor_mapCoeffsAddMonoidHom_aux' {X' Y' : Scheme.{u}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, RationalMap.transformDivisor_single, RationalMap.transformDivisor_single]
    rcases RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

/-- The birational transform commutes with the passage from integral to real coefficients. -/
private theorem transformDivisor_toRDivisor' {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffsAddMonoidHom_aux' _ φ D

/-- **The divisor of a pulled-back top form.** Let `μ : W ⟶ Z` be a dominant morphism of normal
integral schemes of dimension `n` over a perfect field, inducing a bijection of function fields.
For a nonzero rational top form `σ` on `Z`, the divisor of the pull-back of `σ` as a `1`-canonical
form is the divisor of the image of `σ` under the map of top forms induced by `μ^*`. -/
private theorem divisorOfForm_pullback_eq_formDivisor {k : Type u} [Field k] [PerfectField k]
    {Z W : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (sZ : Z ⟶ Spec (.of k)) [LocallyOfFiniteType sZ]
    (μ : W ⟶ Z) [IsDominant μ] [LocallyOfFiniteType (μ ≫ sZ)] (sW : W ⟶ Spec (.of k))
    [LocallyOfFiniteType sW] (hsW : μ ≫ sZ = sW) {n : ℕ}
    (hZ : topologicalKrullDim Z = n) (hW : topologicalKrullDim W = n)
    (hb : Function.Bijective (functionFieldMap μ)) (σ : RationalTopForms sZ n) (hσ : σ ≠ 0) :
    letI := functionFieldAlgebra sZ
    letI := functionFieldAlgebra sW
    letI := functionFieldMapAlgebra μ
    haveI : IsScalarTower k Z.functionField W.functionField := by
      subst hsW; exact isScalarTower_functionFieldMap sZ μ
    divisorOfForm (pullbackRationalPluriForms sZ μ (σ.toPluriForms sZ)) =
      formDivisor sW (topFormsMap k Z.functionField W.functionField n σ) := by
  subst hsW
  letI := functionFieldAlgebra sZ
  letI := functionFieldAlgebra (μ ≫ sZ)
  letI := functionFieldMapAlgebra μ
  haveI := isScalarTower_functionFieldMap sZ μ
  have hne : topFormsMap k Z.functionField W.functionField n σ ≠ 0 := fun h =>
    hσ (MMP.Mori.topFormsMap_injective_of_bijective
      (K := Z.functionField) (L := W.functionField) hb n (h.trans (map_zero _).symm))
  have := MMP.ProgramBaseChange.pullbackRationalPluriForms_toPluriForms_eq sZ μ hZ hW σ
    (topFormsMap k Z.functionField W.functionField n σ) rfl hne
  change divisorOfForm _ = divisorOfForm _
  rw [this]

end Aux

/-- **Push-forward of the different from a birational model, for a fixed form.** Let
`f : Y ⟶ X` be a proper birational morphism of normal varieties over a perfect field, `j_S : S ⟶ X`
the inclusion of a normal prime divisor `P`, and `j_T : T ⟶ Y` the inclusion of its strict
transform `Q = f⁻¹_* P`, assumed normal, with `g : T ⟶ S` dominant and `g ≫ j_S = j_T ≫ f`. Let
`B` be an `ℝ`-divisor on `X`, `σ` a rational top form on `X`, `ρ` a rational top form on `S`, and
`Γ` the crepant boundary of `S + B` along `f` computed with `σ`. If
`Ψ = Diff^{f^*σ, g^*ρ}_T(Γ - T)`, then `g_* Ψ = Diff^{σ,ρ}_S(B)`. -/
@[mmp "lem_bpr_different_pullback_form"]
public theorem RDivisor.IsDifferent.transformDivisor_of_isCrepantBoundaryWith
    {k : Type u} [Field k] [PerfectField k] {X Y S T : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    [IsIntegral T] [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    {jS : S ⟶ X} [IsClosedImmersion jS] {P : PrimeDivisor X}
    (hjS : Set.range jS.base = (P.support : Set X))
    {f : Y ⟶ X} [IsDominant f] [IsProper f] [LocallyOfFiniteType (f ≫ sX)]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {jT : T ⟶ Y} [IsClosedImmersion jT] {Q : PrimeDivisor Y}
    (hjT : Set.range jT.base = (Q.support : Set Y))
    (hQ : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) P = some Q)
    {g : T ⟶ S} [IsDominant g] (hg : g ≫ jS = jT ≫ f)
    {n : ℕ} {σ : RationalTopForms sX (n + 1)} {ρ : RationalTopForms (jS ≫ sX) n}
    {B : RDivisor X} {Γ : RDivisor Y}
    (hΓ : MMP.Flips.IsCrepantBoundaryWith sX f σ (Finsupp.single P 1 + B) Γ)
    {Ψ : RDivisor T}
    (hΨ : letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra (f ≫ sX)
      letI := functionFieldMapAlgebra f
      haveI := isScalarTower_functionFieldMap sX f
      letI := functionFieldAlgebra (jS ≫ sX)
      letI := functionFieldAlgebra (jT ≫ f ≫ sX)
      letI := functionFieldMapAlgebra g
      haveI : IsScalarTower k S.functionField T.functionField := by
        have h := isScalarTower_functionFieldMap (jS ≫ sX) g
        rwa [← Category.assoc, hg, Category.assoc] at h
      RDivisor.IsDifferent (f ≫ sX) jT Q
        (topFormsMap k X.functionField Y.functionField (n + 1) σ)
        (topFormsMap k S.functionField T.functionField n ρ) (Γ - Finsupp.single Q 1) Ψ) :
    RDivisor.IsDifferent sX jS P σ ρ B (RationalMap.transformDivisor g.toRationalMap Ψ) := by
  classical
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
  have hηS : jS (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range jS P hjS
  have hηT : jT (genericPoint T) = Q.genericPoint := map_genericPoint_eq_of_range jT Q hjT
  have hbijg : Function.Bijective (functionFieldMap g) :=
    functionFieldMap_bijective_of_strictTransform hX hY hf hP' hηS hηT hg
  haveI : LocallyOfFiniteType (g ≫ jS ≫ sX) := hT.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g (jS ≫ sX)
  have hgb : IsBirationalMorphism g := isBirationalMorphism_of_functionFieldMap_bijective g hbijg
  obtain ⟨hdimX, hσ0, hpb⟩ := hΓ
  have hdimS : topologicalKrullDim S = n :=
    topologicalKrullDim_eq_of_genericPoint_eq (sX := sX) jS P hηS hdimX
  have hdimY : topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective sX f
      hf.functionFieldMap_bijective).trans hdimX
  have hdimT : topologicalKrullDim T = n :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective (jS ≫ sX) g hbijg).trans hdimS
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (f ≫ sX)
  letI := functionFieldMapAlgebra f
  haveI := isScalarTower_functionFieldMap sX f
  letI := functionFieldAlgebra (jS ≫ sX)
  letI := functionFieldAlgebra (jT ≫ f ≫ sX)
  letI := functionFieldMapAlgebra g
  haveI : IsScalarTower k S.functionField T.functionField := by
    have h := isScalarTower_functionFieldMap (jS ≫ sX) g
    rwa [← Category.assoc, hg, Category.assoc] at h
  have hΨ' : RDivisor.IsRestriction jT Q
      (Divisor.toRDivisor (formDivisor (f ≫ sX)
        (topFormsMap k X.functionField Y.functionField (n + 1) σ)) + Finsupp.single Q 1 +
        (Γ - Finsupp.single Q 1))
      (Ψ + Divisor.toRDivisor (formDivisor (jT ≫ f ≫ sX)
        (topFormsMap k S.functionField T.functionField n ρ))) := hΨ
  have hbr1 : divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX)) =
      formDivisor (f ≫ sX) (topFormsMap k X.functionField Y.functionField (n + 1) σ) :=
    divisorOfForm_pullback_eq_formDivisor sX f (f ≫ sX) rfl hdimX hdimY
      hf.functionFieldMap_bijective σ hσ0
  have hbr2 : ρ ≠ 0 → divisorOfForm (pullbackRationalPluriForms (jS ≫ sX) g
      (ρ.toPluriForms (jS ≫ sX))) =
      formDivisor (jT ≫ f ≫ sX) (topFormsMap k S.functionField T.functionField n ρ) :=
    fun hρ0 => divisorOfForm_pullback_eq_formDivisor (jS ≫ sX) g (jT ≫ f ≫ sX) hcomp hdimS hdimT
      hbijg ρ hρ0
  have hρT : RationalMap.transformDivisor g.toRationalMap (Divisor.toRDivisor
      (formDivisor (jT ≫ f ≫ sX) (topFormsMap k S.functionField T.functionField n ρ))) =
      Divisor.toRDivisor (formDivisor (jS ≫ sX) ρ) := by
    rw [transformDivisor_toRDivisor']
    congr 1
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have h0 : (topFormsMap k S.functionField T.functionField n
          (0 : RationalTopForms (jS ≫ sX) n) : RationalTopForms (jT ≫ f ≫ sX) n) = 0 :=
        map_zero _
      have h1 : formDivisor (jT ≫ f ≫ sX) (topFormsMap k S.functionField T.functionField n
          (0 : RationalTopForms (jS ≫ sX) n)) = 0 :=
        (congrArg (formDivisor (jT ≫ f ≫ sX)) h0).trans (formDivisor_zero _)
      rw [h1, formDivisor_zero, map_zero]
    · rw [← hbr2 hρ0]
      exact transformDivisor_divisorOfForm_pullbackRationalPluriForms hS hdimS g hT hgb ρ
  have hG' : Flips.IsRCartierPullback f
      (Divisor.toRDivisor (formDivisor sX σ) + (Finsupp.single P 1 + B))
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) +
        Γ) := hpb
  have hΨ'' : RDivisor.IsRestriction jT Q
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) +
        Γ)
      (Ψ + Divisor.toRDivisor (formDivisor (jT ≫ f ≫ sX)
        (topFormsMap k S.functionField T.functionField n ρ))) := by
    have e : Divisor.toRDivisor (formDivisor (f ≫ sX)
        (topFormsMap k X.functionField Y.functionField (n + 1) σ)) + Finsupp.single Q 1 +
        (Γ - Finsupp.single Q 1) =
        Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f
          (σ.toPluriForms sX))) + Γ := by
      rw [← hbr1]; abel
    rwa [e] at hΨ'
  have hGQ := coeff_eq_zero_of_isRestriction hΨ''
  have hDP : (Divisor.toRDivisor (formDivisor sX σ) + (Finsupp.single P 1 + B)).coeff P = 0 := by
    rw [← Flips.IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hf hG' hQ]
    exact hGQ
  have hcc : Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sX σ) + (Finsupp.single P 1 + B)) := by
    obtain ⟨m, r, L, -, hL, hD', -, -⟩ := hG'
    exact ⟨m, r, L, hL, hD'⟩
  obtain ⟨Θ₀, hΘ₀, -⟩ := RDivisor.existsUnique_isRestriction jS P hjS _ hcc hDP
  have hpull := Flips.IsRCartierPullback.isRCartierPullback_of_isRestriction hX hY hf hQ hjS hjT
    hg.symm hG' hΘ₀ hΨ''
  have hpush := Flips.transformDivisor_of_isRCartierPullback hS hT hgb hpull
  rw [map_add, hρT] at hpush
  unfold RDivisor.IsDifferent
  rw [add_assoc, hpush]
  exact hΘ₀

end MMP.Mori

end
