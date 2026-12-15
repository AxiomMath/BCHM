module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.AdjunctionBoundary
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.ModelResidue
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoleOrder
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Morphisms.Birational.FunctionFieldBijection

/-!
# Existence of the adjunction boundary on a model of a plt datum

Let `X` be a smooth projective variety of dimension `n + 1` over a field `k`, `S` a prime divisor
of `X`, `B` an `ℝ`-divisor and `A₀` an ample `ℚ`-divisor on `X`, and fix a plt datum for
`(X, S, B, A₀)` (`BCHM.NonvanishingPltDatum`). It carries a rational top form `σ` on `X` with
`K_X = div_X(σ)`, the form `ρ = Res_S σ` on `S`, an ample `ℚ`-divisor `A = A' / a ∼_ℚ A₀` and a
`ℚ`-divisor `H = H' / h`, where `h, a ≥ 2` are integers and `H'` and `A'` are reduced effective
divisors. Let `ψ : X ⤏ Z` be a birational contraction over `Spec k` onto a `ℚ`-factorial normal
variety `Z`, such as a log terminal model of `K_X + S + A + B' + t H` with `B'` supported on the
components of `B` and `0 < t ≤ 1`, and suppose that `T = ψ_* S` is a normal prime divisor of `Z`.
Let `B''` lie in the span `V` of the components of `B` and `H'`. Then the adjunction boundary
`Ψ_ψ(B'') = Diff^{σ_Z, ρ_T}_T(ψ_*(A + B''))` exists, where `σ_Z` and `ρ_T` are the forms on `Z`
and `T` corresponding to `σ` and `ρ` under the identifications `k(Z) ≅ k(X)` and `k(T) ≅ k(S)`
induced by `ψ`.

The different is computed explicitly. Since `ρ_T = Res_T σ_Z`, the divisor `div_Z(σ_Z)` has
coefficient `-1` along `T`; since no component of `A'`, `B` or `H'` equals `S`, the divisor
`ψ_*(A + B'')` has coefficient `0` along `T`. As `Z` is `ℚ`-factorial, the `ℝ`-divisor
`D_σ = div_Z(σ_Z) + T + ψ_*(A + B'')` is `ℝ`-Cartier with coefficient `0` along `T`, so it
restricts to an `ℝ`-divisor `G` on `T`, and `Diff^{σ_Z, ρ_T}_T(ψ_*(A + B'')) = G - div_T(ρ_T)`.

## Main results

* `BCHM.NonvanishingPltDatum.exists_isAdjunctionBoundary`: there are forms `σ_Z`, `ρ_T` and an
  `ℝ`-divisor `Θ` on `T` with `Θ = Ψ_ψ(B'')`.

## Implementation notes

The adjunction boundary is the predicate `BCHM.NonvanishingPltDatum.IsAdjunctionBoundary` on the
triple `(σ_Z, ρ_T, Θ)`, which also records that `σ_Z` and `ρ_T` correspond to `σ` and `ρ`;
`exists_isAdjunctionBoundary` asserts that a triple satisfying it exists. The condition `T = ψ_* S`
is `Mori.RationalMap.transformPrimeDivisor ψ S = some T`, and `T` carries its reduced closed
subscheme structure, whose normality is an instance argument. Membership `B'' ∈ V` is written, as
in `BCHM.NonvanishingPltDatum`, as `B'' = v + c H'` with `v` supported on the components of `B`.

In [BCHM], `ψ` is a log terminal model of `K_X + S + A + B' + t H`; here `ψ` is only assumed to be
a birational contraction over `Spec k` with `Z` `ℚ`-factorial. Every log terminal model has these
properties: for a proof `hlt` of `BCHM.RationalMap.IsLogTerminalModel`, they are
`hlt.isNegative.isBirationalContractionOver` and `hlt.isQFactorial_target`. The properties of `Z`
needed to state the adjunction boundary (integral, locally Noetherian, quasi-compact, normal,
locally of finite type over `k`) are instance arguments. [BCHM] works over `ℂ`; here `k` is any
field.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- The structure map `k → k(M)`, composed with the canonical map to `Spec`. -/
private theorem fromSpecStalk_comp_over_eq {k : Type u} [Field k] {M : Scheme.{u}}
    [IsIntegral M] (sM : M ⟶ Spec (.of k)) :
    M.fromSpecStalk (genericPoint M) ≫ sM =
      Spec.map (CommRingCat.ofHom (letI := functionFieldAlgebra sM;
        algebraMap k M.functionField)) := by
  letI := functionFieldAlgebra sM
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of k)).inv]
  simp only [Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop, Category.assoc]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  rw [← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k M.functionField))]
  rfl

/-- The identification of function fields induced by a rational map over `Spec k` is
`k`-linear. -/
private theorem theta_comp_algebraMap {k : Type u} [Field k] {X Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Z] {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {ψ : X.RationalMap Z} (hover : Flips.RationalMap.IsOver sX sZ ψ)
    (θ : Z.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) =
      ψ.fromFunctionField) :
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra sZ
    θ.comp (algebraMap k Z.functionField) = algebraMap k X.functionField := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sZ
  have h1 : ψ.fromFunctionField ≫ sZ = X.fromSpecStalk (genericPoint X) ≫ sX := by
    have := congrArg Scheme.RationalMap.fromFunctionField hover
    rwa [Flips.RationalMap.fromFunctionField_compHom,
      Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at this
  have h2 : Spec.map (CommRingCat.ofHom θ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k Z.functionField)) =
      Spec.map (CommRingCat.ofHom (algebraMap k X.functionField)) := by
    rw [← fromSpecStalk_comp_over_eq sZ, ← fromSpecStalk_comp_over_eq sX, ← h1, ← hθ,
      Category.assoc]
  rw [← Spec.map_comp] at h2
  have h3 := Spec.map_injective h2
  exact congrArg CommRingCat.Hom.hom h3

/-- The structure maps to the stalks commute with stalk maps of morphisms over `k`. -/
private theorem stalkMap_stalkAlgebra' {k : Type u} [Field k] {Y T : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (j : T ⟶ Y) (y : T) (a : k) :
    (j.stalkMap y).hom (@algebraMap k _ _ _ (stalkAlgebra sY (j.base y)) a) =
      @algebraMap k _ _ _ (stalkAlgebra (j ≫ sY) y) a := by
  have key := Scheme.Hom.germ_stalkMap j ⊤ y trivial
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ (Y.presheaf.germ ⊤ (j.base y) trivial ≫
      j.stalkMap y)).hom a = ((Scheme.ΓSpecIso (.of k)).inv ≫ (sY.appTop ≫ j.appTop) ≫
      T.presheaf.germ ⊤ y trivial).hom a
  rw [key]
  rfl

/-- **The identification of residue fields.** Let `ψ : X ⤏ Z` be a birational contraction with
`ψ_* S = T`, and `θ : k(Z) → k(X)` the `k`-linear identification of function fields. Then there is
a `k`-linear `θ_T : k(T) → k(S)` compatible with `θ` on the local rings, and both `θ` and `θ_T`
are bijective. -/
private theorem exists_theta_T {k : Type u} [Field k] {X Z : Scheme.{u}}
    [IsIntegral X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsBirationalContractionOver sX sZ ψ)
    (θ : Z.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Z.fromSpecStalk (genericPoint Z) =
      ψ.fromFunctionField)
    (hθk : letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sZ
      θ.comp (algebraMap k Z.functionField) = algebraMap k X.functionField)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Z}
    (hST : Mori.RationalMap.transformPrimeDivisor ψ S = some T) :
    ∃ θT : T.idealSheaf.subscheme.functionField →+* S.idealSheaf.subscheme.functionField,
      (letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
       letI := functionFieldAlgebra (T.idealSheaf.subschemeι ≫ sZ)
       θT.comp (algebraMap k T.idealSheaf.subscheme.functionField) =
         algebraMap k S.idealSheaf.subscheme.functionField) ∧
      (∀ (a : Z.presheaf.stalk (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme)))
        (b : X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))),
        θ (algebraMap _ Z.functionField a) = algebraMap _ X.functionField b →
          θT ((T.idealSheaf.subschemeι.stalkMap (genericPoint T.idealSheaf.subscheme)).hom a) =
            (S.idealSheaf.subschemeι.stalkMap (genericPoint S.idealSheaf.subscheme)).hom b) ∧
      Function.Bijective θ ∧ Function.Bijective θT := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Z.presheaf.stalk (T.idealSheaf.subschemeι
        (genericPoint T.idealSheaf.subscheme)) ≃+*
      X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)),
      ∀ a, algebraMap (X.presheaf.stalk
          (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))) X.functionField (e a) =
        θ (algebraMap (Z.presheaf.stalk (T.idealSheaf.subschemeι
          (genericPoint T.idealSheaf.subscheme))) Z.functionField a) :=
    hψ.exists_ringEquiv_localRing θ hθ hST
  have hTs : Function.Surjective
      (T.idealSheaf.subschemeι.stalkMap (genericPoint T.idealSheaf.subscheme)).hom :=
    SurjectiveOnStalks.stalkMap_surjective T.idealSheaf.subschemeι _
  have hSs : Function.Surjective
      (S.idealSheaf.subschemeι.stalkMap (genericPoint S.idealSheaf.subscheme)).hom :=
    SurjectiveOnStalks.stalkMap_surjective S.idealSheaf.subschemeι _
  let g : Z.presheaf.stalk (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme)) →+*
      S.idealSheaf.subscheme.functionField :=
    (S.idealSheaf.subschemeι.stalkMap (genericPoint S.idealSheaf.subscheme)).hom.comp
      e.toRingHom
  have hgs : Function.Surjective g := hSs.comp e.surjective
  have hker : RingHom.ker
      (T.idealSheaf.subschemeι.stalkMap (genericPoint T.idealSheaf.subscheme)).hom ≤
      RingHom.ker g := by
    have h1 := RingHom.ker_isMaximal_of_surjective _ hTs
    have h2 := RingHom.ker_isMaximal_of_surjective g hgs
    rw [IsLocalRing.eq_maximalIdeal h1, IsLocalRing.eq_maximalIdeal h2]
  let θT := RingHom.liftOfSurjective
    (T.idealSheaf.subschemeι.stalkMap (genericPoint T.idealSheaf.subscheme)).hom hTs ⟨g, hker⟩
  have hθT : ∀ a, θT ((T.idealSheaf.subschemeι.stalkMap
      (genericPoint T.idealSheaf.subscheme)).hom a) = g a := fun a =>
    RingHom.liftOfSurjective_comp_apply _ hTs ⟨g, hker⟩ a
  have hinjX : Function.Injective (algebraMap
      (X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)))
      X.functionField) := IsFractionRing.injective S.localRing X.functionField
  have hee : ∀ a : X.presheaf.stalk
      (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)),
      θ (algebraMap _ Z.functionField (e.symm a)) = algebraMap _ X.functionField a :=
    fun a => by rw [← he, e.apply_symm_apply]
  refine ⟨θT, ?_, ?_, ?_, ?_⟩
  · letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra sZ
    letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
    letI := functionFieldAlgebra (T.idealSheaf.subschemeι ≫ sZ)
    letI := stalkAlgebra sX (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))
    letI := stalkAlgebra sZ (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme))
    haveI := isScalarTower_stalk_functionField sX
      (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))
    haveI := isScalarTower_stalk_functionField sZ
      (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme))
    have hθk' : θ.comp (algebraMap k Z.functionField) = algebraMap k X.functionField := hθk
    refine RingHom.ext fun c => ?_
    have h1 : algebraMap k T.idealSheaf.subscheme.functionField c =
        (T.idealSheaf.subschemeι.stalkMap (genericPoint T.idealSheaf.subscheme)).hom
          (algebraMap k (Z.presheaf.stalk (T.idealSheaf.subschemeι
            (genericPoint T.idealSheaf.subscheme))) c) :=
      (stalkMap_stalkAlgebra' sZ T.idealSheaf.subschemeι _ c).symm
    have h2 : algebraMap k S.idealSheaf.subscheme.functionField c =
        (S.idealSheaf.subschemeι.stalkMap (genericPoint S.idealSheaf.subscheme)).hom
          (algebraMap k (X.presheaf.stalk (S.idealSheaf.subschemeι
            (genericPoint S.idealSheaf.subscheme))) c) :=
      (stalkMap_stalkAlgebra' sX S.idealSheaf.subschemeι _ c).symm
    have h3 : e (algebraMap k (Z.presheaf.stalk (T.idealSheaf.subschemeι
        (genericPoint T.idealSheaf.subscheme))) c) =
        algebraMap k (X.presheaf.stalk (S.idealSheaf.subschemeι
          (genericPoint S.idealSheaf.subscheme))) c := by
      apply hinjX
      rw [he, ← IsScalarTower.algebraMap_apply k
        (Z.presheaf.stalk (T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme)))
        Z.functionField,
        ← IsScalarTower.algebraMap_apply k
        (X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme)))
        X.functionField]
      exact RingHom.congr_fun hθk' c
    change θT (algebraMap k T.idealSheaf.subscheme.functionField c) =
      algebraMap k S.idealSheaf.subscheme.functionField c
    rw [h1, hθT, h2]
    change (S.idealSheaf.subschemeι.stalkMap (genericPoint S.idealSheaf.subscheme)).hom
      (e _) = _
    rw [h3]
  · intro a b hab
    rw [hθT]
    change (S.idealSheaf.subschemeι.stalkMap (genericPoint S.idealSheaf.subscheme)).hom
      (e a) = _
    congr 1
    apply hinjX
    rw [he, hab]
  · refine ⟨θ.injective, fun y => ?_⟩
    obtain ⟨b, s, -, rfl⟩ := IsFractionRing.div_surjective
      (A := X.presheaf.stalk (S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme))) y
    refine ⟨algebraMap _ Z.functionField (e.symm b) / algebraMap _ Z.functionField (e.symm s), ?_⟩
    rw [map_div₀, hee, hee]
  · refine ⟨θT.injective, fun y => ?_⟩
    obtain ⟨b, rfl⟩ := hSs y
    refine ⟨(T.idealSheaf.subschemeι.stalkMap (genericPoint T.idealSheaf.subscheme)).hom
      (e.symm b), ?_⟩
    rw [hθT]
    change (S.idealSheaf.subschemeι.stalkMap (genericPoint S.idealSheaf.subscheme)).hom
      (e (e.symm b)) = _
    rw [e.apply_symm_apply]

/-- A closed immersion from an integral scheme with image the prime divisor `P` sends the
generic point to that of `P`. -/
private theorem map_genericPoint_eq_of_range {Z S : Scheme.{u}}
    [IsIntegral Z] [IsIntegral S] (j : S ⟶ Z) [IsClosedImmersion j] {P : Mori.PrimeDivisor Z}
    (hP : Set.range j.base = (P.support : Set Z)) : j (genericPoint S) = P.genericPoint := by
  have h1 := (genericPoint_spec S).image j.base.hom.continuous
  rw [Set.image_univ, j.isClosedEmbedding.isClosed_range.closure_eq, hP] at h1
  have h2 : IsGenericPoint P.genericPoint (P.support : Set Z) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isGenericPoint_closure
  exact h1.eq h2

/-- The coefficient along `S` of `A + B''` vanishes. -/
private theorem coeff_A_add_eq_zero {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B'' : RDivisor X}
    (hB'' : ∃ (v : RDivisor X) (c : ℝ), v.support ⊆ B.support ∧
      B'' = v + c • Divisor.toRDivisor D.H') :
    (D.A.toRDivisor + B'').coeff S = 0 := by
  obtain ⟨v, c, hv, rfl⟩ := hB''
  have hA : D.A'.coeff S = 0 := by
    by_contra h
    exact (D.ne_and_coeff_eq_zero_of_coeff_A' S h).1 rfl
  have hH : D.H'.coeff S = 0 := by
    by_contra h
    exact (D.ne_and_coeff_eq_zero_of_coeff_H' S h).1 rfl
  have hv0 : v.coeff S = 0 := by
    by_contra h
    have h1 : S ∈ v.support := by
      rw [Finsupp.mem_support_iff]
      exact h
    have h2 := hv h1
    rw [Finsupp.mem_support_iff] at h2
    exact h2 D.coeff_self
  rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
    Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, hv0, hH, D.A_eq]
  simp [hA]

/-- **The adjunction boundary exists.** Let `D` be a plt datum for `(X, S, B, A₀)`, let
`ψ : X ⤏ Z` be a birational contraction over `Spec k` onto a `ℚ`-factorial normal variety `Z`
with `ψ_* S = T` a normal prime divisor of `Z`, and let `B''` lie in the span of the components
of `B` and `H'`. Then there are forms `σ_Z` on `Z` and `ρ_T` on `T` corresponding to `σ` and
`ρ`, and an `ℝ`-divisor `Θ` on `T` which is the adjunction boundary
`Ψ_ψ(B'') = Diff^{σ_Z, ρ_T}_T(ψ_*(A + B''))`. -/
@[mmp "lem_bnv_plt_section_adjunction_exists"]
public theorem exists_isAdjunctionBoundary {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {Z : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} [IsIntegral Z] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [LocallyOfFiniteType sZ] {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsBirationalContractionOver sX sZ ψ) (hZ : Fourfold.IsQFactorial sZ)
    {T : Mori.PrimeDivisor Z} (hT : Mori.RationalMap.transformPrimeDivisor ψ S = some T)
    [IsNormal T.idealSheaf.subscheme] {B'' : RDivisor X}
    (hB'' : ∃ (v : RDivisor X) (c : ℝ), v.support ⊆ B.support ∧
      B'' = v + c • Divisor.toRDivisor D.H') :
    ∃ (σZ : RationalTopForms sZ (n + 1))
      (ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n)
      (Θ : RDivisor T.idealSheaf.subscheme),
      D.IsAdjunctionBoundary sZ ψ T B'' σZ ρT Θ := by
  classical
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  have hX : IsNormalVariety k sX := ⟨inferInstance, inferInstance⟩
  haveI hproj : IsGrothendieckProjective sZ := hψ.isGrothendieckProjective_target
  haveI : IsProper sZ := hproj.isProper
  have hY : IsNormalVariety k sZ :=
    ⟨@AlgebraicGeometry.IsVariety.mk k _ Z sZ inferInstance inferInstance inferInstance
      inferInstance, inferInstance⟩
  obtain ⟨θ, hθ⟩ := hψ.isBirational.exists_functionField_ringHom
  have hθk := theta_comp_algebraMap hψ.isOver θ hθ
  obtain ⟨θT, hθTk, hθT, hθb, hθTb⟩ := exists_theta_T hψ θ hθ hθk hT
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sZ
  letI := functionFieldAlgebra (S.idealSheaf.subschemeι ≫ sX)
  letI := functionFieldAlgebra (T.idealSheaf.subschemeι ≫ sZ)
  obtain ⟨σZ, hσZ⟩ : ∃ σZ : RationalTopForms sZ (n + 1),
      (letI := θ.toAlgebra
       haveI : IsScalarTower k Z.functionField X.functionField := .of_algebraMap_eq' hθk.symm
       topFormsMap k Z.functionField X.functionField (n + 1) σZ = D.σ) := by
    letI := θ.toAlgebra
    haveI : IsScalarTower k Z.functionField X.functionField := .of_algebraMap_eq' hθk.symm
    exact MMP.Mori.topFormsMap_surjective_of_bijective
      (k := k) (K := Z.functionField) (L := X.functionField) hθb (n + 1) D.σ
  obtain ⟨ρT, hρT⟩ : ∃ ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n,
      (letI := θT.toAlgebra
       haveI : IsScalarTower k T.idealSheaf.subscheme.functionField
         S.idealSheaf.subscheme.functionField := .of_algebraMap_eq' hθTk.symm
       topFormsMap k T.idealSheaf.subscheme.functionField S.idealSheaf.subscheme.functionField n
         ρT = D.ρ) := by
    letI := θT.toAlgebra
    haveI : IsScalarTower k T.idealSheaf.subscheme.functionField
      S.idealSheaf.subscheme.functionField := .of_algebraMap_eq' hθTk.symm
    exact MMP.Mori.topFormsMap_surjective_of_bijective
      (k := k) (K := T.idealSheaf.subscheme.functionField)
      (L := S.idealSheaf.subscheme.functionField) hθTb n D.ρ
  have hres := IsTopFormResidue.transport_of_isBirationalContractionOver hψ θ hθ hθk hT θT hθTk
    hθT D.isTopFormResidue σZ hσZ ρT hρT
  have hP : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Z) :=
    T.idealSheaf.range_subschemeι
  have hP' : T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme) = T.genericPoint :=
    map_genericPoint_eq_of_range _ hP
  have hneg1 := hres.coeff_formDivisor_eq_neg_one hP'
  have hpush : (Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B'')).coeff T = 0 := by
    rw [hψ.coeff_transformDivisor hX.1 hY hT]
    exact coeff_A_add_eq_zero D hB''
  have hsingle : DivisorWithCoeffs.coeff (Finsupp.single T (1 : ℝ) : RDivisor Z) T = 1 := by
    rw [DivisorWithCoeffs.coeff_apply, Finsupp.single_eq_same]
  have hDc : (Divisor.toRDivisor (formDivisor sZ σZ) + Finsupp.single T 1 +
      Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B'')).coeff T = 0 := by
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, hneg1,
      hsingle, hpush]
    norm_num
  obtain ⟨G, hG, -⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hP _
    (hZ.isCartierCombination _) hDc
  refine ⟨σZ, ρT, G - Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT), ?_⟩
  unfold IsAdjunctionBoundary
  refine ⟨hT, θ, hθk, θT, hθTk, hθ, hσZ, hθT, hρT, ?_⟩
  unfold RDivisor.IsDifferent
  rwa [sub_add_cancel]

end MMP.BCHM.NonvanishingPltDatum
