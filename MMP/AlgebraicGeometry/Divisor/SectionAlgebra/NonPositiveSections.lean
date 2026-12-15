module

public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction

/-!
# Sections under a non-positive birational contraction

Let `π : X ⟶ U` and `π_Y : Y ⟶ U` be projective morphisms of normal varieties, let
`φ : X ⤏ Y` be a birational contraction over `U` and let `D` be an `ℝ`-Cartier divisor on `X`
such that `D' = φ_* D` is `ℝ`-Cartier and `φ` is `D`-non-positive. Identifying the function
fields `k(X) = k(Y)` through `φ`, for every `m ≥ 0` and every open `V ⊆ U` the sections of
`𝒪_X(⌊mD⌋)` over `π⁻¹V` and of `𝒪_Y(⌊mD'⌋)` over `π_Y⁻¹V` are the same rational functions.

## Main results

* `BCHM.RationalMap.IsNonPositive.mem_divisorialSubmodule_roundDown_iff`: a rational function
  `g ∈ k(Y)` is a section of `𝒪_Y(⌊mD'⌋)` over `π_Y⁻¹V` if and only if `φ^* g` is a section of
  `𝒪_X(⌊mD⌋)` over `π⁻¹V`.

## Implementation notes

The identification `k(Y) ≅ k(X)` through `φ` is a ring map `t : k(Y) →+* k(X)` such that the
point `Spec k(X) ⟶ Y` of `φ` at the generic point of `X` is `Spec t` followed by the canonical
`Spec 𝒪_{Y,η_Y} ⟶ Y`; such a `t` exists and is unique, and it is bijective since `φ` is
birational, so the equivalence for every `g ∈ k(Y)` is the equality of the two sets of sections
inside `k(X)`.

A rational function `g` of the integral scheme `Y` is read as a section of the sheaf of rational
functions `𝒦_Y` over `π_Y⁻¹V` by restriction from `Y`, which is where
`Mori.Divisor.divisorialSubmodule` places the sections of `𝒪_Y(⌊mD'⌋)`. When `π⁻¹V` is empty
both conditions hold trivially.

The base `U` is only assumed separated: two morphisms to `U` from a common resolution of `φ`
then agree, since they agree on a dense open. Normality of `U` and finiteness over `k` are not
needed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

section RationalFunctionsAux

variable {X : Scheme.{u}} [IsIntegral X]

private theorem germ_eq_rationalFunctionsEquivFunctionField_symm (U : X.Opens) (s : Γ(X, U))
    (h : genericPoint X ∈ U) (Z : irreducibleComponents X) (hZ : componentGenericPoint X Z ∈ U) :
    (rationalFunctionsEquivFunctionField X).symm (X.presheaf.germ U (genericPoint X) h s) Z =
      X.presheaf.germ U (componentGenericPoint X Z) hZ s := by
  haveI : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  let D : Stacks.Chow.DenseOpen X := ⟨U, U.isOpen.dense ⟨_, h⟩⟩
  have key : (rationalFunctionsEquivFunctionField X).symm (X.presheaf.germ U (genericPoint X) h s)
      = (Stacks.Chow.rationalFunctionsEquivStalks X).1 (Stacks.Chow.ofSection X D s) := by
    rw [RingEquiv.symm_apply_eq, ← (Stacks.Chow.rationalFunctionsEquivFunctionField X).2 D s h]
    change _ = (Stacks.Chow.rationalFunctionsEquivFunctionField X).1
      ((Stacks.Chow.rationalFunctionsEquivStalks X).1.symm _)
    rw [RingEquiv.symm_apply_apply]
  rw [key]
  exact (Stacks.Chow.rationalFunctionsEquivStalks X).2 D s Z hZ

private theorem componentGenericPoint_eq (Z : irreducibleComponents X) :
    componentGenericPoint X Z = genericPoint X := by
  have hZ : Z.1 = Set.univ := by
    simpa [irreducibleComponents_eq_singleton] using Z.2
  have h1 := isGenericPoint_componentGenericPoint X Z
  rw [hZ] at h1
  exact h1.eq (genericPoint_spec X)

private theorem stalkSpecializes_rationalFunctionsEquivFunctionField_symm
    (Z : irreducibleComponents X) (φ : X.functionField) :
    (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes
        (Set.mem_univ (componentGenericPoint X Z)))).hom
      ((rationalFunctionsEquivFunctionField X).symm φ Z) = φ := by
  obtain ⟨U, hx, s, rfl⟩ := X.presheaf.germ_exist (x := genericPoint X) φ
  have hZ : componentGenericPoint X Z ∈ U := (componentGenericPoint_eq Z) ▸ hx
  rw [germ_eq_rationalFunctionsEquivFunctionField_symm U s hx Z hZ,
    TopCat.Presheaf.germ_stalkSpecializes_apply]

end RationalFunctionsAux

section ValuationAux

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

private theorem valuation_rationalFunctionsEquivFunctionField_symm (E : MMP.Mori.PrimeDivisor X)
    (φ : X.functionField) :
    E.valuation ((rationalFunctionsEquivFunctionField X).symm φ E.component) =
      X.ordHom E.genericPoint E.coheight_genericPoint φ := by
  set a := (rationalFunctionsEquivFunctionField X).symm φ E.component
  let ψ := (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes
        (Set.mem_univ (componentGenericPoint X E.component)))).hom
  have hψ : ψ a = φ := stalkSpecializes_rationalFunctionsEquivFunctionField_symm _ φ
  letI := E.toComponent.hom.toAlgebra
  haveI := isFractionRing_stalkToRationalFunctions E.genericPoint_mem_component
  haveI : Ring.KrullDimLE 1 E.localRing := krullDimLE_of_coheight_le E.coheight_genericPoint.le
  let alg1 := IsLocalization.algEquiv (nonZeroDivisors E.localRing)
    (X.presheaf.stalk (componentGenericPoint X E.component)) (FractionRing E.localRing)
  let Eq := (IsLocalization.algEquiv (nonZeroDivisors E.localRing) (FractionRing E.localRing)
    X.functionField).toRingEquiv
  have hEq : ∀ r : E.localRing, Eq (algebraMap E.localRing (FractionRing E.localRing) r) =
      algebraMap E.localRing X.functionField (RingEquiv.refl E.localRing r) := fun r =>
    (IsLocalization.algEquiv (nonZeroDivisors E.localRing) (FractionRing E.localRing)
      X.functionField).commutes r
  have hcomp : Eq (alg1 a) = φ := by
    rw [← hψ]
    have : (Eq.toRingHom.comp alg1.toRingEquiv.toRingHom) = ψ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors E.localRing) ?_
      ext r
      simp only [RingHom.comp_apply]
      change Eq (alg1 (algebraMap _ _ r)) = _
      rw [AlgEquiv.commutes, hEq]
      change _ = ψ ((X.presheaf.stalkSpecializes E.specializes_genericPoint).hom r)
      simp only [ψ]
      rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
      rfl
    exact congrArg (fun f => f a) this
  change Ring.ordFrac E.localRing (alg1 a) = Ring.ordFrac E.localRing φ
  rw [← hcomp]
  exact (Stacks.Chow.ordFrac_congr (RingEquiv.refl E.localRing) Eq hEq (alg1 a)).symm

private theorem ordGE_iff (E : MMP.Mori.PrimeDivisor X) (n : ℤ) (φ : X.functionField) :
    E.OrdGE n ((rationalFunctionsEquivFunctionField X).symm φ E.component) ↔
      φ = 0 ∨ n ≤ X.ord φ E.genericPoint := by
  unfold MMP.Mori.PrimeDivisor.OrdGE
  rw [valuation_rationalFunctionsEquivFunctionField_symm]
  have h0 : (rationalFunctionsEquivFunctionField X).symm φ E.component = 0 ↔ φ = 0 :=
    ⟨fun h => by
      rw [← stalkSpecializes_rationalFunctionsEquivFunctionField_symm E.component φ, h, map_zero],
     fun h => by simp [h]⟩
  rw [h0]
  by_cases hφ : φ = 0
  · simp [hφ]
  · simp only [hφ, false_or]
    rw [(Scheme.ord_eq_iff E.coheight_genericPoint hφ).mp rfl]
    exact WithZero.exp_le_exp

end ValuationAux

/-- On a normal integral scheme, a rational function `g` is a section of `𝒪_X(D)` over `U` exactly
when `ord_E g ≥ -d_E` for every prime divisor `E` meeting `U`. -/
private theorem mem_divisorialSubmodule_iff' {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (D : Divisor X) (U : X.Opens) (g : X.functionField) :
    (rationalFunctionsPresheaf X).map (homOfLE le_top : U ⟶ ⊤).op
        ((rationalFunctionsPresheafTopEquiv X).symm
          ((rationalFunctionsEquivFunctionField X).symm g))
        ∈ D.divisorialSubmodule U ↔
      ∀ E : MMP.Mori.PrimeDivisor X, (E.support ∩ U).Nonempty →
        g = 0 ∨ -D.coeff E ≤ X.ord g E.genericPoint :=
  forall₂_congr fun E _ => ordGE_iff E _ g

/-- The valuation along `F` of a nonzero element `c` of the stalk at the generic point is the
order along `F` of the rational function `c` represents. -/
private theorem valuation_eq_exp_ord' {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (F : MMP.Mori.PrimeDivisor X)
    (c : X.presheaf.stalk (componentGenericPoint X F.component)) (χ : X.functionField)
    (hc : (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes
      (Set.mem_univ (componentGenericPoint X F.component)))).hom c = χ) (hχ : χ ≠ 0) :
    F.valuation c = WithZero.exp (X.ord χ F.genericPoint) := by
  letI := (RationalFunctions.isField_stalk X F.component).toField
  have hcχ : c = (rationalFunctionsEquivFunctionField X).symm χ F.component :=
    RingHom.injective (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes
      (Set.mem_univ (componentGenericPoint X F.component)))).hom
      (hc.trans (stalkSpecializes_rationalFunctionsEquivFunctionField_symm _ χ).symm)
  rw [hcχ, valuation_rationalFunctionsEquivFunctionField_symm,
    (Scheme.ord_eq_iff F.coheight_genericPoint hχ).mp rfl]
  rfl

/-- The order of a unit of `K(Y)` along a prime divisor is that of the rational function. -/
private theorem ord_eq_ord_rationalFunctionsEquivFunctionField' {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (P : MMP.Mori.PrimeDivisor Y)
    (ψ : (RationalFunctions Y)ˣ) :
    P.ord ψ = Y.ord (rationalFunctionsEquivFunctionField Y ψ) P.genericPoint := by
  have hψ : rationalFunctionsEquivFunctionField Y ψ ≠ 0 :=
    (ψ.isUnit.map (rationalFunctionsEquivFunctionField Y)).ne_zero
  have h := valuation_eq_exp_ord' P ((ψ : RationalFunctions Y) P.component) _ (by
    have := stalkSpecializes_rationalFunctionsEquivFunctionField_symm P.component
      (rationalFunctionsEquivFunctionField Y ψ)
    rwa [RingEquiv.symm_apply_apply] at this) hψ
  rw [P.valuation_component] at h
  exact WithZero.exp_injective h

/-- The coefficient along `F` of the pull-back of a Cartier divisor with local equation `ψ` near
`φ(η_F)` is the order of `φ^*ψ` along `F`. -/
private theorem coeff_eq_ord_of_isPullback' {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (φ : X ⟶ Y) [IsDominant φ] {B : Divisor Y}
    {hB : ∀ Z : irreducibleComponents X, φ (componentGenericPoint X Z) ∉ B.supp}
    {B' : Divisor X} (h : B.IsPullback φ hB B') {U : Y.Opens} {ψ : (RationalFunctions Y)ˣ}
    (hψ : B.IsLocalEquation U ψ) (F : MMP.Mori.PrimeDivisor X) (hF : φ F.genericPoint ∈ U) :
    B'.coeff F =
      X.ord (functionFieldMap φ (rationalFunctionsEquivFunctionField Y ψ)) F.genericPoint := by
  have hFU : (F.support ∩ φ ⁻¹ᵁ U).Nonempty := (F.genericPoint_mem_iff (φ ⁻¹ᵁ U)).mp hF
  rw [h U ψ hψ F hFU]
  obtain ⟨W, hW⟩ := exists_mem_irreducibleComponents (φ (componentGenericPoint X F.component))
  have hmem := F.map_componentGenericPoint_mem φ hFU
  obtain ⟨a, ha⟩ := hψ.exists_unit_stalk hmem (hB _) hW
  rw [pullbackComponent_eq hB hψ hmem hW a ha]
  set χ := functionFieldMap φ (rationalFunctionsEquivFunctionField Y ψ)
  have hχ : χ ≠ 0 := (map_ne_zero_iff _ (functionFieldMap φ).injective).mpr
    (ψ.isUnit.map (rationalFunctionsEquivFunctionField Y)).ne_zero
  have h1 := F.valuation_eq_exp_ordUnit
    (Units.map (φ.stalkMap (componentGenericPoint X F.component)).hom.toMonoidHom a)
  rw [valuation_eq_exp_ord' F _ χ ?_ hχ] at h1
  · exact (WithZero.exp_injective h1).symm
  change algebraMap (X.presheaf.stalk (componentGenericPoint X F.component)) X.functionField
    ((φ.stalkMap _).hom a) = χ
  rw [← functionFieldMap_algebraMap_stalk, ← algebraMap_stalkSpecializes
    ((isGenericPoint_componentGenericPoint Y W).specializes hW)]
  change functionFieldMap φ ((Y.presheaf.stalkSpecializes _).hom
    ((stalkToRationalFunctions Y hW).hom a)) = χ
  rw [ha]
  have := stalkSpecializes_rationalFunctionsEquivFunctionField_symm W
    (rationalFunctionsEquivFunctionField Y ψ)
  rw [RingEquiv.symm_apply_apply] at this
  rw [this]

section FunctionFieldAux

/-- The generic point of an irreducible scheme lies in every dense open. -/
private theorem genericPoint_mem_of_dense {X : Scheme.{u}} [IrreducibleSpace X] {U : X.Opens}
    (hU : Dense (U : Set X)) : genericPoint X ∈ U :=
  haveI := IrreducibleSpace.toNonempty (X := X)
  (genericPoint_specializes _).mem_open U.2 hU.nonempty.choose_spec

/-- The point `Spec k(X) ⟶ Y` of a morphism is `Spec k(X) ⟶ X ⟶ Y`. -/
private theorem fromFunctionField_toRationalMap_hom' {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) : f.toRationalMap.fromFunctionField = X.fromSpecStalk (genericPoint X) ≫ f :=
  Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap f _

/-- The point `Spec k(X) ⟶ Y` of a partial map defined at the generic point. -/
private theorem partialMap_fromFunctionField_eq' {X Y : Scheme.{u}} [IrreducibleSpace X]
    (g : X.PartialMap Y) (hx : genericPoint X ∈ g.domain) :
    g.fromFunctionField = g.domain.fromSpecStalkOfMem (genericPoint X) hx ≫ g.hom := rfl

/-- If `θ` induces `φ` at the generic points and `ψ` is inverse to `φ`, then
`Spec k(X) ⟶ Spec k(Y) ⟶ X` along `θ` and `ψ` is the canonical map. -/
private theorem specMap_comp_fromFunctionField_of_isInverse' {X M : Scheme.{u}} [IsIntegral X]
    [IsIntegral M] {φ : X.RationalMap M} {ψ : M.RationalMap X}
    (hinv : MMP.Mori.RationalMap.IsInverse φ ψ) (θ : M.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ M.fromSpecStalk (genericPoint M) =
      φ.fromFunctionField) :
    Spec.map (CommRingCat.ofHom θ) ≫ ψ.fromFunctionField = X.fromSpecStalk (genericPoint X) := by
  obtain ⟨e, he1, he2⟩ := hinv
  have hx : genericPoint X ∈ e.source := genericPoint_mem_of_dense e.dense_source
  have hy : genericPoint M ∈ e.target := genericPoint_mem_of_dense e.dense_target
  have hφ : φ.fromFunctionField = e.source.fromSpecStalkOfMem (genericPoint X) hx ≫
      e.iso.hom ≫ e.target.ι := by
    rw [← he1, Scheme.RationalMap.fromFunctionField_toRationalMap,
      partialMap_fromFunctionField_eq' _ hx]
    rfl
  have hψ : ψ.fromFunctionField = e.target.fromSpecStalkOfMem (genericPoint M) hy ≫
      e.iso.inv ≫ e.source.ι := by
    rw [← he2, Scheme.RationalMap.fromFunctionField_toRationalMap,
      partialMap_fromFunctionField_eq' _ hy]
    rfl
  have c1 : Spec.map (CommRingCat.ofHom θ) ≫ e.target.fromSpecStalkOfMem (genericPoint M) hy =
      e.source.fromSpecStalkOfMem (genericPoint X) hx ≫ e.iso.hom := by
    rw [← cancel_mono e.target.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, hθ, hφ,
      Category.assoc]
  rw [hψ, ← Category.assoc, c1, Category.assoc, Iso.hom_inv_id_assoc,
    Scheme.Opens.fromSpecStalkOfMem_ι]

/-- On a common model `p : W ⟶ X`, `q : W ⟶ Y` of `φ : X ⤏ Y` (with `h` inverse to `p` and
`q = φ ∘ h`), `Spec k(W) ⟶ Spec k(X) ⟶ Y` along `φ` is `Spec k(W) ⟶ W ⟶ Y`. -/
private theorem specMap_functionFieldMap_fromFunctionField_of_isInverse'
    {X Y W : Scheme.{u}}
    [IsIntegral X] [IsIntegral W] (φ : X.RationalMap Y) (p : W ⟶ X) (q : W ⟶ Y)
    (h : X.RationalMap W) [IsDominant p]
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h)
    (hcomp : h.compHom q = φ) :
    Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ φ.fromFunctionField =
      W.fromSpecStalk (genericPoint W) ≫ q := by
  rw [← hcomp, MMP.Flips.RationalMap.fromFunctionField_compHom, ← Category.assoc,
    specMap_comp_fromFunctionField_of_isInverse' hinv _
      ((functionFieldMap_fromSpecStalk p).trans (fromFunctionField_toRationalMap_hom' p).symm)]

/-- The identification `t : k(Y) → k(X)` through `φ` is compatible with the function field maps
of a common model: `p^* (t g) = q^* g`. -/
private theorem functionFieldMap_apply_eq_of_ht {X Y W : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral W] (φ : X.RationalMap Y) (p : W ⟶ X) (q : W ⟶ Y)
    (h : X.RationalMap W) [IsDominant p] [IsDominant q]
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) (hcomp : h.compHom q = φ)
    (t : Y.functionField →+* X.functionField)
    (ht : Spec.map (CommRingCat.ofHom t) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField) (g : Y.functionField) :
    functionFieldMap p (t g) = functionFieldMap q g := by
  have key := specMap_functionFieldMap_fromFunctionField_of_isInverse' φ p q h hinv hcomp
  rw [← ht, ← Category.assoc, ← Spec.map_comp, ← functionFieldMap_fromSpecStalk q,
    cancel_mono, ← CommRingCat.ofHom_comp] at key
  have := Spec.map_injective key
  exact congrArg (fun f => f g) (congrArg (fun f => f.hom) this)

private theorem isDominant_fromSpecStalk_genericPoint' (X : Scheme.{u}) [IrreducibleSpace X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono (Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩) ?_⟩
  rw [dense_iff_closure_eq, (genericPoint_spec X).def]

/-- On a common model, the two maps to a separated base `S` agree, if `φ` is a map over `S`:
`p ≫ π = q ≫ π_Y`. -/
private theorem comp_eq_comp_of_isOver {X Y W S : Scheme.{u}}
    [IsIntegral X] [IsIntegral W] [S.IsSeparated] (φ : X.RationalMap Y)
    (p : W ⟶ X) (q : W ⟶ Y) (h : X.RationalMap W) [IsDominant p]
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) (hcomp : h.compHom q = φ)
    {π : X ⟶ S} {πY : Y ⟶ S} (hover : φ.compHom πY = π.toRationalMap) :
    p ≫ π = q ≫ πY := by
  haveI := isDominant_fromSpecStalk_genericPoint' W
  refine ext_of_isDominant (W.fromSpecStalk (genericPoint W)) ?_
  calc W.fromSpecStalk (genericPoint W) ≫ p ≫ π
      = (Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ X.fromSpecStalk (genericPoint X)) ≫ π := by
        rw [functionFieldMap_fromSpecStalk p, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ π.toRationalMap.fromFunctionField := by
        rw [fromFunctionField_toRationalMap_hom', Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ φ.fromFunctionField ≫ πY := by
        rw [← hover, MMP.Flips.RationalMap.fromFunctionField_compHom]
    _ = W.fromSpecStalk (genericPoint W) ≫ q ≫ πY := by
        rw [← Category.assoc,
          specMap_functionFieldMap_fromFunctionField_of_isInverse' φ p q h hinv hcomp,
          Category.assoc]

end FunctionFieldAux

section ExceptionalAux

open MMP.Flips in
/-- A prime divisor of `W` exceptional over `Y` (for `q`) has no prime divisor of `Y` with the same
generic point as its image: otherwise its centre would have codimension one. -/
private theorem false_of_isExceptionalPrimeDivisor {k : Type u} [Field k] {W Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [CompactSpace Y] [LocallyOfFiniteType sY] {q : W ⟶ Y}
    {G : MMP.Mori.PrimeDivisor W} {Q : MMP.Mori.PrimeDivisor Y}
    (heq : q G.genericPoint = Q.genericPoint) (h : IsExceptionalPrimeDivisor sY q G) : False := by
  obtain ⟨hYn, hf, hp, hex⟩ := h
  change topologicalKrullDim
    ((ProperDivisorOver.mk ⟨W, q, hYn, hf, G⟩ hp).center : Set Y) + 2 ≤
      topologicalKrullDim Y at hex
  rw [ProperDivisorOver.center_eq_toDivisorOver_center,
    MMP.Mori.DivisorOver.center_eq_closure_genericPoint] at hex
  change topologicalKrullDim (closure {q G.genericPoint} : Set Y) + 2 ≤ topologicalKrullDim Y
    at hex
  rw [heq] at hex
  have h1 := topologicalKrullDim_closure_singleton_add_coheight sY Q.genericPoint
  rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint] at h1
  have hne : topologicalKrullDim Y ≠ ⊤ :=
    AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType k sY
  generalize topologicalKrullDim (closure {Q.genericPoint} : Set Y) = a at hex h1
  induction hd : topologicalKrullDim Y using WithBot.recBotCoe with
  | bot =>
    exact ((Order.krullDim_eq_bot_iff.mp hd).false
      (⟨closure {genericPoint Y}, isIrreducible_singleton.closure, isClosed_closure⟩ :
        TopologicalSpace.IrreducibleCloseds Y)).elim
  | coe d =>
    rw [hd] at hex h1
    lift d to ℕ using fun h => hne (by rw [hd, h]; rfl)
    induction a using WithBot.recBotCoe with
    | bot => simp at h1
    | coe a =>
      have h1' : a + 1 = (d : ℕ∞) := by exact_mod_cast h1
      rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl] at hex
      have hex' : a + 2 ≤ (d : ℕ∞) := by exact_mod_cast hex
      have ha : a ≠ ⊤ := fun ha => by simp [ha] at h1'
      lift a to ℕ using ha
      have h1'' : a + 1 = d := by exact_mod_cast h1'
      have hex'' : a + 2 ≤ d := by exact_mod_cast hex'
      omega

end ExceptionalAux

section Transfer

variable {T Z : Scheme.{u}} [IsIntegral T] [IsIntegral Z] [CompactSpace T] [CompactSpace Z]
  [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian Z] [IsNormal Z]

/-- The pull-back of `m D + div ψ` is `m D' + div (r^* ψ)`. -/
private theorem isRCartierPullback_principal_add_smul (r : T ⟶ Z) [IsDominant r] {D : RDivisor Z}
    {G : RDivisor T} (hG : MMP.Flips.IsRCartierPullback r D G) (m : ℝ)
    (ψ : (RationalFunctions Z)ˣ)
    (hψ : ∀ Z' : irreducibleComponents T,
      r (componentGenericPoint T Z') ∉ (principalDivisor ψ).supp) :
    MMP.Flips.IsRCartierPullback r (Divisor.toRDivisor (principalDivisor ψ) + m • D)
      (Divisor.toRDivisor (principalDivisor (pullbackRationalFunction r ψ hψ)) + m • G) := by
  obtain ⟨n, s, L, L', hL, hD, hpb, hG⟩ := hG
  refine ⟨n + 1, Fin.snoc (m • s) 1, Fin.snoc L (principalDivisor ψ),
    Fin.snoc L' (principalDivisor (pullbackRationalFunction r ψ hψ)), fun j => ?_, ?_,
    fun j => ?_, ?_⟩
  · induction j using Fin.lastCases with
    | last => simpa using Divisor.isCartier_principalDivisor ψ
    | cast j => simpa using hL j
  · simp [Fin.sum_univ_castSucc, hD, Finset.smul_sum, smul_smul, add_comm]
  · induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact ⟨hψ, Divisor.isPullback_principalDivisor ψ hψ⟩
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact hpb j
  · simp [Fin.sum_univ_castSucc, hG, Finset.smul_sum, smul_smul, add_comm]

/-- **Effectivity over an open, for a rational function.** Let `r : T ⟶ Z` be a dominant morphism
of normal varieties, `D'` a pull-back of the `ℝ`-Cartier divisor `D` on `Z`, `g ∈ k(Z)` nonzero and
`O ⊆ Z` open. If `ord_P g + m D_P ≥ 0` for every prime divisor `P` of `Z` meeting `O`, then
`ord_F (r^*g) + m D'_F ≥ 0` for every prime divisor `F` of `T` meeting `r⁻¹O`. -/
private theorem ord_add_smul_coeff_nonneg_of_preimage (r : T ⟶ Z) [IsDominant r] {D : RDivisor Z}
    {G : RDivisor T} (hG : MMP.Flips.IsRCartierPullback r D G) {g : Z.functionField} (hg : g ≠ 0)
    (m : ℝ) (O : Z.Opens)
    (hO : ∀ P : MMP.Mori.PrimeDivisor Z, (P.support ∩ (O : Set Z)).Nonempty →
      0 ≤ (Z.ord g P.genericPoint : ℝ) + m * D.coeff P)
    (F : MMP.Mori.PrimeDivisor T) (hF : (F.support ∩ (r ⁻¹ᵁ O : Set T)).Nonempty) :
    0 ≤ (T.ord (functionFieldMap r g) F.genericPoint : ℝ) + m * G.coeff F := by
  let ψ : (RationalFunctions Z)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField Z).symm.toMonoidHom (Units.mk0 g hg)
  have hψ' : rationalFunctionsEquivFunctionField Z ψ = g := by
    simp [ψ]
  have hψ : ∀ Z' : irreducibleComponents T,
      r (componentGenericPoint T Z') ∉ (principalDivisor ψ).supp := fun Z' =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant r _ Z'
  have hpb := isRCartierPullback_principal_add_smul r hG m ψ hψ
  have e1 : ∀ {S : Scheme.{u}} [IsLocallyNoetherian S] [IsNormal S] (A : Divisor S) (B : RDivisor S)
      (P : MMP.Mori.PrimeDivisor S),
      (Divisor.toRDivisor A + m • B).coeff P = ((A.coeff P : ℤ) : ℝ) + m * B.coeff P :=
    fun A B P => rfl
  have h := MMP.Flips.IsRCartierPullback.coeff_nonneg_of_preimage hpb (O := O) (fun P hP => by
    have := hO P hP
    rw [← hψ', ← ord_eq_ord_rationalFunctionsEquivFunctionField'] at this
    rw [e1, coeff_principalDivisor]
    exact this) F hF
  have hc := coeff_eq_ord_of_isPullback' r (Divisor.isPullback_principalDivisor ψ hψ)
    (Divisor.isLocalEquation_principalDivisor ψ ⊤) F trivial
  rw [hψ'] at hc
  rw [e1] at h
  rw [← hc]
  exact h

end Transfer

section Core

variable {k : Type u} [Field k] {X Y W U : Scheme.{u}}

/-- `-⌊z⌋ ≤ n` is `0 ≤ n + z`. -/
private theorem neg_floor_le_iff (z : ℝ) (n : ℤ) : -⌊z⌋ ≤ n ↔ 0 ≤ (n : ℝ) + z := by
  rw [neg_le, Int.le_floor]
  push_cast
  constructor <;> intro h <;> linarith

/-- The strict transform of a prime divisor along a proper birational morphism of normal
varieties: a prime divisor `F` of `T` with the same generic point image, the same coefficient of
the pull-back `r^*D`, and the same orders of rational functions. -/
private theorem exists_strictTransform {sZ : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] (hZ : IsNormalVariety k sZ) {r : W ⟶ X} (hT : IsNormalVariety k (r ≫ sZ))
    [IsProper r] [IsDominant r] (hr : IsBirationalMorphism r) {D : RDivisor X} {DT : RDivisor W}
    (h : MMP.Flips.IsRCartierPullback r D DT) (P : MMP.Mori.PrimeDivisor X) :
    ∃ F : MMP.Mori.PrimeDivisor W, r F.genericPoint = P.genericPoint ∧
      DT.coeff F = D.coeff P ∧
      ∀ g : X.functionField, W.ord (functionFieldMap r g) F.genericPoint =
        X.ord g P.genericPoint := by
  obtain ⟨F, heq, hiso, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hZ hT hr P
  refine ⟨F, heq, ?_, fun g => ?_⟩
  · have h1 := MMP.Flips.transformDivisor_of_isRCartierPullback hZ hT hr h
    have h3 := htr (R := ℝ) DT
    rw [h1] at h3
    exact h3.symm
  · haveI := hiso
    exact MMP.Positivity.ord_functionFieldMap_of_isIso r F P heq g

/-- **The comparison on a common resolution.** Let `p : W ⟶ X`, `q : W ⟶ Y` be proper birational
morphisms of normal varieties with `p ≫ π = q ≫ π_Y`, `p^* D = q^* D' + E` with `E ≥ 0` and every
component of `E` exceptional over `Y`, and `g_X ∈ k(X)`, `g_Y ∈ k(Y)` with `p^* g_X = q^* g_Y`.
Then `g_X` is a section of `𝒪_X(⌊mD⌋)` over `π⁻¹V` if and only if `g_Y` is a section of
`𝒪_Y(⌊mD'⌋)` over `π_Y⁻¹V`, in terms of orders along prime divisors. -/
private theorem forall_ord_iff_of_resolution {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {p : W ⟶ X} {q : W ⟶ Y} [IsProper p] [IsProper q] [IsDominant p] [IsDominant q]
    (hWp : IsNormalVariety k (p ≫ sX)) (hWq : IsNormalVariety k (q ≫ sY))
    (hpb : IsBirationalMorphism p) (hqb : IsBirationalMorphism q)
    {π : X ⟶ U} {πY : Y ⟶ U} (hpq : p ≫ π = q ≫ πY)
    {D : RDivisor X} {D' : RDivisor Y} {pD qD' : RDivisor W}
    (hpD : MMP.Flips.IsRCartierPullback p D pD) (hqD : MMP.Flips.IsRCartierPullback q D' qD')
    (hE : 0 ≤ pD - qD')
    (hexc : ∀ G : MMP.Mori.PrimeDivisor W, (pD - qD').coeff G ≠ 0 →
      MMP.Flips.IsExceptionalPrimeDivisor sY q G)
    (m : ℕ) (V : U.Opens) {gX : X.functionField} {gY : Y.functionField}
    (hg : functionFieldMap p gX = functionFieldMap q gY) :
    (∀ P : MMP.Mori.PrimeDivisor X, (P.support ∩ (π ⁻¹ᵁ V : X.Opens)).Nonempty →
        gX = 0 ∨ -⌊(m : ℝ) * D.coeff P⌋ ≤ X.ord gX P.genericPoint) ↔
      ∀ Q : MMP.Mori.PrimeDivisor Y, (Q.support ∩ (πY ⁻¹ᵁ V : Y.Opens)).Nonempty →
        gY = 0 ∨ -⌊(m : ℝ) * D'.coeff Q⌋ ≤ Y.ord gY Q.genericPoint := by
  have hcomm : ∀ x : W, π (p x) = πY (q x) := fun x => congrArg (fun f : W ⟶ U => f x) hpq
  have hM : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor
  · intro hXc Q hQ
    by_cases hgY : gY = 0
    · exact Or.inl hgY
    right
    have hgX : gX ≠ 0 := fun h0 => hgY
      ((map_eq_zero_iff _ (functionFieldMap q).injective).mp (by rw [← hg, h0, map_zero]))
    obtain ⟨F, heq, hcoef, hord⟩ := exists_strictTransform hY hWq hqb hqD Q
    have hFp : (F.support ∩ (p ⁻¹ᵁ (π ⁻¹ᵁ V) : W.Opens)).Nonempty := by
      refine (F.genericPoint_mem_iff _).mp ?_
      have hQ' : πY Q.genericPoint ∈ V := (Q.genericPoint_mem_iff (πY ⁻¹ᵁ V)).mpr hQ
      change π (p F.genericPoint) ∈ V
      rw [hcomm, heq]
      exact hQ'
    have hO : ∀ P : MMP.Mori.PrimeDivisor X, (P.support ∩ ((π ⁻¹ᵁ V : X.Opens) : Set X)).Nonempty →
        0 ≤ (X.ord gX P.genericPoint : ℝ) + (m : ℝ) * D.coeff P := fun P hP => by
      rcases hXc P hP with h0 | hle
      · exact absurd h0 hgX
      · exact (neg_floor_le_iff ((m : ℝ) * D.coeff P) _).mp hle
    have key := ord_add_smul_coeff_nonneg_of_preimage p hpD hgX (m : ℝ) (π ⁻¹ᵁ V) hO F hFp
    rw [hg, hord] at key
    have hE0 : (pD - qD').coeff F = 0 := by
      by_contra h
      exact false_of_isExceptionalPrimeDivisor sY heq (hexc F h)
    have h1 : pD.coeff F = qD'.coeff F := sub_eq_zero.mp hE0
    rw [h1, hcoef] at key
    exact (neg_floor_le_iff _ _).mpr key
  · intro hYc P hP
    by_cases hgX : gX = 0
    · exact Or.inl hgX
    right
    have hgY : gY ≠ 0 := fun h0 => hgX
      ((map_eq_zero_iff _ (functionFieldMap p).injective).mp (by rw [hg, h0, map_zero]))
    obtain ⟨F, heq, hcoef, hord⟩ := exists_strictTransform hX hWp hpb hpD P
    have hFq : (F.support ∩ (q ⁻¹ᵁ (πY ⁻¹ᵁ V) : W.Opens)).Nonempty := by
      refine (F.genericPoint_mem_iff _).mp ?_
      have hP' : π P.genericPoint ∈ V := (P.genericPoint_mem_iff (π ⁻¹ᵁ V)).mpr hP
      change πY (q F.genericPoint) ∈ V
      rw [← hcomm, heq]
      exact hP'
    have hO : ∀ Q : MMP.Mori.PrimeDivisor Y, (Q.support ∩ ((πY ⁻¹ᵁ V : Y.Opens) : Set Y)).Nonempty →
        0 ≤ (Y.ord gY Q.genericPoint : ℝ) + (m : ℝ) * D'.coeff Q := fun Q hQ => by
      rcases hYc Q hQ with h0 | hle
      · exact absurd h0 hgY
      · exact (neg_floor_le_iff ((m : ℝ) * D'.coeff Q) _).mp hle
    have key := ord_add_smul_coeff_nonneg_of_preimage q hqD hgY (m : ℝ) (πY ⁻¹ᵁ V) hO F hFq
    rw [← hg, hord] at key
    have h1 : 0 ≤ pD.coeff F - qD'.coeff F := hE F
    have h2 : 0 ≤ (X.ord gX P.genericPoint : ℝ) + (m : ℝ) * D.coeff P := by
      rw [← hcoef]
      nlinarith
    exact (neg_floor_le_iff _ _).mpr h2

end Core

end MMP.Mori

namespace MMP.BCHM.RationalMap

open MMP.Mori

/-- **Sections under a non-positive birational contraction.** Let `φ : X ⤏ Y` be a
`D`-non-positive birational contraction over `U` of normal varieties, and `t : k(Y) → k(X)` the
identification of function fields through `φ`. For every `m ≥ 0`, every open `V ⊆ U` and every
`g ∈ k(Y)`, `t g` is a section of `𝒪_X(⌊mD⌋)` over `π⁻¹V` if and only if `g` is a section of
`𝒪_Y(⌊m φ_* D⌋)` over `π_Y⁻¹V`. -/
@[mmp "lem_voc_sections_non_positive"]
public theorem IsNonPositive.mem_divisorialSubmodule_roundDown_iff {k : Type u} [Field k]
    {X Y U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [U.IsSeparated]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {D : RDivisor X}
    (hφ : IsNonPositive sX sY π πY φ D)
    (t : Y.functionField →+* X.functionField)
    (ht : Spec.map (CommRingCat.ofHom t) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    (m : ℕ) (V : U.Opens) (g : Y.functionField) :
    (rationalFunctionsPresheaf X).map (homOfLE le_top : π ⁻¹ᵁ V ⟶ ⊤).op
        ((rationalFunctionsPresheafTopEquiv X).symm
          ((rationalFunctionsEquivFunctionField X).symm (t g)))
        ∈ (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSubmodule (π ⁻¹ᵁ V) ↔
      (rationalFunctionsPresheaf Y).map (homOfLE le_top : πY ⁻¹ᵁ V ⟶ ⊤).op
          ((rationalFunctionsPresheafTopEquiv Y).symm
            ((rationalFunctionsEquivFunctionField Y).symm g))
        ∈ (DivisorWithCoeffs.roundDown
            ((m : ℝ) • Mori.RationalMap.transformDivisor φ D)).divisorialSubmodule
            (πY ⁻¹ᵁ V) := by
  obtain ⟨W, p, q, hres, hLN, hNW, pD, qD', hpD, hqD, hE, hexc⟩ := hφ.exists_commonResolution
  obtain ⟨h, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  have hover := hφ.isBirationalContractionOver.isOver
  have hWp : IsNormalVariety k (p ≫ sX) := hres.isNormalVariety
  have hWq : IsNormalVariety k (q ≫ sY) := hres.comp_eq_comp ▸ hWp
  haveI := hLN
  haveI := hNW
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : QuasiCompact sY := hY.1.toQuasiCompact
  haveI : QuasiCompact (p ≫ sX) := hWp.1.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  have hpq : p ≫ π = q ≫ πY := comp_eq_comp_of_isOver φ p q h hinv hcomp hover
  have hg := functionFieldMap_apply_eq_of_ht φ p q h hinv hcomp t ht g
  have hc : ∀ {Z : Scheme.{u}} [IsLocallyNoetherian Z] [IsNormal Z] (E : MMP.Mori.PrimeDivisor Z)
      (B : RDivisor Z), (DivisorWithCoeffs.roundDown ((m : ℝ) • B)).coeff E =
        ⌊(m : ℝ) * B.coeff E⌋ := fun E B => by
    rw [DivisorWithCoeffs.coeff_roundDown]
    simp only [DivisorWithCoeffs.coeff, Finsupp.smul_apply, smul_eq_mul]
  rw [mem_divisorialSubmodule_iff', mem_divisorialSubmodule_iff']
  simp only [hc]
  have ht0 : t g = 0 ↔ g = 0 := map_eq_zero_iff _ t.injective
  have key := forall_ord_iff_of_resolution hX hY hWp hWq hres.isBirationalMorphism_fst
    hres.isBirationalMorphism_snd hpq hpD hqD hE hexc m V hg
  simpa only [ht0] using key

end MMP.BCHM.RationalMap
