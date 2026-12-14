module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.Arithmetic
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction

/-!
Helpers of card `lem_voc_sections_non_positive`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_voc_sections_non_positive` is a card.
-/

@[expose] public section

namespace Helpers_lem_voc_sections_non_positive

universe u

open CategoryTheory AlgebraicGeometry Opposite
open MMP.Mori




section RationalFunctionsAux

variable {X : Scheme.{u}} [IsIntegral X]

theorem germ_eq_rationalFunctionsEquivFunctionField_symm (U : X.Opens) (s : Γ(X, U))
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

theorem componentGenericPoint_eq (Z : irreducibleComponents X) :
    componentGenericPoint X Z = genericPoint X := by
  have hZ : Z.1 = Set.univ := by
    simpa [irreducibleComponents_eq_singleton] using Z.2
  have h1 := isGenericPoint_componentGenericPoint X Z
  rw [hZ] at h1
  exact h1.eq (genericPoint_spec X)

theorem stalkSpecializes_rationalFunctionsEquivFunctionField_symm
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

theorem valuation_rationalFunctionsEquivFunctionField_symm (E : MMP.Mori.PrimeDivisor X)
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

theorem ordGE_iff (E : MMP.Mori.PrimeDivisor X) (n : ℤ) (φ : X.functionField) :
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
theorem mem_divisorialSubmodule_iff' {X : Scheme.{u}} [IsIntegral X]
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
theorem valuation_eq_exp_ord' {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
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
theorem ord_eq_ord_rationalFunctionsEquivFunctionField' {Y : Scheme.{u}} [IsIntegral Y]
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
theorem coeff_eq_ord_of_isPullback' {X Y : Scheme.{u}} [IsIntegral X]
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
theorem genericPoint_mem_of_dense {X : Scheme.{u}} [IrreducibleSpace X] {U : X.Opens}
    (hU : Dense (U : Set X)) : genericPoint X ∈ U :=
  haveI := IrreducibleSpace.toNonempty (X := X)
  (genericPoint_specializes _).mem_open U.2 hU.nonempty.choose_spec

/-- The point `Spec k(X) ⟶ Y` of a morphism is `Spec k(X) ⟶ X ⟶ Y`. -/
theorem fromFunctionField_toRationalMap_hom' {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) : f.toRationalMap.fromFunctionField = X.fromSpecStalk (genericPoint X) ≫ f :=
  Scheme.PartialMap.fromSpecStalkOfMem_toPartialMap f _

/-- The point `Spec k(X) ⟶ Y` of a partial map defined at the generic point. -/
theorem partialMap_fromFunctionField_eq' {X Y : Scheme.{u}} [IrreducibleSpace X]
    (g : X.PartialMap Y) (hx : genericPoint X ∈ g.domain) :
    g.fromFunctionField = g.domain.fromSpecStalkOfMem (genericPoint X) hx ≫ g.hom := rfl

/-- If `θ` induces `φ` at the generic points and `ψ` is inverse to `φ`, then
`Spec k(X) ⟶ Spec k(Y) ⟶ X` along `θ` and `ψ` is the canonical map. -/
theorem specMap_comp_fromFunctionField_of_isInverse' {X M : Scheme.{u}} [IsIntegral X]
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
theorem specMap_functionFieldMap_fromFunctionField_of_isInverse'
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
theorem functionFieldMap_apply_eq_of_ht {X Y W : Scheme.{u}}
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

theorem isDominant_fromSpecStalk_genericPoint' (X : Scheme.{u}) [IrreducibleSpace X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono (Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩) ?_⟩
  rw [dense_iff_closure_eq, (genericPoint_spec X).def]

/-- On a common model, the two maps to a separated base `S` agree, if `φ` is a map over `S`:
`p ≫ π = q ≫ π_Y`. -/
theorem comp_eq_comp_of_isOver {X Y W S : Scheme.{u}}
    [IsIntegral X] [IsIntegral W] [S.IsSeparated] (φ : X.RationalMap Y)
    (p : W ⟶ X) (q : W ⟶ Y) (h : X.RationalMap W) [IsDominant p]
    (hinv : MMP.Mori.RationalMap.IsInverse p.toRationalMap h) (hcomp : h.compHom q = φ)
    {π : X ⟶ S} {πY : Y ⟶ S} (hover : φ.compHom πY = π.toRationalMap) :
    p ≫ π = q ≫ πY := by
  haveI := isDominant_fromSpecStalk_genericPoint' W
  refine ext_of_isDominant (W.fromSpecStalk (genericPoint W)) ?_
  have key := specMap_functionFieldMap_fromFunctionField_of_isInverse' φ p q h hinv hcomp
  calc W.fromSpecStalk (genericPoint W) ≫ p ≫ π
      = (Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ X.fromSpecStalk (genericPoint X)) ≫ π := by
        rw [functionFieldMap_fromSpecStalk p, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ π.toRationalMap.fromFunctionField := by
        rw [fromFunctionField_toRationalMap_hom', Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (functionFieldMap p)) ≫ φ.fromFunctionField ≫ πY := by
        rw [← hover, MMP.Flips.RationalMap.fromFunctionField_compHom]
    _ = W.fromSpecStalk (genericPoint W) ≫ q ≫ πY := by
        rw [← Category.assoc, key, Category.assoc]

end FunctionFieldAux

section ExceptionalAux

open MMP.Flips in
/-- A prime divisor of `W` exceptional over `Y` (for `q`) has no prime divisor of `Y` with the same
generic point as its image: otherwise its centre would have codimension one. -/
theorem false_of_isExceptionalPrimeDivisor {k : Type u} [Field k] {W Y : Scheme.{u}}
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

variable {T Z : Scheme.{u}} [IsIntegral T] [IsIntegral Z] [CompactSpace T] [CompactSpace Z] [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian Z] [IsNormal Z]

/-- The pull-back of `m D + div ψ` is `m D' + div (r^* ψ)`. -/
theorem isRCartierPullback_principal_add_smul (r : T ⟶ Z) [IsDominant r] {D : RDivisor Z}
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


end Transfer

section Core

variable {k : Type u} [Field k] {X Y W U : Scheme.{u}}

/-- `-⌊z⌋ ≤ n` is `0 ≤ n + z`. -/
theorem neg_floor_le_iff (z : ℝ) (n : ℤ) : -⌊z⌋ ≤ n ↔ 0 ≤ (n : ℝ) + z := by
  rw [neg_le, Int.le_floor]
  push_cast
  constructor <;> intro h <;> linarith



end Core

end Helpers_lem_voc_sections_non_positive
