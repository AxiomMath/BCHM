module
public import MMP.AlgebraicGeometry.Cohomology.LongExactDimensionBounds

/-!
# Restriction to a closed subscheme missing the cosupport of an ideal

Let `X` be a scheme over a field `k`, `𝒥 ⊆ 𝒪_X` the ideal sheaf of a closed subscheme with
support `Z = Supp(𝒪_X / 𝒥)`, `L` an `𝒪_X`-module and `i : C ⟶ X` a closed subscheme with
`Z ∩ C = ∅`; write `𝒪_C` for the `𝒪_X`-module `i_* 𝒪_C`. Then the morphism
`φ : (𝒥 ⊗ L) ⊗ 𝒪_C ⟶ L ⊗ 𝒪_C` induced by the inclusion `𝒥 ⊆ 𝒪_X` is an isomorphism, and
`h⁰(X, (𝒥 ⊗ L) ⊗ 𝒪_C) = h⁰(C, i^* L)`.

On `X \ Z` the ideal `𝒥` is all of `𝒪_X`, and on `X \ C` the module `𝒪_C` vanishes; since
`Z ∩ C = ∅`, the opens `X \ Z` and `X \ C` cover `X`, so `φ` is an isomorphism. Moreover
`L ⊗ i_* 𝒪_C ≅ i_* i^* L`, and `H⁰(X, i_* 𝒢) = H⁰(C, 𝒢)` for every `𝒪_C`-module `𝒢`.

## Main results

* `Intersection.isIso_and_finrank_cohomologyOverField_eq_of_disjoint_support`: the morphism
  `φ : (𝒥 ⊗ L) ⊗ 𝒪_C ⟶ L ⊗ 𝒪_C` is an isomorphism and `h⁰(X, (𝒥 ⊗ L) ⊗ 𝒪_C) = h⁰(C, i^* L)`.

## Implementation notes

* In [BCHM], `X` is a smooth projective variety over `ℂ` and `L = 𝒪_X(B)` for a divisor `B`. The
  isomorphism `φ` and the equality of `h⁰` hold without any hypothesis on the geometry of `X` or
  the invertibility of `L`, so `X` is an arbitrary scheme over a field `k`, with structure
  morphism `f`, and `L` is an arbitrary `𝒪_X`-module; the setting of [BCHM] is recovered with
  `L = Mori.Divisor.divisorialSheaf B`.
* The ideal sheaf `𝒥` is that of a closed subscheme `J : X.IdealSheafData`, as the `𝒪_X`-module
  `Resolution.Bridges.idealSheafModule J` with its inclusion
  `Stacks.IdealSheafSequence.divisorIdealMap J` into `𝒪_X`; its cosupport `Z` is `J.support`.
  The closed subscheme `C` is `C.subschemeι : C.subscheme ⟶ X`, and `𝒪_C` is the pushforward of
  the structure sheaf of `C.subscheme`.
* The morphism `φ` is `((𝒥 ⟶ 𝒪_X) ▷ L ≫ λ_L) ▷ 𝒪_C`, and `h⁰` is the `Module.finrank` of
  `AlgebraicGeometry.cohomologyOverField` in degree `0`, over `k` through `f` on `X` and through
  `C.subschemeι ≫ f` on `C`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace MMP.Intersection

section Helpers

open CategoryTheory.Limits Stacks.ModuleSkyscraper

private theorem whiskerRight_eq_sheafTensor_flip_map {X : Scheme.{u}} (G : X.Modules)
    {A B : X.Modules} (f : A ⟶ B) :
    f ▷ G =
      ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).flip.obj G).map f := by
  rw [← tensorHom_id]
  have := Stacks.SheafOfModules.OnSpace.monoidal_tensorHom X.toRingedSpace f (𝟙 G)
  erw [Category.id_comp, Category.comp_id] at this
  refine this.trans ?_
  erw [Functor.uncurry_obj_map]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The stalk of `φ ▷ N` is, up to the stalk-of-tensor isomorphisms, `φₓ ▷ Nₓ`. -/
private theorem stalk_whiskerRight {X : Scheme.{u}} (x : X) {P Q : X.Modules} (φ : P ⟶ Q)
    (N : X.Modules) :
    (modulesStalkFunctor X x).map (φ ▷ N) =
      (modulesStalkTensorIso x P N).hom ≫
        ((modulesStalkFunctor X x).map φ ▷ (modulesStalkFunctor X x).obj N) ≫
          (modulesStalkTensorIso x Q N).inv := by
  have h := modulesStalkTensorIso_naturality_left x φ N
  have h2 : (modulesStalkFunctor X x).map (φ ▷ N) =
      ((modulesStalkTensorIso x P N).hom ≫
        ((modulesStalkFunctor X x).map φ ▷ (modulesStalkFunctor X x).obj N)) ≫
          (modulesStalkTensorIso x Q N).inv := by
    refine (Iso.eq_comp_inv (modulesStalkTensorIso x Q N)).2 ?_
    exact (congrArg (fun t => (modulesStalkFunctor X x).map t ≫
      (modulesStalkTensorIso x Q N).hom) (whiskerRight_eq_sheafTensor_flip_map N φ)).trans h
  exact h2.trans (Category.assoc _ _ _)

private theorem isZero_tensor_right {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    (hN : IsZero N) : IsZero (M ⊗ N) := by
  rw [ModuleCat.isZero_iff_subsingleton] at hN ⊢
  have : Subsingleton (TensorProduct R M N) := inferInstance
  exact this

private theorem isIso_comp3 {C : Type*} [Category C] {A B B' D : C} (a : A ≅ B) (g : B ⟶ B')
    (b : D ≅ B') [IsIso g] : IsIso (a.hom ≫ g ≫ b.inv) := by
  haveI : IsIso (g ≫ b.inv) := IsIso.comp_isIso
  exact IsIso.comp_isIso

/-- Whiskering on the right by `N` gives an isomorphism as soon as, at every point, either the
stalk of `φ` is an isomorphism or the stalk of `N` vanishes. -/
private theorem isIso_stalk_whiskerRight {X : Scheme.{u}} (x : X) {P Q : X.Modules} (φ : P ⟶ Q)
    (N : X.Modules)
    (h : IsIso ((modulesStalkFunctor X x).map φ) ∨ IsZero ((modulesStalkFunctor X x).obj N)) :
    IsIso ((modulesStalkFunctor X x).map (φ ▷ N)) := by
  rw [stalk_whiskerRight]
  rcases h with h | h
  · haveI := h
    exact isIso_comp3 _ _ _
  · haveI : IsIso ((modulesStalkFunctor X x).map φ ▷ (modulesStalkFunctor X x).obj N) :=
      IsZero.isIso (isZero_tensor_right _ _ h) (isZero_tensor_right _ _ h) _
    exact isIso_comp3 _ _ _

private theorem isZero_stalk_pushforward {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (M : Z.Modules) (x : X) (hx : x ∉ Set.range i) :
    IsZero ((modulesStalkFunctor X x).obj ((Scheme.Modules.pushforward i).obj M)) :=
  ModuleCat.isZero_iff_subsingleton.2 (subsingleton_stalk_pushforward_of_notMemRange' i M x hx)

/-- The inclusion of the ideal sheaf of `J` into `𝒪_X` is an isomorphism on stalks away from the
support of `J`. -/
private theorem isIso_stalk_divisorIdealMap {X : Scheme.{u}} (J : X.IdealSheafData) (x : X)
    (hx : x ∉ (J.support : Set X)) :
    IsIso ((modulesStalkFunctor X x).map (Stacks.IdealSheafSequence.divisorIdealMap J)) := by
  obtain ⟨hz, hS⟩ := Stacks.IdealSheafSequence.divisorIdeal_shortExact J
  haveI h1 := modulesStalkFunctor_preservesFiniteLimits x
  haveI h2 : PreservesFiniteColimits (modulesStalkFunctor X x) := by
    haveI := modulesStalkFunctor_preservesColimits x
    infer_instance
  haveI := modulesStalkFunctor_additive x
  haveI h0 : (modulesStalkFunctor X x).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  have h := @ShortComplex.ShortExact.map_of_exact _ _ _ _ _ _ _ hS (modulesStalkFunctor X x)
    h0 h1 h2
  have hz3 : IsZero ((modulesStalkFunctor X x).obj
      ((Scheme.Modules.pushforward J.subschemeι).obj (𝟙_ _))) :=
    isZero_stalk_pushforward J.subschemeι _ x (by rwa [Scheme.IdealSheafData.range_subschemeι])
  exact (ShortComplex.ShortExact.isIso_f_iff h).2 hz3

private theorem notMem_support_of_mem_range_subschemeι {X : Scheme.{u}}
    {J C : X.IdealSheafData} (hJC : Disjoint J.support C.support) {x : X}
    (hx : x ∈ Set.range C.subschemeι) : x ∉ (J.support : Set X) := by
  intro h
  rw [Scheme.IdealSheafData.range_subschemeι] at hx
  have := hJC.le_bot (show x ∈ J.support ⊓ C.support from ⟨h, hx⟩)
  have h' : x ∈ ((⊥ : TopologicalSpace.Closeds X) : Set X) := this
  rw [TopologicalSpace.Closeds.coe_bot] at h'
  exact h'

private theorem isIso_whiskerRight_pushforward {X : Scheme.{u}} (J C : X.IdealSheafData)
    (hJC : Disjoint J.support C.support) (L : X.Modules) :
    IsIso ((whiskerRight (C := X.Modules)
          (Stacks.IdealSheafSequence.divisorIdealMap J) L ≫ (λ_ L).hom) ▷
        (Scheme.Modules.pushforward C.subschemeι).obj (𝟙_ _)) := by
  refine isIso_of_forall_modulesStalk _ fun x => isIso_stalk_whiskerRight x _ _ ?_
  by_cases hx : x ∈ Set.range C.subschemeι
  · left
    have h1 : IsIso ((modulesStalkFunctor X x).map
        (whiskerRight (C := X.Modules) (Stacks.IdealSheafSequence.divisorIdealMap J) L)) :=
      isIso_stalk_whiskerRight x _ _
        (Or.inl (isIso_stalk_divisorIdealMap J x (notMem_support_of_mem_range_subschemeι hJC hx)))
    have h2 : IsIso ((modulesStalkFunctor X x).map (λ_ L).hom) :=
      ((modulesStalkFunctor X x).mapIso (λ_ L)).isIso_hom
    have h3 : IsIso ((modulesStalkFunctor X x).map
        (whiskerRight (C := X.Modules) (Stacks.IdealSheafSequence.divisorIdealMap J) L) ≫
        (modulesStalkFunctor X x).map (λ_ L).hom) := @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
    exact (Functor.map_comp (modulesStalkFunctor X x) _ _) ▸ h3
  · right
    exact isZero_stalk_pushforward C.subschemeι _ x hx

open Stacks.ProjectionFormula Stacks.RingedSpace RingedSpaceModuleAdjunction in
/-- `𝒪_C ⊗ L ≅ i_* i^* L` for a closed subscheme `i : C ⟶ X` and any `𝒪_X`-module `L`. -/
private theorem nonempty_tensor_pushforward_iso {X : Scheme.{u}} (D : X.IdealSheafData)
    (L : X.Modules) :
    Nonempty (((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)) ⊗ L ≅
      (Scheme.Modules.pushforward D.subschemeι).obj
        ((Scheme.Modules.pullback D.subschemeι).obj L)) := by
  let i := D.subschemeι.toLRSHom.toShHom
  exact ⟨Stacks.AffineProjectionFormula.closedImmersionProjectionFormulaIso D.subschemeι
    (SheafOfModules.unit (structureRingSheaf D.subscheme.toRingedSpace)) L ≪≫
    (pushforwardFunctor i).mapIso (unitTensorIso D.subscheme.toRingedSpace _)⟩

end Helpers

/-- **Restriction to a closed subscheme disjoint from the support of an ideal.** Let `X` be a
scheme over a field `k`, `J` and `C` closed subschemes of `X` with disjoint supports, and `L` an
`𝒪_X`-module. Then the morphism `(𝒥 ⊗ L) ⊗ 𝒪_C ⟶ L ⊗ 𝒪_C` induced by the inclusion `𝒥 ⊆ 𝒪_X` of
the ideal sheaf `𝒥` of `J` is an isomorphism, and `h⁰(X, (𝒥 ⊗ L) ⊗ 𝒪_C) = h⁰(C, L|_C)`. -/
@[mmp "lem_nud_growth_movable_curve_restriction"]
public theorem isIso_and_finrank_cohomologyOverField_eq_of_disjoint_support
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (J C : X.IdealSheafData) (hJC : Disjoint J.support C.support) (L : X.Modules) :
    IsIso ((whiskerRight (C := X.Modules)
          (Stacks.IdealSheafSequence.divisorIdealMap J) L ≫ (λ_ L).hom) ▷
        (Scheme.Modules.pushforward C.subschemeι).obj (𝟙_ _)) ∧
      Module.finrank k (cohomologyOverField k f
          ((Resolution.Bridges.idealSheafModule J ⊗ L) ⊗
            (Scheme.Modules.pushforward C.subschemeι).obj (𝟙_ _)) 0) =
        Module.finrank k (cohomologyOverField k (C.subschemeι ≫ f)
          ((Scheme.Modules.pullback C.subschemeι).obj L) 0) := by
  have hiso := isIso_whiskerRight_pushforward J C hJC L
  refine ⟨hiso, ?_⟩
  obtain ⟨e3⟩ := nonempty_tensor_pushforward_iso C L
  let e : ((Resolution.Bridges.idealSheafModule J ⊗ L) ⊗
            (Scheme.Modules.pushforward C.subschemeι).obj (𝟙_ _)) ≅
      (Scheme.Modules.pushforward C.subschemeι).obj
        ((Scheme.Modules.pullback C.subschemeι).obj L) :=
    asIso ((whiskerRight (C := X.Modules)
          (Stacks.IdealSheafSequence.divisorIdealMap J) L ≫ (λ_ L).hom) ▷
        (Scheme.Modules.pushforward C.subschemeι).obj (𝟙_ _)) ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensorBraiding ⟨X.presheaf, X.IsSheaf⟩).app L).app _ ≪≫
        e3
  rw [finrank_cohomologyOverField_eq_of_iso k f e 0]
  exact (finrank_cohomologyOverField_pushforward_of_isClosedImmersion k C.subschemeι f _ 0).symm

end MMP.Intersection

end
