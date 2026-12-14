module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Cohomology.LongExactDimensionBounds
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafCoherent
public import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.Positivity.BigNefCartier

/-!
# An ideal sheaf twisted by a divisorial sheaf

Let `X` be a smooth proper variety over `ℂ`, `𝒥 ⊆ 𝒪_X` a coherent ideal sheaf and `B` a divisor
on `X`. Put `ℱ = 𝒥 ⊗ 𝒪_X(B)`. Then `ℱ` is coherent, the morphism
`u : ℱ ⟶ 𝒪_X ⊗ 𝒪_X(B) ≅ 𝒪_X(B)` induced by the inclusion `𝒥 ⊆ 𝒪_X` is injective, and
`H⁰(X, ℱ)` is finite-dimensional with `h⁰(X, ℱ) ≤ h⁰(X, 𝒪_X(B))`. Injectivity holds because
`𝒪_X(B)` is invertible on the smooth variety `X`, hence flat; the bound follows since `u` is
injective on global sections and `H⁰(X, 𝒪_X(B))` is finite-dimensional on the proper `X`.

## Main results

* `finrank_cohomologyOverField_ideal_tensor_divisorialSheaf_le`: `𝒥 ⊗ 𝒪_X(B)` is coherent, `u`
  is a monomorphism, and `h⁰(X, 𝒥 ⊗ 𝒪_X(B)) ≤ h⁰(X, 𝒪_X(B))`.

## Implementation notes

* The ideal sheaf `𝒥 ⊆ 𝒪_X` is a coherent `𝒪_X`-module `J` together with a monomorphism
  `ι : J ⟶ 𝒪_X`, the unit `𝟙_ X.Modules` of the tensor product of `𝒪_X`-modules. The morphism `u`
  is `ι ▷ 𝒪_X(B)` followed by the left unitor `𝒪_X ⊗ 𝒪_X(B) ≅ 𝒪_X(B)`.
* `H⁰(X, ℱ)` is `AlgebraicGeometry.cohomologyOverField ℂ sX ℱ 0`, a `ℂ`-vector space through the
  structure morphism `sX`, and `h⁰(X, 𝒪_X(B))` is `Mori.Divisor.h0`, the dimension of the space
  of global sections `{0} ∪ {φ ∈ ℂ(X)^× : div φ + B ≥ 0}` of the divisorial sheaf.
* In [BCHM] `X` is projective; only properness is used, so `X` is assumed proper. The instances
  `IsLocallyNoetherian X` and `IsNormal X` follow from smoothness and are assumed because
  `Mori.Divisor.divisorialSheaf` is defined under them.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace MMP.Mori.Divisor

private theorem mono_of_eqToHom_comp {C : Type*} [Category C] {P P' Q Q' : C} (p : P' = P)
    (q : Q = Q') (g : P ⟶ Q) (k : P' ⟶ Q') (h : eqToHom p ≫ g ≫ eqToHom q = k) (hk : Mono k) :
    Mono g := by
  subst p q
  simp at h
  subst h
  exact hk

/-- On a smooth scheme every divisor is Cartier. -/
private theorem isCartier_of_isSmoothScheme_aux {V : Scheme.{0}} {sV : V ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian V] [IsNormal V] (hsm : MMP.Mori.IsSmoothScheme sV) (D : Divisor V) :
    D.IsCartier := by
  induction D using Finsupp.induction_linear with
  | zero => exact Divisor.isCartier_zero
  | add f g hf hg => exact hf.add hg
  | single E n =>
    simpa [Finsupp.smul_single] using
      (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hsm E).zsmul n

private theorem scalarsToGlobalSections_eq_appLE {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) :
    MMP.Mori.scalarsToGlobalSections k sX =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom := by
  have : sX.appLE ⊤ ⊤ (by simp) = sX.appTop := by
    simp [Scheme.Hom.appLE]
    exact Category.comp_id _
  rw [this]
  rfl

/-- Twisting a monomorphism by an invertible `𝒪_X`-module gives a monomorphism. -/
private theorem mono_whiskerRight_of_isInvertible {X : Scheme.{0}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] {A B : X.Modules} (f : A ⟶ B)
    [Mono f] : Mono (f ▷ L) := by
  let F : X.Modules ⥤ X.Modules :=
    (Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).flip.obj L
  haveI : F.IsEquivalence :=
    (Stacks.SheafOfModules.Invertible.isInvertible_iff_tensorRightFunctor_isEquivalence
      X.presheaf X.ringCatSheaf.2 L).1 inferInstance
  have hF : Mono (F.map f) := inferInstance
  have h := Stacks.SheafOfModules.OnSpace.monoidal_tensorHom X.toRingedSpace f (𝟙 L)
  rw [← tensorHom_id]
  refine mono_of_eqToHom_comp _ _ _ _ h ?_
  have hid := CategoryTheory.Functor.map_id
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj B) L
  have hiso : IsIso (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj B).map (𝟙 L)) :=
    cast (congrArg IsIso hid.symm) (inferInstance : IsIso (𝟙 _))
  have h1 : Mono (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).map f).app L) := hF
  change Mono (((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).map f).app L ≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj B).map (𝟙 L))
  exact mono_comp _ _

/-- `h⁰` is monotone along a monomorphism of `𝒪_X`-modules with finite-dimensional `H⁰`. -/
private theorem finrank_cohomologyOverField_zero_le_of_mono {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) {A B : X.Modules} (u : A ⟶ B) [Mono u]
    [FiniteDimensional k (cohomologyOverField k f B 0)] :
    Module.finrank k (cohomologyOverField k f A 0) ≤
      Module.finrank k (cohomologyOverField k f B 0) := by
  obtain ⟨-, hinj, -, -, -⟩ :=
    exists_cohomologyOverField_longExactSequence k f (ShortComplex.shortExact_mk_cokernel_π u)
  exact LinearMap.finrank_le_finrank_of_injective hinj

/-- `h⁰(X, 𝒪_X(B))` is the dimension of `H⁰(X, 𝒪_X(B))`. -/
private theorem finrank_cohomologyOverField_zero_divisorialSheaf {X : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] (sX : X ⟶ Spec (.of ℂ)) (B : Divisor X) :
    Module.finrank ℂ (cohomologyOverField ℂ sX B.divisorialSheaf 0) = B.h0 ℂ sX := by
  rw [(cohomologyOverFieldZeroLinearIso ℂ sX B.divisorialSheaf).toLinearEquiv.finrank_eq,
    Divisor.h0, scalarsToGlobalSections_eq_appLE]
  rfl

/-- **A coherent ideal sheaf twisted by a divisor.** Let `X` be a smooth proper variety over `ℂ`,
`ι : 𝒥 ⟶ 𝒪_X` a coherent ideal sheaf and `B` a divisor on `X`. Then `𝒥 ⊗ 𝒪_X(B)` is coherent,
the induced morphism `𝒥 ⊗ 𝒪_X(B) ⟶ 𝒪_X ⊗ 𝒪_X(B) ≅ 𝒪_X(B)` is a monomorphism, and
`H⁰(X, 𝒥 ⊗ 𝒪_X(B))` is finite-dimensional with `h⁰(X, 𝒥 ⊗ 𝒪_X(B)) ≤ h⁰(X, 𝒪_X(B))`. -/
@[mmp "lem_nud_growth_movable_twisted_ideal"]
public theorem finrank_cohomologyOverField_ideal_tensor_divisorialSheaf_le
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsProper sX]
    [IsLocallyNoetherian X] [IsNormal X]
    (J : X.Modules) [J.IsCoherent] (ι : J ⟶ 𝟙_ X.Modules) [Mono ι] (B : Divisor X) :
    (J ⊗ B.divisorialSheaf).IsCoherent ∧
      Mono (ι ▷ B.divisorialSheaf ≫ (λ_ B.divisorialSheaf).hom) ∧
      FiniteDimensional ℂ (cohomologyOverField ℂ sX (J ⊗ B.divisorialSheaf) 0) ∧
      Module.finrank ℂ (cohomologyOverField ℂ sX (J ⊗ B.divisorialSheaf) 0) ≤ B.h0 ℂ sX := by
  haveI hv : MMP.Mori.IsVariety ℂ sX := inferInstance
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hsm : MMP.Mori.IsSmoothScheme sX := (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  have hcart : B.IsCartier := isCartier_of_isSmoothScheme_aux hsm B
  haveI hinv := hcart.isInvertibleModule_divisorialSheaf
  haveI hBcoh : B.divisorialSheaf.IsCoherent :=
    (MMP.Threefold.isCoherent_divisorialSheaf_and_isIso_divisorialSheafTensorMul sX hv B 0).1
  haveI hFcoh : (J ⊗ B.divisorialSheaf).IsCoherent :=
    AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible X J B.divisorialSheaf
  haveI hmono1 : Mono (ι ▷ B.divisorialSheaf) :=
    mono_whiskerRight_of_isInvertible B.divisorialSheaf ι
  haveI hmono : Mono (ι ▷ B.divisorialSheaf ≫ (λ_ B.divisorialSheaf).hom) := inferInstance
  have hfinF : FiniteDimensional ℂ (cohomologyOverField ℂ sX (J ⊗ B.divisorialSheaf) 0) :=
    (MMP.finiteDimensional_and_isZero_cohomologyOverField_of_isProper ℂ sX
      (J ⊗ B.divisorialSheaf)).1 0
  have hfinB : FiniteDimensional ℂ (cohomologyOverField ℂ sX B.divisorialSheaf 0) :=
    (MMP.finiteDimensional_and_isZero_cohomologyOverField_of_isProper ℂ sX
      B.divisorialSheaf).1 0
  refine ⟨hFcoh, hmono, hfinF, ?_⟩
  rw [← finrank_cohomologyOverField_zero_divisorialSheaf sX B]
  exact finrank_cohomologyOverField_zero_le_of_mono sX
    (ι ▷ B.divisorialSheaf ≫ (λ_ B.divisorialSheaf).hom)

end MMP.Mori.Divisor

end
