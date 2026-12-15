module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.SemiampleBaseTwist
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.KoszulComplex
public import MMP.AlgebraicGeometry.Cohomology.CastelnuovoMumford.KoszulExact
public import MMP.Algebra.Homology.ResolutionDirectImageSurjective

/-!
# Mumford's step: surjectivity of multiplication maps

Let `f : X ⟶ Y` be a morphism of schemes, `A` an invertible `𝒪_X`-module and
`s₁, …, s_N ∈ Γ(X, A)` global sections generating `A`, i.e. with `𝒪_X^N ⟶ A`,
`eⱼ ↦ sⱼ`, surjective. Let `𝓕` be an `𝒪_X`-module and `m ∈ ℤ` with
`R^i f_*(𝓕 ⊗ A^{⊗(m - i)}) = 0` for every `i > 0`. Then the map
`⊕ⱼ f_*(𝓕 ⊗ A^{⊗m}) ⟶ f_*(𝓕 ⊗ A^{⊗(m + 1)})` whose `j`-th component is `f_*` of
multiplication by `sⱼ` is an epimorphism of `𝒪_Y`-modules.

The proof tensors the Koszul complex of `𝒪_X^N ⟶ A`, which is exact because the cosection is
surjective, with `𝓕 ⊗ A^{⊗(m + 1)}`, and chases the resulting resolution of
`𝓕 ⊗ A^{⊗(m + 1)}` through the long exact sequences of the higher direct images.

## Main results

* `epi_sigmaDesc_pushforward_of_isZero_rightDerived_tensorPowModule`: the multiplication map
  `⊕ⱼ f_*(𝓕 ⊗ A^{⊗m}) ⟶ f_*(𝓕 ⊗ A^{⊗(m + 1)})` is an epimorphism.

## Implementation notes

Lazarsfeld works over `ℂ` with a finite-dimensional vector space `W` and a surjection
`u : W ⊗_ℂ 𝒪_X ⟶ A`. Choosing a basis `(wⱼ)_{j ∈ ι}` of `W` identifies `W ⊗_ℂ 𝒪_X` with the
coproduct `∐_ι 𝒪_X`, `u` with `Sigma.desc s` for the global sections `sⱼ = u(wⱼ ⊗ 1)`, and
`W ⊗_ℂ f_*(𝓕 ⊗ A^{⊗m})` with `∐_ι f_*(𝓕 ⊗ A^{⊗m})`; the map induced by `u` is then
`Sigma.desc` of the pushed-forward multiplication maps. In this form the ground field plays no
role and is dropped, as are the base schemes' structure morphisms; the family of sections is
indexed by an arbitrary finite type.

A global section `sⱼ` is a morphism `𝒪_X ⟶ A`. Multiplication by `sⱼ` on `A^{⊗m}` is
`A^{⊗m} ≅ A^{⊗m} ⊗ 𝒪_X ⟶ A^{⊗m} ⊗ A^{⊗1} ≅ A^{⊗(m + 1)}`, built from the right unitor
`Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor`, `Stacks.Ample.tensorPowModuleOneIso`
and `Stacks.Ample.tensorPowModuleAddIso`; it is then tensored on the left with `𝓕`. Tensor
products are `Stacks.RelativeVeryAmple.tensorModules`, the sheafified tensor product, and the
integer powers `A^{⊗n}` are `Stacks.Ample.tensorPowModule`. The higher direct image `R^i f_*`
is Mathlib's right derived functor `(Scheme.Modules.pushforward f).rightDerived i`.

The proof indexes the sections by `ULift (Fin n)` (a finite linearly ordered type in the universe
of `X`), applies the exactness of the Koszul complex `Positivity.koszulComplex` tensored with
`𝓕 ⊗ A^{⊗(m + 1)}`, and compares the component of its first differential at the `j`-th summand
with multiplication by `sⱼ` using only the naturality of the braiding, the associator and the
unitors (so that no coherence between the isomorphisms `A^{⊗n} ⊗ A^{⊗k} ≅ A^{⊗(n + k)}` is
needed).

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry I*][Lazarsfeld2004], proof of
  Theorem 1.8.5
-/

universe u v

open CategoryTheory Limits AlgebraicGeometry Stacks.Ample Stacks.RelativeVeryAmple

namespace MMP

namespace MumfordStep

section MumfordHelpers

open MonoidalCategory MMP.Positivity

section Generic

variable {C : Type*} [Category C] [MonoidalCategory C]

private theorem step_eq_gen {G G' N N' L : C} (a : G ≅ L) (b : G' ≅ 𝟙_ C) (g : G ⟶ G')
    (t : L ⟶ 𝟙_ C) (hg : g ≫ b.hom = a.hom ≫ t) (r : N ⟶ N') (θ₀ : N' ≅ 𝟙_ C) :
    ((a.hom ▷ N) ≫ (L ◁ (r ≫ θ₀.hom)) ≫ (ρ_ L).hom) ≫ t =
      (g ▷ N ≫ G' ◁ r) ≫ ((b.hom ▷ N') ≫ (𝟙_ C ◁ θ₀.hom) ≫ (λ_ (𝟙_ C)).hom) := by
  have h1 : G' ◁ r ≫ b.hom ▷ N' = b.hom ▷ N ≫ 𝟙_ C ◁ r := whisker_exchange b.hom r
  have h2 : t ▷ N ≫ 𝟙_ C ◁ (r ≫ θ₀.hom) = L ◁ (r ≫ θ₀.hom) ≫ t ▷ 𝟙_ C :=
    (whisker_exchange t (r ≫ θ₀.hom)).symm
  calc ((a.hom ▷ N) ≫ (L ◁ (r ≫ θ₀.hom)) ≫ (ρ_ L).hom) ≫ t
      = (a.hom ▷ N) ≫ (L ◁ (r ≫ θ₀.hom)) ≫ (t ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
        simp
    _ = (a.hom ▷ N) ≫ (t ▷ N) ≫ (𝟙_ C ◁ (r ≫ θ₀.hom)) ≫ (λ_ (𝟙_ C)).hom := by
        rw [← Category.assoc (L ◁ _), ← h2, unitors_equal]
        simp
    _ = ((a.hom ≫ t) ▷ N) ≫ (𝟙_ C ◁ (r ≫ θ₀.hom)) ≫ (λ_ (𝟙_ C)).hom := by
        simp [comp_whiskerRight]
    _ = ((g ≫ b.hom) ▷ N) ≫ (𝟙_ C ◁ (r ≫ θ₀.hom)) ≫ (λ_ (𝟙_ C)).hom := by rw [hg]
    _ = (g ▷ N ≫ G' ◁ r) ≫ ((b.hom ▷ N') ≫ (𝟙_ C ◁ θ₀.hom) ≫ (λ_ (𝟙_ C)).hom) := by
        rw [comp_whiskerRight, Category.assoc, Category.assoc, ← Category.assoc (G' ◁ r), h1]
        simp

private theorem step_eq_gen' {G G' N N' L : C} (a : G ≅ 𝟙_ C) (b : G' ≅ 𝟙_ C) (g : G ⟶ G')
    (t : L ⟶ 𝟙_ C) (hg : g ≫ b.hom = a.hom) (r : N ⟶ N') (θ₁ : N ≅ L) (θ₀ : N' ≅ 𝟙_ C)
    (h : θ₁.hom ≫ t = r ≫ θ₀.hom) :
    ((a.hom ▷ N) ≫ (𝟙_ C ◁ θ₁.hom) ≫ (λ_ L).hom) ≫ t =
      (g ▷ N ≫ G' ◁ r) ≫ ((b.hom ▷ N') ≫ (𝟙_ C ◁ θ₀.hom) ≫ (λ_ (𝟙_ C)).hom) := by
  have h1 : G' ◁ r ≫ b.hom ▷ N' = b.hom ▷ N ≫ 𝟙_ C ◁ r := whisker_exchange b.hom r
  calc ((a.hom ▷ N) ≫ (𝟙_ C ◁ θ₁.hom) ≫ (λ_ L).hom) ≫ t
      = (a.hom ▷ N) ≫ (𝟙_ C ◁ θ₁.hom) ≫ (𝟙_ C ◁ t) ≫ (λ_ (𝟙_ C)).hom := by
        simp
    _ = (a.hom ▷ N) ≫ (𝟙_ C ◁ (r ≫ θ₀.hom)) ≫ (λ_ (𝟙_ C)).hom := by
        rw [← Category.assoc (𝟙_ C ◁ θ₁.hom), ← whiskerLeft_comp, h]
    _ = ((g ≫ b.hom) ▷ N) ≫ (𝟙_ C ◁ (r ≫ θ₀.hom)) ≫ (λ_ (𝟙_ C)).hom := by rw [hg]
    _ = (g ▷ N ≫ G' ◁ r) ≫ ((b.hom ▷ N') ≫ (𝟙_ C ◁ θ₀.hom) ≫ (λ_ (𝟙_ C)).hom) := by
        rw [comp_whiskerRight, Category.assoc, Category.assoc, ← Category.assoc (G' ◁ r), h1]
        simp

private theorem comp_cancel {P Q R S : C} (g : P ⟶ Q) (a : Q ⟶ R) (D : R ⟶ S) (w : S ≅ S) :
    g ≫ (a ≫ D ≫ w.hom) ≫ w.inv = (g ≫ a) ≫ D := by
  simp

/-- The contraction `t_s : L ⟶ 𝟙` by a section `s`, tensored with `Y` and followed by the
unitor, is `s ▷ (L ⊗ Y)` up to isomorphisms independent of `s`. -/
private theorem comp_tc_whiskerRight {A A0 A1 L : C} (a₀ : L ≅ A0 ⊗ L) (z : A0 ≅ 𝟙_ C)
    (o : A ≅ A1) (b₀ : A1 ⊗ L ≅ 𝟙_ C) (Y : C) :
    ∃ (U : L ⊗ Y ≅ 𝟙_ C ⊗ (L ⊗ Y)) (V : A ⊗ (L ⊗ Y) ≅ Y), ∀ s : 𝟙_ C ⟶ A,
      ((a₀.hom ≫ ((z.hom ≫ s ≫ o.hom) ▷ L) ≫ b₀.hom) ▷ Y) ≫ (λ_ Y).hom =
        U.hom ≫ (s ▷ (L ⊗ Y)) ≫ V.hom := by
  refine ⟨((whiskerRightIso (a₀ ≪≫ whiskerRightIso z L) Y) ≪≫ α_ _ L Y),
    (α_ A L Y).symm ≪≫ whiskerRightIso (whiskerRightIso o L ≪≫ b₀) Y ≪≫ λ_ Y, fun s => ?_⟩
  have h' : (s ▷ L) ▷ Y ≫ (α_ A L Y).hom = (α_ (𝟙_ C) L Y).hom ≫ s ▷ (L ⊗ Y) :=
    associator_naturality_left s L Y
  have hs : (s ▷ L) ▷ Y = (α_ (𝟙_ C) L Y).hom ≫ s ▷ (L ⊗ Y) ≫ (α_ A L Y).inv := by
    rw [← cancel_mono (α_ A L Y).hom, h']
    simp
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc]
  rw [hs]
  simp only [Category.assoc]

section Braided

variable [BraidedCategory C]

/-- Multiplication by a section `s` on `P`, tensored on the left with `F`, is `s ▷ (F ⊗ P)` up
to isomorphisms independent of `s`. -/
private theorem comp_D_whiskerLeft {A A1 P P1 : C} (F : C) (o : A ≅ A1) (c : P ⊗ A1 ≅ P1) :
    ∃ (U : F ⊗ P ≅ 𝟙_ C ⊗ (F ⊗ P)) (V : A ⊗ (F ⊗ P) ≅ F ⊗ P1), ∀ s : 𝟙_ C ⟶ A,
      F ◁ ((ρ_ P).inv ≫ P ◁ (s ≫ o.hom) ≫ c.hom) = U.hom ≫ (s ▷ (F ⊗ P)) ≫ V.hom := by
  refine ⟨whiskerLeftIso F (ρ_ P).symm ≪≫ (α_ F P (𝟙_ C)).symm ≪≫ β_ (F ⊗ P) (𝟙_ C),
    (β_ (F ⊗ P) A).symm ≪≫ α_ F P A ≪≫ whiskerLeftIso F (whiskerLeftIso P o ≪≫ c), fun s => ?_⟩
  have h1 : F ◁ P ◁ s = (α_ F P (𝟙_ C)).inv ≫ (F ⊗ P) ◁ s ≫ (α_ F P A).hom := by
    rw [← cancel_epi (α_ F P (𝟙_ C)).hom]; simp
  have h2 : (F ⊗ P) ◁ s = (β_ (F ⊗ P) (𝟙_ C)).hom ≫ s ▷ (F ⊗ P) ≫ (β_ (F ⊗ P) A).inv := by
    have := BraidedCategory.braiding_naturality_right (F ⊗ P) s
    rw [← cancel_mono (β_ (F ⊗ P) A).hom, this]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerLeft_comp, Category.assoc]
  rw [h1, h2]
  simp only [Category.assoc]

/-- The contraction of the Koszul complex, tensored with `Y = F ⊗ P1`, differs from multiplication
by the section on `F ⊗ P` only by isomorphisms independent of the section. -/
private theorem comp_main {A A0 A1 L P P1 : C} (F : C)
    (a₀ : L ≅ A0 ⊗ L) (z : A0 ≅ 𝟙_ C) (o : A ≅ A1) (b₀ : A1 ⊗ L ≅ 𝟙_ C) (c : P ⊗ A1 ≅ P1)
    (ψ : L ⊗ (F ⊗ P1) ≅ F ⊗ P) :
    ∃ w : F ⊗ P1 ≅ F ⊗ P1, ∀ s : 𝟙_ C ⟶ A, ∃ a : L ⊗ (F ⊗ P1) ⟶ F ⊗ P,
      ((a₀.hom ≫ ((z.hom ≫ s ≫ o.hom) ▷ L) ≫ b₀.hom) ▷ (F ⊗ P1)) ≫ (λ_ (F ⊗ P1)).hom =
        a ≫ F ◁ ((ρ_ P).inv ≫ P ◁ (s ≫ o.hom) ≫ c.hom) ≫ w.hom := by
  obtain ⟨U₁, V₁, h₁⟩ := comp_tc_whiskerRight a₀ z o b₀ (F ⊗ P1)
  obtain ⟨U₂, V₂, h₂⟩ := comp_D_whiskerLeft F o c
  refine ⟨V₂.symm ≪≫ whiskerLeftIso A ψ.symm ≪≫ V₁, fun s => ⟨U₁.hom ≫ (𝟙_ C ◁ ψ.hom) ≫ U₂.inv, ?_⟩⟩
  rw [h₁ s, h₂ s]
  have h3 : 𝟙_ C ◁ ψ.hom ≫ s ▷ (F ⊗ P) = s ▷ (L ⊗ (F ⊗ P1)) ≫ A ◁ ψ.hom :=
    whisker_exchange s ψ.hom
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h3]
  simp [← whiskerLeft_comp_assoc]

end Braided

end Generic

section Homological

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] (G : C ⥤ D)
  [G.Additive] {I : Type*} [Fintype I] {Y : I → C} [HasBiproduct Y]

private theorem eq_zero_of_comp_ι_eq_zero {Z : D} (z : G.obj (⨁ Y) ⟶ Z)
    (h : ∀ i, G.map (biproduct.ι Y i) ≫ z = 0) : z = 0 := by
  have h1 : G.map (𝟙 (⨁ Y)) = ∑ i, G.map (biproduct.π Y i) ≫ G.map (biproduct.ι Y i) := by
    rw [← biproduct.total, Functor.map_sum]
    simp
  calc z = G.map (𝟙 (⨁ Y)) ≫ z := by simp
    _ = 0 := by
      rw [h1, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Category.assoc, h i, comp_zero]

private theorem isZero_obj_biproduct (h : ∀ i, IsZero (G.obj (Y i))) :
    IsZero (G.obj (⨁ Y)) := by
  rw [IsZero.iff_id_eq_zero]
  exact eq_zero_of_comp_ι_eq_zero G _ fun i => (h i).eq_of_src _ _

end Homological

section Instances

variable (X : Scheme.{u})

/-- The monoidal structure on `𝒪_X`-modules given by the sheafified tensor product. -/
noncomputable local instance instMon : MonoidalCategory X.Modules :=
  Stacks.PullbackGradedAlgebra.monoidalCategory X.toRingedSpace

/-- The braiding on `𝒪_X`-modules given by the symmetry of the sheafified tensor product. -/
noncomputable local instance instBr : BraidedCategory X.Modules :=
  Stacks.PullbackTensorCoherence.braidedCategory X.toRingedSpace

private noncomputable instance instHFB : HasFiniteBiproducts X.Modules :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The sheafified tensor product of `𝒪_X`-modules, as a bifunctor. -/
private noncomputable def tensorM : X.Modules ⥤ X.Modules ⥤ X.Modules :=
  Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)

variable {X}

private theorem uncurry_map_id_left' {𝒜 ℬ ℰ : Type*} [Category 𝒜] [Category ℬ] [Category ℰ]
    (F : 𝒜 ⥤ ℬ ⥤ ℰ) (A : 𝒜) {B C : ℬ}
    (g : B ⟶ C) : (Functor.uncurry.obj F).map ((𝟙 A, g) : (A, B) ⟶ (A, C)) = (F.obj A).map g := by
  simp

private theorem uncurry_map_id_right' {𝒜 ℬ ℰ : Type*} [Category 𝒜] [Category ℬ] [Category ℰ]
    (F : 𝒜 ⥤ ℬ ⥤ ℰ) {A B : 𝒜}
    (g : A ⟶ B) (C : ℬ) : (Functor.uncurry.obj F).map ((g, 𝟙 C) : (A, C) ⟶ (B, C)) =
      (F.map g).app C := by
  simp

private theorem tensorM_obj_map (A : X.Modules) {B C : X.Modules} (g : B ⟶ C) :
    ((tensorM X).obj A).map g = A ◁ g :=
  (uncurry_map_id_left' _ A g).symm.trans
    (Stacks.TensorSheafSpellingIso.tensorSheafMap_id_left_eq_whiskerLeft X.toRingedSpace A g)

private theorem tensorM_map_app {A B : X.Modules} (g : A ⟶ B) (C : X.Modules) :
    ((tensorM X).map g).app C = g ▷ C :=
  (uncurry_map_id_right' _ g C).symm.trans
    (Stacks.TensorSheafSpellingIso.tensorSheafMap_id_right_eq_whiskerRight X.toRingedSpace g C)

private theorem tensorM_map_app_isIso {M M' : X.Modules} (f : M ⟶ M') (hf : IsIso f)
    (N : X.Modules) : IsIso (((tensorM X).map f).app N) := by
  haveI : IsIso (C := SheafOfModules.{u} X.ringCatSheaf) f := hf
  haveI : IsIso ((tensorM X).map f) := Functor.map_isIso _ f
  exact NatIso.isIso_app_of_isIso _ _

private theorem tensorM_obj_map_isIso (M : X.Modules) {N N' : X.Modules} (g : N ⟶ N')
    (hg : IsIso g) : IsIso (((tensorM X).obj M).map g) := by
  haveI : IsIso (C := SheafOfModules.{u} X.ringCatSheaf) g := hg
  exact Functor.map_isIso _ g

section Cube

variable {X : Scheme.{u}} {J : Type u} [Fintype J] [LinearOrder J]
  (A : X.Modules) [IsInvertibleModule X A]
  (u : SheafOfModules.free (R := X.ringCatSheaf) J ⟶ A)

/-- The contraction `A^{⊗(-1)} ⟶ 𝒪_X` by the `i`-th section. -/
private noncomputable def tcon (i : J) : tensorPowModule X A (-1) ⟶ unitModule X :=
  (tensorPowModuleAddIso X A 0 (-1)).inv ≫
      ((tensorM X).map ((tensorPowModuleZeroIso X A).hom ≫ SheafOfModules.ιFree i ≫ u ≫
        (tensorPowModuleOneIso X A).inv)).app _ ≫
      (tensorPowModuleAddIso X A 1 (-1)).hom ≫ (tensorPowModuleZeroIso X A).hom

private noncomputable def factorFun (i : J) : (Finset J)ᵒᵈ ⥤ Fin 2 :=
  Monotone.functor
      (f := fun S : (Finset J)ᵒᵈ => if i ∈ OrderDual.ofDual S then (0 : Fin 2) else 1)
      (fun a b hab => by
        dsimp only
        have : OrderDual.ofDual b ⊆ OrderDual.ofDual a := hab
        split_ifs <;> first | exact le_rfl | exact absurd (this ‹_›) ‹_› | decide)

private noncomputable def factor (i : J) : (Finset J)ᵒᵈ ⥤ X.Modules :=
  factorFun i ⋙ ComposableArrows.mk₁ (tcon A u i)

private noncomputable def cubeList (l : List J) : (Finset J)ᵒᵈ ⥤ X.Modules :=
  l.foldr (fun i acc => (factor A u i).prod' acc ⋙ Functor.uncurry.obj (tensorM X))
      ((Functor.const _).obj (unitModule X))

/-- The cube of tensor products defining the Koszul complex. -/
private noncomputable def cube : (Finset J)ᵒᵈ ⥤ X.Modules :=
  cubeList A u (Finset.univ.sort (· ≤ ·))

private theorem koszulComplex_d_eq_desc (p : ℕ) :
    (koszulComplex A u).d (p + 1) p =
      biproduct.desc fun S : {S : Finset J // S.card = p + 1} => biproduct.lift
        fun S' : {S : Finset J // S.card = p} =>
          if h : S'.1 ⊆ S.1 then
            (∑ x ∈ S.1 \ S'.1, (-1 : ℤ) ^ (S'.1.filter (· < x)).card) •
              (cube A u).map (homOfLE (OrderDual.toDual_le_toDual.2 h))
          else 0 := by
  unfold koszulComplex
  simp only [ChainComplex.of_d]
  rfl

private theorem koszulComplex_X (p : ℕ) :
    (koszulComplex A u).X p =
      ⨁ fun S : {S : Finset J // S.card = p} => (cube A u).obj (OrderDual.toDual S.1) := by
  unfold koszulComplex
  rfl

private theorem factor_obj_of_mem {i : J} {S : Finset J} (h : i ∈ S) :
    (factor A u i).obj (OrderDual.toDual S) = tensorPowModule X A (-1) := by
  show (ComposableArrows.mk₁ (tcon A u i)).obj ((factorFun i).obj (OrderDual.toDual S)) = _
  have : (factorFun i).obj (OrderDual.toDual S) = 0 := by
    show (if i ∈ S then (0 : Fin 2) else 1) = 0
    simp [h]
  rw [this]; rfl

private theorem factor_obj_of_notMem {i : J} {S : Finset J} (h : i ∉ S) :
    (factor A u i).obj (OrderDual.toDual S) = unitModule X := by
  show (ComposableArrows.mk₁ (tcon A u i)).obj ((factorFun i).obj (OrderDual.toDual S)) = _
  have : (factorFun i).obj (OrderDual.toDual S) = 1 := by
    show (if i ∈ S then (0 : Fin 2) else 1) = 1
    simp [h]
  rw [this]; rfl

/-- The number of elements of the list lying in `S`. -/
private def cnt : List J → Finset J → ℕ
  | [], _ => 0
  | i :: l, S => if i ∈ S then cnt l S + 1 else cnt l S

private theorem cubeList_obj_nonempty_iso (l : List J) (S : Finset J) :
    Nonempty ((cubeList A u l).obj (OrderDual.toDual S) ≅
      tensorPowModule X A (-(cnt l S : ℤ))) := by
  induction l with
  | nil => exact ⟨(tensorPowModuleZeroIso X A).symm ≪≫ tensorPowModuleCongr X A (by simp [cnt])⟩
  | cons i l ih =>
    obtain ⟨e⟩ := ih
    by_cases h : i ∈ S
    · have hc : cnt (i :: l) S = cnt l S + 1 := by simp [cnt, h]
      rw [hc]
      exact ⟨((tensorM X).mapIso (eqToIso (factor_obj_of_mem A u h))).app _ ≪≫
        ((tensorM X).obj _).mapIso e ≪≫ tensorPowModuleAddIso X A (-1) (-(cnt l S : ℤ)) ≪≫
        tensorPowModuleCongr X A (by push_cast; ring)⟩
    · have hc : cnt (i :: l) S = cnt l S := by simp [cnt, h]
      rw [hc]
      exact ⟨((tensorM X).mapIso (eqToIso (factor_obj_of_notMem A u h))).app _ ≪≫
        ((tensorM X).obj _).mapIso e ≪≫
        Stacks.TensorSheafSpellingIso.tensorModulesLeftUnitor X _⟩

private theorem mk₁_map_isIso' {C : Type*} [Category C] {P Q : C} (g : P ⟶ Q) (a b : Fin 2)
    (hab : a = b) (φ : a ⟶ b) : IsIso ((ComposableArrows.mk₁ g).map φ) := by
  subst hab
  have : φ = 𝟙 a := Subsingleton.elim _ _
  rw [this, (ComposableArrows.mk₁ g).map_id]
  infer_instance

private theorem mk₁_map_zero_one' {C : Type*} [Category C] {P Q : C} (g : P ⟶ Q) {a b : Fin 2}
    (ha : a = 0) (hb : b = 1) (φ : a ⟶ b) :
    (ComposableArrows.mk₁ g).map φ =
      eqToHom (show (ComposableArrows.mk₁ g).obj a = P by rw [ha]; rfl) ≫ g ≫
        eqToHom (show Q = (ComposableArrows.mk₁ g).obj b by rw [hb]; rfl) := by
  subst ha hb
  have : (ComposableArrows.mk₁ g).map φ = g := rfl
  simp [this]

private theorem mk₁_map_one_one' {C : Type*} [Category C] {P Q : C} (g : P ⟶ Q) {a b : Fin 2}
    (ha : a = 1) (hb : b = 1) (φ : a ⟶ b) :
    (ComposableArrows.mk₁ g).map φ ≫
        eqToHom (show (ComposableArrows.mk₁ g).obj b = Q by rw [hb]; rfl) =
      eqToHom (show (ComposableArrows.mk₁ g).obj a = Q by rw [ha]; rfl) := by
  subst ha hb
  have : φ = 𝟙 _ := Subsingleton.elim _ _
  subst this
  simp

private theorem factor_map_isIso_of_iff {i : J} {S S' : Finset J}
    (h : OrderDual.toDual S ⟶ OrderDual.toDual S') (hi : i ∈ S ↔ i ∈ S') :
    IsIso ((factor A u i).map h) := by
  show IsIso ((ComposableArrows.mk₁ (tcon A u i)).map ((factorFun i).map h))
  refine mk₁_map_isIso' (tcon A u i) _ _ ?_ _
  show (if i ∈ S then (0 : Fin 2) else 1) = if i ∈ S' then 0 else 1
  by_cases h1 : i ∈ S
  · simp [h1, hi.1 h1]
  · have : i ∉ S' := fun h2 => h1 (hi.2 h2)
    simp [h1, this]

private theorem factor_map_mem_notMem {i : J} {S S' : Finset J} (hS : i ∈ S) (hS' : i ∉ S')
    (h : OrderDual.toDual S ⟶ OrderDual.toDual S') :
    (factor A u i).map h = eqToHom (factor_obj_of_mem A u hS) ≫ tcon A u i ≫
      eqToHom (factor_obj_of_notMem A u hS').symm := by
  show (ComposableArrows.mk₁ (tcon A u i)).map ((factorFun i).map h) = _
  refine mk₁_map_zero_one' (tcon A u i) ?_ ?_ _
  · show (if i ∈ S then (0 : Fin 2) else 1) = 0
    simp [hS]
  · show (if i ∈ S' then (0 : Fin 2) else 1) = 1
    simp [hS']

private theorem factor_map_notMem_notMem {i : J} {S S' : Finset J} (hS : i ∉ S) (hS' : i ∉ S')
    (h : OrderDual.toDual S ⟶ OrderDual.toDual S') :
    (factor A u i).map h ≫ eqToHom (factor_obj_of_notMem A u hS') =
      eqToHom (factor_obj_of_notMem A u hS) := by
  show (ComposableArrows.mk₁ (tcon A u i)).map ((factorFun i).map h) ≫ _ = _
  refine mk₁_map_one_one' (tcon A u i) ?_ ?_ _
  · show (if i ∈ S then (0 : Fin 2) else 1) = 1
    simp [hS]
  · show (if i ∈ S' then (0 : Fin 2) else 1) = 1
    simp [hS']

private theorem cubeList_isIso (l : List J) {S S' : Finset J}
    (h : OrderDual.toDual S ⟶ OrderDual.toDual S') (hl : ∀ x ∈ l, x ∈ S ↔ x ∈ S') :
    IsIso ((cubeList A u l).map h) := by
  induction l with
  | nil => exact (inferInstance : IsIso (𝟙 (unitModule X)))
  | cons i l ih =>
    show IsIso (((tensorM X).map ((factor A u i).map h)).app _ ≫
      ((tensorM X).obj _).map ((cubeList A u l).map h))
    haveI := tensorM_map_app_isIso ((factor A u i).map h)
      (factor_map_isIso_of_iff A u h (hl i (by simp)))
      ((cubeList A u l).obj (OrderDual.toDual S))
    haveI := tensorM_obj_map_isIso ((factor A u i).obj (OrderDual.toDual S'))
      ((cubeList A u l).map h) (ih (fun x hx => hl x (by simp [hx])))
    infer_instance

/-- The value of the cube at `∅` is `𝒪_X`. -/
private noncomputable def cubeEmptyIso :
    (l : List J) → (cubeList A u l).obj (OrderDual.toDual ∅) ≅ unitModule X
  | [] => Iso.refl _
  | i :: l =>
    ((tensorM X).mapIso (eqToIso (factor_obj_of_notMem A u (Finset.notMem_empty i)))).app _ ≪≫
      ((tensorM X).obj _).mapIso (cubeEmptyIso l) ≪≫
      Stacks.TensorSheafSpellingIso.tensorModulesLeftUnitor X _

private theorem exists_iso_tcon (j : J) :
    ∀ (l : List J), l.Nodup → j ∈ l →
    ∃ θ : (cubeList A u l).obj (OrderDual.toDual {j}) ≅ tensorPowModule X A (-1),
      θ.hom ≫ tcon A u j = (cubeList A u l).map
        (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.empty_subset {j}))) ≫
          (cubeEmptyIso A u l).hom := by
  intro l
  induction l with
  | nil => intro _ h; simp at h
  | cons i l ih =>
    intro hnd hj
    have hil : i ∉ l := (List.nodup_cons.1 hnd).1
    have hnd' : l.Nodup := (List.nodup_cons.1 hnd).2
    by_cases hij : i = j
    · subst hij
      let h : OrderDual.toDual ({i} : Finset J) ⟶ OrderDual.toDual ∅ :=
        homOfLE (OrderDual.toDual_le_toDual.2 (Finset.empty_subset {i}))
      haveI : IsIso ((cubeList A u l).map h) := cubeList_isIso A u l h (fun x hx => by
        simp only [Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro rfl
        exact hil hx)
      let a : (factor A u i).obj (OrderDual.toDual {i}) ≅ tensorPowModule X A (-1) :=
        eqToIso (factor_obj_of_mem A u (Finset.mem_singleton_self i))
      let b : (factor A u i).obj (OrderDual.toDual ∅) ≅ unitModule X :=
        eqToIso (factor_obj_of_notMem A u (Finset.notMem_empty i))
      have hg : (factor A u i).map h ≫ b.hom = a.hom ≫ tcon A u i := by
        rw [factor_map_mem_notMem A u (Finset.mem_singleton_self i) (Finset.notMem_empty i) h]
        simp [a, b]
      let θr : (cubeList A u l).obj (OrderDual.toDual {i}) ≅ unitModule X :=
        asIso ((cubeList A u l).map h) ≪≫ cubeEmptyIso A u l
      refine ⟨((tensorM X).mapIso a).app _ ≪≫ ((tensorM X).obj _).mapIso θr ≪≫
        Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor X _, ?_⟩
      have key := step_eq_gen a b ((factor A u i).map h) (tcon A u i) hg
        ((cubeList A u l).map h) (cubeEmptyIso A u l)
      refine Eq.trans ?_ (key.trans ?_)
      · show (((tensorM X).map a.hom).app _ ≫ ((tensorM X).obj _).map
          ((cubeList A u l).map h ≫ (cubeEmptyIso A u l).hom) ≫
            (Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor X _).hom) ≫ tcon A u i = _
        rw [tensorM_map_app]
        erw [tensorM_obj_map]
        rfl
      · show _ = (((tensorM X).map ((factor A u i).map h)).app _ ≫
          ((tensorM X).obj _).map ((cubeList A u l).map h)) ≫
            (((tensorM X).map b.hom).app _ ≫ ((tensorM X).obj _).map (cubeEmptyIso A u l).hom ≫
              (Stacks.TensorSheafSpellingIso.tensorModulesLeftUnitor X _).hom)
        rw [tensorM_map_app, tensorM_map_app]
        erw [tensorM_obj_map, tensorM_obj_map]
        rfl
    · have hjl : j ∈ l := (List.mem_cons.1 hj).resolve_left (fun h => hij h.symm)
      obtain ⟨θ', hθ'⟩ := ih hnd' hjl
      let h : OrderDual.toDual ({j} : Finset J) ⟶ OrderDual.toDual ∅ :=
        homOfLE (OrderDual.toDual_le_toDual.2 (Finset.empty_subset {j}))
      have hi1 : i ∉ ({j} : Finset J) := by simpa using hij
      let a : (factor A u i).obj (OrderDual.toDual {j}) ≅ unitModule X :=
        eqToIso (factor_obj_of_notMem A u hi1)
      let b : (factor A u i).obj (OrderDual.toDual ∅) ≅ unitModule X :=
        eqToIso (factor_obj_of_notMem A u (Finset.notMem_empty i))
      have hg : (factor A u i).map h ≫ b.hom = a.hom :=
        factor_map_notMem_notMem A u hi1 (Finset.notMem_empty i) h
      refine ⟨((tensorM X).mapIso a).app _ ≪≫ ((tensorM X).obj _).mapIso θ' ≪≫
        Stacks.TensorSheafSpellingIso.tensorModulesLeftUnitor X _, ?_⟩
      have key := step_eq_gen' a b ((factor A u i).map h) (tcon A u j) hg
        ((cubeList A u l).map h) θ' (cubeEmptyIso A u l) hθ'
      refine Eq.trans ?_ (key.trans ?_)
      · show (((tensorM X).map a.hom).app _ ≫ ((tensorM X).obj _).map θ'.hom ≫
            (Stacks.TensorSheafSpellingIso.tensorModulesLeftUnitor X _).hom) ≫ tcon A u j = _
        rw [tensorM_map_app]
        erw [tensorM_obj_map]
        rfl
      · show _ = (((tensorM X).map ((factor A u i).map h)).app _ ≫
          ((tensorM X).obj _).map ((cubeList A u l).map h)) ≫
            (((tensorM X).map b.hom).app _ ≫ ((tensorM X).obj _).map (cubeEmptyIso A u l).hom ≫
              (Stacks.TensorSheafSpellingIso.tensorModulesLeftUnitor X _).hom)
        rw [tensorM_map_app, tensorM_map_app]
        erw [tensorM_obj_map, tensorM_obj_map]
        rfl

private noncomputable def a0Iso : tensorPowModule X A (-1) ≅
    tensorPowModule X A 0 ⊗ tensorPowModule X A (-1) :=
  ((tensorPowModuleAddIso X A 0 (-1)).symm : tensorPowModule X A (0 + -1) ≅ _)

private noncomputable def b0Iso : tensorPowModule X A 1 ⊗ tensorPowModule X A (-1) ≅
    𝟙_ X.Modules := by
  exact tensorPowModuleAddIso X A 1 (-1) ≪≫ tensorPowModuleZeroIso X A

private theorem tcon_eq (i : J) :
    tcon A u i = (a0Iso A).hom ≫
      (((tensorPowModuleZeroIso X A).hom ≫ (SheafOfModules.ιFree i ≫ u) ≫
        (tensorPowModuleOneIso X A).symm.hom) ▷ tensorPowModule X A (-1)) ≫
      (b0Iso A).hom := by
  have e : (tensorPowModuleZeroIso X A).hom ≫ SheafOfModules.ιFree i ≫ u ≫
      (tensorPowModuleOneIso X A).inv = (tensorPowModuleZeroIso X A).hom ≫
        (SheafOfModules.ιFree i ≫ u) ≫ (tensorPowModuleOneIso X A).symm.hom :=
    congrArg (fun k => (tensorPowModuleZeroIso X A).hom ≫ k)
      (Category.assoc (SheafOfModules.ιFree i) u (tensorPowModuleOneIso X A).inv).symm
  unfold tcon
  erw [tensorM_map_app, e]
  rfl

private theorem exists_w (F : X.Modules) (m : ℤ) :
    ∃ w : tensorModules X F (tensorPowModule X A (m + 1)) ≅
        tensorModules X F (tensorPowModule X A (m + 1)),
      ∀ j : J, ∃ a : tensorModules X (tensorPowModule X A (-1))
          (tensorModules X F (tensorPowModule X A (m + 1))) ⟶
          tensorModules X F (tensorPowModule X A m),
        tcon A u j ▷ tensorModules X F (tensorPowModule X A (m + 1)) ≫
            (λ_ (tensorModules X F (tensorPowModule X A (m + 1)))).hom =
          a ≫ F ◁ ((ρ_ (tensorPowModule X A m)).inv ≫
            tensorPowModule X A m ◁ ((SheafOfModules.ιFree j ≫ u) ≫
              (tensorPowModuleOneIso X A).inv) ≫ (tensorPowModuleAddIso X A m 1).hom) ≫ w.hom := by
  let ψ : tensorPowModule X A (-1) ⊗ (F ⊗ tensorPowModule X A (m + 1)) ≅
      F ⊗ tensorPowModule X A m :=
    β_ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso F
      (tensorPowModuleAddIso X A (m + 1) (-1) ≪≫ tensorPowModuleCongr X A (by ring))
  obtain ⟨w, hw⟩ := comp_main (A := A) (A0 := tensorPowModule X A 0)
    (A1 := tensorPowModule X A 1) (L := tensorPowModule X A (-1)) (P := tensorPowModule X A m)
    (P1 := tensorPowModule X A (m + 1)) F (a0Iso A)
    (tensorPowModuleZeroIso X A) (tensorPowModuleOneIso X A).symm (b0Iso A)
    (tensorPowModuleAddIso X A m 1) ψ
  refine ⟨w, fun j => ?_⟩
  obtain ⟨a, ha⟩ := hw (SheafOfModules.ιFree j ≫ u)
  refine ⟨a, ?_⟩
  rw [tcon_eq]
  exact ha

private theorem tensorFlip_additive (𝓕' : X.Modules) : ((tensorM X).flip.obj 𝓕').Additive := by
  haveI := Stacks.SheafOfModules.Tensor.sheafTensor_additive.{u, u, u, u, u}
    (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)
  refine ⟨fun {P Q a b} => ?_⟩
  have h := Functor.map_add (F := Stacks.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
    (⟨X.presheaf, X.sheaf.property⟩ : Sheaf _ CommRingCat)) (f := a) (g := b)
  exact congrArg (fun t => NatTrans.app t 𝓕') h

private theorem rightDerived_additive {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) :
    ((Scheme.Modules.pushforward f).rightDerived p).Additive := by
  haveI := MMP.FiniteResolutionDerivedVanishing.enoughInjectives_of_hasInjectiveResolutions
    (C := X.Modules)
  letI := HasDerivedCategory.standard X.Modules
  letI := HasDerivedCategory.standard Y.Modules
  exact (inferInstance : ((Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (Scheme.Modules.pushforward f)).functor p).Additive)

private theorem cnt_sort (S : Finset J) : cnt (Finset.univ.sort (· ≤ ·)) S = S.card := by
  have h1 : ∀ l : List J, cnt l S = l.countP (fun x => decide (x ∈ S)) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => by_cases h : i ∈ S <;> simp [cnt, ih, List.countP_cons, h]
  rw [h1, ← Multiset.coe_countP, Finset.sort_eq, Multiset.countP_eq_card_filter]
  have : (Finset.univ.filter (fun x => x ∈ S)).card = S.card := by
    simp [Finset.filter_mem_eq_inter]
  exact this

private theorem isZero_cube {Y : Scheme.{u}} (f : X ⟶ Y) (F : X.Modules) (m : ℤ)
    (hF : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (tensorModules X F (tensorPowModule X A (m - i)))))
    (i : ℕ) (hi : 0 < i) (S : {S : Finset J // S.card = i + 1}) :
    IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (((tensorM X).flip.obj (tensorModules X F (tensorPowModule X A (m + 1)))).obj
        ((cube A u).obj (OrderDual.toDual S.1)))) := by
  obtain ⟨e⟩ := cubeList_obj_nonempty_iso A u (Finset.univ.sort (· ≤ ·)) S.1
  rw [cnt_sort, S.2] at e
  let e' := e ≪≫ tensorPowModuleCongr X A
    (show -((i + 1 : ℕ) : ℤ) = -((i : ℤ) + 1) by push_cast; ring)
  let ψ : tensorPowModule X A (-((i : ℤ) + 1)) ⊗ (F ⊗ tensorPowModule X A (m + 1)) ≅
      F ⊗ tensorPowModule X A (m - i) :=
    β_ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso F
      (tensorPowModuleAddIso X A (m + 1) (-((i : ℤ) + 1)) ≪≫
        tensorPowModuleCongr X A (by ring))
  exact IsZero.of_iso (hF i hi) (((Scheme.Modules.pushforward f).rightDerived i).mapIso
    (((tensorM X).mapIso e').app _ ≪≫ ψ))

private theorem d10_component (j : J) :
    biproduct.ι (fun S : {S : Finset J // S.card = 0 + 1} =>
        (cube A u).obj (OrderDual.toDual S.1)) ⟨{j}, by simp⟩ ≫
      (koszulComplex A u).d (0 + 1) 0 ≫
      biproduct.π (fun S : {S : Finset J // S.card = 0} =>
        (cube A u).obj (OrderDual.toDual S.1)) ⟨∅, by simp⟩ =
    (cube A u).map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.empty_subset {j}))) := by
  rw [koszulComplex_d_eq_desc]
  erw [biproduct.ι_desc_assoc, biproduct.lift_π]
  simp

/-- A shifted resolution: if the tensored complex is exact, then `f_*` of the first map is epi. -/
private theorem epi_map_of_shifted {Y : Scheme.{u}} (f : X ⟶ Y)
    (K : ChainComplex X.Modules ℕ) (T : X.Modules ⥤ X.Modules) (ℓ : ℕ)
    (hex : (∀ p : ℕ, (ComposableArrows.mk₂ (T.map (K.d (p + 2) (p + 1)))
      (T.map (K.d (p + 1) p))).Exact) ∧ Epi (T.map (K.d 1 0)))
    (hzero : ∀ i, ℓ < i → IsZero (T.obj (K.X (i + 1))))
    (hvan : ∀ i, 1 ≤ i → i ≤ ℓ →
      IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj (T.obj (K.X (i + 1))))) :
    Epi ((Scheme.Modules.pushforward f).map (T.map (K.d 1 0))) := by
  let K' : ChainComplex X.Modules ℕ := ChainComplex.of
    (fun p => T.obj (K.X (p + 1)))
    (fun p => T.map (K.d (p + 2) (p + 1)))
    (fun p => (hex.1 (p + 1)).zero 0)
  haveI : Epi (T.map (K.d 1 0)) := hex.2
  have hd : ∀ p : ℕ, K'.d (p + 1) p = T.map (K.d (p + 2) (p + 1)) :=
    fun p => ChainComplex.of_d (fun p => T.obj (K.X (p + 1)))
      (fun p => T.map (K.d (p + 2) (p + 1))) p
  have hw : K'.d 1 0 ≫ T.map (K.d 1 0) = 0 := by
    rw [hd 0]
    exact (hex.1 0).zero 0
  refine epi_pushforward_map_of_isZero_rightDerived (𝓕 := T.obj (K.X 0))
    (ℓ := ℓ) f K' (T.map (K.d 1 0)) hzero ?_ hw ?_ hvan
  · intro i hi
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [HomologicalComplex.exactAt_iff' K' (p + 2) (p + 1) p (by simp) (by simp)]
    let e : K'.sc' (p + 2) (p + 1) p ≅ (ComposableArrows.mk₂
        (T.map (K.d (p + 1 + 2) (p + 1 + 1)))
        (T.map (K.d (p + 1 + 1) (p + 1)))).sc (hex.1 (p + 1)).toIsComplex 0 :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (by simp [hd]) (by simp [hd])
    exact (ShortComplex.exact_iff_of_iso e).2 ((hex.1 (p + 1)).exact 0)
  · let e : ShortComplex.mk (K'.d 1 0) (T.map (K.d 1 0)) hw ≅
        (ComposableArrows.mk₂ (T.map (K.d 2 1)) (T.map (K.d 1 0))).sc (hex.1 0).toIsComplex 0 :=
      ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [hd 0]) (by simp)
    exact (ShortComplex.exact_iff_of_iso e).2 ((hex.1 0).exact 0)

private theorem epi_map_d10 {Y : Scheme.{u}} (f : X ⟶ Y)
    [Epi u] (𝓕' : X.Modules)
    (hvan : ∀ i : ℕ, 0 < i → ∀ S : {S : Finset J // S.card = i + 1},
      IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
        (((tensorM X).flip.obj 𝓕').obj ((cube A u).obj (OrderDual.toDual S.1))))) :
    Epi ((Scheme.Modules.pushforward f).map
      (((tensorM X).flip.obj 𝓕').map ((koszulComplex A u).d 1 0))) := by
  haveI hTadd : ((tensorM X).flip.obj 𝓕').Additive := tensorFlip_additive 𝓕'
  refine epi_map_of_shifted f (koszulComplex A u) ((tensorM X).flip.obj 𝓕') (Fintype.card J)
    (koszulComplex_tensor_exact A u 𝓕') ?_ ?_
  · intro i hi
    rw [koszulComplex_X]
    refine isZero_obj_biproduct ((tensorM X).flip.obj 𝓕') (fun S => ?_)
    exfalso
    have := Finset.card_le_univ S.1
    have h2 := S.2
    omega
  · intro i hi _
    haveI := rightDerived_additive f i
    rw [koszulComplex_X]
    exact isZero_obj_biproduct
      ((tensorM X).flip.obj 𝓕' ⋙ (Scheme.Modules.pushforward f).rightDerived i)
      (fun S => hvan i hi S)

private theorem tensorFlip_map (𝓕' : X.Modules) {M N : X.Modules} (g : M ⟶ N) :
    ((tensorM X).flip.obj 𝓕').map g = g ▷ 𝓕' :=
  tensorM_map_app g 𝓕'

/-- The cube at `∅`, as an isomorphism with `𝒪_X`. -/
private noncomputable def cubeEmpty : (cube A u).obj (OrderDual.toDual ∅) ≅ unitModule X :=
  cubeEmptyIso A u (Finset.univ.sort (· ≤ ·))

private theorem exists_iso_tcon_cube (j : J) :
    ∃ θ : (cube A u).obj (OrderDual.toDual {j}) ≅ tensorPowModule X A (-1),
      θ.hom ≫ tcon A u j = (cube A u).map
        (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.empty_subset {j}))) ≫
          (cubeEmpty A u).hom :=
  exists_iso_tcon A u j (Finset.univ.sort (· ≤ ·)) (Finset.sort_nodup _ _) (by simp)

private theorem exists_w' (F : X.Modules) (m : ℤ) :
    ∃ w : tensorModules X F (tensorPowModule X A (m + 1)) ≅
        tensorModules X F (tensorPowModule X A (m + 1)),
      ∀ j : J, ∃ a : ((tensorM X).flip.obj (tensorModules X F (tensorPowModule X A (m + 1)))).obj
          (tensorPowModule X A (-1)) ⟶ tensorModules X F (tensorPowModule X A m),
        ((tensorM X).flip.obj (tensorModules X F (tensorPowModule X A (m + 1)))).map
            (tcon A u j) ≫ (λ_ (tensorModules X F (tensorPowModule X A (m + 1)))).hom =
          a ≫ F ◁ ((ρ_ (tensorPowModule X A m)).inv ≫
            tensorPowModule X A m ◁ ((SheafOfModules.ιFree j ≫ u) ≫
              (tensorPowModuleOneIso X A).inv) ≫ (tensorPowModuleAddIso X A m 1).hom) ≫ w.hom := by
  obtain ⟨w, hw⟩ := exists_w A u F m
  refine ⟨w, fun j => ?_⟩
  obtain ⟨a, ha⟩ := hw j
  exact ⟨a, Eq.trans (congrArg (· ≫ (λ_ (tensorModules X F (tensorPowModule X A (m + 1)))).hom)
    (tensorFlip_map _ (tcon A u j))) ha⟩

private theorem main_J {Y : Scheme.{u}} (f : X ⟶ Y) [Epi u] (F : X.Modules) (m : ℤ)
    (hF : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (tensorModules X F (tensorPowModule X A (m - i)))))
    {Z : Y.Modules}
    (x : (Scheme.Modules.pushforward f).obj
      (tensorModules X F (tensorPowModule X A (m + 1))) ⟶ Z)
    (hx : ∀ j : J, (Scheme.Modules.pushforward f).map
      (F ◁ ((ρ_ (tensorPowModule X A m)).inv ≫ tensorPowModule X A m ◁
        ((SheafOfModules.ιFree j ≫ u) ≫ (tensorPowModuleOneIso X A).inv) ≫
        (tensorPowModuleAddIso X A m 1).hom)) ≫ x = 0) : x = 0 := by
  let 𝓕' := tensorModules X F (tensorPowModule X A (m + 1))
  let T := (tensorM X).flip.obj 𝓕'
  haveI hTadd : T.Additive := tensorFlip_additive 𝓕'
  have hepi := epi_map_d10 A u f 𝓕' (fun i hi S => isZero_cube A u f F m hF i hi S)
  obtain ⟨w, hw⟩ := exists_w' A u F m
  let θ₀ := cubeEmpty A u
  let πK0 : (koszulComplex A u).X 0 ⟶ (cube A u).obj (OrderDual.toDual ∅) :=
    biproduct.π (fun S : {S : Finset J // S.card = 0} =>
      (cube A u).obj (OrderDual.toDual S.1)) ⟨∅, by simp⟩
  let ιK0 : (cube A u).obj (OrderDual.toDual ∅) ⟶ (koszulComplex A u).X 0 :=
    biproduct.ι (fun S : {S : Finset J // S.card = 0} =>
      (cube A u).obj (OrderDual.toDual S.1)) ⟨∅, by simp⟩
  have hιπ : ιK0 ≫ πK0 = 𝟙 _ := biproduct.ι_π_self _ _
  let ιK : ∀ j : J, (cube A u).obj (OrderDual.toDual {j}) ⟶ (koszulComplex A u).X (0 + 1) :=
    fun j => biproduct.ι (fun S : {S : Finset J // S.card = 0 + 1} =>
      (cube A u).obj (OrderDual.toDual S.1)) ⟨{j}, by simp⟩
  let lT : T.obj (unitModule X) ⟶ 𝓕' := (λ_ 𝓕').hom
  let lT' : 𝓕' ⟶ T.obj (unitModule X) := (λ_ 𝓕').inv
  have hlT : lT' ≫ lT = 𝟙 _ := (λ_ 𝓕').inv_hom_id
  let W : T.obj ((koszulComplex A u).X 0) ⟶ 𝓕' :=
    T.map πK0 ≫ T.map θ₀.hom ≫ lT ≫ w.inv
  have key : ∀ j : J, ∃ a : T.obj ((cube A u).obj (OrderDual.toDual {j})) ⟶
      tensorModules X F (tensorPowModule X A m),
      T.map (ιK j ≫ (koszulComplex A u).d (0 + 1) 0) ≫ W =
        a ≫ F ◁ ((ρ_ (tensorPowModule X A m)).inv ≫ tensorPowModule X A m ◁
          ((SheafOfModules.ιFree j ≫ u) ≫ (tensorPowModuleOneIso X A).inv) ≫
          (tensorPowModuleAddIso X A m 1).hom) := by
    intro j
    obtain ⟨a₀, ha₀⟩ := hw j
    obtain ⟨θ₁, hθ₁⟩ := exists_iso_tcon_cube A u j
    refine ⟨T.map θ₁.hom ≫ a₀, ?_⟩
    have h0 : ιK j ≫ (koszulComplex A u).d (0 + 1) 0 ≫ πK0 =
        (cube A u).map (homOfLE (OrderDual.toDual_le_toDual.2 (Finset.empty_subset {j}))) :=
      d10_component A u j
    have h1 : T.map (ιK j ≫ (koszulComplex A u).d (0 + 1) 0) ≫ T.map πK0 =
        T.map ((cube A u).map (homOfLE (OrderDual.toDual_le_toDual.2
          (Finset.empty_subset {j})))) := by
      rw [← Functor.map_comp, Category.assoc, h0]
    have h2 : T.map ((cube A u).map (homOfLE (OrderDual.toDual_le_toDual.2
        (Finset.empty_subset {j})))) ≫ T.map θ₀.hom = T.map θ₁.hom ≫ T.map (tcon A u j) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hθ₁]
    have e1 : T.map (ιK j ≫ (koszulComplex A u).d (0 + 1) 0) ≫ W =
        (T.map (ιK j ≫ (koszulComplex A u).d (0 + 1) 0) ≫ T.map πK0) ≫
          T.map θ₀.hom ≫ lT ≫ w.inv := by
      simp only [W, Category.assoc]
    have e2 : (T.map (ιK j ≫ (koszulComplex A u).d (0 + 1) 0) ≫ T.map πK0) ≫
          T.map θ₀.hom ≫ lT ≫ w.inv = (T.map θ₁.hom ≫ T.map (tcon A u j)) ≫ lT ≫ w.inv := by
      rw [h1, ← Category.assoc, h2]
    have e3 : (T.map θ₁.hom ≫ T.map (tcon A u j)) ≫ lT ≫ w.inv =
        T.map θ₁.hom ≫ (T.map (tcon A u j) ≫ lT) ≫ w.inv := by
      simp only [Category.assoc]
    have e4 : T.map θ₁.hom ≫ (T.map (tcon A u j) ≫ lT) ≫ w.inv =
        T.map θ₁.hom ≫ (a₀ ≫ F ◁ ((ρ_ (tensorPowModule X A m)).inv ≫
          tensorPowModule X A m ◁ ((SheafOfModules.ιFree j ≫ u) ≫
            (tensorPowModuleOneIso X A).inv) ≫ (tensorPowModuleAddIso X A m 1).hom) ≫
              w.hom) ≫ w.inv := by rw [ha₀]
    exact e1.trans (e2.trans (e3.trans (e4.trans (comp_cancel _ _ _ w))))
  have hepi' := (Preadditive.epi_iff_cancel_zero _).1 hepi
  have hy0 : (Scheme.Modules.pushforward f).map (T.map ((koszulComplex A u).d (0 + 1) 0)) ≫
      ((Scheme.Modules.pushforward f).map W ≫ x) = 0 := by
    refine eq_zero_of_comp_ι_eq_zero (T ⋙ Scheme.Modules.pushforward f)
      (Y := fun S : {S : Finset J // S.card = 0 + 1} => (cube A u).obj (OrderDual.toDual S.1))
      _ ?_
    intro S
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show S.1.card = 1 from S.2)
    have hS : S = ⟨{j}, by simp⟩ := Subtype.ext hj
    subst hS
    obtain ⟨a, ha⟩ := key j
    have e : (T ⋙ Scheme.Modules.pushforward f).map (ιK j) ≫
        ((Scheme.Modules.pushforward f).map (T.map ((koszulComplex A u).d (0 + 1) 0)) ≫
          ((Scheme.Modules.pushforward f).map W ≫ x)) =
        (Scheme.Modules.pushforward f).map (T.map (ιK j ≫ (koszulComplex A u).d (0 + 1) 0) ≫ W) ≫
          x := by
      simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
    refine Eq.trans e ?_
    rw [ha]
    exact (congrArg (· ≫ x) (Functor.map_comp (Scheme.Modules.pushforward f) a _)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k => (Scheme.Modules.pushforward f).map a ≫ k) (hx j)).trans comp_zero))
  have hy : (Scheme.Modules.pushforward f).map W ≫ x = 0 := hepi' _ _ hy0
  let s : 𝓕' ⟶ T.obj ((koszulComplex A u).X 0) :=
    w.hom ≫ lT' ≫ T.map θ₀.inv ≫ T.map ιK0
  have hs : s ≫ W = 𝟙 𝓕' := by
    have e1 : s ≫ W = w.hom ≫ lT' ≫ T.map θ₀.inv ≫ (T.map ιK0 ≫ T.map πK0) ≫
        T.map θ₀.hom ≫ lT ≫ w.inv := by
      simp only [s, W, Category.assoc]
    have e2 : T.map ιK0 ≫ T.map πK0 = 𝟙 _ := by
      rw [← Functor.map_comp, hιπ, CategoryTheory.Functor.map_id]
    have e3 : T.map θ₀.inv ≫ T.map θ₀.hom = 𝟙 _ := by
      rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rw [e1, e2, Category.id_comp, ← Category.assoc (T.map θ₀.inv), e3, Category.id_comp,
      ← Category.assoc lT', hlT, Category.id_comp]
    exact w.hom_inv_id
  have hx0 : x = (Scheme.Modules.pushforward f).map s ≫
      ((Scheme.Modules.pushforward f).map W ≫ x) := by
    rw [← Category.assoc, ← Functor.map_comp, hs, CategoryTheory.Functor.map_id,
      Category.id_comp]
  rw [hx0, hy, comp_zero]

end Cube

private theorem main_final {Y : Scheme.{u}} (f : X ⟶ Y) (A : X.Modules)
    [IsInvertibleModule X A]
    {ι : Type v} [Finite ι] (s : ι → (SheafOfModules.unit X.ringCatSheaf ⟶ A))
    (hs : Epi (Sigma.desc s)) (F : X.Modules) (m : ℤ)
    (hF : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (tensorModules X F (tensorPowModule X A (m - i))))) :
    Epi (Sigma.desc fun j : ι => (Scheme.Modules.pushforward f).map
      (((Stacks.SheafOfModules.Tensor.sheafTensor _).obj F).map
        ((Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor X (tensorPowModule X A m)).inv ≫
          ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj (tensorPowModule X A m)).map
            (s j ≫ (tensorPowModuleOneIso X A).inv) ≫
          (tensorPowModuleAddIso X A m 1).hom) :
        tensorModules X F (tensorPowModule X A m) ⟶
          tensorModules X F (tensorPowModule X A (m + 1)))) := by
  classical
  let e : ι ≃ ULift.{u} (Fin (Nat.card ι)) := (Finite.equivFin ι).trans Equiv.ulift.symm
  let u : SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin (Nat.card ι))) ⟶ A :=
    Sigma.desc (fun j => s (e.symm j))
  have hιu : ∀ j, SheafOfModules.ιFree j ≫ u = s (e.symm j) := fun j => Sigma.ι_desc _ _
  haveI : Epi u := by
    refine (Preadditive.epi_iff_cancel_zero u).2 (fun R y hy => ?_)
    refine (Preadditive.epi_iff_cancel_zero _).1 hs R y (Sigma.hom_ext _ _ fun i => ?_)
    have hs' : s i = SheafOfModules.ιFree (e i) ≫ u :=
      (congrArg s (e.symm_apply_apply i)).symm.trans (hιu (e i)).symm
    have h0 : s i ≫ y = 0 :=
      (congrArg (· ≫ y) hs').trans ((Category.assoc _ _ _).trans
        ((congrArg (SheafOfModules.ιFree (e i) ≫ ·) hy).trans comp_zero))
    exact (Sigma.ι_desc_assoc _ _ _).trans (h0.trans comp_zero.symm)
  refine (Preadditive.epi_iff_cancel_zero _).2 (fun Z x hx => ?_)
  refine main_J A u f F m hF x (fun j => ?_)
  have h1 := congrArg (Sigma.ι _ (e.symm j) ≫ ·) hx
  simp only [Sigma.ι_desc_assoc, comp_zero] at h1
  have hD2 : F ◁ ((ρ_ (tensorPowModule X A m)).inv ≫ tensorPowModule X A m ◁
      ((SheafOfModules.ιFree j ≫ u) ≫ (tensorPowModuleOneIso X A).inv) ≫
        (tensorPowModuleAddIso X A m 1).hom) =
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj F).map
        ((Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor X (tensorPowModule X A m)).inv ≫
          ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj (tensorPowModule X A m)).map
            (s (e.symm j) ≫ (tensorPowModuleOneIso X A).inv) ≫
          (tensorPowModuleAddIso X A m 1).hom) := by
    have hD1 : (SheafOfModules.ιFree j ≫ u) ≫ (tensorPowModuleOneIso X A).inv =
        s (e.symm j) ≫ (tensorPowModuleOneIso X A).inv := congrArg (· ≫ _) (hιu j)
    refine (congrArg (fun k => F ◁ ((ρ_ (tensorPowModule X A m)).inv ≫
      tensorPowModule X A m ◁ k ≫ (tensorPowModuleAddIso X A m 1).hom)) hD1).trans ?_
    exact (congrArg (fun t => F ◁ ((ρ_ (tensorPowModule X A m)).inv ≫ t ≫
      (tensorPowModuleAddIso X A m 1).hom))
      (tensorM_obj_map (tensorPowModule X A m) (s (e.symm j) ≫
        (tensorPowModuleOneIso X A).inv))).symm.trans (tensorM_obj_map F _).symm
  exact (congrArg (fun d => (Scheme.Modules.pushforward f).map d ≫ x) hD2).trans h1

end Instances

end MumfordHelpers

end MumfordStep

/-- **Mumford's step, surjectivity** (Lazarsfeld, proof of Theorem 1.8.5). Let `f : X ⟶ Y` be a
morphism of schemes, `A` an invertible `𝒪_X`-module and `(sⱼ)_{j ∈ ι}` a finite family of global
sections of `A` generating it, that is, with `∐_ι 𝒪_X ⟶ A` an epimorphism. Let `𝓕` be an
`𝒪_X`-module and `m ∈ ℤ` with `R^i f_*(𝓕 ⊗ A^{⊗(m - i)}) = 0` for all `i > 0`. Then the map
`∐_ι f_*(𝓕 ⊗ A^{⊗m}) ⟶ f_*(𝓕 ⊗ A^{⊗(m + 1)})` whose `j`-th component is `f_*` of
multiplication by `sⱼ` is an epimorphism. -/
@[mmp "lem_wpos_mumford_step_surjective"]
public theorem epi_sigmaDesc_pushforward_of_isZero_rightDerived_tensorPowModule
    {X Y : Scheme.{u}} (f : X ⟶ Y) (A : X.Modules) [IsInvertibleModule X A]
    {ι : Type v} [Finite ι] (s : ι → (SheafOfModules.unit X.ringCatSheaf ⟶ A))
    (hs : Epi (Sigma.desc s)) (F : X.Modules) (m : ℤ)
    (hF : ∀ i : ℕ, 0 < i → IsZero (((Scheme.Modules.pushforward f).rightDerived i).obj
      (tensorModules X F (tensorPowModule X A (m - i))))) :
    Epi (Sigma.desc fun j : ι => (Scheme.Modules.pushforward f).map
      (((Stacks.SheafOfModules.Tensor.sheafTensor _).obj F).map
        ((Stacks.TensorSheafSpellingIso.tensorModulesRightUnitor X (tensorPowModule X A m)).inv ≫
          ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj (tensorPowModule X A m)).map
            (s j ≫ (tensorPowModuleOneIso X A).inv) ≫
          (tensorPowModuleAddIso X A m 1).hom) :
        tensorModules X F (tensorPowModule X A m) ⟶
          tensorModules X F (tensorPowModule X A (m + 1)))) :=
  MumfordStep.main_final f A s hs F m hF

end MMP
