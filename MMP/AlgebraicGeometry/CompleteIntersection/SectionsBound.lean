module
public import MMP.AlgebraicGeometry.CompleteIntersection.SectionZeroScheme
public import MMP.AlgebraicGeometry.Cohomology.LongExactDimensionBounds

/-!
# Sections on a complete intersection are bounded by sections on the ambient scheme

Let `X` be a scheme over a field `k`, `L` an invertible `𝒪_X`-module, `ℱ` an `𝒪_X`-module and
`s = (s₁, …, s_r)` global sections of `L`, with zero schemes `W_j = W_j(s)`
(`Intersection.sectionZeroScheme`). Put `𝒢_j = ℱ ⊗ 𝒪_{W_j}`. Suppose that for every `j < r`
multiplication by `s_{j+1}` is injective on `𝒢_j`, and that `Hⁱ(X, ℱ ⊗ L^{-t}) = 0` for all
`i ≥ 1` and `1 ≤ t ≤ r`. Then `h⁰(X, ℱ ⊗ 𝒪_{W_r}) ≤ h⁰(X, ℱ)`.

The proof runs through the short exact sequences
`0 ⟶ 𝒢_j ⊗ L^{-(t+1)} ⟶ 𝒢_j ⊗ L^{-t} ⟶ 𝒢_{j+1} ⊗ L^{-t} ⟶ 0` and the long exact cohomology
sequence: by induction on `j`, `Hⁱ(X, 𝒢_j ⊗ L^{-t}) = 0` for `i ≥ 1` and `1 ≤ t ≤ r - j`, and
`h⁰(𝒢_{j+1}) ≤ h⁰(𝒢_j) + h¹(𝒢_j ⊗ L^{-1}) = h⁰(𝒢_j)`.

## Main results

* `Intersection.finrank_cohomologyOverField_tensor_sectionZeroScheme_le`:
  `h⁰(X, ℱ ⊗ 𝒪_{W_r(s)}) ≤ h⁰(X, ℱ)`.

## Implementation notes

* Cohomology is `AlgebraicGeometry.cohomologyOverField k f ℱ i`, a `k`-vector space through the
  structure morphism `f : X ⟶ Spec k`, and `h⁰` is its `Module.finrank`. [BCHM] works on a normal
  projective variety with `ℱ` coherent; the argument only needs `H⁰(X, ℱ)` to be finite-dimensional
  (finite-dimensionality of every other `H⁰` it meets follows from the long exact sequence), so
  that is the hypothesis, and `X`, `ℱ` and `k` are otherwise arbitrary.
* The Cartier divisor `H` of [BCHM] enters only through `𝒪_X(H)`; it is replaced by an invertible
  module `L`, with negative powers `L^{-t} = Stacks.Ample.tensorPowModule X L (-t)`.
* `𝒪_{W_j}` is the pushforward to `X` of the structure sheaf of the closed subscheme
  `(sectionZeroScheme L s j).subscheme`.
* Multiplication by `σ ∈ Γ(X, L)` is written as `𝒢 ≅ 𝒢 ⊗ 𝒪_X ⟶ 𝒢 ⊗ L`, the right whiskering of
  the morphism `𝒪_X ⟶ L`, `1 ↦ σ`. The map `𝒢 ⊗ L^{-1} ⟶ 𝒢` of [BCHM] is the twist of this one
  by `L^{-1}`; as tensoring with an invertible module is an autoequivalence, one is a monomorphism
  exactly when the other is.
* The sequence is indexed from `0`: the section `s_{j+1}` of [BCHM] is `s j`, and it acts on `𝒢_j`
  with `W_j` cut out by `s 0, …, s (j - 1)`.
* Vanishing `Hⁱ = 0` is `Subsingleton` of the cohomology module.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits

universe u

namespace MMP.Intersection

section Cohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

private theorem fd_of_iso {F G : X.Modules} (e : F ≅ G) (n : ℕ)
    [FiniteDimensional k (cohomologyOverField k f F n)] :
    FiniteDimensional k (cohomologyOverField k f G n) :=
  LinearEquiv.finiteDimensional (cohomologyOverFieldIso k f e n).toLinearEquiv

private theorem subsingleton_of_iso {F G : X.Modules} (e : F ≅ G) (n : ℕ)
    (h : Subsingleton (cohomologyOverField k f F n)) :
    Subsingleton (cohomologyOverField k f G n) :=
  (cohomologyOverFieldIso k f e n).toLinearEquiv.symm.toEquiv.subsingleton

private theorem finrank_zero_of_subsingleton (A : X.Modules) (n : ℕ)
    [h : Subsingleton (cohomologyOverField k f A n)] :
    Module.finrank k (cohomologyOverField k f A n) = 0 :=
  Module.finrank_zero_of_subsingleton

/-- The induction on `j` along a chain of short exact sequences
`0 ⟶ M j (t + 1) ⟶ M j t ⟶ M (j + 1) t ⟶ 0` (up to isomorphism): vanishing in positive degrees
propagates from `j = 0`, and `h⁰` does not increase. -/
private theorem chain_aux (r : ℕ) (M : ℕ → ℕ → X.Modules)
    (hseq : ∀ j, j < r → ∀ t : ℕ, ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ M j (t + 1)) ∧ Nonempty (S.X₂ ≅ M j t) ∧ Nonempty (S.X₃ ≅ M (j + 1) t))
    [FiniteDimensional k (cohomologyOverField k f (M 0 0) 0)]
    (hvan : ∀ i : ℕ, 1 ≤ i → ∀ t : ℕ, 1 ≤ t → t ≤ r →
      Subsingleton (cohomologyOverField k f (M 0 t) i)) :
    ∀ j, j ≤ r →
      (∀ i : ℕ, 1 ≤ i → ∀ t : ℕ, 1 ≤ t → t ≤ r - j →
        Subsingleton (cohomologyOverField k f (M j t) i)) ∧
      (FiniteDimensional k (cohomologyOverField k f (M j 0) 0) ∧
        Module.finrank k (cohomologyOverField k f (M j 0) 0) ≤
          Module.finrank k (cohomologyOverField k f (M 0 0) 0)) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun i hi t ht htr => hvan i hi t ht (by simpa using htr), inferInstance, le_rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    have hjr : j < r := hj
    refine ⟨fun i hi t ht htr => ?_, ?_⟩
    · obtain ⟨S, hS, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := hseq j hjr t
      have h2 : Subsingleton (cohomologyOverField k f S.X₂ i) :=
        subsingleton_of_iso f e2.symm i (ih1 i hi t ht (by omega))
      have h1 : Subsingleton (cohomologyOverField k f S.X₁ (i + 1)) :=
        subsingleton_of_iso f e1.symm (i + 1)
          (ih1 (i + 1) (by omega) (t + 1) (by omega) (by omega))
      haveI : FiniteDimensional k (cohomologyOverField k f S.X₂ i) := inferInstance
      haveI : FiniteDimensional k (cohomologyOverField k f S.X₁ (i + 1)) := inferInstance
      obtain ⟨hfd, hle⟩ := MMP.Resolution.Bridges.finrank_cohomologyOverField_three_le k f hS i
      rw [finrank_zero_of_subsingleton f S.X₂ i,
        finrank_zero_of_subsingleton f S.X₁ (i + 1)] at hle
      have h3 : Subsingleton (cohomologyOverField k f S.X₃ i) :=
        (Module.finrank_zero_iff (R := k)).mp (by omega)
      exact subsingleton_of_iso f e3 i h3
    · obtain ⟨S, hS, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := hseq j hjr 0
      haveI : FiniteDimensional k (cohomologyOverField k f S.X₂ 0) :=
        fd_of_iso f e2.symm 0
      have h1 : Subsingleton (cohomologyOverField k f S.X₁ (0 + 1)) :=
        subsingleton_of_iso f e1.symm (0 + 1) (ih1 1 le_rfl 1 le_rfl (by omega))
      haveI : FiniteDimensional k (cohomologyOverField k f S.X₁ (0 + 1)) := inferInstance
      obtain ⟨hfd, hle⟩ := MMP.Resolution.Bridges.finrank_cohomologyOverField_three_le k f hS 0
      rw [finrank_zero_of_subsingleton f S.X₁ (0 + 1)] at hle
      have := fd_of_iso f e3 0
      refine ⟨this, ?_⟩
      rw [← finrank_cohomologyOverField_eq_of_iso k f e3 0]
      have h2 := finrank_cohomologyOverField_eq_of_iso k f e2 0
      omega

end Cohomology

section Sheaves

variable {X : Scheme.{u}}

/-- Tensoring on the left with `G`, as the Stacks functor. -/
private noncomputable abbrev tensorLeftFunctor (G : X.Modules) : X.Modules ⥤ X.Modules :=
  (Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).obj G

private theorem whiskerLeft_eq_tensorLeftFunctor_map (F G H : X.Modules) (φ : G ⟶ H) :
    F ◁ φ = (tensorLeftFunctor F).map φ := by
  rw [← id_tensorHom]
  have := Stacks.SheafOfModules.OnSpace.monoidal_tensorHom X.toRingedSpace (𝟙 F) φ
  erw [Category.id_comp, Category.comp_id] at this
  refine this.trans ?_
  erw [Functor.uncurry_obj_map]
  exact (congrArg (· ≫ _) (congrArg (fun t => NatTrans.app t G)
    (CategoryTheory.Functor.map_id _ F))).trans (Category.id_comp _)

private instance (G : X.Modules) : PreservesFiniteColimits (tensorLeftFunctor G) :=
  Stacks.SheafOfModules.FlatTensorShortExact.preservesFiniteColimits_sheafTensor_obj
    (J := Opens.grothendieckTopology X) ⟨X.presheaf, X.IsSheaf⟩ G

/-- **The short exact sequence from a cokernel.** If `σ : 𝒪 ⟶ L` has cokernel `B ⊗ L`, and
multiplication by `σ` is injective on `F ⊗ A`, then `0 ⟶ F ⊗ A ⟶ (F ⊗ A) ⊗ L ⟶ (F ⊗ N) ⊗ L ⟶ 0`
is (up to isomorphism) short exact whenever `A ⊗ B ≅ N`. -/
private theorem exists_shortExact_of_cokernel (F L A B N : X.Modules) (σ : 𝟙_ X.Modules ⟶ L)
    (eQ : cokernel σ ≅ B ⊗ L) (c : A ⊗ B ≅ N)
    (hmono : Mono ((ρ_ (F ⊗ A)).inv ≫ (F ⊗ A) ◁ σ)) :
    ∃ S : ShortComplex X.Modules, S.ShortExact ∧ Nonempty (S.X₁ ≅ F ⊗ A) ∧
      Nonempty (S.X₂ ≅ (F ⊗ A) ⊗ L) ∧ Nonempty (S.X₃ ≅ (F ⊗ N) ⊗ L) := by
  let G := F ⊗ A
  let S : ShortComplex X.Modules := (ShortComplex.cokernelSequence σ).map (tensorLeftFunctor G)
  have hex : S.Exact := by
    haveI : (S.HasHomology) := inferInstance
    exact (ShortComplex.cokernelSequence_exact σ).map_of_epi_of_preservesCokernel
      (tensorLeftFunctor G)
      (inferInstance : Epi (cokernel.π σ)) inferInstance
  have hfm : Mono (G ◁ σ) := by
    have : G ◁ σ = (ρ_ G).hom ≫ ((ρ_ G).inv ≫ G ◁ σ) := by simp
    rw [this]
    infer_instance
  haveI : Mono S.f := by
    show Mono ((tensorLeftFunctor G).map σ)
    rw [← whiskerLeft_eq_tensorLeftFunctor_map]
    exact hfm
  haveI : Epi S.g := by
    show Epi ((tensorLeftFunctor G).map (cokernel.π σ))
    exact inferInstance
  refine ⟨S, ⟨hex⟩, ⟨ρ_ G⟩, ⟨Iso.refl _⟩, ⟨?_⟩⟩
  exact (tensorLeftFunctor G).mapIso eQ ≪≫ (α_ G B L).symm ≪≫ (whiskerRightIso (α_ F A B) L) ≪≫
    whiskerRightIso (whiskerLeftIso F c) L

/-- Twisting a short exact sequence by an invertible module. -/
private theorem exists_shortExact_twist (L P Q G N' : X.Modules)
    [Stacks.Ample.IsInvertibleModule X P]
    (eLP : L ⊗ P ≅ Q) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (e1 : S.X₁ ≅ G) (e2 : S.X₂ ≅ G ⊗ L) (e3 : S.X₃ ≅ N' ⊗ L) :
    ∃ S' : ShortComplex X.Modules, S'.ShortExact ∧ Nonempty (S'.X₁ ≅ G ⊗ P) ∧
      Nonempty (S'.X₂ ≅ G ⊗ Q) ∧ Nonempty (S'.X₃ ≅ N' ⊗ Q) := by
  let Fu : X.Modules ⥤ X.Modules :=
    (Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).flip.obj P
  have : Fu.IsEquivalence :=
    (Stacks.SheafOfModules.Invertible.isInvertible_iff_tensorRightFunctor_isEquivalence
      X.presheaf X.ringCatSheaf.2 P).1 ‹_›
  have : Fu.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full Fu
  have h := hS.map_of_exact Fu
  refine ⟨_, h, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · exact whiskerRightIso e1 P
  · exact whiskerRightIso e2 P ≪≫ α_ G L P ≪≫ whiskerLeftIso G eLP
  · exact whiskerRightIso e3 P ≪≫ α_ N' L P ≪≫ whiskerLeftIso N' eLP

open Stacks.ProjectionFormula Stacks.RingedSpace RingedSpaceModuleAdjunction in
/-- `𝒪_D ⊗ L ≅ i_* i^* L` for a closed subscheme `i : D ⟶ X` and invertible `L`. -/
private noncomputable def structureSheafTensorIso (D : X.IdealSheafData) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    ((Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ D.subscheme.Modules)) ⊗ L ≅
      (Scheme.Modules.pushforward D.subschemeι).obj
        ((Scheme.Modules.pullback D.subschemeι).obj L) := by
  have hinv : Stacks.SheafOfModules.IsInvertible X.sheaf.obj
      (structureRingSheaf X.toRingedSpace).property L := ‹_›
  let i := D.subschemeι.toLRSHom.toShHom
  have hiso := isIso_projectionFormulaMap i
    (SheafOfModules.unit (structureRingSheaf D.subscheme.toRingedSpace)) L
  have hsc := isIso_structureComparison i L
  let ψi : ((Functor.uncurry.obj
          (Stacks.SheafOfModules.Tensor.sheafTensor
            ⟨D.subscheme.toRingedSpace.presheaf, D.subscheme.toRingedSpace.IsSheaf⟩))).obj
        (SheafOfModules.unit (structureRingSheaf D.subscheme.toRingedSpace),
          (pullbackFunctor i).obj L) ≅ (pullbackFunctor i).obj L :=
    (@asIso _ _ _ _ _ hsc).symm ≪≫ (pullbackFunctor i).mapIso (unitTensorIso X.toRingedSpace L)
  exact (@asIso _ _ _ _ _ hiso) ≪≫ (pushforwardFunctor i).mapIso ψi

/-- The structure sheaf `𝒪_D` of a closed subscheme, as an `𝒪_X`-module. -/
private noncomputable abbrev structureSheafOf (D : X.IdealSheafData) : X.Modules :=
  (Scheme.Modules.pushforward D.subschemeι).obj (𝟙_ _)

/-- The cokernel of the map `𝒪_X ⟶ L` of a section `s` is `𝒪_{Z(s)} ⊗ L`. -/
private theorem nonempty_cokernel_iso_zeroScheme (L : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] (s : Γ(L, ⊤)) :
    Nonempty ((cokernel (((SheafOfModules.unitHomEquiv L).symm
        ((Stacks.NonvanishingSpelling.sectionsEquiv X L).symm s)) : 𝟙_ X.Modules ⟶ L) :
        X.Modules) ≅ (structureSheafOf (zeroScheme X L s) ⊗ L)) := by
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L := ‹_›
  obtain ⟨sec, rfl⟩ := (Stacks.NonvanishingSpelling.sectionsEquiv X L).surjective s
  rw [Equiv.symm_apply_apply]
  obtain ⟨e, -⟩ := exists_cokernelIso_unit_zeroScheme X L sec
  exact ⟨e ≪≫ (structureSheafTensorIso _ L).symm⟩

/-- The quotient map `𝒪_X ⟶ 𝒪_D`. -/
private noncomputable abbrev quotMap (D : X.IdealSheafData) :
    𝟙_ X.Modules ⟶ structureSheafOf D :=
  Stacks.IdealSheafSequence.divisorQuotientMap D

/-- The kernel of `𝒪_X(U) ⟶ 𝒪_D(U)` on an affine open `U` is the ideal of `D`. -/
private theorem quotMap_app_eq_zero_iff (D : X.IdealSheafData) (U : X.affineOpens)
    (r : (𝟙_ X.Modules).val.obj (Opposite.op U.1)) :
    (quotMap D).val.app (Opposite.op U.1) r = 0 ↔ (r : Γ(X, U.1)) ∈ D.ideal U := by
  change D.subschemeι.app U.1 r = 0 ↔ _
  conv_rhs => rw [← Scheme.IdealSheafData.ker_subschemeι D]
  rw [Scheme.Hom.ker_apply]
  rfl

/-- A section of a sheaf of modules which vanishes on all affine opens contained in `V` is zero. -/
private theorem eq_zero_of_forall_affine (T : X.Modules) (V : X.Opens)
    (t : T.val.obj (Opposite.op V))
    (h : ∀ (U : X.affineOpens) (hU : (U : X.Opens) ≤ V),
      (T.val.map (homOfLE hU).op).hom t = 0) : t = 0 := by
  have hs : TopCat.Presheaf.IsSheaf ((SheafOfModules.toSheaf X.ringCatSheaf).obj T).obj :=
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj T).property
  refine hs.section_ext (s := t) (t := 0) fun x hx => ?_
  obtain ⟨U, hU, hxU, hUV⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1
    (X.isBasis_affineOpens) hx
  refine ⟨U, hUV, hxU, ?_⟩
  rw [map_zero]
  exact h ⟨U, hU⟩ hUV

private theorem nat_app {T T' : X.Modules} (ψ : T ⟶ T') (V U : X.Opens) (hU : U ≤ V)
    (r : T.val.obj (Opposite.op V)) :
    (T'.val.map (homOfLE hU).op).hom (ψ.val.app (Opposite.op V) r) =
      ψ.val.app (Opposite.op U) ((T.val.map (homOfLE hU).op).hom r) :=
  (PresheafOfModules.naturality_apply ψ.val (homOfLE hU).op r).symm

/-- If `r` dies in `𝒪_D` and `D ≤ D'`, then `r` dies in `𝒪_{D'}`. -/
private theorem quotMap_app_eq_zero_of_le {D D' : X.IdealSheafData} (h : D ≤ D') (V : X.Opens)
    (r : (𝟙_ X.Modules).val.obj (Opposite.op V)) (hr : (quotMap D).val.app (Opposite.op V) r = 0) :
    (quotMap D').val.app (Opposite.op V) r = 0 := by
  refine eq_zero_of_forall_affine (structureSheafOf D') V _ fun U hU => ?_
  rw [nat_app (quotMap D') V U hU r]
  have h1 : (quotMap D).val.app (Opposite.op U.1)
      ((((𝟙_ X.Modules).val.map (homOfLE hU).op).hom r)) = 0 := by
    rw [← nat_app (quotMap D) V U hU r, hr, map_zero]
    rfl
  exact (quotMap_app_eq_zero_iff D' U _).2 (h U ((quotMap_app_eq_zero_iff D U _).1 h1))

private theorem exists_add_of_mem_sup {R : Type*} [CommRing R] (I J : Ideal R) (x : R)
    (h : x ∈ I ⊔ J) : ∃ a ∈ I, ∃ b ∈ J, a + b = x :=
  Submodule.mem_sup.1 h

private theorem app_add_zero {T : X.Modules} (ψ : 𝟙_ X.Modules ⟶ T) (U : X.Opens)
    (a b : Γ(X, U)) (ha : ψ.val.app (Opposite.op U) a = 0) (hb : ψ.val.app (Opposite.op U) b = 0) :
    ψ.val.app (Opposite.op U) (a + b) = 0 :=
  (map_add (ψ.val.app (Opposite.op U)).hom a b).trans
    ((congrArg₂ (· + ·) ha hb).trans (add_zero 0))

/-- A morphism `ψ : 𝒪_X ⟶ T` that vanishes on the sections killed in `𝒪_W` and in `𝒪_Z`
vanishes on the sections killed in `𝒪_{W ⊔ Z}`. -/
private theorem app_eq_zero_of_quotMap_sup {W Z : X.IdealSheafData} {T : X.Modules}
    (ψ : 𝟙_ X.Modules ⟶ T)
    (hW : ∀ (V : X.Opens) (r : (𝟙_ X.Modules).val.obj (Opposite.op V)),
      (quotMap W).val.app (Opposite.op V) r = 0 → ψ.val.app (Opposite.op V) r = 0)
    (hZ : ∀ (V : X.Opens) (r : (𝟙_ X.Modules).val.obj (Opposite.op V)),
      (quotMap Z).val.app (Opposite.op V) r = 0 → ψ.val.app (Opposite.op V) r = 0)
    (V : X.Opens) (r : (𝟙_ X.Modules).val.obj (Opposite.op V))
    (hr : (quotMap (W ⊔ Z)).val.app (Opposite.op V) r = 0) :
    ψ.val.app (Opposite.op V) r = 0 := by
  refine eq_zero_of_forall_affine T V _ fun U hU => ?_
  rw [nat_app ψ V U hU r]
  have h1 : (quotMap (W ⊔ Z)).val.app (Opposite.op U.1)
      ((((𝟙_ X.Modules).val.map (homOfLE hU).op).hom r)) = 0 := by
    rw [← nat_app (quotMap (W ⊔ Z)) V U hU r, hr, map_zero]
    rfl
  have h2 := (quotMap_app_eq_zero_iff (W ⊔ Z) U _).1 h1
  have h3 : (W ⊔ Z).ideal U = W.ideal U ⊔ Z.ideal U := by
    rw [Scheme.IdealSheafData.ideal_sup]
    rfl
  rw [h3] at h2
  obtain ⟨a, ha, b, hb, hab⟩ := exists_add_of_mem_sup (R := Γ(X, U.1)) _ _ _ h2
  have ha' := hW U.1 a ((quotMap_app_eq_zero_iff W U a).2 ha)
  have hb' := hZ U.1 b ((quotMap_app_eq_zero_iff Z U b).2 hb)
  have hψ := app_add_zero ψ U.1 a b ha' hb'
  exact (congrArg (fun z => ψ.val.app (Opposite.op U.1) z) hab.symm).trans hψ

private theorem whiskerRight_eq_TR_map (G : X.Modules) {A B : X.Modules} (f : A ⟶ B) :
    f ▷ G =
      ((Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).flip.obj G).map f := by
  rw [← tensorHom_id]
  have := Stacks.SheafOfModules.OnSpace.monoidal_tensorHom X.toRingedSpace f (𝟙 G)
  erw [Category.id_comp, Category.comp_id] at this
  refine this.trans ?_
  erw [Functor.uncurry_obj_map]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

private theorem epi_whiskerRight (G : X.Modules) {A B : X.Modules} (f : A ⟶ B) [hf : Epi f] :
    Epi (f ▷ G) := by
  let F : X.Modules ⥤ X.Modules :=
    (Stacks.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩).flip.obj G
  haveI : PreservesFiniteColimits F :=
    Stacks.SheafOfModules.preservesFiniteColimits_sheafTensorFlipObj
      (J := Opens.grothendieckTopology X) ⟨X.presheaf, X.IsSheaf⟩ G
  rw [whiskerRight_eq_TR_map]
  exact preserves_epi_of_preservesColimit F f

private theorem whiskerLeft_zero' (G : X.Modules) {A B : X.Modules} :
    G ◁ (0 : A ⟶ B) = 0 := by
  rw [whiskerLeft_eq_tensorLeftFunctor_map]
  exact Functor.map_zero _ _ _

private theorem epi_whiskerLeft (G : X.Modules) {A B : X.Modules} (f : A ⟶ B) [hf : Epi f] :
    Epi (G ◁ f) := by
  rw [whiskerLeft_eq_tensorLeftFunctor_map]
  exact (inferInstance : Epi ((tensorLeftFunctor G).map f))

/-- **Tensor product of quotients of `𝒪_X`.** If `A`, `B`, `N` are quotients of `𝒪_X` with
kernels `κ_A`, `κ_B`, `κ_N`, such that a map out of `𝒪_X` which kills the kernels of `A` and of `B`
kills the kernel of `N`, and the kernels of `A` and `B` die in `N`, then `A ⊗ B ≅ N`. -/
private theorem nonempty_tensor_iso_of_quotients {A B N KA KB KN : X.Modules}
    (πA : 𝟙_ X.Modules ⟶ A) (πB : 𝟙_ X.Modules ⟶ B) (πN : 𝟙_ X.Modules ⟶ N)
    (κA : KA ⟶ 𝟙_ X.Modules) (κB : KB ⟶ 𝟙_ X.Modules) (κN : KN ⟶ 𝟙_ X.Modules)
    (zA : κA ≫ πA = 0) (zB : κB ≫ πB = 0) (zN : κN ≫ πN = 0)
    (hA : (ShortComplex.mk κA πA zA).ShortExact) (hB : (ShortComplex.mk κB πB zB).ShortExact)
    (hN : (ShortComplex.mk κN πN zN).ShortExact)
    (eA : κA ≫ πN = 0) (eB : κB ≫ πN = 0)
    (H : ∀ (T : X.Modules) (ψ : 𝟙_ X.Modules ⟶ T), κA ≫ ψ = 0 → κB ≫ ψ = 0 → κN ≫ ψ = 0) :
    Nonempty (A ⊗ B ≅ N) := by
  haveI : Epi πA := hA.epi_g
  haveI : Epi πB := hB.epi_g
  haveI : Epi πN := hN.epi_g
  let q : A ⟶ N := hA.exact.desc πN eA
  have hq : πA ≫ q = πN := hA.exact.g_desc πN eA
  let S0 : ShortComplex X.Modules := (ShortComplex.mk κB πB zB).map (tensorLeftFunctor A)
  have hS0 : S0.Exact :=
    hB.exact.map_of_epi_of_preservesCokernel (tensorLeftFunctor A) inferInstance inferInstance
  haveI : Epi S0.g := (inferInstance : Epi ((tensorLeftFunctor A).map πB))
  have hcond : S0.f ≫ ((ρ_ A).hom ≫ q) = 0 := by
    have hf : S0.f = A ◁ κB := (whiskerLeft_eq_tensorLeftFunctor_map A _ _ κB).symm
    rw [hf]
    haveI : Epi (πA ▷ KB) := epi_whiskerRight KB πA
    refine (cancel_epi (πA ▷ KB)).1 ?_
    calc (πA ▷ KB) ≫ A ◁ κB ≫ (ρ_ A).hom ≫ q
        = ((𝟙_ X.Modules) ◁ κB ≫ πA ▷ (𝟙_ X.Modules)) ≫ (ρ_ A).hom ≫ q := by
          rw [← Category.assoc, ← whisker_exchange]
      _ = (𝟙_ X.Modules) ◁ κB ≫ (πA ▷ (𝟙_ X.Modules) ≫ (ρ_ A).hom) ≫ q := by
          simp only [Category.assoc]
      _ = (𝟙_ X.Modules) ◁ κB ≫ ((ρ_ (𝟙_ X.Modules)).hom ≫ πA) ≫ q := by
          rw [rightUnitor_naturality]
      _ = (𝟙_ X.Modules) ◁ κB ≫ (λ_ (𝟙_ X.Modules)).hom ≫ πN := by
          rw [← unitors_equal, Category.assoc, hq]
      _ = (λ_ KB).hom ≫ κB ≫ πN := by
          rw [← Category.assoc, leftUnitor_naturality, Category.assoc]
      _ = (πA ▷ KB) ≫ 0 := by rw [eB, comp_zero, comp_zero]
  let g : A ⊗ B ⟶ N := hS0.desc ((ρ_ A).hom ≫ q) hcond
  have hg : A ◁ πB ≫ g = (ρ_ A).hom ≫ q := by
    rw [whiskerLeft_eq_tensorLeftFunctor_map]
    exact hS0.g_desc _ hcond
  let m : 𝟙_ X.Modules ⟶ A ⊗ B := πA ≫ (ρ_ A).inv ≫ A ◁ πB
  have hmA : κA ≫ m = 0 := by
    simp only [m, ← Category.assoc, zA, zero_comp]
  have hmB : κB ≫ m = 0 := by
    calc κB ≫ πA ≫ (ρ_ A).inv ≫ A ◁ πB
        = κB ≫ ((ρ_ (𝟙_ X.Modules)).inv ≫ πA ▷ (𝟙_ X.Modules)) ≫ A ◁ πB := by
          rw [← Category.assoc πA, rightUnitor_inv_naturality]
      _ = κB ≫ (ρ_ (𝟙_ X.Modules)).inv ≫ (𝟙_ X.Modules) ◁ πB ≫ πA ▷ B := by
          simp only [Category.assoc, ← whisker_exchange]
      _ = ((λ_ KB).inv ≫ (𝟙_ X.Modules) ◁ κB) ≫ (𝟙_ X.Modules) ◁ πB ≫ πA ▷ B := by
          rw [← unitors_inv_equal, ← Category.assoc κB, leftUnitor_inv_naturality]
      _ = (λ_ KB).inv ≫ (𝟙_ X.Modules) ◁ (κB ≫ πB) ≫ πA ▷ B := by
          simp only [Category.assoc, whiskerLeft_comp]
      _ = 0 := by rw [zB, whiskerLeft_zero', zero_comp, comp_zero]
  have hm : κN ≫ m = 0 := H _ m hmA hmB
  let h : N ⟶ A ⊗ B := hN.exact.desc m hm
  have hh : πN ≫ h = m := hN.exact.g_desc m hm
  have hmg : m ≫ g = πN := by
    simp only [m, Category.assoc, hg, Iso.inv_hom_id_assoc, hq]
  haveI : Epi (A ◁ πB) := epi_whiskerLeft A πB
  haveI : Epi m := inferInstanceAs (Epi (πA ≫ (ρ_ A).inv ≫ A ◁ πB))
  refine ⟨⟨g, h, ?_, ?_⟩⟩
  · exact (cancel_epi m).1 (by rw [← Category.assoc, hmg, hh, Category.comp_id])
  · exact (cancel_epi πN).1 (by rw [← Category.assoc, hh, hmg, Category.comp_id])

/-- Sections of the middle term of a short exact sequence of modules that die in the third term
come from the first term. -/
private theorem exists_app_eq_of_shortExact (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (V : X.Opensᵒᵖ) (y : S.X₂.val.obj V) (hy : S.g.val.app V y = 0) :
    ∃ x, S.f.val.app V x = y := by
  have key : ∀ (S : ShortComplex (SheafOfModules.{u} X.ringCatSheaf)) (hS : S.ShortExact)
      (V : X.Opensᵒᵖ) (y : S.X₂.val.obj V) (hy : S.g.val.app V y = 0),
      ∃ x, S.f.val.app V x = y := by
    intro S hS V y hy
    haveI : Mono S.f := hS.mono_f
    let E : SheafOfModules.{u} X.ringCatSheaf ⥤ ModuleCat.{u} (X.ringCatSheaf.obj.obj V) :=
      SheafOfModules.forget X.ringCatSheaf ⋙ PresheafOfModules.evaluation X.ringCatSheaf.obj V
    haveI : E.PreservesZeroMorphisms := inferInstance
    haveI : PreservesLimit (parallelPair S.g 0) E := inferInstance
    have h := hS.exact.map_of_mono_of_preservesKernel E inferInstance inferInstance
    rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at h
    have hy' : y ∈ LinearMap.ker (S.map E).g.hom := hy
    rw [← h] at hy'
    obtain ⟨x, hx⟩ := hy'
    exact ⟨x, hx⟩
  exact key S hS V y hy

/-- The ideal sheaf of `D`, as an `𝒪_X`-module. -/
private noncomputable abbrev idealSheafOf (D : X.IdealSheafData) : X.Modules :=
  Stacks.ClosedImmersion.idealSheaf D.subschemeι.toLRSHom.toShHom

/-- The inclusion of the ideal sheaf of `D` into `𝒪_X`. -/
private noncomputable abbrev idealMap (D : X.IdealSheafData) : idealSheafOf D ⟶ 𝟙_ X.Modules :=
  Stacks.IdealSheafSequence.divisorIdealMap D

private theorem idealMap_comp_quotMap (D : X.IdealSheafData) : idealMap D ≫ quotMap D = 0 :=
  (Stacks.IdealSheafSequence.divisorIdeal_shortExact D).choose

private theorem idealMap_comp_quotMap_of_le {D D' : X.IdealSheafData} (h : D ≤ D') :
    idealMap D ≫ quotMap D' = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext a
  have h0 := idealMap_comp_quotMap D
  have hr : (quotMap D).val.app (Opposite.op V) ((idealMap D).val.app (Opposite.op V) a) = 0 :=
    congrArg (fun φ => φ.val.app (Opposite.op V) a) h0
  exact quotMap_app_eq_zero_of_le h V _ hr

/-- The structure sheaves of closed subschemes multiply: `𝒪_W ⊗ 𝒪_Z ≅ 𝒪_{W ⊓ Z}`, where the
ideal of the intersection is `I_W ⊔ I_Z`. -/
private theorem nonempty_tensor_structureSheafOf_sup (W Z : X.IdealSheafData) :
    Nonempty (structureSheafOf W ⊗ structureSheafOf Z ≅ structureSheafOf (W ⊔ Z)) := by
  obtain ⟨zW, hW⟩ := Stacks.IdealSheafSequence.divisorIdeal_shortExact W
  obtain ⟨zZ, hZ⟩ := Stacks.IdealSheafSequence.divisorIdeal_shortExact Z
  obtain ⟨zN, hN⟩ := Stacks.IdealSheafSequence.divisorIdeal_shortExact (W ⊔ Z)
  refine nonempty_tensor_iso_of_quotients (quotMap W) (quotMap Z) (quotMap (W ⊔ Z))
    (idealMap W) (idealMap Z) (idealMap (W ⊔ Z)) zW zZ zN hW hZ hN
    (idealMap_comp_quotMap_of_le le_sup_left)
    (idealMap_comp_quotMap_of_le le_sup_right) ?_
  intro T ψ h1 h2
  have hW' : ∀ (V : X.Opens) (r : (𝟙_ X.Modules).val.obj (Opposite.op V)),
      (quotMap W).val.app (Opposite.op V) r = 0 → ψ.val.app (Opposite.op V) r = 0 := by
    intro V r hr
    obtain ⟨x, hx⟩ := exists_app_eq_of_shortExact _ hW (Opposite.op V) r hr
    rw [← hx]
    exact congrArg (fun φ => φ.val.app (Opposite.op V) x) h1
  have hZ' : ∀ (V : X.Opens) (r : (𝟙_ X.Modules).val.obj (Opposite.op V)),
      (quotMap Z).val.app (Opposite.op V) r = 0 → ψ.val.app (Opposite.op V) r = 0 := by
    intro V r hr
    obtain ⟨x, hx⟩ := exists_app_eq_of_shortExact _ hZ (Opposite.op V) r hr
    rw [← hx]
    exact congrArg (fun φ => φ.val.app (Opposite.op V) x) h2
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext a
  have hr : (quotMap (W ⊔ Z)).val.app (Opposite.op V)
      ((idealMap (W ⊔ Z)).val.app (Opposite.op V) a) = 0 :=
    congrArg (fun φ => φ.val.app (Opposite.op V) a) (idealMap_comp_quotMap (W ⊔ Z))
  exact app_eq_zero_of_quotMap_sup ψ hW' hZ' V _ hr

/-- The closed subscheme cut out by the zero ideal is `X`. -/
private theorem nonempty_structureSheafOf_bot :
    Nonempty (structureSheafOf (⊥ : X.IdealSheafData) ≅ 𝟙_ X.Modules) :=
  ⟨Scheme.Modules.pushforwardUnitIso (⊥ : X.IdealSheafData).subschemeι⟩

private theorem sectionZeroScheme_succ {L : X.Modules}
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L] {r : ℕ}
    (s : Fin r → Γ(L, ⊤)) {j : ℕ} (hj : j < r) :
    sectionZeroScheme L s (j + 1) = sectionZeroScheme L s j ⊔ zeroScheme X L (s ⟨j, hj⟩) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact le_sup_of_le_left
        (le_iSup₂ (f := fun (i : Fin r) (_ : (i : ℕ) < j) => zeroScheme X L (s i)) i h)
    · have : i = ⟨j, hj⟩ := Fin.ext h
      subst this
      exact le_sup_right
  · refine sup_le (iSup₂_le fun i hi => ?_) ?_
    · exact le_iSup₂ (f := fun (i : Fin r) (_ : (i : ℕ) < j + 1) => zeroScheme X L (s i)) i
        (Nat.lt_succ_of_lt hi)
    · exact le_iSup₂ (f := fun (i : Fin r) (_ : (i : ℕ) < j + 1) => zeroScheme X L (s i))
        (⟨j, hj⟩ : Fin r) (Nat.lt_succ_self j)

end Sheaves

/-- **Sections on a complete intersection are bounded by sections on `X`.** Let `X` be a scheme
over a field `k`, `L` an invertible `𝒪_X`-module, `ℱ` an `𝒪_X`-module with `H⁰(X, ℱ)`
finite-dimensional, and `s = (s₀, …, s_{r-1})` global sections of `L` with zero schemes
`W_j = W_j(s)`. If multiplication by `s j` is injective on `ℱ ⊗ 𝒪_{W_j}` for every `j < r`, and
`Hⁱ(X, ℱ ⊗ L^{-t}) = 0` for all `i ≥ 1` and `1 ≤ t ≤ r`, then
`h⁰(X, ℱ ⊗ 𝒪_{W_r}) ≤ h⁰(X, ℱ)`. -/
@[mmp "lem_nud_ci_sections_bound"]
public theorem finrank_cohomologyOverField_tensor_sectionZeroScheme_le {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (F : X.Modules) {r : ℕ} (s : Fin r → Γ(L, ⊤))
    [FiniteDimensional k (cohomologyOverField k f F 0)]
    (hmul : ∀ j : Fin r,
      Mono ((ρ_ (F ⊗ (Scheme.Modules.pushforward
          (sectionZeroScheme L s j).subschemeι).obj (𝟙_ _))).inv ≫
        (F ⊗ (Scheme.Modules.pushforward (sectionZeroScheme L s j).subschemeι).obj (𝟙_ _)) ◁
          ((SheafOfModules.unitHomEquiv L).symm
            ((Stacks.NonvanishingSpelling.sectionsEquiv X L).symm (s j)) : 𝟙_ X.Modules ⟶ L)))
    (hvan : ∀ i : ℕ, 1 ≤ i → ∀ t : ℕ, 1 ≤ t → t ≤ r →
      Subsingleton (cohomologyOverField k f
        (F ⊗ @Stacks.Ample.tensorPowModule X L ‹_› (-(t : ℤ))) i)) :
    Module.finrank k (cohomologyOverField k f
        (F ⊗ (Scheme.Modules.pushforward (sectionZeroScheme L s r).subschemeι).obj (𝟙_ _)) 0) ≤
      Module.finrank k (cohomologyOverField k f F 0) := by
  haveI hinvL : Stacks.Ample.IsInvertibleModule X L := ‹_›
  let T : ℕ → X.Modules := fun t => Stacks.Ample.tensorPowModule X L (-(t : ℤ))
  let M : ℕ → ℕ → X.Modules := fun j t =>
    (F ⊗ structureSheafOf (sectionZeroScheme L s j)) ⊗ T t
  have hT : ∀ t, Stacks.Ample.IsInvertibleModule X (T t) := fun t =>
    Stacks.Ample.isInvertibleModule_tensorPowModule X L _
  have hLT : ∀ t, Nonempty (L ⊗ T (t + 1) ≅ T t) := by
    intro t
    refine ⟨whiskerRightIso (Stacks.Ample.tensorPowModuleOneIso X L).symm (T (t + 1)) ≪≫
      Stacks.Ample.tensorPowModuleAddIso X L 1 (-((t + 1 : ℕ) : ℤ)) ≪≫ eqToIso ?_⟩
    show Stacks.Ample.tensorPowModule X L (1 + -((t + 1 : ℕ) : ℤ)) =
      Stacks.Ample.tensorPowModule X L (-(t : ℤ))
    congr 1
    push_cast
    ring
  have hseq : ∀ j, j < r → ∀ t : ℕ, ∃ S : ShortComplex X.Modules, S.ShortExact ∧
      Nonempty (S.X₁ ≅ M j (t + 1)) ∧ Nonempty (S.X₂ ≅ M j t) ∧
      Nonempty (S.X₃ ≅ M (j + 1) t) := by
    intro j hj t
    obtain ⟨eQ⟩ := nonempty_cokernel_iso_zeroScheme L (s ⟨j, hj⟩)
    obtain ⟨c⟩ := nonempty_tensor_structureSheafOf_sup (sectionZeroScheme L s j)
      (zeroScheme X L (s ⟨j, hj⟩))
    rw [← sectionZeroScheme_succ s hj] at c
    obtain ⟨S, hS, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩ := exists_shortExact_of_cokernel F L
      (structureSheafOf (sectionZeroScheme L s j)) (structureSheafOf (zeroScheme X L (s ⟨j, hj⟩)))
      (structureSheafOf (sectionZeroScheme L s (j + 1))) _ eQ c (hmul ⟨j, hj⟩)
    obtain ⟨eLP⟩ := hLT t
    haveI := hT (t + 1)
    exact exists_shortExact_twist L (T (t + 1)) (T t) _ _ eLP S hS e1 e2 e3
  have hT0 : Nonempty (T 0 ≅ 𝟙_ X.Modules) := by
    refine ⟨eqToIso ?_ ≪≫ Stacks.Ample.tensorPowModuleZeroIso X L⟩
    show Stacks.Ample.tensorPowModule X L (-((0 : ℕ) : ℤ)) = Stacks.Ample.tensorPowModule X L 0
    congr 1
  obtain ⟨e0⟩ := hT0
  have hbase : ∀ t, Nonempty (M 0 t ≅ F ⊗ T t) := by
    intro t
    have h0 : sectionZeroScheme L s 0 = ⊥ := by simp
    obtain ⟨b⟩ := nonempty_structureSheafOf_bot (X := X)
    exact ⟨whiskerRightIso (whiskerLeftIso F (eqToIso (congrArg structureSheafOf h0) ≪≫ b) ≪≫
      ρ_ F) (T t)⟩
  have hM00 : M 0 0 ≅ F := (hbase 0).some ≪≫ whiskerLeftIso F e0 ≪≫ ρ_ F
  have hMr0 : M r 0 ≅ F ⊗ structureSheafOf (sectionZeroScheme L s r) :=
    whiskerLeftIso _ e0 ≪≫ ρ_ _
  haveI : FiniteDimensional k (cohomologyOverField k f (M 0 0) 0) := fd_of_iso f hM00.symm 0
  have hvan' : ∀ i : ℕ, 1 ≤ i → ∀ t : ℕ, 1 ≤ t → t ≤ r →
      Subsingleton (cohomologyOverField k f (M 0 t) i) := fun i hi t ht htr =>
    subsingleton_of_iso f (hbase t).some.symm i (hvan i hi t ht htr)
  obtain ⟨-, hfd, hle⟩ := chain_aux f r M hseq hvan' r le_rfl
  rw [← finrank_cohomologyOverField_eq_of_iso k f hMr0 0]
  rw [← finrank_cohomologyOverField_eq_of_iso k f hM00 0] at *
  exact hle

end MMP.Intersection

end
