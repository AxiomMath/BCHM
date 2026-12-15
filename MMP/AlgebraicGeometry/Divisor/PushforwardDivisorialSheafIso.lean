module

public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveFiniteTypeAux

/-!
# Push-forwards of divisorial sheaves identified through the function fields

Let `X` and `Y` be integral, locally Noetherian, normal schemes with morphisms `πX : X ⟶ S` and
`πY : Y ⟶ S` sending the generic points to the same point of `S`. A rational function `c` of `X`
restricts to a section of the sheaf of rational functions `𝒦_X` over every open `O`; this
restriction `K(X) → 𝒦_X(O)` is surjective, being bijective when `O` contains the generic point
and having a trivial target otherwise.

Hence a ring map `τ : K(X) → K(Y)` which is compatible with the maps from `𝒪_S` and carries the
sections of `𝒪_X(A)` over `πX⁻¹ V` to sections of `𝒪_Y(A')` over `πY⁻¹ V`, for every open `V` of
`S`, induces a morphism of `𝒪_S`-modules `πX_* 𝒪_X(A) ⟶ πY_* 𝒪_Y(A')`, given on sections by `τ`.
If `τ` is an isomorphism identifying the sections on both sides, the push-forwards are isomorphic.

We also record that a morphism from an irreducible scheme is dominant exactly when the image of
the generic point is dense, the form in which dominance is transported along such a pair
`πX`, `πY`.

## Main definitions

* `MMP.Mori.restrictFunctionField X O`: the restriction `K(X) →+* 𝒦_X(O)`.

## Main results

* `MMP.Mori.restrictFunctionField_surjective`: the restriction `K(X) → 𝒦_X(O)` is surjective.
* `MMP.Mori.exists_hom_pushforward_divisorialSheaf`: a ring map of function fields preserving
  the sections induces `πX_* 𝒪_X(A) ⟶ πY_* 𝒪_Y(A')`.
* `MMP.Mori.nonempty_iso_pushforward_divisorialSheaf`: an isomorphism of function fields
  identifying the sections induces `πX_* 𝒪_X(A) ≅ πY_* 𝒪_Y(A')`.
* `AlgebraicGeometry.isDominant_iff_closure_genericPoint`: a morphism from an irreducible scheme
  is dominant if and only if the closure of the image of the generic point is everything.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

open Helpers_lem_voc_fg_non_positive Helpers_lem_voc_section_algebra_non_positive

/-- The restriction to an open `O` of a rational function of an integral scheme `X`, as a section
of the sheaf of rational functions `𝒦_X` over `O`. -/
noncomputable abbrev restrictFunctionField (X : Scheme.{u}) [IsIntegral X] (O : X.Opens) :
    X.functionField →+* ToType ((rationalFunctionsPresheaf X).obj (Opposite.op O)) :=
  ((rationalFunctionsPresheaf X).map (homOfLE le_top : O ⟶ ⊤).op).hom.comp
    ((rationalFunctionsPresheafTopEquiv X).symm.toRingHom.comp
      (rationalFunctionsEquivFunctionField X).symm.toRingHom)

/-- Every section of `𝒦_X` over an open `O` of an integral scheme is the restriction of a
rational function. -/
theorem restrictFunctionField_surjective (X : Scheme.{u}) [IsIntegral X] (O : X.Opens) :
    Function.Surjective (restrictFunctionField X O) := by
  by_cases h : genericPoint X ∈ O
  · exact (bijective_restrict O h).2
  · haveI := subsingleton_rationalFunctionsPresheaf_obj O h
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- Restricting a rational function to `O` and then to `O' ≤ O` restricts it to `O'`. -/
private theorem rationalFunctionsPresheaf_map_restrictFunctionField (X : Scheme.{u})
    [IsIntegral X] {O O' : X.Opens} (i : O' ⟶ O) (c : X.functionField) :
    (rationalFunctionsPresheaf X).map i.op (restrictFunctionField X O c) =
      restrictFunctionField X O' c :=
  rfl

variable {X Y S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]

/-- A ring map of function fields compatible with the maps from the base and carrying sections of
`𝒪_X(A)` over `πX⁻¹ V` to sections of `𝒪_Y(A')` over `πY⁻¹ V` induces a morphism of
`𝒪_S`-modules `πX_* 𝒪_X(A) ⟶ πY_* 𝒪_Y(A')`, which is given on sections by that ring map. -/
theorem exists_hom_pushforward_divisorialSheaf (πX : X ⟶ S) (πY : Y ⟶ S)
    (hη : πX (genericPoint X) = πY (genericPoint Y)) (A : Divisor X) (A' : Divisor Y)
    (τ : X.functionField →+* Y.functionField)
    (hC : ∀ (V : S.Opens) (r : Γ(S, V)), ∃ c : X.functionField,
      restrictFunctionField X (πX ⁻¹ᵁ V) c = algebraMap Γ(X, πX ⁻¹ᵁ V) _ (πX.app V r) ∧
      restrictFunctionField Y (πY ⁻¹ᵁ V) (τ c) = algebraMap Γ(Y, πY ⁻¹ᵁ V) _ (πY.app V r))
    (hV : ∀ (V : S.Opens) (c : X.functionField),
      restrictFunctionField X (πX ⁻¹ᵁ V) c ∈ A.divisorialSubmodule (πX ⁻¹ᵁ V) →
        restrictFunctionField Y (πY ⁻¹ᵁ V) (τ c) ∈ A'.divisorialSubmodule (πY ⁻¹ᵁ V)) :
    ∃ Φ : (Scheme.Modules.pushforward πX).obj A.divisorialSheaf ⟶
        (Scheme.Modules.pushforward πY).obj A'.divisorialSheaf,
      ∀ (V : S.Opens) (c : X.functionField)
        (hc : restrictFunctionField X (πX ⁻¹ᵁ V) c ∈ A.divisorialSubmodule (πX ⁻¹ᵁ V)),
        (Φ.app V ⟨restrictFunctionField X (πX ⁻¹ᵁ V) c, hc⟩).1 =
          restrictFunctionField Y (πY ⁻¹ᵁ V) (τ c) := by
  have hker : ∀ (V : S.Opens) (c c' : X.functionField),
      restrictFunctionField X (πX ⁻¹ᵁ V) c = restrictFunctionField X (πX ⁻¹ᵁ V) c' →
        restrictFunctionField Y (πY ⁻¹ᵁ V) (τ c) =
          restrictFunctionField Y (πY ⁻¹ᵁ V) (τ c') := by
    intro V c c' h
    by_cases hx : genericPoint X ∈ πX ⁻¹ᵁ V
    · rw [(bijective_restrict _ hx).1 h]
    · have hy : genericPoint Y ∉ πY ⁻¹ᵁ V := fun hy => hx (by
        change πX (genericPoint X) ∈ V
        rw [hη]
        exact hy)
      haveI := subsingleton_rationalFunctionsPresheaf_obj (πY ⁻¹ᵁ V) hy
      exact Subsingleton.elim _ _
  let ΦK : ∀ V : S.Opens, ToType ((rationalFunctionsPresheaf X).obj (Opposite.op (πX ⁻¹ᵁ V))) →
      ToType ((rationalFunctionsPresheaf Y).obj (Opposite.op (πY ⁻¹ᵁ V))) :=
    fun V x => restrictFunctionField Y (πY ⁻¹ᵁ V)
      (τ (Function.surjInv (restrictFunctionField_surjective X (πX ⁻¹ᵁ V)) x))
  have hΦ : ∀ V c, ΦK V (restrictFunctionField X (πX ⁻¹ᵁ V) c) =
      restrictFunctionField Y (πY ⁻¹ᵁ V) (τ c) := fun V c =>
    hker V _ _ (Function.surjInv_eq (restrictFunctionField_surjective X (πX ⁻¹ᵁ V)) _)
  have hmem : ∀ (V : S.Opens) (x : ToType ((rationalFunctionsPresheaf X).obj
      (Opposite.op (πX ⁻¹ᵁ V)))), x ∈ A.divisorialSubmodule (πX ⁻¹ᵁ V) →
      ΦK V x ∈ A'.divisorialSubmodule (πY ⁻¹ᵁ V) := by
    intro V x hx
    obtain ⟨c, rfl⟩ := restrictFunctionField_surjective X (πX ⁻¹ᵁ V) x
    rw [hΦ]
    exact hV V c hx
  have hadd : ∀ (V : S.Opens) (x x' : ToType ((rationalFunctionsPresheaf X).obj
      (Opposite.op (πX ⁻¹ᵁ V)))), ΦK V (x + x') = ΦK V x + ΦK V x' := by
    intro V x x'
    obtain ⟨c, rfl⟩ := restrictFunctionField_surjective X (πX ⁻¹ᵁ V) x
    obtain ⟨c', rfl⟩ := restrictFunctionField_surjective X (πX ⁻¹ᵁ V) x'
    rw [← map_add, hΦ, hΦ, hΦ, map_add, map_add]
  have hzero : ∀ V : S.Opens, ΦK V 0 = 0 := fun V => by simpa using hΦ V 0
  have hsmul : ∀ (V : S.Opens) (r : Γ(S, V)) (x : ToType ((rationalFunctionsPresheaf X).obj
      (Opposite.op (πX ⁻¹ᵁ V)))), ΦK V ((πX.app V r) • x) = (πY.app V r) • ΦK V x := by
    intro V r x
    obtain ⟨c, rfl⟩ := restrictFunctionField_surjective X (πX ⁻¹ᵁ V) x
    obtain ⟨c₀, h₁, h₂⟩ := hC V r
    rw [Algebra.smul_def, Algebra.smul_def, hΦ, ← h₁, ← h₂,
      ← map_mul (restrictFunctionField X _), hΦ, map_mul, map_mul]
  let A₀ : ∀ V : S.Opens, A.divisorialSubmodule (πX ⁻¹ᵁ V) →+
      A'.divisorialSubmodule (πY ⁻¹ᵁ V) := fun V =>
    { toFun := fun φ => ⟨ΦK V φ.1, hmem V φ.1 φ.2⟩
      map_zero' := Subtype.ext (hzero V)
      map_add' := fun φ φ' => Subtype.ext (hadd V φ.1 φ'.1) }
  refine ⟨⟨PresheafOfModules.homMk
    { app V := AddCommGrpCat.ofHom (A₀ V.unop)
      naturality V W i := by
        ext ⟨φ, hφ⟩
        obtain ⟨c, rfl⟩ := restrictFunctionField_surjective X _ φ
        refine Subtype.ext ?_
        change ΦK W.unop ((rationalFunctionsPresheaf X).map
            ((TopologicalSpace.Opens.map πX.base).map i.unop).op (restrictFunctionField X _ c)) =
          (rationalFunctionsPresheaf Y).map ((TopologicalSpace.Opens.map πY.base).map i.unop).op
            (ΦK V.unop (restrictFunctionField X _ c))
        rw [rationalFunctionsPresheaf_map_restrictFunctionField, hΦ, hΦ,
          rationalFunctionsPresheaf_map_restrictFunctionField] }
    fun V r φ => Subtype.ext (hsmul V.unop r φ.1)⟩, fun V c _ => hΦ V c⟩

/-- If an isomorphism of function fields is compatible with the maps from the base and identifies
the sections of `𝒪_X(A)` and `𝒪_Y(A')` over the preimages of every open of `S`, then
`πX_* 𝒪_X(A) ≅ πY_* 𝒪_Y(A')`. -/
theorem nonempty_iso_pushforward_divisorialSheaf (πX : X ⟶ S) (πY : Y ⟶ S)
    (hη : πX (genericPoint X) = πY (genericPoint Y)) (A : Divisor X) (A' : Divisor Y)
    (τ : X.functionField ≃+* Y.functionField)
    (hC : ∀ (V : S.Opens) (r : Γ(S, V)), ∃ c : X.functionField,
      restrictFunctionField X (πX ⁻¹ᵁ V) c = algebraMap Γ(X, πX ⁻¹ᵁ V) _ (πX.app V r) ∧
      restrictFunctionField Y (πY ⁻¹ᵁ V) (τ c) = algebraMap Γ(Y, πY ⁻¹ᵁ V) _ (πY.app V r))
    (hV : ∀ (V : S.Opens) (c : X.functionField),
      restrictFunctionField X (πX ⁻¹ᵁ V) c ∈ A.divisorialSubmodule (πX ⁻¹ᵁ V) ↔
        restrictFunctionField Y (πY ⁻¹ᵁ V) (τ c) ∈ A'.divisorialSubmodule (πY ⁻¹ᵁ V)) :
    Nonempty ((Scheme.Modules.pushforward πX).obj A.divisorialSheaf ≅
      (Scheme.Modules.pushforward πY).obj A'.divisorialSheaf) := by
  obtain ⟨Φ, hΦ⟩ := exists_hom_pushforward_divisorialSheaf πX πY hη A A' τ.toRingHom hC
    fun V c => (hV V c).1
  obtain ⟨Ψ, hΨ⟩ := exists_hom_pushforward_divisorialSheaf πY πX hη.symm A' A τ.symm.toRingHom
    (fun V r => by
      obtain ⟨c, h₁, h₂⟩ := hC V r
      exact ⟨τ c, h₂, by simpa using h₁⟩)
    fun V c hc => (hV V (τ.symm c)).2 (by simpa using hc)
  refine ⟨⟨Φ, Ψ, ?_, ?_⟩⟩
  · refine Scheme.Modules.hom_ext _ _ fun V => ?_
    ext ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := restrictFunctionField_surjective X _ x
    have hy := (hV V c).1 hx
    have h1 : Scheme.Modules.Hom.app Φ V ⟨restrictFunctionField X _ c, hx⟩ =
        ⟨restrictFunctionField Y _ (τ c), hy⟩ :=
      Subtype.ext (hΦ V c hx)
    refine Subtype.ext ?_
    rw [Scheme.Modules.Hom.comp_app]
    change (Scheme.Modules.Hom.app Ψ V
      (Scheme.Modules.Hom.app Φ V ⟨restrictFunctionField X _ c, hx⟩)).1 = _
    rw [h1, hΨ V (τ c) hy]
    change restrictFunctionField X _ (τ.symm (τ c)) = _
    rw [τ.symm_apply_apply]
    rfl
  · refine Scheme.Modules.hom_ext _ _ fun V => ?_
    ext ⟨x, hx⟩
    obtain ⟨c, rfl⟩ := restrictFunctionField_surjective Y _ x
    have hx' : restrictFunctionField X (πX ⁻¹ᵁ V) (τ.symm c) ∈
        A.divisorialSubmodule (πX ⁻¹ᵁ V) :=
      (hV V _).2 (by simpa using hx)
    have h1 : Scheme.Modules.Hom.app Ψ V ⟨restrictFunctionField Y _ c, hx⟩ =
        ⟨restrictFunctionField X _ (τ.symm c), hx'⟩ :=
      Subtype.ext (hΨ V c hx)
    refine Subtype.ext ?_
    rw [Scheme.Modules.Hom.comp_app]
    change (Scheme.Modules.Hom.app Φ V
      (Scheme.Modules.Hom.app Ψ V ⟨restrictFunctionField Y _ c, hx⟩)).1 = _
    rw [h1, hΦ V (τ.symm c) hx']
    change restrictFunctionField Y _ (τ (τ.symm c)) = _
    rw [τ.apply_symm_apply]
    rfl

end MMP.Mori

namespace AlgebraicGeometry

/-- A morphism from an irreducible scheme is dominant if and only if the image of the generic
point is dense. -/
theorem isDominant_iff_closure_genericPoint {T V : Scheme.{u}} [IrreducibleSpace T]
    (f : T ⟶ V) : IsDominant f ↔ closure {f (genericPoint T)} = (Set.univ : Set V) := by
  have h : closure (Set.range f.base) = closure {f (genericPoint T)} := by
    refine le_antisymm (closure_minimal ?_ isClosed_closure)
      (closure_mono (Set.singleton_subset_iff.mpr ⟨_, rfl⟩))
    rintro _ ⟨x, rfl⟩
    exact specializes_iff_mem_closure.mp ((genericPoint_specializes x).map f.continuous)
  rw [← h, ← dense_iff_closure_eq]
  exact ⟨fun h => h.denseRange, fun h => ⟨h⟩⟩

end AlgebraicGeometry
