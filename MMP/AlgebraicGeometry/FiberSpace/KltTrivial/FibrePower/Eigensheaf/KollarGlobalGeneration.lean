module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.Vanishing.KollarGlobalGeneration
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.ResolutionPushforward
public import MMP.AlgebraicGeometry.Divisor.CartierTwistedSections

/-!
# Kollár's theorem on the fibre power of a semistable root model

Let `h : V → T` be a semistable root model over `ℂ` of a dominant morphism `f : X → Y`
(`Flips.IsSemistableRootModel`), with canonical form `ω_T` on `T`, let
`V^{(s)} = V ×_T ⋯ ×_T V` (`s ≥ 1`) be its `s`-th fibre power, with structure morphism
`h^{(s)} : V^{(s)} → T`, and let `K^{(s)}` be the relative canonical divisor of the fibre power.
Let `L` be an ample and globally generated invertible sheaf on `T`, `n = dim T`, `D_L` a Cartier
divisor with `𝒪_T(D_L) ≅ L`, `K_T = div_T(ω_T)` and `E = K_T + (n + 1) D_L`. Then the
`𝒪_T`-module `h^{(s)}_* 𝒪_{V^{(s)}}(K^{(s)} + (h^{(s)})^* E)` is globally generated.

On a resolution `μ : V' → V^{(s)}` with
`μ_* 𝒪_{V'}(K_{V'}) = 𝒪_{V^{(s)}}(K^{(s)} + (h^{(s)})^* K_T)`, Kollár's global generation
theorem `Mori.isGloballyGenerated_rightDerived_pushforward_divisorialSheaf_tensorPow` for
`f' = h^{(s)} ∘ μ` and `M = K_{V'} + f'^* D_L` shows that `f'_* 𝒪_{V'}(M) ⊗ L^{⊗ n}` is globally
generated, and the projection formula identifies this sheaf with
`h^{(s)}_* 𝒪_{V^{(s)}}(K^{(s)} + (h^{(s)})^* E)`.

## Main results

* `IsSemistableRootModel.isGloballyGenerated_fibrePowerRelativeCanonicalDivisor_add_pullback`:
  `h^{(s)}_* 𝒪_{V^{(s)}}(K^{(s)} + (h^{(s)})^* E)` is globally generated.

## Implementation notes

* The fibre power is `Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)` with
  `h^{(s)} = Limits.WidePullback.base`. The sections of `h^{(s)}_* 𝒪_{V^{(s)}}(D)` over an open
  `U ⊆ T` are `D.divisorialSubmodule ((h^{(s)})⁻¹ U)`, a `Γ(T, U)`-module through `h^{(s)}`.
* `K^{(s)}` is a `ℚ`-divisor, and `𝒪_{V^{(s)}}(K^{(s)} + (h^{(s)})^* E)` is the divisorial sheaf of
  `⌊K^{(s)}⌋ + (h^{(s)})^* E`; as `(h^{(s)})^* E` is integral, this is the round-down of
  `K^{(s)} + (h^{(s)})^* E`. The pull-back of the Cartier divisor `E` is `Mori.Divisor.pullback`.
* Global generation is stated as in `Intersection.IsGloballyGenerated`: every section over `U ∋ t`
  agrees near `t` with a `Γ(T, U')`-linear combination of global sections, the coefficients acting
  through `h^{(s)}`.
* Ampleness is `Stacks.Ample.IsAmple`, the notion used by Kollár's global generation theorem
  `Mori.isGloballyGenerated_rightDerived_pushforward_divisorialSheaf_tensorPow`.
* The base field is `ℂ`, and the schemes live in `Scheme.{0}`. The context hypotheses are those of
  `Flips.IsSemistableRootModel.isGloballyGenerated_fibrePowerEigensheaf_tensor`. The fibre power is
  a normal projective variety and `h^{(s)}` is dominant; the instances `IsIntegral`,
  `IsLocallyNoetherian`, `IsNormal`, `CompactSpace` on it and dominance of `h^{(s)}`, which the
  divisorial sheaf and the pull-back of divisors need, are assumed.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
* [E. Viehweg, *Weak positivity and the additivity of the Kodaira dimension*][Viehweg1983]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace MMP.Flips

open MMP.Mori

namespace KollarAux

open MonoidalCategory

universe u

section RF

/-- Restriction to `U` of a rational function on the whole scheme. -/
private noncomputable def resHom (X : Scheme.{u}) (U : X.Opens) :
    RationalFunctions X →+* ((rationalFunctionsPresheaf X).obj (op U)) :=
  ((rationalFunctionsPresheaf X).map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    (rationalFunctionsPresheafTopEquiv X).symm.toRingHom

/-- The pull-back of rational functions along a dominant morphism of integral schemes. -/
private noncomputable def pbRing {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T] (f : W ⟶ T)
    [IsDominant f] : RationalFunctions T →+* RationalFunctions W :=
  (rationalFunctionsEquivFunctionField W).symm.toRingHom.comp
    ((functionFieldMap f).comp (rationalFunctionsEquivFunctionField T).toRingHom)

private theorem resHom_map (X : Scheme.{u}) {U V : X.Opens} (hVU : V ≤ U)
    (ψ : RationalFunctions X) :
    (rationalFunctionsPresheaf X).map (homOfLE hVU).op (resHom X U ψ) = resHom X V ψ := rfl

private theorem genericPoint_mem_of_nonempty' {X : Scheme.{u}} [IrreducibleSpace X] {U : X.Opens}
    (hU : (U : Set X).Nonempty) : genericPoint X ∈ U := by
  obtain ⟨x, hx⟩ := hU
  exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, Set.mem_univ _, hx⟩

private theorem exists_resHom_eq {X : Scheme.{u}} [IsIntegral X] {V : X.Opens}
    (hV : (V : Set X).Nonempty) (σ : (rationalFunctionsPresheaf X).obj (op V)) :
    ∃ ρ : RationalFunctions X, resHom X V ρ = σ :=
  ⟨fun Z => σ ⟨Z, (Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z) ▸
    genericPoint_mem_of_nonempty' hV⟩, by funext Z; rfl⟩

private theorem resHom_injective {X : Scheme.{u}} [IsIntegral X] {V : X.Opens}
    (hV : (V : Set X).Nonempty) : Function.Injective (resHom X V) := by
  intro a b h
  funext Z
  have hZ : componentGenericPoint X Z ∈ V :=
    (Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z) ▸
      genericPoint_mem_of_nonempty' hV
  exact congrFun h ⟨Z, hZ⟩

private theorem pbRing_injective {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T] (f : W ⟶ T)
    [IsDominant f] : Function.Injective (pbRing f) := by
  intro a b h
  have h1 := (rationalFunctionsEquivFunctionField W).symm.injective h
  exact (rationalFunctionsEquivFunctionField T).injective ((functionFieldMap f).injective h1)

private theorem functionFieldMap_comp_apply' {X Y W : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral W] (f : X ⟶ Y) (g : Y ⟶ W) [IsDominant f] [IsDominant g] [IsDominant (f ≫ g)]
    (a : W.functionField) :
    functionFieldMap (f ≫ g) a = functionFieldMap f (functionFieldMap g a) := by
  suffices h : CommRingCat.ofHom (functionFieldMap (f ≫ g)) =
      CommRingCat.ofHom ((functionFieldMap f).comp (functionFieldMap g)) from
    congrArg (fun φ : W.functionField ⟶ X.functionField ↦ φ.hom a) h
  apply Spec.map_injective
  apply (cancel_mono (W.fromSpecStalk (genericPoint W))).mp
  rw [functionFieldMap_fromSpecStalk (f ≫ g)]
  have hof : CommRingCat.ofHom ((functionFieldMap f).comp (functionFieldMap g)) =
      CommRingCat.ofHom (functionFieldMap g) ≫ CommRingCat.ofHom (functionFieldMap f) := rfl
  rw [hof, Spec.map_comp, Category.assoc, functionFieldMap_fromSpecStalk g,
    ← Category.assoc (Spec.map (CommRingCat.ofHom (functionFieldMap f))),
    functionFieldMap_fromSpecStalk f]
  exact (Category.assoc _ _ _).symm

private theorem pbRing_comp {X Y W : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral W] (f : X ⟶ Y) (g : Y ⟶ W) [IsDominant f] [IsDominant g] [IsDominant (f ≫ g)]
    (ψ : RationalFunctions W) : pbRing (f ≫ g) ψ = pbRing f (pbRing g ψ) := by
  simp only [pbRing, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  rw [functionFieldMap_comp_apply']

private theorem functionFieldMap_germ' {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (g : Y ⟶ X) [IsDominant g] (U : X.Opens) (hU : genericPoint X ∈ U) (a : Γ(X, U))
    (hY : genericPoint Y ∈ g ⁻¹ᵁ U) :
    functionFieldMap g (X.presheaf.germ U (genericPoint X) hU a) =
      Y.presheaf.germ (g ⁻¹ᵁ U) (genericPoint Y) hY (g.app U a) := by
  have hx : g (genericPoint Y) ∈ U := hY
  have h1 := functionFieldMap_algebraMap_stalk g (genericPoint Y)
    (X.presheaf.germ U (g (genericPoint Y)) hx a)
  have hn : Nonempty U := ⟨⟨genericPoint X, hU⟩⟩
  have hn' : Nonempty (g ⁻¹ᵁ U) := ⟨⟨genericPoint Y, hY⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := X) (U := U) hx a] at h1
  have hx' : genericPoint Y ∈ g ⁻¹ᵁ U := hY
  erw [Scheme.Hom.germ_stalkMap_apply g U (genericPoint Y) hx a] at h1
  rw [Scheme.algebraMap_germ_eq_germToFunctionField (X := Y) (U := g ⁻¹ᵁ U) hx' _] at h1
  exact h1

private theorem eq_of_not_nonempty {W T : Scheme.{u}} (f : W ⟶ T) {V : T.Opens}
    (hV : ¬ (V : Set T).Nonempty)
    (x y : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ V))) : x = y := by
  funext Z
  exact absurd ⟨f (componentGenericPoint W Z.1), Z.2⟩ hV

/-- The pull-back of a rational function whose restriction is a regular function `a` is `f^* a`. -/
private theorem resHom_pbRing_eq_of_algebraMap_eq {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T]
    (f : W ⟶ T) [IsDominant f] (V : T.Opens) (a : Γ(T, V)) (ψ : RationalFunctions T)
    (h : (toRationalFunctionsPresheaf T).app (op V) a = resHom T V ψ) :
    resHom W (f ⁻¹ᵁ V) (pbRing f ψ) =
      (toRationalFunctionsPresheaf W).app (op (f ⁻¹ᵁ V)) (f.app V a) := by
  by_cases hV : (V : Set T).Nonempty
  · have hη : genericPoint T ∈ V := genericPoint_mem_of_nonempty' hV
    have hηW : genericPoint W ∈ f ⁻¹ᵁ V := by
      change f (genericPoint W) ∈ V
      rw [map_genericPoint_of_isDominant f]
      exact hη
    have hψ : ψ = (rationalFunctionsEquivFunctionField T).symm
        (T.presheaf.germ V (genericPoint T) hη a) := by
      funext Z
      have hZ : componentGenericPoint T Z ∈ V :=
        (Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z) ▸ hη
      have := congrFun h ⟨Z, hZ⟩
      rw [Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
        V a hη Z hZ]
      exact this.symm
    have e : resHom W (f ⁻¹ᵁ V) (pbRing f ψ) = (rationalFunctionsPresheaf W).map
        (homOfLE (le_top : f ⁻¹ᵁ V ≤ ⊤)).op
        ((rationalFunctionsPresheafTopEquiv W).symm
          ((rationalFunctionsEquivFunctionField W).symm
            (functionFieldMap f (rationalFunctionsEquivFunctionField T ψ)))) := rfl
    rw [e, hψ, RingEquiv.apply_symm_apply, functionFieldMap_germ' f V hη a hηW]
    funext ⟨Z, hZ⟩
    exact Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
      (f ⁻¹ᵁ V) (f.app V a) hηW Z hZ
  · exact eq_of_not_nonempty f hV _ _

end RF

section ExplGG

/-- Explicit form of global generation of `g_* 𝒪_W(Δ)`: every section over `U ∋ t` agrees near `t`
with a `Γ(T, U')`-linear combination of global sections. -/
private def ExplGG {W T : Scheme.{u}} [IsLocallyNoetherian W] [IsNormal W] (g : W ⟶ T)
    (Δ : Divisor W) : Prop :=
  ∀ (t : T) (U : T.Opens), t ∈ U → ∀ σ ∈ Δ.divisorialSubmodule (g ⁻¹ᵁ U),
    ∃ (U' : T.Opens) (hU' : U' ≤ U) (_ : t ∈ U') (m : ℕ)
      (σ' : Fin m → (rationalFunctionsPresheaf W).obj (op (g ⁻¹ᵁ ⊤)))
      (_ : ∀ i, σ' i ∈ Δ.divisorialSubmodule (g ⁻¹ᵁ ⊤))
      (r : Fin m → Γ(T, U')),
      (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono hU')).op σ =
        ∑ i, g.app U' (r i) •
          (rationalFunctionsPresheaf W).map
            (homOfLE (g.preimage_mono (le_top : U' ≤ ⊤))).op (σ' i)

private theorem explGG_of_isGloballyGenerated {W T : Scheme.{0}} [IsLocallyNoetherian W]
    [IsNormal W] (g : W ⟶ T) (Δ : Divisor W)
    (h : MMP.Intersection.IsGloballyGenerated ((Scheme.Modules.pushforward g).obj
      Δ.divisorialSheaf)) : ExplGG g Δ := by
  intro t U htU σ hσ
  obtain ⟨U', hU', ht', m, s, r, heq⟩ := h t trivial U htU ⟨σ, hσ⟩
  refine ⟨U', hU', ht', m, fun i => (s i).1, fun i => (s i).2, r, ?_⟩
  have h1 := congrArg Subtype.val heq
  refine h1.trans ?_
  refine (Submodule.coe_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rfl

private theorem smul_def' {X : Scheme.{u}} {U : X.Opens} (r : Γ(X, U))
    (σ : (rationalFunctionsPresheaf X).obj (op U)) :
    r • σ = (toRationalFunctionsPresheaf X).app (op U) r * σ := Algebra.smul_def r σ

private theorem pbRing_surjective_of_bijective {W V' : Scheme.{u}} [IsIntegral W] [IsIntegral V']
    (μ : V' ⟶ W) [IsDominant μ] (hbij : Function.Bijective (functionFieldMap μ)) :
    Function.Surjective (pbRing μ) := by
  intro y
  obtain ⟨a, ha⟩ := hbij.2 (rationalFunctionsEquivFunctionField V' y)
  refine ⟨(rationalFunctionsEquivFunctionField W).symm a, ?_⟩
  simp [pbRing, ha]

/-- Transfer of explicit global generation along a birational morphism. -/
private theorem explGG_transfer {W T V' : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [IsIntegral T] [IsIntegral V'] [IsLocallyNoetherian V'] [IsNormal V']
    (g : W ⟶ T) [IsDominant g] (μ : V' ⟶ W) [IsDominant μ]
    (hbij : Function.Bijective (functionFieldMap μ))
    (ΔW : Divisor W) (ΔV : Divisor V')
    (hcorr : ∀ (U : T.Opens) (ρ : RationalFunctions W),
      resHom W (g ⁻¹ᵁ U) ρ ∈ ΔW.divisorialSubmodule (g ⁻¹ᵁ U) ↔
      resHom V' ((μ ≫ g) ⁻¹ᵁ U) (pbRing μ ρ) ∈ ΔV.divisorialSubmodule ((μ ≫ g) ⁻¹ᵁ U))
    (h : ExplGG (μ ≫ g) ΔV) : ExplGG g ΔW := by
  intro t U htU σ hσ
  have hgne : ∀ U : T.Opens, (U : Set T).Nonempty → ((g ⁻¹ᵁ U : W.Opens) : Set W).Nonempty :=
    fun U hU => ⟨genericPoint W, by
      change g (genericPoint W) ∈ U
      rw [map_genericPoint_of_isDominant g]
      exact genericPoint_mem_of_nonempty' hU⟩
  have hUne : (U : Set T).Nonempty := ⟨t, htU⟩
  obtain ⟨ρ, rfl⟩ := exists_resHom_eq (hgne U hUne) σ
  have hτ := (hcorr U ρ).1 hσ
  obtain ⟨U', hU', ht', m, τ', hτ', r, heq⟩ := h t U htU _ hτ
  have hVne : (((μ ≫ g) ⁻¹ᵁ (⊤ : T.Opens) : V'.Opens) : Set V').Nonempty :=
    ⟨genericPoint V', trivial⟩
  choose κ hκ using fun i => exists_resHom_eq hVne (τ' i)
  choose ρ' hρ' using fun i => pbRing_surjective_of_bijective μ hbij (κ i)
  have hU'ne : (U' : Set T).Nonempty := ⟨t, ht'⟩
  have hZne := hgne U' hU'ne
  choose ã hã using fun i => exists_resHom_eq hZne
    ((toRationalFunctionsPresheaf W).app (op (g ⁻¹ᵁ U')) (g.app U' (r i)))
  have hZ'ne : (((μ ≫ g) ⁻¹ᵁ U' : V'.Opens) : Set V').Nonempty :=
    ⟨genericPoint V', by
      change (μ ≫ g) (genericPoint V') ∈ U'
      rw [map_genericPoint_of_isDominant (μ ≫ g)]
      exact genericPoint_mem_of_nonempty' hU'ne⟩
  refine ⟨U', hU', ht', m, fun i => resHom W (g ⁻¹ᵁ ⊤) (ρ' i), fun i => ?_, r, ?_⟩
  · refine (hcorr ⊤ (ρ' i)).2 ?_
    rw [hρ' i, hκ i]
    exact hτ' i
  · have hV : resHom V' ((μ ≫ g) ⁻¹ᵁ U') (pbRing μ ρ) =
        resHom V' ((μ ≫ g) ⁻¹ᵁ U') (pbRing μ (∑ i, ã i * ρ' i)) := by
      have h1 := heq
      have e1 : (rationalFunctionsPresheaf V').map
          (homOfLE ((μ ≫ g).preimage_mono hU')).op (resHom V' ((μ ≫ g) ⁻¹ᵁ U) (pbRing μ ρ)) =
          resHom V' ((μ ≫ g) ⁻¹ᵁ U') (pbRing μ ρ) := rfl
      rw [e1] at h1
      rw [h1]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e2 : (rationalFunctionsPresheaf V').map
          (homOfLE ((μ ≫ g).preimage_mono (le_top : U' ≤ ⊤))).op (τ' i) =
          resHom V' ((μ ≫ g) ⁻¹ᵁ U') (pbRing μ (ρ' i)) := by
        rw [← hκ i, hρ' i]
        rfl
      rw [e2, smul_def', map_mul, map_mul]
      congr 1
      have e3 := resHom_pbRing_eq_of_algebraMap_eq μ (g ⁻¹ᵁ U') (g.app U' (r i)) (ã i)
        (hã i).symm
      exact e3.symm
    have hρeq : ρ = ∑ i, ã i * ρ' i :=
      pbRing_injective μ (resHom_injective hZ'ne hV)
    have e4 : (rationalFunctionsPresheaf W).map (homOfLE (g.preimage_mono hU')).op
        (resHom W (g ⁻¹ᵁ U) ρ) = resHom W (g ⁻¹ᵁ U') ρ := rfl
    rw [e4, hρeq, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_def', map_mul, ← hã i]
    rfl

end ExplGG

section Twist

private theorem isDivisorialSection_of_local {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] (D : Divisor X) {Z : X.Opens} (σ : (rationalFunctionsPresheaf X).obj (op Z))
    (h : ∀ x ∈ Z, ∃ (Z0 : X.Opens) (hZ0 : Z0 ≤ Z), x ∈ Z0 ∧
      (rationalFunctionsPresheaf X).map (homOfLE hZ0).op σ ∈ D.divisorialSubmodule Z0) :
    σ ∈ D.divisorialSubmodule Z := by
  intro E hE
  obtain ⟨Z0, hZ0, hx, hmem⟩ := h _ (E.genericPoint_mem_of_nonempty hE)
  exact hmem E ((E.genericPoint_mem_iff Z0).mp hx)

private theorem mem_add_pullback_iff {W T : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] (f : W ⟶ T) [IsDominant f]
    (Δ : Divisor W) {E : Divisor T} (hE : E.IsCartier) {P : Divisor W}
    (hP : E.IsPullback f (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f E) P)
    {U : T.Opens} {e : (RationalFunctions T)ˣ} (he : E.IsLocalEquation U e)
    (ρ : RationalFunctions W) :
    resHom W (f ⁻¹ᵁ U) ρ ∈ (Δ + P).divisorialSubmodule (f ⁻¹ᵁ U) ↔
      resHom W (f ⁻¹ᵁ U) (pbRing f (e : RationalFunctions T) * ρ) ∈
        Δ.divisorialSubmodule (f ⁻¹ᵁ U) := by
  let A : ∀ U : T.Opens, AddSubgroup ((rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))) :=
    fun U => (Δ.divisorialSubmodule (f ⁻¹ᵁ U)).toAddSubgroup
  have hsmul : ∀ (U : T.Opens) (a : Γ(T, U)) (σ : (rationalFunctionsPresheaf W).obj
      (op (f ⁻¹ᵁ U))), σ ∈ A U → f.app U a • σ ∈ A U :=
    fun U a σ h => (Δ.divisorialSubmodule (f ⁻¹ᵁ U)).smul_mem _ h
  have hmap : ∀ (U V : T.Opens) (hVU : V ≤ U) (σ : (rationalFunctionsPresheaf W).obj
      (op (f ⁻¹ᵁ U))), σ ∈ A U →
        (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hVU)).op σ ∈ A V :=
    fun U V hVU σ h => Divisor.IsDivisorialSection.map (homOfLE (f.preimage_mono hVU)) h
  have hloc : ∀ (U : T.Opens) (σ : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))),
      (∀ t ∈ U, ∃ (V : T.Opens) (hVU : V ≤ U), t ∈ V ∧
        (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hVU)).op σ ∈ A V) →
      σ ∈ A U := by
    intro U σ h
    refine isDivisorialSection_of_local Δ σ fun x hx => ?_
    obtain ⟨V, hVU, htV, hV⟩ := h (f x) hx
    exact ⟨f ⁻¹ᵁ V, f.preimage_mono hVU, htV, hV⟩
  let tw : (∀ U : T.Opens, Set ((rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U)))) →
      Divisor T → ∀ U : T.Opens, Set ((rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))) :=
    fun B D U => {σ | ∀ (U' : T.Opens) (hU' : U' ≤ U) (ψ : RationalFunctions T),
      (rationalFunctionsPresheaf T).map (homOfLE (le_top : U' ≤ ⊤)).op
          ((rationalFunctionsPresheafTopEquiv T).symm ψ) ∈ (-D).divisorialSubmodule U' →
      (rationalFunctionsPresheaf W).map (homOfLE (le_top : f ⁻¹ᵁ U' ≤ ⊤)).op
          ((rationalFunctionsPresheafTopEquiv W).symm
            ((rationalFunctionsEquivFunctionField W).symm
              (functionFieldMap f (rationalFunctionsEquivFunctionField T ψ)))) *
        (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hU')).op σ ∈ B U'}
  obtain ⟨⟨-, -, -, -, -, hkey⟩, -, hiii, -⟩ :=
    Divisor.IsCartier.twistedSections_spec f A hsmul hmap hloc tw (fun B D U σ => Iff.rfl) hE
  have h3 := hiii Δ P (fun U => rfl) hP U
  have h4 := hkey U e he (resHom W (f ⁻¹ᵁ U) ρ)
  have h5 : resHom W (f ⁻¹ᵁ U) ρ ∈ tw (fun U => A U) E U ↔
      resHom W (f ⁻¹ᵁ U) ρ ∈ (Δ + P).divisorialSubmodule (f ⁻¹ᵁ U) := by
    rw [h3]; rfl
  rw [← h5, h4]
  rw [map_mul]
  rfl

/-- Twisting by a Cartier divisor `E` on the base commutes with the identification of sections
along a birational morphism `μ : V' ⟶ W`. -/
private theorem corr_twist {W T V' : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [IsIntegral V']
    [IsLocallyNoetherian V'] [IsNormal V']
    (g : W ⟶ T) [IsDominant g] (μ : V' ⟶ W) [IsDominant μ]
    (Δ1 : Divisor W) (K' : Divisor V')
    (h1 : ∀ (U : T.Opens) (ρ : RationalFunctions W),
      resHom W (g ⁻¹ᵁ U) ρ ∈ Δ1.divisorialSubmodule (g ⁻¹ᵁ U) ↔
      resHom V' ((μ ≫ g) ⁻¹ᵁ U) (pbRing μ ρ) ∈ K'.divisorialSubmodule ((μ ≫ g) ⁻¹ᵁ U))
    {E : Divisor T} (hE : E.IsCartier) {PW : Divisor W}
    (hPW : E.IsPullback g (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant g E) PW)
    {PV : Divisor V'}
    (hPV : E.IsPullback (μ ≫ g)
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (μ ≫ g) E) PV)
    (U : T.Opens) (ρ : RationalFunctions W) :
    resHom W (g ⁻¹ᵁ U) ρ ∈ (Δ1 + PW).divisorialSubmodule (g ⁻¹ᵁ U) ↔
      resHom V' ((μ ≫ g) ⁻¹ᵁ U) (pbRing μ ρ) ∈ (K' + PV).divisorialSubmodule ((μ ≫ g) ⁻¹ᵁ U) := by
  have key0 : ∀ (U0 : T.Opens) (e : (RationalFunctions T)ˣ), E.IsLocalEquation U0 e →
      ∀ ρ : RationalFunctions W, (resHom W (g ⁻¹ᵁ U0) ρ ∈ (Δ1 + PW).divisorialSubmodule (g ⁻¹ᵁ U0) ↔
        resHom V' ((μ ≫ g) ⁻¹ᵁ U0) (pbRing μ ρ) ∈
          (K' + PV).divisorialSubmodule ((μ ≫ g) ⁻¹ᵁ U0)) := by
    intro U0 e he ρ
    rw [mem_add_pullback_iff g Δ1 hE hPW he ρ, mem_add_pullback_iff (μ ≫ g) K' hE hPV he,
      h1 U0, map_mul, pbRing_comp μ g]
  constructor
  · intro hρ
    refine isDivisorialSection_of_local _ _ fun x hx => ?_
    obtain ⟨V0, hV0, e, he⟩ := hE ((μ ≫ g) x)
    have he' : E.IsLocalEquation (V0 ⊓ U) e := he.mono inf_le_left
    refine ⟨(μ ≫ g) ⁻¹ᵁ (V0 ⊓ U), (μ ≫ g).preimage_mono inf_le_right, ⟨hV0, hx⟩, ?_⟩
    rw [resHom_map]
    refine (key0 _ e he' ρ).1 ?_
    exact Divisor.IsDivisorialSection.map (homOfLE (g.preimage_mono (inf_le_right :
      V0 ⊓ U ≤ U))) hρ
  · intro hρ
    refine isDivisorialSection_of_local _ _ fun x hx => ?_
    obtain ⟨V0, hV0, e, he⟩ := hE (g x)
    have he' : E.IsLocalEquation (V0 ⊓ U) e := he.mono inf_le_left
    refine ⟨g ⁻¹ᵁ (V0 ⊓ U), g.preimage_mono inf_le_right, ⟨hV0, hx⟩, ?_⟩
    rw [resHom_map]
    refine (key0 _ e he' ρ).2 ?_
    exact Divisor.IsDivisorialSection.map (homOfLE ((μ ≫ g).preimage_mono (inf_le_right :
      V0 ⊓ U ≤ U))) hρ

end Twist

section Sheaf

open MMP.Intersection.Scheme.Modules (tensorPow)

private theorem isLineBundle_of_isInvertible_aux {X : Scheme.{0}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] :
    MMP.Intersection.Scheme.Modules.IsLineBundle L := by
  intro x
  obtain ⟨U, hxU, ⟨e⟩⟩ :=
    (AlgebraicGeometry.isInvertible_iff_exists_restrict_iso_unit X L).1 ‹_› x
  exact ⟨U, hxU, ⟨e ≪≫ (Limits.coproductUniqueIso (fun _ : ULift.{0} (Fin 1) =>
    SheafOfModules.unit (U : Scheme.{0}).ringCatSheaf)).symm⟩⟩

private theorem isInvertible_tensorPow_aux {X : Scheme.{0}} (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (r : ℕ) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tensorPow L r) := by
  induction r with
  | zero => exact Stacks.Ample.isInvertibleModule_unit X
  | succ n ih =>
    have h1 : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property (tensorPow L n) :=
      ih
    have h2 : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := ‹_›
    exact Stacks.Chow.isInvertible_tensorObj (tensorPow L n) L

/-- The projection formula `R⁰f_*(F) ⊗ L^{⊗ n} ≅ f_*(F ⊗ f^* L^{⊗ n})`. -/
private theorem stepA1 {V T : Scheme.{0}} (f : V ⟶ T) (F : V.Modules) (L : T.Modules)
    [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L] (n : ℕ) :
    Nonempty (((Scheme.Modules.pushforward f).rightDerived 0).obj F ⊗ tensorPow L n ≅
      (Scheme.Modules.pushforward f).obj (F ⊗ (Scheme.Modules.pullback f).obj (tensorPow L n))) := by
  haveI := isInvertible_tensorPow_aux L n
  obtain ⟨pf⟩ := MMP.Intersection.Scheme.Modules.nonempty_rightDerived_tensorRight_pullback_iso f
    (tensorPow L n) (isLineBundle_of_isInvertible_aux (tensorPow L n)) 0
  have e1 := pf.app F
  exact ⟨e1.symm ≪≫ (Functor.rightDerivedZeroIsoSelf (Scheme.Modules.pushforward f)).app _⟩

/-- `𝒪_V(k E) ≅ f^* L^{⊗ k}` if `𝒪_V(E) ≅ f^* L`. -/
private theorem nonempty_divisorialSheaf_nsmul_iso_pullback_tensorPow {V Y : Scheme.{0}}
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] (f : V ⟶ Y) (L : Y.Modules)
    {E : Divisor V} (hE : E.IsCartier)
    (e : E.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj L) (k : ℕ) :
    Nonempty ((k • E).divisorialSheaf ≅ (Scheme.Modules.pullback f).obj (tensorPow L k)) := by
  induction k with
  | zero =>
    exact ⟨eqToIso (by rw [zero_nsmul]) ≪≫ Divisor.divisorialSheafZeroIso ≪≫
      (Scheme.Modules.pullbackUnitIso f).symm⟩
  | succ k ih =>
    obtain ⟨ek⟩ := ih
    exact ⟨eqToIso (by rw [succ_nsmul]) ≪≫ ((hE.nsmul k).divisorialSheafTensorIso hE).symm ≪≫
      tensorIso ek e ≪≫ (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso f _ _).symm⟩

/-- Global generation is invariant under isomorphism of `𝒪_X`-modules. -/
private theorem isGloballyGenerated_of_iso {X : Scheme.{0}} {F G : X.Modules} (e : F ≅ G)
    (hF : MMP.Intersection.IsGloballyGenerated F) : MMP.Intersection.IsGloballyGenerated G := by
  intro x hx U hxU t
  obtain ⟨W, hWU, hxW, m, s, r, h⟩ := hF x hx U hxU (e.inv.app U t)
  refine ⟨W, hWU, hxW, m, fun i => e.hom.app ⊤ (s i), r, ?_⟩
  have h1 := congrArg (e.hom.app W) h
  have hnat : ∀ {V V' : X.Opens} (i : V' ⟶ V) (u : Γ(F, V)),
      e.hom.app V' (F.presheaf.map i.op u) = G.presheaf.map i.op (e.hom.app V u) :=
    fun i u => ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality i.op) u
  have he : e.hom.app U (e.inv.app U t) = t := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.inv_hom_id,
      Scheme.Modules.Hom.id_app]
    rfl
  rw [hnat, he, map_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Scheme.Modules.Hom.app_smul, hnat]

/-- From Kollár's global generation to global generation of `f_* 𝒪(M + n P)`. -/
private theorem isGG_pushforward_of_kollar {V' T : Scheme.{0}} [IsLocallyNoetherian V']
    [IsNormal V'] [CompactSpace V'] (f' : V' ⟶ T) {M P : Divisor V'} (hM : M.IsCartier)
    (hP : P.IsCartier) (L : T.Modules)
    [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L]
    (eP : P.divisorialSheaf ≅ (Scheme.Modules.pullback f').obj L) (n : ℕ)
    (h : MMP.Intersection.IsGloballyGenerated
      (((Scheme.Modules.pushforward f').rightDerived 0).obj M.divisorialSheaf ⊗ tensorPow L n)) :
    MMP.Intersection.IsGloballyGenerated ((Scheme.Modules.pushforward f').obj
      (M + n • P).divisorialSheaf) := by
  obtain ⟨e1⟩ := stepA1 f' M.divisorialSheaf L n
  obtain ⟨ec⟩ := nonempty_divisorialSheaf_nsmul_iso_pullback_tensorPow f' L hP eP n
  have e2 : M.divisorialSheaf ⊗ (Scheme.Modules.pullback f').obj (tensorPow L n) ≅
      (M + n • P).divisorialSheaf :=
    tensorIso (Iso.refl _) ec.symm ≪≫ hM.divisorialSheafTensorIso (hP.nsmul n)
  exact isGloballyGenerated_of_iso (e1 ≪≫ (Scheme.Modules.pushforward f').mapIso e2) h

/-- On a smooth scheme every divisor is Cartier. -/
private theorem isCartier_of_isSmoothScheme_aux {V : Scheme.{0}} {sV : V ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian V] [IsNormal V] (hsm : IsSmoothScheme sV) (D : Divisor V) :
    D.IsCartier := by
  induction D using Finsupp.induction_linear with
  | zero => exact Divisor.isCartier_zero
  | add f g hf hg => exact hf.add hg
  | single E n =>
    simpa [Finsupp.smul_single] using
      (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hsm E).zsmul n

end Sheaf

section Core

/-- The core of Kollár's theorem on a fibre power: on the base `T` (a smooth projective variety),
for a morphism `g : W ⟶ T` factoring a resolution `μ : V' ⟶ W`, global generation of
`g_* 𝒪_W(Δ₁ + g^* E)`, where `E = (n_T + 1) D_L`, `Δ₁` corresponds to the canonical divisor of
`V'`. -/
private theorem explGG_core {T W V' : Scheme.{0}}
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [IsIntegral V'] [IsLocallyNoetherian V'] [IsNormal V']
    {sT : T ⟶ Spec (.of ℂ)} [AlgebraicGeometry.IsProjectiveVariety ℂ sT] {nT : ℕ}
    (hTdim : topologicalKrullDim T = nT)
    (g : W ⟶ T) [IsDominant g] (μ : V' ⟶ W) [IsDominant μ]
    (hproj : AlgebraicGeometry.IsProjectiveVariety ℂ (μ ≫ g ≫ sT))
    (hsm : IsSmoothScheme (μ ≫ g ≫ sT))
    (hbir : IsBirationalMorphism μ) {d : ℕ} (K' : Divisor V')
    (hK' : K'.IsCanonicalDivisor (μ ≫ g ≫ sT) d)
    (Δ1 : Divisor W)
    (hcorr1 : ∀ (U : T.Opens) (ρ : RationalFunctions W),
      resHom W (g ⁻¹ᵁ U) ρ ∈ Δ1.divisorialSubmodule (g ⁻¹ᵁ U) ↔
      resHom V' ((μ ≫ g) ⁻¹ᵁ U) (pbRing μ ρ) ∈ K'.divisorialSubmodule ((μ ≫ g) ⁻¹ᵁ U))
    (L : T.Modules) [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L]
    (hL : Stacks.Ample.IsAmple T L) (hLgg : MMP.Intersection.IsGloballyGenerated L)
    (DL : Divisor T) (hDL : DL.IsCartier) (eDL : Nonempty (DL.divisorialSheaf ≅ L))
    {PW : Divisor W}
    (hPW : ((nT + 1) • DL).IsPullback g
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant g _) PW) :
    ExplGG g (Δ1 + PW) := by
  haveI : AlgebraicGeometry.IsProjectiveVariety ℂ (μ ≫ g ≫ sT) := hproj
  haveI : CompactSpace V' := QuasiCompact.compactSpace_of_compactSpace (μ ≫ g ≫ sT)
  have hgen := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (μ ≫ g) DL
  have hPc : (DL.pullback hDL hgen).IsCartier := hDL.isCartier_pullback (μ ≫ g) hgen
  obtain ⟨eP0⟩ := Divisor.nonempty_divisorialSheaf_pullback_iso hDL (μ ≫ g) hgen
  obtain ⟨eDL'⟩ := eDL
  have eP : (DL.pullback hDL hgen).divisorialSheaf ≅ (Scheme.Modules.pullback (μ ≫ g)).obj L :=
    eP0 ≪≫ (Scheme.Modules.pullback _).mapIso eDL'
  have hK'c : K'.IsCartier := isCartier_of_isSmoothScheme_aux hsm K'
  have hMc : (K' + DL.pullback hDL hgen).IsCartier := hK'c.add hPc
  have hgg := MMP.Mori.isGloballyGenerated_rightDerived_pushforward_divisorialSheaf_tensorPow
    sT (μ ≫ g ≫ sT) hsm (μ ≫ g) (Category.assoc _ _ _) K' hK' 0
    (DivisorWithCoeffs.isSNC_zero_of_isSmoothScheme (μ ≫ g ≫ sT) hsm)
    (fun _ => le_rfl) (fun _ => zero_le_one) (K' + DL.pullback hDL hgen) hMc L hL
    ⟨1, one_pos, DL.pullback hDL hgen, by rw [map_add]; module, ⟨eP⟩⟩ L hL hLgg
    (le_of_eq hTdim) 0
  have hGG2 := isGG_pushforward_of_kollar (μ ≫ g) hMc hPc L eP nT hgg
  have hExpl := explGG_of_isGloballyGenerated (μ ≫ g) _ hGG2
  have hE2c : ((nT + 1) • DL).IsCartier := hDL.nsmul (nT + 1)
  have hgen2 := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (μ ≫ g)
    ((nT + 1) • DL)
  have key : ((nT + 1 : ℕ) : ℤ) • DL = (nT + 1) • DL := natCast_zsmul _ _
  have hPV := Divisor.IsPullback.of_eq (hB₂ := hgen2) key
    ((Divisor.isPullback_pullback hDL hgen).zsmul hDL ((nT + 1 : ℕ) : ℤ)
      (fun Z => by rw [key]; exact hgen2 Z))
  rw [natCast_zsmul] at hPV
  have hD : K' + DL.pullback hDL hgen + nT • DL.pullback hDL hgen =
      K' + (nT + 1) • DL.pullback hDL hgen := by
    rw [succ_nsmul, add_assoc, add_comm (DL.pullback hDL hgen)]
  rw [hD] at hExpl
  exact explGG_transfer g μ hbir.functionFieldMap_bijective (Δ1 + PW) _
    (fun U ρ => corr_twist g μ Δ1 K' hcorr1 hE2c hPW hPV U ρ) hExpl

end Core

end KollarAux

/-- **Kollár's theorem on the fibre power.** Let `h : V ⟶ T` be a semistable root model over
`ℂ` of `f : X ⟶ Y` (`hM`), with canonical form `ω_T` on `T`, with `f.app U` an isomorphism for
every open `U`, `(b, φ)` normalized, `b ≥ 1`, `Ω ≠ 0` and `dim V = n`, let `s ≥ 1`, and let
`K^{(s)}` be the relative canonical divisor of the fibre power `V^{(s)}`, formed with `p = π ∘ ρ`.
Let `L` be an ample, globally generated invertible sheaf on `T`, with `L ≅ 𝒪_T(D_L)` for a Cartier
divisor `D_L`, let `n_T = dim T` and `E = div_T(ω_T) + (n_T + 1) D_L`. Then
`h^{(s)}_* 𝒪_{V^{(s)}}(K^{(s)} + (h^{(s)})^* E)` is globally generated: every section over an
open `U ∋ t` is, near `t`, a `Γ(T, U')`-linear combination of global sections. -/
@[mmp "lem_msp_power_generation_kollar"]
public theorem IsSemistableRootModel.isGloballyGenerated_fibrePowerRelativeCanonicalDivisor_add_pullback
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    {α : T ⟶ Y} {SigmaT : Divisor T}
    {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h]
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν)
    (hfs : f ≫ sY = sX) (hf : ∀ U : Y.Opens, IsIso (f.app U)) (hφ : IsNormalizedData f b φ)
    (hb : 0 < b) (hΩ : Ω ≠ 0) (hVdim : topologicalKrullDim V = n)
    {p : V ⟶ X} [IsDominant p] [LocallyOfFiniteType (p ≫ sX)]
    (hp : p = ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)
    (hωT : (divisorOfForm ωT).IsCartier) (s : ℕ) [NeZero s]
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{0})]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (L : T.Modules) [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L]
    (hL : Stacks.Ample.IsAmple T L) (hLgg : MMP.Intersection.IsGloballyGenerated L)
    (DL : Divisor T) (hDL : DL.IsCartier) (eDL : Nonempty (DL.divisorialSheaf ≅ L)) :
    ∀ (t : T) (U : T.Opens), t ∈ U → ∀ σ ∈
      (DivisorWithCoeffs.roundDown (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s) +
        (divisorOfForm ωT + (nT + 1) • DL).pullback (hωT.add (hDL.nsmul (nT + 1)))
          (map_componentGenericPoint_notMem_supp_of_isDominant
            (WidePullback.base (fun _ : Fin s => h)) _)).divisorialSubmodule
        (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U),
      ∃ (U' : T.Opens) (hU' : U' ≤ U) (_ : t ∈ U') (m : ℕ)
        (σ' : Fin m → (rationalFunctionsPresheaf
          (widePullback T (fun _ : Fin s => V) (fun _ => h))).obj
            (op (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ ⊤)))
        (_ : ∀ i, σ' i ∈
          (DivisorWithCoeffs.roundDown (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s) +
            (divisorOfForm ωT + (nT + 1) • DL).pullback (hωT.add (hDL.nsmul (nT + 1)))
              (map_componentGenericPoint_notMem_supp_of_isDominant
                (WidePullback.base (fun _ : Fin s => h)) _)).divisorialSubmodule
            (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ ⊤))
        (r : Fin m → Γ(T, U')),
        (rationalFunctionsPresheaf (widePullback T (fun _ : Fin s => V) (fun _ => h))).map
            (homOfLE ((WidePullback.base (fun _ : Fin s => h)).preimage_mono hU')).op σ =
          ∑ i, (WidePullback.base (fun _ : Fin s => h)).app U' (r i) •
            (rationalFunctionsPresheaf (widePullback T (fun _ : Fin s => V) (fun _ => h))).map
              (homOfLE ((WidePullback.base (fun _ : Fin s => h)).preimage_mono
                (le_top : U' ≤ ⊤))).op (σ' i) := by
  classical
  obtain ⟨V', μ, hI, hLN, hN, hD, hproj, hsm, -, hbir, K', hK', hiff⟩ :=
    hM.exists_resolution_isCanonicalDivisor_divisorialSubmodule_iff hfs hf hφ hb hΩ hVdim hp hωT s
  haveI := hI
  haveI := hLN
  haveI := hN
  haveI := hD
  haveI := hM.isProjectiveVariety_T
  have hE2c : ((nT + 1) • DL).IsCartier := hDL.nsmul (nT + 1)
  have hgenE := map_componentGenericPoint_notMem_supp_of_isDominant
    (WidePullback.base (fun _ : Fin s => h)) ((nT + 1) • DL)
  have hgenK := map_componentGenericPoint_notMem_supp_of_isDominant
    (WidePullback.base (fun _ : Fin s => h)) (divisorOfForm ωT)
  have hgenKE := map_componentGenericPoint_notMem_supp_of_isDominant
    (WidePullback.base (fun _ : Fin s => h)) (divisorOfForm ωT + (nT + 1) • DL)
  have hPW := Divisor.isPullback_pullback hE2c hgenE
  have hPK := Divisor.isPullback_pullback hωT hgenK
  have hsum : (divisorOfForm ωT + (nT + 1) • DL).pullback (hωT.add hE2c) hgenKE =
      (divisorOfForm ωT).pullback hωT hgenK + ((nT + 1) • DL).pullback hE2c hgenE :=
    Divisor.IsPullback.pullback_eq (hωT.add hE2c)
      (Divisor.IsPullback.add hωT hE2c hgenKE hPK hPW)
  have hΔ : DivisorWithCoeffs.roundDown (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s) +
        (divisorOfForm ωT + (nT + 1) • DL).pullback (hωT.add (hDL.nsmul (nT + 1)))
          hgenKE =
      DivisorWithCoeffs.roundDown (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s +
        Divisor.toQDivisor ((divisorOfForm ωT).pullback hωT hgenK)) +
      ((nT + 1) • DL).pullback hE2c hgenE := by
    rw [hsum, ← add_assoc]
    congr 1
    exact DivisorWithCoeffs.ext' fun _ => by simp
  have hcorr1 : ∀ (U : T.Opens)
      (κ : RationalFunctions (widePullback T (fun _ : Fin s => V) (fun _ => h))),
      KollarAux.resHom _ (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) κ ∈
        (DivisorWithCoeffs.roundDown (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s +
          Divisor.toQDivisor ((divisorOfForm ωT).pullback hωT hgenK))).divisorialSubmodule
          (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) ↔
      KollarAux.resHom V' ((μ ≫ WidePullback.base (fun _ : Fin s => h)) ⁻¹ᵁ U)
          (KollarAux.pbRing μ κ) ∈
        K'.divisorialSubmodule ((μ ≫ WidePullback.base (fun _ : Fin s => h)) ⁻¹ᵁ U) := by
    intro U κ
    have := hiff (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U)
      (rationalFunctionsEquivFunctionField _ κ)
    rw [RingEquiv.symm_apply_apply] at this
    exact this
  have hcore := KollarAux.explGG_core hM.topologicalKrullDim_T
    (WidePullback.base (fun _ : Fin s => h)) μ hproj hsm hbir K' hK' _ hcorr1 L hL hLgg DL hDL
    eDL hPW
  rw [hΔ]
  exact hcore

end MMP.Flips

end
