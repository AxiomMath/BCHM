module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Twisting subsheaves of rational functions by Cartier divisors

Let `f : W ⟶ T` be a dominant morphism of normal integral schemes, let `𝒜 ⊆ f_* 𝒦_W` be an
`𝒪_T`-submodule of the push-forward of the sheaf of rational functions of `W`, and let `E` be a
Cartier divisor on `T`. The *twist* `𝒜(E)` has as sections over an open `U ⊆ T` the rational
functions `σ` on `f⁻¹(U)` such that `(f^*ψ) σ ∈ 𝒜(U')` for every open `U' ⊆ U` and every
`ψ ∈ 𝒪_T(-E)(U')`. Then

1. `𝒜(E)` is again an `𝒪_T`-submodule of `f_* 𝒦_W`, and if `g` is a local equation of `E` on `U`,
   then `𝒜(E)|_U = (f^*g)⁻¹ 𝒜|_U`;
2. multiplication `σ ⊗ φ ↦ (f^*φ) σ` is an isomorphism `𝒜 ⊗ 𝒪_T(E) ≅ 𝒜(E)`;
3. if `𝒜 = f_* 𝒪_W(Δ)`, then `𝒜(E) = f_* 𝒪_W(Δ + f^*E)`;
4. `𝒜(E)(E') = 𝒜(E + E')` for every Cartier divisor `E'` on `T`.

## Main results

* `Mori.Divisor.IsCartier.twistedSections_spec`: statements (1)–(4).

## Implementation notes

* `𝒜` is given by its sections `A U`, an additive subgroup of the rational functions
  `𝒦_W(f⁻¹(U))` for each open `U ⊆ T`, stable under multiplication by `Γ(T, U)` acting through
  `f`, under restriction, and local (a section lying in `𝒜` locally lies in `𝒜`), so that `𝒜` is
  a subsheaf of `𝒪_T`-modules of `f_* 𝒦_W`.
* The twist is an argument `tw`, characterized by `htw`: `tw B D` is the family of sections of
  `B(D)` for any family `B` of sets of sections and any divisor `D`. This determines `tw`, and
  lets the twist be iterated in (4).
* `T` and `W` are integral, so a rational function on a nonempty open is the restriction of a
  rational function on the whole scheme, an element of `K(T)` resp. `K(W)`. The pull-back
  `f^*ψ` of `ψ ∈ K(T)` is its image under the map of function fields of the dominant morphism
  `f`, `AlgebraicGeometry.functionFieldMap f`, transported through
  `Mori.rationalFunctionsEquivFunctionField`; a section `ψ ∈ 𝒪_T(-E)(U')` is written as the
  restriction to `U'` of some `ψ ∈ K(T)`.
* Statement (2) is stated through the local structure of `𝒪_T(E)`: the multiplication map takes
  `𝒜(U) × 𝒪_T(E)(U)` into `𝒜(E)(U)`, and on an open `U` on which `E` has a local equation `g`,
  where `𝒪_T(E)|_U` is free with basis `g⁻¹`
  (`Mori.Divisor.IsLocalEquation.restrictDivisorialSheafIso`), so that
  `(𝒜 ⊗ 𝒪_T(E))|_U = 𝒜|_U ⊗ g⁻¹`, every section `τ` of `𝒜(E)` over `U` is `(f^*g⁻¹) σ` for
  exactly one section `σ` of `𝒜` over `U`, the image of `σ ⊗ g⁻¹`. Since the opens carrying local
  equations cover `T`, this is the statement that the multiplication map is an isomorphism of
  sheaves; `𝒜` itself is not packaged as an object of `T.Modules`.
* The pull-back `f^*E` in (3) is any divisor `P` with `E.IsPullback f _ P`; the requirement of
  `Mori.Divisor.IsPullback` that `f` map the generic point of `W` outside the support of `E` holds
  by dominance (`Flips.map_componentGenericPoint_notMem_supp_of_isDominant`).
* Normal varieties are taken to be normal integral locally Noetherian schemes; no base field and
  no finiteness hypothesis is used. Without the locality of `𝒜`, statement (4) fails: take
  `𝒜(T) = 0` and `𝒜(U)` everything for `U ≠ T`, with `E = H`, `E' = -H` for a Cartier divisor `H`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

section TwistAux

/-- Restriction to `U` of a rational function on the whole scheme, as a ring homomorphism. -/
private noncomputable def resHom (X : Scheme.{u}) (U : X.Opens) :
    RationalFunctions X →+* ((rationalFunctionsPresheaf X).obj (op U)) :=
  ((rationalFunctionsPresheaf X).map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp
    (rationalFunctionsPresheafTopEquiv X).symm.toRingHom

/-- The pull-back of rational functions along a dominant morphism of integral schemes. -/
private noncomputable def pbRing {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T] (f : W ⟶ T)
    [IsDominant f] : RationalFunctions T →+* RationalFunctions W :=
  (rationalFunctionsEquivFunctionField W).symm.toRingHom.comp
    ((functionFieldMap f).comp (rationalFunctionsEquivFunctionField T).toRingHom)

/-- The pull-back `f^*ψ` of `ψ ∈ K(T)`, restricted to `f⁻¹(V)`. -/
private noncomputable def pbHom {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T] (f : W ⟶ T)
    [IsDominant f] (V : T.Opens) :
    RationalFunctions T →+* ((rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ V))) :=
  (resHom W (f ⁻¹ᵁ V)).comp (pbRing f)

private theorem pbHom_apply {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T] (f : W ⟶ T)
    [IsDominant f] (V : T.Opens) (ψ : RationalFunctions T) :
    pbHom f V ψ = (rationalFunctionsPresheaf W).map (homOfLE (le_top : f ⁻¹ᵁ V ≤ ⊤)).op
      ((rationalFunctionsPresheafTopEquiv W).symm
        ((rationalFunctionsEquivFunctionField W).symm
          (functionFieldMap f (rationalFunctionsEquivFunctionField T ψ)))) := rfl

private theorem resHom_apply (X : Scheme.{u}) (U : X.Opens) (ψ : RationalFunctions X) :
    resHom X U ψ = (rationalFunctionsPresheaf X).map (homOfLE (le_top : U ≤ ⊤)).op
      ((rationalFunctionsPresheafTopEquiv X).symm ψ) := rfl

private theorem resHom_map (X : Scheme.{u}) {U V : X.Opens} (hVU : V ≤ U)
    (ψ : RationalFunctions X) :
    (rationalFunctionsPresheaf X).map (homOfLE hVU).op (resHom X U ψ) = resHom X V ψ := rfl

private theorem pbHom_map {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T] (f : W ⟶ T)
    [IsDominant f] {U V : T.Opens} (hVU : V ≤ U) (ψ : RationalFunctions T) :
    (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hVU)).op (pbHom f U ψ) =
      pbHom f V ψ := rfl

private theorem resHom_mem_iff {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (D : Divisor X) (V : X.Opens) (ψ : RationalFunctions X) :
    resHom X V ψ ∈ D.divisorialSubmodule V ↔
      ∀ E : PrimeDivisor X, (E.support ∩ V).Nonempty →
        rationalFunctionsEquivFunctionField X ψ = 0 ∨
          -D.coeff E ≤ X.ord (rationalFunctionsEquivFunctionField X ψ) E.genericPoint := by
  have := Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' D V
    (rationalFunctionsEquivFunctionField X ψ)
  rwa [RingEquiv.symm_apply_apply] at this

private theorem resHom_mul_mem {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] {D D' : Divisor X} {V : X.Opens} (χ : (RationalFunctions X)ˣ)
    (h : ∀ E : PrimeDivisor X, (E.support ∩ V).Nonempty → D.coeff E = D'.coeff E + E.ord χ)
    {ψ : RationalFunctions X} (hψ : resHom X V ψ ∈ D.divisorialSubmodule V) :
    resHom X V ((χ : RationalFunctions X) * ψ) ∈ D'.divisorialSubmodule V := by
  rw [resHom_mem_iff] at hψ ⊢
  intro E hE
  have hχ : rationalFunctionsEquivFunctionField X (χ : RationalFunctions X) ≠ 0 :=
    (χ.isUnit.map (rationalFunctionsEquivFunctionField X)).ne_zero
  rcases hψ E hE with h0 | hle
  · left
    rw [map_mul, h0, mul_zero]
  · by_cases h0 : rationalFunctionsEquivFunctionField X ψ = 0
    · left
      rw [map_mul, h0, mul_zero]
    · right
      rw [map_mul, Scheme.ord_mul hχ h0]
      have h1 := Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField'
        E χ
      have h2 := h E hE
      omega

private theorem exists_algebraMap_eq_resHom {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {V : X.Opens} {ψ : RationalFunctions X}
    (h : resHom X V ψ ∈ (0 : Divisor X).divisorialSubmodule V) :
    ∃ a : Γ(X, V), (toRationalFunctionsPresheaf X).app (op V) a = resHom X V ψ :=
  Divisor.IsDivisorialSection.exists_eq h

private theorem eq_of_not_nonempty {W T : Scheme.{u}} (f : W ⟶ T) {V : T.Opens}
    (hV : ¬ (V : Set T).Nonempty)
    (x y : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ V))) : x = y := by
  funext Z
  exact absurd ⟨f (componentGenericPoint W Z.1), Z.2⟩ hV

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

private theorem genericPoint_mem_of_nonempty' {X : Scheme.{u}} [IrreducibleSpace X] {U : X.Opens}
    (hU : (U : Set X).Nonempty) : genericPoint X ∈ U := by
  obtain ⟨x, hx⟩ := hU
  exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, Set.mem_univ _, hx⟩

private theorem pbHom_eq_of_algebraMap_eq {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T]
    (f : W ⟶ T) [IsDominant f] (V : T.Opens) (a : Γ(T, V)) (ψ : RationalFunctions T)
    (h : (toRationalFunctionsPresheaf T).app (op V) a = resHom T V ψ) :
    pbHom f V ψ = (toRationalFunctionsPresheaf W).app (op (f ⁻¹ᵁ V)) (f.app V a) := by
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
    rw [pbHom_apply, hψ, RingEquiv.apply_symm_apply, functionFieldMap_germ' f V hη a hηW]
    funext ⟨Z, hZ⟩
    exact Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
      (f ⁻¹ᵁ V) (f.app V a) hηW Z hZ
  · exact eq_of_not_nonempty f hV _ _

private theorem smul_def' {X : Scheme.{u}} {U : X.Opens} (r : Γ(X, U))
    (σ : (rationalFunctionsPresheaf X).obj (op U)) :
    r • σ = (toRationalFunctionsPresheaf X).app (op U) r * σ := Algebra.smul_def r σ

private theorem app_map {W T : Scheme.{u}} (f : W ⟶ T) {U V : T.Opens} (hVU : V ≤ U)
    (a : Γ(T, U)) :
    W.presheaf.map (homOfLE (f.preimage_mono hVU)).op (f.app U a) =
      f.app V (T.presheaf.map (homOfLE hVU).op a) := by
  have := Scheme.Hom.naturality f (U := V) (U' := U) (homOfLE hVU).op
  exact (ConcreteCategory.congr_hom this a).symm

private theorem resHom_pb_mul_mem_iff {W T : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] (f : W ⟶ T) [IsDominant f]
    {E : Divisor T} {P : Divisor W}
    (hP : E.IsPullback f (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f E) P)
    (Δ : Divisor W) {V : T.Opens} {g : (RationalFunctions T)ˣ} (hg : E.IsLocalEquation V g)
    (ρ : RationalFunctions W) :
    resHom W (f ⁻¹ᵁ V) (pbRing f (g : RationalFunctions T) * ρ) ∈
        Δ.divisorialSubmodule (f ⁻¹ᵁ V) ↔
      resHom W (f ⁻¹ᵁ V) ρ ∈ (Δ + P).divisorialSubmodule (f ⁻¹ᵁ V) := by
  rw [resHom_mem_iff, resHom_mem_iff]
  refine forall₂_congr fun F hF => ?_
  have hF' : f F.genericPoint ∈ V := (F.genericPoint_mem_iff (f ⁻¹ᵁ V)).mpr hF
  have hcoeff := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' f hP hg F hF'
  have hg0 : functionFieldMap f (rationalFunctionsEquivFunctionField T (g : RationalFunctions T))
      ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap f).injective).mpr
      (g.isUnit.map (rationalFunctionsEquivFunctionField T)).ne_zero
  have hpb : rationalFunctionsEquivFunctionField W (pbRing f (g : RationalFunctions T) * ρ) =
      functionFieldMap f (rationalFunctionsEquivFunctionField T (g : RationalFunctions T)) *
        rationalFunctionsEquivFunctionField W ρ := by
    have hpb0 : rationalFunctionsEquivFunctionField W (pbRing f (g : RationalFunctions T)) =
        functionFieldMap f (rationalFunctionsEquivFunctionField T (g : RationalFunctions T)) :=
      (rationalFunctionsEquivFunctionField W).apply_symm_apply _
    rw [map_mul, hpb0]
  rw [hpb]
  by_cases h0 : rationalFunctionsEquivFunctionField W ρ = 0
  · simp [h0]
  · have hm : functionFieldMap f (rationalFunctionsEquivFunctionField T (g : RationalFunctions T))
        * rationalFunctionsEquivFunctionField W ρ ≠ 0 := mul_ne_zero hg0 h0
    simp only [hm, h0, false_or]
    rw [Scheme.ord_mul hg0 h0, DivisorWithCoeffs.coeff_add, hcoeff]
    omega

/-- The sections of `𝒦_W` over `f⁻¹(U)`. -/
private abbrev KW {W T : Scheme.{u}} (f : W ⟶ T) (U : T.Opens) : Type u :=
  (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))

/-- Restriction `𝒦_W(f⁻¹U) → 𝒦_W(f⁻¹V)`. -/
private noncomputable def rW {W T : Scheme.{u}} (f : W ⟶ T) {U V : T.Opens} (hVU : V ≤ U) :
    KW f U →+* KW f V :=
  ((rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hVU)).op).hom

private theorem rW_apply {W T : Scheme.{u}} (f : W ⟶ T) {U V : T.Opens} (hVU : V ≤ U)
    (σ : KW f U) :
    rW f hVU σ = (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hVU)).op σ := rfl

private theorem rW_rW {W T : Scheme.{u}} (f : W ⟶ T) {U V V' : T.Opens} (hVU : V ≤ U)
    (hV'V : V' ≤ V) (σ : KW f U) :
    rW f hV'V (rW f hVU σ) = rW f (hV'V.trans hVU) σ := rfl

private theorem rW_self {W T : Scheme.{u}} (f : W ⟶ T) {U : T.Opens} (σ : KW f U) :
    rW f (le_refl U) σ = σ := rfl

private theorem rW_pbHom {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T] (f : W ⟶ T)
    [IsDominant f] {U V : T.Opens} (hVU : V ≤ U) (ψ : RationalFunctions T) :
    rW f hVU (pbHom f U ψ) = pbHom f V ψ := rfl

/-- A twist operation on families of sets of sections. -/
private abbrev TwFun {W T : Scheme.{u}} (f : W ⟶ T) : Type u :=
  (∀ U : T.Opens, Set (KW f U)) → Divisor T → ∀ U : T.Opens, Set (KW f U)

/-- The defining property of a twist operation `tw`. -/
private def TwSpec {W T : Scheme.{u}} [IsIntegral W] [IsIntegral T] [IsLocallyNoetherian T]
    [IsNormal T] (f : W ⟶ T) [IsDominant f] (tw : TwFun f) : Prop :=
  ∀ (B : ∀ U : T.Opens, Set (KW f U)) (D : Divisor T) (U : T.Opens) (σ : KW f U),
    σ ∈ tw B D U ↔ ∀ (U' : T.Opens) (hU' : U' ≤ U) (ψ : RationalFunctions T),
      resHom T U' ψ ∈ (-D).divisorialSubmodule U' → pbHom f U' ψ * rW f hU' σ ∈ B U'

section TwSpec

variable {W T : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] {f : W ⟶ T} [IsDominant f]

private theorem TwSpec.map {tw : TwFun f} (htw : TwSpec f tw) (B : ∀ U : T.Opens, Set (KW f U)) (D : Divisor T)
    {U V : T.Opens} (hVU : V ≤ U) {σ : KW f U} (hσ : σ ∈ tw B D U) :
    rW f hVU σ ∈ tw B D V := by
  rw [htw] at hσ ⊢
  intro U'' hU'' ψ hψ
  exact hσ U'' (hU''.trans hVU) ψ hψ

private theorem TwSpec.smul {tw : TwFun f} (htw : TwSpec f tw) (B : ∀ U : T.Opens, Set (KW f U))
    (hB_smul : ∀ (U : T.Opens) (a : Γ(T, U)) (σ : KW f U), σ ∈ B U → f.app U a • σ ∈ B U)
    (D : Divisor T) {U : T.Opens} (a : Γ(T, U)) {σ : KW f U} (hσ : σ ∈ tw B D U) :
    f.app U a • σ ∈ tw B D U := by
  rw [htw] at hσ ⊢
  intro U' hU' ψ hψ
  have h1 := hB_smul U' (T.presheaf.map (homOfLE hU').op a) _ (hσ U' hU' ψ hψ)
  have h2 : rW f hU' (f.app U a • σ) =
      f.app U' (T.presheaf.map (homOfLE hU').op a) • rW f hU' σ := by
    rw [rW_apply, rW_apply, rationalFunctionsPresheaf_map_smul, app_map]
  have e : pbHom f U' ψ * rW f hU' (f.app U a • σ) =
      f.app U' (T.presheaf.map (homOfLE hU').op a) • (pbHom f U' ψ * rW f hU' σ) := by
    rw [h2, smul_def', smul_def']
    ring
  rw [e]
  exact h1

private theorem TwSpec.local {tw : TwFun f} (htw : TwSpec f tw) (B : ∀ U : T.Opens, Set (KW f U))
    (hB_local : ∀ (U : T.Opens) (σ : KW f U), (∀ t ∈ U, ∃ (V : T.Opens) (hVU : V ≤ U), t ∈ V ∧
      rW f hVU σ ∈ B V) → σ ∈ B U)
    (D : Divisor T) {U : T.Opens} {σ : KW f U}
    (h : ∀ t ∈ U, ∃ (V : T.Opens) (hVU : V ≤ U), t ∈ V ∧ rW f hVU σ ∈ tw B D V) :
    σ ∈ tw B D U := by
  rw [htw]
  intro U' hU' ψ hψ
  apply hB_local
  intro t ht
  obtain ⟨V, hVU, htV, hV⟩ := h t (hU' ht)
  refine ⟨V ⊓ U', inf_le_right, ⟨htV, ht⟩, ?_⟩
  rw [htw] at hV
  have hψ' : resHom T (V ⊓ U') ψ ∈ (-D).divisorialSubmodule (V ⊓ U') :=
    Divisor.IsDivisorialSection.map (homOfLE (inf_le_right : V ⊓ U' ≤ U')) hψ
  have := hV (V ⊓ U') inf_le_left ψ hψ'
  rw [map_mul, rW_pbHom]
  exact this

private theorem TwSpec.mem_iff_of_isLocalEquation {tw : TwFun f} (htw : TwSpec f tw)
    (B : ∀ U : T.Opens, Set (KW f U))
    (hB_smul : ∀ (U : T.Opens) (a : Γ(T, U)) (σ : KW f U), σ ∈ B U → f.app U a • σ ∈ B U)
    (hB_map : ∀ (U V : T.Opens) (hVU : V ≤ U) (σ : KW f U), σ ∈ B U → rW f hVU σ ∈ B V)
    (D : Divisor T) {U : T.Opens} {g : (RationalFunctions T)ˣ} (hg : D.IsLocalEquation U g)
    (σ : KW f U) :
    σ ∈ tw B D U ↔ pbHom f U (g : RationalFunctions T) * σ ∈ B U := by
  rw [htw]
  constructor
  · intro h
    have hg1 : resHom T U ((g : RationalFunctions T) * 1) ∈ (-D).divisorialSubmodule U := by
      refine resHom_mul_mem (D := 0) g (fun E hE => ?_) ?_
      · rw [DivisorWithCoeffs.coeff_zero, DivisorWithCoeffs.coeff_neg, hg E hE]
        ring
      · rw [map_one]
        exact Divisor.IsDivisorialSection.one (le_refl (0 : Divisor T)) U
    rw [mul_one] at hg1
    exact h U le_rfl _ hg1
  · intro h U' hU' ψ hψ
    have key : resHom T U' (((g⁻¹ : (RationalFunctions T)ˣ) : RationalFunctions T) * ψ) ∈
        (0 : Divisor T).divisorialSubmodule U' := by
      refine resHom_mul_mem (D := -D) g⁻¹ (fun E hE => ?_) hψ
      obtain ⟨x, hxE, hxU'⟩ := hE
      rw [DivisorWithCoeffs.coeff_zero, DivisorWithCoeffs.coeff_neg,
        hg E ⟨x, hxE, hU' hxU'⟩, PrimeDivisor.ord_inv]
      ring
    obtain ⟨a, ha⟩ := exists_algebraMap_eq_resHom key
    have h3 := pbHom_eq_of_algebraMap_eq f U' a _ ha
    have h4 : pbHom f U' ψ = pbHom f U' (g : RationalFunctions T) *
        (toRationalFunctionsPresheaf W).app (op (f ⁻¹ᵁ U')) (f.app U' a) := by
      rw [← h3, ← map_mul, Units.mul_inv_cancel_left]
    have h5 := hB_smul U' a _ (hB_map U U' hU' _ h)
    have e : pbHom f U' ψ * rW f hU' σ = f.app U' a • rW f hU' (pbHom f U (g : RationalFunctions T)
        * σ) := by
      rw [h4, map_mul, rW_pbHom, smul_def']
      ring
    rw [e]
    exact h5

private theorem TwSpec.mul_mem {tw : TwFun f} (htw : TwSpec f tw)
    (B : ∀ U : T.Opens, Set (KW f U))
    (hB_smul : ∀ (U : T.Opens) (a : Γ(T, U)) (σ : KW f U), σ ∈ B U → f.app U a • σ ∈ B U)
    (hB_map : ∀ (U V : T.Opens) (hVU : V ≤ U) (σ : KW f U), σ ∈ B U → rW f hVU σ ∈ B V)
    (hB_local : ∀ (U : T.Opens) (σ : KW f U), (∀ t ∈ U, ∃ (V : T.Opens) (hVU : V ≤ U), t ∈ V ∧
      rW f hVU σ ∈ B V) → σ ∈ B U)
    {E : Divisor T} (hE : E.IsCartier) {U : T.Opens} {σ : KW f U} (hσ : σ ∈ B U)
    {φ : RationalFunctions T} (hφ : resHom T U φ ∈ E.divisorialSubmodule U) :
    pbHom f U φ * σ ∈ tw B E U := by
  refine htw.local B hB_local E fun t ht => ?_
  obtain ⟨V0, htV0, g, hg⟩ := hE t
  have hg' : E.IsLocalEquation (V0 ⊓ U) g := hg.mono inf_le_left
  refine ⟨V0 ⊓ U, inf_le_right, ⟨htV0, ht⟩, ?_⟩
  rw [htw.mem_iff_of_isLocalEquation B hB_smul hB_map E hg']
  have hφV : resHom T (V0 ⊓ U) φ ∈ E.divisorialSubmodule (V0 ⊓ U) :=
    Divisor.IsDivisorialSection.map (homOfLE (inf_le_right : V0 ⊓ U ≤ U)) hφ
  have key : resHom T (V0 ⊓ U) ((g : RationalFunctions T) * φ) ∈
      (0 : Divisor T).divisorialSubmodule (V0 ⊓ U) := by
    refine resHom_mul_mem (D := E) g (fun E' hE' => ?_) hφV
    rw [DivisorWithCoeffs.coeff_zero, hg' E' hE']
    ring
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_resHom key
  have h3 := pbHom_eq_of_algebraMap_eq f (V0 ⊓ U) a _ ha
  have h5 := hB_smul (V0 ⊓ U) a _ (hB_map U (V0 ⊓ U) inf_le_right _ hσ)
  have e : pbHom f (V0 ⊓ U) (g : RationalFunctions T) * rW f inf_le_right (pbHom f U φ * σ) =
      f.app (V0 ⊓ U) a • rW f inf_le_right σ := by
    rw [map_mul, rW_pbHom, smul_def', ← h3, map_mul]
    ring
  rw [e]
  exact h5

private theorem exists_resHom_eq {X : Scheme.{u}} [IsIntegral X] {V : X.Opens}
    (hV : (V : Set X).Nonempty) (σ : (rationalFunctionsPresheaf X).obj (op V)) :
    ∃ ρ : RationalFunctions X, resHom X V ρ = σ :=
  ⟨fun Z => σ ⟨Z, (Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z) ▸
    genericPoint_mem_of_nonempty' hV⟩, by funext Z; rfl⟩

private theorem pbHom_mul_mem_iff {E : Divisor T} {P : Divisor W}
    (hP : E.IsPullback f (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f E) P)
    (Δ : Divisor W) {V : T.Opens} {g : (RationalFunctions T)ˣ} (hg : E.IsLocalEquation V g)
    (σ : KW f V) :
    pbHom f V (g : RationalFunctions T) * σ ∈ Δ.divisorialSubmodule (f ⁻¹ᵁ V) ↔
      σ ∈ (Δ + P).divisorialSubmodule (f ⁻¹ᵁ V) := by
  by_cases hV : (V : Set T).Nonempty
  · obtain ⟨ρ, rfl⟩ := exists_resHom_eq (X := W) (V := f ⁻¹ᵁ V)
      (by obtain ⟨x, hx⟩ := hV
          exact ⟨genericPoint W, by
            change f (genericPoint W) ∈ V
            rw [map_genericPoint_of_isDominant f]
            exact genericPoint_mem_of_nonempty' ⟨x, hx⟩⟩) σ
    rw [← resHom_pb_mul_mem_iff f hP Δ hg ρ]
    have e : pbHom f V (g : RationalFunctions T) * resHom W (f ⁻¹ᵁ V) ρ =
        resHom W (f ⁻¹ᵁ V) (pbRing f (g : RationalFunctions T) * ρ) := by
      rw [map_mul]
      rfl
    rw [e]
  · constructor <;> rintro - F ⟨x, -, hx⟩ <;> exact absurd ⟨f x, hx⟩ hV

end TwSpec

end TwistAux

/-- **Twisting subsheaves of rational functions by Cartier divisors.** Let `f : W ⟶ T` be a
dominant morphism of normal integral schemes, `A` an `𝒪_T`-submodule of `f_* 𝒦_W` (sections
`A U ⊆ 𝒦_W(f⁻¹(U))`, stable under `Γ(T, U)` acting through `f`, under restriction, and local),
and `E` a Cartier divisor on `T`. Let `tw B D` be the twist of a family `B` by a divisor `D`: the
`σ ∈ 𝒦_W(f⁻¹(U))` with `(f^*ψ) σ|_{f⁻¹(U')} ∈ B U'` for every open `U' ⊆ U` and every
`ψ ∈ 𝒪_T(-D)(U')`. Then
1. `tw A E` is an `𝒪_T`-submodule of `f_* 𝒦_W`, and for a local equation `g` of `E` on `U`,
   `σ ∈ tw A E U ↔ (f^*g) σ ∈ A U`;
2. `(f^*φ) σ ∈ tw A E U` for `σ ∈ A U` and `φ ∈ 𝒪_T(E)(U)`, and for a local equation `g` of `E`
   on `U` every `τ ∈ tw A E U` is `(f^*g⁻¹) σ` for a unique `σ ∈ A U`: multiplication is an
   isomorphism `A ⊗ 𝒪_T(E) ≅ tw A E`;
3. if `A = f_* 𝒪_W(Δ)` and `P = f^*E`, then `tw A E = f_* 𝒪_W(Δ + P)`;
4. `tw (tw A E) E' = tw A (E + E')` for every Cartier divisor `E'` on `T`. -/
@[mmp "lem_msp_power_generation_twisted_sections"]
public theorem Divisor.IsCartier.twistedSections_spec
    {W T : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] (f : W ⟶ T) [IsDominant f]
    (A : ∀ U : T.Opens, AddSubgroup ((rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))))
    (hA_smul : ∀ (U : T.Opens) (a : Γ(T, U)) (σ : (rationalFunctionsPresheaf W).obj
      (op (f ⁻¹ᵁ U))), σ ∈ A U → f.app U a • σ ∈ A U)
    (hA_map : ∀ (U V : T.Opens) (hVU : V ≤ U) (σ : (rationalFunctionsPresheaf W).obj
      (op (f ⁻¹ᵁ U))), σ ∈ A U →
        (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hVU)).op σ ∈ A V)
    (hA_local : ∀ (U : T.Opens) (σ : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))),
      (∀ t ∈ U, ∃ (V : T.Opens) (hVU : V ≤ U), t ∈ V ∧
        (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hVU)).op σ ∈ A V) →
      σ ∈ A U)
    (tw : (∀ U : T.Opens, Set ((rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U)))) →
      Divisor T → ∀ U : T.Opens, Set ((rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))))
    (htw : ∀ (B : ∀ U : T.Opens, Set ((rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))))
      (D : Divisor T) (U : T.Opens) (σ : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))),
      σ ∈ tw B D U ↔ ∀ (U' : T.Opens) (hU' : U' ≤ U) (ψ : RationalFunctions T),
        (rationalFunctionsPresheaf T).map (homOfLE (le_top : U' ≤ ⊤)).op
            ((rationalFunctionsPresheafTopEquiv T).symm ψ) ∈ (-D).divisorialSubmodule U' →
        (rationalFunctionsPresheaf W).map (homOfLE (le_top : f ⁻¹ᵁ U' ≤ ⊤)).op
            ((rationalFunctionsPresheafTopEquiv W).symm
              ((rationalFunctionsEquivFunctionField W).symm
                (functionFieldMap f (rationalFunctionsEquivFunctionField T ψ)))) *
          (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hU')).op σ ∈ B U')
    {E : Divisor T} (hE : E.IsCartier) :
    -- (i) `tw A E` is an `𝒪_T`-submodule of `f_* 𝒦_W`, with the local description
    ((∀ U : T.Opens, 0 ∈ tw (fun U => A U) E U) ∧
      (∀ (U : T.Opens) (σ τ : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))),
        σ ∈ tw (fun U => A U) E U → τ ∈ tw (fun U => A U) E U →
          σ + τ ∈ tw (fun U => A U) E U) ∧
      (∀ (U : T.Opens) (a : Γ(T, U)) (σ : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))),
        σ ∈ tw (fun U => A U) E U → f.app U a • σ ∈ tw (fun U => A U) E U) ∧
      (∀ (U V : T.Opens) (hVU : V ≤ U) (σ : (rationalFunctionsPresheaf W).obj
        (op (f ⁻¹ᵁ U))), σ ∈ tw (fun U => A U) E U →
          (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hVU)).op σ ∈
            tw (fun U => A U) E V) ∧
      (∀ (U : T.Opens) (σ : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))),
        (∀ t ∈ U, ∃ (V : T.Opens) (hVU : V ≤ U), t ∈ V ∧
          (rationalFunctionsPresheaf W).map (homOfLE (f.preimage_mono hVU)).op σ ∈
            tw (fun U => A U) E V) →
        σ ∈ tw (fun U => A U) E U) ∧
      (∀ (U : T.Opens) (g : (RationalFunctions T)ˣ), E.IsLocalEquation U g →
        ∀ σ : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U)),
          σ ∈ tw (fun U => A U) E U ↔
            (rationalFunctionsPresheaf W).map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op
                ((rationalFunctionsPresheafTopEquiv W).symm
                  ((rationalFunctionsEquivFunctionField W).symm
                    (functionFieldMap f (rationalFunctionsEquivFunctionField T g)))) * σ ∈
              A U)) ∧
    -- (ii) multiplication `A ⊗ 𝒪_T(E) → tw A E` is an isomorphism
    ((∀ (U : T.Opens) (σ : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U))), σ ∈ A U →
        ∀ φ : RationalFunctions T,
          (rationalFunctionsPresheaf T).map (homOfLE (le_top : U ≤ ⊤)).op
              ((rationalFunctionsPresheafTopEquiv T).symm φ) ∈ E.divisorialSubmodule U →
          (rationalFunctionsPresheaf W).map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op
              ((rationalFunctionsPresheafTopEquiv W).symm
                ((rationalFunctionsEquivFunctionField W).symm
                  (functionFieldMap f (rationalFunctionsEquivFunctionField T φ)))) * σ ∈
            tw (fun U => A U) E U) ∧
      (∀ (U : T.Opens) (g : (RationalFunctions T)ˣ), E.IsLocalEquation U g →
        ∀ τ ∈ tw (fun U => A U) E U, ∃! σ : (rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U)),
          σ ∈ A U ∧ τ =
            (rationalFunctionsPresheaf W).map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op
                ((rationalFunctionsPresheafTopEquiv W).symm
                  ((rationalFunctionsEquivFunctionField W).symm
                    (functionFieldMap f (rationalFunctionsEquivFunctionField T ↑g⁻¹)))) * σ)) ∧
    -- (iii) `(f_* 𝒪_W(Δ))(E) = f_* 𝒪_W(Δ + f^*E)`
    (∀ Δ P : Divisor W, (∀ U : T.Opens,
        (A U : Set ((rationalFunctionsPresheaf W).obj (op (f ⁻¹ᵁ U)))) =
          Δ.divisorialSubmodule (f ⁻¹ᵁ U)) →
      E.IsPullback f (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f E) P →
      ∀ U : T.Opens, tw (fun U => A U) E U = (Δ + P).divisorialSubmodule (f ⁻¹ᵁ U)) ∧
    -- (iv) `A(E)(E') = A(E + E')`
    (∀ E' : Divisor T, E'.IsCartier →
      tw (tw (fun U => A U) E) E' = tw (fun U => A U) (E + E')) := by
  have htw' : TwSpec f tw := htw
  let B₀ : ∀ U : T.Opens, Set (KW f U) := fun U => (A U : Set (KW f U))
  have hB_smul : ∀ (U : T.Opens) (a : Γ(T, U)) (σ : KW f U), σ ∈ B₀ U → f.app U a • σ ∈ B₀ U :=
    hA_smul
  have hB_map : ∀ (U V : T.Opens) (hVU : V ≤ U) (σ : KW f U), σ ∈ B₀ U →
      rW f hVU σ ∈ B₀ V := hA_map
  have hB_local : ∀ (U : T.Opens) (σ : KW f U), (∀ t ∈ U, ∃ (V : T.Opens) (hVU : V ≤ U),
      t ∈ V ∧ rW f hVU σ ∈ B₀ V) → σ ∈ B₀ U := hA_local
  have key : ∀ (U : T.Opens) (g : (RationalFunctions T)ˣ), E.IsLocalEquation U g →
      ∀ σ : KW f U, σ ∈ tw B₀ E U ↔ pbHom f U (g : RationalFunctions T) * σ ∈ B₀ U :=
    fun U g hg σ => htw'.mem_iff_of_isLocalEquation B₀ hB_smul hB_map E hg σ
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, key⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro U
    rw [htw']
    intro U' hU' ψ hψ
    rw [map_zero, mul_zero]
    exact (A U').zero_mem
  · intro U σ τ hσ hτ
    rw [htw'] at hσ hτ ⊢
    intro U' hU' ψ hψ
    rw [map_add, mul_add]
    exact (A U').add_mem (hσ U' hU' ψ hψ) (hτ U' hU' ψ hψ)
  · intro U a σ hσ
    exact htw'.smul B₀ hB_smul E a hσ
  · intro U V hVU σ hσ
    exact htw'.map B₀ E hVU hσ
  · intro U σ h
    exact htw'.local B₀ hB_local E h
  · intro U σ hσ φ hφ
    exact htw'.mul_mem B₀ hB_smul hB_map hB_local hE hσ hφ
  · intro U g hg τ hτ
    refine ⟨pbHom f U (g : RationalFunctions T) * τ, ⟨(key U g hg τ).mp hτ, ?_⟩, ?_⟩
    · change τ = pbHom f U ((g⁻¹ : (RationalFunctions T)ˣ) : RationalFunctions T) *
        (pbHom f U (g : RationalFunctions T) * τ)
      rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    · rintro σ ⟨-, hστ⟩
      change τ = pbHom f U ((g⁻¹ : (RationalFunctions T)ˣ) : RationalFunctions T) * σ at hστ
      rw [hστ, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
  · intro Δ P hA hP U
    ext σ
    constructor
    · intro hσ F hF
      have hF' : f F.genericPoint ∈ U := (F.genericPoint_mem_iff (f ⁻¹ᵁ U)).mpr hF
      obtain ⟨V0, hV0, g, hg⟩ := hE (f F.genericPoint)
      have hg' : E.IsLocalEquation (V0 ⊓ U) g := hg.mono inf_le_left
      have hFV : (F.support ∩ f ⁻¹ᵁ (V0 ⊓ U)).Nonempty :=
        (F.genericPoint_mem_iff (f ⁻¹ᵁ (V0 ⊓ U))).mp ⟨hV0, hF'⟩
      have h1 := htw'.map B₀ E (inf_le_right : V0 ⊓ U ≤ U) hσ
      have h2 := (key _ g hg' _).mp h1
      have h3 : pbHom f (V0 ⊓ U) (g : RationalFunctions T) * rW f inf_le_right σ ∈
          Δ.divisorialSubmodule (f ⁻¹ᵁ (V0 ⊓ U)) := by
        rw [← SetLike.mem_coe, ← hA]
        exact h2
      have h4 := (pbHom_mul_mem_iff hP Δ hg' _).mp h3
      exact h4 F hFV
    · intro hσ
      refine htw'.local B₀ hB_local E fun t ht => ?_
      obtain ⟨V0, hV0, g, hg⟩ := hE t
      have hg' : E.IsLocalEquation (V0 ⊓ U) g := hg.mono inf_le_left
      refine ⟨V0 ⊓ U, inf_le_right, ⟨hV0, ht⟩, ?_⟩
      rw [key _ g hg']
      have h1 : rW f (inf_le_right : V0 ⊓ U ≤ U) σ ∈ (Δ + P).divisorialSubmodule (f ⁻¹ᵁ (V0 ⊓ U)) :=
        Divisor.IsDivisorialSection.map (homOfLE (f.preimage_mono (inf_le_right : V0 ⊓ U ≤ U))) hσ
      have h2 := (pbHom_mul_mem_iff hP Δ hg' _).mpr h1
      show _ ∈ (A (V0 ⊓ U) : Set (KW f (V0 ⊓ U)))
      rw [hA]
      exact h2
  · intro E' hE'
    funext U
    ext σ
    have hB'_smul : ∀ (U : T.Opens) (a : Γ(T, U)) (σ : KW f U), σ ∈ tw B₀ E U →
        f.app U a • σ ∈ tw B₀ E U := fun U a σ h => htw'.smul B₀ hB_smul E a h
    have hB'_map : ∀ (U V : T.Opens) (hVU : V ≤ U) (σ : KW f U), σ ∈ tw B₀ E U →
        rW f hVU σ ∈ tw B₀ E V := fun U V hVU σ h => htw'.map B₀ E hVU h
    have hB'_local : ∀ (U : T.Opens) (σ : KW f U), (∀ t ∈ U, ∃ (V : T.Opens) (hVU : V ≤ U),
        t ∈ V ∧ rW f hVU σ ∈ tw B₀ E V) → σ ∈ tw B₀ E U :=
      fun U σ h => htw'.local B₀ hB_local E h
    have loc : ∀ t ∈ U, ∃ (V : T.Opens) (hVU : V ≤ U), t ∈ V ∧
        ∀ σ' : KW f V, σ' ∈ tw (tw B₀ E) E' V ↔ σ' ∈ tw B₀ (E + E') V := by
      intro t ht
      obtain ⟨V1, h1, g, hg⟩ := hE t
      obtain ⟨V2, h2, g', hg'⟩ := hE' t
      refine ⟨V1 ⊓ V2 ⊓ U, inf_le_right, ⟨⟨h1, h2⟩, ht⟩, fun σ' => ?_⟩
      have hgV : E.IsLocalEquation (V1 ⊓ V2 ⊓ U) g := hg.mono (inf_le_left.trans inf_le_left)
      have hg'V : E'.IsLocalEquation (V1 ⊓ V2 ⊓ U) g' := hg'.mono (inf_le_left.trans inf_le_right)
      rw [htw'.mem_iff_of_isLocalEquation (tw B₀ E) hB'_smul hB'_map E' hg'V,
        htw'.mem_iff_of_isLocalEquation B₀ hB_smul hB_map E hgV,
        htw'.mem_iff_of_isLocalEquation B₀ hB_smul hB_map (E + E') (hgV.add hg'V)]
      rw [Units.val_mul, map_mul, mul_assoc]
    constructor
    · intro hσ
      refine htw'.local B₀ hB_local (E + E') fun t ht => ?_
      obtain ⟨V, hVU, htV, hV⟩ := loc t ht
      exact ⟨V, hVU, htV, (hV _).mp (htw'.map (tw B₀ E) E' hVU hσ)⟩
    · intro hσ
      refine htw'.local (tw B₀ E) hB'_local E' fun t ht => ?_
      obtain ⟨V, hVU, htV, hV⟩ := loc t ht
      exact ⟨V, hVU, htV, (hV _).mpr (htw'.map B₀ (E + E') hVU hσ)⟩

end MMP.Mori

end
