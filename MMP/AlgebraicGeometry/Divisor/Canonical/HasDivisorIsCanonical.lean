module
public import MMP.AlgebraicGeometry.DeRham.RationalForms.TopFormDivisor
public import MMP.AlgebraicGeometry.DeRham.RationalForms.GermLinear
public import MMP.AlgebraicGeometry.DeRham.RationalForms.GermRestriction
public import MMP.AlgebraicGeometry.DeRham.RationalForms.SmoothLocusGermInjective
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# The divisor of a rational top form is canonical

Let `X` be a normal integral scheme of dimension `n` over a field `k`, with function field
`K = k(X)` and smooth locus `X_sm`, and let `0 ≠ θ ∈ Ω^n_{K/k}` have divisor `D`, in the sense
that for every nonempty open `U ⊆ X_sm` the forms `φ θ`, `φ ∈ 𝒪_X(D)(U)`, are exactly the images
`ε_U(Ω^n_{X_sm/k}(U))`. Then `D` is a canonical divisor of `X`: since each `ε_U` is injective,
`O(K)`-linear and compatible with restriction, `φ ↦ ε_U⁻¹(φ θ)` is an isomorphism of
`𝒪_{X_sm}`-modules `𝒪_X(D)|_{X_sm} ≅ Ω^n_{X_sm/k}`.

## Main results

* `Mori.RationalTopForms.HasDivisor.isCanonicalDivisor`: if `div(θ) = D` and `dim X = n`, then
  `D` is a canonical divisor of `X`.

## Implementation notes

Kollár and Mori [KollarMori] work over `ℂ` with `X` a normal variety of dimension `n`. The
statement is made over any field `k`, for an integral, locally Noetherian, normal scheme `X` (the
hypotheses under which `Mori.RationalTopForms.HasDivisor` is defined), with the dimension recorded
as `topologicalKrullDim X = n`; finiteness and separatedness of `X` play no role in the argument.

The isomorphism is built sectionwise: for a nonempty open `U` of `X_sm` a section of `𝒪_X(D)`
over `U` is the restriction of a unique element `f` of `k(X)`, and the corresponding form is the
unique section `ω` of `Ω^n_{X_sm/k}` over `U` with `ε_U(ω) = f θ`. Over the empty open both sheaves
have a single section.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Notation 0.4
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP.Mori

section Rational

variable {X : Scheme.{u}} [IsIntegral X]

/-- The restriction to `V` of an element of the function field, as a section of `𝒦_X`. -/
private noncomputable def kRest (V : X.Opens) :
    X.functionField →+* ToType ((rationalFunctionsPresheaf X).obj (op V)) :=
  (((rationalFunctionsPresheaf X).map (homOfLE le_top : V ⟶ ⊤).op).hom).comp
    ((rationalFunctionsPresheafTopEquiv X).symm.toRingHom.comp
      (rationalFunctionsEquivFunctionField X).symm.toRingHom)

private theorem kRest_component (V : X.Opens) (f : X.functionField)
    (Z : {Z : irreducibleComponents X // componentGenericPoint X Z ∈ V}) :
    kRest V f Z = (rationalFunctionsEquivFunctionField X).symm f Z.1 := rfl

private theorem subsingleton_irreducibleComponents :
    Subsingleton (irreducibleComponents X) := by
  refine ⟨fun a b => ?_⟩
  have ha : a.1 = Set.univ := by simpa [irreducibleComponents_eq_singleton] using a.2
  have hb : b.1 = Set.univ := by simpa [irreducibleComponents_eq_singleton] using b.2
  exact Subtype.ext (ha.trans hb.symm)

/-- On an integral scheme, the restriction `K(X) → 𝒦_X(V)` is bijective for nonempty `V`. -/
private theorem kRest_bijective (V : X.Opens) [Nonempty V] : Function.Bijective (kRest V) := by
  have hs := subsingleton_irreducibleComponents (X := X)
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty V›
  have hmem : ∀ Z : irreducibleComponents X, componentGenericPoint X Z ∈ V := fun Z =>
    (genericPoint_mem_iff Z V).2 ⟨x, hx, by
      have : Z.1 = Set.univ := by simpa [irreducibleComponents_eq_singleton] using Z.2
      simp [this]⟩
  refine ⟨fun f g h => ?_, fun s => ?_⟩
  · obtain ⟨Z⟩ : Nonempty (irreducibleComponents X) :=
      ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
    have := congrFun h ⟨Z, hmem Z⟩
    rw [kRest_component, kRest_component] at this
    have h2 : (rationalFunctionsEquivFunctionField X).symm f =
        (rationalFunctionsEquivFunctionField X).symm g := by
      funext Z'
      rw [Subsingleton.elim Z' Z]
      exact this
    exact (rationalFunctionsEquivFunctionField X).symm.injective h2
  · refine ⟨(rationalFunctionsEquivFunctionField X) (fun Z => s ⟨Z, hmem Z⟩), ?_⟩
    funext Z
    rw [kRest_component]
    simp

private theorem kRest_smul (V : X.Opens) [Nonempty V] (g : Γ(X, V)) (f : X.functionField) :
    g • kRest V f = kRest V (X.germToFunctionField V g * f) := by
  funext Z
  rw [rationalFunctions_smul_apply, kRest_component, kRest_component, map_mul]
  rw [Pi.mul_apply]
  congr 1
  rw [Scheme.germToFunctionField]
  exact (Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    V g _ Z.1 Z.2).symm

end Rational

/-- A morphism of sheaves of modules which is bijective, additive, linear and compatible with
restriction on sections over every open is an isomorphism. -/
private theorem nonempty_iso_of_sections {Y : Scheme.{u}} {M N : Y.Modules}
    (α : ∀ U : Y.Opens, Γ(M, U) →+ Γ(N, U)) (hα : ∀ U, Function.Bijective (α U))
    (hsmul : ∀ (U : Y.Opens) (r : Γ(Y, U)) (m : Γ(M, U)), α U (r • m) = r • α U m)
    (hnat : ∀ {U V : Y.Opens} (i : V ⟶ U) (m : Γ(M, U)),
      α V (M.presheaf.map i.op m) = N.presheaf.map i.op (α U m)) :
    Nonempty (M ≅ N) := by
  let f : M ⟶ N := ⟨PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (α U.unop)
      naturality U V i := by
        ext m
        exact hnat i.unop m }
    fun U r m => hsmul U.unop r m⟩
  haveI : IsIso f := by
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    rw [ConcreteCategory.isIso_iff_bijective]
    exact hα U
  exact ⟨asIso f⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] {sX : X ⟶ Spec (.of k)} {n : ℕ}

/-- The map `ε_U : Ω^n_{X_sm/k}(U) → Ω^n_{k(X)/k}` at the point `y ∈ U`, as an additive map. -/
private noncomputable def eps (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) :
    Γ(canonicalSheaf sX n, U) →+ RationalTopForms sX n :=
  AddMonoidHom.mk' (fun ω => (MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
    (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
      ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf U y hy ω) :
      RationalTopForms sX n)) (formsGermFF_germ_add_and_smul U hy).1

private theorem eps_smul (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U)
    [Nonempty ((smoothLocus sX).ι ''ᵁ U)] (r : Γ((smoothLocus sX).toScheme, U))
    (ω : Γ(canonicalSheaf sX n, U)) :
    eps U hy (r • ω) = X.germToFunctionField ((smoothLocus sX).ι ''ᵁ U) r • eps U hy ω :=
  (formsGermFF_germ_add_and_smul U hy).2 r ω

private theorem eps_injective (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) :
    Function.Injective (eps (n := n) U hy) :=
  formsGermFF_germ_injective U hy

private theorem eps_res {U W : (smoothLocus sX).toScheme.Opens} (hWU : W ≤ U)
    (s : Γ(canonicalSheaf sX n, U)) {y : (smoothLocus sX).toScheme} (hy : y ∈ W) :
    eps W hy ((canonicalSheaf sX n).presheaf.map (homOfLE hWU).op s) = eps U (hWU hy) s :=
  formsGermFF_germ_res hWU s hy

private theorem exists_point {U : (smoothLocus sX).toScheme.Opens} (hU : Nonempty U) :
    ∃ y : (smoothLocus sX).toScheme, ∃ _ : y ∈ U, y.1 = genericPoint X := by
  obtain ⟨⟨y₀, hy₀⟩⟩ := hU
  have hV : y₀.1 ∈ (smoothLocus sX).ι ''ᵁ U := ⟨y₀, hy₀, rfl⟩
  have hη : genericPoint X ∈ (smoothLocus sX).ι ''ᵁ U :=
    ((genericPoint_spec X).specializes (Set.mem_univ _)).mem_open
      ((smoothLocus sX).ι ''ᵁ U).isOpen hV
  obtain ⟨y, hy, hyη⟩ := hη
  exact ⟨y, hy, hyη⟩

private theorem subsingleton_forms (U : (smoothLocus sX).toScheme.Opens) (h : ¬ Nonempty U) :
    Subsingleton Γ(canonicalSheaf sX n, U) := by
  let F : TopCat.Sheaf Ab (smoothLocus sX).toScheme :=
    ⟨((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf,
      ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).isSheaf⟩
  exact ⟨fun a b => TopCat.Presheaf.section_ext F U a b fun x hx => absurd ⟨⟨x, hx⟩⟩ h⟩

private theorem subsingleton_divisorial (D : Divisor X)
    (U : (smoothLocus sX).toScheme.Opens) (h : ¬ Nonempty U) :
    Subsingleton (D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U)) := by
  refine ⟨fun a b => Subtype.ext (funext fun Z => ?_)⟩
  obtain ⟨y, hy, -⟩ := Z.2
  exact absurd ⟨⟨y, hy⟩⟩ h

section Sheaf

variable {θ : RationalTopForms sX n} {D : Divisor X}

private theorem exists_form (hθ : θ.HasDivisor D) (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) (hyη : y.1 = genericPoint X)
    (φ : D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U)) :
    ∃ ω : Γ(canonicalSheaf sX n, U), ∀ f : X.functionField,
      kRest ((smoothLocus sX).ι ''ᵁ U) f = φ.1 → eps U hy ω = f • θ := by
  haveI : Nonempty ((smoothLocus sX).ι ''ᵁ U) := ⟨⟨y.1, y, hy, rfl⟩⟩
  obtain ⟨f₀, hf₀⟩ := (kRest_bijective ((smoothLocus sX).ι ''ᵁ U)).2 φ.1
  have hmem : f₀ • θ ∈ {σ : RationalTopForms sX n | ∃ f : X.functionField,
      (rationalFunctionsPresheaf X).map
          (homOfLE le_top : (smoothLocus sX).ι ''ᵁ U ⟶ ⊤).op
          ((rationalFunctionsPresheafTopEquiv X).symm
            ((rationalFunctionsEquivFunctionField X).symm f)) ∈
        D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U) ∧ σ = f • θ} :=
    ⟨f₀, by
      have : kRest ((smoothLocus sX).ι ''ᵁ U) f₀ ∈
          D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U) := hf₀ ▸ φ.2
      exact this, rfl⟩
  rw [hθ.2 U y hy hyη] at hmem
  obtain ⟨ω, hω⟩ := hmem
  refine ⟨ω, fun f hf => ?_⟩
  have : f = f₀ := (kRest_bijective ((smoothLocus sX).ι ''ᵁ U)).1 (hf.trans hf₀.symm)
  subst this
  exact hω

/-- The form attached to a section `φ` of `𝒪_X(D)` over `U`: the section `ω` of `Ω^n_{X_sm/k}`
with `ε_U(ω) = f θ` for the function `f` restricting to `φ`. -/
private noncomputable def alphaFun (θ : RationalTopForms sX n) (U : (smoothLocus sX).toScheme.Opens)
    (φ : D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U)) : Γ(canonicalSheaf sX n, U) :=
  Classical.epsilon fun ω => ∀ (y : (smoothLocus sX).toScheme) (hy : y ∈ U),
    y.1 = genericPoint X → ∀ f : X.functionField,
      kRest ((smoothLocus sX).ι ''ᵁ U) f = φ.1 → eps U hy ω = f • θ

private theorem alphaFun_spec (hθ : θ.HasDivisor D) (U : (smoothLocus sX).toScheme.Opens)
    (φ : D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U))
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) (hyη : y.1 = genericPoint X)
    (f : X.functionField) (hf : kRest ((smoothLocus sX).ι ''ᵁ U) f = φ.1) :
    eps U hy (alphaFun θ U φ) = f • θ := by
  have hex : ∃ ω : Γ(canonicalSheaf sX n, U), ∀ (y : (smoothLocus sX).toScheme) (hy : y ∈ U),
      y.1 = genericPoint X → ∀ f : X.functionField,
        kRest ((smoothLocus sX).ι ''ᵁ U) f = φ.1 → eps U hy ω = f • θ := by
    by_cases h : ∃ y : (smoothLocus sX).toScheme, ∃ _ : y ∈ U, y.1 = genericPoint X
    · obtain ⟨y₀, hy₀, h₀⟩ := h
      obtain ⟨ω, hω⟩ := exists_form hθ U hy₀ h₀ φ
      refine ⟨ω, fun y hy hyη f hf => ?_⟩
      have : y = y₀ := Subtype.ext (hyη.trans h₀.symm)
      subst this
      exact hω f hf
    · exact ⟨0, fun y hy hyη => absurd ⟨y, hy, hyη⟩ h⟩
  exact Classical.epsilon_spec hex y hy hyη f hf

private theorem alphaFun_add (hθ : θ.HasDivisor D) (U : (smoothLocus sX).toScheme.Opens)
    (φ ψ : D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U)) :
    alphaFun θ U (φ + ψ) = alphaFun θ U φ + alphaFun θ U ψ := by
  by_cases hU : Nonempty U
  swap
  · haveI := subsingleton_forms (sX := sX) (n := n) U hU
    exact Subsingleton.elim _ _
  obtain ⟨y, hy, hyη⟩ := exists_point hU
  haveI : Nonempty ((smoothLocus sX).ι ''ᵁ U) := ⟨⟨y.1, y, hy, rfl⟩⟩
  obtain ⟨f, hf⟩ := (kRest_bijective ((smoothLocus sX).ι ''ᵁ U)).2 φ.1
  obtain ⟨g, hg⟩ := (kRest_bijective ((smoothLocus sX).ι ''ᵁ U)).2 ψ.1
  refine eps_injective U hy ?_
  rw [map_add, alphaFun_spec hθ U φ hy hyη f hf, alphaFun_spec hθ U ψ hy hyη g hg,
    alphaFun_spec hθ U (φ + ψ) hy hyη (f + g) (by rw [map_add, hf, hg]; rfl), add_smul]

private theorem alphaFun_smul (hθ : θ.HasDivisor D) (U : (smoothLocus sX).toScheme.Opens)
    (r : Γ(X, (smoothLocus sX).ι ''ᵁ U))
    (φ : D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U)) :
    alphaFun θ U (r • φ) =
      (show Γ((smoothLocus sX).toScheme, U) from r) • alphaFun θ U φ := by
  by_cases hU : Nonempty U
  swap
  · haveI := subsingleton_forms (sX := sX) (n := n) U hU
    exact Subsingleton.elim _ _
  obtain ⟨y, hy, hyη⟩ := exists_point hU
  haveI : Nonempty ((smoothLocus sX).ι ''ᵁ U) := ⟨⟨y.1, y, hy, rfl⟩⟩
  obtain ⟨f, hf⟩ := (kRest_bijective ((smoothLocus sX).ι ''ᵁ U)).2 φ.1
  refine eps_injective U hy ?_
  rw [eps_smul U hy r, alphaFun_spec hθ U φ hy hyη f hf,
    alphaFun_spec hθ U (r • φ) hy hyη (X.germToFunctionField _ r * f)
      (by rw [← kRest_smul, hf]; rfl), mul_smul]

private theorem alphaFun_res (hθ : θ.HasDivisor D) {U W : (smoothLocus sX).toScheme.Opens}
    (hWU : W ≤ U) (φ : D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U)) :
    alphaFun θ W (D.divisorialRestrict
        (((smoothLocus sX).ι.opensFunctor.map (homOfLE hWU)) : _ ⟶ _) φ) =
      (canonicalSheaf sX n).presheaf.map (homOfLE hWU).op (alphaFun θ U φ) := by
  by_cases hW : Nonempty W
  swap
  · haveI := subsingleton_forms (sX := sX) (n := n) W hW
    exact Subsingleton.elim _ _
  obtain ⟨y, hy, hyη⟩ := exists_point hW
  haveI : Nonempty ((smoothLocus sX).ι ''ᵁ U) := ⟨⟨y.1, y, hWU hy, rfl⟩⟩
  obtain ⟨f, hf⟩ := (kRest_bijective ((smoothLocus sX).ι ''ᵁ U)).2 φ.1
  refine eps_injective W hy ?_
  rw [eps_res hWU _ hy, alphaFun_spec hθ U φ (hWU hy) hyη f hf,
    alphaFun_spec hθ W _ hy hyη f (by rw [Divisor.coe_divisorialRestrict, ← hf]; rfl)]

private theorem alphaFun_bijective (hθ : θ.HasDivisor D) (U : (smoothLocus sX).toScheme.Opens) :
    Function.Bijective (alphaFun (D := D) θ U) := by
  by_cases hU : Nonempty U
  swap
  · haveI := subsingleton_forms (sX := sX) (n := n) U hU
    haveI := subsingleton_divisorial (sX := sX) D U hU
    exact ⟨fun a b _ => Subsingleton.elim _ _, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  obtain ⟨y, hy, hyη⟩ := exists_point hU
  haveI : Nonempty ((smoothLocus sX).ι ''ᵁ U) := ⟨⟨y.1, y, hy, rfl⟩⟩
  refine ⟨fun φ ψ h => ?_, fun ω => ?_⟩
  · obtain ⟨f, hf⟩ := (kRest_bijective ((smoothLocus sX).ι ''ᵁ U)).2 φ.1
    obtain ⟨g, hg⟩ := (kRest_bijective ((smoothLocus sX).ι ''ᵁ U)).2 ψ.1
    have h1 := alphaFun_spec hθ U φ hy hyη f hf
    have h2 := alphaFun_spec hθ U ψ hy hyη g hg
    rw [h, h2] at h1
    have : g = f := smul_left_injective X.functionField hθ.1 h1
    subst this
    exact Subtype.ext (hf.symm.trans hg)
  · have hmem : eps U hy ω ∈ Set.range fun ω : Γ(canonicalSheaf sX n, U) =>
        (MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
          (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
            ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
            U y hy ω) : RationalTopForms sX n) := ⟨ω, rfl⟩
    rw [← hθ.2 U y hy hyη] at hmem
    obtain ⟨f, hfmem, hf⟩ := hmem
    refine ⟨⟨kRest ((smoothLocus sX).ι ''ᵁ U) f, hfmem⟩, ?_⟩
    refine eps_injective U hy ?_
    rw [alphaFun_spec hθ U _ hy hyη f rfl]
    exact hf.symm

end Sheaf

/-- **The divisor of a rational top form is canonical.** If `X` has dimension `n` and the
nonzero rational `n`-form `θ ∈ Ω^n_{k(X)/k}` has divisor `D`, then `D` is a canonical divisor of
`X`. -/
@[mmp "lem_tsr_toric_form_canonical"]
public theorem RationalTopForms.HasDivisor.isCanonicalDivisor {θ : RationalTopForms sX n}
    {D : Divisor X} (hθ : θ.HasDivisor D) (hdim : topologicalKrullDim X = n) :
    D.IsCanonicalDivisor sX n := by
  refine ⟨hdim, ?_⟩
  exact nonempty_iso_of_sections (M := D.divisorialSheaf.restrict (smoothLocus sX).ι)
    (N := canonicalSheaf sX n)
    (fun U => AddMonoidHom.mk' (alphaFun θ U) (alphaFun_add hθ U)) (alphaFun_bijective hθ)
    (fun U r m => by
      have h := alphaFun_smul hθ U ((Scheme.Hom.appIso (smoothLocus sX).ι U).inv r) m
      have e : ((Scheme.Hom.appIso (smoothLocus sX).ι U).inv r : Γ(X, (smoothLocus sX).ι ''ᵁ U)) =
          r := by
        rw [Scheme.Opens.ι_appIso]
        rfl
      have key : (r • m : Γ(D.divisorialSheaf.restrict (smoothLocus sX).ι, U)) =
          (((Scheme.Hom.appIso (smoothLocus sX).ι U).inv r : Γ(X, (smoothLocus sX).ι ''ᵁ U)) •
            (show D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U) from m) :
              D.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U)) := rfl
      change alphaFun θ U (r • m) = r • alphaFun θ U m
      rw [key]
      refine h.trans ?_
      rw [e]) (fun {U V} i m => alphaFun_res hθ i.le m)

end MMP.Mori
