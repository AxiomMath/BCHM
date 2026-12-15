module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DeRham.RationalForms.TopFormDivisor
public import MMP.AlgebraicGeometry.DeRham.RationalForms.SmoothLocusGermInjective
public import MMP.AlgebraicGeometry.DeRham.RationalForms.GermLinear
public import MMP.AlgebraicGeometry.DeRham.RationalForms.GermRestriction
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Canonical divisors are divisors of rational top forms

Let `X` be a normal variety of dimension `n` over a field `k`, with function field `K = k(X)` and
generic point `η`, and let `K_X` be a canonical divisor, so that `𝒪_X(K_X)|_{X_sm} ≅ Ω^n_{X_sm/k}`.
Then there is a nonzero rational top form `Ω ∈ Ω^n_{K/k}` with `div(Ω) = K_X`. When the smooth
locus is nonempty, `Ω` is the image of `1` under the stalk at `η` of the isomorphism
`𝒪_X(K_X)|_{X_sm} ≅ Ω^n_{X_sm/k}`. For a nonempty open `U ⊆ X_sm`, the isomorphism maps
`𝒪_X(K_X)(U)` onto `Ω^n_{X_sm/k}(U)`, and the germ at `η` of the image of a section `g` is `g Ω`.

## Main results

* `Mori.Divisor.IsCanonicalDivisor.exists_hasDivisor`: a canonical divisor is the divisor of
  some nonzero rational top form.

## Implementation notes

Kollár and Mori work over `ℂ`. The statement here is made over any field `k`, for an integral,
locally Noetherian, normal scheme `X` locally of finite type over `k`. Separatedness and
quasi-compactness are not used. If the smooth locus is empty, which can happen over an imperfect
field, the condition on opens is vacuous. Any nonzero form then works, and `Ω^n_{K/k} ≠ 0` because
`dim_K Ω_{K/k} ≥ trdeg_k K = n`.

The form `Ω` is the image under `ε_{U₀}` of the image of the section `1` of `𝒪_X(K_X)` over an
open `U₀ ⊆ X_sm` on which `K_X` has no component; the image of a section `g` over any smaller open
is `g Ω`, since `g` is regular on a neighbourhood of the generic point.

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

private theorem subsingleton_irreducibleComponents' :
    Subsingleton (irreducibleComponents X) := by
  refine ⟨fun a b => ?_⟩
  have ha : a.1 = Set.univ := by simpa [irreducibleComponents_eq_singleton] using a.2
  have hb : b.1 = Set.univ := by simpa [irreducibleComponents_eq_singleton] using b.2
  exact Subtype.ext (ha.trans hb.symm)

/-- On an integral scheme, the restriction `K(X) → 𝒦_X(V)` is bijective for nonempty `V`. -/
private theorem kRest_bijective (V : X.Opens) [Nonempty V] : Function.Bijective (kRest V) := by
  have hs := subsingleton_irreducibleComponents' (X := X)
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty V›
  have hmem : ∀ Z : irreducibleComponents X, componentGenericPoint X Z ∈ V := fun Z =>
    (genericPoint_mem_iff Z V).2 ⟨x, hx, by
      have : Z.1 = Set.univ := by simpa [irreducibleComponents_eq_singleton] using Z.2
      simp [this]⟩
  constructor
  · intro f g h
    obtain ⟨Z⟩ : Nonempty (irreducibleComponents X) :=
      ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
    have := congrFun h ⟨Z, hmem Z⟩
    rw [kRest_component, kRest_component] at this
    have h2 : (rationalFunctionsEquivFunctionField X).symm f =
        (rationalFunctionsEquivFunctionField X).symm g := by
      funext Z'
      rw [Subsingleton.elim Z' Z]
      exact this
    exact (rationalFunctionsEquivFunctionField X).symm.injective h2
  · intro s
    refine ⟨(rationalFunctionsEquivFunctionField X) (fun Z => s ⟨Z, hmem Z⟩), ?_⟩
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

section Nonzero

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)}

/-- If `dim X = n`, then `Ω^n_{k(X)/k}` is nonzero: `dim_{k(X)} Ω_{k(X)/k} ≥ trdeg_k k(X) = n`. -/
private theorem exists_ne_zero_rationalTopForms [LocallyOfFiniteType sX] {n : ℕ}
    (hn : topologicalKrullDim X = n) : ∃ θ : RationalTopForms sX n, θ ≠ 0 := by
  letI := functionFieldAlgebra sX
  have := essFiniteType_functionField (sX := sX)
  have h := trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k X.functionField
  have hfd : FiniteDimensional X.functionField Ω[X.functionField⁄k] := h.1
  have h2 := h.2.2
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hle : n ≤ Module.finrank X.functionField Ω[X.functionField⁄k] := by
    rw [hd] at h2
    omega
  have hpos : 0 < Module.finrank X.functionField (⋀[X.functionField]^n Ω[X.functionField⁄k]) := by
    rw [exteriorPower.finrank_eq]
    exact Nat.choose_pos hle
  have := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨θ, hθ⟩ := exists_ne (0 : ⋀[X.functionField]^n Ω[X.functionField⁄k])
  exact ⟨θ, hθ⟩

end Nonzero

section Open

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]

/-- The order of `1` at any point is zero. -/
private theorem ord_one' (y : X) : X.ord (1 : X.functionField) y = 0 := by
  have := Scheme.ord_mul (X := X) (x := y) (one_ne_zero (α := X.functionField)) one_ne_zero
  rw [mul_one] at this
  omega

/-- The generic point of a prime divisor is not the generic point of `X`. -/
private theorem primeDivisor_genericPoint_ne (E : PrimeDivisor X) :
    E.genericPoint ≠ genericPoint X := by
  intro h
  have h0 : Order.coheight E.genericPoint = 0 := by
    rw [h]
    exact Order.coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
  rw [E.coheight_genericPoint] at h0
  exact one_ne_zero h0

/-- There is an open containing the generic point, all of whose meeting prime divisors have
coefficient zero in `K`. -/
private theorem exists_open_coeff_eq_zero (K : Divisor X) :
    ∃ W : X.Opens, genericPoint X ∈ W ∧
      ∀ E : PrimeDivisor X, (E.support ∩ (W : Set X)).Nonempty → K.coeff E = 0 := by
  classical
  have hclosed : IsClosed (⋃ E ∈ (K.support : Set (PrimeDivisor X)), E.support) :=
    (K.support.finite_toSet).isClosed_biUnion fun E _ => by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact isClosed_closure
  refine ⟨⟨(⋃ E ∈ (K.support : Set (PrimeDivisor X)), E.support)ᶜ, hclosed.isOpen_compl⟩, ?_, ?_⟩
  · simp only [TopologicalSpace.Opens.mem_mk, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro E _ hηE
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at hηE
    exact primeDivisor_genericPoint_ne E
      (hηE.antisymm (genericPoint_specializes _)).eq
  · rintro E ⟨x, hxE, hxW⟩
    by_contra hne
    have hE : E ∈ (K.support : Set (PrimeDivisor X)) := by
      simpa [Finsupp.mem_support_iff, DivisorWithCoeffs.coeff_apply] using hne
    exact hxW (Set.mem_iUnion₂.mpr ⟨E, hE, hxE⟩)

end Open

section Key

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] {sX : X ⟶ Spec (.of k)} {n : ℕ}

/-- The map `ε_U : Ω^n_{X_sm/k}(U) → Ω^n_{k(X)/k}` at the point `y ∈ U`. -/
private noncomputable def eps (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) :
    Γ(canonicalSheaf sX n, U) → RationalTopForms sX n :=
  fun ω => (MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
    (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
      ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf U y hy ω) :
      RationalTopForms sX n)

private theorem eps_zero (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) : eps (n := n) U hy 0 = 0 :=
  (congrArg _ (map_zero _)).trans (map_zero _)

/-- **The germ of the image of a section.** For `𝒪_X(K)|_{X_sm} ≅ Ω^n_{X_sm/k}` and a section
`kRest f` of `𝒪_X(K)` over `U ∋ y₀` (`y₀` over the generic point), the image `ε_U` of its image is
`f` times the image `ε_{U₀}` of a fixed section `s₀ = kRest 1`. -/
private theorem formsGermFF_iso_kRest {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {y₀ : (smoothLocus sX).toScheme} (hy₀ : y₀.1 = genericPoint X)
    {U₀ : (smoothLocus sX).toScheme.Opens} (hy₀U₀ : y₀ ∈ U₀)
    (s₀ : K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U₀))
    (hs₀ : s₀.1 = kRest ((smoothLocus sX).ι ''ᵁ U₀) 1)
    {U : (smoothLocus sX).toScheme.Opens} (hy₀U : y₀ ∈ U) (f : X.functionField)
    (h : kRest ((smoothLocus sX).ι ''ᵁ U) f ∈ K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U)) :
    MMP.Positivity.formsGermFF sX (smoothLocus sX) n y₀
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
          U y₀ hy₀U (hK.iso.hom.app U ⟨kRest ((smoothLocus sX).ι ''ᵁ U) f, h⟩)) =
      f • (MMP.Positivity.formsGermFF sX (smoothLocus sX) n y₀
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
          U₀ y₀ hy₀U₀ (hK.iso.hom.app U₀ s₀)) : RationalTopForms sX n) := by
  classical
  obtain ⟨V, hηV, g, hg⟩ := X.presheaf.germ_exist (x := genericPoint X) f
  let V' : (smoothLocus sX).toScheme.Opens := U ⊓ U₀ ⊓ (smoothLocus sX).ι ⁻¹ᵁ V
  have hyV' : y₀ ∈ V' := ⟨⟨hy₀U, hy₀U₀⟩, by
    show (smoothLocus sX).ι y₀ ∈ V
    rw [show (smoothLocus sX).ι y₀ = y₀.1 from rfl, hy₀]; exact hηV⟩
  have hV'U : V' ≤ U := fun z hz => hz.1.1
  have hV'U₀ : V' ≤ U₀ := fun z hz => hz.1.2
  have hV'V : (smoothLocus sX).ι ''ᵁ V' ≤ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  haveI : Nonempty ((smoothLocus sX).ι ''ᵁ V') := ⟨⟨y₀.1, y₀, hyV', rfl⟩⟩
  let a₀ : Γ(X, (smoothLocus sX).ι ''ᵁ V') := X.presheaf.map (homOfLE hV'V).op g
  let a : Γ((smoothLocus sX).toScheme, V') := a₀
  have ha : X.germToFunctionField ((smoothLocus sX).ι ''ᵁ V') a₀ = f := by
    rw [Scheme.germToFunctionField]
    exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hV'V) _ _ g).trans hg
  let t : Γ(K.divisorialSheaf.restrict (smoothLocus sX).ι, U) :=
    ⟨kRest ((smoothLocus sX).ι ''ᵁ U) f, h⟩
  let m' : Γ(K.divisorialSheaf.restrict (smoothLocus sX).ι, V') :=
    (K.divisorialSheaf.restrict (smoothLocus sX).ι).presheaf.map (homOfLE hV'U₀).op
      (show Γ(K.divisorialSheaf.restrict (smoothLocus sX).ι, U₀) from s₀)
  have ht' : (K.divisorialSheaf.restrict (smoothLocus sX).ι).presheaf.map (homOfLE hV'U).op t =
      a • m' := by
    apply Subtype.ext
    have hR : (show K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ V') from m').1 =
        kRest ((smoothLocus sX).ι ''ᵁ V') 1 := by
      change (rationalFunctionsPresheaf X).map _ s₀.1 = _
      rw [hs₀]
      rfl
    have e : ((Scheme.Hom.appIso (smoothLocus sX).ι V').inv a : Γ(X, (smoothLocus sX).ι ''ᵁ V')) =
        a₀ := by
      rw [Scheme.Opens.ι_appIso]
      rfl
    have key : (show K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ V') from
        (a • m' : Γ(K.divisorialSheaf.restrict (smoothLocus sX).ι, V'))).1 =
        ((Scheme.Hom.appIso (smoothLocus sX).ι V').inv a : Γ(X, (smoothLocus sX).ι ''ᵁ V')) •
          (show K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ V') from m').1 := rfl
    have hk := kRest_smul ((smoothLocus sX).ι ''ᵁ V') a₀ 1
    rw [mul_one, ha] at hk
    rw [key, e, hR]
    exact hk.symm
  have e2 := MMP.Positivity.modulesHom_app_map hK.iso.hom hV'U t
  have e5 := MMP.Positivity.modulesHom_app_map hK.iso.hom hV'U₀
    (show Γ(K.divisorialSheaf.restrict (smoothLocus sX).ι, U₀) from s₀)
  have e6 := (formsGermFF_germ_add_and_smul (sX := sX) (n := n) V' hyV').2 a
    ((canonicalSheaf sX n).presheaf.map (homOfLE hV'U₀).op (hK.iso.hom.app U₀ s₀))
  have hs := Scheme.Modules.Hom.app_smul hK.iso.hom a m'
  have ha' : X.germToFunctionField ((smoothLocus sX).ι ''ᵁ V') a = f := ha
  have e6' : eps (n := n) V' hyV' (a • (canonicalSheaf sX n).presheaf.map (homOfLE hV'U₀).op
      (hK.iso.hom.app U₀ s₀)) = f • eps (n := n) V' hyV' ((canonicalSheaf sX n).presheaf.map
        (homOfLE hV'U₀).op (hK.iso.hom.app U₀ s₀)) := by
    rw [← ha']
    exact e6
  have e1 : eps (n := n) V' hyV' ((canonicalSheaf sX n).presheaf.map (homOfLE hV'U).op
      (hK.iso.hom.app U t)) = eps (n := n) U hy₀U (hK.iso.hom.app U t) :=
    formsGermFF_germ_res hV'U (hK.iso.hom.app U t) hyV'
  have e7 : eps (n := n) V' hyV' ((canonicalSheaf sX n).presheaf.map (homOfLE hV'U₀).op
      (hK.iso.hom.app U₀ s₀)) = eps (n := n) U₀ hy₀U₀ (hK.iso.hom.app U₀ s₀) :=
    formsGermFF_germ_res hV'U₀ (hK.iso.hom.app U₀ s₀) hyV'
  change eps (n := n) U hy₀U (hK.iso.hom.app U t) =
    f • eps (n := n) U₀ hy₀U₀ (hK.iso.hom.app U₀ s₀)
  rw [← e1, ← e2, ht', hs, e5, e6', e7]

end Key

/-- **Canonical divisors are divisors of rational top forms.** On a normal integral scheme `X`
locally of finite type over a field `k`, every canonical divisor `K_X` (for the dimension `n` of
`X`) is the divisor of a nonzero rational top form `Ω ∈ Ω^n_{k(X)/k}`. -/
@[mmp "lem_iit_canonical_divisor_form"]
public theorem Divisor.IsCanonicalDivisor.exists_hasDivisor {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    ∃ Ω : RationalTopForms sX n, Ω.HasDivisor K := by
  classical
  by_cases hη : ∃ y : (smoothLocus sX).toScheme, y.1 = genericPoint X
  swap
  · obtain ⟨θ, hθ⟩ := exists_ne_zero_rationalTopForms (sX := sX) hK.topologicalKrullDim_eq
    exact ⟨θ, hθ, fun U y hy hyη => absurd ⟨y, hyη⟩ hη⟩
  obtain ⟨y₀, hy₀⟩ := hη
  obtain ⟨W, hηW, hW⟩ := exists_open_coeff_eq_zero K
  let U₀ : (smoothLocus sX).toScheme.Opens := (smoothLocus sX).ι ⁻¹ᵁ W
  have hy₀U₀ : y₀ ∈ U₀ := by
    show (smoothLocus sX).ι y₀ ∈ W
    rw [show (smoothLocus sX).ι y₀ = y₀.1 from rfl, hy₀]
    exact hηW
  have h₁ : kRest ((smoothLocus sX).ι ''ᵁ U₀) 1 ∈
      K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U₀) := by
    refine (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' K _ 1).mpr ?_
    rintro E ⟨x, hxE, hxU⟩
    right
    have hc : K.coeff E = 0 :=
      hW E ⟨x, hxE, Scheme.Hom.image_preimage_le (smoothLocus sX).ι W hxU⟩
    rw [hc, ord_one']
    simp
  let s₀ : K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U₀) := ⟨kRest _ 1, h₁⟩
  refine ⟨eps U₀ hy₀U₀ (hK.iso.hom.app U₀ s₀), ?_, fun U y hy hyη => ?_⟩
  · intro h0
    have hz : eps (n := n) U₀ hy₀U₀ (hK.iso.hom.app U₀ s₀) = eps (n := n) U₀ hy₀U₀ 0 := by
      rw [h0, eps_zero]
    have hinj : hK.iso.hom.app U₀ s₀ = 0 :=
      formsGermFF_germ_injective (sX := sX) (n := n) U₀ hy₀U₀ hz
    have e : hK.iso.inv.app U₀ (hK.iso.hom.app U₀ s₀) = s₀ :=
      MMP.Positivity.modulesIso_hom_app_inv_app hK.iso.symm U₀ s₀
    rw [hinj, map_zero] at e
    haveI : Nonempty ((smoothLocus sX).ι ''ᵁ U₀) := ⟨⟨y₀.1, y₀, hy₀U₀, rfl⟩⟩
    have h10 : kRest ((smoothLocus sX).ι ''ᵁ U₀) 1 = kRest ((smoothLocus sX).ι ''ᵁ U₀) 0 := by
      rw [map_zero]
      have := congrArg Subtype.val e
      exact this.symm
    exact one_ne_zero ((kRest_bijective ((smoothLocus sX).ι ''ᵁ U₀)).1 h10)
  · obtain rfl : y = y₀ := Subtype.ext (hyη.trans hy₀.symm)
    haveI : Nonempty ((smoothLocus sX).ι ''ᵁ U) := ⟨⟨y.1, y, hy, rfl⟩⟩
    ext σ
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact ⟨hK.iso.hom.app U ⟨kRest _ f, hf⟩,
        (formsGermFF_iso_kRest hK hy₀ hy₀U₀ s₀ rfl hy f hf)⟩
    · rintro ⟨ω, rfl⟩
      let t : Γ(K.divisorialSheaf.restrict (smoothLocus sX).ι, U) := hK.iso.inv.app U ω
      obtain ⟨f, hf⟩ := (kRest_bijective ((smoothLocus sX).ι ''ᵁ U)).2
        (show K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U) from t).1
      have hmem : kRest ((smoothLocus sX).ι ''ᵁ U) f ∈
          K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U) :=
        hf ▸ (show K.divisorialSubmodule ((smoothLocus sX).ι ''ᵁ U) from t).2
      refine ⟨f, hmem, ?_⟩
      have key := formsGermFF_iso_kRest hK hy₀ hy₀U₀ s₀ rfl hy f hmem
      have ht : (⟨kRest ((smoothLocus sX).ι ''ᵁ U) f, hmem⟩ :
          Γ(K.divisorialSheaf.restrict (smoothLocus sX).ι, U)) = t := Subtype.ext hf
      have hω := MMP.Positivity.modulesIso_hom_app_inv_app hK.iso U ω
      rw [ht] at key
      exact (congrArg (eps (n := n) U hy) hω.symm).trans key

end MMP.Mori
