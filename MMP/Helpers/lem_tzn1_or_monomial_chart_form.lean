module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_or_monomial_chart_form`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_or_monomial_chart_form` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_or_monomial_chart_form

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Scheme.IdealSheafData




/-! ### Localizations at primes -/

theorem algebraMap_mem_map_iff {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P] (I : Ideal R) (a : R) :
    algebraMap R S a ∈ I.map (algebraMap R S) ↔ ∃ t : R, t ∉ P ∧ t * a ∈ I := by
  rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl]
  constructor
  · rintro ⟨⟨i, m⟩, h⟩
    rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c * m, (c * m).2, ?_⟩
    have : (c : R) * m * a = c * i := by
      calc (c : R) * m * a = c * (a * m) := by ring
        _ = _ := hc
    rw [this]
    exact I.mul_mem_left _ i.2
  · rintro ⟨t, ht, hta⟩
    refine ⟨⟨⟨t * a, hta⟩, ⟨t, ht⟩⟩, ?_⟩
    simp only [map_mul]
    ring

section AffineGerms

variable {X₀ : Scheme.{u}} [IsAffine X₀]

theorem mem_map_germ_iff (z : X₀) (I : Ideal Γ(X₀, ⊤)) (a : Γ(X₀, ⊤)) :
    (X₀.presheaf.germ ⊤ z trivial).hom a ∈ I.map (X₀.presheaf.germ ⊤ z trivial).hom ↔
      ∃ t : Γ(X₀, ⊤), t ∉ ((isAffineOpen_top X₀).primeIdealOf ⟨z, trivial⟩).asIdeal ∧
        t * a ∈ I := by
  letI : Algebra Γ(X₀, ⊤) (X₀.presheaf.stalk z) := (X₀.presheaf.germ ⊤ z trivial).hom.toAlgebra
  haveI := (isAffineOpen_top X₀).isLocalization_stalk ⟨z, trivial⟩
  exact algebraMap_mem_map_iff _ I a

theorem prime_le_of_specializes {x₀ y : X₀} (h : x₀ ⤳ y) :
    ((isAffineOpen_top X₀).primeIdealOf ⟨x₀, trivial⟩).asIdeal ≤
      ((isAffineOpen_top X₀).primeIdealOf ⟨y, trivial⟩).asIdeal := by
  have hU := isAffineOpen_top X₀
  have h1 := (hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff
    (x := hU.primeIdealOf ⟨x₀, trivial⟩) (y := hU.primeIdealOf ⟨y, trivial⟩)).1
    (by rw [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf]; exact h)
  exact (PrimeSpectrum.le_iff_specializes _ _).2 h1

theorem germ_mem_map_of_specializes {x₀ y : X₀} (h : x₀ ⤳ y) (I : Ideal Γ(X₀, ⊤))
    (a : Γ(X₀, ⊤))
    (ha : (X₀.presheaf.germ ⊤ y trivial).hom a ∈ I.map (X₀.presheaf.germ ⊤ y trivial).hom) :
    (X₀.presheaf.germ ⊤ x₀ trivial).hom a ∈ I.map (X₀.presheaf.germ ⊤ x₀ trivial).hom := by
  rw [mem_map_germ_iff] at ha ⊢
  obtain ⟨t, ht, hta⟩ := ha
  exact ⟨t, fun h' => ht (prime_le_of_specializes h h'), hta⟩


end AffineGerms

/-! ### A finiteness statement for monoid ideals -/

theorem exists_finset_cover_of_set {k Q : Type*} [Field k] [AddCommMonoid Q]
    [IsNoetherianRing (AddMonoidAlgebra k Q)] (E : Set Q) :
    ∃ E₀ : Finset Q, (E₀ : Set Q) ⊆ E ∧ ∀ q ∈ E, ∃ q₀ ∈ E₀, ∃ q', q = q₀ + q' := by
  classical
  let I : Ideal (AddMonoidAlgebra k Q) := Ideal.span (AddMonoidAlgebra.of' k Q '' E)
  have hfg : (Submodule.span (AddMonoidAlgebra k Q) (AddMonoidAlgebra.of' k Q '' E)).FG :=
    IsNoetherian.noetherian I
  obtain ⟨s', hs', hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨E₀, hE₀, rfl⟩ := Finset.subset_set_image_iff.1 hs'
  refine ⟨E₀, hE₀, fun q hq => ?_⟩
  by_contra hcon
  push Not at hcon
  have hmem : AddMonoidAlgebra.of' k Q q ∈ Submodule.span (AddMonoidAlgebra k Q)
      (↑(E₀.image (AddMonoidAlgebra.of' k Q)) : Set (AddMonoidAlgebra k Q)) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨q, hq, rfl⟩
  rw [Submodule.mem_span_finset] at hmem
  obtain ⟨g, -, hg⟩ := hmem
  have h2 : ∀ i ∈ E₀.image (AddMonoidAlgebra.of' k Q), (g i • i).coeff q = 0 := by
    intro i hi
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hi
    rw [smul_eq_mul, AddMonoidAlgebra.of'_apply]
    exact AddMonoidAlgebra.add_single_apply_of_not_exists_add _ _
      (fun ⟨d, hd⟩ => hcon q₀ hq₀ d (by rw [hd, add_comm]))
  have h3 : (∑ i ∈ E₀.image (AddMonoidAlgebra.of' k Q), (g i • i)).coeff q = 0 := by
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [Finsupp.finset_sum_apply]
    exact Finset.sum_eq_zero h2
  rw [hg] at h3
  simp [AddMonoidAlgebra.of'_apply] at h3

/-! ### Toroidal charts are locally of finite type -/

section Chart

variable {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V))

/-- The base chart morphism `V ⟶ 𝔸^r`. -/
noncomputable def baseChartMap :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
noncomputable abbrev affineSpaceToBase (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

theorem baseChartMap_comp : baseChartMap sB V u ≫ affineSpaceToBase r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap, affineSpaceToBase]
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

theorem locallyOfFiniteType_affineSpaceToBase :
    LocallyOfFiniteType (affineSpaceToBase.{u} (k := k) r) := by
  rw [affineSpaceToBase, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance


end Chart


section Restricted


theorem top_le_pre {X : Scheme.{u}} (U₀ : X.Opens) :
    (⊤ : U₀.toScheme.Opens) ≤ U₀.ι ⁻¹ᵁ U₀ := by
  intro p _
  exact p.2

theorem ideal_ofIdealTop_restr {X : Scheme.{u}} (U₀ : X.Opens) (J : Ideal Γ(X, U₀))
    (V'' : U₀.toScheme.affineOpens) (hle : V''.1 ≤ U₀.ι ⁻¹ᵁ U₀) :
    (ofIdealTop (J.map (U₀.ι.appLE U₀ ⊤ (top_le_pre U₀)).hom)).ideal V'' =
      J.map (U₀.ι.appLE U₀ V''.1 hle).hom := by
  rw [ofIdealTop_ideal, Ideal.map_map]
  congr 1
  have key : U₀.ι.appLE U₀ ⊤ (top_le_pre U₀) ≫
      U₀.toScheme.presheaf.map (homOfLE (le_top : V''.1 ≤ ⊤)).op =
      U₀.ι.appLE U₀ V''.1 hle := Scheme.Hom.appLE_map _ _ _
  rw [← key]
  rfl


/-- The isomorphism of stalks `𝒪_{X,x} ≅ 𝒪_{U₀,x}` for an open `U₀ ∋ x`. -/
noncomputable def stalkRestr {X : Scheme.{u}} (U₀ : X.Opens) (x : X) (hx : x ∈ U₀) :
    X.presheaf.stalk x →+* U₀.toScheme.presheaf.stalk ⟨x, hx⟩ :=
  (U₀.ι.stalkMap ⟨x, hx⟩).hom

theorem stalkRestr_germ_top {X : Scheme.{u}} (U₀ : X.Opens) (x : X) (hx : x ∈ U₀)
    (m : Γ(X, ⊤)) :
    stalkRestr U₀ x hx ((X.presheaf.germ ⊤ x trivial).hom m) =
      (U₀.toScheme.presheaf.germ ⊤ ⟨x, hx⟩ trivial).hom (U₀.ι.appTop m) :=
  Scheme.Hom.germ_stalkMap_apply U₀.ι ⊤ ⟨x, hx⟩ trivial m

theorem stalkRestr_germ_res {X : Scheme.{u}} (U₀ : X.Opens) (x : X) (hx : x ∈ U₀)
    (a : Γ(X, U₀)) :
    stalkRestr U₀ x hx ((X.presheaf.germ U₀ x hx).hom a) =
      (U₀.toScheme.presheaf.germ ⊤ ⟨x, hx⟩ trivial).hom
        ((U₀.ι.appLE U₀ ⊤ (top_le_pre U₀)).hom a) := by
  have h1 := Scheme.Hom.germ_stalkMap_apply U₀.ι U₀ ⟨x, hx⟩ hx a
  refine h1.trans ?_
  exact (TopCat.Presheaf.germ_res_apply U₀.toScheme.presheaf (homOfLE (top_le_pre U₀)) ⟨x, hx⟩
    trivial (U₀.ι.app U₀ a)).symm

theorem stalkRestr_bijective {X : Scheme.{u}} (U₀ : X.Opens) (x : X) (hx : x ∈ U₀) :
    Function.Bijective (stalkRestr U₀ x hx) := by
  haveI : IsIso (U₀.ι.stalkMap ⟨x, hx⟩) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap U₀.ι ⟨x, hx⟩
  exact ConcreteCategory.bijective_of_isIso (U₀.ι.stalkMap ⟨x, hx⟩)

theorem mem_of_map_mem {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S)
    (he : Function.Bijective e) (I : Ideal R) (z : R) (h : e z ∈ I.map e) : z ∈ I := by
  have : z ∈ (I.map e).comap e := h
  rwa [Ideal.comap_map_of_bijective e he] at this



end Restricted

/-! ### The monomials of a toroidal chart -/




end Helpers_lem_tzn1_or_monomial_chart_form
