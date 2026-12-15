module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_qt_strict_transform_component`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_strict_transform_component` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_strict_transform_component

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace




lemma ord_map_eq_of_bijective {R S : Type*} [CommRing R] [CommRing S] (e : R →+* S)
    (he : Function.Bijective e) (x : R) : Ring.ord S (e x) = Ring.ord R x := by
  letI : Algebra R S := e.toAlgebra
  have hsurj : Function.Surjective (algebraMap R S) := he.2
  have h1 : Module.length R (S ⧸ Ideal.span {e x}) = Module.length S (S ⧸ Ideal.span {e x}) :=
    Module.length_eq_of_surjective hsurj
  let f : R ≃ₗ[R] S := LinearEquiv.ofBijective (Algebra.linearMap R S) he
  have hf : ∀ r, f r = e r := fun r => rfl
  have hmap : Submodule.map (f : R →ₗ[R] S) (Ideal.span {x} : Ideal R) =
      Submodule.restrictScalars R (Ideal.span {e x} : Ideal S) := by
    ext y
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨z, ⟨a, rfl⟩, rfl⟩
      exact ⟨e a, by simp [hf]⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨a, rfl⟩ := he.2 s
      exact ⟨a * x, ⟨a, rfl⟩, by simp [hf]⟩
  let g := Submodule.Quotient.equiv (Ideal.span {x} : Ideal R)
    (Submodule.restrictScalars R (Ideal.span {e x} : Ideal S)) f hmap
  have h2 := g.length_eq
  have h3 := (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {e x} : Ideal S)).length_eq
  unfold Ring.ord
  rw [← h1, ← h3, ← h2]

lemma subset_closure_inter_of_isOpen {X : Type*} [TopologicalSpace X] {Z O : Set X}
    (hZ : IsPreirreducible Z) (hO : IsOpen O) (h : (Z ∩ O).Nonempty) : Z ⊆ closure (Z ∩ O) := by
  intro z hz
  rw [mem_closure_iff]
  intro N hN hzN
  obtain ⟨w, hw⟩ := hZ N O hN hO ⟨z, hz, hzN⟩ h
  exact ⟨w, hw.2.1, hw.1, hw.2.2⟩

lemma exists_maximal_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (ρ : X → Y) (hρ : Continuous ρ) (Ω : Set X) (hΩ : IsOpen Ω)
    (hemb : Topology.IsOpenEmbedding (fun x : Ω => ρ x.1))
    (B : Set X) (B' : Set Y) (hB' : IsClosed B') (hB : ρ ⁻¹' B' = B)
    (E : IrreducibleCloseds X)
    (hE : Maximal (fun W : IrreducibleCloseds X => (W : Set X) ⊆ B) E)
    (hEΩ : ((E : Set X) ∩ Ω).Nonempty) :
    ∃ E₀ : IrreducibleCloseds Y, Maximal (fun W : IrreducibleCloseds Y => (W : Set Y) ⊆ B') E₀ ∧
      (E₀ : Set Y) = closure (ρ '' ((E : Set X) ∩ Ω)) ∧
      ρ '' ((E : Set X) ∩ Ω) = (E₀ : Set Y) ∩ ρ '' Ω := by
  subst hB
  have hEO : IsIrreducible ((E : Set X) ∩ Ω) := by
    have h1 : IsPreirreducible (Subtype.val ⁻¹' (E : Set X) : Set Ω) :=
      E.isIrreducible.isPreirreducible.preimage hΩ.isOpenEmbedding_subtypeVal
    have h2 := h1.image _ continuous_subtype_val.continuousOn
    rw [Subtype.image_preimage_coe] at h2
    exact ⟨hEΩ, by simpa [Set.inter_comm] using h2⟩
  have hT : IsIrreducible (ρ '' ((E : Set X) ∩ Ω)) := hEO.image ρ hρ.continuousOn
  let E₀ : IrreducibleCloseds Y := ⟨closure (ρ '' ((E : Set X) ∩ Ω)), hT.closure, isClosed_closure⟩
  have hkey : ∀ x : X, x ∈ Ω → (ρ x ∈ closure (ρ '' ((E : Set X) ∩ Ω)) ↔ x ∈ (E : Set X)) := by
    intro x hx
    have hcl := hemb.isEmbedding.closure_eq_preimage_closure_image
      (Subtype.val ⁻¹' (E : Set X) : Set Ω)
    have himg : (fun x : Ω => ρ x.1) '' (Subtype.val ⁻¹' (E : Set X) : Set Ω) =
        ρ '' ((E : Set X) ∩ Ω) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz⟩, hzE, rfl⟩
        exact ⟨z, ⟨hzE, hz⟩, rfl⟩
      · rintro ⟨z, ⟨hzE, hz⟩, rfl⟩
        exact ⟨⟨z, hz⟩, hzE, rfl⟩
    rw [himg, (E.isClosed.preimage continuous_subtype_val).closure_eq] at hcl
    have := Set.ext_iff.1 hcl ⟨x, hx⟩
    simpa using this.symm
  refine ⟨E₀, ⟨?_, ?_⟩, rfl, ?_⟩
  · show closure (ρ '' ((E : Set X) ∩ Ω)) ⊆ B'
    refine closure_minimal ?_ hB'
    rintro _ ⟨x, hx, rfl⟩
    exact hE.1 hx.1
  · intro W hW hle
    have hle' : closure (ρ '' ((E : Set X) ∩ Ω)) ⊆ (W : Set Y) := hle
    have hW' : (W : Set Y) ⊆ B' := hW
    obtain ⟨x0, hx0E, hx0Ω⟩ := hEΩ
    have hx0W : ρ x0 ∈ (W : Set Y) := hle' (subset_closure ⟨x0, ⟨hx0E, hx0Ω⟩, rfl⟩)
    have hrange : (W ∩ Set.range (fun x : Ω => ρ x.1) : Set Y).Nonempty :=
      ⟨ρ x0, hx0W, ⟨x0, hx0Ω⟩, rfl⟩
    have hS : IsPreirreducible ((fun x : Ω => ρ x.1) ⁻¹' (W : Set Y)) :=
      W.isIrreducible.isPreirreducible.preimage hemb
    have hSne : ((fun x : Ω => ρ x.1) ⁻¹' (W : Set Y)).Nonempty := ⟨⟨x0, hx0Ω⟩, hx0W⟩
    have hS' : IsIrreducible (Subtype.val '' ((fun x : Ω => ρ x.1) ⁻¹' (W : Set Y))) :=
      ⟨hSne.image _, hS.image _ continuous_subtype_val.continuousOn⟩
    let W' : IrreducibleCloseds X :=
      ⟨closure (Subtype.val '' ((fun x : Ω => ρ x.1) ⁻¹' (W : Set Y))), hS'.closure,
        isClosed_closure⟩
    have hW'B : (W' : Set X) ⊆ ρ ⁻¹' B' := by
      refine closure_minimal ?_ (hB'.preimage hρ)
      rintro _ ⟨s, hs, rfl⟩
      exact hW' hs
    have hEW' : (E : Set X) ⊆ (W' : Set X) := by
      refine (subset_closure_inter_of_isOpen E.isIrreducible.isPreirreducible hΩ
        ⟨x0, hx0E, hx0Ω⟩).trans ?_
      refine closure_mono ?_
      rintro x ⟨hxE, hxΩ⟩
      exact ⟨⟨x, hxΩ⟩, hle' (subset_closure ⟨x, ⟨hxE, hxΩ⟩, rfl⟩), rfl⟩
    have hW'E : (W' : Set X) ⊆ (E : Set X) := hE.2 (y := W') hW'B hEW'
    show (W : Set Y) ⊆ closure (ρ '' ((E : Set X) ∩ Ω))
    refine (subset_closure_inter_of_isOpen W.isIrreducible.isPreirreducible hemb.isOpen_range
      hrange).trans (closure_minimal ?_ isClosed_closure)
    rintro _ ⟨hyW, ⟨x, hx⟩, rfl⟩
    have hxE : x ∈ (E : Set X) := hW'E (subset_closure ⟨⟨x, hx⟩, hyW, rfl⟩)
    exact subset_closure ⟨x, ⟨hxE, hx⟩, rfl⟩
  · ext y
    constructor
    · rintro hy
      obtain ⟨x, ⟨hxE, hxΩ⟩, rfl⟩ := hy
      exact ⟨subset_closure ⟨x, ⟨hxE, hxΩ⟩, rfl⟩, x, hxΩ, rfl⟩
    · rintro ⟨hy, x, hxΩ, rfl⟩
      exact ⟨x, ⟨(hkey x hxΩ).1 hy, hxΩ⟩, rfl⟩

lemma of'_add {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q] (p q : Q) :
    AddMonoidAlgebra.of' k Q (p + q) = AddMonoidAlgebra.of' k Q p * AddMonoidAlgebra.of' k Q q := by
  simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]




lemma lift_of_aux {P P' : Type*} [AddCommMonoid P] [AddCommMonoid P'] [IsCancelAdd P']
    (f : P →+ P') (m : P) :
    Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)
      (Algebra.GrothendieckAddGroup.of m) = Algebra.GrothendieckAddGroup.of (f m) := by
  have h := Equiv.symm_apply_apply (Algebra.GrothendieckAddGroup.lift (M := P)
    (G := Algebra.GrothendieckAddGroup P')) ((Algebra.GrothendieckAddGroup.of (M := P')).comp f)
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  have := congrArg (fun g : P →+ _ => g m) h
  simp only [AddMonoidHom.comp_apply] at this
  exact this


/-- If `Spec φ` is an open immersion on an open set `Ω` containing `p`, then `φ` induces an
isomorphism of local rings at `p`. -/
lemma bijective_localRingHom_of_isOpenImmersion {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (Ω : (Spec S).Opens) (hΩ : IsOpenImmersion (Ω.ι ≫ Spec.map φ)) (p : PrimeSpectrum S)
    (hp : p ∈ Ω) :
    Function.Bijective
      (Localization.localRingHom (PrimeSpectrum.comap φ.hom p).asIdeal p.asIdeal φ.hom rfl) := by
  let x : Ω.toScheme := ⟨(p : Spec S), hp⟩
  have h1 : IsIso ((Ω.ι ≫ Spec.map φ).stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.1 hΩ).2 x
  have h4 : IsIso (Ω.ι.stalkMap x) := (IsOpenImmersion.iff_isIso_stalkMap.1 inferInstance).2 x
  have h1' : IsIso ((Spec.map φ).stalkMap (Ω.ι x) ≫ Ω.ι.stalkMap x) := by
    rw [← Scheme.Hom.stalkMap_comp]; exact h1
  have h2 : IsIso ((Spec.map φ).stalkMap (p : Spec S)) :=
    IsIso.of_isIso_comp_right ((Spec.map φ).stalkMap (Ω.ι x)) (Ω.ι.stalkMap x)
  have h3 := Scheme.localRingHom_comp_stalkIso φ p
  rw [← h3] at h2
  let ψ := CommRingCat.ofHom
    (Localization.localRingHom (PrimeSpectrum.comap φ.hom p).asIdeal p.asIdeal φ.hom rfl)
  have h2' : IsIso ((Spec.stalkIso R (PrimeSpectrum.comap φ.hom p)).hom ≫ ψ ≫
      (Spec.stalkIso S p).inv) := h2
  have h5 : IsIso (ψ ≫ (Spec.stalkIso S p).inv) :=
    IsIso.of_isIso_comp_left (Spec.stalkIso R (PrimeSpectrum.comap φ.hom p)).hom _
  have h6 : IsIso ψ := IsIso.of_isIso_comp_right _ (Spec.stalkIso S p).inv
  exact (ConcreteCategory.isIso_iff_bijective ψ).1 h6

end Helpers_lem_tzn1_qt_strict_transform_component
