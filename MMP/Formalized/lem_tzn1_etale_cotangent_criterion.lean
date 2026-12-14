module

public import Mathlib
public import MMP.Attr

/-!
# The cotangent criterion for étaleness at a point

Let `S` be a scheme, `X` and `Y` smooth `S`-schemes, `h : X ⟶ Y` a morphism over `S` and
`x ∈ X` with image `y = h x`. If the induced map of relative cotangent spaces
`Ω_{Y/S,y} ⊗ κ(x) → Ω_{X/S,x} ⊗ κ(x)` is an isomorphism, then `h` is étale on an open
neighbourhood of `x`. This is the inverse function theorem for étale morphisms.

## Main results

* `exists_etale_of_bijective_cotangent`: the cotangent criterion for étaleness at a point.

## Implementation notes

The stalk `Ω_{X/S,x}` is the module of Kähler differentials `Ω[𝒪_{X,x}⁄𝒪_{S,s}]` of the
stalks, `s` the image of `x` in `S`, with `𝒪_{X,x}` an `𝒪_{S,s}`-algebra through
`𝒪_{S,s} → 𝒪_{Y,y} → 𝒪_{X,x}`. The pullback `h^*` is
`KaehlerDifferential.mapBaseChange : 𝒪_{X,x} ⊗[𝒪_{Y,y}] Ω[𝒪_{Y,y}⁄𝒪_{S,s}] → Ω[𝒪_{X,x}⁄𝒪_{S,s}]`,
and its base change to `κ(x)` is the map of cotangent spaces, since
`κ(x) ⊗[𝒪_{X,x}] (𝒪_{X,x} ⊗[𝒪_{Y,y}] Ω_{Y/S,y}) = κ(x) ⊗[𝒪_{Y,y}] Ω_{Y/S,y}`.
"Étale at `x`" is stated as the existence of an open `U ∋ x` with `U.ι ≫ h` étale.

The proof first shows, for local rings, that bijectivity of the base change of
`mapBaseChange` to the residue field makes the ring map formally étale (Nakayama, the
Jacobi–Zariski sequence), and then spreads formal étaleness of a stalk map of a morphism
locally of finite presentation to an open neighbourhood.

## References

* [Stacks Project, Tag 02GU, Tag 054L, Tag 02GW]
-/

open CategoryTheory AlgebraicGeometry TensorProduct KaehlerDifferential

namespace MMP

universe u

/-- Formal étaleness of ring homomorphisms is invariant under isomorphisms. -/
private theorem ringHom_formallyEtale_respectsIso :
    RingHom.RespectsIso @RingHom.FormallyEtale := by
  refine RingHom.StableUnderComposition.respectsIso
    (fun {R S T} _ _ _ f g hf hg => hf.comp hg) ?_
  intro R S _ _ e
  letI := e.toRingHom.toAlgebra
  have : Algebra.FormallyEtale R S := Algebra.FormallyEtale.of_equiv (A := R)
    ({ e with commutes' := fun _ => rfl } : R ≃ₐ[R] S)
  exact this

/-- Over a local ring `B` with formally smooth `R → B`, if the base change to the residue field
of `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` is bijective, then `A → B` is formally étale. -/
private theorem formallyEtale_of_bijective_baseChange_residueField
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
    [Algebra R B] [IsScalarTower R A B] [IsLocalRing B]
    [Algebra.FormallySmooth R B] [Module.Finite A Ω[A⁄R]] [Module.Finite B Ω[B⁄R]]
    (h : Function.Bijective
      ((KaehlerDifferential.mapBaseChange R A B).baseChange (IsLocalRing.ResidueField B))) :
    Algebra.FormallyEtale A B := by
  set φ := KaehlerDifferential.mapBaseChange R A B with hφ
  have hsurj : Function.Surjective φ := by
    let π := (LinearMap.range φ).mkQ
    have hex : Function.Exact φ π := by
      intro y; simp [π, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hπ : Function.Surjective π := Submodule.mkQ_surjective _
    have h2 := lTensor_exact (IsLocalRing.ResidueField B) hex hπ
    have hC : Subsingleton (TensorProduct B (IsLocalRing.ResidueField B)
        (Ω[B⁄R] ⧸ LinearMap.range φ)) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨a', rfl⟩ := (LinearMap.lTensor_surjective (IsLocalRing.ResidueField B) hπ) a
      obtain ⟨b', rfl⟩ := (LinearMap.lTensor_surjective (IsLocalRing.ResidueField B) hπ) b
      have ha := (h2 a').2 (by
        obtain ⟨c, hc⟩ := h.2 a'
        exact ⟨c, by simpa [LinearMap.baseChange_eq_ltensor] using hc⟩)
      have hb := (h2 b').2 (by
        obtain ⟨c, hc⟩ := h.2 b'
        exact ⟨c, by simpa [LinearMap.baseChange_eq_ltensor] using hc⟩)
      rw [ha, hb]
    have : Subsingleton (Ω[B⁄R] ⧸ LinearMap.range φ) :=
      IsLocalRing.subsingleton_tensorProduct.1 hC
    intro y
    have := Subsingleton.elim (Submodule.Quotient.mk (p := LinearMap.range φ) y) 0
    simpa [Submodule.Quotient.mk_eq_zero] using this
  have hinj : Function.Injective φ := by
    haveI : Module.Projective B Ω[B⁄R] := Algebra.FormallySmooth.projective_kaehlerDifferential
    haveI : Module.Free B Ω[B⁄R] := Module.free_of_flat_of_isLocalRing
    obtain ⟨l, hl⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective φ).2
      (by simpa [LinearMap.baseChange_eq_ltensor] using h.1)
    intro a b hab
    have := congrArg l hab
    simpa [← LinearMap.comp_apply, hl] using this
  have hΩ : Subsingleton Ω[B⁄A] := by
    refine ⟨fun a b => ?_⟩
    have : ∀ a : Ω[B⁄A], a = 0 := by
      intro a
      obtain ⟨a', rfl⟩ := KaehlerDifferential.map_surjective R A B a
      obtain ⟨p, rfl⟩ := hsurj a'
      exact (KaehlerDifferential.exact_mapBaseChange_map R A B _).2 ⟨p, rfl⟩
    rw [this a, this b]
  have hH : Subsingleton (Algebra.H1Cotangent A B) := by
    haveI : Subsingleton (Algebra.H1Cotangent R B) :=
      ((Algebra.formallySmooth_iff R B).1 inferInstance).2
    refine ⟨fun a b => ?_⟩
    have key : ∀ y : Algebra.H1Cotangent A B, y = 0 := by
      intro y
      have h0 : Algebra.H1Cotangent.δ R A B y = 0 := by
        apply hinj
        have := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B
          (Algebra.H1Cotangent.δ R A B y)).2 ⟨y, rfl⟩
        simpa using this
      obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R A B y).1 h0
      rw [Subsingleton.elim z 0]; simp
    rw [key a, key b]
  exact (Algebra.formallyEtale_iff A B).2 ⟨hΩ, hH⟩

private theorem etale_stableUnderCompositionWithLocalizationAwaySource :
    RingHom.StableUnderCompositionWithLocalizationAwaySource
      (fun {R S} [CommRing R] [CommRing S] (f : R →+* S) => RingHom.Etale f) :=
  (RingHom.Etale.stableUnderComposition.stableUnderCompositionWithLocalizationAway
    (RingHom.Etale.propertyIsLocal.HoldsForLocalizationAway
      RingHom.Etale.containsIdentities)).1

/-- A morphism `f` over `g`, with `g` locally of finite type and `f ≫ g` locally of finite
presentation, whose stalk map at `x` is formally étale is étale on an open neighbourhood
of `x`. -/
private theorem exists_etale_of_formallyEtale_stalkMap {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ S) [LocallyOfFiniteType g] [LocallyOfFinitePresentation (f ≫ g)] (x : X)
    (H : (f.stalkMap x).hom.FormallyEtale) :
    ∃ W : X.Opens, x ∈ W ∧ Etale (W.ι ≫ f) := by
  obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hxW₀, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (f x))) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW₀⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show f x ∈ g ⁻¹ᵁ W₀ from hxW₀)
      (W₀.2.preimage g.continuous)
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  replace hW₀ : IsAffineOpen W₀ := hW₀
  replace hU : IsAffineOpen U := hU
  replace hV : IsAffineOpen V := hV
  have hFP : (f.appLE U V hVU).hom.FinitePresentation := by
    have h1 := (f ≫ g).finitePresentation_appLE hW₀ hV
      (fun v hv => hUW₀ (hVU hv))
    have h2 : (g.appLE W₀ U hUW₀).hom.FiniteType := g.finiteType_appLE hW₀ hU hUW₀
    rw [← Scheme.Hom.appLE_comp_appLE f g W₀ U V hUW₀ hVU, CommRingCat.hom_comp] at h1
    exact RingHom.FinitePresentation.of_comp_finiteType _ h1 h2
  have := hFP
  algebraize [(f.appLE U V hVU).hom]
  let p := (hU.primeIdealOf ⟨f x, hVU hxV⟩).asIdeal
  let q := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  have : q.LiesOver p :=
    ⟨congr($(IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hxV).1).symm⟩
  let := Localization.AtPrime.algebraOfLiesOver p q
  have h1 : Algebra.FormallyEtale (Localization.AtPrime p) (Localization.AtPrime q) := by
    rw [← RingHom.formallyEtale_algebraMap]
    exact (ringHom_formallyEtale_respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso f U hU V hV hVU hxV)).1 H
  have h2 : Algebra.IsEtaleAt Γ(Y, U) q := Algebra.FormallyEtale.comp _ (Localization.AtPrime p) _
  obtain ⟨r, hrq, hr⟩ := Algebra.exists_etale_of_isEtaleAt (R := Γ(Y, U)) q
  have hrx : x ∈ X.basicOpen r := by
    change r ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal at hrq
    rw [← PrimeSpectrum.mem_basicOpen, ← hV.fromSpec_preimage_basicOpen] at hrq
    have h4 : hV.fromSpec (hV.primeIdealOf ⟨x, hxV⟩) ∈ X.basicOpen r := hrq
    rwa [IsAffineOpen.fromSpec_primeIdealOf] at h4
  have hW : IsAffineOpen (X.basicOpen r) := hV.basicOpen r
  haveI : IsAffine (X.basicOpen r) := hW
  have he1 : X.basicOpen r ≤ f ⁻¹ᵁ U := (X.basicOpen_le r).trans hVU
  have hET : RingHom.Etale (f.appLE U (X.basicOpen r) he1).hom := by
    have := hV.isLocalization_basicOpen r
    rw [← RingHom.etale_algebraMap] at hr
    convert
      RingHom.Etale.respectsIso.1 _
        (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).toRingEquiv hr
    ext y
    dsimp
    simp only [IsScalarTower.algebraMap_apply Γ(Y, U) Γ(X, V) (Localization _),
      IsLocalization.map_eq]
    erw [AlgEquiv.commutes]
    have := congr(($(Scheme.Hom.appLE_map f hVU (homOfLE (X.basicOpen_le r)).op)).hom y)
    exact this.symm
  refine ⟨X.basicOpen r, hrx, ?_⟩
  refine (HasRingHomProperty.iff_exists_appLE (P := @Etale) (Q := @RingHom.Etale)
    etale_stableUnderCompositionWithLocalizationAwaySource).2 ?_
  intro z
  have he : (⊤ : (X.basicOpen r).toScheme.Opens) ≤ ((X.basicOpen r).ι ≫ f) ⁻¹ᵁ U := by
    intro w _
    exact he1 w.2
  refine ⟨⟨U, hU⟩, ⟨⊤, isAffineOpen_top _⟩, trivial, he, ?_⟩
  have e2 : (⊤ : (X.basicOpen r).toScheme.Opens) ≤ (X.basicOpen r).ι ⁻¹ᵁ (X.basicOpen r) := by
    intro w _
    exact w.2
  have hcomp := Scheme.Hom.appLE_comp_appLE (X.basicOpen r).ι f U (X.basicOpen r) ⊤ he1 e2
  show RingHom.Etale ((Scheme.Hom.appLE ((X.basicOpen r).ι ≫ f) U ⊤ he).hom)
  rw [← hcomp, CommRingCat.hom_comp]
  have hiso : RingHom.Etale (Scheme.Hom.appLE (X.basicOpen r).ι (X.basicOpen r) ⊤ e2).hom :=
    RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.Hom.appLE (X.basicOpen r).ι (X.basicOpen r) ⊤ e2))
  exact RingHom.Etale.stableUnderComposition _ _ hET hiso

/-- **Cotangent criterion for étaleness.** Let `X` and `Y` be smooth over `S` and `h : X ⟶ Y`
a morphism over `S`. If at `x ∈ X` the map of relative cotangent spaces
`κ(x) ⊗ (𝒪_{X,x} ⊗ Ω_{Y/S,h x}) → κ(x) ⊗ Ω_{X/S,x}` is bijective, then `h` is étale on an open
neighbourhood of `x`. -/
@[mmp "lem_tzn1_etale_cotangent_criterion"]
public theorem exists_etale_of_bijective_cotangent {X Y S : Scheme.{u}} (fX : X ⟶ S)
    (fY : Y ⟶ S) [Smooth fX] [Smooth fY] (h : X ⟶ Y) (hh : h ≫ fY = fX) (x : X) :
    letI := (fY.stalkMap (h x)).hom.toAlgebra
    letI := (h.stalkMap x).hom.toAlgebra
    letI := (fY.stalkMap (h x) ≫ h.stalkMap x).hom.toAlgebra
    letI := (X.residue x).hom.toAlgebra
    haveI : IsScalarTower (S.presheaf.stalk (fY (h x))) (Y.presheaf.stalk (h x))
        (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq' rfl
    Function.Bijective ((KaehlerDifferential.mapBaseChange (S.presheaf.stalk (fY (h x)))
        (Y.presheaf.stalk (h x)) (X.presheaf.stalk x)).baseChange (X.residueField x)) →
    ∃ U : X.Opens, x ∈ U ∧ Etale (U.ι ≫ h) := by
  subst hh
  intro hbij
  letI algRA := (fY.stalkMap (h x)).hom.toAlgebra
  letI algAB := (h.stalkMap x).hom.toAlgebra
  letI algRB := (fY.stalkMap (h x) ≫ h.stalkMap x).hom.toAlgebra
  haveI : IsScalarTower (S.presheaf.stalk (fY (h x))) (Y.presheaf.stalk (h x))
      (X.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq' rfl
  have hFS : Algebra.FormallySmooth (S.presheaf.stalk (fY (h x))) (X.presheaf.stalk x) := by
    have : x ∈ (h ≫ fY).smoothLocus := by
      rw [Scheme.Hom.smoothLocus_eq_top]; trivial
    have h3 := Scheme.Hom.mem_smoothLocus.1 this
    rw [Scheme.Hom.stalkMap_comp] at h3
    exact h3
  have hA : Algebra.EssFiniteType (S.presheaf.stalk (fY (h x))) (Y.presheaf.stalk (h x)) :=
    LocallyOfFiniteType.stalkMap fY (h x)
  have hB : Algebra.EssFiniteType (S.presheaf.stalk (fY (h x))) (X.presheaf.stalk x) := by
    have h3 := LocallyOfFiniteType.stalkMap (h ≫ fY) x
    rw [Scheme.Hom.stalkMap_comp] at h3
    exact h3
  haveI : Module.Finite (Y.presheaf.stalk (h x)) Ω[(Y.presheaf.stalk (h x))⁄(S.presheaf.stalk (fY (h x)))] :=
    KaehlerDifferential.finite _ _
  haveI : Module.Finite (X.presheaf.stalk x) Ω[(X.presheaf.stalk x)⁄(S.presheaf.stalk (fY (h x)))] :=
    KaehlerDifferential.finite _ _
  have hFE : Algebra.FormallyEtale (Y.presheaf.stalk (h x)) (X.presheaf.stalk x) :=
    formallyEtale_of_bijective_baseChange_residueField (R := S.presheaf.stalk (fY (h x))) hbij
  haveI : LocallyOfFiniteType fY := inferInstance
  haveI : LocallyOfFinitePresentation (h ≫ fY) := inferInstance
  exact exists_etale_of_formallyEtale_stalkMap h fY x hFE

end MMP
