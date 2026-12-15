module
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafRestrictOpen
public import StacksFrontier.AlgebraicGeometry.IdealSheafSequence.Basic

/-!
# Restricting a divisor which is Cartier near a prime divisor

Let `X` be a quasi-compact, locally Noetherian normal scheme, `S` a prime divisor of `X` with its
reduced structure and `i : S ⟶ X` the closed immersion, and let `D` be a divisor on `X` whose
restriction to an open subscheme `O ⊇ S` is a Cartier divisor on `O`. Then the inclusion
`𝒪_X(D - S) ⊆ 𝒪_X(D)` and the restriction map `𝒪_X(D) ⟶ i_* i^* 𝒪_X(D)` form a short exact sequence
of `𝒪_X`-modules `0 ⟶ 𝒪_X(D - S) ⟶ 𝒪_X(D) ⟶ i_* i^* 𝒪_X(D) ⟶ 0`.

Exactness is local on `X`. Away from `S` the inclusion `𝒪_X(D - S) ⊆ 𝒪_X(D)` is an equality and
`i_* i^* 𝒪_X(D)` vanishes. On an open `V ⊆ O` where `D` has a local equation `g`,
`𝒪_X(D)|_V = g⁻¹ 𝒪_V` and `𝒪_X(D - S)|_V = g⁻¹ 𝓘_S`, with `𝓘_S` the ideal sheaf of `S`, since on a
normal scheme a rational function which is regular at every point of codimension one is regular; so
on `V`, `0 ⟶ 𝒪_X(D - S) ⟶ 𝒪_X(D) ⟶ i_* i^* 𝒪_X(D) ⟶ 0` is `g⁻¹` times
`0 ⟶ 𝓘_S ⟶ 𝒪_V ⟶ i_* 𝒪_S ⟶ 0`, which is exact.

## Main results

* `exists_restrictionSequence_shortExact`: for `D` Cartier near `S`,
  `0 ⟶ 𝒪_X(D - S) ⟶ 𝒪_X(D) ⟶ i_* i^* 𝒪_X(D) ⟶ 0` is short exact.

## Implementation notes

The reduced structure on `S` is the integral closed subscheme `S.idealSheaf.subscheme`, with
closed immersion `S.idealSheaf.subschemeι`. The restriction map `𝒪_X(D) ⟶ i_* i^* 𝒪_X(D)` is the
unit at `𝒪_X(D)` of the adjunction `i^* ⊣ i_*`
(`AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction`), and the inclusion
`𝒪_X(D - S) ⊆ 𝒪_X(D)` is `divisorialSheafInclusion` for `D - S ≤ D`, where `S` is identified with
the divisor `Finsupp.single S 1`. The hypothesis on `D` is `Divisor.IsCartier (D.restrictOpen O)`.
`exists_restrictionSequence_shortExact` asserts both that the composite
`𝒪_X(D - S) ⟶ 𝒪_X(D) ⟶ i_* i^* 𝒪_X(D)` vanishes and that the short complex
`𝒪_X(D - S) ⟶ 𝒪_X(D) ⟶ i_* i^* 𝒪_X(D)` is short exact.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §6.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.Divisor

/-- **Locality of `i_* i^*`.** If `φ : P ⟶ Q` becomes an isomorphism after restriction to an open
`V` of `X`, then `i_* i^* φ` is bijective on sections over every open `W ≤ V`. -/
private theorem isIso_pushforward_pullback_app_of_isIso_restrict {X S : Scheme.{u}} (i : S ⟶ X)
    {P Q : X.Modules} (φ : P ⟶ Q) (V : X.Opens)
    (hφ : IsIso ((Scheme.Modules.restrictFunctor V.ι).map φ)) (W : X.Opens) (hW : W ≤ V) :
    IsIso (Scheme.Modules.Hom.app
      ((Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map φ)) W) := by
  let SV : S.Opens := i ⁻¹ᵁ V
  let iV : SV.toScheme ⟶ V.toScheme := i ∣_ V
  have hsq : SV.ι ≫ i = iV ≫ V.ι := by simp [iV, SV]
  have h1 : IsIso ((Scheme.Modules.pullback V.ι).map φ) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback V.ι) φ).1 hφ
  have h2 : IsIso ((Scheme.Modules.pullback iV).map ((Scheme.Modules.pullback V.ι).map φ)) :=
    Functor.map_isIso _ _
  have e : (Scheme.Modules.pullback i ⋙ Scheme.Modules.pullback SV.ι) ≅
      (Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.pullback iV) :=
    Scheme.Modules.pullbackComp SV.ι i ≪≫ Scheme.Modules.pullbackCongr hsq ≪≫
      (Scheme.Modules.pullbackComp iV V.ι).symm
  have h3 : IsIso ((Scheme.Modules.pullback SV.ι).map ((Scheme.Modules.pullback i).map φ)) :=
    (NatIso.isIso_map_iff e φ).2 h2
  have h4 : IsIso ((Scheme.Modules.restrictFunctor SV.ι).map ((Scheme.Modules.pullback i).map φ)) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback SV.ι) _).2 h3
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app] at h4
  have h5 := h4 (SV.ι ⁻¹ᵁ (i ⁻¹ᵁ W))
  have hW' : SV.ι ''ᵁ (SV.ι ⁻¹ᵁ (i ⁻¹ᵁ W)) = i ⁻¹ᵁ W := by
    apply le_antisymm
    · rintro s ⟨t, ht, rfl⟩
      exact ht
    · intro s hs
      have hsV : s ∈ SV := hW (show i s ∈ W from hs)
      exact ⟨⟨s, hsV⟩, hs, rfl⟩
  have key : ∀ (F : (Scheme.Modules.pullback i).obj P ⟶ (Scheme.Modules.pullback i).obj Q)
      (U1 U2 : S.Opens), U1 = U2 → IsIso (Scheme.Modules.Hom.app F U1) →
      IsIso (Scheme.Modules.Hom.app F U2) := by
    intro F U1 U2 h h'; subst h; exact h'
  exact key _ _ _ hW' h5

/-- A regular function on `W` whose pull-back to the reduced prime divisor `S` vanishes is a
section of `𝒪_X(-S)` over `W`. -/
private theorem isDivisorialSection_neg_single_of_app_eq_zero {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (S : PrimeDivisor X) {W : X.Opens} (r : Γ(X, W))
    (hr : S.idealSheaf.subschemeι.app W r = 0) :
    Divisor.IsDivisorialSection (-(Finsupp.single S (1 : ℤ))) W
      ((toRationalFunctionsPresheaf X).app (Opposite.op W) r) := by
  classical
  haveI := S.integral
  intro E hE
  by_cases hES : E = S
  · subst hES
    have h := E.genericPoint_mem_of_nonempty hE
    have hmax : X.presheaf.germ W _ h r ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk E.genericPoint) := by
      by_contra hmem
      have hu : IsUnit (X.presheaf.germ W _ h r) := by
        simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hmem
      have hb : E.genericPoint ∈ X.basicOpen r := (Scheme.mem_basicOpen X r _ h).2 hu
      have hbot : E.idealSheaf.subschemeι ⁻¹ᵁ X.basicOpen r = ⊥ := by
        rw [Scheme.preimage_basicOpen, basicOpen_eq_bot_iff]
        exact hr
      obtain ⟨d, hd⟩ : E.genericPoint ∈ Set.range E.idealSheaf.subschemeι := by
        rw [Scheme.IdealSheafData.range_subschemeι]
        rw [show E.idealSheaf.support = (E.support : Set X) from rfl,
          AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact subset_closure rfl
      have hd' : d ∈ E.idealSheaf.subschemeι ⁻¹ᵁ X.basicOpen r := by
        change E.idealSheaf.subschemeι d ∈ X.basicOpen r
        rwa [hd]
      rw [hbot] at hd'
      exact hd'
    have hc : -DivisorWithCoeffs.coeff (-(Finsupp.single E (1 : ℤ))) E = 1 := by
      simp [DivisorWithCoeffs.coeff_apply]
    rw [hc]
    have hgerm := TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf h
      E.specializes_genericPoint r
    erw [toRationalFunctionsPresheaf_app_apply, ← hgerm]
    exact E.ordGE_one_toComponent hmax
  · have hc : -DivisorWithCoeffs.coeff (-(Finsupp.single S (1 : ℤ))) E = 0 := by
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hES]
    rw [hc]
    have := isDivisorialSection_algebraMap (le_refl (0 : Divisor X)) r E hE
    rw [DivisorWithCoeffs.coeff_apply] at this
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero] at this
    exact this

/-- A regular function killed by the unit of `i^* ⊣ i_*` at the structure sheaf has vanishing
pull-back `i^♯`. -/
private theorem unit_app_unit_app_eq_zero {X S : Scheme.{u}} (i : S ⟶ X) {W : X.Opens}
    (r : Γ(X, W))
    (hr : (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (SheafOfModules.unit X.ringCatSheaf)) W) r = 0) : i.app W r = 0 := by
  have h : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (SheafOfModules.unit X.ringCatSheaf) ≫ (Scheme.Modules.pushforward i).map
          (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i)) :
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
          (Scheme.Modules.pushforward i).obj (SheafOfModules.unit S.ringCatSheaf)) =
      SheafOfModules.unitToPushforwardObjUnit (Scheme.Hom.toRingCatSheafHom i) := by
    have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (Scheme.Hom.toRingCatSheafHom i)
    rw [Adjunction.homEquiv_unit] at h
    exact h
  have h2 := congrArg (fun g : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit S.ringCatSheaf) =>
    (Scheme.Modules.Hom.app g W)
      (show Γ((SheafOfModules.unit X.ringCatSheaf : X.Modules), W) from r)) h
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    ConcreteCategory.comp_apply, hr, map_zero] at h2
  exact h2.symm

/-- A section of `𝒪_X(0)` killed by the unit `𝒪_X(0) ⟶ i_* i^* 𝒪_X(0)` of the prime divisor `S`
is a section of `𝒪_X(-S)`. -/
private theorem isDivisorialSection_neg_single_of_unit_app_eq_zero {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (S : PrimeDivisor X) {W : X.Opens}
    (z : Γ((0 : Divisor X).divisorialSheaf, W))
    (hz : (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
      S.idealSheaf.subschemeι).unit.app (0 : Divisor X).divisorialSheaf) W) z = 0) :
    Divisor.IsDivisorialSection (-(Finsupp.single S (1 : ℤ))) W
      (show (0 : Divisor X).divisorialSubmodule W from z).1 := by
  set ε := (divisorialSheafZeroIso (X := X))
  set r : Γ(X, W) := (Scheme.Modules.Hom.app ε.hom W) z with hr
  have nat := congrArg (fun g => (Scheme.Modules.Hom.app g W) z)
    ((Scheme.Modules.pullbackPushforwardAdjunction S.idealSheaf.subschemeι).unit.naturality ε.hom)
  simp only [Functor.id_map, Functor.comp_map] at nat
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, hz, Scheme.Modules.pushforward_map_app, map_zero] at nat
  have h0 := unit_app_unit_app_eq_zero S.idealSheaf.subschemeι r nat
  have hφ : z = (Scheme.Modules.Hom.app (structureSheafToDivisorialSheaf
      (le_refl (0 : Divisor X))) W) r :=
    (congrArg (fun g => (Scheme.Modules.Hom.app g W) z) ε.hom_inv_id).symm
  have hφ1 : (show (0 : Divisor X).divisorialSubmodule W from z).1 =
      (toRationalFunctionsPresheaf X).app (Opposite.op W) r := by
    rw [← coe_structureSheafToDivisorialSheaf_app (le_refl (0 : Divisor X)) W r]
    exact congrArg Subtype.val hφ
  rw [hφ1]
  exact isDivisorialSection_neg_single_of_app_eq_zero S r h0

/-- Sections of a sheaf of modules over the empty open coincide. -/
private theorem sections_bot_subsingleton {S : Scheme.{u}} (N : S.Modules)
    (a b : Γ(N, (⊥ : S.Opens))) : a = b :=
  TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf S.ringCatSheaf).obj N)
    (fun _ : Empty => (⊥ : S.Opens)) ⊥ (fun e => e.elim) (by simp) a b (fun e => e.elim)

/-- Two morphisms of `𝒪_X`-modules which agree on sections over the members of an open cover
(and the opens contained in them) are equal. -/
private theorem hom_ext_of_isOpenCover {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens)
    (hU : (⊤ : X.Opens) ≤ iSup U) {A C : X.Modules} (h₁ h₂ : A ⟶ C)
    (H : ∀ (k : ι) (W : X.Opens), W ≤ U k → ∀ z : Γ(A, W),
      (Scheme.Modules.Hom.app h₁ W) z = (Scheme.Modules.Hom.app h₂ W) z) : h₁ = h₂ := by
  refine Scheme.Modules.hom_ext _ _ fun V => ?_
  ext z
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf X.ringCatSheaf).obj C)
    (fun k => U k ⊓ V) V (fun k => homOfLE inf_le_right) (fun x hx => ?_) _ _ fun k => ?_
  · obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1
      (hU (show x ∈ (⊤ : X.Opens) from trivial))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨k, ⟨hk, hx⟩⟩
  · have e₁ := PresheafOfModules.naturality_apply h₁.val (homOfLE (inf_le_right : U k ⊓ V ≤ V)).op z
    have e₂ := PresheafOfModules.naturality_apply h₂.val (homOfLE (inf_le_right : U k ⊓ V ≤ V)).op z
    refine e₁.symm.trans (Eq.trans ?_ e₂)
    exact H k (U k ⊓ V) inf_le_left _

/-- A morphism of `𝒪_X`-modules which lifts sections locally is an epimorphism. -/
private theorem epi_of_local_lifts {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (H : ∀ (W : X.Opens) (s : Γ(N, W)) (x : X), x ∈ W → ∃ (W' : X.Opens) (hW' : W' ≤ W),
      x ∈ W' ∧ ∃ z : Γ(M, W'), (Scheme.Modules.Hom.app φ W') z =
        N.val.map (homOfLE hW').op s) : Epi φ := by
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((SheafOfModules.toSheaf X.ringCatSheaf).map φ).hom := by
    refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun W s x hx => ?_
    obtain ⟨W', hW', hxW', z, hz⟩ := H W s x hx
    exact ⟨W', hW', ⟨z, hz⟩, hxW'⟩
  exact (SheafOfModules.toSheaf X.ringCatSheaf).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- Naturality of the unit of `i^* ⊣ i_*`, on sections. -/
private theorem unit_naturality_app {X S : Scheme.{u}} (i : S ⟶ X) {P Q : X.Modules} (f : P ⟶ Q)
    (W : X.Opens) (z : Γ(P, W)) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map f)) W)
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app P) W) z) =
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app Q) W)
      ((Scheme.Modules.Hom.app f W) z) := by
  have nat := congrArg (fun g => (Scheme.Modules.Hom.app g W) z)
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.naturality f)
  simp only [Functor.id_map, Functor.comp_map] at nat
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at nat
  exact nat.symm

/-- If a morphism of modules is an isomorphism on sections over `W`, its map on sections over `W`
is injective. -/
private theorem injective_app_of_isIso {X : Scheme.{u}} {P Q : X.Modules} (f : P ⟶ Q) (W : X.Opens)
    (h : IsIso (Scheme.Modules.Hom.app f W)) : Function.Injective (Scheme.Modules.Hom.app f W) :=
  ((ConcreteCategory.isIso_iff_bijective _).1 h).1

/-- If a morphism of modules is an isomorphism on sections over `W`, its map on sections over `W`
is surjective. -/
private theorem surjective_app_of_isIso {X : Scheme.{u}} {P Q : X.Modules} (f : P ⟶ Q) (W : X.Opens)
    (h : IsIso (Scheme.Modules.Hom.app f W)) : Function.Surjective (Scheme.Modules.Hom.app f W) :=
  ((ConcreteCategory.isIso_iff_bijective _).1 h).2

/-- The converse of `unit_app_unit_app_eq_zero`. -/
private theorem unit_app_unit_app_eq_zero_of_app_eq_zero {X S : Scheme.{u}} (i : S ⟶ X)
    {W : X.Opens} (r : Γ(X, W)) (hr : i.app W r = 0) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (SheafOfModules.unit X.ringCatSheaf)) W) r = 0 := by
  have h : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (SheafOfModules.unit X.ringCatSheaf) ≫ (Scheme.Modules.pushforward i).map
          (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i)) :
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
          (Scheme.Modules.pushforward i).obj (SheafOfModules.unit S.ringCatSheaf)) =
      SheafOfModules.unitToPushforwardObjUnit (Scheme.Hom.toRingCatSheafHom i) := by
    have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (Scheme.Hom.toRingCatSheafHom i)
    rw [Adjunction.homEquiv_unit] at h
    exact h
  have h2 := congrArg (fun g : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit S.ringCatSheaf) =>
    (Scheme.Modules.Hom.app g W)
      (show Γ((SheafOfModules.unit X.ringCatSheaf : X.Modules), W) from r)) h
  erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    ConcreteCategory.comp_apply] at h2
  haveI hI : IsIso (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i)) :=
    inferInstance
  have hiso : IsIso (Scheme.Modules.Hom.app
      (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i)) (i ⁻¹ᵁ W)) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.1 hI _
  exact injective_app_of_isIso _ _ hiso ((h2.trans hr).trans (map_zero _).symm)

/-- **Kernel transfer.** Along a zigzag `B ≅ B'' ⟵ M ⟶ Z` of morphisms of `𝒪_X`-modules which are
isomorphisms on sections over the opens contained in `V` (also after applying `i_* i^*`), a section
of `B` and a section of `Z` which correspond have the same behaviour under the unit of
`i^* ⊣ i_*`. -/
private theorem unit_app_eq_zero_iff_of_zigzag {X S : Scheme.{u}} (i : S ⟶ X) {B B'' M Z : X.Modules}
    (α : B ≅ B'') (β : M ⟶ B'') (γ : M ⟶ Z) (W : X.Opens)
    (hTβ : IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map β)) W))
    (hTγ : IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map γ)) W))
    (z : Γ(B, W)) (zm : Γ(M, W)) (y : Γ(Z, W))
    (h1 : (Scheme.Modules.Hom.app β W) zm = (Scheme.Modules.Hom.app α.hom W) z)
    (h2 : (Scheme.Modules.Hom.app γ W) zm = y) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B) W) z = 0 ↔
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app Z) W) y = 0 := by
  haveI : IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      ((Scheme.Modules.pullback i).map α.hom)) W) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance W
  have na := unit_naturality_app i α.hom W z
  have nb := unit_naturality_app i β W zm
  have nc := unit_naturality_app i γ W zm
  rw [h1] at nb
  rw [h2] at nc
  have ia := injective_app_of_isIso _ W ‹_›
  have ib := injective_app_of_isIso _ W hTβ
  have ic := injective_app_of_isIso _ W hTγ
  constructor
  · intro h
    rw [h, map_zero] at na
    rw [← nb] at na
    have : (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map β)) W) ((Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) W) zm) =
        (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map β)) W) 0 := by rw [map_zero]; exact na.symm
    have := ib this
    rw [← nc, this, map_zero]
  · intro h
    rw [← nc] at h
    have h0 : (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map γ)) W) ((Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) W) zm) =
        (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map γ)) W) 0 := by rw [map_zero]; exact h
    have := ic h0
    rw [this, map_zero] at nb
    exact ia ((na.trans nb.symm).trans (map_zero _).symm)

/-- Morphisms of `𝒪_X`-modules commute with restriction of sections. -/
private theorem app_res {X : Scheme.{u}} {P Q : X.Modules} (f : P ⟶ Q) {W W' : X.Opens}
    (h : W' ≤ W) (z : Γ(P, W)) :
    (Scheme.Modules.Hom.app f W') (P.val.map (homOfLE h).op z) =
      Q.val.map (homOfLE h).op ((Scheme.Modules.Hom.app f W) z) :=
  PresheafOfModules.naturality_apply f.val (homOfLE h).op z

/-- **Lifting transfer.** Along a zigzag `B ≅ B'' ⟵ M ⟶ Z` as in
`unit_app_eq_zero_iff_of_zigzag`, sections of `i_* i^* B` over opens in `V` lift locally along the
unit as soon as those of `i_* i^* Z` do. -/
private theorem exists_lift_of_zigzag {X S : Scheme.{u}} (i : S ⟶ X) {B B'' M Z : X.Modules}
    (α : B ≅ B'') (β : M ⟶ B'') (γ : M ⟶ Z) (V : X.Opens)
    (hγ : ∀ W ≤ V, IsIso (Scheme.Modules.Hom.app γ W))
    (hTβ : ∀ W ≤ V, IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map β)) W))
    (hTγ : ∀ W ≤ V, IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map γ)) W))
    (hZ : ∀ W₁ : X.Opens, W₁ ≤ V →
      ∀ (s₀ : Γ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj Z), W₁))
        (x : X), x ∈ W₁ → ∃ (W₂ : X.Opens) (h : W₂ ≤ W₁), x ∈ W₂ ∧ ∃ y : Γ(Z, W₂),
          (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app Z)
            W₂) y = ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj Z)).val.map
              (homOfLE h).op s₀)
    (W : X.Opens) (hW : W ≤ V)
    (s : Γ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj B), W)) (x : X)
    (hx : x ∈ W) :
    ∃ (W' : X.Opens) (h : W' ≤ W), x ∈ W' ∧ ∃ z : Γ(B, W'),
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app B) W') z =
        ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj B)).val.map
          (homOfLE h).op s := by
  haveI : ∀ W, IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      ((Scheme.Modules.pullback i).map α.hom)) W) := fun W =>
    Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance W
  obtain ⟨s₂, hs₂⟩ := surjective_app_of_isIso _ W (hTβ W hW)
    ((Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      ((Scheme.Modules.pullback i).map α.hom)) W) s)
  obtain ⟨W₂, h₂, hxW₂, y, hy⟩ := hZ W hW
    ((Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      ((Scheme.Modules.pullback i).map γ)) W) s₂) x hx
  have hW₂V : W₂ ≤ V := h₂.trans hW
  obtain ⟨ym, hym⟩ := surjective_app_of_isIso _ W₂ (hγ W₂ hW₂V) y
  have e1 : (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      ((Scheme.Modules.pullback i).map γ)) W₂)
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) W₂)
        ym) = (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      ((Scheme.Modules.pullback i).map γ)) W₂)
      (((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj M)).val.map
        (homOfLE h₂).op s₂) := by
    rw [unit_naturality_app, hym, hy, app_res]
  have e2 := injective_app_of_isIso _ W₂ (hTγ W₂ hW₂V) e1
  have hαz : (Scheme.Modules.Hom.app α.hom W₂)
      ((Scheme.Modules.Hom.app α.inv W₂) ((Scheme.Modules.Hom.app β W₂) ym)) =
      (Scheme.Modules.Hom.app β W₂) ym := by
    have h := congrArg (fun g => (Scheme.Modules.Hom.app g W₂) ((Scheme.Modules.Hom.app β W₂) ym))
      α.inv_hom_id
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  refine ⟨W₂, h₂, hxW₂, (Scheme.Modules.Hom.app α.inv W₂) ((Scheme.Modules.Hom.app β W₂) ym), ?_⟩
  apply injective_app_of_isIso _ W₂ (this W₂)
  have na := unit_naturality_app i α.hom W₂
    ((Scheme.Modules.Hom.app α.inv W₂) ((Scheme.Modules.Hom.app β W₂) ym))
  have nb := unit_naturality_app i β W₂ ym
  rw [hαz] at na
  rw [na, app_res, ← hs₂, ← app_res, ← e2, nb]

/-- An element of `𝒪_{X,E}` of order at least `1` along `E` lies in the maximal ideal. -/
private theorem mem_maximalIdeal_of_ordGE_one {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {E : PrimeDivisor X} {b : E.localRing}
    (hb : E.OrdGE 1 (E.toComponent.hom b)) : b ∈ IsLocalRing.maximalIdeal E.localRing := by
  by_contra hmax
  obtain ⟨u, rfl⟩ : IsUnit b := by simpa using hmax
  have h1 := E.one_le_valuation_toComponent u.ne_zero
  have h2 := E.one_le_valuation_toComponent u⁻¹.ne_zero
  have hmul : E.valuation (E.toComponent.hom (u : E.localRing)) *
      E.valuation (E.toComponent.hom ((u⁻¹ : E.localRingˣ) : E.localRing)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have hv : E.valuation (E.toComponent.hom (u : E.localRing)) = 1 :=
    le_antisymm (by
      calc _ = E.valuation (E.toComponent.hom (u : E.localRing)) * 1 := (mul_one _).symm
        _ ≤ _ := by gcongr
        _ = 1 := hmul) h1
  rcases hb with h0 | hb
  · exact (u.isUnit.map E.toComponent.hom).ne_zero h0
  · rw [hv, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    omega

/-- A section of `𝒪_X(-S)` over `W` has vanishing pull-back to the reduced prime divisor `S`. -/
private theorem app_eq_zero_of_isDivisorialSection_neg_single {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (S : PrimeDivisor X) {W : X.Opens} (r : Γ(X, W))
    (h : Divisor.IsDivisorialSection (-(Finsupp.single S (1 : ℤ))) W
      ((toRationalFunctionsPresheaf X).app (Opposite.op W) r)) :
    S.idealSheaf.subschemeι.app W r = 0 := by
  classical
  haveI := S.integral
  rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
  refine eq_bot_iff.2 fun d hd => ?_
  change S.idealSheaf.subschemeι d ∈ X.basicOpen r at hd
  have hrange : S.idealSheaf.subschemeι d ∈ (S.support : Set X) := by
    have := Set.mem_range_self (f := S.idealSheaf.subschemeι) d
    rwa [Scheme.IdealSheafData.range_subschemeι] at this
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hrange
  have hηB : S.genericPoint ∈ X.basicOpen r :=
    (specializes_iff_mem_closure.2 hrange).mem_open (X.basicOpen r).isOpen hd
  have hηW : S.genericPoint ∈ W := X.basicOpen_le r hηB
  have hne : ((S.support : Set X) ∩ W).Nonempty := ⟨S.genericPoint, by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl, hηW⟩
  have := h S hne
  have hc : -DivisorWithCoeffs.coeff (-(Finsupp.single S (1 : ℤ))) S = 1 := by
    simp [DivisorWithCoeffs.coeff_apply]
  rw [hc] at this
  have hgerm := TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf hηW
    S.specializes_genericPoint r
  erw [toRationalFunctionsPresheaf_app_apply, ← hgerm] at this
  have hmax := mem_maximalIdeal_of_ordGE_one this
  have hu := (Scheme.mem_basicOpen X r _ hηW).1 hηB
  exact ((IsLocalRing.mem_maximalIdeal _).1 hmax) hu

/-- A section of `𝒪_X(0)` which is a section of `𝒪_X(-S)` is killed by the unit
`𝒪_X(0) ⟶ i_* i^* 𝒪_X(0)`. -/
private theorem unit_app_eq_zero_of_isDivisorialSection_neg_single {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (S : PrimeDivisor X) {W : X.Opens}
    (z : Γ((0 : Divisor X).divisorialSheaf, W))
    (hz : Divisor.IsDivisorialSection (-(Finsupp.single S (1 : ℤ))) W
      (show (0 : Divisor X).divisorialSubmodule W from z).1) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
      S.idealSheaf.subschemeι).unit.app (0 : Divisor X).divisorialSheaf) W) z = 0 := by
  set ε := (divisorialSheafZeroIso (X := X))
  set r : Γ(X, W) := (Scheme.Modules.Hom.app ε.hom W) z with hr
  have hφ : z = (Scheme.Modules.Hom.app (structureSheafToDivisorialSheaf
      (le_refl (0 : Divisor X))) W) r :=
    (congrArg (fun g => (Scheme.Modules.Hom.app g W) z) ε.hom_inv_id).symm
  have hφ1 : (show (0 : Divisor X).divisorialSubmodule W from z).1 =
      (toRationalFunctionsPresheaf X).app (Opposite.op W) r := by
    rw [← coe_structureSheafToDivisorialSheaf_app (le_refl (0 : Divisor X)) W r]
    exact congrArg Subtype.val hφ
  rw [hφ1] at hz
  have h0 := unit_app_unit_app_eq_zero_of_app_eq_zero S.idealSheaf.subschemeι r
    (app_eq_zero_of_isDivisorialSection_neg_single S r hz)
  have nat := unit_naturality_app S.idealSheaf.subschemeι ε.hom W z
  rw [h0] at nat
  haveI : IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward S.idealSheaf.subschemeι).map
      ((Scheme.Modules.pullback S.idealSheaf.subschemeι).map ε.hom)) W) :=
    Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance W
  exact injective_app_of_isIso _ W ‹_› (nat.trans (map_zero _).symm)

attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  AlgebraicGeometry.Scheme.Modules.Hom AlgebraicGeometry.Scheme.Modules.instCategory in
/-- An epimorphism of `𝒪_Z`-modules is locally surjective on sections. -/
private theorem exists_app_eq_map_of_epi {Z : Scheme.{u}} {M N : Z.Modules} (φ : M ⟶ N) [Epi φ]
    {U : Z.Opens} (t : Γ(N, U)) {z : Z} (hz : z ∈ U) :
    ∃ (V : Z.Opens) (hV : V ≤ U), z ∈ V ∧
      ∃ x : Γ(M, V), (Scheme.Modules.Hom.app φ V) x = N.val.map (homOfLE hV).op t := by
  obtain ⟨V, i, ⟨x, hx⟩, hzV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp
    (Stacks.SheafOfModules.EpiMono.isLocallySurjective_of_epi φ) U t z hz
  exact ⟨V, fun _ h => i h, hzV, x, hx⟩

/-- Sections of `i_* i^* 𝒪_X(0)` lift locally along the unit of `i^* ⊣ i_*`, for any morphism
`i : T ⟶ X` such that `𝒪_X ⟶ i_* 𝒪_T` is an epimorphism. -/
private theorem exists_lift_unit_zero_aux {X T : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    (i : T ⟶ X)
    (q : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      (Scheme.Modules.pushforward i).obj (SheafOfModules.unit T.ringCatSheaf))
    (hqdef : q = SheafOfModules.unitToPushforwardObjUnit (Scheme.Hom.toRingCatSheafHom i))
    (hqepi : Epi q) (W : X.Opens)
    (s : Γ((Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj (0 : Divisor X).divisorialSheaf), W))
    (x : X) (hx : x ∈ W) :
    ∃ (W₂ : X.Opens) (h : W₂ ≤ W), x ∈ W₂ ∧ ∃ y : Γ((0 : Divisor X).divisorialSheaf, W₂),
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (0 : Divisor X).divisorialSheaf) W₂) y =
      ((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj
          (0 : Divisor X).divisorialSheaf)).val.map (homOfLE h).op s := by
  set ε := (divisorialSheafZeroIso (X := X))
  have h : ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (SheafOfModules.unit X.ringCatSheaf) ≫ (Scheme.Modules.pushforward i).map
          (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i)) :
        (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
          (Scheme.Modules.pushforward i).obj
            (SheafOfModules.unit T.ringCatSheaf)) = q := by
    rw [hqdef]
    have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      (Scheme.Hom.toRingCatSheafHom i)
    rw [Adjunction.homEquiv_unit] at h
    exact h
  haveI hI : IsIso (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i)) :=
    inferInstance
  have hiso : ∀ W' : X.Opens, IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i))) W') := fun W' => by
    exact Scheme.Modules.Hom.isIso_iff_isIso_app.1 hI (i ⁻¹ᵁ W')
  haveI hTε : ∀ W' : X.Opens, IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      ((Scheme.Modules.pullback i).map ε.hom)) W') := fun W' =>
    Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance W'
  obtain ⟨W₂, hW₂, hxW₂, r, hr⟩ := @exists_app_eq_map_of_epi _ _ _ q hqepi _
    ((Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i))) W)
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map ε.hom)) W) s)) _ hx
  refine ⟨W₂, hW₂, hxW₂, (Scheme.Modules.Hom.app ε.inv W₂) r, ?_⟩
  apply injective_app_of_isIso _ W₂ (hTε W₂)
  have e1 : (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i))) W₂)
      ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (SheafOfModules.unit X.ringCatSheaf)) W₂) r) =
      (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
      (SheafOfModules.pullbackObjUnitToUnit (Scheme.Hom.toRingCatSheafHom i))) W₂)
      (((Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj
        (SheafOfModules.unit X.ringCatSheaf))).val.map (homOfLE hW₂).op
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pushforward i).map
        ((Scheme.Modules.pullback i).map ε.hom)) W) s)) := by
    have := congrArg (fun g => (Scheme.Modules.Hom.app g W₂) r) h
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at this
    exact this.trans (hr.trans (app_res _ hW₂ _).symm)
  have e2 := injective_app_of_isIso _ W₂ (hiso W₂) e1
  have hεr : (Scheme.Modules.Hom.app ε.hom W₂) ((Scheme.Modules.Hom.app ε.inv W₂) r) = r := by
    have h := congrArg (fun g => (Scheme.Modules.Hom.app g W₂) r) ε.inv_hom_id
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have nat := unit_naturality_app i ε.hom W₂ ((Scheme.Modules.Hom.app ε.inv W₂) r)
  rw [hεr, e2] at nat
  exact nat.trans (app_res _ hW₂ s).symm

/-- **Local lifting for `𝒪_X(0)`.** Sections of `i_* i^* 𝒪_X(0)` lift locally along the unit of
`i^* ⊣ i_*`, for the closed immersion `i` of a prime divisor. -/
private theorem exists_lift_unit_zero {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    (S : PrimeDivisor X) (W : X.Opens)
    (s : Γ((Scheme.Modules.pushforward S.idealSheaf.subschemeι).obj
      ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj (0 : Divisor X).divisorialSheaf), W))
    (x : X) (hx : x ∈ W) :
    ∃ (W₂ : X.Opens) (h : W₂ ≤ W), x ∈ W₂ ∧ ∃ y : Γ((0 : Divisor X).divisorialSheaf, W₂),
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
        S.idealSheaf.subschemeι).unit.app (0 : Divisor X).divisorialSheaf) W₂) y =
      ((Scheme.Modules.pushforward S.idealSheaf.subschemeι).obj
        ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj
          (0 : Divisor X).divisorialSheaf)).val.map (homOfLE h).op s :=
  exists_lift_unit_zero_aux S.idealSheaf.subschemeι
    (SheafOfModules.unitToPushforwardObjUnit
      (Scheme.Hom.toRingCatSheafHom S.idealSheaf.subschemeι)) rfl
    (Stacks.IdealSheafSequence.epi_divisorQuotientMap S.idealSheaf) W s x hx

/-- Multiplication of a rational function over `U` by a global rational function. -/
private noncomputable def mulRF {X : Scheme.{u}} (ψ : (RationalFunctions X)ˣ) {U : X.Opens}
    (f : ToType ((rationalFunctionsPresheaf X).obj (Opposite.op U))) :
    ToType ((rationalFunctionsPresheaf X).obj (Opposite.op U)) :=
  fun Z => (ψ : RationalFunctions X) Z.1 * f Z

/-- Multiplication by a unit `ψ` shifts divisorial sections: `ψ · 𝒪_X(D) ⊆ 𝒪_X(D')` when
`D = D' + div ψ`. -/
private theorem isDivisorialSection_mulRF {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : Divisor X} (ψ : (RationalFunctions X)ˣ)
    (h : ∀ E : PrimeDivisor X, DivisorWithCoeffs.coeff D E = DivisorWithCoeffs.coeff D' E + E.ord ψ)
    {U : X.Opens} {f : ToType ((rationalFunctionsPresheaf X).obj (Opposite.op U))}
    (hf : Divisor.IsDivisorialSection D U f) :
    Divisor.IsDivisorialSection D' U (mulRF ψ f) := by
  have := (Divisor.divisorialMulLinearMap ψ h U ⟨f, Divisor.mem_divisorialSubmodule.2 hf⟩).2
  refine Divisor.mem_divisorialSubmodule.1 ?_
  convert this using 1
  funext Z
  exact (Divisor.coe_divisorialMulLinearMap_apply ψ h U ⟨f, _⟩ Z).symm

/-- If `D = D' + div ψ`, then `f` is a section of `𝒪_X(D)` whenever `ψ · f` is a section of
`𝒪_X(D')`. -/
private theorem isDivisorialSection_of_mulRF {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D D' : Divisor X} (ψ : (RationalFunctions X)ˣ)
    (h : ∀ E : PrimeDivisor X, DivisorWithCoeffs.coeff D E = DivisorWithCoeffs.coeff D' E + E.ord ψ)
    {U : X.Opens} {f : ToType ((rationalFunctionsPresheaf X).obj (Opposite.op U))}
    (hf : Divisor.IsDivisorialSection D' U (mulRF ψ f)) :
    Divisor.IsDivisorialSection D U f := by
  have h' : ∀ E : PrimeDivisor X,
      DivisorWithCoeffs.coeff D' E = DivisorWithCoeffs.coeff D E + E.ord ψ⁻¹ := fun E => by
    rw [h E]; simp [PrimeDivisor.ord_inv]
  have := isDivisorialSection_mulRF ψ⁻¹ h' hf
  convert this using 1
  funext Z
  change f Z = ((ψ⁻¹ : (RationalFunctions X)ˣ) : RationalFunctions X) Z.1 *
    ((ψ : RationalFunctions X) Z.1 * f Z)
  rw [← mul_assoc]
  have := congrFun (Units.inv_mul ψ) Z.1
  rw [Pi.mul_apply] at this
  rw [this, Pi.one_apply, one_mul]

/-- Divisorial sections only depend on the coefficients at prime divisors meeting the open. -/
private theorem isDivisorialSection_congr {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D D' : Divisor X} {U : X.Opens}
    (h : ∀ E : PrimeDivisor X, (E.support ∩ (U : Set X)).Nonempty →
      DivisorWithCoeffs.coeff D E = DivisorWithCoeffs.coeff D' E)
    {f : ToType ((rationalFunctionsPresheaf X).obj (Opposite.op U))} :
    Divisor.IsDivisorialSection D U f ↔ Divisor.IsDivisorialSection D' U f := by
  constructor
  · intro hf E hE
    have := hf E hE
    rwa [h E hE] at this
  · intro hf E hE
    have := hf E hE
    rwa [← h E hE] at this

/-- **The zigzag for a local equation.** If `ψ` is a local equation of `D` on `V`, then on every
open `W ≤ V` a section of `𝒪_X(D)` is killed by the unit `𝒪_X(D) ⟶ i_* i^* 𝒪_X(D)` exactly when
it is a section of `𝒪_X(D - S)`. -/
private theorem unit_app_eq_zero_iff {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (S : PrimeDivisor X) (D : Divisor X) (V : X.Opens)
    (ψ : (RationalFunctions X)ˣ) (hψ : D.IsLocalEquation V ψ) (W : X.Opens) (hW : W ≤ V)
    (z : Γ(D.divisorialSheaf, W)) :
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
      S.idealSheaf.subschemeι).unit.app D.divisorialSheaf) W) z = 0 ↔
    Divisor.IsDivisorialSection (D - Finsupp.single S (1 : ℤ)) W
      (show D.divisorialSubmodule W from z).1 := by
  have hDD : ∀ E : PrimeDivisor X, DivisorWithCoeffs.coeff D E =
      DivisorWithCoeffs.coeff (D - principalDivisor ψ) E + E.ord ψ := fun E => by
    rw [DivisorWithCoeffs.coeff_sub, coeff_principalDivisor]; ring
  have hzero : ∀ E : PrimeDivisor X, (E.support ∩ (V : Set X)).Nonempty →
      DivisorWithCoeffs.coeff (D - principalDivisor ψ) E = 0 := fun E hE => by
    rw [DivisorWithCoeffs.coeff_sub, coeff_principalDivisor, hψ E hE, sub_self]
  have hmin : ∀ E : PrimeDivisor X, (E.support ∩ (V : Set X)).Nonempty →
      DivisorWithCoeffs.coeff ((D - principalDivisor ψ) ⊓ 0) E =
        DivisorWithCoeffs.coeff (D - principalDivisor ψ) E := fun E hE => by
    have h0 := hzero E hE
    simp only [DivisorWithCoeffs.coeff_apply] at h0 ⊢
    simp [Finsupp.inf_apply, h0]
  have hmin0 : ∀ E : PrimeDivisor X, (E.support ∩ (V : Set X)).Nonempty →
      DivisorWithCoeffs.coeff ((D - principalDivisor ψ) ⊓ 0) E =
        DivisorWithCoeffs.coeff (0 : Divisor X) E := fun E hE => by
    rw [hmin E hE, hzero E hE, DivisorWithCoeffs.coeff_zero]
  have hWV : ∀ E : PrimeDivisor X, (E.support ∩ (W : Set X)).Nonempty →
      (E.support ∩ (V : Set X)).Nonempty := fun E ⟨x, hx1, hx2⟩ => ⟨x, hx1, hW hx2⟩
  let α := Divisor.divisorialSheafMulIso ψ hDD
  let β := divisorialSheafInclusion (inf_le_left : (D - principalDivisor ψ) ⊓ 0 ≤
    D - principalDivisor ψ)
  let γ := divisorialSheafInclusion (inf_le_right : (D - principalDivisor ψ) ⊓ 0 ≤
    (0 : Divisor X))
  have hβW : IsIso (Scheme.Modules.Hom.app β W) :=
    isIso_divisorialSheafInclusion_app _ (fun E hE => hmin E (hWV E hE))
  have hTβ : IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward
      S.idealSheaf.subschemeι).map ((Scheme.Modules.pullback S.idealSheaf.subschemeι).map β)) W) :=
    isIso_pushforward_pullback_app_of_isIso_restrict S.idealSheaf.subschemeι β V
      (isIso_restrict_divisorialSheafInclusion _ hmin) W hW
  have hTγ : IsIso (Scheme.Modules.Hom.app ((Scheme.Modules.pushforward
      S.idealSheaf.subschemeι).map ((Scheme.Modules.pullback S.idealSheaf.subschemeι).map γ)) W) :=
    isIso_pushforward_pullback_app_of_isIso_restrict S.idealSheaf.subschemeι γ V
      (isIso_restrict_divisorialSheafInclusion _ hmin0) W hW
  obtain ⟨zm, hzm⟩ := surjective_app_of_isIso β W hβW ((Scheme.Modules.Hom.app α.hom W) z)
  have hrf : (show (0 : Divisor X).divisorialSubmodule W from
      (Scheme.Modules.Hom.app γ W) zm).1 =
      mulRF ψ (show D.divisorialSubmodule W from z).1 := by
    have h1 := Divisor.coe_divisorialSheafInclusion_app
      (inf_le_right : (D - principalDivisor ψ) ⊓ 0 ≤ (0 : Divisor X)) W
      (show ((D - principalDivisor ψ) ⊓ 0).divisorialSubmodule W from zm)
    have h2 := Divisor.coe_divisorialSheafInclusion_app
      (inf_le_left : (D - principalDivisor ψ) ⊓ 0 ≤ D - principalDivisor ψ) W
      (show ((D - principalDivisor ψ) ⊓ 0).divisorialSubmodule W from zm)
    have h3 : (show (D - principalDivisor ψ).divisorialSubmodule W from
        (Scheme.Modules.Hom.app α.hom W) z).1 = mulRF ψ (show D.divisorialSubmodule W from z).1 :=
      funext fun Z => Divisor.coe_divisorialMulLinearMap_apply ψ hDD W z Z
    refine h1.trans (h2.symm.trans ?_)
    exact (congrArg (fun t : Γ((D - principalDivisor ψ).divisorialSheaf, W) =>
      (show (D - principalDivisor ψ).divisorialSubmodule W from t).1) hzm).trans h3
  have key := unit_app_eq_zero_iff_of_zigzag S.idealSheaf.subschemeι α β γ W hTβ hTγ z zm
    ((Scheme.Modules.Hom.app γ W) zm) hzm rfl
  have hshift : ∀ E : PrimeDivisor X, DivisorWithCoeffs.coeff (D - Finsupp.single S (1 : ℤ)) E =
      DivisorWithCoeffs.coeff (D - principalDivisor ψ - Finsupp.single S (1 : ℤ)) E + E.ord ψ :=
    fun E => by
      rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_sub,
        coeff_principalDivisor]
      ring
  have hcongr : Divisor.IsDivisorialSection (-(Finsupp.single S (1 : ℤ))) W
      (mulRF ψ (show D.divisorialSubmodule W from z).1) ↔
      Divisor.IsDivisorialSection (D - principalDivisor ψ - Finsupp.single S (1 : ℤ)) W
      (mulRF ψ (show D.divisorialSubmodule W from z).1) :=
    isDivisorialSection_congr fun E hE => by
      rw [DivisorWithCoeffs.coeff_sub, hzero E (hWV E hE), DivisorWithCoeffs.coeff_neg, zero_sub]
  rw [key]
  constructor
  · intro h0
    have hB := isDivisorialSection_neg_single_of_unit_app_eq_zero S
      ((Scheme.Modules.Hom.app γ W) zm) h0
    rw [hrf] at hB
    exact isDivisorialSection_of_mulRF ψ hshift (hcongr.1 hB)
  · intro h
    refine unit_app_eq_zero_of_isDivisorialSection_neg_single S _ ?_
    rw [hrf]
    exact hcongr.2 (isDivisorialSection_mulRF ψ hshift h)

/-- **Local lifting for a local equation.** If `ψ` is a local equation of `D` on `V`, sections of
`i_* i^* 𝒪_X(D)` over opens in `V` lift locally along the unit of `i^* ⊣ i_*`. -/
private theorem exists_lift_local {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (S : PrimeDivisor X) (D : Divisor X) (V : X.Opens)
    (ψ : (RationalFunctions X)ˣ) (hψ : D.IsLocalEquation V ψ) (W : X.Opens) (hW : W ≤ V)
    (s : Γ((Scheme.Modules.pushforward S.idealSheaf.subschemeι).obj
      ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj D.divisorialSheaf), W))
    (x : X) (hx : x ∈ W) :
    ∃ (W' : X.Opens) (h : W' ≤ W), x ∈ W' ∧ ∃ z : Γ(D.divisorialSheaf, W'),
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
        S.idealSheaf.subschemeι).unit.app D.divisorialSheaf) W') z =
      ((Scheme.Modules.pushforward S.idealSheaf.subschemeι).obj
        ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj
          D.divisorialSheaf)).val.map (homOfLE h).op s := by
  have hDD : ∀ E : PrimeDivisor X, DivisorWithCoeffs.coeff D E =
      DivisorWithCoeffs.coeff (D - principalDivisor ψ) E + E.ord ψ := fun E => by
    rw [DivisorWithCoeffs.coeff_sub, coeff_principalDivisor]; ring
  have hzero : ∀ E : PrimeDivisor X, (E.support ∩ (V : Set X)).Nonempty →
      DivisorWithCoeffs.coeff (D - principalDivisor ψ) E = 0 := fun E hE => by
    rw [DivisorWithCoeffs.coeff_sub, coeff_principalDivisor, hψ E hE, sub_self]
  have hmin : ∀ E : PrimeDivisor X, (E.support ∩ (V : Set X)).Nonempty →
      DivisorWithCoeffs.coeff ((D - principalDivisor ψ) ⊓ 0) E =
        DivisorWithCoeffs.coeff (D - principalDivisor ψ) E := fun E hE => by
    have h0 := hzero E hE
    simp only [DivisorWithCoeffs.coeff_apply] at h0 ⊢
    simp [Finsupp.inf_apply, h0]
  have hmin0 : ∀ E : PrimeDivisor X, (E.support ∩ (V : Set X)).Nonempty →
      DivisorWithCoeffs.coeff ((D - principalDivisor ψ) ⊓ 0) E =
        DivisorWithCoeffs.coeff (0 : Divisor X) E := fun E hE => by
    rw [hmin E hE, hzero E hE, DivisorWithCoeffs.coeff_zero]
  let α := Divisor.divisorialSheafMulIso ψ hDD
  let β := divisorialSheafInclusion (inf_le_left : (D - principalDivisor ψ) ⊓ 0 ≤
    D - principalDivisor ψ)
  let γ := divisorialSheafInclusion (inf_le_right : (D - principalDivisor ψ) ⊓ 0 ≤
    (0 : Divisor X))
  refine exists_lift_of_zigzag S.idealSheaf.subschemeι α β γ V ?_ ?_ ?_ ?_ W hW s x hx
  · intro W' hW'
    exact isIso_divisorialSheafInclusion_app _ fun E ⟨y, hy1, hy2⟩ =>
      hmin0 E ⟨y, hy1, hW' hy2⟩
  · intro W' hW'
    exact isIso_pushforward_pullback_app_of_isIso_restrict S.idealSheaf.subschemeι β V
      (isIso_restrict_divisorialSheafInclusion _ hmin) W' hW'
  · intro W' hW'
    exact isIso_pushforward_pullback_app_of_isIso_restrict S.idealSheaf.subschemeι γ V
      (isIso_restrict_divisorialSheafInclusion _ hmin0) W' hW'
  · intro W₁ _ s₀ x' hx'
    exact exists_lift_unit_zero S W₁ s₀ x' hx'

/-- Restriction of sections of a module is functorial. -/
private theorem map_homOfLE_comp {X : Scheme.{u}} (N : X.Modules) {A B C : X.Opens}
    (h₁ : B ≤ A) (h₂ : C ≤ B) (s : Γ(N, A)) :
    N.val.map (homOfLE h₂).op (N.val.map (homOfLE h₁).op s) =
      N.val.map (homOfLE (h₂.trans h₁)).op s := by
  have e : (homOfLE (h₂.trans h₁)).op = (homOfLE h₁).op ≫ (homOfLE h₂).op :=
    Subsingleton.elim _ _
  rw [e]
  erw [PresheafOfModules.map_comp_apply N.val (homOfLE h₁).op (homOfLE h₂).op s]

open MMP.FourfoldProofs.FractionalLogComplexProof in
/-- A global rational function on an open subscheme `O` which is invertible gives a global
rational function on `X` with the same germs over the components meeting `V ≤ O`. -/
private theorem exists_units_eq_of_rationalFunctionsToOpens {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (O V : X.Opens) (U' : O.toScheme.Opens) (hVO : V ≤ O)
    (hV : O.ι ⁻¹ᵁ V = U') (φ : (RationalFunctions O.toScheme)ˣ) :
    ∃ ψ : (RationalFunctions X)ˣ, ∀ (Z : irreducibleComponents X)
      (Z' : {Z' : irreducibleComponents O.toScheme // componentGenericPoint O.toScheme Z' ∈ U'})
      (hZ : componentGenericPoint X Z ∈ V) (h : O.ι (componentGenericPoint O.toScheme Z'.1) ∈ Z.1),
      (componentStalkIso O h).hom.hom ((ψ : RationalFunctions X) Z) = (φ : RationalFunctions _) Z'.1 := by
  classical
  have hmulap : ∀ a b, rationalFunctionsToOpens O hV (a * b) =
      rationalFunctionsToOpens O hV a * rationalFunctionsToOpens O hV b := fun a b => by
    funext Z'
    exact map_mul _ _ _
  have hone : rationalFunctionsToOpens O hV 1 = 1 := by
    funext Z'
    exact map_one _
  have hbij := rationalFunctionsToOpens_bijective O hVO hV
  obtain ⟨g, hg⟩ := hbij.2 (fun Z' => (φ : RationalFunctions O.toScheme) Z'.1)
  obtain ⟨g', hg'⟩ := hbij.2 (fun Z' => ((φ⁻¹ : (RationalFunctions O.toScheme)ˣ) :
    RationalFunctions O.toScheme) Z'.1)
  have hgg : g * g' = 1 := by
    refine hbij.1 ?_
    rw [hmulap, hg, hg', hone]
    funext Z'
    exact congrFun (Units.mul_inv φ) Z'.1
  have hg'g : g' * g = 1 := by rw [mul_comm]; exact hgg
  refine ⟨⟨fun Z => if h : componentGenericPoint X Z ∈ V then g ⟨Z, h⟩ else 1,
    fun Z => if h : componentGenericPoint X Z ∈ V then g' ⟨Z, h⟩ else 1, ?_, ?_⟩, ?_⟩
  · funext Z
    by_cases h : componentGenericPoint X Z ∈ V
    · simp only [dif_pos h, Pi.mul_apply, Pi.one_apply]
      exact congrFun hgg ⟨Z, h⟩
    · simp [dif_neg h]
  · funext Z
    by_cases h : componentGenericPoint X Z ∈ V
    · simp only [dif_pos h, Pi.mul_apply, Pi.one_apply]
      exact congrFun hg'g ⟨Z, h⟩
    · simp [dif_neg h]
  · intro Z Z' hZ h
    have := rationalFunctionsToOpens_apply O hV g Z' Z h hZ
    rw [congrFun hg Z'] at this
    simpa [dif_pos hZ] using this.symm

open MMP.FourfoldProofs.FractionalLogComplexProof in
/-- A divisor which is Cartier on an open `O` has a local equation on a neighbourhood in `X` of
every point of `O`. -/
private theorem exists_isLocalEquation_of_isCartier_restrictOpen {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (D : Divisor X) {O : X.Opens}
    (hD : Divisor.IsCartier (D.restrictOpen O)) (x : X) (hx : x ∈ O) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ ψ : (RationalFunctions X)ˣ, D.IsLocalEquation V ψ := by
  classical
  obtain ⟨U', hxU', φ, hφ⟩ := hD ⟨x, hx⟩
  have hVO : O.ι ''ᵁ U' ≤ O := by
    rintro y ⟨t, _, rfl⟩
    exact t.2
  have hV : O.ι ⁻¹ᵁ (O.ι ''ᵁ U') = U' := Scheme.Hom.preimage_image_eq _ _
  obtain ⟨ψ, hψ⟩ := exists_units_eq_of_rationalFunctionsToOpens O (O.ι ''ᵁ U') U' hVO hV φ
  refine ⟨O.ι ''ᵁ U', ⟨⟨x, hx⟩, hxU', rfl⟩, ψ, ?_⟩
  intro E hE
  obtain ⟨y, hyE, hyV⟩ := hE
  obtain ⟨t, htU, rfl⟩ := hyV
  obtain ⟨E', rfl⟩ := exists_primeDivisorOfOpens_eq O E (x := t) hyE
  have hE'U : ((E'.support : Set O.toScheme) ∩ U').Nonempty :=
    ⟨t, (mem_support_primeDivisorOfOpens_iff O E' t).1 hyE, htU⟩
  have h1 := hφ E' hE'U
  have hc : DivisorWithCoeffs.coeff D (primeDivisorOfOpens O E') =
      DivisorWithCoeffs.coeff (D.restrictOpen O) E' := rfl
  rw [hc, h1]
  have hZ : componentGenericPoint X (primeDivisorOfOpens O E').component ∈ O.ι ''ᵁ U' :=
    (primeDivisorOfOpens O E').componentGenericPoint_mem_of_nonempty ⟨O.ι t, hyE, ⟨t, htU, rfl⟩⟩
  have hZ' : componentGenericPoint O.toScheme E'.component ∈ U' :=
    E'.componentGenericPoint_mem_of_nonempty hE'U
  have hcomp := hψ (primeDivisorOfOpens O E').component ⟨E'.component, hZ'⟩ hZ
    (ι_componentGenericPoint_mem_component O E')
  have hval : E'.valuation ((φ : RationalFunctions O.toScheme) E'.component) =
      (primeDivisorOfOpens O E').valuation
        ((ψ : RationalFunctions X) (primeDivisorOfOpens O E').component) := by
    rw [← hcomp]
    exact valuation_componentStalkIso O E' _
  unfold PrimeDivisor.ord PrimeDivisor.ordHom
  simp only [MonoidHom.comp_apply]
  exact congrArg (fun u => Multiplicative.toAdd (WithZero.unitsWithZeroEquiv.toMonoidHom u))
    (Units.ext hval)

/-- Sections of `i_* N` over an open disjoint from the image of `i` coincide. -/
private theorem pushforward_sections_subsingleton {X S : Scheme.{u}} (i : S ⟶ X) (N : S.Modules)
    (W : X.Opens) (h : i ⁻¹ᵁ W = ⊥) (a b : Γ((Scheme.Modules.pushforward i).obj N, W)) :
    a = b := by
  have : ∀ V : S.Opens, V = ⊥ → ∀ a b : Γ(N, V), a = b := by
    rintro V rfl a b
    exact sections_bot_subsingleton N a b
  exact this _ h a b

/-- **The local statements.** For `W` contained in the complement of `S`, or in an open on which
`D` has a local equation, the kernel of the unit consists of the sections of `𝒪_X(D - S)` and the
unit lifts sections locally. -/
private def LocalPiece {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    (S : PrimeDivisor X) (D : Divisor X) (W : X.Opens) : Prop :=
  (∀ z : Γ(D.divisorialSheaf, W),
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
      S.idealSheaf.subschemeι).unit.app D.divisorialSheaf) W) z = 0 ↔
    Divisor.IsDivisorialSection (D - Finsupp.single S (1 : ℤ)) W
      (show D.divisorialSubmodule W from z).1) ∧
  (∀ (s : Γ((Scheme.Modules.pushforward S.idealSheaf.subschemeι).obj
      ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj D.divisorialSheaf), W)) (x : X),
    x ∈ W → ∃ (W' : X.Opens) (h : W' ≤ W), x ∈ W' ∧ ∃ z : Γ(D.divisorialSheaf, W'),
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
        S.idealSheaf.subschemeι).unit.app D.divisorialSheaf) W') z =
      ((Scheme.Modules.pushforward S.idealSheaf.subschemeι).obj
        ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj
          D.divisorialSheaf)).val.map (homOfLE h).op s)

/-- Away from `S` the statements of `LocalPiece` hold. -/
private theorem localPiece_of_le_compl {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    (S : PrimeDivisor X) (D : Divisor X) (W : X.Opens) (hW : Disjoint (W : Set X) S.support) :
    LocalPiece S D W := by
  have hpre : S.idealSheaf.subschemeι ⁻¹ᵁ W = ⊥ := by
    refine eq_bot_iff.2 fun d hd => ?_
    have hd' : S.idealSheaf.subschemeι d ∈ (W : Set X) := hd
    have hr : S.idealSheaf.subschemeι d ∈ (S.support : Set X) := by
      have := Set.mem_range_self (f := S.idealSheaf.subschemeι) d
      rwa [Scheme.IdealSheafData.range_subschemeι] at this
    exact absurd hr (Set.disjoint_left.1 hW hd')
  refine ⟨fun z => ?_, fun s x hx => ?_⟩
  · refine ⟨fun _ => ?_, fun _ => ?_⟩
    · refine (isDivisorialSection_congr (D := D) (D' := D - Finsupp.single S (1 : ℤ))
        (fun E hE => ?_)).1
        (Divisor.mem_divisorialSubmodule.1 (show D.divisorialSubmodule W from z).2)
      have hES : E ≠ S := by
        rintro rfl
        obtain ⟨y, hy1, hy2⟩ := hE
        exact Set.disjoint_left.1 hW hy2 hy1
      rw [DivisorWithCoeffs.coeff_sub]
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, Ne.symm hES]
    · exact pushforward_sections_subsingleton _ _ W hpre _ _
  · exact ⟨W, le_rfl, hx, 0, pushforward_sections_subsingleton _ _ W hpre _ _⟩

/-- A divisor which is Cartier near `S` admits an open cover of `X` by sets on which the
statements of `LocalPiece` hold. -/
private theorem exists_openCover_localPiece {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X]
    (S : PrimeDivisor X) (D : Divisor X) {O : X.Opens}
    (hSO : S.support ⊆ O) (hD : Divisor.IsCartier (D.restrictOpen O)) :
    ∃ U : Option X → X.Opens, (⊤ : X.Opens) ≤ iSup U ∧
      ∀ (k : Option X) (W : X.Opens), W ≤ U k → LocalPiece S D W := by
  classical
  have hcl : IsClosed (S.support : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isClosed_closure
  let Sc : X.Opens := ⟨(S.support : Set X)ᶜ, hcl.isOpen_compl⟩
  have hloc : ∀ x : X, x ∈ (S.support : Set X) →
      ∃ V : X.Opens, x ∈ V ∧ ∃ ψ : (RationalFunctions X)ˣ, D.IsLocalEquation V ψ :=
    fun x hx => exists_isLocalEquation_of_isCartier_restrictOpen D hD x (hSO hx)
  let U : Option X → X.Opens := fun o => match o with
    | none => Sc
    | some x => if h : x ∈ (S.support : Set X) then (hloc x h).choose else Sc
  have hU : (⊤ : X.Opens) ≤ iSup U := by
    intro y _
    by_cases hy : y ∈ (S.support : Set X)
    · refine TopologicalSpace.Opens.mem_iSup.2 ⟨some y, ?_⟩
      simp only [U, dif_pos hy]
      exact (hloc y hy).choose_spec.1
    · exact TopologicalSpace.Opens.mem_iSup.2 ⟨none, hy⟩
  have hpiece : ∀ (k : Option X) (W : X.Opens), W ≤ U k → LocalPiece S D W := by
    intro k W hW
    have hSc : ∀ W : X.Opens, W ≤ Sc → LocalPiece S D W := fun W hW =>
      localPiece_of_le_compl S D W (Set.disjoint_left.2 fun a ha hS => hW ha hS)
    rcases k with _ | x
    · exact hSc W hW
    · by_cases hx : x ∈ (S.support : Set X)
      · simp only [U, dif_pos hx] at hW
        obtain ⟨ψ, hψ⟩ := (hloc x hx).choose_spec.2
        exact ⟨fun z => unit_app_eq_zero_iff S D _ ψ hψ W hW z,
          fun s y hy => exists_lift_local S D _ ψ hψ W hW s y hy⟩
      · simp only [U, dif_neg hx] at hW
        exact hSc W hW
  exact ⟨U, hU, hpiece⟩

/-- Let `X` be a quasi-compact, locally Noetherian normal scheme, `S` a prime divisor with its
reduced structure `i : S ⟶ X`, and `D` a divisor on `X` which is Cartier on an open `O ⊇ S`. Then
the inclusion `𝒪_X(D - S) ⟶ 𝒪_X(D)` followed by the restriction `𝒪_X(D) ⟶ i_* i^* 𝒪_X(D)` (the unit
of `i^* ⊣ i_*`) is a short exact sequence `0 ⟶ 𝒪_X(D - S) ⟶ 𝒪_X(D) ⟶ i_* i^* 𝒪_X(D) ⟶ 0`. -/
@[mmp "lem_bnv_restriction_sequence"]
public theorem exists_restrictionSequence_shortExact {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] (S : PrimeDivisor X) (D : Divisor X) {O : X.Opens}
    (hSO : S.support ⊆ O) (hD : Divisor.IsCartier (D.restrictOpen O)) :
    ∃ w : divisorialSheafInclusion
          (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one : 0 ≤ Finsupp.single S (1 : ℤ))) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction S.idealSheaf.subschemeι).unit.app
          D.divisorialSheaf = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  obtain ⟨U, hU, hpiece⟩ := exists_openCover_localPiece S D hSO hD
  have hz : divisorialSheafInclusion
          (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one : 0 ≤ Finsupp.single S (1 : ℤ))) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction S.idealSheaf.subschemeι).unit.app
          D.divisorialSheaf = 0 := by
    refine hom_ext_of_isOpenCover U hU _ _ fun k W hW z => ?_
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hsec : Divisor.IsDivisorialSection (D - Finsupp.single S (1 : ℤ)) W
        (show D.divisorialSubmodule W from
          (Scheme.Modules.Hom.app (divisorialSheafInclusion
            (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one :
              0 ≤ Finsupp.single S (1 : ℤ)))) W) z).1 := by
      have := Divisor.coe_divisorialSheafInclusion_app
        (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one :
          0 ≤ Finsupp.single S (1 : ℤ))) W
        (show (D - Finsupp.single S (1 : ℤ)).divisorialSubmodule W from z)
      rw [this]
      exact Divisor.mem_divisorialSubmodule.1
        (show (D - Finsupp.single S (1 : ℤ)).divisorialSubmodule W from z).2
    exact (((hpiece k W hW).1 _).2 hsec).trans rfl
  refine ⟨hz, ?_⟩
  haveI hepi : Epi ((Scheme.Modules.pullbackPushforwardAdjunction
      S.idealSheaf.subschemeι).unit.app D.divisorialSheaf) := by
    refine epi_of_local_lifts _ fun W s x hx => ?_
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1
      (hU (show x ∈ (⊤ : X.Opens) from trivial))
    obtain ⟨W', h, hxW', z, hzz⟩ := ((hpiece k (W ⊓ U k) inf_le_right).2)
      (((Scheme.Modules.pushforward S.idealSheaf.subschemeι).obj
        ((Scheme.Modules.pullback S.idealSheaf.subschemeι).obj
          D.divisorialSheaf)).val.map (homOfLE (inf_le_left : W ⊓ U k ≤ W)).op s) x ⟨hx, hk⟩
    refine ⟨W', h.trans inf_le_left, hxW', z, hzz.trans ?_⟩
    exact map_homOfLE_comp _ _ _ s
  refine ⟨Stacks.SheafOfModules.ComplexLocality.exact_of_isOpenCover U (top_le_iff.1 hU) _
    fun k W hW z hzg => ?_⟩
  have hsec := ((hpiece k W hW).1 z).1 hzg
  exact ⟨⟨(show D.divisorialSubmodule W from z).1, Divisor.mem_divisorialSubmodule.2 hsec⟩,
    Subtype.ext rfl⟩

end MMP.Mori.Divisor
