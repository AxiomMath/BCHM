module
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.IsoOffCentreAux

/-!
# Restricting an action to a subgroup of a diagonalizable group

Let `k` be a field, `π : N →+ N'` a homomorphism of commutative monoids, and
`ρ : Spec k[N'] ⟶ Spec k[N]` the morphism of monoid schemes over `Spec k` induced by the bialgebra
map `k[N] → k[N']`, `χ^λ ↦ χ^{π λ}`. If `Spec k[N]` acts on a `k`-scheme `X` by
`act : Spec k[N] × X → X`, then `act' = act ∘ (ρ × id_X)` is an action of `Spec k[N']`, the
*restricted action*. Every equivariant morphism `φ : X ⟶ Y` stays equivariant for the restricted
actions, and every morphism `q` with `q ∘ act = q ∘ pr₂` satisfies `q ∘ act' = q ∘ pr₂`. An open
`W` with `act⁻¹ W = pr₂⁻¹ W` satisfies `act'⁻¹ W = pr₂⁻¹ W`, and a section over `W` that is
homogeneous of degree `λ` is homogeneous of degree `π λ` for the restricted action. For a `k`-point
`h'` of `Spec k[N']`, the automorphism `σ'_{h'}` of `X` given by the restricted action is
`σ_{ρ ∘ h'}`.

A special case is a finite abelian group `N = X(H)`, a point `h` of `H = Spec k[N]`,
`N' = N ⧸ L` with `L = {λ : λ(h) = 1}` and `π` the quotient map, where `Spec k[N']` is the cyclic
subgroup `⟨h⟩` of `H` (`isClosedImmersion_isMonHom_range_eq_zpowers_spec_mapDomain`).

## Main results

* `restrictedAction_spec_mapDomain`: equivariance, invariance, the grading and the automorphisms
  `σ'_{h'} = σ_{ρ ∘ h'}` for the restricted action.

## Implementation notes

* The restricted action is Mathlib's restriction of scalars `CategoryTheory.Mod.scalarRestriction`
  along `ρ`, whose action map is `ρ ▷ X ≫ ModObj.smul`; the action axioms for `act'` are part of
  `CategoryTheory.Mod.scalarRestriction`.
* `ρ` is written as the image of `AddMonoidAlgebra.mapDomainBialgHom k π` under
  `AlgebraicGeometry.bialgSpec`, so that it is a morphism of monoid objects by construction; its
  underlying morphism of schemes is `Spec` of `AddMonoidAlgebra.mapDomainAlgHom k k π`, the
  morphism of `isClosedImmersion_isMonHom_range_eq_zpowers_spec_mapDomain` when
  `π = QuotientAddGroup.mk' L`.
* [AT14] treats only the inclusion of the cyclic subgroup `⟨h⟩` of a finite subgroup `H` of a
  torus over `ℂ`; `restrictedAction_spec_mapDomain` holds for any homomorphism `π` over any field.
  The identity `σ'_h = σ_h` of [AT14] is `σ'_{h'} = σ_{ρ ∘ h'}` for the point `h'` of `⟨h⟩` with
  `ρ ∘ h' = h`, which exists by `isClosedImmersion_isMonHom_range_eq_zpowers_spec_mapDomain`.
* The grading statement holds for every open `W`: homogeneity in `homogeneousSections` is tested
  on `act⁻¹ W ∩ pr₂⁻¹ W`, so it does not need `act⁻¹ W = pr₂⁻¹ W`. The affine case treated in
  [AT14] is `W = ⊤`.
* The morphism `q` is any morphism of schemes out of `X`, not necessarily over `Spec k`.

## References

* [AT14] D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*, arXiv:1407.2629
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

private theorem appLE_id_apply' {X : Scheme.{u}} (U : X.Opens) (h : U ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U)
    (s : Γ(X, U)) : Scheme.Hom.appLE (𝟙 X) U U h s = s := by
  have : X.presheaf.map (homOfLE h).op = 𝟙 _ := X.presheaf.map_id (Opposite.op U)
  show (Scheme.Hom.app (𝟙 X) U ≫ X.presheaf.map (homOfLE h).op) s = s
  rw [this]
  rfl

/-- Homogeneity of a section for an action is transported along a morphism of acting groups
`ρ`, the degree `c` becoming `ρ^* c`. -/
private theorem appLE_homogeneous_restrict {A₁ A₂ X B B₁ : Scheme.{u}} (a₁ pr₁ : A₁ ⟶ X)
    (a₂ pr₂ : A₂ ⟶ X) (fs₁ : A₁ ⟶ B₁) (fs₂ : A₂ ⟶ B) (ρ : B₁ ⟶ B)
    (g : A₁ ⟶ A₂) (e1 : a₁ = g ≫ a₂) (e2 : pr₁ = g ≫ pr₂) (e3 : g ≫ fs₂ = fs₁ ≫ ρ)
    (c : Γ(B, ⊤)) (c₁ : Γ(B₁, ⊤)) (hc : ρ.appTop c = c₁)
    (V : X.Opens) (s : Γ(X, V))
    (hs : a₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_left s =
      fs₂.appLE ⊤ (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) le_top c *
        pr₂.appLE V (a₂ ⁻¹ᵁ V ⊓ pr₂ ⁻¹ᵁ V) inf_le_right s) :
    a₁.appLE V (a₁ ⁻¹ᵁ V ⊓ pr₁ ⁻¹ᵁ V) inf_le_left s =
      fs₁.appLE ⊤ (a₁ ⁻¹ᵁ V ⊓ pr₁ ⁻¹ᵁ V) le_top c₁ *
        pr₁.appLE V (a₁ ⁻¹ᵁ V ⊓ pr₁ ⁻¹ᵁ V) inf_le_right s := by
  have key := Helpers_lem_tzn1_qt_torific_quotient_iso.appLE_homogeneous_aux''
    a₁ pr₁ a₂ pr₂ (fs₁ ≫ ρ) fs₂ (𝟙 X) g
    (by rw [Category.comp_id]; exact e1) (by rw [Category.comp_id]; exact e2) e3 c V V le_rfl s hs
  have hcomp := Scheme.Hom.comp_appLE fs₁ ρ ⊤ (a₁ ⁻¹ᵁ V ⊓ pr₁ ⁻¹ᵁ V) (le_top.trans (by simp))
  subst hc
  erw [hcomp] at key
  erw [appLE_id_apply'] at key
  exact key

/-- The morphism `Spec k[N'] ⟶ Spec k[N]` induced by `π` pulls the function `χ^λ` back to
`χ^{π λ}`. -/
private theorem appTop_chr_mapDomain {k : Type u} [Field k] {N N' : Type u} [AddCommMonoid N]
    [AddCommMonoid N'] (π : N →+ N') (χ : N) :
    (((bialgSpec (.of k)).map
      (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k π)).op).hom).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N χ)) =
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N'))).inv (AddMonoidAlgebra.of' k N' (π χ)) := by
  have := congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
     (AddMonoidAlgebra.mapDomainAlgHom k k π).toRingHom))
     (AddMonoidAlgebra.of' k N χ))
  refine Eq.trans (Eq.symm this) ?_
  show (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N'))).inv.hom
     ((AddMonoidAlgebra.mapDomainAlgHom k k π) (AddMonoidAlgebra.of' k N χ)) = _
  congr 1
  simp [AddMonoidAlgebra.of'_apply]

/-- **The restricted action.** Let `π : N →+ N'` be a homomorphism of commutative monoids and
`ρ : Spec k[N'] ⟶ Spec k[N]` the morphism of monoid schemes induced by `χ^λ ↦ χ^{π λ}`. For an
action `act` of `Spec k[N]` on the `k`-scheme `X`, the restricted action
`act' = act ∘ (ρ × id_X)` (`Mod.scalarRestriction ρ X`) satisfies:
(i) an equivariant `φ : X ⟶ Y` is equivariant for the restricted actions, and
`q ∘ act = q ∘ pr₂` implies `q ∘ act' = q ∘ pr₂`;
(ii) if `act⁻¹ W = pr₂⁻¹ W` then `act'⁻¹ W = pr₂⁻¹ W`, and a section over `W` homogeneous of
degree `λ` is homogeneous of degree `π λ` for `act'`;
(iii) for a `k`-point `h'` of `Spec k[N']`, `σ'_{h'} = σ_{ρ ∘ h'}`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_restricted_action"]
public theorem restrictedAction_spec_mapDomain {k : Type u} [Field k]
    {N N' : Type u} [AddCommMonoid N] [AddCommMonoid N'] (π : N →+ N')
    (X : Over (Spec (.of k))) [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X] :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the group `H' = Spec k[N']`
    let G' := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))
    -- `ρ : H' ⟶ H`, induced by `χ^λ ↦ χ^{π λ}`
    let ρ : G' ⟶ G := ((bialgSpec (.of k)).map
      (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k π)).op).hom
    -- `ρ` is a morphism of monoid objects, being the image of a bialgebra map
    haveI : IsMonHom ρ := Mon.Hom.isMonHom_hom _
    -- the restricted action `act' = act ∘ (ρ × id_X)`
    letI : ModObj G' X := Mod.scalarRestriction ρ X
    ModObj.smul (M := G') (X := X) = ρ ▷ X ≫ ModObj.smul (M := G) (X := X) ∧
    -- (i) equivariant morphisms stay equivariant
    (∀ (Y : Over (Spec (.of k))) [ModObj G Y] (φ : X ⟶ Y), IsModHom G φ →
      letI : ModObj G' Y := Mod.scalarRestriction ρ Y
      IsModHom G' φ) ∧
    -- (i) invariant morphisms stay invariant
    (∀ {Z : Scheme.{u}} (q : X.left ⟶ Z),
      (ModObj.smul (M := G) (X := X)).left ≫ q = (snd G X).left ≫ q →
      (ModObj.smul (M := G') (X := X)).left ≫ q = (snd G' X).left ≫ q) ∧
    -- (ii) stable opens stay stable
    (∀ W : X.left.Opens,
      (ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ W = (snd G X).left ⁻¹ᵁ W →
      (ModObj.smul (M := G') (X := X)).left ⁻¹ᵁ W = (snd G' X).left ⁻¹ᵁ W) ∧
    -- (ii) `A_λ` lies in the degree-`π λ` part for the restricted action
    (∀ (W : X.left.Opens) (χ : N),
      homogeneousSections χ X W ≤ homogeneousSections (π χ) X W) ∧
    -- (iii) `σ'_{h'} = σ_{ρ(h')}`
    (∀ h' : 𝟙_ (Over (Spec (.of k))) ⟶ G',
      lift (toUnit X ≫ h') (𝟙 X) ≫ ModObj.smul (M := G') (X := X) =
        lift (toUnit X ≫ h' ≫ ρ) (𝟙 X) ≫ ModObj.smul (M := G) (X := X)) := by
  intro G G' ρ
  haveI : IsMonHom ρ := Mon.Hom.isMonHom_hom _
  letI : ModObj G' X := Mod.scalarRestriction ρ X
  have hfst : ρ ▷ X ≫ fst G X = fst G' X ≫ ρ := whiskerRight_fst ρ X
  have hsnd : ρ ▷ X ≫ snd G X = snd G' X := whiskerRight_snd ρ X
  have hact : ModObj.smul (M := G') (X := X) = ρ ▷ X ≫ ModObj.smul (M := G) (X := X) := rfl
  refine ⟨hact, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y _ φ hφ
    letI : ModObj G' Y := Mod.scalarRestriction ρ Y
    have hactY : ModObj.smul (M := G') (X := Y) = ρ ▷ Y ≫ ModObj.smul (M := G) (X := Y) := rfl
    refine ⟨?_⟩
    have h : ModObj.smul (M := G) (X := X) ≫ φ = G ◁ φ ≫ ModObj.smul (M := G) (X := Y) :=
      hφ.smul_hom
    show ModObj.smul (M := G') (X := X) ≫ φ = G' ◁ φ ≫ ModObj.smul (M := G') (X := Y)
    rw [hact, hactY, Category.assoc, h, ← Category.assoc, ← Category.assoc, whisker_exchange]
  · intro Z q hq
    rw [hact, Over.comp_left, Category.assoc, hq, ← Category.assoc, ← Over.comp_left, hsnd]
  · intro W hW
    rw [hact, Over.comp_left, Scheme.Hom.comp_preimage, hW, ← Scheme.Hom.comp_preimage,
      ← Over.comp_left, hsnd]
  · intro W χ s hs
    have e1 : (ModObj.smul (M := G') (X := X)).left =
        (ρ ▷ X).left ≫ (ModObj.smul (M := G) (X := X)).left := by
      rw [hact, Over.comp_left]
    have e2 : (snd G' X).left = (ρ ▷ X).left ≫ (snd G X).left := by
      rw [← Over.comp_left, hsnd]
    have e3 : (ρ ▷ X).left ≫ (fst G X).left = (fst G' X).left ≫ ρ.left := by
      rw [← Over.comp_left, hfst, Over.comp_left]
    unfold homogeneousSections at hs ⊢
    change _ = _ at hs ⊢
    exact appLE_homogeneous_restrict _ _ _ _ _ _ ρ.left _ e1 e2 e3 _ _
      (appTop_chr_mapDomain (k := k) π χ) W s hs
  · intro h'
    rw [hact, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp

end MMP
