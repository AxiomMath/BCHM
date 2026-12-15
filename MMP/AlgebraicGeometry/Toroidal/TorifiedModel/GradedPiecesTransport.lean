module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux
import all MMP.AlgebraicGeometry.DiagonalizableAction.InvariantsFG

/-!
# Graded pieces along an equivariant isomorphism

Let the diagonalizable group `H = Spec k[N]` act on a `k`-scheme `X₁` by `act₁`, and let
`β : X₁ ⟶ X₂` be an isomorphism of `k`-schemes. Then `act₂ = β ∘ act₁ ∘ (id_H × β⁻¹)` is an action
of `H` on `X₂`, and it is the only action for which `β` is `H`-equivariant: equivariance says
`act₂ ∘ (id_H × β) = β ∘ act₁`, and `id_H × β` is an isomorphism.

For any action on `X₂` making `β` equivariant, pulling back along `β` maps the sections of
`X₂` homogeneous of degree `λ` bijectively onto those of `X₁`. Consequently, for characters
`λ_1, …, λ_n` and the ideals `I_i = ∏_j 𝒪(X_i)_{λ_j} 𝒪(X_i)`, the ring isomorphism `β^*` maps
`I₂` onto `I₁`, and the ideal sheaves they generate satisfy `β⁻¹ I₂ · 𝒪_{X₁} = I₁`.

## Main results

* `existsUnique_modObj_isModHom_and_map_homogeneousSections`: the action transported along an
  isomorphism is the unique one making it equivariant, and an equivariant isomorphism identifies
  graded pieces, the ideals `∏_j 𝒪(X)_{λ_j} 𝒪(X)` and the ideal sheaves they generate.

## Implementation notes

* `H` is the diagonalizable group `Spec k[N]` of a commutative monoid `N`, viewed over `Spec k`, as
  in `homogeneousSections`; [AT] treat a finite subgroup `H` of the torus over `ℂ`, with
  `N = X(H)`. Actions are `CategoryTheory.ModObj` structures and equivariance is
  `CategoryTheory.IsModHom`; the transported action `act₂` is `CategoryTheory.ModObj.ofIso` applied
  to the identity of `H` and to `asIso β`.
* [AT] take `X₁` affine; the statement holds for any `k`-scheme, the graded pieces being those
  of the global sections `Γ(X_i, ⊤)` and `I_i` being the ideal sheaf
  `Scheme.IdealSheafData.ofIdealTop` of the ideal `∏_j 𝒪(X_i)_{λ_j} 𝒪(X_i)` of `Γ(X_i, ⊤)`.
  The scheme-theoretic preimage `β⁻¹ I₂ · 𝒪_{X₁}` is `Scheme.IdealSheafData.comap`.
* Since `β^*` is a ring isomorphism, "maps bijectively onto" is the equality of the image of the
  graded piece of `X₂` with the graded piece of `X₁`.

## References

* [AT]: D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*, arXiv:1407.2629, the model case of torification
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- An equivariant isomorphism intertwines the actions through the inverse. -/
private theorem smul_eq_of_isModHom {k : Type u} [Field k]
    {N : Type u} [AddCommMonoid N] {X₁ X₂ : Over (Spec (.of k))}
    [i₁ : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X₁]
    [i₂ : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X₂]
    (β : X₁ ⟶ X₂) [IsIso β]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) β] :
    i₂.smul = ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ◁ (asIso β).inv ≫
      i₁.smul ≫ (asIso β).hom := by
  have h : i₁.smul ≫ β = (((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ◁ β) ≫
      i₂.smul := IsModHom.smul_hom
  simp only [asIso_inv, asIso_hom]
  rw [h, ← Category.assoc, ← whiskerLeft_comp, IsIso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- Along an equivariant isomorphism, `β^*` maps graded pieces onto graded pieces. -/
private theorem map_homogeneousSections_of_isModHom {k : Type u} [Field k]
    {N : Type u} [AddCommMonoid N] {X₁ X₂ : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X₁]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X₂]
    (β : X₁ ⟶ X₂) [IsIso β]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) β] (χ : N) :
    (homogeneousSections χ X₂ ⊤).map β.left.appTop.hom.toAddMonoidHom =
      homogeneousSections χ X₁ ⊤ := by
  have hiff := fun y => mem_homogeneousSections_top_iff_of_smul_eq χ X₁ X₂ (asIso β)
    (smul_eq_of_isModHom β) y
  have hbij : Function.Bijective β.left.appTop.hom := by
    have : IsIso β.left := inferInstance
    have : IsIso β.left.appTop := by
      have := Scheme.Γ.map_isIso β.left.op
      exact this
    exact ConcreteCategory.bijective_of_isIso β.left.appTop
  ext x
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (hiff y).1 hy
  · intro hx
    obtain ⟨y, rfl⟩ := hbij.2 x
    exact ⟨y, (hiff y).2 hx, rfl⟩

/-- **Graded pieces along an equivariant isomorphism.** Let `H = Spec k[N]` act on the
`k`-scheme `X₁` and let `β : X₁ ⟶ X₂` be an isomorphism of `k`-schemes. Then there is exactly one
action of `H` on `X₂` for which `β` is `H`-equivariant (namely `β ∘ act₁ ∘ (id_H × β⁻¹)`). For
any action on `X₂` making `β` equivariant and every `λ ∈ N`, `β^*` maps `𝒪(X₂)_λ` onto
`𝒪(X₁)_λ`; consequently, for `λ_1, …, λ_n ∈ N` and `I_i = ∏_j 𝒪(X_i)_{λ_j} 𝒪(X_i)`, one has
`β^*(I₂) 𝒪(X₁) = I₁`, and `β⁻¹ I₂ · 𝒪_{X₁} = I₁` for the ideal sheaves they generate. -/
@[mmp "lem_tzn1_qt_model_torific_graded_transport"]
public theorem existsUnique_modObj_isModHom_and_map_homogeneousSections {k : Type u} [Field k]
    {N : Type u} [AddCommMonoid N] {X₁ X₂ : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X₁]
    (β : X₁ ⟶ X₂) [IsIso β] :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the transported action is the unique one making `β` equivariant
    (∃! _ : ModObj G X₂, IsModHom G β) ∧
    ∀ [ModObj G X₂], IsModHom G β →
      -- `β^*` maps `𝒪(X₂)_λ` onto `𝒪(X₁)_λ`
      (∀ χ : N, (homogeneousSections χ X₂ ⊤).map β.left.appTop.hom.toAddMonoidHom =
        homogeneousSections χ X₁ ⊤) ∧
      ∀ {n : ℕ} (l : Fin n → N),
        -- `β^*(I₂) 𝒪(X₁) = I₁`
        Ideal.map β.left.appTop.hom
            (∏ j, Ideal.span (homogeneousSections (l j) X₂ ⊤ : Set Γ(X₂.left, ⊤))) =
          ∏ j, Ideal.span (homogeneousSections (l j) X₁ ⊤ : Set Γ(X₁.left, ⊤)) ∧
        -- `β⁻¹ I₂ · 𝒪_{X₁} = I₁`
        (Scheme.IdealSheafData.ofIdealTop
            (∏ j, Ideal.span (homogeneousSections (l j) X₂ ⊤ : Set Γ(X₂.left, ⊤)))).comap
            β.left =
          Scheme.IdealSheafData.ofIdealTop
            (∏ j, Ideal.span (homogeneousSections (l j) X₁ ⊤ : Set Γ(X₁.left, ⊤))) := by
  intro G
  refine ⟨?_, ?_⟩
  · haveI : IsMonHom (Iso.refl G).hom := inferInstanceAs (IsMonHom (𝟙 G))
    letI inst2 : ModObj G X₂ := ModObj.ofIso (Iso.refl G) (asIso β)
    refine ⟨inst2, ?_, ?_⟩
    · refine ⟨?_⟩
      have hsm : inst2.smul = G ◁ (asIso β).inv ≫ ModObj.smul (M := G) (X := X₁) ≫
          (asIso β).hom := by
        show (MonoidalLeftAction.actionHom (Iso.refl G).inv (asIso β).inv) ≫ _ ≫ _ = _
        simp [MonoidalLeftAction.actionHom_def]
      show ModObj.smul (M := G) (X := X₁) ≫ β = (G ◁ β) ≫ inst2.smul
      rw [hsm]
      simp
    · intro i₂ hi₂
      exact ModObj.ext _ _ ((smul_eq_of_isModHom β (i₂ := i₂)))
  · intro i₂ hβ
    refine ⟨fun χ => map_homogeneousSections_of_isModHom β χ, ?_⟩
    intro n l
    have hmap : ∀ j, Ideal.map β.left.appTop.hom
        (Ideal.span (homogeneousSections (l j) X₂ ⊤ : Set Γ(X₂.left, ⊤))) =
        Ideal.span (homogeneousSections (l j) X₁ ⊤ : Set Γ(X₁.left, ⊤)) := by
      intro j
      rw [Ideal.map_span]
      congr 1
      rw [← map_homogeneousSections_of_isModHom β (l j)]
      exact (AddSubgroup.coe_map β.left.appTop.hom.toAddMonoidHom
        (homogeneousSections (l j) X₂ ⊤)).symm
    have hprod : Ideal.map β.left.appTop.hom
        (∏ j, Ideal.span (homogeneousSections (l j) X₂ ⊤ : Set Γ(X₂.left, ⊤))) =
        ∏ j, Ideal.span (homogeneousSections (l j) X₁ ⊤ : Set Γ(X₁.left, ⊤)) := by
      have : ∀ s : Finset (Fin n), Ideal.map β.left.appTop.hom
          (∏ j ∈ s, Ideal.span (homogeneousSections (l j) X₂ ⊤ : Set Γ(X₂.left, ⊤))) =
          ∏ j ∈ s, Ideal.span (homogeneousSections (l j) X₁ ⊤ : Set Γ(X₁.left, ⊤)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [Ideal.one_eq_top, Ideal.map_top]
        | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, Ideal.map_mul,
            hmap, ih]
      exact this Finset.univ
    refine ⟨hprod, ?_⟩
    rw [← Ideal.span_eq (∏ j, Ideal.span (homogeneousSections (l j) X₂ ⊤ : Set Γ(X₂.left, ⊤))),
      Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image', ← Ideal.map_span,
      Ideal.span_eq, hprod]

end MMP

end
