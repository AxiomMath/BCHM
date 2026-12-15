module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.GradedEquivariant
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCoordinateRing

/-!
# Equivariance of morphisms between fibre products over affine spaces

Let `k` be a field, `N` a commutative monoid, `B` a `k`-scheme and `m ≥ 0`. For `s = 1, 2` let
`V_s ⊆ B` be an open subscheme, `E_s` a type, `u^{(s)}_e ∈ 𝒪(V_s)` (`e ∈ E_s`), `Q_s` a commutative
monoid, `θ_s : ℕ^{E_s} → Q_s` a homomorphism, and `M_s = V_s ×_{𝔸^{E_s}} Spec k[Q_s] × 𝔸^m` the
fibre product of `(u^{(s)}_e)_e : V_s → 𝔸^{E_s}` and `Spec k[θ_s]` times `𝔸^m`, with projections
`pr_{V_s}`, `ϖ_s` and the coordinates `z_1, …, z_m` of `𝔸^m`; for `q ∈ Q_s` write `χ^q ∈ k[Q_s]`
for the monomial of `q`. Let the diagonalizable group `H = Spec k[N]` act on `M_1` through a
homomorphism `χ : Q_1 → N`: the action commutes with `pr_{V_1}`, every `ϖ_1^* χ^q` is homogeneous
of degree `χ(q)` and the `z_l` are invariant; and let `H` act on `M_2` commuting with `pr_{V_2}`
and with invariant `z_l`. If `V_1` is affine and `φ : M_2 → M_1` satisfies
`pr_{V_1} ∘ φ = pr_{V_2}` as morphisms to `B`, `φ^* z_l = z_l` and `φ^* ϖ_1^* χ^q` is homogeneous
of degree `χ(q)` for every `q ∈ Q_1`, then `φ` is `H`-equivariant.

The scheme `M_1` is affine and `𝒪(M_1)` is generated over `k` by the `pr_{V_1}^* f`
(`f ∈ 𝒪(V_1)`), the `ϖ_1^* χ^q` and the `z_l`; each of these and its pullback by `φ` are
homogeneous of the same degree, so `isModHom_of_forall_mem_homogeneousSections` applies.

## Main results

* `isModHom_model_of_mem_homogeneousSections`: a morphism `φ : M_2 → M_1` over `B` with
  `φ^* z_l = z_l` and `φ^* ϖ_1^* χ^q` homogeneous of degree `χ(q)` is `H`-equivariant.

## Implementation notes

* `H` is `Spec k[N]` over `Spec k`, actions are `CategoryTheory.ModObj` structures on `M_1` and
  `M_2` viewed over `Spec k` through `B`, and equivariance is `CategoryTheory.IsModHom`. In `M_s`,
  `ℕ^E = E →₀ ℕ`, `𝔸^E = Spec k[ℕ^E]` and the coordinates of `𝔸^m` are indexed by `ULift (Fin m)`.
* `φ` is a morphism over `Spec k`; this is implied by `pr_{V_1} ∘ φ = pr_{V_2}`.
* [AK00] works over `ℂ` with `N = X(H)` for a finite subgroup `H` of a torus, both `V_s` affine
  and `H` acting on `M_2` through a character `χ_2 : Q_2 → X(H)`. Equivariance needs only that
  `V_1` is affine, and of the action on `M_2` only that it commutes with `pr_{V_2}` and fixes the
  `z_l`; so `k` is any field, `N` any commutative monoid, `V_2` any open, and the functions
  `ϖ_2^* χ^q` (`q ∈ Q_2`) on `M_2` need not be homogeneous.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

private lemma mem_homogeneousSections_zero_of_comp_eq {k : Type u} [Field k] {N : Type u}
    [AddCommMonoid N] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X] {W : Scheme.{u}}
    (h : X.left ⟶ W)
    (hh : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := X)).left ≫ h =
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left ≫ h)
    (f : Γ(W, ⊤)) : h.appTop f ∈ homogeneousSections (0 : N) X ⊤ := by
  unfold homogeneousSections
  have e : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (X := X)).left.appTop (h.appTop f) =
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left.appTop
        (h.appTop f) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, hh]
  refine (show _ = _ from ?_)
  dsimp only
  have h1 : (AddMonoidAlgebra.of' k N 0) = 1 := by
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.one_def]
  have h2 : (fst ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N 0)) = 1 := by
    have h3 : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N 0) =
        1 := by rw [h1, map_one]
    rw [h3]
    exact map_one _
  rw [h2]
  simp only [map_one, one_mul, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft]
  exact congrArg _ e

/-- **Morphisms of models respecting the monomials are equivariant.** Let `H = Spec k[N]` act on
the models `M_s = V_s ×_{𝔸^{E_s}} Spec k[Q_s] × 𝔸^m` (`s = 1, 2`) over a `k`-scheme `B`, with `V_1`
affine, commuting with the projections `pr_{V_s}` and fixing the coordinates `z_l` of `𝔸^m`, and on
`M_1` through `χ : Q_1 → N` on the monomials `ϖ_1^* χ^q`. If `φ : M_2 ⟶ M_1` satisfies
`pr_{V_1} ∘ φ = pr_{V_2}`, `φ^* z_l = z_l` and `φ^* ϖ_1^* χ^q` is homogeneous of degree `χ(q)`,
then `φ` is `H`-equivariant. -/
@[mmp "lem_tzn1_qt_drop_units_model_equivariant"]
public theorem isModHom_model_of_mem_homogeneousSections {k : Type u} [Field k]
    {N : Type u} [AddCommMonoid N] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    {V₁ V₂ : B.Opens} (hV₁ : IsAffineOpen V₁) {E₁ E₂ : Type u}
    (u₁ : E₁ → Γ(B, V₁)) (u₂ : E₂ → Γ(B, V₂))
    {Q₁ Q₂ : Type u} [AddCommMonoid Q₁] [AddCommMonoid Q₂]
    (θ₁ : (E₁ →₀ ℕ) →+ Q₁) (θ₂ : (E₂ →₀ ℕ) →+ Q₂) (χ : Q₁ →+ N) (m : ℕ) :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the morphisms `u^{(s)} : V_s ⟶ 𝔸^{E_s}`
    let a₁ : V₁.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E₁ →₀ ℕ))) :=
      V₁.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V₁.ι ≫ sB).appTop).hom
          fun e : E₁ ↦ V₁.topIso.inv (u₁ e)) :
          CommRingCat.of (AddMonoidAlgebra k (E₁ →₀ ℕ)) ⟶ Γ(V₁.toScheme, ⊤))
    let a₂ : V₂.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E₂ →₀ ℕ))) :=
      V₂.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V₂.ι ≫ sB).appTop).hom
          fun e : E₂ ↦ V₂.topIso.inv (u₂ e)) :
          CommRingCat.of (AddMonoidAlgebra k (E₂ →₀ ℕ)) ⟶ Γ(V₂.toScheme, ⊤))
    -- the morphisms `Spec k[θ_s] : Spec k[Q_s] ⟶ 𝔸^{E_s}`
    let c₁ : Spec (.of (AddMonoidAlgebra k Q₁)) ⟶ Spec (.of (AddMonoidAlgebra k (E₁ →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ₁))
    let c₂ : Spec (.of (AddMonoidAlgebra k Q₂)) ⟶ Spec (.of (AddMonoidAlgebra k (E₂ →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ₂))
    -- the projections `pr_{V_s} : M_s ⟶ V_s ⊆ B`
    let prV₁ : 𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ⟶ B :=
      (𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ↘ pullback a₁ c₁) ≫ pullback.fst a₁ c₁ ≫ V₁.ι
    let prV₂ : 𝔸(ULift.{u} (Fin m); pullback a₂ c₂) ⟶ B :=
      (𝔸(ULift.{u} (Fin m); pullback a₂ c₂) ↘ pullback a₂ c₂) ≫ pullback.fst a₂ c₂ ≫ V₂.ι
    -- the projection `ϖ_1 : M_1 ⟶ Spec k[Q_1]`
    let prQ₁ : 𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ⟶ Spec (.of (AddMonoidAlgebra k Q₁)) :=
      (𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ↘ pullback a₁ c₁) ≫ pullback.snd a₁ c₁
    ∀ [ModObj G (Over.mk (prV₁ ≫ sB))] [ModObj G (Over.mk (prV₂ ≫ sB))],
      -- `H` acts on `M_1` through `χ`
      (ModObj.smul (M := G) (X := Over.mk (prV₁ ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ↘ pullback a₁ c₁) ≫ pullback.fst a₁ c₁ =
        (snd G (Over.mk (prV₁ ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ↘ pullback a₁ c₁) ≫ pullback.fst a₁ c₁ →
      (∀ q : Q₁, prQ₁.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q₁))).inv
          (AddMonoidAlgebra.of' k Q₁ q)) ∈ homogeneousSections (χ q) (Over.mk (prV₁ ≫ sB)) ⊤) →
      (∀ l : ULift.{u} (Fin m), AffineSpace.coord (pullback a₁ c₁) l ∈
          homogeneousSections (0 : N) (Over.mk (prV₁ ≫ sB)) ⊤) →
      -- `H` acts on `M_2` trivially on `V_2` and on `𝔸^m`
      (ModObj.smul (M := G) (X := Over.mk (prV₂ ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a₂ c₂) ↘ pullback a₂ c₂) ≫ pullback.fst a₂ c₂ =
        (snd G (Over.mk (prV₂ ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a₂ c₂) ↘ pullback a₂ c₂) ≫ pullback.fst a₂ c₂ →
      (∀ l : ULift.{u} (Fin m), AffineSpace.coord (pullback a₂ c₂) l ∈
          homogeneousSections (0 : N) (Over.mk (prV₂ ≫ sB)) ⊤) →
      ∀ φ : Over.mk (prV₂ ≫ sB) ⟶ Over.mk (prV₁ ≫ sB),
        -- `pr_{V_1} ∘ φ = pr_{V_2}`
        φ.left ≫ prV₁ = prV₂ →
        -- `φ^* z_l = z_l`
        (∀ l : ULift.{u} (Fin m),
          φ.left.appTop (AffineSpace.coord (pullback a₁ c₁) l) =
          AffineSpace.coord (pullback a₂ c₂) l) →
        -- `φ^* ϖ_1^* χ^q` is homogeneous of degree `χ(q)`
        (∀ q : Q₁, φ.left.appTop (prQ₁.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q₁))).inv
            (AddMonoidAlgebra.of' k Q₁ q))) ∈
          homogeneousSections (χ q) (Over.mk (prV₂ ≫ sB)) ⊤) →
        IsModHom G φ := by
  intro G a₁ a₂ c₁ c₂ prV₁ prV₂ prQ₁ _ _ hact₁ hχ₁ hz₁ hact₂ hz₂ φ hφ hφz hφχ
  have hmodel := IsAffineOpen.coordinateRing_affineSpace_pullback sB hV₁ u₁ θ₁
    (ULift.{u} (Fin m))
  dsimp only at hmodel
  obtain ⟨hAff, -, hgen⟩ := hmodel
  haveI : IsAffine (Over.mk (prV₁ ≫ sB)).left := hAff
  refine isModHom_of_forall_mem_homogeneousSections (M := N) φ
    (Set.range ((𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ↘ pullback a₁ c₁) ≫
        pullback.fst a₁ c₁).appTop ∪
      Set.range (fun q : Q₁ => prQ₁.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q₁))).inv
        (AddMonoidAlgebra.of' k Q₁ q))) ∪
      Set.range (AffineSpace.coord (pullback a₁ c₁))) ?_ ?_
  · rw [eq_top_iff]
    refine (le_of_eq hgen.symm).trans (Subring.closure_mono ?_)
    rintro x (((⟨c, rfl⟩ | ⟨f, rfl⟩) | ⟨q, rfl⟩) | ⟨l, rfl⟩)
    · have e : prV₁ ≫ sB = ((𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ↘ pullback a₁ c₁) ≫
          pullback.fst a₁ c₁) ≫ V₁.ι ≫ sB := by simp [prV₁]
      exact Or.inl ⟨c, congrArg
        (fun h => ((Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop h).hom c) e⟩
    · exact Or.inr (Or.inl (Or.inl ⟨f, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨q, rfl⟩))
    · exact Or.inr (Or.inr ⟨l, rfl⟩)
  · rintro s ((⟨f, rfl⟩ | ⟨q, rfl⟩) | ⟨l, rfl⟩)
    · refine ⟨0, mem_homogeneousSections_zero_of_comp_eq (X := Over.mk (prV₁ ≫ sB)) _
        hact₁ f, ?_⟩
      have e : φ.left.appTop (((𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ↘ pullback a₁ c₁) ≫
          pullback.fst a₁ c₁).appTop f) = (φ.left ≫ ((𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ↘
            pullback a₁ c₁) ≫ pullback.fst a₁ c₁)).appTop f := by
        rw [Scheme.Hom.comp_appTop]; rfl
      rw [e]
      refine mem_homogeneousSections_zero_of_comp_eq (X := Over.mk (prV₂ ≫ sB)) _ ?_ f
      rw [← cancel_mono V₁.ι]
      have e1 : φ.left ≫ (𝔸(ULift.{u} (Fin m); pullback a₁ c₁) ↘ pullback a₁ c₁) ≫
          pullback.fst a₁ c₁ ≫ V₁.ι = prV₂ := hφ
      have h2 := congrArg (· ≫ V₂.ι) hact₂
      simp only [Category.assoc] at h2 ⊢
      rw [e1]
      exact h2
    · exact ⟨χ q, hχ₁ q, hφχ q⟩
    · exact ⟨0, hz₁ l, by rw [hφz l]; exact hz₂ l⟩

end MMP
