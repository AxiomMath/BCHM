module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.Algebra.Monoid.ToricMonoid

/-!
# Toroidal charts over an SNC base

Let $(B, D_B)$ be an SNC base over a field `k` (`IsSNCBase`), `W` a scheme, $D_W ⊆ W$ a reduced
closed subscheme, `f : W → B` a morphism and `w ∈ W`. A *toroidal chart of $(W, D_W, f)$ at `w`*
consists of

* a base chart `(V, u_1, …, u_r)` of $(B, D_B)$ at `f(w)` (`IsBaseChart`);
* a toric monoid `Q` (`IsToricAddMonoid`) and a monoid homomorphism `θ : ℕ^r → Q` such that
  `θᵍᵖ : ℤ^r → Qᵍᵖ` is injective and no `θ(e_i)` is a unit of `Q`;
* an integer `m ≥ 0`;
* an étale morphism `φ : U → W` with `w ∈ φ(U)` and `f(φ(U)) ⊆ V`;
* an étale morphism `ψ : U → M := V ×_{𝔸^r} 𝔸_Q × 𝔸^m`, the fibre product being formed with
  `u : V → 𝔸^r` and with the morphism `𝔸_Q → 𝔸^r` induced by `θ`,

such that `pr_V ∘ ψ = f ∘ φ` and $φ⁻¹(D_W) = ψ⁻¹(V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m)$ as closed subschemes of
`U`.

## Main definitions

* `ToroidalChartOverBase`: the type of toroidal charts of $(W, D_W, f)$ at `w`.

## Implementation notes

* As in `IsBaseChart`, `ℕ^r` is the monoid `ULift (Fin r) →₀ ℕ`, `𝔸^r = 𝔸_{ℕ^r}` is `Spec k[ℕ^r]`
  and the morphism `u : V → 𝔸^r` is `V.toSpecΓ ≫ Spec.map φ_u` with
  `φ_u : k[x_1, …, x_r] → Γ(V, 𝒪_V)` the `k`-algebra map `x_i ↦ u_i`. The basis vector `e_i` is
  `Finsupp.single i 1`.
* `𝔸_Q` is `Spec k[Q]` and `𝔸_Q → 𝔸^r` is `Spec.map` of `AddMonoidAlgebra.mapDomainRingHom k θ`.
  The group completion `θᵍᵖ` is `Algebra.GrothendieckAddGroup.lift (of ∘ θ)`, and "`θ(e_i)` is
  not a unit" is `¬ IsAddUnit (θ e_i)`.
* The product with `𝔸^m` is the relative affine space `𝔸(ULift (Fin m); V ×_{𝔸^r} 𝔸_Q)`, whose
  coordinates `AlgebraicGeometry.AffineSpace.coord` are the functions `z_1, …, z_m`, and the
  projection `pr_V : M → V` is the structure morphism of the affine space followed by the first
  projection of the fibre product. Since `f ∘ φ` lands in the open subscheme `V`, the condition
  `pr_V ∘ ψ = f ∘ φ` is stated after composing with the inclusion `V.ι : V → B`.
* Closed subschemes are recorded by their ideal sheaves, scheme-theoretic preimages by
  `Scheme.IdealSheafData.comap`. The boundary `∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m` of the model is the
  scheme-theoretic preimage of `∂𝔸_Q` (`monoidToricBoundary`) under the projection `M → 𝔸_Q`. Since
  $D_W$ and `∂M` are reduced and `φ`, `ψ` are étale, both preimages are reduced, so the equality of
  ideal sheaves is equivalent to the equality of supports.
* The standing assumptions — $(B, D_B)$ an SNC base and $D_W$ reduced — are not part of the
  structure; they are hypotheses of the results about toroidal charts. The base field is an
  arbitrary field `k`; Abramovich and Karu work over `k = ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- A *toroidal chart of $(W, D_W, f)$ at `w`* over the base $(B, D_B)$: a base chart
`(V, u_1, …, u_r)` at `f w`, a toric monoid `Q` with a homomorphism `θ : ℕ^r → Q` whose group
completion is injective and which sends no basis vector to a unit, an integer `m`, an étale
morphism `φ : U ⟶ W` whose image contains `w` and is mapped into `V` by `f`, and an étale morphism
`ψ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` with `pr_V ∘ ψ = f ∘ φ` and
$φ⁻¹(D_W) = ψ⁻¹(V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m)$. -/
@[mmp "def_tzn1_toroidal_chart"]
public structure ToroidalChartOverBase {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (w : W) where
  /-- The open set of the base chart. -/
  V : B.Opens
  /-- The number of functions of the base chart. -/
  r : ℕ
  /-- The functions `u_1, …, u_r` of the base chart. -/
  u : Fin r → Γ(B, V)
  /-- `(V, u_1, …, u_r)` is a base chart at `f w`. -/
  isBaseChart : IsBaseChart sB DB (f.base w) V u
  /-- The toric monoid `Q`. -/
  Q : Type u
  [addCommMonoid : AddCommMonoid Q]
  [isToricAddMonoid : IsToricAddMonoid Q]
  /-- The homomorphism `θ : ℕ^r → Q`. -/
  θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q
  /-- `θᵍᵖ` is injective. -/
  injective_gp : Function.Injective
    (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ))
  /-- No basis vector `e_i` is sent to a unit of `Q`. -/
  not_isAddUnit (i : ULift.{u} (Fin r)) : ¬ IsAddUnit (θ (Finsupp.single i 1))
  /-- The number `m` of extra coordinates. -/
  m : ℕ
  /-- The source of the étale maps. -/
  U : Scheme.{u}
  /-- The étale morphism `φ : U ⟶ W`. -/
  φ : U ⟶ W
  /-- `φ` is étale. -/
  etale_φ : Etale φ
  /-- `w ∈ φ(U)`. -/
  mem_range : w ∈ Set.range φ.base
  /-- `f(φ(U)) ⊆ V`. -/
  range_subset : Set.range (φ ≫ f).base ⊆ (V : Set B)
  /-- The étale morphism `ψ : U ⟶ V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. -/
  ψ : U ⟶ 𝔸(ULift.{u} (Fin m); pullback
    (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom fun i : ULift.{u} (Fin r) ↦
          V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))
  /-- `ψ` is étale. -/
  etale_ψ : Etale ψ
  /-- `pr_V ∘ ψ = f ∘ φ`. -/
  pr_comp_ψ : ψ ≫ (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.fst
    (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom fun i : ULift.{u} (Fin r) ↦
          V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) ≫ V.ι = φ ≫ f
  /-- $φ⁻¹(D_W) = ψ⁻¹(V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m)$ as closed subschemes of `U`. -/
  comap_eq : DW.comap φ = ((monoidToricBoundary k Q).comap
    ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom
          ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom fun i : ULift.{u} (Fin r) ↦
            V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))).comap ψ

attribute [instance] ToroidalChartOverBase.addCommMonoid ToroidalChartOverBase.isToricAddMonoid

end MMP
