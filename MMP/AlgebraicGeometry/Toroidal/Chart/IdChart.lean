module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Toroidal charts with an identity étale morphism

Let `k` be a field, `B` a scheme over `k` with a divisor `D_B`, `f : W → B` a morphism of schemes,
`D_W ⊆ W` a closed subscheme and `w ∈ W`. For a toric monoid `Q` write `𝔸_Q = Spec k[Q]` for the
affine toric variety of `Q` and `∂𝔸_Q` for its toric boundary. For `r ≥ 0` write `ℕ^r` for the
monoid `ULift (Fin r) →₀ ℕ` and `𝔸^r = 𝔸_{ℕ^r}` for affine `r`-space over `k`; likewise `𝔸^m`
for `m ≥ 0`. A toroidal chart `c = (V, u, Q, θ, m, φ, ψ)` (`MMP.ToroidalChartOverBase`) of
`(W, D_W, f)` at `w` consists of a base chart `(V, u)` (`MMP.IsBaseChart`) of `(B, D_B)` at
`f(w)`, that is an open `V ⊆ B` with functions `u = (u_1, …, u_r)` on `V`, which give a morphism
`V → 𝔸^r`; a toric monoid `Q` with a homomorphism `θ : ℕ^r → Q`, which gives a morphism
`𝔸_Q → 𝔸^r`; an integer `m ≥ 0`; and, for a scheme `U`, étale morphisms `φ : U → W` and
`ψ : U → M` with `w` in the image of `φ`, where `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` has projection
`pr_V : M → V` and boundary `∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m`, such that `f ∘ φ` maps `U` into `V`,
`pr_V ∘ ψ = f ∘ φ` and `φ⁻¹(D_W) = ψ⁻¹(∂M)`.

For every toroidal chart `c = (V, u, Q, θ, m, φ, ψ)` of `(W, D_W, f)` at `w` and every `x ∈ U`,
the data `(V, u, Q, θ, m, 𝟙 U, ψ)` obtained by replacing `φ` with the identity of `U` form a
toroidal chart of `(U, φ⁻¹(D_W), f ∘ φ)` at `x`. In particular `(V, u)` is a base chart at
`(f ∘ φ)(x)`, since a base chart at one point of `V` is one at every point of `V`.

## Main results

* `MMP.ToroidalChartOverBase.id_chart_conditions`: for a toroidal chart
  `c = (V, u, Q, θ, m, φ, ψ)` of `(W, D_W, f)` at `w`, the data `(V, u, Q, θ, m, 𝟙 U, ψ)`
  satisfy the conditions of a toroidal chart of `(U, φ⁻¹(D_W), f ∘ φ)` at every point of `U`.

## Implementation notes

* A toroidal chart is a structure carrying data, so the assertion that `(V, u, Q, θ, m, 𝟙 U, ψ)`
  is a toroidal chart of `(U, φ⁻¹(D_W), f ∘ φ)` at `x` is stated as the conjunction of the
  conditions of `MMP.ToroidalChartOverBase` that involve `𝟙 U`, `φ⁻¹(D_W)`, `f ∘ φ` or `x`: the
  base chart condition at `(f ∘ φ)(x)`, `x` lying in the range of `𝟙 U`, `(f ∘ φ)(U) ⊆ V`,
  `pr_V ∘ ψ = (f ∘ φ) ∘ 𝟙 U` and `(𝟙 U)⁻¹(φ⁻¹(D_W)) = ψ⁻¹(V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m)`. The
  remaining conditions of `MMP.ToroidalChartOverBase` — injectivity of the group completion
  of `θ`, no `θ(e_i)` a unit for the standard basis `e_i` of `ℕ^r`, `ψ` étale — involve
  only the unchanged data `V`, `u`, `Q`, `θ`, `m`, `ψ` and hold for `c`, and `𝟙 U` is étale.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- Let `c = (V, u, Q, θ, m, φ, ψ)` be a toroidal chart of `(W, D_W, f)` at `w`, with étale
morphisms `φ : U → W` and `ψ : U → M`. For every `x ∈ U`, the data `(V, u, Q, θ, m, 𝟙 U, ψ)`
satisfy the conditions of a toroidal chart of `(U, φ⁻¹(D_W), f ∘ φ)` at `x`: `(V, u)` is a base
chart at `(f ∘ φ)(x)`, `x` lies in the range of `𝟙 U`, `f ∘ φ` maps `U` into `V`,
`pr_V ∘ ψ = (f ∘ φ) ∘ 𝟙 U`, and `(𝟙 U)⁻¹(φ⁻¹(D_W)) = ψ⁻¹(V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m)`. -/
@[mmp "lem_tzn1_log_derivations_chart_source_chart"]
public theorem ToroidalChartOverBase.id_chart_conditions {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) :
    let a : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤))
    let b : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    IsBaseChart sB DB ((c.φ ≫ f).base x) c.V c.u ∧
      x ∈ Set.range (𝟙 c.U : c.U ⟶ c.U).base ∧
      Set.range (𝟙 c.U ≫ c.φ ≫ f).base ⊆ (c.V : Set B) ∧
      c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫ c.V.ι =
        𝟙 c.U ≫ c.φ ≫ f ∧
      (DW.comap c.φ).comap (𝟙 c.U) = ((monoidToricBoundary k c.Q).comap
        ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b)).comap
          c.ψ := by
  dsimp only
  refine ⟨⟨c.range_subset ⟨x, rfl⟩, c.isBaseChart.smooth,
    c.isBaseChart.comap_monoidToricBoundary⟩, ⟨x, rfl⟩, ?_, ?_, ?_⟩
  · simpa using c.range_subset
  · simpa using c.pr_comp_ψ
  · simpa using c.comap_eq

end MMP
