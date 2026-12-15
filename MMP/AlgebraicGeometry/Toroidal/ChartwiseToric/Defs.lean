module
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs

/-!
# Chartwise toric morphisms

Let `(B, D_B)` be an snc pair (`IsSNCPair`), `f : Y → B` a morphism from a normal variety `Y`,
`D_Y` a reduced divisor on `Y` and `ρ : X → Y` a morphism from a normal variety `X`. For a lattice
`N`, write `N_ℝ = ℝ ⊗ N`, and for a cone `σ ⊆ N_ℝ` write `X_σ` for its affine toric variety
(`affineToricVariety`), and write `pr_Z` for the projection of a fibre product onto its factor `Z`.
The morphism `ρ` is *chartwise toric over `(f, D_Y, D_B)`* if for every closed point `x ∈ X` there
are

* a toroidal chart of `f` with respect to `(D_Y, D_B)` at `ρ(x)` (`ToroidalChart`): an snc chart
  `q : V → B` of `(B, D_B)` at `f(ρ(x))` with `n` coordinates, a lattice `N`, a cone `σ ⊆ N_ℝ`, an
  étale morphism `p : W → Y ×_B V`, a point `w ∈ W` over `ρ(x)` and an étale morphism
  `c : W → X_σ ×_{𝔸^n} V`;
* a scheme `X'` with a morphism `ρ' : X' → X_σ`;
* an isomorphism of `W`-schemes `θ : X ×_Y W ≅ X' ×_{X_σ} W`, the fibre products being formed
  with `pr_Y ∘ p : W → Y` and with `pr_{X_σ} ∘ c : W → X_σ`;
* a smooth cone `τ ⊆ σ` (`PointedCone.IsSmooth`) with an open immersion `ι : X_τ → X'` such that
  `ρ' ∘ ι = X_{id_N}`, the toric morphism `X_τ → X_σ` induced by `id_N` (`toricMorphism`);
* a closed point `x̃` of `X ×_Y W` over `x` and over `w` with `pr_{X'}(θ(x̃)) ∈ ι(X_τ)`.

## Main definitions

* `IsChartwiseToric`: `ρ` is chartwise toric over `(f, D_Y, D_B)`.

## Implementation notes

* The fibre products are Mathlib's `CategoryTheory.Limits.pullback`, and `θ` is a morphism of
  `W`-schemes when `θ.hom ≫ pullback.snd _ _ = pullback.snd _ _`.
* The affine toric variety of a cone `τ ⊆ ℝ ⊗[ℤ] N` is `affineToricVariety` for the evaluation
  pairing `LinearMap.id` of `Module.Dual ℤ N` with `N`, and `X_{id_N}` is `toricMorphism` for
  `φ = id_N` with dual map `id`.
* The closed points are Mathlib's `closedPoints`.
* `IsChartwiseToric` does not assume that `(B, D_B)` is an snc pair, that `X` and `Y` are normal
  varieties, or that `D_Y` is reduced.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- `ρ : X ⟶ Y` is *chartwise toric over `(f, D_Y, D_B)`*: for every closed point `x` of `X`
there are a toroidal chart `C` of `f` with respect to `(D_Y, D_B)` at `ρ x`, with lattice `N`,
cone `σ`, étale neighbourhood `W` and base point `w`, a scheme `X'` with a morphism
`ρ' : X' ⟶ X_σ`, an isomorphism `θ : X ×_Y W ≅ X' ×_{X_σ} W` over `W`, a smooth cone `τ ≤ σ`
with an open immersion `ι : X_τ ⟶ X'` such that `ι ≫ ρ' = X_{id_N}`, and a closed point `x̃` of
`X ×_Y W` over `x` and `w` with `pr_{X'} (θ x̃) ∈ ι(X_τ)`. -/
@[expose, mmp "def_tsr_res2_chartwise_toric"]
public def IsChartwiseToric {k : Type u} [Field k] {X Y B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Divisor B) (f : Y ⟶ B) (DY : Divisor Y) (ρ : X ⟶ Y) : Prop :=
  ∀ x ∈ closedPoints X, ∃ C : ToroidalChart sB DB f DY (ρ.base x),
    letI := C.addCommGroup
    ∃ (X' : Scheme.{u})
      (ρ' : X' ⟶ affineToricVariety k ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))
      (θ : pullback ρ (C.p ≫ pullback.fst f C.q) ≅ pullback ρ' (C.c ≫ pullback.fst _ _)),
      θ.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∃ (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] C.N)) (hτ : τ ≤ C.σ), PointedCone.IsSmooth τ ∧
        ∃ ι : affineToricVariety k ℝ
            (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
            (τ : Set (ℝ ⊗[ℤ] C.N)) ⟶ X',
          IsOpenImmersion ι ∧
          ι ≫ ρ' = toricMorphism k ℝ
            (p := (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N))
            (p' := (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N))
            LinearMap.id LinearMap.id (fun _ _ => rfl)
            (fun v hv => by rw [LinearMap.baseChange_id]; exact hτ hv) ∧
          ∃ x' : ↥(pullback ρ (C.p ≫ pullback.fst f C.q)),
            x' ∈ closedPoints ((pullback ρ (C.p ≫ pullback.fst f C.q) : Scheme.{u})) ∧
            (pullback.fst ρ (C.p ≫ pullback.fst f C.q)).base x' = x ∧
            (pullback.snd ρ (C.p ≫ pullback.fst f C.q)).base x' = C.w ∧
            (θ.hom ≫ pullback.fst ρ' (C.c ≫ pullback.fst _ _)).base x' ∈ Set.range ι.base

end MMP
