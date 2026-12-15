module
public import MMP.AlgebraicGeometry.Toroidal.SharpChart.SharpMonoid
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Sharp charts of a log smooth scheme

Let `k` be a field, let `B` be a `k`-scheme with a divisor `D_B`, let `W` be a scheme with a closed
subscheme `D_W ⊆ W`, let `f : W → B` be a morphism, and let `w ∈ W`. A toroidal chart of
`(W, D_W, f)` at `w` (`ToroidalChartOverBase`) consists of a base chart `(V, u_1, …, u_r)` of
`(B, D_B)` at `f(w)`, a toric monoid `Q`, a homomorphism `θ : ℕ^r → Q`, an integer `m ≥ 0` and
étale morphisms `φ : U → W` and `ψ : U → M`, where `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` and `𝔸_Q = Spec k[Q]`.
For `q ∈ Q`, write `χ^q` for the monomial of `k[Q]` with exponent `q`, regarded as a function on
`M`. A *sharp chart of `(W, D_W, f)` at `w`* is a toroidal chart of `(W, D_W, f)` at `w` together
with a point `x̃ ∈ U` with `φ(x̃) = w`, such that

* `Q` is sharp (`IsSharpAddMonoid`),
* every `u_i`, `1 ≤ i ≤ r`, vanishes at `f(w)`, and
* every monomial `χ^q`, `q ∈ Q ∖ {0}`, vanishes at `ψ(x̃)`.

## Main definitions

* `SharpChartOverBase`: the type of sharp charts of `(W, D_W, f)` at `w`.

## Implementation notes

* A section `s ∈ Γ(V, 𝒪)` vanishes at a point `b ∈ V` when its image in the residue field `κ(b)`
  is zero, i.e. when `b` is not in the basic open set `D(s)`.
  `SharpChartOverBase.not_mem_basicOpen_u` and `SharpChartOverBase.not_mem_basicOpen_monomial`
  express vanishing as non-membership in a basic open set. Since `f(w) ∈ V` (`IsBaseChart.mem`),
  `f(w) ∉ D(u_i)` says exactly that `u_i(f(w)) = 0`.
* On `M`, `χ^q` is the pullback of `AddMonoidAlgebra.of' k Q q` on `𝔸_Q` along the projection
  `M → 𝔸_Q`, so `χ^q(ψ(x̃)) = 0` holds exactly when the image of `x̃` in `𝔸_Q` does not lie in the
  basic open set of `AddMonoidAlgebra.of' k Q q`, regarded as a global section of `𝔸_Q` through
  `AlgebraicGeometry.Scheme.ΓSpecIso`.
* Abramovich, Temkin and Włodarczyk define sharp charts when `(B, D_B)` is an SNC base
  (`IsSNCBase`) and `(W, D_W, f)` is log smooth over `B` (`IsLogSmoothOver`); the definition does
  not need these hypotheses, and `SharpChartOverBase` does not include them.

## References

* D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- A *sharp chart of `(W, D_W, f)` at `w`*: a toroidal chart at `w`, with base chart `(V, u)`,
toric monoid `Q` and étale morphisms `φ : U ⟶ W` and `ψ`, together with a point `x̃ ∈ U` with
`φ x̃ = w`, such that `Q` is sharp, each `u_i` vanishes at `f w`, and each monomial `χ^q` of `k[Q]`
with `q ≠ 0` vanishes at `ψ x̃`. -/
@[mmp "def_tzn1_or_sharp_chart"]
public structure SharpChartOverBase {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    (w : W) extends ToroidalChartOverBase sB DB f DW w where
  /-- A point `x̃ ∈ U`. -/
  x : U
  /-- `φ x̃ = w`. -/
  φ_x : φ.base x = w
  /-- `Q` is sharp. -/
  isSharpAddMonoid : IsSharpAddMonoid Q
  /-- Each `u_i` vanishes at `f w`. -/
  not_mem_basicOpen_u (i : Fin r) : f.base w ∉ B.basicOpen (u i)
  /-- Each monomial `χ^q`, `q ≠ 0`, vanishes at `ψ x̃`. -/
  not_mem_basicOpen_monomial (q : Q) (hq : q ≠ 0) :
    (ψ ≫ (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom fun i
          : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))).base x ∉
      (Spec (.of (AddMonoidAlgebra k Q))).basicOpen
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))

attribute [instance] SharpChartOverBase.isSharpAddMonoid

end MMP
