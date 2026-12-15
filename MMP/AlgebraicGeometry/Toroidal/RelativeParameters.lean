module
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Relative parameters on a log smooth `B`-scheme

Let `(W, D_W, f)` be a log smooth scheme over an SNC base `(B, D_B)` and `w ∈ W`. Elements
`t_1, …, t_k ∈ 𝒪_{W,w}` are *relative parameters at `w`* if there are a toroidal chart
`(V, u, Q, θ, m, φ : U → W, ψ : U → V ×_{𝔸^r} 𝔸_Q × 𝔸^m)` of `(W, D_W, f)` at `w`
(`ToroidalChartOverBase`) and a point `x ∈ U` with `φ(x) = w`, such that `k ≤ m`,
`t_i ∘ φ = z_i ∘ ψ` near `x` and `z_i(ψ(x)) = 0` for `1 ≤ i ≤ k`, where `z_1, …, z_m` are the
coordinates of the factor `𝔸^m`.

## Main definitions

* `IsRelativeParameters sB DB f DW t`: the family `t : Fin k → 𝒪_{W,w}` consists of
  relative parameters at `w`.

## Implementation notes

* "`t_i ∘ φ = z_i` near `x`" is the equality of germs at `x`: the image of `t_i` under the
  stalk map `𝒪_{W,w} = 𝒪_{W,φ(x)} → 𝒪_{U,x}` of `φ` is the germ at `x` of `ψ^* z_i`. The
  identification `𝒪_{W,w} = 𝒪_{W,φ(x)}` is `TopCat.Presheaf.stalkCongr` along `φ(x) = w`.
* The coordinate `z_i` is `AlgebraicGeometry.AffineSpace.coord` at the `i`-th index of
  `ULift (Fin m)`, and `z_i(ψ(x)) = 0` is the vanishing of its image in the residue field
  `κ(ψ(x))` (`AlgebraicGeometry.Scheme.evaluation`).
* Log smoothness of `(W, D_W, f)` and the SNC hypothesis on `(B, D_B)` are not needed to state
  the condition and are hypotheses of the results about relative parameters instead.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- Elements `t_1, …, t_k` of the local ring `𝒪_{W,w}` are *relative parameters at `w`* for
`(W, D_W, f)` over `(B, D_B)`: there are a toroidal chart `c` at `w`, a point `x` of its source
`c.U` with `c.φ x = w`, and `k ≤ c.m`, such that for every `i < k` the pullback of `t i` along
`c.φ` has the same germ at `x` as the pullback along `c.ψ` of the coordinate `z_i`, and `z_i`
vanishes at `c.ψ x`. -/
@[mmp "def_tzn1_relative_parameters"]
public def IsRelativeParameters {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData)
    {w : W} {n : ℕ} (t : Fin n → W.presheaf.stalk w) : Prop :=
  ∃ (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (hx : c.φ.base x = w) (hn : n ≤ c.m),
    ∀ i : Fin n,
      (c.φ.stalkMap x).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom (t i)) =
          c.U.presheaf.germ ⊤ x trivial
            (c.ψ.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)) ∧
        Scheme.evaluation _ ⊤ (c.ψ.base x) trivial (AffineSpace.coord _ ⟨Fin.castLE hn i⟩) = 0

end MMP
