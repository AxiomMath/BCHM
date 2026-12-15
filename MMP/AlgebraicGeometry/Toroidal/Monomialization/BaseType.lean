module
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Elements of base type

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of a `B`-scheme
`(W, D_W, f)`, let `x̃ ∈ U` and `b := f(φ(x̃))`. The *saturated base lattice* of the chart is
`L = {q ∈ Qᵍᵖ : n q ∈ θᵍᵖ(ℤ^r) for some n ≥ 1}`. An element `g ∈ 𝒪_{U,x̃}` is *of base type* if
`g = ∑_{q ∈ S} ((f ∘ φ)^* a_q) χ^q` for a finite set `S ⊆ Q` whose elements are pairwise congruent
modulo `L` and elements `a_q ∈ 𝒪_{B,b}`.

## Main definitions

* `ToroidalChartOverBase.IsOfBaseType`: the predicate that a germ `g ∈ 𝒪_{U,x}` is of base type
  for a toroidal chart.

## Implementation notes

* The pullback `(f ∘ φ)^* : 𝒪_{B,b} → 𝒪_{U,x̃}` is the stalk map
  `AlgebraicGeometry.Scheme.Hom.stalkMap` of `φ ≫ f` at `x̃`. The monomial `χ^q` is
  `AddMonoidAlgebra.of' k Q q`, a global section of `Spec k[Q]` through
  `AlgebraicGeometry.Scheme.ΓSpecIso`; it is pulled back to a global section of `U` along `ψ`
  followed by the projection `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m → 𝔸_Q`, and then taken to the stalk at
  `x̃` by its germ.
* The group completions are `Algebra.GrothendieckAddGroup`, `θᵍᵖ` is the image of
  `Algebra.GrothendieckAddGroup.of ∘ θ` under `Algebra.GrothendieckAddGroup.lift`, and the
  condition `q - q' ∈ L` is unfolded as `∃ n, 0 < n ∧ n • (q - q') ∈ θᵍᵖ(ℤ^r)`, with `θᵍᵖ(ℤ^r)`
  the range of `θᵍᵖ`.
* Log smoothness of `(W, D_W, f)` is not part of the definition; it is a hypothesis of the results
  about elements of base type.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- An element `g ∈ 𝒪_{U,x}` is *of base type* for a toroidal chart `(V, u, Q, θ, m, φ, ψ)` if
`g = ∑_{q ∈ S} ((f ∘ φ)^* a_q) χ^q` for a finite set `S ⊆ Q` with `q - q'` in the saturated base
lattice `L = {l ∈ Qᵍᵖ : n l ∈ θᵍᵖ(ℤ^r) for some n ≥ 1}` for all `q, q' ∈ S`, and elements
`a_q ∈ 𝒪_{B, f(φ(x))}`. -/
@[expose, mmp "def_tzn1_or_base_type"]
public def ToroidalChartOverBase.IsOfBaseType {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (g : c.U.presheaf.stalk x) : Prop :=
  ∃ (S : Finset c.Q) (a : c.Q → B.presheaf.stalk ((c.φ ≫ f).base x)),
    (∀ q ∈ S, ∀ q' ∈ S, ∃ n : ℕ, 0 < n ∧
      n • (Algebra.GrothendieckAddGroup.of q - Algebra.GrothendieckAddGroup.of q') ∈
        (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) ∧
    g = ∑ q ∈ S, (c.φ ≫ f).stalkMap x (a q) *
      c.U.presheaf.germ ⊤ x trivial
        ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
              (AddMonoidAlgebra.of' k c.Q q)))

end MMP
