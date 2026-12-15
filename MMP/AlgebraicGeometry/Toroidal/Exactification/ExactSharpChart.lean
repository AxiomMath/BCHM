module
public import MMP.AlgebraicGeometry.Toroidal.SharpChart.Defs

/-!
# Exact sharp charts

Let `(B, D_B)` be a base over a field `k`, `f : W ⟶ B` a morphism of schemes, `D_W` a divisor on
`W` and `w` a point of `W`. A sharp chart `c` of `(W, D_W, f)` at `w` (`SharpChartOverBase`)
carries a natural number `r`, a toric monoid `Q` and a monoid homomorphism `θ : ℕ^r → Q`. The chart
is *exact* if `θ` is exact, i.e. `Q ∩ θᵍᵖ(ℤ^r) = θ(ℕ^r)` inside the group completion `Qᵍᵖ` of `Q`,
where `θᵍᵖ : ℤ^r → Qᵍᵖ` is the homomorphism of group completions induced by `θ`.

## Main definitions

* `SharpChartOverBase.IsExact`: the chart is exact.

## Implementation notes

* The group completion `θᵍᵖ : ℤ^r → Qᵍᵖ` is `Algebra.GrothendieckAddGroup.lift (of ∘ θ)` on
  the Grothendieck group of `ℕ^r`; its range is the subgroup `θᵍᵖ(ℤ^r)` of `Qᵍᵖ`.
* The inclusion `θ(ℕ^r) ⊆ Q ∩ θᵍᵖ(ℤ^r)` always holds, so exactness is stated as the reverse
  inclusion: every `q ∈ Q` whose image in `Qᵍᵖ` lies in `θᵍᵖ(ℤ^r)` is of the form `θ(n)`. Since
  `Q` is toric, hence integral, `Q → Qᵍᵖ` is injective and this is the intersection condition
  with `Q` regarded as a submonoid of `Qᵍᵖ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- A sharp chart `c` with monoid `Q` is *exact* if `θ : ℕ^r → Q` is exact: every `q ∈ Q` whose
image in `Qᵍᵖ` lies in `θᵍᵖ(ℤ^r)` lies in `θ(ℕ^r)`, i.e. `Q ∩ θᵍᵖ(ℤ^r) = θ(ℕ^r)`. -/
@[expose, mmp "def_tzn1_or_exact_chart"]
public def SharpChartOverBase.IsExact {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : SharpChartOverBase sB DB f DW w) : Prop :=
  ∀ q : c.Q, Algebra.GrothendieckAddGroup.of q ∈
      Set.range (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)) →
    q ∈ Set.range c.θ

end MMP
