module
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# The graded local model of a chart

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of a `B`-scheme
`(W, D_W, f)` at `w`, and `b = f(w)`. Let `L ⊆ Qᵍᵖ` be the saturated base lattice
`{l ∈ Qᵍᵖ : n l ∈ θᵍᵖ(ℤ^r) for some n ≥ 1}` and `Γ_f = Qᵍᵖ / L`; for `c ∈ Γ_f` let
`Q_c ⊆ Q` be the set of elements of class `c`. The *graded local model* of the chart is the
`𝒪_{V,b}`-algebra `A = 𝒪_{V,b} ⊗_{k[ℕ^r]} k[Q]`, where `k[ℕ^r] → 𝒪_{V,b}` sends `x_i` to the germ
of `u_i`, together with its `Γ_f`-grading `A = ⨁_{c ∈ Γ_f} A_c`, `A_c` the `𝒪_{V,b}`-span of the
monomials `χ^q`, `q ∈ Q_c`. It carries the ideal `𝔫 = 𝔪_b A + (χ^q : 0 ≠ q ∈ Q)`; `Â` is the
`𝔫`-adic completion of `A` and `Â_c` the closure of `A_c` in `Â`.

## Main definitions

* `ToroidalChartOverBase.gradedLocalModel c`: the family `(A_γ)_{γ ∈ Γ_f}` of graded pieces of the
  graded local model `A` of the chart `c`, as `𝒪_{B,b}`-submodules of `A`.

## Implementation notes

* The local ring `𝒪_{V,b}` is the stalk `𝒪_{B,b}` of `B` (they agree, `V` being an open
  neighbourhood of `b`), and the germ of `u_i` is `TopCat.Presheaf.germ` at `b ∈ V`.
* Since `k[ℕ^r] = k[x_1, …, x_r]` is a polynomial ring and `k[Q] = k ⊗_ℤ ℤ[Q]`, the tensor product
  is presented as the quotient
  `A = 𝒪_{B,b} ⊗_{k[ℕ^r]} k[Q] ≅ 𝒪_{B,b}[Q] / (χ^{θ(e_i)} - u_i : 1 ≤ i ≤ r)`
  of the monoid algebra `AddMonoidAlgebra 𝒪_{B,b} Q`; this carries its `𝒪_{B,b}`-algebra structure
  as instances. The monomial `χ^q` is the class of `AddMonoidAlgebra.of' 𝒪_{B,b} Q q`.
* The saturated base lattice `L` is the preimage of the torsion subgroup of `Qᵍᵖ / θᵍᵖ(ℤ^r)`,
  i.e. the elements `l` with `n • l ∈ θᵍᵖ(ℤ^r)` for some `n ≥ 1`, as in
  `ToroidalChartOverBase.IsOfBaseType`; the class of `q ∈ Q` in `Γ_f` is that of its image
  `Algebra.GrothendieckAddGroup.of q`.
* The relations `χ^{θ(e_i)} = u_i` are homogeneous of degree `0` since `θ(ℕ^r) ⊆ L`, so the
  pieces `A_c` form a grading of `A` with `𝒪_{B,b}` in degree `0`.
* The ideal `𝔫` is `Ideal.map (algebraMap 𝒪_{B,b} A) (IsLocalRing.maximalIdeal 𝒪_{B,b}) ⊔
  Ideal.span {χ^q : q ≠ 0}`, the completion `Â` is `AdicCompletion 𝔫 A`, and `Â_c` is the closure
  of the image of `A_c` for the `𝔫`-adic topology.
* The definition only uses the toroidal chart, the point `w` and `b = f(w)`; exactness and
  sharpness of the chart and log smoothness of `(W, D_W, f)` are hypotheses of the results
  about the graded local model. For a sharp chart `c` (`SharpChartOverBase`) it is
  `c.toToroidalChartOverBase.gradedLocalModel`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The *graded local model* of a toroidal chart `(V, u, Q, θ, m, φ, ψ)` at `w`, `b = f(w)`: the
graded pieces `A_γ`, `γ ∈ Γ_f = Qᵍᵖ / L`, of the `𝒪_{B,b}`-algebra
`A = 𝒪_{B,b} ⊗_{k[ℕ^r]} k[Q] = 𝒪_{B,b}[Q] / (χ^{θ(e_i)} - u_i)`, where `L` is the saturated base
lattice `{l ∈ Qᵍᵖ : n l ∈ θᵍᵖ(ℤ^r) for some n ≥ 1}` and `A_γ` is the `𝒪_{B,b}`-span of the
monomials `χ^q` with `q ∈ Q` of class `γ`. -/
@[expose, mmp "def_tzn1_or_graded_model"]
public noncomputable def ToroidalChartOverBase.gradedLocalModel {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    Algebra.GrothendieckAddGroup c.Q ⧸
        (AddCommGroup.torsion (Algebra.GrothendieckAddGroup c.Q ⧸
          (Algebra.GrothendieckAddGroup.lift
            ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range)).comap
          (QuotientAddGroup.mk' _) →
      Submodule (B.presheaf.stalk (f.base w))
        (AddMonoidAlgebra (B.presheaf.stalk (f.base w)) c.Q ⧸
          Ideal.span (Set.range fun i : Fin c.r ↦
            AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q (c.θ (Finsupp.single ⟨i⟩ 1)) -
              algebraMap (B.presheaf.stalk (f.base w)) (AddMonoidAlgebra _ c.Q)
                (B.presheaf.germ c.V (f.base w) c.isBaseChart.mem (c.u i)))) :=
  fun γ ↦ Submodule.span _
    ((fun q ↦ Ideal.Quotient.mk _ (AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q q)) ''
      {q | QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q) = γ})

end MMP
