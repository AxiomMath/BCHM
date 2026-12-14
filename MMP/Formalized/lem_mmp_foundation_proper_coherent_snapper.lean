module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.CartierTwistEulerPolynomial

/-!
# Snapper's polynomial for a coherent sheaf on a proper scheme

For a proper scheme `X` over a field `k`, a coherent `𝒪_X`-module `F` whose support has
dimension at most `d`, and invertible `𝒪_X`-modules `L₁, …, L_r`, the multivariate Euler function
`(n₁, …, n_r) ↦ χ(X, F ⊗ L₁^{⊗ n₁} ⊗ ⋯ ⊗ L_r^{⊗ n_r})` is given on all of `ℤʳ` by a polynomial
with rational coefficients of total degree at most `d`.

## Main results

* `exists_eulerPolynomial_twistedSheaf_totalDegree_le`: the Euler characteristic of the twists of
  a coherent sheaf `F` by invertible sheaves is a rational polynomial in the exponents of total
  degree at most `d`, for any `d` bounding the dimension of the support of `F`.

## Implementation notes

The twist `F ⊗ L₁^{⊗ n₁} ⊗ ⋯ ⊗ L_r^{⊗ n_r}` is `AlgebraicGeometry.twistedSheaf F L n`, which is
coherent by `AlgebraicGeometry.twistedSheaf_isCoherent`, and `χ` is
`AlgebraicGeometry.eulerCharacteristic`.

## References

* [The Stacks project, Tag 0BEM][stacks-project]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Snapper's polynomial.** Let `X` be proper over a field `k`, `F` a coherent `𝒪_X`-module with
`dim Supp F ≤ d`, and `L₁, …, L_r` invertible. Then there is `P ∈ ℚ[n₁, …, n_r]` of total degree
at most `d` with `P(n) = χ(X, F ⊗ L₁^{⊗ n₁} ⊗ ⋯ ⊗ L_r^{⊗ n_r})` for every `n ∈ ℤʳ`. -/
@[mmp "lem_mmp_foundation_proper_coherent_snapper"]
public theorem exists_eulerPolynomial_twistedSheaf_totalDegree_le (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (F : X.Modules)
    [SheafOfModules.IsCoherent F] (d : ℕ)
    (hd : topologicalKrullDim (SheafOfModules.supp F) ≤ d) {r : ℕ} (L : Fin r → X.Modules)
    [∀ i, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)] :
    ∃ P : MvPolynomial (Fin r) ℚ, P.totalDegree ≤ d ∧
      ∀ n : Fin r → ℤ, haveI := twistedSheaf_isCoherent F L n
        MvPolynomial.eval (fun i => (n i : ℚ)) P = eulerCharacteristic k f (twistedSheaf F L n) := by
  obtain ⟨P, hP, hPe⟩ := exists_eulerPolynomial_twistedSheaf_of_isProper k f L F inferInstance
  refine ⟨P, ?_, hPe⟩
  rcases hP with rfl | h
  · simp
  · exact_mod_cast h.trans hd

end MMP.Mori
