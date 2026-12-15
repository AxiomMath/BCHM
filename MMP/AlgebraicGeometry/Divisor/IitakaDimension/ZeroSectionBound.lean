module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.IitakaDimension
public import MMP.AlgebraicGeometry.Divisor.RationalFunctionGerm

/-!
# Iitaka dimension zero bounds the section spaces

Let `X` be a normal integral scheme over an algebraically closed field `k` and `D` an
`ℝ`-divisor on `X` with Iitaka dimension `κ(X, D) = 0`. Then for every integer `m ≥ 1` the
space of global sections `H⁰(X, 𝒪_X(⌊mD⌋))` has dimension at most one over `k`: two linearly
independent sections `φ, ψ` would give a quotient `φ / ψ ∈ k(D; m)` outside `k`, which is
transcendental over `k` as `k` is algebraically closed, so `trdeg_k k(D; m) ≥ 1`.

## Main results

* `RDivisor.rank_divisorialSubmodule_roundDown_le_one`: if `κ(X, D) = 0` and `m ≥ 1`, then
  `dim_k H⁰(X, 𝒪_X(⌊mD⌋)) ≤ 1`.

## Implementation notes

Lazarsfeld works over `ℂ`; here the base is any algebraically closed field `k`, the only property
of `ℂ` the argument uses. Without it the statement fails: for `X = Spec ℂ` over `ℝ` and `D = 0`,
`κ(X, D) = trdeg_ℝ ℂ = 0` while `H⁰(X, 𝒪_X) = ℂ` has dimension two over `ℝ`. Properness of `X` is
not needed. The bound is stated for `Module.rank`, so it also covers the case where `H⁰` is a
priori not known to be finite-dimensional; `H⁰` is a `k`-vector space through `f : X ⟶ Spec k`.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry I*][Lazarsfeld2004], §2.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X]

/-- The scalars `k` act on sections through the algebra structure of the function field. -/
private theorem equivFunctionField_smul_scalar (M : Divisor X) (c : k)
    (σ : M.divisorialSubmodule ⊤) :
    letI := functionFieldAlgebra f
    rationalFunctionsEquivFunctionField X
      (Divisor.sectionToRationalFunctions (scalarsToGlobalSections k f c • σ)) =
      algebraMap k X.functionField c *
        rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions σ) := by
  letI := functionFieldAlgebra f
  haveI hne : Nonempty ((⊤ : X.Opens) : Set X) := ⟨⟨genericPoint X, trivial⟩⟩
  have h1 : Divisor.sectionToRationalFunctions (scalarsToGlobalSections k f c • σ) =
      rationalFunctionsPresheafTopEquiv X ((toRationalFunctionsPresheaf X).app (Opposite.op ⊤)
        (scalarsToGlobalSections k f c)) * Divisor.sectionToRationalFunctions σ := by
    unfold Divisor.sectionToRationalFunctions
    rw [← map_mul]
    rfl
  rw [h1, map_mul]
  congr 1
  have key := @MMP.FourfoldProofs.FractionalLogComplexProof.rationalFunctionsEquivFunctionField_eq_germ
    _ _ ⊤ hne (rationalFunctionsPresheafTopEquiv X ((toRationalFunctionsPresheaf X).app
      (Opposite.op ⊤) (scalarsToGlobalSections k f c))) (scalarsToGlobalSections k f c) (by simp)
  rw [key]
  rfl

/-- **Iitaka dimension zero bounds the section spaces.** If `κ(X, D) = 0` over an algebraically
closed field `k`, then `dim_k H⁰(X, 𝒪_X(⌊mD⌋)) ≤ 1` for every integer `m ≥ 1`. -/
@[mmp "lem_iit_kappa_zero_dim"]
public theorem rank_divisorialSubmodule_roundDown_le_one [IsAlgClosed k] (D : RDivisor X)
    (hD : iitakaDimension f D = 0) {m : ℕ} (hm : 0 < m) :
    letI : Module k ((DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections k f)
    Module.rank k ((DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤) ≤ 1 := by
  letI := functionFieldAlgebra f
  set N := (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤ with hN
  suffices key : ∀ [inst : Module k N],
      (∀ (c : k) (σ : N), c • σ = scalarsToGlobalSections k f c • σ) → Module.rank k N ≤ 1 from
    key (inst := Module.compHom _ (scalarsToGlobalSections k f)) (fun _ _ => rfl)
  intro inst hsmul
  haveI : Module.Free k N := Module.Free.of_divisionRing k N
  rw [rank_le_one_iff]
  by_cases h0 : ∀ v : N, v = 0
  · exact ⟨0, fun v => ⟨0, by simp [h0 v]⟩⟩
  push Not at h0
  obtain ⟨ψ, hψ⟩ := h0
  have hNbot : N ≠ ⊥ := (Submodule.ne_bot_iff N).2 ⟨ψ.1, ψ.2, fun h => hψ (Subtype.ext h)⟩
  refine ⟨ψ, fun σ => ?_⟩
  set S : Set X.functionField :=
    {x : X.functionField | ∃ φ ψ : N,
      ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
        rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)} with hS
  have hle : (((Algebra.trdeg k (IntermediateField.adjoin k S)).toENat : ℕ∞) : WithBot ℕ∞) ≤ 0 := by
    rw [← hD]
    unfold iitakaDimension
    exact le_iSup_of_le m (le_iSup_of_le hm (le_iSup_of_le hNbot le_rfl))
  have hle' : (Algebra.trdeg k (IntermediateField.adjoin k S)).toENat = 0 := by
    have : (Algebra.trdeg k (IntermediateField.adjoin k S)).toENat ≤ 0 := by exact_mod_cast hle
    exact nonpos_iff_eq_zero.1 this
  have halg : Algebra.IsAlgebraic k (IntermediateField.adjoin k S) :=
    trdeg_eq_zero_iff.1 (Cardinal.toENat_eq_zero.1 hle')
  have hmem : rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions σ) /
      rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ) ∈
        IntermediateField.adjoin k S :=
    IntermediateField.subset_adjoin k S ⟨σ, ψ, hψ, rfl⟩
  have hx : IsAlgebraic k
      (rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions σ) /
        rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)) :=
    (halg.isAlgebraic ⟨_, hmem⟩).algHom (IntermediateField.val _)
  have hmin := minpoly.irreducible hx.isIntegral
  obtain ⟨c, hc⟩ := (minpoly.degree_eq_one_iff).1 (IsAlgClosed.degree_eq_one_of_irreducible k hmin)
  have hψ0 : rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ) ≠ 0 :=
    (map_ne_zero_iff _ (rationalFunctionsEquivFunctionField X).injective).2
      (Divisor.sectionToRationalFunctions_ne_zero hψ)
  refine ⟨c, ?_⟩
  rw [hsmul]
  apply Divisor.sectionToRationalFunctions_injective
  apply (rationalFunctionsEquivFunctionField X).injective
  rw [equivFunctionField_smul_scalar f, hc, div_mul_cancel₀ _ hψ0]

end MMP.Mori.RDivisor
