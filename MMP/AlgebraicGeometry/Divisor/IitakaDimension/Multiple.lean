module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.IitakaDimension
public import MMP.FieldTheory.Transcendental.TrdegTower
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.RatioFieldMonotone
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.SectionsNonzeroAdd

/-!
# The Iitaka dimension of a positive multiple

Let `X` be a locally noetherian normal integral scheme over a field `k`, via a morphism
`f : X ⟶ Spec k`, let `D` be an `ℝ`-divisor on `X`, and write `κ(X, D)` for its Iitaka dimension
`RDivisor.iitakaDimension`. For every integer `b ≥ 1` the Iitaka dimensions of `bD` and `D` agree:
`κ(X, bD) = κ(X, D)`.

Write `k(X)` for the function field of `X`, a `k`-algebra through `f`, and `⌊mD⌋` for the
round-down of `mD`, the integral divisor whose coefficients are the integer parts of those of `mD`.
For an integral divisor `E`, write `H⁰(X, 𝒪_X(E))` for the space of global sections of the
divisorial sheaf of `E`, that is, the rational functions `φ` with `div φ + E ≥ 0`, together with
`0`. For `m ≥ 1` with `H⁰(X, 𝒪_X(⌊mD⌋)) ≠ 0`, write `k(D; m) ⊆ k(X)` for the subfield generated
over `k` by the quotients `φ / ψ` of global sections `φ, ψ` of `𝒪_X(⌊mD⌋)` with `ψ ≠ 0`. Then
`κ(X, D)` is the supremum over all such `m` of the transcendence degree of `k(D; m)` over `k`, and
`-∞` when there is no such `m`. The inequality `κ(X, bD) ≤ κ(X, D)` holds because
`k(bD; m) = k(D; bm)`. The inequality `κ(X, D) ≤ κ(X, bD)` holds because `k(D; m) ⊆ k(D; bm)`: for
global sections `φ, ψ` of `𝒪_X(⌊mD⌋)` with `ψ ≠ 0`, the products `φ ψ^{b-1}` and `ψ^b ≠ 0` are
global sections of `𝒪_X(⌊bmD⌋)`, and `φ / ψ = φ ψ^{b-1} / ψ^b`.

## Main results

* `RDivisor.iitakaDimension_nsmul`: `κ(X, bD) = κ(X, D)` for `b ≥ 1`.

## Implementation notes

The multiple `bD` is the `ℕ`-scalar multiple `b • D`. The hypothesis `0 < b` cannot be dropped:
for `b = 0`, `κ(X, 0 • D) = κ(X, 0) ≥ 0`, since the constant `1` is a nonzero global section of
`𝒪_X`, and this differs from `κ(X, D)` when `κ(X, D) = -∞`.

Lazarsfeld, *Positivity in algebraic geometry I*, §2.1, takes `X` to be a normal projective
variety. The theorem `RDivisor.iitakaDimension_nsmul` assumes only that `X` is locally noetherian,
normal and integral, the hypotheses under which `RDivisor.iitakaDimension` is defined, so `X` need
be neither proper nor of finite type over `k`.

## References

* R. Lazarsfeld, *Positivity in algebraic geometry I*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete 48, Springer, 2004, §2.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X]

private theorem sub_mul_succ_ne_bot (D : RDivisor X) {m : ℕ}
    (h : (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤ ≠ ⊥) (j : ℕ) :
    (DivisorWithCoeffs.roundDown ((m * (j + 1)) • D)).divisorialSubmodule ⊤ ≠ ⊥ := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have e : m * (j + 1 + 1) = m * (j + 1) + m := by ring
    rw [e]
    exact DivisorWithCoeffs.divisorialSubmodule_roundDown_add_nsmul_ne_bot D _ _ ih h

private theorem ratio_le_mul_succ (D : RDivisor X) (m : ℕ)
    (h : (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤ ≠ ⊥) (j : ℕ) :
    letI := functionFieldAlgebra f
    IntermediateField.adjoin k
        {x : X.functionField | ∃ φ ψ : (DivisorWithCoeffs.roundDown (m • D)).divisorialSubmodule ⊤,
          ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)} ≤
      IntermediateField.adjoin k
        {x : X.functionField |
          ∃ φ ψ : (DivisorWithCoeffs.roundDown ((m * (j + 1)) • D)).divisorialSubmodule ⊤,
          ψ ≠ 0 ∧ x = rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ) /
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)} := by
  induction j with
  | zero =>
    rw [show m * (0 + 1) = m by simp]
  | succ j ih =>
    have e : m * (j + 1 + 1) = m * (j + 1) + m := by ring
    have h2 := adjoin_sectionRatios_le_add_nsmul f D (m * (j + 1)) h
    rw [← e] at h2
    exact le_trans ih h2

private theorem trdeg_le_of_adjoin_le {K : Type u} [Field K] [Algebra k K]
    {A B : IntermediateField k K} (h : A ≤ B) :
    ((Algebra.trdeg k A).toENat : WithBot ℕ∞) ≤ ((Algebra.trdeg k B).toENat : WithBot ℕ∞) := by
  have : Algebra.trdeg k A ≤ Algebra.trdeg k B :=
    trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h)
  exact_mod_cast OrderHomClass.mono Cardinal.toENat this

/-- The Iitaka dimension does not change under a positive integer multiple:
`κ(X, bD) = κ(X, D)` for every integer `b ≥ 1`. -/
@[mmp "lem_iit_kappa_multiple"]
public theorem iitakaDimension_nsmul (D : RDivisor X) {b : ℕ} (hb : 0 < b) :
    iitakaDimension f (b • D) = iitakaDimension f D := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  unfold iitakaDimension
  letI := functionFieldAlgebra f
  apply le_antisymm
  · refine iSup_le fun m => iSup_le fun hm => iSup_le fun hne => ?_
    have hmul : m • ((c + 1) • D) = (m * (c + 1)) • D := (mul_smul m (c + 1) D).symm
    rw [hmul] at hne ⊢
    exact le_iSup_of_le (m * (c + 1)) (le_iSup_of_le (Nat.mul_pos hm hb)
      (le_iSup_of_le hne le_rfl))
  · refine iSup_le fun m => iSup_le fun hm => iSup_le fun hne => ?_
    have hmul : m • ((c + 1) • D) = (m * (c + 1)) • D := (mul_smul m (c + 1) D).symm
    have hne' : (DivisorWithCoeffs.roundDown (m • ((c + 1) • D))).divisorialSubmodule ⊤ ≠ ⊥ := by
      rw [hmul]; exact sub_mul_succ_ne_bot D hne c
    refine le_iSup_of_le m (le_iSup_of_le hm (le_iSup_of_le hne' ?_))
    have := trdeg_le_of_adjoin_le (ratio_le_mul_succ f D m hne c)
    rw [hmul]
    exact this

end MMP.Mori.RDivisor
