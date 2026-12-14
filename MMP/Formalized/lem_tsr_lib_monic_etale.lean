module
public import Mathlib.RingTheory.Etale.StandardEtale
public import MMP.Attr

/-!
# Monogenic algebras of monic polynomials with unit derivative are finite étale

Let `A` be a commutative ring and `g ∈ A[T]` a monic polynomial of degree `d`, and put
`B = A[T]/(g)`. Then `B` is a free `A`-module with basis `1, T, …, T^(d-1)`. If moreover the
image of the derivative `g'` in `B` is a unit, then `A → B` is étale; since `B` is finite over
`A`, the morphism `Spec B → Spec A` is finite étale.

## Main results

* `AdjoinRoot.exists_basis_pow_root_and_etale_of_isUnit_derivative`: the power basis of
  `AdjoinRoot g` and the finite étaleness of `A → AdjoinRoot g` when `g'` is a unit modulo `g`.

## Implementation notes

The quotient `A[T]/(g)` is Mathlib's `AdjoinRoot g`, with `T` mapping to `AdjoinRoot.root g`.
"Finite étale" is stated on the algebra side as `Algebra.Etale A (AdjoinRoot g)` together with
`Module.Finite A (AdjoinRoot g)`.
-/

open Polynomial

/-- For a monic polynomial `g` over a commutative ring `A`, the algebra `AdjoinRoot g` is a free
`A`-module with basis `1, root g, …, root g ^ (natDegree g - 1)`; if moreover the image of the
derivative of `g` in `AdjoinRoot g` is a unit, then `AdjoinRoot g` is a finite étale
`A`-algebra. -/
@[mmp "lem_tsr_lib_monic_etale"]
public theorem AdjoinRoot.exists_basis_pow_root_and_etale_of_isUnit_derivative
    {A : Type*} [CommRing A] {g : A[X]} (hg : g.Monic) :
    (∃ b : Module.Basis (Fin g.natDegree) A (AdjoinRoot g),
        ∀ i, b i = AdjoinRoot.root g ^ (i : ℕ)) ∧
      (IsUnit (AdjoinRoot.mk g (derivative g)) →
        Algebra.Etale A (AdjoinRoot g) ∧ Module.Finite A (AdjoinRoot g)) := by
  refine ⟨⟨AdjoinRoot.powerBasisAux' hg, fun i => ?_⟩,
    fun hu => ⟨?_, (AdjoinRoot.powerBasis' hg).finite⟩⟩
  · exact (AdjoinRoot.powerBasis' hg).basis_eq_pow i
  · obtain ⟨u, hu⟩ := hu
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (↑u⁻¹ : AdjoinRoot g)
    have h1 : AdjoinRoot.mk g (derivative g * p) = 1 := by
      rw [map_mul, hp, ← hu]; simp
    have h2 : g ∣ derivative g * p - 1 := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, h1, map_one, sub_self]
    obtain ⟨q, hq⟩ := h2
    let P : StandardEtalePair A := ⟨g, hg, 1, p, -q, 0, by
      simp only [pow_zero]; linear_combination hq⟩
    have h : IsUnit (AdjoinRoot.mk P.f P.g) := by simp [P]
    have hle : Submonoid.powers (AdjoinRoot.mk P.f P.g) ≤ IsUnit.submonoid (AdjoinRoot P.f) := by
      rw [Submonoid.powers_le]; exact h
    haveI : IsLocalization (Submonoid.powers (AdjoinRoot.mk P.f P.g)) (AdjoinRoot P.f) :=
      IsLocalization.at_units hle
    have e : P.Ring ≃ₐ[A] AdjoinRoot g :=
      P.equivAwayAdjoinRoot.trans
        ((IsLocalization.algEquiv (Submonoid.powers (AdjoinRoot.mk P.f P.g)) _
          (AdjoinRoot P.f)).restrictScalars A)
    exact Algebra.Etale.of_equiv e
