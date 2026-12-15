module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.RootFieldAction

/-!
# The power basis obtained by adjoining a root of a binomial

Let $K$ be a commutative ring, $b \ne 0$ a natural number and $a \in K$. Write $L = K[t]/(t^b - a)$
and $\psi \in L$ for the class of $t$. Since $t^b - a$ is monic of degree $b$, $L$ is free over $K$
with basis $1, \psi, \dots, \psi^{b-1}$.

## Main results

* `exists_basis_adjoinRoot_X_pow_sub_C`: for $b \ne 0$ there is a $K$-basis of $K[t]/(t^b - a)$
  indexed by `Fin b` whose $i$-th vector is $\psi^i$.

## Implementation notes

The theorem `exists_basis_adjoinRoot_X_pow_sub_C` holds over an arbitrary commutative ring $K$,
since only the monicity of $t^b - a$ is used. The hypothesis $b \ne 0$ is needed: for $b = 0$ and
$a = 1$ the polynomial $t^0 - 1$ vanishes and $L = K[t]$ is not finite over $K$.

The algebra $L$ is `AdjoinRoot` applied to `X ^ b - C a`, and $\psi$ is `AdjoinRoot.root`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

namespace MMP.Flips

open Polynomial

/-- For $b \ne 0$, the powers $1, \psi, \dots, \psi^{b-1}$ of the class $\psi$ of $t$ form a basis
of $K[t]/(t^b - a)$ over $K$. -/
@[mmp "lem_msp_root_field_basis"]
public theorem exists_basis_adjoinRoot_X_pow_sub_C {K : Type*} [CommRing K] {b : ℕ} (hb : b ≠ 0)
    (a : K) :
    ∃ B : Module.Basis (Fin b) K (AdjoinRoot (Polynomial.X ^ b - C a)),
      ⇑B = fun i : Fin b => AdjoinRoot.root (Polynomial.X ^ b - C a) ^ (i : ℕ) := by
  have hm : (Polynomial.X ^ b - C a).Monic := monic_X_pow_sub_C a hb
  cases subsingleton_or_nontrivial K with
  | inl h =>
    haveI : Subsingleton (AdjoinRoot (Polynomial.X ^ b - C a)) := Module.subsingleton K _
    exact ⟨Module.Basis.ofRepr (LinearEquiv.ofSubsingleton _ _), Subsingleton.elim _ _⟩
  | inr h =>
  have hd : (Polynomial.X ^ b - C a).natDegree = b := natDegree_X_pow_sub_C
  refine ⟨(AdjoinRoot.powerBasis' hm).basis.reindex (finCongr (by simp [hd])), ?_⟩
  ext i
  simp [PowerBasis.coe_basis]

end MMP.Flips
