module
public import Mathlib.FieldTheory.KummerExtension
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.NormalizedData

/-!
# Roots of unity acting on $K[t]/(t^b - a)$

Let $K$ be a field over a field $k$, let $b$ be a natural number and let $a \in K$. Write
$L = K[t]/(t^b - a)$ and $\psi \in L$ for the class of $t$. The group
$\mu_b(k) = \{z \in k : z^b = 1\}$ of $b$-th roots of unity of $k$ acts on $L$ by $K$-algebra
automorphisms, $g \in \mu_b(k)$ acting by the automorphism $\sigma_g$ with
$\sigma_g(\psi) = g \psi$.

## Main definitions

* `rootFieldAction`: for a field $K$ over $k$, $b \in \mathbb{N}$ and $a \in K$, the action
  $g \mapsto \sigma_g$ of $\mu_b(k)$ on $K[t]/(t^b - a)$ by $K$-algebra automorphisms with
  $\sigma_g(\psi) = g \psi$.

## Implementation notes

In [Ambro2004] the base field is $\mathbb{C}$, $K$ is the function field $k(X)$ of the total space
of a klt-trivial fibration $f : (X, B) \to Y$ with normalized data $(b, \varphi, D)$
(`IsKltTrivialFibration`, `IsNormalizedData`), and $a = \varphi$. Here $k$ is an arbitrary field,
and $K$ and $a \in K$ are arbitrary.

The algebra $L$ is `AdjoinRoot` applied to $t^b - a$, and $\psi$ is `AdjoinRoot.root`. The group
$\mu_b(k)$ is `rootsOfUnity`, mapped to the $b$-th roots of unity of $K$ by `restrictRootsOfUnity`
along $k \to K$, and $\sigma_g$ is `autAdjoinRootXPowSubC` at the image of $g$.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

namespace MMP.Flips

open Polynomial

/-- For a field $K$ over a field $k$, a natural number $b$ and $a \in K$, the action of the group
$\mu_b(k)$ of $b$-th roots of unity of $k$ on $L = K[t]/(t^b - a)$ by $K$-algebra automorphisms
under which $g \in \mu_b(k)$ sends the class $\psi$ of $t$ to $g \psi$. -/
@[mmp "def_msp_root_field"]
public noncomputable def rootFieldAction (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]
    (b : ℕ) (a : K) :
    rootsOfUnity b k →*
      (AdjoinRoot (Polynomial.X ^ b - C a) ≃ₐ[K] AdjoinRoot (Polynomial.X ^ b - C a)) :=
  (autAdjoinRootXPowSubC b a).comp (restrictRootsOfUnity (algebraMap k K) b)

end MMP.Flips
