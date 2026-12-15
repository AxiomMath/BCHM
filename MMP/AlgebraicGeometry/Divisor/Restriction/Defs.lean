module

public import MMP.AlgebraicGeometry.Divisor.Pullback

/-!
# Restriction of an $\mathbb{R}$-Cartier divisor to a prime divisor

Let `X` be a normal variety, `S` a normal prime divisor of `X` with inclusion `j : S ⟶ X`, and
`D` an $\mathbb{R}$-Cartier divisor on `X` whose coefficient along `S` is zero. An
$\mathbb{R}$-divisor `G` on `S` is a *restriction of `D` to `S`* if there are Cartier divisors
$L_1, \dots, L_m$ on `X`, each with coefficient zero along `S`, and real numbers
$r_1, \dots, r_m$ such that $D = \sum_i r_i L_i$ and $G = \sum_i r_i j^* L_i$. Here $j^* L_i$
is the pull-back of the Cartier divisor $L_i$ along `j`, which is defined because `j` maps the
generic point of `S` outside the support of $L_i$.

## Main definitions

* `RDivisor.IsRestriction`: `G` is a restriction of `D` to the prime divisor `P`, along the
  morphism `j`.

## Implementation notes

The predicate takes the morphism `j : S ⟶ X` and the prime divisor `P` of `X` separately, under
the sole hypotheses (locally Noetherian and normal) needed to form pull-backs of Cartier
divisors. The case of interest, in which `j` is a closed immersion with image `P`, is not
imposed by the definition. The condition that `j` maps the generic points of `S` outside the
support of $L_i$ is part of the existential, as the proof needed to form $j^* L_i$; when `j` is
the inclusion of `P` it is equivalent to the coefficient of `P` in $L_i$ being zero.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

variable {X S : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S]
  [IsNormal S]

/-- Let `j : S ⟶ X` be a morphism of normal schemes and `P` a prime divisor of `X`. An
$\mathbb{R}$-divisor `G` on `S` is a *restriction of the $\mathbb{R}$-divisor `D` to `P`* if
there are Cartier divisors $L_1, \dots, L_m$ on `X`, each with coefficient zero along `P`, and
real numbers $r_1, \dots, r_m$ such that $D = \sum_i r_i L_i$ and $G = \sum_i r_i j^* L_i$,
where $j^* L_i$ is the pull-back of $L_i$ along `j`, defined since `j` maps the generic points
of `S` outside the support of $L_i$. -/
@[expose, mmp "def_bpr_restriction"]
public def RDivisor.IsRestriction (j : S ⟶ X) (P : PrimeDivisor X) (D : RDivisor X)
    (G : RDivisor S) : Prop :=
  ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (L' : Fin m → Divisor S),
    (∀ i, (L i).IsCartier) ∧ (∀ i, (L i).coeff P = 0) ∧
    D = ∑ i, r i • Divisor.toRDivisor (L i) ∧
    (∀ i, ∃ hB : ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ (L i).supp,
      (L i).IsPullback j hB (L' i)) ∧
    G = ∑ i, r i • Divisor.toRDivisor (L' i)

end MMP.Mori
