module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOver

/-!
# The log canonical threshold over a prime divisor of the base

Let $f : X → Y$ be a morphism with $X$ a normal variety over a field $k$, let $K_X$ be a canonical
divisor of $X$, $B$ an $ℝ$-divisor on $X$ and $P$ a prime divisor of $Y$. The set $S_P ⊆ ℝ$
consists of the reals $t$ for which there are an open $U ⊆ Y$ containing the generic point $η_P$
of $P$ and a Cartier divisor $P_U$ on $U$ with Weil divisor $P ∩ U$ such that the pair
$(X, B|_{f^{-1}(U)} + t f^*P_U)$ with canonical divisor $K_X$ is sub-lc over $U$. The *threshold*
of $(X, B)$ over $P$ is $λ_P = \sup S_P$ when $S_P$ is non-empty and bounded above, and $λ_P = 1$
otherwise.

## Main definitions

* `Flips.lcThresholdOver`: the threshold $λ_P$ of $(X, B)$ over the prime divisor $P$.

## Implementation notes

A Cartier divisor on $U$ is a Weil divisor that is locally principal (`Mori.Divisor.IsCartier`),
so the Cartier divisor $P_U$ with Weil divisor $P ∩ U$ is the restriction
`Mori.DivisorWithCoeffs.restrictOpen U P` of the prime divisor $P$, viewed as the divisor
`Finsupp.single P 1`, and the requirement is that this restriction be Cartier. Its pull-back
$f^*P_U$ is taken along the restriction `f ∣_ U` and is described by `Mori.Divisor.IsPullback`,
which needs the generic points of $f^{-1}(U)$ to map outside the support of $P_U$; this holds
automatically when $f$ is dominant, and it is part of the condition in general.

`Flips.IsSubLcOver` needs $f^{-1}(U)$ non-empty; for a surjective $f$ this follows from $η_P ∈ U$,
so it is part of the condition and surjectivity of $f$ is not an argument. Properness and
normality of $Y$ play no role in the definition of the number $λ_P$; only the instances the
divisor theory on $Y$, $U$ and $f^{-1}(U)$ needs are assumed.

## References

* O. Fujino, S. Mori, *A canonical bundle formula*, §4
* F. Ambro, *Shokurov's boundary property*, §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- Let `f : X ⟶ Y` be a morphism with `X` a normal variety, `K` a canonical divisor of `X` of
dimension `n`, `B` an `ℝ`-divisor on `X` and `P` a prime divisor of `Y`. Let `S_P` be the set of
`t : ℝ` for which there are an open `U ∋ η_P` of `Y` with `f⁻¹(U)` non-empty such that `P|_U` is
Cartier, and a pull-back `f^*P_U` of `P_U = P|_U` along `f ∣_ U` with `(X, B|_{f⁻¹(U)} + t f^*P_U)`
sub-lc over `U`. The *threshold* of `(X, B)` over `P` is `sup S_P` if `S_P` is non-empty and
bounded above, and `1` otherwise. -/
@[mmp "def_cbf_lc_threshold"]
public noncomputable def lcThresholdOver {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    (f : X ⟶ Y) (n : ℕ) (K : Divisor X) (B : RDivisor X) (P : Mori.PrimeDivisor Y) : ℝ :=
  let S : Set ℝ := {t | ∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f ⁻¹ᵁ U))
    (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
    (hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
      (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
        DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
    (P' : Divisor (f ⁻¹ᵁ U)),
      Divisor.IsPullback (f ∣_ U)
        (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hB P' ∧
        IsSubLcOver sX f U n K (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')}
  open Classical in
  if S.Nonempty ∧ BddAbove S then sSup S else 1

end MMP.Flips
