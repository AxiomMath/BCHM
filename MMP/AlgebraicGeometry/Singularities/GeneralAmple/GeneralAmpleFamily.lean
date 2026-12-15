module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Resolution.Surface.PointBlowupCurvePullback

/-!
# General families of ample `ℚ`-divisors

Let `π : X ⟶ U` be a morphism from a normal variety `X` and let `(f_j, Σ_j, G_j)` be triples on
`X` (`BCHM.LogResolutionTriple`). A finite family `A_1, …, A_l` of `ℚ`-divisors on `X` is a
*general family of ample `ℚ`-divisors over `U`* with respect to the triples if
`A_i = (1 / k_i) H_i` with integers `k_i ≥ 2` and effective `π`-ample Cartier divisors `H_i`, such
that for every `j` no `H_i` has a component in common with `G_j`, no component of the pull-back
`f_j^* H_i` is `f_j`-exceptional, and `f_j^* H_1 + ⋯ + f_j^* H_l + Σ_j` is a reduced snc divisor.

## Main definitions

* `BCHM.IsGeneralAmpleFamily`: a general family of ample `ℚ`-divisors over `U` with respect to a
  family of triples.

## Implementation notes

The family of triples is indexed by an arbitrary type and the family of `ℚ`-divisors by a finite
type; the families of [BCHM] are the case of `Fin r` and `Fin l`.

The pull-back `f_j^* H_i` is a divisor `H'_{j,i}` on the domain `Y_j` of the log resolution with
`Mori.Divisor.IsPullback`; since `H_i` is Cartier, it is unique (`Mori.Divisor.IsPullback.eq`).
The pull-back is defined for schemes that are locally Noetherian and normal; `Y_j` is both, being
smooth over `k` (`Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme`), and
these instances are supplied from the log resolution `f_j`.

That `π` is proper and `U` is a normal variety is not needed to state the definition, and is not
assumed. A component of `H_i` is a prime divisor `P` with nonzero coefficient, so "no component in
common with `G_j`" says that `G_j` has coefficient `0` along every such `P`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1, after Definition 1.1.4
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A family `A_i`, `i ∈ ι` (`ι` finite), of `ℚ`-divisors on `X` is a *general family of ample
`ℚ`-divisors over `U`* with respect to the triples `T j = (f_j, Σ_j, G_j)` if `A_i = (1 / k_i) H_i`
with integers `k_i ≥ 2` and effective `π`-ample Cartier divisors `H_i` such that, for every `j`, no
`H_i` has a component in common with `G_j`, and the pull-backs `f_j^* H_i` have no
`f_j`-exceptional component and `∑_i f_j^* H_i + Σ_j` is a reduced snc divisor. -/
@[mmp "def_bcv_general_ample_family"]
public def IsGeneralAmpleFamily {k : Type u} [Field k] {X U : Scheme.{u}} (sX : X ⟶ Spec (.of k))
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (π : X ⟶ U) {J : Type*}
    (T : J → LogResolutionTriple sX) {ι : Type*} [Fintype ι] (A : ι → QDivisor X) : Prop :=
  ∃ (n : ι → ℕ) (H : ι → Divisor X),
    (∀ i, 2 ≤ n i) ∧ (∀ i, (H i).IsEffective) ∧ (∀ i, IsRelativelyAmpleCartier π (H i)) ∧
    (∀ i, A i = ((n i : ℚ)⁻¹) • Divisor.toQDivisor (H i)) ∧
    ∀ j, (∀ i P, (H i).coeff P ≠ 0 → (T j).G.coeff P = 0) ∧
      haveI : IsLocallyNoetherian (T j).Y :=
        (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
          (T j).isLogResolution.2.2.1).1
      haveI : IsNormal (T j).Y :=
        (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
          (T j).isLogResolution.2.2.1).2
      ∃ H' : ι → Divisor (T j).Y,
        (∀ i, ∃ hB, (H i).IsPullback (T j).f hB (H' i)) ∧
        (∀ i P, (H' i).coeff P ≠ 0 → ¬ IsExceptionalPrimeDivisor sX (T j).f P) ∧
        IsSNCDivisor ((T j).f ≫ sX) ((∑ i, H' i) + (T j).sigma)

end MMP.BCHM

end
