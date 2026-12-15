module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogCanonicalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal

/-!
# Plt data of a sequence of models

Let `π : X ⟶ U` be a projective morphism with `X` a `ℚ`-factorial normal variety and `U` a
normal projective variety, let `T` be a prime divisor of `X` and let `(φ_i : X ⤏ Y_i)_{i ≥ 1}` be a
sequence of birational maps over `U`. A *plt datum* of `(φ_i)` along `T` is a tuple
`(A, Σ, Δ⁺, β, I, (Θ_i)_{i ∈ I})` consisting of

* an effective `ℚ`-Cartier `ℚ`-divisor `A` which is ample over `U`;
* a finite set `Σ` of prime divisors of `X` with `T ∉ Σ`;
* a `ℚ`-divisor `Δ⁺ = T + ∑_{P ∈ Σ} c_P P` such that `(X, Δ⁺)` is a plt pair with `⌊Δ⁺⌋ = T`;
* a real number `β > 0`;
* an infinite set `I` of positive integers;
* `ℝ`-divisors `Θ_i`, `i ∈ I`, such that for every `i ∈ I` the support of `Θ_i - T` is
  `⋃_{P ∈ Σ} P`, every coefficient of `Θ_i - T - A` at a `P ∈ Σ` is at least `β`,
  `A ≤ Θ_i - T ≤ Δ⁺ - T`, `(X, Θ_i)` is a plt pair with `⌊Θ_i⌋ = T`, and `φ_i` is a log canonical
  model of `K_X + Θ_i` over `U`.

## Main definitions

* `BCHM.IsPltDatum`: `(A, Σ, Δ⁺, β, I, Θ)` is a plt datum of the sequence `φ` along `T`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and
`sY i : Y i ⟶ Spec k`, for an arbitrary field `k`; [BCHM] works over `ℂ`. The canonical divisor
`K` of `X`, of dimension `n`, is an explicit argument. The sequences `Y`, `πY`, `φ` and `Θ` are
indexed by `ℕ`; only the indices in `I`, which are positive, are constrained.

The standing assumptions on `U`, `π`, `X` and the maps `φ_i` (normality, projectivity,
`ℚ`-factoriality, birationality over `U`) are not part of the predicate. For `i ∈ I` the
birationality of `φ_i` over `U` and the projectivity of `πY i` are contained in the log canonical
model condition.

The prime divisor `T` is regarded as the divisor `Finsupp.single T 1`. The shape
`Δ⁺ = T + ∑_{P ∈ Σ} c_P P` is an existential over the rational coefficients `c_P`. The support of
`Θ_i - T` is recorded as the set of prime divisors with nonzero coefficient, `Finsupp.support`,
being `Σ`: distinct prime divisors are distinct irreducible closed subsets of codimension one, so
this is equivalent to `Supp (Θ_i - T) = ⋃_{P ∈ Σ} P` as closed subsets. Inequalities between
divisors are coefficientwise.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- `(A, S, Δ, β, I, Θ)` is a *plt datum* of the sequence `(φ_i : X ⤏ Y_i)` over `U` (with
`π : X ⟶ U`, `π_{Y_i} : Y_i ⟶ U`) along the prime divisor `T` of `X`, where `K` is the canonical
divisor of `X` of dimension `n`: `A` is an effective `ℚ`-Cartier `ℚ`-divisor ample over `U`; `S`
is a finite set of prime divisors not containing `T`; `Δ = T + ∑_{P ∈ S} c_P P` is a `ℚ`-divisor
with `(X, Δ)` plt and `⌊Δ⌋ = T`; `β > 0`; `I` is an infinite set of positive integers; and for
every `i ∈ I` the prime divisors with nonzero coefficient in `Θ_i - T` are exactly the elements of
`S`, every coefficient of `Θ_i - T - A` at a `P ∈ S` is at least `β`, `A ≤ Θ_i - T ≤ Δ - T`,
`(X, Θ_i)` is plt with `⌊Θ_i⌋ = T`, and `φ_i` is a log canonical model of `K + Θ_i` over `U`. -/
@[mmp "def_bsl_plt_datum"]
public structure IsPltDatum {k : Type u} [Field k] {X U : Scheme.{u}} {Y : ℕ → Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sY : ∀ i, Y i ⟶ Spec (.of k)) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [∀ i, IsLocallyNoetherian (Y i)] [∀ i, IsNormal (Y i)] (π : X ⟶ U) (πY : ∀ i, Y i ⟶ U)
    (n : ℕ) (K : Divisor X) (φ : ∀ i, X.RationalMap (Y i)) (T : Mori.PrimeDivisor X)
    (A : QDivisor X) (S : Finset (Mori.PrimeDivisor X)) (Δ : QDivisor X) (β : ℝ) (I : Set ℕ)
    (Θ : ℕ → RDivisor X) : Prop where
  /-- `A` is effective. -/
  nonneg : 0 ≤ A
  /-- `A` is `ℚ`-Cartier. -/
  isQCartier : A.IsQCartier
  /-- `A` is ample over `U`. -/
  isRelativelyAmple : IsRelativelyAmple π A.toRDivisor
  /-- `T` is not in `S`. -/
  not_mem : T ∉ S
  /-- `Δ = T + ∑_{P ∈ S} c_P P` for some rational coefficients `c_P`. -/
  exists_eq_single_add_sum :
    ∃ c : Mori.PrimeDivisor X → ℚ, Δ = Finsupp.single T 1 + ∑ P ∈ S, Finsupp.single P (c P)
  /-- `(X, Δ)` is plt. -/
  isPurelyLogTerminal : IsPurelyLogTerminal sX Δ.toRDivisor
  /-- `⌊Δ⌋ = T`. -/
  roundDown_eq : DivisorWithCoeffs.roundDown Δ.toRDivisor = Finsupp.single T 1
  /-- `β` is positive. -/
  pos : 0 < β
  /-- `I` is infinite. -/
  infinite : I.Infinite
  /-- `I` consists of positive integers. -/
  pos_of_mem : ∀ i ∈ I, 0 < i
  /-- The prime divisors with nonzero coefficient in `Θ_i - T` are exactly those in `S`. -/
  support_eq : ∀ i ∈ I, (Θ i - Finsupp.single T 1).support = S
  /-- Every coefficient of `Θ_i - T - A` at a `P ∈ S` is at least `β`. -/
  le_coeff : ∀ i ∈ I, ∀ P ∈ S, β ≤ (Θ i - Finsupp.single T 1 - A.toRDivisor).coeff P
  /-- `A ≤ Θ_i - T`. -/
  le_sub : ∀ i ∈ I, A.toRDivisor ≤ Θ i - Finsupp.single T 1
  /-- `Θ_i - T ≤ Δ - T`. -/
  sub_le : ∀ i ∈ I, Θ i - Finsupp.single T 1 ≤ Δ.toRDivisor - Finsupp.single T 1
  /-- `(X, Θ_i)` is plt. -/
  isPurelyLogTerminal_of_mem : ∀ i ∈ I, IsPurelyLogTerminal sX (Θ i)
  /-- `⌊Θ_i⌋ = T`. -/
  roundDown_eq_of_mem : ∀ i ∈ I, DivisorWithCoeffs.roundDown (Θ i) = Finsupp.single T 1
  /-- `φ_i` is a log canonical model of `K + Θ_i` over `U`. -/
  isLogCanonicalModel :
    ∀ i ∈ I, RationalMap.IsLogCanonicalModel sX (sY i) π (πY i) n K (Θ i) (φ i)

end MMP.BCHM
