module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver

/-!
# Families of birational maps covering a set of boundaries by log terminal models

Let `π : X ⟶ U` be a morphism of normal projective varieties and `𝒮` a set of `ℝ`-divisors `Δ`
on `X` such that `(X, Δ)` is log canonical. A finite family of birational maps
`φ_i : X ⤏ Y_i` over `U`, onto normal varieties `Y_i` with projective morphisms `Y_i ⟶ U`,
*covers `𝒮` by log terminal models over `U`* if for every `Δ ∈ 𝒮` such that `K_X + Δ` is
pseudo-effective over `U` some `φ_i` is a log terminal model of `K_X + Δ` over `U`. The empty
family is allowed; it covers `𝒮` exactly when no `K_X + Δ`, `Δ ∈ 𝒮`, is pseudo-effective
over `U`.

## Main definitions

* `BCHM.CoversByLogTerminalModels`: the family `φ_i : X ⤏ Y_i`, `i : ι`, covers `𝒮` by log
  terminal models over `U`.

## Implementation notes

The varieties are `k`-schemes with structure morphisms `sX : X ⟶ Spec k` and
`sY i : Y i ⟶ Spec k`, for an arbitrary field `k`; [BCHM] works over `ℂ`. The family is
indexed by an arbitrary type `ι`, and its finiteness is the field `finite`; [BCHM] indexes it
by `1 ≤ i ≤ k`. The canonical divisor `K` of `X`, of dimension `n`, is an explicit argument,
as in `BCHM.RationalMap.IsLogTerminalModel`.

The standing assumptions of [BCHM] on `π` (a morphism of normal projective varieties) and on
`𝒮` (every `(X, Δ)`, `Δ ∈ 𝒮`, is log canonical) are not hypotheses of the definition: they only
delimit the situation in which the notion is used. Wherever the covering condition asks for a
log terminal model of `K_X + Δ`, `BCHM.RationalMap.IsLogTerminalModel` contains that `(X, Δ)`
is log canonical, and `Mori.RDivisor.IsPseudoEffectiveOver` contains that `π` is projective.

The conditions on the members of the family are fields: each `Y i` is a normal variety
(`Mori.IsNormalVariety`), each `π_{Y_i} : Y i ⟶ U` is projective (`IsGrothendieckProjective`),
and each `φ i` is birational (`Mori.RationalMap.IsBirational`) and a map over `U`
(`Flips.RationalMap.IsOver`).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 7.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A family of rational maps `φ i : X ⤏ Y i`, `i : ι`, *covers `S` by log terminal models over
`U`* (with `π : X ⟶ U` and `π_{Y_i} = πY i : Y i ⟶ U`) if it is finite, every `Y i` is a normal
variety with `πY i` projective, every `φ i` is a birational map over `U`, and for every `Δ ∈ S`
with `K + Δ` pseudo-effective over `U` some `φ i` is a log terminal model of `K + Δ` over `U`.
Here `K` is a canonical divisor of `X` of dimension `n`. -/
@[mmp "def_bfm_ltm_cover"]
public structure CoversByLogTerminalModels {k : Type u} [Field k] {X U : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (π : X ⟶ U) (n : ℕ) (K : Divisor X)
    (S : Set (RDivisor X)) {ι : Type v} {Y : ι → Scheme.{u}} [∀ i, IsLocallyNoetherian (Y i)]
    [∀ i, IsNormal (Y i)] (sY : ∀ i, Y i ⟶ Spec (.of k)) (πY : ∀ i, Y i ⟶ U)
    (φ : ∀ i, X.RationalMap (Y i)) : Prop where
  /-- The family is finite. -/
  finite : Finite ι
  /-- Every `Y i` is a normal variety. -/
  isNormalVariety : ∀ i, IsNormalVariety k (sY i)
  /-- Every `πY i : Y i ⟶ U` is projective. -/
  isGrothendieckProjective : ∀ i, IsGrothendieckProjective (πY i)
  /-- Every `φ i` is birational. -/
  isBirational : ∀ i, Mori.RationalMap.IsBirational (φ i)
  /-- Every `φ i` is a map over `U`. -/
  isOver : ∀ i, Flips.RationalMap.IsOver π (πY i) (φ i)
  /-- For every `Δ ∈ S` with `K + Δ` pseudo-effective over `U`, some `φ i` is a log terminal
  model of `K + Δ` over `U`. -/
  exists_isLogTerminalModel : ∀ Δ ∈ S, (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π →
    ∃ i, RationalMap.IsLogTerminalModel sX (sY i) π (πY i) n K Δ (φ i)

end MMP.BCHM

end
