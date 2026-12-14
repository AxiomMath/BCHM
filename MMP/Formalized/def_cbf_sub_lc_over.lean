module
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Singularities.Basic

/-!
# Sub-log-canonicity over an open subset of the base

Let `f : X ⟶ Y` be a morphism with `X` a normal variety over a field `k`, let `U ⊆ Y` be open with
`V = f⁻¹(U)` nonempty, let `K_X` be a canonical divisor of `X` and `D` an `ℝ`-divisor on `V` with
`K_X|_V + D` `ℝ`-Cartier. The pair `(X, D)` is *sub-lc over `U`* if the log discrepancy
`a_ℓ(ord_E, V, D)` is nonnegative for every divisor `(Z, g, E)` over `X` with `g(η_E) ∈ V`. The
boundary `D` is not assumed effective.

## Main definitions

* `Flips.IsSubLcOver`: the pair `(X, D)` is sub-lc over `U`.

## Implementation notes

The open subset `V = f⁻¹(U)` is the open subscheme `f ⁻¹ᵁ U`, a `k`-scheme through
`(f ⁻¹ᵁ U).ι ≫ s_X`, and `K_X|_V` is `Mori.DivisorWithCoeffs.restrictOpen`. Its nonemptiness is an
instance argument; it makes `V` integral with function field `k(X)`.

A divisor over `X` is `Flips.ProperDivisorOver`, and its valuation `ord_E` is a valuation of
`k(X)`. The log discrepancy over `V` is `Flips.IsLogDiscrepancy` for the variety `V`, a predicate
on the value of a valuation of `k(V)`; the valuation `ord_E` is read on `k(V)` as the valuation `F`
of `k(V)` with `F ∘ ι^* = ord_E`, where `ι^* : k(X) → k(V)` is the isomorphism
`AlgebraicGeometry.functionFieldMap` of the open immersion `ι : V ⟶ X`. Nonnegativity is required
of every value the predicate allows; over a perfect field the log discrepancy is a single number.

The standing hypotheses — `X` normal, `K_X` canonical of dimension `n` and `K_X|_V + D`
`ℝ`-Cartier — are part of the definition, so that it is never satisfied vacuously. The target `Y`
plays no role beyond carrying `U`, so it is an arbitrary scheme and `f` an arbitrary morphism.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- Let `f : X ⟶ Y` be a morphism with `X` a normal variety, `U ⊆ Y` open with `V = f⁻¹(U)`
nonempty, `K` a canonical divisor of `X` of dimension `n` and `D` an `ℝ`-divisor on `V` with
`K|_V + D` `ℝ`-Cartier. The pair is *sub-lc over `U`* if `a_ℓ(ord_E, V, D) ≥ 0` for every divisor
`(Z, g, E)` over `X` with `g(η_E) ∈ V`, the valuation `ord_E` of `k(X)` being read on
`k(V) ≅ k(X)` and the log discrepancy computed with `K|_V`. -/
@[mmp "def_cbf_sub_lc_over"]
public def IsSubLcOver {Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) [Nonempty (f ⁻¹ᵁ U)] (n : ℕ)
    (K : Divisor X) (D : RDivisor (f ⁻¹ᵁ U)) : Prop :=
  haveI : IsDominant (f ⁻¹ᵁ U).ι :=
    Opens.isDominant_ι ((f ⁻¹ᵁ U).isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  haveI : IsNoetherian X := {}
  haveI : CompactSpace (f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  IsNormalVariety k sX ∧ K.IsCanonicalDivisor sX n ∧
    IsCartierCombination (Divisor.toRDivisor (K.restrictOpen (f ⁻¹ᵁ U)) + D) ∧
    ∀ E : ProperDivisorOver k sX, E.f E.E.genericPoint ∈ f ⁻¹ᵁ U →
      ∀ F : Valuation (f ⁻¹ᵁ U).toScheme.functionField ℤᵐ⁰,
        F.comap (functionFieldMap (f ⁻¹ᵁ U).ι) = E.valuation →
        ∀ b : ℝ, IsLogDiscrepancy ((f ⁻¹ᵁ U).ι ≫ sX) n (K.restrictOpen (f ⁻¹ᵁ U)) D F b →
          0 ≤ b

end MMP.Flips
