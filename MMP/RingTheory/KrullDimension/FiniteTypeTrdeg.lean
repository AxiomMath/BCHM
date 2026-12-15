module

public import MMP.Attr
public import MMP.RingTheory.KrullDimension.HeightAddCoheight

/-!
# Dimension of a finite type domain over a field

Let `k` be a field and `S` a finitely generated `k`-algebra which is a domain, with fraction field
`K`. Then the Krull dimension of `S` equals the transcendence degree `trdeg_k K`, and so does the
Krull dimension of the localization `S_𝔪` at every maximal ideal `𝔪` of `S`.

## Main results

* `ringKrullDim_eq_trdeg_of_finiteType`: `dim S = trdeg_k K` and `dim S_𝔪 = trdeg_k K` for every
  maximal ideal `𝔪`.

## Implementation notes

The transcendence degree is a cardinal; it is compared with the Krull dimension through
`Cardinal.toENat`. The fraction field and the localization are taken in the characteristic
predicate form (`IsFractionRing`, `IsLocalization.AtPrime`), so the statement applies to any model
of them, e.g. `FractionRing S` and `Localization.AtPrime 𝔪`.

## References

* [Stacks Project, Tag 00P0](https://stacks.math.columbia.edu/tag/00P0)
-/

namespace MMP

/-- **Dimension of a finite type domain** (Stacks 00P0): if `S` is a domain of finite type over a
field `k` with fraction field `K`, then `dim S = trdeg_k K`, and `dim S_𝔪 = trdeg_k K` for every
maximal ideal `𝔪` of `S`. -/
@[mmp "lem_tsr_lib_dimension_trdeg"]
public theorem ringKrullDim_eq_trdeg_of_finiteType (k : Type*) [Field k] (S : Type*) [CommRing S]
    [IsDomain S] [Algebra k S] [Algebra.FiniteType k S] (K : Type*) [Field K] [Algebra S K]
    [IsFractionRing S K] [Algebra k K] [IsScalarTower k S K] :
    ringKrullDim S = (Algebra.trdeg k K).toENat ∧
      ∀ (𝔪 : Ideal S) [𝔪.IsMaximal] (A : Type*) [CommRing A] [Algebra S A]
        [IsLocalization.AtPrime A 𝔪], ringKrullDim A = (Algebra.trdeg k K).toENat :=
  ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg k S K

end MMP
