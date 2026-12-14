module
public import MMP.AlgebraicGeometry.Singularities.Surface.LogDiscrepancyVector

/-!
# Components of a divisor supported on the exceptional set

Let `f : Z ⟶ X` be a proper birational morphism of normal varieties and `F` an `ℝ`-divisor on `Z`
whose support is the exceptional set `Ex(f)`. Then the components of `F` are exactly the prime
divisors of `Z` exceptional over `X`: a prime divisor `G` of `Z` is exceptional over `X` if and
only if `G ⊆ Ex(f)`, and a prime divisor contained in the finite union `Supp F` of the components
of `F` is itself a component of `F`.

## Main results

* `BCHM.coeff_ne_zero_iff_isExceptionalPrimeDivisor_of_supp_eq`: if `Supp F = Ex(f)`, then
  `coeff_G F ≠ 0` if and only if `G` is exceptional over `X`.

## Implementation notes

No effectivity hypothesis `F ≥ 0` is imposed: the statement holds for every `ℝ`-divisor `F`, since
the support of `F` is the union of the prime divisors with nonzero coefficient. A component of `F`
is a prime divisor `G` with `coeff_G F ≠ 0`, the exceptional set is `Flips.exceptionalSet f`, and
that `G` is exceptional over `X` is `Flips.IsExceptionalPrimeDivisor sX f G`. The result is stated
over an arbitrary field `k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **Components of a divisor supported on the exceptional set.** Let `f : Z ⟶ X` be a proper
birational morphism of normal varieties over `k` and `F` an `ℝ`-divisor on `Z` with
`Supp F = Ex(f)`. Then a prime divisor `G` of `Z` is a component of `F` if and only if `G` is
exceptional over `X`. -/
@[mmp "lem_bcv_model_exceptional_set_components"]
public theorem coeff_ne_zero_iff_isExceptionalPrimeDivisor_of_supp_eq
    {k : Type u} [Field k] {Z X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) {f : Z ⟶ X} [IsProper f] (hZ : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) {F : RDivisor Z}
    (hF : (F.supp : Set Z) = Flips.exceptionalSet f) (G : Mori.PrimeDivisor Z) :
    F.coeff G ≠ 0 ↔ IsExceptionalPrimeDivisor sX f G := by
  have key : (G.support : Set Z) ⊆ Flips.exceptionalSet f ↔ IsExceptionalPrimeDivisor sX f G := by
    constructor
    · intro h
      refine ⟨hZ, hf, inferInstance, ?_⟩
      exact (ProperDivisorOver.support_subset_exceptionalSet_iff hX
        (ProperDivisorOver.mk ⟨Z, f, hZ, hf, G⟩ inferInstance)).mp h
    · rintro ⟨hZ', hf', hp', h⟩
      exact (ProperDivisorOver.support_subset_exceptionalSet_iff hX
        (ProperDivisorOver.mk ⟨Z, f, hZ', hf', G⟩ hp')).mpr h
  rw [← key]
  constructor
  · intro h
    rw [← hF]
    exact DivisorWithCoeffs.support_subset_supp h
  · intro h
    have hg : G.genericPoint ∈ G.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have hg' : G.genericPoint ∈ (F.supp : Set Z) := hF ▸ h hg
    obtain ⟨E, hE, hgE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hg'
    have : E = G := by
      apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure]
        at hgE
      by_contra hne
      have hlt : G.genericPoint < E.genericPoint :=
        lt_of_le_not_ge hgE fun hge => hne (hgE.antisymm hge).eq
      have := Order.coheight_add_one_le hlt
      rw [MMP.Mori.PrimeDivisor.coheight_genericPoint,
        MMP.Mori.PrimeDivisor.coheight_genericPoint] at this
      exact absurd this (by decide)
    exact this ▸ hE

end MMP.BCHM
