module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.WitnessShrink
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.WitnessSourceRestrict

/-!
# The log canonical threshold over a prime divisor is local over the base

Let `X` be a normal variety over `k` with structure morphism `sX : X ⟶ Spec k`, let `f : X ⟶ Y` be
a dominant morphism to a normal scheme `Y`, `K` a canonical divisor of `X`, `B` an `ℝ`-divisor on
`X` and `P` a prime divisor of `Y` with generic point `η_P`. Let `S_P(f, B)` be the set of `t : ℝ`
for which some open `U ∋ η_P` of `Y` has `P|_U` Cartier and a pull-back `P'` of `P|_U` along
`f ∣_ U` with `(X, B|_{f⁻¹(U)} + t P')` sub-lc over `U`. The log canonical threshold
`Flips.lcThresholdOver` of `(X, B)` over `P` is the supremum of `S_P(f, B)` when `S_P(f, B)` is
non-empty and has an upper bound. For an open `U₁ ⊆ Y` containing `η_P` and the restriction
`f₁ : f⁻¹(U₁) ⟶ Y` of `f`, the set `S_P(f, B)` equals `S_P(f₁, B|_{f⁻¹(U₁)})`, formed with the
canonical divisor `K|_{f⁻¹(U₁)}` of `f⁻¹(U₁)`.

## Main results

* `Flips.lcThresholdOver_set_restrict`: `S_P(f, B) = S_P(f₁, B|_{f⁻¹(U₁)})`.

## Implementation notes

The morphism `f₁` is the composite `(f ⁻¹ᵁ U₁).ι ≫ f`, a morphism with target `Y`, so `P` is a
prime divisor of the target of both `f` and `f₁`; an open `U ∋ η_P` of `Y` for `f₁` corresponds to
the open `U ∩ U₁` for `f`. The open subscheme `f⁻¹(U₁)` is a `k`-scheme through
`(f ⁻¹ᵁ U₁).ι ≫ sX`.

In `Flips.lcThresholdOver_set_restrict` the sets `S_P(f, B)` and `S_P(f₁, B|_{f⁻¹(U₁)})` are
written out explicitly as sets of `t : ℝ`. The hypotheses that `X` is a normal variety and that `K`
is canonical are needed for the inclusion `S_P(f₁, B|_{f⁻¹(U₁)}) ⊆ S_P(f, B)`, since membership in
`S_P(f₁, B|_{f⁻¹(U₁)})` involves only the open subscheme `f⁻¹(U₁)`. Dominance of `f` makes every
open `U ∋ η_P` meet `U₁` in a set with non-empty preimage under `f`; the non-emptiness of
`f⁻¹(U₁)`, a consequence of dominance, is an instance argument so that `f⁻¹(U₁)` is integral.

The base field `k` is assumed perfect, so that `Ω^n_{k(X)/k}` is a line. The discrepancy of a
divisor over `X` depends only on the valuation of the divisor, so a divisor over `f⁻¹(U₁)` and a
divisor over `X` with equal valuations have equal log discrepancies. Over a non-perfect field
`Ω^n_{k(X)/k}` need not be a line, and the discrepancy need not be determined by the valuation.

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

/-- For an open `U₁ ∋ η_P` of `Y`, the set `S_P(f, B)` of `t : ℝ` for which some open `U ∋ η_P` of
`Y` has `P|_U` Cartier and a pull-back `P'` of `P|_U` along `f ∣_ U` with `(X, B|_{f⁻¹(U)} + t P')`
sub-lc over `U` (the set whose supremum is `lcThresholdOver`) equals the set
`S_P(f₁, B|_{f⁻¹(U₁)})` for the restriction `f₁ = (f ⁻¹ᵁ U₁).ι ≫ f : f⁻¹(U₁) ⟶ Y`, the boundary
`B|_{f⁻¹(U₁)}` and the canonical divisor `K|_{f⁻¹(U₁)}`. -/
@[mmp "lem_cbf_threshold_local"]
public theorem lcThresholdOver_set_restrict [PerfectField k] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) [IsDominant f] (n : ℕ) (K : Divisor X) (B : RDivisor X)
    (P : Mori.PrimeDivisor Y) (hX : IsNormalVariety k sX) (hK : K.IsCanonicalDivisor sX n)
    (U₁ : Y.Opens) (hU₁ : P.genericPoint ∈ U₁) [Nonempty (f ⁻¹ᵁ U₁)] :
    haveI : IsNoetherian X := {}
    haveI : CompactSpace (f ⁻¹ᵁ U₁) :=
      isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
    {t : ℝ | ∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
        (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (P' : Divisor (f ⁻¹ᵁ U)),
        Divisor.IsPullback (f ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hB P' ∧
          IsSubLcOver sX f U n K (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} =
    {t : ℝ | ∃ (U : Y.Opens) (_ : P.genericPoint ∈ U)
      (_ : Nonempty (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (hB : ∀ Z : irreducibleComponents (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U),
        (((f ⁻¹ᵁ U₁).ι ≫ f) ∣_ U)
            (componentGenericPoint (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (P' : Divisor (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U)),
        Divisor.IsPullback (((f ⁻¹ᵁ U₁).ι ≫ f) ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hB P' ∧
          IsSubLcOver ((f ⁻¹ᵁ U₁).ι ≫ sX) ((f ⁻¹ᵁ U₁).ι ≫ f) U n
            (K.restrictOpen (f ⁻¹ᵁ U₁))
            ((B.restrictOpen (f ⁻¹ᵁ U₁)).restrictOpen (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U) +
              t • Divisor.toRDivisor P')} := by
  haveI : IsNoetherian X := {}
  haveI : CompactSpace (f ⁻¹ᵁ U₁) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : IsDominant (f ⁻¹ᵁ U₁).ι := MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant ((f ⁻¹ᵁ U₁).ι ≫ f) := inferInstance
  have hne : ∀ U' : Y.Opens, P.genericPoint ∈ U' → Nonempty (f ⁻¹ᵁ U') := fun U' hU' => by
    obtain ⟨x, hx⟩ := f.denseRange.exists_mem_open U'.isOpen ⟨_, hU'⟩
    exact ⟨⟨x, hx⟩⟩
  have hne1 : ∀ U' : Y.Opens, P.genericPoint ∈ U' →
      Nonempty (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U') := fun U' hU' => by
    obtain ⟨x, hx⟩ := ((f ⁻¹ᵁ U₁).ι ≫ f).denseRange.exists_mem_open U'.isOpen ⟨_, hU'⟩
    exact ⟨⟨x, hx⟩⟩
  ext t
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨U, hηU, hnU, hC, hB, P', hpb, hs⟩
    have hηU' : P.genericPoint ∈ U ⊓ U₁ := ⟨hηU, hU₁⟩
    obtain ⟨_, hC', hB', P'', hpb'', hs''⟩ :=
      IsSubLcOver.exists_isPullback_of_le sX f n K B P t (inf_le_left : U ⊓ U₁ ≤ U) hηU' hC hB P'
        hpb hs
    haveI := hne (U ⊓ U₁) hηU'
    have key := exists_isPullback_isSubLcOver_iff_ι_comp sX f n K B hX hK t
      (inf_le_right : U ⊓ U₁ ≤ U₁)
      (DivisorWithCoeffs.restrictOpen (U ⊓ U₁) (Finsupp.single P 1 : Divisor Y)) hC'
    obtain ⟨hB₁, P₁, hpb₁, hs₁⟩ := key.mp ⟨hB', P'', hpb'', hs''⟩
    exact ⟨U ⊓ U₁, hηU', hne1 _ hηU', hC', hB₁, P₁, hpb₁, hs₁⟩
  · rintro ⟨U, hηU, hnU, hC, hB, P', hpb, hs⟩
    have hηU' : P.genericPoint ∈ U ⊓ U₁ := ⟨hηU, hU₁⟩
    obtain ⟨_, hC', hB', P'', hpb'', hs''⟩ :=
      IsSubLcOver.exists_isPullback_of_le ((f ⁻¹ᵁ U₁).ι ≫ sX) ((f ⁻¹ᵁ U₁).ι ≫ f) n
        (K.restrictOpen (f ⁻¹ᵁ U₁)) (B.restrictOpen (f ⁻¹ᵁ U₁)) P t
        (inf_le_left : U ⊓ U₁ ≤ U) hηU' hC hB P' hpb hs
    haveI := hne (U ⊓ U₁) hηU'
    have key := exists_isPullback_isSubLcOver_iff_ι_comp sX f n K B hX hK t
      (inf_le_right : U ⊓ U₁ ≤ U₁)
      (DivisorWithCoeffs.restrictOpen (U ⊓ U₁) (Finsupp.single P 1 : Divisor Y)) hC'
    obtain ⟨hB₂, P₂, hpb₂, hs₂⟩ := key.mpr ⟨hB', P'', hpb'', hs''⟩
    exact ⟨U ⊓ U₁, hηU', this, hC', hB₂, P₂, hpb₂, hs₂⟩

end MMP.Flips
