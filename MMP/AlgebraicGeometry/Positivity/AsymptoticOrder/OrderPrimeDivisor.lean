module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderAlongDivisor
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# The order of an `ℝ`-Cartier divisor along a prime divisor

Let `X` be a normal variety, `Γ` a prime divisor of `X` and `D` an `ℝ`-Cartier divisor on `X`.
The order `ord_Γ(D)` of `D` along the divisor `(X, 𝟙_X, Γ)` over `X` (`DivisorOver.ofPrimeDivisor`)
is the coefficient of `Γ` in `D`: the pull-back of `D` along the identity is `D` itself.

## Main results

* `DivisorOver.ord_ofPrimeDivisor`: `ord_Γ(D) = coeff_Γ(D)`.

## Implementation notes

The order `DivisorOver.ord` is `0` by convention when `D` has no pull-back, so the hypothesis
that `D` is `ℝ`-Cartier (`Flips.IsCartierCombination`) is needed: for a Weil divisor which is not
`ℝ`-Cartier the two sides differ.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.3][BCHM]
-/

section

open CategoryTheory AlgebraicGeometry MMP.Mori

universe u

namespace MMP.Mori.DivisorOver

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [IsNormal X]

/-- The pull-back of a divisor along the identity is the divisor itself. -/
private theorem isPullback_id [IsIntegral X] (M : Divisor X)
    (hB : ∀ Z : irreducibleComponents X, (𝟙 X : X ⟶ X) (componentGenericPoint X Z) ∉ M.supp) :
    M.IsPullback (𝟙 X) hB M := by
  intro U φ hφ E hE
  have hmem := E.map_componentGenericPoint_mem (𝟙 X) hE
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hmem (hB E.component)
    (isGenericPoint_componentGenericPoint X E.component).mem
  rw [pullbackComponent_eq hB hφ hmem (isGenericPoint_componentGenericPoint X E.component).mem a
    ha]
  rw [hφ E hE, PrimeDivisor.ord_eq_ordUnit]
  congr 1
  ext
  change (φ : RationalFunctions X) E.component = _
  rw [← ha]
  unfold stalkToRationalFunctions
  simp [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- **The order along a prime divisor is the coefficient.** For a prime divisor `Γ` of a normal
variety `X` and an `ℝ`-Cartier divisor `D` on `X`, `ord_Γ(D) = coeff_Γ(D)`. -/
@[mmp "lem_nak_order_prime"]
public theorem ord_ofPrimeDivisor (hX : IsNormalVariety k sX) (Γ : PrimeDivisor X) {D : RDivisor X}
    (hD : MMP.Flips.IsCartierCombination D) :
    (ofPrimeDivisor k hX Γ).ord D = D.coeff Γ := by
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : CompactSpace X := hX.1.toQuasiCompact.compactSpace_of_compactSpace
  obtain ⟨m, r, L, hL, hDe⟩ := hD
  have hpb : MMP.Flips.IsRCartierPullback (𝟙 X) D D :=
    ⟨m, r, L, L, hL, hDe, fun j => ⟨fun Z =>
      MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 X) (L j) Z,
      isPullback_id (L j) _⟩, hDe⟩
  have hex : ∃ G : RDivisor X, MMP.Flips.IsRCartierPullback (𝟙 X) D G := ⟨_, hpb⟩
  haveI := (ofPrimeDivisor k hX Γ).isLocallyNoetherian
  haveI := (ofPrimeDivisor k hX Γ).isNormal
  have hex' : ∃ G : RDivisor (ofPrimeDivisor k hX Γ).Y,
      MMP.Flips.IsRCartierPullback (ofPrimeDivisor k hX Γ).f D G := hex
  unfold ord
  rw [dif_pos hex']
  rw [MMP.Flips.IsRCartierPullback.eq (𝟙 X) hex'.choose_spec hpb]
  rfl

end MMP.Mori.DivisorOver

end
