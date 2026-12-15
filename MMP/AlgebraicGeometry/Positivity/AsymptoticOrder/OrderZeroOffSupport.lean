module
public import MMP.AlgebraicGeometry.Positivity.AsymptoticOrder.OrderAlongDivisor
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen

/-!
# The order of a divisor vanishes off its support

Let `X` be a smooth variety over a field `k`, `(Y, f, E)` a divisor over `X` and `D` an `ℝ`-divisor
on `X` whose support does not contain the center `Center_X(E)`. Then the order
`ord_E(D) = coeff_E(f^*D)` vanishes.

## Main results

* `Mori.DivisorOver.ord_eq_zero_of_not_center_subset_supp`: `ord_E(D) = 0` when
  `Center_X(E) ⊄ Supp D`.

## Implementation notes

[BCHM] works over `ℂ`; the statement holds over every field. The divisor over `X` is a
`Mori.DivisorOver`, whose morphism need not be proper, and its center is the closure of `f(E)`
(`Mori.DivisorOver.center`); for a proper divisor over `X` (`Flips.ProperDivisorOver`) this is
`f(E)` itself, so the statement applies to it through its underlying divisor over `X`. Smoothness
is `AlgebraicGeometry.IsSmoothVariety` of the structure morphism; the instances
`IsLocallyNoetherian X` and `IsNormal X`, which follow from it, are assumed because
`Mori.DivisorOver.ord` is stated under them. The proof does not use that `D` is effective, nor that
`X` is smooth beyond being a variety.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.3
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.DivisorOver

private theorem coeff_eq_zero_of_inter_compl_supp_nonempty {X : Scheme.{u}} (D : RDivisor X)
    (P : PrimeDivisor X) (hP : (P.support ∩ (D.supp : Set X)ᶜ).Nonempty) : D.coeff P = 0 := by
  by_contra h0
  obtain ⟨x, hxP, hxD⟩ := hP
  apply hxD
  have hmem : P ∈ D.support := by
    rw [Finsupp.mem_support_iff]
    simpa [MMP.Mori.DivisorWithCoeffs.coeff_apply] using h0
  have : P.idealSheaf.support ≤ D.supp := Finset.le_sup (f := fun E => E.idealSheaf.support) hmem
  exact this hxP

/-- **The order vanishes off the center.** On a smooth variety `X`, the order `ord_E(D)` of an
effective `ℝ`-divisor `D` along a divisor `(Y, f, E)` over `X` is `0` when the center
`Center_X(E)` is not contained in the support of `D`. -/
@[mmp "lem_nak_order_zero_off_centre"]
public theorem ord_eq_zero_of_not_center_subset_supp {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X] [IsNormal X]
    (E : DivisorOver k sX) {D : RDivisor X} (hD : 0 ≤ D)
    (hE : ¬ (E.center : Set X) ⊆ (D.supp : Set X)) : E.ord D = 0 := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI : IsIntegral X := inferInstance
  haveI : CompactSpace E.Y := by
    haveI := E.isNormalVariety.1.toLocallyOfFiniteType
    haveI := E.isNormalVariety.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  unfold ord
  by_cases h : ∃ G : RDivisor E.Y, MMP.Flips.IsRCartierPullback E.f D G
  · rw [dif_pos h]
    set G := h.choose
    have hG : MMP.Flips.IsRCartierPullback E.f D G := h.choose_spec
    obtain ⟨O, hO⟩ : ∃ O : X.Opens, (O : Set X) = (D.supp : Set X)ᶜ :=
      ⟨⟨(D.supp : Set X)ᶜ, (D.supp.isClosed : IsClosed (D.supp : Set X)).isOpen_compl⟩, rfl⟩
    have hmeet : (E.E.support ∩ (E.f ⁻¹ᵁ O : Set E.Y)).Nonempty := by
      by_contra hne
      apply hE
      rw [DivisorOver.coe_center]
      refine closure_minimal ?_ D.supp.isClosed
      rintro _ ⟨y, hy, rfl⟩
      by_contra hfy
      exact hne ⟨y, hy, by
        show E.f y ∈ (O : Set X)
        rw [hO]; exact hfy⟩
    have hz : ∀ P : PrimeDivisor X, (P.support ∩ (O : Set X)).Nonempty → D.coeff P = 0 := by
      intro P hP
      rw [hO] at hP
      exact coeff_eq_zero_of_inter_compl_supp_nonempty D P hP
    have h1 := MMP.Flips.IsRCartierPullback.coeff_nonneg_of_preimage hG
      (O := O) (fun P hP => (hz P hP).ge) E.E hmeet
    have hG2 := MMP.Flips.IsRCartierPullback.smul_add_smul hG hG (-1) 0
    have h2 := MMP.Flips.IsRCartierPullback.coeff_nonneg_of_preimage hG2
      (O := O)
      (fun P hP => by
        have := hz P hP
        rw [MMP.Mori.DivisorWithCoeffs.coeff_apply] at this
        simp [MMP.Mori.DivisorWithCoeffs.coeff_apply, this]) E.E hmeet
    simp only [MMP.Mori.DivisorWithCoeffs.coeff_apply] at h1 h2 ⊢
    simp at h2
    linarith
  · rw [dif_neg h]

end MMP.Mori.DivisorOver

end
