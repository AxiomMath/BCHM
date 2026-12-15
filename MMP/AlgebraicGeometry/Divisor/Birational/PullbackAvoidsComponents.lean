module
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear

/-!
# Pull-backs do not acquire avoided components

Let `h : T ⟶ X` be a dominant morphism of normal integral schemes, `C` an `ℝ`-Cartier divisor on
`X` with pull-back `h^*C` (`IsRCartierPullback`), and `G` a prime divisor of `T` whose image
`h(G)` is not contained in the support of `C`. Then the coefficient of `h^*C` along `G` vanishes.

## Main results

* `IsRCartierPullback.coeff_eq_zero_of_not_image_subset_supp`: `coeff_G(h^*C) = 0`
  when `h(G) ⊄ Supp C`.

## Implementation notes

[BCHM] works with normal varieties; here `T` and `X` are only assumed normal, integral and
locally Noetherian, with `T` quasi-compact. That `C` is `ℝ`-Cartier is part of the datum of the
pull-back `IsRCartierPullback h C C'`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {T X : Scheme.{u}} [IsIntegral T] [IsIntegral X] [CompactSpace T]
  [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian X] [IsNormal X]

private theorem coeff_eq_zero_of_inter_compl_supp_nonempty {X : Scheme.{u}} (D : RDivisor X)
    (P : Mori.PrimeDivisor X) (hP : (P.support ∩ (D.supp : Set X)ᶜ).Nonempty) : D.coeff P = 0 := by
  by_contra h0
  obtain ⟨x, hxP, hxD⟩ := hP
  apply hxD
  have hmem : P ∈ D.support := by
    rw [Finsupp.mem_support_iff]
    simpa [MMP.Mori.DivisorWithCoeffs.coeff_apply] using h0
  have : P.idealSheaf.support ≤ D.supp := Finset.le_sup (f := fun E => E.idealSheaf.support) hmem
  exact this hxP

/-- **Pull-backs do not acquire avoided components.** Let `h : T ⟶ X` be a dominant morphism of
normal integral schemes, `C` an `ℝ`-Cartier divisor on `X` with pull-back `C' = h^*C`, and `G` a
prime divisor of `T` with `h(G) ⊄ Supp C`. Then the coefficient of `h^*C` along `G` is `0`. -/
@[mmp "lem_bcv_model_pullback_avoids"]
public theorem IsRCartierPullback.coeff_eq_zero_of_not_image_subset_supp {h : T ⟶ X}
    [IsDominant h] {C : RDivisor X} {C' : RDivisor T} (hC : IsRCartierPullback h C C')
    (G : Mori.PrimeDivisor T) (hG : ¬ h '' G.support ⊆ (C.supp : Set X)) :
    C'.coeff G = 0 := by
  obtain ⟨O, hO⟩ : ∃ O : X.Opens, (O : Set X) = (C.supp : Set X)ᶜ :=
    ⟨⟨(C.supp : Set X)ᶜ, (C.supp.isClosed : IsClosed (C.supp : Set X)).isOpen_compl⟩, rfl⟩
  have hmeet : (G.support ∩ (h ⁻¹ᵁ O : Set T)).Nonempty := by
    by_contra hne
    apply hG
    rintro _ ⟨y, hy, rfl⟩
    by_contra hfy
    exact hne ⟨y, hy, by
      show h y ∈ (O : Set X)
      rw [hO]; exact hfy⟩
  have hz : ∀ P : Mori.PrimeDivisor X, (P.support ∩ (O : Set X)).Nonempty → C.coeff P = 0 := by
    intro P hP
    rw [hO] at hP
    exact coeff_eq_zero_of_inter_compl_supp_nonempty C P hP
  have h1 := IsRCartierPullback.coeff_nonneg_of_preimage hC
    (O := O) (fun P hP => (hz P hP).ge) G hmeet
  have hC2 := IsRCartierPullback.smul_add_smul hC hC (-1) 0
  have h2 := IsRCartierPullback.coeff_nonneg_of_preimage hC2
    (O := O)
    (fun P hP => by
      have := hz P hP
      rw [MMP.Mori.DivisorWithCoeffs.coeff_apply] at this
      simp [MMP.Mori.DivisorWithCoeffs.coeff_apply, this]) G hmeet
  simp only [MMP.Mori.DivisorWithCoeffs.coeff_apply] at h1 h2 ⊢
  simp at h2
  linarith

end MMP.Flips

end
