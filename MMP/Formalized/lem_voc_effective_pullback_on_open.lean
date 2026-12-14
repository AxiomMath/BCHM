module

public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts

/-!
# Effectivity over an open subset pulls back

Let `h : T ⟶ X` be a dominant morphism of normal varieties, `G` an `ℝ`-Cartier divisor on `X`
and `h^*G` a pull-back of `G` (`Flips.IsRCartierPullback`). If `G ≥ 0` on an open subset `O ⊆ X`,
that is, every prime divisor of `X` meeting `O` has nonnegative coefficient in `G`, then `h^*G ≥ 0`
on `h⁻¹(O)`.

## Main results

* `Flips.IsRCartierPullback.coeff_nonneg_of_preimage`: effectivity of `G` on `O` implies
  effectivity of `h^*G` on `h⁻¹(O)`.

## Implementation notes

The theorem takes no separate `ℝ`-Cartier hypothesis on `G`: a pull-back
`Flips.IsRCartierPullback h G G'` contains a presentation of `G` as a real combination of Cartier
divisors.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.5.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {T X : Scheme.{u}} [IsIntegral T] [IsIntegral X] [CompactSpace T]
  [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian X] [IsNormal X]

/-- **Effectivity over an open pulls back.** Let `h : T ⟶ X` be a dominant morphism of normal
varieties, `G` an `ℝ`-Cartier divisor on `X` with pull-back `G' = h^*G`, and `O ⊆ X` open. If
every prime divisor of `X` meeting `O` has nonnegative coefficient in `G`, then every prime divisor
of `T` meeting `h⁻¹(O)` has nonnegative coefficient in `h^*G`. -/
@[mmp "lem_voc_effective_pullback_on_open"]
public theorem IsRCartierPullback.coeff_nonneg_of_preimage {h : T ⟶ X} [IsDominant h]
    {G : RDivisor X} {G' : RDivisor T} (hG' : IsRCartierPullback h G G') {O : X.Opens}
    (hG : ∀ P : Mori.PrimeDivisor X, (P.support ∩ (O : Set X)).Nonempty → 0 ≤ G.coeff P)
    (E : Mori.PrimeDivisor T) (hE : (E.support ∩ (h ⁻¹ᵁ O : Set T)).Nonempty) :
    0 ≤ G'.coeff E := by
  classical
  rcases hG' with ⟨m, r, C, C', hC, hLeq, hp, rfl⟩
  have hp' : ∀ j, (C j).IsPullback h
      (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant h _) (C' j) :=
    fun j => (hp j).2
  rw [MMP.Fourfold.coeff_sum_smul_toRDivisor]
  rw [show ∑ j, r j * ((C' j).coeff E : ℝ) = ∑ j, ((C' j).coeff E : ℝ) * r j from
    Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  refine MMP.Fourfold.sum_mul_nonneg_of_forall_int
    (fun (P : Mori.PrimeDivisor X) j =>
      if (P.support ∩ (O : Set X)).Nonempty then (C j).coeff P else 0)
    (fun j => (C' j).coeff E) r ?_ ?_ ?_
  · refine (Set.Finite.biUnion (Set.finite_univ (α := Fin m)) fun j _ =>
      (C j).support.finite_toSet).subset ?_
    intro P hP
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hP
    refine Set.mem_biUnion (Set.mem_univ j) (Finsupp.mem_support_iff.mpr ?_)
    intro h0
    apply hj
    simp only [Pi.zero_apply]
    split_ifs
    · exact h0
    · rfl
  · intro n hn
    have hBe : ∀ P : Mori.PrimeDivisor X, (P.support ∩ (O : Set X)).Nonempty →
        0 ≤ (∑ j, n j • C j).coeff P := fun P hP => by
      rw [MMP.Fourfold.coeff_sum_zsmul]
      have := hn P
      simp only [if_pos hP] at this
      simpa [mul_comm] using this
    have := MMP.Fourfold.coeff_nonneg_of_isPullback_of_isEffectiveOn (V := O)
      (MMP.Fourfold.isCartier_sum_zsmul n hC Finset.univ) hBe
      (MMP.Fourfold.isPullback_sum_zsmul h n hC hp' Finset.univ) E hE
    rw [MMP.Fourfold.coeff_sum_zsmul] at this
    simpa [mul_comm] using this
  · intro P
    by_cases hP : (P.support ∩ (O : Set X)).Nonempty
    · have := hG P hP
      rw [hLeq, MMP.Fourfold.coeff_sum_smul_toRDivisor] at this
      simpa [if_pos hP, mul_comm] using this
    · simp [if_neg hP]

end MMP.Flips
