module
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackAvoidsComponents
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback

/-!
# The fixed part of an ample model is minimal

Let `π_T : T ⟶ U` be a morphism of normal projective varieties over an infinite field `k`,
`h : W ⟶ T` a dominant morphism from a normal integral scheme `W`, and `π_W = π_T ∘ h`. Let
`D` and `E` be `ℝ`-divisors on `W` with `E ≤ C` for every member `C ∈ |D/U|_ℝ` of the real
linear system of `D` over `U`. If `H'` is an `ℝ`-Cartier divisor on `T` ample over `U` and
`E' ≥ 0` satisfies `D ∼_{ℝ,U} h^*H' + E'`, then `E ≤ E'`.

Indeed, a member `C_T ∈ |H'/U|_ℝ` whose support contains none of the images `h(G)` of the
components `G` of `E` pulls back to `h^*C_T ≥ 0` with `h^*C_T ∼_{ℝ,U} h^*H'`, so
`h^*C_T + E' ∈ |D/U|_ℝ` lies above `E`, while `h^*C_T` has coefficient zero along every
component of `E`.

## Main results

* `le_of_rLinearlyEquivalentOver_pullback_add`: if `E` lies below every member of `|D/U|_ℝ`
  and `D ∼_{ℝ,U} h^*H' + E'` with `H'` ample over `U` and `E' ≥ 0`, then `E ≤ E'`.

## Implementation notes

[BCHM, Lemma 3.6.6] takes `D` an `ℝ`-Cartier divisor on a normal projective variety `X` over
`U`, pulled back along a projective birational morphism `p : W ⟶ X`, with `π_W = π ∘ p`. Only
the pull-back `p^*D` and the composite `π ∘ p` enter the hypotheses and the argument, so
`le_of_rLinearlyEquivalentOver_pullback_add` takes an arbitrary `ℝ`-divisor `D` on `W` and an
arbitrary morphism `π_W : W ⟶ U` with `π_T ∘ h = π_W`; the setting of [BCHM] is recovered with
`D := p^*D` and `π_W := p ≫ π`. The effectivity of `E` is not used and is not assumed, and
surjectivity of `h` is weakened to dominance. The pull-back `h^*H'` is an `ℝ`-divisor on `W` given
with `IsRCartierPullback h H' _`. Ampleness of `H'` over `U` is `IsRelativelyAmple π_T H'`, which
contains its being `ℝ`-Cartier. [BCHM] works over `ℂ`; here `k` is any infinite field, the setting
in which general members of free linear systems avoid finitely many subvarieties.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.6.6][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_symm {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) : RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_congr {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [e]; exact h⟩

private theorem rLE_trans {π : X ⟶ U} {A B C : RDivisor X}
    (h1 : RDivisor.RLinearlyEquivalentOver π A B) (h2 : RDivisor.RLinearlyEquivalentOver π B C) :
    RDivisor.RLinearlyEquivalentOver π A C := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← sub_add_sub_cancel A B C, h1, h2]
    abel

private theorem isCartierCombination_of_rLE {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (hB : IsCartierCombination B) :
    IsCartierCombination A := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  obtain ⟨m, r', L', hL', hB⟩ := hB
  refine ⟨m + (k + l), Fin.append r' (Fin.append r s),
    Fin.append L' (Fin.append (fun i => principalDivisor (φ i)) L), fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL' j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using Divisor.isCartier_principalDivisor (φ i)
      · simpa using (hL i).1
  · have : A = B + (A - B) := by abel
    rw [this, hAB, hB, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, toRDivisor_eq_mapCoeffs]

end Aux

/-- **The fixed part of an ample model is minimal.** Let `π_T : T ⟶ U` be a morphism of normal
projective varieties over an infinite field `k`, `h : W ⟶ T` a dominant morphism from a normal
integral scheme, and `π_W = π_T ∘ h`. Let `D, E` be `ℝ`-divisors on `W` with `E ≤ C` for every
`C ∈ |D/U|_ℝ` along `π_W`. If `H'` is an `ℝ`-Cartier divisor on `T` ample over `U` with pull-back
`h^*H'`, and `E' ≥ 0` satisfies `D ∼_{ℝ,U} h^*H' + E'`, then `E ≤ E'`. -/
@[mmp "lem_bcv_model_fixed_part_minimal"]
public theorem le_of_rLinearlyEquivalentOver_pullback_add
    {k : Type u} [Field k] [Infinite k] {W T U : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T] [IsNormal U]
    {sT : T ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    (hT : Mori.IsProjectiveVariety k sT) (hU : Mori.IsProjectiveVariety k sU)
    {πT : T ⟶ U} (hπT : πT ≫ sU = sT) {πW : W ⟶ U} (h : W ⟶ T) [IsDominant h]
    (hπ : h ≫ πT = πW) {D E : RDivisor W}
    (hE : ∀ C ∈ RDivisor.realLinearSystemOver πW D, E ≤ C)
    {H' : RDivisor T} (hH' : IsRelativelyAmple πT H') {hH : RDivisor W}
    (hhH : IsRCartierPullback h H' hH) {E' : RDivisor W} (hE' : 0 ≤ E')
    (hD : RDivisor.RLinearlyEquivalentOver πW D (hH + E')) :
    E ≤ E' := by
  classical
  haveI : IsIntegral T := hT.toIsIntegral
  haveI : IsIntegral U := hU.toIsIntegral
  have hTn : Mori.IsNormalVariety k sT := ⟨hT.toIsVariety, inferInstance⟩
  have hUq : Mori.IsQuasiProjectiveVariety k sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sU
  obtain ⟨CT, ⟨hCT0, hCTl⟩, hCTZ⟩ :=
    IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp hTn hUq hπT hH'
      (ι := {G : Mori.PrimeDivisor W // G ∈ E.support})
      (fun G => h '' (G.1.support : Set W)) fun G =>
        ⟨_, G.1.genericPoint, primeDivisor_genericPoint_mem_support G.1, rfl⟩
  have hCTc : IsCartierCombination CT := isCartierCombination_of_rLE hCTl hhH.isCartierCombination
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback h hCTc
  have hG0 : 0 ≤ G := (MMP.Fourfold.isEffective_of_isRCartierPullback h hG.isRCartier hCT0).2 G hG
  have hGH : RDivisor.RLinearlyEquivalentOver (h ≫ πT) G hH :=
    RDivisor.RLinearlyEquivalentOver.pullback hCTl hG hhH
  rw [hπ] at hGH
  have hmem : G + E' ∈ RDivisor.realLinearSystemOver πW D :=
    ⟨add_nonneg hG0 hE', rLE_trans (rLE_congr hGH (by abel)) (rLE_symm hD)⟩
  have hle := hE _ hmem
  rw [Finsupp.le_def] at hle ⊢
  intro P
  by_cases hP : P ∈ E.support
  · have h0 : G.coeff P = 0 :=
      IsRCartierPullback.coeff_eq_zero_of_not_image_subset_supp hG P (hCTZ ⟨P, hP⟩)
    have h1 := hle P
    rw [DivisorWithCoeffs.coeff_apply] at h0
    simpa [h0] using h1
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact hE' P

end MMP.BCHM
