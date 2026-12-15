module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalNumericallyTrivial
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward

/-!
# An exceptional effective divisor is fixed

Let `q : W ⟶ Y` be a proper birational morphism of normal varieties over a field `k`,
`π_Y : Y ⟶ U` a morphism, `D'` an `ℝ`-Cartier divisor on `Y` and `E ≥ 0` an `ℝ`-divisor on `W`
every component of which is exceptional over `Y`. Then every member `C` of the real linear system
`|(q^*D' + E)/U|_ℝ` along `π_Y ∘ q` satisfies `C ≥ E`: the divisor `E` is contained in the fixed
part of `|(q^*D' + E)/U|_ℝ`.

## Main results

* `Mori.RDivisor.le_of_mem_realLinearSystemOver`: `E ≤ C` for every `C ∈ |(q^*D' + E)/U|_ℝ`.

## Implementation notes

The pull-back `q^*D'` is an `ℝ`-divisor `G` on `W` with `Flips.IsRCartierPullback q D' G`, which
also records that `D'` is `ℝ`-Cartier. A component `P` of `E` (a prime divisor with nonzero
coefficient) is exceptional over `Y` in the sense of `Flips.IsExceptionalPrimeDivisor`: its centre
on `Y` has codimension at least two.

[BCHM] takes the morphisms `q` and `π_Y` projective. Here `q` is only assumed proper, which
suffices for the push-forward of `ℝ`-linear equivalence over `U` and for the negativity lemma for
numerically `q`-trivial exceptional divisors; `π_Y` is an arbitrary morphism and `U` an arbitrary
scheme.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

open MMP.Mori MMP.Flips

section Aux

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rLE_symm {π : X ⟶ U} {A B : RDivisor X} (h : RLinearlyEquivalentOver π A B) :
    RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_congr {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [e]; exact hAB⟩

private theorem rLE_trans {π : X ⟶ U} {A B C : RDivisor X}
    (h1 : RLinearlyEquivalentOver π A B) (h2 : RLinearlyEquivalentOver π B C) :
    RLinearlyEquivalentOver π A C := by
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
    (h : RLinearlyEquivalentOver π A B) (hB : IsCartierCombination B) :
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

/-- **An exceptional effective divisor is fixed.** Let `q : W ⟶ Y` be a proper birational
morphism of normal varieties over `k`, `π_Y : Y ⟶ U` a morphism, `G = q^*D'` the pull-back of an
`ℝ`-Cartier divisor `D'` on `Y`, and `E ≥ 0` an `ℝ`-divisor on `W` all of whose components are
exceptional over `Y`. Then `E ≤ C` for every `C ∈ |(q^*D' + E)/U|_ℝ` along `π_Y ∘ q`. -/
@[mmp "lem_bcv_model_exceptional_fixed"]
public theorem le_of_mem_realLinearSystemOver
    {k : Type u} [Field k] {W Y U : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    (hY : IsNormalVariety k sY) {q : W ⟶ Y} [IsProper q] (hW : IsNormalVariety k (q ≫ sY))
    (hq : IsBirationalMorphism q) (πY : Y ⟶ U) {D' : RDivisor Y} {G : RDivisor W}
    (hG : IsRCartierPullback q D' G) {E : RDivisor W} (hE : 0 ≤ E)
    (hEexc : ∀ P ∈ E.support, IsExceptionalPrimeDivisor sY q P)
    {C : RDivisor W} (hC : C ∈ realLinearSystemOver (q ≫ πY) (G + E)) :
    E ≤ C := by
  classical
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsDominant q := hq.isDominant
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : QuasiCompact (q ≫ sY) := hW.1.toQuasiCompact
  obtain ⟨hC0, hCl⟩ := hC
  have hEzero : RationalMap.transformDivisor (X := W) q.toRationalMap E = 0 := by
    refine Finsupp.ext fun P => ?_
    obtain ⟨F, hF, -, htr⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hW hq P
    rw [htr]
    by_contra hne
    have hmem : F ∈ E.support := Finsupp.mem_support_iff.2 (by simpa using hne)
    exact (hEexc F hmem).map_genericPoint_ne P hF
  have hpush := RLinearlyEquivalentOver.transformDivisor hY hW hq hCl
  rw [map_add, transformDivisor_of_isRCartierPullback hY hW hq hG, hEzero, add_zero] at hpush
  have hC'c := isCartierCombination_of_rLE hpush hG.isCartierCombination
  obtain ⟨G', hG', -⟩ := existsUnique_isRCartierPullback q hC'c
  have hGG' : RLinearlyEquivalentOver (q ≫ πY) G' G :=
    RLinearlyEquivalentOver.pullback hpush hG' hG
  have hG'E : RLinearlyEquivalentOver (q ≫ πY) (G + E) (G' + E) :=
    rLE_congr (rLE_symm hGG') (by abel)
  have hN : RLinearlyEquivalentOver (q ≫ πY) (C - E - G') 0 :=
    rLE_congr (rLE_trans hCl hG'E) (by rw [sub_zero]; abel)
  have hnum := RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := k)
    (sX := q ≫ sY) hN
  have hnt : IsNumericallyTrivialOver k (q ≫ sY) q (C - E - G') := by
    have h : IsNumericallyTrivialOver k (q ≫ sY) (q ≫ πY) (C - E - G' - 0) := hnum
    rw [sub_zero] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1, h2, fun Γ hΓ => h3 Γ (fun x hx => by
      change πY (q x) = πY (q Γ.point)
      rw [hΓ x hx])⟩
  have hpush0 : RationalMap.transformDivisor (X := W) q.toRationalMap (C - E - G') = 0 := by
    rw [map_sub, map_sub, transformDivisor_of_isRCartierPullback hY hW hq hG', hEzero]
    simp
  have hN0 := IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero (sW := q ≫ sY) hY hW
    rfl hq hnt hpush0
  have hG'0 : 0 ≤ G' := (MMP.Fourfold.isEffective_of_isRCartierPullback q hG'.isRCartier
    (RationalMap.transformDivisor_nonneg _ hC0)).2 G' hG'
  have hCeq : C = E + G' := by
    rw [sub_sub, sub_eq_zero] at hN0
    exact hN0
  rw [hCeq]
  exact le_add_of_nonneg_right hG'0

end MMP.Mori.RDivisor
