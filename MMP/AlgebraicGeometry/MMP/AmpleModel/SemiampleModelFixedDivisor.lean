module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.SemiampleModel
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableFixedDivisor
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackAvoidsComponents
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.MMP.Contraction.SemiampleContraction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.Resolution.SNCWeight.StratumBlowup

/-!
# Semiample models contract the stable fixed divisor

Let `π : X ⟶ U` be a morphism of normal projective varieties over a field `k`, `D` an
`ℝ`-Cartier divisor on `X` and `φ : X ⤏ Y` a semiample model of `D` over `U`. Every prime divisor
`P` of `X` contained in the stable fixed divisor of `D` over `U` is contracted by `φ`: its
birational transform `φ_* P` is zero.

## Main results

* `BCHM.RationalMap.IsSemiampleModel.transformPrimeDivisor_eq_none`: a prime divisor in the stable
  fixed divisor of `D` over `U` has no transform under a semiample model of `D`.

## Implementation notes

The stable fixed divisor of `D` over `U` is `Mori.RDivisor.stableFixedDivisorOver π D`. The
conclusion `φ_* P = 0` is stated as `Mori.RationalMap.transformPrimeDivisor φ P = none`, i.e. `φ`
has no prime divisor of `Y` as the transform of `P`; for every coefficient ring this gives
`Mori.RationalMap.transformDivisor φ (Finsupp.single P r) = 0` by
`Mori.RationalMap.transformDivisor_single_of_eq_none`.

No separate `ℝ`-Cartier hypothesis on `D` is stated: `BCHM.RationalMap.IsSemiampleModel` includes
it, through the pull-back of `D` to a common resolution.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.6(3)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

open MMP.Flips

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

/-- On a normal projective variety `Y` over a normal projective variety `U`, an `ℝ`-Cartier divisor
`D'` semiample over `U` is `ℝ`-linearly equivalent over `U` to an effective `ℝ`-Cartier divisor `C`
whose coefficient at a given prime divisor `Q` of `Y` is zero. -/
private theorem exists_effective_rLE_coeff_eq_zero
    {k : Type u} [Field k] {Y U : Scheme.{u}} [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} {πY : Y ⟶ U}
    (hYn : IsNormalVariety k sY) (hYp : IsProjectiveVariety k sY)
    (hUn : IsNormalVariety k sU) (hUp : IsProjectiveVariety k sU) (hπY : πY ≫ sU = sY)
    {D' : RDivisor Y} (hD' : IsCartierCombination D') (hsemi : IsSemiampleOver πY D')
    (Q : MMP.Mori.PrimeDivisor Y) :
    ∃ C : RDivisor Y, 0 ≤ C ∧ IsCartierCombination C ∧ RLinearlyEquivalentOver πY C D' ∧
      C.coeff Q = 0 := by
  classical
  obtain ⟨Z, hZl, hZc, hZn, sZ, πZ, h, H, G, hZnv, hZp, hπZ, hcontr, hhπ, hamp, hpb, hlin⟩ :=
    IsSemiampleOver.exists_isContraction hYn hYp hUn hUp hπY hsemi
  haveI := hZl
  haveI := hZc
  haveI := hZn
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : IsIntegral Z := hZnv.1.toIsIntegral
  haveI : Surjective h := ⟨IsContraction.surjective hcontr⟩
  have hHc : IsCartierCombination H := hpb.isCartierCombination
  haveI : IsQuasiProjectiveVariety k sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sU
  obtain ⟨CZ, ⟨hCZ0, hCZl⟩, hCZ⟩ :=
    IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp (ι := Unit)
      hZnv inferInstance hπZ hamp (fun _ => h '' (Q.support : Set Y))
      (fun _ => ⟨h Q.genericPoint, Q.genericPoint, by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl, rfl⟩)
  have hCZc : IsCartierCombination CZ := isCartierCombination_of_rLE hCZl hHc
  obtain ⟨CY, hCY, -⟩ := existsUnique_isRCartierPullback h hCZc
  have hCY0 : 0 ≤ CY :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback h hCY.isRCartier hCZ0).2 CY hCY
  have hCYl : RLinearlyEquivalentOver (h ≫ πZ) CY G :=
    RLinearlyEquivalentOver.pullback hCZl hCY hpb
  rw [hhπ] at hCYl
  have hCYD : RLinearlyEquivalentOver πY CY D' := rLE_trans hCYl (rLE_symm hlin)
  exact ⟨CY, hCY0, isCartierCombination_of_rLE hCYD hD', hCYD,
    hCY.coeff_eq_zero_of_not_image_subset_supp Q (hCZ ())⟩

end MMP.Mori.RDivisor

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X Y U : Scheme.{u}}
  [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
  [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]

/-- A prime divisor `P` of `X` contained in the stable fixed divisor of `D` over `U` is
exceptional for a semiample model `φ : X ⤏ Y` of `D` over `U`: `φ_* P = 0`. -/
@[mmp "lem_bcv_ample_iii_b"]
public theorem IsSemiampleModel.transformPrimeDivisor_eq_none
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} {D : RDivisor X}
    (hXn : IsNormalVariety k sX) (hXp : Mori.IsProjectiveVariety k sX)
    (hUn : IsNormalVariety k sU) (hUp : Mori.IsProjectiveVariety k sU) (hπ : π ≫ sU = sX)
    (hφ : IsSemiampleModel sX sY π πY φ D)
    {P : Mori.PrimeDivisor X} (hP : P ∈ RDivisor.stableFixedDivisorOver π D) :
    Mori.RationalMap.transformPrimeDivisor φ P = none := by
  classical
  by_contra hne
  obtain ⟨Q, hQ⟩ := Option.ne_none_iff_exists'.1 hne
  have hYn := hφ.isNormalVariety
  have hnp := hφ.isNonPositive
  have hbc := hnp.isBirationalContractionOver
  haveI : IsIntegral X := hXn.1.toIsIntegral
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : IsIntegral U := hUn.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI : U.IsSeparated := by
    have := hUn.1
    have h : Limits.terminal.from U = sU ≫ Limits.terminal.from (Spec (.of k)) :=
      Limits.terminal.hom_ext _ _
    refine (Scheme.isSeparated_iff U).2 ?_
    rw [h]
    infer_instance
  obtain ⟨W, p, q, hres, hWl, hWn, pD, qD', hpD, hqD', hE0, hEexc⟩ := hnp.exists_commonResolution
  haveI := hWl
  haveI := hWn
  have hWv := hres.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hWv.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  have hWq : IsNormalVariety k (q ≫ sY) := hres.comp_eq_comp ▸ hWv
  have hbase : p ≫ π = q ≫ πY := hres.comp_eq_comp_of_isOver hbc.isOver
  have hπY : πY ≫ sU = sY := by
    refine ext_of_isDominant q ?_
    rw [← Category.assoc, ← hbase, Category.assoc, hπ, hres.comp_eq_comp]
  have hYp : Mori.IsProjectiveVariety k sY :=
    IsProjectiveVariety.of_isProjective hUp hbc.isGrothendieckProjective_target hπY
  have hD'c : IsCartierCombination (Mori.RationalMap.transformDivisor φ D) :=
    hqD'.isCartierCombination
  obtain ⟨CY, hCY0, hCYc, hCYD, hCYQ⟩ := RDivisor.exists_effective_rLE_coeff_eq_zero hYn hYp hUn hUp
    hπY hD'c hφ.isSemiampleOver Q
  have hsep : ∀ {Z : Scheme.{u}} {s : Z ⟶ Spec (.of k)}, IsNormalVariety k s →
      IsSeparated (Z ↘ Limits.terminal Scheme) := fun {Z s} hZ => by
    have := hZ.1
    rw [show (Z ↘ Limits.terminal Scheme) = s ≫ (Spec (.of k) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (X ↘ Limits.terminal Scheme) := hsep hXn
  haveI : IsSeparated (Y ↘ Limits.terminal Scheme) := hsep hYn
  have hbp := hres.isBirationalMorphism_fst
  have hbq := hres.isBirationalMorphism_snd
  obtain ⟨CYW, hCYW, -⟩ := existsUnique_isRCartierPullback q hCYc
  have hCYW0 : 0 ≤ CYW :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback q hCYW.isRCartier hCY0).2 CYW hCYW
  have hlin1 : RDivisor.RLinearlyEquivalentOver (q ≫ πY) CYW qD' :=
    RDivisor.RLinearlyEquivalentOver.pullback hCYD hCYW hqD'
  rw [← hbase] at hlin1
  have hCW0 : 0 ≤ CYW + (pD - qD') := add_nonneg hCYW0 hE0
  have hCWl : RDivisor.RLinearlyEquivalentOver (p ≫ π) (CYW + (pD - qD')) pD :=
    RDivisor.rLE_congr hlin1 (by abel)
  have hpush := RDivisor.RLinearlyEquivalentOver.transformDivisor hXn hWv hbp hCWl
  rw [transformDivisor_of_isRCartierPullback hXn hWv hbp hpD] at hpush
  have hCmem : MMP.Mori.RationalMap.transformDivisor (X := W) p.toRationalMap
      (CYW + (pD - qD')) ∈ RDivisor.realLinearSystemOver π D :=
    ⟨MMP.Mori.RationalMap.transformDivisor_nonneg _ hCW0, hpush⟩
  have hle : (P.support : Set X) ⊆
      (MMP.Mori.RationalMap.transformDivisor (X := W) p.toRationalMap
        (CYW + (pD - qD'))).supp := by
    have h1 : P.idealSheaf.support ≤ RDivisor.stableBaseLocusOver π D := hP
    have h2 : RDivisor.stableBaseLocusOver π D ≤ (MMP.Mori.RationalMap.transformDivisor
        (X := W) p.toRationalMap (CYW + (pD - qD'))).supp := by
      unfold RDivisor.stableBaseLocusOver
      exact iInf₂_le _ hCmem
    exact h1.trans h2
  have hgp : P.genericPoint ∈ (MMP.Mori.RationalMap.transformDivisor (X := W) p.toRationalMap
      (CYW + (pD - qD'))).supp :=
    hle (by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl)
  obtain ⟨E, hEc, hgE⟩ := DivisorWithCoeffs.mem_supp_iff.1 hgp
  have hPE : P = E := MMP.Fourfold.SNCWeight.PrimeDivisorUnion.eq_of_support_subset (by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact closure_minimal (Set.singleton_subset_iff.2 hgE)
      (MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isClosed_support E))
  subst hPE
  obtain ⟨PW, hPWgp, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hXn hWv hbp P
  have hCPW : (CYW + (pD - qD')) PW ≠ 0 := by
    rw [← htr (CYW + (pD - qD'))]
    exact hEc
  have hPWp : MMP.Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap PW = some P :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p PW P).2 hPWgp
  have hPWQ : MMP.Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap PW = some Q := by
    have hq1 := IsCommonResolution.transformDivisor_snd_eq hXn hYn hbc hres
      (Finsupp.single PW (1 : ℝ))
    rw [MMP.Mori.RationalMap.transformDivisor_single_of_eq_some hPWp,
      MMP.Mori.RationalMap.transformDivisor_single_of_eq_some hQ] at hq1
    rcases hqPW : MMP.Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap PW with
      _ | Q'
    · rw [MMP.Mori.RationalMap.transformDivisor_single_of_eq_none hqPW] at hq1
      exact absurd hq1.symm (Finsupp.single_ne_zero.2 one_ne_zero)
    · rw [MMP.Mori.RationalMap.transformDivisor_single_of_eq_some hqPW] at hq1
      rw [Finsupp.single_left_inj one_ne_zero.symm.symm] at hq1
      rw [hq1]
  have hqgp : q PW.genericPoint = Q.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q PW Q).1 hPWQ
  have hE : (pD - qD') PW = 0 := by
    by_contra hne'
    exact (hEexc PW hne').map_genericPoint_ne Q hqgp
  have hC1 : CYW PW = 0 := by
    have := hCYW.coeff_of_transformPrimeDivisor_eq_some hYn hWq hbq hPWQ
    rw [← hCYQ]
    exact this
  apply hCPW
  rw [Finsupp.add_apply, hC1, hE, add_zero]

end MMP.BCHM.RationalMap
