module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.BasepointFree.RelativelyFreeLocalCriterion
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeProjection
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeAdditive
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor

/-!
# Components of a disjoint member of a free linear system are nef

Let `ρ : Y ⟶ U` be a morphism from a normal variety `Y` over a field `k`, `L` a `ρ`-free Cartier
divisor on `Y`, and `N ≥ 0` a divisor on `Y` with `N ∼_{ℝ,U} L` whose components are Cartier and
pairwise disjoint. Then every component of `N` is nef over `U`.

Indeed, let `C ⊆ Y` be a proper curve contracted by `ρ` and `N_j` a component of `N`. If
`C ⊄ N_j` then `N_j · C ≥ 0` because `N_j` is effective. Otherwise `C` is disjoint from every
other component of `N`, so `a_j (N_j · C) = N · C = L · C ≥ 0`, where `a_j > 0` is the
coefficient of `N_j` in `N`: `ℝ`-linear equivalence over `U` preserves intersection numbers with
curves contracted by `ρ`, and `L · C ≥ 0` because `L` is `ρ`-free.

## Main results

* `Divisor.isRelativelyNef_single_of_rLinearlyEquivalentOver_of_isRelativelyFreeDivisor`:
  every component of an effective divisor `N ∼_{ℝ,U} L`, with `L` a `ρ`-free Cartier divisor and
  the components of `N` Cartier and pairwise disjoint, is nef over `U`.

## Implementation notes

* The variety `Y` is a variety over `k` through its structure morphism `sY`; [BCHM] works over
  `ℂ`.
* A `ρ`-free Cartier divisor is a Cartier divisor `L` whose divisorial sheaf `𝒪_Y(L)` is
  `ρ`-free (`Fourfold.IsRelativelyFreeDivisor`); on the normal scheme `Y` this is
  `Mori.IsRelativelyFreeCartier` for the Cartier divisor whose Weil divisor is `L`.
* A component of `N` is a prime divisor `P` with `coeff_P N ≠ 0`, and "nef over `U`" is
  `Flips.IsRelativelyNef` along `ρ` of `P` as an `ℝ`-divisor.
* [BCHM] assumes `N` reduced, `ρ` proper and `U` normal; the proof uses none of these, so `N` is
  only assumed effective and `ρ` is an arbitrary morphism.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

variable {k : Type u} [Field k] {Y U : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [QuasiCompact sY]

/-- A `ρ`-free Cartier divisor has nonnegative degree on every proper curve contracted by `ρ`:
near the curve, a member `L + div ψ` of the linear system is effective and misses a point of the
curve. -/
private theorem degreeOn_nonneg_of_isRelativelyFreeDivisor (ρ : Y ⟶ U) {L : Divisor Y}
    (hL : L.IsCartier) (hfree : Fourfold.IsRelativelyFreeDivisor ρ L)
    (C : ProperCurve sY) (hC : C.IsContractedBy ρ) :
    0 ≤ L.degreeOn k sY C.ι C.dim_le hL := by
  classical
  obtain ⟨c₀, hc₀⟩ := MMP.Threefold.Mori.exists_ι_eq_point C.point
  obtain ⟨V, hxV, ψ, h1, h2⟩ :=
    (Fourfold.isRelativelyFreeDivisor_iff_forall_exists ρ hL).1 hfree C.point
  let W : Y.Opens := ρ ⁻¹ᵁ V
  have hxW : C.point ∈ W := hxV
  haveI : Nonempty W := ⟨⟨C.point, hxW⟩⟩
  haveI : IsIntegral W := inferInstance
  haveI : IsLocallyNoetherian W := inferInstance
  haveI : IsNormal W := inferInstance
  haveI : IsDominant W.ι := Opens.isDominant_ι (W.isOpen.dense ⟨_, hxW⟩)
  haveI : IsNoetherian Y := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace Y := inferInstance
  haveI : CompactSpace W :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (W : Set Y))
  haveI : QuasiCompact (W.ι ≫ sY) := inferInstance
  have hB'c : (L + principalDivisor ψ).IsCartier :=
    hL.add (Divisor.isCartier_principalDivisor ψ)
  have hp := Helpers_lem_bqp_exceptional_contracted.isPullback_restrictOpen W hB'c
  have hBWc := hp.isCartier hB'c
  have hr : Set.range C.ι ⊆ Set.range W.ι := by
    rintro _ ⟨c, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hc : C.ι c ∈ closure ({C.point} : Set Y) := C.range_ι ▸ ⟨c, rfl⟩
    change ρ (C.ι c) ∈ V
    rw [hC _ hc]; exact hxV
  set ι' := IsOpenImmersion.lift W.ι C.ι hr with hι'def
  have hι' : ι' ≫ W.ι = C.ι := IsOpenImmersion.lift_fac _ _ _
  have hBW0 : 0 ≤ (L + principalDivisor ψ).restrictOpen W := by
    intro E
    show (0 : ℤ) ≤ ((L + principalDivisor ψ).restrictOpen W).coeff E
    rw [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_add, coeff_principalDivisor]
    refine h1 _ ⟨(OpenWeilRestriction.primeDivisorMap W.ι E).genericPoint, ?_, ?_⟩
    · rw [PrimeDivisor.support_eq_closure]; exact subset_closure rfl
    · rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact (E.genericPoint).2
  have hne : ∃ c : C.scheme, ι' c ∉ ((L + principalDivisor ψ).restrictOpen W).supp := by
    refine ⟨c₀, fun hm => ?_⟩
    obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hm
    apply hE
    rw [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_add, coeff_principalDivisor]
    refine h2 _ ?_
    have := (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff W.ι E (ι' c₀)).2 hxE
    rw [← Scheme.Hom.comp_apply, hι'] at this
    rwa [show C.ι c₀ = C.point from hc₀] at this
  haveI : IsProper (ι' ≫ W.ι ≫ sY) := by rw [← Category.assoc, hι']; infer_instance
  have hdeg := (MMP.Threefold.Mori.degreeOn_nonneg_and_eq_zero_iff (W.ι ≫ sY) ι'
    C.dim_le _ hBWc hBW0 hne).1
  have hcmp : Divisor.degreeOn k (W.ι ≫ sY) ι' C.dim_le
        (DivisorWithCoeffs.restrictOpen W (L + principalDivisor ψ) : Divisor W.toScheme) hBWc =
      (L + principalDivisor ψ).degreeOn k sY C.ι C.dim_le hB'c := by
    have := hB'c.isInvertibleModule_divisorialSheaf
    have := hBWc.isInvertibleModule_divisorialSheaf
    haveI : IsProper (C.ι ≫ sY) := C.isProper_ι_comp
    haveI : IsProper ((ι' ≫ W.ι) ≫ sY) := by rw [hι']; infer_instance
    change MMP.Mori.degreeOn k (W.ι ≫ sY) ι' C.dim_le
        (Divisor.divisorialSheaf
          (DivisorWithCoeffs.restrictOpen W (L + principalDivisor ψ) : Divisor W.toScheme)) =
      MMP.Mori.degreeOn k sY C.ι C.dim_le (L + principalDivisor ψ).divisorialSheaf
    rw [degreeOn_eq_of_iso k (W.ι ≫ sY) ι' C.dim_le (hp.divisorialSheafIso (hBc := hB'c)),
      degreeOn_pullback_eq_degreeOn_comp (W.ι ≫ sY) sY W.ι ι' rfl]
    simp only [hι']
  have hlin : Divisor.degreeOn k sY C.ι C.dim_le (principalDivisor ψ)
      (Divisor.isCartier_principalDivisor ψ) = 0 :=
    Divisor.degreeOn_eq_zero_of_linearlyEquivalent sY C.ι C.dim_le _
      (Divisor.linearlyEquivalent_principalDivisor_zero ψ)
  have hadd := Divisor.degreeOn_add k sY C.ι C.dim_le L (principalDivisor ψ) hL
    (Divisor.isCartier_principalDivisor ψ)
  rw [← hcmp] at hadd
  rw [hlin, add_zero] at hadd
  rw [← hadd]
  exact hdeg

open Classical in
/-- The degree of the prime divisor `P` on `C`, or `0` when `P` is not Cartier. -/
private noncomputable def singleDegree (C : ProperCurve sY) (P : Mori.PrimeDivisor Y) : ℤ :=
  if h : Divisor.IsCartier (Finsupp.single P 1 : Divisor Y) then
    Divisor.degreeOn k sY C.ι C.dim_le (Finsupp.single P 1 : Divisor Y) h
  else 0

/-- A divisor which is an integral combination of Cartier prime divisors is Cartier, with the
corresponding combination of degrees on a proper curve. -/
private theorem exists_isCartier_degreeOn_sum (C : ProperCurve sY) (c : Mori.PrimeDivisor Y → ℤ)
    (s : Finset (Mori.PrimeDivisor Y)) (hs : ∀ P ∈ s, Divisor.IsCartier (Finsupp.single P 1 : Divisor Y))
    (D : Divisor Y) (hD : D = ∑ P ∈ s, c P • (Finsupp.single P 1 : Divisor Y)) :
    ∃ h : D.IsCartier,
      D.degreeOn k sY C.ι C.dim_le h = ∑ P ∈ s, c P * singleDegree C P := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty =>
    subst hD
    exact ⟨by simpa using Divisor.isCartier_zero, by simpa using Divisor.degreeOn_zero' k sY C.ι C.dim_le⟩
  | insert a s ha ih =>
    obtain ⟨h', hd'⟩ := ih (fun P hP => hs P (Finset.mem_insert_of_mem hP)) _ rfl
    have hsa := hs a (Finset.mem_insert_self a s)
    have hD' : D = c a • (Finsupp.single a 1 : Divisor Y) + ∑ P ∈ s, c P • (Finsupp.single P 1 : Divisor Y) := by
      rw [hD, Finset.sum_insert ha]
    subst hD'
    refine ⟨(hsa.zsmul _).add h', ?_⟩
    rw [Divisor.degreeOn_add k sY C.ι C.dim_le _ _ (hsa.zsmul _) h',
      MMP.Fourfold.degreeOn_zsmul sY C.ι C.dim_le _ hsa (c a), hd', Finset.sum_insert ha,
      singleDegree, dif_pos hsa]

/-- If `N ∼_{ℝ,U} L` along `ρ` and both are Cartier, they have the same degree on every proper
curve contracted by `ρ`. -/
private theorem degreeOn_eq_of_rLinearlyEquivalentOver (ρ : Y ⟶ U) {N L : Divisor Y}
    (hN : N.IsCartier) (hL : L.IsCartier)
    (h : RDivisor.RLinearlyEquivalentOver ρ (Divisor.toRDivisor N) (Divisor.toRDivisor L))
    (C : ProperCurve sY) (hC : C.IsContractedBy ρ) :
    N.degreeOn k sY C.ι C.dim_le hN = L.degreeOn k sY C.ι C.dim_le hL := by
  have h' := (RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := k)
    (sX := sY) h).2.2 C hC
  have hcart : ∀ j : Fin 2, (![N, L] j).IsCartier := by
    intro j; fin_cases j
    · exact hN
    · exact hL
  have h1 : IsRIntersectionNumber k sY (Divisor.toRDivisor N - Divisor.toRDivisor L)
      ![(1 : ℝ), -1] ![N, L] C
      (((N.degreeOn k sY C.ι C.dim_le hN : ℤ) : ℝ) - (L.degreeOn k sY C.ι C.dim_le hL : ℤ)) := by
    refine ⟨hcart, ![N.degreeOn k sY C.ι C.dim_le hN, L.degreeOn k sY C.ι C.dim_le hL], ?_, ?_, ?_⟩
    · simp [Fin.sum_univ_two, sub_eq_add_neg]
    · intro j; fin_cases j
      · exact (isCartierIntersectionNumber_iff_eq_degreeOn C _ _ _).2 rfl
      · exact (isCartierIntersectionNumber_iff_eq_degreeOn C _ _ _).2 rfl
    · simp [Fin.sum_univ_two, sub_eq_add_neg]
  have h0 : IsRIntersectionNumber k sY (0 : RDivisor Y) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor Y) C 0 :=
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  have := h' _ _ _ _ _ _ _ _ h1 h0
  exact_mod_cast sub_eq_zero.mp this

end Aux

/-- **Components of a disjoint member of a free linear system are nef.** Let `Y` be a normal
variety over a field `k`, `ρ : Y ⟶ U` a morphism, `L` a `ρ`-free Cartier divisor on `Y`, and
`N ≥ 0` a divisor on `Y` with `N ∼_{ℝ,U} L` whose components are Cartier and pairwise disjoint.
Then every component of `N` is nef over `U`. -/
@[mmp "lem_bsl_free_part_component_nef"]
public theorem Divisor.isRelativelyNef_single_of_rLinearlyEquivalentOver_of_isRelativelyFreeDivisor
    {k : Type u} [Field k] {Y U : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [QuasiCompact sY]
    (hY : Mori.IsVariety k sY) (ρ : Y ⟶ U)
    {L : Divisor Y} (hL : L.IsCartier) (hLfree : Fourfold.IsRelativelyFreeDivisor ρ L)
    {N : Divisor Y} (hN : 0 ≤ N)
    (hNL : RDivisor.RLinearlyEquivalentOver ρ (Divisor.toRDivisor N) (Divisor.toRDivisor L))
    (hNC : ∀ P, N.coeff P ≠ 0 → Divisor.IsCartier (Finsupp.single P 1 : Divisor Y))
    (hNdisj : ∀ P Q, N.coeff P ≠ 0 → N.coeff Q ≠ 0 → P ≠ Q →
      Disjoint (P.support : Set Y) (Q.support : Set Y)) :
    ∀ P, N.coeff P ≠ 0 → IsRelativelyNef k sY ρ (Finsupp.single P 1) := by
  classical
  intro P hP
  have hPc := hNC P hP
  have hsupp : ∀ (Q : Mori.PrimeDivisor Y) (x : Y),
      x ∈ DivisorWithCoeffs.supp (Finsupp.single Q 1 : Divisor Y) ↔ x ∈ Q.support := by
    intro Q x
    rw [DivisorWithCoeffs.mem_supp_iff]
    constructor
    · rintro ⟨E, hE, hxE⟩
      have : E = Q := by
        by_contra hne
        apply hE
        change (Finsupp.single Q (1 : ℤ)) E = 0
        exact Finsupp.single_eq_of_ne hne
      exact this ▸ hxE
    · intro hx
      exact ⟨Q, by simp [DivisorWithCoeffs.coeff], hx⟩
  have hsingle_nonneg : ∀ Q : Mori.PrimeDivisor Y, 0 ≤ (Finsupp.single Q 1 : Divisor Y) :=
    fun Q => Finsupp.single_nonneg.mpr zero_le_one
  have key : ∀ C : ProperCurve sY, C.IsContractedBy ρ →
      0 ≤ Divisor.degreeOn k sY C.ι C.dim_le (Finsupp.single P 1 : Divisor Y) hPc := by
    intro C hC
    obtain ⟨c₀, hc₀⟩ := MMP.Threefold.Mori.exists_ι_eq_point C.point
    by_cases hout : ∃ c : C.scheme, C.ι c ∉ DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor Y)
    · exact (MMP.Threefold.Mori.degreeOn_nonneg_and_eq_zero_iff sY C.ι C.dim_le _ hPc
        (hsingle_nonneg P) hout).1
    · push Not at hout
      have hNrep : N = ∑ Q ∈ N.support, N.coeff Q • (Finsupp.single Q 1 : Divisor Y) := by
        conv_lhs => rw [← Finsupp.sum_single N]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [Finsupp.smul_single_one]
        rfl
      obtain ⟨hNc, hNdeg⟩ := exists_isCartier_degreeOn_sum C (fun Q => N.coeff Q) N.support
        (fun Q hQ => hNC Q (Finsupp.mem_support_iff.mp hQ)) N hNrep
      have hLC := degreeOn_nonneg_of_isRelativelyFreeDivisor ρ hL hLfree C hC
      rw [← degreeOn_eq_of_rLinearlyEquivalentOver ρ hNc hL hNL C hC, hNdeg] at hLC
      have hzero : ∀ Q ∈ N.support, Q ≠ P → singleDegree C Q = 0 := by
        intro Q hQ hQP
        have hQc := hNC Q (Finsupp.mem_support_iff.mp hQ)
        rw [singleDegree, dif_pos hQc]
        have hnot : ∀ c : C.scheme,
            C.ι c ∉ DivisorWithCoeffs.supp (Finsupp.single Q 1 : Divisor Y) := by
          intro c hc
          rw [hsupp] at hc
          have hcP : C.ι c ∈ P.support := (hsupp P _).1 (hout c)
          exact Set.disjoint_left.mp (hNdisj P Q hP (Finsupp.mem_support_iff.mp hQ) (Ne.symm hQP))
            hcP hc
        exact ((MMP.Threefold.Mori.degreeOn_nonneg_and_eq_zero_iff sY C.ι C.dim_le _ hQc
          (hsingle_nonneg Q) ⟨c₀, hnot c₀⟩).2).mpr hnot
      rw [Finset.sum_eq_single_of_mem P (Finsupp.mem_support_iff.mpr hP)
        (fun Q hQ hQP => by rw [hzero Q hQ hQP, mul_zero]), singleDegree, dif_pos hPc] at hLC
      have hpos : (0 : ℤ) < N.coeff P := lt_of_le_of_ne (hN P) (Ne.symm hP)
      by_contra hneg
      push Not at hneg
      have := mul_neg_of_pos_of_neg hpos hneg
      omega
  refine ⟨1, fun _ => 1, fun _ => Finsupp.single P 1, fun _ => hPc, ?_, ?_⟩
  · ext Q
    simp [Divisor.coeff_toRDivisor]
    by_cases hQ : Q = P
    · subst hQ
      simp [DivisorWithCoeffs.coeff]
    · change (Finsupp.single P (1 : ℝ)) Q = (((Finsupp.single P (1 : ℤ)) Q : ℤ) : ℝ)
      rw [Finsupp.single_eq_of_ne hQ, Finsupp.single_eq_of_ne hQ]
      simp
  · intro C hC x hx
    obtain ⟨hL', d, hD', hd, hx'⟩ := hx
    have h0 := (isCartierIntersectionNumber_iff_eq_degreeOn C _ (hL' 0) (d 0)).1 (hd 0)
    have := key C hC
    rw [hx']
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    exact_mod_cast h0 ▸ this

end MMP.BCHM
