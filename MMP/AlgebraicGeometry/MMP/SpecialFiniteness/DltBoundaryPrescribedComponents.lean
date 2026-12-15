module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Singularities.PltDlt
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLc
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.NonKltCentresCartierPerturbation
public import MMP.AlgebraicGeometry.Singularities.DivisorOverBirationalModel
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# A dlt boundary with round-down `T` and prescribed components

Let `X` be a `ℚ`-factorial normal variety over a field of characteristic zero, `T` a prime
divisor of `X` and `(X, Δ_T)` a plt pair with `⌊Δ_T⌋ = T`. Given any finite set `𝒱` of prime
divisors of `X` not containing `T`, there is an `ℝ`-divisor `Δ♮` such that `(X, Δ♮)` is a dlt
pair with `⌊Δ♮⌋ = T` and every element of `𝒱` is a component of `Δ♮`.

The boundary is `Δ♮ = Δ_T + η H`, where `H = ∑_{P ∈ 𝒱} m_P P` is an effective Cartier divisor
(`m_P P` Cartier by `ℚ`-factoriality) whose support avoids `T`, the only non-klt centre of
`(X, Δ_T)`, and `η > 0` is small enough that `(X, Δ♮)` stays lc with `T` as its only non-klt
centre. Such a pair is plt, since a divisor over `X` of non-positive log discrepancy has the
prime divisor `T` as centre and so is not exceptional, hence it is dlt.

## Main results

* `BCHM.exists_isDivisoriallyLogTerminal_roundDown_eq_single`: the existence of `Δ♮`.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k` over a field `k` of
characteristic zero, whereas [BCHM] works over `ℂ`. [BCHM] assumes `X` projective; the argument
only uses that `X` is a `ℚ`-factorial normal variety, so projectivity is not assumed. The set `𝒱`
is a `Finset`, and "`P` is a component of `Δ♮`" is `P ∈ Δ♮.support`, i.e. `Δ♮` has nonzero
coefficient at `P`. [BCHM] proves dlt through log smoothness near the generic point of `T`; here
the pair `(X, Δ♮)` is shown to be purely log terminal, and a plt pair over a perfect field is dlt.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (proof of Theorem B from Theorem A)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A divisor over a normal variety which is not exceptional has the valuation of a prime divisor
`P` of the variety, and is centred at the generic point of `P`. -/
private theorem exists_valuation_eq_of_not_isExceptional (hX : IsNormalVariety k sX)
    (F : ProperDivisorOver k sX) (hF : ¬ F.IsExceptional) :
    ∃ P : Mori.PrimeDivisor X, F.valuation = P.divisorialValuation ∧
      F.f F.E.genericPoint = P.genericPoint := by
  obtain ⟨m, hm⟩ := Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim sX
  have hF' : ¬ F.toDivisorOver.IsExceptional := fun h =>
    hF ((Helpers_lem_bqp_exceptional_contracted.isExceptional_iff_two_le_coheight' hm F).mpr
      ((MMP.Mori.DivisorOver.isExceptional_iff_two_le_coheight hX _).mp h))
  obtain ⟨P, hP⟩ :=
    DivisorOver.exists_valuation_eq_divisorialValuation_of_not_isExceptional hX _ hF'
  refine ⟨P, hP, ?_⟩
  exact MMP.Positivity.DivisorOver.map_genericPoint_eq_of_valuation_eq hX.1
    (hP.trans (DivisorOver.valuation_ofPrimeDivisor hX P).symm)

/-- A plt pair is log canonical. -/
private theorem isLogCanonical_of_isPurelyLogTerminal [PerfectField k] {Δ : RDivisor X}
    (h : IsPurelyLogTerminal sX Δ) {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ)) : IsLogCanonical sX n K Δ := by
  rw [isLogCanonical_iff_logDiscrepancy]
  refine ⟨⟨h.isNormalVariety, h.isBoundary⟩, hK, hKΔ, ?_⟩
  rintro F ⟨-, D, rfl⟩ b hb
  by_cases hex : D.IsExceptional
  · exact (h.logDiscrepancy_pos n K D hex b hb).le
  · obtain ⟨P, hv, -⟩ := exists_valuation_eq_of_not_isExceptional h.isNormalVariety D hex
    rw [hv] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    rw [ha.eq_neg_coeff]
    linarith [(h.isBoundary P).2]

/-- A non-klt centre of a plt pair is the closure of the generic point of a prime divisor of
coefficient `1`. -/
private theorem exists_coeff_eq_one_of_isNonKltCentre [PerfectField k] {Δ : RDivisor X}
    (h : IsPurelyLogTerminal sX Δ) {W : Set X} (hW : IsNonKltCentre sX Δ W) :
    ∃ P : Mori.PrimeDivisor X, Δ.coeff P = 1 ∧ IsGenericPoint P.genericPoint W := by
  obtain ⟨-, F, n, K, b, hFW, hb, hb0⟩ := hW
  have hnex : ¬ F.IsExceptional := fun hex =>
    (not_lt.2 hb0) (h.logDiscrepancy_pos n K F hex b hb)
  obtain ⟨P, hv, hgp⟩ := exists_valuation_eq_of_not_isExceptional h.isNormalVariety F hnex
  rw [hv] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  have h0 := ha.eq_neg_coeff
  have h1 := (h.isBoundary P).2
  refine ⟨P, by linarith, ?_⟩
  rw [← hgp, ← hFW, F.center_eq_toDivisorOver_center,
    F.toDivisorOver.center_eq_closure_genericPoint]
  rfl

/-- On a log canonical pair, a prime divisor of coefficient `1` is a non-klt centre. -/
private theorem exists_isNonKltCentre_of_coeff_eq_one [PerfectField k] {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} (hΔ : IsLogCanonical sX n K Δ) (P : Mori.PrimeDivisor X)
    (hP : Δ.coeff P = 1) :
    ∃ W : Set X, IsNonKltCentre sX Δ W ∧ IsGenericPoint P.genericPoint W := by
  have hX := hΔ.1.isNormalVariety
  let DP : ProperDivisorOver k sX :=
    ⟨DivisorOver.ofPrimeDivisor k hX P, (inferInstance : IsProper (𝟙 X))⟩
  obtain ⟨a, ha⟩ := Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
    hX hΔ.2.1 hΔ.2.2.1 DP
  have hval : DP.valuation = P.divisorialValuation := DivisorOver.valuation_ofPrimeDivisor hX P
  have ha' : a = -1 := by
    have := IsDiscrepancy.eq_neg_coeff (hval ▸ ha)
    rw [this, hP]
  refine ⟨DP.center, ⟨⟨hX, fun Q => (hΔ.1.isBoundary Q).1, n, K, hΔ.2.1, hΔ.2.2.1⟩, DP, n, K,
    1 + a, rfl, ⟨a, ha, rfl⟩, by rw [ha']; norm_num⟩, ?_⟩
  rw [DP.center_eq_toDivisorOver_center, DP.toDivisorOver.center_eq_closure_genericPoint]
  rfl

/-- The generic point of a prime divisor `P` does not lie in the support of a divisor with
coefficient `0` along `P`. -/
private theorem genericPoint_notMem_supp {R : Type*} [Zero R] (D : DivisorWithCoeffs R X)
    (P : Mori.PrimeDivisor X) (h : D.coeff P = 0) : P.genericPoint ∉ (D.supp : Set X) := by
  intro hmem
  obtain ⟨Q, hQ, hQP⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  have hQT := MMP.Flips.eq_of_genericPoint_mem_primeDivisor_support hQP
  rw [← hQT] at hQ
  exact hQ h

end Aux

/-- **A dlt boundary with round-down `T` and prescribed components.** Let `X` be a
`ℚ`-factorial normal variety over a field of characteristic zero, `T` a prime divisor of `X`,
`(X, Δ_T)` a plt pair with `⌊Δ_T⌋ = T`, and `𝒱` a finite set of prime divisors of `X` with
`T ∉ 𝒱`. Then there is an `ℝ`-divisor `Δ♮` with `(X, Δ♮)` dlt, `⌊Δ♮⌋ = T`, and every element
of `𝒱` a component of `Δ♮`. -/
@[mmp "lem_bsl_bad_plt_large_support"]
public theorem exists_isDivisoriallyLogTerminal_roundDown_eq_single
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Fourfold.IsQFactorial sX) {T : Mori.PrimeDivisor X}
    {ΔT : RDivisor X} (hΔT : IsPurelyLogTerminal sX ΔT)
    (hΔTT : DivisorWithCoeffs.roundDown ΔT = Finsupp.single T 1)
    {𝒱 : Finset (Mori.PrimeDivisor X)} (hT𝒱 : T ∉ 𝒱) :
    ∃ Δ : RDivisor X, IsDivisoriallyLogTerminal sX Δ ∧
      DivisorWithCoeffs.roundDown Δ = Finsupp.single T 1 ∧ ∀ P ∈ 𝒱, P ∈ Δ.support := by
  classical
  obtain ⟨n, K, hK, hKΔ⟩ := hΔT.exists_isCanonicalDivisor
  have hlc : IsLogCanonical sX n K ΔT := isLogCanonical_of_isPurelyLogTerminal hΔT hK hKΔ
  have hrd : ∀ P : Mori.PrimeDivisor X,
      ⌊ΔT.coeff P⌋ = (Finsupp.single T (1 : ℤ) : Divisor X) P := fun P => by
    rw [← DivisorWithCoeffs.coeff_roundDown, hΔTT]
    rfl
  have hT1 : ΔT.coeff T = 1 := by
    have h1 := hrd T
    rw [Finsupp.single_eq_same, Int.floor_eq_iff, Int.cast_one] at h1
    linarith [(hΔT.isBoundary T).2, h1.1]
  have hone : ∀ P : Mori.PrimeDivisor X, ΔT.coeff P = 1 → P = T := fun P hP => by
    by_contra hne
    have h1 := hrd P
    rw [hP, Int.floor_one, Finsupp.single_apply, if_neg (Ne.symm hne)] at h1
    exact one_ne_zero h1
  choose m hm0 hmC using hX.2
  let Hz : Divisor X := ∑ P ∈ 𝒱, ((m (Finsupp.single P 1) : ℕ) : ℤ) • Finsupp.single P (1 : ℤ)
  have hHzC : Hz.IsCartier := by
    refine Finset.sum_induction _ (fun D : Divisor X => D.IsCartier)
      (fun _ _ => Divisor.IsCartier.add) Divisor.isCartier_zero (fun P _ => ?_)
    simpa using hmC (Finsupp.single P 1)
  have hHzapply : ∀ P, Hz P = if P ∈ 𝒱 then ((m (Finsupp.single P 1) : ℕ) : ℤ) else 0 := by
    intro P
    simp [Hz, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hHeffZ : ∀ P, 0 ≤ Hz P := fun P => by
    rw [hHzapply]
    split_ifs <;> simp
  have hHzT : Hz T = 0 := by rw [hHzapply, if_neg hT𝒱]
  have hHzpos : ∀ P ∈ 𝒱, 0 < Hz P := fun P hP => by
    rw [hHzapply, if_pos hP]
    exact_mod_cast hm0 _
  let HR : RDivisor X := Divisor.toRDivisor Hz
  have hHRapply : ∀ P, HR.coeff P = (Hz P : ℝ) := fun P => by
    simp [HR]
    rfl
  have hHReff : HR.IsEffective := fun P => by
    rw [hHRapply]
    exact_mod_cast hHeffZ P
  have hHRC : IsCartierCombination HR := ⟨1, fun _ => 1, fun _ => Hz, fun _ => hHzC, by
    simp [HR]
    rfl⟩
  have hHRT : HR.coeff T = 0 := by rw [hHRapply, hHzT]; simp
  have hHW : ∀ W : Set X, IsNonKltCentre sX ΔT W → ¬ W ⊆ (HR.supp : Set X) := by
    intro W hW hsub
    obtain ⟨P, hP1, hgen⟩ := exists_coeff_eq_one_of_isNonKltCentre hΔT hW
    have hPT := hone P hP1
    rw [hPT] at hgen
    exact genericPoint_notMem_supp HR T hHRT (hsub hgen.mem)
  have hHW' : ∀ Θ ∈ ({ΔT} : Set (RDivisor X)), ∀ W : Set X, IsNonKltCentre sX Θ W →
      ¬ W ⊆ (Hz.supp : Set X) := by
    intro Θ hΘ W hW hsub
    rw [Set.mem_singleton_iff.mp hΘ] at hW
    obtain ⟨P, hP1, hgen⟩ := exists_coeff_eq_one_of_isNonKltCentre hΔT hW
    have hPT := hone P hP1
    rw [hPT] at hgen
    exact genericPoint_notMem_supp Hz T hHzT (hsub hgen.mem)
  obtain ⟨η₁, hη₁, hlc'⟩ := exists_pos_forall_isLogCanonical_add_smul_of_isCompact (sX := sX)
    (n := n) (K := K) (AffineMap.const ℝ ℝ ΔT) (C := ({0} : Set ℝ)) isCompact_singleton
    (fun x _ => hlc) hHReff hHRC (fun x _ W hW => hHW W hW)
  haveI : FiniteDimensional ℝ (affineSpan ℝ {ΔT}).direction :=
    finiteDimensional_direction_affineSpan_of_finite ℝ (Set.finite_singleton ΔT)
  obtain ⟨η₂, hη₂, hsame⟩ := exists_pos_forall_isNonKltCentre_add_smul_iff (sX := sX) (n := n)
    (K := K) (affineSpan ℝ {ΔT}) (𝒦 := {ΔT}) (by simpa using subset_affineSpan ℝ {ΔT})
    (by rw [Set.image_singleton]; exact isCompact_singleton)
    (fun Θ hΘ => by rw [Set.mem_singleton_iff.mp hΘ]; exact hlc)
    (H := Hz) hHeffZ hHzC hHW'
  set η := min η₁ η₂ with hη
  have hηpos : 0 < η := lt_min hη₁ hη₂
  let Δ : RDivisor X := ΔT + η • HR
  have hlcΔ : IsLogCanonical sX n K Δ :=
    hlc' 0 (Set.mem_singleton 0) η ⟨hηpos.le, min_le_left _ _⟩
  have hsameΔ : ∀ W : Set X, IsNonKltCentre sX Δ W ↔ IsNonKltCentre sX ΔT W := fun W =>
    hsame ΔT rfl η ⟨hηpos.le, min_le_right _ _⟩ W
  have hΔcoeff : ∀ P, Δ.coeff P = ΔT.coeff P + η * (Hz P : ℝ) := fun P => by
    simp only [Δ, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul,
      hHRapply]
  have hpair : IsLogPair sX Δ :=
    ⟨hlcΔ.1.isNormalVariety, fun E => (hlcΔ.1.isBoundary E).1, n, K, hlcΔ.2.1, hlcΔ.2.2.1⟩
  have hpltΔ : IsPurelyLogTerminal sX Δ := by
    refine ⟨hpair, hlcΔ.1.isBoundary, fun n' K' E hE b hb => ?_⟩
    by_contra hb0
    push Not at hb0
    have hNK : IsNonKltCentre sX Δ (E.center : Set X) := ⟨hpair, E, n', K', b, rfl, hb, hb0⟩
    obtain ⟨P, -, hgen⟩ := exists_coeff_eq_one_of_isNonKltCentre hΔT ((hsameΔ _).mp hNK)
    have hgen' : IsGenericPoint (E.f E.E.genericPoint) (E.center : Set X) := by
      rw [E.center_eq_toDivisorOver_center, E.toDivisorOver.center_eq_closure_genericPoint]
      rfl
    have heq : P.genericPoint = E.f E.E.genericPoint := hgen.eq hgen'
    obtain ⟨m', hm'⟩ := Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim sX
    have h2 := (Helpers_lem_bqp_exceptional_contracted.isExceptional_iff_two_le_coheight' hm' E).mp
      hE
    rw [← heq, P.coheight_genericPoint] at h2
    norm_num at h2
  have hcoeff_lt : ∀ P, P ≠ T → Δ.coeff P < 1 := by
    intro P hPT
    refine lt_of_le_of_ne (hlcΔ.1.isBoundary P).2 fun h1 => ?_
    obtain ⟨W, hW, hgen⟩ := exists_isNonKltCentre_of_coeff_eq_one hlcΔ P h1
    obtain ⟨Q, hQ1, hgenQ⟩ := exists_coeff_eq_one_of_isNonKltCentre hΔT ((hsameΔ W).mp hW)
    have hQT := hone Q hQ1
    rw [hQT] at hgenQ
    exact hPT (AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hgen.eq hgenQ))
  have hround : DivisorWithCoeffs.roundDown Δ = Finsupp.single T 1 := by
    refine DivisorWithCoeffs.ext' fun P => ?_
    rw [DivisorWithCoeffs.coeff_roundDown]
    by_cases hPT : P = T
    · rw [hPT, DivisorWithCoeffs.coeff_single_self, hΔcoeff, hT1, hHzT]
      simp
    · rw [DivisorWithCoeffs.coeff_single_of_ne (Ne.symm hPT), Int.floor_eq_zero_iff]
      exact ⟨(hlcΔ.1.isBoundary P).1, hcoeff_lt P hPT⟩
  have hsupp : ∀ P ∈ 𝒱, P ∈ Δ.support := fun P hP => by
    rw [Finsupp.mem_support_iff]
    have h2 : 0 < (Hz P : ℝ) := by exact_mod_cast hHzpos P hP
    have h3 := (hΔT.isBoundary P).1
    have h4 := mul_pos hηpos h2
    show Δ.coeff P ≠ 0
    rw [hΔcoeff]
    exact (by linarith : 0 < ΔT.coeff P + η * (Hz P : ℝ)).ne'
  exact ⟨Δ, hpltΔ.isDivisoriallyLogTerminal, hround, hsupp⟩

end MMP.BCHM
