module
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancyLocal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenCentre
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentre
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentreCoefficients
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentreStratum
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier

/-!
# A dlt pair whose round down is a prime divisor is plt

Let `(X, Δ)` be a divisorially log terminal pair whose round down `⌊Δ⌋ = T` is a prime divisor.
Then `(X, Δ)` is purely log terminal. Indeed, let `F` be an exceptional divisor over `X`. If its
centre lies in the closed subset `Z` of `BCHM.IsDivisoriallyLogTerminal`, then `a_ℓ(F, X, Δ) > 0`
by definition. Otherwise the log discrepancy is computed on the log smooth pair
`(X ∖ Z, Δ|_{X ∖ Z})`; if it were non-positive, the centre of `F` would be a stratum of the
components of coefficient one, all of which equal `T`, so it would be `T` or `X`, which have
codimension at most one.

## Main results

* `BCHM.IsDivisoriallyLogTerminal.isPurelyLogTerminal_of_roundDown_eq_single`: a dlt pair with
  `⌊Δ⌋ = T` prime is plt.

## Implementation notes

The hypothesis `⌊Δ⌋ = T` is the equality `Mori.DivisorWithCoeffs.roundDown Δ = T` of Weil
divisors, with `T` the prime divisor regarded as the divisor `Finsupp.single T 1`. The base field
is any perfect field; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- On a log smooth open piece `(U, Δ|_U)`, the trace on `U` of the centre of a divisor of
non-positive log discrepancy is the trace of the unique prime divisor `T` of coefficient one. -/
private theorem exists_center_eq_support_inter {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {Δ : RDivisor X}
    {T : Mori.PrimeDivisor X} (hT : DivisorWithCoeffs.roundDown Δ = Finsupp.single T 1)
    (U : X.Opens) [Nonempty U] [CompactSpace U]
    (hΘ : IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ))
    (hΘ1 : ∀ P, (DivisorWithCoeffs.restrictOpen U Δ).coeff P ≤ 1)
    (ν : ProperDivisorOver k (U.ι ≫ sX)) {n : ℕ} {K : Divisor U} {b : ℝ}
    (hb : IsLogDiscrepancy (U.ι ≫ sX) n K (DivisorWithCoeffs.restrictOpen U Δ) ν.valuation b)
    (hb0 : b ≤ 0) :
    ∃ x₀ : U, U.ι x₀ = T.genericPoint ∧
      U.ι '' (ν.center : Set U) = (T.support : Set X) ∩ U := by
  classical
  obtain ⟨P₀, hP₀c, hP₀s⟩ := hΘ.exists_coeff_eq_one_of_isLogDiscrepancy_nonpos hΘ1 ν hb hb0
  have hone : ∀ P : Mori.PrimeDivisor U, (DivisorWithCoeffs.restrictOpen U Δ).coeff P = 1 →
      OpenWeilRestriction.primeDivisorMap U.ι P = T := by
    intro P hP
    rw [DivisorWithCoeffs.coeff_restrictOpen] at hP
    have h1 := DivisorWithCoeffs.coeff_roundDown Δ (OpenWeilRestriction.primeDivisorMap U.ι P)
    rw [hT, hP] at h1
    by_contra hne
    simp [DivisorWithCoeffs.coeff, Finsupp.single_apply, Ne.symm hne] at h1
  have hmax := hΘ.maximal_center_subset_iInter_of_isLogDiscrepancy_nonpos hΘ1 ν hb hb0
  have hI : (⋂ P ∈ {P : Mori.PrimeDivisor U | (DivisorWithCoeffs.restrictOpen U Δ).coeff P ≠ 0 ∧
      (ν.center : Set U) ⊆ P.support}, (P.support : Set U)) = P₀.support := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    refine ⟨fun hx => hx P₀ ⟨by simp [hP₀c], hP₀s⟩, fun hx P hP => ?_⟩
    have : P = P₀ := OpenWeilRestriction.primeDivisorMap_injective U.ι
      ((hone P (hΘ.coeff_eq_one_of_isLogDiscrepancy_nonpos hΘ1 ν hb hb0 hP.1 hP.2)).trans
        (hone P₀ hP₀c).symm)
    rw [this]
    exact hx
  rw [hI] at hmax
  have hirr : IsIrreducible (P₀.support : Set U) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isIrreducible_singleton.closure
  have hceq : (ν.center : Set U) = P₀.support :=
    le_antisymm hmax.1.2 (hmax.2 ⟨hirr, subset_rfl⟩ hP₀s)
  have hPT := hone P₀ hP₀c
  refine ⟨P₀.genericPoint, ?_, ?_⟩
  · have := OpenWeilRestriction.genericPoint_primeDivisorMap U.ι P₀
    rw [hPT] at this
    exact this.symm
  · rw [hceq]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, x.2⟩
      rw [← hPT]
      exact (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι P₀ x).2 hx
    · rintro ⟨hy, hyU⟩
      refine ⟨⟨y, hyU⟩, ?_, rfl⟩
      rw [← hPT] at hy
      exact (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι P₀
        ⟨y, hyU⟩).1 hy

/-- The centre of a proper divisor over `X` is the closure of the point `f(η_E)`. -/
private theorem coe_center_eq_closure {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} (E : ProperDivisorOver k sX) :
    (E.center : Set X) = closure {E.f E.E.genericPoint} := by
  rw [E.center_eq_toDivisorOver_center]
  exact E.toDivisorOver.center_eq_closure_genericPoint

/-- If the traces of the centre of `E` and of `T` on an open set `W` containing both generic points
agree, then `E` maps its generic point to the generic point of `T`. -/
private theorem genericPoint_eq_of_center_inter_eq {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)}
    (E : ProperDivisorOver k sX) (T : Mori.PrimeDivisor X) (W : X.Opens)
    (hE : E.f E.E.genericPoint ∈ W) (hT : T.genericPoint ∈ W)
    (heq : (E.center : Set X) ∩ W = (T.support : Set X) ∩ W) :
    E.f E.E.genericPoint = T.genericPoint := by
  have hηc : E.f E.E.genericPoint ∈ (E.center : Set X) := by
    rw [coe_center_eq_closure]
    exact subset_closure rfl
  have hTg : T.genericPoint ∈ (T.support : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hη1 : E.f E.E.genericPoint ∈ (T.support : Set X) :=
    ((Set.ext_iff.1 heq _).1 ⟨hηc, hE⟩).1
  have hη2 : T.genericPoint ∈ (E.center : Set X) :=
    ((Set.ext_iff.1 heq _).2 ⟨hTg, hT⟩).1
  rw [coe_center_eq_closure] at hη2
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hη1
  exact ((specializes_iff_mem_closure.2 hη1).antisymm (specializes_iff_mem_closure.2 hη2)).eq.symm

/-- **A dlt pair with prime round down is plt.** Let `(X, Δ)` be a divisorially log terminal pair
over a perfect field such that `⌊Δ⌋ = T` is a prime divisor. Then `(X, Δ)` is purely log
terminal. -/
@[mmp "lem_bsl_dlt_prime_floor_plt"]
public theorem IsDivisoriallyLogTerminal.isPurelyLogTerminal_of_roundDown_eq_single
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Δ : RDivisor X} (h : IsDivisoriallyLogTerminal sX Δ) {T : Mori.PrimeDivisor X}
    (hT : DivisorWithCoeffs.roundDown Δ = Finsupp.single T 1) :
    IsPurelyLogTerminal sX Δ := by
  refine ⟨h.toIsLogPair, h.isBoundary, fun n K E hE b hb => ?_⟩
  by_contra hneg
  have hb0 : b ≤ 0 := not_lt.1 hneg
  obtain ⟨Z, hZlog, hZpos⟩ := h.exists_closeds
  by_cases hc : (E.center : Set X) ⊆ Z
  · exact hneg (hZpos n K E hc b hb)
  obtain ⟨a, ⟨hK, hKΔ, _, _, _, _, _, _, _, _, hwith⟩, _⟩ := id hb
  have hEU : E.f E.E.genericPoint ∈ (Z.compl : X.Opens) := by
    by_contra hnot
    refine hc ?_
    rw [coe_center_eq_closure]
    refine closure_minimal (Set.singleton_subset_iff.2 ?_) Z.isClosed
    by_contra hz
    exact hnot hz
  have hU : ((E.center : Set X) ∩ (Z.compl : X.Opens)).Nonempty := by
    refine ⟨E.f E.E.genericPoint, ?_, hEU⟩
    rw [coe_center_eq_closure]
    exact subset_closure rfl
  haveI : Nonempty (Z.compl : X.Opens) := ⟨⟨_, hEU⟩⟩
  have hUv : IsNormalVariety k (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) :=
    hZlog.isLogPair.isNormalVariety
  haveI : CompactSpace (Z.compl : X.Opens) := by
    haveI : AlgebraicGeometry.IsVariety k (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) := hUv.1
    exact QuasiCompact.compactSpace_of_compactSpace (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX)
  obtain ⟨hY, hf, hp, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen E _ hU
  have hres := (ProperDivisorOver.isLogDiscrepancy_restrict_iff h.isNormalVariety hK hKΔ E _ hU hY
    hf E' hE' b).2 hb
  have hcen := ProperDivisorOver.image_ι_center_restrict_eq_inter E _ hY hf E'
    (by
      ext y
      rw [Set.mem_preimage, ← hE']
      exact (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff _ E' y).symm)
  obtain ⟨x₀, hx₀, himg⟩ := exists_center_eq_support_inter hT (Z.compl : X.Opens) hZlog
    (fun P => by
      rw [DivisorWithCoeffs.coeff_restrictOpen]
      exact (h.isBoundary _).2) _ hres hb0
  have heq : (E.center : Set X) ∩ (Z.compl : X.Opens) = (T.support : Set X) ∩ (Z.compl : X.Opens) :=
    hcen.symm.trans himg
  have hspec := genericPoint_eq_of_center_inter_eq E T _ hEU
    (by rw [← hx₀]; exact x₀.2) heq
  have h2 := Helpers_lem_bsl_snc_terminal.two_le_codimension_center hwith.2.1 hE
  rw [ProperDivisorOver.center_eq_toDivisorOver_center,
    MMP.Positivity.DivisorOver.codimension_center, hspec, T.coheight_genericPoint] at h2
  exact absurd h2 (by norm_num)

end MMP.BCHM
