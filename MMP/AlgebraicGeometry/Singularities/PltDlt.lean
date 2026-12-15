module

public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Dlt.GenericLogSmoothCriterion
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Purely log terminal pairs are divisorially log terminal

A plt log pair `(X, Δ)` is dlt. A divisor over `X` that is not exceptional is a prime divisor `P`
of `X`, of log discrepancy $1 - \operatorname{mult}_P Δ \ge 0$ since `Δ` is a boundary; since
exceptional divisors have positive log discrepancy, `(X, Δ)` is log canonical and its non-klt
centres are the prime divisors `P` with $\operatorname{mult}_P Δ = 1$. At the generic point of such
a `P` the variety `X` is smooth (it is normal) and `P` is the only component of
$\operatorname{Supp} Δ$ through it, so the pair is log smooth on a neighbourhood of that generic
point. A pair log smooth near the generic point of every non-klt centre is dlt, by
`BCHM.isDivisoriallyLogTerminal_iff_forall_isNonKltCentre`.

## Main results

* `BCHM.IsPurelyLogTerminal.isDivisoriallyLogTerminal`: a plt pair is dlt.

## Implementation notes

The base field `k` is an arbitrary perfect field rather than `ℂ`. Perfectness makes a normal
variety smooth at its points of codimension at most one, and a reduced prime divisor smooth at its
generic point; over an imperfect field a regular variety may be nowhere smooth, and then it has no
nonempty log smooth open subset, so it is not dlt.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- If the range of an open immersion `j` lies in the smooth locus of `g`, then `j ≫ g` is
smooth. -/
private theorem isSmoothScheme_comp_of_range_subset {X Y Z : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] (g : Y ⟶ Z) [LocallyOfFinitePresentation g]
    (hj : Set.range j ⊆ (g.smoothLocus : Set Y)) : IsSmoothScheme (j ≫ g) := by
  rw [IsSmoothScheme, smoothLocus_eq_smoothLocus,
    ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
  intro x _
  exact hj ⟨x, rfl⟩

/-- The restriction of a log pair to a nonempty open subscheme is a log pair. -/
private theorem isLogPair_restrictOpen {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (U : X.Opens)
    [Nonempty U] : IsLogPair (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  have hX := hΔ.isNormalVariety
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  obtain ⟨n, K, hK, m, r, L, hLc, hsum⟩ := hΔ.exists_isCanonicalDivisor
  refine ⟨hX.restrictOpen U, fun P => ?_, n, K.restrictOpen U, hK.restrictOpen hX U, m, r,
    fun j => (L j).restrictOpen U,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hLc j) U, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hΔ.isEffective _
  · ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hsum
    have h1 : ∀ Q : MMP.Mori.PrimeDivisor X,
        (∑ j, r j • (L j).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * ((L j).coeff Q : ℝ) := fun Q => coeff_sum_smul_toRDivisor r L Q
    have h2 : ∀ Q : MMP.Mori.PrimeDivisor U.toScheme,
        (∑ j, r j • ((L j).restrictOpen U).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * (((L j).restrictOpen U).coeff Q : ℝ) := fun Q =>
      coeff_sum_smul_toRDivisor r (fun j => (L j).restrictOpen U) Q
    rw [h1] at key
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen] at key ⊢
    exact key

/-- **Local equation of a smooth prime divisor.** If `Y` and a prime divisor `E` of `Y` are smooth
over a perfect field and `x ∈ E`, a local equation of `E` at `x` is a member of a regular system of
parameters of `𝒪_{Y,x}`. -/
private theorem exists_isRegularSystemOfParameters_stalk_idealSheaf [PerfectField k]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] [LocallyOfFiniteType sY]
    (hsm : IsSmoothScheme sY) (E : Mori.PrimeDivisor Y)
    (hE : IsSmoothScheme (E.idealSheaf.subschemeι ≫ sY)) {x : Y} (hx : x ∈ E.support) :
    ∃ (n : ℕ) (z : Fin n → Y.presheaf.stalk x) (i : Fin n), IsRegularSystemOfParameters z ∧
      IdealSheafData.stalk E.idealSheaf x = Ideal.span {z i} := by
  haveI : Smooth sY := (isSmoothScheme_iff _).1 hsm
  haveI : IsRegularLocalRing (Y.presheaf.stalk x) :=
    (MMP.Flips.ResolutionInputs.smooth_iff_forall_isRegularLocalRing_stalk sY).mp inferInstance x
  obtain ⟨q, -, hq, hqh⟩ := MMP.Intersection.exists_stalk_idealSheaf_eq_of_mem_support E hx
  set I₀ := IdealSheafData.stalk E.idealSheaf x
  haveI : I₀.IsPrime := hq ▸ q.isPrime
  have hI : IsRegularLocalRing (Y.presheaf.stalk x ⧸ I₀) :=
    MMP.Flips.ResolutionInputs.isRegularLocalRing_quotient_stalk sY E.idealSheaf hE hx
  have hdim := MMP.Flips.ResolutionInputs.ringKrullDim_quotient_add_one_of_height_eq_one I₀
    (hq ▸ hqh)
  have hdI : ringKrullDim (Y.presheaf.stalk x ⧸ I₀) =
      ((IsLocalRing.maximalIdeal (Y.presheaf.stalk x ⧸ I₀)).spanFinrank : ℕ) :=
    (IsRegularLocalRing.spanFinrank_maximalIdeal (R := Y.presheaf.stalk x ⧸ I₀)).symm
  set m := (IsLocalRing.maximalIdeal (Y.presheaf.stalk x ⧸ I₀)).spanFinrank
  have hR : ringKrullDim (Y.presheaf.stalk x) = ((1 + m : ℕ) : WithBot ℕ∞) := by
    rw [← hdim, hdI]
    push_cast
    rw [add_comm]
  obtain ⟨xs, ys, hrsp, -, hI₁⟩ := MMP.Flips.ResolutionInputs.exists_flag_isRegularSystemOfParameters
    (le_refl I₀) hI hdim hI (r := 1) (m := m) le_rfl hR hdI
  exact ⟨1 + m, Fin.append xs ys, Fin.castAdd m ⟨0, one_pos⟩, hrsp, by rwa [Fin.append_left]⟩

/-- Near the generic point of a prime divisor `P` of a normal variety over a perfect field, every
log pair is log smooth. -/
private theorem exists_isLogSmooth_of_primeDivisor [PerfectField k] {Δ : RDivisor X}
    (hΔ : IsLogPair sX Δ) (P : Mori.PrimeDivisor X) :
    ∃ U : X.Opens, P.genericPoint ∈ U ∧
      IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  classical
  have hX : IsNormalVariety k sX := hΔ.isNormalVariety
  set η := P.genericPoint
  have hsm : η ∈ sX.smoothLocus := by
    have := MMP.Positivity.PrimeDivisor.genericPoint_mem_smoothLocus hX P
    rwa [smoothLocus_eq_smoothLocus] at this
  set J := P.idealSheaf
  haveI : IsIntegral J.subscheme := P.integral
  have hJgen : J.subschemeι (genericPoint J.subscheme) = η := rfl
  have hgsm : genericPoint J.subscheme ∈ (J.subschemeι ≫ sX).smoothLocus :=
    Scheme.Hom.genericPoint_mem_smoothLocus_of_perfectField _
  let F : Set X := J.subschemeι '' ((J.subschemeι ≫ sX).smoothLocus : Set J.subscheme)ᶜ
  have hF : IsClosed F := J.subschemeι.isClosedEmbedding.isClosedMap _
    (J.subschemeι ≫ sX).smoothLocus.isOpen.isClosed_compl
  have hηF : η ∉ F := by
    rintro ⟨z, hz, hzη⟩
    rw [← hJgen] at hzη
    exact hz (J.subschemeι.isClosedEmbedding.injective hzη ▸ hgsm)
  let G : Set X := ⋃ Q ∈ Δ.support.filter (· ≠ P), (Q.support : Set X)
  have hG : IsClosed G := isClosed_biUnion_finset fun Q _ => Q.idealSheaf.support.isClosed
  have hηG : η ∉ G := by
    intro hmem
    obtain ⟨Q, hQ, hηQ⟩ := Set.mem_iUnion₂.1 hmem
    have hQP : Q ≠ P := (Finset.mem_filter.1 hQ).2
    refine hQP (MMP.Positivity.PrimeDivisor.eq_of_genericPoint_specializes ?_)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hηQ
    exact specializes_iff_mem_closure.2 hηQ
  let U : X.Opens := sX.smoothLocus ⊓ ⟨Fᶜ, hF.isOpen_compl⟩ ⊓ ⟨Gᶜ, hG.isOpen_compl⟩
  have hηU : η ∈ U := ⟨⟨hsm, hηF⟩, hηG⟩
  haveI : Nonempty U := ⟨⟨η, hηU⟩⟩
  have hUsm : IsSmoothScheme (U.ι ≫ sX) := by
    refine isSmoothScheme_comp_of_range_subset U.ι sX ?_
    rintro _ ⟨y, rfl⟩
    exact y.2.1.1
  have key : ∀ E : Mori.PrimeDivisor U.toScheme,
      E ∈ (DivisorWithCoeffs.restrictOpen U Δ).support →
      OpenWeilRestriction.primeDivisorMap U.ι E = P := by
    intro E hE
    have hne : Δ (OpenWeilRestriction.primeDivisorMap U.ι E) ≠ 0 :=
      (Finsupp.mem_support_iff.mp hE :)
    by_contra hQP
    have hmemfilt : OpenWeilRestriction.primeDivisorMap U.ι E ∈ Δ.support.filter (· ≠ P) :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, hQP⟩
    have hgp := OpenWeilRestriction.genericPoint_primeDivisorMap U.ι E
    have hmem : U.ι E.genericPoint ∈ G := by
      refine Set.mem_iUnion₂.2 ⟨_, hmemfilt, ?_⟩
      have := MMP.Flips.primeDivisor_genericPoint_mem_support
        (OpenWeilRestriction.primeDivisorMap U.ι E)
      exact (congrArg (· ∈ ((OpenWeilRestriction.primeDivisorMap U.ι E).support : Set X)) hgp).mp
        this
    exact E.genericPoint.2.2 hmem
  have huniq : ∀ E E' : Mori.PrimeDivisor U.toScheme,
      E ∈ (DivisorWithCoeffs.restrictOpen U Δ).support →
      E' ∈ (DivisorWithCoeffs.restrictOpen U Δ).support → E = E' := fun E E' hE hE' =>
    OpenWeilRestriction.primeDivisorMap_injective U.ι ((key E hE).trans (key E' hE').symm)
  have hsmE : ∀ E : Mori.PrimeDivisor U.toScheme,
      E ∈ (DivisorWithCoeffs.restrictOpen U Δ).support →
      IsSmoothScheme (E.idealSheaf.subschemeι ≫ U.ι ≫ sX) := by
    intro E hE
    have hcomap : J.comap U.ι = E.idealSheaf := by
      rw [← MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap U.ι E, key E hE]
    refine (MMP.Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff U.ι sX J E.idealSheaf
      hcomap).mpr ?_
    intro z hz
    by_contra hzs
    have hzF : J.subschemeι z ∈ F := ⟨z, hzs, rfl⟩
    obtain ⟨y, hy⟩ := hz
    have hyF : U.ι y ∈ F := by rwa [hy]
    exact y.2.1.2 hyF
  have hsupp : ∀ E, E ∈ (MMP.Intersection.reducedDivisor
      (DivisorWithCoeffs.restrictOpen U Δ)).support ↔
      E ∈ (DivisorWithCoeffs.restrictOpen U Δ).support := fun E => by
    simp only [MMP.Intersection.reducedDivisor, MMP.Intersection.support_reducedDivisorOf]
  have hsnc : IsSNCDivisor (U.ι ≫ sX)
      (MMP.Intersection.reducedDivisor (DivisorWithCoeffs.restrictOpen U Δ)) := by
    refine ⟨fun E => ?_, fun E hE => hsmE E ((hsupp E).1 hE), fun p _ => ?_⟩
    · unfold MMP.Intersection.reducedDivisor
      rw [MMP.Intersection.coeff_reducedDivisorOf]
      split_ifs <;> simp
    · by_cases hne : ∃ E : Mori.PrimeDivisor U.toScheme,
          E ∈ (MMP.Intersection.reducedDivisor (DivisorWithCoeffs.restrictOpen U Δ)).support ∧
            p ∈ E.support
      · obtain ⟨E₀, hE₀, hpE₀⟩ := hne
        obtain ⟨n, z, i, hz, hI⟩ := exists_isRegularSystemOfParameters_stalk_idealSheaf
          hUsm E₀ (hsmE E₀ ((hsupp E₀).1 hE₀)) hpE₀
        refine ⟨n, z, fun _ => i, hz, fun a b _ => ?_, fun E => ?_⟩
        · exact Subtype.ext (huniq _ _ ((hsupp _).1 a.2.1) ((hsupp _).1 b.2.1))
        · rw [huniq E.1 E₀ ((hsupp _).1 E.2.1) ((hsupp _).1 hE₀)]
          exact hI
      · haveI : IsRegularLocalRing (U.toScheme.presheaf.stalk p) :=
          ((MMP.singularLocus_ne_top_and_dense_smoothLocus sX).2 (U.ι ≫ sX) hUsm p).1
        obtain ⟨m, z, hz⟩ := MMP.Mori.exists_isRegularSystemOfParameters
          (U.toScheme.presheaf.stalk p)
        exact ⟨m, z, fun E => (hne ⟨E.1, E.2.1, E.2.2⟩).elim, hz,
          fun a => (hne ⟨a.1, a.2.1, a.2.2⟩).elim, fun E => (hne ⟨E.1, E.2.1, E.2.2⟩).elim⟩
  exact ⟨U, hηU, isLogPair_restrictOpen hΔ U, hUsm, hsnc⟩

/-- A purely log terminal pair `(X, Δ)` over a perfect field is divisorially log terminal. -/
@[mmp "lem_bnv_plt_dlt"]
public theorem IsPurelyLogTerminal.isDivisoriallyLogTerminal [PerfectField k] {Δ : RDivisor X}
    (h : IsPurelyLogTerminal sX Δ) : IsDivisoriallyLogTerminal sX Δ := by
  rw [isDivisoriallyLogTerminal_iff_forall_isNonKltCentre h.toIsLogPair h.isBoundary]
  rintro W ⟨-, F, n, K, b, hFW, hb, hb0⟩ η hη
  have hnex : ¬ F.IsExceptional := fun hex =>
    (not_lt.2 hb0) (h.logDiscrepancy_pos n K F hex b hb)
  obtain ⟨m, hm⟩ := Helpers_lem_bqp_exceptional_contracted.exists_nat_topologicalKrullDim sX
  have h2 : ¬ 2 ≤ Order.coheight (F.f F.E.genericPoint) := fun h2 =>
    hnex ((Helpers_lem_bqp_exceptional_contracted.isExceptional_iff_two_le_coheight' hm F).mpr h2)
  have h0 : Order.coheight (F.f F.E.genericPoint) ≠ 0 :=
    MMP.Positivity.DivisorOver.coheight_map_genericPoint_ne_zero F.toDivisorOver
  have h1 : Order.coheight (F.f F.E.genericPoint) = 1 := by
    generalize Order.coheight (F.f F.E.genericPoint) = c at h0 h2 ⊢
    induction c using ENat.recTopCoe with
    | top => exact absurd le_top h2
    | coe n =>
      norm_cast at h0 h2 ⊢
      omega
  let P := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h1
  have hP : P.genericPoint = F.f F.E.genericPoint :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1
  have hgen : IsGenericPoint (F.f F.E.genericPoint) W := by
    rw [← hFW, F.center_eq_toDivisorOver_center,
      F.toDivisorOver.center_eq_closure_genericPoint]
    rfl
  have hηP : η = P.genericPoint := by rw [hP]; exact hη.eq hgen
  obtain ⟨U, hU, hlog⟩ := exists_isLogSmooth_of_primeDivisor h.toIsLogPair P
  exact ⟨U, hηP ▸ hU, hlog⟩

end MMP.BCHM
