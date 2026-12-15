module
public import MMP.AlgebraicGeometry.Singularities.Dlt.GenericLogSmoothCriterion
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleLc
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleNonKltCentres
public import MMP.AlgebraicGeometry.Singularities.Dlt.DltLogCanonical
public import MMP.AlgebraicGeometry.Singularities.Snc.OpenImmersion

/-!
# Adding general ample divisors keeps dlt

Let `(X, Θ)` be a divisorially log terminal pair and `(f, Σ, G)` a triple on `X` with `G` the
reduced divisor with support `Supp Θ`, such that `f` is an isomorphism over the open set `X°` of
points at which `X` is smooth and `G` is snc. If `A_1, …, A_l` is a general family of ample
`ℚ`-divisors over `U` with respect to `(f, Σ, G)` and `0 ≤ s_i ≤ 1`, then
`(X, Θ + ∑ᵢ sᵢ Aᵢ)` is again dlt.

The pair `(X, Θ + ∑ᵢ sᵢ Aᵢ)` is log canonical with the same non-klt centres as `(X, Θ)`. Near the
generic point of such a centre `(X, Θ)` is log smooth, so this point lies in `X°`, where `f` is an
isomorphism; there the support of `Θ + ∑ᵢ sᵢ Aᵢ` corresponds to components of the snc divisor
`Σ + ∑ᵢ f^* Hᵢ`, so the new pair is log smooth there too.

## Main results

* `IsGeneralAmpleFamily.isDivisoriallyLogTerminal_add_sum_smul`: the pair `(X, Θ + ∑ᵢ sᵢ Aᵢ)`
  is divisorially log terminal.

## Implementation notes

The variety is a `k`-scheme `X` over a perfect field `k`; [BCHM] works over `k = ℂ`. The
family of ample `ℚ`-divisors may be general with respect to a whole family of triples `T`; the
hypotheses concern one member `T j`. That `π` is proper and `U` is a normal variety is not used
and not assumed.

The open set `X°` is the union of the open subschemes `V` on which the pair `(V, G|_V)` is log
smooth, so "`f` is an isomorphism over `X°`" is stated as: `f ∣_ V` is an isomorphism for every
open `V` with `(V, G|_V)` log smooth, isomorphisms being local on the target.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §1, after Definition 1.1.4, and §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- On a smooth scheme every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothScheme' {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] [IsNormal Y] (hsm : IsSmoothScheme sY)
    (D : RDivisor Y) : Flips.IsCartierCombination D := by
  classical
  have hc := MMP.Fourfold.isCartier_of_isSmoothScheme hsm
  let e := D.support.equivFin
  refine ⟨D.support.card, fun j => D (e.symm j),
    fun j => Finsupp.single (e.symm j : Mori.PrimeDivisor Y) (1 : ℤ), fun j => hc _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : D.support => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : Mori.PrimeDivisor Y) (1 : ℤ))),
    Finset.sum_coe_sort D.support (fun p => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single D]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

end Aux

section Strict

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]

/-- The coefficient of the pull-back of a Cartier divisor `H` along the strict transform `E` of
`Q` is the coefficient of `H` along `Q`. -/
private theorem coeff_eq_of_transformPrimeDivisor_inverse (hX : IsNormalVariety k sX)
    {f : Y ⟶ X} (hY : IsNormalVariety k (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y}
    (h : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q = some E)
    {H : Divisor X} (hc : H.IsCartier)
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ H.supp}
    {H' : Divisor Y} (hp : H.IsPullback f hB H') : H'.coeff E = H.coeff Q := by
  obtain ⟨E₀, hE₀, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hX hY hf Q
  have hE₀' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE₀
  have : E = E₀ := Option.some.inj (h.symm.trans hE₀')
  subst this
  have h1 := MMP.Positivity.transformDivisor_of_isPullback_divisor hX hY hf hc hp
  have h2 := htr H'
  rw [h1] at h2
  exact h2.symm

/-- The coefficient of the strict transform `f⁻¹_* D` along the strict transform `E` of `Q` is the
coefficient of `D` along `Q`. -/
private theorem birationalInverseTransform_apply (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {Q : Mori.PrimeDivisor X}
    {E : Mori.PrimeDivisor Y}
    (h : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q = some E)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    birationalInverseTransform f hf D E = D Q := by
  have : IsIntegral X := hX.1.toIsIntegral
  have : IsIntegral Y := hY.1.toIsIntegral
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq h
    (fun Q' hQ' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hQ').symm.trans
        (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf h))) D

end Strict

variable {k : Type u} [Field k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The restriction of a log pair to a nonempty open subscheme is a log pair. -/
private theorem isLogPair_restrictOpen {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (V : X.Opens)
    [Nonempty V] : IsLogPair (V.ι ≫ sX) (DivisorWithCoeffs.restrictOpen V Δ) := by
  have hX := hΔ.isNormalVariety
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  obtain ⟨n, K, hK, m, r, L, hLc, hsum⟩ := hΔ.exists_isCanonicalDivisor
  refine ⟨hX.restrictOpen V, fun P => ?_, n, K.restrictOpen V, hK.restrictOpen hX V, m, r,
    fun j => (L j).restrictOpen V,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hLc j) V, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hΔ.isEffective _
  · ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap V.ι P)) hsum
    have h1 : ∀ Q : MMP.Mori.PrimeDivisor X,
        (∑ j, r j • (L j).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * ((L j).coeff Q : ℝ) := fun Q => coeff_sum_smul_toRDivisor r L Q
    have h2 : ∀ Q : MMP.Mori.PrimeDivisor V.toScheme,
        (∑ j, r j • ((L j).restrictOpen V).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * (((L j).restrictOpen V).coeff Q : ℝ) := fun Q =>
      coeff_sum_smul_toRDivisor r (fun j => (L j).restrictOpen V) Q
    rw [h1] at key
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen] at key ⊢
    exact key

/-- **Adding general ample divisors keeps dlt.** Let `(X, Θ)` be divisorially log terminal and
`A_i`, `i ∈ ι`, a general family of ample `ℚ`-divisors over `U` with respect to triples `T`. If
for one triple `T j = (f, Σ, G)` the divisor `G` is the reduced divisor with support `Supp Θ` and
`f` is an isomorphism over every open `V` on which `(V, G|_V)` is log smooth, then for
`0 ≤ s_i ≤ 1` the pair `(X, Θ + ∑ᵢ sᵢ Aᵢ)` is divisorially log terminal. -/
@[mmp "lem_bcv_general_ample_dlt"]
public theorem IsGeneralAmpleFamily.isDivisoriallyLogTerminal_add_sum_smul [PerfectField k]
    {π : X ⟶ U} {J : Type*} {T : J → LogResolutionTriple sX} {ι : Type*} [Fintype ι]
    {A : ι → QDivisor X} (hA : IsGeneralAmpleFamily sX π T A) {Θ : RDivisor X}
    (hΘ : IsDivisoriallyLogTerminal sX Θ) (j : J)
    (hG : (T j).G = MMP.Intersection.reducedDivisor Θ)
    (hiso : ∀ V : X.Opens,
      IsLogSmooth (V.ι ≫ sX) (DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor (T j).G)) →
        IsIso ((T j).f ∣_ V))
    {s : ι → ℝ} (hs0 : ∀ i, 0 ≤ s i) (hs1 : ∀ i, s i ≤ 1) :
    IsDivisoriallyLogTerminal sX (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)) := by
  classical
  obtain ⟨n, K, hK, hKΘ⟩ := hΘ.exists_isCanonicalDivisor
  have hlc : IsLogCanonical sX n K Θ := hΘ.isLogCanonical hK hKΘ
  have hΘG : ∀ P : Mori.PrimeDivisor X, Θ.coeff P ≠ 0 → (T j).G.coeff P ≠ 0 := by
    intro P hP
    rw [hG]
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.coeff_reducedDivisorOf]
    have : P ∈ Θ.support := by
      rw [Finsupp.mem_support_iff]; exact hP
    simp [this]
  have hlcs := hA.isLogCanonical_add_sum_smul hlc j hΘG hs0 hs1
  have hbd : IsBoundary (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)) := hlcs.1.isBoundary
  have hpair : IsLogPair sX (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)) :=
    ⟨hlcs.1.isNormalVariety, fun P => (hbd P).1, n, K, hlcs.2.1, hlcs.2.2.1⟩
  refine (isDivisoriallyLogTerminal_iff_forall_isNonKltCentre hpair hbd).mpr ?_
  intro W hW η hη
  have hWΘ := (hA.isNonKltCentre_add_sum_smul_iff hlc j hΘG
    (fun i => ⟨hs0 i, hs1 i⟩) W).mp hW
  obtain ⟨U, hηU, hLS⟩ :=
    ((isDivisoriallyLogTerminal_iff_forall_isNonKltCentre hΘ.toIsLogPair hΘ.isBoundary).mp hΘ)
      W hWΘ η hη
  refine ⟨U, hηU, ?_⟩
  haveI : Nonempty U := ⟨⟨η, hηU⟩⟩
  have hGLS : IsLogSmooth (U.ι ≫ sX)
      (DivisorWithCoeffs.restrictOpen U (Divisor.toRDivisor (T j).G)) := by
    obtain ⟨hXU, -, n', K', hK', -⟩ := hLS.isLogPair
    refine ⟨⟨hXU, fun P => ?_, n', K', hK',
      isCartierCombination_of_isSmoothScheme' hLS.isSmoothScheme _⟩, hLS.isSmoothScheme, ?_⟩
    · rw [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor]
      rcases (T j).isReducedEffective_G (OpenWeilRestriction.primeDivisorMap U.ι P) with h | h <;>
        simp [h]
    · rw [MMP.Intersection.reducedDivisor_restrictOpen,
        (T j).isReducedEffective_G.reducedDivisor_toRDivisor, hG,
        ← MMP.Intersection.reducedDivisor_restrictOpen]
      exact hLS.isSNCDivisor
  haveI := hiso U hGLS
  obtain ⟨jj, hjjo, hjj⟩ := (T j).f.exists_isOpenImmersion_comp_eq_ι U
  obtain ⟨nn, H, hn2, heff, hample, hAeq, hjall⟩ := hA
  obtain ⟨hHG, hY1⟩ := hjall j
  obtain ⟨hlvG, hYvar, hYsm, hfp, hfb, G0, -⟩ := (T j).isLogResolution
  haveI : IsLocallyNoetherian (T j).Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hYsm).1
  haveI : IsNormal (T j).Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hYsm).2
  haveI := hfp
  haveI : LocallyOfFiniteType ((T j).f ≫ sX) := hYvar.toLocallyOfFiniteType
  have hX : IsNormalVariety k sX := hlc.1.isNormalVariety
  have hY : IsNormalVariety k ((T j).f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨H', hpull, hexc, hsnc⟩ := hY1
  have hHc : ∀ i, (H i).IsCartier := fun i => (hample i).fst
  have hH0 : ∀ i P, 0 ≤ (H i).coeff P := fun i P =>
    DivisorWithCoeffs.isEffective_iff_nonneg.1 (heff i) P
  have hAR : ∀ i, QDivisor.toRDivisor (A i) = ((nn i : ℝ)⁻¹) • Divisor.toRDivisor (H i) :=
    fun i => by
      rw [hAeq i, QDivisor.toRDivisor_smul, QDivisor.toRDivisor_toQDivisor, Rat.cast_inv,
        Rat.cast_natCast]
  have hDcoef : ∀ P, (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)).coeff P =
      Θ.coeff P + ∑ i, s i * ((nn i : ℝ)⁻¹ * ((H i).coeff P : ℝ)) := by
    intro P
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, hAR]
    simp only [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor]
  have hStot : ∀ P, ((∑ i, H' i) + (T j).sigma).coeff P =
      ∑ i, (H' i).coeff P + (T j).sigma.coeff P := by
    intro P
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  have hsigma01 : ∀ P, (T j).sigma.coeff P = 0 ∨ (T j).sigma.coeff P = 1 :=
    (T j).isSNCDivisor_sigma.1
  have hH'coeff : ∀ i {Q : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor (T j).Y},
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hfb) Q = some E →
      (H' i).coeff E = (H i).coeff Q := fun i Q E hE => by
    obtain ⟨hB, hp⟩ := hpull i
    exact coeff_eq_of_transformPrimeDivisor_inverse hX hY hfb hE (hHc i) hp
  have hkey : ∀ (Q : Mori.PrimeDivisor X) (E : Mori.PrimeDivisor (T j).Y),
      (T j).f E.genericPoint = Q.genericPoint →
      (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)).coeff Q ≠ 0 →
      (((∑ i, H' i) + (T j).sigma).coeff E) ≠ 0 := by
    intro Q E hQE hne
    have hQ := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX (T j).f hY.1 hfb hQE
    rw [hStot]
    have h2 : ∀ i, (H' i).coeff E = (H i).coeff Q := fun i => hH'coeff i hQ
    have hσ0 := hsigma01 E
    rw [hDcoef Q] at hne
    simp only [h2]
    have hnn : 0 ≤ ∑ i, (H i).coeff Q := Finset.sum_nonneg fun i _ => hH0 i Q
    by_cases hall : ∀ i, (H i).coeff Q = 0
    · have hΘQ : Θ.coeff Q ≠ 0 := by
        intro h0
        apply hne
        simp [hall, h0]
      have hσ1 : (T j).sigma.coeff E = 1 :=
        (T j).coeff_sigma_eq_one_of_birationalInverseTransform hfb E (by
          rw [DivisorWithCoeffs.coeff_apply, birationalInverseTransform_apply hX hY hfb hQ,
            ← DivisorWithCoeffs.coeff_apply]
          exact hΘG Q hΘQ)
      omega
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      have := Finset.single_le_sum (f := fun i => (H i).coeff Q) (fun i _ => hH0 i Q)
        (Finset.mem_univ i₀)
      have := hH0 i₀ Q
      omega
  have hD := hsnc.comapDomain_primeDivisorMap jj
  rw [← Category.assoc, hjj] at hD
  refine ⟨isLogPair_restrictOpen hpair U, hLS.isSmoothScheme, ?_⟩
  refine hD.of_support_subset (fun P => ?_) ?_
  · exact MMP.Intersection.isReducedEffective_reducedDivisorOf _ P
  · intro P hP
    unfold MMP.Intersection.reducedDivisor at hP
    rw [MMP.Intersection.support_reducedDivisorOf, Finsupp.mem_support_iff] at hP
    rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
    refine hkey _ _ ?_ hP
    have h1 := OpenWeilRestriction.genericPoint_primeDivisorMap jj P
    have h2 := OpenWeilRestriction.genericPoint_primeDivisorMap U.ι P
    have h3 : (T j).f (jj (AlgebraicGeometry.PrimeDivisor.genericPoint P)) =
        U.ι (AlgebraicGeometry.PrimeDivisor.genericPoint P) := by
      rw [← Scheme.Hom.comp_apply, hjj]
    exact (congrArg (T j).f h1).trans (h3.trans h2.symm)

end MMP.BCHM
