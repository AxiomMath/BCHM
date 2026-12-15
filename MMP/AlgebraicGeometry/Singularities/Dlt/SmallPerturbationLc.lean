module
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation

/-!
# Small perturbations of a divisorially log terminal boundary stay log canonical

Let `X` be a `ℚ`-factorial variety over a field `k` of characteristic zero, let `(X, Δ)` be a
divisorially log terminal (dlt) pair, let `⌊Δ⌋` be the round down of `Δ`, and let `B'` be an
`ℝ`-divisor on `X` whose support lies in the support of the fractional part `Δ - ⌊Δ⌋`. Then
`(X, Δ + s B')` is log canonical for all sufficiently small real `s ≥ 0`.

## Main results

* `BCHM.IsDivisoriallyLogTerminal.exists_pos_isLogCanonical_add_smul`: there is `s₀ > 0` such that
  `(X, Δ + s B')` is log canonical for every `0 ≤ s ≤ s₀`.

## Implementation notes

The support `Supp D` of a divisor `D` is `Mori.DivisorWithCoeffs.supp` and the round down `⌊Δ⌋` is
`Mori.DivisorWithCoeffs.roundDown`.

The base field `k` is an arbitrary field of characteristic zero, not only `ℂ`; characteristic
zero guarantees a log resolution of `(X, Supp Δ)` that is an isomorphism over the open set where
`(X, Supp Δ)` is simple normal crossing.

Being log canonical is `Flips.IsLogCanonical`, which is stated with the dimension `n` of `X` and an
explicit canonical divisor `K` of `X`. The conclusion is stated for every such `K`: since `X` is
`ℚ`-factorial, every canonical divisor of `X` is `ℚ`-Cartier, so `K + Δ + s B'` is `ℝ`-Cartier
whichever `K` is chosen, and the discrepancies do not depend on the choice.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), no. 2, 405–468, §3.6
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Intersection

open MMP.Mori MMP.Resolution

/-! ### Log resolutions of an `ℝ`-divisor supported in a given finite set of components -/

/-- A resolution which is snc along `Ex(f) ∪ f⁻¹(⋃_{Γ ∈ S} Γ)` is a log resolution of every
boundary `D` supported on the components `S`. -/
private theorem isLogResolution_of_isSNCClosedSubset_rdivisor {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [LocallyOfFiniteType sX] {n : ℕ} (hn : topologicalKrullDim X = n) {D : RDivisor X}
    (S : Finset (MMP.Mori.PrimeDivisor X)) (hDS : D.support ⊆ S)
    (hlv : MMP.Flips.IsLogVariety k sX D) {Y : Scheme.{u}} {f : Y ⟶ X}
    (hres : IsResolutionOfVariety sX f)
    (hsnc : IsSNCClosedSubset (f ≫ sX) ((exceptionalSet f : Set Y) ∪
      f ⁻¹' (S.sup fun E => (E.idealSheaf.support : Set X)))) :
    MMP.Flips.IsLogResolution sX D f := by
  classical
  have hf : IsBirationalMorphism f := hres.isBirationalMorphism
  have : IsSeparated sX := hres.isVariety.toIsSeparated
  have := isSeparated_terminal_from_of_hom sX
  have := hres.isVariety_source
  have : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (k := k) (f := f ≫ sX)
  have := isSeparated_terminal_from_of_hom (f ≫ sX)
  set T := MMP.Flips.birationalInverseTransform f hf D
  have hsub : ∀ P, T.coeff P ≠ 0 ∨ MMP.Flips.IsExceptionalPrimeDivisor sX f P →
      (P.support : Set Y) ⊆ (exceptionalSet f : Set Y) ∪
        f ⁻¹' (S.sup fun E => (E.idealSheaf.support : Set X)) := by
    rintro P (hP | ⟨hY, hf', hp, hEx⟩)
    · obtain ⟨Γ, hΓ, hPΓ⟩ :=
        MMP.Flips.exists_support_subset_preimage_of_coeff_birationalInverseTransform_ne_zero
          f hf hP
      exact hPΓ.trans fun y hy => Or.inr <|
        (Finset.le_sup (f := fun E : MMP.Mori.PrimeDivisor X => (E.idealSheaf.support : Set X))
          (hDS hΓ)) hy
    · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      refine closure_minimal (Set.singleton_subset_iff.mpr (Or.inl ?_)) hsnc.1
      rw [SetLike.mem_coe, mem_exceptionalSet]
      exact fun hV => not_isExceptional_of_mem_biregularLocus hn
        (MMP.Flips.ProperDivisorOver.mk ⟨Y, f, hY, hf', P⟩ hp) hV hEx
  have hSfin : {P | T.coeff P ≠ 0 ∨ MMP.Flips.IsExceptionalPrimeDivisor sX f P}.Finite :=
    (finite_setOf_support_subset hsnc).subset hsub
  have : Smooth (f ≫ sX) := MMP.Threefold.Resolution.smooth_of_isSmoothScheme hres.isSmoothScheme
  have hGsnc := isSNC_reducedDivisorOf_of_mem_componentsOf
    (exists_isRegularSystemOfParameters_of_smooth (f ≫ sX)) hsnc hSfin.toFinset
    fun P hP => support_mem_componentsOf hsnc P (hsub P (hSfin.mem_toFinset.mp hP))
  refine ⟨hlv, hres.isVariety_source, hres.isSmoothScheme, hres.isProjective.isProper, hf,
    reducedDivisorOf hSfin.toFinset, fun P => ?_, fun P => ?_, fun P => ?_, hGsnc.1,
    fun p _ => hGsnc.2 p⟩
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs with h
    · exact iff_of_true rfl (hSfin.mem_toFinset.mp h)
    · exact iff_of_false (by decide) (h ∘ hSfin.mem_toFinset.mpr)
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp

/-- If the reduced divisor on the components of the restriction `Δ|_U` is snc, the preimage of
`Supp Δ` in `U` is an snc closed subset of `U`. -/
private theorem isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf' {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (U : X.Opens) (Δ : RDivisor X)
    (h : (reducedDivisorOf (Δ.restrictOpen U).support).IsSNC (U.ι ≫ sX)) :
    IsSNCClosedSubset (U.ι ≫ sX)
      (U.ι ⁻¹' (Δ.support.sup fun E => (E.idealSheaf.support : Set X))) := by
  classical
  have hS := MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isSNCClosedSubset_of_isSNC _ h
  rw [MMP.Intersection.support_reducedDivisorOf] at hS
  convert hS using 1
  ext x
  simp only [Set.mem_preimage, Finset.sup_set_eq_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨E, hE, hxE⟩
    obtain ⟨F, rfl⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι E x hxE
    refine ⟨F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mp hxE⟩
    rwa [Finsupp.mem_support_iff] at hE ⊢
  · rintro ⟨F, hF, hxF⟩
    refine ⟨OpenWeilRestriction.primeDivisorMap U.ι F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mpr hxF⟩
    rwa [Finsupp.mem_support_iff] at hF ⊢

end MMP.Intersection

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-! ### `ℝ`-Cartier divisors on `ℚ`-factorial varieties -/

private lemma isCartierCombination_single {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : Fourfold.IsQFactorial sX)
    (P : MMP.Mori.PrimeDivisor X) (c : ℝ) :
    IsCartierCombination (Finsupp.single P c : RDivisor X) := by
  obtain ⟨m, hm, hC⟩ := hX.2 (Finsupp.single P 1)
  refine ⟨1, fun _ => c / m, fun _ => (m : ℤ) • Finsupp.single P 1, fun _ => hC, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext Q
  by_cases hQ : Q = P
  · subst hQ
    simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply]
    field_simp
  · simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply, Finsupp.single_apply,
      Ne.symm hQ]

/-- On a `ℚ`-factorial variety every `ℝ`-divisor is an `ℝ`-combination of Cartier divisors. -/
private theorem isCartierCombination_of_isQFactorial {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : Fourfold.IsQFactorial sX)
    (D : RDivisor X) : IsCartierCombination D := by
  classical
  have h : D = ∑ P ∈ D.support, Finsupp.single P (D P) := (Finsupp.sum_single D).symm
  rw [h]
  exact Finset.sum_induction _ _ (fun a b ha hb => by simpa using ha.smul_add_smul hb 1 1)
    IsCartierCombination.zero (fun P _ => isCartierCombination_single hX P _)

/-- For a prime divisor `P` on a resolution `f : Y ⟶ X` which is an isomorphism over `X ∖ Z`, there
is `ε > 0` such that the discrepancy of `(X, Δ + s B')` along `P` is at least `-1` for
`0 ≤ s ≤ ε` whenever `P` is exceptional. -/
public theorem exists_pos_forall_isDiscrepancy_ge_neg_one_of_isExceptional {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {Δ B' : RDivisor X} {n : ℕ}
    {K : Divisor X} (hXn : IsNormalVariety k sX) (hX : Fourfold.IsQFactorial sX) {Z : Closeds X}
    (hZpos : ∀ (n : ℕ) (K : Divisor X) (E : ProperDivisorOver k sX), (E.center : Set X) ⊆ Z →
      ∀ b : ℝ, IsLogDiscrepancy sX n K Δ E.valuation b → 0 < b)
    {Y : Scheme.{u}} {f : Y ⟶ X} (hZV : (Z.compl : X.Opens) ≤ biregularLocus f)
    (hn : topologicalKrullDim X = n) (P : MMP.Mori.PrimeDivisor Y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s ≤ ε →
      ∀ (hY : IsNormalVariety k (f ≫ sX)) (hb : IsBirationalMorphism f) (hp : IsProper f),
        (ProperDivisorOver.mk ⟨Y, f, hY, hb, P⟩ hp).IsExceptional →
        ∀ a : ℝ, IsDiscrepancy sX n K (Δ + s • B')
          (ProperDivisorOver.mk ⟨Y, f, hY, hb, P⟩ hp).valuation a → -1 ≤ a := by
  classical
  by_cases hP : ∃ (hY : IsNormalVariety k (f ≫ sX)) (hb : IsBirationalMorphism f)
      (hp : IsProper f), (ProperDivisorOver.mk ⟨Y, f, hY, hb, P⟩ hp).IsExceptional
  · obtain ⟨hY, hb, hp, hEx⟩ := hP
    set DE := ProperDivisorOver.mk ⟨Y, f, hY, hb, P⟩ hp with hDE
    have hcenter : (DE.center : Set X) ⊆ Z := by
      rw [DE.center_eq_toDivisorOver_center, DE.toDivisorOver.center_eq_closure_genericPoint]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) Z.isClosed
      by_contra hZ
      exact MMP.Intersection.not_isExceptional_of_mem_biregularLocus hn DE (hZV hZ) hEx
    obtain ⟨ε, hε, hε'⟩ := exists_pos_forall_isDiscrepancy_add_smul hXn
      (isCartierCombination_of_isQFactorial hX B') DE
      (fun b hb => hZpos n K DE hcenter b hb)
    exact ⟨ε, hε, fun s hs0 hs1 hY' hb' hp' _ a ha => hε' s hs0 hs1 a ha⟩
  · exact ⟨1, one_pos, fun s _ _ hY hb hp hEx => absurd ⟨hY, hb, hp, hEx⟩ hP⟩

/-- **Small perturbations of a dlt boundary stay log canonical.** Let `(X, Δ)` be a dlt pair over a
field of characteristic zero, with `X` `ℚ`-factorial, and let `B'` be an `ℝ`-divisor on `X` with
`Supp B' ⊆ Supp (Δ - ⌊Δ⌋)`. Then there is `s₀ > 0` such that `(X, Δ + s B')` is log canonical,
for any canonical divisor `K` of `X`, for every `0 ≤ s ≤ s₀`. -/
@[mmp "lem_bcv_model_dlt_perturbation"]
public theorem IsDivisoriallyLogTerminal.exists_pos_isLogCanonical_add_smul {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {Δ : RDivisor X}
    (hΔ : IsDivisoriallyLogTerminal sX Δ) (hX : Fourfold.IsQFactorial sX) {B' : RDivisor X}
    (hB' : (B'.supp : Set X) ⊆
      (Δ - Divisor.toRDivisor (DivisorWithCoeffs.roundDown Δ)).supp)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → IsLogCanonical sX n K (Δ + s • B') := by
  classical
  have hXn : IsNormalVariety k sX := hΔ.toIsLogPair.isNormalVariety
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨Z, hZls, hZpos⟩ := hΔ.exists_closeds
  have hsupp : ∀ P, B'.coeff P ≠ 0 → Δ.coeff P ≠ 0 ∧ Δ.coeff P ≠ 1 := fun P hP =>
    DivisorWithCoeffs.coeff_ne_zero_and_ne_one_of_supp_subset_supp_sub_roundDown hB' hP
  obtain ⟨s₁, hs₁, hs₁'⟩ := hΔ.isBoundary.exists_pos_forall_isBoundary_add_smul hsupp
  obtain ⟨Y, f, hres, -, hsnc, hiso⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hXn Δ.support
  have hsmU := hZls.isSmoothScheme
  have hvarU : AlgebraicGeometry.IsVariety k (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) :=
    hZls.isLogPair.isNormalVariety.1
  haveI : CompactSpace (Z.compl : X.Opens) := hvarU.toQuasiCompact.compactSpace_of_compactSpace
  have hsncU := MMP.Flips.IsSNCDivisor.isSNC hvarU hsmU hZls.isSNCDivisor
  have hZV : (Z.compl : X.Opens) ≤ biregularLocus f :=
    le_biregularLocus (hiso _ hsmU
      (MMP.Intersection.isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf' sX _ Δ hsncU))
  have hlr : ∀ s : ℝ, 0 ≤ s → s ≤ s₁ → MMP.Flips.IsLogResolution sX (Δ + s • B') f := by
    intro s hs0 hs1
    obtain ⟨hbd, hsupp'⟩ := hs₁' s hs0 hs1
    exact MMP.Intersection.isLogResolution_of_isSNCClosedSubset_rdivisor hn Δ.support
      (fun P hP => Finsupp.mem_support_iff.mpr ((hsupp' P).1 (Finsupp.mem_support_iff.mp hP)))
      ⟨hXn, hbd⟩ hres hsnc
  obtain ⟨-, -, -, -, hb0, G, -, hGiff, -⟩ := hlr 0 le_rfl hs₁.le
  choose ε hε hε' using fun P => exists_pos_forall_isDiscrepancy_ge_neg_one_of_isExceptional
    (B' := B') (K := K) (f := f) hXn hX hZpos hZV hn P
  obtain ⟨ε₂, hε₂, hle₂⟩ :=
    Finset.exists_pos_forall_le_of_forall_pos G.support ε fun P _ => hε P
  refine ⟨min s₁ ε₂, lt_min hs₁ hε₂, fun s hs0 hs1 => ?_⟩
  have hKD : IsCartierCombination (Divisor.toRDivisor K + (Δ + s • B')) :=
    isCartierCombination_of_isQFactorial hX _
  exact isLogCanonical_of_isLogResolution sX hK hKD f (hlr s hs0 (hs1.trans (min_le_left _ _)))
    fun hY hb hp E hE a ha => by
      have h1 : G.coeff E = 1 := (hGiff E).mpr (Or.inr ⟨hY, hb, hp, hE⟩)
      have hEG : E ∈ G.support := Finsupp.mem_support_iff.mpr fun h0 => by
        rw [DivisorWithCoeffs.coeff_apply, h0] at h1
        exact absurd h1 (by norm_num)
      exact hε' E s hs0 ((hs1.trans (min_le_right _ _)).trans (hle₂ E hEG)) hY hb hp hE a ha

end MMP.BCHM
