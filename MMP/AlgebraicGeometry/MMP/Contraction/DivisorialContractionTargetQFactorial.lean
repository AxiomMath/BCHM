module
public import MMP.AlgebraicGeometry.MMP.Contraction.DivisorialContraction
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalNumericallyTrivial
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Divisor.RCartierWeilQCartier
public import MMP.AlgebraicGeometry.MMP.Contraction.PicardNumberOneDescent
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation

/-!
# The target of a divisorial contraction is `ℚ`-factorial

Let `(X, Δ)` be a log canonical log pair and `f : X ⟶ Z` a divisorial contraction of `(X, Δ)`
onto a projective variety `Z`, and suppose that `(X, Δ₀)` is Kawamata log terminal for some
`ℝ`-divisor `Δ₀`. Then `Z` is `ℚ`-factorial.

## Main results

* `IsDivisorialContractionOfPair.isQFactorial_target`: the target of a divisorial contraction of
  an lc pair `(X, Δ)`, with `(X, Δ₀)` klt for some `Δ₀`, is `ℚ`-factorial.

## Implementation notes

The base field `k` is any algebraically closed field of characteristic zero, rather than `ℂ` as
in [BCHM]. The klt pair `(X, Δ₀)` is taken with the same canonical divisor `K` (of dimension `n`)
as the lc pair `(X, Δ)`.

Only `Z` is assumed projective, rather than both `X` and `Z` as in [BCHM]: `X` is then projective
since `f` is a projective morphism.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori
open MMP.Flips hiding exceptionalSet

/-- A birational morphism whose exceptional set is a prime divisor `P` has no transform of `P`:
`P` is exceptional over the target, so its image has codimension at least two. -/
private theorem transformPrimeDivisor_eq_none_of_exceptionalSet_eq {k : Type} [Field k]
    {Y Z : Scheme.{0}} {sZ : Z ⟶ Spec (.of k)} (hZ : IsNormalVariety k sZ) {c : Y ⟶ Z}
    [IsProper c] (hY : IsNormalVariety k (c ≫ sZ)) (hb : IsBirationalMorphism c)
    {P : Mori.PrimeDivisor Y} (hP : MMP.Flips.exceptionalSet c = (P.support : Set Y)) :
    Mori.RationalMap.transformPrimeDivisor c.toRationalMap P = none := by
  have hexcP : IsExceptionalPrimeDivisor sZ c P := by
    refine ⟨hY, hb, inferInstance, ?_⟩
    refine (ProperDivisorOver.support_subset_exceptionalSet_iff hZ _).mp ?_
    change (P.support : Set Y) ⊆ MMP.Flips.exceptionalSet c
    rw [hP]
  have := hZ.1.toIsIntegral
  have := hZ.1.toLocallyOfFiniteType
  have : IsSeparated sZ := hZ.1.toIsSeparated
  have : IsSeparated (Z ↘ Limits.terminal Scheme) := by
    rw [show (Z ↘ Limits.terminal Scheme) = sZ ≫ (Spec (.of k) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsIntegral Y := hY.1.toIsIntegral
  rcases h : Mori.RationalMap.transformPrimeDivisor (X := Y) c.toRationalMap P with _ | Q
  · rfl
  exfalso
  have hgQ := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff c P Q).mp h
  obtain ⟨hY', hb', hp', hexc⟩ := hexcP
  unfold ProperDivisorOver.IsExceptional at hexc
  rw [ProperDivisorOver.center_eq_toDivisorOver_center,
    DivisorOver.center_eq_closure_genericPoint] at hexc
  change topologicalKrullDim (closure {c P.genericPoint} : Set Z) + 2 ≤ _ at hexc
  have hdim := topologicalKrullDim_closure_singleton_add_coheight sZ (c P.genericPoint)
  have hn := Stacks.Chow.topologicalKrullDim_closure_singleton_eq k sZ (c P.genericPoint)
  rw [hgQ, Q.coheight_genericPoint] at hdim
  rw [hgQ] at hexc hn
  rw [← hdim, hn] at hexc
  generalize (Stacks.Chow.relativeDimension _ _ _).toNat = m at hexc
  push_cast at hexc
  have := Nat.cast_le.mp (WithBot.coe_le_coe.mp hexc)
  simp only at this
  omega

/-- The birational transform commutes with the passage from integral to real coefficients. -/
private theorem transformDivisor_toRDivisor {X Y : Scheme.{0}} (φ : X.RationalMap Y)
    (D : Divisor X) :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [toRDivisor_eq_mapCoeffs]
      exact Finsupp.mapRange_single
    rw [h1, RationalMap.transformDivisor_single, RationalMap.transformDivisor_single]
    rcases RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y Q).symm

/-- A Weil divisor on the target of a proper birational morphism of normal varieties is the
push-forward of an `ℝ`-divisor: each prime divisor of the target is the push-forward of a prime
divisor of the source. -/
private theorem exists_transformDivisor_eq_toRDivisor {k : Type} [Field k] {X Z : Scheme.{0}}
    {sZ : Z ⟶ Spec (.of k)} (hZ : IsNormalVariety k sZ) {f : X ⟶ Z}
    (hX : IsNormalVariety k (f ≫ sZ)) [IsProper f] (hb : IsBirationalMorphism f)
    (B : Divisor Z) :
    ∃ C : RDivisor X, RationalMap.transformDivisor (X := X) f.toRationalMap C =
      Divisor.toRDivisor B := by
  classical
  choose P hP using fun Q : Mori.PrimeDivisor Z =>
    (existsUnique_transformPrimeDivisor_eq_some hZ hX.1 hb Q).exists
  refine ⟨∑ Q ∈ B.support, Finsupp.single (P Q) ((B Q : ℤ) : ℝ), ?_⟩
  rw [map_sum, Finset.sum_congr rfl fun Q _ =>
    RationalMap.transformDivisor_single_of_eq_some (hP Q) ((B Q : ℤ) : ℝ)]
  refine Finsupp.ext fun Q => ?_
  rw [toRDivisor_eq_mapCoeffs]
  simp only [DivisorWithCoeffs.mapCoeffs, Finsupp.finset_sum_apply, Finsupp.single_apply,
    Finsupp.mapRange_apply]
  by_cases hQ : Q ∈ B.support
  · rw [Finset.sum_eq_single Q (fun Q' _ h => if_neg h) (fun h => absurd hQ h)]
    simp
  · rw [Finset.sum_eq_zero fun Q' hQ' => if_neg (fun h : Q' = Q => hQ (h ▸ hQ'))]
    rw [Finsupp.notMem_support_iff.mp hQ]
    simp

section Numerical

variable {k : Type} [Field k] {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X]

/-- On an integral scheme, a Cartier Weil divisor `D` has `𝒪_X(D) ≅ 𝒪_X(E)` for a Cartier
divisor `E`, whose degree on every proper curve is `deg_C 𝒪_X(D)`. -/
private theorem exists_cartierDivisor_intersectionNumber_eq_degreeOn [CompactSpace X]
    [IsIntegral X] (D : Divisor X) (hD : D.IsCartier) :
    ∃ E : X.CartierDivisor, ∀ C : ProperCurve sX,
      (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ E) =
        (D.degreeOn k sX C.ι C.dim_le hD : ℝ) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf
  refine ⟨E, fun C => ?_⟩
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast (degreeOn_eq_of_iso k sX C.ι C.dim_le e).symm

/-- **Relative Picard number one.** If `ρ(X/Z) = 1` and `E` is an `ℝ`-Cartier divisor which is not
numerically `f`-trivial, then every `ℝ`-Cartier divisor `D` differs from a real multiple of `E` by
a numerically `f`-trivial one. -/
private theorem exists_isNumericallyTrivialOver_sub_smul [IsIntegral X] [CompactSpace X]
    {f : X ⟶ Z} (hρ : MMP.Flips.relativePicardNumber sX f = 1) {D E : RDivisor X}
    (hD : IsCartierCombination D) (hE : IsCartierCombination E)
    (hE0 : ¬ IsNumericallyTrivialOver k sX f E) :
    ∃ c : ℝ, IsNumericallyTrivialOver k sX f (D - c • E) := by
  classical
  obtain ⟨m, a, L, hL, hDL⟩ := id hD
  obtain ⟨n, b, M, hM, hEM⟩ := id hE
  simp_rw [← MMP.Flips.toRDivisor_eq_mapCoeffs] at hDL hEM
  choose AD hAD using fun j =>
    exists_cartierDivisor_intersectionNumber_eq_degreeOn (k := k) (sX := sX) (L j) (hL j)
  choose AE hAE using fun i =>
    exists_cartierDivisor_intersectionNumber_eq_degreeOn (k := k) (sX := sX) (M i) (hM i)
  set δD : KCartierDivisor ℝ X := ∑ j, a j • KCartierDivisor.ofCartier ℝ (AD j) with hδDdef
  set δE : KCartierDivisor ℝ X := ∑ i, b i • KCartierDivisor.ofCartier ℝ (AE i) with hδEdef
  have hδD : ∀ C : ProperCurve sX, (C.cycle ℝ).intersectionNumber δD =
      ∑ j, a j * ((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℝ) := by
    intro C
    simp only [hδDdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hAD j C
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hδE : ∀ C : ProperCurve sX, (C.cycle ℝ).intersectionNumber δE =
      ∑ i, b i * ((M i).degreeOn k sX C.ι C.dim_le (hM i) : ℝ) := by
    intro C
    simp only [hδEdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hAE i C
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hIRD := fun C : ProperCurve sX => isRIntersectionNumber_sum_mul_degreeOn D a L hL hDL C
  have hIRE := fun C : ProperCurve sX => isRIntersectionNumber_sum_mul_degreeOn E b M hM hEM C
  have hz := isRIntersectionNumber_zero (k := k) (sX := sX)
  obtain ⟨C₀, hC₀, hpos⟩ : ∃ C : ProperCurve sX, C.IsContractedBy f ∧
      ∑ i, b i * ((M i).degreeOn k sX C.ι C.dim_le (hM i) : ℝ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hE0 ⟨hE, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩, ?_⟩
    intro C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂
    rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 E r₁ L₁ b M x₁ _ h₁ (hIRE C),
      (IsRIntersectionNumber.eq_and_linear k sX C).1 0 r₂ L₂ _ _ x₂ 0 h₂ (hz C)]
    exact hcon C hC
  have hfin : Module.finrank ℝ (RelativeNumericalDivisorClasses sX f) = 1 :=
    Module.finrank_eq_of_rank_eq (by rw [Cardinal.toENat_eq_one.mp hρ]; exact Nat.cast_one.symm)
  have hne : (Submodule.Quotient.mk δE : RelativeNumericalDivisorClasses sX f) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, mem_relativeNumericallyTrivialDivisors]
    exact fun h => hpos (by rw [← hδE C₀]; exact h C₀ hC₀)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hfin (Submodule.Quotient.mk δD)
  have hmem : δD - c • δE ∈ relativeNumericallyTrivialDivisors sX f := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      hc, sub_self]
  have hmem' := (mem_relativeNumericallyTrivialDivisors sX f).mp hmem
  have hDE : D - c • E = D + (-c) • E := by rw [neg_smul, sub_eq_add_neg]
  have hcc : IsCartierCombination (D - c • E) := by
    rw [hDE]
    exact hD.add (hE.smul _)
  refine ⟨c, hcc, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩, ?_⟩
  intro C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂
  have hlin := (IsRIntersectionNumber.eq_and_linear k sX C).2 D E a L b M _ _ 1 (-c)
    (hIRD C) (hIRE C)
  have hDE' : (1 : ℝ) • D + (-c) • E = D - c • E := by rw [one_smul, hDE]
  rw [hDE'] at hlin
  rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hlin,
    (IsRIntersectionNumber.eq_and_linear k sX C).1 0 r₂ L₂ _ _ x₂ 0 h₂ (hz C)]
  have h0 := hmem' C hC
  have e₁ := hδD C
  have e₂ := hδE C
  simp only [OneCycle.intersectionNumber, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h0 e₁ e₂
  rw [e₁, e₂] at h0
  linarith

end Numerical

/-- **The target of a divisorial contraction is `ℚ`-factorial.** Let `(X, Δ)` be a log canonical
log pair, with canonical divisor `K` of dimension `n`, and `f : X ⟶ Z` a divisorial contraction of
`(X, Δ)` onto a projective variety `Z`, over an algebraically closed field of characteristic
zero. If `(X, Δ₀)` is Kawamata log terminal for some `ℝ`-divisor `Δ₀`, then `Z` is
`ℚ`-factorial. -/
@[mmp "lem_bcv_div_ii"]
public theorem IsDivisorialContractionOfPair.isQFactorial_target {k : Type} [Field k]
    [IsAlgClosed k] [CharZero k] {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of k)}
    {sZ : Z ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Z] [IsNormal Z] {n : ℕ} {K : Divisor X} {Δ Δ₀ : RDivisor X}
    {f : X ⟶ Z} (hf : IsDivisorialContractionOfPair sX sZ n K Δ f)
    (hZ : Mori.IsProjectiveVariety k sZ) (hΔ₀ : MMP.Flips.IsKawamataLogTerminal sX n K Δ₀) :
    MMP.Fourfold.IsQFactorial sZ := by
  classical
  have hcont := hf.isBirationalContraction
  have hcomp : f ≫ sZ = sX := hcont.comp_eq
  have hZn : IsNormalVariety k sZ := hf.isNormalVariety_target
  have hXn : IsNormalVariety k sX := hf.isQFactorial.1
  haveI : IsIntegral Z := hZn.1.toIsIntegral
  haveI : IsProper f := hcont.isProper
  have hb : IsBirationalMorphism f := hcont.surjective_and_isBirational.2
  haveI : QuasiCompact sX := hXn.1.toQuasiCompact
  have hXn' : IsNormalVariety k (f ≫ sZ) := by rw [hcomp]; exact hXn
  have hXp : Mori.IsProjectiveVariety k sX :=
    Mori.IsProjectiveVariety.of_isProjective hZ hf.isGrothendieckProjective hcomp
  have hset : IsProjectiveSetting k sX sZ f := ⟨inferInstance, inferInstance, hXp, hZ, hcomp⟩
  haveI : CompactSpace Z := by
    haveI : QuasiCompact sZ := hZn.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace sZ
  refine ⟨hZn, fun B => ?_⟩
  obtain ⟨E, hE⟩ := hf.exists_exceptionalSet_eq
  have hEtr : RationalMap.transformPrimeDivisor f.toRationalMap E = none :=
    transformPrimeDivisor_eq_none_of_exceptionalSet_eq hZn hXn' hb hE
  set EE : RDivisor X := Finsupp.single E 1
  have hEEtr : RationalMap.transformDivisor (X := X) f.toRationalMap EE = 0 :=
    RationalMap.transformDivisor_single_of_eq_none hEtr 1
  have hEE_ne : EE ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hEEc : IsCartierCombination EE := hf.isQFactorial.isCartierCombination EE
  have hEE0 : ¬ IsNumericallyTrivialOver k sX f EE := fun h =>
    hEE_ne (IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero hZn hXn hcomp hb h hEEtr)
  obtain ⟨C, hC⟩ := exists_transformDivisor_eq_toRDivisor hZn hXn' hb B
  have hCc : IsCartierCombination C := hf.isQFactorial.isCartierCombination C
  obtain ⟨c, hN⟩ := exists_isNumericallyTrivialOver_sub_smul hf.relativePicardNumber_eq_one hCc
    hEEc hEE0
  obtain ⟨D, G, m, c', ψ, hpb, hNeq⟩ :=
    IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor hset hZn
      hcont.toIsContraction hf.relativePicardNumber_eq_one hf.isLogCanonical hΔ₀
      hf.isRelativelyAntiAmple hN
  choose χ hχ hχψ using fun i => MMP.Fourfold.exists_pullbackRationalFunction_eq hb (ψ i)
  have hs : ∀ (c : ℝ) (D : RDivisor X), RationalMap.transformDivisor (X := X) f.toRationalMap
      (c • D) = c • RationalMap.transformDivisor (X := X) f.toRationalMap D := fun c D =>
    (RationalMap.transformDivisorₗ ℝ f.toRationalMap).map_smul c D
  have hpush : RationalMap.transformDivisor (X := X) f.toRationalMap
      (G + ∑ i, c' i • Divisor.toRDivisor (principalDivisor (ψ i))) =
      D + ∑ i, c' i • Divisor.toRDivisor (principalDivisor (χ i)) := by
    rw [map_add, map_sum, transformDivisor_of_isRCartierPullback hZn hXn' hb hpb]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs, transformDivisor_toRDivisor, ← hχψ i,
      MMP.Positivity.transformDivisor_principalDivisor_pullback hZn hXn' hb (χ i) (hχ i)]
  have hBeq : Divisor.toRDivisor B =
      D + ∑ i, c' i • Divisor.toRDivisor (principalDivisor (χ i)) := by
    have h1 : RationalMap.transformDivisor (X := X) f.toRationalMap (C - c • EE) =
        Divisor.toRDivisor B := by
      rw [map_sub, hs, hC, hEEtr, smul_zero, sub_zero]
    rw [← h1, hNeq, hpush]
  have hDc : IsCartierCombination D := by
    obtain ⟨m', r, L, L', hL, hD, -, -⟩ := hpb
    rw [hD]
    exact isCartierCombination_sum_smul_toRDivisor Finset.univ r L fun i _ => hL i
  have hcc : IsCartierCombination (Divisor.toRDivisor B) := by
    rw [hBeq]
    exact hDc.add (isCartierCombination_sum_smul_toRDivisor Finset.univ c'
      (fun i => principalDivisor (χ i)) fun i _ => Divisor.isCartier_principalDivisor (χ i))
  obtain ⟨m, hm, hmB⟩ := IsCartierCombination.exists_pos_nsmul_isCartier hcc
  exact ⟨m, hm, by rw [natCast_zsmul]; exact hmB⟩

end MMP.BCHM
