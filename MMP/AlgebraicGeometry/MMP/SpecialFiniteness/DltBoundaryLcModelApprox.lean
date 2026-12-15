module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.SupNorm
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogCanonicalModel
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.AmpleModelBoundariesClosure
public import MMP.AlgebraicGeometry.MMP.AmpleModel.WeakModelLimitOfAmpleModels
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelPseudoEffective

/-!
# Approximating a dlt boundary by boundaries with a given log canonical model

Let `U` be a normal projective variety, `π : X ⟶ U` a surjective projective morphism from a
`ℚ`-factorial normal variety `X`, `T` a prime divisor of `X` and `Σ` a finite set of prime divisors
of `X` with `T ∉ Σ` such that every `ℝ`-divisor on `X` is numerically equivalent over `U` to a real
linear combination of elements of `Σ`. Let `(X, Θ¹)` be a dlt pair with `⌊Θ¹⌋ = T` and
`Supp (Θ¹ - T) = ⋃_{P ∈ Σ} P`, and `φ : X ⤏ Y` a weak log canonical model of `K_X + Θ¹` over `U`
with `Y` `ℚ`-factorial. Then for every `ζ > 0` there is an `ℝ`-divisor `Θ` with `Θ - T ≥ 0`,
`Supp (Θ - T) ⊆ ⋃_{P ∈ Σ} P` and `‖Θ - Θ¹‖ < ζ` such that `(X, Θ)` is a log canonical log pair
and `φ` is a log canonical model of `K_X + Θ` over `U`.

Let `V_Σ` be the space of `ℝ`-divisors supported on `⋃_{P ∈ Σ} P`. The boundaries `Θ ∈ T + V_Σ`
such that `φ` is a weak log canonical model of `K_X + Θ` form the closure, in the Euclidean
topology of the finite-dimensional affine space `T + V_Σ`, of the boundaries `Θ ∈ T + V_Σ` such
that `φ` is an ample model of `K_X + Θ`. Since `φ` is a weak log canonical model of `K_X + Θ¹` and
the sup norm induces the Euclidean topology on `T + V_Σ`, the boundary `Θ¹` is a sup-norm limit of
boundaries `Θ ∈ T + V_Σ` such that `φ` is an ample model of `K_X + Θ`.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.exists_isLogCanonicalModel_supNorm_sub_lt`:
  the existence of the approximating boundary `Θ`.

## Implementation notes

The varieties are `ℂ`-schemes in `Scheme.{0}` with structure morphisms `s_X`, `s_Y`, `s_U`, and
`π`, `π_Y` are morphisms over `ℂ` (`π ≫ s_U = s_X`, `π_Y ≫ s_U = s_Y`). The hypothesis on `Θ¹`
and the conclusion on `Θ` are stated for a single canonical divisor `K` of `X`, where `n` is the
dimension of `X`. The projectivity of `π` and of `π_Y` is part of
`BCHM.RationalMap.IsWeakLogCanonicalModel`, and the projectivity of `X` follows from the
projectivity of `π` and of `U`, so `X`, `π` and `π_Y` carry no separate projectivity hypothesis.

The set `Σ` is a `Finset` `Ps` of prime divisors, and supports of divisors are compared as sets of
prime divisors with nonzero coefficient (`Finsupp.support`); the prime divisor `T` is the divisor
`Finsupp.single T 1`. "Every `ℝ`-divisor is numerically equivalent over `U` to a real linear
combination of elements of `Σ`" says that for every `D` there is an `ℝ`-divisor `B` with
`Supp B ⊆ Σ` and `D ≡_U B`. The norm `‖Θ - Θ¹‖` is `Mori.DivisorWithCoeffs.supNorm`.

The conclusion states that `(X, Θ)` is log canonical as a separate conjunct, although log
canonicity of `(X, Θ)` is also part of `BCHM.RationalMap.IsLogCanonicalModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- **A boundary with a weak log canonical model is a limit of boundaries with that log canonical
model.** Let `U` be a normal projective variety over `ℂ`, `π : X ⟶ U` a surjective morphism over
`ℂ` from a `ℚ`-factorial normal variety `X`, `T` a prime divisor of `X` and `Σ` a finite set of
prime divisors with `T ∉ Σ` such that every `ℝ`-divisor on `X` is numerically equivalent over `U`
to a real linear combination of elements of `Σ`. Let `(X, Θ¹)` be dlt with `⌊Θ¹⌋ = T` and
`Supp (Θ¹ - T) = Σ`, and `φ : X ⤏ Y` a weak log canonical model of `K + Θ¹` over `U` with `Y`
`ℚ`-factorial. Then for every `ζ > 0` there is `Θ` with `Θ - T ≥ 0`, `Supp (Θ - T) ⊆ Σ` and
`‖Θ - Θ¹‖ < ζ` such that `(X, Θ)` is an lc log pair and `φ` is a log canonical model of `K + Θ`
over `U`. -/
@[mmp "lem_bsl_bad_plt_ample_approx"]
public theorem IsWeakLogCanonicalModel.exists_isLogCanonicalModel_supNorm_sub_lt
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [QuasiCompact sX] [IsLocallyNoetherian Y] [IsNormal Y]
    (hU : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {π : X ⟶ U} (hπs : Surjective π) (hπU : π ≫ sU = sX) {πY : Y ⟶ U} (hπY : πY ≫ sU = sY)
    (hX : Fourfold.IsQFactorial sX) (hY : Fourfold.IsQFactorial sY)
    {T : Mori.PrimeDivisor X} {Ps : Finset (Mori.PrimeDivisor X)} (hTPs : T ∉ Ps)
    (hPs : ∀ D : RDivisor X, ∃ B : RDivisor X, B.support ⊆ Ps ∧
      IsWeilNumericallyEquivalentOver ℂ sX π D B)
    {Θ₁ : RDivisor X} (hΘ₁ : IsDivisoriallyLogTerminal sX Θ₁)
    (hΘ₁T : DivisorWithCoeffs.roundDown Θ₁ = Finsupp.single T 1)
    (hΘ₁Ps : (Θ₁ - Finsupp.single T 1).support = Ps)
    {n : ℕ} {K : Divisor X} {φ : X.RationalMap Y}
    (hφ : IsWeakLogCanonicalModel sX sY π πY n K Θ₁ φ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ Θ : RDivisor X, 0 ≤ Θ - Finsupp.single T 1 ∧ (Θ - Finsupp.single T 1).support ⊆ Ps ∧
      DivisorWithCoeffs.supNorm (Θ - Θ₁) < ζ ∧ IsLogPair sX Θ ∧ IsLogCanonical sX n K Θ ∧
      IsLogCanonicalModel sX sY π πY n K Θ φ := by
  classical
  have hbc : IsBirationalContractionOver π πY φ := hφ.isNonPositive.isBirationalContractionOver
  have hXp : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hU hbc.isGrothendieckProjective hπU
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hφ.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsDominant π := inferInstance
  have hKc : K.IsCanonicalDivisor sX n := hφ.isLogCanonical.2.1
  set T' : RDivisor X := Finsupp.single T 1 with hT'
  have hred : Divisor.toRDivisor (reducedPart Θ₁) = T' := by
    show Divisor.toRDivisor (DivisorWithCoeffs.roundDown Θ₁) = _
    rw [hΘ₁T]
    ext P
    show (((Finsupp.single T (1 : ℤ) : Divisor X) P : ℤ) : ℝ) = Finsupp.single T (1 : ℝ) P
    by_cases h : T = P
    · subst h; simp
    · simp [Finsupp.single_apply, h]
  have hΔB : Θ₁ = Divisor.toRDivisor (reducedPart Θ₁) + (Θ₁ - T') := by
    rw [hred]; abel
  have hB : ∀ D : RDivisor X, ∃ B' : RDivisor X, B'.support ⊆ (Θ₁ - T').support ∧
      IsWeilNumericallyEquivalentOver ℂ sX π D B' := by
    rw [hΘ₁Ps]; exact hPs
  let V' : AffineSubspace ℝ (RDivisor X) :=
    (Finsupp.supported ℝ ℝ (↑Ps : Set (Mori.PrimeDivisor X))).toAffineSubspace
  haveI : FiniteDimensional ℝ V'.direction := by
    rw [Submodule.toAffineSubspace_direction]
    exact LinearEquiv.finiteDimensional
      (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) (↑Ps : Set (Mori.PrimeDivisor X))).symm
  have hVmem : ∀ B' : RDivisor X, B' ∈ V' ↔ (↑B'.support : Set (Mori.PrimeDivisor X)) ⊆ ↑Ps :=
    fun B' => Finsupp.mem_supported ℝ B'
  have hwl := IsWeakLogCanonicalModel.weakLogCanonicalModelBoundaries_eq_closure hX hXp hUn hU
    hπU hπY hφ.isLogCanonical.2.1 hΘ₁ hΔB hB hφ hY V'
    (fun B' hB' => (hVmem B').2 (by rw [hΘ₁Ps] at hB'; exact_mod_cast hB'))
  rw [hred] at hwl
  have hΘ₁e : (Θ₁ - T').IsEffective := by
    refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
    have h1 : (⌊Θ₁ P⌋ : ℝ) ≤ Θ₁ P := Int.floor_le _
    have h2 : (DivisorWithCoeffs.roundDown Θ₁) P = ⌊Θ₁ P⌋ :=
      DivisorWithCoeffs.coeff_roundDown Θ₁ P
    have h3 : (((DivisorWithCoeffs.roundDown Θ₁) P : ℤ) : ℝ) = T' P :=
      congrArg (fun D : RDivisor X => D P) hred
    rw [h2] at h3
    show (0 : ℝ) ≤ Θ₁ P - T' P
    linarith
  have hΘ₁W : Θ₁ ∈ weakLogCanonicalModelBoundaries sX sY n K π πY φ T'
      (V' : Set (RDivisor X)) := by
    refine ⟨⟨⟨?_, hΘ₁.toIsLogPair, hφ.isLogCanonical⟩, hφ.isPseudoEffectiveOver hU hπU⟩, hφ⟩
    refine Set.mem_vadd_set.2 ⟨Θ₁ - T', ⟨(hVmem _).2 ?_, hΘ₁e⟩, by simp⟩
    rw [hΘ₁Ps]
  have hcl : (⇑Θ₁ : Mori.PrimeDivisor X → ℝ) ∈ closure ((fun D : RDivisor X =>
      (⇑D : Mori.PrimeDivisor X → ℝ)) '' ampleModelBoundaries sX sY n K π πY φ T'
      (V' : Set (RDivisor X))) := by
    have := hΘ₁W
    rw [hwl] at this
    exact this.2
  let N : Set (Mori.PrimeDivisor X → ℝ) :=
    Set.pi (↑Ps : Set (Mori.PrimeDivisor X)) fun P => Metric.ball (Θ₁ P) (ζ / 2)
  have hNopen : IsOpen N := isOpen_set_pi Ps.finite_toSet fun _ _ => Metric.isOpen_ball
  have hΘ₁N : (⇑Θ₁ : Mori.PrimeDivisor X → ℝ) ∈ N := fun P _ => Metric.mem_ball_self (half_pos hζ)
  obtain ⟨f, hfN, Θ, hΘA, rfl⟩ := mem_closure_iff.1 hcl N hNopen hΘ₁N
  obtain ⟨⟨⟨hvadd, hpair, hlc⟩, hpe⟩, H, hH⟩ := hΘA
  obtain ⟨B1, ⟨hB1V, hB1e⟩, hB1⟩ := Set.mem_vadd_set.1 hvadd
  rw [vadd_eq_add] at hB1
  subst hB1
  have hsupp : B1.support ⊆ Ps := fun P hP =>
    Finset.mem_coe.1 ((hVmem B1).1 hB1V (Finset.mem_coe.2 hP))
  have hnn : 0 ≤ B1 := fun P => by
    show (0 : ℝ) ≤ B1 P
    exact DivisorWithCoeffs.isEffective_iff_nonneg.1 hB1e P
  have hsub : T' + B1 - T' = B1 := by abel
  refine ⟨T' + B1, by rw [hsub]; exact hnn, by rw [hsub]; exact hsupp, ?_, hpair, hlc,
    hlc, hφ.isQuasiProjectiveVariety_target, hbc, H, hH⟩
  have hle : DivisorWithCoeffs.supNorm (T' + B1 - Θ₁) ≤ ζ / 2 := by
    unfold DivisorWithCoeffs.supNorm
    have : ((ζ / 2 : ℝ).toNNReal : ℝ) = ζ / 2 := Real.coe_toNNReal _ (half_pos hζ).le
    rw [← this, NNReal.coe_le_coe]
    refine Finset.sup_le fun P _ => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, this, Real.norm_eq_abs]
    show |(T' + B1 - Θ₁) P| ≤ ζ / 2
    by_cases hP : P ∈ Ps
    · have h := hfN P (Finset.mem_coe.2 hP)
      rw [Metric.mem_ball, Real.dist_eq] at h
      have : (T' + B1 - Θ₁) P = (T' + B1) P - Θ₁ P := by simp
      rw [this]
      exact h.le
    · have h1 : B1 P = 0 := Finsupp.notMem_support_iff.1 fun h => hP (hsupp h)
      have h2 : (Θ₁ - T') P = 0 := by
        apply Finsupp.notMem_support_iff.1
        rw [hΘ₁Ps]; exact hP
      have e : T' + B1 - Θ₁ = B1 - (Θ₁ - T') := by abel
      rw [e]
      show |B1 P - (Θ₁ - T') P| ≤ ζ / 2
      rw [h1, h2]; simp; positivity
  exact lt_of_le_of_lt hle (half_lt_self hζ)

end MMP.BCHM.RationalMap
