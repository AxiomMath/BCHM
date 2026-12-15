module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.HighMultiplicityDivisor
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.VeryGeneralSigma
public import MMP.AlgebraicGeometry.Variety.NotCountableUnionClosed
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleLogResolution
public import MMP.AlgebraicGeometry.Singularities.LogSmoothKlt
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients
public import MMP.AlgebraicGeometry.Positivity.Ample.PullbackMinusExceptional
public import MMP.AlgebraicGeometry.Positivity.Ample.PullbackNef
public import MMP.AlgebraicGeometry.Positivity.RelativeNefPlusAmple
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.Pullback
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderFinitelyMany
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderFinite
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralSncMember
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMemberAvoids
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMemberInter
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMemberExists
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Variety.SmoothTopForms

/-!
# Existence of unbounded data

Let `X` be a smooth projective complex variety of dimension `n ≥ 1` with a canonical divisor
`K_X`, and `Δ = A + B` with `A ≥ 0` an ample `ℚ`-divisor and `B ≥ 0`, such that `(X, Δ)` is a log
smooth log pair whose coefficients are all smaller than `1` and `K_X + Δ` is pseudo-effective. Let
`k ≥ 1` be an integer with `kA` integral. If the function `m ↦ h⁰(X, 𝒪_X(⌊mk(K_X + Δ)⌋ + kA))` is
unbounded, then an unbounded datum for `(X, Δ, k)` exists: a resolution `π : Y ⟶ X` together with
an `UnboundedDatum` along it.

## Main results

* `exists_unboundedDatum_of_not_bddAbove_h0`: if `m ↦ h⁰(X, 𝒪_X(⌊mk(K_X + Δ)⌋ + kA))` is
  unbounded, then an unbounded datum for `(X, Δ, k)` exists.

## Implementation notes

Varieties over `ℂ` live in `Scheme.{0}`, and `sX : X ⟶ Spec ℂ` denotes the structure morphism of
`X`. The dimension of `X` enters through a canonical divisor `K` of dimension `n`
(`Mori.Divisor.IsCanonicalDivisor`), standing for `K_X`; smoothness of `X` is part of
`IsLogSmooth`. Ample `ℚ`-divisors are `Mori.QDivisor`s whose underlying `ℝ`-divisor is ample in the
sense of `Flips.IsRelativelyAmple` over `Spec ℂ`. That `kA` is integral is recorded by a divisor
`L` with `L = kA` as `ℚ`-divisors, and unboundedness of `m ↦ h⁰(X, 𝒪_X(⌊mk(K_X + Δ)⌋ + L))` on `ℕ`
is the negation of `BddAbove` of its range. Since `π` is a parameter of `UnboundedDatum`,
`exists_unboundedDatum_of_not_bddAbove_h0` quantifies over `Y`, `π` and the instances
`IsLocallyNoetherian Y`, `IsNormal Y`, `CompactSpace Y`, `IsVariety ℂ (π ≫ sX)` and `IsDominant π`,
which `UnboundedDatum` requires.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

private instance uncountable_complex : Uncountable ℂ := Complex.ofReal_injective.uncountable

/-- A very general closed point outside `Supp A` where `σ_E(D)` vanishes for all divisors `E`
over `X` with centre through the point. -/
private theorem exists_point {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {D : RDivisor X}
    (hD : D.IsPseudoEffectiveOver sX) (A : QDivisor X) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ x ∉ (A.supp : Set X) ∧
      ∀ E : DivisorOver ℂ sX, x ∈ (E.center : Set X) → E.sigma D = 0 := by
  haveI : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toIsIntegral
  haveI : LocallyOfFiniteType sX :=
    (inferInstance : AlgebraicGeometry.IsVariety ℂ sX).toLocallyOfFiniteType
  obtain ⟨Z, hZ, hsub⟩ := RDivisor.IsPseudoEffectiveOver.isVeryGeneral_sigma_eq_zero hD
  let Z' : Option ℕ → Set X := fun o => o.elim (A.supp : Set X) Z
  obtain ⟨x, hx, hxZ⟩ := AlgebraicGeometry.Scheme.exists_mem_closedPoints_forall_notMem sX Z'
    (fun o => by
      cases o with
      | none => exact A.supp.isClosed
      | some i => exact (hZ i).1)
    (fun o => by
      cases o with
      | none =>
        intro h
        have h' : (A.supp : Set X) = Set.univ := h
        exact MMP.Fourfold.genericPoint_notMem_supp A (by
          show genericPoint X ∈ (A.supp : Set X)
          rw [h']; exact Set.mem_univ _)
      | some i => exact (hZ i).2)
  refine ⟨x, (mem_closedPoints_iff.1 hx), hxZ none, ?_⟩
  apply hsub
  refine ⟨hx, ?_⟩
  intro h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
  exact hxZ (some i) hi

/-- A crepant boundary exists as soon as `div_X(σ) + Δ` is `ℝ`-Cartier. -/
private theorem exists_isCrepantBoundaryWith' {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {n : ℕ}
    {σ : RationalTopForms sX n} (hn : topologicalKrullDim X = n) (hσ : σ ≠ 0) {Δ : RDivisor X}
    (hΔ : MMP.Flips.IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ) + Δ)) :
    ∃ ΔY : RDivisor Y, MMP.Flips.IsCrepantBoundaryWith sX f σ Δ ΔY := by
  classical
  obtain ⟨m, r, L, hL, hD⟩ := hΔ
  have hgen : ∀ i (Z : irreducibleComponents Y), f (componentGenericPoint Y Z) ∉ (L i).supp :=
    fun i Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f (L i) Z
  choose L' hL' using fun i => (hL i).exists_isPullback (f := f) (hgen i)
  refine ⟨∑ i, r i • Divisor.toRDivisor (L' i) -
    Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))),
    hn, hσ, ?_⟩
  rw [add_sub_cancel]
  exact ⟨m, r, L, L', hL, hD, fun i => ⟨hgen i, hL' i⟩, rfl⟩

/-- A pseudo-effective divisor on a smooth projective complex variety has a negative part. -/
private theorem exists_isSigmaNegativePart {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sY] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    {D : RDivisor Y} (hD : D.IsPseudoEffectiveOver sY) :
    ∃ N : RDivisor Y, D.IsSigmaNegativePart sY N := by
  classical
  have hX : IsNormalVariety ℂ sY := ⟨inferInstance, inferInstance⟩
  let f : Mori.PrimeDivisor Y → ℝ := fun Γ => ((DivisorOver.ofPrimeDivisor ℂ hX Γ).sigma D).toReal
  have hfin := hD.finite_setOf_sigma_pos
  have hsupp : (Function.support f).Finite := by
    refine hfin.subset fun Γ hΓ => ?_
    have h1 : ((DivisorOver.ofPrimeDivisor ℂ hX Γ).sigma D).toReal ≠ 0 := hΓ
    have h2 : (DivisorOver.ofPrimeDivisor ℂ hX Γ).sigma D ≠ 0 := fun h => h1 (by simp [h])
    exact pos_iff_ne_zero.2 h2
  refine ⟨Finsupp.ofSupportFinite f hsupp, ⟨hD, ?_, ?_⟩⟩
  · intro Γ
    exact ENNReal.toReal_nonneg
  · intro Γ
    have : DivisorWithCoeffs.coeff (Finsupp.ofSupportFinite f hsupp : RDivisor Y) Γ = f Γ := rfl
    rw [this]
    exact ENNReal.ofReal_toReal (DivisorOver.sigma_ofPrimeDivisor_lt_top hX hD Γ).ne

/-- A positive multiple of an ample `ℝ`-divisor is ample. -/
private theorem isRelativelyAmple_smul' {Y U : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {f : Y ⟶ U} {A : RDivisor Y} (hA : Flips.IsRelativelyAmple f A) {c : ℝ}
    (hc : 0 < c) : Flips.IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, ?_⟩
  simp [Finset.smul_sum, mul_smul]

private theorem coeff_inv_smul_toQDivisor {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y)
    (Q : Mori.PrimeDivisor Y) :
    ((c : ℚ)⁻¹ • Divisor.toQDivisor D).coeff Q = (c : ℚ)⁻¹ * (D.coeff Q : ℚ) := by
  change ((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q = _
  simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff]

private theorem toRDivisor_inv_smul_toQDivisor {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y) :
    QDivisor.toRDivisor ((c : ℚ)⁻¹ • Divisor.toQDivisor D) =
      (c : ℝ)⁻¹ • Divisor.toRDivisor D := by
  ext Q
  have h' : (((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q) = (c : ℚ)⁻¹ * (D Q : ℚ) :=
    coeff_inv_smul_toQDivisor c D Q
  change ((((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q : ℚ) : ℝ) = (c : ℝ)⁻¹ * ((D Q : ℤ) : ℝ)
  rw [h']; push_cast; ring

/-- A very general member `C = (1/c) C'` of the class of an ample `ℚ`-divisor `A₀`, avoiding a
countable set of prime divisors, in snc with `S`. -/
private theorem exists_C {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral Y]
    (hY : Mori.IsProjectiveVariety ℂ sY) (hsm : IsSmoothScheme sY)
    {S : Divisor Y} (hS : MMP.Flips.IsSNCDivisor sY S)
    {P : Set (Mori.PrimeDivisor Y)} (hP : P.Countable)
    {A₀ : QDivisor Y} (hA₀ : Flips.IsRelativelyAmple sY A₀.toRDivisor) :
    ∃ (c : ℕ) (C' : Divisor Y), 2 ≤ c ∧ (∀ Q, C'.coeff Q = 0 ∨ C'.coeff Q = 1) ∧
      Flips.IsRelativelyAmple sY ((c : ℝ)⁻¹ • Divisor.toRDivisor C') ∧
      ((c : ℝ)⁻¹ • Divisor.toRDivisor C').QLinearlyEquivalent A₀.toRDivisor ∧
      (∀ Q, S.coeff Q = 1 → C'.coeff Q = 0) ∧ (∀ Q ∈ P, C'.coeff Q = 0) ∧
      MMP.Flips.IsSNCDivisor sY (C' + S) := by
  classical
  let 𝒢₁ : Set (QDivisor Y) := {A : QDivisor Y | ∃ m : ℕ, 2 ≤ m ∧ ∃ A' : Divisor Y,
        A = (m : ℚ)⁻¹ • Divisor.toQDivisor A' ∧ MMP.Intersection.IsReducedEffective A' ∧
          Disjoint A'.support S.support ∧ MMP.Flips.IsSNCDivisor sY (A' + S)}
  let 𝒢₂ : Set (QDivisor Y) := {A : QDivisor Y | ∃ m : ℕ, 2 ≤ m ∧ ∃ A' : Divisor Y,
        A = (m : ℚ)⁻¹ • Divisor.toQDivisor A' ∧ 0 ≤ A' ∧ ∀ Q ∈ P, A'.coeff Q = 0}
  have h1 : ContainsVeryGeneralMember sY A₀ 𝒢₁ :=
    containsVeryGeneralMember_isSNCDivisor_add sY hY hsm (Or.inr hS) A₀
  have h2 : ContainsVeryGeneralMember sY A₀ 𝒢₂ :=
    containsVeryGeneralMember_forall_coeff_eq_zero sY A₀ (P := P) hP
  have h12 := containsVeryGeneralMember_iInter sY (A₀ := A₀) (ι := Bool)
    (𝒢 := fun b => cond b 𝒢₁ 𝒢₂) (fun b => by cases b; exact h2; exact h1)
  obtain ⟨A, hA𝒢, -, -, -, -, -, -, -, -, -, hAamp, hAq⟩ :=
    ContainsVeryGeneralMember.exists_mem_isRelativelyAmple hY hA₀ h12
  obtain ⟨c, hc, C', hAC, hred, hdisj, hsnc⟩ := Set.mem_iInter.1 hA𝒢 true
  obtain ⟨c2, hc2, C2, hAC2, h02, hP2⟩ := Set.mem_iInter.1 hA𝒢 false
  have hAR : A.toRDivisor = (c : ℝ)⁻¹ • Divisor.toRDivisor C' := by
    rw [hAC]; exact toRDivisor_inv_smul_toQDivisor c C'
  refine ⟨c, C', hc, hred, hAR ▸ hAamp, hAR ▸ hAq, fun Q hQ => ?_, fun Q hQ => ?_, hsnc⟩
  · by_contra hne
    have hQC : Q ∈ C'.support := Finsupp.mem_support_iff.2 hne
    have hQS : Q ∈ S.support := Finsupp.mem_support_iff.2 (by
      have : S.coeff Q = S Q := rfl
      rw [← this, hQ]; exact one_ne_zero)
    exact Finset.disjoint_left.1 hdisj hQC hQS
  · have e1 := congrArg (fun D : QDivisor Y => D.coeff Q) hAC
    have e2 := congrArg (fun D : QDivisor Y => D.coeff Q) hAC2
    simp only [coeff_inv_smul_toQDivisor] at e1 e2
    rw [hP2 Q hQ] at e2
    have hc0 : (c : ℚ) ≠ 0 := by positivity
    have : (c : ℚ)⁻¹ * (C'.coeff Q : ℚ) = 0 := by rw [← e1, e2]; simp
    have h3 : (C'.coeff Q : ℚ) = 0 := by
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (inv_ne_zero hc0)
      · exact h
    exact_mod_cast h3

/-- **Unbounded data exist.** Let `X` be a smooth projective complex variety with canonical
divisor `K` of dimension `n ≥ 1`, and `Δ = A + B` with `A ≥ 0` an ample `ℚ`-divisor and `B ≥ 0`,
such that `(X, Δ)` is log smooth, all coefficients of `Δ` are smaller than `1` and `K + Δ` is
pseudo-effective. If for some integer `k ≥ 1` and divisor `L = kA` the function
`m ↦ h⁰(X, 𝒪_X(⌊mk(K + Δ)⌋ + L))` is unbounded, then there are a morphism `π : Y ⟶ X` from a
variety `Y` and an unbounded datum for `(X, Δ, k)` along `π`. -/
@[mmp "lem_bnv_unbounded_datum_exists"]
public theorem exists_unboundedDatum_of_not_bddAbove_h0 {n : ℕ} (hn : 1 ≤ n)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [AlgebraicGeometry.IsVariety ℂ sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (hX : Mori.IsProjectiveVariety ℂ sX) {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {A : QDivisor X} (hA0 : 0 ≤ A) (hA : IsRelativelyAmple sX (QDivisor.toRDivisor A))
    {B : RDivisor X} (hB : 0 ≤ B)
    (hΔ : IsLogSmooth sX (QDivisor.toRDivisor A + B))
    (hΔ1 : ∀ P, (QDivisor.toRDivisor A + B) P < 1)
    (hpsef : (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)).IsPseudoEffectiveOver sX)
    {k : ℕ} (hk : 1 ≤ k) {L : Divisor X} (hL : Divisor.toQDivisor L = (k : ℚ) • A)
    (hunbdd : ¬ BddAbove (Set.range fun m : ℕ =>
      Divisor.h0 ℂ sX (DivisorWithCoeffs.roundDown
        (((m : ℝ) * k) • (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B))) + L))) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (_ : CompactSpace Y)
      (π : Y ⟶ X) (_ : AlgebraicGeometry.IsVariety ℂ (π ≫ sX)) (_ : IsDominant π),
      Nonempty (UnboundedDatum sX n K A B k L π) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  haveI hsmX : IsSmoothVariety ℂ sX := hΔ.isSmoothScheme.isSmoothVariety
  haveI hprojX : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hX
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hn' : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hcartX : ∀ D : Divisor X, D.IsCartier :=
    MMP.Fourfold.isCartier_of_isSmoothScheme hΔ.isSmoothScheme
  have hCC : ∀ G : RDivisor X, IsCartierCombination G :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcartX
  obtain ⟨m, hm1, hmh⟩ := exists_one_le_lt_of_not_bddAbove_range hunbdd ((k * n + n).choose n)
  obtain ⟨x, hxc, hxA, hxσ⟩ := exists_point hpsef A
  obtain ⟨H, hH0, hHlin, hHmult⟩ := exists_nonneg_rLinearlyEquivalent_lt_multiplicityAt sX hn' hxc
    (Divisor.toRDivisor K + (QDivisor.toRDivisor A + B)) A hA0 hk L hL m hmh
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  obtain ⟨Y, π, hlog, hπproj, hLN, hNY, hCY, F, hFc, hF0, hFexc, hFamp⟩ :=
    exists_isLogResolution_isRelativelyAmpleCartier_neg hXn hXq
      (QDivisor.toRDivisor A + B + H)
  haveI := hLN
  haveI := hNY
  haveI := hCY
  haveI hYv : AlgebraicGeometry.IsVariety ℂ (π ≫ sX) := hlog.2.1
  haveI hprop : IsProper π := hlog.2.2.2.1
  obtain ⟨hbir, S, hS01, hSiff, hSsnc⟩ := hlog.2.2.2.2
  haveI hdom : IsDominant π := hbir.isDominant
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType (π ≫ sX) := hYv.toLocallyOfFiniteType
  have hYsm : IsSmoothScheme (π ≫ sX) := hlog.2.2.1
  haveI hsmY : IsSmoothVariety ℂ (π ≫ sX) := hYsm.isSmoothVariety
  have hYn : IsNormalVariety ℂ (π ≫ sX) := ⟨hYv, inferInstance⟩
  have hprojX' : IsProjective sX := (isProjectiveVariety_iff_isProjective ℂ sX).1 hX
  have hYproj : IsGrothendieckProjective (π ≫ sX) := MMP.isProjective_comp hπproj hprojX'
  have hYprojVar : Mori.IsProjectiveVariety ℂ (π ≫ sX) :=
    (isProjectiveVariety_iff_isProjective ℂ _).2 hYproj
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXn hK
  obtain ⟨σ, hσ0, hσω⟩ := RationalTopForms.exists_ne_zero_toPluriForms_eq hω0
  have hσω0 : σ.toPluriForms sX ≠ 0 := hσω ▸ hω0
  have hσK : formDivisor sX σ = K := by
    refine Finsupp.ext fun P => ?_
    have : (formDivisor sX σ) P = P.ordForm (σ.toPluriForms sX) := rfl
    rw [this, hσω]; exact hω P
  subst hσK
  have hK' : (divisorOfForm (σ.toPluriForms sX)).IsCanonicalDivisor sX n := hK
  obtain ⟨hKYc, hpush⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hXn hσω0 hK' π hYn hbir
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hΘex : ∀ t : ℝ, ∃ Θt : RDivisor Y, IsCrepantBoundaryWith sX π σ
      ((((m : ℝ) - t) / m) • QDivisor.toRDivisor A + B + (t / m) • H) Θt :=
    fun t => exists_isCrepantBoundaryWith' π hn' hσ0 (hCC _)
  choose Θ hΘ using hΘex
  have hround : DivisorWithCoeffs.roundDown (QDivisor.toRDivisor A + B) = 0 := by
    refine Finsupp.ext fun P => ?_
    have h1 := DivisorWithCoeffs.coeff_roundDown (QDivisor.toRDivisor A + B) P
    have h2 : (QDivisor.toRDivisor A + B).coeff P < 1 := hΔ1 P
    have hAR0 : (0 : RDivisor X) ≤ QDivisor.toRDivisor A :=
      Finsupp.le_def.2 fun P => Rat.cast_nonneg.2 (hA0 P)
    have h3 : 0 ≤ (QDivisor.toRDivisor A + B).coeff P := (add_nonneg hAR0 hB) P
    have h4 : ⌊(QDivisor.toRDivisor A + B).coeff P⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h3, h2⟩
    change DivisorWithCoeffs.coeff _ P = 0
    rw [h1, h4]
  have hklt := hΔ.isKawamataLogTerminal hround hK
  have hΘ0 : IsCrepantBoundaryWith sX π σ (QDivisor.toRDivisor A + B) (Θ 0) := by
    have := hΘ 0
    have e0 : (((m : ℝ) - 0) / m) • QDivisor.toRDivisor A + B + ((0 : ℝ) / m) • H =
        QDivisor.toRDivisor A + B := by
      rw [sub_zero, div_self hm0, zero_div, one_smul, zero_smul, add_zero]
    rwa [e0] at this
  have hΘ0lt : ∀ P, (Θ 0).coeff P < 1 := fun P =>
    IsKawamataLogTerminal.coeff_lt_one_of_isRCartierPullback hklt π hYn hbir hKYc hpush hΘ0.2.2 P
  obtain ⟨pK, hpK⟩ := (existsUnique_isRCartierPullback π
    (hCC (Divisor.toRDivisor (formDivisor sX σ) + (QDivisor.toRDivisor A + B)))).exists
  have hpsefY : pK.IsPseudoEffectiveOver (π ≫ sX) :=
    RDivisor.IsPseudoEffectiveOver.of_isRCartierPullback hYproj rfl hbir hpsef hpK
  obtain ⟨Nσ, hNσ⟩ := exists_isSigmaNegativePart hpsefY
  have hB' := map_componentGenericPoint_notMem_supp_of_isDominant π L
  obtain ⟨L', hpbL⟩ := (hcartX L).exists_isPullback hB'
  have hRP : ∀ r : ℝ, IsRCartierPullback π (r • Divisor.toRDivisor L) (r • Divisor.toRDivisor L') :=
    fun r => ⟨1, fun _ => r, fun _ => L, fun _ => L', fun _ => hcartX L, by simp,
      fun _ => ⟨hB', hpbL⟩, by simp⟩
  have hLR : Divisor.toRDivisor L = (k : ℝ) • QDivisor.toRDivisor A := by
    rw [← QDivisor.toRDivisor_toQDivisor, hL]
    ext E
    simp
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hRPA : ∀ r : ℝ, IsRCartierPullback π ((r / m) • QDivisor.toRDivisor A)
      ((r / (m * k)) • Divisor.toRDivisor L') := by
    intro r
    have : (r / m) • QDivisor.toRDivisor A = (r / (m * k)) • Divisor.toRDivisor L := by
      rw [hLR, smul_smul]
      congr 1
      field_simp
    rw [this]
    exact hRP _
  set θ : RDivisor Y := (Θ 0)⁺ with hθdef
  have hθ : ∀ P, θ P < 1 := by
    intro P
    have : θ P = max ((Θ 0) P) 0 := by
      simp [hθdef, posPart_def, Finsupp.sup_apply]
    rw [this]
    exact max_lt (hΘ0lt P) one_pos
  set aexc : RDivisor Y :=
    (1 / ((m : ℝ) * k)) • (Divisor.toRDivisor L').filter (IsExceptionalPrimeDivisor sX π)
    with haexc
  obtain ⟨δ, hδ, hδε⟩ := Finsupp.exists_pos_forall_add_smul_apply_lt θ aexc hθ
  set μ := H.multiplicityAt x with hμdef
  have hμ : 0 < μ := lt_of_le_of_lt (Nat.cast_nonneg n) hHmult
  have hq : 0 < 1 - (n : ℝ) / μ := by rw [sub_pos, div_lt_one hμ]; exact hHmult
  obtain ⟨ε, hε0, hεβ⟩ := exists_rat_btwn
    (lt_min (lt_min (half_pos hmpos) (mul_pos (half_pos hmpos) hq)) hδ)
  have hε1 : (ε : ℝ) < m / 2 := hεβ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : (ε : ℝ) < m / 2 * (1 - n / μ) :=
    hεβ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : (ε : ℝ) ≤ δ := (hεβ.trans_le (min_le_right _ _)).le
  set pA : RDivisor Y := ((ε : ℝ) / ((m : ℝ) * k)) • Divisor.toRDivisor L' with hpA
  have hpAexc : pA.filter (IsExceptionalPrimeDivisor sX π) = (ε : ℝ) • aexc := by
    refine Finsupp.ext fun P => ?_
    simp only [hpA, haexc, Finsupp.filter_apply, Finsupp.smul_apply, smul_eq_mul]
    split_ifs
    · field_simp
    · simp
  have hεpos : (0 : ℚ) < ε := by exact_mod_cast hε0
  have hεm : ε < (m : ℚ) := by
    have : (ε : ℝ) < m := by linarith
    exact_mod_cast this
  have hεmult : (n : ℝ) < (1 - (ε : ℝ) / m) * μ := by
    have h1 : (ε : ℝ) / m ≤ (1 - n / μ) / 2 := by
      rw [div_le_iff₀ hmpos]; nlinarith
    have h2 : (n : ℝ) / μ < 1 - (ε : ℝ) / m := by linarith
    calc (n : ℝ) = n / μ * μ := by field_simp
      _ < (1 - (ε : ℝ) / m) * μ := mul_lt_mul_of_pos_right h2 hμ
  have hcoeff5 : ∀ P, (θ + pA.filter (IsExceptionalPrimeDivisor sX π)).coeff P < 1 := by
    intro P
    rw [hpAexc]
    exact hδε ε hε0 hε3 P
  haveI hUv : AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  haveI : IsNormal (Spec (CommRingCat.of ℂ)) :=
    AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hUn : IsNormalVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) := ⟨hUv, inferInstance⟩
  have hXamp' : Flips.IsRelativelyAmple sX (((ε : ℝ) / m) • QDivisor.toRDivisor A) :=
    isRelativelyAmple_smul' hA (by positivity)
  obtain ⟨η₀, hη₀, hη₀amp⟩ := IsRCartierPullback.exists_isRelativelyAmple_sub_smul
    (𝟙 (Spec (CommRingCat.of ℂ))) sX (π ≫ sX) (Category.comp_id sX) rfl hprojX' hπproj
    hXamp' (hRPA ε) (F := Divisor.toQDivisor F) (e := 1) le_rfl (D := F)
    (one_nsmul _).symm hFamp
  rw [QDivisor.toRDivisor_toQDivisor] at hη₀amp
  obtain ⟨δ', hδ', hδ'η⟩ := Finsupp.exists_pos_forall_add_smul_apply_lt
    (θ + pA.filter (IsExceptionalPrimeDivisor sX π)) (Divisor.toRDivisor F) hcoeff5
  obtain ⟨η, hη0, hηβ⟩ := exists_rat_btwn (lt_min hη₀ hδ')
  have hη1 : (η : ℝ) < η₀ := hηβ.trans_le (min_le_left _ _)
  have hη2 : (η : ℝ) ≤ δ' := (hηβ.trans_le (min_le_right _ _)).le
  have hηpos : (0 : ℚ) < η := by exact_mod_cast hη0
  set t : ℝ := (η : ℝ) / η₀ with htdef
  have ht0 : 0 < t := div_pos hη0 hη₀
  have ht1 : t < 1 := (div_lt_one hη₀).2 hη1
  have hnef : IsRelativelyNef ℂ (π ≫ sX) (π ≫ sX)
      ((((1 - t) * ε) / ((m : ℝ) * k)) • Divisor.toRDivisor L') :=
    IsRCartierPullback.isRelativelyNef_of_isRelativelyAmple sX (π ≫ sX) hprojX' hYproj
      (f := π) rfl (B := (((1 - t) * ε) / m) • QDivisor.toRDivisor A)
      (isRelativelyAmple_smul' hA (by
        have : 0 < 1 - t := sub_pos.2 ht1
        positivity)) (hRPA ((1 - t) * ε))
  have hamp2 : Flips.IsRelativelyAmple (π ≫ sX)
      (t • (pA - η₀ • Divisor.toRDivisor F)) := isRelativelyAmple_smul' hη₀amp ht0
  have hsum := IsRelativelyNef.isRelativelyAmple_add_of_isGrothendieckProjective hUn hYproj
    (Category.comp_id (π ≫ sX)) hnef hamp2
  have hη_amp : Flips.IsRelativelyAmple (π ≫ sX) (pA - (η : ℝ) • Divisor.toRDivisor F) := by
    convert hsum using 1
    refine Finsupp.ext fun P => ?_
    simp only [hpA, htdef, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hcoeff6 : ∀ P, ((Θ 0)⁺ + pA.filter (IsExceptionalPrimeDivisor sX π) +
      (η : ℝ) • Divisor.toRDivisor F).coeff P < 1 := fun P => hδ'η η hη0 hη2 P
  let A₀ : QDivisor Y := (((ε : ℚ) / ((m : ℚ) * k)) • Divisor.toQDivisor L') -
    (η : ℚ) • Divisor.toQDivisor F
  have hA₀R : QDivisor.toRDivisor A₀ = pA - (η : ℝ) • Divisor.toRDivisor F := by
    refine Finsupp.ext fun P => ?_
    change (((A₀ P : ℚ)) : ℝ) = pA P - (η : ℝ) * ((F P : ℤ) : ℝ)
    simp only [A₀, hpA, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    change ((((ε : ℚ) / ((m : ℚ) * k)) * ((L' P : ℤ) : ℚ) - (η : ℚ) * ((F P : ℤ) : ℚ) : ℚ) : ℝ) = _
    push_cast
    have hl : (Divisor.toRDivisor L') P = ((L' P : ℤ) : ℝ) := Divisor.coeff_toRDivisor L' P
    rw [hl]
  have hA₀amp : Flips.IsRelativelyAmple (π ≫ sX) (QDivisor.toRDivisor A₀) := hA₀R ▸ hη_amp
  obtain ⟨c, C', hc2, hC'01, hCamp, hCq, hCS, hCP, hCsnc⟩ := exists_C hYprojVar hYsm hSsnc
    (P := {Q : Mori.PrimeDivisor Y | 0 < (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : IsNormalVariety ℂ (π ≫ sX)) Q).sigma pK})
    (RDivisor.IsPseudoEffectiveOver.finite_setOf_sigma_pos hpsefY).countable hA₀amp
  let pAexc : RDivisor Y := pA.filter (IsExceptionalPrimeDivisor sX π)
  let Cd : RDivisor Y := (c : ℝ)⁻¹ • Divisor.toRDivisor C'
  let Rf : ℝ → RDivisor Y := fun t => (Θ t)⁺ + pAexc + (η : ℝ) • Divisor.toRDivisor F - pA
  let Φf : ℝ → RDivisor Y := fun t => Cd + Rf t
  let Nf : ℝ → RDivisor Y := fun t => (t + 1) • Nσ + (Θ t)⁻ + pAexc
  let Γf : ℝ → RDivisor Y := fun t => Φf t - Φf t ⊓ Nf t
  exact ⟨Y, hLN, hNY, hCY, π, hYv, hdom, ⟨{
    m := m, one_le_m := hm1, choose_lt_h0 := hmh, x := x, isClosed_x := hxc,
    x_notMem_supp := hxA, sigma_eq_zero := hxσ, H := H, H_nonneg := hH0,
    rLinearlyEquivalent_H := hHlin, lt_multiplicityAt_H := hHmult,
    isBirationalMorphism := hbir, isLogResolution := hlog, isGrothendieckProjective := hπproj,
    isGrothendieckProjective_comp := hYproj, σ := σ, formDivisor_σ := rfl,
    KY := divisorOfForm (pullbackRationalPluriForms sX π (σ.toPluriForms sX)), KY_eq := rfl,
    F' := F, isCartier_F' := hFc, F'_nonneg := hF0,
    isExceptionalPrimeDivisor_of_coeff_F' := hFexc, isRelativelyAmpleCartier_neg_F' := hFamp,
    S := S, coeff_S := hS01, coeff_S_eq_one_iff := hSiff, isSNCDivisor_S := hSsnc,
    Θ := Θ, isCrepantBoundaryWith_Θ := fun t _ => hΘ t,
    pullbackKΔ := pK, isRCartierPullback_pullbackKΔ := hpK,
    Nσ := Nσ, isSigmaNegativePart_Nσ := hNσ,
    ε := ε, ε_pos := hεpos, ε_lt_m := hεm, lt_one_sub_mul_multiplicityAt_H := hεmult,
    pullbackA' := pA, isRCartierPullback_pullbackA' := hRPA ε,
    pullbackA'Exc := pAexc, pullbackA'Exc_eq := rfl,
    coeff_posPart_Θ_zero_add_lt_one := hcoeff5,
    η := η, η_pos := hηpos, isRelativelyAmple_sub := hη_amp,
    coeff_posPart_Θ_zero_add_add_lt_one := hcoeff6,
    c := c, two_le_c := hc2, C' := C', coeff_C' := hC'01, C := Cd, C_eq := rfl,
    isRelativelyAmple_C := hCamp, qLinearlyEquivalent_C := hA₀R ▸ hCq,
    coeff_C'_eq_zero_of_coeff_S := hCS, coeff_C'_eq_zero_of_sigma_pos := fun Q hQ => hCP Q hQ,
    isSNCDivisor_C'_add_S := hCsnc,
    R := Rf, R_eq := fun _ => rfl, Φ := Φf, Φ_eq := fun _ => rfl,
    N := Nf, N_eq := fun _ => rfl, Γ := Γf, Γ_eq := fun _ => rfl }⟩⟩

end MMP.BCHM
