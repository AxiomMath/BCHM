module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.Unbounded.Defs
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts

/-!
# A coefficient bound for unbounded data

Let `X` be a normal variety of dimension `n` over a field `𝕜`, with structure morphism `sX` and
canonical divisor `K`, let `A` be a `ℚ`-divisor and `B` an `ℝ`-divisor on `X`, let `k` be a natural
number and `L` an integral divisor on `X`, and let `π : Y ⟶ X` be a morphism. An unbounded datum
`D : UnboundedDatum sX n K A B k L π` makes `π` projective and birational, and determines for each
`t ∈ ℝ` `ℝ`-divisors `Φ_t` (`UnboundedDatum.Φ`) and `N_t` (`UnboundedDatum.N`) on `Y`, and
`Γ_t = Φ_t - Φ_t ⊓ N_t` (`UnboundedDatum.Γ`), where `⊓` is the coefficientwise minimum. If `A ≥ 0`,
every coefficient of `Γ_0` is smaller than `1`.

## Main results

* `UnboundedDatum.coeff_Γ_zero_lt_one`: if `A ≥ 0`, every coefficient of `Γ_0` is smaller than `1`.

## Implementation notes

The divisor `B` is not assumed effective; only `A ≥ 0` is used.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {𝕜 : Type u} [Field 𝕜] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of 𝕜)}
  [AlgebraicGeometry.IsVariety 𝕜 sX] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- The strict transform of `D` along a proper birational morphism has, along a prime divisor
`E` over `P`, the coefficient of `D` along `P`. -/
private theorem coeff_birationalInverseTransform_of_map_eq {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : IsNormalVariety k sX) {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X)
    {f : Y ⟶ X} [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : Mori.PrimeDivisor Y) (P : Mori.PrimeDivisor X) (hEP : f E.genericPoint = P.genericPoint) :
    (birationalInverseTransform f hf D).coeff E = D.coeff P := by
  have htr := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hEP
  have huniq : ∀ Q' : Mori.PrimeDivisor X,
      RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) Q' = some E →
        Q' = P := by
    intro Q' h'
    obtain ⟨E', hE', -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hY hf Q'
    have h'' := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hE'
    rw [h'] at h''
    obtain rfl := Option.some.inj h''
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hE'.symm.trans hEP)
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq htr huniq D

/-- For an unbounded datum `D` with `A ≥ 0`, every coefficient of `D.Γ 0 = D.Φ 0 - D.Φ 0 ⊓ D.N 0`
is smaller than `1`. -/
@[mmp "lem_bnv_unbounded_start"]
public theorem UnboundedDatum.coeff_Γ_zero_lt_one {n : ℕ} {K : Divisor X} {A : QDivisor X}
    {B : RDivisor X} {k : ℕ} {L : Divisor X} {π : Y ⟶ X}
    [AlgebraicGeometry.IsVariety 𝕜 (π ≫ sX)] [IsDominant π]
    (D : UnboundedDatum sX n K A B k L π) (hA : 0 ≤ A) (P : Mori.PrimeDivisor Y) :
    (D.Γ 0).coeff P < 1 := by
  classical
  have hmpos : (0 : ℝ) < D.m := by exact_mod_cast D.one_le_m
  have hX : IsNormalVariety 𝕜 sX := ⟨inferInstance, inferInstance⟩
  have hY : IsNormalVariety 𝕜 (π ≫ sX) := ⟨inferInstance, inferInstance⟩
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (π ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsProper π := D.isGrothendieckProjective.isProper
  have hA'c : MMP.Fourfold.RDivisor.IsRCartier
      (((D.ε : ℝ) / D.m) • QDivisor.toRDivisor A) := by
    obtain ⟨m, r, L₁, L', hL, hD, hpb, hG⟩ := D.isRCartierPullback_pullbackA'
    exact ⟨m, r, L₁, hL, fun Γ => by rw [hD, MMP.Flips.coeff_sum_smul_toRDivisor]⟩
  have hA'0 : (0 : RDivisor X) ≤ ((D.ε : ℝ) / D.m) • QDivisor.toRDivisor A := by
    rw [Finsupp.le_def]
    intro Q
    have hQ : (0 : ℝ) ≤ (A Q : ℝ) := by exact_mod_cast hA Q
    have hε : (0 : ℝ) ≤ (D.ε : ℝ) / D.m := div_nonneg (by exact_mod_cast D.ε_pos.le) hmpos.le
    exact mul_nonneg hε hQ
  have hpA : 0 ≤ D.pullbackA' :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback π hA'c hA'0).2 _
      D.isRCartierPullback_pullbackA'
  have hpA' : 0 ≤ D.pullbackA' P := hpA P
  have hNσ : 0 ≤ D.Nσ P := D.isSigmaNegativePart_Nσ.nonneg P
  have hΘneg : 0 ≤ (D.Θ 0)⁻ P := negPart_nonneg (D.Θ 0) P
  have hΘpos : 0 ≤ (D.Θ 0)⁺ P := posPart_nonneg (D.Θ 0) P
  have hExc : 0 ≤ D.pullbackA'Exc P := by
    rw [D.pullbackA'Exc_eq]
    by_cases h : IsExceptionalPrimeDivisor sX π P
    · rw [Finsupp.filter_apply_pos _ _ h]; exact hpA'
    · rw [Finsupp.filter_apply_neg _ _ h]
  have hF'nn : (0 : ℝ) ≤ (D.F' P : ℝ) := by exact_mod_cast D.F'_nonneg P
  have hη : (0 : ℝ) < D.η := by exact_mod_cast D.η_pos
  have hF'G : (Divisor.toRDivisor D.F') P = ((D.F' P : ℤ) : ℝ) := rfl
  have hCP : D.C P = ((D.c : ℝ))⁻¹ * ((D.C' P : ℤ) : ℝ) := by
    rw [D.C_eq]; rfl
  have hcR : (2 : ℝ) ≤ D.c := by exact_mod_cast D.two_le_c
  have hkey : (D.Φ 0) P - (D.N 0) P =
      D.C P + (D.Θ 0)⁺ P + (D.η : ℝ) * (D.F' P : ℝ) - D.pullbackA' P - D.Nσ P - (D.Θ 0)⁻ P := by
    rw [D.Φ_eq, D.R_eq, D.N_eq]
    simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hF'G]
    ring
  have hlt : (D.Φ 0) P - (D.N 0) P < 1 := by
    rw [hkey]
    rcases D.coeff_C' P with h0 | h1
    · have hC0 : D.C P = 0 := by
        rw [hCP]; have : D.C' P = 0 := h0
        rw [this]; simp
      have h6 := D.coeff_posPart_Θ_zero_add_add_lt_one P
      change (((D.Θ 0)⁺ + D.pullbackA'Exc + (D.η : ℝ) • Divisor.toRDivisor D.F') P) < 1 at h6
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        hF'G] at h6
      rw [hC0]
      linarith
    · have hC1 : D.C P = ((D.c : ℝ))⁻¹ := by
        rw [hCP]; have : D.C' P = 1 := h1
        rw [this]; simp
      have hcle : ((D.c : ℝ))⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hcR
      have hS : D.S.coeff P ≠ 1 := fun hS => by
        have := D.coeff_C'_eq_zero_of_coeff_S P hS
        rw [this] at h1; exact zero_ne_one h1
      have hS' := (not_congr (D.coeff_S_eq_one_iff P)).mp hS
      rw [not_or, not_not] at hS'
      obtain ⟨hstr, hnex⟩ := hS'
      have hF'0 : D.F' P = 0 := by
        by_contra h
        exact hnex (D.isExceptionalPrimeDivisor_of_coeff_F' P h)
      have hn : topologicalKrullDim X = n := (D.isCrepantBoundaryWith_Θ 0
        ⟨le_rfl, hmpos.le⟩).1
      obtain ⟨P', hPeq, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn π hY
        D.isBirationalMorphism hnex
      have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX π hY.1
        D.isBirationalMorphism hPeq
      have e1 := IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY
        D.isBirationalMorphism (D.isCrepantBoundaryWith_Θ 0 ⟨le_rfl, hmpos.le⟩) hinv
      have e2 := coeff_birationalInverseTransform_of_map_eq hX
        (Divisor.toRDivisor (MMP.Intersection.reducedDivisor
          (QDivisor.toRDivisor A + B + D.H))) hY D.isBirationalMorphism P P' hPeq
      rw [e2] at hstr
      have hnotmem : P' ∉ (QDivisor.toRDivisor A + B + D.H).support := by
        intro hmem
        have h1' := MMP.Intersection.coeff_reducedDivisorOf
          (QDivisor.toRDivisor A + B + D.H).support P'
        have h2' : (((MMP.Intersection.reducedDivisorOf
            (QDivisor.toRDivisor A + B + D.H).support).coeff P' : ℤ) : ℝ) = 0 := hstr
        rw [h1', if_pos hmem] at h2'
        norm_num at h2'
      have hz : (QDivisor.toRDivisor A + B + D.H) P' = 0 := Finsupp.notMem_support_iff.mp hnotmem
      have hAc : (QDivisor.toRDivisor A) P' = (A P' : ℝ) := rfl
      have hz' : (A P' : ℝ) + B P' + D.H P' = 0 := by
        have := hz
        simp only [Finsupp.coe_add, Pi.add_apply] at this
        rw [hAc] at this
        exact this
      have e1' : (D.Θ 0) P = (A P' : ℝ) + B P' + D.H P' * 0 := by
        have h3 : DivisorWithCoeffs.coeff (((((D.m : ℝ) - 0) / D.m) • QDivisor.toRDivisor A + B +
            ((0 : ℝ) / D.m) • D.H)) P' = (A P' : ℝ) + B P' + D.H P' * 0 := by
          change ((((D.m : ℝ) - 0) / D.m) * (A P' : ℝ)) + B P' + ((0 : ℝ) / D.m) * D.H P' = _
          rw [sub_zero, div_self hmpos.ne', zero_div]
          ring
        exact e1.trans h3
      have hH0 : 0 ≤ D.H P' := D.H_nonneg P'
      have hΘle : (D.Θ 0) P ≤ 0 := by linarith
      have hpos0 : (D.Θ 0)⁺ P = 0 := by
        have h4 : (D.Θ 0)⁺ P ≤ 0 := by
          rw [posPart_def]
          simp only [Finsupp.sup_apply, Finsupp.coe_zero, Pi.zero_apply]
          exact max_le hΘle le_rfl
        exact le_antisymm h4 hΘpos
      rw [hC1, hpos0, hF'0]
      push_cast
      linarith
  rw [D.Γ_eq]
  change (D.Φ 0 - D.Φ 0 ⊓ D.N 0) P < 1
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.inf_apply]
  by_cases h : (D.Φ 0) P ≤ (D.N 0) P
  · rw [inf_eq_left.mpr h]; norm_num
  · rw [inf_eq_right.mpr (not_le.mp h).le]; exact hlt

end MMP.BCHM

end
