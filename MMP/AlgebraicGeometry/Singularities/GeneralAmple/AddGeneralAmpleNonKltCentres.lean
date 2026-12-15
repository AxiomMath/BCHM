module
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CrepantPullbackInvariance
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SncLcPlace
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.MultiplicityAvoidingCentre
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackStrictTransform
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback

/-!
# Adding general ample divisors keeps the non-klt centres

Let `π : X ⟶ U` be a morphism from a normal variety `X` and `(X, Θ)` an lc pair. Let `(f, Σ, G)`
be a triple on `X`: a reduced divisor `G` on `X` with `Supp Θ ⊆ G`, a log resolution
`f : Y ⟶ X` of `(X, G)`, and a reduced snc divisor `Σ` on `Y` containing every `f`-exceptional
prime divisor and `f⁻¹_* G`. Let `A_1, …, A_l` be a general family of ample `ℚ`-divisors over `U`
with respect to `(f, Σ, G)`. For real numbers `0 ≤ s_i ≤ 1`, the pair `(X, Θ + ∑ s_i A_i)` has
exactly the same non-klt centres as `(X, Θ)`.

Write `A_i = H_i / k_i` with `H_i` an effective divisor and `k_i ≥ 2` an integer, and let `Γ` be
the crepant pull-back of `Θ` to `Y`. The crepant pull-back of `Θ_s = Θ + ∑ s_i A_i` to `Y` is
`Γ_s = Γ + ∑ (s_i / k_i) f^* H_i`, supported on the snc divisor `Σ + ∑ f^* H_i`, with coefficient
`s_i / k_i ≤ 1/2` along the components of `f^* H_i`. A divisor of non-positive log discrepancy for
`Θ_s` has a centre on `Y` lying on no component of the `f^* H_i`, so its log discrepancy for `Θ`
is the same; hence every non-klt centre of `(X, Θ_s)` is one of `(X, Θ)`. Conversely, every
non-klt centre of `(X, Θ)` is one of `(X, Θ_s)`, since discrepancies are monotone in the boundary.

## Main results

* `IsGeneralAmpleFamily.isNonKltCentre_add_sum_smul_iff`: for `0 ≤ s_i ≤ 1`, a subset `W` of `X`
  is a non-klt centre of `(X, Θ + ∑ s_i A_i)` if and only if it is one of `(X, Θ)`.

## Implementation notes

The family is general with respect to a family of triples `T j`, `j ∈ J`, and
`isNonKltCentre_add_sum_smul_iff` concerns one of them, `T j`; a family general with respect to a
single triple is the case `J = Unit`. The condition `Supp Θ ⊆ G` is stated on components: every
prime divisor with nonzero coefficient in `Θ` is a component of `G`. This is equivalent, since a
prime divisor contained in the support of `G` is one of its components.

The morphism `π` enters only through the relative ampleness of the `H_i`, which plays no role in
the comparison of non-klt centres; so neither the properness of `π` nor the normality of `U` is
assumed. The lc pair `(X, Θ)` is `Flips.IsLogCanonical` for some canonical divisor `K` of `X` and
some dimension parameter `n`; the non-klt centres do not depend on these choices. The base field is
any perfect field; [BCHM] works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

private theorem isSeparated_toTerminal_pair (hX : IsNormalVariety k sX) {Y : Scheme.{u}}
    (f : Y ⟶ X) (hY : IsNormalVariety k (f ≫ sX)) :
    IsSeparated (X ↘ ⊤_ Scheme) ∧ IsSeparated (Y ↘ ⊤_ Scheme) := by
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  constructor
  · rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  · rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance

/-- A prime divisor `E` of `Y` that is not exceptional over `X` is the strict transform of a prime
divisor `P` of `X`: the coefficient of `f⁻¹_* D` along `E` is that of `D` along `P`. -/
private theorem exists_strictTransform_of_not_isExceptional (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
        some E ∧
      ∀ {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R X),
        birationalInverseTransform f hf D E = D P := by
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  obtain ⟨_, _⟩ := isSeparated_toTerminal_pair hX f hY
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
  refine ⟨P, transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP,
    fun {R} _ D => ?_⟩
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP)
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D

/-- The coefficient of the crepant pull-back at a non-exceptional prime divisor is the coefficient
of the boundary along its image. -/
private theorem coeff_sub_eq_of_not_isExceptional [PerfectField k] (hX : IsNormalVariety k sX)
    {n : ℕ} {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {D : RDivisor X}
    (hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D))
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {G : RDivisor Y}
    (hG : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + D) G)
    {E : Mori.PrimeDivisor Y} {P : Mori.PrimeDivisor X}
    (hP : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
      some E) (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    G.coeff E - ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E : ℝ) = D.coeff P := by
  classical
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  obtain ⟨_, _⟩ := isSeparated_toTerminal_pair hX f hY
  have hQ : ∀ D' : RDivisor X, birationalInverseTransform f hf D' E = D' P := fun D' =>
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hP
      (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
        ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans
          (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP))) D'
  obtain ⟨Ex, a, G', hEx, hG', -, hform⟩ := discrepancy_formula hX D ω hω hK hKD f hY hf
  have hGG := IsRCartierPullback.eq f hG' hG
  have hPEx : E ∉ Ex := fun h => hE ((hEx E).mp h)
  have h := DFunLike.congr_fun hform E
  simp only [Finsupp.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.single_apply, Finset.sum_ite_eq', hPEx, if_false, add_zero, hGG, hQ] at h
  rw [DivisorWithCoeffs.coeff_apply]
  change G E - ((divisorOfForm (pullbackRationalPluriForms sX f ω)) E : ℝ) = D P
  change ((divisorOfForm (pullbackRationalPluriForms sX f ω)) E : ℝ) + D P = G E at h
  linarith

/-- For an lc pair, every coefficient of the crepant pull-back is at most `1`. -/
private theorem coeff_sub_le_one [PerfectField k] (hX : IsNormalVariety k sX) {n : ℕ}
    {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0) {Θ : RDivisor X}
    (hlc : IsLogCanonical sX n (divisorOfForm ω) Θ)
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {G : RDivisor Y}
    (hG : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ) G)
    (E : Mori.PrimeDivisor Y) :
    (G - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω))).coeff E ≤ 1 := by
  classical
  obtain ⟨-, hK, -, hall⟩ := id hlc
  obtain ⟨hKY, hpush⟩ :=
    isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback hX hω hK f hY hf
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hK.topologicalKrullDim_eq) hω
  set KY := divisorOfForm (pullbackRationalPluriForms sX f ω) with hKYdef
  set Γ := G - Divisor.toRDivisor KY with hΓdef
  have hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ)
      (Divisor.toRDivisor KY + Γ) := by
    rwa [hΓdef, add_sub_cancel]
  have hKDY : IsCartierCombination (Divisor.toRDivisor KY + Γ) := by
    obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hΓ
    refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [toRDivisor_eq_mapCoeffs]
  let ER : ProperDivisorOver k (f ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor k hY E, (inferInstance : IsProper (𝟙 Y))⟩
  have hER : ER.valuation = E.divisorialValuation := Valuation.ext fun φ => by
    change E.divisorialValuation (functionFieldMap (𝟙 Y) φ) = _
    rw [functionFieldMap_id_apply]
  have h1 := isDiscrepancy_divisorialValuation hY _ hσ0 hKY hKDY E
  rw [← hER] at h1
  have h2 := (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq f hf hX hK hKY
    hpush hΓ h1.2.2.1 _).mpr h1
  have h3 := hall _ h2.2.2.1 _ h2
  linarith

end Aux

section Pullback

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
  [IsNormal Y] {f : Y ⟶ X}

private theorem isRCartierPullback_toRDivisor {H : Divisor X} {H' : Divisor Y}
    (hHc : H.IsCartier)
    (hpb : ∃ hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ H.supp,
      H.IsPullback f hB H') :
    IsRCartierPullback f (Divisor.toRDivisor H) (Divisor.toRDivisor H') :=
  ⟨1, fun _ => 1, fun _ => H, fun _ => H', fun _ => hHc, by simp, fun _ => hpb, by simp⟩

private theorem coeff_nonneg_of_isEffective_isPullback {H : Divisor X} {H' : Divisor Y}
    (hHe : H.IsEffective) (hHc : H.IsCartier)
    (hpb : ∃ hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ H.supp,
      H.IsPullback f hB H')
    (P : Mori.PrimeDivisor Y) : 0 ≤ H'.coeff P := by
  obtain ⟨hB, hp⟩ := hpb
  exact MMP.Fourfold.coeff_nonneg_of_isPullback_of_isEffectiveOn (V := ⊤) hHc
    (fun P _ => hHe P) hp P (by simpa using P.support_nonempty)

private theorem coeff_add_sum_smul_toRDivisor {ι : Type*} [Fintype ι] (Γ : RDivisor Y)
    (c : ι → ℝ) (H : ι → Divisor Y) (P : Mori.PrimeDivisor Y) :
    (Γ + ∑ i, c i • Divisor.toRDivisor (H i)).coeff P =
      Γ.coeff P + ∑ i, c i * ((H i).coeff P : ℝ) := by
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.add_apply, Finsupp.finset_sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  rfl

private theorem coeff_sub_toRDivisor (G : RDivisor Y) (K : Divisor Y) (P : Mori.PrimeDivisor Y) :
    (G - Divisor.toRDivisor K).coeff P = G.coeff P - (K.coeff P : ℝ) := by
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply]
  rfl

private theorem coeff_sum_add_divisor {ι : Type*} [Fintype ι] (H : ι → Divisor Y) (S : Divisor Y)
    (P : Mori.PrimeDivisor Y) :
    ((∑ i, H i) + S).coeff P = ∑ i, (H i).coeff P + S.coeff P := by
  simp [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]

private theorem sum_coeff_add_eq_one_of_ne_zero {ι : Type*} [Fintype ι] {H' : ι → Divisor Y}
    {Sg : Divisor Y} (hH'nn : ∀ i P, 0 ≤ (H' i).coeff P)
    (hSg : ∀ P, Sg.coeff P = 0 ∨ Sg.coeff P = 1)
    (hsnc : ∀ P, ((∑ i, H' i) + Sg).coeff P = 0 ∨ ((∑ i, H' i) + Sg).coeff P = 1)
    {P : Mori.PrimeDivisor Y} {i : ι} (hi : (H' i).coeff P ≠ 0) :
    ∑ j, (H' j).coeff P + Sg.coeff P = 1 := by
  have h1 : 0 < (H' i).coeff P := lt_of_le_of_ne (hH'nn i P) (Ne.symm hi)
  have h2 : (H' i).coeff P ≤ ∑ j, (H' j).coeff P :=
    Finset.single_le_sum (fun j _ => hH'nn j P) (Finset.mem_univ i)
  have h3 := hSg P
  have h4 := hsnc P
  rw [coeff_sum_add_divisor] at h4
  omega

private theorem sum_mul_coeff_le_half_of_sum_le_one {ι : Type*} [Fintype ι] {c : ι → ℝ}
    (hc1 : ∀ i, c i ≤ 1 / 2) {H' : ι → Divisor Y} (hH'nn : ∀ i P, 0 ≤ (H' i).coeff P)
    {P : Mori.PrimeDivisor Y} (hle : ∑ j, (H' j).coeff P ≤ 1) :
    ∑ j, c j * ((H' j).coeff P : ℝ) ≤ 1 / 2 := by
  have hle' : ((∑ j, (H' j).coeff P : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hle
  calc ∑ j, c j * ((H' j).coeff P : ℝ) ≤ ∑ j, (1 / 2) * ((H' j).coeff P : ℝ) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_right (hc1 j) (by exact_mod_cast hH'nn j P)
    _ = (1 / 2) * ((∑ j, (H' j).coeff P : ℤ) : ℝ) := by
        push_cast
        rw [Finset.mul_sum]
    _ ≤ 1 / 2 := by linarith

private theorem coeff_bounds_add_sum_smul {ι : Type*} [Fintype ι] {c : ι → ℝ}
    {H' : ι → Divisor Y} {Sg : Divisor Y} {Γ : RDivisor Y} (hΓ1 : ∀ P, Γ.coeff P ≤ 1)
    (hcase1 : ∀ P, Γ.coeff P ≠ 0 → (∀ i, (H' i).coeff P = 0) → Sg.coeff P = 1)
    (hcase2 : ∀ P, (∃ i, (H' i).coeff P ≠ 0) → Γ.coeff P = 0)
    (hc1 : ∀ i, c i ≤ 1 / 2) (hH'nn : ∀ i P, 0 ≤ (H' i).coeff P)
    (hSg : ∀ P, Sg.coeff P = 0 ∨ Sg.coeff P = 1)
    (hsnc : ∀ P, ((∑ i, H' i) + Sg).coeff P = 0 ∨ ((∑ i, H' i) + Sg).coeff P = 1) :
    (∀ P ∈ ((∑ i, H' i) + Sg).support,
      (Γ + ∑ i, c i • Divisor.toRDivisor (H' i)).coeff P ≤ 1) ∧
    (∀ P, (Γ + ∑ i, c i • Divisor.toRDivisor (H' i)).coeff P ≠ 0 →
      P ∈ ((∑ i, H' i) + Sg).support) ∧
    ∀ P, (∃ i, (H' i).coeff P ≠ 0) → P ∈ ((∑ i, H' i) + Sg).support ∧
      (Γ + ∑ i, c i • Divisor.toRDivisor (H' i)).coeff P ≤ 1 / 2 := by
  have hSg0 : ∀ P, 0 ≤ Sg.coeff P := fun P => by
    rcases hSg P with h | h <;> omega
  have hmem : ∀ P i, (H' i).coeff P ≠ 0 → P ∈ ((∑ i, H' i) + Sg).support := fun P i hi => by
    rw [Finsupp.mem_support_iff]
    change ((∑ i, H' i) + Sg).coeff P ≠ 0
    rw [coeff_sum_add_divisor, sum_coeff_add_eq_one_of_ne_zero hH'nn hSg hsnc hi]
    exact one_ne_zero
  have hle : ∀ P, (∃ i, (H' i).coeff P ≠ 0) →
      (Γ + ∑ i, c i • Divisor.toRDivisor (H' i)).coeff P ≤ 1 / 2 := by
    rintro P ⟨i, hi⟩
    have hs := sum_coeff_add_eq_one_of_ne_zero hH'nn hSg hsnc hi
    have h3 := hSg0 P
    rw [coeff_add_sum_smul_toRDivisor, hcase2 P ⟨i, hi⟩, zero_add]
    exact sum_mul_coeff_le_half_of_sum_le_one hc1 hH'nn (by omega)
  refine ⟨fun P _ => ?_, fun P hP => ?_, fun P ⟨i, hi⟩ => ⟨hmem P i hi, hle P ⟨i, hi⟩⟩⟩
  · by_cases h : ∃ i, (H' i).coeff P ≠ 0
    · linarith [hle P h]
    · push Not at h
      rw [coeff_add_sum_smul_toRDivisor]
      simp only [h, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
      exact hΓ1 P
  · by_cases h : ∃ i, (H' i).coeff P ≠ 0
    · obtain ⟨i, hi⟩ := h
      exact hmem P i hi
    · push Not at h
      have hΓne : Γ.coeff P ≠ 0 := by
        rw [coeff_add_sum_smul_toRDivisor] at hP
        simpa [h] using hP
      rw [Finsupp.mem_support_iff]
      change ((∑ i, H' i) + Sg).coeff P ≠ 0
      rw [coeff_sum_add_divisor, hcase1 P hΓne h]
      simp [h]

/-- The pull-back of `∑ c_i H_i` is `∑ c_i H'_i`, for the pull-backs `H'_i` of Cartier divisors
`H_i`. -/
private theorem isRCartierPullback_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {Hx : ι → Divisor X} {H' : ι → Divisor Y} (hHc : ∀ i, (Hx i).IsCartier)
    (hpb : ∀ i, ∃ hB : ∀ Z : irreducibleComponents Y,
      f (componentGenericPoint Y Z) ∉ (Hx i).supp, (Hx i).IsPullback f hB (H' i)) :
    IsRCartierPullback f (∑ i ∈ s, c i • Divisor.toRDivisor (Hx i))
      (∑ i ∈ s, c i • Divisor.toRDivisor (H' i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MMP.Fourfold.isRCartierPullback_zero f
  | insert i s hi ih =>
    have := (isRCartierPullback_toRDivisor (hHc i) (hpb i)).smul_add_smul ih (c i) 1
    simpa [Finset.sum_insert hi] using this

end Pullback

section Core

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

private theorem coeff_cases_of_isRCartierPullback (hX : IsNormalVariety k sX) {n : ℕ}
    {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0) {Θ : RDivisor X}
    (hlc : IsLogCanonical sX n (divisorOfForm ω) Θ)
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {G : RDivisor Y}
    (hG : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ) G)
    {ι : Type*} {Hx : ι → Divisor X} (hHc : ∀ i, (Hx i).IsCartier) {H' : ι → Divisor Y}
    (hpb : ∀ i, ∃ hB : ∀ Z : irreducibleComponents Y,
      f (componentGenericPoint Y Z) ∉ (Hx i).supp, (Hx i).IsPullback f hB (H' i))
    (Gd : Divisor X) {Sg : Divisor Y}
    (hΘG : ∀ P, Θ.coeff P ≠ 0 → Gd.coeff P ≠ 0)
    (hHG : ∀ i P, (Hx i).coeff P ≠ 0 → Gd.coeff P = 0)
    (hSgexc : ∀ P, IsExceptionalPrimeDivisor sX f P → Sg.coeff P = 1)
    (hSgst : ∀ P, (birationalInverseTransform f hf Gd).coeff P ≠ 0 → Sg.coeff P = 1)
    (hnexc : ∀ i P, (H' i).coeff P ≠ 0 → ¬ IsExceptionalPrimeDivisor sX f P) :
    (∀ P, (G - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω))).coeff P
        ≠ 0 → (∀ i, (H' i).coeff P = 0) → Sg.coeff P = 1) ∧
    ∀ P, (∃ i, (H' i).coeff P ≠ 0) →
      (G - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω))).coeff P = 0 := by
  classical
  obtain ⟨-, hK, hKΘ, -⟩ := id hlc
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hstr : ∀ P, ¬ IsExceptionalPrimeDivisor sX f P → ∃ P₀ : Mori.PrimeDivisor X,
      (G - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω))).coeff P =
        Θ.coeff P₀ ∧
      (∀ i, ((H' i).coeff P : ℝ) = ((Hx i).coeff P₀ : ℝ)) ∧
      (birationalInverseTransform f hf Gd).coeff P = Gd.coeff P₀ := by
    intro P hP
    obtain ⟨P₀, hP₀, hQ⟩ := exists_strictTransform_of_not_isExceptional hX hn f hY hf hP
    refine ⟨P₀, ?_, fun i => ?_, ?_⟩
    · rw [coeff_sub_toRDivisor]
      exact coeff_sub_eq_of_not_isExceptional hX hω hK hKΘ f hY hf hG hP₀ hP
    · have := (isRCartierPullback_toRDivisor (hHc i) (hpb i)
        ).coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hf hP₀
      simpa [Divisor.coeff_toRDivisor] using this
    · exact hQ Gd
  refine ⟨fun P hne _ => ?_, ?_⟩
  · by_cases hP : IsExceptionalPrimeDivisor sX f P
    · exact hSgexc P hP
    · obtain ⟨P₀, h1, -, h3⟩ := hstr P hP
      exact hSgst P (by rw [h3]; exact hΘG P₀ (by rwa [h1] at hne))
  · rintro P ⟨i, hi⟩
    obtain ⟨P₀, h1, h2, -⟩ := hstr P (hnexc i P hi)
    rw [h1]
    by_contra hne
    refine hΘG P₀ hne (hHG i P₀ fun h0 => hi ?_)
    have := h2 i
    rw [h0] at this
    exact_mod_cast this

private theorem isLogDiscrepancy_of_isRCartierPullback_add_sum
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Θ : RDivisor X}
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (hsm : IsSmoothScheme (f ≫ sX))
    {ι : Type*} [Fintype ι] (c : ι → ℝ) {Hx : ι → Divisor X} {H' : ι → Divisor Y}
    {Sg : Divisor Y} (hsnc : IsSNCDivisor (f ≫ sX) ((∑ i, H' i) + Sg)) {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    (hΓs : IsRCartierPullback f
      (Divisor.toRDivisor (divisorOfForm ω) + (Θ + ∑ i, c i • Divisor.toRDivisor (Hx i)))
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) +
        (Γ + ∑ i, c i • Divisor.toRDivisor (H' i))))
    (hBS : ∀ P, (Γ + ∑ i, c i • Divisor.toRDivisor (H' i)).coeff P ≠ 0 →
      P ∈ ((∑ i, H' i) + Sg).support)
    (hB1 : ∀ P ∈ ((∑ i, H' i) + Sg).support,
      (Γ + ∑ i, c i • Divisor.toRDivisor (H' i)).coeff P ≤ 1)
    (hpos : ∀ P, (∃ i, (H' i).coeff P ≠ 0) → P ∈ ((∑ i, H' i) + Sg).support ∧
      (Γ + ∑ i, c i • Divisor.toRDivisor (H' i)).coeff P ≤ 1 / 2)
    (F : ProperDivisorOver k sX) {b : ℝ}
    (hb : IsLogDiscrepancy sX n (divisorOfForm ω) (Θ + ∑ i, c i • Divisor.toRDivisor (Hx i))
      F.valuation b) (hb0 : b ≤ 0) :
    IsLogDiscrepancy sX n (divisorOfForm ω) Θ F.valuation b := by
  classical
  obtain ⟨hKY, hpush⟩ :=
    isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback hX hω hK f hY hf
  set KY := divisorOfForm (pullbackRationalPluriForms sX f ω) with hKYdef
  set Γs := Γ + ∑ i, c i • Divisor.toRDivisor (H' i) with hΓsdef
  have hΓsc : ∀ P, Γs.coeff P = Γ.coeff P + ∑ i, c i * ((H' i).coeff P : ℝ) :=
    coeff_add_sum_smul_toRDivisor Γ c H'
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨D₁, hD₁, -⟩ :=
    ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hX.1 f hY.1 hf F
  have hD₁c : HasNonemptyCenter k (f ≫ sX) D₁.valuation := D₁.hasNonemptyCenter
  have haY : IsDiscrepancy (f ≫ sX) n KY Γs D₁.valuation a :=
    (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq f hf hX hK hKY hpush hΓs
      hD₁c a).mp (by rw [hD₁]; exact ha)
  have hbY : IsLogDiscrepancy (f ≫ sX) n KY Γs D₁.valuation (1 + a) := ⟨a, haY, rfl⟩
  have hone : ∀ P ∈ ((∑ i, H' i) + Sg).support, (D₁.center : Set Y) ⊆ P.support →
      Γs.coeff P = 1 := fun P hP hZ =>
    coeff_eq_one_of_isLogDiscrepancy_nonpos (f ≫ sX) hY.1 hsm hsnc hBS hB1 D₁ hbY hb0 hP hZ
  have hN : ∀ P : Mori.PrimeDivisor Y, (D₁.center : Set Y) ⊆ P.support →
      (Γ - Γs).coeff P = 0 := by
    intro P hZ
    have hall0 : ∀ i, (H' i).coeff P = 0 := by
      by_contra hne
      push Not at hne
      obtain ⟨i, hi⟩ := hne
      have h1 := hone P (hpos P ⟨i, hi⟩).1 hZ
      linarith [(hpos P ⟨i, hi⟩).2]
    have : (Γ - Γs).coeff P = Γ.coeff P - Γs.coeff P := by
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply]
    rw [this, hΓsc]
    simp [hall0]
  obtain ⟨m, r, L, hμ⟩ :=
    exists_isMultiplicityAlong_zero_of_coeff_eq_zero (f ≫ sX) hY.1 hsm hD₁c D₁ rfl hN
  have hΓa : IsDiscrepancy (f ≫ sX) n KY Γ D₁.valuation (a - 0) :=
    IsDiscrepancy.sub_of_isMultiplicityAlong haY hμ
  have hXa := (isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq f hf hX hK hKY
    hpush hΓ hD₁c (a - 0)).mpr hΓa
  rw [hD₁] at hXa
  exact ⟨a - 0, hXa, by ring⟩

/-- **Log discrepancies for `Θ + ∑ c_i H_i` and for `Θ`.** In the situation of a general family
of ample divisors on a log resolution `f : Y ⟶ X`, a divisor over `X` of non-positive log
discrepancy for `Θ + ∑ c_i H_i` has the same log discrepancy for `Θ`. -/
private theorem isLogDiscrepancy_of_isLogDiscrepancy_add_sum
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0)
    {Θ : RDivisor X} (hlc : IsLogCanonical sX n (divisorOfForm ω) Θ)
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (hsm : IsSmoothScheme (f ≫ sX))
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc1 : ∀ i, c i ≤ 1 / 2)
    {Hx : ι → Divisor X} (hHe : ∀ i, (Hx i).IsEffective) (hHc : ∀ i, (Hx i).IsCartier)
    {H' : ι → Divisor Y}
    (hpb : ∀ i, ∃ hB : ∀ Z : irreducibleComponents Y,
      f (componentGenericPoint Y Z) ∉ (Hx i).supp, (Hx i).IsPullback f hB (H' i))
    (Gd : Divisor X) {Sg : Divisor Y}
    (hΘG : ∀ P, Θ.coeff P ≠ 0 → Gd.coeff P ≠ 0)
    (hHG : ∀ i P, (Hx i).coeff P ≠ 0 → Gd.coeff P = 0)
    (hSgexc : ∀ P, IsExceptionalPrimeDivisor sX f P → Sg.coeff P = 1)
    (hSgst : ∀ P, (birationalInverseTransform f hf Gd).coeff P ≠ 0 → Sg.coeff P = 1)
    (hSg : ∀ P, Sg.coeff P = 0 ∨ Sg.coeff P = 1)
    (hnexc : ∀ i P, (H' i).coeff P ≠ 0 → ¬ IsExceptionalPrimeDivisor sX f P)
    (hsnc : IsSNCDivisor (f ≫ sX) ((∑ i, H' i) + Sg))
    (F : ProperDivisorOver k sX) {b : ℝ}
    (hb : IsLogDiscrepancy sX n (divisorOfForm ω)
      (Θ + ∑ i, c i • Divisor.toRDivisor (Hx i)) F.valuation b) (hb0 : b ≤ 0) :
    IsLogDiscrepancy sX n (divisorOfForm ω) Θ F.valuation b := by
  classical
  obtain ⟨-, hK, hKΘ, -⟩ := id hlc
  set KY := divisorOfForm (pullbackRationalPluriForms sX f ω) with hKYdef
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback f hKΘ
  set Γ := G - Divisor.toRDivisor KY with hΓdef
  have hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ)
      (Divisor.toRDivisor KY + Γ) := by
    rwa [hΓdef, add_sub_cancel]
  have hsum : IsRCartierPullback f (∑ i, c i • Divisor.toRDivisor (Hx i))
      (∑ i, c i • Divisor.toRDivisor (H' i)) :=
    isRCartierPullback_sum_smul Finset.univ c hHc hpb
  set Γs := Γ + ∑ i, c i • Divisor.toRDivisor (H' i) with hΓsdef
  have hΓs : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) +
      (Θ + ∑ i, c i • Divisor.toRDivisor (Hx i))) (Divisor.toRDivisor KY + Γs) := by
    have := hΓ.smul_add_smul hsum 1 1
    simp only [one_smul] at this
    convert this using 1
    · abel
    · rw [hΓsdef, hΓdef]; abel
  obtain ⟨hcase1, hcase2⟩ := coeff_cases_of_isRCartierPullback hX hω hlc f hY hf hG hHc hpb Gd
    hΘG hHG hSgexc hSgst hnexc
  obtain ⟨hB1, hBS, hpos⟩ := coeff_bounds_add_sum_smul
    (coeff_sub_le_one hX hω hlc f hY hf hG) hcase1 hcase2 hc1
    (fun i P => coeff_nonneg_of_isEffective_isPullback (hHe i) (hHc i) (hpb i) P) hSg hsnc.1
  exact isLogDiscrepancy_of_isRCartierPullback_add_sum hX hω hK f hY hf hsm c hsnc hΓ hΓs hBS hB1
    hpos F hb hb0

/-- **The non-klt centres of `Θ + ∑ c_i H_i` and of `Θ`.** -/
private theorem isNonKltCentre_add_sum_iff
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0)
    {Θ : RDivisor X} (hlc : IsLogCanonical sX n (divisorOfForm ω) Θ)
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (hsm : IsSmoothScheme (f ≫ sX))
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1 / 2)
    {Hx : ι → Divisor X} (hHe : ∀ i, (Hx i).IsEffective) (hHc : ∀ i, (Hx i).IsCartier)
    {H' : ι → Divisor Y}
    (hpb : ∀ i, ∃ hB : ∀ Z : irreducibleComponents Y,
      f (componentGenericPoint Y Z) ∉ (Hx i).supp, (Hx i).IsPullback f hB (H' i))
    (Gd : Divisor X) {Sg : Divisor Y}
    (hΘG : ∀ P, Θ.coeff P ≠ 0 → Gd.coeff P ≠ 0)
    (hHG : ∀ i P, (Hx i).coeff P ≠ 0 → Gd.coeff P = 0)
    (hSgexc : ∀ P, IsExceptionalPrimeDivisor sX f P → Sg.coeff P = 1)
    (hSgst : ∀ P, (birationalInverseTransform f hf Gd).coeff P ≠ 0 → Sg.coeff P = 1)
    (hSg : ∀ P, Sg.coeff P = 0 ∨ Sg.coeff P = 1)
    (hnexc : ∀ i P, (H' i).coeff P ≠ 0 → ¬ IsExceptionalPrimeDivisor sX f P)
    (hsnc : IsSNCDivisor (f ≫ sX) ((∑ i, H' i) + Sg)) (W : Set X) :
    IsNonKltCentre sX (Θ + ∑ i, c i • Divisor.toRDivisor (Hx i)) W ↔ IsNonKltCentre sX Θ W := by
  classical
  obtain ⟨hlv, hK, hKΘ, -⟩ := id hlc
  have hsum : IsRCartierPullback f (∑ i, c i • Divisor.toRDivisor (Hx i))
      (∑ i, c i • Divisor.toRDivisor (H' i)) :=
    isRCartierPullback_sum_smul Finset.univ c hHc hpb
  have hKΘc : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) +
      (Θ + ∑ i, c i • Divisor.toRDivisor (Hx i))) := by
    obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback f hKΘ
    have := hG.smul_add_smul hsum 1 1
    simp only [one_smul] at this
    have h2 := IsRCartierPullback.isCartierCombination this
    rwa [add_assoc] at h2
  have hcoef := coeff_add_sum_smul_toRDivisor Θ c Hx
  have hnn : ∀ P, 0 ≤ ∑ i, c i * ((Hx i).coeff P : ℝ) := fun P =>
    Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) (by exact_mod_cast hHe i P)
  have hΘle : Θ ≤ Θ + ∑ i, c i • Divisor.toRDivisor (Hx i) := by
    refine Finsupp.le_def.mpr fun P => ?_
    have h1 := hcoef P
    have h2 := hnn P
    change Θ.coeff P ≤ (Θ + ∑ i, c i • Divisor.toRDivisor (Hx i)).coeff P
    linarith
  have hpairΘ : IsLogPair sX Θ :=
    ⟨hX, fun P => (hlv.isBoundary P).1, ⟨n, divisorOfForm ω, hK, hKΘ⟩⟩
  have hpairΘc : IsLogPair sX (Θ + ∑ i, c i • Divisor.toRDivisor (Hx i)) :=
    ⟨hX, fun P => by
      have h1 := hcoef P
      have h2 := hnn P
      have h3 := (hlv.isBoundary P).1
      change 0 ≤ (Θ + ∑ i, c i • Divisor.toRDivisor (Hx i)).coeff P
      linarith, ⟨n, divisorOfForm ω, hK, hKΘc⟩⟩
  constructor
  · rintro ⟨-, F, n', K', b, hF, hb, hb0⟩
    refine ⟨hpairΘ, F, n, divisorOfForm ω, b, hF, ?_, hb0⟩
    have hb1 := hb.of_isCanonicalDivisor hK hKΘc
    exact isLogDiscrepancy_of_isLogDiscrepancy_add_sum hX hω hlc f hY hf hsm c hc1 hHe hHc
      hpb Gd hΘG hHG hSgexc hSgst hSg hnexc hsnc F hb1 hb0
  · rintro ⟨-, F, n', K', b, hF, hb, hb0⟩
    obtain ⟨a, ha, rfl⟩ := hb.of_isCanonicalDivisor hK hKΘ
    obtain ⟨a', ha'⟩ := F.exists_isDiscrepancy hX hω hK hKΘc
    have hle : a' ≤ a := IsDiscrepancy.le_of_le ha' ha hΘle
    exact ⟨hpairΘc, F, n, divisorOfForm ω, 1 + a', hF, ⟨a', ha', rfl⟩, by linarith⟩

end Core

/-- **Adding general ample divisors keeps the non-klt centres.** Let `(X, Θ)` be an lc pair over
a perfect field, `T j = (f, Σ, G)` a triple on `X` with `Supp Θ ⊆ G`, and `A_i` a general family
of ample `ℚ`-divisors over `U` with respect to a family of triples containing `T j`. For
`0 ≤ s_i ≤ 1`, the non-klt centres of `(X, Θ + ∑ s_i A_i)` are exactly those of `(X, Θ)`. -/
@[mmp "lem_bcv_general_ample_lc_centres"]
public theorem IsGeneralAmpleFamily.isNonKltCentre_add_sum_smul_iff {k : Type u} [Field k]
    [PerfectField k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ U} {J : Type*} {T : J → LogResolutionTriple sX} {ι : Type*} [Fintype ι]
    {A : ι → QDivisor X} (hA : IsGeneralAmpleFamily sX π T A) {n : ℕ} {K : Divisor X}
    {Θ : RDivisor X} (hlc : IsLogCanonical sX n K Θ) (j : J)
    (hΘG : ∀ P, Θ.coeff P ≠ 0 → (T j).G.coeff P ≠ 0)
    {s : ι → ℝ} (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) (W : Set X) :
    IsNonKltCentre sX (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)) W ↔ IsNonKltCentre sX Θ W := by
  classical
  obtain ⟨hlv, hK, hKΘ, -⟩ := id hlc
  have hX : IsNormalVariety k sX := hlv.isNormalVariety
  obtain ⟨ω, hω0, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : K = divisorOfForm ω := Finsupp.ext fun P => (hωK P).symm
  subst hKω
  obtain ⟨nn, Hx, hk2, hHe, hHamp, hAH, hrest⟩ := hA
  obtain ⟨hHG, hrest'⟩ := hrest j
  obtain ⟨H', hpb, hnexc, hsnc⟩ := hrest'
  obtain ⟨-, hYvar, hsm, hfp, hf, Gg, -, -, -⟩ := (T j).isLogResolution
  haveI : IsProper (T j).f := hfp
  haveI : IsLocallyNoetherian (T j).Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hsm).1
  haveI : IsNormal (T j).Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme hsm).2
  haveI : IsIntegral (T j).Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType ((T j).f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : CompactSpace (T j).Y := by
    haveI := hYvar.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace ((T j).f ≫ sX)
  haveI : IsDominant (T j).f := hf.isDominant
  have hY : IsNormalVariety k ((T j).f ≫ sX) := ⟨hYvar, inferInstance⟩
  have hAR : ∀ i, QDivisor.toRDivisor (A i) = ((nn i : ℝ)⁻¹) • Divisor.toRDivisor (Hx i) :=
    fun i => by
      rw [hAH i]
      refine DivisorWithCoeffs.ext' fun P => ?_
      simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, smul_eq_mul,
        Divisor.coeff_toQDivisor, Divisor.coeff_toRDivisor]
      push_cast
      ring
  have hrw : Θ + ∑ i, s i • QDivisor.toRDivisor (A i) =
      Θ + ∑ i, (s i * (nn i : ℝ)⁻¹) • Divisor.toRDivisor (Hx i) := by
    simp only [hAR, smul_smul]
  rw [hrw]
  have hinv : ∀ i, (nn i : ℝ)⁻¹ ≤ 1 / 2 := fun i => by
    have h2 : (2 : ℝ) ≤ nn i := by exact_mod_cast hk2 i
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2
  exact isNonKltCentre_add_sum_iff hX hω0 hlc (T j).f hY hf hsm (fun i => s i * (nn i : ℝ)⁻¹)
    (fun i => mul_nonneg (hs i).1 (by positivity))
    (fun i => (mul_le_mul_of_nonneg_right (hs i).2 (by positivity)).trans
      ((one_mul _).le.trans (hinv i)))
    hHe (fun i => (hHamp i).1) hpb (T j).G hΘG hHG (T j).coeff_sigma_eq_one_of_isExceptional
    ((T j).coeff_sigma_eq_one_of_birationalInverseTransform hf) (T j).isSNCDivisor_sigma.1 hnexc
    hsnc W

end MMP.BCHM
