module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.Defs
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.StrictTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.NoncontractedStrictTransform
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Positive parts of crepant boundaries along a birational morphism

Let `f : Y ⟶ X` be a proper birational morphism of normal varieties over a field `k`, `σ` a
rational top form on `X`, `T` a prime divisor of `X` with strict transform `T'` on `Y`, and `Δ` an
`ℝ`-divisor on `X` such that `Δ - T` is supported on a finite set `S` of prime divisors not
containing `T`. Let `B` be an `ℝ`-divisor with `0 ≤ B ≤ Δ - T` whose coefficients along `S` are at
least `β > 0`, and let `Ω₀` and `Ω` be the crepant boundaries of `Δ` and of `T + B` along `f`
computed with `σ`, and write `Ω₀⁺` and `Ω⁺` for their positive parts. Let `F` be an effective
divisor on `Y` whose components are exactly the `f`-exceptional prime divisors, let `H` be a
reduced divisor on `Y` none of whose components is `f`-exceptional or the strict transform of `T`
or of an element of `S`, and let `t, a > 0`. Then
`a H ≤ Ω⁺ + t F + a H - T' ≤ Ω₀⁺ + t F + a H - T'`, the divisors `Ω⁺ + t F + a H - T'` and
`Ω₀⁺ + t F + a H - T'` have the same support, and the coefficients of `Ω⁺ + t F + a H - T'` along
its support are bounded below by the minimum of `β`, `a` and the coefficients of `t F` along the
`f`-exceptional prime divisors.

## Main results

* `MMP.Flips.IsCrepantBoundaryWith.smul_le_posPart_add_sub_single_le`: the inequalities
  `a H ≤ Ω⁺ + t F + a H - T' ≤ Ω₀⁺ + t F + a H - T'`, the equality of the supports of
  `Ω⁺ + t F + a H - T'` and `Ω₀⁺ + t F + a H - T'`, and the lower bound on the coefficients of
  `Ω⁺ + t F + a H - T'`.

## Implementation notes

The hypotheses that `Ω₀` and `Ω` are crepant boundaries include the `ℝ`-Cartier conditions on
`K_X + Δ` and `K_X + T + B`, so no separate Cartier hypotheses are needed. The
strict transform of a prime divisor is its image under the inverse of the birational morphism.

The coefficient bound is stated for every real number `b` with `b ≤ β`, `b ≤ a` and `b` at most
the coefficient of `t F` along every `f`-exceptional prime divisor; taking the largest such `b`
recovers the minimum, and a morphism without exceptional divisors needs no separate treatment.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

private theorem isSeparated_toTerminal_aux {Z : Scheme.{u}} (s : Z ⟶ Spec (.of k))
    [IsSeparated s] : IsSeparated (Z ↘ ⊤_ Scheme) := by
  rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- The strict transform of a prime divisor is not exceptional. -/
private theorem not_isExceptionalPrimeDivisor_of_transform_aux
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : Mori.PrimeDivisor X} {G : Mori.PrimeDivisor Y}
    (hP : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
      some G) :
    ¬ IsExceptionalPrimeDivisor sX f G := by
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  haveI := isSeparated_toTerminal_aux sX
  haveI := isSeparated_toTerminal_aux (f ≫ sX)
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hX hY
    hf G, map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP, P.coheight_genericPoint]
  decide

/-- Distinct prime divisors have distinct strict transforms. -/
private theorem eq_of_transform_eq_some_aux
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P P' : Mori.PrimeDivisor X} {G : Mori.PrimeDivisor Y}
    (hP : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
      some G)
    (hP' : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P' =
      some G) : P = P' := by
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  haveI := isSeparated_toTerminal_aux sX
  haveI := isSeparated_toTerminal_aux (f ≫ sX)
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP).symm.trans
      (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP'))

/-- A prime divisor that is not exceptional is the strict transform of a prime divisor. -/
private theorem exists_transform_eq_some_aux
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    (hn : topologicalKrullDim X = n) {G : Mori.PrimeDivisor Y}
    (hG : ¬ IsExceptionalPrimeDivisor sX f G) :
    ∃ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
        some G := by
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  haveI := isSeparated_toTerminal_aux sX
  haveI := isSeparated_toTerminal_aux (f ≫ sX)
  obtain ⟨P, hGP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hG
  exact ⟨P, transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hGP⟩

/-- Let `f : Y ⟶ X` be a proper birational morphism of normal varieties over `k`, `σ` a rational
top form on `X`, `T` a prime divisor of `X`, `S` a finite set of prime divisors of `X` with
`T ∉ S`, `Δ` an `ℝ`-divisor with `Δ - T` supported in `S`, `β > 0` and `0 ≤ B ≤ Δ - T` with
`B.coeff P ≥ β` for `P ∈ S`. Let `Ω₀` and `Ω` be the crepant boundaries of `Δ` and of `T + B`
along `f` computed with `σ`, `Ω₀⁺` and `Ω⁺` their positive parts, `T'` the strict transform of
`T`, `F ≥ 0` with components exactly the `f`-exceptional prime divisors, `t, a > 0`, and `H` a
reduced divisor none of whose components is `f`-exceptional or the strict transform of `T` or of
an element of `S`. Then
`a H ≤ Ω⁺ + t F + a H - T' ≤ Ω₀⁺ + t F + a H - T'`, the two divisors have the same support, and
every coefficient of `Ω⁺ + t F + a H - T'` along its support is at least any real `b` with
`b ≤ β`, `b ≤ a` and `b ≤ t * F.coeff G` for every `f`-exceptional prime divisor `G`. -/
@[mmp "lem_bsl_bad_terminal_boundaries"]
public theorem IsCrepantBoundaryWith.smul_le_posPart_add_sub_single_le
    (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    {σ : RationalTopForms sX n} {T : Mori.PrimeDivisor X} {S : Finset (Mori.PrimeDivisor X)}
    (hT : T ∉ S) {Δ : RDivisor X} (hΔ : (Δ - Finsupp.single T 1).support ⊆ S)
    {β : ℝ} (hβ : 0 < β) {B : RDivisor X} (hB : 0 ≤ B) (hBΔ : B ≤ Δ - Finsupp.single T 1)
    (hBβ : ∀ P ∈ S, β ≤ B.coeff P)
    {Ω₀ Ω : RDivisor Y} (hΩ₀ : IsCrepantBoundaryWith sX f σ Δ Ω₀)
    (hΩ : IsCrepantBoundaryWith sX f σ (Finsupp.single T 1 + B) Ω)
    {T' : Mori.PrimeDivisor Y}
    (hT' : Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) T =
      some T')
    {F : RDivisor Y} (hF : 0 ≤ F)
    (hFsupp : ∀ G, G ∈ F.support ↔ IsExceptionalPrimeDivisor sX f G)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) {H : Divisor Y} (hH : Intersection.IsReducedEffective H)
    (hHexc : ∀ G, H.coeff G ≠ 0 → ¬ IsExceptionalPrimeDivisor sX f G)
    (hHst : ∀ P, (P = T ∨ P ∈ S) → ∀ G,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
        some G → H.coeff G = 0) :
    a • Divisor.toRDivisor H ≤
        Ω⁺ + t • F + a • Divisor.toRDivisor H - Finsupp.single T' 1 ∧
      Ω⁺ + t • F + a • Divisor.toRDivisor H - Finsupp.single T' 1 ≤
        Ω₀⁺ + t • F + a • Divisor.toRDivisor H - Finsupp.single T' 1 ∧
      (Ω⁺ + t • F + a • Divisor.toRDivisor H - Finsupp.single T' 1).support =
        (Ω₀⁺ + t • F + a • Divisor.toRDivisor H - Finsupp.single T' 1).support ∧
      ∀ b : ℝ, b ≤ β → b ≤ a → (∀ G, IsExceptionalPrimeDivisor sX f G → b ≤ t * F.coeff G) →
        ∀ P ∈ (Ω⁺ + t • F + a • Divisor.toRDivisor H - Finsupp.single T' 1).support,
          b ≤ (Ω⁺ + t • F + a • Divisor.toRDivisor H - Finsupp.single T' 1).coeff P := by
  classical
  have hn := hΩ.1
  have hle : ∀ G, Ω G ≤ Ω₀ G := by
    have h₀ := hΩ₀.2.2
    have h₁ := hΩ.2.2
    have h := IsRCartierPullback.smul_add_smul h₀ h₁ 1 (-1)
    generalize Divisor.toRDivisor (formDivisor sX σ) = K at h
    generalize Divisor.toRDivisor
      (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) = K' at h
    have hD : (1 : ℝ) • (K + Δ) + (-1 : ℝ) • (K + (Finsupp.single T 1 + B)) =
        Δ - (Finsupp.single T 1 + B) := by module
    have hG : (1 : ℝ) • (K' + Ω₀) + (-1 : ℝ) • (K' + Ω) = Ω₀ - Ω := by module
    rw [hD, hG] at h
    have hnn : 0 ≤ Δ - (Finsupp.single T 1 + B) := by
      refine Finsupp.le_def.mpr fun Q => ?_
      have := Finsupp.le_def.mp hBΔ Q
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply,
        Finsupp.coe_zero, Pi.zero_apply] at this ⊢
      linarith
    have hpos := (MMP.Fourfold.isEffective_of_isRCartierPullback f h.isRCartier hnn).2 _ h
    intro G
    have := Finsupp.le_def.mp hpos G
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply] at this
    linarith
  have hBnn : ∀ Q, 0 ≤ B Q := fun Q => by simpa using Finsupp.le_def.mp hB Q
  have hBle : ∀ Q, B Q ≤ Δ Q - (Finsupp.single T 1 : RDivisor X) Q := fun Q => by
    simpa using Finsupp.le_def.mp hBΔ Q
  have hΔS : ∀ Q, Q ∉ S → Δ Q - (Finsupp.single T 1 : RDivisor X) Q = 0 := fun Q hQ => by
    have := Finsupp.notMem_support_iff.mp (fun h => hQ (hΔ h))
    simpa using this
  have hsT : ∀ Q, Q ≠ T → (Finsupp.single T 1 : RDivisor X) Q = 0 := fun Q h => by
    rw [Finsupp.single_apply, if_neg (Ne.symm h)]
  have hΩc : ∀ P G, Mori.RationalMap.transformPrimeDivisor
      (Mori.RationalMap.IsBirational.inverse hf) P = some G →
        Ω G = (Finsupp.single T 1 + B : RDivisor X) P := fun P G h =>
    IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hf hΩ h
  have hΩ₀c : ∀ P G, Mori.RationalMap.transformPrimeDivisor
      (Mori.RationalMap.IsBirational.inverse hf) P = some G → Ω₀ G = Δ P := fun P G h =>
    IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hf hΩ₀ h
  obtain ⟨r, hr⟩ : ∃ r : Mori.PrimeDivisor Y → ℝ, ∀ G, r G =
      t * F G + a * (H.coeff G : ℝ) - (Finsupp.single T' 1 : RDivisor Y) G :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ G : Mori.PrimeDivisor Y,
      a * (H.coeff G : ℝ) ≤ max (Ω G) 0 + r G ∧
      max (Ω G) 0 + r G ≤ max (Ω₀ G) 0 + r G ∧
      ((max (Ω G) 0 + r G = 0 ∧ max (Ω₀ G) 0 + r G = 0) ∨
        (0 < max (Ω G) 0 + r G ∧ 0 < max (Ω₀ G) 0 + r G ∧
          ∀ b : ℝ, b ≤ β → b ≤ a →
            (∀ G', IsExceptionalPrimeDivisor sX f G' → b ≤ t * F.coeff G') →
              b ≤ max (Ω G) 0 + r G)) := by
    intro G
    have hFG0 : 0 ≤ F G := by simpa using Finsupp.le_def.mp hF G
    by_cases hexc : IsExceptionalPrimeDivisor sX f G
    · have hFpos : 0 < F G := lt_of_le_of_ne hFG0
        (Ne.symm (Finsupp.mem_support_iff.mp ((hFsupp G).mpr hexc)))
      have hH0 : H.coeff G = 0 := by
        by_contra h
        exact hHexc G h hexc
      have hH0' : ((H.coeff G : ℤ) : ℝ) = 0 := by rw [hH0]; simp
      have hδ : (Finsupp.single T' 1 : RDivisor Y) G = 0 := by
        rw [Finsupp.single_apply, if_neg]
        rintro rfl
        exact not_isExceptionalPrimeDivisor_of_transform_aux hX hY hf hT' hexc
      have hrG : r G = t * F G := by rw [hr, hH0', hδ]; ring
      have hp : 0 ≤ max (Ω G) 0 := le_max_right _ _
      have hpp : max (Ω G) 0 ≤ max (Ω₀ G) 0 := max_le_max (hle G) le_rfl
      have hpos : 0 < t * F G := mul_pos ht hFpos
      rw [hrG, hH0', mul_zero]
      refine ⟨by linarith, by linarith, Or.inr ⟨by linarith, by linarith, fun b _ _ hb3 => ?_⟩⟩
      have : b ≤ t * F G := hb3 G hexc
      linarith
    · have hF0 : F G = 0 := by
        by_contra h
        exact hexc ((hFsupp G).mp (Finsupp.mem_support_iff.mpr h))
      obtain ⟨P, hP⟩ := exists_transform_eq_some_aux hX hY hf hn hexc
      have hΩG := hΩc P G hP
      have hΩ₀G := hΩ₀c P G hP
      by_cases hPT : P = T
      · have hH0 : H.coeff G = 0 := hHst P (Or.inl hPT) G hP
        have hH0' : ((H.coeff G : ℤ) : ℝ) = 0 := by rw [hH0]; simp
        have hP' : Mori.RationalMap.transformPrimeDivisor
            (Mori.RationalMap.IsBirational.inverse hf) T = some G := by
          rw [← hPT]
          exact hP
        have hGT : G = T' := Option.some.inj (hP'.symm.trans hT')
        have hBT : B T = 0 := by
          have h1 := hBle T
          have h2 := hΔS T hT
          have h3 := hBnn T
          linarith
        have hΩ1 : Ω G = 1 := by
          rw [hΩG, hPT, Finsupp.add_apply, Finsupp.single_eq_same, hBT]
          norm_num
        have hΩ₀1 : Ω₀ G = 1 := by
          rw [hΩ₀G, hPT]
          have := hΔS T hT
          rw [Finsupp.single_eq_same] at this
          linarith
        have hrG : r G = -1 := by
          rw [hr, hF0, hH0', hGT, Finsupp.single_eq_same]
          ring
        have hm : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
        rw [hΩ1, hΩ₀1, hrG, hH0', mul_zero, hm]
        refine ⟨by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
      · have hGT : G ≠ T' := fun h =>
          hPT (eq_of_transform_eq_some_aux hX hY hf hP (by rw [h]; exact hT'))
        have hδ : (Finsupp.single T' 1 : RDivisor Y) G = 0 := by
          rw [Finsupp.single_apply, if_neg (Ne.symm hGT)]
        have hΩG' : Ω G = B P := by rw [hΩG, Finsupp.add_apply, hsT P hPT, zero_add]
        have hpp : max (Ω G) 0 ≤ max (Ω₀ G) 0 := max_le_max (hle G) le_rfl
        by_cases hPS : P ∈ S
        · have hH0 : H.coeff G = 0 := hHst P (Or.inr hPS) G hP
          have hH0' : ((H.coeff G : ℤ) : ℝ) = 0 := by rw [hH0]; simp
          have hrG : r G = 0 := by rw [hr, hF0, hH0', hδ]; ring
          have hBP : β ≤ B P := hBβ P hPS
          have h1 : β ≤ max (Ω G) 0 := by rw [hΩG']; exact le_max_of_le_left hBP
          have h2 := le_max_right (Ω G) 0
          rw [hrG, hH0', mul_zero]
          refine ⟨by linarith, by linarith, Or.inr ⟨by linarith, by linarith,
            fun b hb1 _ _ => by linarith⟩⟩
        · have hBP0 : B P = 0 := by
            have h1 := hBle P
            have h2 := hΔS P hPS
            have h3 := hBnn P
            linarith
          have hΩG0 : Ω G = 0 := by rw [hΩG', hBP0]
          have hΩ₀G0 : Ω₀ G = 0 := by
            rw [hΩ₀G]
            have := hΔS P hPS
            rw [hsT P hPT] at this
            linarith
          have hrG : r G = a * (H.coeff G : ℝ) := by rw [hr, hF0, hδ]; ring
          have hm : max (0 : ℝ) 0 = 0 := max_self 0
          rw [hΩG0, hΩ₀G0, hm, hrG, zero_add]
          rcases hH G with h0 | h1
          · have h0' : ((H.coeff G : ℤ) : ℝ) = 0 := by rw [h0]; simp
            rw [h0', mul_zero]
            exact ⟨le_rfl, le_rfl, Or.inl ⟨rfl, rfl⟩⟩
          · have h1' : ((H.coeff G : ℤ) : ℝ) = 1 := by rw [h1]; simp
            rw [h1', mul_one]
            exact ⟨le_rfl, le_rfl, Or.inr ⟨ha, ha, fun b _ hb _ => hb⟩⟩
  have hH' : ∀ G, (Divisor.toRDivisor H : RDivisor Y) G = (H.coeff G : ℝ) := fun G => by
    rw [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor]
  have hc' : ∀ (W : RDivisor Y) G,
      (W⁺ + t • F + a • Divisor.toRDivisor H - Finsupp.single T' 1 : RDivisor Y) G =
        max (W G) 0 + r G := by
    intro W G
    rw [hr]
    simp only [posPart_def, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      Finsupp.sup_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hH', Finsupp.coe_zero,
      Pi.zero_apply]
    ring
  have hsmul : ∀ G, (a • Divisor.toRDivisor H : RDivisor Y) G = a * (H.coeff G : ℝ) := by
    intro G
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hH']
  refine ⟨Finsupp.le_def.mpr fun G => ?_, Finsupp.le_def.mpr fun G => ?_, ?_, ?_⟩
  · rw [hc', hsmul]
    exact (key G).1
  · rw [hc', hc']
    exact (key G).2.1
  · ext G
    simp only [Finsupp.mem_support_iff, hc']
    rcases (key G).2.2 with ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · simp [h1, h2]
    · exact ⟨fun _ => h2.ne', fun _ => h1.ne'⟩
  · intro b hb1 hb2 hb3 G hG
    rw [Finsupp.mem_support_iff, hc'] at hG
    rw [DivisorWithCoeffs.coeff_apply, hc']
    rcases (key G).2.2 with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact absurd h1 hG
    · exact h3 b hb1 hb2 hb3

end MMP.Flips

end
