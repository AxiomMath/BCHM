module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CrepantPullbackInvariance
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreImage

/-!
# Purely log terminal singularities are tested on one log resolution

Let `X` be a normal variety over a perfect field `k` with canonical divisor `K_X`, `S` a prime
divisor and `B ≥ 0` an `ℝ`-divisor on `X` without component `S` and with all coefficients `< 1`,
such that `K_X + S + B` is `ℝ`-Cartier. Write `a_ℓ(ν, X, S + B)` for the log discrepancy of a
divisor `ν` over `X`. The pair `(X, S + B)` is purely log terminal (plt) when
`a_ℓ(ν, X, S + B) > 0` for every divisor `ν` over `X` exceptional over `X`.

Let `h : X' ⟶ X` be a log resolution of `(X, S + B)`, and `K_{X'}` a canonical divisor of `X'`
whose push-forward `h_* K_{X'}`, the birational transform of `K_{X'}` along `h`, is `K_X`. Let `Γ`
be the `ℝ`-divisor with `K_{X'} + Γ = h^*(K_X + S + B)`, where `h^*` is the pull-back of
`ℝ`-Cartier divisors. If every prime divisor of `X'` exceptional over `X` has coefficient `< 1` in
`Γ`, then there is `c > 0` with `c ≤ a_ℓ(ν, X, S + B)` for every divisor `ν` over `X` exceptional
over `X`; in particular `(X, S + B)` is plt.

Write `E_1, …, E_m` for the prime divisors of `X'` exceptional over `X`, `h⁻¹_*` for the strict
transform, and `G` for the reduced simple normal crossing divisor on `X'` with support
`Supp(h⁻¹_*(S + B) + E_1 + ⋯ + E_m)`. Since `K_{X'} + Γ = h^*(K_X + S + B)`, one has
`a_ℓ(ν, X, S + B) = a_ℓ(ν, X', Γ)`, and since `G` is a simple normal crossing divisor,
`a_ℓ(ν, X', Γ)` is computed from the coefficients of `Γ` along the components of `G`. One may take
for `c` the minimum of `1` and of the numbers `1 - Γ_E`, where `E` runs over the components of `G`
whose coefficient `Γ_E` in `Γ` is `< 1`.

## Main results

* `Flips.IsLogResolution.exists_pos_le_logDiscrepancy`: if `Γ` has coefficient `< 1` along every
  prime divisor of `X'` exceptional over `X`, then there is `c > 0` with `c ≤ a_ℓ(ν, X, S + B)` for
  every divisor `ν` over `X` exceptional over `X`.

## Implementation notes

The base field `k` is perfect, so that canonical divisors are unique up to linear equivalence. The
structure morphism of `X` is `sX : X ⟶ Spec k`, and the structure morphism of `X'` is `h ≫ sX`. The
pull-back `h^*(K_X + S + B)` is recorded by
`Flips.IsRCartierPullback h (K_X + S + B) (K_{X'} + Γ)`, and `h_*` is the birational transform
`Mori.RationalMap.transformDivisor` along `h`. The prime divisor `S` enters the boundary as the
`ℝ`-divisor `Finsupp.single S 1`. Log discrepancies are the values `b` satisfying
`Flips.IsLogDiscrepancy`, and `c ≤ b` is asserted for every log discrepancy `b`.

The divisor `K_{X'}` must be a canonical divisor of `X'`, not merely a Weil divisor with
`h_* K_{X'} = K_X`: for a natural number `t` and a prime divisor `E` of `X'` exceptional over `X`,
replacing `K_{X'}` by `K_{X'} + t E` preserves `h_* K_{X'} = K_X` and shifts the coefficient of `Γ`
along `E` by `-t`, so that for `t` large the coefficient of `Γ` along `E` is `< 1` whatever the
singularities of `(X, S + B)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.5, 2.9
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.IsLogResolution

open MMP.Mori

section Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A prime divisor `E` of `Y` that is not exceptional over `X` is the strict transform of a prime
divisor `P` of `X`, and the coefficient of `f⁻¹_* D` along `E` is that of `D` along `P`. -/
private theorem exists_strictTransform_of_not_isExceptional (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
        some E ∧
      ∀ (D : DivisorWithCoeffs ℝ X), birationalInverseTransform f hf D E = D P := by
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
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
  refine ⟨P, transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP, fun D => ?_⟩
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP)
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D

/-- The coefficient of the crepant pull-back at a prime divisor not exceptional over `X` is the
coefficient of the strict transform of the boundary. -/
private theorem coeff_eq_birationalInverseTransform [PerfectField k]
    (hX : IsNormalVariety k sX) {n : ℕ} {K : Divisor X} {D : RDivisor X}
    (hK : K.IsCanonicalDivisor sX n) (hKD : IsCartierCombination (Divisor.toRDivisor K + D))
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {K' : Divisor Y}
    (hK' : K'.IsCanonicalDivisor (f ≫ sX) n)
    (hKK' : Mori.RationalMap.transformDivisor (X := Y) f.toRationalMap K' = K)
    {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor K + D) (Divisor.toRDivisor K' + Γ))
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    Γ.coeff E = birationalInverseTransform f hf D E := by
  classical
  haveI : IsDominant f := hf.isDominant
  obtain ⟨ω, hω0, hωX, hωY⟩ :=
    MMP.Positivity.exists_divisorOfForm_eq_of_transformDivisor_eq hX hY hf hK hK' hKK'
  subst hωX hωY
  obtain ⟨Ex, a, G, hEx, hG, -, hform⟩ := discrepancy_formula hX D ω hω0 hK hKD f hY hf
  have hGG := IsRCartierPullback.eq f hG hΓ
  have hPEx : E ∉ Ex := fun h => hE ((hEx E).mp h)
  have h := DFunLike.congr_fun hform E
  simp only [Finsupp.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
    Finsupp.single_apply, Finset.sum_ite_eq', hPEx, if_false, add_zero, hGG] at h
  rw [DivisorWithCoeffs.coeff_apply]
  change Γ E = _
  have h' : ((divisorOfForm (pullbackRationalPluriForms sX f ω)) E : ℝ) +
      birationalInverseTransform f hf D E =
      ((divisorOfForm (pullbackRationalPluriForms sX f ω)) E : ℝ) + Γ E := h
  linarith

/-- The valuation `ord_E` of a divisor `(Y, f, E)` over `X` has nonempty centre on `X`. -/
private theorem hasNonemptyCenter_valuation (E : ProperDivisorOver k sX) :
    HasNonemptyCenter k sX E.valuation := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI := E.isProper
  refine ⟨⟨E.Y, E.f ≫ sX, E.isNormalVariety, E.E,
    functionFieldAlgEquiv sX E.f E.isBirationalMorphism.functionFieldMap_bijective, ?_⟩, E, rfl⟩
  rfl

end Aux

/-- A finite family of positive reals has a common lower bound `c`, positive and at most `1`. -/
private theorem exists_pos_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ i ∈ s, c ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, by simp⟩
  | insert i s hi ih =>
    obtain ⟨c, hc0, hc1, hc⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine ⟨min c (f i), lt_min hc0 (hf i (Finset.mem_insert_self i s)),
      (min_le_left _ _).trans hc1, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hc j hj)

/-- **Purely log terminal singularities are tested on one log resolution, with a uniform bound.**
Let `X` be a normal variety of dimension `n` over a perfect field `k` with canonical divisor `K`,
`S` a prime divisor and `B ≥ 0` an `ℝ`-divisor without component `S` and with all coefficients
`< 1`, such that `K + S + B` is `ℝ`-Cartier. Let `h : X' ⟶ X` be a log resolution of `(X, S + B)`,
`K'` a canonical divisor of `X'` with push-forward `h_* K' = K`, and `Γ` the `ℝ`-divisor with
`K' + Γ = h^*(K + S + B)`. If every prime divisor of `X'` exceptional over `X` has coefficient
`< 1` in `Γ`, then there is `c > 0` bounding from below the log discrepancy `a_ℓ(ν, X, S + B)` of
every divisor `ν` over `X` exceptional over `X`. -/
@[mmp "lem_bqp_plt_on_resolution"]
public theorem exists_pos_le_logDiscrepancy {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) {S : Mori.PrimeDivisor X} {B : RDivisor X} (hB : 0 ≤ B)
    (hBS : B.coeff S = 0) (hB1 : ∀ P, B.coeff P < 1)
    (hKSB : IsCartierCombination (Divisor.toRDivisor K + (Finsupp.single S 1 + B)))
    {X' : Scheme.{u}} [IsLocallyNoetherian X'] [IsNormal X'] {h : X' ⟶ X}
    (hh : IsLogResolution sX (Finsupp.single S 1 + B) h) {K' : Divisor X'}
    (hK' : K'.IsCanonicalDivisor (h ≫ sX) n)
    (hhK' : Mori.RationalMap.transformDivisor (X := X') h.toRationalMap K' = K)
    {Γ : RDivisor X'}
    (hΓ : IsRCartierPullback h (Divisor.toRDivisor K + (Finsupp.single S 1 + B))
      (Divisor.toRDivisor K' + Γ))
    (hΓ1 : ∀ E : Mori.PrimeDivisor X', IsExceptionalPrimeDivisor sX h E → Γ.coeff E < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ProperDivisorOver k sX, ν.IsExceptional → ∀ b : ℝ,
      IsLogDiscrepancy sX n K (Finsupp.single S 1 + B) ν.valuation b → c ≤ b := by
  classical
  obtain ⟨hlv, hXv', hsm, hp, hf, G, hG01, hGiff, hsnc⟩ := hh
  haveI : IsProper h := hp
  have hX : IsNormalVariety k sX := hlv.isNormalVariety
  haveI : IsIntegral X' := hXv'.toIsIntegral
  haveI : IsDominant h := hf.isDominant
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace h
  haveI : LocallyOfFiniteType (h ≫ sX) := hXv'.toLocallyOfFiniteType
  have hY : IsNormalVariety k (h ≫ sX) := ⟨hXv', inferInstance⟩
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hDcoeff : ∀ P : Mori.PrimeDivisor X, (Finsupp.single S 1 + B : RDivisor X).coeff P =
      (if P = S then 1 else 0) + B.coeff P := by
    intro P
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, eq_comm]
  have hDle : ∀ P, (Finsupp.single S 1 + B : RDivisor X).coeff P ≤ 1 := by
    intro P
    rw [hDcoeff]
    by_cases hPS : P = S
    · subst hPS
      simp [hBS]
    · simp [hPS, (hB1 P).le]
  have hDone : ∀ P, (Finsupp.single S 1 + B : RDivisor X).coeff P = 1 → P = S := by
    intro P h1
    by_contra hPS
    rw [hDcoeff] at h1
    simp only [hPS, if_false, zero_add] at h1
    exact (hB1 P).ne h1
  have hΓnon : ∀ E, ¬ IsExceptionalPrimeDivisor sX h E → ∃ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) P =
        some E ∧ Γ.coeff E = (Finsupp.single S 1 + B : RDivisor X).coeff P ∧
      birationalInverseTransform h hf (Finsupp.single S 1 + B) E =
        (Finsupp.single S 1 + B : RDivisor X).coeff P := by
    intro E hE
    obtain ⟨P, hP, hinv⟩ := exists_strictTransform_of_not_isExceptional hX hn h hY hf hE
    have h1 := hinv (Finsupp.single S 1 + B)
    refine ⟨P, hP, ?_, h1⟩
    rw [coeff_eq_birationalInverseTransform hX hK hKSB h hY hf hK' hhK' hΓ hE, h1]
    rfl
  have hΓle : ∀ E, Γ.coeff E ≤ 1 := by
    intro E
    by_cases hE : IsExceptionalPrimeDivisor sX h E
    · exact (hΓ1 E hE).le
    · obtain ⟨P, -, h1, -⟩ := hΓnon E hE
      rw [h1]
      exact hDle P
  have hΓG : ∀ E, Γ.coeff E ≠ 0 → G.coeff E = 1 := by
    intro E hne
    by_cases hE : IsExceptionalPrimeDivisor sX h E
    · exact (hGiff E).mpr (Or.inr hE)
    · obtain ⟨P, -, h1, h2⟩ := hΓnon E hE
      refine (hGiff E).mpr (Or.inl ?_)
      change birationalInverseTransform h hf (Finsupp.single S 1 + B) E ≠ 0
      rw [h2, ← h1]
      exact hne
  have hΓone : ∀ E E', Γ.coeff E = 1 → Γ.coeff E' = 1 → E = E' := by
    intro E E' hE hE'
    have hne : ∀ F, Γ.coeff F = 1 → ¬ IsExceptionalPrimeDivisor sX h F := fun F hF hexc =>
      (hΓ1 F hexc).ne hF
    obtain ⟨P, hP, h1, -⟩ := hΓnon E (hne E hE)
    obtain ⟨P', hP', h1', -⟩ := hΓnon E' (hne E' hE')
    rw [hE] at h1
    rw [hE'] at h1'
    have e1 := hDone P h1.symm
    have e2 := hDone P' h1'.symm
    subst e1 e2
    exact Option.some.inj (hP.symm.trans hP')
  obtain ⟨c, hc0, hc1, hc⟩ := exists_pos_le_finset G.support
    (fun P => if Γ.coeff P < 1 then 1 - Γ.coeff P else 1) (fun P _ => by
      split_ifs with hlt
      · linarith
      · exact one_pos)
  refine ⟨c, hc0, fun ν hν b hb => ?_⟩
  obtain ⟨D₁, hD₁, -⟩ :=
    ProperDivisorOver.exists_comap_functionFieldMap_valuation_eq hX.1 h hXv' hf ν
  have hD₁c := hasNonemptyCenter_valuation D₁
  have hb' : IsLogDiscrepancy (h ≫ sX) n K' Γ D₁.valuation b := by
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨a, (MMP.BCHM.isDiscrepancy_comap_functionFieldMap_iff_of_transformDivisor_eq h hf hX
      hK hK' hhK' hΓ hD₁c a).mp (by rw [hD₁]; exact ha), rfl⟩
  have hBS' : ∀ P, Γ.coeff P ≠ 0 → P ∈ G.support := fun P hP => by
    rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, hΓG P hP]
    exact one_ne_zero
  obtain ⟨l, nn, hbeq, -, hn0, hcod, -⟩ :=
    exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor (h ≫ sX) hXv' hsm hsnc hBS' D₁ hb'
  have hterm : ∀ P ∈ G.support, 0 ≤ (nn P : ℝ) * (1 - Γ.coeff P) := fun P _ =>
    mul_nonneg (Nat.cast_nonneg _) (by linarith [hΓle P])
  have hsum0 : 0 ≤ ∑ P ∈ G.support, (nn P : ℝ) * (1 - Γ.coeff P) := Finset.sum_nonneg hterm
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  by_cases hA : ∃ P ∈ G.support, (D₁.center : Set X') ⊆ P.support ∧ Γ.coeff P < 1
  · obtain ⟨P, hPG, hZP, hPlt⟩ := hA
    have hnP : nn P ≠ 0 := fun h0 => ((hn0 P hPG).mp h0) hZP
    have h1 : (1 : ℝ) ≤ nn P := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hnP
    have hcP := hc P hPG
    simp only [if_pos hPlt] at hcP
    have hsingle : (nn P : ℝ) * (1 - Γ.coeff P) ≤
        ∑ Q ∈ G.support, (nn Q : ℝ) * (1 - Γ.coeff Q) := Finset.single_le_sum hterm hPG
    have h2 : 1 * (1 - Γ.coeff P) ≤ nn P * (1 - Γ.coeff P) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    rw [hbeq]
    linarith
  · push Not at hA
    have hcard : (G.support.filter fun P => (D₁.center : Set X') ⊆ P.support).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun P hP Q hQ => ?_
      rw [Finset.mem_filter] at hP hQ
      exact hΓone P Q (le_antisymm (hΓle P) (hA P hP.1 hP.2))
        (le_antisymm (hΓle Q) (hA Q hQ.1 hQ.2))
    have h2 : (2 : ℕ∞) ≤ codimension D₁.center := by
      rw [D₁.center_eq_toDivisorOver_center, MMP.Positivity.DivisorOver.codimension_center]
      by_contra hlt
      have h0 : Order.coheight (D₁.f D₁.E.genericPoint) ≠ 0 :=
        MMP.Positivity.DivisorOver.coheight_map_genericPoint_ne_zero D₁.toDivisorOver
      have h1 : Order.coheight (D₁.f D₁.E.genericPoint) = 1 := by
        have hlt' := not_le.mp hlt
        generalize Order.coheight (D₁.f D₁.E.genericPoint) = c at hlt' h0 ⊢
        induction c using ENat.recTopCoe with
        | top => exact absurd hlt' (by simp)
        | coe m =>
          norm_cast at hlt' h0 ⊢
          omega
      let P := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h1
      have hPgen : P.genericPoint = D₁.f D₁.E.genericPoint :=
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ h1
      have hZP : (D₁.center : Set X') = P.support := by
        rw [D₁.center_eq_toDivisorOver_center, D₁.toDivisorOver.center_eq_closure_genericPoint,
          AlgebraicGeometry.PrimeDivisor.support_eq_closure, hPgen]
      haveI : IsSeparated sX := hX.1.toIsSeparated
      have hcen := MMP.Flips.ProperDivisorOver.image_center_eq_of_comap_valuation_eq ν D₁ hD₁
      have hexc : IsExceptionalPrimeDivisor sX h P := by
        refine ⟨hY, hf, hp, ?_⟩
        have e : (((ProperDivisorOver.mk (sX := sX) ⟨X', h, hY, hf, P⟩ hp).center :
            TopologicalSpace.IrreducibleCloseds X) : Set X) = ν.center := by
          rw [← hcen, hZP]
          rfl
        unfold ProperDivisorOver.IsExceptional
        rw [e]
        exact hν
      have hPG : P ∈ G.support := by
        rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply,
          (hGiff P).mpr (Or.inr hexc)]
        exact one_ne_zero
      exact absurd (hA P hPG hZP.le) (not_le.mpr (hΓ1 P hexc))
    have hl : 1 ≤ l := by
      have h3 : (2 : ℕ∞) ≤ (l : ℕ∞) +
          ((G.support.filter fun P => (D₁.center : Set X') ⊆ P.support).card : ℕ∞) :=
        h2.trans hcod
      have h4 : 2 ≤ l + (G.support.filter fun P => (D₁.center : Set X') ⊆ P.support).card := by
        exact_mod_cast h3
      omega
    have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
    rw [hbeq]
    linarith

end MMP.Flips.IsLogResolution
