module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriModel
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimum
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.PullbackShift
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialShift
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialSubLcGeneric
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimumCoeffZero
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Attained
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriSections
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialShift

/-!
# The discriminant of a Fujino–Mori model

Let `k` be a field of characteristic zero, `f : X ⟶ Y` a dominant morphism of integral normal
`k`-schemes, `n` a natural number, `Ω` a rational `n`-form on `X`, `Δ` a `ℚ`-divisor on `X`, `b`
a natural number and `φ` a unit of the function field `K(X)`. Let `C'` be an integral normal
`k`-scheme with a morphism `σ : C' ⟶ Y`, `X'` an integral normal scheme with dominant morphisms
`ν : X' ⟶ X` and `f' : X' ⟶ C'`, `Θ'` and `G'` `ℚ`-divisors on `X'` and `φ'` a unit of `K(X')`,
forming a Fujino–Mori model of `f`, `Ω`, `Δ`, `b`, `φ` (`Flips.IsFujinoMoriModel`). For a
`ℚ`-divisor `G` on `X'` write `D_G` for its vertical minimum along `f'` (`Flips.verticalMinimum`).
Let `D'' = D_{G'}`, `Θ'⁻` the negative part of `Θ'`, `G_Ξ = G' + bΘ'⁻` and
`N = (1/b)(D_{G_Ξ} - D'')`. Put `B' = Θ' - (1/b)(G' - f'^*D'')` and let `B_{C'}` be the
discriminant of `f' : (X', B') → C'` (`Flips.discriminant`), computed with `K_{X'}` the divisor of
the pull-back `ν^*Ω`. Then `B_{C'} + N ≥ 0`.

## Main results

* `Flips.IsFujinoMoriModel.discriminant_add_coeff_nonneg`: `B_{C'} + N ≥ 0`.

## Implementation notes

* The pull-back `f'^*D''` is any `ℚ`-divisor `D₀` on `X'` that is a pull-back of `D''` along `f'`
  in the sense of `Mori.QDivisor.IsPullback`; it exists and is unique since `C'` is smooth, which
  `Flips.IsFujinoMoriModel` requires.
* The discriminant is a function on the prime divisors of `C'` with real values, so
  `B_{C'} + N ≥ 0` is stated coefficientwise, with the coefficients of `N` cast to `ℝ`, and the
  boundary `B'` is passed to it through `Mori.QDivisor.toRDivisor`.
* The negative part `Θ'⁻` is Mathlib's `negPart` of the finitely supported function `Θ'`.
* Fujino and Mori work over `ℂ`; here `k` is any field of characteristic zero.

## References

* O. Fujino, S. Mori, *A canonical bundle formula*, J. Differential Geom. 56 (2000), 167–188,
  Proposition 4.2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.Flips

open MMP.Mori

/-- The divisorial valuation of a prime divisor `E'` of an open subscheme `V ⊆ Y` is that of its
closure `E` in `Y`, through the identification `k(Y) ≅ k(V)`. -/
private theorem divisorialValuation_primeDivisorMap_aux' {Y V : Scheme.{u}} [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsLocallyNoetherian V] [IsNormal Y] [IsNormal V]
    (j : V ⟶ Y) [IsOpenImmersion j] [IsDominant j] (E' : Mori.PrimeDivisor V) :
    Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap j E') =
      E'.divisorialValuation.comap (functionFieldMap j) := by
  ext g
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [Valuation.comap_apply, Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).2 hg),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap j E').symm]

/-- In a pair that is sub-lc over `U`, every coefficient of the boundary is `≤ 1`. -/
private theorem coeff_le_one_of_isSubLcOver {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    [Nonempty (f ⁻¹ᵁ U)] {n : ℕ} {K : Divisor X} {D : RDivisor (f ⁻¹ᵁ U)}
    (h : IsSubLcOver sX f U n K D) (Q' : Mori.PrimeDivisor (f ⁻¹ᵁ U)) :
    D.coeff Q' ≤ 1 := by
  haveI : IsDominant (f ⁻¹ᵁ U).ι :=
    Opens.isDominant_ι ((f ⁻¹ᵁ U).isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  haveI : IsNoetherian X := {}
  haveI : CompactSpace (f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  obtain ⟨hX, hK, hKD, hall⟩ := h
  have hXV : IsNormalVariety k ((f ⁻¹ᵁ U).ι ≫ sX) := hX.restrictOpen (f ⁻¹ᵁ U)
  have hKV : Divisor.IsCanonicalDivisor ((f ⁻¹ᵁ U).ι ≫ sX) n (K.restrictOpen (f ⁻¹ᵁ U)) :=
    hK.restrictOpen hX (f ⁻¹ᵁ U)
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXV hKV
  have hKω : divisorOfForm ω = K.restrictOpen (f ⁻¹ᵁ U) := DivisorWithCoeffs.ext' fun Γ => by
    rw [coeff_divisorOfForm, hω]
  have hdisc := isDiscrepancy_divisorialValuation hXV ω hω0 (hKω ▸ hKV) (hKω ▸ hKD) Q'
  rw [hKω] at hdisc
  let Q : Mori.PrimeDivisor X := OpenWeilRestriction.primeDivisorMap (f ⁻¹ᵁ U).ι Q'
  let E : ProperDivisorOver k sX :=
    ⟨DivisorOver.ofPrimeDivisor k hX Q, (inferInstance : IsProper (𝟙 X))⟩
  have hE : E.f E.E.genericPoint ∈ f ⁻¹ᵁ U := by
    show (𝟙 X) (OpenWeilRestriction.primeDivisorMap (f ⁻¹ᵁ U).ι Q').genericPoint ∈ f ⁻¹ᵁ U
    rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
    exact Q'.genericPoint.2
  have hEv : E.valuation = Q.divisorialValuation := Valuation.ext fun φ => by
    change Q.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
    rw [functionFieldMap_id_apply]
  have hF : Q'.divisorialValuation.comap (functionFieldMap (f ⁻¹ᵁ U).ι) = E.valuation := by
    rw [hEv]
    exact (divisorialValuation_primeDivisorMap_aux' (f ⁻¹ᵁ U).ι Q').symm
  have := hall E hE Q'.divisorialValuation hF (1 + -D.coeff Q') ⟨_, hdisc, rfl⟩
  linarith

/-- The pull-back of `m⁻¹ B` is `m⁻¹` times the pull-back of `B`. -/
private theorem isPullback_inv_nat_smul {V W : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V]
    [IsNormal V] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace V] {g : V ⟶ W}
    [IsDominant g] {B : QDivisor W} (hBq : B.IsQCartier)
    {hB : ∀ Z : irreducibleComponents V, g (componentGenericPoint V Z) ∉ B.supp}
    {B' : QDivisor V} (h : B.IsPullback g hB B') {m : ℕ} (hm : 0 < m)
    (hB₂ : ∀ Z : irreducibleComponents V,
      g (componentGenericPoint V Z) ∉ ((m : ℚ)⁻¹ • B).supp) :
    ((m : ℚ)⁻¹ • B).IsPullback g hB₂ ((m : ℚ)⁻¹ • B') := by
  obtain ⟨m₀, hm₀, D₀, hD₀, hD₀c⟩ := hBq.exists_pos
  obtain ⟨D₀', hD₀', hp⟩ := h m₀ hm₀ D₀ hD₀ hD₀c
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hE : Divisor.toQDivisor D₀ = ((m₀ * m : ℕ) : ℤ) • ((m : ℚ)⁻¹ • B) := by
    rw [hD₀]; ext P
    simp only [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, smul_eq_mul]
    push_cast; field_simp
  have hE' : Divisor.toQDivisor D₀' = ((m₀ * m : ℕ) : ℤ) • ((m : ℚ)⁻¹ • B') := by
    rw [hD₀']; ext P
    simp only [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, smul_eq_mul]
    push_cast; field_simp
  exact qPullback_of_exists hB₂ (by positivity) hE hD₀c hE' hp

/-- The pull-back of a `ℚ`-Cartier `ℚ`-divisor is its pull-back as an `ℝ`-Cartier divisor. -/
private theorem isRCartierPullback_of_isPullback' {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] (f : Y ⟶ X) {B : QDivisor X}
    (hBq : B.IsQCartier)
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ B.supp}
    {B' : QDivisor Y} (h : B.IsPullback f hB B') :
    IsRCartierPullback f (QDivisor.toRDivisor B) (QDivisor.toRDivisor B') := by
  obtain ⟨m, hm, D, hD, hDc⟩ := hBq.exists_pos
  obtain ⟨D', hD', hp⟩ := h m hm D hD hDc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨1, fun _ => 1 / (m : ℝ), fun _ => D, fun _ => D', fun _ => hDc, ?_, fun _ => ⟨_, hp⟩,
    ?_⟩ <;> rw [Fin.sum_univ_one] <;> ext E
  · have := congrArg (fun G : QDivisor X => G.coeff E) hD
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D.coeff E : ℤ) : ℝ) = ((D.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp
  · have := congrArg (fun G : QDivisor Y => G.coeff E) hD'
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D'.coeff E : ℤ) : ℝ) = ((D'.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp

/-- A proper dominant morphism is surjective. -/
private theorem surjective_of_isProper_of_isDominant_aux' {A B : Scheme.{u}} (g : A ⟶ B)
    [IsProper g] [IsDominant g] : Function.Surjective g := by
  have hc : IsClosed (Set.range g) := g.isClosedMap.isClosed_range
  have hd : DenseRange g := IsDominant.denseRange (f := g)
  intro y
  have : Set.range g = Set.univ := by
    rw [← hc.closure_eq]; exact hd.closure_eq
  have hy : y ∈ Set.range g := this ▸ Set.mem_univ y
  exact hy

/-- **The discriminant of a Fujino–Mori model.** Let `k` be a field of characteristic zero,
`f : X ⟶ Y` a dominant morphism of integral normal `k`-schemes, `n` a natural number, `Ω` a
rational `n`-form on `X`, `Δ` a `ℚ`-divisor on `X`, `b` a natural number and `φ` a unit of the
function field `K(X)`. Let `C'` and `X'` be integral normal schemes with morphisms `σ : C' ⟶ Y`,
`ν : X' ⟶ X` and `f' : X' ⟶ C'`, `Θ'` and `G'` `ℚ`-divisors on `X'` and `φ'` a unit of `K(X')`,
forming a Fujino–Mori model of `f`, `Ω`, `Δ`, `b`, `φ`. For a `ℚ`-divisor `G` on `X'` let `D_G` be
its vertical minimum along `f'`, and let `D₀ = f'^*D''` be the pull-back of `D'' = D_{G'}`. Put
`B' = Θ' - (1/b)(G' - D₀)`, `G_Ξ = G' + bΘ'⁻` with `Θ'⁻` the negative part of `Θ'`, and
`N = (1/b)(D_{G_Ξ} - D'')`. Then the discriminant `B_{C'}` of `f' : (X', B') → C'`, with `K_{X'}`
the divisor of `ν^*Ω`, satisfies `B_{C'} + N ≥ 0`. -/
@[mmp "thm_cbf_canonical_bundle_formula_discriminant"]
public theorem IsFujinoMoriModel.discriminant_add_coeff_nonneg {k : Type u} [Field k]
    [CharZero k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {Δ : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ}
    {C' : Scheme.{u}} {sC : C' ⟶ Spec (.of k)} [IsIntegral C'] [IsLocallyNoetherian C']
    [IsNormal C'] {σ : C' ⟶ Y}
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {ν : X' ⟶ X} [IsDominant ν] [LocallyOfFiniteType (ν ≫ sX)] {f' : X' ⟶ C'} [IsDominant f']
    {Θ' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {G' : QDivisor X'}
    (hM : IsFujinoMoriModel sX sY f n Ω Δ b φ sC σ ν f' Θ' φ' G')
    (hD : ∀ Z : irreducibleComponents X',
      f' (componentGenericPoint X' Z) ∉ (verticalMinimum f' G').supp)
    {D₀ : QDivisor X'} (hD₀ : (verticalMinimum f' G').IsPullback f' hD D₀) (P : Mori.PrimeDivisor C') :
    0 ≤ discriminant (ν ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
        (QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀))) P +
      (((b : ℚ)⁻¹ • (verticalMinimum f' (G' + (b : ℚ) • Θ'⁻) - verticalMinimum f' G')).coeff P :
        ℝ) := by
  classical
  obtain ⟨-, -, -, -, -, -, hb1, -, hCsm, -, -, -, -, -, -, hf'c, -, -, -, -, -, -, -, hd⟩ := hM
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hΩ' : pullbackRationalPluriForms sX ν Ω ≠ 0 := hd.2.2.2.1
  haveI : IsProper f' := hf'c.isProper
  haveI : Surjective f' := ⟨surjective_of_isProper_of_isDominant_aux' f'⟩
  set Dm := verticalMinimum f' G' with hDm
  set GΞ : QDivisor X' := G' + (b : ℚ) • Θ'⁻ with hGΞ
  set D1 := verticalMinimum f' GΞ with hD1def
  set N : QDivisor C' := (b : ℚ)⁻¹ • (D1 - Dm) with hN
  have hqDm : Dm.IsQCartier := MMP.Fourfold.isQCartier_of_isSmoothScheme hCsm _
  have hqN : N.IsQCartier := MMP.Fourfold.isQCartier_of_isSmoothScheme hCsm _
  have hqA : ((b : ℚ)⁻¹ • Dm).IsQCartier := MMP.Fourfold.isQCartier_of_isSmoothScheme hCsm _
  have hNs : ∀ Z : irreducibleComponents X', f' (componentGenericPoint X' Z) ∉ N.supp :=
    fun Z => map_componentGenericPoint_notMem_qSupp f' _ Z
  have hAs : ∀ Z : irreducibleComponents X',
      f' (componentGenericPoint X' Z) ∉ ((b : ℚ)⁻¹ • Dm).supp :=
    fun Z => map_componentGenericPoint_notMem_qSupp f' _ Z
  obtain ⟨N', hN'⟩ := (hqN.existsUnique_isPullback hNs).exists
  have hA' : ((b : ℚ)⁻¹ • Dm).IsPullback f' hAs ((b : ℚ)⁻¹ • D₀) :=
    isPullback_inv_nat_smul hqDm hD₀ (by omega) hAs
  have h1 := hd.add_pullback hqA hAs hA'
  have h2 := h1.add_pullback hqN hNs hN'
  have hsub1 := h1.isSubLcOverGenericPoint
  have hsub2 := h2.isSubLcOverGenericPoint
  have e1 : Θ' - (b : ℚ)⁻¹ • (G' - D₀) = Θ' - (b : ℚ)⁻¹ • G' + (b : ℚ)⁻¹ • D₀ := by module
  have hsub1' : IsSubLcOverGenericPoint (ν ≫ sX) f' n
      (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
      (QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀))) := by
    rw [e1]; exact hsub1
  have hsub2' : IsSubLcOverGenericPoint (ν ≫ sX) f' n
      (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
      (QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀)) + QDivisor.toRDivisor N') := by
    rw [e1, ← map_add]; exact hsub2
  have hshift := IsSubLcOverGenericPoint.discriminant_add_of_isRCartierPullback f'
    (pullbackRationalPluriForms sX ν Ω) hΩ' _ hsub1'
    (N := QDivisor.toRDivisor N) (N' := QDivisor.toRDivisor N')
    (isRCartierPullback_of_isPullback' f' hqN hN')
  have hdisc := congrFun hshift P
  simp only [Pi.add_apply] at hdisc
  have hNP : (⇑(QDivisor.toRDivisor N) : Mori.PrimeDivisor C' → ℝ) P = (N.coeff P : ℝ) := by
    exact QDivisor.coeff_toRDivisor N P
  rw [hNP] at hdisc
  have hlam : lcThresholdOver (ν ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
      (QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀)) + QDivisor.toRDivisor N') P ≤ 1 := by
    have key : ∀ t : ℝ, t ≤ lcThresholdOver (ν ≫ sX) f' n
        (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
        (QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀)) + QDivisor.toRDivisor N') P → t ≤ 1 := by
      intro t ht
      obtain ⟨U, hηU, hne, hC, hP, P', hpb, hsl⟩ :=
        (IsSubLcOverGenericPoint.mem_lcThresholdSet_iff_le f'
          (pullbackRationalPluriForms sX ν Ω) hΩ' _ hsub2' P t).2 ht
      haveI := hne
      obtain ⟨Q, hQP, hQ0⟩ := exists_coeff_sub_pullback_verticalMinimum_eq_zero f' GΞ P
      rw [← hD1def] at hQ0
      obtain ⟨Q', hQ'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (f' ⁻¹ᵁ U).ι Q).2
        (by
          rw [Scheme.Opens.range_ι]
          show f' Q.genericPoint ∈ U
          rw [hQP]; exact hηU)
      have hgp := OpenWeilRestriction.genericPoint_primeDivisorMap (f' ⁻¹ᵁ U).ι Q'
      rw [hQ'] at hgp
      have hover : f' ((f' ⁻¹ᵁ U).ι Q'.genericPoint) = P.genericPoint := by
        rw [← hgp]; exact hQP
      have hμ : 0 < P'.coeff Q' :=
        (IsSubLcOverGenericPoint.coeff_pullback_nonneg_and_pos f' P U hηU _ rfl hC hpb Q').2 hover
      have hμ' : (1 : ℝ) ≤ (P'.coeff Q' : ℝ) := by exact_mod_cast hμ
      have hle1 := coeff_le_one_of_isSubLcOver f' U hsl Q'
      simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
        DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor, smul_eq_mul,
        QDivisor.coeff_toRDivisor, hQ'] at hle1
      obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ F : Mori.PrimeDivisor C' → ℚ,
          formalSumPullback (R := ℚ) f' F Q = c • F P :=
        ⟨_, fun F => formalSumPullback_apply_of_eq' f' F Q P hQP⟩
      have hD₀Q := coeff_pullback_eq f' hqDm hD hD₀ Q (Or.inr ⟨P, hQP⟩)
      have hN'Q := coeff_pullback_eq f' hqN hNs hN' Q (Or.inr ⟨P, hQP⟩)
      rw [hc] at hD₀Q hN'Q hQ0
      have hth : (Θ'⁻).coeff Q = max (-(Θ'.coeff Q)) 0 := by
        simp [negPart_def, Finsupp.sup_apply, DivisorWithCoeffs.coeff_apply]
      have hGΞQ : GΞ.coeff Q = G'.coeff Q + (b : ℚ) * (Θ'⁻).coeff Q := by
        simp [hGΞ, DivisorWithCoeffs.coeff_apply]
      have hNP : N.coeff P = (b : ℚ)⁻¹ * (D1.coeff P - Dm.coeff P) := by
        simp [hN, DivisorWithCoeffs.coeff_apply]
      rw [hNP] at hN'Q
      have hb' : (b : ℚ) * (b : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hb0
      have hcQ : (Θ' - (b : ℚ)⁻¹ • (G' - D₀)).coeff Q + N'.coeff Q =
          Θ'.coeff Q + (Θ'⁻).coeff Q := by
        have h0 : D₀.coeff Q - (c : ℚ) * Dm.coeff P = 0 := by
          rw [hD₀Q, zsmul_eq_mul]; ring
        have h1 : N'.coeff Q - (c : ℚ) * ((b : ℚ)⁻¹ * (D1.coeff P - Dm.coeff P)) = 0 := by
          rw [hN'Q, zsmul_eq_mul]; ring
        have h2 : G'.coeff Q + (b : ℚ) * (Θ'⁻).coeff Q - (c : ℚ) * D1.coeff P = 0 := by
          rw [← hGΞQ, ← zsmul_eq_mul]; linarith
        simp only [DivisorWithCoeffs.coeff_apply, Finsupp.coe_sub, Pi.sub_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h0 h1 h2 ⊢
        linear_combination (b : ℚ)⁻¹ * h0 + h1 - (b : ℚ)⁻¹ * h2 + (Θ'⁻) Q * hb'
      have hcQR : ((Θ' - (b : ℚ)⁻¹ • (G' - D₀)).coeff Q : ℝ) + (N'.coeff Q : ℝ) =
          (Θ'.coeff Q : ℝ) + ((Θ'⁻).coeff Q : ℝ) := by exact_mod_cast hcQ
      have hnn : (0 : ℝ) ≤ (Θ'.coeff Q : ℝ) + ((Θ'⁻).coeff Q : ℝ) := by
        rw [hth]
        rcases le_total (-(Θ'.coeff Q)) 0 with h | h
        · rw [max_eq_right h]; have : (0 : ℚ) ≤ Θ'.coeff Q := by linarith
          exact_mod_cast this.trans (by simp)
        · rw [max_eq_left h]; push_cast; linarith
      by_cases ht0 : t ≤ 0
      · linarith
      · have ht0' : 0 < t := not_le.mp ht0
        nlinarith
    exact key _ le_rfl
  have : discriminant (ν ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
      (QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀)) + QDivisor.toRDivisor N') P =
      1 - lcThresholdOver (ν ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
      (QDivisor.toRDivisor (Θ' - (b : ℚ)⁻¹ • (G' - D₀)) + QDivisor.toRDivisor N') P := rfl
  linarith

end MMP.Flips
