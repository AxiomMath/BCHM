module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverGenericPoint
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.GenericallyFiniteCrepantPullback
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Sub-log-canonicity over the generic point under a generically finite base change

Let `f₁ : X₁ ⟶ Y₁` and `f₂ : X₂ ⟶ Y₂` be morphisms, `τ : Y₂ ⟶ Y₁` and `ν : X₂ ⟶ X₁` with
`ν ≫ f₁ = f₂ ≫ τ`, where `X₁` is a normal variety over a field `k` of characteristic zero and `ν`
is a proper, generically finite, surjective morphism of normal varieties. Let `K_{X₁} = div(Ω)`
for a nonzero rational top form `Ω`, `B₁` a `ℚ`-divisor with `K_{X₁} + B₁` `ℚ`-Cartier such that
`(X₁, B₁)` is sub-lc over the generic point of `Y₁`, `K_{X₂} = div(ν^*Ω)` and
`B₂ = ν^*(K_{X₁} + B₁) - K_{X₂}`. Then `(X₂, B₂)` is sub-lc over the generic point of `Y₂`.

If `U₁ ⊆ Y₁` witnesses sub-log-canonicity of `(X₁, B₁)`, then `U₂ = τ⁻¹(U₁)` witnesses that of
`(X₂, B₂)`: `f₂⁻¹(U₂) = ν⁻¹(f₁⁻¹(U₁))` is non-empty since `ν` is surjective, and every log
discrepancy of `(X₂, B₂)` over `f₂⁻¹(U₂)` is a positive integer multiple of a log discrepancy of
`(X₁, B₁)` over `f₁⁻¹(U₁)`.

## Main results

* `Flips.IsSubLcOverGenericPoint.of_isPullback`: `(X₂, B₂)` is sub-lc over the generic
  point of `Y₂`.

## Implementation notes

* [Ambro2004] assumes `f₁`, `f₂` proper surjective, `τ` finite surjective and `Y₁`, `Y₂` normal
  varieties. None of this is needed: only the commutativity `ν ≫ f₁ = f₂ ≫ τ` and the
  surjectivity of `ν` enter, so the statement is given for arbitrary schemes `Y₁`, `Y₂` and
  arbitrary morphisms `f₁`, `f₂`, `τ`.
* That `X₁` is a normal variety and `div(Ω)` a canonical divisor is part of
  `Flips.IsSubLcOverGenericPoint`, so it is not assumed separately.
* `X₂` is a `k`-scheme through `ν ≫ s_{X₁}`. *Generically finite* is the finiteness of `k(X₂)`
  over `k(X₁)`.
* The crepant pull-back `B₂ = ν^*(K_{X₁} + B₁) - K_{X₂}` is the `ℚ`-Cartier pull-back relation
  `div(ν^*Ω) + B₂ = ν^*(div(Ω) + B₁)` (`Mori.QDivisor.IsPullback`); the boundaries are
  regarded as `ℝ`-divisors through `Mori.QDivisor.toRDivisor`.
* [Ambro2004] works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004]
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips.IsSubLcOverGenericPoint

open MMP.Mori

/-- A nonempty open subscheme of a Noetherian scheme is compact. -/
private theorem compactSpace_opens' {Z : Scheme.{u}} [IsLocallyNoetherian Z] [CompactSpace Z]
    (V : Z.Opens) : CompactSpace V := by
  haveI : IsNoetherian Z := {}
  exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

/-- The dimension of the source of a generically finite dominant morphism of varieties. -/
private theorem topologicalKrullDim_eq_of_finite_functionField' {k : Type u} [Field k]
    {W W' : Scheme.{u}} {sW : W ⟶ Spec (.of k)} [IsIntegral W] [IsIntegral W']
    [LocallyOfFiniteType sW] (φ : W' ⟶ W) [IsDominant φ] [LocallyOfFiniteType (φ ≫ sW)]
    (hfin : letI := functionFieldMapAlgebra φ; Module.Finite W.functionField W'.functionField) :
    topologicalKrullDim W' = topologicalKrullDim W := by
  letI := functionFieldAlgebra sW
  letI := functionFieldAlgebra (φ ≫ sW)
  letI := functionFieldMapAlgebra φ
  haveI := isScalarTower_functionFieldMap sW φ
  haveI : Algebra.IsAlgebraic W.functionField W'.functionField := Algebra.IsAlgebraic.of_finite _ _
  have h1 := trdeg_add_eq k W.functionField (A := W'.functionField)
  rw [(trdeg_eq_zero_iff (R := W.functionField) (A := W'.functionField)).mpr inferInstance,
    add_zero] at h1
  rw [← toENat_trdeg_functionField (sX := φ ≫ sW), ← h1, toENat_trdeg_functionField (sX := sW)]

/-- Pull-back of rational forms along a composite. -/
private theorem pullbackRationalPluriForms_comp' {k : Type u} [Field k] [CharZero k]
    {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z] {sX : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType sX] (f : Y ⟶ X) (g : Z ⟶ Y) [IsDominant f]
    [IsDominant g] [LocallyOfFiniteType (f ≫ sX)] [LocallyOfFiniteType (g ≫ f ≫ sX)] {d : ℕ}
    (hX : topologicalKrullDim X = d) (hY : topologicalKrullDim Y = d)
    (hZ : topologicalKrullDim Z = d) {m : ℤ} (τ : RationalPluriForms sX d m) :
    pullbackRationalPluriForms (f ≫ sX) g (pullbackRationalPluriForms sX f τ) =
      (pullbackRationalPluriForms sX (g ≫ f) τ : RationalPluriForms (g ≫ f ≫ sX) d m) := by
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldAlgebra (g ≫ f ≫ sX)
  let := functionFieldMapAlgebra f
  let := functionFieldMapAlgebra g
  let := functionFieldMapAlgebra (g ≫ f)
  have := isScalarTower_functionFieldMap sX f
  have := isScalarTower_functionFieldMap (f ≫ sX) g
  have : IsScalarTower k X.functionField Z.functionField :=
    isScalarTower_functionFieldMap sX (g ≫ f)
  have : IsScalarTower X.functionField Y.functionField Z.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply g f a).symm
  obtain ⟨ω0, hω0⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq sX f hX hY
  obtain ⟨ω1, hω1⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq (f ≫ sX) g hY hZ
  have hω' : IsPullbackGenerator Z.functionField
      (topFormsMap k X.functionField Y.functionField d ω0) :=
    MMP.Threefold.Mori.Helpers.IsPullbackGenerator.of_span hω1 hω0.2.1 hω0.2.2
  exact MMP.Threefold.Mori.Helpers.pullbackForms_comp hω0 hω' τ

/-- The pull-back of a nonzero form along a dominant morphism of varieties of the same dimension
is nonzero (characteristic zero). -/
private theorem pullbackRationalPluriForms_ne_zero_of_dim_eq' {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {sX : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType sX] (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {d : ℕ}
    (hX : topologicalKrullDim X = d) (hY : topologicalKrullDim Y = d) {m : ℤ}
    {τ : RationalPluriForms sX d m} (hτ : τ ≠ 0) : pullbackRationalPluriForms sX f τ ≠ 0 := by
  let := functionFieldAlgebra sX
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq sX f hX hY
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldMapAlgebra f
  have := isScalarTower_functionFieldMap sX f
  intro h0
  have h0' : pullbackFormsAlong hω m τ = 0 := pullbackForms_eq hω m τ ▸ h0
  have h1 : algebraMap X.functionField Y.functionField
      ((ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) m).repr τ ()) = 0 := by
    rw [← repr_pullbackFormsAlong hω m τ, h0']
    simp
  exact repr_ne_zero_of_ne_zero _ hτ ((map_eq_zero_iff _ (algebraMap _ _).injective).mp h1)

/-- A nonzero rational top form on a normal variety of dimension `n` has a canonical divisor. -/
private theorem isCanonicalDivisor_divisorOfForm' {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0) :
    (divisorOfForm ω).IsCanonicalDivisor sX n := by
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor sX hX hn
  exact hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hX hK₀ hω)

/-- Restriction to an open commutes with `toQDivisor`. -/
private theorem restrictOpen_toQDivisor' {Z : Scheme.{u}} (V : Z.Opens) (D : Divisor Z) :
    DivisorWithCoeffs.restrictOpen V (Divisor.toQDivisor D) =
      Divisor.toQDivisor (DivisorWithCoeffs.restrictOpen V D) := by
  ext P
  simp [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toQDivisor]

private theorem restrictOpen_add' {Z : Scheme.{u}} {R : Type*} [Ring R] (V : Z.Opens)
    (D D' : DivisorWithCoeffs R Z) :
    DivisorWithCoeffs.restrictOpen V (D + D') =
      DivisorWithCoeffs.restrictOpen V D + DivisorWithCoeffs.restrictOpen V D' := by
  ext P
  simp [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_add]

private theorem restrictOpen_zsmul' {Z : Scheme.{u}} (V : Z.Opens) (m : ℤ) (D : QDivisor Z) :
    DivisorWithCoeffs.restrictOpen V (m • D) = m • DivisorWithCoeffs.restrictOpen V D := by
  ext P
  simp [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_smul]

private theorem toRDivisor_restrictOpen' {Z : Scheme.{u}} (V : Z.Opens) (D : QDivisor Z) :
    QDivisor.toRDivisor (DivisorWithCoeffs.restrictOpen V D) =
      DivisorWithCoeffs.restrictOpen V (QDivisor.toRDivisor D) := by
  ext P
  simp [DivisorWithCoeffs.coeff_restrictOpen, QDivisor.coeff_toRDivisor]

/-- The restriction of a sum of a divisor and a prime-supported one. -/
private theorem restrictOpen_toRDivisor_add' {Z : Scheme.{u}} (V : Z.Opens) (K : Divisor Z)
    (B : RDivisor Z) :
    DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor K + B) =
      Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen V K) +
        DivisorWithCoeffs.restrictOpen V B := by
  ext E
  simp [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_add,
    Divisor.coeff_toRDivisor]

/-- **Pull-back of a restricted Cartier divisor.** -/
private theorem exists_isPullback_restrictOpen' {X₁ X₂ : Scheme.{u}} [IsIntegral X₁]
    [IsLocallyNoetherian X₁] [IsNormal X₁] [IsIntegral X₂] [IsLocallyNoetherian X₂]
    [IsNormal X₂] (ν : X₂ ⟶ X₁) [IsDominant ν] (V : X₁.Opens) [Nonempty V] [CompactSpace V]
    [Nonempty (ν ⁻¹ᵁ V)] [CompactSpace (ν ⁻¹ᵁ V)] [IsDominant (ν ∣_ V)]
    {D : Divisor X₁} (hD : D.IsCartier)
    {hB : ∀ Z : irreducibleComponents X₂, ν (componentGenericPoint X₂ Z) ∉ D.supp}
    {D' : Divisor X₂} (h : D.IsPullback ν hB D') :
    ∃ hB', Divisor.IsPullback (ν ∣_ V) (DivisorWithCoeffs.restrictOpen V D) hB'
      (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ V) D') := by
  haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  haveI : IsDominant (ν ⁻¹ᵁ V).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  have hDV : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen V D) :=
    Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen hD V
  obtain ⟨Q, hQ⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant (ν ∣_ V) hDV
  have h1 := Divisor.IsPullback.comp hD (Helpers_lem_bcv_model_dlt_lc.isPullback_ι_restrictOpen V hD)
    hQ (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp ((ν ∣_ V) ≫ V.ι) D)
  have h2 := Divisor.IsPullback.comp hD h
    (Helpers_lem_bcv_model_dlt_lc.isPullback_ι_restrictOpen (ν ⁻¹ᵁ V) (h.isCartier hD))
    (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp ((ν ⁻¹ᵁ V).ι ≫ ν) D)
  have hQeq : Q = DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ V) D' :=
    h1.eq hD (Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom (morphismRestrict_ι ν V).symm h2)
  exact ⟨_, hQeq ▸ hQ⟩

/-- **A `ℚ`-divisor with a Cartier multiple has the pull-back computed from it.** -/
private theorem isPullback_of_cartier_smul' {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace X] {f : X ⟶ Y}
    {B : QDivisor Y} {m₀ : ℕ} (hm₀ : 0 < m₀) {D₀ : Divisor Y}
    (hD₀ : Divisor.toQDivisor D₀ = (m₀ : ℤ) • B) (hD₀c : D₀.IsCartier)
    (hB : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ B.supp)
    {F : Divisor X}
    (hF : D₀.IsPullback f (fun Z hZ => hB Z (by
      rwa [QDivisor.supp_eq_of_toQDivisor_eq (by exact_mod_cast hm₀.ne') hD₀] at hZ)) F) :
    B.IsPullback f hB ((m₀ : ℚ)⁻¹ • Divisor.toQDivisor F) := by
  have hm₀' : (m₀ : ℤ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hm₀q : (m₀ : ℚ) ≠ 0 := by exact_mod_cast hm₀.ne'
  intro m hm D hD hDc
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hBD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ D.supp :=
    fun Z hZ => hB Z (by rwa [QDivisor.supp_eq_of_toQDivisor_eq hm' hD] at hZ)
  refine ⟨D.pullback hDc hBD, ?_, Divisor.isPullback_pullback hDc _⟩
  have key : (m₀ : ℤ) • D = (m : ℤ) • D₀ := by
    apply Divisor.toQDivisor_injective
    rw [map_zsmul, map_zsmul, hD, hD₀, smul_smul, smul_smul, mul_comm]
  have hBD' : ∀ Z : irreducibleComponents X,
      f (componentGenericPoint X Z) ∉ ((m₀ : ℤ) • D).supp := by
    rwa [Divisor.supp_zsmul hm₀']
  have h1 := (Divisor.isPullback_pullback hDc hBD).zsmul hDc (m₀ : ℤ) hBD'
  have hB₀ : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ D₀.supp :=
    fun Z hZ => hB Z (by rwa [QDivisor.supp_eq_of_toQDivisor_eq hm₀' hD₀] at hZ)
  have h2 := (hF.zsmul hD₀c (m : ℤ) (by rwa [Divisor.supp_zsmul hm'])).of_eq key.symm
    (hB₂ := hBD')
  have h3 : (m₀ : ℤ) • D.pullback hDc hBD = (m : ℤ) • F := h1.eq (hDc.zsmul _) h2
  have h4 := congrArg Divisor.toQDivisor h3
  rw [map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h4
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_comm, ← smul_smul, ← h4, smul_smul]
  simp [hm₀q]

/-- **Pull-backs of `ℚ`-divisors restrict to opens.** -/
private theorem exists_isPullback_restrictOpen_q {X₁ X₂ : Scheme.{u}} [IsIntegral X₁]
    [IsLocallyNoetherian X₁] [IsNormal X₁] [IsIntegral X₂] [IsLocallyNoetherian X₂]
    [IsNormal X₂] (ν : X₂ ⟶ X₁) [IsDominant ν] (V : X₁.Opens) [Nonempty V] [CompactSpace V]
    [Nonempty (ν ⁻¹ᵁ V)] [CompactSpace (ν ⁻¹ᵁ V)] [IsDominant (ν ∣_ V)]
    {B : QDivisor X₁} (hq : B.IsQCartier)
    {hB : ∀ Z : irreducibleComponents X₂, ν (componentGenericPoint X₂ Z) ∉ B.supp}
    {B' : QDivisor X₂} (h : B.IsPullback ν hB B') :
    ∃ hB', QDivisor.IsPullback (ν ∣_ V) (DivisorWithCoeffs.restrictOpen V B) hB'
      (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ V) B') := by
  haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  have hm₀ := QDivisor.cartierIndex_pos hq
  obtain ⟨D₀, hD₀, hD₀c⟩ := QDivisor.isCartierDivisor_cartierIndex_smul hq
  obtain ⟨D₀', hD₀', hpb⟩ := h _ hm₀ D₀ hD₀ hD₀c
  obtain ⟨hB'', hres⟩ := exists_isPullback_restrictOpen' ν V hD₀c hpb
  have hDV : Divisor.toQDivisor (DivisorWithCoeffs.restrictOpen V D₀) =
      ((B.cartierIndex hq : ℕ) : ℤ) • DivisorWithCoeffs.restrictOpen V B := by
    rw [← restrictOpen_toQDivisor', hD₀, restrictOpen_zsmul']
  have hB' : ∀ Z : irreducibleComponents (ν ⁻¹ᵁ V),
      (ν ∣_ V) (componentGenericPoint (ν ⁻¹ᵁ V) Z) ∉
        (DivisorWithCoeffs.restrictOpen V B).supp := fun Z hZ =>
    hB'' Z (by
      rwa [QDivisor.supp_eq_of_toQDivisor_eq (by exact_mod_cast hm₀.ne') hDV])
  refine ⟨hB', ?_⟩
  have := isPullback_of_cartier_smul' hm₀ hDV
    (Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen hD₀c V) hB' hres
  have hF : Divisor.toQDivisor (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ V) D₀') =
      ((B.cartierIndex hq : ℕ) : ℤ) • DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ V) B' := by
    rw [← restrictOpen_toQDivisor', hD₀', restrictOpen_zsmul']
  rw [hF, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, inv_mul_cancel₀
    (by exact_mod_cast hm₀.ne'), one_smul] at this
  exact this

private theorem toRDivisor_toQDivisor_add' {Z : Scheme.{u}} (K : Divisor Z) (B : QDivisor Z) :
    QDivisor.toRDivisor (Divisor.toQDivisor K + B) =
      Divisor.toRDivisor K + QDivisor.toRDivisor B := by
  ext P
  simp [QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor, Divisor.coeff_toQDivisor,
    DivisorWithCoeffs.coeff_add]

/-- The coefficients of an integral divisor `N` with `N = m G` as `ℚ`-divisors. -/
private theorem coeff_eq_of_toQDivisor_eq_smul'' {X : Scheme.{u}} {N : Divisor X} {G : QDivisor X}
    {m : ℕ} (hN : Divisor.toQDivisor N = (m : ℤ) • G) (Γ : MMP.Mori.PrimeDivisor X) :
    (N.coeff Γ : ℝ) = m * (G.coeff Γ : ℝ) := by
  have h1 := congrArg (fun G : QDivisor X => G.coeff Γ) hN
  simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
    Int.cast_natCast] at h1
  exact_mod_cast h1

/-- The pull-back of a `ℚ`-Cartier `ℚ`-divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_of_isPullback_q {X₁ X₂ : Scheme.{u}}
    [IsLocallyNoetherian X₁] [IsNormal X₁] [IsLocallyNoetherian X₂] [IsNormal X₂]
    {ν : X₂ ⟶ X₁} {Q : QDivisor X₁} (hq : Q.IsQCartier)
    {hB : ∀ Z : irreducibleComponents X₂, ν (componentGenericPoint X₂ Z) ∉ Q.supp}
    {Q' : QDivisor X₂} (h : Q.IsPullback ν hB Q') :
    IsCartierCombination (QDivisor.toRDivisor Q') := by
  have hm₀ := QDivisor.cartierIndex_pos hq
  obtain ⟨D₀, hD₀, hD₀c⟩ := QDivisor.isCartierDivisor_cartierIndex_smul hq
  obtain ⟨D₀', hD₀', hpb⟩ := h _ hm₀ D₀ hD₀ hD₀c
  have eq1 : QDivisor.toRDivisor Q' =
      ∑ j : Fin 1, (((Q.cartierIndex hq : ℕ) : ℝ))⁻¹ • Divisor.toRDivisor D₀' := by
    ext Γ
    have h2 := coeff_eq_of_toQDivisor_eq_smul'' hD₀' Γ
    simp only [QDivisor.coeff_toRDivisor, Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul]
    rw [h2]
    have : ((Q.cartierIndex hq : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
    field_simp
  refine ⟨1, fun _ => (((Q.cartierIndex hq : ℕ) : ℝ))⁻¹, fun _ => D₀',
    fun _ => hpb.isCartier hD₀c, ?_⟩
  simpa only [toRDivisor_eq_mapCoeffs] using eq1

/-- The restriction of a `ℚ`-Cartier divisor to a dense open is `ℚ`-Cartier. -/
private theorem isQCartier_restrictOpen' {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    [IsNormal Z] (V : Z.Opens) [Nonempty V] [IsDominant V.ι] {Q : QDivisor Z}
    (hq : Q.IsQCartier) : QDivisor.IsQCartier (DivisorWithCoeffs.restrictOpen V Q) := by
  obtain ⟨m, hm, D, hD, hDc⟩ := (QDivisor.isQCartier_iff_exists_pos.mp hq)
  refine QDivisor.isQCartier_iff_exists_pos.mpr ⟨m, hm, ⟨DivisorWithCoeffs.restrictOpen V D, ?_,
    Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen hDc V⟩⟩
  rw [← restrictOpen_toQDivisor', hD, restrictOpen_zsmul']

/-- Log discrepancies do not depend on the structure morphism up to equality. -/
private theorem isLogDiscrepancy_congr' {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {s s' : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType s] [LocallyOfFiniteType s'] (e : s = s') (n : ℕ) (K : Divisor X)
    (D : RDivisor X) (F : Valuation X.functionField ℤᵐ⁰) (b : ℝ) :
    IsLogDiscrepancy s n K D F b ↔ IsLogDiscrepancy s' n K D F b := by
  subst e
  exact Iff.rfl

/-- Orders of a pulled-back form only depend on the morphism. -/
private theorem ordForm_pullback_congr' {k : Type u} [Field k] {X Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Z] [IsLocallyNoetherian Z]
    [LocallyOfFiniteType sX] {φ ψ : Z ⟶ X} [IsDominant φ] [IsDominant ψ]
    [LocallyOfFiniteType (φ ≫ sX)] [LocallyOfFiniteType (ψ ≫ sX)] (e : φ = ψ) {d : ℕ} {m : ℤ}
    (τ : RationalPluriForms sX d m) (E : MMP.Mori.PrimeDivisor Z) :
    E.ordForm (pullbackRationalPluriForms sX φ τ) =
      E.ordForm (pullbackRationalPluriForms sX ψ τ) := by
  subst e
  rfl

/-- The restriction of `div(ν^*Ω)` to `ν⁻¹(V)` is the divisor of the form `(ν|_V)^* Ω|_V`. -/
private theorem divisorOfForm_restrict_pullback' {k : Type u} [Field k] [CharZero k]
    {X₁ X₂ : Scheme.{u}} {sX : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂]
    (ν : X₂ ⟶ X₁) [IsDominant ν] [LocallyOfFiniteType (ν ≫ sX)]
    (hX₂ : IsNormalVariety k (ν ≫ sX))
    (V : X₁.Opens) [Nonempty V] [Nonempty (ν ⁻¹ᵁ V)] [CompactSpace V]
    [CompactSpace (ν ⁻¹ᵁ V)] [IsDominant (ν ∣_ V)] [LocallyOfFiniteType (V.ι ≫ sX)]
    [LocallyOfFiniteType ((ν ∣_ V) ≫ V.ι ≫ sX)] {n : ℕ}
    (hn : topologicalKrullDim X₁ = n) (hn₂ : topologicalKrullDim X₂ = n)
    (Ω : RationalPluriForms sX n 1) :
    haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
    haveI : IsDominant (ν ⁻¹ᵁ V).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
    DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ V) (divisorOfForm (pullbackRationalPluriForms sX ν Ω)) =
      divisorOfForm (pullbackRationalPluriForms (V.ι ≫ sX) (ν ∣_ V)
        (pullbackRationalPluriForms sX V.ι Ω)) := by
  haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  haveI : IsDominant (ν ⁻¹ᵁ V).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  have hW1 : IsNormalVariety k ((ν ⁻¹ᵁ V).ι ≫ ν ≫ sX) := hX₂.restrictOpen _
  haveI : LocallyOfFiniteType ((ν ⁻¹ᵁ V).ι ≫ ν ≫ sX) := hW1.1.toLocallyOfFiniteType
  have hV : topologicalKrullDim V = n :=
    (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq hX V).trans hn
  have hW : topologicalKrullDim (ν ⁻¹ᵁ V) = n :=
    (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq hX₂ (ν ⁻¹ᵁ V)).trans hn₂
  haveI : IsDominant ((ν ∣_ V) ≫ V.ι) := by rw [morphismRestrict_ι]; infer_instance
  haveI : LocallyOfFiniteType (((ν ⁻¹ᵁ V).ι ≫ ν) ≫ sX) :=
    (inferInstance : LocallyOfFiniteType ((ν ⁻¹ᵁ V).ι ≫ ν ≫ sX))
  haveI : LocallyOfFiniteType (((ν ∣_ V) ≫ V.ι) ≫ sX) :=
    (inferInstance : LocallyOfFiniteType ((ν ∣_ V) ≫ V.ι ≫ sX))
  rw [← Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι (ν ⁻¹ᵁ V) hn₂
    (pullbackRationalPluriForms sX ν Ω)]
  ext E
  rw [coeff_divisorOfForm, coeff_divisorOfForm,
    pullbackRationalPluriForms_comp' ν (ν ⁻¹ᵁ V).ι hn hn₂ hW Ω,
    pullbackRationalPluriForms_comp' V.ι (ν ∣_ V) hn hV hW Ω]
  exact ordForm_pullback_congr' (morphismRestrict_ι ν V).symm Ω E

/-- **Generically finite base change preserves sub-log-canonicity over the generic point.** Let
`ν : X₂ ⟶ X₁` be a proper, generically finite, surjective morphism of normal varieties over a
field of characteristic zero, `f₁ : X₁ ⟶ Y₁`, `f₂ : X₂ ⟶ Y₂` and `τ : Y₂ ⟶ Y₁` with
`ν ≫ f₁ = f₂ ≫ τ`. Let `Ω ≠ 0` be a rational top form on `X₁`, `B₁` a `ℚ`-divisor with
`div(Ω) + B₁` `ℚ`-Cartier such that `(X₁, B₁)` is sub-lc over the generic point of `Y₁`, and `B₂`
the `ℚ`-divisor with `div(ν^*Ω) + B₂ = ν^*(div(Ω) + B₁)`. Then `(X₂, B₂)` is sub-lc over the
generic point of `Y₂`. -/
@[mmp "lem_cbf_finite_base_change_sub_lc"]
public theorem of_isPullback {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (τ : Y₂ ⟶ Y₁)
    (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν] (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    (hcomm : ν ≫ f₁ = f₂ ≫ τ)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (hB₁ : IsSubLcOverGenericPoint sX₁ f₁ n (divisorOfForm Ω) (QDivisor.toRDivisor B₁))
    (B₂ : QDivisor X₂) :
    haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
    (∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂)) →
    IsSubLcOverGenericPoint (ν ≫ sX₁) f₂ n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
      (QDivisor.toRDivisor B₂) := by
  intro hpull
  obtain ⟨hB, hP⟩ := hpull
  haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
  obtain ⟨-, U₁, hne₁, hsub₁⟩ := hB₁
  unfold IsSubLcOver at hsub₁
  obtain ⟨hX₁, hK₁, -, hlog⟩ := hsub₁
  have hn : topologicalKrullDim X₁ = n := hK₁.topologicalKrullDim_eq
  have hn₂ : topologicalKrullDim X₂ = n :=
    (topologicalKrullDim_eq_of_finite_functionField' (sW := sX₁) ν hν).trans hn
  have hΩ₂ : pullbackRationalPluriForms sX₁ ν Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_dim_eq' ν hn hn₂ hΩ
  have hK₂ := isCanonicalDivisor_divisorOfForm' hX₂ hn₂ hΩ₂
  have hcc₂ : IsCartierCombination (Divisor.toRDivisor
      (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + QDivisor.toRDivisor B₂) := by
    rw [← toRDivisor_toQDivisor_add']
    exact isCartierCombination_of_isPullback_q hKB hP
  have hne₂ : Nonempty (f₂ ⁻¹ᵁ τ ⁻¹ᵁ U₁) := by
    obtain ⟨⟨x, hx⟩⟩ := hne₁
    obtain ⟨y, rfl⟩ := Surjective.surj (f := ν) x
    refine ⟨⟨y, ?_⟩⟩
    change τ (f₂ y) ∈ U₁
    have : τ (f₂ y) = f₁ (ν y) := by
      rw [← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]
    rw [this]
    exact hx
  refine ⟨hcc₂, τ ⁻¹ᵁ U₁, hne₂, ?_⟩
  have key : ∀ (g : X₂ ⟶ Y₁) (_ : ν ≫ f₁ = g) (_ : Nonempty (g ⁻¹ᵁ U₁)),
      IsSubLcOver (ν ≫ sX₁) g U₁ n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
        (DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U₁) (QDivisor.toRDivisor B₂)) := by
    intro g hg hne
    subst hg
    haveI hneV : Nonempty (f₁ ⁻¹ᵁ U₁) := hne₁
    haveI hneW : Nonempty (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁)) := hne
    haveI hdV : IsDominant (f₁ ⁻¹ᵁ U₁).ι :=
      Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
    haveI hdW : IsDominant (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁)).ι :=
      Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
    haveI : IsDominant ((ν ∣_ (f₁ ⁻¹ᵁ U₁)) ≫ (f₁ ⁻¹ᵁ U₁).ι) := by
      rw [morphismRestrict_ι]; infer_instance
    haveI hdφ : IsDominant (ν ∣_ (f₁ ⁻¹ᵁ U₁)) :=
      IsDominant.of_comp_of_isOpenImmersion (ν ∣_ (f₁ ⁻¹ᵁ U₁)) (f₁ ⁻¹ᵁ U₁).ι
    haveI : CompactSpace (f₁ ⁻¹ᵁ U₁) := compactSpace_opens' _
    haveI : CompactSpace (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁)) := compactSpace_opens' _
    haveI : LocallyOfFiniteType (ν ≫ sX₁) := hX₂.1.toLocallyOfFiniteType
    haveI : LocallyOfFiniteType ((f₁ ⁻¹ᵁ U₁).ι ≫ sX₁) := (hX₁.restrictOpen _).1.toLocallyOfFiniteType
    have hW1 : IsNormalVariety k ((ν ∣_ (f₁ ⁻¹ᵁ U₁)) ≫ (f₁ ⁻¹ᵁ U₁).ι ≫ sX₁) := by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
      exact hX₂.restrictOpen _
    haveI : LocallyOfFiniteType ((ν ∣_ (f₁ ⁻¹ᵁ U₁)) ≫ (f₁ ⁻¹ᵁ U₁).ι ≫ sX₁) :=
      hW1.1.toLocallyOfFiniteType
    have hKV : divisorOfForm (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U₁).ι Ω) =
        DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U₁) (divisorOfForm Ω) :=
      Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι _ hn Ω
    have hKW := divisorOfForm_restrict_pullback' hX₁ ν hX₂ (f₁ ⁻¹ᵁ U₁) hn hn₂ Ω
    have eQ1 : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
        (f₁ ⁻¹ᵁ U₁).ι Ω)) + DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U₁) B₁ =
        DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U₁)
          (Divisor.toQDivisor (divisorOfForm Ω) + B₁) := by
      rw [hKV, restrictOpen_add', restrictOpen_toQDivisor']
    have eQ2 : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms (
        (f₁ ⁻¹ᵁ U₁).ι ≫ sX₁) (ν ∣_ (f₁ ⁻¹ᵁ U₁))
        (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U₁).ι Ω))) +
        DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁)) B₂ =
        DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁))
          (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂) := by
      rw [← hKW, restrictOpen_add', restrictOpen_toQDivisor']
    have hq : (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
        (f₁ ⁻¹ᵁ U₁).ι Ω)) + DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U₁) B₁).IsQCartier := by
      rw [eQ1]
      exact isQCartier_restrictOpen' _ hKB
    have hpull : ∃ hB, (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
        (f₁ ⁻¹ᵁ U₁).ι Ω)) + DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U₁) B₁).IsPullback
        (ν ∣_ (f₁ ⁻¹ᵁ U₁)) hB
        (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms ((f₁ ⁻¹ᵁ U₁).ι ≫ sX₁)
          (ν ∣_ (f₁ ⁻¹ᵁ U₁)) (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U₁).ι Ω))) +
          DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁)) B₂) := by
      rw [eQ1, eQ2]
      exact exists_isPullback_restrictOpen_q ν (f₁ ⁻¹ᵁ U₁) hKB hP
    have hlemma := ProperDivisorOver.exists_isLogDiscrepancy_natCast_mul_iff hX₁ ν hX₂ hν
      (f₁ ⁻¹ᵁ U₁) Ω hΩ
    dsimp only at hlemma
    unfold IsSubLcOver
    refine ⟨hX₂, hK₂, ?_, ?_⟩
    · haveI : CompactSpace ((ν ≫ f₁) ⁻¹ᵁ U₁) := compactSpace_opens' _
      haveI : IsDominant ((ν ≫ f₁) ⁻¹ᵁ U₁).ι :=
        Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
      have h2 := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
        (Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen
          ((ν ≫ f₁) ⁻¹ᵁ U₁) hcc₂)).2
      rwa [restrictOpen_toRDivisor_add'] at h2
    · intro E₂ hE₂ F₂ hF₂ b hb
      obtain ⟨E, e, he, hEf, hEval, hiff⟩ := hlemma _ _ hq hpull E₂ hE₂
      have hEV : E.f E.E.genericPoint ∈ f₁ ⁻¹ᵁ U₁ := by
        rwa [hEf]
      let eV := RingEquiv.ofBijective (functionFieldMap (f₁ ⁻¹ᵁ U₁).ι)
        (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective (f₁ ⁻¹ᵁ U₁))
      let F : Valuation (f₁ ⁻¹ᵁ U₁ : Scheme.{u}).functionField ℤᵐ⁰ :=
        E.valuation.comap (eV.symm : _ →+* _)
      have hF : F.comap (functionFieldMap (f₁ ⁻¹ᵁ U₁).ι) = E.valuation := by
        ext x
        exact congrArg E.valuation (eV.symm_apply_apply x)
      have heq1 : (ν ∣_ (f₁ ⁻¹ᵁ U₁)) ≫ (f₁ ⁻¹ᵁ U₁).ι ≫ sX₁ =
          (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁)).ι ≫ ν ≫ sX₁ := by
        rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
      haveI : LocallyOfFiniteType ((ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁)).ι ≫ ν ≫ sX₁) :=
        (hX₂.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁))).1.toLocallyOfFiniteType
      have he0 : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
      have hbd : IsLogDiscrepancy ((ν ∣_ (f₁ ⁻¹ᵁ U₁)) ≫ (f₁ ⁻¹ᵁ U₁).ι ≫ sX₁) n
          (divisorOfForm (pullbackRationalPluriForms ((f₁ ⁻¹ᵁ U₁).ι ≫ sX₁) (ν ∣_ (f₁ ⁻¹ᵁ U₁))
            (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U₁).ι Ω)))
          (QDivisor.toRDivisor (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U₁)) B₂)) F₂
          (e * (b / e)) := by
        rw [← hKW, toRDivisor_restrictOpen', mul_div_cancel₀ _ he0]
        exact (isLogDiscrepancy_congr' heq1 n _ _ F₂ b).mpr hb
      have h3 := (hiff F F₂ hF hF₂ (b / e)).mpr hbd
      rw [hKV, toRDivisor_restrictOpen'] at h3
      have h4 := hlog E hEV F hF (b / e) h3
      have h5 : b = e * (b / e) := (mul_div_cancel₀ _ he0).symm
      rw [h5]
      exact mul_nonneg (Nat.cast_nonneg e) h4
  exact key (f₂ ≫ τ) hcomm hne₂

end MMP.Flips.IsSubLcOverGenericPoint
