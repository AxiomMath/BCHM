module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeLocalEquations
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.WitnessShrink
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeSubLc
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeLocalEquations
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.WitnessShrink
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeSubLc

/-!
# Threshold sets under a finite base change

Let `ν ≫ f₁ = f₂ ≫ τ` with `f₁ : X₁ ⟶ Y₁`, `f₂ : X₂ ⟶ Y₂`, `τ : Y₂ ⟶ Y₁` dominant and
`ν : X₂ ⟶ X₁` a proper, generically finite, surjective morphism of normal varieties over a field
of characteristic zero. Let `K_{X₁} = div(Ω)` for a nonzero rational top form `Ω`, `B₁` a
`ℚ`-divisor with `K_{X₁} + B₁` `ℚ`-Cartier, `K_{X₂} = div(ν^*Ω)` and
`B₂ = ν^*(K_{X₁} + B₁) - K_{X₂}`. Let `P₂` be a prime divisor of `Y₂`, `P₁ = τ(P₂)`,
`u ∈ k(Y₁)` with `ord_{P₁}(u) = 1` and `e = ord_{P₂}(τ^*u)`. Then
`e · S_{P₁}(f₁, B₁) ⊆ S_{P₂}(f₂, B₂)`, where `S_P(f, B)` is the set of reals `t` for which there is
an open `U ∋ η_P` with `P|_U` Cartier and `(X, B|_{f⁻¹(U)} + t f^*P_U)` sub-lc over `U`.

## Main results

* `smul_lcThresholdSet_subset_of_finiteBaseChange`: the inclusion
  `e · S_{P₁}(f₁, B₁) ⊆ S_{P₂}(f₂, B₂)`.

## Implementation notes

* The sets `S_P(f, B)` are those whose suprema define `lcThresholdOver`: a real `t` lies in
  `S_P(f, B)` when there are an open `U ∋ η_P` with `f⁻¹(U)` non-empty, the restriction `P|_U`
  Cartier, and a pull-back `P'` of `P|_U` along `f ∣_ U` with `(X, B|_{f⁻¹(U)} + t P')` sub-lc
  over `U`. The product `e · S` is the pointwise scalar multiple of the set `S`.
* In the formal statement, `X₂` is a `k`-scheme through `ν ≫ s_{X₁}`, `B₂` is given by the
  `ℚ`-Cartier pull-back relation `div(ν^*Ω) + B₂ = ν^*(div(Ω) + B₁)`, `P₁ = τ(P₂)` is the
  hypothesis `P₁.support = τ '' P₂.support`, and `e` is given by `ord_{P₂}(τ^*u) = e`.
* *Generically finite* is the finiteness of `k(X₂)` over `k(X₁)`. This finiteness, the
  normality of `X₂` as a variety and `Ω ≠ 0` make `div(ν^*Ω)` a canonical divisor of `X₂`, and
  `X₂` has the dimension of `X₁`.
* [Ambro2004] works over `ℂ` with `f₁`, `f₂` proper surjective and `τ` finite surjective; here
  `k` is any field of characteristic zero and `f₁`, `f₂`, `τ` are only dominant.
* Log discrepancies along `ν` are compared for `ℚ`-divisors
  (`ProperDivisorOver.exists_isLogDiscrepancy_natCast_mul_iff`), whereas a boundary
  `B₁|_{f₁⁻¹(U)} + t P'` of the threshold set, with `P'` a pull-back of `P₁|_U`, has a real
  coefficient `t`. The log discrepancy of a divisor over `X₁` is affine in the boundary
  (`IsDiscrepancy.sub_of_isMultiplicityAlong`), so the comparison for `t` follows from the
  comparisons for the `ℚ`-boundaries `B₁|_{f₁⁻¹(U)}` and `B₁|_{f₁⁻¹(U)} + P'`, once the divisor
  over `X₁` and the ramification index `e` attached to a divisor over `X₂` are known not to
  depend on the boundary (a normalised valuation of `k(X₁)` is determined by its `e`-th power).

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], lemma on finite base change
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero Pointwise

namespace MMP.Flips

open MMP.Mori

/-- The multiplicity of a Cartier divisor along a divisor over `X`, computed with one pull-back. -/
private theorem exists_isMultiplicityAlong_smul {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {P : Divisor X} (hP : P.IsCartier)
    {F : Valuation X.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX}
    (hX : IsNormalVariety k sX) (hF : HasNonemptyCenter k sX F) (hE : E.valuation = F) :
    ∃ ν₁ : ℝ, ∀ c : ℝ, IsMultiplicityAlong sX (c • Divisor.toRDivisor P)
      (fun _ : Fin 1 => c) (fun _ => P) F E (c * ν₁) := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : IsProper E.f := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  obtain ⟨M, hM⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f hP
  refine ⟨(M.coeff E.E : ℝ), fun c => ⟨hX, hF, hE, fun _ => hP, ?_, fun _ => M,
    fun _ => ⟨_, hM⟩, ?_⟩⟩
  · simp
  · simp

/-- **Comparison of a real boundary through two rational ones.** Let `V` and `W` be normal
varieties, `F_V` and `F_W` valuations of their function fields, and `e > 0`. Suppose that the log
discrepancies of `F_V` with respect to `D₀` and to `D₀ + P` are the `e`-th fractions of those of
`F_W` with respect to `D₀'` and `D₀' + N`, for Cartier divisors `P` and `N`. If every log
discrepancy of `F_V` with respect to `D₀ + s P` is nonnegative, so is every log discrepancy of
`F_W` with respect to `D₀' + s N`. -/
private theorem nonneg_of_comparison {k : Type u} [Field k] [PerfectField k]
    {V W : Scheme.{u}} {sV : V ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)}
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] [LocallyOfFiniteType sV]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    {n : ℕ} {KV : Divisor V} {KW : Divisor W} {D₀ : RDivisor V} {D₀' : RDivisor W}
    {P : Divisor V} {N : Divisor W} (hP : P.IsCartier) (hN : N.IsCartier) (s : ℝ) {e : ℝ}
    (he : 0 < e) {FV : Valuation V.functionField ℤᵐ⁰} {FW : Valuation W.functionField ℤᵐ⁰}
    (h0 : ∀ b, IsLogDiscrepancy sV n KV D₀ FV b ↔ IsLogDiscrepancy sW n KW D₀' FW (e * b))
    (h1 : ∀ b, IsLogDiscrepancy sV n KV (D₀ + Divisor.toRDivisor P) FV b ↔
      IsLogDiscrepancy sW n KW (D₀' + Divisor.toRDivisor N) FW (e * b))
    (hsub : ∀ b, IsLogDiscrepancy sV n KV (D₀ + s • Divisor.toRDivisor P) FV b → 0 ≤ b)
    {b' : ℝ} (hb' : IsLogDiscrepancy sW n KW (D₀' + s • Divisor.toRDivisor N) FW b') :
    0 ≤ b' := by
  obtain ⟨a', ha', rfl⟩ := hb'
  obtain ⟨-, -, hFW, E_W, ω, m, r, L, hEW, -, hwith⟩ := id ha'
  obtain ⟨ν₂, hν₂⟩ := exists_isMultiplicityAlong_smul hN hwith.1 hFW hEW
  have hm₀ : IsMultiplicityAlong sW (D₀' - (D₀' + s • Divisor.toRDivisor N))
      (fun _ : Fin 1 => -s) (fun _ => N) FW E_W (-s * ν₂) := by
    have := hν₂ (-s)
    have e1 : D₀' - (D₀' + s • Divisor.toRDivisor N) = (-s) • Divisor.toRDivisor N := by
      rw [sub_add_cancel_left, neg_smul]
    rwa [e1]
  have ha₀' : IsDiscrepancy sW n KW D₀' FW (a' - (-s * ν₂)) :=
    IsDiscrepancy.sub_of_isMultiplicityAlong ha' hm₀
  have hb₀' : IsLogDiscrepancy sW n KW D₀' FW (e * ((1 + (a' - (-s * ν₂))) / e)) :=
    ⟨_, ha₀', by field_simp⟩
  obtain ⟨aV, haV, hbV⟩ := (h0 _).mpr hb₀'
  obtain ⟨-, -, hFV, E_V, ωV, mV, rV, LV, hEV, -, hwithV⟩ := id haV
  obtain ⟨ν₁, hν₁⟩ := exists_isMultiplicityAlong_smul hP hwithV.1 hFV hEV
  have hVs : IsDiscrepancy sV n KV (D₀ + s • Divisor.toRDivisor P) FV (aV - s * ν₁) :=
    IsDiscrepancy.sub_of_isMultiplicityAlong haV (by
      have := hν₁ s
      rwa [add_sub_cancel_left])
  have hV1 : IsDiscrepancy sV n KV (D₀ + Divisor.toRDivisor P) FV (aV - 1 * ν₁) :=
    IsDiscrepancy.sub_of_isMultiplicityAlong haV (by
      rw [add_sub_cancel_left]; simpa only [one_smul] using hν₁ 1)
  have hsV := hsub _ ⟨_, hVs, rfl⟩
  obtain ⟨a'', ha'', hb''⟩ := (h1 _).mp ⟨_, hV1, rfl⟩
  have hW1 : IsDiscrepancy sW n KW (D₀' + Divisor.toRDivisor N) FW
      ((a' - (-s * ν₂)) - 1 * ν₂) :=
    IsDiscrepancy.sub_of_isMultiplicityAlong ha₀' (by
      rw [add_sub_cancel_left]; simpa only [one_smul] using hν₂ 1)
  have heq := IsDiscrepancy.eq ha'' hW1
  have hbV' : e * (1 + aV) = 1 + (a' - (-s * ν₂)) := by
    rw [← hbV]; field_simp
  have hν : ν₂ = e * ν₁ := by linarith
  have key : 1 + a' = e * (1 + (aV - s * ν₁)) := by
    linear_combination (-1) * hbV' - s * hν
  rw [key]
  exact mul_nonneg he.le hsV

/-- Powers of two normalised valuations agreeing forces the valuations and exponents to agree. -/
private theorem pow_unique {K : Type*} [Field K] {v w : Valuation K ℤᵐ⁰} {e₀ e₁ : ℕ}
    (h0 : 0 < e₀)
    (h1 : 0 < e₁) (hvw : ∀ g, v g ^ e₀ = w g ^ e₁) (hv : ∃ g, v g = WithZero.exp (-1))
    (hw : ∃ g, w g = WithZero.exp (-1)) : e₀ = e₁ ∧ v = w := by
  have key : ∀ (a b : ℤᵐ⁰) (c : ℤ) (n m : ℕ), 0 < m → a = WithZero.exp c → a ^ n = b ^ m →
      ∃ d : ℤ, b = WithZero.exp d ∧ (n : ℤ) * c = m * d := by
    intro a b c n m hm ha h
    have hb : b ≠ 0 := by
      intro hb0
      rw [hb0, zero_pow hm.ne', ha, ← WithZero.exp_nsmul] at h
      exact WithZero.exp_ne_zero h
    refine ⟨b.log, (WithZero.exp_log hb).symm, ?_⟩
    have h2 : (WithZero.exp (n • c) : ℤᵐ⁰) = WithZero.exp (m • b.log) := by
      rw [WithZero.exp_nsmul, WithZero.exp_nsmul, ← ha, h, WithZero.exp_log hb]
    simpa [nsmul_eq_mul] using WithZero.exp_injective h2
  obtain ⟨g₀, hg₀⟩ := hv
  obtain ⟨g₁, hg₁⟩ := hw
  obtain ⟨d₀, -, hd₀⟩ := key _ _ _ _ _ h1 hg₀ (hvw g₀)
  obtain ⟨d₁, -, hd₁⟩ := key _ _ _ _ _ h0 hg₁ (hvw g₁).symm
  have he : e₀ = e₁ := by
    have h0' : (e₀ : ℤ) ≠ 0 := by exact_mod_cast h0.ne'
    have h3 : (e₀ : ℤ) * (d₀ * d₁ - 1) = 0 := by linear_combination (-d₀) * hd₁ + hd₀
    have h4 : d₀ * d₁ = 1 := by
      have := (mul_eq_zero.mp h3).resolve_left h0'
      linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h4 with rfl | rfl <;> omega
  subst he
  refine ⟨rfl, Valuation.ext fun g => ?_⟩
  by_cases hg : v g = 0
  · rw [hg]
    have := hvw g
    rw [hg, zero_pow h0.ne', eq_comm] at this
    exact (pow_eq_zero_iff h0.ne').mp this |>.symm
  · obtain ⟨d, hd, hdd⟩ := key (v g) (w g) (v g).log e₀ e₀ h0 (WithZero.exp_log hg).symm (hvw g)
    have : (v g).log = d := Int.eq_of_mul_eq_mul_left (by exact_mod_cast h0.ne') hdd
    rw [hd, ← this, WithZero.exp_log hg]

/-- The valuation of a divisor over `X` takes the value `exp (-1)`. -/
private theorem exists_valuation_eq_exp_neg_one {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] (E : ProperDivisorOver k sX) :
    ∃ g : X.functionField, E.valuation g = WithZero.exp (-1) := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  obtain ⟨t, ht⟩ := exists_ord_genericPoint_eq_one E.E
  obtain ⟨g, hg⟩ := E.isBirationalMorphism.functionFieldMap_bijective.2 t
  refine ⟨g, ?_⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at ht
  change E.E.divisorialValuation (functionFieldMap E.f g) = _
  rw [hg, E.E.divisorialValuation_eq_exp_neg_ord ht0, ht]

/-- Adding a Cartier divisor to a `ℚ`-Cartier `ℚ`-divisor. -/
private theorem isQCartier_add_toQDivisor {Z : Scheme.{u}} [IsLocallyNoetherian Z] [IsNormal Z]
    {A : QDivisor Z} (hA : A.IsQCartier) {P : Divisor Z} (hP : P.IsCartier) :
    (A + Divisor.toQDivisor P).IsQCartier := by
  obtain ⟨m, hm, D, hD, hDc⟩ := QDivisor.isQCartier_iff_exists_pos.mp hA
  refine QDivisor.isQCartier_iff_exists_pos.mpr ⟨m, hm, D + (m : ℤ) • P, ?_,
    Divisor.cartierSubgroup.add_mem hDc (hP.zsmul _)⟩
  rw [map_add, hD, map_zsmul, smul_add]

/-- Additivity of the pull-back of `ℚ`-divisors for a Cartier summand. -/
private theorem isPullback_add_toQDivisor {X Z : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Z] [IsNormal Z] [IsIntegral X] [IsIntegral Z] (f : X ⟶ Z) [IsDominant f]
    {A : QDivisor Z}
    {hA : ∀ W : irreducibleComponents X, f (componentGenericPoint X W) ∉ A.supp}
    {A' : QDivisor X} (hAp : A.IsPullback f hA A') {P : Divisor Z} (hP : P.IsCartier)
    {hP' : ∀ W : irreducibleComponents X, f (componentGenericPoint X W) ∉ P.supp}
    {P'' : Divisor X} (hPp : P.IsPullback f hP' P'')
    (hS : ∀ W : irreducibleComponents X,
      f (componentGenericPoint X W) ∉ (A + Divisor.toQDivisor P).supp) :
    (A + Divisor.toQDivisor P).IsPullback f hS (A' + Divisor.toQDivisor P'') := by
  intro m hm D hD hDc
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  have hD₂c : (D - (m : ℤ) • P).IsCartier :=
    Divisor.cartierSubgroup.sub_mem hDc (hP.zsmul _)
  have hD₂ : Divisor.toQDivisor (D - (m : ℤ) • P) = (m : ℤ) • A := by
    rw [map_sub, hD, map_zsmul, smul_add]; abel
  obtain ⟨D₂', hD₂', hpb₂⟩ := hAp m hm _ hD₂ hD₂c
  refine ⟨D₂' + (m : ℤ) • P'', ?_, ?_⟩
  · rw [map_add, hD₂', map_zsmul, smul_add]
  · have h1 := Divisor.IsPullback.add hD₂c (hP.zsmul _)
      (fun W => MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant f _ W) hpb₂
      (hPp.zsmul hP (m : ℤ) (fun W =>
        MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant f _ W))
    exact h1.of_eq (by abel)

/-- A dominant morphism from an irreducible scheme maps the generic point outside the support of
every divisor with coefficients. -/
private theorem notMem_supp_of_isDominant {R : Type*} [Zero R] {X Y : Scheme.{u}}
    [IrreducibleSpace X] (f : X ⟶ Y) [IsDominant f] (D : DivisorWithCoeffs R Y)
    (Z : irreducibleComponents X) : f (componentGenericPoint X Z) ∉ D.supp := by
  intro h
  obtain ⟨E, -, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  exact map_componentGenericPoint_notMem_supp_of_isDominant f (Finsupp.single E 1 : Divisor Y) Z
    (DivisorWithCoeffs.support_subset_supp (by simp [DivisorWithCoeffs.coeff]) hmem)

/-- The sum of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_add_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D D' : RDivisor X} (h : IsCartierCombination D)
    (h' : IsCartierCombination D') : IsCartierCombination (D + D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add]

/-- A multiple of a Cartier divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_smul_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {H : Divisor X} (hHc : H.IsCartier) (η : ℝ) :
    IsCartierCombination (η • Divisor.toRDivisor H) :=
  ⟨1, fun _ => η, fun _ => H, fun _ => hHc, by simp [← toRDivisor_eq_mapCoeffs]⟩

/-- A valuation of the function field of an integral scheme descends from that of a nonempty open
subscheme. -/
private theorem exists_comap_functionFieldMap_eq {Y : Scheme.{u}} [IsIntegral Y] (V : Y.Opens)
    [Nonempty V] [IsDominant V.ι] (v : Valuation Y.functionField ℤᵐ⁰) :
    ∃ F : Valuation (V : Scheme.{u}).functionField ℤᵐ⁰,
      F.comap (functionFieldMap V.ι) = v := by
  let eV := RingEquiv.ofBijective (functionFieldMap V.ι)
    (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective V)
  refine ⟨v.comap (eV.symm : _ →+* _), ?_⟩
  ext x
  exact congrArg v (eV.symm_apply_apply x)

open IsSubLcOverGenericPoint in
/-- **Sub-log-canonicity for the pulled-back boundary.** If `(X₁, B₁|_V + s P')` is sub-lc over
`U` then `(X₂, B₂|_{ν⁻¹(V)} + s N)` is sub-lc over `U`, where `V = f₁⁻¹(U)` and `N` is the
pull-back of `P'` along `ν ∣_ V`. -/
private theorem isSubLcOver_comp_core {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂]
    {Y₁ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν]
    (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (B₂ : QDivisor X₂)
    (hpbex : ∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂))
    (U : Y₁.Opens) [Nonempty (f₁ ⁻¹ᵁ U)] (P' : Divisor (f₁ ⁻¹ᵁ U)) (hP'c : P'.IsCartier) (s : ℝ)
    (hsub : IsSubLcOver sX₁ f₁ U n (divisorOfForm Ω)
      ((QDivisor.toRDivisor B₁).restrictOpen (f₁ ⁻¹ᵁ U) + s • Divisor.toRDivisor P'))
    (N : Divisor (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U)) (hN : ∃ hB, P'.IsPullback (ν ∣_ f₁ ⁻¹ᵁ U) hB N)
    [Nonempty ((ν ≫ f₁) ⁻¹ᵁ U)] :
    IsSubLcOver (ν ≫ sX₁) (ν ≫ f₁) U n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
      ((QDivisor.toRDivisor B₂).restrictOpen (ν ⁻¹ᵁ f₁ ⁻¹ᵁ U) + s • Divisor.toRDivisor N) := by
  obtain ⟨hB, hpull⟩ := hpbex
  obtain ⟨hBN, hNp⟩ := hN
  have hsub' := hsub
  unfold IsSubLcOver at hsub'
  obtain ⟨hX₁, hK₁, -, hlog⟩ := hsub'
  have hn : topologicalKrullDim X₁ = n := hK₁.topologicalKrullDim_eq
  have hn₂ : topologicalKrullDim X₂ = n :=
    (topologicalKrullDim_eq_of_finite_functionField' (sW := sX₁) ν hν).trans hn
  have hΩ₂ : pullbackRationalPluriForms sX₁ ν Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_dim_eq' ν hn hn₂ hΩ
  have hK₂ := isCanonicalDivisor_divisorOfForm' hX₂ hn₂ hΩ₂
  have hcc₂ : IsCartierCombination (Divisor.toRDivisor
      (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + QDivisor.toRDivisor B₂) := by
    rw [← toRDivisor_toQDivisor_add']
    exact isCartierCombination_of_isPullback_q hKB hpull
  haveI hneW : Nonempty (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) := inferInstanceAs (Nonempty ((ν ≫ f₁) ⁻¹ᵁ U))
  haveI hdV : IsDominant (f₁ ⁻¹ᵁ U).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI hdW : IsDominant (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsDominant ((ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι) := by
    rw [morphismRestrict_ι]; infer_instance
  haveI hdφ : IsDominant (ν ∣_ (f₁ ⁻¹ᵁ U)) :=
    IsDominant.of_comp_of_isOpenImmersion (ν ∣_ (f₁ ⁻¹ᵁ U)) (f₁ ⁻¹ᵁ U).ι
  haveI : CompactSpace (f₁ ⁻¹ᵁ U) := compactSpace_opens' _
  haveI : CompactSpace (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) := compactSpace_opens' _
  haveI : LocallyOfFiniteType (ν ≫ sX₁) := hX₂.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType ((f₁ ⁻¹ᵁ U).ι ≫ sX₁) := (hX₁.restrictOpen _).1.toLocallyOfFiniteType
  have hW1 : IsNormalVariety k ((ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι ≫ sX₁) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact hX₂.restrictOpen _
  haveI : LocallyOfFiniteType ((ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι ≫ sX₁) :=
    hW1.1.toLocallyOfFiniteType
  have hKV : divisorOfForm (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U).ι Ω) =
      DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (divisorOfForm Ω) :=
    Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι _ hn Ω
  have hKW := divisorOfForm_restrict_pullback' hX₁ ν hX₂ (f₁ ⁻¹ᵁ U) hn hn₂ Ω
  have eQ1 : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁ =
      DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U)
        (Divisor.toQDivisor (divisorOfForm Ω) + B₁) := by
    rw [hKV, restrictOpen_add', restrictOpen_toQDivisor']
  have eQ2 : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms (
      (f₁ ⁻¹ᵁ U).ι ≫ sX₁) (ν ∣_ (f₁ ⁻¹ᵁ U))
      (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U).ι Ω))) +
      DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) B₂ =
      DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U))
        (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂) := by
    rw [← hKW, restrictOpen_add', restrictOpen_toQDivisor']
  have hq₀ : (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁).IsQCartier := by
    rw [eQ1]
    exact isQCartier_restrictOpen' _ hKB
  have hpull₀ : ∃ hB, (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁).IsPullback
      (ν ∣_ (f₁ ⁻¹ᵁ U)) hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms ((f₁ ⁻¹ᵁ U).ι ≫ sX₁)
        (ν ∣_ (f₁ ⁻¹ᵁ U)) (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U).ι Ω))) +
        DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) B₂) := by
    rw [eQ1, eQ2]
    exact exists_isPullback_restrictOpen_q ν (f₁ ⁻¹ᵁ U) hKB hpull
  have hNc : N.IsCartier := hNp.isCartier hP'c
  have hq₁ : (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁ +
        Divisor.toQDivisor P')).IsQCartier := by
    rw [← add_assoc]
    exact isQCartier_add_toQDivisor hq₀ hP'c
  have hpull₁ : ∃ hB, (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁
      (f₁ ⁻¹ᵁ U).ι Ω)) + (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) B₁ +
        Divisor.toQDivisor P')).IsPullback
      (ν ∣_ (f₁ ⁻¹ᵁ U)) hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms ((f₁ ⁻¹ᵁ U).ι ≫ sX₁)
        (ν ∣_ (f₁ ⁻¹ᵁ U)) (pullbackRationalPluriForms sX₁ (f₁ ⁻¹ᵁ U).ι Ω))) +
        (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) B₂ + Divisor.toQDivisor N)) := by
    rw [← add_assoc, ← add_assoc]
    obtain ⟨hB0, h0⟩ := hpull₀
    exact ⟨_, isPullback_add_toQDivisor (ν ∣_ (f₁ ⁻¹ᵁ U)) h0 hP'c hNp
      (fun Z => notMem_supp_of_isDominant (ν ∣_ (f₁ ⁻¹ᵁ U)) _ Z)⟩
  have heq1 : (ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι ≫ sX₁ =
      (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁ := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  haveI : LocallyOfFiniteType ((ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁) :=
    (hX₂.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U))).1.toLocallyOfFiniteType
  have hlemma := ProperDivisorOver.exists_isLogDiscrepancy_natCast_mul_iff hX₁ ν hX₂ hν
    (f₁ ⁻¹ᵁ U) Ω hΩ
  dsimp only at hlemma
  unfold IsSubLcOver
  refine ⟨hX₂, hK₂, ?_, ?_⟩
  · haveI : CompactSpace ((ν ≫ f₁) ⁻¹ᵁ U) := compactSpace_opens' _
    haveI : IsDominant ((ν ≫ f₁) ⁻¹ᵁ U).ι :=
      Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
    have h1 := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen
      ((ν ≫ f₁) ⁻¹ᵁ U) hcc₂
    have h2 := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
      h1).2
    rw [restrictOpen_toRDivisor_add'] at h2
    have h3 := isCartierCombination_add_aux h2 (isCartierCombination_smul_aux hNc s)
    convert h3 using 1
    exact (add_assoc _ _ _).symm
  · intro E₂ hE₂ F₂ hF₂ b hb
    obtain ⟨E₀, e₀, he₀, hEf₀, hEval₀, hiff₀⟩ := hlemma _ _ hq₀ hpull₀ E₂ hE₂
    obtain ⟨E₁, e₁, he₁, hEf₁, hEval₁, hiff₁⟩ := hlemma _ _ hq₁ hpull₁ E₂ hE₂
    obtain ⟨hee, hEE⟩ := pow_unique he₀ he₁ (fun g => (hEval₀ g).symm.trans (hEval₁ g))
      (exists_valuation_eq_exp_neg_one E₀) (exists_valuation_eq_exp_neg_one E₁)
    subst hee
    have hEV : E₀.f E₀.E.genericPoint ∈ f₁ ⁻¹ᵁ U := by rwa [hEf₀]
    obtain ⟨F, hF⟩ := exists_comap_functionFieldMap_eq (f₁ ⁻¹ᵁ U) E₀.valuation
    have hF' : F.comap (functionFieldMap (f₁ ⁻¹ᵁ U).ι) = E₁.valuation := hF.trans hEE
    have h0 : ∀ b, IsLogDiscrepancy ((f₁ ⁻¹ᵁ U).ι ≫ sX₁) n
        (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (divisorOfForm Ω))
        (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (QDivisor.toRDivisor B₁)) F b ↔
        IsLogDiscrepancy ((ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁) n
          (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U))
            (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)))
          (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) (QDivisor.toRDivisor B₂)) F₂
          ((e₀ : ℝ) * b) := by
      intro b
      have := hiff₀ F F₂ hF hF₂ b
      rw [hKV, toRDivisor_restrictOpen', ← hKW, toRDivisor_restrictOpen'] at this
      exact this.trans (isLogDiscrepancy_congr' heq1 n _ _ F₂ _)
    have h1 : ∀ b, IsLogDiscrepancy ((f₁ ⁻¹ᵁ U).ι ≫ sX₁) n
        (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (divisorOfForm Ω))
        (DivisorWithCoeffs.restrictOpen (f₁ ⁻¹ᵁ U) (QDivisor.toRDivisor B₁) +
          Divisor.toRDivisor P') F b ↔
        IsLogDiscrepancy ((ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁) n
          (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U))
            (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)))
          (DivisorWithCoeffs.restrictOpen (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) (QDivisor.toRDivisor B₂) +
            Divisor.toRDivisor N) F₂ ((e₀ : ℝ) * b) := by
      intro b
      have := hiff₁ F F₂ hF' hF₂ b
      rw [hKV, map_add, QDivisor.toRDivisor_toQDivisor, toRDivisor_restrictOpen', ← hKW,
        map_add, QDivisor.toRDivisor_toQDivisor, toRDivisor_restrictOpen'] at this
      exact this.trans (isLogDiscrepancy_congr' heq1 n _ _ F₂ _)
    exact nonneg_of_comparison (sV := (f₁ ⁻¹ᵁ U).ι ≫ sX₁)
      (sW := (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι ≫ ν ≫ sX₁) hP'c hNc s (e := (e₀ : ℝ))
      (by exact_mod_cast he₀) h0 h1 (fun b hb' => hlog E₀ hEV F hF b hb') hb

/-- The same with the composite `ν ≫ f₁` replaced by an equal morphism `g`. -/
private theorem isSubLcOver_comp_core' {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂]
    {Y₁ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν]
    (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (B₂ : QDivisor X₂)
    (hpbex : ∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂))
    (U : Y₁.Opens) [Nonempty (f₁ ⁻¹ᵁ U)] (P' : Divisor (f₁ ⁻¹ᵁ U)) (hP'c : P'.IsCartier) (s : ℝ)
    (hsub : IsSubLcOver sX₁ f₁ U n (divisorOfForm Ω)
      ((QDivisor.toRDivisor B₁).restrictOpen (f₁ ⁻¹ᵁ U) + s • Divisor.toRDivisor P'))
    (g : X₂ ⟶ Y₁) (hg : ν ≫ f₁ = g) [Nonempty (g ⁻¹ᵁ U)]
    (hh : g ⁻¹ᵁ U ≤ ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) :
    ∃ N : Divisor (g ⁻¹ᵁ U),
      (∃ hB, P'.IsPullback (ν.resLE (f₁ ⁻¹ᵁ U) (g ⁻¹ᵁ U) hh) hB N) ∧
      IsSubLcOver (ν ≫ sX₁) g U n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
        ((QDivisor.toRDivisor B₂).restrictOpen (g ⁻¹ᵁ U) + s • Divisor.toRDivisor N) := by
  subst hg
  haveI : Nonempty (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) := inferInstanceAs (Nonempty ((ν ≫ f₁) ⁻¹ᵁ U))
  haveI : IsDominant (ν ∣_ (f₁ ⁻¹ᵁ U)) := by
    haveI : IsDominant (f₁ ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
    haveI : IsDominant ((ν ∣_ (f₁ ⁻¹ᵁ U)) ≫ (f₁ ⁻¹ᵁ U).ι) := by
      rw [morphismRestrict_ι]
      haveI : IsDominant (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)).ι :=
        Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
      infer_instance
    exact IsDominant.of_comp_of_isOpenImmersion (ν ∣_ (f₁ ⁻¹ᵁ U)) (f₁ ⁻¹ᵁ U).ι
  haveI : CompactSpace (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) := IsSubLcOverGenericPoint.compactSpace_opens' _
  obtain ⟨N, hN⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant (ν ∣_ (f₁ ⁻¹ᵁ U)) hP'c
  refine ⟨N, ?_, isSubLcOver_comp_core f₁ ν hX₂ hν Ω hΩ B₁ hKB B₂ hpbex U P' hP'c s hsub N
    ⟨_, hN⟩⟩
  show ∃ hB, P'.IsPullback (ν.resLE (f₁ ⁻¹ᵁ U) (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) hh) hB N
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  exact ⟨_, hN⟩

/-- **Sub-log-canonicity over the smaller open.** If `(X₁, B₁|_V + s P')` is sub-lc over `U` and
the relation of `ℝ`-Cartier pull-backs along `ν : f₂⁻¹(U') ⟶ f₁⁻¹(U)` holds for every multiple of
`P'` (with `ν^* P' = e P₂'`), then `(X₂, B₂|_{f₂⁻¹(U')} + e s P₂')` is sub-lc over `U'`. -/
private theorem isSubLcOver_of_isRCartierPullback {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂] [CompactSpace X₂]
    {Y₁ : Scheme.{u}} {Y₂ : Scheme.{u}}
    (f₁ : X₁ ⟶ Y₁) [IsDominant f₁] (f₂ : X₂ ⟶ Y₂) [IsDominant f₂]
    (τ : Y₂ ⟶ Y₁) (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν]
    (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    (hcomm : ν ≫ f₁ = f₂ ≫ τ)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (B₂ : QDivisor X₂)
    (hpbex : ∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂))
    (U : Y₁.Opens) (U' : Y₂.Opens) (hUU' : U' ≤ τ ⁻¹ᵁ U)
    [Nonempty (f₁ ⁻¹ᵁ U)] [Nonempty (f₂ ⁻¹ᵁ U')]
    (P' : Divisor (f₁ ⁻¹ᵁ U)) (hP'c : P'.IsCartier) (P₂' : Divisor (f₂ ⁻¹ᵁ U')) (e : ℤ) (s : ℝ)
    (hRC : ∀ r : ℝ, ∃ h : f₂ ⁻¹ᵁ U' ≤ ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U),
      IsRCartierPullback (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ U') h)
        ((Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B₁).restrictOpen
          (f₁ ⁻¹ᵁ U) + r • Divisor.toRDivisor P')
        ((Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) +
            QDivisor.toRDivisor B₂).restrictOpen (f₂ ⁻¹ᵁ U') +
          ((e : ℝ) * r) • Divisor.toRDivisor P₂'))
    (hsub : IsSubLcOver sX₁ f₁ U n (divisorOfForm Ω)
      ((QDivisor.toRDivisor B₁).restrictOpen (f₁ ⁻¹ᵁ U) + s • Divisor.toRDivisor P')) :
    IsSubLcOver (ν ≫ sX₁) f₂ U' n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
      ((QDivisor.toRDivisor B₂).restrictOpen (f₂ ⁻¹ᵁ U') +
        ((e : ℝ) * s) • Divisor.toRDivisor P₂') := by
  obtain ⟨h, hRC0⟩ := hRC 0
  obtain ⟨h', hRC1⟩ := hRC 1
  have h₂ : f₂ ⁻¹ᵁ U' ≤ (f₂ ≫ τ) ⁻¹ᵁ U := f₂.preimage_mono hUU'
  have hg : (f₂ ≫ τ) ⁻¹ᵁ U ≤ ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U) := by
    intro x hx
    change f₁ (ν x) ∈ U
    have : f₁ (ν x) = τ (f₂ x) := by
      rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
    rw [this]
    exact hx
  obtain ⟨x₀⟩ := ‹Nonempty (f₂ ⁻¹ᵁ U')›
  haveI : Nonempty ((f₂ ≫ τ) ⁻¹ᵁ U) := ⟨⟨x₀.1, h₂ x₀.2⟩⟩
  haveI hneW : Nonempty (ν ⁻¹ᵁ (f₁ ⁻¹ᵁ U)) := ⟨⟨x₀.1, h x₀.2⟩⟩
  obtain ⟨N, hNp, hcore⟩ := isSubLcOver_comp_core' f₁ ν hX₂ hν Ω hΩ B₁ hKB B₂ hpbex U P' hP'c s
    hsub (f₂ ≫ τ) hcomm hg
  obtain ⟨hBN, hNp'⟩ := hNp
  have hNc : N.IsCartier := hNp'.isCartier hP'c
  haveI hdj : IsDominant (X₂.homOfLE h₂) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  have hQ := isPullback_comapDomain' (X₂.homOfLE h₂) hNc
  haveI : IsDominant (ν.resLE (f₁ ⁻¹ᵁ U) ((f₂ ≫ τ) ⁻¹ᵁ U) hg) :=
    isDominant_resLE ν _ _ ⟨x₀.1, h₂ x₀.2⟩ hg
  have hcomp := Divisor.IsPullback.comp hP'c hNp' hQ
    (fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z)
  have hmor : X₂.homOfLE h₂ ≫ ν.resLE (f₁ ⁻¹ᵁ U) ((f₂ ≫ τ) ⁻¹ᵁ U) hg =
      ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ U') h := by
    rw [← cancel_mono (f₁ ⁻¹ᵁ U).ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.homOfLE_ι, Scheme.Hom.resLE_comp_ι]
  haveI : CompactSpace (f₂ ⁻¹ᵁ U') := compactSpace_opens _
  haveI : IsDominant (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ U') h) :=
    isDominant_resLE ν _ _ ⟨x₀.1, x₀.2⟩ h
  have hPb : IsRCartierPullback (ν.resLE (f₁ ⁻¹ᵁ U) (f₂ ⁻¹ᵁ U') h) (Divisor.toRDivisor P')
      (Divisor.toRDivisor (comapLE h₂ N)) :=
    ⟨1, fun _ => 1, fun _ => P', fun _ => comapLE h₂ N, fun _ => hP'c, by simp,
      fun _ => ⟨_, isPullback_of_hom_eq hmor
        (fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z) hcomp⟩, by simp⟩
  have hA0 := hRC0
  simp only [zero_smul, add_zero, mul_zero] at hA0
  have hsum := IsRCartierPullback.smul_add_smul hA0 hPb 1 1
  simp only [one_smul] at hsum
  simp only [one_smul, mul_one] at hRC1
  have heq := IsRCartierPullback.eq _ hsum hRC1
  have hstar : Divisor.toRDivisor (comapLE h₂ N) = (e : ℝ) • Divisor.toRDivisor P₂' :=
    add_left_cancel heq
  have hres : IsSubLcOver (ν ≫ sX₁) f₂ U' n
      (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
      (comapLE h₂ (DivisorWithCoeffs.restrictOpen ((f₂ ≫ τ) ⁻¹ᵁ U) (QDivisor.toRDivisor B₂) +
        s • Divisor.toRDivisor N)) :=
    IsSubLcOver.restrict_of_le (sX := ν ≫ sX₁) (f := f₂) (U := τ ⁻¹ᵁ U) (U' := U') hUU'
      (n := n) (K := divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) hcore
  have h3 : comapLE h₂ (DivisorWithCoeffs.restrictOpen ((f₂ ≫ τ) ⁻¹ᵁ U) (QDivisor.toRDivisor B₂) +
        s • Divisor.toRDivisor N) =
      DivisorWithCoeffs.restrictOpen (f₂ ⁻¹ᵁ U') (QDivisor.toRDivisor B₂) +
        ((e : ℝ) * s) • Divisor.toRDivisor P₂' := by
    rw [restrictOpen_eq_comapLE' (QDivisor.toRDivisor B₂) h₂, mul_comm, mul_smul, ← hstar]
    ext E
    simp only [comapLE, DivisorWithCoeffs.coeff_apply, Finsupp.comapDomain_apply,
      Finsupp.add_apply, Finsupp.smul_apply, Divisor.coeff_toRDivisor, smul_eq_mul]
    rfl
  rwa [h3] at hres

/-- **The threshold set of a finite base change contains `e` times the original one.** Let
`ν ≫ f₁ = f₂ ≫ τ` with `f₁`, `f₂`, `τ` dominant and `ν` a proper, generically finite, surjective
morphism of normal varieties over a field of characteristic zero, `Ω ≠ 0` a rational top form on
`X₁`, `B₁` a `ℚ`-divisor with `div(Ω) + B₁` `ℚ`-Cartier and `B₂` the `ℚ`-divisor with
`div(ν^*Ω) + B₂ = ν^*(div(Ω) + B₁)`. Let `P₂` be a prime divisor of `Y₂`, `P₁ = τ(P₂)`,
`u ∈ k(Y₁)` with `ord_{P₁}(u) = 1` and `e = ord_{P₂}(τ^*u)`. Then `e · S_{P₁}(f₁, B₁)` is contained
in `S_{P₂}(f₂, B₂)`. -/
@[mmp "lem_cbf_finite_base_change_threshold_mul_subset"]
public theorem smul_lcThresholdSet_subset_of_finiteBaseChange {k : Type u} [Field k] [CharZero k]
    {X₁ : Scheme.{u}} {sX₁ : X₁ ⟶ Spec (.of k)} [IsIntegral X₁] [IsLocallyNoetherian X₁]
    [IsNormal X₁] [CompactSpace X₁] [LocallyOfFiniteType sX₁]
    {X₂ : Scheme.{u}} [IsIntegral X₂] [IsLocallyNoetherian X₂] [IsNormal X₂]
    {Y₁ : Scheme.{u}} [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁]
    {Y₂ : Scheme.{u}} [IsIntegral Y₂] [IsLocallyNoetherian Y₂] [IsNormal Y₂]
    (f₁ : X₁ ⟶ Y₁) [IsDominant f₁] (f₂ : X₂ ⟶ Y₂) [IsDominant f₂]
    (τ : Y₂ ⟶ Y₁) [IsDominant τ] (ν : X₂ ⟶ X₁) [IsProper ν] [Surjective ν]
    (hX₂ : IsNormalVariety k (ν ≫ sX₁))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X₁.functionField X₂.functionField)
    (hcomm : ν ≫ f₁ = f₂ ≫ τ)
    {n : ℕ} (Ω : RationalPluriForms sX₁ n 1) (hΩ : Ω ≠ 0)
    (B₁ : QDivisor X₁) (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsQCartier)
    (B₂ : QDivisor X₂)
    (P₂ : Mori.PrimeDivisor Y₂) (P₁ : Mori.PrimeDivisor Y₁) (hP : P₁.support = τ '' P₂.support)
    (u : Y₁.functionField) (hu : Y₁.ord u P₁.genericPoint = 1)
    {e : ℤ} (he : Y₂.ord (functionFieldMap τ u) P₂.genericPoint = e) :
    haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
    (∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + B₁).IsPullback ν hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω)) + B₂)) →
    (e : ℝ) •
      {t : ℝ | ∃ (U : Y₁.Opens) (_ : P₁.genericPoint ∈ U) (_ : Nonempty (f₁ ⁻¹ᵁ U))
        (_ : Divisor.IsCartier
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)))
        (hB : ∀ Z : irreducibleComponents (f₁ ⁻¹ᵁ U),
          (f₁ ∣_ U) (componentGenericPoint (f₁ ⁻¹ᵁ U) Z) ∉
            DivisorWithCoeffs.supp
              (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)))
        (P' : Divisor (f₁ ⁻¹ᵁ U)),
          Divisor.IsPullback (f₁ ∣_ U)
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₁ 1 : Divisor Y₁)) hB P' ∧
            IsSubLcOver sX₁ f₁ U n (divisorOfForm Ω)
              ((QDivisor.toRDivisor B₁).restrictOpen (f₁ ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} ⊆
      {t : ℝ | ∃ (U : Y₂.Opens) (_ : P₂.genericPoint ∈ U) (_ : Nonempty (f₂ ⁻¹ᵁ U))
        (_ : Divisor.IsCartier
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₂ 1 : Divisor Y₂)))
        (hB : ∀ Z : irreducibleComponents (f₂ ⁻¹ᵁ U),
          (f₂ ∣_ U) (componentGenericPoint (f₂ ⁻¹ᵁ U) Z) ∉
            DivisorWithCoeffs.supp
              (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₂ 1 : Divisor Y₂)))
        (P' : Divisor (f₂ ⁻¹ᵁ U)),
          Divisor.IsPullback (f₂ ∣_ U)
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P₂ 1 : Divisor Y₂)) hB P' ∧
            IsSubLcOver (ν ≫ sX₁) f₂ U n (divisorOfForm (pullbackRationalPluriForms sX₁ ν Ω))
              ((QDivisor.toRDivisor B₂).restrictOpen (f₂ ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} := by
  haveI : CompactSpace X₂ := QuasiCompact.compactSpace_of_compactSpace ν
  intro hpbex
  rintro _ ⟨s, ⟨U₀, hηU₀, hne₀, hC₀, hB₀, P₀, hpb₀, hsub₀⟩, rfl⟩
  obtain ⟨-, U₁, U₂, hη₁, hU₂τ, hη₂, -, hC₁, hC₂, hmain⟩ :=
    exists_isRCartierPullback_of_finiteBaseChange f₁ f₂ τ ν hcomm Ω B₁ hKB B₂ P₂ P₁ hP u hu he
      hpbex
  have hη : τ P₂.genericPoint = P₁.genericPoint :=
    map_genericPoint_eq_of_support_eq_image τ P₂ P₁ hP
  obtain ⟨hne, hC, hB, P', hpb, hsub⟩ := IsSubLcOver.exists_isPullback_of_le sX₁ f₁ n
    (divisorOfForm Ω) (QDivisor.toRDivisor B₁) P₁ s (U := U₀) (U' := U₀ ⊓ U₁) inf_le_left
    ⟨hηU₀, hη₁⟩ hC₀ hB₀ P₀ hpb₀ hsub₀
  have hP'c : P'.IsCartier := hpb.isCartier hC
  have hη₂' : P₂.genericPoint ∈ U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁) :=
    ⟨hη₂, by
      show τ P₂.genericPoint ∈ U₀ ⊓ U₁
      rw [hη]
      exact ⟨hηU₀, hη₁⟩⟩
  haveI hnU₂ : Nonempty U₂ := ⟨⟨_, hη₂⟩⟩
  haveI hnU' : Nonempty (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁) : Y₂.Opens) := ⟨⟨_, hη₂'⟩⟩
  obtain ⟨x, hx⟩ := (inferInstance : IsDominant f₂).denseRange.exists_mem_open
    (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁)).isOpen ⟨_, hη₂'⟩
  haveI hne₂ : Nonempty (f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁))) := ⟨⟨x, hx⟩⟩
  haveI : IsDominant (Y₂.homOfLE (inf_le_left : U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁) ≤ U₂)) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  have hC' : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁))
      (Finsupp.single P₂ 1 : Divisor Y₂)) := by
    rw [restrictOpen_eq_comapLE (Finsupp.single P₂ 1 : Divisor Y₂) inf_le_left]
    exact isCartier_comapDomain (Y₂.homOfLE inf_le_left) hC₂
  haveI : IsDominant (f₂ ∣_ (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁))) :=
    isDominant_morphismRestrict f₂ _
  haveI : CompactSpace (f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁))) := compactSpace_opens _
  have hB₂ : ∀ Z : irreducibleComponents (f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁))),
      (f₂ ∣_ (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁))) (componentGenericPoint
        (f₂ ⁻¹ᵁ (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁))) Z) ∉
        DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁))
          (Finsupp.single P₂ 1 : Divisor Y₂)) :=
    fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z
  obtain ⟨P₂', hpb₂⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant
    (f₂ ∣_ (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁))) hC'
  have hRC := fun r : ℝ => hmain (U₀ ⊓ U₁) inf_le_right ⟨hηU₀, hη₁⟩ r hB P' hpb hB₂ P₂' hpb₂
  have hfin := isSubLcOver_of_isRCartierPullback f₁ f₂ τ ν hX₂ hν hcomm Ω hΩ B₁ hKB B₂ hpbex
    (U₀ ⊓ U₁) (U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁)) inf_le_right P' hP'c P₂' e s hRC hsub
  exact ⟨U₂ ⊓ τ ⁻¹ᵁ (U₀ ⊓ U₁), hη₂', hne₂, hC', hB₂, P₂', hpb₂, hfin⟩

end MMP.Flips
