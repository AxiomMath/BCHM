module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearDivisor
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.AdjunctionBoundary
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Recurrent
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyLogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.DeRham.RationalForms.FormDivisor
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearTransitive
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.ModelFloorNormal
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.TransportCartier
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.CartierMultiples
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.SectionLift
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.RestrictedSection
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.TransportSection
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
# Nonvanishing for a plt datum at rational approximations of `B`

Let `X` be a smooth projective complex variety of dimension `n + 1`, `S` a prime divisor on `X`,
`B ≥ 0` an `ℝ`-divisor and `A₀` an ample `ℚ`-divisor, and let `D` be a `BCHM.NonvanishingPltDatum`
for `(X, S, B, A₀)`: a rational top form `σ` with `K_X = div_X(σ)`, the residue `ρ = Res_S σ` of
`σ` along `S`, an ample `ℚ`-divisor `H`, a constant `α > 0`, an ample `ℚ`-divisor `A = A' / a` with
`A ∼_ℚ A₀`, `A'` a divisor and `a ≥ 2` an integer, and birational contractions `φᵢ : X ⤏ Yᵢ` for
`i = 1, …, l`. Write `Δ(B', t) = S + A + B' + t H`, and call `(B', t)` admissible when `B'` is
supported on the components of `B`, `t ≤ 1` and `‖B' - B‖ < α t`, where `‖·‖` is the largest
absolute value of a coefficient. An index `i` is recurrent if for every `δ > 0` some log terminal
model of `K_X + Δ(B', t)`, for an admissible `(B', t)` with `t < δ`, agrees with `φᵢ` near `S`.
Assume the existence of log terminal models in dimension `n + 1`. Let `P₁, …, P_r` be the
components of `B`, so that the space `V₀` of `ℝ`-divisors supported on `P₁, …, P_r` is `ℝ^r`. Let
`δ₀ ∈ (0, 1]` be such that, for every admissible `(B', t)` with `t < δ₀`, every log terminal model
of `K_X + Δ(B', t)` agrees near `S` with `φᵢ` for some recurrent index `i`.

For every recurrent `i` let `ψᵢ : X ⤏ Zᵢ` be a log terminal model of `K_X + Δ(Bⁱ, tⁱ)` for an
admissible `(Bⁱ, tⁱ)` agreeing with `φᵢ` near `S`, and `Tᵢ = ψᵢ_* S`. Put `K_{Zᵢ} = ψᵢ_* K_X`, let
`K_{Tᵢ} = div_{Tᵢ}(ρ_{Tᵢ})` for the rational top form `ρ_{Tᵢ}` on `Tᵢ` corresponding to `ρ`, and
let `Ψᵢ(B'')` be the boundary on `Tᵢ` given by adjunction from an `ℝ`-divisor `B''` on `X`, so that
`(K_{Zᵢ} + Tᵢ + ψᵢ_*(A + B''))|_{Tᵢ} = K_{Tᵢ} + Ψᵢ(B'')`. Let `Q ⊆ ℝ^r` and integers `bᵢ, cᵢ ≥ 1`
be such that

* for every `B'' ∈ Q ∩ ℚ^r` and every integer `s ≥ 1` with `s (K_{Tᵢ} + Ψᵢ(B''))` Cartier, the
  divisor `bᵢ s (K_{Tᵢ} + Ψᵢ(B''))` is free;
* for every `B'' ∈ V₀` and every integer `s ≥ 1` with `s (K_{Zᵢ} + ψᵢ_*(S + A + B''))` integral,
  the divisor `cᵢ s (K_{Zᵢ} + ψᵢ_*(S + A + B''))` is Cartier.

Put `M = 2 a ∏ᵢ bᵢ ∏ᵢ cᵢ`, the products over the recurrent indices. If `ε` is a rational number
with `0 < ε < δ₀` and `A - ε H` ample, `C ∈ Q ∩ ℚ^r`, and `m ≥ 1` is divisible by `M` with
`(m / M) C` integral and `‖C - B‖ < α ε / m`, then `H⁰(X, 𝒪_X(m(K_X + S + A + C))) ≠ 0`.

## Main results

* `BCHM.NonvanishingPltDatum.divisorialSubmodule_roundDown_smul_ne_bot`: the nonvanishing
  `H⁰(X, 𝒪_X(m(K_X + S + A + C))) ≠ 0`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, and log
terminal models are over `Spec ℂ`, of dimension `n + 1`. The existence of log terminal models in
the dimension of `X` is `BCHM.ExistenceOfLogTerminalModels (n + 1)`, under which
`BCHM.NonvanishingPltDatum.exists_isLogTerminalModel` produces a log terminal model of
`K_X + Δ(C, ε / m)`. As in `BCHM.NonvanishingPltDatum.IsRecurrent`, `(B', t)` is admissible when
`B'.support ⊆ B.support`, `t ≤ 1` and `Mori.DivisorWithCoeffs.supNorm (B' - B) < α * t`, and a
model `ψ` agrees with `φᵢ` near `S` when `Yᵢ` is nonempty, `φᵢ` is dominant and
`BCHM.RationalMap.AgreesNear` holds for `φᵢ`, `ψ` and `S`.

The models `ψᵢ`, the admissible pairs `(Bⁱ, tⁱ)`, the prime divisors `Tᵢ = ψᵢ_* S`, each with
normal reduced subscheme, and the integers `bᵢ`, `cᵢ` are families indexed by the recurrent
indices, the subtype `{i // D.IsRecurrent i}`.

The identification `V₀ = ℝ^r` is a map `P : Fin r → Mori.PrimeDivisor X` into the components of
`B`; a point `x ∈ ℝ^r` is the divisor `∑ₖ xₖ Pₖ`, and `x ∈ ℚ^r` when every `xₖ` is rational.
`BCHM.NonvanishingPltDatum.divisorialSubmodule_roundDown_smul_ne_bot` only needs `∑ₖ xₖ Pₖ` to be
supported on the components of `B`, so `P` need not be injective or surjective onto the components
of `B`.

The positivity of `δ₀`, `ε`, `m`, `bᵢ` and `cᵢ` is not assumed: `‖C - B‖ < α ε / m` forces `ε > 0`,
`m ≠ 0` and `δ₀ > ε`, and `M ∣ m` with `m ≠ 0` forces `M ≠ 0`, so every `bᵢ` and every `cᵢ` is
nonzero. An `ℝ`-divisor `E` is integral when `E` is the image of a divisor, and Cartier when `E` is
the image of a Cartier divisor. Freeness is `Fourfold.IsRelativelyFreeDivisor` over `Spec ℂ`.

The adjunction boundary `Ψᵢ(B'')` and the form `ρ_{Tᵢ}` are given by
`BCHM.NonvanishingPltDatum.IsAdjunctionBoundary`, and the freeness of `bᵢ s (K_{Tᵢ} + Ψᵢ(B''))` is
asked for every triple `(σ_Z, ρ_T, Θ)` of rational top forms on `Zᵢ` and `Tᵢ` and an `ℝ`-divisor on
`Tᵢ` satisfying `BCHM.NonvanishingPltDatum.IsAdjunctionBoundary`. Following [BCHM],
`K_{Zᵢ} = ψᵢ_* K_X`, so `K_{Zᵢ} + ψᵢ_*(S + A + B'') = ψᵢ_*(K_X + S + A + B'')`. The sections of
`𝒪_X(D)` for an integral `ℝ`-divisor `D` are the sections of `𝒪_X(⌊D⌋)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing), proof of
  Lemma 5.2, last two paragraphs
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

section Aux

private theorem supNorm_nonneg_sec {X : Scheme.{0}} (E : RDivisor X) :
    0 ≤ DivisorWithCoeffs.supNorm E := by
  unfold DivisorWithCoeffs.supNorm
  exact NNReal.coe_nonneg _

/-- A birational rational map is dominant. -/
private theorem isDominant_of_isBirational_sec {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    (h : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := h
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr e.isDominant_toPartialMap_hom

/-- The coefficients of `∑ₖ xₖ Pₖ`, multiplied by `m / d` for `d ∣ M ∣ m`, are integers if the
`(m / M) xₖ` are. -/
private theorem exists_int_mul_apply_sum_single {X : Scheme.{0}} {r : ℕ}
    (P : Fin r → Mori.PrimeDivisor X) (x : Fin r → ℝ) {m M d : ℕ} (hd : d ∣ M) (hM : M ∣ m)
    (hx : ∀ k, ∃ z : ℤ, ((m / M : ℕ) : ℝ) * x k = z) (Q : Mori.PrimeDivisor X) :
    ∃ z : ℤ, ((m / d : ℕ) : ℝ) *
      (∑ k, Finsupp.single (P k) (x k) : RDivisor X) Q = z := by
  classical
  choose z hz using hx
  obtain ⟨v, hv⟩ := hd
  obtain ⟨u, hu⟩ := hM
  by_cases h0 : d * v = 0
  · have : m = 0 := by rw [hu, hv, h0, zero_mul]
    exact ⟨0, by simp [this]⟩
  have hd0 : d ≠ 0 := fun h => h0 (by rw [h, zero_mul])
  have h1 : m / d = v * u := by
    rw [hu, hv, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
  have h2 : m / M = u := by
    rw [hu, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (hv ▸ h0))]
  rw [h2] at hz
  refine ⟨(v : ℤ) * ∑ k, if P k = Q then z k else 0, ?_⟩
  rw [h1, Finsupp.finset_sum_apply]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]
  split_ifs
  · rw [← hz k]; push_cast; ring
  · simp

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_sec {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

private theorem toRDivisor_injective_sec {Y : Scheme.{0}} :
    Function.Injective (Divisor.toRDivisor (X := Y)) := by
  intro E E' h
  refine DivisorWithCoeffs.ext' fun P => ?_
  have := congrArg (fun F : RDivisor Y => F.coeff P) h
  simpa [Divisor.coeff_toRDivisor] using this

/-- The round-down of an `ℝ`-divisor with integral coefficients is that divisor. -/
private theorem toRDivisor_roundDown_of_integral_sec {Y : Scheme.{0}} (E : RDivisor Y)
    (h : ∀ P, ∃ z : ℤ, E P = z) :
    Divisor.toRDivisor (DivisorWithCoeffs.roundDown E) = E := by
  refine DivisorWithCoeffs.ext' fun P => ?_
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_roundDown]
  obtain ⟨z, hz⟩ := h P
  have : E.coeff P = z := hz
  rw [this]
  simp

private theorem primeDivisorMap_support_inter_nonempty_sec {X : Scheme.{0}} (U : X.Opens)
    [Nonempty U] [IsDominant U.ι] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X]
    {V : X.Opens} (W : Mori.PrimeDivisor U.toScheme)
    (hW : (W.support ∩ U.ι ⁻¹ᵁ V).Nonempty) :
    ((OpenWeilRestriction.primeDivisorMap U.ι W).support ∩ V).Nonempty := by
  rw [← MMP.Mori.PrimeDivisor.genericPoint_mem_iff]
  exact (congrArg (· ∈ V) (OpenWeilRestriction.genericPoint_primeDivisorMap U.ι W)).mpr
    ((W.genericPoint_mem_iff _).2 hW)

/-- A Cartier divisor restricts to a Cartier divisor on the whole space. -/
private theorem isCartier_restrictOpen_top_sec {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {D : Divisor X} (h : D.IsCartier) :
    Divisor.IsCartier (DivisorWithCoeffs.restrictOpen (⊤ : X.Opens) D) := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨(inferInstance : Nonempty X).some, trivial⟩⟩
  have : IsDominant (⊤ : X.Opens).ι := Opens.isDominant_ι (by simp)
  intro x
  obtain ⟨V, hxV, φ, hφ⟩ := h ((⊤ : X.Opens).ι x)
  obtain ⟨g, hg, hφg⟩ := MMP.Positivity.exists_ord_eq_of_units φ
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap (⊤ : X.Opens).ι)).2 hg)
  refine ⟨(⊤ : X.Opens).ι ⁻¹ᵁ V, hxV, φ', fun W hW => ?_⟩
  have hP := primeDivisorMap_support_inter_nonempty_sec (⊤ : X.Opens) W hW
  rw [DivisorWithCoeffs.coeff_restrictOpen, hφ _ hP, hφg, hφ',
    MMP.Positivity.ord_functionFieldMap_of_isIso (⊤ : X.Opens).ι W _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- The support of a prime divisor `T` lies in the support of the divisor `T`. -/
private theorem support_subset_supp_single_sec {Z : Scheme.{0}} [IsLocallyNoetherian Z]
    [IsNormal Z] (T : Mori.PrimeDivisor Z) :
    (T.support : Set Z) ⊆
      (DivisorWithCoeffs.supp (Finsupp.single T (1 : ℝ) : DivisorWithCoeffs ℝ Z) : Set Z) := by
  have h : DivisorWithCoeffs.supp (Finsupp.single T (1 : ℝ) : DivisorWithCoeffs ℝ Z) =
      T.idealSheaf.support :=
    le_antisymm (DivisorWithCoeffs.supp_single_le T 1)
      (DivisorWithCoeffs.support_subset_supp (by simp [DivisorWithCoeffs.coeff_apply]))
  rw [h]

private theorem isSeparated_sec {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsSeparated f] :
    Y.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩

/-- Nontriviality of `H⁰` is nontriviality of the group of global sections. -/
private theorem nontrivial_cohomologyOverField_zero_iff_sec {X : Scheme.{0}}
    (f : X ⟶ Spec (.of ℂ)) (F : X.Modules) :
    Nontrivial (cohomologyOverField ℂ f F 0) ↔ Nontrivial Γ(F, ⊤) :=
  (Equiv.nontrivial_congr
    (cohomologyOverFieldZeroIsoSections ℂ f F).toLinearEquiv.toEquiv).trans Iff.rfl

end Aux

open Classical in
/-- **Nonvanishing for a plt datum.** Let `D` be a plt datum for `(X, S, B, A₀)` on a smooth
projective complex variety `X` of dimension `n + 1` with canonical divisor `K`, with `A = A' / a`,
and `P₁, …, P_r` components of `B`, and assume the existence of log terminal models in dimension
`n + 1`. Let `δ₀ ≤ 1` be such that every log terminal model of `K + S + A + B' + t H`, for `B'`
supported on the components of `B`, `‖B' - B‖ < α t` and `t < δ₀`, agrees near `S` with `φᵢ` for a
recurrent `i`. For each recurrent `i` let `ψᵢ : X ⤏ Zᵢ` be a log terminal model of
`K + S + A + Bⁱ + tⁱ H`, with `Bⁱ` supported on the components of `B`, `tⁱ ≤ 1` and
`‖Bⁱ - B‖ < α tⁱ`, agreeing with `φᵢ` near `S`, and `Tᵢ = ψᵢ_* S`, normal. Let `Q ⊆ ℝ^r` and
`bᵢ, cᵢ ∈ ℕ` be such that `bᵢ s (K_{Tᵢ} + Ψᵢ(B''))` is free whenever `B'' ∈ Q ∩ ℚ^r`, `s ≥ 1` and
`s (K_{Tᵢ} + Ψᵢ(B''))` is Cartier, and `cᵢ s ψᵢ_*(K + S + A + B'')` is Cartier whenever `B''` is
supported on the components of `B`, `s ≥ 1` and `s ψᵢ_*(K + S + A + B'')` is integral. Let
`M = 2 a ∏ bᵢ ∏ cᵢ`, `ε ∈ ℚ` with `ε < δ₀` and `A - ε H` ample, `C = ∑ₖ xₖ Pₖ` with `x ∈ Q ∩ ℚ^r`,
and `m ∈ ℕ` divisible by `M` with `(m / M) C` integral and `‖C - B‖ < α ε / m` (which forces
`ε > 0` and `m, bᵢ, cᵢ ≥ 1`). Then `H⁰(X, 𝒪_X(m (K + S + A + C))) ≠ 0`. -/
@[mmp "lem_bnv_plt_section"]
public theorem divisorialSubmodule_roundDown_smul_ne_bot {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀)
    (hC : ExistenceOfLogTerminalModels (n + 1))
    {r : ℕ} {P : Fin r → Mori.PrimeDivisor X}
    (hPB : Set.range P ⊆ (B.support : Set (Mori.PrimeDivisor X)))
    {δ₀ : ℝ} (hδ₀₁ : δ₀ ≤ 1)
    (hstable : ∀ (B' : RDivisor X) (t : ℝ), B'.support ⊆ B.support →
      DivisorWithCoeffs.supNorm (B' - B) < D.α * t → t < δ₀ →
      ∀ (Z : Scheme.{0}) [IsLocallyNoetherian Z] [IsNormal Z] (sZ : Z ⟶ Spec (.of ℂ))
        (ψ : X.RationalMap Z),
        RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
          (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ →
        ∃ (i : Fin D.l), D.IsRecurrent i ∧ ∃ (_ : Nonempty (D.Y i)) (_ : (D.φ i).IsDominant),
          RationalMap.AgreesNear (D.φ i) ψ (Finsupp.single S (1 : ℝ)))
    {Bi : {i // D.IsRecurrent i} → RDivisor X} {ti : {i // D.IsRecurrent i} → ℝ}
    (hBi : ∀ i, (Bi i).support ⊆ B.support) (hti : ∀ i, ti i ≤ 1)
    (hBiB : ∀ i, DivisorWithCoeffs.supNorm (Bi i - B) < D.α * ti i)
    {Z : {i // D.IsRecurrent i} → Scheme.{0}} [∀ i, IsLocallyNoetherian (Z i)]
    [∀ i, IsNormal (Z i)] {sZ : ∀ i, Z i ⟶ Spec (.of ℂ)} {ψ : ∀ i, X.RationalMap (Z i)}
    (hψ : ∀ i, RationalMap.IsLogTerminalModel sX (sZ i) sX (sZ i) (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + Bi i + ti i • D.H.toRDivisor) (ψ i))
    (hagree : ∀ i, ∃ (_ : Nonempty (D.Y i.1)) (_ : (D.φ i.1).IsDominant),
      RationalMap.AgreesNear (D.φ i.1) (ψ i) (Finsupp.single S (1 : ℝ)))
    {T : ∀ i, Mori.PrimeDivisor (Z i)}
    (hT : ∀ i, Mori.RationalMap.transformDivisor (ψ i) (Finsupp.single S (1 : ℝ)) =
      Finsupp.single (T i) 1)
    [∀ i, IsNormal (T i).idealSheaf.subscheme]
    {Q : Set (Fin r → ℝ)} {b c : {i // D.IsRecurrent i} → ℕ}
    (hfree : ∀ i,
      haveI := (hψ i).isQuasiProjectiveVariety_target.toIsVariety
      haveI := QuasiCompact.compactSpace_of_compactSpace (sZ i)
      haveI := LocallyOfFiniteType.isLocallyNoetherian (T i).idealSheaf.subschemeι
      haveI := QuasiCompact.compactSpace_of_compactSpace (T i).idealSheaf.subschemeι
      ∀ x ∈ Q, (∀ k, ∃ q : ℚ, x k = q) →
        ∀ (σZ : RationalTopForms (sZ i) (n + 1))
          (ρT : RationalTopForms ((T i).idealSheaf.subschemeι ≫ sZ i) n)
          (Θ : RDivisor (T i).idealSheaf.subscheme),
          D.IsAdjunctionBoundary (sZ i) (ψ i) (T i) (∑ k, Finsupp.single (P k) (x k)) σZ ρT Θ →
          ∀ s : ℕ, 0 < s → ∀ L : Divisor (T i).idealSheaf.subscheme, L.IsCartier →
            Divisor.toRDivisor L = (s : ℝ) • (Divisor.toRDivisor
              (formDivisor ((T i).idealSheaf.subschemeι ≫ sZ i) ρT) + Θ) →
            Fourfold.IsRelativelyFreeDivisor ((T i).idealSheaf.subschemeι ≫ sZ i)
              ((b i : ℤ) • L))
    (hcartier : ∀ i (B'' : RDivisor X), B''.support ⊆ B.support → ∀ s : ℕ, 0 < s →
      ∀ L : Divisor (Z i), Divisor.toRDivisor L = (s : ℝ) • Mori.RationalMap.transformDivisor
          (ψ i) (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'') →
        ((c i : ℤ) • L).IsCartier)
    {M : ℕ} (hM : M = 2 * D.a * (∏ i, b i) * ∏ i, c i)
    {ε : ℚ} (hεδ₀ : (ε : ℝ) < δ₀)
    (hAε : IsRelativelyAmple sX (D.A.toRDivisor - (ε : ℝ) • D.H.toRDivisor))
    {x : Fin r → ℝ} (hxQ : x ∈ Q) (hxℚ : ∀ k, ∃ q : ℚ, x k = q)
    {m : ℕ} (hMm : M ∣ m) (hxℤ : ∀ k, ∃ z : ℤ, ((m / M : ℕ) : ℝ) * x k = z)
    (hxB : DivisorWithCoeffs.supNorm ((∑ k, Finsupp.single (P k) (x k)) - B) <
      D.α * ε / m) :
    (DivisorWithCoeffs.roundDown ((m : ℝ) • (Divisor.toRDivisor K + Finsupp.single S 1 +
      D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x k)))).divisorialSubmodule ⊤ ≠ ⊥ := by
  classical
  have hXn : IsNormalVariety ℂ sX := D.isLogSmooth.isLogPair.isNormalVariety
  haveI hXv : Mori.IsVariety ℂ sX := hXn.1
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : X.IsSeparated := isSeparated_sec sX
  have hα := D.α_pos
  have hpos : (0 : ℝ) < D.α * ε / m := lt_of_le_of_lt (supNorm_nonneg_sec _) hxB
  have hm0 : m ≠ 0 := by rintro rfl; simp at hpos
  have hm1 : 0 < m := Nat.pos_of_ne_zero hm0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  have hαε : 0 < D.α * (ε : ℝ) := (div_pos_iff_of_pos_right hmR).1 hpos
  have hε : (0 : ℝ) < ε := by
    by_contra h
    push Not at h
    nlinarith
  have hM0 : M ≠ 0 := fun h => hm0 (by obtain ⟨u, hu⟩ := hMm; rw [hu, h, zero_mul])
  have hb0 : ∀ i, 0 < b i := fun i => Nat.pos_of_ne_zero fun h0 => hM0 (by
    rw [hM, Finset.prod_eq_zero (Finset.mem_univ i) h0]; simp)
  have hc0 : ∀ i, 0 < c i := fun i => Nat.pos_of_ne_zero fun h0 => hM0 (by
    rw [hM, Finset.prod_eq_zero (Finset.mem_univ i) h0]; simp)
  have hdvdM : ∀ i, D.a * b i * c i ∣ M := fun i => by
    rw [hM]
    have h1 : b i ∣ ∏ i, b i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have h2 : c i ∣ ∏ i, c i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact Dvd.dvd.trans (mul_dvd_mul (mul_dvd_mul dvd_rfl h1) h2) ⟨2, by ring⟩
  obtain ⟨tq, htq⟩ : ∃ tq : ℚ, tq = ε / m := ⟨_, rfl⟩
  have htqR : (tq : ℝ) = (ε : ℝ) / m := by rw [htq]; push_cast; rfl
  have ht0 : (0 : ℝ) < tq := by rw [htqR]; positivity
  have htle : (tq : ℝ) ≤ ε := by
    rw [htqR]; exact div_le_self hε.le (by exact_mod_cast hm1)
  have ht1 : (tq : ℝ) ≤ 1 := by linarith
  have htδ : (tq : ℝ) < δ₀ := by linarith
  set Bj : RDivisor X := ∑ k, Finsupp.single (P k) (x k) with hBj
  have hBjsupp : Bj.support ⊆ B.support := by
    intro Q hQ
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hQ)
    have := Finsupp.support_single_subset hk
    rw [Finset.mem_singleton] at this
    subst this
    exact Finset.mem_coe.1 (hPB ⟨k, rfl⟩)
  have hBjB : DivisorWithCoeffs.supNorm (Bj - B) < D.α * (tq : ℝ) := by
    rw [htqR, ← mul_div_assoc]; exact hxB
  have hint : ∀ d, d ∣ M → ∀ Q, ∃ z : ℤ, ((m / d : ℕ) : ℝ) * Bj Q = z :=
    fun d hd Q => exists_int_mul_apply_sum_single P x hd hMm hxℤ Q
  obtain ⟨Z', hZ1, hZ2, sZ', ψ', hψ'⟩ :=
    exists_isLogTerminalModel hC D hBjsupp ht0 ht1 hBjB
  haveI := hZ1
  haveI := hZ2
  obtain ⟨i, hi, hne, hdom, hag⟩ := hstable Bj (tq : ℝ) hBjsupp hBjB htδ Z' sZ' ψ' hψ'
  let ι : {i // D.IsRecurrent i} := ⟨i, hi⟩
  obtain ⟨T', hT', hT'n⟩ := exists_transformDivisor_single_eq_isNormal D hBjsupp hBjB hψ'
  haveI hZv' := hψ'.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Z' := hZv'.toIsIntegral
  haveI : Z'.IsSeparated := isSeparated_sec sZ'
  haveI hZvι := (hψ ι).isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral (Z ι) := hZvι.toIsIntegral
  haveI : (Z ι).IsSeparated := isSeparated_sec (sZ ι)
  have hYv : Mori.IsVariety ℂ (D.sY i) := (D.isNormalVariety i).1
  haveI hYv' := hYv
  haveI : IsIntegral (D.Y i) := hYv.toIsIntegral
  haveI : (D.Y i).IsSeparated := isSeparated_sec (D.sY i)
  haveI : IsLocallyNoetherian (D.Y i) :=
    LocallyOfFiniteType.isLocallyNoetherian (D.sY i)
  haveI : IsNormal (D.Y i) := (D.isNormalVariety i).2
  have hbcφ := D.isBirationalContractionOver i
  have hbcι := (hψ ι).isNegative.isBirationalContractionOver
  have hbc' := hψ'.isNegative.isBirationalContractionOver
  haveI : (ψ ι).IsDominant := isDominant_of_isBirational_sec hbcι.isBirational
  haveI := hdom
  obtain ⟨_, _, hagι⟩ := hagree ι
  have hag2 : RationalMap.AgreesNear (ψ ι) ψ' (Finsupp.single S (1 : ℝ)) :=
    RationalMap.AgreesNear.symm_trans hbcφ hbcι hbc' hagι hag
  have hacbc : D.a * b ι * c ι ∣ m := (hdvdM ι).trans hMm
  have hm2 : 2 ≤ m := by
    have h1 := Nat.le_of_dvd hm1 hacbc
    have h2 : D.a * 1 * 1 ≤ D.a * b ι * c ι :=
      Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hb0 ι)) (hc0 ι)
    have := D.two_le_a
    omega
  have hdbc : b ι * c ι ∣ M :=
    dvd_trans (Dvd.intro D.a (by ring)) (hdvdM ι)
  have hdc : c ι ∣ M := dvd_trans (Dvd.intro (D.a * b ι) (by ring)) (hdvdM ι)
  have hacm : D.a * c ι ∣ m := dvd_trans (Dvd.intro (b ι) (by ring)) hacbc
  obtain ⟨L, hL, hLc⟩ := exists_isCartier_eq_smul_transformDivisor D (ψ ι) Bj (c := c ι)
    (fun s hs E hE => hcartier ι Bj hBjsupp s hs E hE) (m := m) hm1 hacm
    (hint _ hdc)
  have hsecι := nontrivial_sections_pullback_divisorialSheaf D (hBi ι) (hBiB ι) (hψ ι) (hT ι)
    (B'' := Bj) hBjsupp (b := b ι) (c := c ι)
    (by intro σZ ρT Θ hΘ; exact hfree ι x hxQ hxℚ σZ ρT Θ hΘ)
    (fun s hs E hE => hcartier ι Bj hBjsupp s hs E hE) hm1 hacbc (hint _ hdbc) hL
  have ha0 : (D.a : ℝ) ≠ 0 := by
    have : 0 < D.a := by have := D.two_le_a; omega
    exact_mod_cast this.ne'
  have hA : ∀ P, D.A.toRDivisor P = (D.a : ℝ)⁻¹ * (D.A' P : ℝ) := fun P => by
    rw [D.A_eq]
    show (((D.a : ℚ)⁻¹ * (D.A' P : ℚ) : ℚ) : ℝ) = _
    push_cast; rfl
  have hmA : ∀ P, ∃ z : ℤ, (m : ℝ) * D.A.toRDivisor P = z := by
    intro P
    obtain ⟨w, hw⟩ : D.a ∣ m := dvd_trans (Dvd.intro (b ι * c ι) (by ring)) hacbc
    refine ⟨(w : ℤ) * D.A' P, ?_⟩
    rw [hA P, hw]
    push_cast
    field_simp
  have hmB' : ∀ P, ∃ z : ℤ, (m : ℝ) * Bj P = z := fun P => by
    simpa using hint 1 (one_dvd M) P
  set E0 : RDivisor X := (m : ℝ) • (Divisor.toRDivisor K + Finsupp.single S 1 +
    D.A.toRDivisor + Bj) with hE0
  have hE0int : ∀ P, ∃ z : ℤ, E0 P = z := by
    intro P
    obtain ⟨a, ha⟩ := hmA P
    obtain ⟨b', hb'⟩ := hmB' P
    refine ⟨(m : ℤ) * K P + (if S = P then (m : ℤ) else 0) + a + b', ?_⟩
    have e : E0 P = (m : ℝ) * (K P : ℝ) + (m : ℝ) *
        (Finsupp.single S (1 : ℝ) : RDivisor X) P + (m : ℝ) * D.A.toRDivisor P +
        (m : ℝ) * Bj P := by
      simp only [hE0, Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul]
      change (m : ℝ) * (((K P : ℤ) : ℝ) + _ + _ + _) = _
      ring
    rw [e, ha, hb', Finsupp.single_apply]
    split_ifs <;> push_cast <;> ring
  have hE0R : Divisor.toRDivisor (DivisorWithCoeffs.roundDown E0) = E0 :=
    toRDivisor_roundDown_of_integral_sec E0 hE0int
  have hLX : Mori.RationalMap.transformDivisor (ψ ι) (DivisorWithCoeffs.roundDown E0) = L := by
    apply toRDivisor_injective_sec
    rw [← transformDivisor_toRDivisor_sec, hE0R, hE0, hL]
    exact (Mori.RationalMap.transformDivisorₗ ℝ (ψ ι)).map_smul _ _
  have hcartX : ∃ V' : Z'.Opens, ((Mori.RationalMap.transformDivisor ψ'
      (Finsupp.single S (1 : ℝ))).supp : Set Z') ⊆ V' ∧
      Divisor.IsCartier (DivisorWithCoeffs.restrictOpen V'
        (Mori.RationalMap.transformDivisor ψ' (DivisorWithCoeffs.roundDown E0))) :=
    RationalMap.AgreesNear.exists_isCartier_restrictOpen_transformDivisor hag2 hbcι hbc'
      ⟨⊤, fun _ _ => trivial, by rw [hLX]; exact isCartier_restrictOpen_top_sec hLc⟩
  obtain ⟨V', hV'1, hV'2⟩ := hcartX
  rw [hT'] at hV'1
  have hsecZ : Nontrivial (cohomologyOverField ℂ (T'.idealSheaf.subschemeι ≫ sZ')
      ((Scheme.Modules.pullback T'.idealSheaf.subschemeι).obj
        (Divisor.divisorialSheaf (Mori.RationalMap.transformDivisor ψ'
          (DivisorWithCoeffs.roundDown E0)))) 0) := by
    refine RationalMap.AgreesNear.nontrivial_cohomologyOverField_zero_pullback_divisorialSheaf
      hbcι hbc' hag2 (hT ι) hT' (sZ ι) sZ' ?_
    rw [hLX, nontrivial_cohomologyOverField_zero_iff_sec]
    exact hsecι
  have hq1 : tq ≤ 1 := by exact_mod_cast ht1
  have hAm : IsRelativelyAmple sX
      (D.A.toRDivisor - ((m : ℝ) * (tq : ℝ)) • D.H.toRDivisor) := by
    have : (m : ℝ) * (tq : ℝ) = ε := by rw [htqR]; field_simp
    rw [this]; exact hAε
  exact divisorialSubmodule_roundDown_smul_ne_bot_of_isLogTerminalModel D hBjsupp hq1 hBjB hψ'
    hT' hm2 hmA hmB' hAm ⟨V', (support_subset_supp_single_sec T').trans hV'1, hV'2⟩ hsecZ

end MMP.BCHM.NonvanishingPltDatum
