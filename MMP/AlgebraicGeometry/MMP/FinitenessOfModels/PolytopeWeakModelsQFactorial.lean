module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.PolytopeWeakModelsCartierSpan
public import MMP.AlgebraicGeometry.Positivity.Ample.EffectiveAmpleSpan
public import MMP.Analysis.Convex.Polyhedron.AffineImage
public import MMP.AlgebraicGeometry.Singularities.Dlt.RationalAffineChange
public import MMP.AlgebraicGeometry.Singularities.Dlt.KltDlt
public import MMP.AlgebraicGeometry.Singularities.Dlt.ZeroRoundDownKlt
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakModelLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity

/-!
# Finiteness of weak log canonical models on a `ℚ`-factorial variety

Assume the existence of log terminal models and nonvanishing in dimension `n`, that is
`BCHM.ExistenceOfLogTerminalModels n` and `BCHM.Nonvanishing n`. Let `π : X ⟶ U` be a surjective
morphism of normal projective complex varieties with `X` `ℚ`-factorial of dimension `n`, `A` an
effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` a rational affine subspace of the `ℝ`-divisors on
`X` and `𝒞 ⊆ 𝓛_A(V)` a rational polytope such that `(X, Δ)` is klt for every `Δ ∈ 𝒞`. Then there
are finitely many birational maps `ψⱼ : X ⤏ Zⱼ` over `U`, onto normal varieties projective over
`U`, such that every weak log canonical model `ψ : X ⤏ Z` of `K_X + Δ` over `U`, for `Δ ∈ 𝒞`, is
`ξ ∘ ψⱼ` for some `j` and some isomorphism `ξ : Zⱼ ≅ Z`.

## Main results

* `ExistenceOfLogTerminalModels.exists_weakLogCanonicalModel_factorization_of_isQFactorial`:
  under `ExistenceOfLogTerminalModels n` and `Nonvanishing n`, the weak log canonical models of a
  klt rational polytope `𝒞 ⊆ 𝓛_A(V)` on a `ℚ`-factorial `X` factor, up to isomorphism of the
  target, through finitely many birational maps over `U`.

## Implementation notes

The setting is that of `BCHM.ExistenceOfLogTerminalModels` and `BCHM.Nonvanishing`: varieties over
`ℂ` in `Scheme.{0}`, the scheme-theoretic properties of `X` as instances, and `π` a morphism over
`ℂ`, `π ≫ s_U = s_X`. The canonical divisor `K` of `X` is explicit.

That `X` is a normal variety is part of `Fourfold.IsQFactorial`, and `dim X = n` is contained in
`Flips.IsKawamataLogTerminal sX n K Δ` for any `Δ ∈ 𝒞`; the statement is vacuous when `𝒞` is empty.

The `ℚ`-divisor `A` enters `𝓛_A(V)` and ampleness through `Mori.QDivisor.toRDivisor`. The finite
family is indexed by `Fin l`; each `ψⱼ` is birational and over `U`, with `Zⱼ` a normal variety and
`π_{Zⱼ}` projective and over `ℂ`. The weak log canonical models `ψ : X ⤏ Z` range over the
varieties `Z` over `U` and `ℂ`, and the composite `ξ ∘ ψⱼ` is
`AlgebraicGeometry.Scheme.RationalMap.compHom`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 7.2
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips
open scoped Pointwise

section Aux

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- The coefficients of a klt boundary are `< 1`. -/
private theorem klt_coeff_lt_one_aux {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) (P : Mori.PrimeDivisor X) : Δ.coeff P < 1 := by
  have hX : IsNormalVariety ℂ sX := h.1.isNormalVariety
  refine lt_of_le_of_ne (h.1.isBoundary P).2 fun h1 => ?_
  let DP : ProperDivisorOver ℂ sX :=
    ⟨DivisorOver.ofPrimeDivisor ℂ hX P, (inferInstance : IsProper (𝟙 X))⟩
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX h.2.1 h.2.2.1 DP
  have hval : DP.valuation = P.divisorialValuation :=
    Valuation.ext fun φ => by
      change P.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
      rw [functionFieldMap_id_apply]
  have ha' : a = -1 := by
    have := IsDiscrepancy.eq_neg_coeff (hval ▸ ha)
    rw [this, h1]
  have hlog : IsLogDiscrepancy sX n K Δ DP.valuation (1 + a) := ⟨a, ha, rfl⟩
  have := h.2.2.2 DP.valuation
    (MMP.Flips.ProperDivisorOver.hasNonemptyCenter DP) _ hlog
  rw [ha'] at this
  norm_num at this

private theorem roundDown_eq_zero_of_klt_aux {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) : DivisorWithCoeffs.roundDown Δ = 0 := by
  ext P
  have h1 := klt_coeff_lt_one_aux h P
  have h0 := (h.1.isBoundary P).1
  simp [DivisorWithCoeffs.roundDown]
  exact ⟨h0, h1⟩

private theorem isLogCanonical_of_klt_aux {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) : IsLogCanonical sX n K Δ :=
  (isLogCanonical_iff_logDiscrepancy sX n K Δ).2
    ⟨h.1, h.2.1, h.2.2.1, fun F hF b hb => (h.2.2.2 F hF b hb).le⟩

/-- A klt pair has no non-klt centre. -/
private theorem not_isNonKltCentre_of_klt_aux {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) (Z : Set X) : ¬ IsNonKltCentre sX Δ Z := by
  rintro ⟨-, F, n', K', b, -, hb, hb0⟩
  have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
    h.2.1 h.2.2.1 hb
  exact absurd (h.2.2.2 F.valuation
    (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
    (not_lt.2 hb0)

/-- If `Supp (∑ Hₖ)` lies in `Supp Θ`, every component of every effective `Hₖ` is a component
of `Θ`. -/
private theorem support_subset_of_supp_le_aux {p : ℕ} {H : Fin p → Divisor X}
    (hHe : ∀ k, (H k).IsEffective) {Θ : RDivisor X}
    (hle : (∑ k, Divisor.toRDivisor (H k)).supp ≤ Θ.supp) (k : Fin p) :
    (H k).support ⊆ Θ.support := by
  intro P hP
  have hnn : ∀ j, 0 ≤ (H j).coeff P := fun j => DivisorWithCoeffs.isEffective_iff_nonneg.1 (hHe j) P
  have hk : 0 < (H k).coeff P := lt_of_le_of_ne (hnn k) (Ne.symm (Finsupp.mem_support_iff.1 hP))
  have hc : (∑ k, Divisor.toRDivisor (H k)).coeff P ≠ 0 := by
    have e : (∑ k, Divisor.toRDivisor (H k)).coeff P = ∑ j, (((H j).coeff P : ℤ) : ℝ) := by
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
      exact Finset.sum_congr rfl fun j _ => Divisor.coeff_toRDivisor (H j) P
    rw [e]
    refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun j => (((H j).coeff P : ℤ) : ℝ))
      (fun j _ => by exact_mod_cast hnn j) (Finset.mem_univ k)))
    exact_mod_cast hk
  have hg : P.genericPoint ∈ P.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hmem := hle (DivisorWithCoeffs.support_subset_supp hc hg)
  obtain ⟨E, hE, hPE⟩ := DivisorWithCoeffs.mem_supp_iff.1 hmem
  have := MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support E P hPE
  subst this
  exact Finsupp.mem_support_iff.2 hE

end Aux

/-- **Finiteness of weak log canonical models on a `ℚ`-factorial variety** (BCHM Lemma 7.2, klt
`ℚ`-factorial case). Assume Theorems C and D in dimension `n`. Let `π : X ⟶ U` be a surjective
morphism over `ℂ` of normal projective varieties with `X` `ℚ`-factorial, `K` a canonical divisor
of `X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` a rational affine subspace of the
`ℝ`-divisors on `X` and `𝒞 ⊆ 𝓛_A(V)` a rational polytope such that `(X, Δ)` is klt (of dimension
`n`) for every `Δ ∈ 𝒞`. Then there are finitely many birational maps `ψⱼ : X ⤏ Zⱼ` over `U`,
onto normal varieties `Zⱼ` projective over `U`, such that every weak log canonical model
`ψ : X ⤏ Z` of `K + Δ` over `U` with `Δ ∈ 𝒞` is `ξ ∘ ψⱼ` for some `j` and some isomorphism
`ξ : Zⱼ ≅ Z`. -/
@[mmp "lem_bfm_polyope_qfactorial"]
public theorem ExistenceOfLogTerminalModels.exists_weakLogCanonicalModel_factorization_of_isQFactorial
    {n : ℕ} (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hUn : IsNormalVariety ℂ sU)
    (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hXq : Fourfold.IsQFactorial sX)
    {π : X ⟶ U} (hπ : π ≫ sU = sX) (hπs : AlgebraicGeometry.Surjective π) {K : Divisor X}
    {A : QDivisor X} (hA : A.IsEffective) (hAample : IsRelativelyAmple π A.toRDivisor)
    (hAQ : A.IsQCartier)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {𝒞 : Set (RDivisor X)} (h𝒞 : RDivisor.IsRationalPolytope 𝒞)
    (h𝒞V : 𝒞 ⊆ logCanonicalBoundaries sX n K A.toRDivisor V)
    (hklt : ∀ Δ ∈ 𝒞, IsKawamataLogTerminal sX n K Δ) :
    ∃ (l : ℕ) (Z : Fin l → Scheme.{0}) (_ : ∀ j, IsLocallyNoetherian (Z j))
      (_ : ∀ j, IsNormal (Z j)) (sZ : ∀ j, Z j ⟶ Spec (.of ℂ)) (πZ : ∀ j, Z j ⟶ U)
      (ψ : ∀ j, X.RationalMap (Z j)),
      (∀ j, πZ j ≫ sU = sZ j ∧ IsNormalVariety ℂ (sZ j) ∧ IsGrothendieckProjective (πZ j) ∧
        Mori.RationalMap.IsBirational (ψ j) ∧ Flips.RationalMap.IsOver π (πZ j) (ψ j)) ∧
      ∀ Δ ∈ 𝒞, ∀ (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y] [IsNormal Y]
        (πY : Y ⟶ U) (φ : X.RationalMap Y), πY ≫ sU = sY →
        RationalMap.IsWeakLogCanonicalModel sX sY π πY n K Δ φ →
        ∃ (j : Fin l) (ξ : Z j ≅ Y), φ = (ψ j).compHom ξ.hom := by
  classical
  by_cases hne : 𝒞.Nonempty
  swap
  · refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, ⟨fun i => i.elim0, ?_⟩⟩
    intro Δ hΔ
    exact absurd ⟨Δ, hΔ⟩ hne
  obtain ⟨Δ₁, hΔ₁⟩ := hne
  haveI : Surjective π := hπs
  have hk₁ := hklt Δ₁ hΔ₁
  have hXn : IsNormalVariety ℂ sX := hk₁.1.isNormalVariety
  obtain ⟨p, H, hHe, hHamp, hHspan⟩ :=
    Fourfold.IsQFactorial.exists_isRelativelyAmpleCartier_span hXq hX hU hπ
  have hHc : ∀ k, (H k).IsCartier := fun k => (hHamp k).fst
  have hdlt := hk₁.isDivisoriallyLogTerminal
  have hround : DivisorWithCoeffs.roundDown Δ₁ = (0 : Divisor X) :=
    roundDown_eq_zero_of_klt_aux hk₁
  have hGe : (∑ k, Divisor.toRDivisor (H k)).IsEffective := by
    refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
    have e : (∑ k, Divisor.toRDivisor (H k)).coeff P = ∑ j, (((H j).coeff P : ℤ) : ℝ) := by
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
      exact Finset.sum_congr rfl fun j _ => Divisor.coeff_toRDivisor (H j) P
    have h0 : (0 : ℝ) ≤ (∑ k, Divisor.toRDivisor (H k)).coeff P := by
      rw [e]
      exact Finset.sum_nonneg fun j _ => by
        exact_mod_cast DivisorWithCoeffs.isEffective_iff_nonneg.1 (hHe j) P
    exact h0
  have hGW : ∀ W : Set X, IsNonKltCentre sX Δ₁ W →
      ¬ W ⊆ ((∑ k, Divisor.toRDivisor (H k)).supp : Set X) := fun W hW _ =>
    not_isNonKltCentre_of_klt_aux hk₁ W hW
  obtain ⟨A', V', L, hA'e, hA'q, hA'amp, -, hV', -, -, hrat, hRLE, -, h2, -, h4, -⟩ :=
    IsDivisoriallyLogTerminal.exists_injOn_affineMap_logCanonicalBoundaries (J := Empty)
      hX hU hπ hk₁.2.1 hV hA hAQ hAample hdlt hround hGe hGW (fun e => e.elim)
  have hrw : ∀ B : RDivisor X, Divisor.toRDivisor (0 : Divisor X) + B = B := fun B => by
    have : Divisor.toRDivisor (0 : Divisor X) = 0 := by
      ext P
      simp [Divisor.coeff_toRDivisor]
    rw [this, zero_add]
  simp only [hrw] at hrat hRLE h2 h4
  have hmem : ∀ Δ ∈ 𝒞, Δ ∈ A.toRDivisor +ᵥ V := fun Δ hΔ => by
    obtain ⟨B, ⟨hBV, -⟩, hB⟩ := Set.mem_vadd_set.1 (h𝒞V hΔ).1
    exact Set.mem_vadd_set.2 ⟨B, hBV, hB⟩
  have hL𝒞 : ∀ Δ ∈ 𝒞, L Δ ∈ logCanonicalBoundaries sX n K A'.toRDivisor V' := fun Δ hΔ =>
    (h2 Δ (h𝒞V hΔ)).1
  have hLklt : ∀ Δ ∈ 𝒞, IsKawamataLogTerminal sX n K (L Δ) := fun Δ hΔ =>
    (h2 Δ (h𝒞V hΔ)).2.1.isKawamataLogTerminal (by simpa using (h2 Δ (h𝒞V hΔ)).2.2) (hklt Δ hΔ).2.1
      (hL𝒞 Δ hΔ).2.2.2.2.1
  have hpoly : RDivisor.IsRationalPolytope (L '' 𝒞) :=
    h𝒞.affine_image L fun D hD => hrat D (hmem _ hD)
  obtain ⟨l, Z', i1, i2, sZ', πZ', ψ', hprops, hcover⟩ :=
    ExistenceOfLogTerminalModels.exists_weakLogCanonicalModel_family_of_cartierSpan hC hD hUn hU
      hX hXq hπ hA'e hA'amp hA'q hV' hpoly
      (by rintro _ ⟨Δ, hΔ, rfl⟩; exact hL𝒞 Δ hΔ)
      (by rintro _ ⟨Δ, hΔ, rfl⟩; exact hLklt Δ hΔ) hHc hHspan
      (by
        rintro k _ ⟨Δ, hΔ, rfl⟩
        exact support_subset_of_supp_le_aux hHe (h4 Δ (h𝒞V hΔ)) k)
  refine ⟨l, Z', i1, i2, sZ', πZ', ψ', hprops, ?_⟩
  intro Δ hΔ Y sY _ _ πY φ hπY hφ
  have hXq' : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hlc := isLogCanonical_of_klt_aux (hklt Δ hΔ)
  have hlc' := isLogCanonical_of_klt_aux (hLklt Δ hΔ)
  have hRLE' : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + L Δ)
      ((1 : ℝ) • (Divisor.toRDivisor K + Δ)) := by
    obtain ⟨k, l, r, φ, s, L', hL', he⟩ := hRLE Δ (hmem Δ hΔ)
    refine ⟨k, l, r, φ, s, L', hL', ?_⟩
    rw [← he, one_smul]
    abel
  have hφ' := (RationalMap.isWeakLogCanonicalModel_iff_of_rLinearlyEquivalentOver hXq' hlc hlc'
    one_pos hRLE' φ).1 hφ
  obtain ⟨j, ξ, -, hξ⟩ := hcover (L Δ) ⟨Δ, hΔ, rfl⟩ Y sY πY φ hπY hφ'
  exact ⟨j, ξ, hξ⟩

end MMP.BCHM
