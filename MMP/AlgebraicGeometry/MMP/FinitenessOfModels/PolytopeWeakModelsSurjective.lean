module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.PolytopeWeakModelsKlt
public import MMP.Analysis.Convex.Polyhedron.AffineImage
public import MMP.AlgebraicGeometry.Singularities.Dlt.RationalAffineChange
public import MMP.AlgebraicGeometry.Singularities.Dlt.KltDlt
public import MMP.AlgebraicGeometry.Singularities.Dlt.ZeroRoundDownKlt
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakModelLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice

/-!
# Finiteness of weak log canonical models on a polytope, surjective case

Assume `ExistenceOfLogTerminalModels n` and `Nonvanishing n`, the existence of log terminal
models and nonvanishing in dimension `n`. Let `π : X ⟶ U` be a surjective morphism of normal
projective complex varieties with `X` of dimension `n` and `(X, Δ₀)` klt for some `Δ₀`, `A` an
effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` a rational affine subspace of the `ℝ`-divisors
on `X` and `𝒞` a rational polytope contained in
`𝓛_A(V) = {Δ = A + B : B ∈ V, B ≥ 0, (X, Δ) log canonical}` (`logCanonicalBoundaries`). Then
there are finitely many birational maps `ψⱼ : X ⤏ Zⱼ` over `U`, onto normal varieties projective
over `U`, such that every weak log canonical model `ψ : X ⤏ Z` of `K_X + Δ` over `U`, for
`Δ ∈ 𝒞`, is `ξ ∘ ψⱼ` for some `j` and some isomorphism `ξ : Zⱼ ≅ Z`.

The pairs `(X, Δ)` for `Δ ∈ 𝒞` are only assumed log canonical, whereas
`ExistenceOfLogTerminalModels.exists_eq_compHom_of_forall_isKawamataLogTerminal` treats a
polytope of klt pairs; the klt pair `(X, Δ₀)` moves `𝒞` by an injective rational affine map,
preserving `ℝ`-linear equivalence over `U`, into such a polytope.

## Main results

* `ExistenceOfLogTerminalModels.exists_eq_compHom_of_isKawamataLogTerminal_of_surjective`:
  under `ExistenceOfLogTerminalModels n` and `Nonvanishing n`, if `(X, Δ₀)` is klt for some
  `Δ₀`, the weak log canonical models of `K_X + Δ` over `U`, for `Δ` in a rational polytope
  `𝒞 ⊆ 𝓛_A(V)`, are finitely many up to isomorphism of the target.

## Implementation notes

The setting is that of `ExistenceOfLogTerminalModels`: varieties over `ℂ` in `Scheme.{0}`, the
scheme-theoretic properties of `X` as instances, `π` a morphism over `ℂ`, `π ≫ s_U = s_X`, and the
canonical divisor `K` of `X` explicit. That `X` is a normal variety of dimension `n` with canonical
divisor `K` is contained in `Flips.IsKawamataLogTerminal sX n K Δ₀`.

The finite family is indexed by `Fin l`; each `ψⱼ` is birational and over `U`, onto a normal
variety `Zⱼ` with `π_{Zⱼ}` projective and over `ℂ`. The weak log canonical models `ψ : X ⤏ Z`
range over all `Z : Scheme.{0}` with `π_Z : Z ⟶ U` over `ℂ`, and the composite `ξ ∘ ψⱼ` is
`(ψⱼ).compHom ξ.hom`, as in `FinitenessOfModels`.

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

/-- A klt pair has no non-klt centre. -/
private theorem not_isNonKltCentre_of_klt_aux {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Δ) (Z : Set X) : ¬ IsNonKltCentre sX Δ Z := by
  rintro ⟨-, F, n', K', b, -, hb, hb0⟩
  have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
    h.2.1 h.2.2.1 hb
  exact absurd (h.2.2.2 F.valuation
    (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
    (not_lt.2 hb0)

end Aux

/-- **Finiteness of weak log canonical models on a polytope, surjective case** (BCHM, Lemma 7.2).
Assume `ExistenceOfLogTerminalModels n` and `Nonvanishing n`. Let `π : X ⟶ U` be a surjective
morphism over `ℂ` of normal projective varieties, `K` a canonical divisor of `X` with `(X, Δ₀)`
klt (of dimension `n`) for some `Δ₀`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `V` a
rational affine subspace of the `ℝ`-divisors on `X` and `𝒞 ⊆ 𝓛_A(V)` a rational polytope. Then
there are finitely many birational maps `ψⱼ : X ⤏ Zⱼ` over `U`, onto normal varieties `Zⱼ`
projective over `U`, such that every weak log canonical model `ψ : X ⤏ Z` of `K + Δ` over `U`
with `Δ ∈ 𝒞` is `ξ ∘ ψⱼ` for some `j` and some isomorphism `ξ : Zⱼ ≅ Z`. -/
@[mmp "lem_bfm_polyope_e"]
public theorem ExistenceOfLogTerminalModels.exists_eq_compHom_of_isKawamataLogTerminal_of_surjective
    {n : ℕ} (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} (hUn : IsNormalVariety ℂ sU)
    (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX)
    {π : X ⟶ U} (hπs : Surjective π) (hπ : π ≫ sU = sX) {K : Divisor X}
    {Δ₀ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ₀)
    {A : QDivisor X} (hA : A.IsEffective) (hAample : IsRelativelyAmple π A.toRDivisor)
    (hAQ : A.IsQCartier)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {𝒞 : Set (RDivisor X)} (h𝒞 : RDivisor.IsRationalPolytope 𝒞)
    (h𝒞V : 𝒞 ⊆ logCanonicalBoundaries sX n K A.toRDivisor V) :
    ∃ (l : ℕ) (Z' : Fin l → Scheme.{0}) (_ : ∀ j, IsLocallyNoetherian (Z' j))
      (_ : ∀ j, IsNormal (Z' j)) (sZ' : ∀ j, Z' j ⟶ Spec (.of ℂ)) (πZ' : ∀ j, Z' j ⟶ U)
      (ψ' : ∀ j, X.RationalMap (Z' j)),
      (∀ j, πZ' j ≫ sU = sZ' j ∧ IsNormalVariety ℂ (sZ' j) ∧
        IsGrothendieckProjective (πZ' j) ∧ Mori.RationalMap.IsBirational (ψ' j) ∧
        Flips.RationalMap.IsOver π (πZ' j) (ψ' j)) ∧
      ∀ Δ ∈ 𝒞, ∀ (Z : Scheme.{0}) [IsLocallyNoetherian Z] [IsNormal Z]
        (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (ψ : X.RationalMap Z), πZ ≫ sU = sZ →
        RationalMap.IsWeakLogCanonicalModel sX sZ π πZ n K Δ ψ →
        ∃ (j : Fin l) (ξ : Z' j ≅ Z), ψ = (ψ' j).compHom ξ.hom := by
  classical
  haveI : IsNormal U := hUn.2
  have hXn : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  have hdlt := hklt.isDivisoriallyLogTerminal
  have hround : DivisorWithCoeffs.roundDown Δ₀ = (0 : Divisor X) :=
    roundDown_eq_zero_of_klt_aux hklt
  have hG0 : (0 : RDivisor X).IsEffective :=
    DivisorWithCoeffs.isEffective_iff_nonneg.2 le_rfl
  have hGW : ∀ W : Set X, IsNonKltCentre sX Δ₀ W → ¬ W ⊆ ((0 : RDivisor X).supp : Set X) :=
    fun W hW _ => not_isNonKltCentre_of_klt_aux hklt W hW
  obtain ⟨A', V', L, hA'e, hA'q, hA'amp, -, hV', -, -, hrat, hRLE, -, h2, -, -, -⟩ :=
    IsDivisoriallyLogTerminal.exists_injOn_affineMap_logCanonicalBoundaries (J := Empty)
      hX hU hπ hklt.2.1 hV hA hAQ hAample hdlt hround hG0 hGW (fun e => e.elim)
  have hrw : ∀ B : RDivisor X, Divisor.toRDivisor (0 : Divisor X) + B = B := fun B => by
    have : Divisor.toRDivisor (0 : Divisor X) = 0 := by
      ext P
      simp [Divisor.coeff_toRDivisor]
    rw [this, zero_add]
  simp only [hrw] at hrat hRLE h2
  have hmem : ∀ Δ ∈ 𝒞, Δ ∈ A.toRDivisor +ᵥ V := fun Δ hΔ => by
    obtain ⟨B, ⟨hBV, -⟩, hB⟩ := Set.mem_vadd_set.1 (h𝒞V hΔ).1
    exact Set.mem_vadd_set.2 ⟨B, hBV, hB⟩
  have hL𝒞 : ∀ Δ ∈ 𝒞, L Δ ∈ logCanonicalBoundaries sX n K A'.toRDivisor V' := fun Δ hΔ =>
    (h2 Δ (h𝒞V hΔ)).1
  have hLklt : ∀ Δ ∈ 𝒞, IsKawamataLogTerminal sX n K (L Δ) := fun Δ hΔ =>
    (h2 Δ (h𝒞V hΔ)).2.1.isKawamataLogTerminal (by simpa using (h2 Δ (h𝒞V hΔ)).2.2) hklt.2.1
      (hL𝒞 Δ hΔ).2.2.2.2.1
  have hpoly : RDivisor.IsRationalPolytope (L '' 𝒞) :=
    h𝒞.affine_image L fun D hD => hrat D (hmem _ hD)
  obtain ⟨l, Z', i1, i2, sZ', πZ', ψ', hprops, hcover⟩ :=
    ExistenceOfLogTerminalModels.exists_eq_compHom_of_forall_isKawamataLogTerminal hC hD hUn hU hX
      hπ hπs hA'e hA'amp hA'q hV' hpoly
      (by rintro _ ⟨Δ, hΔ, rfl⟩; exact hL𝒞 Δ hΔ)
      (by rintro _ ⟨Δ, hΔ, rfl⟩; exact hLklt Δ hΔ)
  refine ⟨l, Z', i1, i2, sZ', πZ', ψ', fun j => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hprops j
    exact ⟨h2, h1, h3, h4, h5⟩
  intro Δ hΔ Y _ _ sY πY φ hπY hφ
  have hXq' : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hlc := (h𝒞V hΔ).2.2
  have hlc' := (hL𝒞 Δ hΔ).2.2
  have hRLE' : RDivisor.RLinearlyEquivalentOver π (Divisor.toRDivisor K + L Δ)
      ((1 : ℝ) • (Divisor.toRDivisor K + Δ)) := by
    obtain ⟨k, l, r, φ, s, L', hL', he⟩ := hRLE Δ (hmem Δ hΔ)
    refine ⟨k, l, r, φ, s, L', hL', ?_⟩
    rw [← he, one_smul]
    abel
  have hφ' := (RationalMap.isWeakLogCanonicalModel_iff_of_rLinearlyEquivalentOver hXq' hlc hlc'
    one_pos hRLE' φ).1 hφ
  exact hcover (L Δ) ⟨Δ, hΔ, rfl⟩ Y sY πY φ hπY hφ'

end MMP.BCHM
