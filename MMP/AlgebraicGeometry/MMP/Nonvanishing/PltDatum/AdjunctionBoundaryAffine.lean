module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.AdjunctionBoundary
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.ModelResidue
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity

/-!
# The adjunction boundary on a model is affine

Fix a plt datum `(σ, ρ, H, α, A, φ₁, …, φ_l)` for `(X, S, B, A₀)`, let `ψ : X ⤏ Z` be a
birational contraction onto a normal variety with `T = ψ_* S` a normal prime divisor of `Z`, and
let `B''` be an `ℝ`-divisor on `X`. Then the adjunction boundary `Ψ_ψ(B'')` on `T` is
`Diff_T(0) + (ψ_*(A + B''))|_T`: the form-independent different of `0` on `T` plus the
restriction of `P = ψ_*(A + B'')` to `T`. In particular `B'' ↦ Ψ_ψ(B'')` is affine.

Indeed `Ψ_ψ(B'')` is the different of `P` computed with the forms `(σ_Z, ρ_T)` corresponding to
`(σ, ρ)`. These are nonzero, and `ρ_T = Res_T σ_Z` since residues are transported along the
identification of local rings `𝒪_{Z,T} ≅ 𝒪_{X,S}` induced by `ψ`. As `div_Z(σ_Z) + T + P` and
`P` have restrictions to `T`, both are `ℝ`-Cartier, hence so is `div_Z(σ_Z) + T`. So
`Diff_T(0)` is computed by `(σ_Z, ρ_T)`, and adding the restriction of `P` gives
`Diff^{σ_Z,ρ_T}_T(P) = Diff_T(0) + P|_T`.

## Main results

* `BCHM.NonvanishingPltDatum.IsAdjunctionBoundary.eq_add_of_isRestriction`: if `Θ = Ψ_ψ(B'')`,
  `Θ₀ = Diff_T(0)` and `G = (ψ_*(A + B''))|_T`, then `Θ = Θ₀ + G`.

## Implementation notes

The adjunction boundary, the different and the restriction are predicates on divisors of `T`
(`BCHM.NonvanishingPltDatum.IsAdjunctionBoundary`, `Mori.RDivisor.IsFormIndependentDifferent`,
`Mori.RDivisor.IsRestriction`), so the equality `Ψ_ψ(B'') = Diff_T(0) + (ψ_*(A + B''))|_T` is
stated as: given `Θ₀ = Diff_T(0)` and `G = (ψ_*(A + B''))|_T`, every `Θ` with `Θ = Ψ_ψ(B'')` equals
`Θ₀ + G`.

In [BCHM], `ψ` is a log terminal model and `B''` ranges over a finite-dimensional space of
`ℝ`-divisors supported on finitely many fixed prime divisors; the `ℚ`-factoriality of `Z` is used
there to see that `K_Z + T` and `ψ_*(A + B'')` are `ℝ`-Cartier. Here the existence of `Diff_T(0)`
and of the restriction `G` are hypotheses, and they already give this, so the result is stated for
any birational contraction `ψ` over `Spec k`, any `ℝ`-divisor `B''`, and any field `k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

section Aux

private theorem toRDivisor_eq_mapCoeffs_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] (L : Divisor X) :
    Divisor.toRDivisor L = L.mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero := by
  ext E
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_mapCoeffs]

private theorem isCartierCombination_sub_aux {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D D' : RDivisor X}
    (h : IsCartierCombination D) (h' : IsCartierCombination D') :
    IsCartierCombination (D - D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r (-r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]

private theorem isCartierCombination_of_isRestriction_aux {X S : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S]
    {j : S ⟶ X} {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S}
    (h : D.IsRestriction j P G) : IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, -, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs_aux]⟩

private theorem coeff_eq_zero_of_isRestriction_aux {X S : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S]
    {j : S ⟶ X} {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S}
    (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, h0, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor,
    h0 i]
  simp

end Aux

/-- **The adjunction boundary is affine.** Let `D` be a plt datum for `(X, S, B, A₀)`, let
`ψ : X ⤏ Z` be a birational contraction over `Spec k` onto a normal scheme `Z`, `T` a normal
prime divisor of `Z` and `B''` an `ℝ`-divisor on `X`. If `Θ = Ψ_ψ(B'')` is the adjunction
boundary on `T = ψ_* S`, `Θ₀ = Diff_T(0)` is the different of `0` on `T` and `G` is the
restriction `(ψ_*(A + B''))|_T`, then `Θ = Θ₀ + G`; that is,
`Ψ_ψ(B'') = Diff_T(0) + (ψ_*(A + B''))|_T`. -/
@[mmp "lem_bnv_plt_adjunction_affine"]
public theorem IsAdjunctionBoundary.eq_add_of_isRestriction {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X}
    {B : RDivisor X} {A₀ : QDivisor X} {D : NonvanishingPltDatum sX n K S B A₀}
    {Z : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)} [IsIntegral Z] [IsLocallyNoetherian Z]
    [CompactSpace Z] [IsNormal Z] [LocallyOfFiniteType sZ] {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsBirationalContractionOver sX sZ ψ) {T : Mori.PrimeDivisor Z}
    [IsNormal T.idealSheaf.subscheme] {B'' : RDivisor X} {σZ : RationalTopForms sZ (n + 1)}
    {ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n}
    {Θ Θ₀ G : RDivisor T.idealSheaf.subscheme}
    (hΘ : D.IsAdjunctionBoundary sZ ψ T B'' σZ ρT Θ)
    (hΘ₀ : haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
      haveI : CompactSpace T.idealSheaf.subscheme :=
        T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
      RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n 0 Θ₀)
    (hG : haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
      RDivisor.IsRestriction T.idealSheaf.subschemeι T
        (Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B'')) G) :
    Θ = Θ₀ + G := by
  classical
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  obtain ⟨hST, θ, hθk, θT, hθTk, hθ, hσZ, hθT, hρT, hdiff⟩ := hΘ
  have hres : IsTopFormResidue sZ T.idealSheaf.subschemeι σZ ρT :=
    IsTopFormResidue.transport_of_isBirationalContractionOver hψ θ hθ hθk hST θT hθTk hθT
      D.isTopFormResidue σZ hσZ ρT hρT
  have hσ0 : σZ ≠ 0 := by
    intro h
    apply D.σ_ne_zero
    rw [← hσZ, h]
    exact map_zero _
  have hρ0 : ρT ≠ 0 := by
    intro h
    apply D.ρ_ne_zero
    rw [← hρT, h]
    exact map_zero _
  set P : RDivisor Z := Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B'') with hPdef
  have hP : IsCartierCombination P := isCartierCombination_of_isRestriction_aux hG
  have hc : IsCartierCombination
      (Divisor.toRDivisor (formDivisor sZ σZ) + Finsupp.single T 1 + P) :=
    isCartierCombination_of_isRestriction_aux hdiff
  have hc0 : IsCartierCombination
      (Divisor.toRDivisor (formDivisor sZ σZ) + Finsupp.single T 1 + 0) := by
    have := isCartierCombination_sub_aux hc hP
    rw [add_sub_cancel_right] at this
    rwa [add_zero]
  have h0 := hΘ₀.2 σZ ρT hσ0 hρ0 hres hc0
  have h3 := RDivisor.IsRestriction.smul_add_smul h0 hG 1 1
  have hjT : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Z) :=
    T.idealSheaf.range_subschemeι
  obtain ⟨G0, -, huniq⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hjT _ hc
    (coeff_eq_zero_of_isRestriction_aux hdiff)
  have e1 := huniq _ hdiff
  have e2 := huniq (Θ₀ + G + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT))
    (by
      have eD : Divisor.toRDivisor (formDivisor sZ σZ) + Finsupp.single T 1 + P =
          (1 : ℝ) • (Divisor.toRDivisor (formDivisor sZ σZ) + Finsupp.single T 1 + 0) +
            (1 : ℝ) • P := by
        rw [one_smul, one_smul, add_zero]
      have eG : Θ₀ + G + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT) =
          (1 : ℝ) • (Θ₀ + Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT)) +
            (1 : ℝ) • G := by
        rw [one_smul, one_smul]; abel
      rw [eD, eG]; exact h3)
  exact add_right_cancel (e1.trans e2.symm)

end MMP.BCHM.NonvanishingPltDatum

end
