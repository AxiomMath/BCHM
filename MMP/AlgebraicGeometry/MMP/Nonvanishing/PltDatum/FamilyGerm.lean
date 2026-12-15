module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearDivisor
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyExceptional
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.FamilyDivisorSurvives
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp

/-!
# Log terminal models agreeing near a prime divisor with a contraction of a plt datum

Let `X` be a smooth projective complex variety of dimension `n + 1`, with structure morphism `sX`
and canonical divisor `K_X = K`, let `S` be a prime divisor, `B` an `ℝ`-divisor and `A₀` a
`ℚ`-divisor on `X`, and let `D : BCHM.NonvanishingPltDatum sX n K S B A₀`. Here `D` consists of a
real number `α = D.α > 0`, a divisor `H' = D.H'`, a natural number `h = D.h`, divisors
`H = D.H = H' / h` and `A = D.A`, and birational contractions `φᵢ = D.φ i : X ⤏ Yᵢ = D.Y i` for
`i < D.l`. Let `B'` be supported on the components of `B` and let `t ≤ 1` with `‖B' - B‖ < α t`,
where `‖·‖` is `Mori.DivisorWithCoeffs.supNorm`, the maximum absolute value of a coefficient, and
put `Δ(B', t) = S + A + B' + t H`. Then every log terminal model `ψ : X ⤏ Z` of `K_X + Δ(B', t)`
agrees with some `φᵢ` near `S`.

## Main results

* `BCHM.NonvanishingPltDatum.exists_agreesNear_of_isLogTerminalModel`: a log terminal model of
  `K_X + Δ(B', t)` agrees with some `φᵢ` near `S`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms `sX : X ⟶ Spec ℂ` and
`sZ : Z ⟶ Spec ℂ`, and `ψ` is a log terminal model over `Spec ℂ` with respect to `sX` and `sZ`. The
inequality `0 < t` follows from `‖B' - B‖ < α t`, and `t ≤ 1` is needed for `Δ(B', t)` to be a
boundary. Agreement near `S` is `BCHM.RationalMap.AgreesNear (D.φ i) ψ (Finsupp.single S 1)`,
which composes rational maps out of `Yᵢ` and so needs `Yᵢ` nonempty and `φᵢ` dominant; both hold
for a birational contraction onto a normal variety, and `exists_agreesNear_of_isLogTerminalModel`
asserts both together with `AgreesNear`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

/-- The coefficients of a divisor of sup norm `< r` have absolute value `< r`. -/
private theorem abs_coeff_lt_of_supNorm_lt_aux {X : Scheme.{0}} (E : RDivisor X) {r : ℝ}
    (h : DivisorWithCoeffs.supNorm E < r) (P : Mori.PrimeDivisor X) : |E.coeff P| < r := by
  refine lt_of_le_of_lt ?_ h
  by_cases hP : P ∈ E.support
  · have := Finset.le_sup (f := fun P => ‖E.coeff P‖₊) hP
    unfold DivisorWithCoeffs.supNorm
    have h2 : ((‖E.coeff P‖₊ : NNReal) : ℝ) ≤
        ((E.support.sup fun P => ‖E.coeff P‖₊ : NNReal) : ℝ) :=
      NNReal.coe_le_coe.mpr this
    simpa using h2
  · rw [Finsupp.notMem_support_iff] at hP
    rw [DivisorWithCoeffs.coeff_apply, hP]
    unfold DivisorWithCoeffs.supNorm
    simp

/-- A birational rational map is dominant. -/
private theorem isDominant_of_isBirational_aux {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    (hφ : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := hφ
  have := e.isDominant_toPartialMap_hom
  infer_instance

/-- Composition of dominant rational maps depends only on the first map. -/
private theorem comp_congr_aux {X Y Z : Scheme.{0}} [PreirreducibleSpace X] [Nonempty Y]
    {f f' : X.RationalMap Y} (h : f = f') [f.IsDominant] [f'.IsDominant] (g : Y.RationalMap Z) :
    f.comp g = f'.comp g := by
  subst h; rfl

/-- Let `D : NonvanishingPltDatum sX n K S B A₀` be given on a smooth projective complex variety
`X` of dimension `n + 1` with canonical divisor `K`. If `B'` is supported on the components of `B`,
`t ≤ 1`, `‖B' - B‖ < D.α * t`, and `ψ : X ⤏ Z` is a log terminal model of
`K + S + D.A + B' + t D.H`, then `ψ` agrees with some `D.φ i` near `S`. -/
@[mmp "lem_bnv_plt_family_germ"]
public theorem exists_agreesNear_of_isLogTerminalModel {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (ht₁ : t ≤ 1)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ) :
    ∃ (i : Fin D.l) (_ : Nonempty (D.Y i)) (_ : (D.φ i).IsDominant),
      RationalMap.AgreesNear (D.φ i) ψ (Finsupp.single S (1 : ℝ)) := by
  classical
  have h0 : 0 ≤ DivisorWithCoeffs.supNorm (B' - B) := by
    unfold DivisorWithCoeffs.supNorm; positivity
  have ht : 0 < t := by
    have h1 := lt_of_le_of_lt h0 hB'B
    by_contra hneg
    push Not at hneg
    nlinarith [D.α_pos, mul_nonneg D.α_pos.le (neg_nonneg.2 hneg)]
  have hH : ∀ P, D.H.toRDivisor P = (D.h : ℝ)⁻¹ * (D.H' P : ℝ) := fun P => by
    rw [D.H_eq]
    show (((D.h : ℚ)⁻¹ * (D.H' P : ℚ) : ℚ) : ℝ) = _
    push_cast; rfl
  have hH0 : ∀ P, 0 ≤ D.H.toRDivisor P := fun P => by
    rw [hH]
    rcases D.coeff_H' P with h | h
    · have : D.H' P = 0 := h
      rw [this]; simp
    · have : D.H' P = 1 := h
      rw [this]; simp
  have hB'0 : ∀ P, 0 ≤ B' P := fun P => by
    by_cases hb : B P = 0
    · have : B' P = 0 := by
        by_contra h'
        exact (Finsupp.mem_support_iff.mp (hB' (Finsupp.mem_support_iff.mpr h'))) hb
      rw [this]
    · obtain ⟨hl, -⟩ := D.α_le_coeff P hb
      have hl' : D.α ≤ B P := hl
      have hn := abs_coeff_lt_of_supNorm_lt_aux (B' - B) hB'B P
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.coe_sub, Pi.sub_apply] at hn
      have := (abs_lt.mp hn).1
      nlinarith [D.α_pos]
  have hnn : 0 ≤ B' + t • D.H.toRDivisor := fun P => by
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (hB'0 P) (mul_nonneg ht.le (hH0 P))
  have e : (Finsupp.single S 1 + D.A.toRDivisor + (B' + t • D.H.toRDivisor) : RDivisor X) =
      Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor :=
    (add_assoc _ _ _).symm
  have hwlc : RationalMap.IsWeakLogCanonicalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + (B' + t • D.H.toRDivisor)) ψ := by
    rw [e]
    refine ⟨hψ.isLogCanonical, hψ.isQuasiProjectiveVariety_target, ?_, hψ.isRelativelyNef⟩
    obtain ⟨W, p, q, hc, i1, i2, pD, qD', h1, h2, h3, h4, -⟩ :=
      hψ.isNegative.exists_commonResolution
    exact ⟨hψ.isNegative.isBirationalContractionOver, W, p, q, hc, i1, i2, pD, qD', h1, h2, h3, h4⟩
  have hform : ∃ (v : RDivisor X) (c : ℝ), v.support ⊆ B.support ∧
      B' + t • D.H.toRDivisor = v + c • Divisor.toRDivisor D.H' := by
    refine ⟨B', t / D.h, hB', ?_⟩
    refine Finsupp.ext fun P => ?_
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [hH]
    have : (Divisor.toRDivisor D.H') P = (D.H' P : ℝ) := rfl
    rw [this]
    ring
  have hSne := D.transformDivisor_single_ne_zero_of_isLogTerminalModel hB' ht hB'B hψ
  obtain ⟨i, Oi, O, ι, hOi, hO, g, β, hgφ, hβ, hψeq⟩ :=
    D.exists_iso Z sZ ψ _ hψ.isQFactorial_target hform hnn hwlc
      (D.sigma_pos_of_transformDivisor_eq_zero hB' hB'B hψ) hSne
  have hOne : Nonempty O.toScheme := by
    obtain ⟨P, hP⟩ := Finsupp.support_nonempty_iff.mpr hSne
    have hx : (P.genericPoint : Z) ∈
        (Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ))).supp :=
      DivisorWithCoeffs.mem_supp_iff.mpr
        ⟨P, Finsupp.mem_support_iff.mp hP, MMP.Flips.primeDivisor_genericPoint_mem_support P⟩
    exact ⟨⟨_, hO hx⟩⟩
  have hOine : Nonempty Oi.toScheme := ⟨ι.inv (Classical.choice hOne)⟩
  haveI hY : Nonempty (D.Y i) := ⟨(Classical.choice hOine).1⟩
  haveI := (D.isNormalVariety i).1.toIsIntegral
  have hdense : Dense (Oi : Set (D.Y i)) := by
    obtain ⟨x⟩ := hOine
    exact Oi.2.dense ⟨x.1, x.2⟩
  haveI hdom : (D.φ i).IsDominant :=
    isDominant_of_isBirational_aux (D.isBirationalContractionOver i).isBirational
  have hgdom : g.toRationalMap.IsDominant := by rw [hgφ]; exact hdom
  haveI : IsDominant g.hom := (Scheme.PartialMap.isDominant_toRationalMap_iff g).mp hgdom
  haveI := hgdom
  refine ⟨i, hY, hdom, ?_⟩
  have hβ' : β ≫ Oi.ι = X.homOfLE (le_refl g.domain) ≫ g.hom := by
    rw [Scheme.homOfLE_rfl, Category.id_comp]; exact hβ
  have hcomp := g.toRationalMap_comp_eq_of_lift
    (⟨Oi, hdense, ι.hom ≫ O.ι⟩ : (D.Y i).PartialMap Z) (O := g.domain) g.dense_domain le_rfl β hβ'
  refine ⟨(⟨Oi, hdense, ι.hom ≫ O.ι⟩ : (D.Y i).PartialMap Z).toRationalMap, ?_, Oi, O, hOi, hO, ι,
    ⟨Oi, hdense, ι.hom ≫ O.ι⟩, rfl, le_rfl, ?_⟩
  · rw [comp_congr_aux hgφ.symm, hcomp]
    exact hψeq
  · rw [Scheme.homOfLE_rfl, Category.id_comp]

end MMP.BCHM.NonvanishingPltDatum
