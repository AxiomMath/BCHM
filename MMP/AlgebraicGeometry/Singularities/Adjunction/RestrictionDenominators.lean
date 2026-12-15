module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoincare
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoleOrder
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Singularities.PltDifferentCoefficients
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion

/-!
# Denominators of restrictions to a plt centre

Let `X` be a normal complex variety, `S` a normal prime divisor of `X` with inclusion
`j : S ⟶ X`, and `B ≥ 0` an integral `ℚ`-Cartier divisor with `coeff_S B = 0`. Suppose that
`(X, S)` and `(X, S + bB)` are plt for some rational `b > 0`, and let `Q` be a prime divisor of
`S`. Then there is an integer `m ≥ 1` such that the different `Diff_S(0)` has
`coeff_Q Diff_S(0) = 1 - 1/m` and `m · coeff_Q (B|_S)` is an integer, where `B|_S` is the
restriction of `B` to `S`.

Write `B = ∑ nᵢ Bᵢ` with prime divisors `Bᵢ`. The integer `m` is the order of the cyclic quotient
singularity of `X` at the generic point of `Q`: for rational `cᵢ ≥ 0` with `(X, S + ∑ cᵢ Bᵢ)`
plt, `coeff_Q Diff_S(∑ cᵢ Bᵢ) = 1 - 1/m + ∑ rᵢ cᵢ / m` with integers `rᵢ ≥ 0` independent of the
`cᵢ`. Comparing `cᵢ = 0` with `cᵢ = b nᵢ` gives `m · coeff_Q (B|_S) = ∑ rᵢ nᵢ ∈ ℤ`.

## Main results

* `exists_coeff_different_zero_and_coeff_restriction_denominators`: there is an integer `m ≥ 1`
  with `coeff_Q Diff_S(0) = 1 - 1/m` and `m · coeff_Q (B|_S) ∈ ℤ`.

## Implementation notes

The different `Diff_S(0)` and the restriction `B|_S` are predicates on an `ℝ`-divisor of `S`
(`RDivisor.IsFormIndependentDifferent` and `RDivisor.IsRestriction`), so the statement is made for
every `Θ` with `Θ = Diff_S(0)` and every `G` with `G = B|_S`. The divisor `S` is given by a closed
immersion `j : S ⟶ X` whose image is the prime divisor `P`, and the dimension of `X` is written
`n + 1`. Plt is `IsPltPair` for a canonical divisor `K` of `X`; it contains the condition that
`K + S` and `K + S + bB` are `ℚ`-Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

section Aux

variable {X S : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
  [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]

/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
private theorem toPluriForms_ne_zero_aux {sX : X ⟶ Spec (.of ℂ)} {n : ℕ}
    {ω : RationalTopForms sX n} (hω : ω ≠ 0) : ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄ℂ])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''

/-- Plt is independent of the canonical divisor in its linear equivalence class. -/
private theorem isPltPair_of_linearlyEquivalent {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX]
    {d : ℕ} {K K' : Divisor X} {Δ : QDivisor X} (h : IsPltPair sX d K Δ)
    (hK' : K'.LinearlyEquivalent K) : IsPltPair sX d K' Δ := by
  obtain ⟨⟨hX, hK, hQ⟩, hd⟩ := h
  exact ⟨⟨hX, hK.of_linearlyEquivalent hK', hQ.add_of_linearlyEquivalent hK'.symm⟩,
    lt_of_lt_of_le hd (le_discrep_iff.mpr fun D a hD ha => discrep_le hD
      (MMP.Spreading.isDiscrepancy_of_linearlyEquivalent ha hK'.symm))⟩

/-- A divisor with coefficient zero along `P` does not contain the image of a generic point of
`S` in its support. -/
private theorem map_componentGenericPoint_notMem_supp_aux {R : Type*} [Zero R] (j : S ⟶ X)
    {P : PrimeDivisor X} (hP' : j (genericPoint S) = P.genericPoint)
    {G : DivisorWithCoeffs R X} (hG : G.coeff P = 0) (Z : irreducibleComponents S) :
    j (componentGenericPoint S Z) ∉ G.supp := by
  rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint, hP']
  intro h
  obtain ⟨E, hE, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  obtain rfl := MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hmem
  exact hE hG

/-- The pull-back of a `ℚ`-Cartier divisor with coefficient zero along `P` is its restriction. -/
private theorem isRestriction_toRDivisor_of_isPullback (j : S ⟶ X) (P : PrimeDivisor X)
    {C : QDivisor X} (hC : C.IsQCartier) (hCP : C.coeff P = 0)
    {hB : ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ C.supp}
    {C' : QDivisor S} (h : C.IsPullback j hB C') :
    (QDivisor.toRDivisor C).IsRestriction j P (QDivisor.toRDivisor C') := by
  obtain ⟨m, hm, D, hD, hDc⟩ := hC.exists_pos
  obtain ⟨D', hD', hp⟩ := h m hm D hD hDc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hDP : D.coeff P = 0 := by
    have := congrArg (fun G : QDivisor X => G.coeff P) hD
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, hCP,
      mul_zero] at this
    exact_mod_cast this
  refine ⟨1, fun _ => 1 / (m : ℝ), fun _ => D, fun _ => D', fun _ => hDc, fun _ => hDP, ?_,
    fun _ => ⟨_, hp⟩, ?_⟩ <;> rw [Fin.sum_univ_one] <;> ext E
  · have := congrArg (fun G : QDivisor X => G.coeff E) hD
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D.coeff E : ℤ) : ℝ) = ((D.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp
  · have := congrArg (fun G : QDivisor S => G.coeff E) hD'
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D'.coeff E : ℤ) : ℝ) = ((D'.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp

omit [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral S]
  [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S] in
private theorem toRDivisor_single_one (Q : PrimeDivisor X) :
    QDivisor.toRDivisor (Finsupp.single Q (1 : ℚ) : QDivisor X) = Finsupp.single Q 1 := by
  classical
  ext E
  change ((Finsupp.single Q (1 : ℚ) E : ℚ) : ℝ) = Finsupp.single Q (1 : ℝ) E
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

omit [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral S]
  [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S] in
private theorem toRDivisor_smul' (t : ℚ) (D : QDivisor X) :
    QDivisor.toRDivisor (t • D) = (t : ℝ) • QDivisor.toRDivisor D := by
  ext E
  change ((t * D E : ℚ) : ℝ) = (t : ℝ) * ((D E : ℚ) : ℝ)
  push_cast
  ring

omit [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral S]
  [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S] in
/-- An integral divisor is the combination of its components. -/
private theorem sum_smul_single_eq (B : Divisor X) (t : ℚ) :
    ∑ i : B.support, (t * (B.coeff (i : PrimeDivisor X) : ℚ)) •
      (Finsupp.single (i : PrimeDivisor X) 1 : QDivisor X) = t • Divisor.toQDivisor B := by
  classical
  ext E
  simp only [DivisorWithCoeffs.coeff_apply]
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hE : E ∈ B.support
  · rw [Finset.sum_eq_single (⟨E, hE⟩ : B.support)]
    · rw [if_pos rfl]
      exact congrArg (fun x => t * x) (Divisor.coeff_toQDivisor B E).symm
    · intro i _ hi
      have : (i : PrimeDivisor X) ≠ E := fun h => hi (Subtype.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h0 : B.coeff E = 0 := by
      by_contra h
      exact hE (Finsupp.mem_support_iff.mpr h)
    rw [Finset.sum_eq_zero]
    · change (0 : ℚ) = t * ((B.coeff E : ℤ) : ℚ)
      rw [h0]; simp
    · intro i _
      have : (i : PrimeDivisor X) ≠ E := fun h => hE (h ▸ i.2)
      simp [this]

end Aux

/-- **Denominators of restrictions to a plt centre.** Let `X` be a normal complex variety of
dimension `n + 1` with canonical divisor `K`, `j : S ⟶ X` the inclusion of a normal prime
divisor `P`, and `B ≥ 0` an integral `ℚ`-Cartier divisor with `coeff_P B = 0`. If `(X, S)` and
`(X, S + bB)` are plt for a rational `b > 0`, `Θ = Diff_S(0)` and `G = B|_S`, then for every
prime divisor `Q` of `S` there is an integer `m ≥ 1` with `coeff_Q Θ = 1 - 1/m` and
`m · coeff_Q G ∈ ℤ`. -/
@[mmp "lem_bpr_adjunction_restriction_denominators"]
public theorem exists_coeff_different_zero_and_coeff_restriction_denominators
    {X S : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX] (hX : IsNormalVariety ℂ sX)
    {j : S ⟶ X} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sX)]
    {P : PrimeDivisor X} (hP : Set.range j.base = (P.support : Set X))
    {n : ℕ} (hn : topologicalKrullDim X = (n + 1 : ℕ)) {K : Divisor X}
    {B : Divisor X} (hB₀ : 0 ≤ B) (hBP : B.coeff P = 0)
    (hBQ : (Divisor.toQDivisor B).IsQCartier)
    {b : ℚ} (hb : 0 < b)
    (hplt₀ : IsPltPair sX (n + 1) K (Finsupp.single P 1))
    (hpltb : IsPltPair sX (n + 1) K (Finsupp.single P 1 + b • Divisor.toQDivisor B))
    {Θ : RDivisor S} (hΘ : RDivisor.IsFormIndependentDifferent sX j P n 0 Θ)
    {G : RDivisor S} (hG : RDivisor.IsRestriction j P (Divisor.toRDivisor B) G)
    (Q : PrimeDivisor S) :
    ∃ m : ℕ, 1 ≤ m ∧ Θ.coeff Q = 1 - 1 / (m : ℝ) ∧ ∃ z : ℤ, (m : ℝ) * G.coeff Q = z := by
  classical
  haveI := hX.1.toIsSeparated
  haveI := hX.1.toQuasiCompact
  have hT : IsNormalVariety ℂ (j ≫ sX) :=
    ⟨(isVariety_iff _ _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
      inferInstance⟩
  have hdim : topologicalKrullDim X = n + 1 := by rw [hn]; norm_cast
  have hP' : j (genericPoint S) = P.genericPoint := by
    have h1 := (genericPoint_spec S).image j.base.hom.continuous
    rw [Set.image_univ, j.isClosedEmbedding.isClosed_range.closure_eq, hP] at h1
    have h2 : IsGenericPoint P.genericPoint (P.support : Set X) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact isGenericPoint_closure
    exact h1.eq h2
  obtain ⟨⟨σ, ρ, hσ, hρ, hres, hcart⟩, huniv⟩ := hΘ
  have hΘσ : RDivisor.IsDifferent sX j P σ ρ 0 Θ := huniv σ ρ hσ hρ hres hcart
  have hG₀ : RDivisor.IsRestriction j P
      (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + 0)
      (Θ + Divisor.toRDivisor (formDivisor (j ≫ sX) ρ)) := hΘσ
  obtain ⟨τ, hτdef⟩ : ∃ τ : RationalPluriForms sX (n + 1) 1, τ = σ.toPluriForms sX := ⟨_, rfl⟩
  obtain ⟨ρτ, hρτdef⟩ : ∃ ρτ : RationalPluriForms (j ≫ sX) n 1,
    ρτ = ρ.toPluriForms (j ≫ sX) := ⟨_, rfl⟩
  have hdivσ : formDivisor sX σ = divisorOfForm τ := by rw [hτdef]; rfl
  have hdivρ : formDivisor (j ≫ sX) ρ = divisorOfForm ρτ := by rw [hρτdef]; rfl
  have hτ0 : τ ≠ 0 := by rw [hτdef]; exact toPluriForms_ne_zero_aux hσ
  have hτ : P.ordForm τ = -1 := by
    have := hres.coeff_formDivisor_eq_neg_one hP'
    rw [hdivσ, coeff_divisorOfForm] at this
    exact this
  have hresτ : MMP.Fourfold.IsPoincareResidue sX j n 1 τ ρτ := by
    rw [hτdef, hρτdef]; exact hres.isPoincareResidue
  have hBi : ∀ i : B.support, (i : PrimeDivisor X) ≠ P := fun i h =>
    (Finsupp.mem_support_iff.mp i.2) (by rw [h]; exact hBP)
  obtain ⟨m, hm1, r, -, hall⟩ := MMP.Fourfold.coeff_residueDifferent_eq_of_isPltPair sX hX hdim j
    hT P hP τ hτ0 hτ ρτ hresτ Q (fun i : B.support => (i : PrimeDivisor X)) hBi
  have key : ∀ t : ℚ, 0 ≤ t →
      IsPltPair sX (n + 1) K (Finsupp.single P 1 + t • Divisor.toQDivisor B) →
      ∃ BS : QDivisor S, BS.coeff Q = 1 - 1 / (m : ℚ) +
          ∑ i : B.support, (r i : ℚ) * (t * (B.coeff (i : PrimeDivisor X) : ℚ)) / m ∧
        QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm ρτ) + BS) =
          Θ + Divisor.toRDivisor (divisorOfForm ρτ) + (t : ℝ) • G := by
    intro t ht hplt
    have hK : (divisorOfForm τ).LinearlyEquivalent K := by
      have := MMP.Spreading.CanonExist.linearlyEquivalent_topFormDivisor hX hn hσ hplt₀.1.2.1
      rw [← hdivσ]
      exact this
    have hplt' := isPltPair_of_linearlyEquivalent hplt hK
    have hsum := sum_smul_single_eq B t
    have hplt'' : IsPltPair sX (n + 1) (divisorOfForm τ) (Finsupp.single P 1 +
        ∑ i : B.support, (t * (B.coeff (i : PrimeDivisor X) : ℚ)) •
          (Finsupp.single (i : PrimeDivisor X) 1 : QDivisor X)) := by
      rw [hsum]; exact hplt'
    have hCq : (Divisor.toQDivisor (divisorOfForm τ) + Finsupp.single P 1 +
        ∑ i : B.support, (t * (B.coeff (i : PrimeDivisor X) : ℚ)) •
          (Finsupp.single (i : PrimeDivisor X) 1 : QDivisor X)).IsQCartier := by
      have := hplt''.1.2.2
      rwa [← add_assoc] at this
    have hcoefP : (Divisor.toQDivisor (divisorOfForm τ) + Finsupp.single P 1 +
        ∑ i : B.support, (t * (B.coeff (i : PrimeDivisor X) : ℚ)) •
          (Finsupp.single (i : PrimeDivisor X) 1 : QDivisor X)).coeff P = 0 := by
      rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor,
        coeff_divisorOfForm, hτ]
      have h1 : DivisorWithCoeffs.coeff (Finsupp.single P (1 : ℚ) : QDivisor X) P = 1 := by
        rw [DivisorWithCoeffs.coeff_apply, Finsupp.single_eq_same]
      have h2 : DivisorWithCoeffs.coeff (∑ i : B.support,
          (t * (B.coeff (i : PrimeDivisor X) : ℚ)) •
          (Finsupp.single (i : PrimeDivisor X) 1 : QDivisor X)) P = 0 := by
        rw [DivisorWithCoeffs.coeff_apply, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne' (hBi i), smul_zero]
      rw [h1, h2]; norm_num
    have hgen := map_componentGenericPoint_notMem_supp_aux j hP' hcoefP
    have hpb := QDivisor.isPullback_pullback (f := j) hCq hgen
    set C' := QDivisor.pullback (f := j) _ hCq hgen with hC'
    have hBS : Divisor.toQDivisor (divisorOfForm ρτ) + (C' - Divisor.toQDivisor (divisorOfForm ρτ))
        = C' := by abel
    refine ⟨C' - Divisor.toQDivisor (divisorOfForm ρτ), ?_, ?_⟩
    · exact (hall (fun i => t * (B.coeff (i : PrimeDivisor X) : ℚ))
        (fun i => mul_nonneg ht (by exact_mod_cast hB₀ _)) hCq hplt''
        (C' - Divisor.toQDivisor (divisorOfForm ρτ)) ⟨hgen, by rw [hBS]; exact hpb⟩).1
    · rw [hBS]
      have h1 := isRestriction_toRDivisor_of_isPullback j P hCq hcoefP hpb
      have hexp : QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm τ) + Finsupp.single P 1 +
          ∑ i : B.support, (t * (B.coeff (i : PrimeDivisor X) : ℚ)) •
            (Finsupp.single (i : PrimeDivisor X) 1 : QDivisor X)) =
          (1 : ℝ) • (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + 0) +
            (t : ℝ) • Divisor.toRDivisor B := by
        rw [hsum, map_add, map_add, QDivisor.toRDivisor_toQDivisor, toRDivisor_smul',
          QDivisor.toRDivisor_toQDivisor, toRDivisor_single_one, hdivσ]
        simp
      have h2 := RDivisor.IsRestriction.smul_add_smul hG₀ hG 1 (t : ℝ)
      rw [← hexp] at h2
      have hcc : MMP.Flips.IsCartierCombination (QDivisor.toRDivisor
          (Divisor.toQDivisor (divisorOfForm τ) + Finsupp.single P 1 +
          ∑ i : B.support, (t * (B.coeff (i : PrimeDivisor X) : ℚ)) •
            (Finsupp.single (i : PrimeDivisor X) 1 : QDivisor X))) := by
        obtain ⟨m', r', L, L', hLc, -, hD, -, -⟩ := h1
        exact ⟨m', r', L, hLc, hD⟩
      have hcP : (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm τ) +
          Finsupp.single P 1 + ∑ i : B.support, (t * (B.coeff (i : PrimeDivisor X) : ℚ)) •
            (Finsupp.single (i : PrimeDivisor X) 1 : QDivisor X))).coeff P = 0 := by
        rw [QDivisor.coeff_toRDivisor, hcoefP]; simp
      have := (RDivisor.existsUnique_isRestriction j P hP _ hcc hcP).unique h1 h2
      rw [this, hdivρ.symm]
      simp
  obtain ⟨BS₀, hc₀, hR₀⟩ := key 0 le_rfl (by rw [zero_smul, add_zero]; exact hplt₀)
  obtain ⟨BSb, hcb, hRb⟩ := key b hb.le hpltb
  have hq₀ := congrArg (fun D : RDivisor S => D.coeff Q) hR₀
  have hqb := congrArg (fun D : RDivisor S => D.coeff Q) hRb
  simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
    Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, smul_eq_mul] at hq₀ hqb
  push_cast at hq₀ hqb
  simp at hc₀
  have hΘc : Θ.coeff Q = (BS₀.coeff Q : ℝ) := by linarith
  have hcb' : (BSb.coeff Q : ℝ) = 1 - 1 / (m : ℝ) +
      ∑ i : B.support, (r i : ℝ) * ((b : ℝ) * (B.coeff (i : PrimeDivisor X) : ℝ)) / m := by
    rw [hcb]; push_cast; rfl
  have hs : ∑ i : B.support, (r i : ℝ) * ((b : ℝ) * (B.coeff (i : PrimeDivisor X) : ℝ)) / m =
      ((b : ℝ) / m) * ∑ i : B.support, (r i : ℝ) * (B.coeff (i : PrimeDivisor X) : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hΘ1 : Θ.coeff Q = 1 - 1 / (m : ℝ) := by
    rw [hΘc, hc₀]; push_cast; simp
  have hbG : (b : ℝ) * G.coeff Q = ((b : ℝ) / m) *
      ∑ i : B.support, (r i : ℝ) * (B.coeff (i : PrimeDivisor X) : ℝ) := by
    rw [← hs]; linarith
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  refine ⟨m, hm1, hΘ1, ∑ i : B.support, (r i : ℤ) * B.coeff (i : PrimeDivisor X), ?_⟩
  push_cast
  apply mul_left_cancel₀ hb0
  calc (b : ℝ) * ((m : ℝ) * G.coeff Q) = (m : ℝ) * ((b : ℝ) * G.coeff Q) := by ring
    _ = (m : ℝ) * (((b : ℝ) / m) *
        ∑ i : B.support, (r i : ℝ) * (B.coeff (i : PrimeDivisor X) : ℝ)) := by rw [hbG]
    _ = (b : ℝ) * ∑ i : B.support, (r i : ℝ) * (B.coeff (i : PrimeDivisor X) : ℝ) := by
        field_simp

end MMP.Mori

end
