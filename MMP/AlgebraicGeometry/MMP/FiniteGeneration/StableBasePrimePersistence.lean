module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.Fourfold.StableBase
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.LogTerminalModelAffineBase
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.StableBasePrimesExceptional
public import MMP.AlgebraicGeometry.MMP.MinimalModel.ContractedNegativityPersists
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.ContractedDivisorStableBase
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Persistence of divisorial stable base primes over an affine birational base

Suppose that log terminal models exist (`BCHM.ExistenceOfLogTerminalModels`) in dimension `d ≥ 1`.
Let `T` be a normal affine complex variety, `S` a `ℚ`-factorial normal variety of dimension `d`,
`f : S ⟶ T` a projective birational morphism, `K_S` a canonical divisor and `(S, Θ)` a klt pair.
Then there is `ε > 0` such that for every `ℝ`-divisor `Θ'` supported in the support of `Θ` with all
coefficients within `ε` of those of `Θ`, every prime divisor in the relative divisorial stable base
locus of `K_S + Θ` over `T` lies in the relative divisorial stable base locus of `K_S + Θ'`.

Let `μ : S ⇢ Y` be a log terminal model of `K_S + Θ` over `T`. The stable base primes of `K_S + Θ`
are the prime divisors contracted by `μ`; on a common resolution `(W, p, q)` their strict
transforms keep positive coefficient in `p^*(K_S + Θ') - q^*(μ_*(K_S + Θ'))` for `Θ'` near `Θ`,
and a prime divisor along which a model is negative lies in the relative stable base locus.

## Main results

* `BCHM.ExistenceOfLogTerminalModels.exists_pos_forall_isInRelativeDivisorialStableBase`:
  the stable base primes of `K_S + Θ` over `T` persist for all nearby `Θ'` supported in `Θ`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}` with structure morphisms to `Spec ℂ`, as in
`BCHM.ExistenceOfLogTerminalModels`, and `f` is a morphism over `ℂ`. The pair `(S, Θ)` being klt is
`Flips.IsKawamataLogTerminal sS d K Θ`; it contains that `S` is a normal variety, that `Θ` is a
boundary (in particular `Θ ≥ 0`), that `K + Θ` is `ℝ`-Cartier, and, through `K` being a canonical
divisor for dimension `d`, that `dim S = d`. The scheme-theoretic properties of `S` under which
divisors are defined are quantified as instances; they follow from `S` being a normal variety
projective over the affine `T`.

The norm `‖Θ' - Θ‖` is the maximum norm of the coefficients; since both divisors have finite
support, `‖Θ' - Θ‖ < ε` is the condition `|Θ'_P - Θ_P| < ε` for every prime divisor `P`. The
divisor `Θ'` is neither assumed effective nor klt.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips MMP.Fourfold

section Aux

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_pers {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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

private lemma isCartierCombination_smul_add_pers {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D₁ D₂ : RDivisor X} (h₁ : IsCartierCombination D₁)
    (h₂ : IsCartierCombination D₂) (a b : ℝ) : IsCartierCombination (a • D₁ + b • D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append (fun j => a * r j) (fun j => b * r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

private lemma isCartierCombination_zero_pers {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, fun _ => 0, fun _ => 0, fun j => j.elim0, by simp⟩

private lemma isCartierCombination_single_pers {k : Type} [Field k] {X : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : Fourfold.IsQFactorial sX)
    (P : MMP.Mori.PrimeDivisor X) (c : ℝ) :
    IsCartierCombination (Finsupp.single P c : RDivisor X) := by
  obtain ⟨m, hm, hC⟩ := hX.2 (Finsupp.single P 1)
  refine ⟨1, fun _ => c / m, fun _ => (m : ℤ) • Finsupp.single P 1, fun _ => hC, ?_⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  ext Q
  by_cases hQ : Q = P
  · subst hQ
    simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply]
    field_simp
  · simp [DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply, Finsupp.single_apply,
      Ne.symm hQ]

/-- On a `ℚ`-factorial variety every `ℝ`-divisor is an `ℝ`-combination of Cartier divisors. -/
private theorem isCartierCombination_of_isQFactorial_pers {k : Type} [Field k] {X : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] {sX : X ⟶ Spec (.of k)} (hX : Fourfold.IsQFactorial sX)
    (D : RDivisor X) : IsCartierCombination D := by
  classical
  have h : D = ∑ P ∈ D.support, Finsupp.single P (D P) := (Finsupp.sum_single D).symm
  rw [h]
  exact Finset.sum_induction _ _ (fun a b ha hb => by
      simpa using isCartierCombination_smul_add_pers ha hb 1 1)
    isCartierCombination_zero_pers (fun P _ => isCartierCombination_single_pers hX P _)

end Aux

section Exceptional

variable {X Y W : Scheme.{0}}

/-- If a representative `g'` of `φ` sends the generic point of `P` to that of `E`, the strict
transform of `P` is `E`. -/
private theorem transformPrimeDivisor_eq_some_of_genericPoint_eq_pers [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y}
    {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain)
    (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [MMP.Flips.coe_transform_eq_closure_singleton g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

/-- Every representative `g` of an inverse of a birational morphism `p` satisfies
`g ≫ p = ι`. -/
private theorem hom_comp_eq_of_isInverse_pers [IsIntegral W] [IsIntegral X]
    [IsSeparated (X ↘ ⊤_ Scheme)] {p : W ⟶ X} {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) (g : X.PartialMap W)
    (hg : g.toRationalMap = h) : g.hom ≫ p = g.domain.ι := by
  have h1 : (g.compHom p).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
    exact hinv.compHom_eq_id
  have h2 := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h1)
  exact h2.trans (Category.comp_id _)

/-- A prime divisor without strict transform is exceptional. -/
private theorem isExceptional_of_transformPrimeDivisor_eq_none_pers [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral W] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)]
    {p : W ⟶ X} [IsProper p] [IsDominant p] {q : W ⟶ Y} [IsSeparated q] [IsDominant q]
    (hq : Function.Bijective (functionFieldMap q)) {h : X.RationalMap W}
    (hinv : Mori.RationalMap.IsInverse p.toRationalMap h) {φ : X.RationalMap Y}
    (hcomp : h.compHom q = φ) {G : Mori.PrimeDivisor X}
    (hG : Mori.RationalMap.transformPrimeDivisor φ G = none) :
    Mori.RationalMap.IsExceptional φ G := by
  subst hcomp
  rw [Mori.RationalMap.isExceptional_iff]
  intro _
  have hdom : G.genericPoint ∈ h.domain :=
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one (𝟙 X) p h
      hinv.compHom_eq_id G.coheight_genericPoint.le
  obtain ⟨g, hgG, hg⟩ := Mori.RationalMap.definedAt_iff.mp hdom
  have hgp := hom_comp_eq_of_isInverse_pers hinv g hg
  have hrep : (g.compHom q).toRationalMap = h.compHom q := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg]
  rw [MMP.Flips.le_closedsCodimension_iff_le_coheight,
    MMP.Flips.coe_transform_eq_closure_singleton (g.compHom q) hrep G hgG]
  set w := g.hom ⟨G.genericPoint, hgG⟩ with hw
  have hpw : p w = G.genericPoint := by
    change (g.hom ≫ p) ⟨G.genericPoint, hgG⟩ = _
    rw [hgp]; rfl
  set y := q w with hy
  have hy' : (g.compHom q).hom ⟨G.genericPoint, hgG⟩ = y := rfl
  suffices h2 : 2 ≤ Order.coheight y by
    intro x hx
    have hxy : x ≤ y := specializes_iff_mem_closure.mpr hx
    exact h2.trans (Order.coheight_anti hxy)
  by_contra hlt
  push Not at hlt
  have hy1 : Order.coheight y ≤ 1 := by
    by_contra h
    push Not at h
    exact absurd (Order.add_one_le_of_lt h) (by rw [one_add_one_eq_two]; exact not_le.mpr hlt)
  rcases eq_or_ne (Order.coheight y) 0 with h0 | h0
  · have hmax : IsMax y := Order.coheight_eq_zero.mp h0
    have hgen : y = genericPoint Y := by
      have h1 : y ≤ genericPoint Y :=
        specializes_iff_mem_closure.mpr ((genericPoint_spec Y).specializes trivial).mem_closure
      exact (Specializes.antisymm (hmax h1) h1).eq
    have hqW : q (genericPoint W) = genericPoint Y :=
      map_genericPoint_of_isDominant q
    haveI : ValuationRing (Y.presheaf.stalk (q (genericPoint W))) := by
      rw [hqW]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI : ValuationRing (Y.presheaf.stalk (q w)) := by
      rw [← hy, hgen]; exact inferInstanceAs (ValuationRing Y.functionField)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq (genericPoint W)
    haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing q hq w
    have heq : w = genericPoint W :=
      MMP.Positivity.eq_of_isIso_stalkMap q hq (by rw [hqW, ← hy, hgen])
    have h1 := G.coheight_genericPoint
    rw [← hpw, heq, map_genericPoint_of_isDominant p] at h1
    have h0X : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr fun z _ =>
        specializes_iff_mem_closure.mpr ((genericPoint_spec X).specializes trivial).mem_closure
    rw [h0X] at h1
    exact zero_ne_one h1
  · have h1 : Order.coheight y = 1 := le_antisymm hy1 (Order.one_le_iff_ne_zero.mpr h0)
    have hF := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y h1
    rw [transformPrimeDivisor_eq_some_of_genericPoint_eq_pers (g.compHom q) hrep hgG
      (E := AlgebraicGeometry.PrimeDivisor.ofCoheightOne y h1) (hF.trans hy'.symm)] at hG
    exact Option.some_ne_none _ hG

end Exceptional

/-- **Persistence of stable base primes.** Assume the existence of log terminal models in
dimension `d ≥ 1`. Let `T` be a normal affine complex variety, `S` a `ℚ`-factorial variety,
`f : S ⟶ T` a projective birational morphism over `ℂ`, and `(S, Θ)` klt with respect to a canonical
divisor `K` of `S` of dimension `d`. Then there is `ε > 0` such that for every `ℝ`-divisor `Θ'`
with `Supp Θ' ⊆ Supp Θ` and `|Θ'_P - Θ_P| < ε` for every prime divisor `P`, every prime divisor of
`S` in the relative divisorial stable base locus of `K + Θ` for `f` lies in that of `K + Θ'`. -/
@[mmp "lem_bqp_mmp_f_persistence"]
public theorem ExistenceOfLogTerminalModels.exists_pos_forall_isInRelativeDivisorialStableBase
    {d : ℕ} (hd : 1 ≤ d) (hC : ExistenceOfLogTerminalModels d)
    {T : Scheme.{0}} (sT : T ⟶ Spec (.of ℂ)) (hT : Mori.IsNormalVariety ℂ sT) [IsAffine T]
    {S : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    (sS : S ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sS] (hSQ : IsQFactorial sS)
    (f : S ⟶ T) (hf : IsGrothendieckProjective f) (hfb : IsBirationalMorphism f)
    (hfs : f ≫ sT = sS)
    (K : Divisor S) (Θ : RDivisor S) (hK : IsKawamataLogTerminal sS d K Θ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Θ' : RDivisor S, Θ'.support ⊆ Θ.support →
      (∀ P, |Θ'.coeff P - Θ.coeff P| < ε) →
      ∀ G : Mori.PrimeDivisor S,
        IsInRelativeDivisorialStableBase f (Divisor.toRDivisor K + Θ) G →
          IsInRelativeDivisorialStableBase f (Divisor.toRDivisor K + Θ') G := by
  classical
  obtain ⟨Y, hYLN, hYN, sY, fY, μ, hfYs, hltm, N, Γ, m, hΓ1, hM, ε₁, hε₁, hhull⟩ :=
    exists_isLogTerminalModel_convexHull_of_isAffine hC sT hT sS hSQ f hf hfb hfs K Θ hK
  haveI := hYLN
  haveI := hYN
  have hYv := hltm.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hSn : IsNormalVariety ℂ sS := hK.1.isNormalVariety
  have hYn : IsNormalVariety ℂ sY := ⟨hYv, hYN⟩
  have hYQ := hltm.isQFactorial_target
  have hbc := hltm.isNegative.isBirationalContractionOver
  have hmem : Mori.RationalMap.transformDivisor μ Θ ∈
      convexHull ℝ (Set.range fun i => QDivisor.toRDivisor (Γ i)) :=
    hhull _ ⟨subset_rfl, fun c q h => h⟩ (fun P => by simpa using hε₁)
  rw [convexHull_range_eq_exists_affineCombination] at hmem
  obtain ⟨s, w₀, hw₀0, hw₀1, hwΘ₀⟩ := hmem
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₀1] at hwΘ₀
  let w : Fin N → ℝ := fun i => if i ∈ s then w₀ i else 0
  have hw0 : ∀ i, 0 ≤ w i := fun i => by
    by_cases hi : i ∈ s
    · simp only [w, if_pos hi]; exact hw₀0 i hi
    · simp only [w, if_neg hi]; exact le_rfl
  have hw1 : ∑ i, w i = 1 := by
    simp only [w]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hw₀1
  have hwΘ : ∑ i, w i • QDivisor.toRDivisor (Γ i) = Mori.RationalMap.transformDivisor μ Θ := by
    rw [← hwΘ₀]
    simp only [w, ite_smul, zero_smul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  choose hm0 H hHc hHfree hHeq using hM
  have hHR : ∀ i, Divisor.toRDivisor (H i) = (m i : ℝ) •
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor μ K) +
        QDivisor.toRDivisor (Γ i)) := fun i => by
    ext P
    have h1 := congrArg (fun q : QDivisor Y => q.coeff P) (hHeq i)
    simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
      Divisor.coeff_toQDivisor, smul_eq_mul] at h1
    simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
      Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, smul_eq_mul]
    have h2 : (((H i).coeff P : ℤ) : ℝ) = ((((m i : ℕ) : ℤ) : ℚ) *
        (((Mori.RationalMap.transformDivisor μ K).coeff P : ℚ) + ((Γ i).coeff P)) : ℚ) := by
      exact_mod_cast h1
    rw [h2]
    push_cast
    ring
  have hlin : Mori.RationalMap.transformDivisor μ (Divisor.toRDivisor K + Θ) =
      ∑ i, (fun i => w i / (m i : ℝ)) i • Divisor.toRDivisor (H i) +
        ∑ j : Fin 0, (fun j => (0 : ℝ)) j • Divisor.toRDivisor
          (Mori.principalDivisor ((fun j => j.elim0) j : (RationalFunctions Y)ˣ)) := by
    have hmne : ∀ i, (m i : ℝ) ≠ 0 := fun i => by exact_mod_cast (hm0 i).ne'
    have h1 : ∑ i, (w i / (m i : ℝ)) • Divisor.toRDivisor (H i) =
        ∑ i, (w i • Divisor.toRDivisor (Mori.RationalMap.transformDivisor μ K) +
          w i • QDivisor.toRDivisor (Γ i)) := Finset.sum_congr rfl fun i _ => by
      rw [hHR i, smul_smul, div_mul_cancel₀ _ (hmne i), smul_add]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul, hwΘ, map_add,
      transformDivisor_toRDivisor_pers]
  have hstable := fun G => hltm.isInRelativeDivisorialStableBase_iff_transformPrimeDivisor_eq_none
    (fun i => w i / (m i : ℝ)) (fun i => div_nonneg (hw0 i) (Nat.cast_nonneg _)) H hHc hHfree
    (s := 0) (fun j => 0) (fun j => j.elim0) hlin G
  obtain ⟨W, p, q, hres, hLN, hNW, pD, qD, hpD, hqD, hE, hexc, hstr⟩ :=
    hltm.isNegative.exists_commonResolution
  haveI := hLN
  haveI := hNW
  have hWp : IsNormalVariety ℂ (p ≫ sS) := hres.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sS) := hWp.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sS)
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  have hsep : ∀ {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}, IsNormalVariety ℂ s →
      IsSeparated (Z ↘ ⊤_ Scheme) := fun {Z s} hZ => by
    have := hZ.1
    rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (S ↘ ⊤_ Scheme) := hsep hSn
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := hsep hYn
  haveI : IsSeparated q := IsSeparated.of_comp q (Y ↘ ⊤_ Scheme)
  obtain ⟨hh, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  have hpq : p ≫ f = q ≫ fY :=
    Helpers_lem_voc_sections_non_positive.comp_eq_comp_of_isOver μ p q hh hinv hcomp hbc.isOver
  have hpos : ∀ (G' : Mori.PrimeDivisor W) (G : Mori.PrimeDivisor S),
      Mori.RationalMap.transformPrimeDivisor p.toRationalMap G' = some G →
      Mori.RationalMap.transformPrimeDivisor μ G = none → 0 < (pD - qD).coeff G' :=
    fun G' G h1 h2 => lt_of_le_of_ne (hE G') (Ne.symm (hstr G' G h1
      (isExceptional_of_transformPrimeDivisor_eq_none_pers (p := p) (q := q)
        hres.isBirationalMorphism_snd.functionFieldMap_bijective hinv hcomp h2)))
  obtain ⟨ε, hε, hεP⟩ := hbc.exists_forall_coeff_pullback_sub_pos hSQ hYQ hres K hpD hqD hpos
  refine ⟨ε, hε, fun Θ' hsub hclose G hG => ?_⟩
  have hsupp : Θ'.supp ≤ Θ.supp := fun x hx => by
    obtain ⟨E, hE', hxE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hx
    exact DivisorWithCoeffs.mem_supp_iff.mpr
      ⟨E, Finsupp.mem_support_iff.mp (hsub (Finsupp.mem_support_iff.mpr hE')), hxE⟩
  obtain ⟨pD', hpD'⟩ := (existsUnique_isRCartierPullback p
    (isCartierCombination_of_isQFactorial_pers hSQ (Divisor.toRDivisor K + Θ'))).exists
  obtain ⟨qD', hqD'⟩ := (existsUnique_isRCartierPullback q
    (isCartierCombination_of_isQFactorial_pers hYQ
      (Mori.RationalMap.transformDivisor μ (Divisor.toRDivisor K + Θ')))).exists
  obtain ⟨G', hG'gen, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hSn hWp
      hres.isBirationalMorphism_fst G
  have hG' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G' G).2 hG'gen
  exact hbc.isInRelativeDivisorialStableBase hSn hYn hres hpq hpD' hqD' hG'
    (hεP Θ' hsupp hclose pD' qD' hpD' hqD' G' G hG' ((hstable G).1 hG))

end MMP.BCHM
