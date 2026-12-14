module

public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Singularities.DltLogTerminal
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics

/-!
# Perturbing a boundary by a small multiple of an `ℝ`-Cartier divisor

Let `Δ` be an `ℝ`-divisor on a normal variety `X` and `B'` an `ℝ`-Cartier divisor. This file
collects what is needed to control the pair `(X, Δ + s B')` for small `s ≥ 0`.

Along a single divisor `E` over `X` the discrepancy is affine in the boundary: if
`B' = ∑ⱼ rⱼ Lⱼ` with `Lⱼ` Cartier, then `a(E, Δ + s B') = a(E, Δ) - s · mult_E(B')`. Hence a
divisor of positive log discrepancy with respect to `Δ` keeps discrepancy `≥ -1` with respect
to `Δ + s B'` for all small `s ≥ 0`. On the level of coefficients, if every component of `B'`
has coefficient strictly between `0` and `1` in the boundary `Δ` (which holds when
`Supp B' ⊆ Supp (Δ - ⌊Δ⌋)`), then `Δ + s B'` is again a boundary with the same components as `Δ`
for all small `s ≥ 0`.

The file also records that the components of the strict transform `f⁻¹_* D` under a birational
morphism `f` lie over components of `D`, and that `ℝ`-Cartier divisors are closed under linear
combinations.

## Main results

* `MMP.Flips.exists_support_subset_preimage_of_coeff_birationalInverseTransform_ne_zero`: every
  component of `f⁻¹_* D` lies in `f⁻¹(Γ)` for a component `Γ` of `D`.
* `MMP.Flips.IsCartierCombination.zero`, `MMP.Flips.IsCartierCombination.smul_add_smul`:
  `0` is `K`-Cartier, and `a D₁ + b D₂` is `K`-Cartier when `D₁` and `D₂` are.
* `MMP.Flips.exists_isMultiplicityAlong_of_eq_sum`: an `ℝ`-Cartier divisor with a chosen
  presentation has a multiplicity along every divisor with nonempty center.
* `MMP.Flips.IsMultiplicityAlong.smul`: multiplicities scale with the divisor.
* `MMP.Flips.exists_pos_forall_isDiscrepancy_add_smul`: a divisor of positive log discrepancy
  for `Δ` has discrepancy `≥ -1` for `Δ + s B'`, `0 ≤ s ≪ 1`.
* `MMP.Flips.IsBoundary.exists_pos_forall_isBoundary_add_smul`: `Δ + s B'` is a boundary with the
  components of `Δ` for `0 ≤ s ≪ 1`.
* `MMP.Mori.DivisorWithCoeffs.coeff_ne_zero_and_ne_one_of_supp_subset_supp_sub_roundDown`: if
  `Supp B' ⊆ Supp (Δ - ⌊Δ⌋)`, every component of `B'` has coefficient `≠ 0, 1` in `Δ`.
* `Finset.exists_pos_forall_le_of_forall_pos`: finitely many positive values have a common
  positive lower bound.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.6
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

/-! ### Separatedness -/

namespace AlgebraicGeometry

/-- A scheme admitting a separated morphism to a separated scheme is separated. -/
theorem isSeparated_terminal_from_of_hom {X S : Scheme.{u}} (s : X ⟶ S) [IsSeparated s]
    [IsSeparated (S ↘ ⊤_ Scheme)] : IsSeparated (X ↘ ⊤_ Scheme) := by
  rw [show (X ↘ ⊤_ Scheme) = s ≫ (S ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
  infer_instance

end AlgebraicGeometry

/-! ### Finitely many positive numbers -/

namespace Finset

/-- Finitely many positive values have a common positive lower bound. -/
theorem exists_pos_forall_le_of_forall_pos {α β : Type*} [LinearOrder β] [Zero β]
    [NoMaxOrder β] (s : Finset α) (g : α → β) (h : ∀ x ∈ s, 0 < g x) :
    ∃ ε : β, 0 < ε ∧ ∀ x ∈ s, ε ≤ g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exists_gt (0 : β)
  | insert a s ha ih =>
    obtain ⟨ε, hε, hle⟩ := ih fun x hx => h x (mem_insert_of_mem hx)
    refine ⟨min ε (g a), lt_min hε (h a (mem_insert_self _ _)), fun x hx => ?_⟩
    rcases mem_insert.1 hx with rfl | hx
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle x hx)

end Finset

namespace MMP.Flips

open MMP.Mori MMP.Resolution
open scoped WithZero

/-! ### Components of a strict transform -/

/-- A partial isomorphism representing the rational map of `f` agrees with `f` on its source. -/
private theorem source_ι_comp_eq_of_toRationalMap_eq {X Y : Scheme.{u}} [IsReduced Y]
    [IsSeparated (X ↘ ⊤_ Scheme)] (f : Y ⟶ X) (e : Y.PartialIso X)
    (he : e.toRationalMap = f.toRationalMap) : e.source.ι ≫ f = e.iso.hom ≫ e.target.ι :=
  ((Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp he)).symm

/-- A representative `g` of the inverse of a birational morphism `f` is a section of `f` on its
domain. -/
private theorem apply_hom_eq_of_isInverse {X Y : Scheme.{u}} [IsReduced Y] [IsReduced X]
    [IsSeparated (X ↘ ⊤_ Scheme)] (f : Y ⟶ X) (e : Y.PartialIso X)
    (he : e.toRationalMap = f.toRationalMap) (g : X.PartialMap Y)
    (hg : g.toRationalMap = e.symm.toRationalMap) {x : X} (hx : x ∈ g.domain) :
    f (g.hom ⟨x, hx⟩) = x := by
  have h1 : (g.compHom f).toRationalMap = (Scheme.PartialMap.id X).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg, ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.PartialMap.toRationalMap_eq_iff,
      Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)]
    change e.iso.inv ≫ e.source.ι ≫ f = e.target.ι ≫ 𝟙 X
    rw [source_ι_comp_eq_of_toRationalMap_eq f e he, Iso.inv_hom_id_assoc, Category.comp_id]
  have h2 := MMP.Positivity.PartialMap.hom_apply_eq_of_toRationalMap_eq
    (g := g.compHom f) (g' := Scheme.PartialMap.id X) h1 hx trivial
  change (g.hom ≫ f) ⟨x, hx⟩ = (X.topIso.hom ≫ 𝟙 X) ⟨x, trivial⟩ at h2
  refine (Scheme.Hom.comp_apply _ _ _).symm.trans (h2.trans ?_)
  rw [Category.comp_id, Scheme.topIso_hom]
  rfl

/-- A prime divisor with a nonzero coefficient in the linear extension of a partial map `φ` is the
image of a prime divisor in the support. -/
private theorem exists_mem_support_of_mapPrimeDivisors_ne_zero {X Y : Scheme.{u}} {R : Type*}
    [AddCommMonoid R] {φ : MMP.Mori.PrimeDivisor X → Option (MMP.Mori.PrimeDivisor Y)}
    {D : DivisorWithCoeffs R X} {P : MMP.Mori.PrimeDivisor Y}
    (h : DivisorWithCoeffs.mapPrimeDivisors φ D P ≠ 0) : ∃ Γ ∈ D.support, φ Γ = some P := by
  classical
  by_contra hne
  push Not at hne
  refine h ?_
  conv_lhs => rw [← Finsupp.sum_single D]
  rw [Finsupp.sum, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  rw [DivisorWithCoeffs.mapPrimeDivisors_single]
  rcases hφ : φ Γ with _ | P'
  · rfl
  · exact Finsupp.single_eq_of_ne' fun he => hne Γ hΓ (by rw [hφ, he])

/-- The components of the strict transform `f⁻¹_* D` under a birational morphism `f` lie over
components of `D`: every prime divisor in the support of `f⁻¹_* D` lies in `f⁻¹(Γ)` for some
component `Γ` of `D`. -/
theorem exists_support_subset_preimage_of_coeff_birationalInverseTransform_ne_zero
    {X Y : Scheme.{u}} [IsReduced Y] [IsReduced X] [IsSeparated (X ↘ ⊤_ Scheme)]
    [IsSeparated (Y ↘ ⊤_ Scheme)] {R : Type*} [AddCommMonoid R] (f : Y ⟶ X)
    (hf : IsBirationalMorphism f) {D : DivisorWithCoeffs R X} {P : MMP.Mori.PrimeDivisor Y}
    (h : (birationalInverseTransform f hf D).coeff P ≠ 0) :
    ∃ Γ ∈ D.support, (P.support : Set Y) ⊆ f ⁻¹' (Γ.support : Set X) := by
  obtain ⟨Γ, hΓ, hΓP⟩ := exists_mem_support_of_mapPrimeDivisors_ne_zero h
  refine ⟨Γ, hΓ, ?_⟩
  obtain ⟨e, he, he'⟩ := hf.isInverse_inverse
  have hle : RationalMap.transform (RationalMap.IsBirational.inverse hf) Γ.idealSheaf.support ≤
      ⟨f ⁻¹' (Γ.idealSheaf.support : Set X),
        Γ.idealSheaf.support.isClosed.preimage f.continuous⟩ := by
    refine RationalMap.transform_le_iff.mpr fun g hg => ?_
    rintro _ ⟨q, hq, rfl⟩
    change f (g.hom ⟨q.1, q.2⟩) ∈ (Γ.idealSheaf.support : Set X)
    rwa [apply_hom_eq_of_isInverse f e he g (hg.trans he'.symm) q.2]
  rwa [RationalMap.support_transformPrimeDivisor hΓP]

/-! ### `ℝ`-Cartier divisors and multiplicities -/

section Cartier

variable {K : Type*} [Ring K] {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

/-- The zero divisor is `K`-Cartier. -/
theorem IsCartierCombination.zero : IsCartierCombination (0 : DivisorWithCoeffs K X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

/-- A linear combination `a D₁ + b D₂` of `K`-Cartier `K`-divisors is `K`-Cartier. -/
theorem IsCartierCombination.smul_add_smul {D₁ D₂ : DivisorWithCoeffs K X}
    (h₁ : IsCartierCombination D₁) (h₂ : IsCartierCombination D₂) (a b : K) :
    IsCartierCombination (a • D₁ + b • D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append (fun j => a * r j) (fun j => b * r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]

end Cartier

section Multiplicity

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- Multiplicities scale with the divisor: if `μ = mult_F(G)` for the presentation
`G = ∑ⱼ rⱼ Lⱼ`, then `c μ = mult_F(c G)` for the presentation `c G = ∑ⱼ (c rⱼ) Lⱼ`. -/
theorem IsMultiplicityAlong.smul {G G' : RDivisor X} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} {F : Valuation X.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX}
    {μ : ℝ} (h : IsMultiplicityAlong sX G r L F E μ) (c : ℝ) (hG' : G' = c • G) :
    IsMultiplicityAlong sX G' (fun j => c * r j) L F E (c * μ) := by
  obtain ⟨h1, h2, h3, h4, h5, L', h6, h7⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, L', h6, ?_⟩
  · rw [hG', h5, Finset.smul_sum]
    simp only [smul_smul]
  · rw [h7, Finset.mul_sum]
    simp only [mul_assoc]

/-- An `ℝ`-divisor with a presentation `G = ∑ⱼ rⱼ Lⱼ` by Cartier divisors has a multiplicity
along every divisor `F` with nonempty center on a normal variety, computed on any divisor `E`
over `X` realizing `F`. -/
theorem exists_isMultiplicityAlong_of_eq_sum {G : RDivisor X} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hG : G = ∑ j, r j • Divisor.toRDivisor (L j)) (hX : IsNormalVariety k sX)
    {F : Valuation X.functionField ℤᵐ⁰} (hF : HasNonemptyCenter k sX F)
    {E : ProperDivisorOver k sX} (hE : E.valuation = F) :
    ∃ μ : ℝ, IsMultiplicityAlong sX G r L F E μ := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : IsProper E.f := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose M hM using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hF, hE, hLc, hG, M, fun j => ⟨_, hM j⟩, rfl⟩

/-- **Affine dependence of the discrepancy along one divisor.** If `E` has positive log
discrepancy with respect to `Δ` and `B'` is `ℝ`-Cartier, then `a(E, Δ + s B') ≥ -1` for all
sufficiently small `s ≥ 0`: writing `μ = mult_E(B')`, one has `a(E, Δ + s B') = a(E, Δ) - s μ`. -/
theorem exists_pos_forall_isDiscrepancy_add_smul [PerfectField k] (hX : IsNormalVariety k sX)
    {n : ℕ} {K : Divisor X} {Δ B' : RDivisor X} (hB : IsCartierCombination B')
    (E : ProperDivisorOver k sX)
    (hpos : ∀ b : ℝ, IsLogDiscrepancy sX n K Δ E.valuation b → 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s ≤ ε → ∀ a : ℝ,
      IsDiscrepancy sX n K (Δ + s • B') E.valuation a → -1 ≤ a := by
  obtain ⟨m, r, L, hL, hsum⟩ := hB
  have step : HasNonemptyCenter k sX E.valuation → ∃ μ : ℝ, ∀ s a : ℝ,
      IsDiscrepancy sX n K (Δ + s • B') E.valuation a →
        IsDiscrepancy sX n K Δ E.valuation (a + s * μ) := by
    intro hF
    obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_of_eq_sum hL hsum hX hF rfl
    refine ⟨μ, fun s a ha => ?_⟩
    have h1 := IsDiscrepancy.sub_of_isMultiplicityAlong ha
      (hμ.smul (-s) (G' := Δ - (Δ + s • B')) (by module))
    rwa [sub_eq_add_neg, neg_mul, neg_neg] at h1
  by_cases h₀ : ∃ a₀, IsDiscrepancy sX n K Δ E.valuation a₀
  · obtain ⟨a₀, ha₀⟩ := h₀
    obtain ⟨μ, hμ⟩ := step ha₀.2.2.1
    have hpos' : 0 < 1 + a₀ := hpos _ ⟨a₀, ha₀, rfl⟩
    have hμ0 : 0 < |μ| + 1 := by positivity
    refine ⟨(1 + a₀) / (|μ| + 1), div_pos hpos' hμ0, fun s hs0 hs1 a ha => ?_⟩
    have h2 := ha₀.eq (hμ s a ha)
    have h3 : s * (|μ| + 1) ≤ 1 + a₀ := (le_div_iff₀ hμ0).1 hs1
    have h4 : s * μ ≤ s * |μ| := mul_le_mul_of_nonneg_left (le_abs_self μ) hs0
    nlinarith
  · refine ⟨1, one_pos, fun s _ _ a ha => ?_⟩
    obtain ⟨μ, hμ⟩ := step ha.2.2.1
    exact absurd ⟨_, hμ s a ha⟩ h₀

end Multiplicity

/-! ### Boundaries -/

/-- For small `s ≥ 0`, `Δ + s B'` is a boundary with the same components as `Δ`, provided every
component of `B'` has coefficient strictly between `0` and `1` in `Δ`. The bound is the minimum
over the components `P` of `B'` of `min(δ_P, 1 - δ_P) / (2 |b_P|)`. -/
theorem IsBoundary.exists_pos_forall_isBoundary_add_smul {X : Scheme.{u}} {Δ B' : RDivisor X}
    (hΔ : IsBoundary Δ) (hsupp : ∀ P, B'.coeff P ≠ 0 → Δ.coeff P ≠ 0 ∧ Δ.coeff P ≠ 1) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₁ →
      IsBoundary (Δ + s • B') ∧ ∀ P, (Δ + s • B').coeff P ≠ 0 ↔ Δ.coeff P ≠ 0 := by
  have hm : ∀ P, B'.coeff P ≠ 0 → 0 < min (Δ.coeff P) (1 - Δ.coeff P) := fun P hb =>
    lt_min ((hΔ P).1.lt_of_ne' (hsupp P hb).1) (sub_pos.2 ((hΔ P).2.lt_of_ne (hsupp P hb).2))
  obtain ⟨ε, hε, hle⟩ := Finset.exists_pos_forall_le_of_forall_pos B'.support
    (fun P => min (Δ.coeff P) (1 - Δ.coeff P) / (2 * |B'.coeff P|)) fun P hP => by
      have hb := Finsupp.mem_support_iff.mp hP
      exact div_pos (hm P hb) (mul_pos two_pos (abs_pos.2 hb))
  refine ⟨ε, hε, fun s hs0 hs1 => ?_⟩
  have hc : ∀ P, (Δ + s • B').coeff P = Δ.coeff P + s * B'.coeff P := fun P => by
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
  -- on a component of `B'` the coefficient moves by at most half the distance to `{0, 1}`
  have key : ∀ P, B'.coeff P ≠ 0 →
      0 < (Δ + s • B').coeff P ∧ (Δ + s • B').coeff P < 1 := by
    intro P hb
    have h2 : |s * B'.coeff P| ≤ min (Δ.coeff P) (1 - Δ.coeff P) / 2 := by
      have := (le_div_iff₀ (mul_pos two_pos (abs_pos.2 hb))).1
        (hs1.trans (hle P (Finsupp.mem_support_iff.mpr hb)))
      rw [abs_mul, abs_of_nonneg hs0]
      linarith
    obtain ⟨h3, h4⟩ := abs_le.1 h2
    rw [hc]
    constructor <;> linarith [hm P hb, min_le_left (Δ.coeff P) (1 - Δ.coeff P),
      min_le_right (Δ.coeff P) (1 - Δ.coeff P)]
  refine ⟨fun P => ?_, fun P => ?_⟩ <;> by_cases hb : B'.coeff P = 0
  · simpa [hc, hb] using hΔ P
  · exact ⟨(key P hb).1.le, (key P hb).2.le⟩
  · simp [hc, hb]
  · exact iff_of_true (key P hb).1.ne' (hsupp P hb).1

end MMP.Flips

namespace MMP.Mori.DivisorWithCoeffs

/-- If `Supp B' ⊆ Supp (Δ - ⌊Δ⌋)`, every component of `B'` has coefficient different from `0`
and `1` in `Δ`. -/
theorem coeff_ne_zero_and_ne_one_of_supp_subset_supp_sub_roundDown {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] {Δ B' : RDivisor X}
    (hB' : (B'.supp : Set X) ⊆ (Δ - Divisor.toRDivisor (roundDown Δ)).supp)
    {P : MMP.Mori.PrimeDivisor X} (hP : B'.coeff P ≠ 0) : Δ.coeff P ≠ 0 ∧ Δ.coeff P ≠ 1 := by
  have hg : P.genericPoint ∈ (B'.supp : Set X) :=
    support_subset_supp hP (by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl)
  obtain ⟨E, hE, hgE⟩ := mem_supp_iff.mp (hB' hg)
  -- the generic point of `P` specializes to that of the component `E`, so `E = P`
  have hEP : E = P := by
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure]
      at hgE
    by_contra hne
    have hlt : P.genericPoint < E.genericPoint :=
      lt_of_le_not_ge hgE fun hge => hne (hgE.antisymm hge).eq
    have := Order.coheight_add_one_le hlt
    rw [MMP.Mori.PrimeDivisor.coheight_genericPoint,
      MMP.Mori.PrimeDivisor.coheight_genericPoint] at this
    exact absurd this (by decide)
  subst hEP
  have h2 : Δ.coeff E - (⌊Δ.coeff E⌋ : ℝ) ≠ 0 := by
    have e : (Δ - Divisor.toRDivisor (roundDown Δ)).coeff E =
        Δ.coeff E - ((roundDown Δ).coeff E : ℝ) := by
      simp only [coeff_apply, Finsupp.coe_sub, Pi.sub_apply]
      rfl
    rwa [e, coeff_roundDown] at hE
  exact ⟨fun h => h2 (by rw [h]; simp), fun h => h2 (by rw [h]; simp)⟩

end MMP.Mori.DivisorWithCoeffs

/-! ### Deprecated names -/

namespace Helpers_lem_bcv_model_dlt_perturbation

@[deprecated MMP.Flips.IsCartierCombination.smul_add_smul (since := "2026-11-28")]
alias isCartierCombination_smul_add := MMP.Flips.IsCartierCombination.smul_add_smul

@[deprecated Finset.exists_pos_forall_le_of_forall_pos (since := "2026-11-28")]
alias exists_pos_forall_le_real := Finset.exists_pos_forall_le_of_forall_pos

@[deprecated MMP.Flips.exists_pos_forall_isDiscrepancy_add_smul (since := "2026-11-28")]
alias exists_pos_forall_isDiscrepancy_add_smul :=
  MMP.Flips.exists_pos_forall_isDiscrepancy_add_smul

@[deprecated MMP.Flips.IsBoundary.exists_pos_forall_isBoundary_add_smul (since := "2026-11-28")]
alias exists_pos_forall_isBoundary_add_smul :=
  MMP.Flips.IsBoundary.exists_pos_forall_isBoundary_add_smul

end Helpers_lem_bcv_model_dlt_perturbation
