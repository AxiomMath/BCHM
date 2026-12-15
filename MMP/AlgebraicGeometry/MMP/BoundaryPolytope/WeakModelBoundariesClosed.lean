module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelBoundaries
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfLogDiscrepancy
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveClosed
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Morphisms.Birational.BirationalFunctionField
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant

/-!
# The weak log canonical model locus is closed

Let `π : X ⟶ U` be a projective morphism of normal quasi-projective varieties with `X`
`ℚ`-factorial, `φ : X ⤏ Y` a birational contraction over `U` onto a normal quasi-projective
variety `Y` projective over `U`, `V` a finite-dimensional affine subspace of the space of Weil
`ℝ`-divisors on `X` and `A ≥ 0` an `ℝ`-divisor on `X`. Then the set `𝓦_{φ,A,π}(V)` of boundaries
`Δ ∈ 𝓔_{A,π}(V)` for which `φ` is a weak log canonical model of `K_X + Δ` over `U` is closed in
the finite-dimensional real affine space `A + V`.

## Main results

* `BCHM.isClosed_preimage_weakLogCanonicalModelBoundaries`: for every affine map `f` from a
  finite-dimensional real normed space into `A + V`, the preimage of `𝓦_{φ,A,π}(V)` under `f` is
  closed.

## Implementation notes

The space of `ℝ`-divisors `RDivisor X` carries no topology, so closedness in the affine space
`A + V` is expressed through affine parametrisations: a subset `S` of a finite-dimensional real
affine space `P` is closed if and only if `f ⁻¹' S` is closed for every affine map `f` from a
finite-dimensional real normed space into `P` (such maps are continuous, and an affine isomorphism
`ℝᵏ ≃ P` is one of them). The translate `A + V` is the pointwise `A +ᵥ V` (`Set.vaddSet`).

In this form the statement holds for every affine subspace `V`, not only finite-dimensional ones:
the image of `f` is the translate by `A` of a finite-dimensional affine subspace of `V`, on which
the membership conditions defining `𝓦_{φ,A,π}(V)` are the same. Thus `V` is not assumed
finite-dimensional. The effectivity of `A` is not used and is not assumed, and neither is the
normality of `U`.

The varieties are over `ℂ`. The canonical divisor `K_X = K` of dimension `n` is an explicit
argument, as in `BCHM.weakLogCanonicalModelBoundaries`, and `ℚ`-factoriality is
`Fourfold.IsQFactorial`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.7
-/

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Analysis

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup P] [Module ℝ P]

private theorem continuous_linear_apply_sub (f : E →ᵃ[ℝ] P) (ℓ : P →ₗ[ℝ] ℝ) (x₀ : E) :
    Continuous fun x => ℓ (f x - f x₀) := by
  have h : ∀ x, f x - f x₀ = f.linear (x - x₀) := fun x => by
    rw [← vsub_eq_sub, ← vsub_eq_sub, f.linearMap_vsub]
  simp_rw [h]
  exact (LinearMap.continuous_of_finiteDimensional (ℓ ∘ₗ f.linear)).comp
    (continuous_id.sub continuous_const)

private theorem continuous_linear_apply (g : E →ᵃ[ℝ] P) (ℓ : P →ₗ[ℝ] ℝ) :
    Continuous fun x => ℓ (g x) :=
  AffineMap.continuous_of_finiteDimensional (ℓ.toAffineMap.comp g)

private theorem isClosed_setOf_mem_submodule (g : E →ᵃ[ℝ] P) (N : Submodule ℝ P) {x₁ : E}
    (h₁ : g x₁ ∈ N) : IsClosed {x | g x ∈ N} := by
  have : {x | g x ∈ N} = (fun x => x - x₁) ⁻¹' (Submodule.comap g.linear N : Set E) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap]
    rw [show g.linear (x - x₁) = g x - g x₁ by rw [← vsub_eq_sub, ← vsub_eq_sub, g.linearMap_vsub]]
    constructor
    · intro h; exact N.sub_mem h h₁
    · intro h; simpa using N.add_mem h h₁
  rw [this]
  exact (Submodule.closed_of_finiteDimensional _).preimage (continuous_id.sub continuous_const)

private theorem continuous_finsupp_apply {ι : Type*} (h : E →ᵃ[ℝ] (ι →₀ ℝ)) (i : ι) :
    Continuous fun x => h x i :=
  continuous_linear_apply h (Finsupp.lapply i)

private theorem isClosed_forall_finsupp_apply_ge {ι : Type*} (h : E →ᵃ[ℝ] (ι →₀ ℝ))
    (a : ι → ℝ) : IsClosed {x | ∀ i, a i ≤ h x i} := by
  have : {x | ∀ i, a i ≤ h x i} = ⋂ i, {x | a i ≤ h x i} := by ext; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_finsupp_apply h i)

private theorem isClosed_forall_finsupp_apply_le {ι : Type*} (h : E →ᵃ[ℝ] (ι →₀ ℝ))
    (b : ι → ℝ) : IsClosed {x | ∀ i, h x i ≤ b i} := by
  have : {x | ∀ i, h x i ≤ b i} = ⋂ i, {x | h x i ≤ b i} := by ext; simp
  rw [this]
  exact isClosed_iInter fun i => isClosed_le (continuous_finsupp_apply h i) continuous_const

end Analysis

section Ample

variable {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {g : Y ⟶ Z}

private theorem isRelativelyAmple_add_aux {A A' : RDivisor Y}
    (hA : IsRelativelyAmple g A) (hA' : IsRelativelyAmple g A') : IsRelativelyAmple g (A + A') := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨m', r', L', -, hr', hL', rfl⟩ := hA'
  refine ⟨m + m', Fin.append r r', Fin.append L L', by omega, fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hr j
    · simpa using hr' j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]; simp

private theorem isRelativelyAmple_smul_aux {A : RDivisor Y}
    (hA : IsRelativelyAmple g A) {c : ℝ} (hc : 0 < c) : IsRelativelyAmple g (c • A) := by
  obtain ⟨m, r, L', hm, hr, hL', rfl⟩ := hA
  exact ⟨m, fun j => c * r j, L', hm, fun j => mul_pos hc (hr j), hL', by
    rw [Finset.smul_sum]; simp [smul_smul]⟩

private theorem isRelativelyAmple_smul_toRDivisor_aux {r : ℝ} (hr : 0 < r) {L : Divisor Y}
    (hL : IsRelativelyAmpleCartier g L) : IsRelativelyAmple g (r • Divisor.toRDivisor L) :=
  ⟨1, fun _ => r, fun _ => L, le_rfl, fun _ => hr, fun _ => hL, by simp⟩

private theorem isRelativelyAmple_add_sum_aux {ι : Type*} (s : Finset ι) {A : RDivisor Y}
    {X : ι → RDivisor Y} (hA : IsRelativelyAmple g A)
    (hX : ∀ i ∈ s, IsRelativelyAmple g (X i)) : IsRelativelyAmple g (A + ∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, add_left_comm]
    exact isRelativelyAmple_add_aux (hX j (Finset.mem_insert_self j s))
      (ih fun i hi => hX i (Finset.mem_insert_of_mem hi))

private theorem isRelativelyAmple_smul_add_smul_aux {H F : Divisor Y} {m : ℕ}
    (hp : IsRelativelyAmpleCartier g (m • H + F)) (hn : IsRelativelyAmpleCartier g (m • H + -F))
    {K u : ℝ} (hu : |u| < 2 * K) :
    IsRelativelyAmple g ((2 * K * m) • Divisor.toRDivisor H + u • Divisor.toRDivisor F) := by
  have h : (2 * K * m) • Divisor.toRDivisor H + u • Divisor.toRDivisor F =
      (K + u / 2) • Divisor.toRDivisor (m • H + F) +
        (K - u / 2) • Divisor.toRDivisor (m • H + -F) := by
    simp only [map_add, map_neg, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    module
  rw [h]
  exact isRelativelyAmple_add_aux
    (isRelativelyAmple_smul_toRDivisor_aux (by linarith [neg_abs_le u]) hp)
    (isRelativelyAmple_smul_toRDivisor_aux (by linarith [le_abs_self u]) hn)

end Ample

open MMP.Flips.Internal.RelativeRealAmplePerturbation in
/-- If `A` is ample relative to a proper morphism `g : Y ⟶ Z` onto a variety and `B i` are finitely
many `ℝ`-Cartier divisors, then there is `δ > 0` such that `A + ∑ i, t i • B i` is relatively ample
whenever `|t i| < δ` for all `i`. -/
private theorem exists_pos_isRelativelyAmple_add_sum_smul_aux {Y Z : Scheme.{0}}
    (sY : Y ⟶ Spec (.of ℂ)) (sZ : Z ⟶ Spec (.of ℂ))
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hZ : AlgebraicGeometry.IsVariety ℂ sZ)
    (g : Y ⟶ Z) [IsProper g] {A : RDivisor Y} (hA : IsRelativelyAmple g A)
    {ι : Type*} [Fintype ι] (B : ι → RDivisor Y) (hB : ∀ i, IsCartierCombination (B i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ι → ℝ, (∀ i, |t i| < δ) →
      IsRelativelyAmple g (A + ∑ i, t i • B i) := by
  haveI : QuasiCompact sZ := hZ.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  obtain ⟨M, a, H, hM, ha, hH, rfl⟩ := hA
  choose n b F hFc hBeq using hB
  let i₀ : Fin M := ⟨0, hM⟩
  let Λ := Σ i, Fin (n i)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, 0 < m ∧ ∀ l : Λ,
      IsRelativelyAmpleCartier g (m • H i₀ + F l.1 l.2) ∧
        IsRelativelyAmpleCartier g (m • H i₀ + -F l.1 l.2) :=
    (Filter.eventually_gt_atTop 0).and <| Filter.eventually_all.2 fun l =>
      (eventually_isRelativelyAmpleCartier_nsmul_add g (hH i₀) (hFc l.1 l.2)).and
        (eventually_isRelativelyAmpleCartier_nsmul_add g (hH i₀) (hFc l.1 l.2).neg)
  obtain ⟨m, hm0, hmF⟩ := hev.exists
  set C : ℝ := ∑ l : Λ, (|b l.1 l.2| + 1) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun l _ => by positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  set δ : ℝ := a i₀ / (m * (C + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (ha i₀) (by positivity)
  refine ⟨δ, hδ0, fun t ht => ?_⟩
  set u : Λ → ℝ := fun l => t l.1 * b l.1 l.2
  set K : Λ → ℝ := fun l => δ * (|b l.1 l.2| + 1) / 2
  have hu : ∀ l, |u l| < 2 * K l := fun l => by
    simp only [u, K, abs_mul]
    nlinarith [ht l.1, abs_nonneg (b l.1 l.2), abs_nonneg (t l.1)]
  set c : ℝ := ∑ l, 2 * K l * m
  have hcδ : c = δ * m * C := by
    simp only [c, K, hC, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  have hca : c < a i₀ := by
    have h1 : δ * m * (C + 1) = a i₀ := by
      rw [hδ]; field_simp
    rw [hcδ]; nlinarith [mul_pos hδ0 hm]
  set a' : Fin M → ℝ := fun j => a j - if j = i₀ then c else 0
  have ha' : ∀ j, 0 < a' j := fun j => by
    simp only [a']; split_ifs with h
    · subst h; linarith
    · simpa using ha j
  let F' : Λ → RDivisor Y := fun l => Divisor.toRDivisor (F l.1 l.2)
  let H' : RDivisor Y := Divisor.toRDivisor (H i₀)
  have hBsum : ∑ i, t i • B i = ∑ l : Λ, u l • F' l := by
    simp only [hBeq, Finset.smul_sum, smul_smul, u, F', Λ]
    rw [Fintype.sum_sigma]
    rfl
  have hA' : ∑ j, a' j • Divisor.toRDivisor (H j) =
      ∑ j, a j • Divisor.toRDivisor (H j) - c • H' := by
    simp only [a', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, H']
  have heq : ∑ j, a j • Divisor.toRDivisor (H j) + ∑ i, t i • B i =
      ∑ j, a' j • Divisor.toRDivisor (H j) + ∑ l : Λ, ((2 * K l * m) • H' + u l • F' l) := by
    rw [hA', hBsum, Finset.sum_add_distrib, ← Finset.sum_smul]
    abel
  rw [heq]
  exact isRelativelyAmple_add_sum_aux _ ⟨M, a', H, hM, ha', hH, rfl⟩ fun l _ =>
    isRelativelyAmple_smul_add_smul_aux (hmF l).1 (hmF l).2 (hu l)

/-- For a morphism `π : X ⟶ U` from a normal variety to a quasi-projective variety and finitely
many `ℝ`-Cartier divisors `D i`, the set of `t` such that `D₀ + ∑ i, t i • D i` is pseudo-effective
over `U` is closed. -/
private theorem isClosed_setOf_isPseudoEffectiveOver_aux {X U : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IrreducibleSpace X] [CompactSpace X]
    {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX)
    (hUq : Mori.IsQuasiProjectiveVariety ℂ sU) {π : X ⟶ U}
    (hπ : π ≫ sU = sX) {ι : Type*} [Fintype ι] (D₀ : RDivisor X) (D : ι → RDivisor X)
    (hD : ∀ i, IsCartierCombination (D i)) :
    IsClosed {t : ι → ℝ | (D₀ + ∑ i, t i • D i).IsPseudoEffectiveOver π} := by
  refine isClosed_of_closure_subset fun t ht => ?_
  rw [mem_closure_iff] at ht
  obtain ⟨s0, -, hs0⟩ := ht Set.univ isOpen_univ trivial
  have hs0' : (D₀ + ∑ i, s0 i • D i).IsPseudoEffectiveOver π := hs0
  have hproj := hs0'.1
  haveI : IsProper π := hproj.isProper
  haveI : IsDominant π := hs0'.isDominant
  haveI : IsIntegral X := hX.1.toIsIntegral
  show (D₀ + ∑ i, t i • D i).IsPseudoEffectiveOver π
  refine ⟨hproj, fun A hA ε hε => ?_⟩
  have hA2 : IsRelativelyAmple π ((ε / 2) • A) :=
    isRelativelyAmple_smul_aux hA (by positivity)
  obtain ⟨δ, hδ, hpert⟩ := exists_pos_isRelativelyAmple_add_sum_smul_aux sX sU
    hUq.1 π hA2 D hD
  obtain ⟨s, hsU, hs⟩ := ht {s | ∀ i, |s i - t i| < δ}
    (by
      have : {s : ι → ℝ | ∀ i, |s i - t i| < δ} = ⋂ i, (fun s : ι → ℝ => |s i - t i|) ⁻¹'
          Set.Iio δ := by ext s; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_Iio.preimage ((continuous_apply i).sub continuous_const).abs)
    (fun i => by simpa [hδ] using hδ)
  have hs' : (D₀ + ∑ i, s i • D i).IsPseudoEffectiveOver π := hs
  have hbig : (D₀ + ∑ i, s i • D i + (ε / 2) • A).IsBigOver π := by
    simpa using hs'.2 A hA (ε / 2) (by positivity)
  obtain ⟨A'', -, hA''amp, B'', hB'', hlin⟩ :=
    RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg hX.1 hUq hπ hbig
  have hA' : IsRelativelyAmple π ((ε / 2) • A + ∑ i, (t i - s i) • D i) :=
    hpert (fun i => t i - s i) (fun i => by rw [abs_sub_comm]; exact hsU i)
  have hamp : IsRelativelyAmple π
      (QDivisor.toRDivisor A'' + ((ε / 2) • A + ∑ i, (t i - s i) • D i)) :=
    isRelativelyAmple_add_aux hA''amp hA'
  have heq : D₀ + ∑ i, t i • D i + ε • A =
      (D₀ + ∑ i, s i • D i + (ε / 2) • A) + ((ε / 2) • A + ∑ i, (t i - s i) • D i) := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    have : ε • A = (ε / 2) • A + (ε / 2) • A := by rw [← add_smul]; congr 1; ring
    rw [this]
    abel
  have hbig2 : (D₀ + ∑ i, t i • D i + ε • A).IsBigOver π := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add (A := QDivisor.toRDivisor A'' +
      ((ε / 2) • A + ∑ i, (t i - s i) • D i)) (B := B'') hUq.toIsVariety π hproj hamp hB'' ?_
    obtain ⟨k, l, r, φ, s', L, hL, h⟩ := hlin
    refine ⟨k, l, r, φ, s', L, hL, ?_⟩
    rw [heq, ← h]
    abel
  exact hbig2

section Shift

variable {k : Type} [Field k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

open scoped WithZero in
/-- The discrepancy of a divisor `F` is affine in the boundary: there is a real linear form `q`
on the `ℝ`-divisors with `a(F, D') = a(F, D) - q (D' - D)` whenever `D' - D` is `ℝ`-Cartier. -/
private theorem exists_linearMap_isDiscrepancy_sub {n : ℕ} {K : Divisor X} {D : RDivisor X}
    {F : Valuation X.functionField ℤᵐ⁰} {a : ℝ} (ha : IsDiscrepancy sX n K D F a) :
    ∃ q : RDivisor X →ₗ[ℝ] ℝ, ∀ D' : RDivisor X, IsCartierCombination (D' - D) →
      IsDiscrepancy sX n K D' F (a - q (D' - D)) := by
  obtain ⟨-, -, hF, E, ω, m, r, L, hEF, -, hw⟩ := id ha
  obtain ⟨ℓ, hℓ⟩ := Helpers_lem_bcv_add_divisor_avoiding_centres.exists_linearMap_isMultiplicityAlong
    hw.1 hF hEF
  obtain ⟨q, hq⟩ := LinearMap.exists_extend ℓ
  refine ⟨q, fun D' hD' => ?_⟩
  obtain ⟨m', r', L', h⟩ := hℓ ⟨D' - D, hD'⟩
  have hqD : q (D' - D) = ℓ ⟨D' - D, hD'⟩ := LinearMap.congr_fun hq ⟨D' - D, hD'⟩
  rw [hqD]
  exact IsDiscrepancy.sub_of_isMultiplicityAlong ha h

open scoped WithZero in
/-- Log canonicity is a closed condition along an affine family of boundaries on a
`ℚ`-factorial variety: if `(X, f x)` is log canonical for `x` in `S` and `x₀` is in the closure of
`S`, every discrepancy of `(X, f x₀)` is `≥ -1`. -/
private theorem neg_one_le_of_mem_closure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} (f : E →ᵃ[ℝ] RDivisor X) {x₀ : E} (hx₀ : x₀ ∈ closure S)
    (hQ : ∀ D : RDivisor X, IsCartierCombination D) {n : ℕ} {K : Divisor X}
    {F : Valuation X.functionField ℤᵐ⁰} {a : ℝ} (ha : IsDiscrepancy sX n K (f x₀) F a)
    (hS : ∀ x ∈ S, ∀ a', IsDiscrepancy sX n K (f x) F a' → -1 ≤ a') : -1 ≤ a := by
  obtain ⟨q, hq⟩ := exists_linearMap_isDiscrepancy_sub ha
  have hT : IsClosed {x | -1 ≤ a - q (f x - f x₀)} :=
    isClosed_le continuous_const (continuous_const.sub (continuous_linear_apply_sub f q x₀))
  have h2 : -1 ≤ a - q (f x₀ - f x₀) :=
    closure_minimal (fun x hx => hS x hx _ (hq (f x) (hQ _))) hT hx₀
  simpa using h2

end Shift

section Intersection

variable {k : Type} [Field k] {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY]
  [IsLocallyNoetherian Y] [IsNormal Y]

private theorem isCartierCombination_iff_aux {D : RDivisor Y} :
    IsCartierCombination D ↔ ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y),
      (∀ j, (L j).IsCartier) ∧ D = ∑ j, r j • Divisor.toRDivisor (L j) := by
  simp only [IsCartierCombination, toRDivisor_eq_mapCoeffs]

private theorem exists_isRIntersectionNumber_aux {D : RDivisor Y} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor Y} (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (Γ : ProperCurve sY) :
    ∃ x : ℝ, IsRIntersectionNumber k sY D r L Γ x := by
  choose d hd using fun j => exists_isCartierIntersectionNumber (k := k) Γ (L j) (hL j)
  exact ⟨_, hL, d, hD, hd, rfl⟩

/-- The intersection number with a proper curve is the restriction to the `ℝ`-Cartier divisors of a
real linear form on the `ℝ`-divisors. -/
private theorem exists_linearMap_isRIntersectionNumber (Γ : ProperCurve sY) :
    ∃ q : RDivisor Y →ₗ[ℝ] ℝ, ∀ (D : RDivisor Y) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
      (x : ℝ), IsRIntersectionNumber k sY D r L Γ x → x = q D := by
  classical
  have hex : ∀ D : Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule Y,
      ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y) (x : ℝ),
        IsRIntersectionNumber k sY (D : RDivisor Y) r L Γ x := fun D => by
    obtain ⟨m, r, L, hL, hD⟩ := isCartierCombination_iff_aux.1 D.2
    obtain ⟨x, hx⟩ := exists_isRIntersectionNumber_aux (k := k) (sY := sY) hL hD Γ
    exact ⟨m, r, L, x, hx⟩
  choose m r L x hx using hex
  have uniq : ∀ (D : Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule Y) {m' : ℕ}
      (r' : Fin m' → ℝ) (L' : Fin m' → Divisor Y) (y : ℝ),
      IsRIntersectionNumber k sY (D : RDivisor Y) r' L' Γ y → y = x D :=
    fun D m' r' L' y h =>
      (IsRIntersectionNumber.eq_and_linear k sY Γ).1 _ r' L' (r D) (L D) y (x D) h (hx D)
  let ℓ : Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule Y →ₗ[ℝ] ℝ :=
    { toFun := x
      map_add' := fun D₁ D₂ => by
        have h := (IsRIntersectionNumber.eq_and_linear k sY Γ).2 _ _ _ _ _ _ _ _ 1 1 (hx D₁)
          (hx D₂)
        simp only [one_smul, one_mul] at h
        exact (uniq (D₁ + D₂) _ _ _ h).symm
      map_smul' := fun c D => by
        have h := (IsRIntersectionNumber.eq_and_linear k sY Γ).2 _ _ _ _ _ _ _ _ c 0 (hx D)
          (hx D)
        simp only [zero_smul, add_zero, zero_mul] at h
        simpa using (uniq (c • D) _ _ _ h).symm }
  obtain ⟨q, hq⟩ := LinearMap.exists_extend ℓ
  refine ⟨q, fun D m' r' L' y h => ?_⟩
  obtain ⟨hL, d, hD, -, -⟩ := id h
  have hc : IsCartierCombination D := isCartierCombination_iff_aux.2 ⟨m', r', L', hL, hD⟩
  rw [uniq ⟨D, hc⟩ r' L' y h]
  exact (LinearMap.congr_fun hq ⟨D, hc⟩).symm

end Intersection

/-- **The weak log canonical model locus is closed** (BCHM §3.7). Let `π : X ⟶ U` be a
projective morphism of normal quasi-projective varieties over `ℂ` with `X` `ℚ`-factorial and
canonical divisor `K`, and `φ : X ⤏ Y` a birational contraction over `U` onto a normal
quasi-projective variety `Y`, projective over `U` via `π_Y`. Let `V` be an affine subspace of the
`ℝ`-divisors on `X` and `A` an `ℝ`-divisor on `X`. Then `𝓦_{φ,A,π}(V)` is closed in `A + V`: its
preimage under every affine map `f` from a finite-dimensional real normed space into `A + V` is
closed. -/
@[mmp "lem_bcv_model_weak_closed"]
public theorem isClosed_preimage_weakLogCanonicalModelBoundaries
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    (sU : U ⟶ Spec (.of ℂ)) [Mori.IsQuasiProjectiveVariety ℂ sU]
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] [QuasiCompact sY]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hXQ : Fourfold.IsQFactorial sX)
    (hYq : Mori.IsQuasiProjectiveVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : RationalMap.IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    (A : RDivisor X) (V : AffineSubspace ℝ (RDivisor X))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ᵃ[ℝ] RDivisor X) (hf : Set.range f ⊆ A +ᵥ (V : Set (RDivisor X))) :
    IsClosed (f ⁻¹' weakLogCanonicalModelBoundaries sX sY n K π πY φ A V) := by
  classical
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := ((isQuasiProjectiveVariety_iff ℂ sX).1 hXq).1
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hQ : ∀ D : RDivisor X, IsCartierCombination D := fun D => hXQ.isCartierCombination D
  refine isClosed_of_closure_subset fun x₀ hx₀ => ?_
  set S : Set E := f ⁻¹' weakLogCanonicalModelBoundaries sX sY n K π πY φ A V with hSdef
  have hcl : ∀ T : Set E, IsClosed T → S ⊆ T → x₀ ∈ T :=
    fun T hT hsub => closure_minimal hsub hT hx₀
  obtain ⟨x₁, hx₁⟩ : S.Nonempty := closure_nonempty_iff.mp ⟨x₀, hx₀⟩
  have hSmem : ∀ x ∈ S, f x ∈ weakLogCanonicalModelBoundaries sX sY n K π πY φ A V :=
    fun x hx => hx
  have hwl : ∀ x ∈ S, RationalMap.IsWeakLogCanonicalModel sX sY π πY n K (f x) φ :=
    fun x hx => (hSmem x hx).2
  have hpe : ∀ x ∈ S, (Divisor.toRDivisor K + f x).IsPseudoEffectiveOver π :=
    fun x hx => (hSmem x hx).1.2
  have hlcb : ∀ x ∈ S, f x ∈ logCanonicalBoundaries sX n K A V := fun x hx => (hSmem x hx).1.1
  have hbd : ∀ P : Mori.PrimeDivisor X, 0 ≤ f x₀ P ∧ f x₀ P ≤ 1 := by
    have h0 : ∀ P : Mori.PrimeDivisor X, 0 ≤ f x₀ P :=
      hcl {x | ∀ P : Mori.PrimeDivisor X, (fun _ => (0 : ℝ)) P ≤ f x P}
        (isClosed_forall_finsupp_apply_ge f fun _ => 0) fun x hx P =>
        ((hlcb x hx).2.2.1.isBoundary P).1
    have h1 : ∀ P : Mori.PrimeDivisor X, f x₀ P ≤ 1 :=
      hcl {x | ∀ P : Mori.PrimeDivisor X, f x P ≤ (fun _ => (1 : ℝ)) P}
        (isClosed_forall_finsupp_apply_le f fun _ => 1) fun x hx P =>
        ((hlcb x hx).2.2.1.isBoundary P).2
    exact fun P => ⟨h0 P, h1 P⟩
  have hEff₀ : (f x₀).IsEffective :=
    DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (hbd P).1
  have hAle : ∀ P : Mori.PrimeDivisor X, A P ≤ f x₀ P :=
    hcl {x | ∀ P : Mori.PrimeDivisor X, A P ≤ f x P}
      (isClosed_forall_finsupp_apply_ge f fun P => A P) fun x hx P => by
        obtain ⟨B, ⟨-, hBe⟩, hB⟩ := Set.mem_vadd_set.1 (hlcb x hx).1
        have hB' : f x = A + B := by rw [← hB]; rfl
        have := DivisorWithCoeffs.isEffective_iff_nonneg.1 hBe P
        rw [hB']
        simpa using this
  have hmem₀ : f x₀ ∈ A +ᵥ {B ∈ (V : Set (RDivisor X)) | B.IsEffective} := by
    obtain ⟨B, hBV, hB⟩ := Set.mem_vadd_set.1 (hf ⟨x₀, rfl⟩)
    have hB' : B = f x₀ - A := by rw [← hB]; simp
    refine Set.mem_vadd_set.2 ⟨f x₀ - A, ⟨hB' ▸ hBV, ?_⟩, by simp⟩
    refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
    simpa using hAle P
  have hpe₀ : (Divisor.toRDivisor K + f x₀).IsPseudoEffectiveOver π := by
    let b := Module.finBasis ℝ E
    have hT := isClosed_setOf_isPseudoEffectiveOver_aux hXn (U := U) (sU := sU) inferInstance hπs
      (Divisor.toRDivisor K + f 0) (fun i => f.linear (b i)) (fun i => hQ _)
    have hcont : Continuous fun x : E => (fun i => b.equivFun x i : Fin _ → ℝ) :=
      (LinearMap.continuous_of_finiteDimensional b.equivFun.toLinearMap)
    have hT' := hT.preimage hcont
    have hid : ∀ x : E, Divisor.toRDivisor K + f x =
        (Divisor.toRDivisor K + f 0) + ∑ i, b.equivFun x i • f.linear (b i) := by
      intro x
      have hfx : f x = f 0 + f.linear x := by
        have : f x - f 0 = f.linear (x - 0) := by
          rw [← vsub_eq_sub, ← vsub_eq_sub, f.linearMap_vsub]
        rw [sub_zero] at this
        rw [← this]
        abel
      have hlin : f.linear x = ∑ i, b.equivFun x i • f.linear (b i) := by
        conv_lhs => rw [← b.sum_repr x]
        simp only [map_sum, map_smul]
        rfl
      rw [hfx, hlin]
      abel
    have := hcl _ hT' fun x hx => by
      show (Divisor.toRDivisor K + f 0 + ∑ i, b.equivFun x i • f.linear (b i)).IsPseudoEffectiveOver π
      rw [← hid]
      exact hpe x hx
    show (Divisor.toRDivisor K + f x₀).IsPseudoEffectiveOver π
    have h2 : (Divisor.toRDivisor K + f 0 + ∑ i, b.equivFun x₀ i • f.linear (b i)).IsPseudoEffectiveOver π := this
    rwa [← hid] at h2
  have hlc₀ : IsLogCanonical sX n K (f x₀) :=
    ⟨⟨hXn, fun P => hbd P⟩, hK, hQ _, fun F hF a ha =>
      neg_one_le_of_mem_closure f hx₀ hQ ha fun x hx a' ha' =>
        (hwl x hx).isLogCanonical.2.2.2 F hF a' ha'⟩
  have hpair₀ : IsLogPair sX (f x₀) := ⟨hXn, hEff₀, n, K, hK, hQ _⟩
  let gK : E →ᵃ[ℝ] RDivisor X := AffineMap.const ℝ E (Divisor.toRDivisor K) + f
  let g : E →ᵃ[ℝ] RDivisor Y := (Mori.RationalMap.transformDivisorₗ ℝ φ).toAffineMap.comp gK
  have hg : ∀ x, g x = Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + f x) :=
    fun x => rfl
  have hgC : ∀ x ∈ S, IsCartierCombination (g x) := fun x hx => by
    obtain ⟨m, r, L, hL, hD, -⟩ := (hwl x hx).isRelativelyNef
    exact ⟨m, r, L, hL, by rw [hg]; simpa only [toRDivisor_eq_mapCoeffs] using hD⟩
  have hgC₀ : IsCartierCombination (g x₀) :=
    hcl _ (isClosed_setOf_mem_submodule g
      (Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule Y) (hgC x₁ hx₁)) hgC
  have hnef₀ : IsRelativelyNef ℂ sY πY
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + f x₀)) := by
    obtain ⟨m, r, L, hL, hD⟩ := isCartierCombination_iff_aux.1 hgC₀
    refine ⟨m, r, L, hL, by rw [← hg]; exact hD, fun Γ hΓ x hx => ?_⟩
    obtain ⟨q, hq⟩ := exists_linearMap_isRIntersectionNumber (k := ℂ) (sY := sY) Γ
    rw [hq _ r L x hx]
    have hT : IsClosed {x' | 0 ≤ q (g x')} :=
      isClosed_le continuous_const (continuous_linear_apply g q)
    refine hcl _ hT fun x' hx' => ?_
    obtain ⟨m', r', L', hL', hD', hnn⟩ := (hwl x' hx').isRelativelyNef
    obtain ⟨y, hy⟩ := exists_isRIntersectionNumber_aux (k := ℂ) (sY := sY) hL' hD' Γ
    have := hq _ r' L' y hy
    show 0 ≤ q (g x')
    rw [hg, ← this]
    exact hnn Γ hΓ y hy
  obtain ⟨θ, hθ⟩ := hφ.isBirational.exists_functionField_ringHom
  have hnp₀ : RationalMap.IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + f x₀) := by
    refine (RationalMap.isNonPositive_iff_forall_isExceptional_isLogDiscrepancy_le sU hXq hYq hπs
      hπYs hφ hK hpair₀ hnef₀ θ hθ).2 ?_
    intro F _ a b ha hb
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    obtain ⟨b₀, hb₀, rfl⟩ := hb
    obtain ⟨qX, hqX⟩ := exists_linearMap_isDiscrepancy_sub ha₀
    obtain ⟨qY, hqY⟩ := exists_linearMap_isDiscrepancy_sub hb₀
    have hT : IsClosed {x | a₀ - qX (f x - f x₀) ≤
        b₀ - qY (Mori.RationalMap.transformDivisorₗ ℝ φ (f x - f x₀))} :=
      isClosed_le (continuous_const.sub (continuous_linear_apply_sub f qX x₀))
        (continuous_const.sub
          (continuous_linear_apply_sub f (qY ∘ₗ Mori.RationalMap.transformDivisorₗ ℝ φ) x₀))
    have h2 := hcl _ hT fun x hx => by
      have hdiff : IsCartierCombination (Mori.RationalMap.transformDivisor φ (f x) -
          Mori.RationalMap.transformDivisor φ (f x₀)) := by
        have : Mori.RationalMap.transformDivisor φ (f x) -
            Mori.RationalMap.transformDivisor φ (f x₀) = g x - g x₀ := by
          rw [hg, hg, map_add, map_add]; abel
        rw [this]
        exact (Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule Y).sub_mem
          (hgC x hx) hgC₀
      have hdX : IsDiscrepancy sX n K (f x) F.divisorialValuation (a₀ - qX (f x - f x₀)) :=
        hqX (f x) (hQ _)
      have hdY := hqY (Mori.RationalMap.transformDivisor φ (f x)) hdiff
      have hle := (hwl x hx).isNonPositive.le_of_isLogDiscrepancy θ hθ ⟨_, hdX, rfl⟩
        ⟨_, hdY, rfl⟩
      show a₀ - qX (f x - f x₀) ≤ b₀ - qY (Mori.RationalMap.transformDivisorₗ ℝ φ (f x - f x₀))
      rw [map_sub (Mori.RationalMap.transformDivisorₗ ℝ φ) (f x) (f x₀),
        Mori.RationalMap.transformDivisorₗ_apply, Mori.RationalMap.transformDivisorₗ_apply]
      linarith
    have h3 : a₀ ≤ b₀ := by simpa using h2
    linarith
  exact ⟨⟨⟨hmem₀, hpair₀, hlc₀⟩, hpe₀⟩, hlc₀, hYq, hnp₀, hnef₀⟩

end MMP.BCHM
