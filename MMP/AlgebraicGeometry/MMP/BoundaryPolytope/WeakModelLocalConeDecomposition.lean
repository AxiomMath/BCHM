module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmple
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakModelLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardRelativeLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.ConeDecompositionNearAdjoint
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice

/-!
# A cone decomposition on a weak log canonical model, near a point of `𝓦_{φ,A,π}(V)`

Let `π : X ⟶ U` be a morphism of normal projective complex varieties, `V` a rational affine
subspace of the `ℝ`-divisors on `X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, and
suppose some pair `(X, Δ₀)` is Kawamata log terminal. Let `φ : X ⤏ Y` be a birational contraction
over `U` onto a normal variety `Y`, projective over `U` via `π_Y`, and let `x ∈ 𝓦_{φ,A,π}(V)`.
Then there are an `ℝ`-divisor `Ξ₁` on `Y` with `K_Y + Ξ₁` `ℝ`-Cartier, finitely many curves
`C₁, …, C_k ⊆ Y` contracted by `π_Y` and `ε > 0` such that
`NE̅(Y/U) = NE̅(Y/U)_{(K_Y + Ξ₁) ≥ 0} + ∑ⱼ ℝ_{≥0} [Cⱼ]` and, for every `Δ ∈ 𝓛_A(V)` with
`‖Δ - x‖ < ε` and `K_Y + φ_* Δ` `ℝ`-Cartier, `K_Y + φ_* Δ - (K_Y + Ξ₁)` is numerically equivalent
over `U` to a `π_Y`-ample `ℝ`-Cartier divisor.

## Main results

* `exists_relativeClosedConeOfCurves_eq_add_hull_of_mem_weakLogCanonicalModelBoundaries`:
  the cone decomposition on `Y` and the local ampleness statement near `x`.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`. The canonical divisor `K` of `X`, of dimension `n`,
is an explicit argument shared by `𝓛_A(V)`, `𝓦_{φ,A,π}(V)` and the klt pair `(X, Δ₀)`. Following
the convention of `RationalMap.IsWeakLogCanonicalModel`, `K_Y = φ_* K` and
`K_Y + φ_* Δ = φ_* (K + Δ)`, the birational transform `RationalMap.transformDivisor`.

That `Y` is a projective variety is not assumed: it follows from the integrality of `Y`, the
projectivity of `π_Y` (part of `RationalMap.IsBirationalContractionOver`) and `π_Y ≫ s_U = s_Y`.

The space of `ℝ`-divisors carries no norm; `‖Δ - x‖ < ε` is the sup-norm condition
`|coeff_P Δ - coeff_P x| < ε` for every prime divisor `P`. Since `Δ - x` has finite support, and
all norms on a finite-dimensional space are equivalent, this is the condition of [BCHM] up to
changing `ε`.

The cone `NE(Y/U)` is `relativeClosedConeOfCurves`. The value of the `ℝ`-Cartier divisor
`K_Y + Ξ₁` on a class `z ∈ N₁(Y/U)` is computed from a presentation `K_Y + Ξ₁ = ∑ᵢ rᵢ Lᵢ` by
Cartier divisors as `∑ᵢ rᵢ (z · 𝒪_Y(Lᵢ))`; the decomposition is asserted for every presentation.
The finite family of curves is indexed by a finite type `ι`, and `∑ⱼ ℝ_{≥0}[Cⱼ]` is the cone
`PointedCone.hull ℝ` spanned by their classes.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Corollary 3.11.2
-/

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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

/-- A klt pair is log canonical. -/
private theorem isLogCanonical_of_klt_aux {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {D : RDivisor X}
    (h : IsKawamataLogTerminal sX n K D) : IsLogCanonical sX n K D := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun F hF a ha => ?_⟩
  have := h.2.2.2 F hF _ ⟨a, ha, rfl⟩
  linarith

/-- A klt pair has no non-klt centre. -/
private theorem not_isNonKltCentre_of_klt {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {D : RDivisor X}
    (h : IsKawamataLogTerminal sX n K D) (Z : Set X) : ¬ IsNonKltCentre sX D Z := by
  rintro ⟨-, F, n', K', b, -, hb, hb0⟩
  have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
    h.2.1 h.2.2.1 hb
  exact absurd (h.2.2.2 F.valuation
    (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
    (not_lt.2 hb0)

/-- `ℝ`-linear equivalence is reflexive. -/
private theorem rLE_refl {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (π : X ⟶ U) (A : RDivisor X) : RDivisor.RLinearlyEquivalentOver π A A :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

/-- `ℝ`-linear equivalence is symmetric. -/
private theorem rLE_symm {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B : RDivisor X} (h : RDivisor.RLinearlyEquivalentOver π A B) :
    RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

/-- `ℝ`-linear equivalence is transitive. -/
private theorem rLE_trans {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B C : RDivisor X} (h1 : RDivisor.RLinearlyEquivalentOver π A B)
    (h2 : RDivisor.RLinearlyEquivalentOver π B C) : RDivisor.RLinearlyEquivalentOver π A C := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · have e : A - C = (A - B) + (B - C) := by abel
    rw [e, h1, h2, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    abel

/-- A divisor on `X` which is `π`-ample is not based at any point of `X`: the augmented base
locus of a `π`-ample divisor is empty. -/
private theorem notMem_augmentedBaseLocusOver {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (hX : Mori.IsNormalVariety ℂ sX) (hU : Mori.IsQuasiProjectiveVariety ℂ sU) {π : X ⟶ U}
    (hπ : π ≫ sU = sX) {A : RDivisor X} (hA : IsRelativelyAmple π A) (y : X) :
    y ∉ (RDivisor.augmentedBaseLocusOver π A : Set X) := by
  have hH : IsRelativelyAmple π ((1 / 2 : ℝ) • A) := by
    obtain ⟨M, a, H, hM, ha, hH, hAeq⟩ := hA
    refine ⟨M, fun i => (1 / 2 : ℝ) * a i, H, hM, fun i => by have := ha i; positivity, hH, ?_⟩
    rw [hAeq, Finset.smul_sum]
    simp only [mul_smul]
  obtain ⟨C, hC, hyC⟩ := IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp
    hX hU hπ hH (fun _ : Unit => ({y} : Set X)) (fun _ => Set.singleton_nonempty y)
  have h1 : RDivisor.augmentedBaseLocusOver π A ≤
      RDivisor.stableBaseLocusOver π (A - (1 / 2 : ℝ) • A) := iInf₂_le _ hH
  have h2 : RDivisor.stableBaseLocusOver π (A - (1 / 2 : ℝ) • A) ≤ DivisorWithCoeffs.supp C := by
    have e : A - (1 / 2 : ℝ) • A = (1 / 2 : ℝ) • A := by module
    rw [e]
    exact iInf₂_le C hC
  intro hy
  exact hyC () (Set.singleton_subset_iff.2 (h2 (h1 hy)))

/-- Every prime divisor of `Y` has a coefficient in `φ_* D` equal to a coefficient in `D`, the
same for all `D`. -/
private theorem exists_coeff_transformDivisor {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)} (hX : Mori.IsVariety ℂ sX) (hY : Mori.IsNormalVariety ℂ sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hφ : RationalMap.IsBirationalContractionOver π πY φ) (Q : Mori.PrimeDivisor Y) :
    ∃ P : Mori.PrimeDivisor X, ∀ D : RDivisor X,
      (Mori.RationalMap.transformDivisor φ D).coeff Q = D.coeff P := by
  obtain ⟨P, hPQ⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
    by_contra hne
    exact hφ.not_isInverseExceptional Q fun P hP => hne ⟨P, hP⟩
  exact ⟨P, fun D => hφ.coeff_transformDivisor hX hY hPQ D⟩

/-- `0` is `ℝ`-Cartier. -/
private theorem isCartierCombination_zero_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

/-- `ℝ`-Cartier divisors form a real vector space. -/
private theorem isCartierCombination_add_smul_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsCartierCombination N) (c : ℝ) :
    IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

/-- The `ℝ`-divisor with coefficients `y i` along `E i` and `0` elsewhere. -/
private noncomputable def coordDivisor {X : Scheme.{0}} {r : ℕ} (E : Fin r → Mori.PrimeDivisor X) :
    (Fin r → ℝ) →ₗ[ℝ] RDivisor X :=
  Fintype.linearCombination ℝ fun i => (Finsupp.single (E i) (1 : ℝ) : RDivisor X)

open Classical in
private theorem coordDivisor_apply {X : Scheme.{0}} {r : ℕ} (E : Fin r → Mori.PrimeDivisor X)
    (y : Fin r → ℝ) (P : Mori.PrimeDivisor X) :
    coordDivisor E y P = ∑ i, if E i = P then y i else 0 := by
  simp [coordDivisor, Fintype.linearCombination_apply, Finsupp.finset_sum_apply,
    Finsupp.single_apply]

open Classical in
private theorem coordDivisor_coord {X : Scheme.{0}} {r : ℕ} {E : Fin r → Mori.PrimeDivisor X}
    (hE : Function.Injective E) {Δ : RDivisor X} (hΔ : ∀ Γ, Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E) :
    coordDivisor E (fun i => Δ.coeff (E i)) = Δ := by
  refine Finsupp.ext fun P => ?_
  rw [coordDivisor_apply]
  by_cases hP : P ∈ Set.range E
  · obtain ⟨j, rfl⟩ := hP
    rw [Finset.sum_eq_single j]
    · simp [DivisorWithCoeffs.coeff_apply]
    · intro i _ hij
      simp [hE.ne hij]
    · simp
  · have h0 : Δ P = 0 := by
      by_contra h
      exact hP (hΔ P (by rwa [DivisorWithCoeffs.coeff_apply]))
    rw [h0]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    rintro rfl
    exact hP ⟨i, rfl⟩

/-- Differences of points of `P` are small combinations of a fixed finite family of vectors lying
in the span of the differences. -/
private theorem exists_basis_coords {r : ℕ} (P : Set (Fin r → ℝ)) :
    ∃ (m : ℕ) (b : Fin m → (Fin r → ℝ)),
      (∀ k, b k ∈ Submodule.span ℝ {z | ∃ y ∈ P, ∃ y' ∈ P, z = y - y'}) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ P, ∀ x ∈ P, dist y x < ε →
        ∃ σ : Fin m → ℝ, (∀ k, |σ k| < δ) ∧ y - x = ∑ k, σ k • b k := by
  set W : Submodule ℝ (Fin r → ℝ) := Submodule.span ℝ {z | ∃ y ∈ P, ∃ y' ∈ P, z = y - y'}
  let bs := Module.finBasis ℝ W
  refine ⟨Module.finrank ℝ W, fun k => (bs k : Fin r → ℝ), fun k => (bs k).2, fun δ hδ => ?_⟩
  have hcont : Continuous (bs.equivFun : W →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ)) :=
    LinearMap.continuous_of_finiteDimensional _
  obtain ⟨ε, hε, hεδ⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := 0)) δ hδ
  refine ⟨ε, hε, fun y hy x hx hyx => ?_⟩
  have hmem : y - x ∈ W := Submodule.subset_span ⟨y, hy, x, hx, rfl⟩
  refine ⟨fun k => bs.repr ⟨y - x, hmem⟩ k, fun k => ?_, ?_⟩
  · have h1 := hεδ (x := (⟨y - x, hmem⟩ : W)) (by
      rw [dist_zero_right]
      change ‖y - x‖ < ε
      rwa [← dist_eq_norm])
    rw [map_zero, dist_zero_right] at h1
    calc |bs.repr ⟨y - x, hmem⟩ k| = ‖bs.equivFun ⟨y - x, hmem⟩ k‖ := by
          rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖bs.equivFun ⟨y - x, hmem⟩‖ := norm_le_pi_norm _ k
      _ < δ := h1
  · have h2 := congrArg Subtype.val (bs.sum_repr ⟨y - x, hmem⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm

/-- The push-forward of the divisors of a rational affine subspace (shifted by `A`) is supported
on a fixed finite set of prime divisors of the target. -/
private theorem exists_finset_support_transform {X Y : Scheme.{0}} (φ : X.RationalMap Y)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V) (A : RDivisor X) :
    ∃ S : Finset (Mori.PrimeDivisor Y), ∀ B ∈ V, ∀ Q,
      (Mori.RationalMap.transformDivisor φ (A + B)).coeff Q ≠ 0 → Q ∈ S := by
  classical
  obtain ⟨p, D₀, D, rfl⟩ := hV
  refine ⟨(Mori.RationalMap.transformDivisor φ A).support ∪
    (Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor D₀)).support ∪
    Finset.univ.biUnion (fun i => (Mori.RationalMap.transformDivisor φ
      (QDivisor.toRDivisor (D i))).support), ?_⟩
  rintro B ⟨t, rfl⟩ Q hQ
  by_contra hQS
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists,
    Finsupp.mem_support_iff, not_not] at hQS
  obtain ⟨⟨h1, h2⟩, h3⟩ := hQS
  apply hQ
  have e : Mori.RationalMap.transformDivisor φ
      (A + (QDivisor.toRDivisor D₀ + ∑ i, t i • QDivisor.toRDivisor (D i))) =
      Mori.RationalMap.transformDivisor φ A +
        (Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor D₀) +
          ∑ i, t i • Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor (D i))) := by
    simp only [← Mori.RationalMap.transformDivisorₗ_apply ℝ, map_add, map_sum, map_smul]
  rw [DivisorWithCoeffs.coeff_apply, e, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.finset_sum_apply]
  simp [h1, h2, h3]

end Aux

/-- **A cone decomposition on a weak log canonical model, near a point of `𝓦_{φ,A,π}(V)`.**
Let `π : X ⟶ U` be a morphism over `ℂ` of normal projective complex varieties, `K` a canonical
divisor of `X` of dimension `n`, `V` a rational affine subspace of the `ℝ`-divisors on `X`, `A` an
effective `π`-ample `ℚ`-Cartier `ℚ`-divisor and `(X, Δ₀)` a klt pair. Let `φ : X ⤏ Y` be a
birational contraction over `U` onto a normal integral `Y` with `π_Y ≫ s_U = s_Y`, and
`x ∈ 𝓦_{φ,A,π}(V)`. Then there are an `ℝ`-divisor `Ξ₁` on `Y` with `φ_* K + Ξ₁` `ℝ`-Cartier,
finitely many curves `C j` contracted by `π_Y` and `ε > 0` such that, for every presentation of
`φ_* K + Ξ₁` by Cartier divisors, `NE̅(Y/U)` is the sum of its part where `φ_* K + Ξ₁` is
non-negative and the cone spanned by the `[C j]`; and for every `Δ ∈ 𝓛_A(V)` with
`|coeff_P Δ - coeff_P x| < ε` for all `P` and `φ_* (K + Δ)` `ℝ`-Cartier, the divisor
`φ_* (K + Δ) - (φ_* K + Ξ₁)` is numerically equivalent over `U` to a `π_Y`-ample divisor. -/
@[mmp "lem_bcv_poly_weak_local_package"]
public theorem exists_relativeClosedConeOfCurves_eq_add_hull_of_mem_weakLogCanonicalModelBoundaries
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [QuasiCompact sY]
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : RationalMap.IsBirationalContractionOver π πY φ)
    {n : ℕ} {K : Divisor X} {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {A : QDivisor X} (hA : A.IsEffective) (hAQ : A.IsQCartier)
    (hAamp : IsRelativelyAmple π (QDivisor.toRDivisor A))
    {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    {x : RDivisor X}
    (hx : x ∈ weakLogCanonicalModelBoundaries sX sY n K π πY φ (QDivisor.toRDivisor A) V) :
    ∃ Ξ₁ : RDivisor Y,
      IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K) + Ξ₁) ∧
      ∃ (ι : Type) (_ : Finite ι) (C : ι → ProperCurve sY) (hC : ∀ j, (C j).IsContractedBy πY),
        (∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y) (hL : ∀ i, (L i).IsCartier),
          Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K) + Ξ₁ =
              ∑ i, r i • Divisor.toRDivisor (L i) →
            (relativeClosedConeOfCurves sY πY : Set (RelativeNumericalCurveClasses sY πY)) =
              {z | z ∈ relativeClosedConeOfCurves sY πY ∧
                0 ≤ ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
                  RelativeNumericalCurveClasses.degree sY πY (L i).divisorialSheaf z)} +
              (PointedCone.hull ℝ (Set.range fun j => (C j).relativeClass πY (hC j)) :
                Set (RelativeNumericalCurveClasses sY πY))) ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
            (∀ P, |Δ.coeff P - x.coeff P| < ε) →
            IsCartierCombination
              (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) →
            ∃ H : RDivisor Y, IsRelativelyAmple πY H ∧
              IsWeilNumericallyEquivalentOver ℂ sY πY
                (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) -
                  (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K) + Ξ₁)) H := by
  classical
  have hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  have hXn : Mori.IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  haveI hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : U.IsSeparated := ⟨by
    rw [show (Limits.terminal.from U) = sU ≫ (Limits.terminal.from (Spec (.of ℂ))) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hU hφ.isGrothendieckProjective_target hπY
  have hYv : Mori.IsVariety ℂ sY := hYp.toIsVariety
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  have hYn : Mori.IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  have hπproj : IsGrothendieckProjective π := hφ.isGrothendieckProjective
  have hxpe := hx.1.2
  have hxW := hx.2
  obtain ⟨hxmem, hxlp, hxlc⟩ := hx.1.1
  obtain ⟨Bx, hBx, hxeq⟩ := Set.mem_vadd_set.1 hxmem
  have hxeq' : x = QDivisor.toRDivisor A + Bx := by rw [← hxeq]; rfl
  have hBx0 : 0 ≤ Bx := fun P => hBx.2 P
  haveI : IsDominant π := hxpe.isDominant
  have hA0 : 0 ≤ QDivisor.toRDivisor A := fun P => by
    have := hA P
    show (0 : ℝ) ≤ ((A P : ℚ) : ℝ)
    exact_mod_cast this
  have hAbig : (QDivisor.toRDivisor A).IsBigOver π :=
    RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hπproj hAamp (B := 0) le_rfl
      (by rw [add_zero]; exact rLE_refl π _)
  have hlcA : IsLogCanonical sX n K (QDivisor.toRDivisor A + Bx) := hxeq' ▸ hxlc
  have hZ : ∀ Z : Set X, IsNonKltCentre sX (QDivisor.toRDivisor A + Bx) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π (QDivisor.toRDivisor A) : Set X) := by
    rintro Z ⟨-, F, n', K', b, hZF, -, -⟩ hsub
    have h1 := (Helpers_lem_bcv_add_divisor_avoiding_centres.center_subset_iff_mem
      (Z := (∅ : Set X)) isClosed_empty F).1 (by
        rw [hZF]
        intro z hz
        exact (notMem_augmentedBaseLocusOver hXn hUq hπ hAamp z (hsub hz)).elim)
    exact h1
  obtain ⟨A', B', hA'e, hA'q, hA'amp, hB'0, hklt', hrle⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver hX hU hπ hlcA hA0
      hAbig hBx0 hZ hΔ₀
  have hlc' : IsLogCanonical sX n K (QDivisor.toRDivisor A' + B') :=
    isLogCanonical_of_klt_aux hklt'
  have hrle1 : RDivisor.RLinearlyEquivalentOver π
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B')) (Divisor.toRDivisor K + x) := by
    rw [hxeq']; exact hrle
  have hrle2 : RDivisor.RLinearlyEquivalentOver π
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B'))
      ((1 : ℝ) • (Divisor.toRDivisor K + x)) := by
    rw [one_smul]; exact hrle1
  have hφ' : RationalMap.IsWeakLogCanonicalModel sX sY π πY n K
      (QDivisor.toRDivisor A' + B') φ :=
    ((MMP.BCHM.RationalMap.isWeakLogCanonicalModel_iff_of_rLinearlyEquivalentOver hXq hxlc hlc'
      one_pos hrle2 φ).1 hxW)
  have hkltY' := hφ'.isNonPositive.isKawamataLogTerminal_transformDivisor hklt' hYn
  have hA'big : (QDivisor.toRDivisor A').IsBigOver π :=
    RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hπproj hA'amp (B := 0) le_rfl
      (by rw [add_zero]; exact rLE_refl π _)
  have hA'Ybig : RDivisor.IsBigOver πY
      (Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor A')) :=
    hφ.isBigOver_transformDivisor hXn hYn hA'big
  rw [map_add] at hkltY'
  have hnonneg : ∀ D : RDivisor X, 0 ≤ D → 0 ≤ Mori.RationalMap.transformDivisor φ D := by
    intro D hD
    refine Finsupp.le_def.2 fun Q => ?_
    obtain ⟨P, hP⟩ := exists_coeff_transformDivisor hXv hYn hφ Q
    have h1 : (Mori.RationalMap.transformDivisor φ D) Q = D P := hP D
    have h2 : (0 : ℝ) ≤ D P := Finsupp.le_def.1 hD P
    rw [Finsupp.coe_zero, Pi.zero_apply, h1]
    exact h2
  have hA'0 : 0 ≤ QDivisor.toRDivisor A' := by
    have h0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hA'e
    intro P
    have h1 : (0 : ℝ) ≤ ((A' P : ℚ) : ℝ) := by exact_mod_cast h0 P
    exact h1
  have hlcY : IsLogCanonical sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor A') +
        Mori.RationalMap.transformDivisor φ B') :=
    isLogCanonical_of_klt_aux hkltY'
  obtain ⟨AY, BY, hAYe, hAYq, hAYamp, hBY0, hkltΞ, hrleY⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver hYp hU hπY hlcY
      (hnonneg _ hA'0) hA'Ybig (hnonneg _ hB'0)
      (fun Z hZ' => absurd hZ' (not_isNonKltCentre_of_klt hkltY' Z)) hkltY'
  have hAY0 : 0 ≤ QDivisor.toRDivisor AY := by
    have h0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hAYe
    intro P
    have h1 : (0 : ℝ) ≤ ((AY P : ℚ) : ℝ) := by exact_mod_cast h0 P
    exact h1
  have hlcΞ : IsLogCanonical sY n (Mori.RationalMap.transformDivisor φ K)
      (QDivisor.toRDivisor AY + BY) := isLogCanonical_of_klt_aux hkltΞ
  have hlin := RDivisor.RLinearlyEquivalentOver.transformDivisor_of_isBirationalContractionOver
    sU hXn hYn hπ hπY hφ hrle1
  have hKe : Mori.RationalMap.transformDivisor φ
      (Divisor.toRDivisor K + (QDivisor.toRDivisor A' + B')) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        (Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor A') +
          Mori.RationalMap.transformDivisor φ B') := by
    simp only [map_add, transformDivisor_toRDivisor_aux]
  rw [hKe] at hlin
  have hnum : IsWeilNumericallyEquivalentOver ℂ sY πY
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + x))
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        (QDivisor.toRDivisor AY + BY)) :=
    RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ) (sX := sY)
      (rLE_trans (rLE_symm hlin) (rLE_symm hrleY))
  obtain ⟨S, hS⟩ := exists_finset_support_transform φ hV (QDivisor.toRDivisor A)
  let E : Fin S.card → Mori.PrimeDivisor Y := fun i => (S.equivFin.symm i).1
  have hEinj : Function.Injective E := fun i j h => S.equivFin.symm.injective (Subtype.ext h)
  have hrangeE : ∀ Q ∈ S, Q ∈ Set.range E := fun Q hQ => ⟨S.equivFin ⟨Q, hQ⟩, by simp [E]⟩
  set Lset := logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V with hLset
  have hdec : ∀ Δ ∈ Lset, ∃ B ∈ V, Δ = QDivisor.toRDivisor A + B := by
    intro Δ hΔ
    obtain ⟨B, hB, hBeq⟩ := Set.mem_vadd_set.1 hΔ.1
    exact ⟨B, hB.1, by rw [← hBeq]; rfl⟩
  have hsupp : ∀ Δ ∈ Lset, ∀ Γ,
      (Mori.RationalMap.transformDivisor φ Δ).coeff Γ ≠ 0 → Γ ∈ Set.range E := by
    intro Δ hΔ Γ hΓ
    obtain ⟨B, hB, rfl⟩ := hdec Δ hΔ
    exact hrangeE Γ (hS B hB Γ hΓ)
  let c : RDivisor X → (Fin S.card → ℝ) := fun Δ i =>
    (Mori.RationalMap.transformDivisor φ Δ).coeff (E i)
  have hcoord : ∀ Δ ∈ Lset, coordDivisor E (c Δ) = Mori.RationalMap.transformDivisor φ Δ :=
    fun Δ hΔ => coordDivisor_coord hEinj (hsupp Δ hΔ)
  let Lc : Set (RDivisor X) := {Δ | Δ ∈ Lset ∧
    IsCartierCombination (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ))}
  obtain ⟨m, b, hbmem, hbε⟩ := exists_basis_coords (c '' Lc)
  have hcart : ∀ z ∈ Submodule.span ℝ {z | ∃ y ∈ c '' Lc, ∃ y' ∈ c '' Lc, z = y - y'},
      IsCartierCombination (coordDivisor E z) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_, ⟨Δ, hΔ, rfl⟩, _, ⟨Δ', hΔ', rfl⟩, rfl⟩ := hz
      rw [map_sub, hcoord Δ hΔ.1, hcoord Δ' hΔ'.1]
      have := isCartierCombination_add_smul_aux hΔ.2 hΔ'.2 (-1)
      convert this using 1
      simp only [map_add]
      module
    | zero => rw [map_zero]; exact isCartierCombination_zero_aux
    | add a b _ _ ha hb =>
      rw [map_add]
      simpa using isCartierCombination_add_smul_aux ha hb 1
    | smul a z _ hz =>
      rw [map_smul]
      simpa using isCartierCombination_add_smul_aux isCartierCombination_zero_aux hz a
  let e : Fin m → RDivisor Y := fun k => coordDivisor E (b k)
  have he : ∀ k, IsCartierCombination (e k) := fun k => hcart _ (hbmem k)
  have hxL : x ∈ Lset := hx.1.1
  have hxcart : IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + x)) := by
    obtain ⟨m', r', L', hL', heq, -⟩ := hxW.isRelativelyNef
    exact ⟨m', r', L', hL', heq⟩
  have hxLc : x ∈ Lc := ⟨hxL, hxcart⟩
  obtain ⟨Ξ₁, hΞ₁, ι, hfin, C, hC, -, hcone, δ, hδ, hpert⟩ :=
    IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_and_isRelativelyAmple hYp hU πY
      hπY (K := Mori.RationalMap.transformDivisor φ K) (A := QDivisor.toRDivisor AY) (B := BY)
      (Ξ₀ := QDivisor.toRDivisor AY + BY)
      (L := Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + x))
      hlcΞ hAY0 hAYamp hBY0 hkltΞ hnum e he
  obtain ⟨ε, hε, hεprop⟩ := hbε δ hδ
  refine ⟨Ξ₁, ?_, ι, hfin, C, hC, ?_, ε, hε, ?_⟩
  · rw [transformDivisor_toRDivisor_aux]; exact hΞ₁
  · intro m' r L hL hsum
    rw [transformDivisor_toRDivisor_aux] at hsum
    exact hcone m' r L hL hsum
  · intro Δ hΔ hclose hcartΔ
    have hΔLc : Δ ∈ Lc := ⟨hΔ, hcartΔ⟩
    have hdist : dist (c Δ) (c x) < ε := by
      rw [dist_pi_lt_iff hε]
      intro i
      obtain ⟨P, hP⟩ := exists_coeff_transformDivisor hXv hYn hφ (E i)
      show dist ((Mori.RationalMap.transformDivisor φ Δ).coeff (E i))
        ((Mori.RationalMap.transformDivisor φ x).coeff (E i)) < ε
      rw [hP Δ, hP x, Real.dist_eq]
      exact hclose P
    obtain ⟨σ, hσ, hsum⟩ := hεprop (c Δ) ⟨Δ, hΔLc, rfl⟩ (c x) ⟨x, hxLc, rfl⟩ hdist
    obtain ⟨H, hH, hHeq⟩ := hpert σ hσ
    refine ⟨H, hH, ?_⟩
    have hdiff : Mori.RationalMap.transformDivisor φ Δ - Mori.RationalMap.transformDivisor φ x =
        ∑ k, σ k • e k := by
      have h1 := congrArg (coordDivisor E) hsum
      rw [map_sub, map_sum] at h1
      simp only [map_smul] at h1
      rw [hcoord Δ hΔ, hcoord x hxL] at h1
      exact h1
    have hΔdec : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) =
        Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + x) + ∑ k, σ k • e k := by
      rw [← hdiff]
      simp only [map_add]
      abel
    rw [hΔdec, transformDivisor_toRDivisor_aux]
    exact hHeq

end MMP.BCHM
