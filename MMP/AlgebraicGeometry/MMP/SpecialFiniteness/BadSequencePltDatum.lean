module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.PltDatum
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.SpecialFamily
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.SupNorm
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogCanonicalModel
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PolytopeCoordinates
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.DltBoundaryLcModelApprox
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.WeakLcModelCanonicalChoice
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.DltBoundaryConstruction
public import MMP.AlgebraicGeometry.Singularities.Plt.OpenInCoefficients
public import MMP.AlgebraicGeometry.Singularities.DltFloor.PrimeFloorPlt
public import MMP.AlgebraicGeometry.Singularities.Dlt.DltLogCanonical
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.WeakLcModelNumericalInvariance
public import MMP.AlgebraicGeometry.Positivity.RelativelyAmpleSmul

/-!
# A sequence of special weak log canonical models has a plt datum

Let `U` be a normal projective variety over `ℂ`, `π : X ⟶ U` a surjective projective morphism
from a `ℚ`-factorial normal variety `X`, `V` a rational affine subspace of the `ℝ`-divisors on
`X`, `S` a finite set of prime divisors of `X`, `T ∈ S`, `(X, Δ_T)` a plt pair with
`⌊Δ_T⌋ = T`, `𝔉` a finite set of prime divisors of `X` with `T ∉ 𝔉` and `A₁ ≥ 0` a `π`-ample
`ℚ`-Cartier `ℚ`-divisor. If every `φ_i : X ⤏ Y_i` with `i ≥ 1` lies in the special family
determined by `V`, `S`, `A₁` and `𝔉` (`RationalMap.IsInSpecialFamily`), then the sequence
`(φ_i)` admits a plt datum along `T` (`IsPltDatum`): there are an infinite set `I` of indices, an
effective `π`-ample `ℚ`-Cartier `ℚ`-divisor `A`, a plt `ℚ`-divisor `Δ⁺` with `⌊Δ⁺⌋ = T` and a
real `β > 0` such that for each `i ∈ I` the map `φ_i` is a log canonical model of `K_X + Θ_i` for
a plt boundary `Θ_i` with `⌊Θ_i⌋ = T`, where the `Θ_i - T` have a common support, the
coefficients of `Θ_i - T - A` on it are at least `β`, and `T + A ≤ Θ_i ≤ Δ⁺`.

## Main results

* `exists_isPltDatum_of_isInSpecialFamily`: the existence of the plt datum.

## Implementation notes

The varieties are `ℂ`-schemes in universe `0`, with structure morphisms $s_X$, $s_U$,
$s_{Y_i}$, and `π` is a morphism over `ℂ`: $π ≫ s_U = s_X$.
The sequence is indexed by `ℕ` and only the indices `i ≥ 1` are assumed to lie in the family.
The plt datum `IsPltDatum` refers to a canonical divisor `K` of `X` of dimension `n`;
the conclusion asserts the existence of such a pair `(n, K)` together with the datum, the log
canonical model conditions forcing `K` to be a canonical divisor of `X`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- A rational polyhedron in `ℝ^r` is closed, so a rational polytope is compact. -/
private theorem isCompact_of_isRationalPolytope_aux {r : ℕ} {P : Set (Fin r → ℝ)}
    (h : MMP.IsRationalPolytope P) : IsCompact P := by
  obtain ⟨⟨E, I, rfl⟩, hb⟩ := h
  refine Metric.isCompact_of_isClosed_isBounded ?_ hb
  have h1 : IsClosed {x : Fin r → ℝ | ∀ f ∈ E, MMP.Fourfold.ratAffineForm f x = 0} := by
    have : {x : Fin r → ℝ | ∀ f ∈ E, MMP.Fourfold.ratAffineForm f x = 0} =
        ⋂ f ∈ E, {x | MMP.Fourfold.ratAffineForm f x = 0} := by ext; simp
    rw [this]
    exact isClosed_biInter fun f _ =>
      isClosed_eq (MMP.Fourfold.continuous_ratAffineForm f) continuous_const
  have h2 : IsClosed {x : Fin r → ℝ | ∀ f ∈ I, 0 ≤ MMP.Fourfold.ratAffineForm f x} := by
    have : {x : Fin r → ℝ | ∀ f ∈ I, 0 ≤ MMP.Fourfold.ratAffineForm f x} =
        ⋂ f ∈ I, {x | 0 ≤ MMP.Fourfold.ratAffineForm f x} := by ext; simp
    rw [this]
    exact isClosed_biInter fun f _ =>
      isClosed_le continuous_const (MMP.Fourfold.continuous_ratAffineForm f)
  exact h1.inter h2

private theorem abs_coeff_le_supNorm_aux {X : Scheme.{0}} (D : RDivisor X)
    (P : Mori.PrimeDivisor X) : |D.coeff P| ≤ DivisorWithCoeffs.supNorm D := by
  unfold DivisorWithCoeffs.supNorm
  by_cases hP : P ∈ D.support
  · have := Finset.le_sup (f := fun P => ‖D.coeff P‖₊) hP
    have h2 := NNReal.coe_le_coe.mpr this
    simpa [Real.norm_eq_abs] using h2
  · have h0 : D.coeff P = 0 := by
      rw [DivisorWithCoeffs.coeff_apply]
      exact Finsupp.notMem_support_iff.mp hP
    rw [h0, abs_zero]
    exact NNReal.coe_nonneg _

private theorem supNorm_lt_of_forall_aux {X : Scheme.{0}} (v : RDivisor X) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ Q, |v.coeff Q| < ε) : DivisorWithCoeffs.supNorm v < ε := by
  unfold DivisorWithCoeffs.supNorm
  have h1 : (v.support.sup fun P => ‖v.coeff P‖₊) < ε.toNNReal := by
    rw [Finset.sup_lt_iff (by simpa using hε)]
    intro Q _
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hε.le]
    simpa using h Q
  have := NNReal.coe_lt_coe.2 h1
  rwa [Real.coe_toNNReal _ hε.le] at this

/-- A sequence in a set of divisors with a compact coordinate polytope has a cluster point in the
set, in the sup norm. -/
private theorem exists_mem_forall_infinite_supNorm_lt_aux {X : Scheme.{0}} {L : Set (RDivisor X)}
    {r : ℕ} {E : Fin r → Mori.PrimeDivisor X}
    (hsupp : ∀ Δ ∈ L, ∀ Γ, Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (hpoly : MMP.IsRationalPolytope ((fun Δ : RDivisor X => fun i => Δ.coeff (E i)) '' L))
    (D : ℕ → RDivisor X) (hD : ∀ i, 0 < i → D i ∈ L) :
    ∃ Dl ∈ L, ∀ ε : ℝ, 0 < ε →
      {i : ℕ | 0 < i ∧ DivisorWithCoeffs.supNorm (D i - Dl) < ε}.Infinite := by
  classical
  set c : RDivisor X → (Fin r → ℝ) := fun Δ i => Δ.coeff (E i) with hc
  have hK : IsCompact (c '' L) := isCompact_of_isRationalPolytope_aux hpoly
  have hev : Filter.map (fun i => c (D i)) Filter.atTop ≤ Filter.principal (c '' L) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    filter_upwards [Filter.eventually_gt_atTop 0] with i hi using ⟨D i, hD i hi, rfl⟩
  obtain ⟨x, hxK, hx⟩ := hK.exists_mapClusterPt hev
  obtain ⟨Dl, hDl, rfl⟩ := hxK
  refine ⟨Dl, hDl, fun ε hε => ?_⟩
  have h1 : ∃ᶠ i in Filter.atTop, c (D i) ∈ Metric.ball (c Dl) ε :=
    mapClusterPt_iff_frequently.1 hx _ (Metric.ball_mem_nhds _ hε)
  have h2 : ∃ᶠ i in Filter.atTop, 0 < i ∧ DivisorWithCoeffs.supNorm (D i - Dl) < ε := by
    refine (h1.and_eventually (Filter.eventually_gt_atTop 0)).mono fun i ⟨hi, hi0⟩ => ⟨hi0, ?_⟩
    refine supNorm_lt_of_forall_aux _ hε fun Q => ?_
    by_cases hQ : Q ∈ Set.range E
    · obtain ⟨j, rfl⟩ := hQ
      have := (dist_pi_lt_iff hε).1 (Metric.mem_ball.1 hi) j
      rw [Real.dist_eq] at this
      simpa [hc] using this
    · have h0 : ∀ Δ ∈ L, Δ.coeff Q = 0 := fun Δ hΔ => by
        by_contra hne
        exact hQ (hsupp Δ hΔ Q hne)
      have e1 := h0 _ (hD i hi0)
      have e2 := h0 _ hDl
      have : (D i - Dl).coeff Q = 0 := by
        simp only [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply] at e1 e2 ⊢
        rw [e1, e2]; simp
      rw [this, abs_zero]; exact hε
  exact Nat.frequently_atTop_iff_infinite.1 h2

/-- A rational affine subspace of the `ℝ`-divisors is a finite dimensional affine subspace. -/
private theorem exists_affineSubspace_eq_aux {X : Scheme.{0}} {V : Set (RDivisor X)}
    (hV : RDivisor.IsRationalAffineSubspace V) :
    ∃ W : AffineSubspace ℝ (RDivisor X), FiniteDimensional ℝ W.direction ∧
      (W : Set (RDivisor X)) = V := by
  obtain ⟨p, D₀, D, rfl⟩ := hV
  refine ⟨AffineSubspace.mk' (QDivisor.toRDivisor D₀)
    (Submodule.span ℝ (Set.range fun i => QDivisor.toRDivisor (D i))), ?_, ?_⟩
  · rw [AffineSubspace.direction_mk']
    exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  · ext B
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', Set.mem_range, vsub_eq_sub]
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [hc]; abel⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, by abel⟩

/-- The coefficientwise bookkeeping of the last step: the coefficients `x` of `Θ¹_i`, `a` of `A^♭`,
`t` of `Θ_i`, `y` of `Θ_∞` and `c` of `Δ⁺` at one prime divisor of `Σ`. -/
private theorem coeff_bookkeeping_aux {β₀ δ x a t y c : ℝ} (hβ₀ : 0 < β₀) (hδ : 0 < δ)
    (hx : β₀ ≤ x) (hxa : a ≤ x) (ha0 : 0 ≤ a) (haβ : 0 < a → β₀ ≤ a)
    (ht : |t - x| < min (β₀ / 4) (δ / 4)) (hxy : |x - y| < δ / 4) (hy0 : 0 ≤ y)
    (hc1 : y + δ / 2 < c) (hc2 : c < y + δ) :
    β₀ / 4 ≤ t - a / 2 ∧ a / 2 ≤ t ∧ 0 < t ∧ t ≤ c ∧ |t - y| < δ ∧ 0 ≤ c ∧ |c - y| < δ := by
  have h1 := lt_of_lt_of_le ht (min_le_left _ _)
  have h2 := lt_of_lt_of_le ht (min_le_right _ _)
  rw [abs_lt] at h1 h2 hxy
  have hat : β₀ / 4 ≤ t - a / 2 := by
    rcases ha0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := haβ h; linarith
  refine ⟨hat, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · rw [abs_lt]; constructor <;> linarith
  · linarith
  · rw [abs_lt]; constructor <;> linarith

private theorem toRDivisor_single_aux {X : Scheme.{0}} (P : Mori.PrimeDivisor X) (q : ℚ) :
    QDivisor.toRDivisor (Finsupp.single P q) = Finsupp.single P (q : ℝ) := by
  ext Q
  rw [QDivisor.coeff_toRDivisor]
  by_cases h : P = Q
  · subst h; simp [DivisorWithCoeffs.coeff_apply]
  · simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, h]

end Aux

/-- **A sequence in `𝔐(V, S, A₁, 𝔉)` has a plt datum.** Let `U` be a normal projective variety
over `ℂ`, `π : X ⟶ U` a surjective projective morphism over `ℂ` from a `ℚ`-factorial normal
variety `X`, `V` a rational affine subspace of the `ℝ`-divisors on `X`, `S` a finite set of prime
divisors of `X` and `T ∈ S`, `(X, Δ_T)` a plt pair with `⌊Δ_T⌋ = T`, `𝔉` a finite set of prime
divisors with `T ∉ 𝔉`, and `A₁ ≥ 0` a `π`-ample `ℚ`-Cartier `ℚ`-divisor. If `φ_i : X ⤏ Y_i`
belongs to `𝔐(V, S, A₁, 𝔉)` for every `i ≥ 1`, then for some canonical divisor `K` of `X` (of
dimension `n`) the sequence `(φ_i)` has a plt datum `(A, Σ, Δ⁺, β, I, Θ)` along `T`. -/
@[mmp "lem_bsl_bad_plt"]
public theorem exists_isPltDatum_of_isInSpecialFamily
    {X U : Scheme.{0}} {Y : ℕ → Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sY : ∀ i, Y i ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [∀ i, IsLocallyNoetherian (Y i)] [∀ i, IsNormal (Y i)]
    (hU : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπs : Surjective π) (hπU : π ≫ sU = sX)
    (hX : Fourfold.IsQFactorial sX)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {S : Finset (Mori.PrimeDivisor X)} {T : Mori.PrimeDivisor X} (hTS : T ∈ S)
    {ΔT : RDivisor X} (hΔT : IsPurelyLogTerminal sX ΔT)
    (hΔTT : DivisorWithCoeffs.roundDown ΔT = Finsupp.single T 1)
    {𝔉 : Finset (Mori.PrimeDivisor X)} (hT𝔉 : T ∉ 𝔉)
    {A₁ : QDivisor X} (hA₁ : 0 ≤ A₁) (hA₁a : IsRelativelyAmple π A₁.toRDivisor)
    (hA₁q : A₁.IsQCartier)
    {πY : ∀ i, Y i ⟶ U} {φ : ∀ i, X.RationalMap (Y i)}
    (hφ : ∀ i, 0 < i →
      RationalMap.IsInSpecialFamily sX (sY i) sU π (πY i) V S A₁ (𝔉 : Set _) (φ i)) :
    ∃ (n : ℕ) (K : Divisor X) (A : QDivisor X) (Ps : Finset (Mori.PrimeDivisor X))
      (Δ : QDivisor X) (β : ℝ) (I : Set ℕ) (Θ : ℕ → RDivisor X),
      IsPltDatum sX sY π πY n K φ T A Ps Δ β I Θ := by
  classical
  haveI : PerfectField ℂ := inferInstance
  haveI hUnorm : IsNormal U := hUn.2
  have hXp : Mori.IsProjectiveVariety ℂ sX := Mori.IsProjectiveVariety.of_isProjective hU hπ hπU
  haveI : QuasiCompact sX := hXp.toIsVariety.toQuasiCompact
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  obtain ⟨W, hWfd, hWV⟩ := exists_affineSubspace_eq_aux hV
  subst hWV
  haveI := hWfd
  obtain ⟨n, K, B₀, -, -, hW1⟩ := (hφ 1 one_pos).exists_isWeakLogCanonicalModel
  have hK : K.IsCanonicalDivisor sX n := hW1.isLogCanonical.2.1
  set A₀ : RDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℝ) + A₁.toRDivisor with hA₀
  have hfam : ∀ i : ℕ, ∃ B : RDivisor X, 0 < i → (B ∈ (W : Set (RDivisor X)) ∧ 0 ≤ B ∧
      RationalMap.IsWeakLogCanonicalModel sX (sY i) π (πY i) n K (A₀ + B) (φ i)) := by
    intro i
    by_cases hi : 0 < i
    · obtain ⟨n', K', B, hBV, hB0, hW⟩ := (hφ i hi).exists_isWeakLogCanonicalModel
      obtain rfl : n' = n := by
        have h1 := hW.isLogCanonical.2.1.topologicalKrullDim_eq
        have h2 := hK.topologicalKrullDim_eq
        rw [h1] at h2
        exact_mod_cast h2
      exact ⟨B, fun _ => ⟨hBV, hB0, hW.of_isCanonicalDivisor hK⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose B hB using hfam
  have hmem : ∀ i, 0 < i → A₀ + B i ∈ logCanonicalBoundaries sX n K A₀ (W : Set (RDivisor X)) := by
    intro i hi
    obtain ⟨hBV, hB0, hWi⟩ := hB i hi
    have hlc := hWi.isLogCanonical
    refine ⟨Set.mem_vadd_set.2 ⟨B i, ⟨hBV, DivisorWithCoeffs.isEffective_iff_nonneg.2
      (fun P => hB0 P)⟩, rfl⟩, ⟨hlc.1.isNormalVariety, DivisorWithCoeffs.isEffective_iff_nonneg.2
      fun P => (hlc.1.isBoundary P).1, n, K, hlc.2.1, hX.isCartierCombination _⟩, hlc⟩
  obtain ⟨p, D₀, D, hVeq⟩ := hV
  set A₀q : QDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℚ) + A₁ with hA₀q
  have hA₀q' : QDivisor.toRDivisor A₀q = A₀ := by
    rw [hA₀q, map_add, map_sum]
    simp only [toRDivisor_single_aux, Rat.cast_one]
    rfl
  obtain ⟨r, E, -, -, -, -, hsupp, hpoly⟩ :=
    exists_coeff_isRationalPolytope_logCanonicalBoundaries hXq D₀ D hVeq n K A₀q
  rw [hA₀q'] at hsupp hpoly
  obtain ⟨Dinf, hDinf, hcl⟩ :=
    exists_mem_forall_infinite_supNorm_lt_aux hsupp hpoly (fun i => A₀ + B i) hmem
  obtain ⟨Ps, Aflat, β₀, C, Θ, hTPs, hAf0, hAfq, hAfa, hβ₀, hC, hAfβ, hPsNum, hlip, hΘ⟩ :=
    exists_isDivisoriallyLogTerminal_isWeilNumericallyEquivalentOver (k := ℂ) hU hπ hπU hX n K W
      hTS hΔT hΔTT hA₁ hA₁a
  obtain ⟨hΘnum, hΘdlt, hΘrd, hΘsupp, hΘcoef, hΘA⟩ := hΘ Dinf hDinf
  have hΘplt : IsPurelyLogTerminal sX (Θ Dinf) :=
    hΘdlt.isPurelyLogTerminal_of_roundDown_eq_single hΘrd
  have hsuppinf : (Θ Dinf).support ⊆ insert T Ps := by
    intro Q hQ
    by_cases hQT : Q = T
    · exact Finset.mem_insert.2 (Or.inl hQT)
    · refine Finset.mem_insert_of_mem ?_
      rw [← hΘsupp, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply,
        if_neg (fun h => hQT h.symm), sub_zero]
      exact Finsupp.mem_support_iff.1 hQ
  obtain ⟨δ, hδ, hopen⟩ := hΘplt.exists_pos_isPurelyLogTerminal hX hΘrd hsuppinf
  set ε : ℝ := δ / (4 * (C + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hCε : C * ε < δ / 4 := by
    have h1 : ε * (C + 1) = δ / 4 := by rw [hεdef]; field_simp
    nlinarith
  set I : Set ℕ := {i : ℕ | 0 < i ∧ DivisorWithCoeffs.supNorm (A₀ + B i - Dinf) < ε} with hI
  have hIinf : I.Infinite := hcl ε hε
  set ζ : ℝ := min (β₀ / 4) (δ / 4) with hζdef
  have hζ : 0 < ζ := lt_min (by positivity) (by positivity)
  have hex : ∀ i : ℕ, ∃ Θi : RDivisor X, i ∈ I → (0 ≤ Θi - Finsupp.single T 1 ∧
      (Θi - Finsupp.single T 1).support ⊆ Ps ∧
      DivisorWithCoeffs.supNorm (Θi - Θ (A₀ + B i)) < ζ ∧
      RationalMap.IsLogCanonicalModel sX (sY i) π (πY i) n K Θi (φ i)) := by
    intro i
    by_cases hi : i ∈ I
    · obtain ⟨hi0, hiε⟩ := hi
      obtain ⟨hBV, hB0, hWi⟩ := hB i hi0
      obtain ⟨hnum, hdlt, hrd, hsupp, hcoef, hAle⟩ := hΘ _ (hmem i hi0)
      have hlcΘ : IsLogCanonical sX n K (Θ (A₀ + B i)) :=
        hdlt.isLogCanonical hK (hX.isCartierCombination _)
      have hN : IsWeilNumericallyEquivalentOver ℂ sX π (Divisor.toRDivisor K + Θ (A₀ + B i))
          (Divisor.toRDivisor K + (A₀ + B i)) := by
        have e : Divisor.toRDivisor K + Θ (A₀ + B i) - (Divisor.toRDivisor K + (A₀ + B i)) =
            Θ (A₀ + B i) - (A₀ + B i) := by abel
        have h : IsNumericallyTrivialOver ℂ sX π (Θ (A₀ + B i) - (A₀ + B i)) := hnum
        show IsNumericallyTrivialOver ℂ sX π _
        rw [e]
        exact h
      have hwΘ := RationalMap.IsWeakLogCanonicalModel.of_isWeilNumericallyEquivalentOver hU hπU
        (hφ i hi0).comp_eq_target (hφ i hi0).isQFactorial_target hWi hlcΘ hN
      obtain ⟨Θi, h1, h2, h3, -, -, h6⟩ :=
        RationalMap.IsWeakLogCanonicalModel.exists_isLogCanonicalModel_supNorm_sub_lt hU hUn hπs
          hπU (hφ i hi0).comp_eq_target hX (hφ i hi0).isQFactorial_target hTPs hPsNum hdlt hrd
          hsupp hwΘ hζ
      exact ⟨Θi, fun _ => ⟨h1, h2, h3, h6⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Θi hΘi using hex
  have hrat : ∀ Q : Mori.PrimeDivisor X, ∃ q : ℚ, (Θ Dinf) Q + δ / 2 < q ∧ (q : ℝ) < (Θ Dinf) Q + δ :=
    fun Q => exists_rat_btwn (by linarith)
  choose c hc1 hc2 using hrat
  set Δp : QDivisor X := Finsupp.single T 1 + ∑ P ∈ Ps, Finsupp.single P (c P) with hΔp
  have hΔpc : ∀ Q, (QDivisor.toRDivisor Δp) Q =
      (if Q = T then 1 else 0) + (if Q ∈ Ps then (c Q : ℝ) else 0) := by
    intro Q
    simp only [hΔp, map_add, map_sum, toRDivisor_single_aux, Finsupp.add_apply,
      Finsupp.finset_sum_apply, Finsupp.single_apply, Rat.cast_one]
    simp [eq_comm]
  have hy0 : ∀ Q, 0 ≤ (Θ Dinf) Q := fun Q => by
    have := (hΘdlt.isBoundary Q).1
    simpa [DivisorWithCoeffs.coeff_apply] using this
  have hΔpplt := hopen (QDivisor.toRDivisor Δp) (by
      intro Q hQ
      rw [Finsupp.mem_support_iff, hΔpc] at hQ
      by_cases hQT : Q = T
      · exact Finset.mem_insert.2 (Or.inl hQT)
      · refine Finset.mem_insert_of_mem ?_
        by_contra hQP
        simp [hQT, hQP] at hQ)
    (by
      rw [DivisorWithCoeffs.coeff_apply, hΔpc]
      simp [hTPs])
    (by
      intro P hP hPT
      have hPs : P ∈ Ps := (Finset.mem_insert.1 hP).resolve_left hPT
      simp only [DivisorWithCoeffs.coeff_apply, hΔpc, if_neg hPT, if_pos hPs, zero_add]
      have h1 := hc1 P
      have h2 := hc2 P
      have h3 := hy0 P
      refine ⟨by linarith, abs_lt.2 ⟨by linarith, by linarith⟩⟩)
  have hAc : ∀ Q, (QDivisor.toRDivisor ((1 / 2 : ℚ) • Aflat)) Q =
      (1 / 2) * (QDivisor.toRDivisor Aflat) Q := by
    intro Q
    have e1 := QDivisor.coeff_toRDivisor ((1 / 2 : ℚ) • Aflat) Q
    have e2 := QDivisor.coeff_toRDivisor Aflat Q
    simp only [DivisorWithCoeffs.coeff_apply] at e1 e2
    rw [e1, e2, Finsupp.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hAf0' : ∀ Q, 0 ≤ (QDivisor.toRDivisor Aflat) Q := fun Q => by
    have e2 := QDivisor.coeff_toRDivisor Aflat Q
    simp only [DivisorWithCoeffs.coeff_apply] at e2
    rw [e2]
    exact Rat.cast_nonneg.2 (by simpa using hAf0 Q)
  have hAfβ' : ∀ Q, 0 < (QDivisor.toRDivisor Aflat) Q → β₀ ≤ (QDivisor.toRDivisor Aflat) Q :=
    fun Q hQ => by
      have := hAfβ Q (Finsupp.mem_support_iff.2 hQ.ne')
      simpa [DivisorWithCoeffs.coeff_apply] using this
  have hbk : ∀ i ∈ I, ∀ P ∈ Ps,
      β₀ / 4 ≤ (Θi i) P - (Finsupp.single T (1 : ℝ) : RDivisor X) P -
        (1 / 2) * (QDivisor.toRDivisor Aflat) P ∧
      (1 / 2) * (QDivisor.toRDivisor Aflat) P ≤ (Θi i) P ∧ 0 < (Θi i) P ∧
      (Θi i) P ≤ (c P : ℝ) ∧ |(Θi i) P - (Θ Dinf) P| < δ ∧ 0 ≤ (c P : ℝ) ∧
      |(c P : ℝ) - (Θ Dinf) P| < δ := by
    intro i hi P hP
    have hPT : P ≠ T := fun h => hTPs (h ▸ hP)
    obtain ⟨-, -, -, -, hcoef1, hAle1⟩ := hΘ _ (hmem i hi.1)
    have hx := hcoef1 P hP
    have hxa := hAle1 P
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply, Finsupp.single_apply,
      if_neg (fun h : T = P => hPT h.symm), sub_zero] at hx hxa
    have hcl1 : |(Θi i) P - (Θ (A₀ + B i)) P| < ζ := by
      have := (abs_coeff_le_supNorm_aux _ P).trans_lt (hΘi i hi).2.2.1
      simpa [DivisorWithCoeffs.coeff_apply] using this
    have hcl2 : |(Θ (A₀ + B i)) P - (Θ Dinf) P| < δ / 4 := by
      have h1 := (abs_coeff_le_supNorm_aux _ P).trans (hlip _ (hmem i hi.1) _ hDinf)
      have h2 := mul_le_mul_of_nonneg_left hi.2.le hC
      have : |(Θ (A₀ + B i) - Θ Dinf).coeff P| < δ / 4 := by linarith
      simpa [DivisorWithCoeffs.coeff_apply] using this
    simp only [Finsupp.single_apply, if_neg (fun h : T = P => hPT h.symm), sub_zero]
    have hb := coeff_bookkeeping_aux hβ₀ hδ hx hxa (hAf0' P) (hAfβ' P) (hζdef ▸ hcl1) hcl2 (hy0 P)
      (hc1 P) (hc2 P)
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
    exact ⟨by linarith, by linarith, b3, b4, b5, b6, b7⟩
  have hsingle : ∀ Q, (Finsupp.single T (1 : ℝ) : RDivisor X) Q = if Q = T then 1 else 0 :=
    fun Q => by simp [Finsupp.single_apply, eq_comm]
  have hout : ∀ i ∈ I, ∀ Q, Q ∉ Ps → (Θi i) Q - (if Q = T then 1 else 0) = 0 := by
    intro i hi Q hQ
    have h0 : (Θi i - Finsupp.single T 1 : RDivisor X) Q = 0 :=
      Finsupp.notMem_support_iff.1 (fun h => hQ ((hΘi i hi).2.1 h))
    rwa [Finsupp.sub_apply, hsingle] at h0
  have hnn : ∀ i ∈ I, ∀ Q, 0 ≤ (Θi i) Q - (if Q = T then 1 else 0) := by
    intro i hi Q
    have h0 := (hΘi i hi).1 Q
    simpa [Finsupp.sub_apply, hsingle] using h0
  have hAout : ∀ i ∈ I, ∀ Q, Q ∉ Ps → (QDivisor.toRDivisor Aflat) Q = 0 := by
    intro i hi Q hQ
    obtain ⟨-, -, -, hsupp1, -, hAle1⟩ := hΘ _ (hmem i hi.1)
    have h0 : (Θ (A₀ + B i) - Finsupp.single T 1 : RDivisor X) Q = 0 :=
      Finsupp.notMem_support_iff.1 (fun h => hQ (hsupp1 ▸ h))
    have h1 := hAle1 Q
    rw [h0] at h1
    exact le_antisymm h1 (hAf0' Q)
  have hAeq : QDivisor.toRDivisor ((1 / 2 : ℚ) • Aflat) =
      (1 / 2 : ℝ) • QDivisor.toRDivisor Aflat := by
    ext Q
    simp only [DivisorWithCoeffs.coeff_apply]
    rw [hAc, Finsupp.smul_apply, smul_eq_mul]
  have hplt : ∀ i ∈ I, IsPurelyLogTerminal sX (Θi i) ∧
      DivisorWithCoeffs.roundDown (Θi i) = Finsupp.single T 1 := by
    intro i hi
    refine hopen (Θi i) ?_ ?_ ?_
    · intro Q hQ
      by_cases hQT : Q = T
      · exact Finset.mem_insert.2 (Or.inl hQT)
      · refine Finset.mem_insert_of_mem ?_
        by_contra hQP
        have := hout i hi Q hQP
        rw [if_neg hQT, sub_zero] at this
        exact (Finsupp.mem_support_iff.1 hQ) this
    · have := hout i hi T hTPs
      rw [if_pos rfl] at this
      rw [DivisorWithCoeffs.coeff_apply]
      linarith
    · intro P hP hPT
      have hPs : P ∈ Ps := (Finset.mem_insert.1 hP).resolve_left hPT
      have hb := hbk i hi P hPs
      rw [hsingle, if_neg hPT] at hb
      simp only [DivisorWithCoeffs.coeff_apply]
      exact ⟨hb.2.2.1.le, hb.2.2.2.2.1⟩
  refine ⟨n, K, (1 / 2 : ℚ) • Aflat, Ps, Δp, β₀ / 4, I, Θi, ?_⟩
  refine
  { nonneg := smul_nonneg (by norm_num) hAf0
    isQCartier := MMP.Flips.QDivisor.IsQCartier.qsmul hAfq _
    isRelativelyAmple := by
      rw [hAeq]
      exact hAfa.smul (by norm_num)
    not_mem := hTPs
    exists_eq_single_add_sum := ⟨c, rfl⟩
    isPurelyLogTerminal := hΔpplt.1
    roundDown_eq := hΔpplt.2
    pos := by positivity
    infinite := hIinf
    pos_of_mem := fun i hi => hi.1
    support_eq := ?_
    le_coeff := ?_
    le_sub := ?_
    sub_le := ?_
    isPurelyLogTerminal_of_mem := fun i hi => (hplt i hi).1
    roundDown_eq_of_mem := fun i hi => (hplt i hi).2
    isLogCanonicalModel := fun i hi => (hΘi i hi).2.2.2 }
  · intro i hi
    ext P
    rw [Finsupp.mem_support_iff]
    constructor
    · intro h
      by_contra hP
      apply h
      rw [Finsupp.sub_apply, hsingle]
      exact hout i hi P hP
    · intro hP h0
      have hPT : P ≠ T := fun h => hTPs (h ▸ hP)
      have := (hbk i hi P hP).2.2.1
      rw [Finsupp.sub_apply, hsingle, if_neg hPT] at h0
      linarith
  · intro i hi P hP
    have := (hbk i hi P hP).1
    rw [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply, Finsupp.sub_apply, hAc]
    exact this
  · intro i hi
    refine Finsupp.le_def.2 fun Q => ?_
    rw [Finsupp.sub_apply, hAc]
    by_cases hQ : Q ∈ Ps
    · have := (hbk i hi Q hQ).2.1
      have hQT : Q ≠ T := fun h => hTPs (h ▸ hQ)
      rw [hsingle, if_neg hQT, sub_zero]
      exact this
    · rw [hAout i hi Q hQ, mul_zero, hsingle]
      exact hnn i hi Q
  · intro i hi
    refine Finsupp.le_def.2 fun Q => ?_
    rw [Finsupp.sub_apply, Finsupp.sub_apply, hΔpc, hsingle]
    by_cases hQ : Q ∈ Ps
    · have := (hbk i hi Q hQ).2.2.2.1
      have hQT : Q ≠ T := fun h => hTPs (h ▸ hQ)
      rw [if_neg hQT, if_pos hQ]
      linarith
    · have := hout i hi Q hQ
      rw [if_neg hQ]
      split_ifs at this ⊢ <;> linarith

end MMP.BCHM
