module
public import MMP.AlgebraicGeometry.Singularities.Dlt.GenericLogSmoothCriterion
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SegmentNonKltCentres
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.Singularities.KltLogDiscrepancyDiscrete
public import MMP.AlgebraicGeometry.Divisor.SmallAffineMovingDivisors

/-!
# Rational approximation of a dlt boundary

Let `(X, Δ₀)` be a dlt log pair over a field of characteristic zero. Then the real boundary `Δ₀`
can be replaced by a `ℚ`-divisor `Δ₀^ℚ` with the same support and the same round-down such that
`K_X + Δ₀^ℚ` is `ℚ`-Cartier, `(X, Δ₀^ℚ)` is again dlt, and every non-klt centre of `(X, Δ₀^ℚ)` is a
non-klt centre of `(X, Δ₀)`.

The coefficients of `Δ₀^ℚ` are a rational point, close to the coefficient vector of `Δ₀`, of the
rational affine subspace on which `K_X + ∑ cᵢ Pᵢ` is `ℝ`-Cartier; on a log resolution which is an
isomorphism over the log smooth locus the discrepancies are rational affine functions of the
coefficients, and the strict inequalities satisfied by `Δ₀` persist.

## Main results

* `BCHM.IsDivisoriallyLogTerminal.exists_rat_approximation`: the rational approximation `Δ₀^ℚ`
  of a dlt boundary `Δ₀`.

## Implementation notes

The base field `k` is any field of characteristic zero; [BCHM] works over `ℂ`. The canonical
divisor `K_X` is a fixed canonical divisor `K` of dimension `n` with `K + Δ₀` `ℝ`-Cartier, as in
[BCHM]. The `ℚ`-divisor `Δ₀^ℚ` is a `Mori.QDivisor`, regarded as an `ℝ`-divisor through
`Mori.QDivisor.toRDivisor`; its support and round-down are compared with those of `Δ₀` as finitely
supported functions on prime divisors.

Instead of analysing the centres on a log resolution as in [BCHM], the proof chooses a rational
point `c` of the polyhedron of admissible coefficients together with a second point `c'` of it
such that `c` is the midpoint of `c'` and the coefficient vector `b` of `Δ₀`. Both `(X, Δ₀)` and
the pair with coefficients `c'` are log canonical, so the non-klt centres of the midpoint are
non-klt centres of `(X, Δ₀)` since log discrepancies are affine along the segment.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

section Convexity

open Filter Topology MMP.Fourfold

/-- A point `δ` of a rational polyhedron `N` is the midpoint of a point `δ'` of `N` and a rational
point `q` of `N`: `q` is a rational point of `N` for which the reflection `2 q - δ` of `δ` in `q`
also lies in `N`. -/
private theorem exists_rat_mem_reflection_mem {p : ℕ} {N : Set (Fin p → ℝ)}
    (hN : IsRationalPolyhedron N) {δ : Fin p → ℝ} (hδ : δ ∈ N) :
    ∃ q : Fin p → ℚ, (fun i => (q i : ℝ)) ∈ N ∧
      (2 : ℝ) • (fun i => (q i : ℝ)) - δ ∈ N := by
  classical
  obtain ⟨m, p₀, e, hind, hpW, hchar⟩ := exists_rational_frame δ
  have hNn := mem_nhdsWithin_rationalAffineHull hN hδ
  obtain ⟨t, ht⟩ := (hchar δ).1 (self_mem_rationalAffineHull δ)
  let φ : (Fin m → ℝ) → (Fin p → ℝ) := fun s j => (p₀ j : ℝ) + ∑ i, s i * (e i j : ℝ)
  have hφW : ∀ s, φ s ∈ rationalAffineHull δ := fun s => (hchar _).2 ⟨s, rfl⟩
  have hφc : Continuous φ := by
    refine continuous_pi fun j => ?_
    simp only [φ]
    fun_prop
  have ht' : φ t = δ := ht.symm
  have hpre : φ ⁻¹' N ∈ 𝓝 t :=
    tendsto_nhdsWithin_iff.2 ⟨ht' ▸ hφc.tendsto t, Eventually.of_forall hφW⟩ hNn
  obtain ⟨a, b, hab, hsub⟩ := exists_rat_box_subset hpre
  choose s hs1 hs2 using fun i => exists_rat_btwn
    (show ((a i : ℝ) + t i) / 2 < ((b i : ℝ) + t i) / 2 by linarith [(hab i).1, (hab i).2])
  refine ⟨fun j => p₀ j + ∑ i, s i * e i j, ?_, ?_⟩
  · have : (fun j => (((p₀ j + ∑ i, s i * e i j : ℚ)) : ℝ)) = φ (fun i => (s i : ℝ)) := by
      funext j
      simp [φ]
    rw [this]
    refine hsub _ fun i => ?_
    constructor <;> linarith [(hab i).1, (hab i).2, hs1 i, hs2 i]
  · have : (2 : ℝ) • (fun j => (((p₀ j + ∑ i, s i * e i j : ℚ)) : ℝ)) - δ =
        φ (fun i => 2 * (s i : ℝ) - t i) := by
      funext j
      have hδj : δ j = (p₀ j : ℝ) + ∑ i, t i * (e i j : ℝ) := congrFun ht j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hδj, φ]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
      have : ∀ i, 2 * ((s i : ℝ) * (e i j : ℝ)) = 2 * (s i : ℝ) * (e i j : ℝ) := fun i => by ring
      simp only [this]
      ring
    rw [this]
    refine hsub _ fun i => ?_
    constructor <;> linarith [(hab i).1, (hab i).2, hs1 i, hs2 i]

/-- A finite family of rational affine inequalities cuts out a rational polyhedron. -/
private theorem isRationalPolyhedron_of_forall {p : ℕ} {κ : Type*} [Finite κ]
    (F : κ → (Fin p → ℚ) × ℚ) (S : Set (Fin p → ℝ))
    (hS : ∀ x, x ∈ S ↔ ∀ k, 0 ≤ ratAffineForm (F k) x) : IsRationalPolyhedron S := by
  classical
  haveI := Fintype.ofFinite κ
  refine ⟨∅, Finset.univ.image F, Set.ext fun x => ?_⟩
  simp only [hS, Finset.notMem_empty, false_imp_iff, implies_true, true_and, Set.mem_setOf_eq,
    Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]

/-- Finitely many positive reals have a common rational positive lower bound. -/
private theorem exists_rat_lt_of_forall_pos {κ : Type*} [Finite κ] (f : κ → ℝ)
    (h : ∀ x, 0 < f x) : ∃ ε : ℚ, 0 < ε ∧ ∀ x, (ε : ℝ) < f x := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨1, one_pos, fun x => (IsEmpty.false x).elim⟩
  · haveI := Fintype.ofFinite κ
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (h x₀)
    exact ⟨ε, by exact_mod_cast hε0, fun x => hε.trans_le (hx₀ x (Finset.mem_univ x))⟩

/-- A vector `b` with entries in `(0, 1]` lies between rational vectors `L ≤ b ≤ U` with positive
entries at most `1`, which agree with `b` at the entries equal to `1` and satisfy `U < 1`
elsewhere. -/
private theorem exists_rat_margins {ι : Type*} [Finite ι] {b : ι → ℝ} (hb0 : ∀ i, 0 < b i)
    (hb1 : ∀ i, b i ≤ 1) :
    ∃ L U : ι → ℚ, (∀ i, (L i : ℝ) ≤ b i) ∧ (∀ i, b i ≤ U i) ∧ (∀ i, (0 : ℝ) < L i) ∧
      (∀ i, (U i : ℝ) ≤ 1) ∧ (∀ i, b i = 1 → (L i : ℝ) = 1 ∧ (U i : ℝ) = 1) ∧
      ∀ i, b i ≠ 1 → (U i : ℝ) < 1 := by
  classical
  obtain ⟨τ, hτ0, hτ⟩ := exists_rat_lt_of_forall_pos
    (fun i => if b i = 1 then (1 : ℝ) else min (b i) (1 - b i)) (by
      intro i
      by_cases hbi : b i = 1
      · simp [hbi]
      · have : b i < 1 := lt_of_le_of_ne (hb1 i) hbi
        simp only [hbi, if_false]
        exact lt_min (hb0 i) (by linarith))
  have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ0
  let L : ι → ℚ := fun i => if b i = 1 then 1 else τ
  let U : ι → ℚ := fun i => if b i = 1 then 1 else 1 - τ
  have hLb : ∀ i, (L i : ℝ) ≤ b i := by
    intro i
    by_cases hbi : b i = 1
    · simp [L, hbi]
    · have := hτ i
      simp only [hbi, if_false] at this
      simp only [L, hbi, if_false]
      linarith [min_le_left (b i) (1 - b i)]
  have hbU : ∀ i, b i ≤ U i := by
    intro i
    by_cases hbi : b i = 1
    · simp [U, hbi]
    · have := hτ i
      simp only [hbi, if_false] at this
      simp only [U, hbi, if_false]
      push_cast
      linarith [min_le_right (b i) (1 - b i)]
  have hL0 : ∀ i, (0 : ℝ) < L i := by
    intro i
    by_cases hbi : b i = 1
    · simp [L, hbi]
    · simpa [L, hbi] using hτR
  have hU1 : ∀ i, (U i : ℝ) ≤ 1 := by
    intro i
    by_cases hbi : b i = 1
    · simp [U, hbi]
    · simp only [U, hbi, if_false]
      push_cast
      linarith
  have hLU : ∀ i, b i = 1 → (L i : ℝ) = 1 ∧ (U i : ℝ) = 1 := by
    intro i hbi
    simp [L, U, hbi]
  have hLU' : ∀ i, b i ≠ 1 → (U i : ℝ) < 1 := by
    intro i hbi
    simp only [U, hbi, if_false]
    push_cast
    linarith
  exact ⟨L, U, hLb, hbU, hL0, hU1, hLU, hLU'⟩

/-- The parameters `t` for which the rational affine functions `cᵢ(t) = b₀ᵢ + ∑ⱼ tⱼ wⱼᵢ` lie in the
intervals `[Lᵢ, Uᵢ]` and finitely many further rational affine functions `gₑ(t)` are nonnegative
form a rational polyhedron. -/
private theorem isRationalPolyhedron_setOf_box_and_nonneg {p : ℕ} {ι κ : Type*} [Finite ι]
    [Finite κ] (c : (Fin p → ℝ) → ι → ℝ) (g : (Fin p → ℝ) → κ → ℝ) (w : Fin p → ι → ℚ)
    (b₀ L U : ι → ℚ) (v : κ → Fin p → ℚ) (e : κ → ℚ)
    (hc : ∀ t i, c t i = (b₀ i : ℝ) + ∑ j, t j * (w j i : ℝ))
    (hg : ∀ t E, g t E = ∑ j, (v E j : ℝ) * t j + (e E : ℝ)) :
    IsRationalPolyhedron {t | (∀ i, (L i : ℝ) ≤ c t i ∧ c t i ≤ U i) ∧ ∀ E, 0 ≤ g t E} := by
  let F : (ι ⊕ ι) ⊕ κ → (Fin p → ℚ) × ℚ := fun x =>
    match x with
    | .inl (.inl i) => (fun j => w j i, b₀ i - L i)
    | .inl (.inr i) => (fun j => - w j i, U i - b₀ i)
    | .inr E => (v E, e E)
  have hv1 : ∀ i t, ∑ j, (w j i : ℝ) * t j + (b₀ i : ℝ) = c t i := fun i t => by
    rw [hc]
    have : ∑ j, (w j i : ℝ) * t j = ∑ j, t j * (w j i : ℝ) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    linarith
  refine isRationalPolyhedron_of_forall F _ fun t => ?_
  constructor
  · rintro ⟨h1, h2⟩ ((i | i) | E)
    · have := (h1 i).1
      simp only [F, ratAffineForm]
      push_cast
      linarith [hv1 i t]
    · have := (h1 i).2
      simp only [F, ratAffineForm]
      push_cast
      simp only [neg_mul, Finset.sum_neg_distrib]
      linarith [hv1 i t]
    · have := h2 E
      simp only [F, ratAffineForm]
      linarith [hg t E]
  · intro h
    refine ⟨fun i => ⟨?_, ?_⟩, fun E => ?_⟩
    · have := h (.inl (.inl i))
      simp only [F, ratAffineForm] at this
      push_cast at this
      linarith [hv1 i t]
    · have := h (.inl (.inr i))
      simp only [F, ratAffineForm] at this
      push_cast at this
      simp only [neg_mul, Finset.sum_neg_distrib] at this
      linarith [hv1 i t]
    · have := h (.inr E)
      simp only [F, ratAffineForm] at this
      linarith [hg t E]

end Convexity

section Coefficients

open scoped Classical in
/-- The coefficients of `∑_{P ∈ s} f(P) P` for a finite set `s` of prime divisors. -/
private theorem coeff_sum_single_coe {R : Type*} [AddCommMonoid R]
    (s : Finset (Mori.PrimeDivisor X)) (f : s → R) (Γ : Mori.PrimeDivisor X) :
    (∑ i : s, Finsupp.single i.1 (f i) : DivisorWithCoeffs R X).coeff Γ =
      if h : Γ ∈ s then f ⟨Γ, h⟩ else 0 := by
  classical
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨Γ, h⟩ (fun i _ hi => by
      simp only [Finsupp.single_apply]
      exact if_neg fun h' => hi (Subtype.ext h')) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun i _ => by
      simp only [Finsupp.single_apply]
      exact if_neg fun (h' : i.1 = Γ) => h (h' ▸ i.2)

open scoped Classical in
/-- Casting the coefficients of `∑_{P ∈ s} f(P) P` from `ℚ` to `ℝ`. -/
private theorem toRDivisor_sum_single_coe (s : Finset (Mori.PrimeDivisor X)) (f : s → ℚ) :
    QDivisor.toRDivisor (∑ i : s, Finsupp.single i.1 (f i)) =
      ∑ i : s, Finsupp.single i.1 ((f i : ℚ) : ℝ) := by
  refine DivisorWithCoeffs.ext' fun Γ => ?_
  rw [QDivisor.coeff_toRDivisor, coeff_sum_single_coe, coeff_sum_single_coe]
  split_ifs <;> simp

open scoped Classical in
/-- The support of `∑_{P ∈ s} f(P) P` is `s` when all the `f(P)` are nonzero. -/
private theorem support_sum_single_eq {R : Type*} [AddCommMonoid R]
    (s : Finset (Mori.PrimeDivisor X)) (f : s → R) (hf : ∀ i, f i ≠ 0) :
    (∑ i : s, Finsupp.single i.1 (f i) : DivisorWithCoeffs R X).support = s := by
  ext Γ
  rw [Finsupp.mem_support_iff]
  change (∑ i : s, Finsupp.single i.1 (f i) : DivisorWithCoeffs R X).coeff Γ ≠ 0 ↔ _
  rw [coeff_sum_single_coe]
  split_ifs with hΓ
  · exact iff_of_true (hf _) hΓ
  · exact iff_of_false (fun h => h rfl) hΓ

end Coefficients

section LogSmooth

/-- The restriction of a log pair to a nonempty open subscheme is a log pair. -/
private theorem isLogPair_restrictOpen {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (U : X.Opens)
    [Nonempty U] : IsLogPair (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  have hX := hΔ.isNormalVariety
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  obtain ⟨n, K, hK, m, r, L, hLc, hsum⟩ := hΔ.exists_isCanonicalDivisor
  refine ⟨hX.restrictOpen U, fun P => ?_, n, K.restrictOpen U, hK.restrictOpen hX U, m, r,
    fun j => (L j).restrictOpen U,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hLc j) U, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hΔ.isEffective _
  · ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hsum
    have h1 : ∀ Q : MMP.Mori.PrimeDivisor X,
        (∑ j, r j • (L j).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * ((L j).coeff Q : ℝ) := fun Q => coeff_sum_smul_toRDivisor r L Q
    have h2 : ∀ Q : MMP.Mori.PrimeDivisor U.toScheme,
        (∑ j, r j • ((L j).restrictOpen U).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * (((L j).restrictOpen U).coeff Q : ℝ) := fun Q =>
      coeff_sum_smul_toRDivisor r (fun j => (L j).restrictOpen U) Q
    rw [h1] at key
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen] at key ⊢
    exact key

/-- Log smoothness depends on the boundary only through its support, for log pairs. -/
private theorem isLogSmooth_of_support_eq {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    [IsLocallyNoetherian Y] [IsNormal Y] {D D' : RDivisor Y} (h : IsLogSmooth sY D)
    (hD' : IsLogPair sY D') (hs : D'.support = D.support) : IsLogSmooth sY D' := by
  refine ⟨hD', h.isSmoothScheme, ?_⟩
  have := h.isSNCDivisor
  unfold MMP.Intersection.reducedDivisor at this ⊢
  rwa [hs]

open MMP.Resolution in
/-- If the reduced divisor on the components of the restriction `Δ|_U` is snc, the preimage of
`Supp Δ` in `U` is an snc closed subset of `U`. -/
private theorem isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf (U : X.Opens)
    (Δ : RDivisor X)
    (h : (MMP.Intersection.reducedDivisorOf (Δ.restrictOpen U).support).IsSNC (U.ι ≫ sX)) :
    IsSNCClosedSubset (U.ι ≫ sX)
      (U.ι ⁻¹' (Δ.support.sup fun E => (E.idealSheaf.support : Set X))) := by
  classical
  have hS := MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isSNCClosedSubset_of_isSNC _ h
  rw [MMP.Intersection.support_reducedDivisorOf] at hS
  convert hS using 1
  ext x
  simp only [Set.mem_preimage, Finset.sup_set_eq_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨E, hE, hxE⟩
    obtain ⟨F, rfl⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι E x hxE
    refine ⟨F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mp hxE⟩
    rwa [Finsupp.mem_support_iff] at hE ⊢
  · rintro ⟨F, hF, hxF⟩
    refine ⟨OpenWeilRestriction.primeDivisorMap U.ι F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mpr hxF⟩
    rwa [Finsupp.mem_support_iff] at hF ⊢

end LogSmooth

/-- The discrepancy along a prime divisor `E` of a model `Y`, via the crepant pull-back. -/
private theorem isDiscrepancy_mk_neg_coeff [PerfectField k]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {D : RDivisor X}
    (hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D))
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hb : IsBirationalMorphism f) (hp : IsProper f)
    {G : RDivisor Y} (hG : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + D) G)
    (E : Mori.PrimeDivisor Y) :
    IsDiscrepancy sX n (divisorOfForm ω) D
      (ProperDivisorOver.mk ⟨Y, f, hY, hb, E⟩ hp).valuation
      (-(G.coeff E - ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E : ℝ))) := by
  classical
  obtain ⟨hKY, hpush⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hX hω hK f hY hb
  set σ := pullbackRationalPluriForms sX f ω with hσ
  set DY : RDivisor Y := G - Divisor.toRDivisor (divisorOfForm σ) with hDYdef
  have hDY : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + D)
      (Divisor.toRDivisor (divisorOfForm σ) + DY) := by
    rwa [hDYdef, add_sub_cancel]
  have hσ0 : σ ≠ 0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hb.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hK.topologicalKrullDim_eq) hω
  have hKDY : IsCartierCombination (Divisor.toRDivisor (divisorOfForm σ) + DY) := by
    obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hDY
    refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [toRDivisor_eq_mapCoeffs]
  let EP : ProperDivisorOver k (f ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor k hY E, (inferInstance : IsProper (𝟙 Y))⟩
  have hER : EP.valuation = E.divisorialValuation := Valuation.ext fun φ => by
    change E.divisorialValuation (functionFieldMap (𝟙 Y) φ) = _
    rw [functionFieldMap_id_apply]
  have h1 := isDiscrepancy_divisorialValuation hY σ hσ0 hKY hKDY E
  rw [← hER] at h1
  have h2 := (isDiscrepancy_comap_functionFieldMap_iff hX hω hK hKD f hY hb hDY hKY EP _).mpr h1
  have hv : EP.valuation.comap (functionFieldMap f) =
      (ProperDivisorOver.mk ⟨Y, f, hY, hb, E⟩ hp).valuation := by
    ext g
    change E.divisorialValuation (functionFieldMap (𝟙 Y) (functionFieldMap f g)) =
      E.divisorialValuation (functionFieldMap f g)
    rw [functionFieldMap_id_apply]
  rw [hv] at h2
  have e : -(G.coeff E - ((divisorOfForm σ).coeff E : ℝ)) = -DY.coeff E := by
    simp only [hDYdef, DivisorWithCoeffs.coeff_apply, Finsupp.coe_sub, Pi.sub_apply]
    rfl
  rw [e]
  exact h2

/-- Log canonicity is tested on a log resolution by the coefficients of the crepant pull-back
along the exceptional divisors. -/
private theorem isLogCanonical_of_coeff_le_one [PerfectField k]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {D : RDivisor X}
    (hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D))
    {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hres : MMP.Flips.IsLogResolution sX D f)
    (hexc : ∀ G : RDivisor Y, IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + D) G →
      ∀ E, IsExceptionalPrimeDivisor sX f E →
        G.coeff E - ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E : ℝ) ≤ 1) :
    IsLogCanonical sX n (divisorOfForm ω) D := by
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback f hKD
  refine isLogCanonical_of_isLogResolution sX hK hKD f hres fun hY hb hp E hE a ha => ?_
  have h1 := ha.eq (isDiscrepancy_mk_neg_coeff hX hω hK hKD f hY hb hp hG E)
  have h2 := hexc G hG E ⟨hY, hb, hp, hE⟩
  linarith

/-- A log pair with the same non-zero coefficients as a dlt pair, and whose non-klt centres are
non-klt centres of the dlt pair, is dlt. -/
private theorem isDivisoriallyLogTerminal_of_coeff_ne_zero_iff [PerfectField k]
    {Δ D : RDivisor X} (h : IsDivisoriallyLogTerminal sX Δ) (hD : IsLogPair sX D)
    (hDb : IsBoundary D) (hnk : ∀ W : Set X, IsNonKltCentre sX D W → IsNonKltCentre sX Δ W)
    (hcoeff : ∀ Q : Mori.PrimeDivisor X, D.coeff Q ≠ 0 ↔ Δ.coeff Q ≠ 0) :
    IsDivisoriallyLogTerminal sX D := by
  refine (isDivisoriallyLogTerminal_iff_forall_isNonKltCentre hD hDb).mpr ?_
  intro W hW η hη
  obtain ⟨U, hηU, hUls⟩ :=
    ((isDivisoriallyLogTerminal_iff_forall_isNonKltCentre h.toIsLogPair h.isBoundary).mp h) W
      (hnk W hW) η hη
  haveI : Nonempty U := ⟨⟨η, hηU⟩⟩
  refine ⟨U, hηU, isLogSmooth_of_support_eq hUls (isLogPair_restrictOpen hD U) ?_⟩
  ext P
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  change (DivisorWithCoeffs.restrictOpen U D).coeff P ≠ 0 ↔
    (DivisorWithCoeffs.restrictOpen U Δ).coeff P ≠ 0
  rw [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_restrictOpen]
  exact hcoeff _

/-- Two `ℚ`-boundaries squeezed between the same rational bounds on the support of a boundary `Δ`
have the same round-down. -/
private theorem roundDown_eq_of_coeff_mem_margins {Δ : RDivisor X} {Δ' : QDivisor X}
    {L U : Δ.support → ℚ} (hbd : IsBoundary Δ) (h0 : ∀ Γ, Γ ∉ Δ.support → Δ'.coeff Γ = 0)
    (hL0 : ∀ i, (0 : ℝ) < L i)
    (hLU : ∀ i : Δ.support, Δ.coeff i = 1 → (L i : ℝ) = 1 ∧ (U i : ℝ) = 1)
    (hLU' : ∀ i : Δ.support, Δ.coeff i ≠ 1 → (U i : ℝ) < 1)
    (hq : ∀ i : Δ.support, (L i : ℝ) ≤ Δ'.coeff i ∧ (Δ'.coeff i : ℝ) ≤ U i) :
    DivisorWithCoeffs.roundDown Δ' = DivisorWithCoeffs.roundDown Δ := by
  refine DivisorWithCoeffs.ext' fun Γ => ?_
  rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_roundDown]
  by_cases hΓ : Γ ∈ Δ.support
  · have hl : (L ⟨Γ, hΓ⟩ : ℝ) ≤ Δ'.coeff Γ := (hq ⟨Γ, hΓ⟩).1
    have hu : (Δ'.coeff Γ : ℝ) ≤ U ⟨Γ, hΓ⟩ := (hq ⟨Γ, hΓ⟩).2
    by_cases hbi : Δ.coeff Γ = 1
    · have h1 : (Δ'.coeff Γ : ℝ) = 1 := by
        have := hLU ⟨Γ, hΓ⟩ hbi
        linarith [this.1, this.2]
      have h1' : Δ'.coeff Γ = 1 := by exact_mod_cast h1
      rw [h1', hbi]
      simp
    · have hlt : (U ⟨Γ, hΓ⟩ : ℝ) < 1 := hLU' ⟨Γ, hΓ⟩ hbi
      have hlq : (0 : ℚ) ≤ Δ'.coeff Γ := by exact_mod_cast ((hL0 ⟨Γ, hΓ⟩).trans_le hl).le
      have huq : Δ'.coeff Γ < 1 := by exact_mod_cast hu.trans_lt hlt
      rw [Int.floor_eq_zero_iff.mpr ⟨hlq, huq⟩,
        Int.floor_eq_zero_iff.mpr ⟨(hbd Γ).1, lt_of_le_of_ne (hbd Γ).2 hbi⟩]
  · have h0' : Δ.coeff Γ = 0 := Finsupp.notMem_support_iff.mp hΓ
    rw [h0 Γ hΓ, h0']
    simp

/-- The rational affine function `t ↦ 1 - (α - r + ∑ βᵢ bᵢ(t))`, written with rational
coefficients, agrees with its real form. -/
private theorem sum_neg_ratAffine_add_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (β : ι → ℚ)
    (w : κ → ι → ℚ) (b₀ : ι → ℚ) (α r : ℚ) (t : κ → ℝ) :
    ∑ j, ((-∑ i, β i * w j i : ℚ) : ℝ) * t j + ((1 - (α - r + ∑ i, β i * b₀ i) : ℚ) : ℝ) =
      1 - ((α : ℝ) - r + ∑ i, (β i : ℝ) * ((b₀ i : ℝ) + ∑ j, t j * (w j i : ℝ))) := by
  have key : ∑ j, (∑ i, (β i : ℝ) * (w j i : ℝ)) * t j =
      ∑ i, (β i : ℝ) * ∑ j, t j * (w j i : ℝ) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  push_cast
  simp only [neg_mul, Finset.sum_neg_distrib, mul_add, Finset.sum_add_distrib, key]
  ring

/-- If the coefficients `c t` depend affinely on `t` and `c tb` are those of `Δ`, the divisor with
coefficients `c q` is the midpoint of `Δ` and the divisor with coefficients `c (2 q - tb)`. -/
private theorem sum_single_eq_midpoint {Δ : RDivisor X} {p : ℕ}
    (c : (Fin p → ℝ) → Δ.support → ℝ) (b₀ : Δ.support → ℝ) (w : Fin p → Δ.support → ℝ)
    (hc : ∀ t i, c t i = b₀ i + ∑ j, t j * w j i) {tb : Fin p → ℝ}
    (htb : ∀ i, c tb i = Δ.coeff i.1) (q : Fin p → ℝ) :
    (∑ i : Δ.support, Finsupp.single i.1 (c q i) : RDivisor X) =
      (1 - (1 / 2 : ℝ)) • (∑ i : Δ.support, Finsupp.single i.1
        (c ((2 : ℝ) • q - tb) i) : RDivisor X) + (1 / 2 : ℝ) • Δ := by
  refine DivisorWithCoeffs.ext' fun Γ => ?_
  rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_smul,
    coeff_sum_single_coe, coeff_sum_single_coe]
  by_cases hΓ : Γ ∈ Δ.support
  · simp only [hΓ, dif_pos]
    have h1 : Δ.coeff Γ = c tb ⟨Γ, hΓ⟩ := (htb ⟨Γ, hΓ⟩).symm
    rw [h1]
    simp only [hc, smul_eq_mul, Pi.smul_apply, Pi.sub_apply]
    have : ∑ j, (2 * q j - tb j) * w j ⟨Γ, hΓ⟩ =
        2 * ∑ j, q j * w j ⟨Γ, hΓ⟩ - ∑ j, tb j * w j ⟨Γ, hΓ⟩ := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    ring
  · have h0 : Δ.coeff Γ = 0 := Finsupp.notMem_support_iff.mp hΓ
    rw [dif_neg hΓ, dif_neg hΓ, h0]
    simp

/-- **Rational approximation of a dlt boundary.** Let `(X, Δ)` be a dlt pair over a field of
characteristic zero and `K` a canonical divisor with `K + Δ` `ℝ`-Cartier. There is a `ℚ`-divisor
`Δ'` with `Supp Δ' = Supp Δ`, `⌊Δ'⌋ = ⌊Δ⌋` and `K + Δ'` `ℚ`-Cartier, such that `(X, Δ')` is dlt
and every non-klt centre of `(X, Δ')` is a non-klt centre of `(X, Δ)`. -/
@[mmp "lem_bcv_dlt_rational_approximation"]
public theorem IsDivisoriallyLogTerminal.exists_rat_approximation [CharZero k] {Δ : RDivisor X}
    (h : IsDivisoriallyLogTerminal sX Δ) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ)) :
    ∃ Δ' : QDivisor X, Δ'.support = Δ.support ∧
      DivisorWithCoeffs.roundDown Δ' = DivisorWithCoeffs.roundDown Δ ∧
      (Divisor.toQDivisor K + Δ').IsQCartier ∧
      IsDivisoriallyLogTerminal sX (QDivisor.toRDivisor Δ') ∧
      ∀ Z : Set X, IsNonKltCentre sX (QDivisor.toRDivisor Δ') Z → IsNonKltCentre sX Δ Z := by
  classical
  have hlp := h.toIsLogPair
  have hX : IsNormalVariety k sX := hlp.isNormalVariety
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨ω, hω0, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : K = divisorOfForm ω := Finsupp.ext fun P => (hωK P).symm
  subst hKω
  have hbd : IsBoundary Δ := h.isBoundary
  let b : Δ.support → ℝ := fun i => Δ.coeff i.1
  have hbsum : ∑ i : Δ.support, Finsupp.single i.1 (b i) = Δ := by
    rw [Finset.sum_coe_sort Δ.support (fun x => Finsupp.single x (Δ.coeff x))]
    exact Finsupp.sum_single Δ
  obtain ⟨Vs, b₀, p, w, hVs, hbV, hVR, -, hpull⟩ :=
    MMP.Fourfold.exists_rat_affineSubspace_isCartierCombination_and_coeff_pullback_affine sX hX hK
      (Subtype.val : Δ.support → Mori.PrimeDivisor X) b (by rw [hbsum]; exact hKΔ)
  let c : (Fin p → ℝ) → Δ.support → ℝ := fun t i => (b₀ i : ℝ) + ∑ j, t j * (w j i : ℝ)
  let cq : (Fin p → ℚ) → Δ.support → ℚ := fun q i => b₀ i + ∑ j, q j * w j i
  have hccast : ∀ q i, ((cq q i : ℚ) : ℝ) = c (fun j => (q j : ℝ)) i := fun q i => by
    simp [cq, c]
  have hcV : ∀ t, c t ∈ Vs := by
    intro t
    rw [hVs, AffineSubspace.mem_mk', Submodule.mem_span_range_iff_exists_fun]
    refine ⟨t, funext fun i => ?_⟩
    simp [c, Finset.sum_apply]
  obtain ⟨tb, htb⟩ : ∃ tb : Fin p → ℝ, ∀ i, c tb i = b i := by
    rw [hVs, AffineSubspace.mem_mk', Submodule.mem_span_range_iff_exists_fun] at hbV
    obtain ⟨t, ht⟩ := hbV
    refine ⟨t, fun i => ?_⟩
    have := congrFun ht i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply] at this
    simp only [c]
    linarith
  obtain ⟨Y, f, hres, -, hsnc, hiso⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hX Δ.support
  have hYvar := hres.isVariety_source
  have hYsm := hres.isSmoothScheme
  have hfb : IsBirationalMorphism f := hres.isBirationalMorphism
  haveI : IsProper f := hres.isProjective.isProper
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : CompactSpace Y := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant f := hfb.isDominant
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨α, β, hαβ⟩ := hpull Y f hres.isProjective hfb
  obtain ⟨Ex, a, G₁, hEx, -, -, -⟩ := discrepancy_formula hX Δ ω hω0 hK hKΔ f hY hfb
  let kY : Mori.PrimeDivisor Y → ℝ := fun E =>
    ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E : ℝ)
  let γ : Mori.PrimeDivisor Y → (Δ.support → ℝ) → ℝ := fun E x =>
    (α E : ℝ) - kY E + ∑ i, (β E i : ℝ) * x i
  have hγ : ∀ x ∈ Vs, ∀ G' : RDivisor Y,
      IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) +
        ∑ i : Δ.support, Finsupp.single i.1 (x i)) G' → ∀ E, G'.coeff E - kY E = γ E x := by
    intro x hx G' hG' E
    rw [hαβ x hx G' hG' E]
    simp only [γ]
    ring
  obtain ⟨Z, hZls, hZpos⟩ := h.exists_closeds
  have hsmU := hZls.isSmoothScheme
  have hvarU : AlgebraicGeometry.IsVariety k (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) :=
    hZls.isLogPair.isNormalVariety.1
  haveI : CompactSpace (Z.compl : X.Opens) := hvarU.toQuasiCompact.compactSpace_of_compactSpace
  have hsncU := MMP.Flips.IsSNCDivisor.isSNC hvarU hsmU hZls.isSNCDivisor
  have hZV : (Z.compl : X.Opens) ≤ biregularLocus f :=
    le_biregularLocus (hiso _ hsmU
      (isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf _ Δ hsncU))
  obtain ⟨Gb, hGb, -⟩ := existsUnique_isRCartierPullback f hKΔ
  have hγb : ∀ E ∈ Ex, γ E b < 1 := by
    intro E hE
    obtain ⟨hY', hb', hp', hexc⟩ := (hEx E).1 hE
    have hdisc := isDiscrepancy_mk_neg_coeff hX hω0 hK hKΔ f hY' hb' hp' hGb E
    have hcenter : ((ProperDivisorOver.mk ⟨Y, f, hY', hb', E⟩ hp').center : Set X) ⊆ Z := by
      rw [(ProperDivisorOver.mk ⟨Y, f, hY', hb', E⟩ hp').center_eq_toDivisorOver_center,
        (ProperDivisorOver.mk ⟨Y, f, hY', hb', E⟩ hp').toDivisorOver.center_eq_closure_genericPoint]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_) Z.isClosed
      by_contra hZ
      exact MMP.Intersection.not_isExceptional_of_mem_biregularLocus hn
        (ProperDivisorOver.mk ⟨Y, f, hY', hb', E⟩ hp') (hZV hZ) hexc
    have hpos := hZpos n (divisorOfForm ω) _ hcenter _ ⟨_, hdisc, rfl⟩
    rw [← hγ b hbV Gb (by rw [hbsum]; exact hGb) E]
    linarith
  have hb0 : ∀ i, 0 < b i := fun i =>
    lt_of_le_of_ne (hbd i.1).1 (Ne.symm (Finsupp.mem_support_iff.mp i.2))
  have hb1 : ∀ i, b i ≤ 1 := fun i => (hbd i.1).2
  obtain ⟨L, U, hLb, hbU, hL0, hU1, hLU, hLU'⟩ := exists_rat_margins (b := b) hb0 hb1
  let Nb : Set (Fin p → ℝ) := {t | (∀ i, (L i : ℝ) ≤ c t i ∧ c t i ≤ U i) ∧
    ∀ E : Ex, 0 ≤ 1 - γ E.1 (c t)}
  have hv2 : ∀ (E : Mori.PrimeDivisor Y) t,
      ∑ j, ((-∑ i, β E i * w j i : ℚ) : ℝ) * t j +
        ((1 - (α E - ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E : ℚ) +
          ∑ i, β E i * b₀ i) : ℚ) : ℝ) = 1 - γ E (c t) := by
    intro E t
    exact sum_neg_ratAffine_add_eq (β E) w b₀ (α E)
      ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E : ℚ) t
  have hNpoly : MMP.Fourfold.IsRationalPolyhedron Nb :=
    isRationalPolyhedron_setOf_box_and_nonneg c (fun t (E : Ex) => 1 - γ E.1 (c t)) w b₀ L U
      (fun (E : Ex) j => -∑ i, β E.1 i * w j i)
      (fun (E : Ex) => 1 - (α E.1 -
        ((divisorOfForm (pullbackRationalPluriForms sX f ω)).coeff E.1 : ℚ) +
          ∑ i, β E.1 i * b₀ i))
      (fun t i => rfl) (fun t E => (hv2 E.1 t).symm)
  have hctb : c tb = b := funext htb
  have htbN : tb ∈ Nb := by
    refine ⟨fun i => ?_, fun E => ?_⟩
    · rw [htb]
      exact ⟨hLb i, hbU i⟩
    · rw [hctb]
      linarith [hγb E.1 E.2]
  obtain ⟨q, hqN, hq2N⟩ := exists_rat_mem_reflection_mem hNpoly htbN
  have hDc : ∀ (x : Δ.support → ℝ) (Γ : Mori.PrimeDivisor X),
      (∑ i : Δ.support, Finsupp.single i.1 (x i) : RDivisor X).coeff Γ =
        if h : Γ ∈ Δ.support then x ⟨Γ, h⟩ else 0 := fun x Γ => coeff_sum_single_coe _ _ _
  have hsuppeq : (DivisorWithCoeffs.supp Δ : Set X) =
      Δ.support.sup fun E : Mori.PrimeDivisor X => (E.idealSheaf.support : Set X) := by
    rw [DivisorWithCoeffs.coe_supp, Finset.sup_set_eq_biUnion]
  have hsupp_of : ∀ t ∈ Nb, (∑ i : Δ.support, Finsupp.single i.1 (c t i) : RDivisor X).support =
      Δ.support := fun t ht =>
    support_sum_single_eq Δ.support (fun i => c t i) fun i =>
      (lt_of_lt_of_le (hL0 _) (ht.1 _).1).ne'
  have hbd_of : ∀ t ∈ Nb, IsBoundary (∑ i : Δ.support, Finsupp.single i.1 (c t i) : RDivisor X) := by
    intro t ht Γ
    rw [hDc]
    split_ifs with hΓ
    · exact ⟨le_trans (hL0 _).le (ht.1 _).1, (ht.1 _).2.trans (hU1 _)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hlcN : ∀ t ∈ Nb, IsLogCanonical sX n (divisorOfForm ω)
      (∑ i : Δ.support, Finsupp.single i.1 (c t i) : RDivisor X) := by
    intro t ht
    have hresD : MMP.Flips.IsLogResolution sX
        (∑ i : Δ.support, Finsupp.single i.1 (c t i) : RDivisor X) f := by
      refine MMP.Flips.isLogResolution_of_isSNCClosedSubset ⟨hX, hbd_of t ht⟩ hres ?_
      have : DivisorWithCoeffs.supp (∑ i : Δ.support, Finsupp.single i.1 (c t i) : RDivisor X) =
          DivisorWithCoeffs.supp Δ := by
        unfold DivisorWithCoeffs.supp
        rw [hsupp_of t ht]
      rw [this, hsuppeq]
      exact hsnc
    refine isLogCanonical_of_coeff_le_one hX hω0 hK (hVR (c t) (hcV t)) f hresD
      (fun G hG E hE => ?_)
    have h1 := hγ (c t) (hcV t) G hG E
    have h2 := ht.2 ⟨E, (hEx E).2 hE⟩
    linarith
  let Δ' : QDivisor X := ∑ i : Δ.support, Finsupp.single i.1 (cq q i)
  have hΔ'R : QDivisor.toRDivisor Δ' =
      ∑ i : Δ.support, Finsupp.single i.1 (c (fun j => (q j : ℝ)) i) := by
    rw [toRDivisor_sum_single_coe]
    exact Finset.sum_congr rfl fun i _ => by rw [hccast]
  have hΔlc : IsLogCanonical sX n (divisorOfForm ω) Δ := by
    have := hlcN tb htbN
    rwa [show (∑ i : Δ.support, Finsupp.single i.1 (c tb i) : RDivisor X) = Δ by
      simpa only [htb] using hbsum] at this
  have hlc₁ := hlcN _ hq2N
  have hlcq : IsLogCanonical sX n (divisorOfForm ω) (QDivisor.toRDivisor Δ') := by
    rw [hΔ'R]
    exact hlcN _ hqN
  have hmid : QDivisor.toRDivisor Δ' =
      (1 - (1 / 2 : ℝ)) • (∑ i : Δ.support, Finsupp.single i.1
        (c ((2 : ℝ) • (fun j => (q j : ℝ)) - tb) i) : RDivisor X) + (1 / 2 : ℝ) • Δ := by
    rw [hΔ'R]
    exact sum_single_eq_midpoint c (fun i => (b₀ i : ℝ)) (fun j i => (w j i : ℝ))
      (fun _ _ => rfl) htb _
  have hΔ'c : ∀ Γ, Δ'.coeff Γ = if h : Γ ∈ Δ.support then cq q ⟨Γ, h⟩ else 0 :=
    fun Γ => coeff_sum_single_coe _ _ _
  have hsupp' : Δ'.support = Δ.support :=
    support_sum_single_eq Δ.support (cq q) fun i => by
      have : (0 : ℝ) < (cq q i : ℝ) := by
        rw [hccast]
        exact lt_of_lt_of_le (hL0 _) (hqN.1 _).1
      exact_mod_cast this.ne'
  have hΔ'i : ∀ i : Δ.support, Δ'.coeff i.1 = cq q i := fun i => by
    rw [hΔ'c, dif_pos i.2]
  have hround : DivisorWithCoeffs.roundDown Δ' = DivisorWithCoeffs.roundDown Δ :=
    roundDown_eq_of_coeff_mem_margins hbd (fun Γ hΓ => by rw [hΔ'c, dif_neg hΓ]) hL0 hLU hLU'
      fun i => by
        rw [hΔ'i, hccast]
        exact hqN.1 i
  have hQC : (Divisor.toQDivisor (divisorOfForm ω) + Δ').IsQCartier := by
    refine MMP.Flips.QDivisor.isQCartier_of_isCartierCombination ?_
    rw [map_add, QDivisor.toRDivisor_toQDivisor, hΔ'R]
    exact hVR _ (hcV _)
  have hnk : ∀ W : Set X, IsNonKltCentre sX (QDivisor.toRDivisor Δ') W → IsNonKltCentre sX Δ W := by
    intro W hW
    refine IsNonKltCentre.of_smul_add_smul hlc₁ hΔlc (t := 1 / 2) (by norm_num) (by norm_num) ?_
    rw [← hmid]
    exact hW
  have hlogpair : IsLogPair sX (QDivisor.toRDivisor Δ') :=
    ⟨hX, fun E => (hlcq.1.isBoundary E).1, n, divisorOfForm ω, hK, hlcq.2.2.1⟩
  have hcoeffiff : ∀ Q : Mori.PrimeDivisor X,
      (QDivisor.toRDivisor Δ').coeff Q ≠ 0 ↔ Δ.coeff Q ≠ 0 := by
    intro Q
    rw [QDivisor.coeff_toRDivisor]
    have := Finset.ext_iff.mp hsupp' Q
    simp only [Finsupp.mem_support_iff] at this
    change (Δ' Q ≠ 0 ↔ Δ Q ≠ 0) at this
    change ((Δ'.coeff Q : ℚ) : ℝ) ≠ 0 ↔ _
    rw [Ne, Rat.cast_eq_zero]
    exact this
  exact ⟨Δ', hsupp', hround, hQC,
    isDivisoriallyLogTerminal_of_coeff_ne_zero_iff h hlogpair hlcq.1.isBoundary hnk hcoeffiff,
    hnk⟩

end MMP.BCHM
