module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrder
public import MMP.AlgebraicGeometry.Singularities.Pair.LogSmooth
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.PseudoEffectiveOver
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.CanonicalSimplePole
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.RationalApproximation
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Existence
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.StableModels
public import MMP.AlgebraicGeometry.Positivity.PseudoEffective.LinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.SigmaDecomposition.NumericalOrderNumerical
public import MMP.AlgebraicGeometry.Intersection.RLinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.AdjunctionBoundary
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.UniformFree
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.KltPolytope
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.ModelResidue
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.ModelFloorNormal
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.NumberTheory.DiophantineApproximation.RationalPolytopeApproximation
public import MMP.AlgebraicGeometry.Divisor.UniformCartierIndex
public import MMP.Analysis.Convex.Polyhedron.RationalPolytope
public import MMP.Analysis.Convex.Polyhedron.ConvexHull
public import MMP.AlgebraicGeometry.MMP.Fourfold.ElementaryAlgebra
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.MMP.Fourfold.RestrictedSeries
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorCodimension
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier

/-!
# Non-vanishing in the purely log terminal case

Suppose that Theorems B and C of [BCHM] (`BCHM.SpecialFiniteness`,
`BCHM.ExistenceOfLogTerminalModels`) hold in dimension `n + 1`. Let `X` be a smooth projective
complex variety of dimension `n + 1` with canonical divisor `K`, `S` a prime divisor, `B ≥ 0` an
`ℝ`-divisor such that `(X, S + B)` is log smooth, `S` is not a component of `B` and every
coefficient of `B` is smaller than `1`, and `A₀` an ample `ℚ`-divisor such that `K + S + A₀ + B`
is pseudo-effective with `σ_S(K + S + A₀ + B) = 0`. Then `K + S + A₀ + B ∼_ℝ D` for some
`ℝ`-divisor `D ≥ 0`.

## Main results

* `BCHM.exists_nonneg_rLinearlyEquivalent_of_sigma_eq_zero`: non-vanishing for `K + S + A₀ + B`
  when `σ_S(K + S + A₀ + B) = 0`.

## Implementation notes

Theorems B and C are stated for complex varieties in `Scheme.{0}`, so `X` is a complex variety
here. The dimension of `X` is written `n + 1`, as in `BCHM.NonvanishingPltDatum`, so Theorems B
and C are assumed in dimension `n + 1`; the hypothesis `dim X ≥ 1` of [BCHM] is then automatic (it
also follows from the existence of the prime divisor `S`). The prime divisor `S`, as a divisor, is
`Finsupp.single S 1`, and `σ_S` is `Mori.DivisorOver.sigma` along the divisor `(X, 𝟙_X, S)` over
`X`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section RLE

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

private theorem rle_symm' {D D' : RDivisor X} (h : D.RLinearlyEquivalent D') :
    D'.RLinearlyEquivalent D := by
  obtain ⟨k, r, φ, h⟩ := h
  refine ⟨k, fun i => - r i, φ, ?_⟩
  rw [← neg_sub, h, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [neg_smul]

private theorem rle_trans' {D D' D'' : RDivisor X} (h : D.RLinearlyEquivalent D')
    (h' : D'.RLinearlyEquivalent D'') : D.RLinearlyEquivalent D'' := by
  obtain ⟨k, r, φ, h⟩ := h
  obtain ⟨k', r', φ', h'⟩ := h'
  refine ⟨k + k', Fin.append r r', Fin.append φ φ', ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← h, ← h']
  abel

private theorem rle_of_eq_add_principal {D D' : RDivisor X} (φ : (RationalFunctions X)ˣ)
    (h : D = D' + Divisor.toRDivisor (principalDivisor φ)) : D.RLinearlyEquivalent D' :=
  ⟨1, fun _ => 1, fun _ => φ, by simp [h]⟩

end RLE

section CartierIndex

private theorem transformDivisor_apply_eq_zero_aux' {X Y : Scheme.{0}} (f : Mori.RationalMap X Y)
    (T : Finset (Mori.PrimeDivisor X)) (Q : Mori.PrimeDivisor Y)
    (hQ : ∀ P ∈ T, Mori.RationalMap.transformPrimeDivisor f P ≠ some Q) (D : RDivisor X)
    (hD : D.support ⊆ T) :
    Mori.RationalMap.transformDivisor f D Q = 0 := by
  have h : D = ∑ P ∈ D.support, Finsupp.single P (D P) := (Finsupp.sum_single D).symm
  rw [h, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun P hP => ?_
  rw [Mori.RationalMap.transformDivisor_single]
  have hP' := hQ P (hD (by simpa using hP))
  rcases hfP : Mori.RationalMap.transformPrimeDivisor f P with _ | Q'
  · simp
  · have : Q' ≠ Q := fun e => hP' (by rw [hfP, e])
    simp [Finsupp.single_apply, this]

/-- A uniform Cartier index on a `ℚ`-factorial model: `c s ψ_*(K + S + A + B'')` is Cartier
whenever `s ψ_*(K + S + A + B'')` is integral. -/
private theorem exists_pos_zsmul_isCartier_transformDivisor' {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    (hZ : Fourfold.IsQFactorial sZ) (ψ : X.RationalMap Z) :
    ∃ c : ℕ, 0 < c ∧ ∀ B'' : RDivisor X, B''.support ⊆ B.support → ∀ s : ℕ, 0 < s →
      ∀ E : Divisor Z, Divisor.toRDivisor E = (s : ℝ) • Mori.RationalMap.transformDivisor ψ
          (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'') →
        ((c : ℤ) • E).IsCartier := by
  classical
  set T : Finset (Mori.PrimeDivisor X) := K.support ∪ {S} ∪ D.A.support ∪ B.support with hT
  set F : Finset (Mori.PrimeDivisor Z) :=
    T.biUnion fun P => (Mori.RationalMap.transformPrimeDivisor ψ P).toFinset with hF
  obtain ⟨c, hc, hcC⟩ := Fourfold.IsQFactorial.exists_pos_zsmul_isCartier hZ
    (fun Q : F => (Finsupp.single Q.1 (1 : ℤ) : Divisor Z))
  refine ⟨c, hc, fun B'' hB s hs E hE => ?_⟩
  have hsupp : ∀ Q, Q ∈ E.support → Q ∈ F := by
    intro Q hQ
    by_contra hQF
    apply (Finsupp.mem_support_iff.mp hQ)
    have h1 : ∀ P ∈ T, Mori.RationalMap.transformPrimeDivisor ψ P ≠ some Q := by
      intro P hP hq
      exact hQF (Finset.mem_biUnion.mpr ⟨P, hP, by simp [hq]⟩)
    have h2 := transformDivisor_apply_eq_zero_aux' ψ T Q h1
      (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B'') (by
        intro P hP
        by_contra hPT
        simp only [hT, Finset.mem_union, Finset.mem_singleton, not_or] at hPT
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hPT
        have h1' : K P = 0 := Finsupp.notMem_support_iff.mp h1
        have h3' : D.A P = 0 := Finsupp.notMem_support_iff.mp h3
        have h4' : B'' P = 0 := Finsupp.notMem_support_iff.mp (fun h => h4 (hB h))
        apply (Finsupp.mem_support_iff.mp hP)
        simp [Divisor.toRDivisor, QDivisor.toRDivisor, Finsupp.single_apply, h1', h3', h4', h2,
          DivisorWithCoeffs.mapCoeffsAddMonoidHom])
    have h3 : (Divisor.toRDivisor E) Q = 0 := by rw [hE, Finsupp.smul_apply, h2, smul_zero]
    simpa [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom] using h3
  have hE_mem : E ∈ AddSubgroup.closure
      (Set.range fun Q : F => (Finsupp.single Q.1 (1 : ℤ) : Divisor Z)) := by
    have h : E = ∑ Q ∈ E.support, E Q • (Finsupp.single Q (1 : ℤ) : Divisor Z) := by
      conv_lhs => rw [← Finsupp.sum_single E]
      refine Finset.sum_congr rfl fun Q _ => ?_
      simp [Finsupp.smul_single]
    rw [h]
    refine AddSubgroup.sum_mem _ fun Q hQ => AddSubgroup.zsmul_mem _ ?_ _
    exact AddSubgroup.subset_closure ⟨⟨Q, hsupp Q hQ⟩, rfl⟩
  exact hcC E hE_mem

end CartierIndex

section Polyhedra

variable {r : ℕ}

/-- A finite intersection of rational polyhedra is a rational polyhedron. -/
private theorem isRationalPolyhedron_iInter' {ι : Type*} [Finite ι] (N : ι → Set (Fin r → ℝ))
    (h : ∀ i, MMP.IsRationalPolyhedron (N i)) : MMP.IsRationalPolyhedron (⋂ i, N i) := by
  classical
  haveI := Fintype.ofFinite ι
  choose E I hEI using h
  refine ⟨Finset.univ.biUnion E, Finset.univ.biUnion I, ?_⟩
  ext x
  simp only [Set.mem_iInter, Set.mem_setOf_eq, Finset.mem_biUnion, Finset.mem_univ, true_and,
    forall_exists_index]
  constructor
  · intro hx
    refine ⟨fun f i hf => ?_, fun f i hf => ?_⟩
    · have := hx i
      rw [hEI i] at this
      exact this.1 f hf
    · have := hx i
      rw [hEI i] at this
      exact this.2 f hf
  · rintro ⟨h1, h2⟩ i
    rw [hEI i]
    exact ⟨fun f hf => h1 f i hf, fun f hf => h2 f i hf⟩

/-- A rational parallelotope is the convex hull of finitely many rational points (its corners). -/
private theorem isRationalParallelotope_exists_finset {Q : Set (Fin r → ℝ)}
    (hQ : MMP.Fourfold.IsRationalParallelotope Q) :
    ∃ V : Finset (Fin r → ℚ),
      Q = convexHull ℝ ((fun v i => (v i : ℝ)) '' (V : Set (Fin r → ℚ))) := by
  classical
  obtain ⟨d, p, e, a, b, -, hab, rfl⟩ := hQ
  let φ : (Fin d → ℝ) →ᵃ[ℝ] (Fin r → ℝ) :=
    (Fintype.linearCombination ℝ (fun i j => (e i j : ℝ))).toAffineMap +
      AffineMap.const ℝ _ (fun j => (p j : ℝ))
  have hφ : ∀ s j, φ s j = (p j : ℝ) + ∑ i, s i * (e i j : ℝ) := fun s j => by
    simp [φ, Fintype.linearCombination_apply, add_comm]
  let corner : (Fin d → Bool) → Fin r → ℚ :=
    fun c j => p j + ∑ i, (if c i then b i else a i) * e i j
  let C : Set (Fin d → ℝ) := Set.univ.pi fun i => {(a i : ℝ), (b i : ℝ)}
  refine ⟨Finset.univ.image corner, ?_⟩
  have hbox : (Set.univ.pi fun i => Set.Icc (a i : ℝ) (b i)) = convexHull ℝ C := by
    rw [convexHull_pi]
    refine Set.pi_congr rfl fun i _ => ?_
    rw [convexHull_pair, segment_eq_Icc (by exact_mod_cast (hab i).le)]
  have hV : (fun v i => (v i : ℝ)) '' ((Finset.univ.image corner : Finset _) :
      Set (Fin r → ℚ)) = φ '' C := by
    ext x
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨fun i => ((if c i then b i else a i : ℚ) : ℝ), fun i _ => ?_, ?_⟩
      · by_cases h : c i <;> simp [h]
      · funext j
        rw [hφ]
        simp only [corner]
        push_cast
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by by_cases h : c i <;> simp [h])
    · rintro ⟨s, hs, rfl⟩
      have hs' : ∀ i, s i = ((if decide (s i = b i) then b i else a i : ℚ) : ℝ) := fun i => by
        rcases hs i (Set.mem_univ i) with h | h <;> by_cases h' : s i = b i <;> simp_all
      refine ⟨corner fun i => decide (s i = b i), ⟨_, rfl⟩, ?_⟩
      funext j; rw [hφ]; simp only [corner]; push_cast
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [← hs' i])
  rw [hV, ← AffineMap.image_convexHull, ← hbox]
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, Set.mem_univ_pi.2 hs, funext fun j => hφ s j⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, Set.mem_univ_pi.1 hs, funext fun j => hφ s j⟩

/-- A rational parallelotope is a rational polytope. -/
private theorem isRationalPolytope_of_isRationalParallelotope {Q : Set (Fin r → ℝ)}
    (hQ : MMP.Fourfold.IsRationalParallelotope Q) : MMP.IsRationalPolytope Q := by
  obtain ⟨V, hV⟩ := isRationalParallelotope_exists_finset hQ
  have := MMP.isRationalPolytope_convexHull (r := r) (ι := V) (fun v => v.1)
  rw [hV]
  convert this using 2
  rw [Set.image_eq_range]
  rfl

/-- The corners and the points of a rational parallelotope, in the parametrisation
`v₀ + ∑ cₑ wₑ`, `c ∈ [0,1]^d`. -/
private theorem exists_param_of_isRationalParallelotope {Q : Set (Fin r → ℝ)}
    (hQ : MMP.Fourfold.IsRationalParallelotope Q) :
    ∃ (d : ℕ) (v₀ : Fin r → ℚ) (w : Fin d → Fin r → ℚ),
      (∀ y ∈ Q, ∃ c ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ k, y k = v₀ k + ∑ e, c e * w e k) ∧
      (∀ s : Finset (Fin d), (fun k => (((v₀ + ∑ e ∈ s, w e) k : ℚ) : ℝ)) ∈ Q) := by
  classical
  obtain ⟨d, p, e, a, b, -, hab, rfl⟩ := hQ
  have hba : ∀ i, (0 : ℝ) < (b i : ℝ) - a i := fun i => by
    have := hab i
    have : (a i : ℝ) < b i := by exact_mod_cast this
    linarith
  refine ⟨d, fun k => p k + ∑ i, a i * e i k, fun i k => (b i - a i) * e i k, ?_, ?_⟩
  · rintro y ⟨s, hs, rfl⟩
    refine ⟨fun i => (s i - a i) / ((b i : ℝ) - a i), ⟨fun i => ?_, fun i => ?_⟩, fun k => ?_⟩
    · exact div_nonneg (by linarith [(hs i).1]) (hba i).le
    · exact (div_le_one (hba i)).2 (by linarith [(hs i).2])
    · show (p k : ℝ) + ∑ i, s i * (e i k : ℝ) = ((p k + ∑ i, a i * e i k : ℚ) : ℝ) +
        ∑ i, ((s i - a i) / ((b i : ℝ) - a i)) * (((b i - a i) * e i k : ℚ) : ℝ)
      have h1 : ∀ i, ((s i - a i) / ((b i : ℝ) - a i)) * (((b i - a i) * e i k : ℚ) : ℝ) =
          (s i - a i) * (e i k : ℝ) := fun i => by
        push_cast
        field_simp [(hba i).ne']
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
  · intro s
    refine ⟨fun i => if i ∈ s then (b i : ℝ) else (a i : ℝ), fun i => ?_, ?_⟩
    · by_cases h : i ∈ s
      · simp only [h, if_true]
        exact ⟨by exact_mod_cast (hab i).le, le_rfl⟩
      · simp only [h, if_false]
        exact ⟨le_rfl, by exact_mod_cast (hab i).le⟩
    · funext k
      simp only [Pi.add_apply, Finset.sum_apply]
      push_cast
      have h2 : ∑ i, (if i ∈ s then (b i : ℝ) else (a i : ℝ)) * (e i k : ℝ) =
          ∑ i, (a i : ℝ) * (e i k : ℝ) +
            ∑ i ∈ s, ((b i : ℝ) - a i) * (e i k : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ s)
          (f := fun i => (a i : ℝ) * (e i k : ℝ))]
        have hf : Finset.univ.filter (fun i => i ∈ s) = s := by ext; simp
        rw [hf]
        have h3 : ∑ i ∈ s, (if i ∈ s then (b i : ℝ) else (a i : ℝ)) * (e i k : ℝ) =
            ∑ i ∈ s, (b i : ℝ) * (e i k : ℝ) :=
          Finset.sum_congr rfl fun i hi => by simp [hi]
        have h4 : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ s),
            (if i ∈ s then (b i : ℝ) else (a i : ℝ)) * (e i k : ℝ) =
            ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ s), (a i : ℝ) * (e i k : ℝ) :=
          Finset.sum_congr rfl fun i hi => by simp at hi; simp [hi]
        rw [h3, h4]
        simp only [sub_mul, Finset.sum_sub_distrib]
        ring
      rw [h2]
      ring

end Polyhedra

section Coords

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]

private theorem abs_coeff_le_supNorm' (v : RDivisor X) (P : Mori.PrimeDivisor X) :
    |v.coeff P| ≤ DivisorWithCoeffs.supNorm v := by
  unfold DivisorWithCoeffs.supNorm
  by_cases hP : P ∈ v.support
  · have h := Finset.le_sup (f := fun P => ‖v.coeff P‖₊) hP
    have h2 := NNReal.coe_le_coe.mpr h
    simpa [Real.norm_eq_abs] using h2
  · have h0 : v.coeff P = 0 := by
      have : v P = 0 := by simpa using hP
      exact this
    rw [h0, abs_zero]
    exact NNReal.coe_nonneg _

private theorem supNorm_lt_of_forall' (v : RDivisor X) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ Q, |v.coeff Q| < ε) : DivisorWithCoeffs.supNorm v < ε := by
  unfold DivisorWithCoeffs.supNorm
  have h1 : (v.support.sup fun P => ‖v.coeff P‖₊) < ε.toNNReal := by
    rw [Finset.sup_lt_iff (by simpa using hε)]
    intro Q _
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hε.le]
    simpa using h Q
  have := NNReal.coe_lt_coe.2 h1
  rwa [Real.coe_toNNReal _ hε.le] at this

/-- A divisor is the sum of its components. -/
private theorem eq_sum_single_of_range' {r : ℕ} (B : RDivisor X)
    (P : Fin r → Mori.PrimeDivisor X) (hP : Function.Injective P)
    (hPB : Set.range P = (B.support : Set (Mori.PrimeDivisor X))) :
    B = ∑ k, Finsupp.single (P k) (B.coeff (P k)) := by
  classical
  refine Finsupp.ext fun Q => ?_
  rw [Finsupp.finset_sum_apply]
  by_cases hQ : Q ∈ Set.range P
  · obtain ⟨k, rfl⟩ := hQ
    rw [Finset.sum_eq_single k]
    · simp [DivisorWithCoeffs.coeff_apply]
    · intro j _ hj
      rw [Finsupp.single_apply, if_neg (fun h => hj (hP h))]
    · intro h; exact absurd (Finset.mem_univ k) h
  · have h0 : B Q = 0 := by
      by_contra hne
      exact hQ (hPB ▸ (Finsupp.mem_support_iff.2 hne : Q ∈ B.support))
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hQ ⟨j, rfl⟩

/-- The coefficients of `∑ yₖ Pₖ` are bounded by those of `y`. -/
private theorem abs_coeff_sum_single_lt' {r : ℕ}
    (P : Fin r → Mori.PrimeDivisor X) (hP : Function.Injective P) (y : Fin r → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hy : ∀ k, |y k| < ε) (Q : Mori.PrimeDivisor X) :
    |(∑ k, Finsupp.single (P k) (y k) : RDivisor X).coeff Q| < ε := by
  classical
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  by_cases hQ : Q ∈ Set.range P
  · obtain ⟨j, rfl⟩ := hQ
    rw [Finset.sum_eq_single j]
    · simpa using hy j
    · intro i _ hi
      rw [Finsupp.single_apply, if_neg (fun h => hi (hP h))]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [Finset.sum_eq_zero]
    · simpa using hε
    · intro j _
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact hQ ⟨j, rfl⟩

/-- The coefficient of `∑ yₖ Pₖ` along `Pⱼ` is `yⱼ`. -/
private theorem coeff_sum_single_apply' {r : ℕ} (P : Fin r → Mori.PrimeDivisor X)
    (hP : Function.Injective P) (y : Fin r → ℝ) (j : Fin r) :
    (∑ k, Finsupp.single (P k) (y k) : RDivisor X).coeff (P j) = y j := by
  classical
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hi
    rw [Finsupp.single_apply, if_neg (fun h => hi (hP h))]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- If `‖y - y₀‖ < δ` for the coordinates `y₀` of `B`, then `‖∑ yₖ Pₖ - B‖ < δ`. -/
private theorem supNorm_sum_single_sub_lt {r : ℕ}
    (P : Fin r → Mori.PrimeDivisor X) (hP : Function.Injective P) {B : RDivisor X}
    (hPB : Set.range P = (B.support : Set (Mori.PrimeDivisor X))) (y : Fin r → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hy : ‖y - fun k => B.coeff (P k)‖ < δ) :
    DivisorWithCoeffs.supNorm ((∑ k, Finsupp.single (P k) (y k)) - B) < δ := by
  have e : (∑ k, Finsupp.single (P k) (y k) : RDivisor X) - B =
      ∑ k, Finsupp.single (P k) (y k - B.coeff (P k)) := by
    conv_lhs => rw [eq_sum_single_of_range' B P hP hPB]
    simp [Finsupp.single_sub, Finset.sum_sub_distrib]
  rw [e]
  refine supNorm_lt_of_forall' _ hδ (abs_coeff_sum_single_lt' P hP _ hδ fun k => ?_)
  have := (pi_norm_lt_iff hδ).1 hy k
  simpa [Real.norm_eq_abs] using this

/-- Points of `∑ yₖ Pₖ` within `α` of `B` have positive coordinates. -/
private theorem pos_coord_of_supNorm_lt {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [CompactSpace X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X}
    {B : RDivisor X} {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {r : ℕ}
    {P : Fin r → Mori.PrimeDivisor X} (hP : Function.Injective P)
    (hPB : Set.range P = (B.support : Set (Mori.PrimeDivisor X))) {y : Fin r → ℝ}
    (h : DivisorWithCoeffs.supNorm ((∑ k, Finsupp.single (P k) (y k)) - B) < D.α) (j : Fin r) :
    0 < y j := by
  have hmem : P j ∈ B.support := by
    have : P j ∈ Set.range P := Set.mem_range_self j
    rw [hPB] at this
    exact_mod_cast this
  have hne : B.coeff (P j) ≠ 0 := Finsupp.mem_support_iff.1 hmem
  have h1 := (D.α_le_coeff (P j) hne).1
  have h2 := abs_coeff_le_supNorm' ((∑ k, Finsupp.single (P k) (y k)) - B) (P j)
  rw [DivisorWithCoeffs.coeff_sub, coeff_sum_single_apply' P hP] at h2
  have h3 := lt_of_le_of_lt h2 h
  rw [abs_lt] at h3
  linarith [h3.1]

end Coords

section AdjunctionBoundary

/-- The coefficient of a divisor with a restriction along the divisor `P` vanishes. -/
private theorem coeff_eq_zero_of_isRestriction' {X S : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : RDivisor.IsRestriction j P D G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

/-- The adjunction boundary of a triple is the different, and `ρ_T ≠ 0`. -/
private theorem ne_zero_and_eq_of_isAdjunctionBoundary {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {Z : Scheme.{0}}
    {sZ : Z ⟶ Spec (.of ℂ)} [IsIntegral Z] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [LocallyOfFiniteType sZ] {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsBirationalContractionOver sX sZ ψ) (hZ : Fourfold.IsQFactorial sZ)
    {T : Mori.PrimeDivisor Z} [IsNormal T.idealSheaf.subscheme]
    [IsLocallyNoetherian T.idealSheaf.subscheme] [CompactSpace T.idealSheaf.subscheme]
    {B'' : RDivisor X} {σZ : RationalTopForms sZ (n + 1)}
    {ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n}
    {Θ Θ' : RDivisor T.idealSheaf.subscheme}
    (h : D.IsAdjunctionBoundary sZ ψ T B'' σZ ρT Θ)
    (hΘ' : RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
      (Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B'')) Θ') :
    ρT ≠ 0 ∧ Θ' = Θ := by
  have hP : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Z) :=
    T.idealSheaf.range_subschemeι
  obtain ⟨hTS, θ, hθk, θT, hθTk, hθ, hσZ, hθT, hρT, hdiff⟩ := h
  have hres := IsTopFormResidue.transport_of_isBirationalContractionOver hψ θ hθ hθk hTS θT hθTk
    hθT D.isTopFormResidue σZ hσZ ρT hρT
  have hσ0 : σZ ≠ 0 := by
    rintro rfl
    apply D.σ_ne_zero
    rw [← hσZ]
    exact map_zero _
  have hρ0 : ρT ≠ 0 := by
    rintro rfl
    apply D.ρ_ne_zero
    rw [← hρT]
    exact map_zero _
  refine ⟨hρ0, ?_⟩
  have hCC := hZ.isCartierCombination (Divisor.toRDivisor (formDivisor sZ σZ) +
    Finsupp.single T 1 + Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B''))
  have h1 := hΘ'.2 σZ ρT hσ0 hρ0 hres hCC
  have hcoeff := coeff_eq_zero_of_isRestriction' h1
  have hu := (RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hP _ hCC hcoeff).unique
    h1 hdiff
  exact add_right_cancel hu

end AdjunctionBoundary

section FreeLift

variable {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

private theorem principalDivisor_zpow' (φ : (RationalFunctions X)ˣ) (z : ℤ) :
    principalDivisor (φ ^ z) = z • principalDivisor φ := by
  have := map_zsmul (principalDivisorHom (X := X)) z (Additive.ofMul φ)
  simpa [principalDivisorHom_apply] using this

private theorem isRelativelyFreeDivisor_of_iso' {S : Scheme.{0}} (g : X ⟶ S) {D D' : Divisor X}
    (e : D.divisorialSheaf ≅ D'.divisorialSheaf) (h : Fourfold.IsRelativelyFreeDivisor g D) :
    Fourfold.IsRelativelyFreeDivisor g D' := by
  unfold Fourfold.IsRelativelyFreeDivisor at h ⊢
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction g).counit.naturality e.hom
  have : (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app D'.divisorialSheaf =
      inv ((Scheme.Modules.pushforward g ⋙ Scheme.Modules.pullback g).map e.hom) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction g).counit.app D.divisorialSheaf ≫
          e.hom := by
    rw [Functor.id_map] at hn
    rw [← hn, IsIso.inv_hom_id_assoc]
  rw [this]
  infer_instance

end FreeLift

section UniformFree

/-- **Uniform freeness on a model, in the form of the section lemma.** For a rational
parallelotope `Q` on which the polytope conclusions hold, there is `b ≥ 1` such that for every
rational point `x ∈ Q`, every adjunction boundary triple of `∑ xₖ Pₖ` and every Cartier `L` equal
to `s (K_T + Θ)`, the divisor `b L` is free. -/
private theorem exists_pos_free_of_polytope {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {r : ℕ}
    {P : Fin r → Mori.PrimeDivisor X} (hP : Function.Injective P)
    (hPB : Set.range P = (B.support : Set (Mori.PrimeDivisor X)))
    {B' : RDivisor X} {t : ℝ} (hB' : B'.support ⊆ B.support)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ)
    {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    [IsNormal T.idealSheaf.subscheme] {Q : Set (Fin r → ℝ)}
    (hQ : MMP.Fourfold.IsRationalParallelotope Q)
    (hQC :
      haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
      haveI := QuasiCompact.compactSpace_of_compactSpace sZ
      haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
      haveI : CompactSpace T.idealSheaf.subscheme :=
        T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
      ∀ x ∈ Q,
        DivisorWithCoeffs.supNorm ((∑ k, Finsupp.single (P k) (x k)) - B) < D.α ∧
        ∃ Θ : RDivisor T.idealSheaf.subscheme,
          RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
            (Mori.RationalMap.transformDivisor ψ
              (D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x k))) Θ ∧
          ∀ K_T : Divisor T.idealSheaf.subscheme,
            K_T.IsCanonicalDivisor (T.idealSheaf.subschemeι ≫ sZ) n →
            IsKawamataLogTerminal (T.idealSheaf.subschemeι ≫ sZ) n K_T Θ ∧
              IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ)
                (Divisor.toRDivisor K_T + Θ)) :
    ∃ b : ℕ, 0 < b ∧
      haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
      haveI := QuasiCompact.compactSpace_of_compactSpace sZ
      haveI := LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
      haveI := QuasiCompact.compactSpace_of_compactSpace T.idealSheaf.subschemeι
      ∀ x ∈ Q, (∀ k, ∃ q : ℚ, x k = q) →
        ∀ (σZ : RationalTopForms sZ (n + 1))
          (ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n)
          (Θ : RDivisor T.idealSheaf.subscheme),
          D.IsAdjunctionBoundary sZ ψ T (∑ k, Finsupp.single (P k) (x k)) σZ ρT Θ →
          ∀ s : ℕ, 0 < s → ∀ L : Divisor T.idealSheaf.subscheme, L.IsCartier →
            Divisor.toRDivisor L = (s : ℝ) • (Divisor.toRDivisor
              (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT) + Θ) →
            Fourfold.IsRelativelyFreeDivisor (T.idealSheaf.subschemeι ≫ sZ)
              ((b : ℤ) • L) := by
  classical
  have hZq := hψ.isQuasiProjectiveVariety_target
  have hZv : Mori.IsVariety ℂ sZ := hZq.toIsVariety
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI hlnT : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
  haveI hcT : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  have hψb : RationalMap.IsBirationalContractionOver sX sZ ψ :=
    hψ.isNegative.isBirationalContractionOver
  have hQf : Fourfold.IsQFactorial sZ := hψ.isQFactorial_target
  have hZn : IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  haveI hXn : Mori.IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hnX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    D.isCanonicalDivisor.topologicalKrullDim_eq
  have hnZ : topologicalKrullDim Z = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    obtain ⟨W, p, q, hpq, -⟩ := hψ.isNegative.exists_commonResolution
    haveI := hXn.1
    haveI := hpq.isNormalVariety.1
    have hWq : Mori.IsVariety ℂ (q ≫ sZ) := by
      rw [hpq.comp_eq_comp]; exact hpq.isNormalVariety.1
    haveI := hWq
    have hdW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
      (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
        hpq.isBirationalMorphism_fst).symm.trans hnX
    haveI : Mori.IsVariety ℂ sZ := hZv
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sZ (q ≫ sZ)
      hpq.isBirationalMorphism_snd).trans hdW
  have hdimT : topologicalKrullDim T.idealSheaf.subscheme = n :=
    AlgebraicGeometry.PrimeDivisor.topologicalKrullDim_idealSheaf_subscheme_eq sZ hnZ T
  have hTv : Mori.IsVariety ℂ (T.idealSheaf.subschemeι ≫ sZ) :=
    (Mori.isVariety_iff _ _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  have hTn : IsNormalVariety ℂ (T.idealSheaf.subschemeι ≫ sZ) := ⟨hTv, inferInstance⟩
  obtain ⟨K_T, hK_T⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety
    (T.idealSheaf.subschemeι ≫ sZ) hTn hdimT
  obtain ⟨d, v₀, w, hpar, hvert⟩ := exists_param_of_isRationalParallelotope hQ
  obtain ⟨b, hb, hbfree⟩ :=
    NonvanishingPltDatum.exists_pos_isRelativelyFreeDivisor_nsmul_of_isCartier D hB' hB'B hψ hT
      P v₀ w K_T (by
        rintro x ⟨s, hs⟩
        have hmem : (fun k => ((x k : ℚ) : ℝ)) ∈ Q := by rw [hs]; exact hvert s
        obtain ⟨hnorm, Θ, hΘ, hall⟩ := hQC _ hmem
        refine ⟨fun k => ?_, Θ, hΘ, (hall K_T hK_T).1, (hall K_T hK_T).2⟩
        have := pos_coord_of_supNorm_lt D hP hPB hnorm k
        show (0 : ℚ) ≤ x k
        exact_mod_cast this.le)
  refine ⟨b, hb, ?_⟩
  intro x hx hxq σZ ρT Θ hΘ s hs L hLc hL
  choose q hq using hxq
  obtain ⟨hnorm, Θp, hΘp, hall⟩ := hQC x hx
  obtain ⟨hρ0, hΘeq⟩ := ne_zero_and_eq_of_isAdjunctionBoundary D hψb hQf hΘ hΘp
  have hΘp' : RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
      (Mori.RationalMap.transformDivisor ψ
        (D.A.toRDivisor + ∑ k, Finsupp.single (P k) ((q k : ℚ) : ℝ))) Θ := by
    have e : (∑ k, Finsupp.single (P k) (x k) : RDivisor X) =
        ∑ k, Finsupp.single (P k) ((q k : ℚ) : ℝ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hq k]
    rw [← e, ← hΘeq]
    exact hΘp
  have hcan : (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT).IsCanonicalDivisor
      (T.idealSheaf.subschemeι ≫ sZ) n :=
    MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor hTn hdimT hρ0
  obtain ⟨φ, hφ⟩ := MMP.Spreading.CanonExist.linearlyEquivalent_topFormDivisor hTn hdimT hρ0 hK_T
  set M : Divisor T.idealSheaf.subscheme := L + (-(s : ℤ)) • principalDivisor φ with hMdef
  have hφR : Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT) =
      Divisor.toRDivisor K_T + Divisor.toRDivisor (principalDivisor φ) := by
    rw [← map_add, ← hφ]
    simp
  have hM : Divisor.toRDivisor M = (s : ℝ) • (Divisor.toRDivisor K_T + Θ) := by
    rw [hMdef, map_add, map_zsmul, hL, hφR, ← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    module
  have hMc : M.IsCartier :=
    hLc.add ((Divisor.isCartier_principalDivisor φ).zsmul _)
  have hfreeM := hbfree q (by
      obtain ⟨c, hc, hck⟩ := hpar x hx
      exact ⟨c, hc, fun k => (hq k).symm.trans (hck k)⟩) Θ hΘp' s hs M hM hMc
  have hlin : (b • M).LinearlyEquivalent ((b : ℤ) • L) :=
    ⟨φ ^ (-((b : ℤ) * s)), by
      rw [principalDivisor_zpow', hMdef]
      rw [← natCast_zsmul]
      module⟩
  exact isRelativelyFreeDivisor_of_iso' _ hlin.divisorialSheafIso hfreeM

end UniformFree

private theorem isVariety_specComplex' :
    AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
  { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
    toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }

private theorem isNormalVariety_specComplex' :
    MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
  haveI : IsNormal (Spec (.of ℂ)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  ⟨isVariety_specComplex', inferInstance⟩

/-- The case `coeff_S K = -1` of the non-vanishing in the purely log terminal case. -/
private theorem main_of_coeff_eq_neg_one {n : ℕ}
    (hB : SpecialFiniteness (n + 1)) (hC : ExistenceOfLogTerminalModels (n + 1))
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] (hX : Mori.IsProjectiveVariety ℂ sX) {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX (n + 1)) {S : Mori.PrimeDivisor X} (hKS : K.coeff S = -1)
    {B : RDivisor X}
    (hB0 : 0 ≤ B) (hlog : IsLogSmooth sX (Finsupp.single S 1 + B)) (hBS : B.coeff S = 0)
    (hB1 : ∀ P, B.coeff P < 1) {A₀ : QDivisor X} (hA₀ : IsRelativelyAmple sX A₀.toRDivisor)
    (hpsef :
      (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B).IsPseudoEffectiveOver sX)
    (hσ : (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety ℂ sX) S).sigma
        (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B) = 0) :
    ∃ D : RDivisor X, 0 ≤ D ∧
      (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B).RLinearlyEquivalent D := by
  classical
  obtain ⟨D⟩ := nonempty_nonvanishingPltDatum hB hX hK hKS hB0 hlog hBS hB1 hA₀ hpsef hσ
  obtain ⟨δ₀, hδ₀, hδ₀1, hstable⟩ :=
    NonvanishingPltDatum.exists_forall_isLogTerminalModel_exists_isRecurrent D
  have hXn : IsNormalVariety ℂ sX := D.isLogSmooth.isLogPair.isNormalVariety
  haveI hXv : Mori.IsVariety ℂ sX := hXn.1
  haveI : IsIntegral X := hXv.toIsIntegral
  obtain ⟨r, P, hP, hPB⟩ : ∃ (r : ℕ) (P : Fin r → Mori.PrimeDivisor X), Function.Injective P ∧
      Set.range P = (B.support : Set (Mori.PrimeDivisor X)) := by
    refine ⟨B.support.card, fun k => (B.support.equivFin.symm k).1, fun a b h =>
      B.support.equivFin.symm.injective (Subtype.ext h), ?_⟩
    ext Q
    constructor
    · rintro ⟨k, rfl⟩
      exact (B.support.equivFin.symm k).2
    · intro hQ
      exact ⟨B.support.equivFin ⟨Q, hQ⟩, by simp⟩
  have hrec : ∀ i : {i : Fin D.l // D.IsRecurrent i}, ∃ (B' : RDivisor X) (t : ℝ),
      B'.support ⊆ B.support ∧ t ≤ 1 ∧ DivisorWithCoeffs.supNorm (B' - B) < D.α * t ∧ t < 1 ∧
      ∃ (Z : Scheme.{0}) (_ : IsLocallyNoetherian Z) (_ : IsNormal Z) (sZ : Z ⟶ Spec (.of ℂ))
        (ψ : X.RationalMap Z),
        RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
          (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ ∧
        ∃ (_ : Nonempty (D.Y i.1)) (_ : (D.φ i.1).IsDominant),
          RationalMap.AgreesNear (D.φ i.1) ψ (Finsupp.single S (1 : ℝ)) :=
    fun i => i.2 1 one_pos
  choose Bi ti hBi hti hBiB _ Z hZ1 hZ2 sZ ψ hψ hagree using hrec
  haveI : ∀ i, IsLocallyNoetherian (Z i) := hZ1
  haveI : ∀ i, IsNormal (Z i) := hZ2
  have hTex : ∀ i, ∃ T : Mori.PrimeDivisor (Z i),
      Mori.RationalMap.transformDivisor (ψ i) (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1 ∧
        IsNormal T.idealSheaf.subscheme := fun i =>
    NonvanishingPltDatum.exists_transformDivisor_single_eq_isNormal D (hBi i) (hBiB i) (hψ i)
  choose T hT hTn using hTex
  haveI : ∀ i, IsNormal (T i).idealSheaf.subscheme := hTn
  have hpoly := fun i : {i : Fin D.l // D.IsRecurrent i} =>
    NonvanishingPltDatum.exists_isRationalPolytope_isKawamataLogTerminal_isRelativelyNef D hP hPB
      i.2 (hBi i) (hti i) (hBiB i) (hψ i) (hagree i) (hT i)
  choose 𝒞 h𝒞p h𝒞B h𝒞 using hpoly
  have hN : MMP.IsRationalPolyhedron (⋂ i, 𝒞 i) :=
    isRationalPolyhedron_iInter' _ fun i => (h𝒞p i).1
  have hx₀N : (fun k => B.coeff (P k)) ∈ ⋂ i, 𝒞 i := Set.mem_iInter.2 h𝒞B
  obtain ⟨-, Q, hQpar, hQN, hx₀Q, -⟩ := MMP.Fourfold.rational_hull_neighborhood hN hx₀N
  have hQsub : ∀ i, ∀ x ∈ Q, x ∈ 𝒞 i := fun i x hx => Set.mem_iInter.1 (hQN hx).1 i
  have hx₀ : (fun k => B.coeff (P k)) ∈ Q := intrinsicInterior_subset hx₀Q
  have hQpoly : MMP.IsRationalPolytope Q := isRationalPolytope_of_isRationalParallelotope hQpar
  have hbex := fun i : {i : Fin D.l // D.IsRecurrent i} =>
    exists_pos_free_of_polytope D hP hPB (hBi i) (hBiB i) (hψ i) (hT i) hQpar
      (fun x hx => h𝒞 i x (hQsub i x hx))
  choose b hb0 hbfree using hbex
  have hcex := fun i : {i : Fin D.l // D.IsRecurrent i} =>
    exists_pos_zsmul_isCartier_transformDivisor' D (hψ i).isQFactorial_target (ψ i)
  choose c hc0 hccart using hcex
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * D.a * (∏ i, b i) * ∏ i, c i := ⟨_, rfl⟩
  have hM0 : 0 < M := by
    rw [hM]
    have := D.two_le_a
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos (by omega))
      (Finset.prod_pos fun i _ => hb0 i)) (Finset.prod_pos fun i _ => hc0 i)
  have hGP : IsGrothendieckProjective sX := (isProjectiveVariety_iff_isProjective ℂ sX).mp hX
  haveI : IsProper sX := hGP.isProper
  have hcart : ∀ D' : Divisor X, D'.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  have hCC : ∀ G : RDivisor X, IsCartierCombination G := fun G =>
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcart G
  obtain ⟨δ, hδ, hamp⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ sX (𝟙 (Spec (.of ℂ)))
    hXn isNormalVariety_specComplex' sX (Category.comp_id sX) D.isRelativelyAmple_A
    (ι := Unit) (fun _ => -D.H.toRDivisor) (fun _ => hCC _)
  obtain ⟨ε, hε0, hεlt⟩ := exists_rat_btwn (lt_min hδ hδ₀)
  have hεδ₀ : (ε : ℝ) < δ₀ := lt_of_lt_of_le hεlt (min_le_right _ _)
  have hAε : IsRelativelyAmple sX (D.A.toRDivisor - (ε : ℝ) • D.H.toRDivisor) := by
    have := hamp (fun _ => (ε : ℝ)) (fun _ => by
      rw [abs_of_pos hε0]; exact lt_of_lt_of_le hεlt (min_le_left _ _))
    simpa [sub_eq_add_neg] using this
  have hαε : 0 < D.α * (ε : ℝ) := mul_pos D.α_pos hε0
  obtain ⟨p, x, m, rr, hp, hxQ, hxrat, hm, hrpos, hrsum, hrx, hxnorm, hxint⟩ :=
    MMP.IsRationalPolytope.exists_diophantine_approx hQpoly hM0 hαε hx₀
  have hsec : ∀ j : Fin p, (DivisorWithCoeffs.roundDown ((m j : ℝ) • (Divisor.toRDivisor K +
      Finsupp.single S 1 + D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x j k)))).divisorialSubmodule
        ⊤ ≠ ⊥ := by
    intro j
    have hmM : M ∣ m j := (hm j).2
    have hm0 : 0 < m j := (hm j).1
    have hxℚ : ∀ k, ∃ q : ℚ, x j k = q := fun k => by
      obtain ⟨q, hq⟩ := hxrat j k
      exact ⟨q, hq.symm⟩
    have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
    have hxℤ : ∀ k, ∃ z : ℤ, ((m j / M : ℕ) : ℝ) * x j k = z := by
      obtain ⟨z, hz⟩ := hxint j
      intro k
      refine ⟨z k, ?_⟩
      have := congrFun hz k
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [Nat.cast_div hmM hMne]
      exact this
    have hxB : DivisorWithCoeffs.supNorm ((∑ k, Finsupp.single (P k) (x j k)) - B) <
        D.α * (ε : ℝ) / m j := by
      have hmpos : (0 : ℝ) < m j := by exact_mod_cast hm0
      exact supNorm_sum_single_sub_lt P hP hPB (x j) (div_pos hαε hmpos) (hxnorm j)
    exact NonvanishingPltDatum.divisorialSubmodule_roundDown_smul_ne_bot D hC hPB.le hδ₀1 hstable
      hBi hti hBiB hψ hagree hT hbfree hccart hM hεδ₀ hAε (hxQ j) hxℚ hmM hxℤ hxB
  have hχ : ∀ j : Fin p, ∃ χ : (RationalFunctions X)ˣ,
      0 ≤ Divisor.toRDivisor (principalDivisor χ) + (m j : ℝ) • (Divisor.toRDivisor K +
        Finsupp.single S 1 + D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x j k)) := by
    intro j
    obtain ⟨σ, hσmem, hσ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hsec j)
    have hne : (⟨σ, hσmem⟩ : (DivisorWithCoeffs.roundDown ((m j : ℝ) • (Divisor.toRDivisor K +
        Finsupp.single S 1 + D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x j k)))).divisorialSubmodule
          ⊤) ≠ 0 := fun h => hσ0 (congrArg Subtype.val h)
    obtain ⟨χ, -, hχ⟩ := MMP.Fourfold.exists_unit_of_divisorialSubmodule_ne_zero
      (⟨(genericPoint X : X), trivial⟩ : ((⊤ : X.Opens) : Set X).Nonempty) ⟨σ, hσmem⟩ hne
    refine ⟨χ, fun P' => ?_⟩
    have h1 := hχ P' (MMP.Fourfold.primeDivisor_support_inter_top_nonempty P')
    rw [DivisorWithCoeffs.coeff_roundDown] at h1
    have h2 : (0 : ℝ) ≤ ((⌊((m j : ℝ) • (Divisor.toRDivisor K + Finsupp.single S 1 +
        D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x j k))).coeff P'⌋ : ℤ) : ℝ) +
          (P'.ord χ : ℝ) := by exact_mod_cast h1
    have h3 := Int.floor_le (((m j : ℝ) • (Divisor.toRDivisor K + Finsupp.single S 1 +
        D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x j k))).coeff P')
    show (0 : ℝ) ≤ (Divisor.toRDivisor (principalDivisor χ) + (m j : ℝ) •
      (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor +
        ∑ k, Finsupp.single (P k) (x j k))).coeff P'
    rw [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_principalDivisor]
    linarith
  choose χ hχ using hχ
  have hm_ne : ∀ j, (m j : ℝ) ≠ 0 := fun j => by exact_mod_cast (hm j).1.ne'
  set Bj : Fin p → RDivisor X := fun j => ∑ k, Finsupp.single (P k) (x j k) with hBjdef
  have hv : ∀ k, B.coeff (P k) = ∑ j, rr j * x j k := fun k => by
    have := congrFun hrx k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hBsum : B = ∑ j, rr j • Bj j := by
    conv_lhs => rw [eq_sum_single_of_range' B P hP hPB]
    simp only [hBjdef, Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hv k, Finsupp.single_finset_sum]
  set E0 : RDivisor X := Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor with hE0
  have hΔ : E0 + B = ∑ j, rr j • (E0 + Bj j) := by
    simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hrsum, one_smul]
    rw [← hBsum]
  set Dfin : RDivisor X := ∑ j, (rr j / (m j : ℝ)) •
    (Divisor.toRDivisor (principalDivisor (χ j)) + (m j : ℝ) • (E0 + Bj j)) with hDfin
  have hnn : 0 ≤ Dfin := by
    intro P'
    rw [hDfin, Finsupp.finset_sum_apply]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg (hrpos j).le (Nat.cast_nonneg _)) (hχ j P')
  refine ⟨Dfin, hnn, ?_⟩
  have hAA : D.A.toRDivisor.RLinearlyEquivalent A₀.toRDivisor := by
    obtain ⟨k, q, φ, h⟩ := D.qLinearlyEquivalent
    exact ⟨k, fun i => (q i : ℝ), φ, h⟩
  have h1 : (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B).RLinearlyEquivalent
      (E0 + B) := by
    obtain ⟨k, r', φ, h⟩ := rle_symm' hAA
    refine ⟨k, r', φ, ?_⟩
    rw [hE0, ← h]
    abel
  have h2 : (E0 + B).RLinearlyEquivalent Dfin := by
    refine ⟨p, fun j => -(rr j / (m j : ℝ)), χ, ?_⟩
    have hDf : Dfin = ∑ j, (rr j / (m j : ℝ)) • Divisor.toRDivisor (principalDivisor (χ j)) +
        ∑ j, rr j • (E0 + Bj j) := by
      rw [hDfin, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_add, smul_smul, div_mul_cancel₀ _ (hm_ne j)]
    rw [hΔ, hDf]
    simp only [neg_smul, Finset.sum_neg_distrib]
    abel
  exact rle_trans' h1 h2

/-- **Non-vanishing in the purely log terminal case.** If Theorems B and C hold in dimension
`n + 1`, then for a smooth projective complex variety `X` of dimension `n + 1` with canonical
divisor `K`, a prime divisor `S`, an `ℝ`-divisor `B ≥ 0` with `(X, S + B)` log smooth,
`coeff_S B = 0` and all coefficients of `B` below `1`, and an ample `ℚ`-divisor `A₀` with
`K + S + A₀ + B` pseudo-effective and `σ_S(K + S + A₀ + B) = 0`, there is an `ℝ`-divisor `D ≥ 0`
with `K + S + A₀ + B ∼_ℝ D`. -/
@[mmp "prop_bnv_plt_case"]
public theorem exists_nonneg_rLinearlyEquivalent_of_sigma_eq_zero {n : ℕ}
    (hB : SpecialFiniteness (n + 1)) (hC : ExistenceOfLogTerminalModels (n + 1))
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] (hX : Mori.IsProjectiveVariety ℂ sX) {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX (n + 1)) {S : Mori.PrimeDivisor X} {B : RDivisor X}
    (hB0 : 0 ≤ B) (hlog : IsLogSmooth sX (Finsupp.single S 1 + B)) (hBS : B.coeff S = 0)
    (hB1 : ∀ P, B.coeff P < 1) {A₀ : QDivisor X} (hA₀ : IsRelativelyAmple sX A₀.toRDivisor)
    (hpsef :
      (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B).IsPseudoEffectiveOver sX)
    (hσ : (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety ℂ sX) S).sigma
        (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B) = 0) :
    ∃ D : RDivisor X, 0 ≤ D ∧
      (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B).RLinearlyEquivalent D := by
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hXv.toIsIntegral
  haveI : IrreducibleSpace X := inferInstance
  obtain ⟨K', hK', hK'S, φ, hKK'⟩ := hK.exists_coeff_eq_neg_one S
  have hrle : (Divisor.toRDivisor K' + Finsupp.single S 1 + A₀.toRDivisor + B).RLinearlyEquivalent
      (Divisor.toRDivisor K + Finsupp.single S 1 + A₀.toRDivisor + B) := by
    refine rle_of_eq_add_principal φ ?_
    rw [hKK', map_add]
    abel
  have hpsef' := RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalent hpsef hrle
  have hσ' : (DivisorOver.ofPrimeDivisor ℂ
      (⟨inferInstance, inferInstance⟩ : Mori.IsNormalVariety ℂ sX) S).sigma
        (Divisor.toRDivisor K' + Finsupp.single S 1 + A₀.toRDivisor + B) = 0 :=
    (DivisorOver.sigma_eq_of_isWeilNumericallyEquivalentOver _ hpsef
      (RDivisor.RLinearlyEquivalent.isWeilNumericallyEquivalentOver sX sX hrle)).trans hσ
  obtain ⟨D, hD0, hD⟩ := main_of_coeff_eq_neg_one hB hC hX hK' hK'S hB0 hlog hBS hB1 hA₀ hpsef'
    hσ'
  exact ⟨D, hD0, rle_trans' (rle_symm' hrle) hD⟩

end MMP.BCHM
