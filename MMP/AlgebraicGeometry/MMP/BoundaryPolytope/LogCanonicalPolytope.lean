module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RCartierLocusRational
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PullbackCoefficientAffine
public import MMP.Analysis.Convex.Polyhedron.RationalAffineImage
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients

/-!
# The log canonical boundaries in a rational affine subspace form a rational polytope

Let `X` be a normal variety over a field `k` of characteristic zero, `K` a canonical divisor of
`X` and `V` a rational affine subspace of the space of `ℝ`-divisors on `X`. Then the set
`𝓛(V) = {B ∈ V : B ≥ 0, (X, B) is log canonical}` is a rational polytope, possibly empty.

## Main results

* `isRationalPolytope_logCanonicalBoundaries_zero`: `𝓛(V)` is a rational polytope.

## Implementation notes

The set `𝓛(V)` is `logCanonicalBoundaries sX n K 0 V`, log canonicity being taken
with respect to the divisor `K` and the dimension `n`. Being log canonical already forces `X` to
be a normal variety, `K` to be a canonical divisor of `X` of dimension `n` and every element of
`𝓛(V)` to be a boundary; when one of these fails, `𝓛(V)` is empty and hence a rational polytope.
So none of them is a hypothesis. Lemma 3.7.2 of [BCHM] is stated for a quasi-projective variety
over `ℂ`; the proof only uses a projective log resolution of `(X, ∑ Pᵢ)`, which exists for every
normal variety over a field of characteristic zero, so quasi-projectivity is not assumed and `ℂ` is
replaced by a field of characteristic zero.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.7.2
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Geometry

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]

/-- A sub-divisor of a reduced snc divisor, cut out by a predicate on the components, is snc. -/
private theorem isSNCDivisor_filter_polytopal {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} {G : Divisor Y} (hG : IsSNCDivisor sY G)
    (p : Mori.PrimeDivisor Y → Prop) [DecidablePred p] : IsSNCDivisor sY (Finsupp.filter p G) := by
  obtain ⟨h01, hsm, hloc⟩ := hG
  have hsub : ∀ E ∈ (Finsupp.filter p G).support, E ∈ G.support := fun E hE => by
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hE
    rw [Finsupp.mem_support_iff]
    split_ifs at hE with h
    · exact hE
    · exact absurd rfl hE
  refine ⟨fun E => ?_, fun E hE => hsm E (hsub E hE), ?_⟩
  · have := h01 E
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.filter_apply] at this ⊢
    by_cases hp : p E
    · rw [if_pos hp]; exact this
    · rw [if_neg hp]; exact Or.inl rfl
  · intro x hx
    obtain ⟨n, z, j, hreg, hinj, hspan⟩ := hloc x hx
    refine ⟨n, z, fun E => j ⟨E.1, hsub E.1 E.2.1, E.2.2⟩, hreg, ?_,
      fun E => hspan ⟨E.1, hsub E.1 E.2.1, E.2.2⟩⟩
    intro E E' hEE'
    have := hinj hEE'
    exact Subtype.ext (by simpa using congrArg Subtype.val this)

/-- A prime divisor `E` of `Y` that is not exceptional over `X` is the strict transform of a prime
divisor `P` of `X`, and the coefficient of `f⁻¹_* D` along `E` is that of `D` along `P`. -/
private theorem exists_strictTransform_of_not_isExceptional_polytopal (hX : IsNormalVariety k sX)
    {n : ℕ} (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ P : Mori.PrimeDivisor X,
      ∀ (D : DivisorWithCoeffs ℝ X), birationalInverseTransform f hf D E = D P := by
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨P, hP, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
  refine ⟨P, fun D => ?_⟩
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP)
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D

/-- A log resolution of `(X, D)` is a log resolution of every boundary `D'` supported in the
support of `D`. -/
private theorem isLogResolution_of_support_subset_polytopal (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D D' : RDivisor X} (hD' : IsBoundary D')
    (hsub : D'.support ⊆ D.support) {Y : Scheme.{u}} {h : Y ⟶ X}
    (hh : Flips.IsLogResolution sX D h) : Flips.IsLogResolution sX D' h := by
  classical
  obtain ⟨hlv, hXv', hsm, hp, hf, G, hG01, hGiff, hsnc⟩ := hh
  haveI : IsIntegral Y := hXv'.toIsIntegral
  haveI : LocallyOfFiniteType (h ≫ sX) := hXv'.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sX)
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hsm)
  haveI : IsProper h := hp
  have hY : IsNormalVariety k (h ≫ sX) := ⟨hXv', inferInstance⟩
  have hcond : ∀ E, (birationalInverseTransform h hf D').coeff E ≠ 0 ∨
      IsExceptionalPrimeDivisor sX h E →
      (birationalInverseTransform h hf D).coeff E ≠ 0 ∨ IsExceptionalPrimeDivisor sX h E := by
    intro E hE
    by_cases hex : IsExceptionalPrimeDivisor sX h E
    · exact Or.inr hex
    · obtain ⟨P, hP⟩ := exists_strictTransform_of_not_isExceptional_polytopal hX hn h hY hf hex
      refine Or.inl ?_
      rcases hE with hE | hE
      · have h1 : D' P ≠ 0 := by
          have := hP D'
          rw [DivisorWithCoeffs.coeff_apply] at hE
          rwa [this] at hE
        have h2 : D P ≠ 0 := Finsupp.mem_support_iff.mp (hsub (Finsupp.mem_support_iff.mpr h1))
        rw [DivisorWithCoeffs.coeff_apply, hP D]
        exact h2
      · exact absurd hE hex
  obtain ⟨cond, hcd⟩ : ∃ cond : Mori.PrimeDivisor Y → Prop, ∀ E, cond E ↔
      ((birationalInverseTransform h hf D').coeff E ≠ 0 ∨ IsExceptionalPrimeDivisor sX h E) :=
    ⟨_, fun _ => Iff.rfl⟩
  haveI : DecidablePred cond := Classical.decPred _
  refine ⟨⟨hlv.isNormalVariety, hD'⟩, hXv', hsm, hp, hf, Finsupp.filter cond G, fun P => ?_,
    fun P => ?_, ?_⟩
  · have := hG01 P
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.filter_apply] at this ⊢
    by_cases hp : cond P
    · rw [if_pos hp]; exact this
    · rw [if_neg hp]; exact Or.inl rfl
  · simp only [DivisorWithCoeffs.coeff_apply, Finsupp.filter_apply]
    by_cases hp : cond P
    · rw [if_pos hp]
      exact ⟨fun _ => (hcd P).mp hp, fun _ => (hGiff P).mpr (hcond P ((hcd P).mp hp))⟩
    · rw [if_neg hp]
      exact ⟨fun h0 => absurd h0 (by simp), fun h1 => absurd ((hcd P).mpr h1) hp⟩
  · exact isSNCDivisor_filter_polytopal hsnc _

/-- The pull-back `div_Y(f^*ω)` of a rational top form is a canonical divisor of `Y`. -/
private theorem isCanonicalDivisor_divisorOfForm_pullback_polytopal [PerfectField k]
    [CompactSpace X] (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Y : Scheme.{u}} (f : Y ⟶ X)
    [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] (hY : IsNormalVariety k (f ≫ sX))
    (hf : IsBirationalMorphism f) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n := by
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hX.1
    haveI := hY.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf).symm.trans
      hn
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective hd hω
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hnY
  exact hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hσ0)

/-- On a proper birational model `f : Y ⟶ X`, with `K_Y + Γ = f^*(K_X + Δ)`, the discrepancy of a
prime divisor `P` of `Y` is `-coeff_P Γ`. -/
private theorem isDiscrepancy_mk_neg_coeff_polytopal [PerfectField k] [CompactSpace X]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hKΔ : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Δ)) {Y : Scheme.{u}}
    (f : Y ⟶ X) (hp : IsProper f) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Δ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    (hKY : (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n)
    (P : Mori.PrimeDivisor Y) :
    IsDiscrepancy sX n (divisorOfForm ω) Δ
      (ProperDivisorOver.mk ⟨Y, f, hY, hf, P⟩ hp).valuation (-Γ.coeff P) := by
  haveI := hp
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hK.topologicalKrullDim_eq) hω0
  have hKDY : IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ) := by
    obtain ⟨m', r', L', L'', hLc, -, hpb, heq⟩ := hΓ
    refine ⟨m', r', L'', fun j => (hpb j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [toRDivisor_eq_mapCoeffs]
  let ER : ProperDivisorOver k (f ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor k hY P, (inferInstance : IsProper (𝟙 Y))⟩
  have hER : ER.valuation = P.divisorialValuation := Valuation.ext fun φ => by
    change P.divisorialValuation (functionFieldMap (𝟙 Y) φ) = _
    rw [functionFieldMap_id_apply]
  have h1 := isDiscrepancy_divisorialValuation hY _ hσ0 hKY hKDY P
  rw [← hER] at h1
  have h2 := (isDiscrepancy_comap_functionFieldMap_iff hX hω0 hK hKΔ f hY hf hΓ hKY ER _).mpr h1
  have hv : ER.valuation.comap (functionFieldMap f) =
      (ProperDivisorOver.mk ⟨Y, f, hY, hf, P⟩ hp).valuation := by
    ext g
    change P.divisorialValuation (functionFieldMap (𝟙 Y) (functionFieldMap f g)) =
      P.divisorialValuation (functionFieldMap f g)
    rw [functionFieldMap_id_apply]
  rwa [hv] at h2

/-- The crepant coefficients of a log canonical pair are at most one. -/
private theorem coeff_le_one_of_isLogCanonical_polytopal [PerfectField k] [CompactSpace X]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0)
    {Δ : RDivisor X} (hlc : IsLogCanonical sX n (divisorOfForm ω) Δ) {Y : Scheme.{u}}
    (f : Y ⟶ X) (hp : IsProper f) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Δ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    (P : Mori.PrimeDivisor Y) : Γ.coeff P ≤ 1 := by
  haveI := hp
  obtain ⟨-, hK, hKΔ, hall⟩ := hlc
  have hKY := isCanonicalDivisor_divisorOfForm_pullback_polytopal hX hω0 hK f hY hf
  have h := isDiscrepancy_mk_neg_coeff_polytopal hX hω0 hK hKΔ f hp hY hf hΓ hKY P
  have := hall _ h.2.2.1 _ h
  linarith

/-- Log canonicity is tested on a log resolution by the crepant coefficients along the exceptional
prime divisors. -/
private theorem isLogCanonical_of_coeff_le_one_polytopal [PerfectField k] [CompactSpace X]
    {n : ℕ} {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hKΔ : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Δ)) {Y : Scheme.{u}}
    (f : Y ⟶ X) (hf : Flips.IsLogResolution sX Δ f) [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Δ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    (hle : ∀ P : Mori.PrimeDivisor Y, IsExceptionalPrimeDivisor sX f P → Γ.coeff P ≤ 1) :
    IsLogCanonical sX n (divisorOfForm ω) Δ := by
  obtain ⟨hlv, hYvar, hYsm, hfp, hfb, -⟩ := id hf
  have hX := hlv.isNormalVariety
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  haveI := hfp
  have hKY := isCanonicalDivisor_divisorOfForm_pullback_polytopal hX hω0 hK f hY hfb
  refine isLogCanonical_of_isLogResolution sX hK hKΔ f hf fun hY' hb hp E hE a ha => ?_
  have h := isDiscrepancy_mk_neg_coeff_polytopal hX hω0 hK hKΔ f hp hY hb hΓ hKY E
  have := IsDiscrepancy.eq ha h
  rw [this]
  linarith [hle E ⟨hY', hb, hp, hE⟩]

end Geometry

section Polyhedra

private theorem isRationalPolyhedron_univ_polytopal {r : ℕ} :
    MMP.IsRationalPolyhedron (Set.univ : Set (Fin r → ℝ)) :=
  ⟨∅, ∅, by ext x; simp⟩

/-- The set `{c₀ + ∑ tⱼ dⱼ}` with rational vectors `c₀, dⱼ` is a rational polyhedron. -/
private theorem isRationalPolyhedron_range_param_polytopal {r q : ℕ} (c₀ : Fin r → ℚ)
    (d : Fin q → Fin r → ℚ) :
    MMP.IsRationalPolyhedron (Set.range fun t : Fin q → ℝ =>
      (fun i => (c₀ i : ℝ)) + ∑ j, t j • fun i => (d j i : ℝ)) := by
  have h := MMP.IsRationalPolyhedron.image_mulVec_add
    (isRationalPolyhedron_univ_polytopal (r := q)) (Matrix.of fun i j => d j i) c₀
  rw [Set.image_univ] at h
  convert h using 2
  funext t i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  ring

private theorem isRationalPolyhedron_inter_forall_polytopal {r : ℕ} {N : Set (Fin r → ℝ)}
    (hN : MMP.IsRationalPolyhedron N) {ι : Type*} [Finite ι] (g : ι → (Fin r → ℚ) × ℚ) :
    MMP.IsRationalPolyhedron (N ∩ {x | ∀ i, 0 ≤ MMP.Fourfold.ratAffineForm (g i) x}) := by
  classical
  obtain ⟨E, I, rfl⟩ := hN
  refine ⟨E, I ∪ (Set.finite_range g).toFinset, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union, Set.Finite.mem_toFinset,
    Set.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, fun f hf => ?_⟩
    rcases hf with hf | ⟨i, rfl⟩
    · exact h2 f hf
    · exact h3 i
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun f hf => h2 f (Or.inl hf)⟩, fun i => h2 _ (Or.inr ⟨i, rfl⟩)⟩

private theorem ratAffineForm_single_polytopal {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    MMP.Fourfold.ratAffineForm ((Pi.single i (1 : ℚ) : Fin r → ℚ), (0 : ℚ)) x = x i := by
  unfold MMP.Fourfold.ratAffineForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

private theorem ratAffineForm_neg_single_polytopal {r : ℕ} (i : Fin r) (x : Fin r → ℝ) :
    MMP.Fourfold.ratAffineForm ((-Pi.single i (1 : ℚ) : Fin r → ℚ), (1 : ℚ)) x = 1 - x i := by
  unfold MMP.Fourfold.ratAffineForm
  rw [Finset.sum_eq_single i]
  · simp
    ring
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

private theorem ratAffineForm_neg_polytopal {r : ℕ} (a : Fin r → ℚ) (c : ℚ) (x : Fin r → ℝ) :
    MMP.Fourfold.ratAffineForm ((fun i => -a i), 1 - c) x = 1 - (∑ i, (a i : ℝ) * x i + c) := by
  simp [MMP.Fourfold.ratAffineForm, Finset.sum_neg_distrib, neg_mul]
  ring

private theorem isBounded_of_ratAffineForm_nonneg_polytopal {r : ℕ} {N : Set (Fin r → ℝ)}
    (hlo : ∀ x ∈ N, ∀ i, 0 ≤ MMP.Fourfold.ratAffineForm
      ((Pi.single i (1 : ℚ) : Fin r → ℚ), (0 : ℚ)) x)
    (hhi : ∀ x ∈ N, ∀ i, 0 ≤ MMP.Fourfold.ratAffineForm
      ((-Pi.single i (1 : ℚ) : Fin r → ℚ), (1 : ℚ)) x) : Bornology.IsBounded N := by
  refine (Metric.isBounded_Icc (0 : Fin r → ℝ) 1).subset fun x hx => ⟨fun i => ?_, fun i => ?_⟩
  · have := hlo x hx i
    rwa [ratAffineForm_single_polytopal] at this
  · have := hhi x hx i
    rw [ratAffineForm_neg_single_polytopal] at this
    change x i ≤ 1
    linarith

private theorem isRationalPolyhedron_and_isBounded_polytopal {r : ℕ} {T : Set (Fin r → ℝ)}
    (hT : MMP.IsRationalPolyhedron T) {ι : Type*} [Finite ι] (g : ι → (Fin r → ℚ) × ℚ)
    {N : Set (Fin r → ℝ)}
    (hN : N = ((T ∩ {x | ∀ i, 0 ≤ MMP.Fourfold.ratAffineForm
          ((Pi.single i (1 : ℚ) : Fin r → ℚ), (0 : ℚ)) x}) ∩
        {x | ∀ i, 0 ≤ MMP.Fourfold.ratAffineForm
          ((-Pi.single i (1 : ℚ) : Fin r → ℚ), (1 : ℚ)) x}) ∩
        {x | ∀ j, 0 ≤ MMP.Fourfold.ratAffineForm (g j) x}) :
    MMP.IsRationalPolyhedron N ∧ Bornology.IsBounded N := by
  subst hN
  have h₁ := isRationalPolyhedron_inter_forall_polytopal hT
    (fun i : Fin r => ((Pi.single i (1 : ℚ) : Fin r → ℚ), (0 : ℚ)))
  have h₂ := isRationalPolyhedron_inter_forall_polytopal h₁
    (fun i : Fin r => ((-Pi.single i (1 : ℚ) : Fin r → ℚ), (1 : ℚ)))
  refine ⟨isRationalPolyhedron_inter_forall_polytopal h₂ g, ?_⟩
  refine isBounded_of_ratAffineForm_nonneg_polytopal (fun x hx i => ?_) fun x hx i => ?_
  · exact hx.1.1.2 i
  · exact hx.1.2 i

private theorem isRationalPolytope_empty_polytopal {X : Scheme.{u}} :
    RDivisor.IsRationalPolytope (∅ : Set (RDivisor X)) := by
  refine ⟨0, fun a => a.elim0, fun a => a.elim0, by simp, ?_⟩
  rw [Set.image_empty]
  refine ⟨⟨∅, {((0 : Fin 0 → ℚ), (-1 : ℚ))}, ?_⟩, Bornology.isBounded_empty⟩
  ext x
  simp [MMP.Fourfold.ratAffineForm]

/-- A finite set of prime divisors is enumerated by `Fin r`. -/
private theorem exists_enum_polytopal {α : Type*} (S : Finset α) :
    ∃ (r : ℕ) (E : Fin r → α), Function.Injective E ∧ (∀ P, P ∈ S ↔ ∃ i, E i = P) ∧
      ∀ h : α → ℝ, ∑ P ∈ S, h P = ∑ i, h (E i) := by
  refine ⟨S.card, fun i => (S.equivFin.symm i).1, fun i j hij => ?_, fun P => ?_, fun h => ?_⟩
  · exact S.equivFin.symm.injective (Subtype.ext hij)
  · constructor
    · intro hP
      exact ⟨S.equivFin ⟨P, hP⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact (S.equivFin.symm i).2
  · rw [← Finset.sum_coe_sort S h]
    exact (Fintype.sum_equiv S.equivFin.symm (fun i => h (S.equivFin.symm i).1)
      (fun s => h s.1) fun i => rfl).symm

end Polyhedra

section Main

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k))
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

private theorem toRDivisor_apply_polytopal {Y : Scheme.{u}} (D : QDivisor Y)
    (P : Mori.PrimeDivisor Y) : (QDivisor.toRDivisor D : RDivisor Y) P = (D P : ℝ) := rfl

/-- A member of `𝓛(V)` lies in `V`. -/
private theorem mem_of_mem_logCanonicalBoundaries_zero {n : ℕ} {K : Divisor X}
    {V : Set (RDivisor X)} {Δ : RDivisor X} (h : Δ ∈ logCanonicalBoundaries sX n K 0 V) :
    Δ ∈ V ∧ Δ.IsEffective := by
  obtain ⟨hmem, -, -⟩ := h
  obtain ⟨B, ⟨hBV, hBe⟩, hB⟩ := Set.mem_vadd_set.mp hmem
  rw [zero_vadd] at hB
  subst hB
  exact ⟨hBV, hBe⟩

/-- The divisors in a rational affine subspace are supported on a finite set of prime divisors,
enumerated by `Fin r`. -/
private theorem exists_enum_of_isRationalAffineSubspace_polytopal {V : Set (RDivisor X)}
    (hV : RDivisor.IsRationalAffineSubspace V) :
    ∃ (S : Finset (Mori.PrimeDivisor X)) (r : ℕ) (E : Fin r → Mori.PrimeDivisor X),
      Function.Injective E ∧ (∀ P, P ∈ S ↔ ∃ i, E i = P) ∧
        (∀ h : Mori.PrimeDivisor X → ℝ, ∑ P ∈ S, h P = ∑ i, h (E i)) ∧
        ∀ B ∈ V, ∀ P, P ∉ S → B.coeff P = 0 := by
  classical
  obtain ⟨p, D₀, D, hVeq⟩ := id hV
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Mori.PrimeDivisor X),
      S = D₀.support ∪ Finset.univ.biUnion (fun i => (D i).support) := ⟨_, rfl⟩
  have hVS : ∀ B ∈ V, ∀ P, P ∉ S → B.coeff P = 0 := by
    intro B hB P hP
    rw [hVeq] at hB
    obtain ⟨t, rfl⟩ := hB
    have h0 : D₀ P = 0 := by
      by_contra h
      exact hP (hSdef ▸ Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr h))
    have hi : ∀ i, D i P = 0 := fun i => by
      by_contra h
      exact hP (hSdef ▸ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr h⟩))
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, toRDivisor_apply_polytopal,
      h0, hi]
  obtain ⟨r, E, hEinj, hES, hsumS⟩ := exists_enum_polytopal S
  exact ⟨S, r, E, hEinj, hES, hsumS, hVS⟩

/-- Every finite set of prime divisors is the support of a boundary. -/
private theorem exists_isBoundary_support_eq_polytopal (S : Finset (Mori.PrimeDivisor X)) :
    ∃ G : RDivisor X, IsBoundary G ∧ ∀ P, P ∈ G.support ↔ P ∈ S := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : RDivisor X, G = ∑ P ∈ S, Finsupp.single P (1 : ℝ) := ⟨_, rfl⟩
  have hGapply : ∀ P, G P = if P ∈ S then 1 else 0 := by
    intro P
    rw [hG]
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  refine ⟨G, fun P => ?_, fun P => ?_⟩
  · change 0 ≤ G P ∧ G P ≤ 1
    rw [hGapply]
    split_ifs <;> norm_num
  · rw [Finsupp.mem_support_iff, hGapply]
    split_ifs with hP <;> simp [hP]

/-- On a log resolution `f`, a member of `𝓛(V)` satisfies the affine inequality bounding the
crepant coefficient of every prime divisor `F` of `Y`. -/
private theorem ratAffineForm_nonneg_of_mem_logCanonicalBoundaries_polytopal {n : ℕ}
    {ω : RationalPluriForms sX n 1} (hX : IsNormalVariety k sX) (hω0 : ω ≠ 0)
    {V C : Set (RDivisor X)}
    (hmemC : ∀ B, B ∈ C ↔ B ∈ V ∧
      IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + B))
    {S : Finset (Mori.PrimeDivisor X)} {r : ℕ} {E : Fin r → Mori.PrimeDivisor X}
    (hsumS : ∀ h : Mori.PrimeDivisor X → ℝ, ∑ P ∈ S, h P = ∑ i, h (E i))
    {Y : Scheme.{u}} (f : Y ⟶ X) (hp : IsProper f) [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (a : Mori.PrimeDivisor Y → Mori.PrimeDivisor X → ℚ) (c₀ : Mori.PrimeDivisor Y → ℚ)
    (hac : ∀ G, ∀ Γ ∈ C, ∀ G' : RDivisor Y,
      IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Γ) G' →
        (G' - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω))).coeff G =
          ∑ P ∈ S, (a G P : ℝ) * Γ.coeff P + c₀ G)
    {B : RDivisor X} (hB : B ∈ logCanonicalBoundaries sX n (divisorOfForm ω) 0 V)
    (F : Mori.PrimeDivisor Y) :
    0 ≤ MMP.Fourfold.ratAffineForm ((fun i => -(a F (E i))), 1 - c₀ F)
      (fun i => B.coeff (E i)) := by
  haveI := hp
  obtain ⟨hBV, -⟩ := mem_of_mem_logCanonicalBoundaries_zero sX hB
  obtain ⟨-, -, hlcB⟩ := id hB
  obtain ⟨-, -, hKB, -⟩ := id hlcB
  have hBC : B ∈ C := (hmemC B).2 ⟨hBV, hKB⟩
  obtain ⟨G', hG'⟩ := (existsUnique_isRCartierPullback f hKB).exists
  have hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) +
        (G' - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)))) := by
    rwa [add_sub_cancel]
  have hle := coeff_le_one_of_isLogCanonical_polytopal hX hω0 hlcB f hp hY hf hΓ F
  have hform := hac F B hBC G' hG'
  rw [hsumS (fun P => (a F P : ℝ) * B.coeff P)] at hform
  rw [ratAffineForm_neg_polytopal]
  linarith

/-- Log canonicity of a boundary `B` is tested by the affine inequalities on the crepant
coefficients along the exceptional prime divisors of a log resolution of `(X, B)`. -/
private theorem isLogCanonical_of_ratAffineForm_nonneg_polytopal {n : ℕ}
    {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {B : RDivisor X} {C : Set (RDivisor X)}
    (hKB : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + B))
    {Y : Scheme.{u}} {f : Y ⟶ X} (hresB : Flips.IsLogResolution sX B f)
    {S : Finset (Mori.PrimeDivisor X)} {r : ℕ} {E : Fin r → Mori.PrimeDivisor X}
    (hsumS : ∀ h : Mori.PrimeDivisor X → ℝ, ∑ P ∈ S, h P = ∑ i, h (E i))
    (hp : IsProper f) [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (a : Mori.PrimeDivisor Y → Mori.PrimeDivisor X → ℚ) (c₀ : Mori.PrimeDivisor Y → ℚ)
    (hac : ∀ G, ∀ Γ ∈ C, ∀ G' : RDivisor Y,
      IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Γ) G' →
        (G' - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω))).coeff G =
          ∑ P ∈ S, (a G P : ℝ) * Γ.coeff P + c₀ G)
    (hBC : B ∈ C)
    (hex : ∀ P : Mori.PrimeDivisor Y, IsExceptionalPrimeDivisor sX f P →
      0 ≤ MMP.Fourfold.ratAffineForm ((fun i => -(a P (E i))), 1 - c₀ P)
        (fun i => B.coeff (E i))) :
    IsLogCanonical sX n (divisorOfForm ω) B := by
  haveI := hp
  obtain ⟨G', hG'⟩ := (existsUnique_isRCartierPullback f hKB).exists
  have hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) +
        (G' - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)))) := by
    rwa [add_sub_cancel]
  refine isLogCanonical_of_coeff_le_one_polytopal hω0 hK hKB f hresB hΓ fun P hPex => ?_
  have hform := hac P B hBC G' hG'
  rw [hsumS (fun P' => (a P P' : ℝ) * B.coeff P')] at hform
  have h := hex P hPex
  rw [ratAffineForm_neg_polytopal] at h
  rw [hform]
  linarith

/-- If `𝓛(V)` has a member, then it is a rational polytope. -/
private theorem isRationalPolytope_logCanonicalBoundaries_zero_of_mem (n : ℕ) (K : Divisor X)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V) {Δ₀ : RDivisor X}
    (hΔ₀ : Δ₀ ∈ logCanonicalBoundaries sX n K 0 V) :
    RDivisor.IsRationalPolytope (logCanonicalBoundaries sX n K 0 V) := by
  classical
  obtain ⟨hΔ₀V, -⟩ := mem_of_mem_logCanonicalBoundaries_zero sX hΔ₀
  obtain ⟨-, -, hlc₀⟩ := hΔ₀
  obtain ⟨hlv₀, hK, hKΔ₀, -⟩ := hlc₀
  have hX : IsNormalVariety k sX := hlv₀.isNormalVariety
  obtain ⟨ω, hω0, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : K = divisorOfForm ω := Finsupp.ext fun P => (hωK P).symm
  subst hKω
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨S, r, E, hEinj, hES, hsumS, hVS⟩ := exists_enum_of_isRationalAffineSubspace_polytopal hV
  obtain ⟨C, hCdef⟩ : ∃ C : Set (RDivisor X), C = {B ∈ V |
      IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + B)} := ⟨_, rfl⟩
  have hmemC : ∀ B, B ∈ C ↔ B ∈ V ∧
      IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + B) := fun B => by
    rw [hCdef]
    rfl
  have hCrat : RDivisor.IsRationalAffineSubspace C := by
    rcases RDivisor.IsRationalAffineSubspace.eq_empty_or_isRationalAffineSubspace_sep hX hK hV with
      h | h
    · exfalso
      have : Δ₀ ∈ ({B ∈ V | IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + B)} :
          Set (RDivisor X)) := ⟨hΔ₀V, hKΔ₀⟩
      rw [h] at this
      exact this
    · rw [hCdef]
      exact h
  obtain ⟨q, E₀, Ej, hCeq⟩ := id hCrat
  have hCS : ∀ Γ ∈ C, Γ.support ⊆ S := by
    intro Γ hΓ P hP
    by_contra hPS
    have := hVS Γ ((hmemC Γ).1 hΓ).1 P hPS
    rw [DivisorWithCoeffs.coeff_apply] at this
    exact (Finsupp.mem_support_iff.mp hP) this
  obtain ⟨G₀, hG₀b, hG₀S⟩ := exists_isBoundary_support_eq_polytopal S
  obtain ⟨Y, f, hres, -⟩ := exists_isLogResolution_isProjectiveMorphism sX hX G₀ hG₀b
  obtain ⟨-, hYvar, hYsm, hfp, hfb, -⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : CompactSpace Y := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant f := hfb.isDominant
  have hY : IsNormalVariety k (f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨Ex, -, -, hEx, -⟩ := discrepancy_formula hX Δ₀ ω hω0 hK hKΔ₀ f hY hfb
  have hforms : ∀ G : Mori.PrimeDivisor Y, ∃ (a : Mori.PrimeDivisor X → ℚ) (c₀ : ℚ),
      ∀ Γ ∈ C, ∀ G' : RDivisor Y,
        IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Γ) G' →
          (G' - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω))).coeff G =
            ∑ P ∈ S, (a P : ℝ) * Γ.coeff P + c₀ :=
    fun G => RDivisor.IsRationalAffineSubspace.exists_rat_coeff_isRCartierPullback_sub_eq
      hCrat hCS (divisorOfForm ω) (fun Γ hΓ => ((hmemC Γ).1 hΓ).2) f
      (divisorOfForm (pullbackRationalPluriForms sX f ω)) G
  choose a c₀ hac using hforms
  obtain ⟨N, hNdef⟩ : ∃ N : Set (Fin r → ℝ), N =
      (((fun D : RDivisor X => fun i => D.coeff (E i)) '' C ∩
        {x | ∀ i, 0 ≤ MMP.Fourfold.ratAffineForm
          ((Pi.single i (1 : ℚ) : Fin r → ℚ), (0 : ℚ)) x}) ∩
        {x | ∀ i, 0 ≤ MMP.Fourfold.ratAffineForm
          ((-Pi.single i (1 : ℚ) : Fin r → ℚ), (1 : ℚ)) x}) ∩
        {x | ∀ F : Ex, 0 ≤ MMP.Fourfold.ratAffineForm
          ((fun i => -(a F.1 (E i))), 1 - c₀ F.1) x} := ⟨_, rfl⟩
  have hcC : (fun D : RDivisor X => fun i => D.coeff (E i)) '' C =
      Set.range fun t : Fin q → ℝ => (fun i => ((E₀ (E i) : ℚ) : ℝ)) +
        ∑ j, t j • fun i => ((Ej j (E i) : ℚ) : ℝ) := by
    rw [hCeq, ← Set.range_comp]
    congr 1
    funext t i
    simp [Function.comp, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply,
      toRDivisor_apply_polytopal]
  obtain ⟨hNpoly, hNbdd⟩ := isRationalPolyhedron_and_isBounded_polytopal
    (by rw [hcC]; exact isRationalPolyhedron_range_param_polytopal _ _)
    (fun F : Ex => ((fun i => -(a F.1 (E i))), 1 - c₀ F.1)) hNdef
  have hkey : (fun D : RDivisor X => fun i => D.coeff (E i)) ''
      logCanonicalBoundaries sX n (divisorOfForm ω) 0 V = N := by
    rw [hNdef]
    ext x
    constructor
    · rintro ⟨B, hB, rfl⟩
      obtain ⟨hBV, -⟩ := mem_of_mem_logCanonicalBoundaries_zero sX hB
      obtain ⟨-, -, hlcB⟩ := id hB
      obtain ⟨hlvB, -, hKB, -⟩ := hlcB
      have hBC : B ∈ C := (hmemC B).2 ⟨hBV, hKB⟩
      refine ⟨⟨⟨⟨B, hBC, rfl⟩, fun i => ?_⟩, fun i => ?_⟩, fun F => ?_⟩
      · rw [ratAffineForm_single_polytopal]
        exact (hlvB.isBoundary (E i)).1
      · rw [ratAffineForm_neg_single_polytopal]
        linarith [(hlvB.isBoundary (E i)).2]
      · exact ratAffineForm_nonneg_of_mem_logCanonicalBoundaries_polytopal sX hX hω0 hmemC hsumS
          f hfp hY hfb a c₀ hac hB F.1
    · rintro ⟨⟨⟨⟨B, hBC, rfl⟩, hlo⟩, hhi⟩, hex⟩
      obtain ⟨hBV, hKB⟩ := (hmemC B).1 hBC
      have hB01 : ∀ P, 0 ≤ B.coeff P ∧ B.coeff P ≤ 1 := by
        intro P
        by_cases hP : P ∈ S
        · obtain ⟨i, rfl⟩ := (hES P).1 hP
          have h1 := hlo i
          have h2 := hhi i
          rw [ratAffineForm_single_polytopal] at h1
          rw [ratAffineForm_neg_single_polytopal] at h2
          exact ⟨h1, by linarith⟩
        · rw [hVS B hBV P hP]
          exact ⟨le_refl _, zero_le_one⟩
      have hBb : IsBoundary B := hB01
      have hBe : B.IsEffective :=
        DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (hB01 P).1
      have hresB := isLogResolution_of_support_subset_polytopal hX hn hBb
        (fun P hP => (hG₀S P).2 (hCS B hBC hP)) hres
      have hlc := isLogCanonical_of_ratAffineForm_nonneg_polytopal sX hω0 hK hKB hresB hsumS
        hfp a c₀ hac hBC fun P hPex => hex ⟨P, (hEx P).2 hPex⟩
      exact ⟨B, ⟨Set.mem_vadd_set.2 ⟨B, ⟨hBV, hBe⟩, by rw [zero_vadd]⟩,
        ⟨hX, hBe, n, divisorOfForm ω, hK, hKB⟩, hlc⟩, rfl⟩
  refine ⟨r, E, hEinj, fun D hD P hP => ?_, ?_⟩
  · obtain ⟨hDV, -⟩ := mem_of_mem_logCanonicalBoundaries_zero sX hD
    exact (hES P).1 (Classical.byContradiction fun hPS => hP (hVS D hDV P hPS))
  · rw [hkey]
    exact ⟨hNpoly, hNbdd⟩

end Main

/-- Let `X` be a variety over a field of characteristic zero, `K` a divisor of `X` and `V` a
rational affine subspace of the `ℝ`-divisors on `X`. Then the set `𝓛(V)` of effective `B ∈ V`
with `(X, B)` a log canonical pair (for the canonical divisor `K` of dimension `n`) is a rational
polytope, possibly empty. -/
@[mmp "lem_bcv_polytopal"]
public theorem isRationalPolytope_logCanonicalBoundaries_zero {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (n : ℕ) (K : Divisor X) {V : Set (RDivisor X)}
    (hV : RDivisor.IsRationalAffineSubspace V) :
    RDivisor.IsRationalPolytope (logCanonicalBoundaries sX n K 0 V) := by
  rcases Set.eq_empty_or_nonempty (logCanonicalBoundaries sX n K 0 V) with h | ⟨Δ₀, hΔ₀⟩
  · rw [h]
    exact isRationalPolytope_empty_polytopal
  · exact isRationalPolytope_logCanonicalBoundaries_zero_of_mem sX n K hV hΔ₀

end MMP.BCHM
