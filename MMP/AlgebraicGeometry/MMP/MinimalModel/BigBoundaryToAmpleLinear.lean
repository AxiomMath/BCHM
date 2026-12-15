module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.LogResolutionTriple
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleDivisor
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedBaseLocus
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamilyExists
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleLc
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleNonKltCentres
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.SegmentNonKltCentres
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.NonKltCentresStrata
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedDecomposition
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.AugmentedDecompositionRational
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Divisor.LinearlyTrivialOver
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback

/-!
# Changing a big boundary into an ample one

Let `π : X ⟶ U` be a morphism of projective complex varieties, `V` a finite-dimensional affine
subspace of the space of Weil `ℝ`-divisors on `X`, `A ≥ 0` an `ℝ`-divisor big over `U`, and
`Δ_1, …, Δ_k ∈ 𝓛_A(V)` such that the augmented base locus `𝐁₊(A/U)` contains no non-klt centre of
`(X, Δ)` for any `Δ` in the convex hull of the `Δ_i`. Then, for any finite family of triples on
`X`, there are a general ample `ℚ`-divisor `A'` over `U` with respect to the triples, a
finite-dimensional affine subspace `V'` and an `ℝ`-divisor `T ∼_{ℝ,U} 0` (with `T ∼_{ℚ,U} 0` if `A`
is a `ℚ`-divisor) such that for every `Δ` in the convex hull, `Δ + T ∈ 𝓛_{A'}(V')` and every
non-klt centre of `(X, Δ + T)` is a non-klt centre of `(X, Δ)`.

## Main results

* `BCHM.exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries`: a big boundary `A` can be
  replaced by a general ample `ℚ`-divisor `A'` as above.
* `BCHM.exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries_and_neg_le`: the same
  statement, with moreover `-A ≤ T`.
* `BCHM.finite_isNonKltCentre`: finitely many lc pairs have finitely many non-klt centres.
* `BCHM.exists_logResolutionTriple`: a triple whose reduced divisor has a prescribed support.
* `BCHM.IsGeneralAmpleFamily.nonneg`, `BCHM.IsGeneralAmpleFamily.coeff_eq_zero`: the members of a
  general family of ample `ℚ`-divisors are effective and vanish along the reduced divisors of the
  triples.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`; `X` and `U` are projective varieties, `X` and `U`
normal, and `π` is a morphism over `ℂ`. The sets `𝓛_A(V)` are `BCHM.logCanonicalBoundaries`,
computed with a canonical divisor `K` of `X` of dimension `n`; membership of a `Δ_i` already forces
`K` to be canonical. A triple is a `BCHM.LogResolutionTriple`. The finite family `Δ_1, …, Δ_k` is
indexed by a finite type `ι`, and the finite set of triples by a finite type `J`. An affine
subspace is an `AffineSubspace ℝ (RDivisor X)` with finite-dimensional direction. A non-klt centre
is a subset of `X`, and "`𝐁₊(A/U)` contains no non-klt centre" says that no `Z` with
`BCHM.IsNonKltCentre sX Δ Z` is a subset of `𝐁₊(A/U)`. That `A` is a `ℚ`-divisor means that it is
the image of a `ℚ`-divisor under `Mori.QDivisor.toRDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*, Lemma 3.7.3][BCHM]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips
open scoped WithZero

section Geometry

variable {k : Type} [Field k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX]

/-- A prime divisor `E` of `Y` that is not exceptional over `X` is the strict transform of a prime
divisor `Q` of `X`. -/
private theorem exists_strict_transform (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{0}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ IsExceptionalPrimeDivisor sX f E) :
    ∃ Q : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor (Mori.RationalMap.IsBirational.inverse hf) Q =
        some E ∧ ∀ {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R X),
          birationalInverseTransform f hf D E = D Q := by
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
  have hQ := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP
  refine ⟨P, hQ, fun {R} _ D => ?_⟩
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hQ
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D

/-- At a non-exceptional prime divisor `P` of `Y`, the coefficient of the crepant pull-back `Γ`
of `Θ` is the coefficient of the strict transform of `Θ`. -/
private theorem coeff_crepant_eq_birationalInverseTransform [PerfectField k] [CompactSpace X]
    (hX : IsNormalVariety k sX) {n : ℕ} {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n) {Θ : RDivisor X}
    (hKΘ : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Θ)) {Y : Scheme.{0}}
    (f : Y ⟶ X) [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f] {Γ : RDivisor Y}
    (hΓ : IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Θ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f ω)) + Γ))
    {P : Mori.PrimeDivisor Y} (hP : ¬ IsExceptionalPrimeDivisor sX f P) :
    Γ.coeff P = (birationalInverseTransform f hf Θ).coeff P := by
  classical
  obtain ⟨Ex, aE, GP', hEx, hGP', -, hform⟩ := discrepancy_formula hX Θ ω hω0 hK hKΘ f hY hf
  have hGG := IsRCartierPullback.eq f hGP' hΓ
  have hPEx : P ∉ Ex := fun h => hP ((hEx P).mp h)
  have hsum0 : (∑ E ∈ Ex, Finsupp.single E (aE E)) P = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun E hE => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hPEx hE
  have h := DFunLike.congr_fun hform P
  simp only [Finsupp.add_apply, hsum0, add_zero, hGG] at h
  change Γ P = (birationalInverseTransform f hf Θ) P
  change ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) +
    (birationalInverseTransform f hf Θ) P =
    ((divisorOfForm (pullbackRationalPluriForms sX f ω)) P : ℝ) + Γ P at h
  linarith

end Geometry

section Centres

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

open Helpers_lem_bcv_add_divisor_avoiding_centres_same in
/-- **Finitely many non-klt centres.** The non-klt centres of finitely many lc pairs `(X, Δ i)`
form a finite set. -/
public theorem finite_isNonKltCentre (hX : IsNormalVariety ℂ sX) {n : ℕ} {K : Divisor X}
    {ι : Type*} [Finite ι] (Δ : ι → RDivisor X) (hlc : ∀ i, IsLogCanonical sX n K (Δ i)) :
    {Z : Set X | ∃ i, IsNonKltCentre sX (Δ i) Z}.Finite := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · convert Set.finite_empty
    ext Z
    simp
  haveI := Fintype.ofFinite ι
  obtain ⟨-, hK, -, -⟩ := hlc i₀
  obtain ⟨ω, hω0, hωK⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hKω : K = divisorOfForm ω := Finsupp.ext fun P => (hωK P).symm
  subst hKω
  have hn := hK.topologicalKrullDim_eq
  let S : Finset (Mori.PrimeDivisor X) := Finset.univ.biUnion fun i => (Δ i).support
  let G₀ : RDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℝ)
  have hG₀ : ∀ P, G₀ P = if P ∈ S then 1 else 0 := by
    intro P
    simp only [G₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
  have hG₀b : IsBoundary G₀ := fun P => by
    change 0 ≤ G₀ P ∧ G₀ P ≤ 1
    rw [hG₀]
    split_ifs <;> norm_num
  obtain ⟨Y, f, ⟨-, hYvar, hYsm, hfp, hf, Sg, -, hSgiff, hSgsnc⟩, -⟩ :=
    exists_isLogResolution_isProjectiveMorphism sX hX G₀ hG₀b
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : CompactSpace Y := hYvar.toQuasiCompact.compactSpace_of_compactSpace
  haveI : IsDominant f := hf.isDominant
  have hY : IsNormalVariety ℂ (f ≫ sX) := ⟨hYvar, inferInstance⟩
  have hKΘ : ∀ i, IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + Δ i) :=
    fun i => (hlc i).2.2.1
  choose G hG using fun i => (existsUnique_isRCartierPullback f (hKΘ i)).exists
  obtain ⟨hKY, hpush⟩ :=
    isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq hX hω0 hK f hY hf
  set KY := divisorOfForm (pullbackRationalPluriForms sX f ω)
  let Γ : ι → RDivisor Y := fun i => G i - Divisor.toRDivisor KY
  have hΓ : ∀ i, IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm ω) + Δ i)
      (Divisor.toRDivisor KY + Γ i) := fun i => by
    simpa only [Γ, add_sub_cancel] using hG i
  have hΓsupp : ∀ i E, (Γ i).coeff E ≠ 0 → E ∈ Sg.support := by
    intro i E hE
    have h1 : Sg.coeff E = 1 := by
      refine (hSgiff E).mpr ?_
      by_cases hex : IsExceptionalPrimeDivisor sX f E
      · exact Or.inr hex
      · left
        obtain ⟨Q, -, hQ⟩ := exists_strict_transform hX hn f hY hf hex
        rw [coeff_crepant_eq_birationalInverseTransform hX hω0 hK (hKΘ i) f hY hf (hΓ i)
          hex] at hE
        have hE' : Δ i Q ≠ 0 := by
          simpa only [DivisorWithCoeffs.coeff_apply, hQ] using hE
        have hQS : Q ∈ S := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i,
          Finsupp.mem_support_iff.2 hE'⟩
        simp only [DivisorWithCoeffs.coeff_apply, hQ, hG₀, hQS, if_true]
        exact one_ne_zero
    rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, h1]
    exact one_ne_zero
  have hfin : (⋃ J ∈ Sg.support.powerset, {T : Set Y | Maximal
      (fun T' : Set Y => IsIrreducible T' ∧ T' ⊆ ⋂ P ∈ J, (P.support : Set Y)) T}).Finite := by
    haveI : IsNoetherian Y := ⟨⟩
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun J _ => ?_
    refine MMP.Intersection.finite_setOf_maximal_isIrreducible_subset
      (isClosed_biInter fun P _ => ?_)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isClosed_closure
  refine (hfin.image (fun T => f '' T)).subset ?_
  rintro Z ⟨i, hZ⟩
  obtain ⟨J, -, hJS, T, hT, hTZ, -⟩ :=
    IsNonKltCentre.exists_maximal_isIrreducible_subset_iInter_image_eq (hlc i) f hf hY.1 hYsm hKY
      hpush (hΓ i) hSgsnc (hΓsupp i) hZ
  exact ⟨T, Set.mem_iUnion₂.2 ⟨J, Finset.mem_powerset.2 hJS, hT⟩, hTZ⟩

/-- **A triple for a prescribed finite set of prime divisors.** A projective log resolution of the
reduced divisor `G = ∑_{P ∈ S} P` gives a triple `(f, Σ, G)` whose reduced divisor has support
exactly `S`. -/
public theorem exists_logResolutionTriple (hX : IsNormalVariety ℂ sX)
    (S : Finset (Mori.PrimeDivisor X)) :
    ∃ τ : LogResolutionTriple sX, ∀ P, τ.G.coeff P ≠ 0 ↔ P ∈ S := by
  classical
  let G : Divisor X := ∑ P ∈ S, Finsupp.single P (1 : ℤ)
  have hG : ∀ P, G.coeff P = if P ∈ S then 1 else 0 := fun P => by
    change (∑ E ∈ S, Finsupp.single E (1 : ℤ)) P = _
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  have hGb : IsBoundary (Divisor.toRDivisor G) := fun P => by
    rw [Divisor.coeff_toRDivisor, hG]
    split_ifs <;> norm_num
  obtain ⟨Y, f, hres, -⟩ := exists_isLogResolution_isProjectiveMorphism sX hX _ hGb
  obtain ⟨-, hYvar, hYsm, hfp, hf, Sg, -, hSgiff, hSgsnc⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  have hY : IsNormalVariety ℂ (f ≫ sX) := ⟨hYvar, inferInstance⟩
  refine ⟨⟨Y, f, Sg, G, fun P => by rw [hG]; split_ifs <;> simp, hres, hSgsnc,
    fun P hP => (hSgiff P).mpr (Or.inr hP), fun hf' P hP => (hSgiff P).mpr ?_⟩,
    fun P => by rw [hG]; split_ifs with h <;> simp [h]⟩
  by_cases hex : IsExceptionalPrimeDivisor sX f P
  · exact Or.inr hex
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast_of_isIntegral sX
  obtain ⟨Q, -, hQ⟩ := exists_strict_transform hX hn f hY hf' hex
  have h1 : (birationalInverseTransform f hf' G).coeff P = G.coeff Q := hQ G
  have h2 : (birationalInverseTransform f hf' (Divisor.toRDivisor G)).coeff P =
      (Divisor.toRDivisor G).coeff Q := hQ _
  rw [h1] at hP
  rw [h2, Divisor.coeff_toRDivisor]
  exact Or.inl (by exact_mod_cast hP)

/-- **A boundary supported in `G` has the log resolution of a triple for `G`.** -/
private theorem isLogResolution_of_triple (hX : IsNormalVariety ℂ sX) (τ : LogResolutionTriple sX)
    {Θ : RDivisor X} (hΘb : IsBoundary Θ) (hΘG : ∀ P, Θ.coeff P ≠ 0 → τ.G.coeff P ≠ 0) :
    MMP.Flips.IsLogResolution sX Θ τ.f := by
  classical
  obtain ⟨-, hYvar, hYsm, hfp, hfb, G0, -⟩ := τ.isLogResolution
  haveI := hfp
  haveI : IsNormal τ.Y :=
    isNormal_of_isRegular τ.Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral τ.Y := hYvar.toIsIntegral
  have hY : IsNormalVariety ℂ (τ.f ≫ sX) := ⟨hYvar, inferInstance⟩
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast_of_isIntegral sX
  let cond : Mori.PrimeDivisor τ.Y → Prop := fun P =>
    (birationalInverseTransform τ.f hfb Θ).coeff P ≠ 0 ∨ IsExceptionalPrimeDivisor sX τ.f P
  have hcond : ∀ P, cond P → τ.sigma.coeff P ≠ 0 := by
    intro P hP
    have : τ.sigma.coeff P = 1 := by
      by_cases hex : IsExceptionalPrimeDivisor sX τ.f P
      · exact τ.coeff_sigma_eq_one_of_isExceptional P hex
      · have hP' := hP.resolve_right hex
        obtain ⟨Q, -, hQ⟩ := exists_strict_transform hX hn τ.f hY hfb hex
        apply τ.coeff_sigma_eq_one_of_birationalInverseTransform hfb P
        have h1 : ((birationalInverseTransform τ.f hfb) Θ).coeff P = Θ.coeff Q := hQ Θ
        have h2 : ((birationalInverseTransform τ.f hfb) τ.G).coeff P = τ.G.coeff Q := hQ _
        rw [h2]
        rw [h1] at hP'
        exact hΘG Q hP'
    rw [this]
    exact one_ne_zero
  let G'' : Divisor τ.Y := Finsupp.onFinset τ.sigma.support
    (fun P => if cond P then 1 else 0) (fun P hP => by
      by_cases h : cond P
      · exact Finsupp.mem_support_iff.2 (by rw [← DivisorWithCoeffs.coeff_apply]; exact hcond P h)
      · simp [h] at hP)
  have hG''c : ∀ P, G''.coeff P = if cond P then 1 else 0 := fun P => by
    rw [DivisorWithCoeffs.coeff_apply]
    simp [G'', Finsupp.onFinset_apply]
  have h01 : ∀ P, G''.coeff P = 0 ∨ G''.coeff P = 1 := fun P => by
    rw [hG''c]
    split_ifs <;> simp
  refine ⟨⟨hX, hΘb⟩, hYvar, hYsm, hfp, hfb, G'', h01, fun P => ?_,
    IsSNCDivisor.of_support_subset' τ.isSNCDivisor_sigma h01 Finsupp.support_onFinset_subset⟩
  rw [hG''c]
  by_cases h : cond P
  · rw [if_pos h]; exact iff_of_true rfl h
  · rw [if_neg h]; exact iff_of_false (by decide) h

/-- **The sign of a multiplicity.** Let `A ≥ 0` and `D` be `ℝ`-divisors with `D - A` `ℝ`-Cartier,
and `E` a divisor over `X` whose centre has its generic point outside `Supp D`. Then the
multiplicity of `D - A` along `E` is `≤ 0`. -/
private theorem multiplicity_sub_nonpos {A D : RDivisor X} (hA : 0 ≤ A) {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor X} {F : Valuation X.functionField ℤᵐ⁰} {E : ProperDivisorOver ℂ sX}
    {μ : ℝ} (h : IsMultiplicityAlong sX (D - A) r L F E μ)
    (hx : E.f E.E.genericPoint ∉ (D.supp : Set X)) : μ ≤ 0 := by
  classical
  obtain ⟨-, -, -, hLc, hsum, L', hpb, rfl⟩ := h
  haveI := E.isIntegral
  haveI := E.isLocallyNoetherian
  haveI := E.isNormal
  haveI := E.isDominant
  haveI : IsProper E.f := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  have hP : IsRCartierPullback E.f (A - D) (∑ j, (-r j) • Divisor.toRDivisor (L' j)) := by
    refine ⟨m, fun j => -r j, L, L', hLc, ?_, hpb, rfl⟩
    rw [← neg_sub, hsum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [neg_smul]
  let O : X.Opens := ⟨(D.supp : Set X)ᶜ, D.supp.isClosed.isOpen_compl⟩
  have hO := IsRCartierPullback.coeff_nonneg_of_preimage hP (O := O)
    (fun P hP => by
      obtain ⟨x, hxP, hxO⟩ := hP
      have hD0 : D.coeff P = 0 := by
        by_contra hne
        exact hxO (DivisorWithCoeffs.support_subset_supp hne hxP)
      rw [DivisorWithCoeffs.coeff_sub, hD0, sub_zero]
      exact hA P) E.E ⟨E.E.genericPoint, ?_, hx⟩
  · rw [MMP.Fourfold.coeff_sum_smul_toRDivisor] at hO
    have : ∑ j, -r j * ((L' j).coeff E.E : ℝ) = -∑ j, r j * ((L' j).coeff E.E : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl

/-- A prime divisor with coefficient `1` in a log canonical boundary `Δ` is a non-klt centre, so
it is not contained in `Supp D` when `Supp D` contains no non-klt centre of `(X, Δ)`. -/
private theorem coeff_eq_zero_of_coeff_eq_one {n : ℕ} {K : Divisor X} (hX : IsNormalVariety ℂ sX)
    {Δ D : RDivisor X} (hΔ : IsLogCanonical sX n K Δ)
    (hW : ∀ W : Set X, IsNonKltCentre sX Δ W → ¬ W ⊆ (D.supp : Set X))
    {P : Mori.PrimeDivisor X} (hP : Δ.coeff P = 1) : D.coeff P = 0 := by
  by_contra hne
  obtain ⟨hlv, hK, hKΔ, -⟩ := hΔ
  let DP : MMP.Flips.ProperDivisorOver ℂ sX :=
    ⟨DivisorOver.ofPrimeDivisor ℂ hX P, (inferInstance : IsProper (𝟙 X))⟩
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hX hK hKΔ DP
  have hval : DP.valuation = P.divisorialValuation := Valuation.ext fun φ => by
    change P.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
    rw [functionFieldMap_id_apply]
  have ha' : a = -1 := by
    have := IsDiscrepancy.eq_neg_coeff (hval ▸ ha)
    rw [this, hP]
  have hlog : IsLogDiscrepancy sX n K Δ DP.valuation (1 + a) := ⟨a, ha, rfl⟩
  have hNK : IsNonKltCentre sX Δ (DP.center : Set X) :=
    ⟨⟨hX, fun Q => (hlv.isBoundary Q).1, n, K, hK, hKΔ⟩, DP, n, K, _, rfl, hlog,
      by rw [ha']; norm_num⟩
  refine hW _ hNK
    ((Helpers_lem_bcv_add_divisor_avoiding_centres.center_subset_iff_mem D.supp.isClosed DP).mpr ?_)
  exact DivisorWithCoeffs.support_subset_supp hne (by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl)

/-- **A small multiple of `D - A` keeps the convex hull log canonical.** Let `Δ i = A + B i` be log
canonical boundaries with `A ≥ 0` and `D ≥ 0` an `ℝ`-divisor with `D - A` `ℝ`-Cartier, whose
support contains no non-klt centre of any `(X, Δ i)`, and let `τ` be a triple whose divisor `G`
contains the supports of `A`, `D` and the `Δ i`. Then for all small `t ≥ 0`, `Θ + t (D - A)` is log
canonical for every `Θ` in the convex hull of the `Δ i`. -/
private theorem exists_pos_forall_isLogCanonical_add_smul_sub (hX : IsNormalVariety ℂ sX) {n : ℕ}
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {ι : Type*} [Fintype ι] [Nonempty ι]
    (Δ : ι → RDivisor X) (hlc : ∀ i, IsLogCanonical sX n K (Δ i)) {A D : RDivisor X}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hAΔ : ∀ i, A ≤ Δ i) (hDA : IsCartierCombination (D - A))
    (τ : LogResolutionTriple sX)
    (hτ : ∀ P, (A.coeff P ≠ 0 ∨ D.coeff P ≠ 0 ∨ ∃ i, (Δ i).coeff P ≠ 0) → τ.G.coeff P ≠ 0)
    (hbad : ∀ i, ∀ Z : Set X, IsNonKltCentre sX (Δ i) Z → ¬ Z ⊆ (D.supp : Set X)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ Θ ∈ convexHull ℝ (Set.range Δ), ∀ t ∈ Set.Icc (0 : ℝ) t₀,
      IsLogCanonical sX n K (Θ + t • (D - A)) := by
  classical
  have hKΔ : ∀ i, IsCartierCombination (Divisor.toRDivisor K + Δ i) := fun i => (hlc i).2.2.1
  obtain ⟨-, hYvar, hYsm, hfp, hfb, G0, -⟩ := τ.isLogResolution
  haveI := hfp
  haveI : IsNormal τ.Y :=
    isNormal_of_isRegular τ.Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral τ.Y := hYvar.toIsIntegral
  have hY : IsNormalVariety ℂ (τ.f ≫ sX) := ⟨hYvar, inferInstance⟩
  let Eo : Mori.PrimeDivisor τ.Y → MMP.Flips.ProperDivisorOver ℂ sX := fun E =>
    MMP.Flips.ProperDivisorOver.mk ⟨τ.Y, τ.f, hY, hfb, E⟩ hfp
  choose a μ ha hμ hform using fun E =>
    (Eo E).exists_isDiscrepancy_sum_smul_add_smul hX hK Δ hKΔ hDA
  have F1 : ∀ E i, -1 ≤ a E i := fun E i =>
    (hlc i).2.2.2 _ (Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' (Eo E))
      _ (ha E i)
  have F2 : ∀ E i, a E i = -1 → μ E ≤ 0 := by
    intro E i h
    have hNK : IsNonKltCentre sX (Δ i) (Eo E).center :=
      ⟨⟨hX, fun Q => ((hlc i).1.isBoundary Q).1, n, K, hK, hKΔ i⟩, Eo E, n, K, 1 + a E i, rfl,
        ⟨a E i, ha E i, rfl⟩, by rw [h]; norm_num⟩
    have hx : (Eo E).f (Eo E).E.genericPoint ∉ (D.supp : Set X) := fun hx =>
      hbad i _ hNK
        ((Helpers_lem_bcv_add_divisor_avoiding_centres.center_subset_iff_mem D.supp.isClosed
          (Eo E)).mpr hx)
    obtain ⟨m, r, L, hh⟩ := hμ E
    exact multiplicity_sub_nonpos hA hh hx
  have F3 : ∀ P i, (Δ i).coeff P = 1 → (D - A).coeff P ≤ 0 := by
    intro P i hP
    rw [DivisorWithCoeffs.coeff_sub, coeff_eq_zero_of_coeff_eq_one hX (hlc i) (hbad i) hP,
      zero_sub, neg_nonpos]
    exact hA P
  obtain ⟨t₁, ht₁, h₁⟩ := exists_pos_forall_mul_le
    (fun x : ι × {E // E ∈ τ.sigma.support} => a x.2.1 x.1 + 1) (fun x => μ x.2.1)
    (fun x => by linarith [F1 x.2.1 x.1]) (fun x hx => F2 x.2.1 x.1 (by linarith))
  obtain ⟨t₂, ht₂, h₂⟩ := exists_pos_forall_mul_le
    (fun x : ι × {P // P ∈ τ.G.support} => 1 - (Δ x.1).coeff x.2.1) (fun x => (D - A).coeff x.2.1)
    (fun x => sub_nonneg.2 ((hlc x.1).1.isBoundary x.2.1).2)
    (fun x hx => F3 x.2.1 x.1 (by linarith))
  refine ⟨min (min t₁ t₂) 1, lt_min (lt_min ht₁ ht₂) one_pos, min_le_right _ _, ?_⟩
  intro Θ hΘ t ht
  obtain ⟨w, hw0, hw1, rfl⟩ := exists_weights_of_mem_convexHull_range Δ hΘ
  have ht1 : t ≤ t₁ := ht.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ t₂ := ht.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t ≤ 1 := ht.2.trans (min_le_right _ _)
  have hcoeff : ∀ P, (∑ i, w i • Δ i + t • (D - A)).coeff P =
      ∑ i, w i * (Δ i).coeff P + t * (D.coeff P - A.coeff P) := by
    intro P
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_sub, Pi.sub_apply]
  have hsupp : ∀ P, (∑ i, w i • Δ i + t • (D - A)).coeff P ≠ 0 → τ.G.coeff P ≠ 0 := by
    intro P hP
    by_contra hG
    apply hP
    have h1 : A.coeff P = 0 := by by_contra h; exact hτ P (Or.inl h) hG
    have h2 : D.coeff P = 0 := by by_contra h; exact hτ P (Or.inr (Or.inl h)) hG
    have h3 : ∀ i, (Δ i).coeff P = 0 := fun i => by
      by_contra h; exact hτ P (Or.inr (Or.inr ⟨i, h⟩)) hG
    rw [hcoeff, h1, h2]
    simp [h3]
  have hbd : IsBoundary (∑ i, w i • Δ i + t • (D - A)) := by
    intro P
    rw [hcoeff]
    have hAP : ∀ i, A.coeff P ≤ (Δ i).coeff P := fun i => hAΔ i P
    have hAP' : A.coeff P ≤ ∑ i, w i * (Δ i).coeff P := by
      calc A.coeff P = ∑ i, w i * A.coeff P := by rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAP i) (hw0 i)
    have hDP : 0 ≤ D.coeff P := hD P
    have hAP0 : 0 ≤ A.coeff P := hA P
    refine ⟨by nlinarith [ht.1], ?_⟩
    by_cases hG : τ.G.coeff P = 0
    · have h1 : A.coeff P = 0 := by by_contra h; exact hτ P (Or.inl h) hG
      have h2 : D.coeff P = 0 := by by_contra h; exact hτ P (Or.inr (Or.inl h)) hG
      have h3 : ∀ i, (Δ i).coeff P = 0 := fun i => by
        by_contra h; exact hτ P (Or.inr (Or.inr ⟨i, h⟩)) hG
      rw [h1, h2]
      simp [h3]
    · have hPG : P ∈ τ.G.support := Finsupp.mem_support_iff.2 hG
      have hle : ∀ i, (Δ i).coeff P + t * (D - A).coeff P ≤ 1 := fun i => by
        have := h₂ (i, ⟨P, hPG⟩) t ⟨ht.1, ht2⟩
        simp only at this
        linarith
      calc ∑ i, w i * (Δ i).coeff P + t * (D.coeff P - A.coeff P)
          = ∑ i, w i * ((Δ i).coeff P + t * (D - A).coeff P) := by
            rw [DivisorWithCoeffs.coeff_sub]
            simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ i, w i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw0 i)
        _ = 1 := by rw [← Finset.sum_mul, hw1, one_mul]
  have hKΘ : IsCartierCombination
      (Divisor.toRDivisor K + (∑ i, w i • Δ i + t • (D - A))) := by
    have e : Divisor.toRDivisor K + (∑ i, w i • Δ i + t • (D - A)) =
        ∑ i, w i • (Divisor.toRDivisor K + Δ i) + t • (D - A) := by
      simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul]
      abel
    rw [e]
    exact (Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule X).add_mem
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hKΔ i))
      (Submodule.smul_mem _ _ hDA)
  refine isLogCanonical_of_isLogResolution sX hK hKΘ τ.f
    (isLogResolution_of_triple hX τ hbd hsupp) ?_
  intro hY' hb hp E hex b hb'
  have hE : E ∈ τ.sigma.support := Finsupp.mem_support_iff.2 (by
    rw [← DivisorWithCoeffs.coeff_apply, τ.coeff_sigma_eq_one_of_isExceptional E ⟨hY', hb, hp, hex⟩]
    exact one_ne_zero)
  rw [hform E w t hw1 b hb']
  have hi : ∀ i, -1 ≤ a E i - t * μ E := fun i => by
    have := h₁ (i, ⟨E, hE⟩) t ⟨ht.1, ht1⟩
    simp only at this
    linarith
  calc (-1 : ℝ) = ∑ i, w i * (-1) := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ ∑ i, w i * (a E i - t * μ E) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hi i) (hw0 i)
    _ = ∑ i, w i * a E i - t * μ E := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]

end Centres

namespace IsGeneralAmpleFamily

variable {k : Type u} [Field k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X] {π : X ⟶ U} {J : Type*} {𝔗 : J → LogResolutionTriple sX}
  {ι : Type*} [Fintype ι] {A : ι → QDivisor X}

/-- The members `A i = (1 / k_i) H_i` of a general family of ample `ℚ`-divisors are effective. -/
public theorem nonneg (h : IsGeneralAmpleFamily sX π 𝔗 A) (i : ι) : 0 ≤ A i := by
  obtain ⟨n, H, -, heff, -, hAH, -⟩ := h
  intro P
  have h0 : 0 ≤ (H i).coeff P := DivisorWithCoeffs.isEffective_iff_nonneg.1 (heff i) P
  show (0 : ℚ) ≤ (A i).coeff P
  rw [hAH i]
  simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, smul_eq_mul]
  positivity

/-- A member of a general family of ample `ℚ`-divisors has coefficient `0` along every component
of the reduced divisor `G_j` of each triple. -/
public theorem coeff_eq_zero (h : IsGeneralAmpleFamily sX π 𝔗 A) (i : ι) (j : J)
    {P : Mori.PrimeDivisor X} (hP : (𝔗 j).G.coeff P ≠ 0) : (A i).coeff P = 0 := by
  obtain ⟨n, H, -, -, -, hAH, hj⟩ := h
  have hH : (H i).coeff P = 0 := by_contra fun hH => hP ((hj j).1 i P hH)
  rw [hAH i]
  simp [hH]

end IsGeneralAmpleFamily

/-- A general ample `ℚ`-divisor with respect to a family of triples, scaled by `1/m`, is a general
ample `ℚ`-divisor with respect to any subfamily. -/
private theorem isGeneralAmpleDivisor_smul_restrict {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {π : X ⟶ U} {J : Type*}
    (T : Option J → LogResolutionTriple sX) {C : QDivisor X}
    (hC : IsGeneralAmpleFamily sX π T (fun _ : Unit => C)) {m : ℕ} (hm : 1 ≤ m) :
    IsGeneralAmpleDivisor sX π (fun j => T (some j)) (((m : ℚ)⁻¹) • C) := by
  obtain ⟨n, H, h2, heff, hamp, hAH, hj⟩ := hC
  refine ⟨fun _ => m * n (), fun _ => H (), fun _ => ?_, heff, hamp, fun _ => ?_,
    fun j => hj (some j)⟩
  · calc 2 ≤ n () := h2 ()
      _ = 1 * n () := (one_mul _).symm
      _ ≤ m * n () := Nat.mul_le_mul_right _ hm
  · have h := hAH ()
    simp only at h
    show ((m : ℚ)⁻¹) • C = (((m * n () : ℕ) : ℚ))⁻¹ • Divisor.toQDivisor (H ())
    rw [h, smul_smul]
    push_cast
    rw [mul_inv]

/-- **Changing a big boundary into an ample one, with a bound on `T`.** The conclusion of
`exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries` holds with moreover `-A ≤ T`; in
particular `T` is effective along every prime divisor that is not a component of `A`. -/
public theorem exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries_and_neg_le
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} (V : AffineSubspace ℝ (RDivisor X)) [FiniteDimensional ℝ V.direction]
    {A : RDivisor X} (hA : 0 ≤ A) (hAbig : A.IsBigOver π)
    {ι : Type*} [Finite ι] (Δ : ι → RDivisor X)
    (hΔ : ∀ i, Δ i ∈ logCanonicalBoundaries sX n K A (V : Set (RDivisor X)))
    (hZ : ∀ Θ ∈ convexHull ℝ (Set.range Δ), ∀ Z : Set X, IsNonKltCentre sX Θ Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    {J : Type*} [Finite J] (𝔗 : J → LogResolutionTriple sX) :
    ∃ (A' : QDivisor X) (V' : AffineSubspace ℝ (RDivisor X)) (T : RDivisor X),
      IsGeneralAmpleDivisor sX π 𝔗 A' ∧ FiniteDimensional ℝ V'.direction ∧
      T.RLinearlyEquivalentOver π 0 ∧
      ((∃ A₀ : QDivisor X, QDivisor.toRDivisor A₀ = A) → T.QLinearlyEquivalentOver π 0) ∧
      -A ≤ T ∧ ∀ Θ ∈ convexHull ℝ (Set.range Δ),
        Θ + T ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A') (V' : Set (RDivisor X)) ∧
        ∀ Z : Set X, IsNonKltCentre sX (Θ + T) Z → IsNonKltCentre sX Θ Z := by
  classical
  haveI := Fintype.ofFinite ι
  have hXv : MMP.Mori.IsVariety ℂ sX := hX.toIsVariety
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hUq : MMP.Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hlc : ∀ i, IsLogCanonical sX n K (Δ i) := fun i => (hΔ i).2.2
  have hΔ' : ∀ i, ∃ B : RDivisor X, B ∈ (V : Set (RDivisor X)) ∧ 0 ≤ B ∧ Δ i = A + B := by
    intro i
    obtain ⟨B, ⟨hBV, hBe⟩, hB⟩ := Set.mem_vadd_set.1 (hΔ i).1
    exact ⟨B, hBV, DivisorWithCoeffs.isEffective_iff_nonneg.1 hBe, by rw [← hB, vadd_eq_add]⟩
  choose B hBV hB0 hΔB using hΔ'
  have hAΔ : ∀ i, A ≤ Δ i := fun i => by
    rw [hΔB i]
    exact le_add_of_nonneg_right (hB0 i)
  have h𝔷fin : {Z : Set X | ∃ i, IsNonKltCentre sX (Δ i) Z}.Finite :=
    finite_isNonKltCentre hXn Δ hlc
  haveI : Finite {Z : Set X | ∃ i, IsNonKltCentre sX (Δ i) Z} := h𝔷fin.to_subtype
  have hZ' : ∀ z : {Z : Set X | ∃ i, IsNonKltCentre sX (Δ i) Z},
      ¬ z.1 ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X) := by
    rintro ⟨Z, i, hZi⟩
    exact hZ (Δ i) (subset_convexHull ℝ _ (Set.mem_range_self i)) Z hZi
  have hdec : ∃ C₀ : QDivisor X, C₀.IsQCartier ∧ IsRelativelyAmple π (QDivisor.toRDivisor C₀) ∧
      ∃ D : RDivisor X, 0 ≤ D ∧
        (∀ z : {Z : Set X | ∃ i, IsNonKltCentre sX (Δ i) Z}, ¬ z.1 ⊆ (D.supp : Set X)) ∧
        A.RLinearlyEquivalentOver π (QDivisor.toRDivisor C₀ + D) ∧
        ((∃ A₀ : QDivisor X, QDivisor.toRDivisor A₀ = A) →
          A.QLinearlyEquivalentOver π (QDivisor.toRDivisor C₀ + D)) := by
    by_cases hrat : ∃ A₀ : QDivisor X, QDivisor.toRDivisor A₀ = A
    · obtain ⟨A₀, rfl⟩ := hrat
      obtain ⟨C₀, hCc, hCa, D, hD0, hlin, hav⟩ :=
        RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp_of_qDivisor
          hXv hUq hπ hAbig hZ'
      refine ⟨C₀, hCc, hCa, QDivisor.toRDivisor D, fun P => Rat.cast_nonneg.2 (hD0 P), ?_,
        hlin.rLinearlyEquivalentOver, fun _ => hlin⟩
      intro z
      rw [QDivisor.supp_toRDivisor]
      exact hav z
    · obtain ⟨C₀, hCc, hCa, D, hD0, hlin, hav⟩ :=
        RDivisor.IsBigOver.exists_isRelativelyAmple_add_nonneg_not_subset_supp hXv hUq hπ hAbig hZ'
      exact ⟨C₀, hCc, hCa, D, hD0, hav, hlin, fun h => absurd h hrat⟩
  obtain ⟨C₀, hC₀c, hC₀a, D, hD0, hDav, hlin, hlinQ⟩ := hdec
  have hDbad : ∀ i, ∀ Z : Set X, IsNonKltCentre sX (Δ i) Z → ¬ Z ⊆ (D.supp : Set X) :=
    fun i Z hZi => hDav ⟨Z, i, hZi⟩
  have hCart : IsCartierCombination (D - A) := by
    have h1 : D - A = -(A - (QDivisor.toRDivisor C₀ + D)) - QDivisor.toRDivisor C₀ := by abel
    rw [h1]
    exact (Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule X).sub_mem
      ((Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule X).neg_mem
        hlin.isCartierCombination_sub)
      hC₀a.isCartierCombination
  let S : Finset (Mori.PrimeDivisor X) :=
    (Finset.univ.biUnion fun i => (Δ i).support) ∪ D.support ∪ A.support
  obtain ⟨τ₀, hτ₀⟩ := exists_logResolutionTriple hXn S
  have hτ : ∀ P, (A.coeff P ≠ 0 ∨ D.coeff P ≠ 0 ∨ ∃ i, (Δ i).coeff P ≠ 0) →
      τ₀.G.coeff P ≠ 0 := by
    intro P h
    rw [hτ₀ P]
    rcases h with h | h | ⟨i, h⟩
    · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.2 h⟩))
  let 𝔗' : Option J → LogResolutionTriple sX := fun o => o.elim τ₀ 𝔗
  obtain ⟨Cf, hgen, hCf⟩ := exists_isGeneralAmpleFamily_qLinearlyEquivalentOver hX hU hπ 𝔗'
    (ι := Unit) (fun _ => C₀) (fun _ => hC₀c) (fun _ => hC₀a)
  obtain ⟨t₀, ht₀, ht₀1, hlcall⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ Θ ∈ convexHull ℝ (Set.range Δ), ∀ t ∈ Set.Icc (0 : ℝ) t₀,
        IsLogCanonical sX n K (Θ + t • (D - A)) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · refine ⟨1, one_pos, le_rfl, fun Θ hΘ => ?_⟩
      rw [Set.range_eq_empty, convexHull_empty] at hΘ
      exact absurd hΘ (Set.notMem_empty _)
    · haveI := hι
      obtain ⟨i₀⟩ := hι
      exact exists_pos_forall_isLogCanonical_add_smul_sub hXn (hlc i₀).2.1 Δ hlc hA hD0 hAΔ hCart
        τ₀ hτ hDbad
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / t₀)
  have hm2 : 2 < (m : ℝ) := by
    have : 2 ≤ 2 / t₀ := by rw [le_div_iff₀ ht₀]; nlinarith
    linarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hmpos : (0 : ℝ) < m := by linarith
  have hδt : 2 * (m : ℝ)⁻¹ ≤ t₀ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hmpos]
    have := (div_lt_iff₀ ht₀).1 hm
    linarith
  have hδ0 : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.2 hmpos.le
  have hδ1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set δ : ℝ := (m : ℝ)⁻¹ with hδdef
  let A' : QDivisor X := ((m : ℚ)⁻¹) • Cf ()
  have hA'R : QDivisor.toRDivisor A' = δ • QDivisor.toRDivisor (Cf ()) := by
    refine Finsupp.ext fun P => ?_
    change ((((m : ℚ)⁻¹ • Cf ()) P : ℚ) : ℝ) = δ * (((Cf ()) P : ℚ) : ℝ)
    simp [hδdef]
  let T : RDivisor X := δ • (QDivisor.toRDivisor (Cf ()) + D - A)
  let c : RDivisor X := (1 - δ) • A + δ • D
  let V' : AffineSubspace ℝ (RDivisor X) :=
    V.map (AffineEquiv.constVAdd ℝ (RDivisor X) c).toAffineMap
  haveI hV'fin : FiniteDimensional ℝ V'.direction := by
    rw [AffineSubspace.map_direction]
    infer_instance
  have hrel : QDivisor.toRDivisor (Cf ()) + D - A =
      (QDivisor.toRDivisor (Cf ()) - QDivisor.toRDivisor C₀) -
        (A - (QDivisor.toRDivisor C₀ + D)) := by abel
  have hTR : T.RLinearlyEquivalentOver π 0 := by
    refine RDivisor.mem_rLinearlyTrivialOver_iff.1
      ((RDivisor.rLinearlyTrivialOver π).smul_mem δ ?_)
    rw [hrel]
    exact (RDivisor.rLinearlyTrivialOver π).sub_mem (hCf ()).rLinearlyEquivalentOver hlin
  have hTQ : (∃ A₀ : QDivisor X, QDivisor.toRDivisor A₀ = A) → T.QLinearlyEquivalentOver π 0 := by
    intro h
    refine RDivisor.mem_qLinearlyTrivialOver_iff.1 ?_
    have hx : QDivisor.toRDivisor (Cf ()) + D - A ∈ RDivisor.qLinearlyTrivialOver π := by
      rw [hrel]
      exact (RDivisor.qLinearlyTrivialOver π).sub_mem (hCf ()) (hlinQ h)
    have := (RDivisor.qLinearlyTrivialOver π).smul_mem ((m : ℚ)⁻¹) hx
    convert this using 1
    rw [← Rat.cast_smul_eq_qsmul ℝ]
    push_cast
    rfl
  have hTA : -A ≤ T := by
    have hC : 0 ≤ QDivisor.toRDivisor (Cf ()) := fun P => Rat.cast_nonneg.2 (hgen.nonneg () P)
    have e : T + A = δ • (QDivisor.toRDivisor (Cf ()) + D) + (1 - δ) • A := by
      simp only [T]
      module
    rw [neg_le_iff_add_nonneg, e]
    exact add_nonneg (smul_nonneg hδ0 (add_nonneg hC hD0)) (smul_nonneg (by linarith) hA)
  refine ⟨A', V', T, isGeneralAmpleDivisor_smul_restrict 𝔗' hgen hm1, hV'fin, hTR, hTQ, hTA, ?_⟩
  intro Θ hΘ
  obtain ⟨w, hw0, hw1, rfl⟩ := exists_weights_of_mem_convexHull_range Δ hΘ
  haveI : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hw1
  have hdecomp : ∑ i, w i • Δ i = A + ∑ i, w i • B i := by
    simp only [hΔB, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw1, one_smul]
  have hBΘV : ∑ i, w i • B i ∈ (V : Set (RDivisor X)) :=
    V.convex.sum_mem (fun i _ => hw0 i) hw1 (fun i _ => hBV i)
  have hBΘ0 : 0 ≤ ∑ i, w i • B i := Finset.sum_nonneg fun i _ => smul_nonneg (hw0 i) (hB0 i)
  have hlc0 : IsLogCanonical sX n K (∑ i, w i • Δ i) := by
    simpa using hlcall _ hΘ 0 ⟨le_rfl, ht₀.le⟩
  have hlc1 : IsLogCanonical sX n K (∑ i, w i • Δ i + δ • (D - A)) :=
    hlcall _ hΘ δ ⟨hδ0, by linarith⟩
  have hlc2 : IsLogCanonical sX n K (∑ i, w i • Δ i + (2 * δ) • (D - A)) :=
    hlcall _ hΘ (2 * δ) ⟨by positivity, hδt⟩
  have hsupp : ∀ P, (∑ i, w i • Δ i + δ • (D - A)).coeff P ≠ 0 → (𝔗' none).G.coeff P ≠ 0 := by
    intro P hP
    show τ₀.G.coeff P ≠ 0
    by_contra hG
    apply hP
    have h1 : A.coeff P = 0 := by by_contra h; exact hτ P (Or.inl h) hG
    have h2 : D.coeff P = 0 := by by_contra h; exact hτ P (Or.inr (Or.inl h)) hG
    have h3 : ∀ i, (Δ i).coeff P = 0 := fun i => by
      by_contra h; exact hτ P (Or.inr (Or.inr ⟨i, h⟩)) hG
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.coe_add, Pi.add_apply,
      Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_sub,
      Pi.sub_apply] at h1 h2 h3 ⊢
    simp [h1, h2, h3]
  have hlcfull := IsGeneralAmpleFamily.isLogCanonical_add_sum_smul hgen hlc1 none hsupp
    (s := fun _ : Unit => δ) (fun _ => hδ0) (fun _ => hδ1)
  have hfull : ∑ i, w i • Δ i + T =
      (∑ i, w i • Δ i + δ • (D - A)) + ∑ i : Unit, δ • QDivisor.toRDivisor (Cf i) := by
    simp only [T, Fintype.sum_unique]
    show _ = _ + δ • QDivisor.toRDivisor (Cf ())
    module
  have hlcT : IsLogCanonical sX n K (∑ i, w i • Δ i + T) := by
    rw [hfull]
    exact hlcfull
  refine ⟨⟨?_, ?_, hlcT⟩, ?_⟩
  · refine Set.mem_vadd_set.2 ⟨c + ∑ i, w i • B i, ⟨?_, ?_⟩, ?_⟩
    · exact AffineSubspace.mem_map.2 ⟨∑ i, w i • B i, hBΘV, by simp [c, vadd_eq_add, add_assoc]⟩
    · refine DivisorWithCoeffs.isEffective_iff_nonneg.2 ?_
      exact add_nonneg (add_nonneg (smul_nonneg (by linarith) hA) (smul_nonneg hδ0 hD0)) hBΘ0
    · rw [vadd_eq_add, hA'R, hdecomp]
      simp only [T, c]
      module
  · exact ⟨hlcT.1.isNormalVariety, fun E => (hlcT.1.isBoundary E).1, n, K, hlcT.2.1, hlcT.2.2.1⟩
  · intro Z hZ'
    rw [hfull] at hZ'
    have h1 := (IsGeneralAmpleFamily.isNonKltCentre_add_sum_smul_iff hgen hlc1 none hsupp
      (s := fun _ : Unit => δ) (fun _ => ⟨hδ0, hδ1⟩) Z).1 hZ'
    have e : (1 - (1 / 2 : ℝ)) • (∑ i, w i • Δ i + (2 * δ) • (D - A)) +
        (1 / 2 : ℝ) • (∑ i, w i • Δ i) = ∑ i, w i • Δ i + δ • (D - A) := by module
    refine IsNonKltCentre.of_smul_add_smul hlc2 hlc0 (t := 1 / 2) (by norm_num) (by norm_num)
      (W := Z) ?_
    rw [e]
    exact h1

/-- **Changing a big boundary into an ample one** (BCHM, Lemma 3.7.3). Let `π : X ⟶ U` be a
morphism over `ℂ` of projective complex varieties, `V` a finite-dimensional affine subspace of
`ℝ`-divisors on `X`, `A ≥ 0` an `ℝ`-divisor big over `U`, and `Δ_i ∈ 𝓛_A(V)` (`i ∈ ι`, finite)
such that no non-klt centre of `(X, Δ)` lies in `𝐁₊(A/U)` for `Δ` in the convex hull of the
`Δ_i`. Then for every finite family `𝔗` of triples on `X` there are a general ample `ℚ`-divisor
`A'` over `U` with respect to `𝔗`, a finite-dimensional affine subspace `V'` and an `ℝ`-divisor
`T ∼_{ℝ,U} 0`, with `T ∼_{ℚ,U} 0` if `A` is a `ℚ`-divisor, such that for every `Δ` in the convex
hull, `Δ + T ∈ 𝓛_{A'}(V')` and every non-klt centre of `(X, Δ + T)` is one of `(X, Δ)`.
`exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries_and_neg_le` adds `-A ≤ T`. -/
@[mmp "lem_bcv_linear_ample"]
public theorem exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} (V : AffineSubspace ℝ (RDivisor X)) [FiniteDimensional ℝ V.direction]
    {A : RDivisor X} (hA : 0 ≤ A) (hAbig : A.IsBigOver π)
    {ι : Type*} [Finite ι] (Δ : ι → RDivisor X)
    (hΔ : ∀ i, Δ i ∈ logCanonicalBoundaries sX n K A (V : Set (RDivisor X)))
    (hZ : ∀ Θ ∈ convexHull ℝ (Set.range Δ), ∀ Z : Set X, IsNonKltCentre sX Θ Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver π A : Set X))
    {J : Type*} [Finite J] (𝔗 : J → LogResolutionTriple sX) :
    ∃ (A' : QDivisor X) (V' : AffineSubspace ℝ (RDivisor X)) (T : RDivisor X),
      IsGeneralAmpleDivisor sX π 𝔗 A' ∧ FiniteDimensional ℝ V'.direction ∧
      T.RLinearlyEquivalentOver π 0 ∧
      ((∃ A₀ : QDivisor X, QDivisor.toRDivisor A₀ = A) → T.QLinearlyEquivalentOver π 0) ∧
      ∀ Θ ∈ convexHull ℝ (Set.range Δ),
        Θ + T ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A') (V' : Set (RDivisor X)) ∧
        ∀ Z : Set X, IsNonKltCentre sX (Θ + T) Z → IsNonKltCentre sX Θ Z := by
  obtain ⟨A', V', T, hA', hV', hTR, hTQ, -, h⟩ :=
    exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries_and_neg_le hX hU hπ V hA hAbig Δ
      hΔ hZ 𝔗
  exact ⟨A', V', T, hA', hV', hTR, hTQ, h⟩

end MMP.BCHM
