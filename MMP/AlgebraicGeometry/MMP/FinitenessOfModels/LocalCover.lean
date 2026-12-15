module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.KltPolytopeDatum
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LogTerminalModelCover
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.TrivialAdjointCoverProperty
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.Analysis.Convex.Polyhedron.AffineDimension
public import MMP.Analysis.Convex.Polyhedron.Vertices
public import MMP.Analysis.Convex.Polyhedron.ConvexHull
public import MMP.Analysis.Convex.Polyhedron.AffineImage
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LogTerminalModelExistence
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.LogDiscrepancyIncreaseOpen
public import MMP.AlgebraicGeometry.Singularities.Pair.KltOpenNeighbourhood
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinear
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelIntermediateBase
public import MMP.AlgebraicGeometry.MMP.MinimalModel.ContractionCompLogTerminalModel
public import MMP.AlgebraicGeometry.MMP.Contraction.SemiampleContraction
public import MMP.AlgebraicGeometry.MMP.BasepointFree.NefAdjointBigBoundarySemiample
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelNumericalEquivalence
public import MMP.AlgebraicGeometry.Singularities.Dlt.KltDlt
public import MMP.AlgebraicGeometry.Positivity.Big.PseffIntermediateBase
public import MMP.AlgebraicGeometry.Positivity.Big.PseffLinearEquivalence
public import MMP.AlgebraicGeometry.Positivity.Big.PseffPushforward
public import MMP.AlgebraicGeometry.Positivity.Ample.IntermediateBase
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPrimeDivisor
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NegativeOfLogDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Positivity.PseudoEffectiveDominant
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleDivisor
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamily
public import MMP.AlgebraicGeometry.Positivity.NumericallyTrivialNef
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections

/-!
# Covering a klt polytope by log terminal models near a point

Let `n, d ≥ 0`, and suppose that `ExistenceOfLogTerminalModels n` and `Nonvanishing n` hold and
that the covering property `TrivialAdjointCoverProperty n d` for polytopes through a trivial
adjoint divisor holds. Let `(π, A, V, 𝒞)` be a klt polytope datum of dimension `n` with
`dim 𝒞 ≤ d`, and `Δ₀ ∈ 𝒞` with `K_X + Δ₀` pseudo-effective over `U`. Then there are `ε > 0` and
a finite family of birational maps over `U` which covers `{Δ ∈ 𝒞 : ‖Δ - Δ₀‖ < ε}` by log terminal
models over `U`.

The proof takes a log terminal model `φ : X ⤏ Y` of `K_X + Δ₀`, pushes a small rational polytope
around `Δ₀` forward to `Y`, replaces its boundaries by klt boundaries containing a general ample
divisor, passes to the ample model `h : Y ⟶ Z` of `K_Y + φ_* Δ₀`, over which the adjoint divisor
at the push-forward of `Δ₀` is trivial, applies `TrivialAdjointCoverProperty n d` over `Z`, and
finally lifts the log terminal models over `Z` to log terminal models over `U` of the original
pairs on `X`.

## Main results

* `ExistenceOfLogTerminalModels.exists_pos_coversByLogTerminalModels`: the local covering
  statement above.

## Implementation notes

The setting is that of `TrivialAdjointCoverProperty`: varieties over `ℂ` in `Scheme.{0}`, with
structure morphisms to `Spec ℂ`. The distance `‖Δ - Δ₀‖` is the maximum of the absolute values of
the coefficients of `Δ - Δ₀`; as `Δ - Δ₀` has finite support, `‖Δ - Δ₀‖ < ε` is written
`|Δ P - Δ₀ P| < ε` for every prime divisor `P`. All elements of `𝒞` are supported on one finite
set of prime divisors, on which all norms are equivalent, so this only changes `ε`.

The members `πY i : Y i ⟶ U` of the family are morphisms over `ℂ`, `πY i ≫ sU = sY i`, as in the
conclusion of `TrivialAdjointCoverProperty`.

The covering of the polytope pushed forward to `Y` is proved first, in the case where the adjoint
divisor at the base point is nef and the base point is big; the family on `X` is the composite of
the log terminal model of `K_X + Δ₀` with that family, restricted to the members which are log
terminal models of some boundary in the neighbourhood.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 7.1
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

private theorem ratAffineForm_single {r : ℕ} (i : Fin r) (c d : ℚ) (x : Fin r → ℝ) :
    Fourfold.ratAffineForm ((Pi.single i c : Fin r → ℚ), d) x = (c : ℝ) * x i + d := by
  classical
  simp only [Fourfold.ratAffineForm, Pi.single_apply, apply_ite Rat.cast, Rat.cast_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem isRationalPolytope_inter_box {r : ℕ} {S : Set (Fin r → ℝ)}
    (hS : MMP.IsRationalPolytope S) (a b : Fin r → ℚ) :
    MMP.IsRationalPolytope (S ∩ {x | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ b i}) := by
  classical
  obtain ⟨⟨E, I, hSEI⟩, hb⟩ := hS
  refine ⟨⟨E, I ∪ (Finset.univ.image fun i : Fin r =>
    ((Pi.single i (1 : ℚ) : Fin r → ℚ), -a i)) ∪
    (Finset.univ.image fun i : Fin r => ((Pi.single i (-1 : ℚ) : Fin r → ℚ), b i)), ?_⟩,
    hb.subset Set.inter_subset_left⟩
  rw [hSEI]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    rintro f ((hf | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact h2 f hf
    · have := (h3 i).1
      rw [ratAffineForm_single]
      push_cast
      linarith
    · have := (h3 i).2
      rw [ratAffineForm_single]
      push_cast
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun f hf => h2 f (Or.inl (Or.inl hf))⟩, fun i => ⟨?_, ?_⟩⟩
    · have := h2 _ (Or.inl (Or.inr ⟨i, rfl⟩))
      rw [ratAffineForm_single] at this
      push_cast at this
      linarith
    · have := h2 _ (Or.inr ⟨i, rfl⟩)
      rw [ratAffineForm_single] at this
      push_cast at this
      linarith

/-- Intersecting a rational polytope of divisors with a rational box in the coordinates of the
distinguished prime divisors. -/
private theorem isRationalPolytope_inter_box_divisor {X : Scheme.{0}} {C : Set (RDivisor X)}
    {r : ℕ} {E : Fin r → Mori.PrimeDivisor X} (hEinj : Function.Injective E)
    (hsupp : ∀ D ∈ C, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (hP : MMP.IsRationalPolytope ((fun D : RDivisor X => fun i => D.coeff (E i)) '' C))
    (a b : Fin r → ℚ) :
    RDivisor.IsRationalPolytope
      {D | D ∈ C ∧ ∀ i, (a i : ℝ) ≤ D.coeff (E i) ∧ D.coeff (E i) ≤ b i} := by
  refine ⟨r, E, hEinj, fun D hD => hsupp D hD.1, ?_⟩
  have : ((fun D : RDivisor X => fun i => D.coeff (E i)) ''
      {D | D ∈ C ∧ ∀ i, (a i : ℝ) ≤ D.coeff (E i) ∧ D.coeff (E i) ≤ b i}) =
      ((fun D : RDivisor X => fun i => D.coeff (E i)) '' C) ∩
        {x | ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ b i} := by
    ext x
    constructor
    · rintro ⟨D, ⟨hD, hbox⟩, rfl⟩
      exact ⟨⟨D, hD, rfl⟩, hbox⟩
    · rintro ⟨⟨D, hD, rfl⟩, hbox⟩
      exact ⟨D, ⟨hD, hbox⟩, rfl⟩
  rw [this]
  exact isRationalPolytope_inter_box hP a b

/-- A rational polytope of divisors is the convex hull of finitely many of its points. -/
private theorem exists_convexHull_of_isRationalPolytope {X : Scheme.{0}} {C : Set (RDivisor X)}
    (hC : RDivisor.IsRationalPolytope C) :
    ∃ (ι : Type) (_ : Fintype ι) (v : ι → RDivisor X), (∀ i, v i ∈ C) ∧
      C = convexHull ℝ (Set.range v) := by
  classical
  obtain ⟨r, E, hEinj, hsupp, hP⟩ := hC
  obtain ⟨V, hV⟩ := MMP.IsRationalPolytope.exists_finset_eq_convexHull hP
  let emb : (Fin r → ℝ) →ₗ[ℝ] RDivisor X :=
    Fintype.linearCombination ℝ (fun i => Finsupp.single (E i) (1 : ℝ))
  have hemb : ∀ x : Fin r → ℝ, ∀ Γ, emb x Γ = ∑ i, if E i = Γ then x i else 0 := by
    intro x Γ
    simp [emb, Fintype.linearCombination_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hemb_crd : ∀ D ∈ C, emb (fun i => D.coeff (E i)) = D := by
    intro D hD
    ext Γ
    change (emb _) Γ = D Γ
    rw [hemb]
    by_cases hΓ : Γ ∈ Set.range E
    · obtain ⟨j, rfl⟩ := hΓ
      rw [Finset.sum_eq_single j]
      · simp [DivisorWithCoeffs.coeff]
      · intro b _ hb
        simp [hEinj.ne hb]
      · simp
    · have h0 : D.coeff Γ = 0 := by
        by_contra h
        exact hΓ (hsupp D hD Γ h)
      rw [Finset.sum_eq_zero]
      · exact h0.symm
      · intro i _
        have : E i ≠ Γ := fun h => hΓ ⟨i, h⟩
        simp [this]
  have hCeq : C = emb '' ((fun D : RDivisor X => fun i => D.coeff (E i)) '' C) := by
    ext D
    constructor
    · intro hD
      exact ⟨_, ⟨D, hD, rfl⟩, hemb_crd D hD⟩
    · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
      rw [hemb_crd D hD]
      exact hD
  let v : V → RDivisor X := fun q => emb (fun i => ((q.1 i : ℚ) : ℝ))
  have hrange : Set.range v =
      emb '' ((fun (q : Fin r → ℚ) (i : Fin r) => (q i : ℝ)) '' (V : Set (Fin r → ℚ))) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨q.1, q.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  have hhull : C = convexHull ℝ (Set.range v) := by
    rw [hrange, ← LinearMap.image_convexHull, ← hV]
    exact hCeq
  refine ⟨V, inferInstance, v, fun q => ?_, hhull⟩
  rw [hhull]
  exact subset_convexHull ℝ _ ⟨q, rfl⟩

/-- The vector span of a set of divisors supported on a finite set is finite dimensional. -/
private theorem finiteDimensional_vectorSpan_of_supp {X : Scheme.{0}} {S : Set (RDivisor X)}
    (T : Set (Mori.PrimeDivisor X)) (hT : T.Finite)
    (hsupp : ∀ D ∈ S, ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ T) :
    FiniteDimensional ℝ (vectorSpan ℝ S) := by
  have hle : vectorSpan ℝ S ≤ Finsupp.supported ℝ ℝ T := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨D, hD, D', hD', rfl⟩
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    intro Γ hΓ
    have h1 : (D -ᵥ D') Γ ≠ 0 := Finsupp.mem_support_iff.mp hΓ
    by_contra hΓT
    apply h1
    have a1 : D Γ = 0 := by
      by_contra h
      exact hΓT (hsupp D hD Γ h)
    have a2 : D' Γ = 0 := by
      by_contra h
      exact hΓT (hsupp D' hD' Γ h)
    simp [vsub_eq_sub, a1, a2]
  haveI : Finite T := hT.to_subtype
  haveI : FiniteDimensional ℝ (Finsupp.supported ℝ ℝ T) :=
    LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ) T).symm
  exact Submodule.finiteDimensional_of_le hle

private theorem affineDim_mono {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {S S' : Set P} (h : S ⊆ S') [FiniteDimensional ℝ (vectorSpan ℝ S')] :
    affineDim ℝ S ≤ affineDim ℝ S' :=
  Submodule.finrank_mono (vectorSpan_mono ℝ h)

private theorem affineDim_image_le {V P V' P' : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] [AddCommGroup V'] [Module ℝ V'] [AddTorsor V' P'] (L : P →ᵃ[ℝ] P')
    (S : Set P) [FiniteDimensional ℝ (vectorSpan ℝ S)] :
    affineDim ℝ (L '' S) ≤ affineDim ℝ S := by
  unfold affineDim
  rw [← AffineMap.map_vectorSpan]
  exact Submodule.finrank_map_le _ _

private theorem exists_pos_le_forall' {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, c ≤ f j := by
  by_cases hne : Nonempty ι
  · obtain ⟨j₀, hj₀⟩ := Finite.exists_min f
    exact ⟨f j₀, hf j₀, hj₀⟩
  · exact ⟨1, one_pos, fun j => (hne ⟨j⟩).elim⟩

private theorem qdivisor_toRDivisor_smul {Y : Scheme.{0}} (c : ℚ) (D : QDivisor Y) :
    QDivisor.toRDivisor (c • D) = (c : ℝ) • QDivisor.toRDivisor D := by
  ext Γ
  show (((c • D).coeff Γ : ℚ) : ℝ) = (c : ℝ) * ((D.coeff Γ : ℚ) : ℝ)
  simp [DivisorWithCoeffs.coeff_apply]

/-- A general ample `ℚ`-divisor is effective, ample over the base and `ℚ`-Cartier. -/
private theorem isGeneralAmpleDivisor_facts {Y U : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {π : Y ⟶ U} {J : Type*}
    {𝔗 : J → LogResolutionTriple sY} {A' : QDivisor Y} (h : IsGeneralAmpleDivisor sY π 𝔗 A') :
    A'.IsEffective ∧ IsRelativelyAmple π A'.toRDivisor ∧ A'.IsQCartier := by
  obtain ⟨n, H, hn2, hHe, hHa, hA, -⟩ := h
  have hn : (n ()) ≠ 0 := by have := hn2 (); omega
  have hnpos : (0 : ℚ) < (n () : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hA' : A' = ((n () : ℚ))⁻¹ • Divisor.toQDivisor (H ()) := hA ()
  refine ⟨?_, ?_, ?_⟩
  · intro P
    rw [hA']
    show (0 : ℚ) ≤ (((n () : ℚ)⁻¹ • Divisor.toQDivisor (H ())).coeff P)
    rw [DivisorWithCoeffs.coeff_apply]
    have h1 : (0 : ℤ) ≤ (H ()).coeff P := hHe () P
    have h2 : (0 : ℚ) ≤ ((H ()).coeff P : ℚ) := by exact_mod_cast h1
    show (0 : ℚ) ≤ (n () : ℚ)⁻¹ * (((H ()).coeff P : ℤ) : ℚ)
    positivity
  · refine ⟨1, fun _ => ((n () : ℝ))⁻¹, fun _ => H (), le_rfl, fun _ => ?_,
      fun _ => hHa (), ?_⟩
    · have : (0 : ℝ) < (n () : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      positivity
    · rw [hA', qdivisor_toRDivisor_smul, QDivisor.toRDivisor_toQDivisor]
      simp
  · refine ⟨(n () : ℤ), by exact_mod_cast hn, H (), ?_, (hHa ()).1⟩
    rw [hA', ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hnpos.ne', one_smul]

private theorem isLogCanonical_of_klt' {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {n : ℕ} {K : Divisor Y} {Θ : RDivisor Y} (hklt : IsKawamataLogTerminal sY n K Θ) :
    IsLogCanonical sY n K Θ :=
  ⟨hklt.1, hklt.2.1, hklt.2.2.1, fun F hF a ha => by
    have := hklt.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
    linarith⟩

private theorem isLogPair_of_klt' {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {n : ℕ} {K : Divisor Y} {Θ : RDivisor Y} (hklt : IsKawamataLogTerminal sY n K Θ) :
    IsLogPair sY Θ :=
  ⟨hklt.1.isNormalVariety,
    DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (hklt.1.isBoundary P).1,
    n, K, hklt.2.1, hklt.2.2.1⟩

private theorem rLE_trans {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {π : X ⟶ U} {D E F : RDivisor X} (h1 : D.RLinearlyEquivalentOver π E)
    (h2 : E.RLinearlyEquivalentOver π F) : D.RLinearlyEquivalentOver π F := by
  obtain ⟨k, l, r, φ, s, L, hL, he⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', he'⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    have : D - F = (D - E) + (E - F) := by abel
    rw [this, he, he']
    abel

private theorem rLE_of_sub_eq {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {π : X ⟶ U} {D E D' E' : RDivisor X} (h : D.RLinearlyEquivalentOver π E)
    (h' : D' - E' = D - E) : D'.RLinearlyEquivalentOver π E' := by
  obtain ⟨k, l, r, φ, s, L, hL, heq⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, h'.trans heq⟩

/-- `ℝ`-linear equivalence over a base is `ℝ`-linear equivalence over an intermediate base. -/
private theorem rLE_of_comp {X Z U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {f : X ⟶ Z} {g : Z ⟶ U} {D E : RDivisor X}
    (h : D.RLinearlyEquivalentOver (f ≫ g) E) : D.RLinearlyEquivalentOver f E := by
  obtain ⟨k, l, r, φ, s, L, hL, he⟩ := h
  refine ⟨k, l, r, φ, s, L, fun j => ?_, he⟩
  obtain ⟨hc, 𝒩, hinv, ⟨e⟩⟩ := hL j
  haveI := hinv
  exact ⟨hc, (Scheme.Modules.pullback g).obj 𝒩, MMP.Mori.isInvertible_pullback_obj g 𝒩,
    ⟨e ≪≫ ((Scheme.Modules.pullbackComp f g).app 𝒩).symm⟩⟩

/-- A pull-back of an `ℝ`-Cartier divisor is `ℝ`-linearly equivalent to zero over the base. -/
private theorem rLE_zero_of_isRCartierPullback {X Z : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsLocallyNoetherian Z] [IsNormal Z]
    [CompactSpace Z] {h : X ⟶ Z} {H : RDivisor Z} {G : RDivisor X}
    (hG : IsRCartierPullback h H G) : G.RLinearlyEquivalentOver h 0 := by
  obtain ⟨m, r, L, L', hLc, -, hpb, hG⟩ := hG
  refine ⟨0, m, Fin.elim0, Fin.elim0, r, L', fun j => ?_, ?_⟩
  · obtain ⟨hB, hpull⟩ := hpb j
    haveI := (hLc j).isInvertibleModule_divisorialSheaf
    exact ⟨Divisor.IsPullback.isCartier hpull (hLc j), (L j).divisorialSheaf, inferInstance,
      ⟨hpull.divisorialSheafIso (hBc := hLc j)⟩⟩
  · simp [hG]

private theorem isRelativelyNef_add_aux' {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    {g : X ⟶ Y} {D₁ D₂ : RDivisor X}
    (h₁ : IsRelativelyNef k sX g D₁) (h₂ : IsRelativelyNef k sX g D₂) :
    IsRelativelyNef k sX g (D₁ + D₂) := by
  obtain ⟨m₁, r₁, L₁, hL₁, hD₁, hn₁⟩ := h₁
  obtain ⟨m₂, r₂, L₂, hL₂, hD₂, hn₂⟩ := h₂
  refine ⟨m₁ + m₂, Fin.append r₁ r₂, Fin.append L₁ L₂,
    Fin.addCases (fun i => by simpa using hL₁ i) (fun i => by simpa using hL₂ i), ?_,
    fun C hC x hx => ?_⟩
  · rw [Fin.sum_univ_add, hD₁, hD₂]
    simp only [Fin.append_left, Fin.append_right]
  · have e₁ := MMP.Flips.isRIntersectionNumber_sum_mul_degreeOn D₁ r₁ L₁ hL₁ hD₁ C
    have e₂ := MMP.Flips.isRIntersectionNumber_sum_mul_degreeOn D₂ r₂ L₂ hL₂ hD₂ C
    have hsum := (IsRIntersectionNumber.eq_and_linear k sX C).2 D₁ D₂ r₁ L₁ r₂ L₂ _ _ 1 1 e₁ e₂
    simp only [one_smul, one_mul] at hsum
    rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx hsum]
    exact add_nonneg (hn₁ C hC _ e₁) (hn₂ C hC _ e₂)

/-- Nefness over the base depends only on the numerical class over the base. -/
private theorem isRelativelyNef_of_weilNumEq {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    {g : X ⟶ Y} {D D' : RDivisor X} (h : IsRelativelyNef k sX g D)
    (hN : IsWeilNumericallyEquivalentOver k sX g D' D) : IsRelativelyNef k sX g D' := by
  have hNt : IsNumericallyTrivialOver k sX g (D' - D) := hN
  have := isRelativelyNef_add_aux' h hNt.isRelativelyNef
  rwa [add_sub_cancel] at this

/-- An `ℝ`-divisor `ℚ`-linearly equivalent to zero is a `ℚ`-divisor. -/
private theorem exists_qdivisor_of_qLE {Y U : Scheme.{0}} [IsLocallyNoetherian Y]
    [CompactSpace Y] [IsNormal Y] {π : Y ⟶ U} {T : RDivisor Y}
    (h : T.QLinearlyEquivalentOver π 0) : ∃ T' : QDivisor Y, QDivisor.toRDivisor T' = T := by
  obtain ⟨k, l, r, φ, s, L, -, heq⟩ := h
  refine ⟨∑ i, r i • Divisor.toQDivisor (principalDivisor (φ i)) +
    ∑ j, s j • Divisor.toQDivisor (L j), ?_⟩
  rw [sub_zero] at heq
  rw [heq]
  have hsm : ∀ (c : ℚ) (D : QDivisor Y), QDivisor.toRDivisor (c • D) =
      (c : ℝ) • QDivisor.toRDivisor D := by
    intro c D
    ext Γ
    show (((c • D).coeff Γ : ℚ) : ℝ) = (c : ℝ) * ((D.coeff Γ : ℚ) : ℝ)
    simp [DivisorWithCoeffs.coeff_apply]
  rw [map_add, map_sum, map_sum]
  simp_rw [hsm, QDivisor.toRDivisor_toQDivisor]

private theorem transformDivisor_mapCoeffs_aux' {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_Q {X Y : Scheme.{0}} (φ : X.RationalMap Y)
    (D : QDivisor X) :
    Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor D) =
      QDivisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux' _ φ D

private theorem transformDivisor_toRDivisor_aux' {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux' _ φ D

/-- A klt pair has no non-klt centre. -/
private theorem not_isNonKltCentre_of_klt {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {n : ℕ} {K : Divisor Y} {Θ : RDivisor Y} (hklt : IsKawamataLogTerminal sY n K Θ)
    (Z : Set Y) : ¬ IsNonKltCentre sY Θ Z := by
  rintro ⟨-, F, n', K', b, -, hb, hb0⟩
  have hb' := Helpers_lem_bcv_general_ample_lc_centres.isLogDiscrepancy_of_canonical_aux
    hklt.2.1 hklt.2.2.1 hb
  exact absurd (hklt.2.2.2 F.valuation
    (Helpers_lem_bcv_general_ample_lc_centres.hasNonemptyCenter_valuation_aux' F) b hb')
    (not_lt.2 hb0)

/-- A log canonical pair all of whose non-klt centres are non-klt centres of a klt pair is klt. -/
private theorem isKawamataLogTerminal_of_isNonKltCentre {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {n : ℕ} {K : Divisor Y} {Θ' Θ : RDivisor Y} (hlc : IsLogCanonical sY n K Θ')
    (hpair : IsLogPair sY Θ') (hklt : IsKawamataLogTerminal sY n K Θ)
    (hZ : ∀ Z : Set Y, IsNonKltCentre sY Θ' Z → IsNonKltCentre sY Θ Z) :
    IsKawamataLogTerminal sY n K Θ' := by
  refine ⟨hlc.1, hlc.2.1, hlc.2.2.1, fun F hF b hb => ?_⟩
  by_contra hb0
  have hb0' : b ≤ 0 := not_lt.1 hb0
  obtain ⟨a, hdisc, rfl⟩ := hb
  have hdisc' := hdisc
  obtain ⟨-, -, -, E, ω, m, r, L, hE, -⟩ := hdisc
  have hnk : IsNonKltCentre sY Θ' (E.center : Set Y) :=
    ⟨hpair, E, n, K, 1 + a, rfl, by rw [hE]; exact ⟨a, hdisc', rfl⟩, hb0'⟩
  exact not_isNonKltCentre_of_klt hklt _ (hZ _ hnk)

/-- The divisors supported on a finite set of prime divisors form a rational affine subspace. -/
private theorem isRationalAffineSubspace_supported {Y : Scheme.{0}}
    (S : Finset (Mori.PrimeDivisor Y)) :
    RDivisor.IsRationalAffineSubspace
      ((Finsupp.supported ℝ ℝ (S : Set (Mori.PrimeDivisor Y)) : Submodule ℝ (RDivisor Y)) :
        Set (RDivisor Y)) := by
  classical
  let e : Fin S.card ≃ {x // x ∈ S} := S.equivFin.symm
  refine ⟨S.card, 0, fun i => Finsupp.single (e i).1 (1 : ℚ), ?_⟩
  have hs : ∀ i : Fin S.card, QDivisor.toRDivisor (Finsupp.single (e i).1 (1 : ℚ)) =
      Finsupp.single (e i).1 (1 : ℝ) := by
    intro i
    ext Q
    show ((DivisorWithCoeffs.coeff (Finsupp.single (e i).1 (1 : ℚ)) Q : ℚ) : ℝ) = _
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
    split_ifs <;> simp
  simp_rw [hs, map_zero, zero_add]
  ext D
  constructor
  · intro hD
    refine ⟨fun i => D (e i).1, ?_⟩
    have h1 : ∑ i : Fin S.card, (D (e i).1) • Finsupp.single (e i).1 (1 : ℝ) =
        ∑ P ∈ S, Finsupp.single P (D P) := by
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [← Finset.sum_coe_sort S (fun P => Finsupp.single P (D P))]
      exact Fintype.sum_equiv e _ _ (fun i => rfl)
    show (∑ x : Fin S.card, D (e x).1 • Finsupp.single (e x).1 (1 : ℝ)) = D
    rw [h1]
    have hsub : D.support ⊆ S := by
      have := (Finsupp.mem_supported ℝ D).1 hD
      exact fun x hx => by simpa using this hx
    conv_rhs => rw [← Finsupp.sum_single D]
    rw [Finsupp.sum_of_support_subset D hsub _ (fun i _ => Finsupp.single_zero i)]
  · rintro ⟨t, rfl⟩
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    rw [Finsupp.mem_supported]
    intro Q hQ
    have : Q = (e i).1 := by
      by_contra h
      apply Finsupp.mem_support_iff.mp hQ
      simp [Finsupp.single_apply, Ne.symm h]
    rw [this]
    exact_mod_cast (e i).2

private theorem isDominant_of_isBirational' {X Y : Scheme.{0}} {φ : X.RationalMap Y}
    (h : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨?_⟩
  change IsDominant (e.iso.hom ≫ e.target.ι)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  infer_instance

private theorem compHom_compHom' {X Y Z T : Scheme.{0}} (φ : X.RationalMap Y) (f : Y ⟶ Z)
    (g : Z ⟶ T) : (φ.compHom f).compHom g = φ.compHom (f ≫ g) := by
  obtain ⟨φ', rfl⟩ := φ.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

/-- Assuming `TrivialAdjointCoverProperty n d`, if `𝒞''` is a rational polytope of klt
boundaries of dimension at most `d` and `Θ₀ ∈ 𝒞''` is big over `U` with `K_Y + Θ₀` nef over `U`,
then for some `ε > 0` the boundaries `Θ ∈ 𝒞''` with `|Θ P - Θ₀ P| < ε` for every prime divisor
`P` are covered by log terminal models over `U` of a family of birational maps. -/
private theorem stage_Z {n d : ℕ} (hT : TrivialAdjointCoverProperty n d)
    {U Y : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] [IsNormal U] (hYp : Mori.IsProjectiveVariety ℂ sY)
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hYn : IsNormalVariety ℂ sY)
    (hUn : IsNormalVariety ℂ sU) {πY : Y ⟶ U} (hπY : πY ≫ sU = sY)
    {KY : Divisor Y} {A' : QDivisor Y} {W' 𝒞'' : Set (RDivisor Y)}
    (hA'e : A'.IsEffective) (hA'amp : IsRelativelyAmple πY A'.toRDivisor)
    (hA'Q : A'.IsQCartier) (hW' : RDivisor.IsRationalAffineSubspace W')
    (hpoly : RDivisor.IsRationalPolytope 𝒞'') (hdim : affineDim ℝ 𝒞'' ≤ d)
    (hmem : ∀ Θ ∈ 𝒞'', Θ ∈ logCanonicalBoundaries sY n KY A'.toRDivisor W' ∧
      IsKawamataLogTerminal sY n KY Θ)
    {Θ₀ : RDivisor Y} (hΘ₀ : Θ₀ ∈ 𝒞'') (hbig : RDivisor.IsBigOver πY Θ₀)
    (hnef : IsRelativelyNef ℂ sY πY (Divisor.toRDivisor KY + Θ₀)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ (ι : Type) (Yi : ι → Scheme.{0}) (_ : ∀ i, IsLocallyNoetherian (Yi i))
      (_ : ∀ i, IsNormal (Yi i)) (sYi : ∀ i, Yi i ⟶ Spec (.of ℂ)) (πYi : ∀ i, Yi i ⟶ U)
      (φi : ∀ i, Y.RationalMap (Yi i)), (∀ i, πYi i ≫ sU = sYi i) ∧
      CoversByLogTerminalModels sY πY n KY {Θ ∈ 𝒞'' | ∀ P, |Θ P - Θ₀ P| < ε} sYi πYi φi := by
  classical
  haveI : IsDominant πY := hbig.2.1
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hUn.1
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : U.IsSeparated := by
    haveI := hUv.toIsSeparated
    constructor
    rw [← CategoryTheory.Limits.terminal.comp_from sU]
    infer_instance
  have hsemi := IsKawamataLogTerminal.isSemiampleOver_of_isBigOver hYp hUp hπY
    (hmem Θ₀ hΘ₀).2 hbig hnef
  obtain ⟨Z, hZl, hZc, hZn, sZ, πZ, h, H, G, hZnv, hZp, hπZ, hcontr, hhπ, hHamp, hGpb,
    hKΘlin⟩ := RDivisor.IsSemiampleOver.exists_isContraction hYn hYp hUn hUp hπY hsemi
  haveI := hZl
  haveI := hZc
  haveI := hZn
  haveI hZv : AlgebraicGeometry.IsVariety ℂ sZ := hZnv.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : Z.IsSeparated := by
    haveI := hZv.toIsSeparated
    constructor
    rw [← CategoryTheory.Limits.terminal.comp_from sZ]
    infer_instance
  haveI : Surjective h := ⟨IsContraction.surjective hcontr⟩
  have hsZp : IsProjective sZ :=
    (isProjective_iff_isProjectiveMorphism_of_isAffine sZ).2 hZp.isProjective
  have hπZp : IsGrothendieckProjective πZ := IsProjective.of_comp πZ sU (hπZ ▸ hsZp)
  have hKΘ0 : (Divisor.toRDivisor KY + Θ₀).RLinearlyEquivalentOver h 0 :=
    rLE_trans (rLE_of_comp (f := h) (g := πZ) (by rw [hhπ]; exact hKΘlin))
      (rLE_zero_of_isRCartierPullback hGpb)
  have hdatum : IsKltPolytopeDatum sY sZ h n KY A' W' 𝒞'' :=
    { comp_eq := by rw [← hπY, ← hhπ, Category.assoc, hπZ]
      isNormalVariety := hYn
      isProjectiveVariety := hYp
      isNormalVariety_base := hZnv
      isProjectiveVariety_base := hZp
      isCanonicalDivisor := (hmem Θ₀ hΘ₀).2.2.1
      isEffective := hA'e
      isRelativelyAmple := IsRelativelyAmple.of_comp h πZ (by rw [hhπ]; exact hA'amp)
      isQCartier := hA'Q
      isRationalAffineSubspace := hW'
      isRationalPolytope := hpoly
      nonempty := ⟨Θ₀, hΘ₀⟩
      subset := fun Θ hΘ => (hmem Θ hΘ).1
      isKawamataLogTerminal := fun Θ hΘ => (hmem Θ hΘ).2 }
  obtain ⟨ι, Yi, hYil, hYin, sYi, gi, φi, hgi, hcov⟩ :=
    hT Z sZ Y sY h KY A' W' 𝒞'' hdatum hdim ⟨Θ₀, hΘ₀, hKΘ0⟩
  haveI := hcov.finite
  haveI : Fintype ι := Fintype.ofFinite ι
  have hε : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ Θ ∈ logCanonicalBoundaries sY n KY A'.toRDivisor W',
      (∀ P, |Θ.coeff P - Θ₀.coeff P| < ε) →
      RationalMap.IsLogTerminalModel sY (sYi i) h (gi i) n KY Θ (φi i) →
      RationalMap.IsLogTerminalModel sY (sYi i) πY (gi i ≫ πZ) n KY Θ (φi i) := by
    intro i
    haveI := hYil i
    haveI := hYin i
    exact IsKawamataLogTerminal.exists_pos_isLogTerminalModel_comp_of_isLogTerminalModel hYp hUp
      hπY hW' hA'e hA'Q hA'amp (hmem Θ₀ hΘ₀).1 (hmem Θ₀ hΘ₀).2 hZp hπZ hhπ hHamp hGpb hKΘlin
      (hgi i) (φi i)
  choose ε hεpos hεprop using hε
  obtain ⟨ε₀, hε₀, hε₀le⟩ := exists_pos_le_forall' ε hεpos
  haveI := hUp
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  refine ⟨ε₀, hε₀, ι, Yi, hYil, hYin, sYi, fun i => gi i ≫ πZ, φi,
    fun i => by rw [Category.assoc, hπZ]; exact hgi i, ?_⟩
  refine ⟨hcov.finite, hcov.isNormalVariety,
    fun i => MMP.isProjective_comp (hcov.isGrothendieckProjective i) hπZp, hcov.isBirational,
    fun i => ?_, ?_⟩
  · have h1 : (φi i).compHom (gi i) = h.toRationalMap := hcov.isOver i
    show (φi i).compHom (gi i ≫ πZ) = πY.toRationalMap
    rw [← compHom_compHom', h1, ← hhπ, ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.Hom.toPartialMap_compHom]
  · rintro Θ ⟨hΘC, hclose⟩ hpsef
    have hpsefZ : (Divisor.toRDivisor KY + Θ).IsPseudoEffectiveOver h :=
      RDivisor.IsPseudoEffectiveOver.of_comp hYn.1 hZp hUq hdatum.comp_eq hπZ
        (by rw [hhπ]; exact hpsef)
    obtain ⟨i, hi⟩ := hcov.exists_isLogTerminalModel Θ hΘC hpsefZ
    exact ⟨i, hεprop i Θ (hmem Θ hΘC).1 (fun P => (hclose P).trans_le (hε₀le i)) hi⟩

/-- **Covering near a point.** Suppose that `ExistenceOfLogTerminalModels n`, `Nonvanishing n`
and `TrivialAdjointCoverProperty n d` hold. Let `(π, A, V, 𝒞)` be a klt polytope datum of
dimension `n` with `dim 𝒞 ≤ d` and `Δ₀ ∈ 𝒞` with `K + Δ₀` pseudo-effective over `U`. Then there
are `ε > 0` and a finite family of birational maps `φ i : X ⤏ Y i` over `U`, with
`πY i : Y i ⟶ U` morphisms over `ℂ`, which covers by log terminal models over `U` the set of
`Δ ∈ 𝒞` whose coefficients differ from those of `Δ₀` by less than `ε`. -/
@[mmp "lem_bfm_cover_local"]
public theorem ExistenceOfLogTerminalModels.exists_pos_coversByLogTerminalModels {n d : ℕ}
    (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n)
    (hT : TrivialAdjointCoverProperty n d)
    {U X : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ U} {K : Divisor X} {A : QDivisor X} {V 𝒞 : Set (RDivisor X)}
    (h𝒞 : IsKltPolytopeDatum sX sU π n K A V 𝒞) (hd : affineDim ℝ 𝒞 ≤ d)
    {Δ₀ : RDivisor X} (hΔ₀ : Δ₀ ∈ 𝒞)
    (hpsef : (Divisor.toRDivisor K + Δ₀).IsPseudoEffectiveOver π) :
    ∃ ε > (0 : ℝ), ∃ (ι : Type) (Y : ι → Scheme.{0}) (_ : ∀ i, IsLocallyNoetherian (Y i))
      (_ : ∀ i, IsNormal (Y i)) (sY : ∀ i, Y i ⟶ Spec (.of ℂ)) (πY : ∀ i, Y i ⟶ U)
      (φ : ∀ i, X.RationalMap (Y i)),
      (∀ i, πY i ≫ sU = sY i) ∧
        CoversByLogTerminalModels sX π n K {Δ ∈ 𝒞 | ∀ P, |Δ P - Δ₀ P| < ε} sY πY φ := by
  classical
  haveI : IsNormal U := h𝒞.isNormalVariety_base.2
  haveI : IsDominant π := hpsef.isDominant
  have hΔ₀L := h𝒞.subset hΔ₀
  obtain ⟨B₀, ⟨hB₀V, hB₀e⟩, hB₀eq⟩ := Set.mem_vadd_set.1 hΔ₀L.1
  have hΔ₀eq : Δ₀ = A.toRDivisor + B₀ := by rw [← hB₀eq]; rfl
  have hB₀0 : 0 ≤ B₀ := DivisorWithCoeffs.isEffective_iff_nonneg.1 hB₀e
  obtain ⟨Y, hYl, hYn, sY, πY, φ, hπY, hltm⟩ :=
    hC.exists_isLogTerminalModel_of_isPseudoEffectiveOver hD h𝒞.isProjectiveVariety_base
      h𝒞.comp_eq hΔ₀eq h𝒞.isRelativelyAmple hB₀0 (h𝒞.isKawamataLogTerminal Δ₀ hΔ₀) hpsef
  have hklt₀ := h𝒞.isKawamataLogTerminal Δ₀ hΔ₀
  have hbc := hltm.isNegative.isBirationalContractionOver
  have hYq := hltm.isQuasiProjectiveVariety_target
  have hYQ := hltm.isQFactorial_target
  haveI hYv : AlgebraicGeometry.IsVariety ℂ sY := hYq.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hYn' : IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  have hgp : IsGrothendieckProjective πY := hbc.isGrothendieckProjective_target
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    IsProjectiveVariety.of_isProjective h𝒞.isProjectiveVariety_base hgp hπY
  have hnp : RationalMap.IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ₀) := by
    obtain ⟨W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4, -⟩ :=
      hltm.isNegative.exists_commonResolution
    exact ⟨hbc, W, p, q, hres, hl, hn, pD, qD, h1, h2, h3, h4⟩
  have hkltY := hnp.isKawamataLogTerminal_transformDivisor hklt₀ hYn'
  obtain ⟨θ, hθ⟩ := hbc.isBirational.exists_functionField_ringHom
  haveI := h𝒞.isProjectiveVariety
  haveI := h𝒞.isProjectiveVariety_base
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  haveI : QuasiCompact sX := h𝒞.isNormalVariety.1.toQuasiCompact
  have hlt₀ := (RationalMap.IsBirationalContractionOver.isNegative_iff_forall_isLogDiscrepancy_lt
    hXq hYn' hYq hUq h𝒞.comp_eq hπY hbc hklt₀.2.1 hΔ₀L.2.1 hklt₀.2.2.1 hltm.isRelativelyNef θ hθ).1
    hltm.isNegative
  obtain ⟨r, E, hEinj, hsupp, hP⟩ := h𝒞.isRationalPolytope
  have hfd : FiniteDimensional ℝ (vectorSpan ℝ 𝒞) :=
    finiteDimensional_vectorSpan_of_supp (Set.range E) (Set.finite_range _) hsupp
  let 𝒦 : AffineSubspace ℝ (RDivisor X) := affineSpan ℝ 𝒞
  haveI : FiniteDimensional ℝ 𝒦.direction := by
    rw [direction_affineSpan]; exact hfd
  obtain ⟨ε₁, hε₁, hε₁prop⟩ :=
    RationalMap.IsBirationalContractionOver.exists_pos_forall_isLogDiscrepancy_lt hYQ hbc θ hθ 𝒦
      (subset_affineSpan ℝ 𝒞 hΔ₀) hklt₀.2.2.1 hlt₀
  -- the coefficient formula for push-forward
  have hcoeff : ∀ Q : Mori.PrimeDivisor Y, ∃ P : Mori.PrimeDivisor X,
      Mori.RationalMap.transformPrimeDivisor φ P = some Q ∧
        ∀ D : RDivisor X, (Mori.RationalMap.transformDivisor φ D) Q = D P := by
    intro Q
    obtain ⟨P, hPQ⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
      by_contra hne
      exact hbc.not_isInverseExceptional Q fun P hP => hne ⟨P, hP⟩
    refine ⟨P, hPQ, fun D => ?_⟩
    have h := hbc.coeff_transformDivisor h𝒞.isNormalVariety.1 hYn' hPQ D
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h
    exact h
  have hSfin : {Q : Mori.PrimeDivisor Y | ∃ i,
      Mori.RationalMap.transformPrimeDivisor φ (E i) = some Q}.Finite := by
    have h := (Set.finite_range (fun i => Mori.RationalMap.transformPrimeDivisor φ (E i))).preimage
      (f := (some : Mori.PrimeDivisor Y → Option (Mori.PrimeDivisor Y)))
      (Option.some_injective _).injOn
    exact h.subset fun Q ⟨i, hi⟩ => ⟨i, hi⟩
  let S : Finset (Mori.PrimeDivisor Y) := hSfin.toFinset
  obtain ⟨r', hr', hr'prop⟩ :=
    IsKawamataLogTerminal.exists_pos_forall_isKawamataLogTerminal_of_abs_sub_lt hYQ hkltY S
  -- Step 2: the neighbourhood on which negativity and kltness persist
  have hN2 : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ Δ ∈ 𝒞, (∀ P, |Δ P - Δ₀ P| < ε₂) →
      (∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
        ∀ b b' : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation b →
          IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
            (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b' →
          b < b') ∧
      IsKawamataLogTerminal sY n (Mori.RationalMap.transformDivisor φ K)
        (Mori.RationalMap.transformDivisor φ Δ) := by
    refine ⟨min ε₁ r', lt_min hε₁ hr', fun Δ hΔ hclose => ⟨?_, ?_⟩⟩
    · exact hε₁prop Δ (subset_affineSpan ℝ 𝒞 hΔ)
        (fun P => (hclose P).trans_le (min_le_left _ _))
    · refine hr'prop _ ?_ ?_ ?_
      · refine Finsupp.le_def.2 fun Q => ?_
        obtain ⟨P, -, hP⟩ := hcoeff Q
        show (0 : ℝ) ≤ (Mori.RationalMap.transformDivisor φ Δ) Q
        rw [hP]
        exact ((h𝒞.isKawamataLogTerminal Δ hΔ).1.isBoundary P).1
      · intro Q hQ
        obtain ⟨P, hPQ, hP⟩ := hcoeff Q
        have hQ' : (Mori.RationalMap.transformDivisor φ Δ) Q ≠ 0 := Finsupp.mem_support_iff.mp hQ
        rw [hP] at hQ'
        obtain ⟨i, hi⟩ := hsupp Δ hΔ P hQ'
        exact hSfin.mem_toFinset.2 ⟨i, by rw [hi]; exact hPQ⟩
      · intro Q
        obtain ⟨P, -, hP⟩ := hcoeff Q
        rw [hP, hP]
        exact (hclose P).trans_le (min_le_right _ _)
  obtain ⟨ε₂, hε₂, hN2prop⟩ := hN2
  -- Step 3: a rational polytope around `Δ₀`
  have hbox : ∀ i : Fin r, ∃ a b : ℚ, (a : ℝ) < Δ₀ (E i) ∧ Δ₀ (E i) < b ∧ ((b : ℝ) - a < ε₂) := by
    intro i
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show Δ₀ (E i) - ε₂ / 2 < Δ₀ (E i) by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show Δ₀ (E i) < Δ₀ (E i) + ε₂ / 2 by linarith)
    exact ⟨a, b, ha2, hb1, by linarith⟩
  choose a b ha hb hab using hbox
  obtain ⟨ε₃, hε₃, hε₃le⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ i, c ≤ min (Δ₀ (E i) - a i) (b i - Δ₀ (E i)) :=
    exists_pos_le_forall' (fun i => min (Δ₀ (E i) - a i) (b i - Δ₀ (E i)))
      (fun i => lt_min (by linarith [ha i]) (by linarith [hb i]))
  let C₀ : Set (RDivisor X) :=
    {D | D ∈ 𝒞 ∧ ∀ i, (a i : ℝ) ≤ D.coeff (E i) ∧ D.coeff (E i) ≤ b i}
  have hC₀poly : RDivisor.IsRationalPolytope C₀ :=
    isRationalPolytope_inter_box_divisor hEinj hsupp hP a b
  have hC₀sub : C₀ ⊆ 𝒞 := fun D hD => hD.1
  have hΔ₀C₀ : Δ₀ ∈ C₀ := ⟨hΔ₀, fun i => ⟨(ha i).le, (hb i).le⟩⟩
  have hC₀close : ∀ D ∈ C₀, ∀ P, |D P - Δ₀ P| < ε₂ := by
    intro D hD P
    by_cases hP' : P ∈ Set.range E
    · obtain ⟨i, rfl⟩ := hP'
      have h1 : (a i : ℝ) ≤ D (E i) ∧ D (E i) ≤ b i := hD.2 i
      have := ha i
      have := hb i
      have := hab i
      rw [abs_lt]
      constructor <;> linarith [h1.1, h1.2]
    · have h0 : D P = 0 := by
        by_contra h
        exact hP' (hsupp D hD.1 P h)
      have h0' : Δ₀ P = 0 := by
        by_contra h
        exact hP' (hsupp Δ₀ hΔ₀ P h)
      simp [h0, h0', hε₂]
  have hC₀near : ∀ D ∈ 𝒞, (∀ P, |D P - Δ₀ P| < ε₃) → D ∈ C₀ := by
    intro D hD hclose
    refine ⟨hD, fun i => ?_⟩
    have h1 := hclose (E i)
    have h2 := hε₃le i
    rw [abs_lt] at h1
    show (a i : ℝ) ≤ D (E i) ∧ D (E i) ≤ b i
    constructor
    · linarith [min_le_left (Δ₀ (E i) - a i) (b i - Δ₀ (E i)), h1.1]
    · linarith [min_le_right (Δ₀ (E i) - a i) (b i - Δ₀ (E i)), h1.2]
  -- Step 4: an ample boundary on `Y`
  have hUv : AlgebraicGeometry.IsVariety ℂ sU := h𝒞.isNormalVariety_base.1
  haveI : U.IsSeparated := by
    haveI := hUv.toIsSeparated
    constructor
    rw [← CategoryTheory.Limits.terminal.comp_from sU]
    infer_instance
  have hπp : IsGrothendieckProjective π := hbc.isGrothendieckProjective
  have hAR0 : 0 ≤ A.toRDivisor := by
    have h0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 h𝒞.isEffective
    intro P
    have h1 : (0 : ℝ) ≤ ((A P : ℚ) : ℝ) := by exact_mod_cast h0 P
    exact h1
  have hARbig : A.toRDivisor.IsBigOver π := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hπp h𝒞.isRelativelyAmple
      (le_refl (0 : RDivisor X)) ?_
    show A.toRDivisor - (A.toRDivisor + 0) ∈ MMP.Mori.RDivisor.rLinearlyTrivialOver π
    rw [add_zero, sub_self]
    exact Submodule.zero_mem _
  have hnn : ∀ D : RDivisor X, 0 ≤ D → 0 ≤ Mori.RationalMap.transformDivisor φ D := by
    intro D hD
    refine Finsupp.le_def.2 fun Q => ?_
    obtain ⟨P, -, hP⟩ := hcoeff Q
    show (0 : ℝ) ≤ (Mori.RationalMap.transformDivisor φ D) Q
    rw [hP]
    exact hD P
  have hpushsupp : ∀ D : RDivisor X, (∀ P, D P ≠ 0 → P ∈ Set.range E) →
      ∀ Q, (Mori.RationalMap.transformDivisor φ D) Q ≠ 0 → Q ∈ S := by
    intro D hD Q hQ
    obtain ⟨P, hPQ, hP⟩ := hcoeff Q
    rw [hP] at hQ
    obtain ⟨i, hi⟩ := hD P hQ
    exact hSfin.mem_toFinset.2 ⟨i, by rw [hi]; exact hPQ⟩
  have hAY0 : 0 ≤ Mori.RationalMap.transformDivisor φ A.toRDivisor := hnn _ hAR0
  have hAYbig : RDivisor.IsBigOver πY (Mori.RationalMap.transformDivisor φ A.toRDivisor) :=
    RationalMap.IsBirationalContractionOver.isBigOver_transformDivisor h𝒞.isNormalVariety hYn'
      hbc hARbig
  let Vy : AffineSubspace ℝ (RDivisor Y) :=
    (Finsupp.supported ℝ ℝ (S : Set (Mori.PrimeDivisor Y))).toAffineSubspace
  haveI : FiniteDimensional ℝ Vy.direction := by
    haveI : Finite (S : Set (Mori.PrimeDivisor Y)) := S.finite_toSet.to_subtype
    show FiniteDimensional ℝ
      (Finsupp.supported ℝ ℝ (S : Set (Mori.PrimeDivisor Y))).toAffineSubspace.direction
    rw [Submodule.toAffineSubspace_direction]
    exact LinearEquiv.finiteDimensional (Finsupp.supportedEquivFinsupp (M := ℝ) (R := ℝ)
      (S : Set (Mori.PrimeDivisor Y))).symm
  obtain ⟨ι, hιfin, v, hvC₀, hhull⟩ := exists_convexHull_of_isRationalPolytope hC₀poly
  haveI : Finite ι := Finite.of_fintype ι
  let Γ : ι → RDivisor Y := fun i => Mori.RationalMap.transformDivisor φ (v i)
  have hΓmem : ∀ i, Γ i ∈ logCanonicalBoundaries sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ A.toRDivisor) (Vy : Set (RDivisor Y)) := by
    intro i
    have hvi : v i ∈ 𝒞 := hC₀sub (hvC₀ i)
    have hkl := (hN2prop (v i) hvi (hC₀close _ (hvC₀ i))).2
    obtain ⟨B, ⟨hBV, hBe⟩, hBeq⟩ := Set.mem_vadd_set.1 (h𝒞.subset hvi).1
    have hBeq' : A.toRDivisor + B = v i := hBeq
    have hB0 : 0 ≤ B := DivisorWithCoeffs.isEffective_iff_nonneg.1 hBe
    refine ⟨⟨Mori.RationalMap.transformDivisor φ B, ⟨?_, ?_⟩, ?_⟩, isLogPair_of_klt' hkl,
      isLogCanonical_of_klt' hkl⟩
    · show _ ∈ Finsupp.supported ℝ ℝ (S : Set (Mori.PrimeDivisor Y))
      rw [Finsupp.mem_supported]
      intro Q hQ
      refine hpushsupp B (fun P hP => ?_) Q (Finsupp.mem_support_iff.mp hQ)
      have h1 : (v i) P = A.toRDivisor P + B P := by rw [← hBeq']; rfl
      have h4 : (0 : ℝ) ≤ A.toRDivisor P := hAR0 P
      have h2 : (0 : ℝ) < B P := lt_of_le_of_ne (hB0 P) (Ne.symm hP)
      have h3 : (v i).coeff P ≠ 0 := by
        show (v i) P ≠ 0
        rw [h1]
        exact ne_of_gt (by linarith)
      exact hsupp (v i) hvi P h3
    · exact DivisorWithCoeffs.isEffective_iff_nonneg.2 (fun Q => by
        have := hnn B hB0 Q
        exact this)
    · show Mori.RationalMap.transformDivisor φ A.toRDivisor +ᵥ
        Mori.RationalMap.transformDivisor φ B = Γ i
      rw [vadd_eq_add, ← map_add, hBeq']
  have hhullEq : convexHull ℝ (Set.range Γ) =
      (Mori.RationalMap.transformDivisorₗ ℝ φ) '' C₀ := by
    rw [hhull, LinearMap.image_convexHull, ← Set.range_comp]
    rfl
  have hkltΘ : ∀ D ∈ C₀, IsKawamataLogTerminal sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ D) :=
    fun D hD => (hN2prop D (hC₀sub hD) (hC₀close D hD)).2
  have hZ : ∀ Θ ∈ convexHull ℝ (Set.range Γ), ∀ Z : Set Y, IsNonKltCentre sY Θ Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver πY
        (Mori.RationalMap.transformDivisor φ A.toRDivisor) : Set Y) := by
    intro Θ hΘ Z hZ
    rw [hhullEq] at hΘ
    obtain ⟨D, hD, rfl⟩ := hΘ
    exact absurd hZ (not_isNonKltCentre_of_klt (hkltΘ D hD) Z)
  obtain ⟨A', V', T, hgen, hV'fd, hTR, hTQ, hmain⟩ :=
    exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries hYp
      h𝒞.isProjectiveVariety_base hπY Vy hAY0 hAYbig Γ hΓmem hZ (J := Empty) (fun e => e.elim)
  obtain ⟨hA'e, hA'amp, hA'Q⟩ := isGeneralAmpleDivisor_facts hgen
  obtain ⟨T', hT'⟩ := exists_qdivisor_of_qLE
    (hTQ ⟨Mori.RationalMap.transformDivisor φ A, (transformDivisor_toRDivisor_Q φ A).symm⟩)
  let P' : Finset (Mori.PrimeDivisor Y) := S ∪ T'.support ∪ A'.support
  let W' : Set (RDivisor Y) :=
    ((Finsupp.supported ℝ ℝ (P' : Set (Mori.PrimeDivisor Y)) : Submodule ℝ (RDivisor Y)) :
      Set (RDivisor Y))
  have hW'rat : RDivisor.IsRationalAffineSubspace W' := isRationalAffineSubspace_supported P'
  let L : RDivisor X →ᵃ[ℝ] RDivisor Y :=
    { toFun := fun D => Mori.RationalMap.transformDivisor φ D + T
      linear := Mori.RationalMap.transformDivisorₗ ℝ φ
      map_vadd' := by
        intro p w
        show Mori.RationalMap.transformDivisor φ (w + p) + T =
          (Mori.RationalMap.transformDivisorₗ ℝ φ) w +
            (Mori.RationalMap.transformDivisor φ p + T)
        rw [map_add]
        rw [Mori.RationalMap.transformDivisorₗ_apply]
        abel }
  have hLapp : ∀ D, L D = Mori.RationalMap.transformDivisor φ D + T := fun D => rfl
  have hL : ∀ D : QDivisor X, D.toRDivisor ∈ C₀ →
      ∃ D' : QDivisor Y, L D.toRDivisor = D'.toRDivisor := by
    intro D _
    refine ⟨Mori.RationalMap.transformDivisor φ D + T', ?_⟩
    rw [hLapp, transformDivisor_toRDivisor_Q, map_add, hT']
  have hC''poly : RDivisor.IsRationalPolytope (L '' C₀) := hC₀poly.affine_image L hL
  have hC''main : ∀ D ∈ C₀, L D ∈ logCanonicalBoundaries sY n
      (Mori.RationalMap.transformDivisor φ K) A'.toRDivisor W' ∧
      IsKawamataLogTerminal sY n (Mori.RationalMap.transformDivisor φ K) (L D) := by
    intro D hD
    have hΘ : Mori.RationalMap.transformDivisor φ D ∈ convexHull ℝ (Set.range Γ) := by
      rw [hhullEq]; exact ⟨D, hD, rfl⟩
    obtain ⟨hmem, hcentre⟩ := hmain _ hΘ
    obtain ⟨⟨B', ⟨hB'V', hB'e⟩, hB'eq⟩, hpair, hlc⟩ := hmem
    have hB'W : B' ∈ W' := by
      show B' ∈ Finsupp.supported ℝ ℝ (P' : Set (Mori.PrimeDivisor Y))
      rw [Finsupp.mem_supported]
      intro Q hQ
      by_contra hQP
      apply Finsupp.mem_support_iff.1 hQ
      have e1 : A'.toRDivisor + B' = Mori.RationalMap.transformDivisor φ D + T := hB'eq
      have hQS : Q ∉ S := fun h => hQP (by simp [P', h])
      have hQT : Q ∉ T'.support := fun h => hQP (by simp [P', h])
      have hQA : Q ∉ A'.support := fun h => hQP (by simp [P', h])
      have a1 : (Mori.RationalMap.transformDivisor φ D) Q = 0 := by
        by_contra h
        exact hQS (hpushsupp D (fun P hP => hsupp D (hC₀sub hD) P hP) Q h)
      have a2 : T Q = 0 := by
        rw [← hT']
        have := Finsupp.notMem_support_iff.1 hQT
        show ((T'.coeff Q : ℚ) : ℝ) = 0
        rw [DivisorWithCoeffs.coeff_apply, this]; simp
      have a3 : A'.toRDivisor Q = 0 := by
        have := Finsupp.notMem_support_iff.1 hQA
        show ((A'.coeff Q : ℚ) : ℝ) = 0
        rw [DivisorWithCoeffs.coeff_apply, this]; simp
      have e2 := congrArg (fun F : RDivisor Y => F Q) e1
      simp only [Finsupp.add_apply, a1, a2, a3] at e2
      linarith
    refine ⟨⟨⟨B', ⟨hB'W, hB'e⟩, hB'eq⟩, hpair, hlc⟩, ?_⟩
    exact isKawamataLogTerminal_of_isNonKltCentre hlc hpair (hkltΘ D hD) hcentre
  -- Step 5: the ample model of `K_Y + Θ₀`
  haveI : IsDominant πY := hAYbig.2.1
  have hΘ₀ := hC''main Δ₀ hΔ₀C₀
  have hT0 : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        Mori.RationalMap.transformDivisor φ Δ₀ := by
    rw [map_add, transformDivisor_toRDivisor_aux']
  have hnef0 : IsRelativelyNef ℂ sY πY (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
      Mori.RationalMap.transformDivisor φ Δ₀) := by
    rw [← hT0]; exact hltm.isRelativelyNef
  have hTlin : (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) + L Δ₀
      ).RLinearlyEquivalentOver πY (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        Mori.RationalMap.transformDivisor φ Δ₀) :=
    rLE_of_sub_eq hTR (by rw [hLapp]; abel)
  have hnefΘ₀ : IsRelativelyNef ℂ sY πY
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) + L Δ₀) :=
    isRelativelyNef_of_weilNumEq hnef0 hTlin.isWeilNumericallyEquivalentOver
  obtain ⟨⟨B', ⟨-, hB'e⟩, hB'eq⟩, -⟩ := hΘ₀.1
  have hB'0 : 0 ≤ B' := DivisorWithCoeffs.isEffective_iff_nonneg.1 hB'e
  have hΘ₀eq : L Δ₀ = A'.toRDivisor + B' := hB'eq.symm
  have hΘ₀big : RDivisor.IsBigOver πY (L Δ₀) := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add (A := A'.toRDivisor) (B := B') hUv πY
      hgp hA'amp hB'0 ?_
    rw [hΘ₀eq]
    exact ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  have hdimC'' : affineDim ℝ (L '' C₀) ≤ d := by
    haveI : FiniteDimensional ℝ (vectorSpan ℝ C₀) :=
      finiteDimensional_vectorSpan_of_supp (Set.range E) (Set.finite_range _)
        (fun D hD => hsupp D hD.1)
    exact (affineDim_image_le L C₀).trans ((affineDim_mono hC₀sub).trans hd)
  obtain ⟨ε', hε', ιY, Yi, hYil, hYin, sYi, πYi, φi, hπYi, hcov⟩ :=
    stage_Z hT hYp h𝒞.isProjectiveVariety_base hYn' h𝒞.isNormalVariety_base hπY hA'e hA'amp hA'Q
      hW'rat hC''poly hdimC''
      (by rintro _ ⟨D, hD, rfl⟩; exact hC''main D hD) (⟨Δ₀, hΔ₀C₀, rfl⟩ : L Δ₀ ∈ L '' C₀)
      hΘ₀big hnefΘ₀
  -- Step 7: lifting to `X`
  haveI : φ.IsDominant := isDominant_of_isBirational' hbc.isBirational
  have key : ∀ Δ ∈ 𝒞, (∀ P, |Δ P - Δ₀ P| < min ε₃ ε') →
      (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π → ∃ i,
        RationalMap.IsLogTerminalModel sX (sYi i) π (πYi i) n K Δ (φ.comp (φi i)) := by
    intro Δ hΔ hclose hpsef
    have hΔC₀ : Δ ∈ C₀ := hC₀near Δ hΔ (fun P => (hclose P).trans_le (min_le_left _ _))
    have hclose₂ : ∀ P, |Δ P - Δ₀ P| < ε₂ := hC₀close Δ hΔC₀
    have hLΔ := hC''main Δ hΔC₀
    have hΘ𝒞 : L Δ ∈ L '' C₀ := ⟨Δ, hΔC₀, rfl⟩
    have hΘclose : ∀ Q, |L Δ Q - L Δ₀ Q| < ε' := by
      intro Q
      obtain ⟨P, -, hP⟩ := hcoeff Q
      have e : L Δ Q - L Δ₀ Q = Δ P - Δ₀ P := by
        rw [hLapp, hLapp]
        simp only [Finsupp.add_apply, hP]
        ring
      rw [e]
      exact (hclose P).trans_le (min_le_right _ _)
    have hQF : Fourfold.IsQFactorial (πY ≫ sU) := by rw [hπY]; exact hYQ
    have hpsefY := RationalMap.IsBirationalContractionOver.isPseudoEffectiveOver_transformDivisor
      hUq hQF hbc hpsef
    have hΓeq : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) =
        Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
          Mori.RationalMap.transformDivisor φ Δ := by
      rw [map_add, transformDivisor_toRDivisor_aux']
    rw [hΓeq] at hpsefY
    have hlinΔ : (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) + L Δ
        ).RLinearlyEquivalentOver πY ((1 : ℝ) • (Divisor.toRDivisor
          (Mori.RationalMap.transformDivisor φ K) + Mori.RationalMap.transformDivisor φ Δ)) := by
      rw [one_smul]
      exact rLE_of_sub_eq hTR (by rw [hLapp]; abel)
    have hpsefΘ : (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        L Δ).IsPseudoEffectiveOver πY :=
      RDivisor.IsPseudoEffectiveOver.of_rLinearlyEquivalentOver_smul hYn'.1 hUq hπY hpsefY
        one_pos hlinΔ
    obtain ⟨i, hi⟩ := hcov.exists_isLogTerminalModel (L Δ) ⟨hΘ𝒞, hΘclose⟩ hpsefΘ
    refine ⟨i, ?_⟩
    haveI := hYil i
    haveI := hYin i
    have hkltΓ := hkltΘ Δ hΔC₀
    have hN : IsWeilNumericallyEquivalentOver ℂ sY πY
        (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) + L Δ)
        ((1 : ℝ) • (Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
          Mori.RationalMap.transformDivisor φ Δ)) :=
      hlinΔ.isWeilNumericallyEquivalentOver
    have hi' := (RationalMap.isLogTerminalModel_iff_of_isWeilNumericallyEquivalentOver hYq hUq hπY
      (hπYi i) hLΔ.2 hkltΓ one_pos hN (φi i)).1 hi
    exact RationalMap.IsLogTerminalModel.comp_of_isLogDiscrepancy_lt hXq hYq hUq h𝒞.comp_eq hπY
      (hπYi i) hbc hklt₀.2.1 (h𝒞.isKawamataLogTerminal Δ (hC₀sub hΔC₀)).isDivisoriallyLogTerminal
      (h𝒞.isKawamataLogTerminal Δ (hC₀sub hΔC₀)).2.2.1 hkltΓ.isDivisoriallyLogTerminal θ hθ
      (hN2prop Δ (hC₀sub hΔC₀) hclose₂).1 hi'
  refine ⟨min ε₃ ε', lt_min hε₃ hε',
    {i : ιY // ∃ Δ ∈ 𝒞, (∀ P, |Δ P - Δ₀ P| < min ε₃ ε') ∧
      (Divisor.toRDivisor K + Δ).IsPseudoEffectiveOver π ∧
      RationalMap.IsLogTerminalModel sX (sYi i) π (πYi i) n K Δ (φ.comp (φi i))},
    fun i => Yi i.1, fun i => hYil i.1, fun i => hYin i.1, fun i => sYi i.1, fun i => πYi i.1,
    fun i => φ.comp (φi i.1), fun i => hπYi i.1, ?_⟩
  haveI := hcov.finite
  refine ⟨?_, fun i => hcov.isNormalVariety i.1, fun i => hcov.isGrothendieckProjective i.1,
    fun i => ?_, fun i => ?_, ?_⟩
  · exact Finite.of_injective Subtype.val Subtype.val_injective
  · obtain ⟨Δ, -, -, -, hlt⟩ := i.2
    exact hlt.isNegative.isBirationalContractionOver.isBirational
  · obtain ⟨Δ, -, -, -, hlt⟩ := i.2
    exact hlt.isNegative.isBirationalContractionOver.isOver
  · rintro Δ ⟨hΔ, hclose⟩ hpsef
    obtain ⟨i, hi⟩ := key Δ hΔ hclose hpsef
    exact ⟨⟨i, Δ, hΔ, hclose, hpsef, hi⟩, hi⟩

end MMP.BCHM
