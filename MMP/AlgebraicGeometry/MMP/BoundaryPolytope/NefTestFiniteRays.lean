module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.ConeDecompositionNearAdjoint
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.NefTestConeDecomposition
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.PolytopeCoordinates
public import MMP.Analysis.Convex.Polyhedron.CompactLocalInequalities
public import MMP.AlgebraicGeometry.Positivity.Ample.CartierIntermediateBase

/-!
# Finitely many rational curves test nefness on Shokurov's polytope

Let `π : X ⟶ U` be a morphism of complex projective varieties with `X` normal, `V` a rational
affine subspace of the `ℝ`-divisors on `X`, `A` an effective `π`-ample `ℚ`-divisor, and suppose
that some pair `(X, Δ₀)` is Kawamata log terminal. Then there are finitely many rational curves
`Σ₁, …, Σ_N ⊆ X` contracted by `π` such that, for every `Δ ∈ 𝓛_A(V)`, the divisor `K_X + Δ` is
nef over `U` if and only if `(K_X + Δ) · Σᵢ ≥ 0` for `i = 1, …, N`.

Near each point `x ∈ 𝓛_A(V)` the cone theorem with an ample part gives finitely many curves which
test nefness of `K_X + Δ` for `Δ ∈ 𝓛_A(V)` close to `x`; as `𝓛_A(V)` is a rational polytope, hence
compact, finitely many of these neighbourhoods cover it.

## Main results

* `BCHM.exists_isRationalCurve_forall_mem_logCanonicalBoundaries_isRelativelyNef_iff`:
  finitely many rational curves contracted by `π` test nefness of `K_X + Δ` over `U` for every
  `Δ ∈ 𝓛_A(V)`.

## Implementation notes

The varieties are over `ℂ`, in universe `0`, and log canonicity, klt-ness and `𝓛_A(V)` are taken
with respect to a fixed canonical divisor `K` of `X` of dimension `n`. A rational curve `Σ` is a
`Mori.ProperCurve` whose closure is a rational curve in the sense of `Mori.IsRationalCurve`. The
condition `(K_X + Δ) · Σ ≥ 0` is stated for every presentation `K_X + Δ = ∑ⱼ rⱼ Lⱼ` by Cartier
divisors and every value `Flips.IsRIntersectionNumber` it computes; intersection numbers do not
depend on the presentation.

[BCHM] asks `A` to be `ℚ`-Cartier and `U` to be normal. A `ℚ`-divisor which is `π`-ample in the
sense of `Flips.IsRelativelyAmple` is `ℝ`-Cartier, hence `ℚ`-Cartier, so this is not a
hypothesis. Normality of `U` is also not a hypothesis: replacing `U` by the base `Z` of the Stein
factorization `X ⟶ Z ⟶ U` of `π`, which is a normal projective variety, changes neither the curves
contracted by `π`, nor nefness over the base, nor relative ampleness of `A`, so one may assume `U`
normal.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Theorem 3.11.1
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Helpers

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X]
  [QuasiCompact sX]

/-- `0` is `ℝ`-Cartier. -/
private theorem isCartierCombination_zero : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

/-- `ℝ`-Cartier divisors form a real vector space. -/
private theorem isCartierCombination_add_smul {D N : RDivisor X}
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

/-- Every `ℝ`-divisor is Weil numerically equivalent over `U` to itself. -/
private theorem isWeilNumericallyEquivalentOver_refl {U : Scheme.{0}} (π : X ⟶ U)
    (D : RDivisor X) : IsWeilNumericallyEquivalentOver ℂ sX π D D := by
  show IsNumericallyTrivialOver ℂ sX π (D - D)
  rw [sub_self]
  exact ⟨isCartierCombination_zero, isCartierCombination_zero,
    fun C _ _ r₁ L₁ x₁ _ r₂ L₂ x₂ h₁ h₂ =>
      (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 0 r₁ L₁ r₂ L₂ x₁ x₂ h₁ h₂⟩

open Classical in
/-- A chosen value of the intersection number `D · C` (junk if `D` has none). -/
private noncomputable def num (C : ProperCurve sX) (D : RDivisor X) : ℝ :=
  if h : ∃ x : ℝ, ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsRIntersectionNumber ℂ sX D r L C x then h.choose else 0

/-- An `ℝ`-Cartier divisor has an intersection number with a proper curve, realised by some
presentation, and every presentation computes the same number. -/
private theorem num_spec {D : RDivisor X} (hD : IsCartierCombination D) (C : ProperCurve sX) :
    (∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsRIntersectionNumber ℂ sX D r L C (num C D)) ∧
    ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
      IsRIntersectionNumber ℂ sX D r L C x → x = num C D := by
  have hex : ∃ x : ℝ, ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsRIntersectionNumber ℂ sX D r L C x := by
    obtain ⟨m, r, L, hL, hDeq⟩ := hD
    choose d hd using fun j => exists_isCartierIntersectionNumber (k := ℂ) C (L j) (hL j)
    exact ⟨_, m, r, L, hL, d, hDeq, hd, rfl⟩
  have hnum : num C D = hex.choose := by
    unfold num; rw [dif_pos hex]
  have hspec := hex.choose_spec
  refine ⟨?_, fun m r L x hx => ?_⟩
  · rwa [hnum]
  · obtain ⟨m', r', L', h'⟩ := hspec
    rw [hnum]
    exact (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 D r L r' L' x _ hx h'

end Helpers

section Coordinates

variable {X : Scheme.{0}} {r : ℕ}

/-- The `ℝ`-divisor with coefficients `y i` along `E i` and `0` elsewhere. -/
private noncomputable def coordDivisor (E : Fin r → Mori.PrimeDivisor X) :
    (Fin r → ℝ) →ₗ[ℝ] RDivisor X :=
  Fintype.linearCombination ℝ fun i => (Finsupp.single (E i) (1 : ℝ) : RDivisor X)

open Classical in
private theorem coordDivisor_apply (E : Fin r → Mori.PrimeDivisor X) (y : Fin r → ℝ)
    (P : Mori.PrimeDivisor X) :
    coordDivisor E y P = ∑ i, if E i = P then y i else 0 := by
  simp [coordDivisor, Fintype.linearCombination_apply, Finsupp.finset_sum_apply,
    Finsupp.single_apply]

open Classical in
private theorem coordDivisor_coord {E : Fin r → Mori.PrimeDivisor X} (hE : Function.Injective E)
    {Δ : RDivisor X} (hΔ : ∀ Γ, Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E) :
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

/-- Coordinate divisors of the span of differences of boundaries `Δ ∈ S`, with `K + Δ`
`ℝ`-Cartier, are `ℝ`-Cartier. -/
private theorem isCartierCombination_coordDivisor_of_mem_span
    [IsLocallyNoetherian X] [IsNormal X] {E : Fin r → Mori.PrimeDivisor X}
    (hE : Function.Injective E) (K : Divisor X) {S : Set (RDivisor X)}
    (hsupp : ∀ Δ ∈ S, ∀ Γ, Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    (hS : ∀ Δ ∈ S, IsCartierCombination (Divisor.toRDivisor K + Δ)) {z : Fin r → ℝ}
    (hz : z ∈ Submodule.span ℝ {z | ∃ y ∈ (fun Δ i => Δ.coeff (E i)) '' S,
      ∃ y' ∈ (fun Δ i => Δ.coeff (E i)) '' S, z = y - y'}) :
    IsCartierCombination (coordDivisor E z) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨_, ⟨Δ, hΔ, rfl⟩, _, ⟨Δ', hΔ', rfl⟩, rfl⟩ := hz
    rw [map_sub, coordDivisor_coord hE (hsupp Δ hΔ), coordDivisor_coord hE (hsupp Δ' hΔ')]
    have := isCartierCombination_add_smul (hS Δ hΔ) (hS Δ' hΔ') (-1)
    convert this using 1
    module
  | zero => rw [map_zero]; exact isCartierCombination_zero
  | add a b _ _ ha hb =>
    rw [map_add]
    simpa using isCartierCombination_add_smul ha hb 1
  | smul a z _ hz =>
    rw [map_smul]
    simpa using isCartierCombination_add_smul isCartierCombination_zero hz a

end Coordinates

section Compact

private theorem isCompact_of_isRationalPolytope {r : ℕ} {P : Set (Fin r → ℝ)}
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

end Compact

section Linear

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

end Linear

section Local

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- Rational curves contracted by `π`. -/
private abbrev RatContracted (sX : X ⟶ Spec (.of ℂ)) (π : X ⟶ U) :=
  {C : ProperCurve sX // C.IsContractedBy π ∧ IsRationalCurve sX
    (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({C.point} : Set X)))}

/-- Near a point of `𝓛_A(V)`, finitely many curves test nefness. -/
private theorem exists_local [IsNormal U]
    (hX : MMP.Mori.IsProjectiveVariety ℂ sX) (hU : MMP.Mori.IsProjectiveVariety ℂ sU)
    (π : X ⟶ U) (hπ : π ≫ sU = sX) {V : Set (RDivisor X)} {A : QDivisor X}
    (hA : IsRelativelyAmple π (QDivisor.toRDivisor A)) (hA₀ : A.IsEffective) {n : ℕ}
    {K : Divisor X} {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀)
    {r : ℕ} {E : Fin r → Mori.PrimeDivisor X} (hE : Function.Injective E)
    (hsupp : ∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V, ∀ Γ,
      Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E)
    {x : RDivisor X} (hx : x ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ s : Finset (RatContracted sX π),
      ∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
        dist (fun i => Δ.coeff (E i)) (fun i => x.coeff (E i)) < ε →
        (∀ C ∈ s, 0 ≤ num C.1 (Divisor.toRDivisor K + Δ)) →
        IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + Δ) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hX.toIsVariety
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hU.toIsVariety
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  haveI : IsProper π := by
    have : IsProper (π ≫ sU) := by
      rw [hπ]
      exact isProper_of_isProjectiveMorphism _ hX.isProjective
    exact IsProper.of_comp π sU
  set Lset := logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V with hLset
  let c : RDivisor X → (Fin r → ℝ) := fun Δ i => Δ.coeff (E i)
  obtain ⟨m, b, hbmem, hbε⟩ := exists_basis_coords (c '' Lset)
  let e : Fin m → RDivisor X := fun k => coordDivisor E (b k)
  have he : ∀ k, IsCartierCombination (e k) := fun k =>
    isCartierCombination_coordDivisor_of_mem_span hE K (S := Lset) hsupp
      (fun Δ hΔ => hΔ.2.2.2.2.1) (hbmem k)
  obtain ⟨B, hB, hxB⟩ := Set.mem_vadd_set.1 hx.1
  have hxeq : x = QDivisor.toRDivisor A + B := by rw [← hxB]; rfl
  have hlc : IsLogCanonical sX n K (QDivisor.toRDivisor A + B) := hxeq ▸ hx.2.2
  have hA0' : 0 ≤ QDivisor.toRDivisor A := fun P => by
    have := hA₀ P
    show (0 : ℝ) ≤ ((A P : ℚ) : ℝ)
    exact_mod_cast this
  have hB0 : 0 ≤ B := hB.2
  obtain ⟨Ξ₁, hΞ₁, ι₀, hfin, C, hC, hrat, hcone, δ, hδ, hpert⟩ :=
    IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_and_isRelativelyAmple hX hU π hπ
      hlc hA0' hA hB0 hΔ₀
      (L := Divisor.toRDivisor K + (QDivisor.toRDivisor A + B))
      (isWeilNumericallyEquivalentOver_refl π _) e he
  obtain ⟨ε, hε, hεprop⟩ := hbε δ hδ
  haveI := Fintype.ofFinite ι₀
  refine ⟨ε, hε, Finset.univ.image (fun j => (⟨C j, hC j, hrat j⟩ : RatContracted sX π)), ?_⟩
  intro Δ hΔ hdist hnum
  obtain ⟨σ, hσ, hsum⟩ := hεprop (c Δ) ⟨Δ, hΔ, rfl⟩ (c x) ⟨x, hx, rfl⟩ hdist
  have hΔx : Δ = x + ∑ k, σ k • e k := by
    have h1 := congrArg (coordDivisor E) hsum
    rw [map_sub, map_sum] at h1
    simp only [map_smul] at h1
    rw [coordDivisor_coord hE (hsupp Δ hΔ), coordDivisor_coord hE (hsupp x hx)] at h1
    rw [← h1]
    abel
  obtain ⟨H, hH, hHeq⟩ := hpert σ hσ
  obtain ⟨p, ρ, M, hM, hD⟩ := hΞ₁
  have hMH : IsWeilNumericallyEquivalentOver ℂ sX π
      (Divisor.toRDivisor K + Δ - (Divisor.toRDivisor K + Ξ₁)) H := by
    have : Divisor.toRDivisor K + Δ - (Divisor.toRDivisor K + Ξ₁) =
        Divisor.toRDivisor K + (QDivisor.toRDivisor A + B) + ∑ i, σ i • e i -
          (Divisor.toRDivisor K + Ξ₁) := by
      rw [hΔx, hxeq]
      abel
    rw [this]
    exact hHeq
  have hD' : Divisor.toRDivisor K + Ξ₁ = ∑ i, ρ i • Divisor.toRDivisor (M i) := hD
  have hnef := isRelativelyNef_iff_of_relativeClosedConeOfCurves_eq_add_hull (k := ℂ) hXv hUv
    π hπ ρ M hM hD' C hC (hcone p ρ M hM hD') hH hMH
  have hc : IsCartierCombination (Divisor.toRDivisor K + Δ) := hΔ.2.2.2.2.1
  refine hnef.2 (fun j m' s N x' hx' => ?_)
  have hmem : (⟨C j, hC j, hrat j⟩ : RatContracted sX π) ∈
      Finset.univ.image (fun j => (⟨C j, hC j, hrat j⟩ : RatContracted sX π)) :=
    Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hx2 : x' = num (C j) (Divisor.toRDivisor K + Δ) :=
    (num_spec (sX := sX) hc (C j)).2 m' s N x' hx'
  have h3 := hnum _ hmem
  rw [hx2]
  exact h3

end Local

/-- Finitely many rational curves contracted by `π` test nefness on `𝓛_A(V)`, when the base `U`
is normal. -/
private theorem core
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsNormal U] (hX : MMP.Mori.IsProjectiveVariety ℂ sX)
    (hU : MMP.Mori.IsProjectiveVariety ℂ sU) (π : X ⟶ U) (hπ : π ≫ sU = sX)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V) {A : QDivisor X}
    (hA : IsRelativelyAmple π (QDivisor.toRDivisor A)) (hA₀ : A.IsEffective) {n : ℕ}
    {K : Divisor X} {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) :
    ∃ (N : ℕ) (S : Fin N → ProperCurve sX),
      (∀ i, (S i).IsContractedBy π) ∧
      (∀ i, IsRationalCurve sX
        (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({(S i).point} : Set X)))) ∧
      ∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
        (IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + Δ) ↔
          ∀ (i : Fin N) (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
            IsRIntersectionNumber ℂ sX (Divisor.toRDivisor K + Δ) r L (S i) x → 0 ≤ x) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hX.toIsVariety
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  obtain ⟨p, D₀, D, hVeq⟩ := hV
  obtain ⟨r, E, hEinj, -, -, -, hsupp, hpoly⟩ :=
    exists_coeff_isRationalPolytope_logCanonicalBoundaries (sX := sX) hXq D₀ D hVeq n K A
  set L := logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V with hL
  let c : RDivisor X → (Fin r → ℝ) := fun Δ i => Δ.coeff (E i)
  have hPc : IsCompact (c '' L) := isCompact_of_isRationalPolytope hpoly
  let Qset : Set (Fin r → ℝ) :=
    c '' {Δ ∈ L | IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + Δ)}
  let ν : RatContracted sX π → (Fin r → ℝ) → ℝ := fun C y =>
    num C.1 (Divisor.toRDivisor K + coordDivisor E y)
  have hcoord : ∀ Δ ∈ L, coordDivisor E (c Δ) = Δ :=
    fun Δ hΔ => coordDivisor_coord hEinj (hsupp Δ hΔ)
  have hQP : Qset ⊆ c '' L := Set.image_mono (fun Δ hΔ => hΔ.1)
  have hQ : ∀ C, ∀ y ∈ Qset, 0 ≤ ν C y := by
    rintro C _ ⟨Δ, ⟨hΔ, hnef⟩, rfl⟩
    show 0 ≤ num C.1 (Divisor.toRDivisor K + coordDivisor E (c Δ))
    rw [hcoord Δ hΔ]
    have hcart : IsCartierCombination (Divisor.toRDivisor K + Δ) := hΔ.2.2.2.2.1
    obtain ⟨m', r', L', hL', hDeq, hnn⟩ := hnef
    choose d hd using fun j => exists_isCartierIntersectionNumber (k := ℂ) C.1 (L' j) (hL' j)
    have hx : IsRIntersectionNumber ℂ sX (Divisor.toRDivisor K + Δ) r' L' C.1
        (∑ j, r' j * d j) := ⟨hL', d, hDeq, hd, rfl⟩
    rw [← (num_spec hcart C.1).2 m' r' L' _ hx]
    exact hnn C.1 C.2.1 _ hx
  have hloc : ∀ y ∈ c '' L, ∃ O : Set (Fin r → ℝ), IsOpen O ∧ y ∈ O ∧
      ∃ s : Finset (RatContracted sX π),
      ∀ y' ∈ c '' L ∩ O, (∀ C ∈ s, 0 ≤ ν C y') → y' ∈ Qset := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ε, hε, s, hs⟩ := exists_local hX hU π hπ hA hA₀ hΔ₀ hEinj hsupp hx
    refine ⟨Metric.ball (c x) ε, Metric.isOpen_ball, Metric.mem_ball_self hε, s, ?_⟩
    rintro _ ⟨⟨Δ, hΔ, rfl⟩, hball⟩ hnn
    refine ⟨Δ, ⟨hΔ, hs Δ hΔ (Metric.mem_ball.1 hball) ?_⟩, rfl⟩
    intro C hC
    have h := hnn C hC
    change 0 ≤ num C.1 (Divisor.toRDivisor K + coordDivisor E (c Δ)) at h
    rwa [hcoord Δ hΔ] at h
  obtain ⟨t, ht⟩ := exists_finset_eq_setOf_forall_nonneg_of_isCompact hPc hQP ν hQ hloc
  refine ⟨t.card, fun i => (t.equivFin.symm i).1.1, fun i => (t.equivFin.symm i).1.2.1,
    fun i => (t.equivFin.symm i).1.2.2, ?_⟩
  intro Δ hΔ
  have hcart : IsCartierCombination (Divisor.toRDivisor K + Δ) := hΔ.2.2.2.2.1
  constructor
  · intro hnef i m' r' L' x hx
    have hy : c Δ ∈ Qset := ⟨Δ, ⟨hΔ, hnef⟩, rfl⟩
    rw [ht] at hy
    have h1 := hy.2 (t.equivFin.symm i).1 (t.equivFin.symm i).2
    change 0 ≤ num (t.equivFin.symm i).1.1 (Divisor.toRDivisor K + coordDivisor E (c Δ)) at h1
    rw [hcoord Δ hΔ] at h1
    rw [(num_spec hcart _).2 m' r' L' x hx]
    exact h1
  · intro h
    have hy : c Δ ∈ Qset := by
      rw [ht]
      refine ⟨⟨Δ, hΔ, rfl⟩, fun C hC => ?_⟩
      show 0 ≤ num C.1 (Divisor.toRDivisor K + coordDivisor E (c Δ))
      rw [hcoord Δ hΔ]
      obtain ⟨m', r', L', hspec⟩ := (num_spec hcart C.1).1
      refine h (t.equivFin ⟨C, hC⟩) m' r' L' _ ?_
      simp only [Equiv.symm_apply_apply]
      exact hspec
    obtain ⟨Δ', ⟨hΔ', hnef⟩, hΔ'eq⟩ := hy
    have : Δ' = Δ := by rw [← hcoord Δ' hΔ', hΔ'eq, hcoord Δ hΔ]
    rw [← this]
    exact hnef

/-- Relative ampleness over a base through which `π` factors. -/
private theorem isRelativelyAmple_of_comp {X Z U : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] (f : X ⟶ Z) (g : Z ⟶ U)
    {D : RDivisor X} (hD : IsRelativelyAmple (f ≫ g) D) : IsRelativelyAmple f D := by
  obtain ⟨m, r, L, hm, hr, hamp, hDeq⟩ := hD
  exact ⟨m, r, L, hm, hr, fun j => isRelativelyAmpleCartier_of_isRelativelyAmpleCartier_comp f g
    (hamp j), hDeq⟩

/-- **Finitely many rational curves test nefness on `𝓛_A(V)`.** Let `π : X ⟶ U` be a morphism of
complex projective varieties with `X` normal, `V` a rational affine subspace of the `ℝ`-divisors
on `X`, `A` an effective `π`-ample `ℚ`-divisor and `(X, Δ₀)` a Kawamata log terminal pair (for
the canonical divisor `K` of dimension `n`). Then there are finitely many rational curves
`S 0, …, S (N - 1)` contracted by `π` such that for every `Δ ∈ 𝓛_A(V)`, `K + Δ` is nef over `U`
if and only if every intersection number `(K + Δ) · S i` is nonnegative. -/
@[mmp "lem_bcv_polytopal_finite_rays"]
public theorem exists_isRationalCurve_forall_mem_logCanonicalBoundaries_isRelativelyNef_iff
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : MMP.Mori.IsProjectiveVariety ℂ sX)
    (hU : MMP.Mori.IsProjectiveVariety ℂ sU) (π : X ⟶ U) (hπ : π ≫ sU = sX)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V) {A : QDivisor X}
    (hA : IsRelativelyAmple π (QDivisor.toRDivisor A)) (hA₀ : A.IsEffective) {n : ℕ}
    {K : Divisor X} {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) :
    ∃ (N : ℕ) (S : Fin N → ProperCurve sX),
      (∀ i, (S i).IsContractedBy π) ∧
      (∀ i, IsRationalCurve sX
        (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({(S i).point} : Set X)))) ∧
      ∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor A) V,
        (IsRelativelyNef ℂ sX π (Divisor.toRDivisor K + Δ) ↔
          ∀ (i : Fin N) (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
            IsRIntersectionNumber ℂ sX (Divisor.toRDivisor K + Δ) r L (S i) x → 0 ≤ x) := by
  classical
  haveI := hX
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hX.toIsVariety
  haveI : LocallyOfFiniteType sU := hU.toIsVariety.toLocallyOfFiniteType
  haveI : IsProper π := by
    have : IsProper (π ≫ sU) := by rw [hπ]; infer_instance
    exact IsProper.of_comp π sU
  obtain ⟨Z, h, g, ⟨hS⟩, hhP, -, -, -, hgF, hZvar, hZproj, hZnorm, -, hcontr⟩ :=
    MMP.Resolution.Bridges.exists_steinFactorization_of_isVariety sX sU π hπ
  have hcomp : h ≫ g = π := hS.comp
  haveI : IsNormal Z := hZnorm inferInstance
  have hZp : MMP.Mori.IsProjectiveVariety ℂ (g ≫ sU) := hZproj hU.isProjective
  haveI : IsProper h := hhP
  have hπ' : h ≫ g ≫ sU = sX := by rw [← Category.assoc, hcomp, hπ]
  have hA' : IsRelativelyAmple h (QDivisor.toRDivisor A) :=
    isRelativelyAmple_of_comp h g (by rw [hcomp]; exact hA)
  obtain ⟨N, S, hS1, hS2, hS3⟩ := core hX hZp h hπ' hV hA' hA₀ hΔ₀
  refine ⟨N, S, fun i => (hcontr _).2 (hS1 i), hS2, fun Δ hΔ => ?_⟩
  have hnef : ∀ D : RDivisor X, IsRelativelyNef ℂ sX π D ↔ IsRelativelyNef ℂ sX h D := by
    intro D
    simp only [IsRelativelyNef, hcontr]
  exact (hnef _).trans (hS3 Δ hΔ)

end MMP.BCHM
