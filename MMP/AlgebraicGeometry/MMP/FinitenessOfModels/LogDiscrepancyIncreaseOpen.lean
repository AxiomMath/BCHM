module
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Morphisms.Birational.Representatives
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancySegment

/-!
# The strict increase of log discrepancies under a birational contraction is an open condition

Let `k` be a perfect field, `X` and `Y` normal varieties over `k` with function fields `k(X)` and
`k(Y)`, `U` a scheme, and `φ : X ⤏ Y` a birational contraction over `U` with `Y` `ℚ`-factorial.
Let `K_X` be a canonical divisor of `X` and `𝒦` a finite-dimensional affine subspace of
`ℝ`-divisors on `X`; the canonical divisor of `Y` is `K_Y = φ_* K_X`. For a prime divisor `F` of
`X` with divisorial valuation `ord_F` of `k(X)`, which `φ` makes a valuation of `k(Y)` as well,
and an `ℝ`-divisor `Ξ` on `X`, write `a_ℓ(ord_F, X, Ξ)` and `a_ℓ(ord_F, Y, φ_* Ξ)` for the log
discrepancies of `ord_F` with respect to the pairs `(X, Ξ)` and `(Y, φ_* Ξ)`. If `Δ ∈ 𝒦` satisfies
`a_ℓ(ord_F, X, Δ) < a_ℓ(ord_F, Y, φ_* Δ)` for every `φ`-exceptional prime divisor `F` of `X`, then
there is `ε > 0` such that `a_ℓ(ord_F, X, Ξ) < a_ℓ(ord_F, Y, φ_* Ξ)` for every `φ`-exceptional
prime divisor `F` of `X` and every `Ξ ∈ 𝒦` with `‖Ξ - Δ‖ < ε`, where `‖Ξ - Δ‖` is the maximum of
the absolute values of the coefficients of `Ξ - Δ`.

## Main results

* `BCHM.RationalMap.IsBirationalContractionOver.exists_pos_forall_isLogDiscrepancy_lt`:
  the strict increase of the log discrepancies of the `φ`-exceptional prime divisors is an open
  condition on the boundary in a finite-dimensional affine space of `ℝ`-divisors.

## Implementation notes

* The function fields are identified by a ring map `θ : k(Y) → k(X)` such that `Spec θ`, followed
  by the generic point of `Y`, is the restriction of `φ` to the generic point of `X`; the valuation
  `ord_F` of `k(X)` is the valuation `ord_F ∘ θ` of `k(Y)`.
* Log discrepancies are values of the predicate `Flips.IsLogDiscrepancy`, and the inequality is
  asked of every pair of values, as in
  `BCHM.RationalMap.IsBirationalContractionOver.isNegative_iff_forall_isLogDiscrepancy_lt`.
  Over a perfect field the values are unique when they exist.
* As `Ξ - Δ` has finite support, `‖Ξ - Δ‖ < ε` is written `|Ξ P - Δ P| < ε` for every prime
  divisor `P`. Any other norm gives an equivalent statement, the direction space of `𝒦` being
  finite-dimensional.
* [BCHM] asks that `K_X + Ξ` be `ℝ`-Cartier for every `Ξ ∈ 𝒦`; only `K_X + Δ` is assumed
  `ℝ`-Cartier here. For the other `Ξ` this is part of the assertion that a given real number is
  the log discrepancy `a_ℓ(ord_F, X, Ξ)`.
* [BCHM] takes `X` and `Y` projective over `ℂ`. Projectivity only serves to give `ord_F` a
  centre on `Y`, which is part of the assertion that a given real number is the log discrepancy
  `a_ℓ(ord_F, Y, φ_* Ξ)`; it is not assumed, and the base field is any perfect field `k`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.BCHM.RationalMap.IsBirationalContractionOver

open MMP.Mori MMP.Flips TopologicalSpace

/-- A birational map of integral schemes has only finitely many exceptional prime divisors: the
generic point of a prime divisor meeting the open set on which a representative is an open
immersion is not exceptional, and the other prime divisors have generic points among the finitely
many points of coheight one outside this open set. -/
private theorem finite_setOf_isExceptional {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [CompactSpace X] {φ : X.RationalMap Y}
    (hφ : Mori.RationalMap.IsBirational φ) :
    {F : Mori.PrimeDivisor X | Mori.RationalMap.IsExceptional φ F}.Finite := by
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨g, hg⟩ := φ.exists_rep
  obtain ⟨W, hWg, hWne, hoi⟩ := hφ.exists_isOpenImmersion_homOfLE_comp g hg
  have hη : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
  refine Set.Finite.of_finite_image
    ((MMP.Mori.finite_coheight_eq_one_mem_closure_notMem (genericPoint X) W hη).subset ?_)
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective.injOn
  rintro - ⟨F, hF, rfl⟩
  refine ⟨by rw [(genericPoint_spec X).def]; trivial, fun hmem => ?_, F.coheight_genericPoint⟩
  have hmg : F.genericPoint ∈ g.domain := hWg hmem
  rcases hF with hF | ⟨-, hF⟩
  · exact hF (Mori.RationalMap.definedAt_iff.mpr ⟨g, hmg, hg⟩)
  · have hFs : F.genericPoint ∈ (F.idealSheaf.support : Set X) := by
      change F.genericPoint ∈ F.support
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have hsub : closure {g.hom ⟨F.genericPoint, hmg⟩} ⊆
        (Mori.RationalMap.transform φ F.idealSheaf.support : Set Y) :=
      closure_minimal (Set.singleton_subset_iff.mpr
        (Mori.RationalMap.image_subset_transform g hg _ ⟨⟨F.genericPoint, hmg⟩, hFs, rfl⟩))
        (Mori.RationalMap.transform φ F.idealSheaf.support).isClosed
    have h2 := Mori.le_closedsCodimension_iff.mp hF
      (IrreducibleCloseds.closureSingleton (g.hom ⟨F.genericPoint, hmg⟩)) hsub
    rw [codimension_eq_coheight, show IrreducibleCloseds.closureSingleton
      (g.hom ⟨F.genericPoint, hmg⟩) =
      (irreducibleSetEquivPoints (α := Y)).symm (g.hom ⟨F.genericPoint, hmg⟩) from rfl,
      Order.coheight_orderIso] at h2
    have h3 : Order.coheight (g.hom ⟨F.genericPoint, hmg⟩) = 1 := by
      have e1 := coheight_eq_of_isOpenImmersion (x := (⟨F.genericPoint, hmem⟩ : W))
        (X.homOfLE hWg ≫ g.hom)
      have e2 := coheight_eq_of_isOpenImmersion (x := (⟨F.genericPoint, hmem⟩ : W)) W.ι
      have e3 : (X.homOfLE hWg ≫ g.hom) (⟨F.genericPoint, hmem⟩ : W) =
          g.hom ⟨F.genericPoint, hmg⟩ := by
        refine (Scheme.Hom.comp_apply _ _ _).trans (congrArg g.hom (Subtype.ext ?_))
        exact Scheme.homOfLE_apply _ _
      rw [← e3]
      exact (e1.trans e2.symm).trans F.coheight_genericPoint
    rw [h3] at h2
    exact absurd h2 (by decide)

/-- A linear form on a finite-dimensional space of finitely supported real functions is bounded by
the supremum of the absolute values of the coordinates. -/
private theorem exists_abs_le_mul_of_linear {P : Type*} (W : Submodule ℝ (P →₀ ℝ))
    [FiniteDimensional ℝ W] (ℓ : W →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ), 0 ≤ ε → ∀ v : W, (∀ p, |(v : P →₀ ℝ) p| ≤ ε) →
      |ℓ v| ≤ C * ε := by
  classical
  let b := Module.finBasis ℝ W
  let S : Finset P := Finset.univ.biUnion fun i => ((b i : W) : P →₀ ℝ).support
  have hS : ∀ v : W, ((v : W) : P →₀ ℝ).support ⊆ S := by
    intro v
    have h := congrArg (fun w : W => (w : P →₀ ℝ)) (b.sum_repr v)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    rw [← h]
    exact Finsupp.support_finset_sum.trans
      (Finset.biUnion_mono fun i _ => Finsupp.support_smul)
  let T : W →ₗ[ℝ] (S → ℝ) :=
    LinearMap.pi fun p : S => (Finsupp.lapply p.1) ∘ₗ W.subtype
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    refine Subtype.ext (Finsupp.ext fun p => ?_)
    by_cases hp : p ∈ S
    · exact congrFun hv ⟨p, hp⟩
    · simpa using fun h => hp (hS v (Finsupp.mem_support_iff.mpr h))
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective T hT
  let ℓ' : (S → ℝ) →ₗ[ℝ] ℝ := ℓ ∘ₗ g
  let ℓ'' : (S → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ'
  refine ⟨‖ℓ''‖, norm_nonneg _, fun ε hε v hv => ?_⟩
  have h1 : ℓ v = ℓ'' (T v) := by
    change ℓ v = ℓ (g (T v))
    rw [← LinearMap.comp_apply g T, hg]
    rfl
  have h2 : ‖T v‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε).mpr fun p => hv p.1
  rw [h1, ← Real.norm_eq_abs]
  exact (ℓ''.le_opNorm _).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))

/-- A function on an affine subspace which is affine along every line through two of its points
is the sum of its value at a point and a linear form on the direction. -/
private theorem exists_linear_of_affine {V : Type*} [AddCommGroup V] [Module ℝ V]
    (𝒦 : AffineSubspace ℝ V) (f : V → ℝ)
    (hf : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, ∀ t : ℝ, f ((1 - t) • x + t • y) = (1 - t) * f x + t * f y)
    {Δ : V} (hΔ : Δ ∈ 𝒦) :
    ∃ ℓ : 𝒦.direction →ₗ[ℝ] ℝ, ∀ v : 𝒦.direction, f (Δ + v) = f Δ + ℓ v := by
  have hmem : ∀ v : 𝒦.direction, Δ + (v : V) ∈ 𝒦 := fun v => by
    rw [add_comm]; exact AffineSubspace.vadd_mem_of_mem_direction v.2 hΔ
  have hsm : ∀ (c : ℝ) (v : 𝒦.direction),
      f (Δ + c • (v : V)) = f Δ + c * (f (Δ + v) - f Δ) := fun c v => by
    have h := hf Δ hΔ (Δ + v) (hmem v) c
    have e : (1 - c) • Δ + c • (Δ + (v : V)) = Δ + c • (v : V) := by module
    rw [e] at h
    rw [h]
    ring
  have hadd : ∀ v w : 𝒦.direction,
      f (Δ + ((v + w : 𝒦.direction) : V)) - f Δ =
        (f (Δ + (v : V)) - f Δ) + (f (Δ + (w : V)) - f Δ) := by
    intro v w
    have h := hf (Δ + ((2 : ℝ) • v : 𝒦.direction)) (hmem _) (Δ + ((2 : ℝ) • w : 𝒦.direction))
      (hmem _) (1 / 2)
    have e : (1 - 1 / 2 : ℝ) • (Δ + (((2 : ℝ) • v : 𝒦.direction) : V)) +
        (1 / 2 : ℝ) • (Δ + (((2 : ℝ) • w : 𝒦.direction) : V)) = Δ + ((v + w : 𝒦.direction) : V) := by
      simp only [Submodule.coe_smul, Submodule.coe_add]; module
    rw [e] at h
    have h2 := hsm 2 v
    have h3 := hsm 2 w
    simp only [Submodule.coe_smul] at h h2 h3
    linarith
  have hsmul : ∀ (c : ℝ) (v : 𝒦.direction),
      f (Δ + ((c • v : 𝒦.direction) : V)) - f Δ = c • (f (Δ + (v : V)) - f Δ) := by
    intro c v
    have := hsm c v
    simp only [Submodule.coe_smul, smul_eq_mul] at this ⊢
    linarith
  let L : 𝒦.direction →ₗ[ℝ] ℝ :=
    { toFun := fun v => f (Δ + (v : V)) - f Δ
      map_add' := hadd
      map_smul' := hsmul }
  exact ⟨L, fun v => by simp [L]⟩

/-- If `a` is a discrepancy of `F` with respect to `D` and `D' - D` is `ℝ`-Cartier, then `F` has a
discrepancy with respect to `D'`. -/
private theorem exists_isDiscrepancy_of_isCartierCombination_sub {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X} {D D' : RDivisor X}
    {F : Valuation X.functionField ℤᵐ⁰} {a : ℝ} (h : IsDiscrepancy sX n K D F a)
    (hc : IsCartierCombination (D' - D)) : ∃ a' : ℝ, IsDiscrepancy sX n K D' F a' := by
  obtain ⟨-, -, hF, E, ω, m₀, r₀, L₀, hE, -, hw⟩ := id h
  obtain ⟨m, r, L, hL, hsum⟩ := hc
  obtain ⟨μ, hμ⟩ := MMP.Flips.exists_isMultiplicityAlong_of_eq_sum hL hsum hw.1 hF hE
  exact ⟨_, IsDiscrepancy.sub_of_isMultiplicityAlong h hμ⟩

/-- For a fixed prime divisor `F`, the strict inequality of log discrepancies persists near `Δ`. -/
private theorem exists_pos_forall_lt_of_prime
    {k : Type u} [Field k] [PerfectField k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hY : MMP.Fourfold.IsQFactorial sY) (φ : X.RationalMap Y)
    (θ : Y.functionField →+* X.functionField)
    {n : ℕ} {K : Divisor X} (𝒦 : AffineSubspace ℝ (RDivisor X))
    [FiniteDimensional ℝ 𝒦.direction] {Δ : RDivisor X} (hΔ𝒦 : Δ ∈ 𝒦)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ)) (F : Mori.PrimeDivisor X)
    (hΔ : ∀ b b' : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation b →
      IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
        (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b' → b < b') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ξ ∈ 𝒦, (∀ P, |Ξ P - Δ P| < ε) →
      ∀ b b' : ℝ, IsLogDiscrepancy sX n K Ξ F.divisorialValuation b →
        IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
          (Mori.RationalMap.transformDivisor φ Ξ) (F.divisorialValuation.comap θ) b' →
        b < b' := by
  classical
  by_cases hex : ∃ Ξ₁ ∈ 𝒦, ∃ b₁ b₁' : ℝ, IsLogDiscrepancy sX n K Ξ₁ F.divisorialValuation b₁ ∧
    IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ Ξ₁) (F.divisorialValuation.comap θ) b₁'
  swap
  · exact ⟨1, one_pos, fun Ξ hΞ _ b b' hb hb' => absurd ⟨Ξ, hΞ, b, b', hb, hb'⟩ hex⟩
  obtain ⟨Ξ₁, hΞ₁, b₁, b₁', hb₁, hb₁'⟩ := hex
  obtain ⟨a₁, ha₁, -⟩ := hb₁
  obtain ⟨hK, -, -, E, ω, m₀, r₀, L₀, -, hω, hw⟩ := id ha₁
  have hXn : IsNormalVariety k sX := hw.1
  have hω0 : ω ≠ 0 := hw.2.2.1
  subst hω
  have hKdisc : IsDiscrepancy sX n (divisorOfForm ω) Δ F.divisorialValuation (-Δ.coeff F) :=
    isDiscrepancy_divisorialValuation hXn ω hω0 hK hKΔ F
  obtain ⟨a₁', ha₁', -⟩ := hb₁'
  have hY1 : ∀ Ξ : RDivisor X, ∃ a : ℝ, IsDiscrepancy sY n
      (Mori.RationalMap.transformDivisor φ (divisorOfForm ω))
      (Mori.RationalMap.transformDivisor φ Ξ) (F.divisorialValuation.comap θ) a := fun Ξ =>
    exists_isDiscrepancy_of_isCartierCombination_sub ha₁' (hY.isCartierCombination _)
  choose Φ hΦ using hY1
  let f : RDivisor X → ℝ := fun Ξ => Φ Ξ + Ξ F
  have hf : ∀ Ξ₂ Ξ₃ : RDivisor X, ∀ t : ℝ,
      f ((1 - t) • Ξ₂ + t • Ξ₃) = (1 - t) * f Ξ₂ + t * f Ξ₃ := by
    intro Ξ₂ Ξ₃ t
    have h1 : IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ (divisorOfForm ω))
        (Mori.RationalMap.transformDivisor φ Ξ₂) (F.divisorialValuation.comap θ) (1 + Φ Ξ₂) :=
      ⟨_, hΦ Ξ₂, rfl⟩
    have h2 : IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ (divisorOfForm ω))
        (Mori.RationalMap.transformDivisor φ Ξ₃) (F.divisorialValuation.comap θ) (1 + Φ Ξ₃) :=
      ⟨_, hΦ Ξ₃, rfl⟩
    obtain ⟨a, ha, hab⟩ := IsLogDiscrepancy.one_sub_smul_add_smul h1 h2 t
    have e : (1 - t) • (Mori.RationalMap.transformDivisor φ Ξ₂ : RDivisor Y) +
        t • (Mori.RationalMap.transformDivisor φ Ξ₃ : RDivisor Y) =
        Mori.RationalMap.transformDivisor φ ((1 - t) • Ξ₂ + t • Ξ₃) := by
      rw [← Mori.RationalMap.transformDivisorₗ_apply ℝ, ← Mori.RationalMap.transformDivisorₗ_apply ℝ,
        ← Mori.RationalMap.transformDivisorₗ_apply ℝ, map_add, map_smul, map_smul]
    rw [e] at ha
    have h3 := (hΦ ((1 - t) • Ξ₂ + t • Ξ₃)).eq ha
    simp only [f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    linarith
  obtain ⟨ℓ, hℓ⟩ := exists_linear_of_affine 𝒦 f (fun x _ y _ t => hf x y t) hΔ𝒦
  obtain ⟨C, hC0, hC⟩ := exists_abs_le_mul_of_linear 𝒦.direction ℓ
  have hg0 : 0 < f Δ := by
    have h1 := hΔ _ _ ⟨_, hKdisc, rfl⟩ ⟨_, hΦ Δ, rfl⟩
    simp only [f, DivisorWithCoeffs.coeff_apply] at h1 ⊢
    linarith
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨f Δ / (C + 1), div_pos hg0 hC1, fun Ξ hΞ hclose b b' hb hb' => ?_⟩
  have hv : Ξ - Δ ∈ 𝒦.direction := by
    simpa using AffineSubspace.vsub_mem_direction hΞ hΔ𝒦
  have h1 := hℓ ⟨Ξ - Δ, hv⟩
  have e : Δ + ((⟨Ξ - Δ, hv⟩ : 𝒦.direction) : RDivisor X) = Ξ := by simp
  rw [e] at h1
  have h2 := hC (f Δ / (C + 1)) (div_pos hg0 hC1).le ⟨Ξ - Δ, hv⟩ (fun p => by simpa using (hclose p).le)
  have h3 : f Δ / (C + 1) * (C + 1) = f Δ := div_mul_cancel₀ _ hC1.ne'
  have h4 : 0 < f Ξ := by
    have := (abs_le.mp h2).1
    nlinarith [div_pos hg0 hC1]
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨a', ha', rfl⟩ := hb'
  have e1 := ha.eq_neg_coeff
  have e2 := (hΦ Ξ).eq ha'
  simp only [f, DivisorWithCoeffs.coeff_apply] at h4 e1
  linarith

/-- **Strict negativity persists near a boundary.** Let `φ : X ⤏ Y` be a birational contraction
over `U` with `Y` `ℚ`-factorial, `θ : k(Y) → k(X)` the identification of function fields induced
by `φ`, `K` a canonical divisor of `X` and `𝒦` a finite-dimensional affine subspace of
`ℝ`-divisors on `X`. Let `Δ ∈ 𝒦` with `K + Δ` `ℝ`-Cartier, such that
`a_ℓ(ord_F, X, Δ) < a_ℓ(ord_F, Y, φ_* Δ)` for every `φ`-exceptional prime divisor `F` of `X`,
the log discrepancies on `Y` being computed with `K_Y = φ_* K`. Then there is `ε > 0` such that
`a_ℓ(ord_F, X, Ξ) < a_ℓ(ord_F, Y, φ_* Ξ)` for every `φ`-exceptional prime divisor `F` and every
`Ξ ∈ 𝒦` whose coefficients differ from those of `Δ` by less than `ε`. -/
@[mmp "lem_bfm_negative_open"]
public theorem exists_pos_forall_isLogDiscrepancy_lt
    {k : Type u} [Field k] [PerfectField k] {X Y U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hY : MMP.Fourfold.IsQFactorial sY)
    {π : X ⟶ U} {πY : Y ⟶ U} {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    {n : ℕ} {K : Divisor X} (𝒦 : AffineSubspace ℝ (RDivisor X))
    [FiniteDimensional ℝ 𝒦.direction] {Δ : RDivisor X} (hΔ𝒦 : Δ ∈ 𝒦)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ))
    (hΔ : ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
      ∀ b b' : ℝ, IsLogDiscrepancy sX n K Δ F.divisorialValuation b →
        IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
          (Mori.RationalMap.transformDivisor φ Δ) (F.divisorialValuation.comap θ) b' →
        b < b') :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ξ ∈ 𝒦, (∀ P, |Ξ P - Δ P| < ε) →
      ∀ F : Mori.PrimeDivisor X, Mori.RationalMap.IsExceptional φ F →
        ∀ b b' : ℝ, IsLogDiscrepancy sX n K Ξ F.divisorialValuation b →
          IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
            (Mori.RationalMap.transformDivisor φ Ξ) (F.divisorialValuation.comap θ) b' →
          b < b' := by
  classical
  have hfin := finite_setOf_isExceptional hφ.isBirational
  have hF : ∀ F : Mori.PrimeDivisor X, ∃ ε : ℝ, 0 < ε ∧
      (Mori.RationalMap.IsExceptional φ F → ∀ Ξ ∈ 𝒦, (∀ P, |Ξ P - Δ P| < ε) →
        ∀ b b' : ℝ, IsLogDiscrepancy sX n K Ξ F.divisorialValuation b →
          IsLogDiscrepancy sY n (Mori.RationalMap.transformDivisor φ K)
            (Mori.RationalMap.transformDivisor φ Ξ) (F.divisorialValuation.comap θ) b' →
          b < b') := by
    intro F
    by_cases hex : Mori.RationalMap.IsExceptional φ F
    · obtain ⟨ε, hε, h⟩ := exists_pos_forall_lt_of_prime hY φ θ 𝒦 hΔ𝒦 hKΔ F (hΔ F hex)
      exact ⟨ε, hε, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hex⟩
  choose ε hε hεF using hF
  obtain ⟨ε₀, hε₀, hle⟩ :=
    Finset.exists_pos_forall_le_of_forall_pos hfin.toFinset ε fun F _ => hε F
  exact ⟨ε₀, hε₀, fun Ξ hΞ hclose F hexc b b' hb hb' =>
    hεF F hexc Ξ hΞ (fun P => (hclose P).trans_le (hle F (hfin.mem_toFinset.mpr hexc))) b b' hb
      hb'⟩

end MMP.BCHM.RationalMap.IsBirationalContractionOver
