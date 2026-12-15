module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.SmallestRationalAffineHull
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.MMP.Fourfold.FiniteGeneration
public import MMP.AlgebraicGeometry.MMP.Fourfold.ElementaryAlgebra
public import MMP.AlgebraicGeometry.MMP.BasepointFree.UniformRelativeFreeness
public import MMP.AlgebraicGeometry.MMP.MinimalModel.RealKltCompactification
public import MMP.AlgebraicGeometry.Singularities.RealKltPolytope
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.MMP.Compactification.QFactorialKltCompactification
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.LogTerminalModelRestrictOpen
public import MMP.AlgebraicGeometry.Positivity.BigOverBirational
public import MMP.AlgebraicGeometry.Positivity.EffectiveOverBirational
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Positivity.ZeroBigOverBirational
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.MMP.Compactification.DivisorClosure
import MMP.AlgebraicGeometry.SpreadingOut.CartesianFibres
import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
import MMP.AlgebraicGeometry.Morphisms.Birational.PartialMapComp
import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPrimeDivisor
import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
import MMP.AlgebraicGeometry.Positivity.SemiampleDescent
import MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison
import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfForm
import MMP.AlgebraicGeometry.Divisor.Canonical.Compatible
import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.LinEquiv
import MMP.AlgebraicGeometry.Singularities.DivisorOverValuationIso
import MMP.AlgebraicGeometry.Singularities.LocalGenerator
import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionComp
import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# Log terminal models over an affine base with relatively free log canonical divisors

Assume that log terminal models exist in dimension `d`, in the sense of
`BCHM.ExistenceOfLogTerminalModels d`. Let `T` be a normal affine complex variety, `f : S ⟶ T` a
projective birational morphism from a `ℚ`-factorial variety `S`, and `(S, Θ)` a klt pair with
canonical divisor `K_S` of dimension `d`. Then `K_S + Θ` has a log terminal model `μ : S ⤏ Y` over
`T`, with structure morphism `f_Y : Y ⟶ T`, and, writing `K_Y = μ_* K_S` and `Γ = μ_* Θ`, there are
effective `ℚ`-divisors `Γ₁, …, Γ_N` on `Y` supported in `Supp Γ` such that each `K_Y + Γᵢ` has a
positive multiple `mᵢ (K_Y + Γᵢ)` which is a Cartier divisor free over `T`, and an `ε > 0` such
that every `Γ'` in the smallest rational affine hull `W(Γ)` of `Γ`
(`Mori.RDivisor.smallestRationalAffineHull Γ`) whose coefficients are all within `ε` of those of
`Γ` is a convex combination of `Γ₁, …, Γ_N`.

To construct `Y`, the morphism `f` is compactified to a projective birational morphism
`π̄ : S̄ ⟶ T̄` of `ℚ`-factorial projective varieties, with `T ⊆ T̄` open and `S = π̄⁻¹(T)`, on
which the closure `Θ̄` of `Θ` is a klt boundary. For a log terminal model `μ̄ : S̄ ⤏ Ȳ` of
`K_S̄ + Θ̄` over `T̄`, with `K_Ȳ = μ̄_* K_S̄` and `Γ̄ = μ̄_* Θ̄`, there is a rational polytope of
boundaries `Γ'` around `Γ̄` in `W(Γ̄)` on which the divisors `K_Ȳ + Γ'` are uniformly free over
`T̄`, and `Y` is the preimage of `T` in `Ȳ`.

## Main results

* `BCHM.exists_isLogTerminalModel_convexHull_of_isAffine`: over a normal affine base, `K_S + Θ` has
  a log terminal model `μ : S ⤏ Y` such that every `Γ'` in `W(μ_* Θ)` close to `μ_* Θ` is a convex
  combination of `ℚ`-divisors `Γᵢ ≥ 0` with `mᵢ (K_Y + Γᵢ)` free over `T`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}` with structure morphisms to `Spec ℂ`, as in
`BCHM.ExistenceOfLogTerminalModels`, and the morphisms `f` and `f_Y` are morphisms over `ℂ`.

The pair `(S, Θ)` being klt is `Flips.IsKawamataLogTerminal sS d K Θ`, which contains that `S` is
a normal variety, that `Θ ≥ 0` is a boundary, that `K + Θ` is `ℝ`-Cartier and, through `K` being
a canonical divisor for dimension `d`, that `dim S = d`; normality of `S`, `Θ ≥ 0`, the `ℝ`-Cartier
condition on `K + Θ` and `dim S = d` are not separate hypotheses. The scheme-theoretic properties
of `S` under which `IsKawamataLogTerminal` is stated are instance arguments. No hypothesis `d ≥ 1`
is imposed: [BCHM] assumes `d ≥ 1`, but `exists_isLogTerminalModel_convexHull_of_isAffine` holds
for every `d`.

Closeness of `Γ'` to `Γ` is `|coeff_P Γ' - coeff_P Γ| < ε` for every prime divisor `P`, the maximum
norm on coefficients. A convex combination of `Γ₁, …, Γ_N` is membership in Mathlib's
`convexHull ℝ` of `{Γ₁, …, Γ_N}`. The condition that `mᵢ (K_Y + Γᵢ)` is a Cartier divisor free
over `T` is the existence of a Cartier divisor `M` with `M = mᵢ (K_Y + Γᵢ)` as `ℚ`-divisors and
with `Fourfold.IsRelativelyFreeDivisor f_Y M`, as in `Mori.QDivisor.IsQSemiampleOver`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips MMP.Fourfold

section ConvexNeighbourhood

/-- A real vector satisfying every rational linear relation of a finite family of rational vectors
lies in their real span. -/
private theorem mem_span_of_forall_rat {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (a : κ → ι → ℚ) (x : ι → ℝ)
    (hx : ∀ c : ι → ℚ, (∀ k, ∑ i, c i * a k i = 0) → ∑ i, (c i : ℝ) * x i = 0) :
    x ∈ Submodule.span ℝ (Set.range fun k i => (a k i : ℝ)) := by
  classical
  have h := MMP.Fourfold.mem_span_rational_solutions {c | ∀ k, ∑ i, c i * a k i = 0} x
    hx
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨y, hy, rfl⟩
  have hyW : y ∈ Submodule.span ℚ (Set.range a) := by
    by_contra hnot
    obtain ⟨g, hg, hgW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    let c : ι → ℚ := fun i => g (Pi.single i 1)
    have hgx : ∀ z : ι → ℚ, g z = ∑ i, c i * z i := fun z => by
      rw [LinearMap.pi_apply_eq_sum_univ g z]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [c, smul_eq_mul]
      rw [mul_comm]
      congr 2
      ext j
      simp [Pi.single_apply, eq_comm]
    have hc : ∀ k, ∑ i, c i * a k i = 0 := fun k => by
      rw [← hgx]
      have : g (a k) ∈ (Submodule.span ℚ (Set.range a)).map g :=
        ⟨a k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
      rw [hgW] at this
      exact (Submodule.mem_bot ℚ).mp this
    exact hg (by rw [hgx]; exact hy c hc)
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hyW
  rw [← hβ]
  have : (fun i => ((∑ k, β k • a k) i : ℝ)) = ∑ k, (β k : ℝ) • fun i => (a k i : ℝ) := by
    ext i
    simp [Finset.sum_apply]
  show (fun i => ((∑ k, β k • a k) i : ℝ)) ∈ _
  rw [this]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A linear map from a finite-dimensional space has a bounded right inverse on its range. -/
private theorem exists_bound_preimage {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    (A : (κ → ℝ) →ₗ[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ LinearMap.range A, ∃ μ, A μ = w ∧ ‖μ‖ ≤ C * ‖w‖ := by
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  let gc := LinearMap.toContinuousLinearMap g
  refine ⟨‖gc‖, norm_nonneg _, fun w hw => ⟨g ⟨w, hw⟩, ?_, ?_⟩⟩
  · simpa using congrArg Subtype.val (LinearMap.congr_fun hg ⟨w, hw⟩)
  · exact gc.le_opNorm ⟨w, hw⟩

/-- A point `Δ` of the convex hull of a finite set from which every vertex can be pushed back
beyond `Δ` is a combination of all the vertices with positive weights. -/
private theorem exists_pos_weights {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (V : Finset E) {Δ : E} (hΔ : Δ ∈ convexHull ℝ (V : Set E))
    (hext : ∀ v ∈ V, ∃ ε : ℝ, 0 < ε ∧ Δ + ε • (Δ - v) ∈ convexHull ℝ (V : Set E)) :
    ∃ w : E → ℝ, (∀ v ∈ V, 0 < w v) ∧ ∑ v ∈ V, w v = 1 ∧ ∑ v ∈ V, w v • v = Δ := by
  classical
  have hne : V.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hΔ
  choose! ε hε hz using hext
  have hz' : ∀ v ∈ V, ∃ ν : E → ℝ, (∀ u ∈ V, 0 ≤ ν u) ∧ ∑ u ∈ V, ν u = 1 ∧
      ∑ u ∈ V, ν u • u = Δ + ε v • (Δ - v) := fun v hv => by
    obtain ⟨ν, hν0, hν1, hνc⟩ := (Finset.mem_convexHull).mp (hz v hv)
    refine ⟨ν, hν0, hν1, ?_⟩
    rw [← hνc, Finset.centerMass_eq_of_sum_1 _ _ hν1]
    rfl
  choose! ν hν0 hν1 hνc using hz'
  set N : ℝ := (V.card : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr hne.card_pos
  let a : E → ℝ := fun v => 1 / (1 + ε v)
  have ha0 : ∀ v ∈ V, 0 < a v := fun v hv => by have := hε v hv; positivity
  have ha1 : ∀ v ∈ V, a v < 1 := fun v hv => by
    have := hε v hv
    simp only [a]; rw [div_lt_one (by linarith)]; linarith
  set c : E → E → ℝ := fun v u => a v * ν v u + (1 - a v) * if u = v then 1 else 0 with hc
  refine ⟨fun u => (1 / N) * ∑ v ∈ V, c v u, fun u hu => ?_, ?_, ?_⟩
  · refine mul_pos (by positivity) ?_
    have hnn : ∀ v ∈ V, 0 ≤ c v u := fun v hv => by
      have := mul_nonneg (ha0 v hv).le (hν0 v hv u hu)
      have h1 : 0 ≤ 1 - a v := by linarith [ha1 v hv]
      simp only [hc]
      split_ifs <;> nlinarith
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun v => c v u) hnn hu)
    simp only [hc, if_pos rfl, if_true, mul_one]
    have := ha1 u hu
    have := mul_nonneg (ha0 u hu).le (hν0 u hu u hu)
    linarith
  · rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∀ v ∈ V, ∑ u ∈ V, c v u = 1 := fun v hv => by
      simp only [hc]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hν1 v hv, ← Finset.mul_sum,
        Finset.sum_ite_eq' V v, if_pos hv]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact one_div_mul_cancel hN.ne'
  · have key : ∀ v ∈ V, ∑ u ∈ V, c v u • u = Δ := fun v hv => by
      simp only [hc, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hνc v hv,
        ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq' V v, if_pos hv]
      have h2 : (1 + ε v) * a v = 1 := by
        simp only [a]
        rw [mul_one_div, div_self]
        linarith [hε v hv]
      have h3 : a v • (Δ + ε v • (Δ - v)) + (1 - a v) • v = ((1 + ε v) * a v) • Δ +
          (1 - (1 + ε v) * a v) • v := by
        module
      rw [h3, h2]
      simp
    calc ∑ u ∈ V, ((1 / N) * ∑ v ∈ V, c v u) • u
        = (1 / N) • ∑ v ∈ V, ∑ u ∈ V, c v u • u := by
          rw [Finset.sum_comm, Finset.smul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [mul_smul, Finset.sum_smul]
      _ = (1 / N) • ∑ v ∈ V, Δ := by rw [Finset.sum_congr rfl key]
      _ = Δ := by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          rw [show 1 / N * (V.card : ℝ) = 1 from one_div_mul_cancel hN.ne', one_smul]

/-- **Rational polytope neighbourhoods.** Let `Δ` lie in the convex hull `C` of finitely many
`ℚ`-divisors, and suppose every point of `C` can be pushed back beyond `Δ` inside `C`. Then every
real divisor in the smallest rational affine hull of `Δ`, close enough to `Δ` coefficientwise, lies
in `C`. -/
private theorem exists_forall_mem_convexHull {X : Scheme.{0}} (VQ : Finset (QDivisor X))
    {Δ : RDivisor X}
    (hΔ : Δ ∈ convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor X))))
    (hext : ∀ Γ ∈ convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor X))), ∃ ε : ℝ, 0 < ε ∧
      Δ + ε • (Δ - Γ) ∈ convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor X)))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Ψ : RDivisor X, IsInSmallestRationalAffineHull Δ Ψ →
      (∀ P, |Ψ.coeff P - Δ.coeff P| < ε) →
      Ψ ∈ convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor X))) := by
  classical
  have hC : QDivisor.toRDivisor '' (VQ : Set (QDivisor X)) = ↑(VQ.image QDivisor.toRDivisor) :=
    (Finset.coe_image).symm
  rw [hC] at hΔ hext ⊢
  obtain ⟨w, hw0, hw1, hwΔ⟩ := exists_pos_weights (VQ.image QDivisor.toRDivisor) hΔ
    fun v hv => hext v (subset_convexHull ℝ _ hv)
  let κ := {q // q ∈ VQ}
  let F : Finset (MMP.Mori.PrimeDivisor X) := VQ.biUnion fun q => q.support
  let lam : κ → ℝ := fun q => w (QDivisor.toRDivisor q.1)
  have hlam0 : ∀ q, 0 < lam q := fun q => hw0 _ (Finset.mem_image_of_mem _ q.2)
  have himg : ∀ {N : Type} [AddCommMonoid N] (g : RDivisor X → N),
      ∑ v ∈ VQ.image QDivisor.toRDivisor, g v = ∑ q : κ, g (QDivisor.toRDivisor q.1) := by
    intro N _ g
    rw [Finset.sum_image fun x _ y _ h => MMP.Mori.QDivisor.toRDivisor_injective h]
    exact (Finset.sum_coe_sort VQ fun q => g (QDivisor.toRDivisor q)).symm
  have hlam1 : ∑ q, lam q = 1 := by rw [← hw1, himg]
  have hlamΔ : ∑ q, lam q • QDivisor.toRDivisor q.1 = Δ := by rw [← hwΔ, himg]
  have hΔP : ∀ P, Δ.coeff P = ∑ q, lam q * (q.1.coeff P : ℝ) := fun P => by
    rw [← hlamΔ]
    simp [DivisorWithCoeffs.coeff_apply, Finsupp.finsetSum_apply, QDivisor.toRDivisor]
    rfl
  have hqF : ∀ (q : κ) (P), P ∉ F → q.1.coeff P = 0 := fun q P hP => by
    by_contra h
    exact hP (Finset.mem_biUnion.mpr ⟨q.1, q.2, Finsupp.mem_support_iff.mpr h⟩)
  have hΔF : ∀ P, P ∉ F → Δ.coeff P = 0 := fun P hP => by
    rw [hΔP]; simp [hqF _ P hP]
  let a : κ → Option F → ℚ := fun q o => o.elim 1 fun P => q.1.coeff P.1
  let A : (κ → ℝ) →ₗ[ℝ] (Option F → ℝ) := Fintype.linearCombination ℝ fun q o => (a q o : ℝ)
  have hA : ∀ μ o, A μ o = ∑ q, μ q * (a q o : ℝ) := fun μ o => by
    simp [A, Fintype.linearCombination_apply, Finset.sum_apply]
  obtain ⟨C₀, hC₀, hC₀A⟩ := exists_bound_preimage A
  haveI : Nonempty κ := by
    obtain ⟨v, hv⟩ : (VQ.image QDivisor.toRDivisor).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h] at hΔ
    obtain ⟨q, hq, -⟩ := Finset.mem_image.mp hv
    exact ⟨⟨q, hq⟩⟩
  obtain ⟨q₀, -, hq₀⟩ := Finset.exists_min_image Finset.univ lam Finset.univ_nonempty
  set m := lam q₀
  have hm : 0 < m := hlam0 q₀
  have hε : 0 < m / (C₀ + 1) := by positivity
  refine ⟨m / (C₀ + 1), hε, fun Ψ hΨ hclose => ?_⟩
  have hΨF : ∀ P, P ∉ F → Ψ.coeff P = 0 := fun P hP => by
    by_contra h
    have := hΨ.1 (Finsupp.mem_support_iff.mpr h)
    exact Finsupp.mem_support_iff.mp this (hΔF P hP)
  let wv : Option F → ℝ := fun o => o.elim 0 fun P => Ψ.coeff P.1 - Δ.coeff P.1
  have hwv : wv ∈ LinearMap.range A := by
    have hspan := mem_span_of_forall_rat a wv fun c hc => by
      have hrel : ∑ P : F, (c (some P) : ℝ) * Δ.coeff P.1 = -(c none : ℝ) := by
        have h0 : ∑ q, lam q * ∑ o, (c o : ℝ) * (a q o : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [show ∑ o, (c o : ℝ) * (a q o : ℝ) = 0 by exact_mod_cast hc q, mul_zero]
        simp only [a, Fintype.sum_option, Option.elim, Rat.cast_one, mul_one, mul_add,
          Finset.sum_add_distrib, ← Finset.sum_mul, hlam1, one_mul] at h0
        have h1 : ∑ P : F, (c (some P) : ℝ) * Δ.coeff P.1 =
            ∑ x : κ, lam x * ∑ P : F, (c (some P) : ℝ) * (x.1.coeff P.1 : ℝ) := by
          simp_rw [hΔP, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        linarith
      let cP : MMP.Mori.PrimeDivisor X →₀ ℚ :=
        Finsupp.onFinset F (fun P => if h : P ∈ F then c (some ⟨P, h⟩) else 0) (by
          intro P hP; by_contra h; exact hP (dif_neg h))
      have hsum : ∀ D : RDivisor X,
          (cP.sum fun P cP => (cP : ℝ) * D.coeff P) =
            ∑ P : F, (c (some P) : ℝ) * D.coeff P.1 := fun D => by
        rw [Finsupp.sum_of_support_subset cP (Finsupp.support_onFinset_subset) _
          (fun _ _ => by simp), ← Finset.sum_coe_sort F]
        refine Finset.sum_congr rfl fun P _ => ?_
        simp [cP, Finsupp.onFinset_apply, dif_pos P.2]
      have hΨrel := hΨ.2 cP (-(c none)) (by rw [hsum, hrel]; push_cast; ring)
      rw [hsum] at hΨrel
      simp only [wv, Fintype.sum_option, Option.elim, mul_zero, zero_add, mul_sub,
        Finset.sum_sub_distrib, hrel]
      push_cast at hΨrel
      linarith
    obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
    exact ⟨μ, by rw [← hμ]; simp [A, Fintype.linearCombination_apply]⟩
  obtain ⟨μ', hμ'A, hμ'n⟩ := hC₀A wv hwv
  have hwvn : ‖wv‖ < m / (C₀ + 1) := by
    rw [pi_norm_lt_iff hε]
    rintro (_ | P)
    · simpa [wv] using hε
    · simpa [wv, Real.norm_eq_abs] using hclose P.1
  have hμ'small : ∀ q, |μ' q| < m := fun q => by
    have h1 : ‖μ' q‖ ≤ ‖μ'‖ := norm_le_pi_norm μ' q
    have h2 : C₀ * ‖wv‖ ≤ C₀ * (m / (C₀ + 1)) := mul_le_mul_of_nonneg_left hwvn.le hC₀
    have h3 : C₀ * (m / (C₀ + 1)) < m := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    rw [← Real.norm_eq_abs]; linarith
  let μ : κ → ℝ := fun q => lam q + μ' q
  have hμ0 : ∀ q, 0 ≤ μ q := fun q => by
    have := hq₀ q (Finset.mem_univ _)
    have := (abs_lt.mp (hμ'small q)).1
    simp only [μ]; linarith
  have hAμ' : ∀ o, ∑ q, μ' q * (a q o : ℝ) = wv o := fun o => by
    rw [← hA, hμ'A]
  have hμ1 : ∑ q, μ q = 1 := by
    have := hAμ' none
    simp only [a, Option.elim, Rat.cast_one, mul_one, wv] at this
    simp only [μ, Finset.sum_add_distrib, hlam1, this, add_zero]
  have hμΨ : Ψ = ∑ q, μ q • QDivisor.toRDivisor q.1 := by
    ext P
    have hcoe : (∑ q, μ q • QDivisor.toRDivisor q.1).coeff P = ∑ q, μ q * (q.1.coeff P : ℝ) := by
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.finsetSum_apply, QDivisor.toRDivisor]
      rfl
    rw [hcoe]
    by_cases hP : P ∈ F
    · have := hAμ' (some ⟨P, hP⟩)
      simp only [a, Option.elim, wv] at this
      simp only [μ, add_mul, Finset.sum_add_distrib, ← hΔP, this]
      ring
    · rw [hΨF P hP]
      simp [hqF _ P hP]
  rw [hμΨ]
  exact (convex_convexHull ℝ _).sum_mem (fun q _ => hμ0 q) hμ1 fun q _ =>
    subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ q.2))

end ConvexNeighbourhood

section UniformFreeness

/-- The coefficients of `∑ᵢ xᵢ Pᵢ` for distinct primes `Pᵢ`. -/
private theorem coeff_sum_single_of_injective {R : Type*} [AddCommMonoid R] {Y : Scheme.{0}}
    {r : ℕ} {pr : Fin r → MMP.Mori.PrimeDivisor Y} (hpr : Function.Injective pr) (x : Fin r → R) :
    (∀ j, DivisorWithCoeffs.coeff (∑ i, Finsupp.single (pr i) (x i)) (pr j) = x j) ∧
      ∀ P, P ∉ Set.range pr → DivisorWithCoeffs.coeff (∑ i, Finsupp.single (pr i) (x i)) P = 0 := by
  classical
  refine ⟨fun j => ?_, fun P hP => ?_⟩
  · rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply,
      Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne' (hpr.ne hij))
        (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
  · rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    exact Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne' fun h => hP ⟨i, h⟩

private theorem toRDivisor_sum_single_of_injective {Y : Scheme.{0}} {r : ℕ}
    {pr : Fin r → MMP.Mori.PrimeDivisor Y}
    (hpr : Function.Injective pr) (v : Fin r → ℚ) :
    (∑ i, Finsupp.single (pr i) (v i : ℝ) : RDivisor Y) =
      QDivisor.toRDivisor (∑ i, Finsupp.single (pr i) (v i)) := by
  ext P
  change DivisorWithCoeffs.coeff (∑ i, Finsupp.single (pr i) (v i : ℝ)) P =
    (QDivisor.toRDivisor (∑ i, Finsupp.single (pr i) (v i))).coeff P
  rw [QDivisor.coeff_toRDivisor]
  by_cases hP : P ∈ Set.range pr
  · obtain ⟨j, rfl⟩ := hP
    rw [(coeff_sum_single_of_injective hpr _).1 j, (coeff_sum_single_of_injective hpr v).1 j]
  · rw [(coeff_sum_single_of_injective hpr _).2 P hP,
      (coeff_sum_single_of_injective hpr v).2 P hP, Rat.cast_zero]

private theorem sum_single_coeff_of_injective {Y : Scheme.{0}} {r : ℕ}
    {pr : Fin r → MMP.Mori.PrimeDivisor Y}
    (hpr : Function.Injective pr) {Δ : RDivisor Y}
    (hΔ : ∀ P, P ∉ Set.range pr → Δ.coeff P = 0) :
    (∑ i, Finsupp.single (pr i) (Δ.coeff (pr i)) : RDivisor Y) = Δ := by
  ext P
  change DivisorWithCoeffs.coeff (∑ i, Finsupp.single (pr i) (Δ.coeff (pr i))) P = Δ.coeff P
  by_cases hP : P ∈ Set.range pr
  · obtain ⟨j, rfl⟩ := hP
    rw [(coeff_sum_single_of_injective hpr _).1 j]
  · rw [(coeff_sum_single_of_injective hpr _).2 P hP, hΔ P hP]

/-- On a klt pair every boundary coefficient is `< 1`. -/
private theorem coeff_lt_one_of_isKltPair {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {Θ : QDivisor Y} (hΘ : IsKltPair sY Θ)
    (P : MMP.Mori.PrimeDivisor Y) : Θ.coeff P < 1 := by
  obtain ⟨-, n, K, hK, -⟩ := id hΘ.1.isPair
  exact MMP.Mori.roundDown_nonpos_iff.mp ((isKltPair_iff_mori_isKltPair sY hK hΘ.1).mp hΘ).2.2 P

/-- The uniform freeness theorem, applied to a rational klt polytope around a real klt
boundary `Δ` containing a relatively big `G`. -/
private theorem exists_uniform_freeness {Y Z : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (hYQ : IsQFactorial sY)
    (hYp : Mori.IsProjectiveVariety ℂ sY) (hZp : Mori.IsProjectiveVariety ℂ sZ)
    (fY : Y ⟶ Z) (hfY : fY ≫ sZ = sY) {KY : Divisor Y}
    (hKY : ∃ m : ℕ, KY.IsCanonicalDivisor sY m) {Δ : RDivisor Y} (hΔ0 : 0 ≤ Δ)
    (hΔklt : IsRealKltPair sY Δ) {G : QDivisor Y} (hG0 : 0 ≤ G) (hGbig : G.IsRelativelyBig fY)
    (hGΔ : QDivisor.toRDivisor G ≤ Δ)
    (hnef : MMP.Flips.IsRelativelyNef ℂ sY fY (Divisor.toRDivisor KY + Δ)) :
    ∃ VQ : Finset (QDivisor Y),
      (∀ Γ ∈ convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor Y))),
          IsInSmallestRationalAffineHull Δ Γ ∧ ∀ P, 0 ≤ Γ.coeff P) ∧
      Δ ∈ convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor Y))) ∧
      (∀ Γ ∈ convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor Y))), ∃ ε : ℝ, 0 < ε ∧
          Δ + ε • (Δ - Γ) ∈ convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor Y)))) ∧
      ∃ b : ℕ, 0 < b ∧
        ∀ Γ ∈ convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor Y))), ∀ c : ℝ, 0 < c →
          ∀ D : Divisor Y, D.IsCartier → c • (Divisor.toRDivisor KY + Γ) = Divisor.toRDivisor D →
            IsRelativelyFreeDivisor fY ((b : ℤ) • D) := by
  classical
  have : AlgebraicGeometry.IsProjectiveVariety ℂ sY := hYp
  have : AlgebraicGeometry.IsProjectiveVariety ℂ sZ := hZp
  -- coordinates on the primes of the supports of `Δ` and `G`
  set S : Finset (Mori.PrimeDivisor Y) := Δ.support ∪ G.support with hSdef
  let pr : Fin S.card → Mori.PrimeDivisor Y := fun i => (S.equivFin.symm i : Mori.PrimeDivisor Y)
  have hpr : Function.Injective pr := Subtype.val_injective.comp S.equivFin.symm.injective
  have hprS : ∀ P ∈ S, P ∈ Set.range pr := fun P hP => ⟨S.equivFin ⟨P, hP⟩, by simp [pr]⟩
  have hGS : ∀ P, P ∉ Set.range pr → G.coeff P = 0 := fun P hP => by
    by_contra h
    exact hP (hprS P (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h)))
  have hΔS : ∀ P, P ∉ Set.range pr → Δ.coeff P = 0 := fun P hP => by
    by_contra h
    exact hP (hprS P (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h)))
  obtain ⟨V, -, hint, hVG, hVklt⟩ := exists_rationalPolytope_isKltPair_of_isRealKltPair sY hYp
    hYQ Δ hΔ0 hΔklt G hG0 hGΔ pr hpr
    (fun P hP => by_contra fun h => hP (hΔS P h)) (fun P hP => by_contra fun h => hP (hGS P h))
  -- the vertices as `ℚ`-divisors
  let toQ : (Fin S.card → ℚ) → QDivisor Y := fun v => ∑ i, Finsupp.single (pr i) (v i)
  have hGv : ∀ v ∈ V, ∀ i, G.coeff (pr i) ≤ v i := fun v hv i => by
    have := hVG _ (subset_convexHull ℝ _ ⟨v, hv, rfl⟩) i
    simp only at this
    exact_mod_cast this
  let V0 := V.image toQ
  have hV0 : ∀ Γ ∈ V0, ∃ v ∈ V, Γ = toQ v := fun Γ hΓ => by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hΓ
    exact ⟨v, hv, rfl⟩
  have hV0G : ∀ Γ ∈ V0, G ≤ Γ := fun Γ hΓ P => by
    obtain ⟨v, hv, rfl⟩ := hV0 Γ hΓ
    by_cases hP : P ∈ Set.range pr
    · obtain ⟨i, rfl⟩ := hP
      change G.coeff (pr i) ≤ (toQ v).coeff (pr i)
      rw [(coeff_sum_single_of_injective hpr v).1 i]
      exact hGv v hv i
    · change G.coeff P ≤ (toQ v).coeff P
      rw [hGS P hP, (coeff_sum_single_of_injective hpr v).2 P hP]
  have hV0klt : ∀ Γ ∈ V0, IsKltPair sY Γ := fun Γ hΓ => by
    obtain ⟨v, hv, rfl⟩ := hV0 Γ hΓ
    exact hVklt v hv
  have hV0eff : ∀ Γ ∈ V0, Γ.IsEffective := fun Γ hΓ E => (hG0 E).trans (hV0G Γ hΓ E)
  have hV0le : ∀ Γ ∈ V0, ∀ E, Γ.coeff E ≤ 1 := fun Γ hΓ E =>
    (coeff_lt_one_of_isKltPair (hV0klt Γ hΓ) E).le
  -- `Δ` lies in the convex hull of the vertices
  let Lm : (Fin S.card → ℝ) →ₗ[ℝ] RDivisor Y :=
    ∑ i, LinearMap.smulRight (LinearMap.proj i) (Finsupp.single (pr i) (1 : ℝ))
  have hLm : ∀ x, Lm x = ∑ i, Finsupp.single (pr i) (x i) := fun x => by
    simp only [Lm, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
    exact Finset.sum_congr rfl fun i _ => Finsupp.smul_single_one _ _
  have hLmv : ∀ v, Lm (fun i => (v i : ℝ)) = QDivisor.toRDivisor (toQ v) := fun v =>
    (hLm _).trans (toRDivisor_sum_single_of_injective hpr v)
  have hLmΔ : Lm (fun i => Δ.coeff (pr i)) = Δ :=
    (hLm _).trans (sum_single_coeff_of_injective hpr hΔS)
  have hΔconv : Δ ∈ convexHull ℝ (QDivisor.toRDivisor '' (V0 : Set (QDivisor Y))) := by
    have : Δ ∈ Lm '' convexHull ℝ ((fun v i => (v i : ℝ)) '' (V : Set (Fin S.card → ℚ))) :=
      ⟨_, intrinsicInterior_subset hint, hLmΔ⟩
    rw [LinearMap.image_convexHull, Set.image_image] at this
    convert this using 2
    ext D
    simp only [V0, Finset.coe_image, Set.mem_image, exists_exists_and_eq_and, hLmv]
  obtain ⟨VQ, hsub, hrelhull, hΔVQ, hrel, hb, -⟩ :=
    QDivisor.IsRelativelyBig.exists_isRelativelyFreeDivisor_nsmul_of_isRelativelyNef sY sZ hYQ
      fY hfY hKY hGbig hG0 V0 hV0eff hV0le hV0G hV0klt hΔconv hnef
  have hnn : convexHull ℝ (QDivisor.toRDivisor '' (V0 : Set (QDivisor Y))) ⊆
      {D : RDivisor Y | ∀ P, 0 ≤ D.coeff P} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩ P
      rw [QDivisor.coeff_toRDivisor]
      exact_mod_cast hV0eff q hq P
    · intro x hx y hy a b ha hb _ P
      simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx P)) (mul_nonneg hb (hy P))
  exact ⟨VQ, fun Γ hΓ => ⟨hrelhull Γ hΓ, hnn (hsub hΓ)⟩, hΔVQ, hrel, hb⟩

end UniformFreeness

section FreePolytope

/-- For `f_Y : Y ⟶ T`, a divisor `K` and a boundary `Γ₀` on `Y`: there are effective `ℚ`-divisors
`Γ₁, …, Γ_N` with `Supp Γᵢ ⊆ Supp Γ₀`, positive integers `mᵢ` such that `mᵢ (K + Γᵢ)` is a Cartier
divisor free over `T`, and `ε > 0` such that every `Γ'` in the smallest rational affine hull of
`Γ₀` with `|coeff_P Γ' - coeff_P Γ₀| < ε` for all `P` is a convex combination of the `Γᵢ`. -/
private def HasFreePolytope {Y T : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y]
    (fY : Y ⟶ T) (K : Divisor Y) (Γ₀ : RDivisor Y) : Prop :=
  ∃ (N : ℕ) (Γ : Fin N → QDivisor Y) (m : Fin N → ℕ),
    (∀ i, (Γ i).IsEffective ∧ (Γ i).support ⊆ Γ₀.support) ∧
    (∀ i, 0 < m i ∧ ∃ M : Divisor Y, M.IsCartier ∧ IsRelativelyFreeDivisor fY M ∧
      Divisor.toQDivisor M = ((m i : ℕ) : ℤ) • (Divisor.toQDivisor K + Γ i)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ Γ' ∈ RDivisor.smallestRationalAffineHull Γ₀,
      (∀ P, |Γ'.coeff P - Γ₀.coeff P| < ε) →
        Γ' ∈ convexHull ℝ (Set.range fun i => QDivisor.toRDivisor (Γ i))

/-- **The free rational polytope on a log terminal model over a projective base.** -/
private theorem hasFreePolytope_of_isKawamataLogTerminal {Y T : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} {sT : T ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hYQ : IsQFactorial sY) (hYp : Mori.IsProjectiveVariety ℂ sY)
    (hTp : Mori.IsProjectiveVariety ℂ sT) (ψ : Y ⟶ T) (hψs : ψ ≫ sT = sY)
    (hψb : IsBirationalMorphism ψ) {d : ℕ} {K : Divisor Y} {Γ₀ : RDivisor Y}
    (hklt : IsKawamataLogTerminal sY d K Γ₀)
    (hnef : MMP.Flips.IsRelativelyNef ℂ sY ψ (Divisor.toRDivisor K + Γ₀)) :
    HasFreePolytope ψ K Γ₀ := by
  classical
  have hreal : IsRealKltPair sY Γ₀ :=
    Helpers_thm_bqp_klt_compactification.isRealKltPair_of_isKawamataLogTerminal' hklt
  have hΓ0 : 0 ≤ Γ₀ := by
    rw [← DivisorWithCoeffs.isEffective_iff_nonneg]
    exact fun P => (hklt.1.isBoundary P).1
  have hGbig : (0 : QDivisor Y).IsRelativelyBig ψ :=
    QDivisor.isRelativelyBig_zero_of_isBirationalMorphism sY sT hYp hTp ψ hψs hψb
  obtain ⟨VQ, hVQ, hΔVQ, hext, b, hb, hfree⟩ := exists_uniform_freeness hYQ hYp hTp ψ hψs
    ⟨d, hklt.2.1⟩ hΓ0 hreal (G := 0) le_rfl hGbig (by simpa using hΓ0) hnef
  obtain ⟨ε, hε, hεmem⟩ := exists_forall_mem_convexHull VQ hΔVQ hext
  have hQC := MMP.Fourfold.isQCartier_of_isQFactorial sY hYQ
  refine ⟨VQ.card, fun i => (VQ.equivFin.symm i).1, ?_⟩
  have hmem : ∀ i, QDivisor.toRDivisor (VQ.equivFin.symm i).1 ∈
      convexHull ℝ (QDivisor.toRDivisor '' (VQ : Set (QDivisor Y))) := fun i =>
    subset_convexHull ℝ _ ⟨_, (VQ.equivFin.symm i).2, rfl⟩
  have hcart : ∀ i, ∃ c : ℕ, 0 < c ∧
      ((c : ℤ) • (Divisor.toQDivisor K + (VQ.equivFin.symm i).1)).IsCartierDivisor := fun i =>
    (hQC _).exists_pos
  choose c hc0 hcC using hcart
  refine ⟨fun i => b * c i, ⟨fun i => ⟨fun P => ?_, fun P hP => ?_⟩, fun i => ?_, ε, hε,
    fun Γ' hΓ' hclose => ?_⟩⟩
  · have h := (hVQ _ (hmem i)).2 P
    rw [QDivisor.coeff_toRDivisor] at h
    exact_mod_cast h
  · have h1 := (hVQ _ (hmem i)).1.1
    refine h1 ?_
    rw [Finsupp.mem_support_iff] at hP ⊢
    change QDivisor.toRDivisor _ P ≠ 0
    have h2 := QDivisor.coeff_toRDivisor (VQ.equivFin.symm i).1 P
    rw [DivisorWithCoeffs.coeff_apply] at h2
    rw [h2]
    exact_mod_cast hP
  · obtain ⟨D, hD, hDc⟩ := hcC i
    refine ⟨Nat.mul_pos hb (hc0 i), (b : ℤ) • D, hDc.zsmul _, hfree _ (hmem i) (c i) (by exact_mod_cast hc0 i) D hDc ?_, ?_⟩
    · ext P
      have h1 := congrArg (fun q : QDivisor Y => q.coeff P) hD
      simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
        Divisor.coeff_toQDivisor, smul_eq_mul] at h1
      simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
        Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, smul_eq_mul]
      have h2 : ((D.coeff P : ℤ) : ℝ) = ((((c i : ℕ) : ℤ) : ℚ) * ((K.coeff P : ℚ) + ((VQ.equivFin.symm i).1.coeff P)) : ℚ) := by
        exact_mod_cast h1
      rw [h2]
      push_cast
      ring
    · rw [map_zsmul, hD, smul_smul]
      push_cast
      simp only [Nat.cast_mul]
  · have h := hεmem Γ' hΓ' hclose
    convert h using 2
    ext D
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, (VQ.equivFin.symm i).2, rfl⟩
    · rintro ⟨q, hq, rfl⟩; exact ⟨VQ.equivFin ⟨q, hq⟩, by simp⟩

end FreePolytope

section ProjectiveBase

private theorem genericPoint_mem_of_nonempty' {X : Scheme.{0}} [IrreducibleSpace X] {U : X.Opens}
    (hU : (U : Set X).Nonempty) : genericPoint X ∈ U :=
  (genericPoint_specializes _).mem_open U.2 hU.choose_spec

private theorem isDominant_fromSpecStalk_genericPoint' (X : Scheme.{0}) [IrreducibleSpace X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono (Set.singleton_subset_iff.mpr ⟨_, Scheme.fromSpecStalk_closedPoint⟩) ?_⟩
  rw [dense_iff_closure_eq, (genericPoint_spec X).def]

/-- If `ψ'` is an inverse of `ψ : X ⤏ Y` and `φ : Spec k(X) ⟶ Spec k(Y)` lifts
`Spec k(X) ⟶ Y` along `ψ`, then `Spec k(X) ⟶ Spec k(Y) ⟶ X` along `ψ'` is the canonical map. -/
private theorem comp_fromFunctionField_eq_of_isInverse' {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y]
    {ψ : X.RationalMap Y} {ψ' : Y.RationalMap X} (hinv : MMP.Mori.RationalMap.IsInverse ψ ψ')
    (φ : Spec X.functionField ⟶ Spec Y.functionField)
    (hφ : φ ≫ Y.fromSpecStalk (genericPoint Y) = ψ.fromFunctionField) :
    φ ≫ ψ'.fromFunctionField = X.fromSpecStalk (genericPoint X) := by
  obtain ⟨e, he1, he2⟩ := hinv
  have hx : genericPoint X ∈ e.source := genericPoint_mem_of_nonempty' e.dense_source.nonempty
  have hy : genericPoint Y ∈ e.target := genericPoint_mem_of_nonempty' e.dense_target.nonempty
  have hψ : ψ.fromFunctionField = e.source.fromSpecStalkOfMem (genericPoint X) hx ≫
      e.iso.hom ≫ e.target.ι := by
    rw [← he1, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  have hψ' : ψ'.fromFunctionField = e.target.fromSpecStalkOfMem (genericPoint Y) hy ≫
      e.iso.inv ≫ e.source.ι := by
    rw [← he2, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  have c : φ ≫ e.target.fromSpecStalkOfMem (genericPoint Y) hy =
      e.source.fromSpecStalkOfMem (genericPoint X) hx ≫ e.iso.hom := by
    rw [← cancel_mono e.target.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, hφ, hψ,
      Category.assoc]
  rw [hψ', ← Category.assoc, c, Category.assoc, Iso.hom_inv_id_assoc,
    Scheme.Opens.fromSpecStalkOfMem_ι]

/-- On a common model `p : T ⟶ X`, `q : T ⟶ Y` of a rational map `φ` over `Z`, with `Z`
separated, the two composites `T ⟶ Z` agree. -/
private theorem comp_eq_comp_of_isOver_of_comp_eq' {X Y Z T S : Scheme.{0}} (sZ : Z ⟶ S)
    [IsSeparated sZ]
    [IsIntegral T] [IsIntegral X] (fX : X ⟶ Z) (fY : Y ⟶ Z) {φ : X.RationalMap Y}
    (hover : MMP.Flips.RationalMap.IsOver fX fY φ) (p : T ⟶ X) (q : T ⟶ Y) [IsDominant p]
    {h : X.RationalMap T} (hh : MMP.Mori.RationalMap.IsInverse p.toRationalMap h)
    (hhq : h.compHom q = φ) (hs : (p ≫ fX) ≫ sZ = (q ≫ fY) ≫ sZ) : p ≫ fX = q ≫ fY := by
  have := isDominant_fromSpecStalk_genericPoint' T
  refine ext_of_isDominant_of_isSeparated sZ hs (T.fromSpecStalk (genericPoint T)) ?_
  set σ : Spec T.functionField ⟶ Spec X.functionField :=
    Spec.map (CommRingCat.ofHom (functionFieldMap p))
  have hσ : σ ≫ X.fromSpecStalk (genericPoint X) = T.fromSpecStalk (genericPoint T) ≫ p :=
    functionFieldMap_fromSpecStalk p
  have h1 : σ ≫ h.fromFunctionField = T.fromSpecStalk (genericPoint T) :=
    comp_fromFunctionField_eq_of_isInverse' hh σ
      (by rw [hσ, MMP.Flips.RationalMap.fromFunctionField_hom])
  have h2 : φ.fromFunctionField ≫ fY = X.fromSpecStalk (genericPoint X) ≫ fX := by
    rw [← MMP.Flips.RationalMap.fromFunctionField_compHom, hover,
      MMP.Flips.RationalMap.fromFunctionField_hom]
  calc T.fromSpecStalk (genericPoint T) ≫ p ≫ fX
      = σ ≫ X.fromSpecStalk (genericPoint X) ≫ fX := by rw [reassoc_of% hσ]
    _ = σ ≫ φ.fromFunctionField ≫ fY := by rw [h2]
    _ = σ ≫ h.fromFunctionField ≫ q ≫ fY := by
      rw [← hhq, MMP.Flips.RationalMap.fromFunctionField_compHom, Category.assoc]
    _ = T.fromSpecStalk (genericPoint T) ≫ q ≫ fY := by rw [reassoc_of% h1]

/-- A log terminal model over a projective base is birational over the base. -/
private theorem isBirationalMorphism_of_isLogTerminalModel {Tb Sb Y : Scheme.{0}}
    {sTb : Tb ⟶ Spec (.of ℂ)} {sSb : Sb ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Sb] [IsLocallyNoetherian Sb] [IsNormal Sb] [CompactSpace Sb]
    [LocallyOfFiniteType sSb] [IsLocallyNoetherian Y] [IsNormal Y]
    (hTbp : Mori.IsProjectiveVariety ℂ sTb) {πb : Sb ⟶ Tb} {ψ : Y ⟶ Tb} {d : ℕ}
    {Kb : Divisor Sb} {Θb : RDivisor Sb} {μ : Sb.RationalMap Y}
    (hπbb : IsBirationalMorphism πb) (hπbs : πb ≫ sTb = sSb) (hψs : ψ ≫ sTb = sY)
    (h : RationalMap.IsLogTerminalModel sSb sY πb ψ d Kb Θb μ) : IsBirationalMorphism ψ := by
  haveI hTv := hTbp.toIsVariety
  haveI : IsIntegral Tb := hTv.toIsIntegral
  haveI : IsSeparated sTb := hTv.toIsSeparated
  have hYv := h.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType ψ := by
    have hc : LocallyOfFiniteType (ψ ≫ sTb) := by rw [hψs]; infer_instance
    exact LocallyOfFiniteType.of_comp (f := ψ) (g := sTb) hc
  have hbc := h.isNegative.isBirationalContractionOver
  haveI : IsProper ψ := hbc.isGrothendieckProjective_target.isProper
  obtain ⟨W, p, q, hcr, -⟩ := h.isNegative.exists_commonResolution
  haveI hWv := hcr.isNormalVariety.1
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : IsDominant p := hcr.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hcr.isBirationalMorphism_snd.isDominant
  haveI : LocallyOfFiniteType q := by
    have hc : LocallyOfFiniteType (q ≫ sY) := by
      rw [hcr.comp_eq_comp]; exact hWv.toLocallyOfFiniteType
    exact LocallyOfFiniteType.of_comp (f := q) (g := sY) hc
  haveI : IsProper q := hcr.isGrothendieckProjective_snd.isProper
  obtain ⟨hh, hh1, hh2⟩ := hcr.exists_isInverse_compHom
  have hcomm : p ≫ πb = q ≫ ψ :=
    comp_eq_comp_of_isOver_of_comp_eq' sTb πb ψ hbc.isOver p q hh1 hh2 (by
      rw [Category.assoc, Category.assoc, hπbs, hψs, hcr.comp_eq_comp])
  have hy : IsBirationalMorphism (q ≫ ψ) := by
    rw [← hcomm]
    exact MMP.Fourfold.Oai4C1.CommonModel.isBirationalMorphism_comp hcr.isBirationalMorphism_fst hπbb
  haveI : LocallyOfFiniteType ψ := inferInstance
  exact (Helpers_thm_bqp_klt_compactification.isBirationalMorphism_of_comp_birational q ψ hy).2

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor' {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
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

/-- **A log terminal model over a projective base, with its free rational polytope.** -/
private theorem exists_isLogTerminalModel_hasFreePolytope {d : ℕ}
    (hC : ExistenceOfLogTerminalModels d) {Tb Sb : Scheme.{0}} {sTb : Tb ⟶ Spec (.of ℂ)}
    [IsNormal Tb] (hTbp : Mori.IsProjectiveVariety ℂ sTb)
    [IsIntegral Sb] [IsLocallyNoetherian Sb] [IsNormal Sb] [CompactSpace Sb]
    {sSb : Sb ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sSb] {πb : Sb ⟶ Tb}
    (hπb : IsGrothendieckProjective πb) (hπbb : IsBirationalMorphism πb)
    (hπbs : πb ≫ sTb = sSb) {Kb : Divisor Sb} {Θb : RDivisor Sb}
    (hΘb : IsKawamataLogTerminal sSb d Kb Θb) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (ψ : Y ⟶ Tb) (μ : Sb.RationalMap Y), ψ ≫ sTb = sY ∧
      RationalMap.IsLogTerminalModel sSb sY πb ψ d Kb Θb μ ∧
      HasFreePolytope ψ (Mori.RationalMap.transformDivisor μ Kb)
        (Mori.RationalMap.transformDivisor μ Θb) := by
  have hSn : IsNormalVariety ℂ sSb := hΘb.1.isNormalVariety
  haveI hTv := hTbp.toIsVariety
  haveI : IsIntegral Tb := hTv.toIsIntegral
  haveI : LocallyOfFiniteType sTb := hTv.toLocallyOfFiniteType
  have hsTb : IsGrothendieckProjective sTb :=
    (isProjective_iff_isProjectiveMorphism_of_isAffine sTb).2 hTbp.isProjective
  have hbig : Θb.IsBigOver πb := RDivisor.isBigOver_of_isBirationalMorphism (sX := sTb) hπb hπbb Θb
  obtain ⟨D, hD0, hlin⟩ := RDivisor.exists_nonneg_rLinearlyEquivalentOver_of_isBirationalMorphism
    (sX := sTb) hsTb (g := πb) (by rw [hπbs]; exact hSn) hπb hπbb (D := Divisor.toRDivisor Kb + Θb)
    hΘb.2.2.1
  obtain ⟨Y, hYLN, hYN, sY, ψ, μ, hψs, hltm⟩ := hC Tb sTb hTbp Sb sSb πb hπbs Kb Θb hΘb hbig D
    ((DivisorWithCoeffs.isEffective_iff_nonneg).2 hD0) hlin
  haveI := hYLN
  haveI := hYN
  have hYv := hltm.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hbc := hltm.isNegative.isBirationalContractionOver
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hTbp hbc.isGrothendieckProjective_target hψs
  have hψb := isBirationalMorphism_of_isLogTerminalModel hTbp hπbb hπbs hψs hltm
  have hnp : RationalMap.IsNonPositive sSb sY πb ψ μ (Divisor.toRDivisor Kb + Θb) := by
    refine ⟨hbc, ?_⟩
    obtain ⟨W, p, q, h1, hW, hWN, pD, qD, h2, h3, h4, h5, -⟩ :=
      hltm.isNegative.exists_commonResolution
    exact ⟨W, p, q, h1, hW, hWN, pD, qD, h2, h3, h4, h5⟩
  have hkltY := RationalMap.IsNonPositive.isKawamataLogTerminal_transformDivisor hnp hΘb
    ⟨hYv, hYN⟩
  refine ⟨Y, hYLN, hYN, sY, ψ, μ, hψs, hltm, hasFreePolytope_of_isKawamataLogTerminal
    hltm.isQFactorial_target hYp hTbp ψ hψs hψb hkltY ?_⟩
  have hnef := hltm.isRelativelyNef
  rw [map_add, transformDivisor_toRDivisor'] at hnef
  exact hnef

end ProjectiveBase

section Compactification

/-- If `i ≫ f̄ = f ≫ j` with `i`, `j` open immersions and `f` birational, then `f̄` is birational:
on a nonempty open `W` of the source where `f` is an open immersion, `f̄` restricted to the image
of `W` is the open immersion `W ⟶ T ⟶ T̄`. -/
private theorem isBirationalMorphism_of_comp_eq' {S T Sb Tb : Scheme.{0}} [IrreducibleSpace Sb]
    [IrreducibleSpace Tb] [Nonempty S] {f : S ⟶ T} {fb : Sb ⟶ Tb} {i : S ⟶ Sb} {j : T ⟶ Tb}
    [IsOpenImmersion i] [IsOpenImmersion j] (h : i ≫ fb = f ≫ j)
    (hf : IsBirationalMorphism f) : IsBirationalMorphism fb := by
  obtain ⟨W, hW, hWo⟩ := hf.exists_isOpenImmersion
  have hc : (i.isoImage W).hom ≫ (i ''ᵁ W).ι = W.ι ≫ i := Scheme.Hom.isoImage_hom_ι _ _
  have e : (i ''ᵁ W).ι ≫ fb = (i.isoImage W).inv ≫ (W.ι ≫ f) ≫ j := by
    rw [← cancel_epi (i.isoImage W).hom, reassoc_of% hc, Iso.hom_inv_id_assoc]
    simp only [Category.assoc]
    rw [h]
  have : IsOpenImmersion ((i ''ᵁ W).ι ≫ fb) := by rw [e]; infer_instance
  obtain ⟨w, hw⟩ := hW
  exact MMP.Spreading.isBirationalMorphism_of_isOpenImmersion_ι_comp' fb (i ''ᵁ W)
    ⟨i w, w, hw, rfl⟩

/-- A dense open subvariety has the dimension of the ambient variety. -/
private theorem topologicalKrullDim_eq_of_isOpenImmersion' {S Sb : Scheme.{0}}
    (sS : S ⟶ Spec (.of ℂ)) (sSb : Sb ⟶ Spec (.of ℂ)) [MMP.Mori.IsVariety ℂ sS]
    [MMP.Mori.IsVariety ℂ sSb] [Nonempty S] (i : S ⟶ Sb) [IsOpenImmersion i] :
    topologicalKrullDim Sb = topologicalKrullDim S := by
  have : IsIntegral S := AlgebraicGeometry.IsVariety.toIsIntegral (f := sS)
  have : IsIntegral Sb := AlgebraicGeometry.IsVariety.toIsIntegral (f := sSb)
  have : IsOpenImmersion ((⊤ : S.Opens).ι ≫ i) := inferInstance
  obtain ⟨x⟩ := ‹Nonempty S›
  exact MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sSb sS
    (MMP.Spreading.isBirationalMorphism_of_isOpenImmersion_ι_comp' i ⊤ ⟨x, trivial⟩)

open MMP.Positivity in
/-- A canonical divisor `K` of a dense open subvariety `i : S ⟶ S̄` of a normal variety extends to
a canonical divisor `K̄` of `S̄` with the same coefficient along the closure of every prime divisor
of `S`: write `K = div(ω)` for a rational top form `ω` on `S` and take `K̄ = div(ω̄)` for the form
`ω̄` on `S̄` with `i^* ω̄ = ω`, which exists since `i` induces an isomorphism of function fields.
-/
private theorem exists_isCanonicalDivisor_coeff_primeDivisorMap' {S Sb : Scheme.{0}}
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S] [IsIntegral Sb]
    [IsLocallyNoetherian Sb] [IsNormal Sb] [CompactSpace Sb] {sSb : Sb ⟶ Spec (.of ℂ)}
    (hSb : IsNormalVariety ℂ sSb) (i : S ⟶ Sb) [IsOpenImmersion i] [Nonempty S] {n : ℕ}
    {K : Divisor S} (hK : K.IsCanonicalDivisor (i ≫ sSb) n) :
    ∃ Kb : Divisor Sb, Kb.IsCanonicalDivisor sSb n ∧
      ∀ P, Kb.coeff (OpenWeilRestriction.primeDivisorMap i P) = K.coeff P := by
  have : LocallyOfFiniteType sSb := hSb.1.toLocallyOfFiniteType
  have : MMP.Mori.IsVariety ℂ sSb := hSb.1
  have : QuasiCompact (i ≫ sSb) := inferInstance
  have hS : IsNormalVariety ℂ (i ≫ sSb) := ⟨(MMP.Mori.isVariety_iff ℂ _).mpr
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance⟩
  have : MMP.Mori.IsVariety ℂ (i ≫ sSb) := hS.1
  have : LocallyOfFiniteType (i ≫ sSb) := inferInstance
  obtain ⟨x⟩ := ‹Nonempty S›
  have hib : IsBirationalMorphism i := by
    have : IsOpenImmersion ((⊤ : S.Opens).ι ≫ i) := inferInstance
    exact MMP.Spreading.isBirationalMorphism_of_isOpenImmersion_ι_comp' i ⊤ ⟨x, trivial⟩
  have := hib.isDominant
  have hbij := hib.functionFieldMap_bijective
  have hn : topologicalKrullDim Sb = n := by
    rw [topologicalKrullDim_eq_of_isOpenImmersion' (i ≫ sSb) sSb i, hK.topologicalKrullDim_eq]
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sSb) hn
  obtain ⟨ω₁, hω₁0, hω₁⟩ := IsCanonicalDivisor.exists_ordForm_eq hS hK
  let := functionFieldAlgebra sSb
  let := functionFieldAlgebra (i ≫ sSb)
  let := functionFieldMapAlgebra i
  have := isScalarTower_functionFieldMap sSb i
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_bijective sSb i hbij hd
  obtain ⟨g, hg⟩ := hbij.2
    ((ZTensorPower.basis (basisOfSpanSingleton hω.2.1 hω.2.2) 1).repr ω₁ ())
  let τ : RationalPluriForms sSb n 1 :=
    g • ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) 1 ()
  have hpull : pullbackRationalPluriForms sSb i τ = ω₁ := by
    change pullbackForms (K := Sb.functionField) (K' := S.functionField) 1 τ = ω₁
    rw [pullbackForms_eq hω, pullbackFormsAlong]
    simp only [τ, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
    change functionFieldMap i g • _ = ω₁
    rw [hg]
    exact basis_unit_repr_smul _ ω₁
  have hτ0 : τ ≠ 0 := by
    intro h0
    apply hω₁0
    rw [← hpull, h0]
    change pullbackForms (K := Sb.functionField) (K' := S.functionField) 1 0 = 0
    rw [pullbackForms_eq hω, pullbackFormsAlong]
    simp
  obtain ⟨Kb₀, hKb₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sSb hSb hn
  have hlin := linearlyEquivalent_divisorOfForm_zsmul hSb hKb₀ hτ0
  rw [one_zsmul] at hlin
  refine ⟨divisorOfForm τ, hKb₀.of_linearlyEquivalent hlin, fun P => ?_⟩
  rw [coeff_divisorOfForm, ← hω₁ P, ← hpull]
  exact (ordForm_pullbackRationalPluriForms_of_isIso i hbij hd P _
    (OpenWeilRestriction.genericPoint_primeDivisorMap i P).symm τ).symm

/-- **A `ℚ`-factorial klt compactification of `f` whose canonical divisor extends `K`.** -/
private theorem exists_compactificationData' {d : ℕ} (hC : ExistenceOfLogTerminalModels d)
    {T : Scheme.{0}} (sT : T ⟶ Spec (.of ℂ)) [IsAffine T] (hT : Mori.IsNormalVariety ℂ sT)
    {S : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    (sS : S ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sS] (hSQ : IsQFactorial sS)
    (f : S ⟶ T) (hf : IsGrothendieckProjective f) (hfb : IsBirationalMorphism f)
    (hfs : f ≫ sT = sS) (K : Divisor S) (Θ : RDivisor S)
    (hΘ : IsKawamataLogTerminal sS d K Θ) :
    ∃ (Ub : Scheme.{0}) (sUb : Ub ⟶ Spec (.of ℂ)) (ι : T ⟶ Ub) (_ : IsOpenImmersion ι)
      (Xb : Scheme.{0}) (_ : IsIntegral Xb) (_ : IsLocallyNoetherian Xb) (_ : IsNormal Xb)
      (_ : CompactSpace Xb) (sXb : Xb ⟶ Spec (.of ℂ)) (_ : LocallyOfFiniteType sXb)
      (πb : Xb ⟶ Ub) (j : S ⟶ Xb) (_ : IsOpenImmersion j) (Kb : Divisor Xb),
      Mori.IsNormalVariety ℂ sUb ∧ Mori.IsProjectiveVariety ℂ sUb ∧ ι ≫ sUb = sT ∧
      Mori.IsProjectiveVariety ℂ sXb ∧ IsQFactorial sXb ∧ IsGrothendieckProjective πb ∧
      IsBirationalMorphism πb ∧ πb ≫ sUb = sXb ∧ j ≫ πb = f ≫ ι ∧
      j.opensRange = πb ⁻¹ᵁ ι.opensRange ∧ j ≫ sXb = sS ∧
      IsKawamataLogTerminal sXb d Kb (DivisorWithCoeffs.closure j Θ) ∧
      ∀ P, Kb.coeff (OpenWeilRestriction.primeDivisorMap j P) = K.coeff P := by
  haveI : IsNormal T := hT.2
  haveI hTi : IsIntegral T := hT.1.toIsIntegral
  have hTq : Mori.IsQuasiProjectiveVariety ℂ sT :=
    MMP.Fourfold.isQuasiProjectiveVariety_of_isProjectiveMorphism hT.1 hT.1 (f := 𝟙 T)
      (Category.id_comp _) (isProjectiveMorphism_of_isProjective_of_isAffine (𝟙 T)
        (AlgebraicGeometry.isProjective_id T))
  obtain ⟨Ub, sUb, ι, hι, hUn, hUp, hιs, Xb, h1, h2, h3, h4, sXb, h5, πb, j, hj, hXp, hXQ, hπp,
    hπs, hjπ, hrange, Kb₀, hKb₀⟩ :=
    exists_qFactorial_kltCompactification hC sT hTq sS hSQ f hf hfs K Θ hΘ
  haveI := hj
  haveI := h1
  haveI := h2
  haveI := h3
  haveI := h4
  haveI := h5
  haveI : IsIntegral Ub := hUn.1.toIsIntegral
  haveI : Nonempty S := ⟨genericPoint S⟩
  have hjs : j ≫ sXb = sS := by
    rw [← hπs, ← Category.assoc, hjπ, Category.assoc, hιs, hfs]
  have hbir : IsBirationalMorphism πb := isBirationalMorphism_of_comp_eq' hjπ hfb
  have hK' : K.IsCanonicalDivisor (j ≫ sXb) d := by rw [hjs]; exact hΘ.2.1
  obtain ⟨Kb, hKb, hKbc⟩ := exists_isCanonicalDivisor_coeff_primeDivisorMap' hXQ.1 j hK'
  exact ⟨Ub, sUb, ι, hι, Xb, h1, h2, h3, h4, sXb, h5, πb, j, hj, Kb, hUn, hUp, hιs, hXp, hXQ, hπp,
    hbir, hπs, hjπ, hrange, hjs,
    Helpers_thm_bqp_klt_compactification.isKawamataLogTerminal_of_isCanonicalDivisor hXQ.1
      hKb₀.2.1 hKb hKb₀, hKbc⟩

/-- The morphism `f` has a `ℚ`-factorial klt compactification `πb : Xb ⟶ Ub` whose canonical
divisor `Kb` extends `K`, and `Kb + Θ̄` has a log terminal model `μb` over `Ub` with a free
rational polytope around `μb_* Θ̄`, where `Θ̄` is the closure of `Θ`. -/
private theorem exists_compactifiedModel {d : ℕ} (hC : ExistenceOfLogTerminalModels d)
    {T : Scheme.{0}} (sT : T ⟶ Spec (.of ℂ)) [IsAffine T] (hT : Mori.IsNormalVariety ℂ sT)
    {S : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    (sS : S ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sS] (hSQ : IsQFactorial sS)
    (f : S ⟶ T) (hf : IsGrothendieckProjective f) (hfb : IsBirationalMorphism f)
    (hfs : f ≫ sT = sS) (K : Divisor S) (Θ : RDivisor S)
    (hΘ : IsKawamataLogTerminal sS d K Θ) :
    ∃ (Ub : Scheme.{0}) (sUb : Ub ⟶ Spec (.of ℂ)) (ι : T ⟶ Ub) (_ : IsOpenImmersion ι)
      (Xb : Scheme.{0}) (_ : IsIntegral Xb) (_ : IsLocallyNoetherian Xb) (_ : IsNormal Xb)
      (_ : CompactSpace Xb) (sXb : Xb ⟶ Spec (.of ℂ)) (_ : LocallyOfFiniteType sXb)
      (πb : Xb ⟶ Ub) (j : S ⟶ Xb) (_ : IsOpenImmersion j) (Kb : Divisor Xb),
      Mori.IsNormalVariety ℂ sUb ∧ Mori.IsProjectiveVariety ℂ sUb ∧ ι ≫ sUb = sT ∧
      Mori.IsProjectiveVariety ℂ sXb ∧ IsQFactorial sXb ∧ IsGrothendieckProjective πb ∧
      IsBirationalMorphism πb ∧ πb ≫ sUb = sXb ∧ j ≫ πb = f ≫ ι ∧
      j.opensRange = πb ⁻¹ᵁ ι.opensRange ∧ j ≫ sXb = sS ∧
      IsKawamataLogTerminal sXb d Kb (DivisorWithCoeffs.closure j Θ) ∧
      (∀ P, Kb.coeff (OpenWeilRestriction.primeDivisorMap j P) = K.coeff P) ∧
      ∃ (Yb : Scheme.{0}) (_ : IsLocallyNoetherian Yb) (_ : IsNormal Yb)
        (sYb : Yb ⟶ Spec (.of ℂ)) (ψb : Yb ⟶ Ub) (μb : Xb.RationalMap Yb),
        ψb ≫ sUb = sYb ∧
        RationalMap.IsLogTerminalModel sXb sYb πb ψb d Kb (DivisorWithCoeffs.closure j Θ) μb ∧
        HasFreePolytope ψb (Mori.RationalMap.transformDivisor μb Kb)
          (Mori.RationalMap.transformDivisor μb (DivisorWithCoeffs.closure j Θ)) := by
  obtain ⟨Ub, sUb, ι, hι, Xb, h1, h2, h3, h4, sXb, h5, πb, j, hj, Kb, hUn, hUp, hιs, hXp, hXQ,
    hπp, hbir, hπs, hjπ, hrange, hjs, hklt, hKc⟩ :=
    exists_compactificationData' hC sT hT sS hSQ f hf hfb hfs K Θ hΘ
  haveI := hUn.2
  obtain ⟨Yb, hY1, hY2, sYb, ψb, μb, hψs, hltm, hfree⟩ :=
    exists_isLogTerminalModel_hasFreePolytope hC hUp hπp hbir hπs hklt
  exact ⟨Ub, sUb, ι, hι, Xb, h1, h2, h3, h4, sXb, h5, πb, j, hj, Kb, hUn, hUp, hιs, hXp, hXQ, hπp,
    hbir, hπs, hjπ, hrange, hjs, hklt, hKc, Yb, hY1, hY2, sYb, ψb, μb, hψs, hltm, hfree⟩

end Compactification

section IsoTransport

private theorem isProjective_of_isIso' {Y Z : Scheme.{0}} (e : Y ⟶ Z) [IsIso e] :
    IsGrothendieckProjective e := by
  obtain ⟨E, h1, h2, h3, i, hi, hie⟩ := AlgebraicGeometry.isProjective_id Z
  haveI := hi
  exact ⟨E, h1, h2, h3, e ≫ i, inferInstance, by rw [Category.assoc, hie, Category.comp_id]⟩

private theorem isSeparated_terminal_of'' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) : IsSeparated (X ↘ ⊤_ Scheme) := by
  haveI := hX.1.toIsSeparated
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- An isomorphism of normal varieties, whose composite with a projective morphism `π'` is
projective, is a birational contraction over the base of `π'`. -/
private theorem isBirationalContractionOver_of_isIso {X X' U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sX' : X' ⟶ Spec (.of ℂ)} (e : X ⟶ X') [IsIso e]
    (hes : e ≫ sX' = sX) {π' : X' ⟶ U} (hX : IsNormalVariety ℂ sX) (hX' : IsNormalVariety ℂ sX')
    (hπ : IsGrothendieckProjective (e ≫ π')) (hπ' : IsGrothendieckProjective π') :
    RationalMap.IsBirationalContractionOver (e ≫ π') π' e.toRationalMap := by
  haveI := hX.1.toIsIntegral
  haveI := hX.2
  haveI := hX.1.toLocallyOfFiniteType
  haveI := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI := hX'.1.toIsIntegral
  haveI := hX'.2
  haveI := hX'.1.toLocallyOfFiniteType
  haveI := LocallyOfFiniteType.isLocallyNoetherian sX'
  haveI : IsProper e := (isProjective_of_isIso' e).isProper
  haveI : IsProper π' := hπ'.isProper
  haveI : IsDominant e := inferInstance
  haveI := isSeparated_terminal_of'' hX'
  have hqb : IsBirationalMorphism e := isBirationalMorphism_of_isIso e
  have hYq : IsNormalVariety ℂ (e ≫ sX') := hes ▸ hX
  have hover : MMP.Flips.RationalMap.IsOver (e ≫ π') π' e.toRationalMap := by
    rw [MMP.Flips.RationalMap.IsOver, Scheme.Hom.toRationalMap,
      ← Scheme.RationalMap.compHom_toRationalMap]
    rfl
  have hcodim := RationalMap.isMorphismInCodimOne_of_isOver hX (e ≫ π') π' e.toRationalMap hover
  have hnotinv : ∀ F, ¬ RationalMap.IsInverseExceptional e.toRationalMap F := by
    intro F hF
    obtain ⟨E, hE, -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hX' hYq hqb F
    exact hF E ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff e E F).2 hE)
  exact ⟨hπ, hπ', hqb, hover, hcodim, hnotinv⟩

end IsoTransport

section RestrictPolytope

section Hull

variable {α β : Type*}

/-- A rational linear form evaluated on a real finitely supported function, summed over either
support. -/
private theorem sum_ratCast_mul_comm' (c : α →₀ ℚ) (D : α →₀ ℝ) :
    (c.sum fun P cP => (cP : ℝ) * D P) = D.sum fun P t => (c P : ℝ) * t := by
  classical
  rw [Finsupp.sum_of_support_subset c Finset.subset_union_left _ (by simp),
    Finsupp.sum_of_support_subset D Finset.subset_union_right _ (by simp)]

/-- A rational linear form on `β`, evaluated on the push-forward of `D` along an injective map, is
the pulled-back form evaluated on `D`. -/
private theorem sum_ratCast_mul_mapDomain' {g : α → β} (hg : Function.Injective g) (c : β →₀ ℚ)
    (D : α →₀ ℝ) :
    (c.sum fun P cP => (cP : ℝ) * Finsupp.mapDomain g D P) =
      (Finsupp.comapDomain g c hg.injOn).sum fun W cW => (cW : ℝ) * D W := by
  rw [sum_ratCast_mul_comm', sum_ratCast_mul_comm',
    Finsupp.sum_mapDomain_index (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _]
  rfl

/-- Push-forward of real divisors along an injective map of prime divisors identifies the smallest
rational affine hull of `Θ` with that of its push-forward. -/
private theorem isInSmallestRationalAffineHull_mapDomain_iff' {X Y : Scheme.{0}}
    {g : MMP.Mori.PrimeDivisor X → MMP.Mori.PrimeDivisor Y} (hg : Function.Injective g)
    (Θ : RDivisor X) (Ψ : RDivisor Y) :
    IsInSmallestRationalAffineHull (Finsupp.mapDomain g Θ) Ψ ↔
      ∃ Φ : RDivisor X, IsInSmallestRationalAffineHull Θ Φ ∧ Ψ = Finsupp.mapDomain g Φ := by
  classical
  simp only [IsInSmallestRationalAffineHull, DivisorWithCoeffs.coeff_apply]
  rw [Finsupp.mapDomain_support_of_injective hg]
  constructor
  · rintro ⟨hsupp, heq⟩
    have hrange : (Ψ.support : Set _) ⊆ Set.range g := fun P hP => by
      obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp (hsupp hP)
      exact ⟨W, rfl⟩
    have hΨ : Ψ = Finsupp.mapDomain g (Finsupp.comapDomain g Ψ hg.injOn) :=
      (Finsupp.mapDomain_comapDomain g hg Ψ hrange).symm
    refine ⟨Finsupp.comapDomain g Ψ hg.injOn, ⟨fun W hW => ?_, fun c q hc => ?_⟩, hΨ⟩
    · rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at hW
      obtain ⟨W', hW', hgW⟩ := Finset.mem_image.mp (hsupp (Finsupp.mem_support_iff.mpr hW))
      rwa [← hg hgW]
    · have h := heq (Finsupp.mapDomain g c) q
        (by rwa [sum_ratCast_mul_mapDomain' hg, Finsupp.comapDomain_mapDomain g hg])
      rwa [hΨ, sum_ratCast_mul_mapDomain' hg, Finsupp.comapDomain_mapDomain g hg] at h
  · rintro ⟨Φ, ⟨hsupp, heq⟩, rfl⟩
    refine ⟨?_, fun c q hc => ?_⟩
    · rw [Finsupp.mapDomain_support_of_injective hg]
      exact Finset.image_subset_image hsupp
    · rw [sum_ratCast_mul_mapDomain' hg] at hc ⊢
      exact heq _ q hc

end Hull

/-- **The free polytope restricts to an open subscheme.** Let `k : Y ⟶ Ȳ` be an open immersion and
`Γ̄₀` the extension by zero of `Γ₀`. If `Γ̄₁, …, Γ̄_N` are `ℚ`-divisors supported in `Supp Γ̄₀`
whose convex hull contains every `Γ̄' ∈ W(Γ̄₀)` within `ε` of `Γ̄₀`, then their restrictions `Γᵢ`
to `Y` are supported in `Supp Γ₀` and their convex hull contains every `Γ' ∈ W(Γ₀)` within `ε` of
`Γ₀`. -/
private theorem exists_restrictedPolytope {Y Yb : Scheme.{0}} (k : Y ⟶ Yb) [IsOpenImmersion k]
    {Γ0 : RDivisor Y} {Γb0 : RDivisor Yb} {N : ℕ} (Γb : Fin N → QDivisor Yb) {ε : ℝ} (hε : 0 < ε)
    (hsupp : ∀ i, (Γb i).IsEffective ∧
      (Γb i).support ⊆ Γb0.support)
    (hΓb0 : Γb0 = Finsupp.mapDomain (OpenWeilRestriction.primeDivisorMap k) Γ0)
    (hhull : ∀ Γ' ∈ RDivisor.smallestRationalAffineHull Γb0,
      (∀ P, |Γ'.coeff P - Γb0.coeff P| < ε) →
      Γ' ∈ convexHull ℝ (Set.range fun i => QDivisor.toRDivisor (Γb i))) :
    ∃ Γ : Fin N → QDivisor Y,
      (∀ i, (Γ i).IsEffective ∧ (Γ i).support ⊆ Γ0.support) ∧
      (∀ i, Γb i = Finsupp.mapDomain (OpenWeilRestriction.primeDivisorMap k) (Γ i)) ∧
      ∀ Γ' ∈ RDivisor.smallestRationalAffineHull Γ0,
        (∀ P, |Γ'.coeff P - Γ0.coeff P| < ε) →
          Γ' ∈ convexHull ℝ (Set.range fun i => QDivisor.toRDivisor (Γ i)) := by
  classical
  have hg := OpenWeilRestriction.primeDivisorMap_injective k
  set g := OpenWeilRestriction.primeDivisorMap k with hgdef
  subst hΓb0
  have hrange : ∀ i, ((Γb i).support : Set _) ⊆ Set.range g := fun i P hP => by
    obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp
      ((Finsupp.mapDomain_support_of_injective hg Γ0 ▸ (hsupp i).2) hP)
    exact ⟨W, rfl⟩
  refine ⟨fun i => Finsupp.comapDomain g (Γb i) hg.injOn, fun i => ⟨fun P => ?_, fun P hP => ?_⟩,
    fun i => (Finsupp.mapDomain_comapDomain g hg (Γb i) (hrange i)).symm, ?_⟩
  · exact (hsupp i).1 (g P)
  · have h1 : (Γb i) (g P) ≠ 0 := by
      simpa [Finsupp.mem_support_iff] using hP
    have := (hsupp i).2 (Finsupp.mem_support_iff.mpr h1)
    rw [Finsupp.mapDomain_support_of_injective hg] at this
    obtain ⟨W, hW, hWP⟩ := Finset.mem_image.mp this
    rwa [← hg hWP]
  · intro Γ' hΓ' hclose
    have hmem : Finsupp.mapDomain g Γ' ∈ RDivisor.smallestRationalAffineHull
        (Finsupp.mapDomain g Γ0) :=
      (isInSmallestRationalAffineHull_mapDomain_iff' hg Γ0 _).mpr ⟨Γ', hΓ', rfl⟩
    have h := hhull _ hmem fun Q => by
      by_cases hQ : Q ∈ Set.range g
      · obtain ⟨P, rfl⟩ := hQ
        simp only [DivisorWithCoeffs.coeff_apply, Finsupp.mapDomain_apply_of_injective hg]
        exact hclose P
      · simp only [DivisorWithCoeffs.coeff_apply, Finsupp.mapDomain_notin_range _ _ hQ, sub_zero,
          abs_zero]
        exact hε
    let L : RDivisor Yb →ₗ[ℝ] RDivisor Y := Finsupp.lcomapDomain g hg
    have hL : L (Finsupp.mapDomain g Γ') = Γ' := Finsupp.comapDomain_mapDomain g hg Γ'
    have himg := LinearMap.image_convexHull L (Set.range fun i => QDivisor.toRDivisor (Γb i))
    rw [← hL]
    have : L '' Set.range (fun i => QDivisor.toRDivisor (Γb i)) =
        Set.range fun i => QDivisor.toRDivisor (Finsupp.comapDomain g (Γb i) hg.injOn) := by
      rw [← Set.range_comp]
      refine congrArg Set.range (funext fun i => ?_)
      ext P
      have e1 := QDivisor.coeff_toRDivisor (Γb i) (g P)
      have e2 := QDivisor.coeff_toRDivisor (Finsupp.comapDomain g (Γb i) hg.injOn) P
      simp only [DivisorWithCoeffs.coeff_apply] at e1 e2
      change (Finsupp.comapDomain g (QDivisor.toRDivisor (Γb i)) hg.injOn) P =
        (QDivisor.toRDivisor (Finsupp.comapDomain g (Γb i) hg.injOn)) P
      rw [Finsupp.comapDomain_apply, e1, e2, Finsupp.comapDomain_apply]
    rw [← this, ← himg]
    exact ⟨_, h, rfl⟩

end RestrictPolytope

section TransportModel

/-- The coefficient of the push-forward along an isomorphism. -/
private theorem coeff_transformDivisor_iso {X X' : Scheme.{0}} [IsReduced X]
    [IsSeparated (X' ↘ ⊤_ Scheme)] (e : X ⟶ X') [IsIso e] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) (P : MMP.Mori.PrimeDivisor X) :
    (Mori.RationalMap.transformDivisor e.toRationalMap D).coeff
      (OpenWeilRestriction.primeDivisorMap e P) = D.coeff P := by
  have hη : (OpenWeilRestriction.primeDivisorMap e P).genericPoint = e P.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap e P
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff e P _).2 hη.symm)
    (fun E' hE' => ?_) D
  have h' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff e E' _).1 hE'
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (e.isOpenEmbedding.injective (h'.trans hη))

/-- Every prime divisor of the target of an isomorphism is a push-forward. -/
private theorem exists_primeDivisorMap_eq_of_isIso {X X' : Scheme.{0}} (e : X ⟶ X') [IsIso e]
    (Q : MMP.Mori.PrimeDivisor X') : ∃ P, OpenWeilRestriction.primeDivisorMap e P = Q := by
  refine (OpenWeilRestriction.mem_range_primeDivisorMap_iff e Q).2 ?_
  refine ⟨inv e Q.genericPoint, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

private theorem rationalMap_compHom_compHom {X₁ X₂ X₃ X₄ : Scheme.{0}} (φ : X₁.RationalMap X₂)
    (a : X₂ ⟶ X₃) (b : X₃ ⟶ X₄) : (φ.compHom a).compHom b = φ.compHom (a ≫ b) := by
  obtain ⟨φ, rfl⟩ := φ.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  congr 1

private theorem toRationalMap_compHom' {X Z T : Scheme.{0}} (f : X ⟶ Z) (g : Z ⟶ T) :
    f.toRationalMap.compHom g = (f ≫ g).toRationalMap := by
  rw [Scheme.Hom.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.Hom.toPartialMap_compHom]

/-- Transport of a birational contraction along an isomorphism of the base. -/
private theorem isBirationalContractionOver_comp_iso {X Y B B' : Scheme.{0}}
    [CompactSpace B] [QuasiSeparatedSpace B] {π : X ⟶ B'}
    {ψ : Y ⟶ B'} {φ : X.RationalMap Y} (g : B' ⟶ B) [IsIso g]
    (h : RationalMap.IsBirationalContractionOver π ψ φ) :
    RationalMap.IsBirationalContractionOver (π ≫ g) (ψ ≫ g) φ := by
  refine ⟨MMP.isProjective_comp h.isGrothendieckProjective (isProjective_of_isIso' g),
    MMP.isProjective_comp h.isGrothendieckProjective_target (isProjective_of_isIso' g),
    h.isBirational, ?_, h.isMorphismInCodimOne, h.not_isInverseExceptional⟩
  unfold MMP.Flips.RationalMap.IsOver
  rw [← rationalMap_compHom_compHom, h.isOver, toRationalMap_compHom']

/-- Nefness over a base transports along an isomorphism of the base. -/
private theorem isRelativelyNef_comp_iso {X B B' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X] {f : X ⟶ B'} (g : B' ⟶ B) [IsIso g]
    {D : RDivisor X} (h : MMP.Flips.IsRelativelyNef ℂ sX f D) :
    MMP.Flips.IsRelativelyNef ℂ sX (f ≫ g) D := by
  obtain ⟨m, r, L, hL, hD, hnef⟩ := h
  refine ⟨m, r, L, hL, hD, fun C hC x hx => hnef C ?_ x hx⟩
  intro y hy
  have := hC y hy
  simp only [Scheme.Hom.comp_apply] at this
  exact g.isOpenEmbedding.injective this

/-- The push-forward along the composite of an isomorphism with a birational contraction. -/
private theorem transformDivisor_comp_iso {X X' Y U' : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sX' : X' ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsIntegral X'] (e : X ⟶ X') [IsIso e]
    (hes : e ≫ sX' = sX) [Nonempty Y] {π' : X' ⟶ U'} {ψ' : Y ⟶ U'}
    (hX : IsNormalVariety ℂ sX) (hX' : IsNormalVariety ℂ sX') (hY : IsNormalVariety ℂ sY)
    (hπ : IsGrothendieckProjective (e ≫ π')) (hπ' : IsGrothendieckProjective π')
    {φ' : X'.RationalMap Y} (hφ' : RationalMap.IsBirationalContractionOver π' ψ' φ')
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor (e.toRationalMap.comp φ') D =
      Mori.RationalMap.transformDivisor φ' (Mori.RationalMap.transformDivisor e.toRationalMap D) :=
  RationalMap.IsBirationalContractionOver.transformDivisor_comp hX hX' hY
    (isBirationalContractionOver_of_isIso e hes hX hX' hπ hπ') hφ' D

private theorem transformDivisor_iso_eq {X X' : Scheme.{0}} [IsReduced X]
    [IsSeparated (X' ↘ ⊤_ Scheme)] (e : X ⟶ X') [IsIso e] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) (D' : DivisorWithCoeffs R X')
    (h : ∀ P, D'.coeff (OpenWeilRestriction.primeDivisorMap e P) = D.coeff P) :
    Mori.RationalMap.transformDivisor e.toRationalMap D = D' := by
  refine Finsupp.ext fun Q' => ?_
  obtain ⟨P, rfl⟩ := exists_primeDivisorMap_eq_of_isIso e Q'
  exact (coeff_transformDivisor_iso e D P).trans (h P).symm

/-- A log terminal model over a base is one over any isomorphic base. -/
private theorem isLogTerminalModel_comp_iso {X Y B B' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace B]
    [QuasiSeparatedSpace B] {π : X ⟶ B'} {ψ : Y ⟶ B'} {n : ℕ} {K : Divisor X} {Θ : RDivisor X}
    {φ : X.RationalMap Y} (g : B' ⟶ B) [IsIso g]
    (h : RationalMap.IsLogTerminalModel sX sY π ψ n K Θ φ) :
    RationalMap.IsLogTerminalModel sX sY (π ≫ g) (ψ ≫ g) n K Θ φ := by
  refine ⟨h.isLogCanonical, h.isQuasiProjectiveVariety_target, h.isQFactorial_target,
    ⟨isBirationalContractionOver_comp_iso g h.isNegative.isBirationalContractionOver,
      h.isNegative.exists_commonResolution⟩, h.isDivisoriallyLogTerminal, ?_⟩
  haveI : QuasiCompact sY := h.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
  exact isRelativelyNef_comp_iso g h.isRelativelyNef

private theorem inv_comp_comp {X X' Y : Scheme.{0}} [IsIntegral X] [IsIntegral X'] [Nonempty Y]
    (e : X ⟶ X') [IsIso e] (φ' : X'.RationalMap Y) :
    (inv e).toRationalMap.comp (e.toRationalMap.comp φ') = φ' := by
  rw [← Scheme.RationalMap.comp_assoc]
  have key : ∀ (r : X'.RationalMap X') (_ : r.IsDominant), r = Scheme.RationalMap.id X' →
      r.comp φ' = φ' := by
    rintro r _ rfl
    exact Scheme.RationalMap.id_comp φ'
  refine key _ inferInstance ?_
  rw [Scheme.RationalMap.comp_toRationalMap, toRationalMap_compHom', IsIso.inv_hom_id]

/-- A common resolution `(V, r, s)` of `f.comp ψ` is a common resolution `(V, r ≫ f, s)` of `ψ`. -/
private theorem isCommonResolution_comp' {X Z W V : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sW : W ⟶ Spec (.of ℂ)} [IsIntegral X] [IsIntegral Z] [IsIntegral V] [CompactSpace X]
    [IsLocallyNoetherian X] {f : Z ⟶ X} [IsDominant f] (hfb : IsBirationalMorphism f)
    (hfp : IsGrothendieckProjective f) {r : V ⟶ Z} {s : V ⟶ W} {φ : Z.RationalMap W}
    (hres : IsCommonResolution (f ≫ sX) sW φ r s) {ψ : X.RationalMap W}
    (hψ : f.toRationalMap.comp ψ = φ) : IsCommonResolution sX sW ψ (r ≫ f) s := by
  haveI : IsDominant r := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant s := hres.isBirationalMorphism_snd.isDominant
  have hrf : IsBirationalMorphism (r ≫ f) :=
    isBirationalMorphism_comp hres.isBirationalMorphism_fst hfb
  refine ⟨by rw [Category.assoc]; exact hres.isNormalVariety,
    MMP.isProjective_comp hres.isGrothendieckProjective_fst hfp, hrf,
    hres.isGrothendieckProjective_snd, hres.isBirationalMorphism_snd,
    by rw [Category.assoc]; exact hres.comp_eq_comp, ?_⟩
  refine hres.isBirationalMorphism_fst.exists_isInverse_compHom_comp hfb hrf ?_
  obtain ⟨h, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  exact ⟨h, hinv, hcomp.trans hψ.symm⟩

/-- The pull-back of an `ℝ`-Cartier divisor along `p ≫ e⁻¹` for an isomorphism `e`. -/
private theorem isRCartierPullback_comp_inv {X X' W : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [CompactSpace X'] [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] (e : X ⟶ X') [IsIso e] {D : RDivisor X} {D' : RDivisor X'}
    (hD : IsCartierCombination D) (hDD' : ∀ P, D'.coeff (OpenWeilRestriction.primeDivisorMap e P) =
      D.coeff P) {p : W ⟶ X'} [IsDominant p] {pD : RDivisor W}
    (h : IsRCartierPullback p D' pD) : IsRCartierPullback (p ≫ inv e) D pD := by
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback (inv e) hD
  have hGD' : G = D' := by
    refine Finsupp.ext fun Q' => ?_
    obtain ⟨P, rfl⟩ := exists_primeDivisorMap_eq_of_isIso e Q'
    have hη : (OpenWeilRestriction.primeDivisorMap e P).genericPoint = e P.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap e P
    have := MMP.Fourfold.coeff_eq_of_isRCartierPullback (f := inv e)
      (OpenWeilRestriction.primeDivisorMap e P) P (Eq.trans (congrArg (inv e) hη) (by
        rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]; rfl)) hG
    exact this.trans (hDD' P).symm
  subst hGD'
  exact (IsRCartierPullback.comp_iff hG).2 h

/-- A prime divisor is `φ`-exceptional iff the image of its generic point has coheight at least
two. -/
private theorem isExceptional_iff_coheight_aux {X Y : Scheme.{0}} [IrreducibleSpace X]
    [IsReduced X] [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    Mori.RationalMap.IsExceptional φ P ↔ 2 ≤ Order.coheight (g'.hom ⟨P.genericPoint, hP⟩) := by
  have hdef : Mori.RationalMap.DefinedAt φ P.genericPoint :=
    Scheme.RationalMap.mem_domain.mpr ⟨g', hP, hg'⟩
  rw [Mori.RationalMap.isExceptional_iff]
  have hc := MMP.Flips.coe_transform_eq_closure_singleton g' hg' P hP
  constructor
  · intro H
    exact (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp (H hdef)) _
      (by rw [hc]; exact subset_closure rfl)
  · intro H _
    refine MMP.Flips.le_closedsCodimension_iff_le_coheight.mpr fun x hx => ?_
    rw [hc] at hx
    exact H.trans (Order.coheight_anti (specializes_iff_mem_closure.mpr hx))

/-- Exceptionality of a prime divisor for `e ∘ φ'` with `e` an isomorphism. -/
private theorem isExceptional_comp_iso_iff {X X' Y : Scheme.{0}} [IsIntegral X] [IsIntegral X']
    [Nonempty Y] [IsSeparated (Y ↘ ⊤_ Scheme)] (e : X ⟶ X') [IsIso e] (φ' : X'.RationalMap Y)
    (P : Mori.PrimeDivisor X)
    (hdef : Mori.RationalMap.DefinedAt φ' (OpenWeilRestriction.primeDivisorMap e P).genericPoint) :
    Mori.RationalMap.IsExceptional (e.toRationalMap.comp φ') P ↔
      Mori.RationalMap.IsExceptional φ' (OpenWeilRestriction.primeDivisorMap e P) := by
  obtain ⟨g', hP', hg'⟩ := Mori.RationalMap.definedAt_iff.mp hdef
  haveI : IsDominant e.toPartialMap.hom := by
    rw [Scheme.Hom.toPartialMap_hom]
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    exact ⟨(X.topIso.hom ≫ e).isOpenEmbedding.isOpenMap.isOpen_range.dense
      (Set.range_nonempty _)⟩
  have hη : (OpenWeilRestriction.primeDivisorMap e P).genericPoint = e P.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap e P
  have hP1 : P.genericPoint ∈ (e.toPartialMap).domain := by
    rw [Scheme.Hom.toPartialMap_domain]; trivial
  have hy : (e.toPartialMap).hom ⟨P.genericPoint, hP1⟩ ∈ g'.domain := by
    have : (e.toPartialMap).hom ⟨P.genericPoint, hP1⟩ = e P.genericPoint := rfl
    rw [this, ← hη]; exact hP'
  obtain ⟨hd, hh⟩ := Scheme.PartialMap.exists_comp_hom_apply
    e.toPartialMap g' P.genericPoint hP1 hy
  have hg : (e.toPartialMap.comp g').toRationalMap = e.toRationalMap.comp φ' := by
    rw [← Scheme.RationalMap.toRationalMap_comp, hg']
  rw [isExceptional_iff_coheight_aux _ hg P hd, isExceptional_iff_coheight_aux g' hg' _ hP', hh]
  have this : g'.hom ⟨(e.toPartialMap).hom ⟨P.genericPoint, hP1⟩, hy⟩ =
      g'.hom ⟨(OpenWeilRestriction.primeDivisorMap e P).genericPoint, hP'⟩ :=
    congrArg g'.hom (Subtype.ext hη.symm)
  exact Iff.of_eq (congrArg _ (congrArg _ this))

/-- **A log terminal model transports along an isomorphism of the source.** -/
private theorem isLogTerminalModel_of_isIso_source {X X' Y B : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sX' : X' ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    [LocallyOfFiniteType sX'] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace B]
    [QuasiSeparatedSpace B] [B.IsSeparated]
    (e : X ⟶ X') [IsIso e] (hes : e ≫ sX' = sX) {π' : X' ⟶ B} {ψ : Y ⟶ B} {n : ℕ}
    {K : Divisor X} {Θ : RDivisor X} {K' : Divisor X'} {Θ' : RDivisor X'}
    (hK : ∀ P, K'.coeff (OpenWeilRestriction.primeDivisorMap e P) = K.coeff P)
    (hΘ : ∀ P, Θ'.coeff (OpenWeilRestriction.primeDivisorMap e P) = Θ.coeff P)
    (hklt : IsKawamataLogTerminal sX n K Θ) {φ' : X'.RationalMap Y}
    (h : RationalMap.IsLogTerminalModel sX' sY π' ψ n K' Θ' φ') :
    RationalMap.IsLogTerminalModel sX sY (e ≫ π') ψ n K Θ (e.toRationalMap.comp φ') := by
  have hX : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  have hX' : IsNormalVariety ℂ sX' := h.isLogCanonical.1.isNormalVariety
  haveI hYv := h.isQuasiProjectiveVariety_target.toIsVariety
  have hY : IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : Nonempty Y := ⟨genericPoint Y⟩
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hY
  haveI : IsDominant e := inferInstance
  haveI : IsSeparated (X' ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hX'
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hX
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  have hcontr := h.isNegative.isBirationalContractionOver
  haveI : IsProper ψ := hcontr.isGrothendieckProjective_target.isProper
  haveI : IsProper π' := hcontr.isGrothendieckProjective.isProper
  have hπ : IsGrothendieckProjective (e ≫ π') :=
    MMP.isProjective_comp (isProjective_of_isIso' e) hcontr.isGrothendieckProjective
  have hDD' : ∀ P, (Divisor.toRDivisor K' + Θ').coeff (OpenWeilRestriction.primeDivisorMap e P) =
      (Divisor.toRDivisor K + Θ).coeff P := fun P => by
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, hK, hΘ]
  have hT : ∀ (D : RDivisor X) (D' : RDivisor X'),
      (∀ P, D'.coeff (OpenWeilRestriction.primeDivisorMap e P) = D.coeff P) →
      Mori.RationalMap.transformDivisor (e.toRationalMap.comp φ') D =
        Mori.RationalMap.transformDivisor φ' D' := fun D D' hD => by
    rw [transformDivisor_comp_iso e hes hX hX' hY hπ hcontr.isGrothendieckProjective hcontr D,
      transformDivisor_iso_eq e D D' hD]
  have hΘT := hT Θ Θ' hΘ
  have hKΘT := hT _ _ hDD'
  refine ⟨?_, h.isQuasiProjectiveVariety_target, h.isQFactorial_target, ?_, ?_, ?_⟩
  · exact (isLogCanonical_iff_logDiscrepancy sX n K Θ).2
      ⟨hklt.1, hklt.2.1, hklt.2.2.1, fun F hF b hb => (hklt.2.2.2 F hF b hb).le⟩
  · refine ⟨MMP.BCHM.RationalMap.IsBirationalContractionOver.comp
      (isBirationalContractionOver_of_isIso e hes hX hX' hπ hcontr.isGrothendieckProjective)
      hcontr hX, ?_⟩
    obtain ⟨W, p, q, hres, hWl, hWn, pD, qD, hpD, hqD, h0, hexc, hlast⟩ :=
      h.isNegative.exists_commonResolution
    haveI := hWl
    haveI := hWn
    have hs : inv e ≫ sX = sX' := by rw [← hes, IsIso.inv_hom_id_assoc]
    rw [← hs] at hres
    haveI hWi : IsIntegral W := hres.isNormalVariety.1.toIsIntegral
    haveI := hres.isNormalVariety.1.toQuasiCompact
    haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ inv e ≫ sX)
    haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
    haveI : IsDominant (inv e) := inferInstance
    have hres' : IsCommonResolution sX sY (e.toRationalMap.comp φ') (p ≫ inv e) q :=
      isCommonResolution_comp' (isBirationalMorphism_of_isIso _) (isProjective_of_isIso' _) hres
        (inv_comp_comp e φ')
    refine ⟨W, p ≫ inv e, q, hres', hWl, hWn, pD, qD, ?_, ?_, h0, hexc, ?_⟩
    · exact isRCartierPullback_comp_inv e hklt.2.2.1 hDD' hpD
    · rw [hKΘT]; exact hqD
    · intro G P hGP hexcP
      have h1 := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff (p ≫ inv e) G P).1
        hGP
      have hη : (OpenWeilRestriction.primeDivisorMap e P).genericPoint = e P.genericPoint :=
        OpenWeilRestriction.genericPoint_primeDivisorMap e P
      have hp : p G.genericPoint = (OpenWeilRestriction.primeDivisorMap e P).genericPoint := by
        rw [hη, ← h1, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (inv e) e, IsIso.inv_hom_id]
        rfl
      have hGP' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G
        (OpenWeilRestriction.primeDivisorMap e P)).2 hp
      have hdef : Mori.RationalMap.DefinedAt φ'
          (OpenWeilRestriction.primeDivisorMap e P).genericPoint :=
        MMP.Flips.RationalMap.mem_domain_of_coheight_le_one π' ψ φ' hcontr.isOver
          (OpenWeilRestriction.primeDivisorMap e P).coheight_genericPoint.le
      exact hlast G _ hGP' ((isExceptional_comp_iso_iff e φ' P hdef).1 hexcP)
  · simpa only [hΘT] using h.isDivisoriallyLogTerminal
  · simpa only [hKΘT] using h.isRelativelyNef

end TransportModel

section RestrictDivisors

/-- A partial map over a base over a separated `Ū`: the compatibility holds on all of the
domain. -/
private theorem partialMap_comp_eq' {Xbar Ybar Ubar : Scheme.{0}} [IrreducibleSpace Xbar]
    [IsReduced Xbar] [Ubar.IsSeparated]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} (g : Xbar.PartialMap Ybar)
    (hg : g.toRationalMap.compHom ψbar = πbar.toRationalMap) :
    g.hom ≫ ψbar = g.domain.ι ≫ πbar := by
  rw [← Scheme.RationalMap.compHom_toRationalMap] at hg
  obtain ⟨W, hWd, hWl0, hWr0, hEq0⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg
  have hWl : W ≤ g.domain := hWl0
  have hWr : W ≤ ⊤ := hWr0
  have hEq : Xbar.homOfLE hWl ≫ g.hom ≫ ψbar = Xbar.homOfLE hWr ≫ Xbar.topIso.hom ≫ πbar :=
    hEq0
  have hdense : Dense ((g.domain).ι ⁻¹' (W : Set Xbar)) :=
    Dense.preimage hWd g.domain.ι.isOpenEmbedding.isOpenMap
  have hrange : Set.range (Xbar.homOfLE hWl) = g.domain.ι ⁻¹' (W : Set Xbar) := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      have e1 : g.domain.ι (Xbar.homOfLE hWl w) = W.ι w :=
        congrArg (fun f => f w) (Scheme.homOfLE_ι Xbar (hWl : W ≤ g.domain))
      show g.domain.ι (Xbar.homOfLE hWl w) ∈ W
      rw [e1]; exact w.2
    · intro hx
      refine ⟨⟨g.domain.ι x, hx⟩, ?_⟩
      apply g.domain.ι.isOpenEmbedding.injective
      exact congrArg (fun f => f (⟨g.domain.ι x, hx⟩ : W))
        (Scheme.homOfLE_ι Xbar (hWl : W ≤ g.domain))
  haveI hdom : IsDominant (Xbar.homOfLE hWl) := ⟨by
    rw [DenseRange, hrange]; exact hdense⟩
  have h2 : Xbar.homOfLE hWl ≫ g.domain.ι = W.ι := Scheme.homOfLE_ι Xbar (hWl : W ≤ g.domain)
  have h3 : Xbar.homOfLE hWr ≫ Xbar.topIso.hom = W.ι := by
    rw [Scheme.topIso_hom]; exact Scheme.homOfLE_ι Xbar (hWr : W ≤ ⊤)
  have hR : Xbar.homOfLE hWr ≫ Xbar.topIso.hom ≫ πbar =
      (Xbar.homOfLE hWl ≫ g.domain.ι) ≫ πbar := by
    rw [h2, ← h3, Category.assoc]
  have key : Xbar.homOfLE hWl ≫ g.hom ≫ ψbar = Xbar.homOfLE hWl ≫ g.domain.ι ≫ πbar := by
    rw [hEq, hR, Category.assoc]
  exact ext_of_isDominant (Xbar.homOfLE hWl) key

/-- A rational map of an open subscheme defined at `x` is, as a rational map of the ambient
irreducible scheme, defined at `x`. -/
private theorem mem_domain_of_mem_domain_restrict' {Xbar Ybar : Scheme.{0}}
    [IrreducibleSpace Xbar]
    (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens)
    (g : Xbar.PartialMap Ybar) (h : X.toScheme.PartialMap V.toScheme)
    (hle : h.domain ≤ X.ι ⁻¹ᵁ g.domain)
    (hcomm : X.ι.resLE g.domain h.domain hle ≫ g.hom = h.hom ≫ V.ι)
    {x : X.toScheme} (hx : x ∈ h.toRationalMap.domain) :
    X.ι x ∈ g.toRationalMap.domain := by
  obtain ⟨g₁, hxg₁, hg₁⟩ := Scheme.RationalMap.mem_domain.mp hx
  obtain ⟨W₁, hW₁d, hW₁l, hW₁r, hW₁⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg₁
  let N' : Xbar.Opens := X.ι ''ᵁ g₁.domain
  let eN : g₁.domain.toScheme ≅ N'.toScheme := Scheme.Hom.isoImage X.ι g₁.domain
  have hN' : X.ι x ∈ N' := ⟨x, hxg₁, rfl⟩
  let g' : Xbar.PartialMap Ybar :=
    ⟨N', (N'.isOpen.dense ⟨_, hN'⟩), eN.inv ≫ g₁.hom ≫ V.ι⟩
  refine Scheme.RationalMap.mem_domain.mpr ⟨g', hN', ?_⟩
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  let W : Xbar.Opens := X.ι ''ᵁ W₁
  let eW : W₁.toScheme ≅ W.toScheme := Scheme.Hom.isoImage X.ι W₁
  have iW : eW.hom ≫ W.ι = W₁.ι ≫ X.ι := Scheme.Hom.isoImage_hom_ι X.ι W₁
  have iN : eN.hom ≫ N'.ι = g₁.domain.ι ≫ X.ι := Scheme.Hom.isoImage_hom_ι X.ι g₁.domain
  have hWne : (W : Set Xbar).Nonempty := by
    obtain ⟨p, hp⟩ := hW₁d.nonempty
    exact ⟨X.ι p, p, hp, rfl⟩
  have hWl' : W ≤ N' := fun y ⟨w, hw, hy⟩ => ⟨w, hW₁l hw, hy⟩
  have hWl : W ≤ g'.domain := hWl'
  have hWr : W ≤ g.domain := by
    rintro _ ⟨w, hw, rfl⟩
    exact hle (hW₁r hw)
  refine ⟨W, W.isOpen.dense hWne, hWl, hWr, ?_⟩
  have e1 : eW.hom ≫ Xbar.homOfLE hWl' = Scheme.homOfLE X.toScheme hW₁l ≫ eN.hom := by
    rw [← cancel_mono N'.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, iW,
      iN, ← Category.assoc, Scheme.homOfLE_ι]
  have e2 : eW.hom ≫ Xbar.homOfLE hWr =
      Scheme.homOfLE X.toScheme hW₁r ≫ X.ι.resLE g.domain h.domain hle := by
    rw [← cancel_mono g.domain.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, iW,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
  have hW₁' : Scheme.homOfLE X.toScheme hW₁l ≫ g₁.hom =
      Scheme.homOfLE X.toScheme hW₁r ≫ h.hom := hW₁
  have key : Xbar.homOfLE hWl' ≫ g'.hom = Xbar.homOfLE hWr ≫ g.hom := by
    rw [← cancel_epi eW.hom, ← Category.assoc eW.hom, ← Category.assoc eW.hom, e1, e2]
    change (Scheme.homOfLE X.toScheme hW₁l ≫ eN.hom) ≫ (eN.inv ≫ g₁.hom ≫ V.ι) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (Scheme.homOfLE X.toScheme hW₁l), hW₁', Category.assoc, ← hcomm]
  exact key

/-- A partial map over a base restricts to the preimage of an open subset of the base, with
domain the preimage of the domain. -/
private theorem exists_restrictPartialMap_full' {Xbar Ybar Ubar : Scheme.{0}}
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} (g : Xbar.PartialMap Ybar)
    (hE : g.hom ≫ ψbar = g.domain.ι ≫ πbar) (U : Ubar.Opens) :
    ∃ h : (πbar ⁻¹ᵁ U).toScheme.PartialMap (ψbar ⁻¹ᵁ U).toScheme,
      ∃ hdom : h.domain = (πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain,
        (πbar ⁻¹ᵁ U).ι.resLE g.domain h.domain hdom.le ≫ g.hom = h.hom ≫ (ψbar ⁻¹ᵁ U).ι := by
  have hd0 : Dense ((πbar ⁻¹ᵁ U).ι ⁻¹' (g.domain : Set Xbar)) :=
    Dense.preimage g.dense_domain (πbar ⁻¹ᵁ U).ι.isOpenEmbedding.isOpenMap
  have hdense : Dense (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain : (πbar ⁻¹ᵁ U).toScheme.Opens) :
      Set (πbar ⁻¹ᵁ U).toScheme) := hd0
  have hrange : Set.range ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl ≫
      g.hom) ⊆ Set.range (ψbar ⁻¹ᵁ U).ι := by
    rintro _ ⟨d, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h1 := congrArg (fun f => f ((πbar ⁻¹ᵁ U).ι.resLE g.domain
      ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d)) hE
    have h2 : g.domain.ι ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d) =
        (πbar ⁻¹ᵁ U).ι (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain).ι d) :=
      congrArg (fun f => f d) (Scheme.Hom.resLE_comp_ι (πbar ⁻¹ᵁ U).ι (le_refl _))
    show ψbar (g.hom ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d)) ∈ U
    have h3 : ψbar (g.hom ((πbar ⁻¹ᵁ U).ι.resLE g.domain ((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain) le_rfl d)) =
        πbar ((πbar ⁻¹ᵁ U).ι (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain).ι d)) := by
      simp only [Scheme.Hom.comp_apply] at h1
      rw [h1, h2]
    rw [h3]
    exact (((πbar ⁻¹ᵁ U).ι ⁻¹ᵁ g.domain).ι d).2
  exact ⟨⟨_, hdense, IsOpenImmersion.lift (ψbar ⁻¹ᵁ U).ι _ hrange⟩, rfl,
    (IsOpenImmersion.lift_fac _ _ hrange).symm⟩

/-- A birational map of integral schemes identifies their function fields. -/
private theorem exists_functionField_hom' {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    {h : X.RationalMap Y} (hh : MMP.Mori.RationalMap.IsBirational h) :
    ∃ θ : Y.functionField →+* X.functionField,
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
        h.fromFunctionField := by
  obtain ⟨g, hg⟩ := h.exists_rep
  obtain ⟨W, hWg, hWne, hoi⟩ := hh.exists_isOpenImmersion_homOfLE_comp g hg
  haveI : Nonempty W := ⟨⟨hWne.some, hWne.some_mem⟩⟩
  haveI : IsDominant (X.homOfLE hWg ≫ g.hom) := by
    constructor
    obtain ⟨x⟩ := ‹Nonempty W›
    exact (X.homOfLE hWg ≫ g.hom).isOpenEmbedding.isOpenMap.isOpen_range.dense ⟨_, ⟨x, rfl⟩⟩
  haveI : IsDominant W.ι := Scheme.Opens.isDominant_ι_of_nonempty W
  have hxW : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
  have hι : Function.Bijective (functionFieldMap W.ι) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion W.ι ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  have hq : Function.Bijective (functionFieldMap (X.homOfLE hWg ≫ g.hom)) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion _ ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  let ep := RingEquiv.ofBijective _ hι
  let θ : Y.functionField →+* X.functionField :=
    ep.symm.toRingHom.comp (functionFieldMap (X.homOfLE hWg ≫ g.hom))
  have hθ' : (functionFieldMap W.ι).comp θ = functionFieldMap (X.homOfLE hWg ≫ g.hom) :=
    RingHom.ext fun s => ep.apply_symm_apply _
  refine ⟨θ, ?_⟩
  have hA : Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫
      W.fromSpecStalkOfMem (genericPoint X) hxW =
        W.toScheme.fromSpecStalk (genericPoint W.toScheme) := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      functionFieldMap_fromSpecStalk W.ι]
  have hm : h.fromFunctionField = g.domain.fromSpecStalkOfMem (genericPoint X)
      g.genericPoint_mem_domain ≫ g.hom := by
    rw [← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  have hW : W.fromSpecStalkOfMem (genericPoint X) hxW ≫ X.homOfLE hWg =
      g.domain.fromSpecStalkOfMem (genericPoint X) g.genericPoint_mem_domain := by
    rw [← cancel_mono g.domain.ι]
    simp
  have : IsIso (CommRingCat.ofHom (functionFieldMap W.ι)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hι
  refine (cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)))).1 ?_
  calc Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫
        Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y)
      = Spec.map (CommRingCat.ofHom (functionFieldMap (X.homOfLE hWg ≫ g.hom))) ≫
        Y.fromSpecStalk (genericPoint Y) := by
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ']
    _ = W.toScheme.fromSpecStalk (genericPoint W.toScheme) ≫ (X.homOfLE hWg ≫ g.hom) :=
        functionFieldMap_fromSpecStalk _
    _ = Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫ h.fromFunctionField := by
        rw [hm, ← hW, ← hA]
        simp only [Category.assoc]

/-- **The restriction commutes with the push-forward of divisors.** -/
private theorem transformDivisor_restrictOpen_of_restrict' {Xbar Ybar Ubar : Scheme.{0}}
    [IsIntegral Xbar] [Xbar.IsSeparated] [IsIntegral Ybar] [IsLocallyNoetherian Ybar]
    [IsNormal Ybar] [Ybar.IsSeparated] [Ubar.IsSeparated]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} {φbar : Xbar.RationalMap Ybar}
    (hφ : MMP.BCHM.RationalMap.IsBirationalContractionOver πbar ψbar φbar)
    (U : Ubar.Opens) (X : Xbar.Opens) [Nonempty X] (V : Ybar.Opens)
    (hXU : ∀ x, x ∈ X ↔ πbar x ∈ U) (hVU : ∀ y, y ∈ V ↔ ψbar y ∈ U)
    (h : X.toScheme.PartialMap V.toScheme)
    (hdom : h.domain = X.ι ⁻¹ᵁ φbar.toPartialMap.domain)
    (hcomm : X.ι.resLE φbar.toPartialMap.domain h.domain hdom.le ≫
      φbar.toPartialMap.hom = h.hom ≫ V.ι)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R Xbar) :
    MMP.Mori.RationalMap.transformDivisor h.toRationalMap (D.restrictOpen X) =
      (MMP.Mori.RationalMap.transformDivisor φbar D).restrictOpen V := by
  classical
  set g := φbar.toPartialMap with hgdef
  have hg : g.toRationalMap = φbar := Scheme.RationalMap.toRationalMap_toPartialMap φbar
  have hE : g.hom ≫ ψbar = g.domain.ι ≫ πbar :=
    partialMap_comp_eq' g (hg ▸ hφ.isOver)
  haveI : IsSeparated (Ybar ↘ ⊤_ Scheme) := inferInstance
  haveI : IsSeparated (V.toScheme ↘ ⊤_ Scheme) := by
    rw [show (V.toScheme ↘ ⊤_ Scheme) = V.ι ≫ (Ybar ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  refine Finsupp.ext fun Q' => ?_
  set Q := OpenWeilRestriction.primeDivisorMap V.ι Q' with hQdef
  obtain ⟨θ, hθ⟩ := exists_functionField_hom' hφ.isBirational
  obtain ⟨P, hP, -, hPu⟩ := hφ.exists_transformPrimeDivisor_eq_some θ hθ Q
  have hPd : P.genericPoint ∈ g.domain :=
    (MMP.Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hP).1
  have hQg : Q.genericPoint = g.hom ⟨P.genericPoint, hPd⟩ :=
    MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hP g hg hPd
  have hQ'g : Q.genericPoint = V.ι Q'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hηX : P.genericPoint ∈ X := by
    have h1 : ψbar (g.hom ⟨P.genericPoint, hPd⟩) = πbar P.genericPoint :=
      congrArg (fun f => f (⟨P.genericPoint, hPd⟩ : g.domain.toScheme)) hE
    refine (hXU _).2 ?_
    rw [← h1, ← hQg, hQ'g]
    exact (hVU _).1 (Q'.genericPoint).2
  obtain ⟨P', hP'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff X.ι P).2
    (by rwa [Scheme.Opens.range_ι])
  have hP'g : P.genericPoint = X.ι P'.genericPoint := by
    rw [← hP']; exact OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hP'dom : P'.genericPoint ∈ h.domain := by
    rw [hdom]
    show X.ι P'.genericPoint ∈ g.domain
    rw [← hP'g]; exact hPd
  have hres_pt : ∀ (y : h.domain.toScheme) (z : g.domain.toScheme),
      X.ι (h.domain.ι y) = g.domain.ι z → X.ι.resLE g.domain h.domain hdom.le y = z :=
    fun y z hyz => g.domain.ι.isOpenEmbedding.injective (by
      have this : g.domain.ι (X.ι.resLE g.domain h.domain hdom.le y) = X.ι (h.domain.ι y) :=
        congrArg (fun f => f y) (Scheme.Hom.resLE_comp_ι X.ι hdom.le)
      exact this.trans hyz)
  have hP'E : Q'.genericPoint = h.hom ⟨P'.genericPoint, hP'dom⟩ := by
    apply V.ι.isOpenEmbedding.injective
    have hx := hres_pt ⟨P'.genericPoint, hP'dom⟩ ⟨P.genericPoint, hPd⟩ hP'g.symm
    have h1 : g.hom (X.ι.resLE g.domain h.domain hdom.le ⟨P'.genericPoint, hP'dom⟩) =
        V.ι (h.hom ⟨P'.genericPoint, hP'dom⟩) :=
      congrArg (fun f => f (⟨P'.genericPoint, hP'dom⟩ : h.domain.toScheme)) hcomm
    rw [hx, ← hQg, hQ'g] at h1
    exact h1
  have hT : MMP.Mori.RationalMap.transformPrimeDivisor h.toRationalMap P' = some Q' :=
    MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq h rfl hP'dom hP'E
  have hu : ∀ E' : MMP.Mori.PrimeDivisor X,
      MMP.Mori.RationalMap.transformPrimeDivisor h.toRationalMap E' = some Q' → E' = P' := by
    intro E' hE'
    have hEd : E'.genericPoint ∈ h.toRationalMap.domain :=
      (MMP.Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hE').1
    have hEd' : X.ι E'.genericPoint ∈ φbar.domain := by
      rw [← hg]
      exact mem_domain_of_mem_domain_restrict' X V g h hdom.le hcomm hEd
    have hηE : E'.genericPoint ∈ h.domain := by
      rw [hdom]; exact hEd'
    have hQ'E := MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hE' h rfl hηE
    set PE := OpenWeilRestriction.primeDivisorMap X.ι E' with hPE
    have hPEg : PE.genericPoint = X.ι E'.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap _ _
    have hPEd : PE.genericPoint ∈ g.domain := by rw [hPEg]; exact hEd'
    have hQE : Q.genericPoint = g.hom ⟨PE.genericPoint, hPEd⟩ := by
      rw [hQ'g, hQ'E]
      have hx := hres_pt ⟨E'.genericPoint, hηE⟩ ⟨PE.genericPoint, hPEd⟩ hPEg.symm
      have h1 : g.hom (X.ι.resLE g.domain h.domain hdom.le ⟨E'.genericPoint, hηE⟩) =
          V.ι (h.hom ⟨E'.genericPoint, hηE⟩) :=
        congrArg (fun f => f (⟨E'.genericPoint, hηE⟩ : h.domain.toScheme)) hcomm
      rw [hx] at h1
      exact h1.symm
    have hTE : MMP.Mori.RationalMap.transformPrimeDivisor φbar PE = some Q :=
      MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hPEd hQE
    exact OpenWeilRestriction.primeDivisorMap_injective X.ι ((hPu PE hTE).trans hP'.symm)
  have hL : MMP.Mori.RationalMap.transformDivisor h.toRationalMap (D.restrictOpen X) Q' =
      D.restrictOpen X P' :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hT hu _
  have hR : MMP.Mori.RationalMap.transformDivisor φbar D Q = D P :=
    MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hP hPu D
  refine hL.trans ?_
  change D (OpenWeilRestriction.primeDivisorMap X.ι P') = _
  rw [hP']
  exact hR.symm

/-- Two restrictions of equal rational maps are equal rational maps. -/
private theorem toRationalMap_restrict_eq {Xbar Ybar : Scheme.{0}} [IrreducibleSpace Xbar]
    (X : Xbar.Opens) (V : Ybar.Opens) (g₁ g₂ : Xbar.PartialMap Ybar)
    (hg : g₁.toRationalMap = g₂.toRationalMap)
    (h₁ h₂ : X.toScheme.PartialMap V.toScheme)
    (hle₁ : h₁.domain ≤ X.ι ⁻¹ᵁ g₁.domain)
    (hc₁ : X.ι.resLE g₁.domain h₁.domain hle₁ ≫ g₁.hom = h₁.hom ≫ V.ι)
    (hle₂ : h₂.domain ≤ X.ι ⁻¹ᵁ g₂.domain)
    (hc₂ : X.ι.resLE g₂.domain h₂.domain hle₂ ≫ g₂.hom = h₂.hom ≫ V.ι) :
    h₁.toRationalMap = h₂.toRationalMap := by
  obtain ⟨W, hWd, hW1, hW2, hEq⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hg
  have hW1' : W ≤ g₁.domain := hW1
  have hW2' : W ≤ g₂.domain := hW2
  let N : X.toScheme.Opens := (X.ι ⁻¹ᵁ W) ⊓ h₁.domain ⊓ h₂.domain
  have hNd : Dense (N : Set X.toScheme) := by
    have h0 : Dense (X.ι ⁻¹' (W : Set Xbar)) :=
      Dense.preimage hWd X.ι.isOpenEmbedding.isOpenMap
    have h1 : Dense ((X.ι ⁻¹ᵁ W : X.toScheme.Opens) : Set X.toScheme) := h0
    have h2 := Dense.inter_of_isOpen_left h1 h₁.dense_domain (X.ι ⁻¹ᵁ W).isOpen
    exact Dense.inter_of_isOpen_left h2 h₂.dense_domain
      ((X.ι ⁻¹ᵁ W ⊓ h₁.domain).isOpen)
  have hN1 : N ≤ h₁.domain := fun x hx => hx.1.2
  have hN2 : N ≤ h₂.domain := fun x hx => hx.2
  have hNW : N ≤ X.ι ⁻¹ᵁ W := fun x hx => hx.1.1
  refine Scheme.PartialMap.toRationalMap_eq_iff.mpr ⟨N, hNd, hN1, hN2, ?_⟩
  change X.toScheme.homOfLE hN1 ≫ h₁.hom = X.toScheme.homOfLE hN2 ≫ h₂.hom
  rw [← cancel_mono V.ι]
  have hrange : Set.range (N.ι ≫ X.ι) ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hNW x.2
  let L : N.toScheme ⟶ W.toScheme := IsOpenImmersion.lift W.ι (N.ι ≫ X.ι) hrange
  have hL : L ≫ W.ι = N.ι ≫ X.ι := IsOpenImmersion.lift_fac _ _ _
  have e1 : X.toScheme.homOfLE hN1 ≫ X.ι.resLE g₁.domain h₁.domain hle₁ =
      L ≫ Xbar.homOfLE hW1' := by
    rw [← cancel_mono g₁.domain.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.homOfLE_ι, hL, ← Category.assoc, Scheme.homOfLE_ι]
  have e2 : X.toScheme.homOfLE hN2 ≫ X.ι.resLE g₂.domain h₂.domain hle₂ =
      L ≫ Xbar.homOfLE hW2' := by
    rw [← cancel_mono g₂.domain.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.homOfLE_ι, hL, ← Category.assoc, Scheme.homOfLE_ι]
  rw [Category.assoc, Category.assoc, ← hc₁, ← hc₂, ← Category.assoc, ← Category.assoc, e1, e2,
    Category.assoc, Category.assoc]
  exact congrArg (fun m => L ≫ m) hEq

/-- **The restriction of a birational contraction to the preimage of an open subset of the base
commutes with the push-forward of divisors**, for any restriction `h` of a representative. -/
private theorem transformDivisor_restrict_of_rep {Xbar Ybar Ubar : Scheme.{0}}
    [IsIntegral Xbar] [Xbar.IsSeparated] [IsIntegral Ybar] [IsLocallyNoetherian Ybar]
    [IsNormal Ybar] [Ybar.IsSeparated] [Ubar.IsSeparated]
    {πbar : Xbar ⟶ Ubar} {ψbar : Ybar ⟶ Ubar} {φbar : Xbar.RationalMap Ybar}
    (hφ : MMP.BCHM.RationalMap.IsBirationalContractionOver πbar ψbar φbar)
    (U : Ubar.Opens) [Nonempty (πbar ⁻¹ᵁ U)] (gbar : Xbar.PartialMap Ybar)
    (hgbar : gbar.toRationalMap = φbar)
    (h : (πbar ⁻¹ᵁ U).toScheme.PartialMap (ψbar ⁻¹ᵁ U).toScheme)
    (hle : h.domain ≤ (πbar ⁻¹ᵁ U).ι ⁻¹ᵁ gbar.domain)
    (hcomm : (πbar ⁻¹ᵁ U).ι.resLE gbar.domain h.domain hle ≫ gbar.hom =
      h.hom ≫ (ψbar ⁻¹ᵁ U).ι)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R Xbar) :
    MMP.Mori.RationalMap.transformDivisor h.toRationalMap (D.restrictOpen (πbar ⁻¹ᵁ U)) =
      (MMP.Mori.RationalMap.transformDivisor φbar D).restrictOpen (ψbar ⁻¹ᵁ U) := by
  set gc := φbar.toPartialMap with hgc
  have hg : gc.toRationalMap = φbar := Scheme.RationalMap.toRationalMap_toPartialMap φbar
  have hE : gc.hom ≫ ψbar = gc.domain.ι ≫ πbar :=
    partialMap_comp_eq' gc (hg ▸ hφ.isOver)
  obtain ⟨h0, hdom0, hcomm0⟩ := exists_restrictPartialMap_full' gc hE U
  have heq : h.toRationalMap = h0.toRationalMap :=
    toRationalMap_restrict_eq (πbar ⁻¹ᵁ U) (ψbar ⁻¹ᵁ U) gbar gc (hgbar.trans hg.symm) h h0 hle
      hcomm hdom0.le hcomm0
  rw [heq]
  exact transformDivisor_restrictOpen_of_restrict' hφ U (πbar ⁻¹ᵁ U) (ψbar ⁻¹ᵁ U)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) h0 hdom0 hcomm0 D

end RestrictDivisors

section RestrictFreeness

/-- For an open immersion `j : X ⟶ Y` and a prime divisor `W` of `X`, the generic point of the
closure of `j(W)` in `Y` is the image under `j` of the generic point of `W`. -/
private theorem genericPoint_primeDivisorMap'' {X Y : Scheme.{0}} (j : X ⟶ Y)
    [IsOpenImmersion j] (W : MMP.Mori.PrimeDivisor X) :
    MMP.Mori.PrimeDivisor.genericPoint (OpenWeilRestriction.primeDivisorMap j W) =
      j W.genericPoint :=
  OpenWeilRestriction.genericPoint_primeDivisorMap j W

/-- An integral scheme has exactly one irreducible component. -/
private theorem irreducibleComponents_eq' {X : Scheme.{0}} [IsIntegral X]
    (Z Z' : irreducibleComponents X) : Z = Z' := by
  have h : ∀ Z : irreducibleComponents X, (Z : Set X) = Set.univ := fun Z => by
    have h1 : (Z : Set X) ∈ ({Set.univ} : Set (Set X)) := by
      rw [← irreducibleComponents_eq_singleton]; exact Z.2
    exact h1
  exact Subtype.ext ((h Z).trans (h Z').symm)

/-- Generization from the generic point of a component to the function field. -/
private noncomputable abbrev toFF' {X : Scheme.{0}} [IsIntegral X] (Z : irreducibleComponents X) :
    X.presheaf.stalk (componentGenericPoint X Z) →+* X.functionField :=
  (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial :
    genericPoint X ⤳ componentGenericPoint X Z)).hom

private theorem stalkSpecializes_bijective_of_eq' {X : Scheme.{0}} {x y : X} (h : x ⤳ y)
    (e : x = y) : Function.Bijective (X.presheaf.stalkSpecializes h).hom := by
  subst e
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact ⟨fun _ _ h => h, fun a => ⟨a, rfl⟩⟩

private theorem toFF_bijective' {X : Scheme.{0}} [IsIntegral X] (Z : irreducibleComponents X) :
    Function.Bijective (toFF' Z) :=
  stalkSpecializes_bijective_of_eq' _ (MMP.Fourfold.componentGenericPoint_eq_genericPoint Z).symm

/-- An index of the unique irreducible component, as a component meeting a nonempty open. -/
private noncomputable def componentIndex' {X : Scheme.{0}} [IsIntegral X] (W : X.Opens)
    [Nonempty W] :
    {Z : irreducibleComponents X // componentGenericPoint X Z ∈ W} :=
  ⟨⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩, by
    rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint]
    obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty W›
    exact ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr ⟨x, trivial, hx⟩⟩

/-- The value in the function field of a rational function of an integral scheme. -/
private theorem evalFF_bijective' {X : Scheme.{0}} [IsIntegral X] (Z : irreducibleComponents X) :
    Function.Bijective (MMP.Threefold.Mori.Helpers.evalFF Z :
      MMP.Mori.RationalFunctions X →+* X.functionField) := by
  refine ⟨fun φ ψ h => ?_, fun t => ?_⟩
  · have h' : φ Z = ψ Z := (toFF_bijective' Z).1 h
    funext Z'
    obtain rfl : Z' = Z := irreducibleComponents_eq' _ _
    exact h'
  · obtain ⟨s, hs⟩ := (toFF_bijective' Z).2 t
    refine ⟨fun Z' => ?_, ?_⟩
    · obtain rfl : Z' = Z := irreducibleComponents_eq' _ _
      exact s
    · exact hs

section OpenImmersion

variable {S Sb : Scheme.{0}} [IsIntegral S] [IsIntegral Sb] [IsLocallyNoetherian S]
  [IsLocallyNoetherian Sb] [IsNormal S] [IsNormal Sb] (i : S ⟶ Sb) [IsOpenImmersion i]
  [IsDominant i]

private theorem functionFieldMap_bijective_of_isOpenImmersion'' :
    Function.Bijective (functionFieldMap i) :=
  MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion i ⊤ ⟨genericPoint S, trivial⟩

private theorem ord_functionFieldMap_primeDivisorMap' (P : MMP.Mori.PrimeDivisor S)
    (g : Sb.functionField) :
    S.ord (functionFieldMap i g) P.genericPoint =
      Sb.ord g (OpenWeilRestriction.primeDivisorMap i P).genericPoint :=
  MMP.Positivity.ord_functionFieldMap_of_isIso i P _
    (OpenWeilRestriction.genericPoint_primeDivisorMap i P).symm g

/-- The ring isomorphism `K(S̄) ≅ K(S)` of rational functions along an open immersion. -/
private noncomputable def rationalFunctionsEquiv' :
    MMP.Mori.RationalFunctions Sb ≃+* MMP.Mori.RationalFunctions S :=
  (RingEquiv.ofBijective _ (evalFF_bijective' (componentIndex' (⊤ : Sb.Opens)).1)).trans
    ((RingEquiv.ofBijective _ (functionFieldMap_bijective_of_isOpenImmersion'' i)).trans
      (RingEquiv.ofBijective _ (evalFF_bijective' (componentIndex' (⊤ : S.Opens)).1)).symm)

private theorem evalFF_rationalFunctionsEquiv' (Z : irreducibleComponents S)
    (Zb : irreducibleComponents Sb) (g : MMP.Mori.RationalFunctions Sb) :
    MMP.Threefold.Mori.Helpers.evalFF Z (rationalFunctionsEquiv' i g) =
      functionFieldMap i (MMP.Threefold.Mori.Helpers.evalFF Zb g) := by
  rw [irreducibleComponents_eq' Z (componentIndex' (⊤ : S.Opens)).1,
    irreducibleComponents_eq' Zb (componentIndex' (⊤ : Sb.Opens)).1]
  exact (RingEquiv.ofBijective _ (evalFF_bijective' (componentIndex' (⊤ : S.Opens)).1)).apply_symm_apply _

private theorem ord_rationalFunctionsEquiv' (P : MMP.Mori.PrimeDivisor S)
    (g : (MMP.Mori.RationalFunctions Sb)ˣ) :
    P.ord (Units.map (rationalFunctionsEquiv' i).toMonoidHom g) =
      MMP.Mori.PrimeDivisor.ord (OpenWeilRestriction.primeDivisorMap i P) g := by
  rw [MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  change S.ord (MMP.Threefold.Mori.Helpers.evalFF _ (rationalFunctionsEquiv' i g)) _ = _
  rw [evalFF_rationalFunctionsEquiv' i _
      (MMP.Mori.PrimeDivisor.component (OpenWeilRestriction.primeDivisorMap i P)),
    ord_functionFieldMap_primeDivisorMap']

end OpenImmersion

open AlgebraicGeometry.OpenWeilRestriction

/-- **Relative freeness restricts to open subschemes over open subschemes of the base.** -/
private theorem isRelativelyFreeDivisor_restrictOpen' {X B T : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {π : X ⟶ B} {j : T ⟶ B}
    (U : X.Opens) [Nonempty U] [CompactSpace U] {πU : U.toScheme ⟶ T}
    (hπU : πU ≫ j = U.ι ≫ π) {D : Divisor X} (hD : D.IsCartier)
    (hfree : IsRelativelyFreeDivisor π D) :
    IsRelativelyFreeDivisor πU (D.restrictOpen U) := by
  haveI : IsDominant U.ι := MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion U.ι
  have hπ : ∀ y, π (U.ι y) = j (πU y) := fun y => by
    rw [← Scheme.Hom.comp_apply, ← hπU, Scheme.Hom.comp_apply]
  refine isRelativelyFreeDivisor_of_forall_exists πU fun x => ?_
  obtain ⟨W, hW, ψ, hψ, hψx⟩ := exists_coeff_add_ord_eq_zero_of_isRelativelyFree π hD hfree (U.ι x)
  refine ⟨j ⁻¹ᵁ W, by show j (πU x) ∈ W; rw [← hπ]; exact hW,
    Units.map (rationalFunctionsEquiv' U.ι).toMonoidHom ψ, fun P hP => ?_, fun P hxP => ?_⟩
  · have hP' : ((primeDivisorMap U.ι P).support ∩ π ⁻¹ᵁ W).Nonempty := by
      refine (MMP.Mori.PrimeDivisor.genericPoint_mem_iff _ _).mp ?_
      rw [genericPoint_primeDivisorMap'']
      show π (U.ι P.genericPoint) ∈ W
      rw [hπ]
      exact (P.genericPoint_mem_iff (πU ⁻¹ᵁ (j ⁻¹ᵁ W))).mpr hP
    rw [ord_rationalFunctionsEquiv']
    exact hψ _ hP'
  · rw [ord_rationalFunctionsEquiv']
    refine hψx _ ?_
    have hx : x ∈ closure ({AlgebraicGeometry.PrimeDivisor.genericPoint P} : Set U.toScheme) := by
      rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact hxP
    show U.ι x ∈ AlgebraicGeometry.PrimeDivisor.support (primeDivisorMap U.ι P)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, genericPoint_primeDivisorMap,
      ← Set.image_singleton]
    exact image_closure_subset_closure_image U.ι.continuous ⟨x, hx, rfl⟩

end RestrictFreeness

section AssemblyHelpers

/-- An open immersion with range an open `U` is an isomorphism onto `U`. -/
private theorem exists_iso_lift_of_opensRange_eq {S X : Scheme.{0}} (U : X.Opens) (j : S ⟶ X)
    [IsOpenImmersion j] (h : j.opensRange = U) :
    ∃ (e : S ⟶ U.toScheme) (_ : IsIso e), e ≫ U.ι = j := by
  have hr : Set.range j ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, ← h]
    exact ⟨x, rfl⟩
  let e : S ⟶ U.toScheme := IsOpenImmersion.lift U.ι j hr
  have hfac : e ≫ U.ι = j := IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (e ≫ U.ι) := by rw [hfac]; infer_instance
  haveI : IsOpenImmersion e := IsOpenImmersion.of_comp e U.ι
  refine ⟨e, (isIso_iff_isOpenImmersion_and_epi_base e).2 ⟨inferInstance, ?_⟩, hfac⟩
  rw [TopCat.epi_iff_surjective]
  intro y
  have hy : y.1 ∈ j.opensRange := by rw [h]; exact y.2
  obtain ⟨x, hx⟩ := hy
  refine ⟨x, U.ι.isOpenEmbedding.injective ?_⟩
  have := congrArg (fun f => f x) hfac
  simp only [Scheme.Hom.comp_apply] at this
  rw [this]
  exact hx

/-- The prime divisor map of a composite of open immersions. -/
private theorem primeDivisorMap_comp_eq {A B C : Scheme.{0}} (e : A ⟶ B) [IsOpenImmersion e]
    (f : B ⟶ C) [IsOpenImmersion f] (j : A ⟶ C) [IsOpenImmersion j] (hj : e ≫ f = j)
    (P : MMP.Mori.PrimeDivisor A) :
    OpenWeilRestriction.primeDivisorMap f (OpenWeilRestriction.primeDivisorMap e P) =
      OpenWeilRestriction.primeDivisorMap j P := by
  refine AlgebraicGeometry.PrimeDivisor.genericPoint_injective ?_
  have h1 := OpenWeilRestriction.genericPoint_primeDivisorMap j P
  have h2 := OpenWeilRestriction.genericPoint_primeDivisorMap f
    (OpenWeilRestriction.primeDivisorMap e P)
  have h3 := OpenWeilRestriction.genericPoint_primeDivisorMap e P
  change (OpenWeilRestriction.primeDivisorMap f
      (OpenWeilRestriction.primeDivisorMap e P)).genericPoint =
    (OpenWeilRestriction.primeDivisorMap j P).genericPoint
  rw [h1, h2, h3, ← hj]
  rfl

private theorem mapPrimeDivisors_apply_eq_zero''' {X Y : Scheme.{0}} {R : Type*}
    [AddCommMonoid R]
    {φ : Mori.PrimeDivisor X → Option (Mori.PrimeDivisor Y)} {Q : Mori.PrimeDivisor Y}
    (h : ∀ E, φ E ≠ some Q) (D : DivisorWithCoeffs R X) :
    (DivisorWithCoeffs.mapPrimeDivisors φ D) Q = 0 := by
  classical
  simp only [DivisorWithCoeffs.mapPrimeDivisors, Finsupp.liftAddHom_apply, Finsupp.sum,
    Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun E _ => ?_
  rcases hφ : φ E with _ | Q'
  · simp
  · have hne : Q' ≠ Q := fun hQ => h E (hφ.trans (congrArg some hQ))
    simp [Finsupp.single_apply, hne]

/-- The coefficient of the closure of a divisor along the closure of a prime divisor. -/
private theorem coeff_closure_of_genericPoint_eq'' {X Y : Scheme.{0}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (j : X ⟶ Y) [IsOpenImmersion j] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) {P' : Mori.PrimeDivisor X} {P : Mori.PrimeDivisor Y}
    (h : j P'.genericPoint = P.genericPoint) : (DivisorWithCoeffs.closure j D) P = D P' := by
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j P' P).2 h)
    (fun E' hE' => ?_) D
  have h' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j E' P).1 hE'
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (j.isOpenEmbedding.injective (h'.trans h.symm))

/-- A prime divisor in the support of a push-forward is the image of a prime divisor in the
support of the divisor. -/
private theorem exists_of_mapPrimeDivisors_apply_ne_zero {X Y : Scheme.{0}} {R : Type*}
    [AddCommMonoid R]
    {φ : Mori.PrimeDivisor X → Option (Mori.PrimeDivisor Y)} {Q : Mori.PrimeDivisor Y}
    {D : DivisorWithCoeffs R X} (h : (DivisorWithCoeffs.mapPrimeDivisors φ D) Q ≠ 0) :
    ∃ E, φ E = some Q := by
  by_contra hne
  push Not at hne
  exact h (mapPrimeDivisors_apply_eq_zero''' hne D)

/-- A prime divisor in the support of the closure of a divisor is the closure of a prime divisor
of the divisor. -/
private theorem exists_of_closure_apply_ne_zero {X Y : Scheme.{0}} (j : X ⟶ Y)
    [IsOpenImmersion j] {R : Type*}
    [AddCommMonoid R] {D : DivisorWithCoeffs R X} {Q : Mori.PrimeDivisor Y}
    (h : (DivisorWithCoeffs.closure j D) Q ≠ 0) :
    ∃ E : Mori.PrimeDivisor X, Mori.RationalMap.transformPrimeDivisor j.toRationalMap E = some Q :=
  exists_of_mapPrimeDivisors_apply_ne_zero h

end AssemblyHelpers

/-- Let `πb : Xb ⟶ Ub` be a `ℚ`-factorial klt compactification of `f` whose canonical divisor `Kb`
extends `K`. If `Kb + Θ̄` has a log terminal model over `Ub` with a free rational polytope around
`μb_* Θ̄`, where `Θ̄` is the closure of `Θ`, then `K + Θ` has a log terminal model over `T` with a
free rational polytope around `μ_* Θ`. -/
private theorem exists_restrictedModel {d : ℕ}
    {T : Scheme.{0}} {sT : T ⟶ Spec (.of ℂ)} [IsAffine T] (hT : Mori.IsNormalVariety ℂ sT)
    {S : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    {sS : S ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sS] (hSQ : IsQFactorial sS)
    {f : S ⟶ T} (hf : IsGrothendieckProjective f) (hfb : IsBirationalMorphism f)
    (hfs : f ≫ sT = sS) {K : Divisor S} {Θ : RDivisor S}
    (hΘ : IsKawamataLogTerminal sS d K Θ)
    {Ub Xb Yb : Scheme.{0}} {sUb : Ub ⟶ Spec (.of ℂ)} {ι : T ⟶ Ub} [IsOpenImmersion ι]
    [IsIntegral Xb] [IsLocallyNoetherian Xb] [IsNormal Xb] [CompactSpace Xb]
    {sXb : Xb ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sXb] {πb : Xb ⟶ Ub} {j : S ⟶ Xb}
    [IsOpenImmersion j] {Kb : Divisor Xb}
    (hUn : Mori.IsNormalVariety ℂ sUb) (hUp : Mori.IsProjectiveVariety ℂ sUb)
    (hιs : ι ≫ sUb = sT) (hXp : Mori.IsProjectiveVariety ℂ sXb) (hXQ : IsQFactorial sXb)
    (hπp : IsGrothendieckProjective πb) (hπb : IsBirationalMorphism πb) (hπs : πb ≫ sUb = sXb)
    (hjπ : j ≫ πb = f ≫ ι) (hrange : j.opensRange = πb ⁻¹ᵁ ι.opensRange) (hjs : j ≫ sXb = sS)
    (hklt : IsKawamataLogTerminal sXb d Kb (DivisorWithCoeffs.closure j Θ))
    (hKc : ∀ P, Kb.coeff (OpenWeilRestriction.primeDivisorMap j P) = K.coeff P)
    [IsLocallyNoetherian Yb] [IsNormal Yb] {sYb : Yb ⟶ Spec (.of ℂ)} {ψb : Yb ⟶ Ub}
    {μb : Xb.RationalMap Yb} (hψs : ψb ≫ sUb = sYb)
    (hltm : RationalMap.IsLogTerminalModel sXb sYb πb ψb d Kb (DivisorWithCoeffs.closure j Θ) μb)
    (hfree : HasFreePolytope ψb (Mori.RationalMap.transformDivisor μb Kb)
      (Mori.RationalMap.transformDivisor μb (DivisorWithCoeffs.closure j Θ))) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (fY : Y ⟶ T) (μ : S.RationalMap Y),
      fY ≫ sT = sY ∧ RationalMap.IsLogTerminalModel sS sY f fY d K Θ μ ∧
      ∃ (N : ℕ) (Γ : Fin N → QDivisor Y) (m : Fin N → ℕ),
        (∀ i, (Γ i).IsEffective ∧
          (Γ i).support ⊆ (Mori.RationalMap.transformDivisor μ Θ).support) ∧
        (∀ i, 0 < m i ∧ ∃ M : Divisor Y, M.IsCartier ∧ IsRelativelyFreeDivisor fY M ∧
          Divisor.toQDivisor M =
            ((m i : ℕ) : ℤ) • (Divisor.toQDivisor (Mori.RationalMap.transformDivisor μ K) + Γ i)) ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ Γ' ∈ RDivisor.smallestRationalAffineHull (Mori.RationalMap.transformDivisor μ Θ),
            (∀ P, |Γ'.coeff P - (Mori.RationalMap.transformDivisor μ Θ).coeff P| < ε) →
              Γ' ∈ convexHull ℝ (Set.range fun i => QDivisor.toRDivisor (Γ i)) := by
  classical
  haveI : IsIntegral T := hT.1.toIsIntegral
  haveI : IsNormal T := hT.2
  haveI : T.IsSeparated := ⟨isSeparated_terminal_of'' hT⟩
  haveI : Nonempty S := ⟨genericPoint S⟩
  have hXn : IsNormalVariety ℂ sXb := hklt.1.isNormalVariety
  haveI : Xb.IsSeparated := ⟨isSeparated_terminal_of'' hXn⟩
  haveI hYv := hltm.isQuasiProjectiveVariety_target.toIsVariety
  have hYn : IsNormalVariety ℂ sYb := ⟨hYv, inferInstance⟩
  haveI : IsIntegral Yb := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sYb := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sYb := hYv.toQuasiCompact
  haveI : CompactSpace Yb := QuasiCompact.compactSpace_of_compactSpace sYb
  haveI : Yb.IsSeparated := ⟨isSeparated_terminal_of'' hYn⟩
  haveI : Ub.IsSeparated := ⟨isSeparated_terminal_of'' hUn⟩
  haveI : IsIntegral Ub := hUn.1.toIsIntegral
  haveI : IsNoetherian Xb := {}
  haveI : IsNoetherian Yb := {}
  set U : Ub.Opens := ι.opensRange with hU
  have hmem : j (genericPoint S) ∈ πb ⁻¹ᵁ U := by
    have : j (genericPoint S) ∈ j.opensRange := ⟨_, rfl⟩
    rwa [hrange] at this
  haveI : Nonempty (πb ⁻¹ᵁ U) := ⟨⟨_, hmem⟩⟩
  obtain ⟨φ'', ⟨gbar, hgbar, h, hh, hle, hcomm⟩, hLTM⟩ :=
    RationalMap.IsLogTerminalModel.exists_isLogTerminalModel_restrict hltm U
  subst hh
  haveI : CompactSpace (πb ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : CompactSpace (ψb ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : Nonempty (ψb ⁻¹ᵁ U) := by
    haveI : Nonempty h.domain := h.dense_domain.nonempty.to_subtype
    exact ⟨⟨_, (h.hom (Classical.arbitrary _)).2⟩⟩
  obtain ⟨eS, heSiso, heS⟩ := exists_iso_lift_of_opensRange_eq (πb ⁻¹ᵁ U) j hrange
  obtain ⟨eT, heTiso, heT⟩ := exists_iso_lift_of_opensRange_eq U ι rfl
  haveI := heSiso
  haveI := heTiso
  have hcommT : eS ≫ (πb ∣_ U) = f ≫ eT := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, heT, morphismRestrict_ι,
      ← Category.assoc, heS, hjπ]
  have hfeq : f = eS ≫ (πb ∣_ U ≫ inv eT) := by
    rw [← Category.assoc, hcommT, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hfYι : (ψb ∣_ U ≫ inv eT) ≫ ι = (ψb ⁻¹ᵁ U).ι ≫ ψb := by
    have : inv eT ≫ ι = U.ι := by rw [← heT, IsIso.inv_hom_id_assoc]
    rw [Category.assoc, this, morphismRestrict_ι]
  have hfYs : (ψb ∣_ U ≫ inv eT) ≫ sT = (ψb ⁻¹ᵁ U).ι ≫ sYb := by
    rw [← hιs, ← Category.assoc, hfYι, Category.assoc, hψs]
  have hL1 := isLogTerminalModel_comp_iso (inv eT) hLTM
  have hes : eS ≫ ((πb ⁻¹ᵁ U).ι ≫ sXb) = sS := by rw [← Category.assoc, heS, hjs]
  have hKc' : ∀ P, (Kb.restrictOpen (πb ⁻¹ᵁ U)).coeff
      (OpenWeilRestriction.primeDivisorMap eS P) = K.coeff P := fun P => by
    rw [DivisorWithCoeffs.coeff_restrictOpen, primeDivisorMap_comp_eq eS _ j heS]
    exact hKc P
  have hΘc' : ∀ P, ((DivisorWithCoeffs.closure j Θ).restrictOpen (πb ⁻¹ᵁ U)).coeff
      (OpenWeilRestriction.primeDivisorMap eS P) = Θ.coeff P := fun P => by
    rw [DivisorWithCoeffs.coeff_restrictOpen, primeDivisorMap_comp_eq eS _ j heS]
    exact coeff_closure_of_genericPoint_eq'' j Θ
      (OpenWeilRestriction.genericPoint_primeDivisorMap j P).symm
  have hL2 := isLogTerminalModel_of_isIso_source eS hes hKc' hΘc' hΘ hL1
  rw [← hfeq] at hL2
  -- push-forwards of divisors
  have hbc := hltm.isNegative.isBirationalContractionOver
  have hcontr1 := hL1.isNegative.isBirationalContractionOver
  have hSn : IsNormalVariety ℂ sS := hΘ.1.isNormalVariety
  have hX1n : IsNormalVariety ℂ ((πb ⁻¹ᵁ U).ι ≫ sXb) := hLTM.isLogCanonical.1.isNormalVariety
  have hVq := hLTM.isQuasiProjectiveVariety_target.toIsVariety
  have hVn : IsNormalVariety ℂ ((ψb ⁻¹ᵁ U).ι ≫ sYb) := ⟨hVq, inferInstance⟩
  haveI : IsIntegral (πb ⁻¹ᵁ U).toScheme := hX1n.1.toIsIntegral
  haveI : IsSeparated ((ψb ⁻¹ᵁ U).toScheme ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hVn
  haveI : IsSeparated (S ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hSn
  haveI : IsSeparated ((πb ⁻¹ᵁ U).toScheme ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hX1n
  haveI : IsIntegral (ψb ⁻¹ᵁ U).toScheme := hVq.toIsIntegral
  haveI : Nonempty (ψb ⁻¹ᵁ U).toScheme := inferInstance
  have hX1proj : IsGrothendieckProjective (eS ≫ (πb ∣_ U ≫ inv eT)) :=
    MMP.isProjective_comp (isProjective_of_isIso' eS) hcontr1.isGrothendieckProjective
  have hRel : ∀ {R : Type} [AddCommMonoid R] (D : DivisorWithCoeffs R Xb)
      (DS : DivisorWithCoeffs R S),
      (∀ P, D.coeff (OpenWeilRestriction.primeDivisorMap j P) = DS.coeff P) →
      Mori.RationalMap.transformDivisor (eS.toRationalMap.comp h.toRationalMap) DS =
        (Mori.RationalMap.transformDivisor μb D).restrictOpen (ψb ⁻¹ᵁ U) := by
    intro R _ D DS hD
    rw [transformDivisor_comp_iso eS hes hSn hX1n hVn hX1proj hcontr1.isGrothendieckProjective
      hcontr1 DS,
      transformDivisor_iso_eq eS DS (D.restrictOpen (πb ⁻¹ᵁ U)) (fun P => by
        rw [DivisorWithCoeffs.coeff_restrictOpen, primeDivisorMap_comp_eq eS _ j heS]
        exact hD P)]
    exact transformDivisor_restrict_of_rep hbc U gbar hgbar h hle hcomm D
  -- the closure of `Θ` and its push-forward are supported over `V`
  have hΓ0 : Mori.RationalMap.transformDivisor (eS.toRationalMap.comp h.toRationalMap) Θ =
      (Mori.RationalMap.transformDivisor μb (DivisorWithCoeffs.closure j Θ)).restrictOpen
        (ψb ⁻¹ᵁ U) :=
    hRel _ Θ fun P => coeff_closure_of_genericPoint_eq'' j Θ
      (OpenWeilRestriction.genericPoint_primeDivisorMap j P).symm
  have hsuppV : ∀ F : MMP.Mori.PrimeDivisor Yb,
      (Mori.RationalMap.transformDivisor μb (DivisorWithCoeffs.closure j Θ)) F ≠ 0 →
        F ∈ Set.range (OpenWeilRestriction.primeDivisorMap (ψb ⁻¹ᵁ U).ι) := by
    intro F hF
    obtain ⟨θ, hθ⟩ := exists_functionField_hom' hbc.isBirational
    obtain ⟨P, hP, -, hPu⟩ := hbc.exists_transformPrimeDivisor_eq_some θ hθ F
    have hco : (Mori.RationalMap.transformDivisor μb (DivisorWithCoeffs.closure j Θ)) F =
        (DivisorWithCoeffs.closure j Θ) P :=
      MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hP hPu _
    rw [hco] at hF
    obtain ⟨P0, hP0⟩ := exists_of_closure_apply_ne_zero j hF
    have hP0' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j P0 P).1 hP0
    have hPU : πb P.genericPoint ∈ U := by
      have : P.genericPoint ∈ j.opensRange := ⟨P0.genericPoint, hP0'⟩
      rw [hrange] at this
      exact this
    set g := μb.toPartialMap with hgdef
    have hg : g.toRationalMap = μb := Scheme.RationalMap.toRationalMap_toPartialMap μb
    have hE : g.hom ≫ ψb = g.domain.ι ≫ πb := partialMap_comp_eq' g (hg ▸ hbc.isOver)
    have hPd : P.genericPoint ∈ g.domain :=
      (MMP.Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp hP).1
    have hFg : F.genericPoint = g.hom ⟨P.genericPoint, hPd⟩ :=
      MMP.Flips.genericPoint_eq_of_transformPrimeDivisor_eq_some hP g hg hPd
    have h1 : ψb (g.hom ⟨P.genericPoint, hPd⟩) = πb P.genericPoint :=
      congrArg (fun f => f (⟨P.genericPoint, hPd⟩ : g.domain.toScheme)) hE
    refine (OpenWeilRestriction.mem_range_primeDivisorMap_iff (ψb ⁻¹ᵁ U).ι F).2 ?_
    rw [Scheme.Opens.range_ι]
    show ψb F.genericPoint ∈ U
    rw [hFg, h1]
    exact hPU
  have hΓb0 : (Mori.RationalMap.transformDivisor μb (DivisorWithCoeffs.closure j Θ)) =
      Finsupp.mapDomain (OpenWeilRestriction.primeDivisorMap (ψb ⁻¹ᵁ U).ι)
        (Mori.RationalMap.transformDivisor (eS.toRationalMap.comp h.toRationalMap) Θ) := by
    rw [hΓ0]
    refine Finsupp.ext fun F => ?_
    by_cases hF : F ∈ Set.range (OpenWeilRestriction.primeDivisorMap (ψb ⁻¹ᵁ U).ι)
    · obtain ⟨F', rfl⟩ := hF
      rw [Finsupp.mapDomain_apply_of_injective
        (OpenWeilRestriction.primeDivisorMap_injective (ψb ⁻¹ᵁ U).ι)]
      rfl
    · rw [Finsupp.mapDomain_notin_range _ _ hF]
      by_contra hne
      exact hF (hsuppV F hne)
  obtain ⟨N, Γb, m, hsupp, hM, ε, hε, hhull⟩ := hfree
  obtain ⟨Γ, hΓ1, hΓ2, hΓ3⟩ := exists_restrictedPolytope (ψb ⁻¹ᵁ U).ι Γb hε hsupp hΓb0 hhull
  refine ⟨(ψb ⁻¹ᵁ U).toScheme, inferInstance, inferInstance, (ψb ⁻¹ᵁ U).ι ≫ sYb,
    ψb ∣_ U ≫ inv eT, eS.toRationalMap.comp h.toRationalMap, hfYs, hL2, N, Γ, m, hΓ1, ?_, ε, hε,
    hΓ3⟩
  intro i
  obtain ⟨hm, Mb, hMc, hMfree, hMeq⟩ := hM i
  refine ⟨hm, Mb.restrictOpen (ψb ⁻¹ᵁ U),
    Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen hMc _,
    isRelativelyFreeDivisor_restrictOpen' (π := ψb) (j := ι) (ψb ⁻¹ᵁ U) hfYι hMc hMfree, ?_⟩
  have hKrel := hRel (R := ℤ) Kb K hKc
  rw [hKrel]
  ext P
  have h1 := congrArg (fun q : QDivisor Yb =>
    q.coeff (OpenWeilRestriction.primeDivisorMap (ψb ⁻¹ᵁ U).ι P)) hMeq
  have h2 := congrArg (fun q : QDivisor Yb => q.coeff (OpenWeilRestriction.primeDivisorMap
    (ψb ⁻¹ᵁ U).ι P)) (hΓ2 i)
  simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
    Divisor.coeff_toQDivisor, smul_eq_mul] at h1
  simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
    Divisor.coeff_toQDivisor, smul_eq_mul]
  have h3 : DivisorWithCoeffs.coeff (Finsupp.mapDomain
      (OpenWeilRestriction.primeDivisorMap (ψb ⁻¹ᵁ U).ι) (Γ i))
      (OpenWeilRestriction.primeDivisorMap (ψb ⁻¹ᵁ U).ι P) = DivisorWithCoeffs.coeff (Γ i) P :=
    Finsupp.mapDomain_apply_of_injective
      (OpenWeilRestriction.primeDivisorMap_injective _) (Γ i) P
  rw [h3] at h2
  simp only [DivisorWithCoeffs.coeff_restrictOpen]
  rw [h1, h2]

/-- **A log terminal model over an affine base with a free rational polytope.** Assume that log
terminal models exist in dimension `d`. Let `T` be a normal affine complex variety, `f : S ⟶ T` a
projective birational morphism over `ℂ` from a `ℚ`-factorial variety `S`, and `(S, Θ)` klt with
respect to a canonical divisor `K` of `S` of dimension `d`. Then there are a log terminal model
`μ : S ⤏ Y` of `K + Θ` over `T` with structure morphism `f_Y : Y ⟶ T` over `ℂ`, effective
`ℚ`-divisors `Γ₁, …, Γ_N` on `Y` with `Supp Γᵢ ⊆ Supp μ_* Θ`, positive integers `mᵢ` such that
`mᵢ (μ_* K + Γᵢ)` is a Cartier divisor free over `T`, and `ε > 0` such that every `Γ'` in the
smallest rational affine hull of `μ_* Θ` with `|coeff_P Γ' - coeff_P (μ_* Θ)| < ε` for all `P` is
a convex combination of the `Γᵢ`. -/
@[mmp "lem_bqp_affine_birational_model"]
public theorem exists_isLogTerminalModel_convexHull_of_isAffine {d : ℕ}
    (hC : ExistenceOfLogTerminalModels d)
    {T : Scheme.{0}} (sT : T ⟶ Spec (.of ℂ)) [IsAffine T] (hT : Mori.IsNormalVariety ℂ sT)
    {S : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    (sS : S ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sS] (hSQ : IsQFactorial sS)
    (f : S ⟶ T) (hf : IsGrothendieckProjective f) (hfb : IsBirationalMorphism f)
    (hfs : f ≫ sT = sS)
    (K : Divisor S) (Θ : RDivisor S) (hΘ : IsKawamataLogTerminal sS d K Θ) :
    ∃ (Y : Scheme.{0}) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (sY : Y ⟶ Spec (.of ℂ))
      (fY : Y ⟶ T) (μ : S.RationalMap Y),
      fY ≫ sT = sY ∧ RationalMap.IsLogTerminalModel sS sY f fY d K Θ μ ∧
      ∃ (N : ℕ) (Γ : Fin N → QDivisor Y) (m : Fin N → ℕ),
        (∀ i, (Γ i).IsEffective ∧
          (Γ i).support ⊆ (Mori.RationalMap.transformDivisor μ Θ).support) ∧
        (∀ i, 0 < m i ∧ ∃ M : Divisor Y, M.IsCartier ∧ IsRelativelyFreeDivisor fY M ∧
          Divisor.toQDivisor M =
            ((m i : ℕ) : ℤ) • (Divisor.toQDivisor (Mori.RationalMap.transformDivisor μ K) + Γ i)) ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ Γ' ∈ RDivisor.smallestRationalAffineHull (Mori.RationalMap.transformDivisor μ Θ),
            (∀ P, |Γ'.coeff P - (Mori.RationalMap.transformDivisor μ Θ).coeff P| < ε) →
              Γ' ∈ convexHull ℝ (Set.range fun i => QDivisor.toRDivisor (Γ i)) := by
  obtain ⟨Ub, sUb, ι, hι, Xb, h1, h2, h3, h4, sXb, h5, πb, j, hj, Kb, hUn, hUp, hιs, hXp, hXQ,
    hπp, hbir, hπs, hjπ, hrange, hjs, hklt, hKc, Yb, hY1, hY2, sYb, ψb, μb, hψs, hltm, hfree⟩ :=
    exists_compactifiedModel hC sT hT sS hSQ f hf hfb hfs K Θ hΘ
  haveI := hι
  haveI := hj
  haveI := h1
  haveI := h2
  haveI := h3
  haveI := h4
  haveI := h5
  haveI := hY1
  haveI := hY2
  exact exists_restrictedModel hT hSQ hf hfb hfs hΘ hUn hUp hιs hXp hXQ hπp hbir hπs hjπ hrange
    hjs hklt hKc hψs hltm hfree

end MMP.BCHM
