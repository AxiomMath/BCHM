module
public import MMP.Formalized.def_bcv_rational_polytope_euclidean
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Rational polytopes are convex hulls of finitely many rational points

A rational polytope `P ⊆ ℝ^r` (`IsRationalPolytope`: a bounded rational polyhedron) is the convex
hull of finitely many points of `ℚ^r`. These points lie in `P` automatically, since a set is
contained in its convex hull. The empty polytope is the convex hull of the empty family.

## Main results

* `IsRationalPolytope.exists_finset_eq_convexHull`: a rational polytope is the convex hull of a
  finite set of rational points.

## Implementation notes

The points are a `Finset (Fin r → ℚ)`, mapped into `ℝ^r = Fin r → ℝ` coordinatewise by the
cast `ℚ → ℝ`. That these points lie in `P` is not stated separately: it follows from the equality
with the convex hull by `subset_convexHull`.

A rational polyhedron (`IsRationalPolyhedron`) is cut out by finitely many rational affine
equations and inequalities. Replacing each equation by two inequalities writes `P` as
`{x | ∀ i, ∑ⱼ aᵢⱼ xⱼ ≤ bᵢ}` with `aᵢⱼ, bᵢ ∈ ℚ`. An extreme point of such a set is determined by
the set of inequalities that are equalities at it, so there are finitely many extreme points, and
each is the unique real solution of a rational linear system, hence rational. A compact convex set
is the closed convex hull of its extreme points (`closure_convexHull_extremePoints`), and the
convex hull of a finite set is closed.
-/

namespace MMP

section Polyhedra

open Filter Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The polyhedron `{t | ∀ i, ∑ⱼ aᵢⱼ tⱼ ≤ bᵢ}` in `ℝ^ι`. -/
private def ratPolyhedron (a : κ → ι → ℝ) (b : κ → ℝ) : Set (ι → ℝ) :=
  {t | ∀ i, ∑ j, a i j * t j ≤ b i}

private theorem eq_zero_of_mem_extremePoints' {a : κ → ι → ℝ} {b : κ → ℝ} {x : ι → ℝ}
    (hx : x ∈ (ratPolyhedron a b).extremePoints ℝ) {y : ι → ℝ}
    (hy : ∀ i, ∑ j, a i j * x j = b i → ∑ j, a i j * y j = 0) : y = 0 := by
  have hev : ∀ s : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), x + (s * ε) • y ∈ ratPolyhedron a b := by
    intro s
    refine eventually_all.2 fun i => ?_
    have hlin : ∀ ε : ℝ, ∑ j, a i j * (x + (s * ε) • y) j =
        ∑ j, a i j * x j + (s * ε) * ∑ j, a i j * y j := by
      intro ε
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    by_cases hi : ∑ j, a i j * x j = b i
    · exact Eventually.of_forall fun ε => by rw [hlin, hy i hi, mul_zero, add_zero, hi]
    · have hlt : ∑ j, a i j * x j < b i := lt_of_le_of_ne (hx.1 i) hi
      have hc : Continuous fun ε : ℝ => ∑ j, a i j * x j + (s * ε) * ∑ j, a i j * y j := by
        fun_prop
      have := hc.continuousAt (x := 0) |>.eventually_lt continuousAt_const (by simpa using hlt)
      exact this.mono fun ε hε => (hlin ε).trans_le hε.le
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((hev 1).and (hev (-1))).filter_mono nhdsWithin_le_nhds
    |>.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)) |>.exists
  have hseg : x ∈ openSegment ℝ (x + (1 * ε) • y) (x + (-1 * ε) • y) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  have := hx.2 h1 h2 hseg
  ext j
  have := congrFun this j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, add_eq_left] at this
  simpa [hε.ne'] using this

private theorem finite_extremePoints' (a : κ → ι → ℝ) (b : κ → ℝ) :
    ((ratPolyhedron a b).extremePoints ℝ).Finite := by
  classical
  let τ : (ι → ℝ) → Finset κ := fun x => Finset.univ.filter fun i => ∑ j, a i j * x j = b i
  refine Set.Finite.of_finite_image (f := τ) (Set.toFinite _) fun x hx x' hx' hτ => ?_
  have h := eq_zero_of_mem_extremePoints' hx (y := x - x') fun i hi => by
    have hi' : i ∈ τ x' := by
      rw [← show τ x = τ x' from hτ]; simpa [τ] using hi
    simp only [τ, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hi, hi', sub_self]
  exact sub_eq_zero.mp h

private theorem exists_rat_of_mem_extremePoints' {a : κ → ι → ℚ} {b : κ → ℚ} {x : ι → ℝ}
    (hx : x ∈ (ratPolyhedron (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ))).extremePoints ℝ) :
    ∃ q : ι → ℚ, x = fun j => (q j : ℝ) := by
  classical
  let I : Set κ := {i | ∑ j, (a i j : ℝ) * x j = b i}
  let φ : (ι → ℚ) →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun q i => ∑ j, a i j * q j
      map_add' := fun q q' => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }
  have hb : (fun i : I => b i) ∈ LinearMap.range φ := by
    by_contra hb
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hb
    set μ : I → ℚ := fun i => f (Pi.single i 1) with hμ
    have hf' : ∀ v : I → ℚ, f v = ∑ i, μ i * v i := fun v => by
      conv_lhs => rw [show v = ∑ i, v i • Pi.single i 1 by
        ext i
        simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, hμ, mul_comm]
    have hcol : ∀ j, ∑ i, μ i * a i j = 0 := fun j => by
      have := hle (LinearMap.mem_range_self φ (Pi.single j 1))
      rw [LinearMap.mem_ker, hf'] at this
      simpa [φ, Pi.single_apply] using this
    apply hf
    rw [hf']
    have : ((∑ i, μ i * b i : ℚ) : ℝ) = 0 := by
      push_cast
      calc ∑ i : I, (μ i : ℝ) * (b i : ℝ)
          = ∑ i : I, (μ i : ℝ) * ∑ j, (a i j : ℝ) * x j :=
            Finset.sum_congr rfl fun i _ => by rw [i.2]
        _ = ∑ j, (∑ i : I, (μ i : ℝ) * a i j) * x j := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := Finset.sum_eq_zero fun j _ => by
            rw [show (∑ i : I, (μ i : ℝ) * a i j) = ((∑ i : I, μ i * a i j : ℚ) : ℝ) by
              push_cast; rfl, hcol j]
            simp
    exact_mod_cast this
  obtain ⟨q, hq⟩ := hb
  refine ⟨q, sub_eq_zero.mp (eq_zero_of_mem_extremePoints' hx fun i hi => ?_)⟩
  have hqi : ∑ j, (a i j : ℝ) * (q j : ℝ) = b i := by exact_mod_cast congrFun hq ⟨i, hi⟩
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hi, hqi, sub_self]

private theorem exists_finset_ratPolyhedron_eq_convexHull (a : κ → ι → ℚ) (b : κ → ℚ)
    (hT : Bornology.IsBounded
      (ratPolyhedron (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)))) :
    ∃ W : Finset (ι → ℚ), ratPolyhedron (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) =
      convexHull ℝ ((fun w j => (w j : ℝ)) '' (W : Set (ι → ℚ))) := by
  classical
  set T := ratPolyhedron (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) with hTdef
  let c : (ι → ℚ) → (ι → ℝ) := fun w j => (w j : ℝ)
  have hc : Function.Injective c := fun w w' h => funext fun j => by
    simpa [c] using congrFun h j
  have hclosed : IsClosed T := by
    simp only [hTdef, ratPolyhedron, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hconv : Convex ℝ T := by
    simp only [hTdef, ratPolyhedron, Set.setOf_forall]
    refine convex_iInter fun i => ?_
    exact convex_halfSpace_le (f := fun t : ι → ℝ => ∑ j, (a i j : ℝ) * t j)
      ⟨fun t t' => by simp [mul_add, Finset.sum_add_distrib],
        fun r t => by simp [Finset.mul_sum, mul_left_comm]⟩ _
  have hcomp : IsCompact T := Metric.isCompact_of_isClosed_isBounded hclosed hT
  have hfin : (c ⁻¹' T.extremePoints ℝ).Finite :=
    (finite_extremePoints' _ _).preimage hc.injOn
  refine ⟨hfin.toFinset, Set.Subset.antisymm ?_ ?_⟩
  · have hsub : T.extremePoints ℝ ⊆ c '' (hfin.toFinset : Set (ι → ℚ)) := fun x hx => by
      obtain ⟨q, rfl⟩ := exists_rat_of_mem_extremePoints' hx
      exact ⟨q, by simpa using hx, rfl⟩
    calc T = closure (convexHull ℝ (T.extremePoints ℝ)) :=
          (closure_convexHull_extremePoints hcomp hconv).symm
      _ ⊆ _ := closure_minimal (convexHull_mono hsub) ?_
    exact ((Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)).isClosed
  · refine convexHull_min ?_ hconv
    rintro _ ⟨q, hq, rfl⟩
    exact (show c q ∈ T.extremePoints ℝ by simpa using hq).1

end Polyhedra

/-- A rational polytope `P ⊆ ℝ^r` is the convex hull of finitely many rational points
`v₁, …, vₘ ∈ ℚ^r` (`m ≥ 0`). -/
@[mmp "lem_bfm_rational_polytope_vertices"]
public theorem IsRationalPolytope.exists_finset_eq_convexHull {r : ℕ} {P : Set (Fin r → ℝ)}
    (hP : IsRationalPolytope P) :
    ∃ V : Finset (Fin r → ℚ),
      P = convexHull ℝ
        ((fun (v : Fin r → ℚ) (i : Fin r) => (v i : ℝ)) '' (V : Set (Fin r → ℚ))) := by
  obtain ⟨⟨E, I, hPEI⟩, hb⟩ := hP
  let a : ({f // f ∈ E} ⊕ {f // f ∈ E} ⊕ {f // f ∈ I}) → Fin r → ℚ :=
    Sum.elim (fun f j => f.1.1 j) (Sum.elim (fun f j => - f.1.1 j) (fun f j => - f.1.1 j))
  let b : ({f // f ∈ E} ⊕ {f // f ∈ E} ⊕ {f // f ∈ I}) → ℚ :=
    Sum.elim (fun f => - f.1.2) (Sum.elim (fun f => f.1.2) (fun f => f.1.2))
  have hEq : P = ratPolyhedron (fun i j => (a i j : ℝ)) (fun i => (b i : ℝ)) := by
    rw [hPEI]
    ext x
    simp only [ratPolyhedron, Set.mem_setOf_eq, Sum.forall, a, b, Sum.elim_inl, Sum.elim_inr,
      Fourfold.ratAffineForm, Subtype.forall]
    push_cast
    simp only [neg_mul, Finset.sum_neg_distrib, neg_add_le_iff_le_add, neg_le_neg_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun f hf => by linarith [h1 f hf], fun f hf => by linarith [h1 f hf],
        fun f hf => by linarith [h2 f hf]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun f hf => by linarith [h1 f hf, h2 f hf], fun f hf => by linarith [h3 f hf]⟩
  rw [hEq] at hb ⊢
  exact exists_finset_ratPolyhedron_eq_convexHull a b hb

end MMP
