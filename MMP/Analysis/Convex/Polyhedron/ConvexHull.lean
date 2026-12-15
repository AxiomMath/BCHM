module
public import MMP.Analysis.Convex.Polyhedron.RationalPolytope
public import MMP.Analysis.Convex.Polyhedron.RationalAffineImage
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# The convex hull of finitely many rational points is a rational polytope

In a finite-dimensional real coordinate space, the convex hull of finitely many points with
rational coordinates is a rational polytope (`IsRationalPolytope`): it is cut out by finitely many
rational affine equations and inequalities, and it is bounded.

## Main results

* `isRationalPolytope_convexHull`: the convex hull of a finite family of rational points of a real
  coordinate space is a rational polytope.

## Implementation notes

The points are given as a family of rational coordinate vectors indexed by an arbitrary finite
type, and are viewed as real points by casting each coordinate. The empty family is allowed; its
hull is empty.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], Section 3.7
-/

namespace MMP

open Matrix

private theorem stdSimplex_isRationalPolyhedron (m : ℕ) :
    IsRationalPolyhedron (stdSimplex ℝ (Fin m)) := by
  classical
  refine ⟨{((fun _ => 1 : Fin m → ℚ), (-1 : ℚ))},
    Finset.univ.image (fun k : Fin m => ((Pi.single k 1 : Fin m → ℚ), (0 : ℚ))), ?_⟩
  have key : ∀ (a : Fin m) (x : Fin m → ℝ),
      ∑ j, ((Pi.single a 1 : Fin m → ℚ) j : ℝ) * x j = x a := by
    intro a x
    simp [Pi.single_apply, apply_ite (fun q : ℚ => (q : ℝ))]
  ext x
  simp only [stdSimplex, Set.mem_setOf_eq, Finset.mem_singleton, forall_eq, Finset.mem_image,
    Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff,
    Fourfold.ratAffineForm, key, Rat.cast_one, Rat.cast_zero, one_mul, Rat.cast_neg, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩

private theorem isRationalPolyhedron_convexHull_fin {r m : ℕ} (w : Fin m → Fin r → ℚ) :
    IsRationalPolyhedron (convexHull ℝ (Set.range fun k j => (w k j : ℝ))) := by
  classical
  let M : Matrix (Fin r) (Fin m) ℚ := fun i k => w k i
  have h := (stdSimplex_isRationalPolyhedron m).image_mulVec_add M (fun _ => 0)
  convert h using 1
  rw [← convexHull_rangle_single_eq_stdSimplex (R := ℝ) (ι := Fin m)]
  rw [show (fun x : Fin m → ℝ => M.map ((↑) : ℚ → ℝ) *ᵥ x + fun i => ((0 : ℚ) : ℝ)) =
      (Matrix.mulVecLin (M.map ((↑) : ℚ → ℝ))) from by
    funext x; simp; rfl]
  rw [LinearMap.image_convexHull, ← Set.range_comp]
  congr 2
  funext k j
  simp [M, Matrix.mulVec_single_one, Matrix.map_apply]
  rfl

/-- For a finite family `v : ι → (Fin r → ℚ)` of rational points, the convex hull in
`Fin r → ℝ` of the points `fun j => (v i j : ℝ)` is a rational polytope. -/
@[mmp "lem_bfm_hull_rational_polytope"]
public theorem isRationalPolytope_convexHull {r : ℕ} {ι : Type*} [Finite ι]
    (v : ι → Fin r → ℚ) :
    IsRationalPolytope (convexHull ℝ (Set.range fun i j => (v i j : ℝ))) := by
  refine ⟨?_, (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ) |>.isBounded⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have := isRationalPolyhedron_convexHull_fin (fun k => v (e.symm k))
  convert this using 2
  ext y
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e i, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨e.symm k, rfl⟩

end MMP
