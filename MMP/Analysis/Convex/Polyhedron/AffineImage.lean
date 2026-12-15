module
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.Analysis.Convex.Polyhedron.RationalAffineImage
public import MMP.Analysis.Convex.Polyhedron.Vertices

/-!
# Images of rational polytopes of divisors under rational affine maps

Let `C` be a rational polytope of `ℝ`-divisors on `X` and `L` an `ℝ`-affine map from the
`ℝ`-divisors on `X` to the `ℝ`-divisors on `Y` which sends the `ℚ`-divisors lying in `C` to
`ℚ`-divisors. Then `L '' C` is a rational polytope of `ℝ`-divisors on `Y`.

## Main results

* `RDivisor.IsRationalPolytope.affine_image`: the image of a rational polytope under an affine
  map that is rational on it is a rational polytope.

## Implementation notes

In the usual formulation `X` and `Y` are normal varieties, `L` is an affine map defined only on a
nonempty rational affine subspace `V₁ ⊇ C`, rational on the `ℚ`-divisors of `V₁`, and `L(V₁)` is
supported on a finite set of prime divisors of `Y`. Here `L` is an affine map on all `ℝ`-divisors
of `X`; an affine map on `V₁` extends to one on the whole space (extend its linear part by zero on
a complement of the direction of `V₁`), and only its values on `C` matter. Rationality is required
only at the `ℚ`-divisors of `C`, which is weaker than rationality on `V₁`. The finite-support
hypothesis is dropped: it follows from the others, since `C` is the convex hull of finitely many
`ℚ`-divisors and `L` maps it onto the convex hull of their images. The varieties `X` and `Y` are
arbitrary schemes, as the statement only involves `ℝ`-divisors and their coefficients.

## References

* [BCHM10] C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for
  varieties of log general type*.
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP.Mori

private theorem isRationalPolyhedron_stdSimplex (m : ℕ) :
    MMP.IsRationalPolyhedron (stdSimplex ℝ (Fin m)) := by
  refine ⟨{((fun _ => 1 : Fin m → ℚ), -1)},
    Finset.univ.image (fun i : Fin m => ((Pi.single i 1 : Fin m → ℚ), (0 : ℚ))), ?_⟩
  ext w
  simp [stdSimplex, MMP.Fourfold.ratAffineForm, Pi.single_apply, add_neg_eq_zero,
    apply_ite (fun q : ℚ => (q : ℝ)), ite_mul, Finset.sum_ite_eq', and_comm]

open Matrix in
private theorem isRationalPolyhedron_convexHull_range_fin {r m : ℕ} (w : Fin m → Fin r → ℚ) :
    MMP.IsRationalPolyhedron (convexHull ℝ (Set.range fun i j => (w i j : ℝ))) := by
  let M : Matrix (Fin r) (Fin m) ℚ := fun j k => w k j
  have h := MMP.IsRationalPolyhedron.image_mulVec_add
    (isRationalPolyhedron_stdSimplex m) M 0
  have e : (convexHull ℝ (Set.range fun i j => (w i j : ℝ))) =
      (fun x : Fin m → ℝ => M.map ((↑) : ℚ → ℝ) *ᵥ x + fun i => ((0 : Fin r → ℚ) i : ℝ)) ''
        stdSimplex ℝ (Fin m) := by
    rw [← convexHull_basis_eq_stdSimplex]
    have := (Matrix.mulVecLin (M.map ((↑) : ℚ → ℝ))).image_convexHull
      (Set.range fun (i j : Fin m) => if i = j then (1 : ℝ) else 0)
    have hf : (fun x : Fin m → ℝ => M.map ((↑) : ℚ → ℝ) *ᵥ x + fun i => ((0 : Fin r → ℚ) i : ℝ)) =
        ⇑(Matrix.mulVecLin (M.map ((↑) : ℚ → ℝ))) := by
      funext x i
      simp
    rw [hf, this, ← Set.range_comp]
    congr 2
    ext k j
    simp [M, Matrix.mulVec, dotProduct]
    rfl
  rwa [e]

private theorem isRationalPolytope_convexHull_range {r : ℕ} {ι : Type*} [Finite ι]
    (v : ι → Fin r → ℚ) :
    MMP.IsRationalPolytope (convexHull ℝ (Set.range fun i j => (v i j : ℝ))) := by
  refine ⟨?_, ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).isBounded⟩
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have h := isRationalPolyhedron_convexHull_range_fin (fun k => v (e.symm k))
  have h1 : (Set.range fun (k : Fin m) j => ((v (e.symm k) j : ℚ) : ℝ)) =
      Set.range fun i j => (v i j : ℝ) :=
    e.symm.surjective.range_comp (fun i j => (v i j : ℝ))
  rwa [h1] at h

/-- The convex hull of finitely many `ℚ`-divisors is a rational polytope of `ℝ`-divisors. -/
private theorem isRationalPolytope_convexHull_of_rational {Y : Scheme.{v}}
    (T : Set (RDivisor Y)) (hTfin : T.Finite)
    (hT : ∀ t ∈ T, ∃ D' : QDivisor Y, D'.toRDivisor = t) :
    RDivisor.IsRationalPolytope (convexHull ℝ T) := by
  classical
  choose! Q hQ using hT
  let F : Finset (PrimeDivisor Y) := hTfin.toFinset.biUnion (fun t => t.support)
  let e : F ≃ Fin F.card := F.equivFin
  let E' : Fin F.card → PrimeDivisor Y := fun i => (e.symm i).1
  have hsub : T ⊆ (Finsupp.supported ℝ ℝ (F : Set (PrimeDivisor Y)) : Set (RDivisor Y)) := by
    intro t ht
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    intro Γ hΓ
    simp only [Finset.mem_coe, F, Finset.mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨t, ht, hΓ⟩
  have hhull : convexHull ℝ T ⊆
      (Finsupp.supported ℝ ℝ (F : Set (PrimeDivisor Y)) : Set (RDivisor Y)) :=
    convexHull_min hsub (Submodule.convex _)
  refine ⟨F.card, E', fun i j h => e.symm.injective (Subtype.ext h), ?_, ?_⟩
  · intro D hD Γ hΓ
    have h1 : Γ ∈ (F : Set (PrimeDivisor Y)) := by
      have := hhull hD
      rw [SetLike.mem_coe, Finsupp.mem_supported] at this
      exact this (Finsupp.mem_support_iff.2 hΓ)
    exact ⟨e ⟨Γ, h1⟩, by simp [E']⟩
  · let crd : RDivisor Y →ₗ[ℝ] (Fin F.card → ℝ) :=
      LinearMap.pi fun i => Finsupp.lapply (E' i)
    have hfin : Finite T := hTfin.to_subtype
    let v : T → Fin F.card → ℚ := fun t i => Q t.1 (E' i)
    have himg : crd '' T = Set.range fun (t : T) j => ((v t j : ℚ) : ℝ) := by
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨⟨t, ht⟩, ?_⟩
        funext j
        exact congrArg (fun D : RDivisor Y => D.coeff (E' j)) (hQ t ht)
      · rintro ⟨t, rfl⟩
        refine ⟨t.1, t.2, ?_⟩
        funext j
        exact (congrArg (fun D : RDivisor Y => D.coeff (E' j)) (hQ t.1 t.2)).symm
    have := isRationalPolytope_convexHull_range v
    rwa [← himg, ← LinearMap.image_convexHull] at this

/-- An `ℝ`-divisor supported on the distinct prime divisors `E i` is the linear combination of
the `E i` with its coefficients. -/
public theorem RDivisor.linearCombination_single_coeff {X : Scheme.{u}} {r : ℕ}
    (E : Fin r → PrimeDivisor X) (hEinj : Function.Injective E) {D : RDivisor X}
    (hD : ∀ Γ, D.coeff Γ ≠ 0 → Γ ∈ Set.range E) :
    Fintype.linearCombination ℝ (fun i => Finsupp.single (E i) (1 : ℝ))
      (fun i => D.coeff (E i)) = D := by
  classical
  let emb : (Fin r → ℝ) →ₗ[ℝ] RDivisor X :=
    Fintype.linearCombination ℝ (fun i => Finsupp.single (E i) (1 : ℝ))
  have hemb : ∀ x : Fin r → ℝ, ∀ Γ, emb x Γ = ∑ i, if E i = Γ then x i else 0 := by
    intro x Γ
    simp [emb, Fintype.linearCombination_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  change emb (fun i => D.coeff (E i)) = D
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
  · have h0 : D.coeff Γ = 0 := not_not.1 fun h => hΓ (hD Γ h)
    rw [Finset.sum_eq_zero]
    · exact h0.symm
    · intro i _
      have : E i ≠ Γ := fun h => hΓ ⟨i, h⟩
      simp [this]

/-- **Affine images of rational polytopes.** If `C` is a rational polytope of `ℝ`-divisors on
`X` and `L` is an affine map from `ℝ`-divisors on `X` to `ℝ`-divisors on `Y` sending every
`ℚ`-divisor of `C` to a `ℚ`-divisor, then `L '' C` is a rational polytope. -/
@[mmp "lem_bfm_affine_image_polytope"]
public theorem RDivisor.IsRationalPolytope.affine_image {X : Scheme.{u}} {Y : Scheme.{v}}
    {C : Set (RDivisor X)} (hC : RDivisor.IsRationalPolytope C)
    (L : RDivisor X →ᵃ[ℝ] RDivisor Y)
    (hL : ∀ D : QDivisor X, D.toRDivisor ∈ C → ∃ D' : QDivisor Y, L D.toRDivisor = D'.toRDivisor) :
    RDivisor.IsRationalPolytope (L '' C) := by
  classical
  obtain ⟨r, E, hEinj, hsupp, hP⟩ := hC
  obtain ⟨V, hV⟩ := MMP.IsRationalPolytope.exists_finset_eq_convexHull hP
  let emb : (Fin r → ℝ) →ₗ[ℝ] RDivisor X :=
    Fintype.linearCombination ℝ (fun i => Finsupp.single (E i) (1 : ℝ))
  have hemb : ∀ x : Fin r → ℝ, ∀ Γ, emb x Γ = ∑ i, if E i = Γ then x i else 0 := by
    intro x Γ
    simp [emb, Fintype.linearCombination_apply, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hemb_crd : ∀ D ∈ C, emb (fun i => D.coeff (E i)) = D := fun D hD =>
    RDivisor.linearCombination_single_coeff E hEinj (hsupp D hD)
  have hCeq : C = emb '' ((fun D : RDivisor X => fun i => D.coeff (E i)) '' C) := by
    ext D
    refine ⟨fun hD => ⟨_, ⟨D, hD, rfl⟩, hemb_crd D hD⟩, ?_⟩
    rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    rwa [hemb_crd D hD]
  let S : Set (RDivisor X) :=
    emb '' ((fun (v : Fin r → ℚ) (i : Fin r) => (v i : ℝ)) '' (V : Set (Fin r → ℚ)))
  have hCS : C = convexHull ℝ S := by
    rw [hCeq, hV, ← LinearMap.image_convexHull]
  have hSQ : ∀ s ∈ S, ∃ D : QDivisor X, D.toRDivisor = s := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨∑ i, Finsupp.single (E i) (v i), ?_⟩
    ext Γ
    change (((∑ i, Finsupp.single (E i) (v i) : QDivisor X) Γ : ℚ) : ℝ) =
      emb (fun i => (v i : ℝ)) Γ
    rw [hemb]
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply, apply_ite (fun q : ℚ => (q : ℝ))]
  have hLC : L '' C = convexHull ℝ (L '' S) := by
    rw [hCS, AffineMap.image_convexHull]
  rw [hLC]
  refine isRationalPolytope_convexHull_of_rational _
    (((V.finite_toSet.image _).image _).image _) ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨D, hD⟩ := hSQ s hs
  have hmem : D.toRDivisor ∈ C := by
    rw [hD, hCS]
    exact subset_convexHull ℝ S hs
  obtain ⟨D', hD'⟩ := hL D hmem
  exact ⟨D', by rw [← hD', hD]⟩

end MMP.Mori
