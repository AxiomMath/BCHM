module
public import MMP.Analysis.Convex.RationalCone.Ray

/-!
# A rational polyhedral cone has finitely many rays

Let `σ` be a rational polyhedral cone in `𝕜 ⊗[R] N`, the hull of the images `1 ⊗ₜ s` of a finite
set `S ⊆ N`. Then `σ` has only finitely many rays. Indeed, if a linear form is nonnegative on the
generators, then the part of `σ` on which it vanishes is the hull of the generators on which it
vanishes. Hence every exposed face of `σ`, in particular every ray, is the hull of a subset of the
generators, and there are finitely many such subsets.

## Main results

* `PointedCone.IsRationalPolyhedral.finite_setOf_isRayOf`: the rays of a rational polyhedral
  cone form a finite set.

## Implementation notes

The statement does not assume `σ` strictly convex, and the pairing `p` is arbitrary: the
argument above uses neither. For the same reason the base ring is any commutative semiring
`R` and the scalars any linearly ordered commutative semiring `𝕜` in which products of
positive elements are positive; the classical case is `R = ℤ`, `𝕜 = ℝ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.2
-/

open TensorProduct

public section

namespace MMP

/-- The part of a cone hull on which a linear form, nonnegative on the generators, vanishes is the
cone hull of the generators on which it vanishes. -/
private theorem hull_inter_ker_eq {𝕜 V : Type*} [CommSemiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommMonoid V] [Module 𝕜 V] (φ : V →ₗ[𝕜] 𝕜) (G : Set V)
    (hG : ∀ g ∈ G, 0 ≤ φ g) :
    ((PointedCone.hull 𝕜 G : PointedCone 𝕜 V) : Set V) ∩ {u | φ u = 0}
      = (PointedCone.hull 𝕜 {g ∈ G | φ g = 0} : PointedCone 𝕜 V) := by
  ext u
  constructor
  · rintro ⟨hu, hu0⟩
    have key : ∀ x ∈ (PointedCone.hull 𝕜 G : PointedCone 𝕜 V),
        0 ≤ φ x ∧ (φ x = 0 → x ∈ (PointedCone.hull 𝕜 {g ∈ G | φ g = 0} : PointedCone 𝕜 V)) := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ => 0 ≤ φ x ∧ (φ x = 0 →
        x ∈ (PointedCone.hull 𝕜 {g ∈ G | φ g = 0} : PointedCone 𝕜 V))) ?_ ?_ ?_ ?_ hx
      · intro g hg
        exact ⟨hG g hg, fun h => Submodule.subset_span ⟨hg, h⟩⟩
      · simp
      · rintro x y - - ⟨hx0, hx1⟩ ⟨hy0, hy1⟩
        refine ⟨by rw [map_add]; exact add_nonneg hx0 hy0, fun h => ?_⟩
        rw [map_add] at h
        have h1 : φ x = 0 := by
          by_contra hne
          have : 0 < φ x := lt_of_le_of_ne hx0 (Ne.symm hne)
          have := add_pos_of_pos_of_nonneg this hy0
          exact this.ne' h
        have h2 : φ y = 0 := by rwa [h1, zero_add] at h
        exact add_mem (hx1 h1) (hy1 h2)
      · rintro c x - ⟨hx0, hx1⟩
        have hc : (0 : 𝕜) ≤ (c : 𝕜) := c.2
        have e : φ (c • x) = (c : 𝕜) * φ x := by
          show φ ((c : 𝕜) • x) = _
          rw [map_smul]; rfl
        refine ⟨by rw [e]; exact mul_nonneg hc hx0, fun h => ?_⟩
        rw [e] at h
        rcases hc.eq_or_lt with h0 | hpos
        · have : c = 0 := Subtype.ext h0.symm
          rw [this, zero_smul]
          exact zero_mem _
        · have : φ x = 0 := by
            by_contra hne
            exact (mul_pos hpos (lt_of_le_of_ne hx0 (Ne.symm hne))).ne' h
          exact Submodule.smul_mem _ _ (hx1 this)
    exact (key u hu).2 hu0
  · intro hu
    have hsub : {g ∈ G | φ g = 0} ⊆ G := fun g hg => hg.1
    refine ⟨Submodule.span_mono hsub hu, ?_⟩
    show φ u = 0
    refine Submodule.span_induction (p := fun x _ => φ x = 0) ?_ ?_ ?_ ?_ hu
    · exact fun g hg => hg.2
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      show φ ((c : 𝕜) • x) = 0
      rw [map_smul, hx]; simp

/-- A rational polyhedral cone has only finitely many rays: the set of `ρ` with
`PointedCone.IsRayOf p ρ σ` is finite. -/
@[mmp "lem_tsr_cone_rays_finite"]
public theorem PointedCone.IsRationalPolyhedral.finite_setOf_isRayOf
    {R 𝕜 M N : Type*} [CommSemiring R] [CommSemiring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Algebra R 𝕜] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (p : M →ₗ[R] N →ₗ[R] R) :
    {ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N) | PointedCone.IsRayOf p ρ σ}.Finite := by
  obtain ⟨S, hS⟩ := hσ
  set G : Set (𝕜 ⊗[R] N) := (fun l => (1 : 𝕜) ⊗ₜ[R] l) '' (S : Set N)
  have hGfin : G.Finite := (S.finite_toSet).image _
  refine (hGfin.finite_subsets.image
    (fun T : Set (𝕜 ⊗[R] N) => (PointedCone.hull 𝕜 T : PointedCone 𝕜 (𝕜 ⊗[R] N)))).subset ?_
  rintro ρ ⟨⟨m, hm, hρ⟩, -⟩
  refine ⟨{g ∈ G | pairingBaseChange 𝕜 p.flip g m = 0}, fun g hg => hg.1, ?_⟩
  have hnn : ∀ g ∈ G, 0 ≤ ((pairingBaseChange 𝕜 p.flip).flip m) g := by
    intro g hg
    exact hm (by rw [hS]; exact Submodule.subset_span hg)
  have := hull_inter_ker_eq ((pairingBaseChange 𝕜 p.flip).flip m) G hnn
  rw [← hS] at this
  exact SetLike.coe_injective (this.symm.trans hρ.symm)

end MMP

end
