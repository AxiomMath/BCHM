module
public import MMP.Analysis.Convex.RationalCone.ExposedFace
public import MMP.Analysis.Convex.RationalCone.FaceGenerators

/-!
# A face of a face is a face

Let `τ ⊆ N_ℝ` be a rational polyhedral cone, `F = τ ∩ w^⊥` a face of `τ` with `w ∈ τ^∨`, and
`G = F ∩ w'^⊥` a face of `F` with `w' ∈ F^∨`. Then `G` is a face of `τ`: writing
`τ = cone(u_1, …, u_s)`, the face `F` is spanned by the `u_i` with `⟨w, u_i⟩ = 0` and `G` by
those among them with `⟨w', u_i⟩ = 0`. For `c > 0` large enough, `w'' = w' + c w` is
nonnegative on every `u_i` and vanishes exactly on the generators of `G`, so `G = τ ∩ w''^⊥`.

## Main results

* `PointedCone.IsExposedFaceOf.trans`: if `G` is a face of `F` and `F` is a face of the
  rational polyhedral cone `τ`, then `G` is a face of `τ`.

## Implementation notes

Faces are the exposed faces `σ ∩ m^⊥` with `m ∈ σ^∨`, as in `PointedCone.IsExposedFaceOf`.
Transitivity fails for exposed faces of arbitrary closed convex cones, so `τ` is required to be
finitely generated; it need not be strictly convex. The cones lie in `𝕜 ⊗[R] N` for a
commutative semiring `R`, a linearly ordered field `𝕜` and an arbitrary pairing `p`; the toric
case is `R = ℤ`, `𝕜 = ℝ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §1.2
-/

open TensorProduct

public section

namespace MMP

/-- If `f` is nonnegative on a finite set, a large multiple of `f` makes `g + c * f` positive
wherever `f` is nonzero. -/
public lemma exists_pos_add_mul_pos {ι 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (s : Finset ι) (f g : ι → 𝕜) (hf : ∀ n ∈ s, 0 ≤ f n) :
    ∃ c : 𝕜, 0 < c ∧ ∀ n ∈ s, f n ≠ 0 → 0 < g n + c * f n := by
  classical
  obtain ⟨K, hK⟩ := Finset.exists_le (s.image fun n => |g n| / f n)
  refine ⟨|K| + 1, by positivity, fun n hn hne => ?_⟩
  have hpos : 0 < f n := lt_of_le_of_ne (hf n hn) (Ne.symm hne)
  have h1 := hK _ (Finset.mem_image_of_mem _ hn)
  have h2 : |g n| < (|K| + 1) * f n := by
    rw [div_le_iff₀ hpos] at h1
    nlinarith [le_abs_self K]
  linarith [neg_abs_le (g n)]

/-- A functional nonnegative on the generators `1 ⊗ₜ n`, `n ∈ S`, lies in the dual of their
hull. -/
public lemma mem_dualConeBaseChange_hull_image_tmul
    {R 𝕜 M N : Type*} [CommSemiring R] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Algebra R 𝕜] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (p : M →ₗ[R] N →ₗ[R] R) {S : Set N} {v : 𝕜 ⊗[R] M}
    (h : ∀ n ∈ S, 0 ≤ pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) v) :
    v ∈ dualConeBaseChange 𝕜 p.flip
      (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[R] l) '' S) : Set (𝕜 ⊗[R] N)) := by
  have hle : _root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[R] l) '' S) ≤
      _root_.PointedCone.dual (pairingBaseChange 𝕜 p.flip).flip {v} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, hn, rfl⟩
    rw [SetLike.mem_coe, _root_.PointedCone.mem_dual]
    rintro z rfl
    exact h n hn
  rw [_root_.PointedCone.mem_dual]
  intro x hx
  have := hle hx
  rw [_root_.PointedCone.mem_dual] at this
  exact this rfl

/-- A face of a face of a rational polyhedral cone `τ` is a face of `τ`: if `G = F ∩ w'^⊥` with
`w' ∈ F^∨` and `F = τ ∩ w^⊥` with `w ∈ τ^∨`, then `G = τ ∩ w''^⊥` for some `w'' ∈ τ^∨`. -/
@[mmp "lem_tsr_sub_face_transitive"]
public theorem PointedCone.IsExposedFaceOf.trans
    {R 𝕜 M N : Type*} [CommSemiring R] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Algebra R 𝕜] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {p : M →ₗ[R] N →ₗ[R] R} {G F τ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)}
    (hGF : PointedCone.IsExposedFaceOf p G F) (hFτ : PointedCone.IsExposedFaceOf p F τ)
    (hτ : PointedCone.IsRationalPolyhedral τ) :
    PointedCone.IsExposedFaceOf p G τ := by
  classical
  obtain ⟨S, rfl⟩ := hτ
  obtain ⟨w, hw, hF⟩ := hFτ
  obtain ⟨w', hw', hG⟩ := hGF
  have hFgen := PointedCone.hull_image_tmul_inter_perp_eq_hull p (S : Set N) hw
  have hFeq : F = _root_.PointedCone.hull 𝕜 ((fun n => (1 : 𝕜) ⊗ₜ[R] n) ''
      {n ∈ (S : Set N) | pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) w = 0}) :=
    SetLike.coe_injective (hF.trans hFgen)
  subst hFeq
  have hGgen := PointedCone.hull_image_tmul_inter_perp_eq_hull p
    {n ∈ (S : Set N) | pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) w = 0} hw'
  have hnonneg : ∀ n ∈ S, 0 ≤ pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) w := by
    intro n hn
    rw [_root_.PointedCone.mem_dual] at hw
    exact hw (_root_.PointedCone.subset_hull ⟨n, hn, rfl⟩)
  obtain ⟨c, hc0, hc⟩ := exists_pos_add_mul_pos S
    (fun n => pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) w)
    (fun n => pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) w') hnonneg
  have hB : ∀ u, pairingBaseChange 𝕜 p.flip u (w' + c • w) =
      pairingBaseChange 𝕜 p.flip u w' + c * pairingBaseChange 𝕜 p.flip u w := by
    intro u
    simp
  have hgen : ∀ n ∈ S, 0 ≤ pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) (w' + c • w) := by
    intro n hn
    rw [hB]
    by_cases hne : pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) w = 0
    · rw [hne, mul_zero, add_zero]
      rw [_root_.PointedCone.mem_dual] at hw'
      exact hw' (_root_.PointedCone.subset_hull ⟨n, ⟨hn, hne⟩, rfl⟩)
    · exact (hc n hn hne).le
  have hdual : w' + c • w ∈ dualConeBaseChange 𝕜 p.flip
      (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[R] l) '' (S : Set N)) :
        Set (𝕜 ⊗[R] N)) :=
    mem_dualConeBaseChange_hull_image_tmul p hgen
  refine ⟨w' + c • w, hdual, ?_⟩
  have hfin := PointedCone.hull_image_tmul_inter_perp_eq_hull p (S : Set N) hdual
  rw [hfin, hG, hGgen]
  congr 3
  ext n
  simp only [Set.mem_setOf_eq, hB]
  refine ⟨fun ⟨⟨hn, hne⟩, h0⟩ => ⟨hn, by rw [hne, h0]; simp⟩, fun ⟨hn, h0⟩ => ?_⟩
  have hne : pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[R] n) w = 0 := by
    by_contra hne
    linarith [hc n hn hne]
  exact ⟨⟨hn, hne⟩, by rw [hne] at h0; simpa using h0⟩

end MMP

end
