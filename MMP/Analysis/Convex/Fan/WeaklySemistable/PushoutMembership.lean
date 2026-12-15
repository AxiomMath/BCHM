module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutMonoid
public import MMP.Analysis.Convex.Fan.WeaklySemistable.HeightAdd
public import MMP.Analysis.Convex.Fan.WeaklySemistable.ToricMonoidHeight

/-!
# Membership in the pushout monoid in terms of heights

Let `M` and `N` be abelian groups with `N` finite and free, `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` a perfect
pairing, `𝕜` a linearly ordered field, `σ` a pointed cone in `𝕜 ⊗[ℤ] N`, `ι` a finite type, `κ` a
type, `φ : N →ₗ[ℤ] (ι → ℤ)` a homomorphism and `h : Matrix ι κ ℤ` an integer matrix. The pushout
lattice `pushoutLattice p φ h` is the quotient of `M × (κ → ℤ)` by the span of the elements
`(g, -(a ᵥ* h))` with `g : M` and `a : ι → ℤ` such that `p g v = a ⬝ᵥ φ v` for every `v : N`. The
pushout monoid `pushoutMonoid 𝕜 p σ φ h` is the image in it of the product of `toricMonoid 𝕜 p σ`
and the nonnegative orthant of `κ → ℤ`. For `m : M`, the height
`PointedCone.height p σ φ m : ι → ℤ` has as `j`-th component the minimum of `p m v` over the
primitive generators `v` of the rays of `σ` with `φ v = Pi.single j 1`.

If `PointedCone.IsWeaklySemistable p σ φ` holds, `σ` is salient and rational polyhedral, and all
entries of `h` are nonnegative, then for `m : M` and `c : κ → ℤ` the class
`Submodule.Quotient.mk (m, c)` lies in `pushoutMonoid 𝕜 p σ φ h` if and only if
`0 ≤ c + PointedCone.height p σ φ m ᵥ* h`, for the pointwise order on `κ → ℤ`.

## Main results

* `PointedCone.IsWeaklySemistable.mk_mem_pushoutMonoid_iff`: under
  `PointedCone.IsWeaklySemistable p σ φ`, for `σ` salient and rational polyhedral and `h` with
  nonnegative entries, `Submodule.Quotient.mk (m, c)` lies in `pushoutMonoid 𝕜 p σ φ h` if and only
  if `0 ≤ c + PointedCone.height p σ φ m ᵥ* h`.

## Implementation notes

Abramovich and Karu work over `ℝ`; here `ℝ` is replaced by an arbitrary linearly ordered field `𝕜`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273
-/

open TensorProduct Matrix

public section

namespace MMP

/-- Multiplying a nonnegative row vector by a matrix with nonnegative entries is nonnegative. -/
public theorem vecMul_nonneg {ι κ : Type*} [Fintype ι] {h : Matrix ι κ ℤ} (hh : ∀ j l, 0 ≤ h j l)
    (v : ι → ℤ) (hv : 0 ≤ v) : 0 ≤ v ᵥ* h := by
  intro l
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hv j) (hh j l)

/-- For a perfect pairing `p` and `φ : N →ₗ[ℤ] (ι → ℤ)`, every `a : ι → ℤ` is represented by some
`g : M` with `p g v = a ⬝ᵥ φ v` for all `v`. -/
public theorem exists_forall_apply_eq_dotProduct {M N ι : Type*} [AddCommGroup M] [AddCommGroup N]
    [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (φ : N →ₗ[ℤ] (ι → ℤ)) (a : ι → ℤ) :
    ∃ g : M, ∀ v, p g v = a ⬝ᵥ φ v := by
  obtain ⟨g, hg⟩ := (LinearMap.IsPerfPair.bijective_left p).2
    (∑ j, a j • ((LinearMap.proj j : (ι → ℤ) →ₗ[ℤ] ℤ) ∘ₗ φ))
  refine ⟨g, fun v => ?_⟩
  rw [hg]
  simp [dotProduct, LinearMap.sum_apply]

/-- Every element of the span of the pushout relations is itself a pushout relation. -/
public theorem exists_of_mem_span_pushoutRelations {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Fintype ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) {x : M × (κ → ℤ)}
    (hx : x ∈ Submodule.span ℤ
      {x : M × (κ → ℤ) | ∃ a : ι → ℤ, (∀ v, p x.1 v = a ⬝ᵥ φ v) ∧ x.2 = -(a ᵥ* h)}) :
    ∃ a : ι → ℤ, (∀ v, p x.1 v = a ⬝ᵥ φ v) ∧ x.2 = -(a ᵥ* h) := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha1, ha2⟩ := hx
    obtain ⟨b, hb1, hb2⟩ := hy
    refine ⟨a + b, fun v => ?_, ?_⟩
    · simp [ha1, hb1, add_dotProduct]
    · simp only [Prod.snd_add, ha2, hb2, Matrix.add_vecMul, neg_add]
  | smul n x _ hx =>
    obtain ⟨a, ha1, ha2⟩ := hx
    refine ⟨n • a, fun v => ?_, ?_⟩
    · simp only [Prod.smul_fst, map_smul, LinearMap.smul_apply, ha1]
      rw [smul_dotProduct, smul_eq_mul]
    · simp only [Prod.smul_snd, ha2]
      rw [Matrix.smul_vecMul, smul_neg]

/-- Let `M` be an abelian group, `N` a finite free abelian group, `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` a perfect
pairing, `𝕜` a linearly ordered field, `σ` a salient rational polyhedral pointed cone in
`𝕜 ⊗[ℤ] N`, `ι` a finite type, `κ` a type, `φ : N →ₗ[ℤ] (ι → ℤ)` a homomorphism with
`PointedCone.IsWeaklySemistable p σ φ`, and `h : Matrix ι κ ℤ` a matrix with nonnegative entries.
Then for `m : M` and `c : κ → ℤ`, the class `Submodule.Quotient.mk (m, c)` lies in
`pushoutMonoid 𝕜 p σ φ h` if and only if `0 ≤ c + PointedCone.height p σ φ m ᵥ* h`. -/
@[mmp "lem_tsr_ws_pushout_membership"]
public theorem PointedCone.IsWeaklySemistable.mk_mem_pushoutMonoid_iff
    {𝕜 M N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι] [DecidableEq ι]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hws : PointedCone.IsWeaklySemistable p σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {h : Matrix ι κ ℤ} (hh : ∀ j l, 0 ≤ h j l) (m : M) (c : κ → ℤ) :
    (Submodule.Quotient.mk (m, c) : pushoutLattice p φ h) ∈
        pushoutMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) φ h ↔
      0 ≤ c + PointedCone.height p σ φ m ᵥ* h := by
  classical
  constructor
  · intro hmem
    obtain ⟨⟨m', c'⟩, ⟨hm', hc'⟩, he⟩ := AddSubmonoid.mem_map.1 hmem
    have he' : (Submodule.Quotient.mk (m', c') : pushoutLattice p φ h) =
        Submodule.Quotient.mk (m, c) := he
    obtain ⟨a, ha1, ha2⟩ := exists_of_mem_span_pushoutRelations p φ h
      ((Submodule.Quotient.eq _).1 he')
    have hm'' : 0 ≤ PointedCone.height p σ φ m' :=
      (hws.mem_toricMonoid_iff_height_nonneg hσ hσs).1 hm'
    have hc'' : 0 ≤ c' := hc'
    obtain ⟨g, hg⟩ := exists_forall_apply_eq_dotProduct p φ a
    have hsh : m' = m + g := by
      have : m' - m = g := by
        apply (LinearMap.IsPerfPair.bijective_left p).1
        refine LinearMap.ext fun v => ?_
        rw [hg v]
        exact ha1 v
      rw [← this]; abel
    have hmu : PointedCone.height p σ φ m' = PointedCone.height p σ φ m + a := by
      rw [hsh]; exact hws.height_add hσ m a (fun v => by rw [hg v, dotProduct_comm])
    have hcc : c = c' + a ᵥ* h := by
      have : c' - c = -(a ᵥ* h) := ha2
      rw [← sub_eq_zero] at this ⊢
      rw [← neg_eq_zero, ← this]; abel
    have : c + PointedCone.height p σ φ m ᵥ* h =
        c' + PointedCone.height p σ φ m' ᵥ* h := by
      rw [hcc, hmu, Matrix.add_vecMul]; abel
    rw [this]
    exact add_nonneg hc'' (vecMul_nonneg hh _ hm'')
  · intro hc
    obtain ⟨g, hg⟩ := exists_forall_apply_eq_dotProduct p φ (PointedCone.height p σ φ m)
    have hmu : PointedCone.height p σ φ (m - g) = 0 := by
      have := hws.height_add hσ (m - g) (PointedCone.height p σ φ m)
        (m' := g) (fun v => by rw [hg v, dotProduct_comm])
      rw [sub_add_cancel] at this
      rw [eq_comm] at this
      simpa using this
    have hm0 : m - g ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) :=
      (hws.mem_toricMonoid_iff_height_nonneg hσ hσs).2 (by rw [hmu])
    refine AddSubmonoid.mem_map.2 ⟨(m - g, c + PointedCone.height p σ φ m ᵥ* h),
      AddSubmonoid.mem_prod.2 ⟨hm0, hc⟩, ?_⟩
    change (Submodule.Quotient.mk _ : pushoutLattice p φ h) = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    apply Submodule.subset_span
    refine ⟨-(PointedCone.height p σ φ m), fun v => ?_, ?_⟩
    · simp [hg, neg_dotProduct]
    · simp [Matrix.neg_vecMul]

end MMP

end
