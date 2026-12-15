module
public import MMP.AlgebraicGeometry.Toric.LogForm
public import Mathlib.LinearAlgebra.Determinant

/-!
# The logarithmic top form under a change of basis

Let `R` be a commutative ring, `M` a free `ℤ`-module of rank `n` with group algebra
`R[M] = AddMonoidAlgebra R M`, and `K` a commutative ring that is both an `R`-algebra and an
`R[M]`-algebra. Write `Ω[K⁄R]` for the module of Kähler differentials of `K` over `R`, and
`d = KaehlerDifferential.D R K : K → Ω[K⁄R]` for its universal `R`-derivation. For `u ∈ M` write
`χ^u = algebraMap R[M] K (AddMonoidAlgebra.of' R M u)` and `dχ^u/χ^u = χ^{-u} • dχ^u`. For a
`ℤ`-basis `b = (b₁, …, bₙ)` of `M`, `logForm R K ⇑b` is the logarithmic form
`θ_b = dχ^{b₁}/χ^{b₁} ∧ ⋯ ∧ dχ^{bₙ}/χ^{bₙ}` in the `n`-th exterior power `⋀[K]^n Ω[K⁄R]`. For any
two `ℤ`-bases `b`, `b'` of `M`, `θ_{b'} = ±θ_b`.

The map `u ↦ dχ^u/χ^u` from `M` to `Ω[K⁄R]` is additive, by the Leibniz rule and
`χ^{u+v} = χ^u χ^v`. Writing `b'ᵢ = ∑ⱼ aᵢⱼ bⱼ` with `aᵢⱼ ∈ ℤ`, the additivity of `u ↦ dχ^u/χ^u`
and the multilinearity and alternation of `∧` give `θ_{b'} = det(aᵢⱼ) θ_b`, and `det(aᵢⱼ) = ±1`
because the matrix `(aᵢⱼ)` is invertible over `ℤ`.

## Main results

* `logForm_basis_eq_or_eq_neg`: for `ℤ`-bases `b`, `b'` of `M`,
  `logForm R K ⇑b' = logForm R K ⇑b` or `logForm R K ⇑b' = -logForm R K ⇑b`.

## Implementation notes

The classical case is `R = ℂ` and `K = FractionRing (AddMonoidAlgebra ℂ M)`, the function field
of the torus `Spec ℂ[M]`. The additivity of `u ↦ dχ^u/χ^u` uses only that `algebraMap R[M] K` is a
ring homomorphism and that `d : K → Ω[K⁄R]` is an `R`-derivation, so no compatibility between the
`R[M]`-algebra and `R`-algebra structures on `K` is assumed.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §8.2
-/

@[expose] public section

namespace MMP

variable {M : Type*} [AddCommGroup M]

/-- An alternating map evaluated on a family of linear combinations of `v` is the determinant of
the coefficient matrix times its value on `v`. -/
private theorem alt_map_sum_smul {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M)
    (c : Matrix (Fin n) (Fin n) R) :
    f (fun j => ∑ i, c j i • v i) = c.det • f v := by
  classical
  have h1 := MultilinearMap.map_sum f.toMultilinearMap (fun j i => c j i • v i)
  have h2 : f (fun j => ∑ i, c j i • v i) =
      ∑ r : Fin n → Fin n, (∏ j, c j (r j)) • f (fun j => v (r j)) := by
    refine h1.trans (Finset.sum_congr rfl fun r _ => ?_)
    exact f.map_smul_univ (fun j => c j (r j)) (fun j => v (r j))
  rw [h2, ← Finset.sum_filter_of_ne (p := fun r : Fin n → Fin n => Function.Bijective r)]
  · rw [← Matrix.det_transpose, Matrix.det_apply, Finset.sum_smul]
    refine Eq.symm (Finset.sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (⇑σ : Fin n → Fin n))
      ?_ ?_ ?_ ?_)
    · intro σ _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩
    · intro a _ b _ h
      exact DFunLike.coe_injective h
    · intro r hr
      exact ⟨Equiv.ofBijective r (Finset.mem_filter.1 hr).2, Finset.mem_univ _, rfl⟩
    · intro σ _
      have : f (fun j => v (σ j)) = Equiv.Perm.sign σ • f v := f.map_perm v σ
      rw [this]
      simp only [Matrix.transpose_apply, smul_smul]
      rw [smul_comm]
      exact smul_assoc _ _ _
  · intro r _ hr
    by_contra hb
    apply hr
    have : ¬ Function.Injective r := fun hi => hb ⟨hi, Finite.injective_iff_surjective.1 hi⟩
    have h3 : ¬ Function.Injective (fun j => v (r j)) := by
      intro hi
      exact this (Function.Injective.of_comp (f := v) hi)
    rw [f.map_eq_zero_of_not_injective _ h3, smul_zero]

/-- The logarithmic differential `dχ^m/χ^m = χ^{-m} • dχ^m` of a character. -/
private noncomputable def logDiff (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    [Algebra (AddMonoidAlgebra R M) K] (m : M) : Ω[K⁄R] :=
  algebraMap (AddMonoidAlgebra R M) K (AddMonoidAlgebra.of' R M (-m)) •
    KaehlerDifferential.D R K (algebraMap (AddMonoidAlgebra R M) K (AddMonoidAlgebra.of' R M m))

/-- The logarithmic differential is additive: `dχ^{m+m'}/χ^{m+m'} = dχ^m/χ^m + dχ^{m'}/χ^{m'}`. -/
private theorem logDiff_add (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    [Algebra (AddMonoidAlgebra R M) K] (m m' : M) :
    logDiff R K (m + m') = logDiff R K m + logDiff R K m' := by
  unfold logDiff
  set φ := algebraMap (AddMonoidAlgebra R M) K
  have e1 : AddMonoidAlgebra.of' R M (m + m') =
      AddMonoidAlgebra.of' R M m * AddMonoidAlgebra.of' R M m' := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  have e2 : AddMonoidAlgebra.of' R M (-(m + m')) =
      AddMonoidAlgebra.of' R M (-m) * AddMonoidAlgebra.of' R M (-m') := by
    simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one, neg_add]
  have e3 : ∀ a : M, φ (AddMonoidAlgebra.of' R M a) * φ (AddMonoidAlgebra.of' R M (-a)) = 1 := by
    intro a
    rw [← map_mul]
    have : AddMonoidAlgebra.of' R M a * AddMonoidAlgebra.of' R M (-a) = 1 := by
      simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one,
        add_neg_cancel]
      rfl
    rw [this, map_one]
  rw [e1, e2, map_mul, map_mul, Derivation.leibniz]
  simp only [smul_add, smul_smul]
  rw [add_comm]
  congr 1
  · rw [show φ (AddMonoidAlgebra.of' R M (-m)) * φ (AddMonoidAlgebra.of' R M (-m')) *
        φ (AddMonoidAlgebra.of' R M m') = φ (AddMonoidAlgebra.of' R M (-m)) by
      rw [mul_right_comm, mul_assoc, e3 m', mul_one]]
  · rw [show φ (AddMonoidAlgebra.of' R M (-m)) * φ (AddMonoidAlgebra.of' R M (-m')) *
        φ (AddMonoidAlgebra.of' R M m) = φ (AddMonoidAlgebra.of' R M (-m')) by
      rw [mul_comm (φ (AddMonoidAlgebra.of' R M (-m))), mul_assoc, mul_comm
        (φ (AddMonoidAlgebra.of' R M (-m))), e3 m, mul_one]]

/-- For two `ℤ`-bases `b`, `b'` of `M`, `logForm R K ⇑b'` equals `logForm R K ⇑b` or its
negative. -/
@[mmp "lem_tsr_log_form_basis_change"]
public theorem logForm_basis_eq_or_eq_neg (R K : Type*) [CommRing R] [CommRing K] [Algebra R K]
    [Algebra (AddMonoidAlgebra R M) K] {n : ℕ} (b b' : Module.Basis (Fin n) ℤ M) :
    logForm R K ⇑b' = logForm R K ⇑b ∨ logForm R K ⇑b' = -logForm R K ⇑b := by
  let ω : M →+ Ω[K⁄R] := AddMonoidHom.mk' (logDiff R K) (logDiff_add R K)
  have hlog : ∀ m : Fin n → M, logForm R K m =
      exteriorPower.ιMulti K n (fun i => ω (m i)) := fun m => rfl
  let c : Matrix (Fin n) (Fin n) K :=
    (Int.castRingHom K).mapMatrix (b.toMatrix b').transpose
  have hω : ∀ j, ω (b' j) = ∑ i, c j i • ω (b i) := by
    intro j
    conv_lhs => rw [← b.sum_repr (b' j)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [c, Module.Basis.toMatrix_apply, Int.cast_smul_eq_zsmul]
  have key : logForm R K ⇑b' = c.det • logForm R K ⇑b := by
    rw [hlog, hlog, show (fun j => ω (b' j)) = fun j => ∑ i, c j i • ω (b i) from funext hω]
    exact alt_map_sum_smul (exteriorPower.ιMulti K n) (fun i => ω (b i)) c
  have hdet : c.det = ((b.det b' : ℤ) : K) := by
    rw [Module.Basis.det_apply]
    simp only [c]
    rw [← RingHom.map_det, Matrix.det_transpose]
    rfl
  rw [key, hdet]
  rcases Int.isUnit_iff.1 (b.isUnit_det b') with h | h
  · left; simp [h]
  · right; simp [h]

end MMP

end
