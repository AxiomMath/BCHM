module
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.Analysis.Convex.Polyhedron.RationalAffineExtension
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAdjointQCartier
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant

/-!
# The intersection number `(K + Γ) · C` is a rational affine function of `Γ`

Let `Y` be a normal variety over a field `k`, `K` a divisor on `Y`, `𝒬` a finite set of prime
divisors of `Y` and `W` a rational affine subspace of the `ℝ`-divisors supported on `𝒬` such that
`K + Γ` is `ℝ`-Cartier for every `Γ ∈ W`. For `Γ ∈ W` and `P ∈ 𝒬` write `Γ_P` for the coefficient
of `P` in `Γ`. For a proper curve `C ⊆ Y` there are `c₀ ∈ ℚ` and `c_P ∈ ℚ` (`P ∈ 𝒬`) with
`(K + Γ) · C = c₀ + ∑_{P ∈ 𝒬} c_P Γ_P` for every `Γ ∈ W`.

The map `Γ ↦ (K + Γ) · C` respects affine combinations on `W`, because the intersection number is
independent of the presentation of an `ℝ`-Cartier divisor by Cartier divisors; and it takes
rational values at the rational points of `W`, because `K + Γ` is then `ℚ`-Cartier and the
intersection number of a Cartier divisor with `C` is an integer. A function on a rational affine
subspace that respects affine combinations and takes rational values at rational points is the
restriction of a rational affine function.

## Main results

* `IsRationalAffineSubspace.exists_rat_eq_add_sum_coeff_of_isRIntersectionNumber`: the map
  `Γ ↦ (K + Γ) · C` is rational affine on `W`.

## Implementation notes

In [BCHM] `Y` is a normal projective variety over `ℂ` and `K = K_Y` is a canonical divisor.
Projectivity only serves to make `C` proper, which is part of `Mori.ProperCurve`, and canonicity of
`K` is never used; so `Y` is a locally noetherian normal scheme over an arbitrary field and `K` is
any divisor. [BCHM] assumes `W` nonempty; a rational affine subspace in the sense of
`Mori.RDivisor.IsRationalAffineSubspace` is nonempty by definition, so this hypothesis is omitted.
The intersection number `(K + Γ) · C` is the relation `Flips.IsRIntersectionNumber`, which depends
on a presentation `K + Γ = ∑ r_j L_j`; the conclusion holds for every presentation, and
presentations exist by the `ℝ`-Cartier hypothesis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.11
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor.IsRationalAffineSubspace

open MMP.Flips

section Helpers

variable {k : Type u} [Field k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [QuasiCompact sY]
  [IsLocallyNoetherian Y] [IsNormal Y]

/-- An `ℝ`-Cartier divisor has an intersection number with a proper curve. -/
private theorem exists_isRIntersectionNumber_of_isCartierCombination (C : ProperCurve sY)
    {D : RDivisor Y} (h : IsCartierCombination D) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y) (x : ℝ),
      IsRIntersectionNumber k sY D r L C x := by
  obtain ⟨m, r, L, hL, hD⟩ := h
  choose d hd using fun j => exists_isCartierIntersectionNumber (k := k) C (L j) (hL j)
  exact ⟨m, r, L, ∑ j, r j * d j, hL, d, hD, hd, rfl⟩

/-- Intersection numbers respect finite linear combinations. -/
private theorem exists_isRIntersectionNumber_sum (C : ProperCurve sY) :
    ∀ (n : ℕ) (D : Fin n → RDivisor Y) (a x : Fin n → ℝ),
      (∀ j, ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y),
        IsRIntersectionNumber k sY (D j) r L C (x j)) →
      ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y),
        IsRIntersectionNumber k sY (∑ j, a j • D j) r L C (∑ j, a j * x j) := by
  intro n
  induction n with
  | zero =>
    intro D a x _
    refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  | succ n ih =>
    intro D a x h
    obtain ⟨m, r, L, h0⟩ := h 0
    obtain ⟨m', r', L', h'⟩ := ih (fun j => D j.succ) (fun j => a j.succ) (fun j => x j.succ)
      (fun j => h j.succ)
    have := (IsRIntersectionNumber.eq_and_linear k sY C).2 (D 0) _ r L r' L' _ _ (a 0) 1 h0 h'
    simp only [one_smul, one_mul] at this
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact ⟨_, _, _, this⟩

/-- If `K + E` is `ℝ`-Cartier for a `ℚ`-divisor `E`, its intersection numbers are rational. -/
private theorem exists_rat_eq_of_isRIntersectionNumber (C : ProperCurve sY) (K : Divisor Y)
    (E : QDivisor Y) (h : IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor E))
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor Y} {x : ℝ}
    (hx : IsRIntersectionNumber k sY (Divisor.toRDivisor K + QDivisor.toRDivisor E) r L C x) :
    ∃ q : ℚ, x = q := by
  obtain ⟨n, hn, M, hMD, hMc⟩ := QDivisor.isQCartier_toQDivisor_add_of_isCartierCombination K E h
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hD : Divisor.toRDivisor K + QDivisor.toRDivisor E = (n : ℝ)⁻¹ • Divisor.toRDivisor M := by
    rw [← QDivisor.toRDivisor_toQDivisor M, hMD, map_zsmul, map_add,
      QDivisor.toRDivisor_toQDivisor, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
      inv_mul_cancel₀ hn', one_smul]
  obtain ⟨d, hd⟩ := exists_isCartierIntersectionNumber (k := k) C M hMc
  have h1 : IsRIntersectionNumber k sY (Divisor.toRDivisor K + QDivisor.toRDivisor E)
      (fun _ : Fin 1 => (n : ℝ)⁻¹) (fun _ => M) C ((n : ℝ)⁻¹ * d) :=
    ⟨fun _ => hMc, fun _ => d, by simpa using hD, fun _ => hd, by simp⟩
  have := (IsRIntersectionNumber.eq_and_linear k sY C).1 _ _ _ _ _ _ _ hx h1
  exact ⟨(n : ℚ)⁻¹ * d, by rw [this]; push_cast; rfl⟩

end Helpers

/-- **Intersection numbers of adjoint divisors are rational affine.** Let `Y` be a normal variety
over `k`, `K` a divisor on `Y`, `𝒬` a finite set of prime divisors and `W` a rational affine
subspace of the `ℝ`-divisors supported on `𝒬` with `K + Γ` `ℝ`-Cartier for all `Γ ∈ W`. For a
proper curve `C ⊆ Y` there are rationals `c₀`, `c_P` with `(K + Γ) · C = c₀ + ∑_{P ∈ 𝒬} c_P Γ_P`
for every `Γ ∈ W`, the intersection number being computed with any presentation of `K + Γ`. -/
@[mmp "lem_bcv_poly_intersection_affine"]
public theorem exists_rat_eq_add_sum_coeff_of_isRIntersectionNumber {k : Type u} [Field k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [QuasiCompact sY] [IsLocallyNoetherian Y]
    [IsNormal Y] (K : Divisor Y) (𝒬 : Finset (PrimeDivisor Y)) {W : Set (RDivisor Y)}
    (hW : IsRationalAffineSubspace W) (hW𝒬 : ∀ Γ ∈ W, ∀ P, Γ.coeff P ≠ 0 → P ∈ 𝒬)
    (hWcart : ∀ Γ ∈ W, IsCartierCombination (Divisor.toRDivisor K + Γ)) (C : ProperCurve sY) :
    ∃ (c₀ : ℚ) (c : PrimeDivisor Y → ℚ), ∀ Γ ∈ W, ∀ (m : ℕ) (r : Fin m → ℝ)
      (L : Fin m → Divisor Y) (x : ℝ),
      IsRIntersectionNumber k sY (Divisor.toRDivisor K + Γ) r L C x →
        x = c₀ + ∑ P ∈ 𝒬, (c P : ℝ) * Γ.coeff P := by
  classical
  obtain ⟨p, D₀, D, hWeq⟩ := hW
  obtain ⟨coords, hcoords⟩ : ∃ coords : RDivisor Y → (𝒬 → ℝ), ∀ Γ P, coords Γ P = Γ.coeff P :=
    ⟨fun Γ P => Γ.coeff P, fun _ _ => rfl⟩
  have hcoords_inj : Set.InjOn coords W := by
    intro Γ₁ h₁ Γ₂ h₂ h
    refine Finsupp.ext fun P => ?_
    by_cases hP : P ∈ 𝒬
    · have := congrFun h ⟨P, hP⟩
      rwa [hcoords, hcoords] at this
    · exact (not_not.1 (mt (hW𝒬 Γ₁ h₁ P) hP)).trans (not_not.1 (mt (hW𝒬 Γ₂ h₂ P) hP)).symm
  have hcoords_lin : ∀ (n : ℕ) (a : Fin n → ℝ) (Γ : Fin n → RDivisor Y),
      coords (∑ j, a j • Γ j) = ∑ j, a j • coords (Γ j) := by
    intro n a Γ
    funext P
    simp [hcoords, DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply]
  have hex' : ∀ Γ, ∃ x : ℝ, Γ ∈ W → ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y),
      IsRIntersectionNumber k sY (Divisor.toRDivisor K + Γ) r L C x := by
    intro Γ
    by_cases h : Γ ∈ W
    · obtain ⟨m, r, L, x, hx⟩ :=
        exists_isRIntersectionNumber_of_isCartierCombination sY C (hWcart Γ h)
      exact ⟨x, fun _ => ⟨m, r, L, hx⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose ℓ₀ hℓ₀ using hex'
  have huniq : ∀ Γ ∈ W, ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y) (x : ℝ),
      IsRIntersectionNumber k sY (Divisor.toRDivisor K + Γ) r L C x → x = ℓ₀ Γ := by
    intro Γ hΓ m r L x hx
    obtain ⟨m', r', L', h'⟩ := hℓ₀ Γ hΓ
    exact (IsRIntersectionNumber.eq_and_linear k sY C).1 _ r L r' L' _ _ hx h'
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : (𝒬 → ℝ) → ℝ, ∀ y, ℓ y = ℓ₀ (Function.invFunOn coords W y) :=
    ⟨fun y => ℓ₀ (Function.invFunOn coords W y), fun _ => rfl⟩
  have hℓ_coords : ∀ Γ ∈ W, ℓ (coords Γ) = ℓ₀ Γ := by
    intro Γ hΓ
    rw [hℓdef, hcoords_inj.leftInvOn_invFunOn hΓ]
  have hW' : MMP.BCHM.IsRationalAffineSubspace (coords '' W) := by
    refine ⟨p, fun P => D₀.coeff P, fun i P => (D i).coeff P, ?_⟩
    rw [hWeq, ← Set.range_comp]
    congr 1
    funext t P
    simp [hcoords, Finsupp.finset_sum_apply, DivisorWithCoeffs.coeff]
    rfl
  obtain ⟨c, c₀, hc⟩ := MMP.BCHM.IsRationalAffineSubspace.exists_rat_eq_dotProduct_add hW' ℓ
    (by
      intro n x a hx ha
      choose Γ hΓW hΓx using hx
      have ht : ∀ j, ∃ t : Fin p → ℝ, QDivisor.toRDivisor D₀ +
          ∑ i, t i • QDivisor.toRDivisor (D i) = Γ j := fun j => by
        have := hΓW j
        rw [hWeq] at this
        exact this
      choose t ht using ht
      obtain ⟨Γ', hΓ'⟩ : ∃ Γ' : RDivisor Y, Γ' = ∑ j, a j • Γ j := ⟨_, rfl⟩
      have hΓ'W : Γ' ∈ W := by
        rw [hWeq]
        refine ⟨fun i => ∑ j, a j * t j i, ?_⟩
        have : ∑ j, a j • Γ j = ∑ j, a j •
            (QDivisor.toRDivisor D₀ + ∑ i, t j i • QDivisor.toRDivisor (D i)) :=
          Finset.sum_congr rfl fun j _ => by rw [ht j]
        rw [hΓ', this]
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ha, one_smul,
          Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
      have hcΓ' : coords Γ' = ∑ j, a j • x j := by
        rw [hΓ', hcoords_lin]
        exact Finset.sum_congr rfl fun j _ => by rw [hΓx j]
      have hlin : ℓ₀ Γ' = ∑ j, a j * ℓ₀ (Γ j) := by
        obtain ⟨m, r, L, h⟩ := exists_isRIntersectionNumber_sum sY C n
          (fun j => Divisor.toRDivisor K + Γ j) a (fun j => ℓ₀ (Γ j))
          (fun j => hℓ₀ _ (hΓW j))
        have hD : Divisor.toRDivisor K + Γ' = ∑ j, a j • (Divisor.toRDivisor K + Γ j) := by
          rw [hΓ']
          simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ha, one_smul]
        rw [← hD] at h
        exact (huniq Γ' hΓ'W _ _ _ _ h).symm
      rw [← hcΓ', hℓ_coords Γ' hΓ'W, hlin]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hΓx j, hℓ_coords _ (hΓW j)])
    (by
      intro q hq
      obtain ⟨Γ, hΓ, hΓq⟩ := hq
      obtain ⟨E, hE⟩ : ∃ E : QDivisor Y, ∀ P, E P = if h : P ∈ 𝒬 then q ⟨P, h⟩ else 0 :=
        ⟨Finsupp.onFinset 𝒬 (fun P => if h : P ∈ 𝒬 then q ⟨P, h⟩ else 0)
          (by intro P hP; by_contra h; simp [h] at hP), fun _ => rfl⟩
      have hEΓ : QDivisor.toRDivisor E = Γ := by
        refine Finsupp.ext fun P => ?_
        show (E.coeff P : ℝ) = Γ.coeff P
        by_cases hP : P ∈ 𝒬
        · have h1 : Γ.coeff P = (q ⟨P, hP⟩ : ℝ) := by
            have := congrFun hΓq ⟨P, hP⟩
            rwa [hcoords] at this
          rw [h1]
          show ((E P : ℚ) : ℝ) = _
          rw [hE, dif_pos hP]
        · rw [DivisorWithCoeffs.coeff_apply, hE, dif_neg hP]
          exact (not_not.1 (mt (hW𝒬 Γ hΓ P) hP)).symm ▸ by simp
      obtain ⟨m, r, L, h⟩ := hℓ₀ Γ hΓ
      have hcart := hWcart Γ hΓ
      rw [← hEΓ] at h hcart
      obtain ⟨q', hq'⟩ := exists_rat_eq_of_isRIntersectionNumber sY C K E hcart h
      exact ⟨q', by rw [← hΓq, hℓ_coords Γ hΓ, ← hEΓ, hq']⟩)
  refine ⟨c₀, fun P => if h : P ∈ 𝒬 then c ⟨P, h⟩ else 0, ?_⟩
  intro Γ hΓ m r L x hx
  rw [huniq Γ hΓ m r L x hx, ← hℓ_coords Γ hΓ, hc _ ⟨Γ, hΓ, rfl⟩, add_comm]
  congr 1
  rw [← Finset.sum_coe_sort 𝒬]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp [dotProduct, hcoords, P.2]

end MMP.Mori.RDivisor.IsRationalAffineSubspace
