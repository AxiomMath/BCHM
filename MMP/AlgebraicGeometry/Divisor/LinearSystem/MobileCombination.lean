module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.MobileOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RealOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.IntegralOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RationalConfiguration
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafTensor
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.ProjectiveBundle.VectorBundles

/-!
# Effective `ℝ`-divisors with trivial meet are combinations of mobile divisors

Let `π : X ⟶ U` be a morphism of schemes with `X` normal, and let `D₀, …, D_N ≥ 0` be
`ℝ`-divisors on `X` that are pairwise `ℝ`-linearly equivalent over `U`, `D_j ∼_{ℝ,U} D₀`, and
whose meet (coefficientwise minimum) `D₀ ∧ ⋯ ∧ D_N` is `0`. Then some positive real combination
`∑ₖ λₖ Mₖ` of effective integral divisors `Mₖ` that are mobile over `U` lies in the real linear
system `|D₀/U|_ℝ`.

## Main results

* `Mori.RDivisor.exists_isMobileOver_sum_smul_mem_realLinearSystemOver`: effective
  `ℝ`-divisors `D₀, …, D_N`, pairwise `ℝ`-linearly equivalent over `U` and with meet `0`, admit a
  positive real combination of effective divisors mobile over `U` in `|D₀/U|_ℝ`.

## Implementation notes

The family `D₀, …, D_N` is a function `Fin (N + 1) → RDivisor X`, and its meet is
`Finset.univ.inf' Finset.univ_nonempty D` in the coefficientwise lattice order on `ℝ`-divisors.
The mobile divisors `M₁, …, M_r` are indexed by `Fin r`. The scheme `X` is locally Noetherian,
quasi-compact and normal, and `U` is an arbitrary scheme; neither projectivity of `π` nor a base
field is assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.5.6][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

variable {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

section Closure

open MonoidalCategory

/-- A divisor that is Cartier with `𝒪_X(L) ≅ π^* 𝒩` for an invertible `𝒪_U`-module `𝒩`. -/
private def IsPullbackCartier (π : X ⟶ U) (L : Divisor X) : Prop :=
  L.IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
    Nonempty (L.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)

private lemma isPullbackCartier_zero (π : X ⟶ U) : IsPullbackCartier π 0 :=
  ⟨Divisor.isCartier_zero, U.unitModule, Stacks.Ample.isInvertibleModule_unit U,
    ⟨Divisor.divisorialSheafZeroIso ≪≫ (Scheme.Modules.pullbackUnitIso π).symm⟩⟩

private lemma isPullbackCartier_add {π : X ⟶ U} {L L' : Divisor X}
    (h : IsPullbackCartier π L) (h' : IsPullbackCartier π L') :
    IsPullbackCartier π (L + L') := by
  obtain ⟨hc, N, hN, ⟨e⟩⟩ := h
  obtain ⟨hc', N', hN', ⟨e'⟩⟩ := h'
  haveI := hN
  haveI := hN'
  refine ⟨hc.add hc', Stacks.RelativeVeryAmple.tensorModules U N N',
    Stacks.AmplePullbackPart1.isInvertibleModule_tensorModules U N N', ⟨?_⟩⟩
  exact (hc.divisorialSheafTensorIso hc').symm ≪≫ tensorIso e e' ≪≫
    (Stacks.RelativeVeryAmple.pullbackTensorModulesIso π N N').symm

private lemma isPullbackCartier_neg {π : X ⟶ U} {L : Divisor X}
    (h : IsPullbackCartier π L) : IsPullbackCartier π (-L) := by
  obtain ⟨hc, N, hN, ⟨e⟩⟩ := h
  haveI := hN
  have hc' : (-L).IsCartier := hc.neg
  haveI := hc.isInvertibleModule_divisorialSheaf
  haveI := hc'.isInvertibleModule_divisorialSheaf
  haveI := Stacks.Ample.isInvertibleModule_tensorPowModule U N (-1)
  refine ⟨hc', Stacks.Ample.tensorPowModule U N (-1), inferInstance, ⟨?_⟩⟩
  have i1 : Stacks.RelativeVeryAmple.tensorModules U N (Stacks.Ample.tensorPowModule U N (-1)) ≅
      𝟙_ U.Modules :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso U (Stacks.Ample.tensorPowModuleOneIso U N).symm
      (Iso.refl _) ≪≫ Stacks.Ample.tensorPowModuleAddIso U N 1 (-1) ≪≫
      Stacks.RelativeVeryAmple.tensorPowModuleCongr U N (by norm_num) ≪≫
      Stacks.Ample.tensorPowModuleZeroIso U N
  have i2 : (Scheme.Modules.pullback π).obj N ⊗
      (Scheme.Modules.pullback π).obj (Stacks.Ample.tensorPowModule U N (-1)) ≅
      𝟙_ X.Modules :=
    (Stacks.RelativeVeryAmple.pullbackTensorModulesIso π N _).symm ≪≫
      (Scheme.Modules.pullback π).mapIso i1 ≪≫ Scheme.Modules.pullbackUnitIso π
  have i3 : (-L).divisorialSheaf ⊗ L.divisorialSheaf ≅ 𝟙_ X.Modules :=
    hc'.divisorialSheafTensorIso hc ≪≫
      eqToIso (congrArg Divisor.divisorialSheaf (neg_add_cancel L)) ≪≫
      Divisor.divisorialSheafZeroIso
  exact (ρ_ _).symm ≪≫ whiskerLeftIso _ i2.symm ≪≫
    whiskerLeftIso _ (tensorIso e.symm (Iso.refl _)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso i3 _ ≪≫ λ_ _

private lemma isPullbackCartier_zsmul {π : X ⟶ U} {L : Divisor X}
    (h : IsPullbackCartier π L) (n : ℤ) : IsPullbackCartier π (n • L) := by
  induction n using Int.induction_on with
  | zero => simpa using isPullbackCartier_zero π
  | succ n ih =>
    rw [add_smul, one_smul]
    exact isPullbackCartier_add ih h
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg]
    exact isPullbackCartier_add ih (isPullbackCartier_neg h)

private lemma isPullbackCartier_sum {π : X ⟶ U} {ι : Type*} (s : Finset ι) (L : ι → Divisor X)
    (z : ι → ℤ) (h : ∀ i, IsPullbackCartier π (L i)) :
    IsPullbackCartier π (∑ i ∈ s, z i • L i) :=
  Finset.sum_induction _ (IsPullbackCartier π) (fun _ _ => isPullbackCartier_add)
    (isPullbackCartier_zero π) fun i _ => isPullbackCartier_zsmul (h i) _

end Closure

section Arithmetic

private lemma exists_principalDivisor_eq_sum {ι : Type*} [Fintype ι] (n : ι → ℤ)
    (φ : ι → (RationalFunctions X)ˣ) :
    ∃ ψ : (RationalFunctions X)ˣ, principalDivisor ψ = ∑ i, n i • principalDivisor (φ i) := by
  refine ⟨Additive.toMul (∑ i, n i • Additive.ofMul (φ i)), ?_⟩
  rw [← principalDivisorHom_apply, map_sum]
  simp [map_zsmul, principalDivisorHom_apply]

private lemma exists_pos_nat_mul_int {ι : Type*} (s : Finset ι) (q : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i ∈ s, ∃ z : ℤ, (m : ℚ) * q i = z := by
  refine ⟨∏ i ∈ s, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i hi => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) hi
  refine ⟨c * (q i).num, ?_⟩
  have h := Rat.mul_den_eq_num (q i)
  rw [hc]
  push_cast
  linear_combination (c : ℚ) * h

private lemma exists_divisor_of_int {Q : QDivisor X} {m : ℕ}
    (h : ∀ P ∈ Q.support, ∃ z : ℤ, (m : ℚ) * Q P = z) :
    ∃ M : Divisor X, ∀ P, ((M P : ℤ) : ℚ) = m * Q P := by
  refine ⟨Finsupp.mapRange (fun q : ℚ => ⌊(m : ℚ) * q⌋) (by simp) Q, fun P => ?_⟩
  rw [Finsupp.mapRange_apply]
  by_cases hP : P ∈ Q.support
  · obtain ⟨z, hz⟩ := h P hP
    rw [hz, Int.floor_intCast]
  · rw [Finsupp.notMem_support_iff.1 hP]
    simp

private lemma exists_approx {α β : Type} [Fintype α] [Fintype β] {N : ℕ}
    (φ : α → (RationalFunctions X)ˣ) (L : β → Divisor X) (G : Fin (N + 1) → RDivisor X)
    (r : α → Fin N → ℝ) (s : β → Fin N → ℝ)
    (hG : ∀ j : Fin N, G j.succ - G 0 =
      ∑ a, r a j • Divisor.toRDivisor (principalDivisor (φ a)) +
        ∑ b, s b j • Divisor.toRDivisor (L b)) :
    ∃ (C : Fin (N + 1) → QDivisor X) (x : α → Fin N → ℚ) (y : β → Fin N → ℚ),
      (∀ j P, SignType.sign (C j P) = SignType.sign (G j P)) ∧
      ∀ (j : Fin N) (P : PrimeDivisor X), C j.succ P - C 0 P =
        ∑ a, x a j * ((principalDivisor (φ a) P : ℤ) : ℚ) + ∑ b, y b j * ((L b P : ℤ) : ℚ) := by
  classical
  let eα := Fintype.equivFin α
  let eβ := Fintype.equivFin β
  obtain ⟨C, x, y, -, h2, h3⟩ := exists_qDivisor_approx_of_sub_eq_sum
    (fun i => φ (eα.symm i)) (fun l => L (eβ.symm l)) G (fun i j => r (eα.symm i) j)
    (fun l j => s (eβ.symm l) j) (by
      intro j
      rw [hG j]
      congr 1
      · exact (Equiv.sum_comp eα.symm
          (fun a => r a j • Divisor.toRDivisor (principalDivisor (φ a)))).symm
      · exact (Equiv.sum_comp eβ.symm (fun b => s b j • Divisor.toRDivisor (L b))).symm)
    ∅ (by simp) (ε := 1) one_pos
  refine ⟨C, fun a j => x (eα a) j, fun b j => y (eβ b) j, fun j P => (h2 j).2 P, ?_⟩
  intro j P
  have := congrArg (fun D : QDivisor X => D P) (h3 j)
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add, Finsupp.finset_sum_apply,
    Finsupp.smul_apply, Pi.add_apply, smul_eq_mul] at this
  rw [this]
  congr 1
  · rw [← Equiv.sum_comp eα.symm]
    simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom]
  · rw [← Equiv.sum_comp eβ.symm]
    simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom]

/-- The rational approximation of a configuration, cleared of denominators: `ℝ`-divisors `C j`
with the same zero pattern as `G j`, integral divisors `M j = m C j` all lying in `|M 0 / U|`, and
the relations among the `C j` expressed by real coefficients. -/
private lemma exists_integral_config {α β : Type} [Fintype α] [Fintype β] {N : ℕ} (π : X ⟶ U)
    (φ : α → (RationalFunctions X)ˣ) (L : β → Divisor X) (hL : ∀ b, IsPullbackCartier π (L b))
    (G : Fin (N + 1) → RDivisor X) (hG0 : ∀ j, 0 ≤ G j)
    (r : α → Fin N → ℝ) (s : β → Fin N → ℝ)
    (hG : ∀ j : Fin N, G j.succ - G 0 =
      ∑ a, r a j • Divisor.toRDivisor (principalDivisor (φ a)) +
        ∑ b, s b j • Divisor.toRDivisor (L b)) :
    ∃ (m : ℕ) (C : Fin (N + 1) → RDivisor X) (M : Fin (N + 1) → Divisor X)
      (x : α → Fin N → ℝ) (y : β → Fin N → ℝ),
      0 < m ∧ (∀ j P, 0 ≤ C j P) ∧ (∀ j P, C j P = 0 ↔ G j P = 0) ∧
      (∀ j, Divisor.toRDivisor (M j) = (m : ℝ) • C j) ∧
      (∀ j : Fin N, C j.succ - C 0 =
        ∑ a, x a j • Divisor.toRDivisor (principalDivisor (φ a)) +
          ∑ b, y b j • Divisor.toRDivisor (L b)) ∧
      (∀ j, M j ∈ (M 0).linearSystemOver π) ∧ ∀ j, 0 ≤ M j := by
  classical
  obtain ⟨C0, x0, y0, hsign, hrel⟩ := exists_approx φ L G r s hG
  obtain ⟨m1, hm1, h1⟩ := exists_pos_nat_mul_int
    (Finset.univ.biUnion fun j => (C0 j).support.image (Prod.mk j))
    (fun p : Fin (N + 1) × PrimeDivisor X => C0 p.1 p.2)
  obtain ⟨m2, hm2, h2⟩ := exists_pos_nat_mul_int (Finset.univ : Finset (α × Fin N))
    (fun p => x0 p.1 p.2)
  obtain ⟨m3, hm3, h3⟩ := exists_pos_nat_mul_int (Finset.univ : Finset (β × Fin N))
    (fun p => y0 p.1 p.2)
  set m : ℕ := m1 * m2 * m3 with hm
  have hmpos : 0 < m := Nat.mul_pos (Nat.mul_pos hm1 hm2) hm3
  have hC : ∀ j, ∀ P ∈ (C0 j).support, ∃ z : ℤ, (m : ℚ) * C0 j P = z := by
    intro j P hP
    obtain ⟨z, hz⟩ := h1 (j, P) (Finset.mem_biUnion.2
      ⟨j, Finset.mem_univ _, Finset.mem_image.2 ⟨P, hP, rfl⟩⟩)
    exact ⟨(m2 * m3 : ℤ) * z, by rw [hm]; push_cast; linear_combination (m2 * m3 : ℚ) * hz⟩
  have hx : ∀ (a : α) (j : Fin N), ∃ z : ℤ, (m : ℚ) * x0 a j = z := by
    intro a j
    obtain ⟨z, hz⟩ := h2 (a, j) (Finset.mem_univ _)
    exact ⟨(m1 * m3 : ℤ) * z, by rw [hm]; push_cast; linear_combination (m1 * m3 : ℚ) * hz⟩
  have hy : ∀ (b : β) (j : Fin N), ∃ z : ℤ, (m : ℚ) * y0 b j = z := by
    intro b j
    obtain ⟨z, hz⟩ := h3 (b, j) (Finset.mem_univ _)
    exact ⟨(m1 * m2 : ℤ) * z, by rw [hm]; push_cast; linear_combination (m1 * m2 : ℚ) * hz⟩
  choose M hM using fun j => exists_divisor_of_int (hC j)
  choose zx hzx using hx
  choose zy hzy using hy
  have hCnn : ∀ j P, 0 ≤ C0 j P := by
    intro j P
    have h := hsign j P
    have : 0 ≤ SignType.sign (G j P) := sign_nonneg_iff.2 (hG0 j P)
    rw [← h] at this
    exact sign_nonneg_iff.1 this
  have hC0 : ∀ j P, C0 j P = 0 ↔ G j P = 0 := by
    intro j P
    rw [← sign_eq_zero_iff, hsign j P, sign_eq_zero_iff]
  have hMnn : ∀ j, 0 ≤ M j := by
    intro j P
    have h := hM j P
    have : (0 : ℚ) ≤ ((M j P : ℤ) : ℚ) := by rw [h]; exact mul_nonneg (by positivity) (hCnn j P)
    exact_mod_cast this
  refine ⟨m, fun j => QDivisor.toRDivisor (C0 j), M, fun a j => ((x0 a j : ℚ) : ℝ),
    fun b j => ((y0 b j : ℚ) : ℝ), hmpos, fun j P => ?_, fun j P => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, hMnn⟩
  · show (0 : ℝ) ≤ ((C0 j P : ℚ) : ℝ)
    exact_mod_cast hCnn j P
  · have : ((C0 j P : ℚ) : ℝ) = 0 ↔ C0 j P = 0 := by norm_cast
    exact (show (QDivisor.toRDivisor (C0 j)) P = ((C0 j P : ℚ) : ℝ) from rfl) ▸
      this.trans (hC0 j P)
  · refine Finsupp.ext fun P => ?_
    have h := hM j P
    show ((M j P : ℤ) : ℝ) = (m : ℝ) * ((C0 j P : ℚ) : ℝ)
    exact_mod_cast h
  · refine Finsupp.ext fun P => ?_
    have h := hrel j P
    have h' : ((C0 j.succ P : ℚ) : ℝ) - (C0 0 P : ℚ) = ∑ a, ((x0 a j : ℚ) : ℝ) *
        ((principalDivisor (φ a) P : ℤ) : ℝ) + ∑ b, ((y0 b j : ℚ) : ℝ) * ((L b P : ℤ) : ℝ) := by
      exact_mod_cast h
    simpa [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom, QDivisor.toRDivisor,
      Finsupp.finset_sum_apply] using h'
  · refine Fin.cases ?_ (fun j => ?_) j
    · exact ⟨hMnn 0, 1, 0, isPullbackCartier_zero π, by simp [principalDivisor_one]⟩
    · obtain ⟨ψ, hψ⟩ := exists_principalDivisor_eq_sum (fun a => zx a j) φ
      refine ⟨hMnn _, ψ, ∑ b, zy b j • L b, isPullbackCartier_sum _ L _ hL, ?_⟩
      refine Finsupp.ext fun P => ?_
      rw [hψ]
      apply Int.cast_injective (α := ℚ)
      have h := hrel j P
      have e1 := hM j.succ P
      have e0 := hM 0 P
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add, Finsupp.finset_sum_apply,
        Finsupp.smul_apply, Pi.add_apply, smul_eq_mul]
      push_cast
      rw [e1, e0]
      simp only [← hzx, ← hzy]
      rw [← mul_sub, h, mul_add, Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]

private lemma exists_apply_eq_zero_of_inf'_eq_zero {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (D : ι → RDivisor X) (P : PrimeDivisor X) (h : s.inf' hs D = 0) : ∃ j ∈ s, D j P = 0 := by
  have := Finset.inf'_induction (s := s) (f := D) (H := hs)
    (p := fun x : RDivisor X => ∃ j ∈ s, x P = D j P)
    (fun a ha b hb => by
      obtain ⟨j, hj, hja⟩ := ha
      obtain ⟨k, hk, hkb⟩ := hb
      rcases le_total (a P) (b P) with hab | hab
      · exact ⟨j, hj, by rw [Finsupp.inf_apply, inf_eq_left.2 hab, hja]⟩
      · exact ⟨k, hk, by rw [Finsupp.inf_apply, inf_eq_right.2 hab, hkb]⟩)
    (fun j hj => ⟨j, hj, rfl⟩)
  obtain ⟨j, hj, hjP⟩ := this
  refine ⟨j, hj, ?_⟩
  rw [← hjP, h]
  rfl

private lemma rLinearlyEquivalentOver_congr {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [e]; exact hAB⟩

private lemma isMobileOver_of_forall_exists_eq_zero {π : X ⟶ U} {N : ℕ}
    (M : Fin (N + 1) → Divisor X) (hM : ∀ j, M j ∈ (M 0).linearSystemOver π)
    (h : ∀ P, ∃ j, M j P = 0) : (M 0).IsMobileOver π := by
  rintro ⟨P, hP⟩
  obtain ⟨j, hj⟩ := h P
  have := hP (M j) (hM j)
  rw [hj] at this
  exact absurd this (by norm_num)

/-- Subtracting the largest multiple `λ C` of `C` that keeps `D ≥ 0` shrinks a support. -/
private lemma exists_reduction {N : ℕ} (D C : Fin (N + 1) → RDivisor X) (hD : ∀ j, 0 ≤ D j)
    (h0 : D 0 ≠ 0) (hCnn : ∀ j P, 0 ≤ C j P) (hC0 : ∀ j P, C j P = 0 ↔ D j P = 0) :
    ∃ lam : ℝ, 0 < lam ∧ (∀ j, 0 ≤ D j - lam • C j) ∧
      ∑ j, (D j - lam • C j).support.card < ∑ j, (D j).support.card := by
  classical
  have hD' : ∀ j P, 0 ≤ D j P := fun j P => hD j P
  obtain ⟨P0, hP0⟩ : ∃ P, D 0 P ≠ 0 :=
    Classical.byContradiction fun h => h0 (Finsupp.ext fun P => Classical.byContradiction
      fun hP => h ⟨P, hP⟩)
  let T : Finset (Σ _ : Fin (N + 1), PrimeDivisor X) :=
    Finset.univ.sigma fun j => (D j).support
  have hT : T.Nonempty := ⟨⟨0, P0⟩, by simp [T, hP0]⟩
  let f : (Σ _ : Fin (N + 1), PrimeDivisor X) → ℝ := fun p => D p.1 p.2 / C p.1 p.2
  obtain ⟨p0, hp0T, hp0⟩ := Finset.exists_mem_eq_inf' hT f
  have hpos : ∀ p ∈ T, 0 < D p.1 p.2 ∧ 0 < C p.1 p.2 := by
    intro p hp
    have hne : D p.1 p.2 ≠ 0 := by simpa [T] using hp
    exact ⟨lt_of_le_of_ne (hD' _ _) hne.symm,
      lt_of_le_of_ne (hCnn _ _) fun h => hne ((hC0 _ _).1 h.symm)⟩
  set lam : ℝ := T.inf' hT f with hlam
  have hlampos : 0 < lam := by
    rw [hp0]
    obtain ⟨h1, h2⟩ := hpos p0 hp0T
    exact div_pos h1 h2
  have hle : ∀ j P, lam * C j P ≤ D j P := by
    intro j P
    by_cases hP : D j P = 0
    · rw [(hC0 j P).2 hP, hP]; simp
    · have hmem : (⟨j, P⟩ : Σ _ : Fin (N + 1), PrimeDivisor X) ∈ T := by simp [T, hP]
      obtain ⟨h1, h2⟩ := hpos _ hmem
      have := Finset.inf'_le f hmem
      rw [← hlam] at this
      have h3 : lam ≤ D j P / C j P := this
      rwa [le_div_iff₀ h2] at h3
  have hval : D p0.1 p0.2 - lam * C p0.1 p0.2 = 0 := by
    obtain ⟨h1, h2⟩ := hpos p0 hp0T
    rw [hp0]
    show D p0.1 p0.2 - D p0.1 p0.2 / C p0.1 p0.2 * C p0.1 p0.2 = 0
    rw [div_mul_cancel₀ _ h2.ne', sub_self]
  have happ : ∀ j P, (D j - lam • C j) P = D j P - lam * C j P := fun j P => by
    simp
  have hsub : ∀ j, (D j - lam • C j).support ⊆ (D j).support := by
    intro j P hP
    rw [Finsupp.mem_support_iff] at hP ⊢
    intro hDP
    apply hP
    rw [happ, hDP, (hC0 j P).2 hDP]
    simp
  refine ⟨lam, hlampos, fun j P => ?_, ?_⟩
  · rw [happ]
    simpa using hle j P
  · refine Finset.sum_lt_sum (fun j _ => Finset.card_le_card (hsub j)) ⟨p0.1, Finset.mem_univ _, ?_⟩
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hsub p0.1)).2 ⟨p0.2, ?_, ?_⟩)
    · have : D p0.1 p0.2 ≠ 0 := by
        have := hp0T
        simpa [T] using this
      simpa using this
    · rw [Finsupp.mem_support_iff, happ, hval]
      simp

/-- The statement of `exists_isMobileOver_sum_smul_mem_realLinearSystemOver` for a family whose
supports have `n` components in total, with each `D j - D 0` an explicit real combination of
principal divisors and divisors that are pullbacks of invertible sheaves on `U`. -/
private theorem exists_mobile_aux (π : X ⟶ U) {N : ℕ} :
    ∀ (n : ℕ) (D : Fin (N + 1) → RDivisor X), ∑ j, (D j).support.card = n →
      (∀ j, 0 ≤ D j) → Finset.univ.inf' Finset.univ_nonempty D = 0 →
      (∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (φ : α → (RationalFunctions X)ˣ)
        (L : β → Divisor X) (r : α → Fin N → ℝ) (s : β → Fin N → ℝ),
        (∀ b, IsPullbackCartier π (L b)) ∧ ∀ j : Fin N, D j.succ - D 0 =
          ∑ a, r a j • Divisor.toRDivisor (principalDivisor (φ a)) +
            ∑ b, s b j • Divisor.toRDivisor (L b)) →
      ∃ (r : ℕ) (M : Fin r → Divisor X) (c : Fin r → ℝ),
        (∀ k, 0 ≤ M k) ∧ (∀ k, (M k).IsMobileOver π) ∧ (∀ k, 0 < c k) ∧
        ∑ k, c k • Divisor.toRDivisor (M k) ∈ realLinearSystemOver π (D 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D hn hD hmeet ⟨α, β, _, _, φ, L, r, s, hL, hrel⟩
  by_cases h0 : D 0 = 0
  · refine ⟨0, Fin.elim0, Fin.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, ?_⟩
    refine ⟨by simp, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun b => b.elim0, ?_⟩
    simp [h0]
  obtain ⟨m, C, M, x, y, hm, hCnn, hC0, hMC, hCrel, hlin, hMnn⟩ :=
    exists_integral_config π φ L hL D hD r s hrel
  obtain ⟨lam, hlam, hD'nn, hlt⟩ := exists_reduction D C hD h0 hCnn hC0
  have hD0 : ∀ j P, 0 ≤ D j P := fun j P => hD j P
  have hpt : ∀ j P, D j P = 0 → (D j - lam • C j) P = 0 := by
    intro j P h
    simp [h, (hC0 j P).2 h]
  have hmeet' : Finset.univ.inf' Finset.univ_nonempty (fun j => D j - lam • C j) = 0 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ => hD'nn j)
    intro P
    obtain ⟨j, -, hj⟩ := exists_apply_eq_zero_of_inf'_eq_zero _ Finset.univ_nonempty D P hmeet
    have h1 := Finset.inf'_le (fun j => D j - lam • C j) (Finset.mem_univ j)
    have := h1 P
    rw [hpt j P hj] at this
    simpa using this
  have hrel' : ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (φ : α → (RationalFunctions X)ˣ)
        (L : β → Divisor X) (r : α → Fin N → ℝ) (s : β → Fin N → ℝ),
        (∀ b, IsPullbackCartier π (L b)) ∧ ∀ j : Fin N,
          (fun j => D j - lam • C j) j.succ - (fun j => D j - lam • C j) 0 =
          ∑ a, r a j • Divisor.toRDivisor (principalDivisor (φ a)) +
            ∑ b, s b j • Divisor.toRDivisor (L b) := by
    refine ⟨α, β, inferInstance, inferInstance, φ, L, fun a j => r a j - lam * x a j,
      fun b j => s b j - lam * y b j, hL, fun j => ?_⟩
    have e1 := hrel j
    have e2 := hCrel j
    show D j.succ - lam • C j.succ - (D 0 - lam • C 0) = _
    calc D j.succ - lam • C j.succ - (D 0 - lam • C 0)
        = (D j.succ - D 0) - lam • (C j.succ - C 0) := by rw [smul_sub]; abel
      _ = _ := by
        rw [e1, e2]
        simp only [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, smul_add, smul_smul]
        abel
  obtain ⟨r', M', c', hM'nn, hM'mob, hc'pos, hmem⟩ :=
    ih _ (hn ▸ hlt) (fun j => D j - lam • C j) rfl hD'nn hmeet' hrel'
  have hC0nn : 0 ≤ C 0 := fun P => hCnn 0 P
  have hM0 : Divisor.toRDivisor (M 0) = (m : ℝ) • C 0 := hMC 0
  have hA : ((lam / m : ℝ)) • Divisor.toRDivisor (M 0) = lam • C 0 := by
    rw [hM0, smul_smul]
    congr 1
    field_simp
  have hmob : (M 0).IsMobileOver π := by
    refine isMobileOver_of_forall_exists_eq_zero M hlin fun P => ?_
    obtain ⟨j, -, hj⟩ := exists_apply_eq_zero_of_inf'_eq_zero _ Finset.univ_nonempty D P hmeet
    refine ⟨j, ?_⟩
    have h1 : (C j) P = 0 := (hC0 j P).2 hj
    have h2 : ((M j P : ℤ) : ℝ) = (m : ℝ) * C j P := by
      have := congrArg (fun D : RDivisor X => D P) (hMC j)
      exact this
    rw [h1, mul_zero] at h2
    exact_mod_cast h2
  refine ⟨r' + 1, Fin.cons (M 0) M', Fin.cons (lam / m) c', ?_, ?_, ?_, ?_⟩
  · intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using hMnn 0
    · simpa using hM'nn k
  · intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using hmob
    · simpa using hM'mob k
  · intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using div_pos hlam (by exact_mod_cast hm)
    · simpa using hc'pos k
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hA]
    refine ⟨?_, ?_⟩
    · exact add_nonneg (smul_nonneg hlam.le hC0nn) hmem.1
    · refine rLinearlyEquivalentOver_congr hmem.2 ?_
      show lam • C 0 + ∑ k, c' k • Divisor.toRDivisor (M' k) - D 0 =
        ∑ k, c' k • Divisor.toRDivisor (M' k) - (D 0 - lam • C 0)
      abel

end Arithmetic

/-- Let `D₀, …, D_N ≥ 0` be `ℝ`-divisors on `X` with `D_j ∼_{ℝ,U} D₀` for every `j` and with
meet `D₀ ∧ ⋯ ∧ D_N = 0`. Then there are effective integral divisors `M₁, …, M_r`, each mobile
over `U`, and real numbers `λ₁, …, λ_r > 0` with `∑ₖ λₖ Mₖ ∈ |D₀/U|_ℝ`. -/
@[mmp "lem_bpr_one"]
public theorem exists_isMobileOver_sum_smul_mem_realLinearSystemOver (π : X ⟶ U) {N : ℕ}
    (D : Fin (N + 1) → RDivisor X) (hD : ∀ j, 0 ≤ D j)
    (hlin : ∀ j, RLinearlyEquivalentOver π (D j) (D 0))
    (hmeet : Finset.univ.inf' Finset.univ_nonempty D = 0) :
    ∃ (r : ℕ) (M : Fin r → Divisor X) (c : Fin r → ℝ),
      (∀ k, 0 ≤ M k) ∧ (∀ k, (M k).IsMobileOver π) ∧ (∀ k, 0 < c k) ∧
      ∑ k, c k • Divisor.toRDivisor (M k) ∈ realLinearSystemOver π (D 0) := by
  classical
  choose k l r φ s L hL hrel using fun j : Fin N => hlin j.succ
  refine exists_mobile_aux π _ D rfl hD hmeet
    ⟨Σ j, Fin (k j), Σ j, Fin (l j), inferInstance, inferInstance, fun p => φ p.1 p.2,
      fun p => L p.1 p.2, fun p j' => if p.1 = j' then r p.1 p.2 else 0,
      fun p j' => if p.1 = j' then s p.1 p.2 else 0, fun p => hL p.1 p.2, fun j => ?_⟩
  rw [hrel j]
  congr 1
  · rw [Fintype.sum_sigma]
    simp only [ite_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [Fintype.sum_sigma]
    simp only [ite_smul, zero_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]

end RDivisor

end MMP.Mori
