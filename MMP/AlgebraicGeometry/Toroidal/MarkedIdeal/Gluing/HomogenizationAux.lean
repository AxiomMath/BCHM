module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Restriction
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus

/-!
Iterated Leibniz rules, Taylor expansions and finite sums of ideals, used for the gluing lemma for
the homogenized ideal (`MMP/AlgebraicGeometry/Toroidal/MarkedIdeal/Gluing/Homogenization.lean`).
-/

@[expose] public section

namespace MMP.HomogenizedIdealGluing

universe u

open CategoryTheory AlgebraicGeometry
open Finset
open CategoryTheory Opposite
open CategoryTheory Limits






section Algebra

variable {Γ : Type*} [CommRing Γ]

theorem sum_trunc (a b : ℕ → Γ) (H : Ideal Γ) (N : ℕ)
    (hab : ∀ i j, N ≤ i + j → a i * b j ∈ H) :
    (∑ k ∈ range N, ∑ ij ∈ antidiagonal k, a ij.1 * b ij.2) -
      (∑ i ∈ range N, a i) * (∑ j ∈ range N, b j) ∈ H := by
  have e1 : ∑ k ∈ range N, ∑ ij ∈ antidiagonal k, a ij.1 * b ij.2 =
      ∑ i ∈ range N, ∑ j ∈ range (N - i), a i * b j := by
    rw [← Finset.sum_range_diag_flip]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a i * b j) k
  rw [e1, Finset.sum_mul_sum, ← neg_sub, neg_mem_iff, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun i hi => ?_
  have hi' : i < N := Finset.mem_range.1 hi
  have h1 := Finset.sum_range_add_sum_Ico (fun j => a i * b j) (Nat.sub_le N i)
  have h2 : ∑ j ∈ range N, a i * b j - ∑ j ∈ range (N - i), a i * b j =
      ∑ j ∈ Ico (N - i) N, a i * b j := by rw [← h1]; ring
  rw [h2]
  refine Ideal.sum_mem _ fun j hj => hab i j ?_
  have := (Finset.mem_Ico.1 hj).1
  omega

theorem iter_leibniz (δ : Derivation ℤ Γ Γ) (N : ℕ) (x y : Γ) :
    (⇑δ)^[N] (x * y) =
      ∑ ij ∈ antidiagonal N, N.choose ij.1 • ((⇑δ)^[ij.1] x * (⇑δ)^[ij.2] y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum,
      Finset.sum_antidiagonal_choose_succ_nsmul (fun i j => (⇑δ)^[i] x * (⇑δ)^[j] y) N,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    have a1 : δ ((⇑δ)^[ij.1] x) = (⇑δ)^[ij.1 + 1] x := (Function.iterate_succ_apply' _ _ _).symm
    have a2 : δ ((⇑δ)^[ij.2] y) = (⇑δ)^[ij.2 + 1] y := (Function.iterate_succ_apply' _ _ _).symm
    rw [map_nsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, a1, a2, smul_add,
      ← Nat.choose_symm_of_eq_add hij.symm, mul_comm ((⇑δ)^[ij.2] y)]

theorem inv_fact_mul_choose (hf : ∀ k : ℕ, IsUnit (k.factorial : Γ)) (i j : ℕ) :
    Ring.inverse ((i + j).factorial : Γ) * ((i + j).choose i : Γ) =
      Ring.inverse (i.factorial : Γ) * Ring.inverse (j.factorial : Γ) := by
  have hi := Ring.mul_inverse_cancel _ (hf i)
  have hj := Ring.mul_inverse_cancel _ (hf j)
  have hk := Ring.inverse_mul_cancel _ (hf (i + j))
  have hc : (((i + j).choose i : ℕ) : Γ) * (i.factorial : Γ) * (j.factorial : Γ) =
      ((i + j).factorial : Γ) := by
    have := congrArg (Nat.cast : ℕ → Γ) (Nat.add_choose_mul_factorial_mul_factorial i j)
    rw [Nat.choose_symm_add] at *
    push_cast at this ⊢
    exact this
  calc Ring.inverse ((i + j).factorial : Γ) * ((i + j).choose i : Γ)
      = Ring.inverse ((i + j).factorial : Γ) * ((i + j).choose i : Γ) *
          ((i.factorial : Γ) * Ring.inverse (i.factorial : Γ)) *
          ((j.factorial : Γ) * Ring.inverse (j.factorial : Γ)) := by rw [hi, hj]; ring
    _ = Ring.inverse ((i + j).factorial : Γ) *
          (((i + j).choose i : Γ) * (i.factorial : Γ) * (j.factorial : Γ)) *
          Ring.inverse (i.factorial : Γ) * Ring.inverse (j.factorial : Γ) := by ring
    _ = _ := by rw [hc, hk]; ring

theorem taylor_leibniz (hf : ∀ k : ℕ, IsUnit (k.factorial : Γ)) (d : Derivation ℤ Γ Γ)
    (h : Γ) (k : ℕ) (x y : Γ) :
    Ring.inverse (k.factorial : Γ) * (⇑d)^[k] (x * y) * h ^ k =
      ∑ ij ∈ antidiagonal k,
        (Ring.inverse (ij.1.factorial : Γ) * (⇑d)^[ij.1] x * h ^ ij.1) *
        (Ring.inverse (ij.2.factorial : Γ) * (⇑d)^[ij.2] y * h ^ ij.2) := by
  rw [iter_leibniz, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  have := inv_fact_mul_choose hf ij.1 ij.2
  rw [nsmul_eq_mul, ← hij, pow_add]
  calc Ring.inverse ((ij.1 + ij.2).factorial : Γ) *
        (((ij.1 + ij.2).choose ij.1 : Γ) * ((⇑d)^[ij.1] x * (⇑d)^[ij.2] y)) * (h ^ ij.1 * h ^ ij.2)
      = (Ring.inverse ((ij.1 + ij.2).factorial : Γ) * ((ij.1 + ij.2).choose ij.1 : Γ)) *
          ((⇑d)^[ij.1] x * (⇑d)^[ij.2] y) * (h ^ ij.1 * h ^ ij.2) := by ring
    _ = _ := by rw [this]; ring

theorem iter_add (d : Derivation ℤ Γ Γ) (k : ℕ) (x y : Γ) :
    (⇑d)^[k] (x + y) = (⇑d)^[k] x + (⇑d)^[k] y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

theorem iter_zero (d : Derivation ℤ Γ Γ) (k : ℕ) :
    (⇑d)^[k] (0 : Γ) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, map_zero, ih]

theorem le_sum_ideal {ι : Type*} (J : ι → Ideal Γ) (s : Finset ι) [DecidableEq ι] {i : ι}
    (hi : i ∈ s) : J i ≤ ∑ j ∈ s, J j := by
  rw [← Finset.add_sum_erase s J hi]
  exact le_sup_left

theorem sum_ideal_induction {ι : Type*} [DecidableEq ι] (s : Finset ι) (J : ι → Ideal Γ)
    (P : Γ → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hJ : ∀ i ∈ s, ∀ x ∈ J i, P x) : ∀ x ∈ ∑ i ∈ s, J i, P x := by
  induction s using Finset.induction_on with
  | empty => intro x hx; simp at hx; subst hx; exact h0
  | insert a s ha ih =>
    intro x hx
    rw [Finset.sum_insert ha] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    exact hadd _ _ (hJ a (Finset.mem_insert_self _ _) y hy)
      (ih (fun i hi => hJ i (Finset.mem_insert_of_mem hi)) z hz)

theorem iter_mem (d : Derivation ℤ Γ Γ) (A : ℕ → Ideal Γ)
    (hA : ∀ i, ∀ x ∈ A i, d x ∈ A (i + 1)) (k i : ℕ) {x : Γ} (hx : x ∈ A i) :
    (⇑d)^[k] x ∈ A (i + k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hA _ _ ih

/-- The truncated Taylor expansion `∑_{k < N} (k!)⁻¹ ∂ᵏ(g) hᵏ`. -/
noncomputable def tay (d : Derivation ℤ Γ Γ) (h : Γ) (N : ℕ) (g : Γ) : Γ :=
  ∑ k ∈ range N, Ring.inverse (k.factorial : Γ) * (⇑d)^[k] g * h ^ k

theorem tay_add (d : Derivation ℤ Γ Γ) (h : Γ) (N : ℕ) (x y : Γ) :
    tay d h N (x + y) = tay d h N x + tay d h N y := by
  unfold tay
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iter_add]; ring

theorem tay_zero (d : Derivation ℤ Γ Γ) (h : Γ) (N : ℕ) : tay d h N 0 = 0 := by
  unfold tay
  simp [iter_zero]

theorem tay_mul (hf : ∀ k : ℕ, IsUnit (k.factorial : Γ)) (d : Derivation ℤ Γ Γ) (h : Γ)
    (N : ℕ) (x y : Γ) :
    tay d h N (x * y) - tay d h N x * tay d h N y ∈ Ideal.span {h ^ N} := by
  unfold tay
  rw [Finset.sum_congr rfl fun k _ => taylor_leibniz hf d h k x y]
  refine sum_trunc (fun i => Ring.inverse (i.factorial : Γ) * (⇑d)^[i] x * h ^ i)
    (fun j => Ring.inverse (j.factorial : Γ) * (⇑d)^[j] y * h ^ j) _ N ?_
  intro i j hij
  rw [Ideal.mem_span_singleton]
  have hd : h ^ N ∣ h ^ i * h ^ j := by rw [← pow_add]; exact pow_dvd_pow h hij
  have : Ring.inverse (i.factorial : Γ) * (⇑d)^[i] x * h ^ i *
      (Ring.inverse (j.factorial : Γ) * (⇑d)^[j] y * h ^ j) =
      (Ring.inverse (i.factorial : Γ) * (⇑d)^[i] x *
        (Ring.inverse (j.factorial : Γ) * (⇑d)^[j] y)) * (h ^ i * h ^ j) := by ring
  rw [this]
  exact Dvd.dvd.mul_left hd _

theorem tay_mul_mem (d : Derivation ℤ Γ Γ) (h : Γ) (N : ℕ)
    (hf : ∀ k : ℕ, IsUnit (k.factorial : Γ)) (J₁ J₂ L₁ L₂ : Ideal Γ)
    (h₁ : ∀ u ∈ J₁, tay d h N u ∈ L₁) (h₂ : ∀ v ∈ J₂, tay d h N v ∈ L₂) :
    ∀ w ∈ J₁ * J₂, tay d h N w ∈ L₁ * L₂ ⊔ Ideal.span {h ^ N} := by
  intro w hw
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro u hu v hv
    have e := tay_mul hf d h N u v
    have : tay d h N (u * v) = tay d h N u * tay d h N v +
        (tay d h N (u * v) - tay d h N u * tay d h N v) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_mul (h₁ u hu) (h₂ v hv)))
      (Ideal.mem_sup_right e)
  · intro x y hx hy
    rw [tay_add]; exact Ideal.add_mem _ hx hy

theorem tay_mem_of_mem (d : Derivation ℤ Γ Γ) (h : Γ) (N : ℕ) (T : Ideal Γ) (hT : h ∈ T)
    (u : Γ) (hu : u ∈ T) : tay d h N u ∈ T := by
  unfold tay
  refine Ideal.sum_mem _ fun k _ => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hu
  · exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem T hT k hk)

theorem tay_pow_mem (d : Derivation ℤ Γ Γ) (h : Γ) (N : ℕ)
    (hf : ∀ k : ℕ, IsUnit (k.factorial : Γ)) (T : Ideal Γ) (hT : h ∈ T) (i : ℕ) :
    ∀ u ∈ T ^ i, tay d h N u ∈ T ^ i ⊔ Ideal.span {h ^ N} := by
  induction i with
  | zero => intro u hu; simp
  | succ i ih =>
    intro u hu
    rw [pow_succ] at hu
    have := tay_mul_mem d h N hf (T ^ i) T (T ^ i ⊔ Ideal.span {h ^ N}) T ih
      (tay_mem_of_mem d h N T hT) u hu
    have hle : (T ^ i ⊔ Ideal.span {h ^ N}) * T ⊔ Ideal.span {h ^ N} ≤
        T ^ (i + 1) ⊔ Ideal.span {h ^ N} := by
      refine sup_le ?_ le_sup_right
      rw [Ideal.sup_mul, pow_succ]
      exact sup_le le_sup_left (le_sup_of_le_right Ideal.mul_le_left)
    exact hle this

/-- The ideal `∑_{i<m} A_i A_{m-1}^i` is stable under the truncated Taylor expansion along a
derivation `d` with `d(A_i) ⊆ A_{i+1}`, modulo `h^N`, if `h ∈ A_{m-1}` and the factorials are
invertible. -/
theorem tay_homog_mem (hf : ∀ k : ℕ, IsUnit (k.factorial : Γ)) (d : Derivation ℤ Γ Γ)
    (A : ℕ → Ideal Γ) (hA : ∀ i, ∀ x ∈ A i, d x ∈ A (i + 1)) (m : ℕ) (hm : 1 ≤ m)
    (h : Γ) (hh : h ∈ A (m - 1)) (N : ℕ) :
    ∀ g ∈ ∑ i ∈ range m, A i * A (m - 1) ^ i,
      tay d h N g ∈ (∑ i ∈ range m, A i * A (m - 1) ^ i) ⊔ Ideal.span {h ^ N} := by
  set T := A (m - 1) with hTdef
  set X := ∑ i ∈ range m, A i * T ^ i with hX
  have hL : ∀ i k, i < m → ∀ z ∈ A (i + k) * T ^ k, ∀ v ∈ T ^ i, z * v ∈ X := by
    intro i k hi z hz v hv
    have hzv : z * v ∈ A (i + k) * T ^ k * T ^ i := Ideal.mul_mem_mul hz hv
    have hle : A (i + k) * T ^ k * T ^ i ≤ X := by
      rw [mul_assoc, ← pow_add]
      by_cases hik : i + k < m
      · have : k + i = i + k := add_comm _ _
        rw [this]
        exact le_sum_ideal (fun j => A j * T ^ j) (range m) (Finset.mem_range.2 hik)
      · have h1 : A (i + k) * T ^ (k + i) ≤ T ^ (k + i) := Ideal.mul_le_right
        have h2 : T ^ (k + i) ≤ T ^ m := Ideal.pow_le_pow_right (by omega)
        have h3 : T ^ m ≤ X := by
          have : T ^ m = T * T ^ (m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hm]
          rw [this]
          exact le_sum_ideal (fun j => A j * T ^ j) (range m) (Finset.mem_range.2 (by omega))
        exact h1.trans (h2.trans h3)
    exact hle hzv
  have hstep : ∀ i < m, ∀ x ∈ A i, ∀ u ∈ T ^ i,
      tay d h N (x * u) ∈ X ⊔ Ideal.span {h ^ N} := by
    intro i hi x hx u hu
    have e := tay_mul hf d h N x u
    have hu' := tay_pow_mem d h N hf T hh i u hu
    obtain ⟨v, hv, w, hw, hvw⟩ := Submodule.mem_sup.1 hu'
    have hz : ∀ k, Ring.inverse (k.factorial : Γ) * (⇑d)^[k] x * h ^ k ∈ A (i + k) * T ^ k :=
      fun k => Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (iter_mem d A hA k i hx))
        (Ideal.pow_mem_pow hh k)
    have h1 : tay d h N x * v ∈ X := by
      unfold tay
      rw [Finset.sum_mul]
      exact Ideal.sum_mem _ fun k _ => hL i k hi _ (hz k) v hv
    have hsplit : tay d h N (x * u) = tay d h N x * v + (tay d h N x * w +
        (tay d h N (x * u) - tay d h N x * tay d h N u)) := by
      rw [← hvw]; ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mem_sup_left h1)
      (Ideal.mem_sup_right (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw) e))
  have hprod : ∀ i ∈ range m, ∀ g ∈ A i * T ^ i, tay d h N g ∈ X ⊔ Ideal.span {h ^ N} := by
    intro i hi g hg
    refine Submodule.mul_induction_on hg
      (fun x hx u hu => hstep i (Finset.mem_range.1 hi) x hx u hu) ?_
    intro x y hx hy
    rw [tay_add]
    exact Ideal.add_mem _ hx hy
  exact sum_ideal_induction (range m) (fun i => A i * T ^ i)
    (fun g => tay d h N g ∈ X ⊔ Ideal.span {h ^ N})
    (by rw [tay_zero]; exact Ideal.zero_mem _)
    (fun x y hx hy => by rw [tay_add]; exact Ideal.add_mem _ hx hy) hprod

end Algebra

section Schemes


variable {B W : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData}


theorem ideal_finset_sum {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (J : ι → X.IdealSheafData) (U : X.affineOpens) :
    (∑ i ∈ s, J i).ideal U = ∑ i ∈ s, (J i).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Scheme.IdealSheafData.add_eq_sup,
      Scheme.IdealSheafData.ideal_sup]; rfl


/-- Over a field `k` of characteristic zero, every factorial is a unit in the sections of a
`k`-scheme. -/
theorem isUnit_factorial {k : Type u} [Field k] [CharZero k] (sB : B ⟶ Spec (.of k))
    (f : W ⟶ B) (U : W.Opens) (n : ℕ) : IsUnit ((n.factorial : ℕ) : Γ(W, U)) := by
  let φ : k →+* Γ(W, U) := ((Scheme.ΓSpecIso (.of k)).inv ≫ sB.appTop ≫ f.appTop ≫
    W.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  have : ((n.factorial : ℕ) : Γ(W, U)) = φ ((n.factorial : ℕ) : k) := (map_natCast φ _).symm
  rw [this]
  exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))).map φ


theorem res_res {A B' C : W.Opens} (h1 : A ≤ B') (h2 : B' ≤ C) (x : Γ(W, C)) :
    W.presheaf.map (homOfLE h1).op (W.presheaf.map (homOfLE h2).op x) =
      W.presheaf.map (homOfLE (h1.trans h2)).op x := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- A germ in the stalk of an ideal sheaf is represented, on a small affine neighbourhood, by a
section of the ideal. -/
theorem exists_affine_mem_ideal_of_germ_mem_stalk (X : W.IdealSheafData) (q : W)
    (U : W.Opens) (hq : q ∈ U) (g : Γ(W, U))
    (hg : W.presheaf.germ U q hq g ∈ IdealSheafData.stalk X q) (O : W.Opens) (hqO : q ∈ O) :
    ∃ (V : W.affineOpens) (_ : q ∈ V.1) (hVU : V.1 ≤ U), V.1 ≤ O ∧
      W.presheaf.map (homOfLE hVU).op g ∈ X.ideal V := by
  obtain ⟨V0, hV0, hqV0, hsub0⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := q)
    (U := U ⊓ O) ⟨hq, hqO⟩
  have hV0U : V0 ≤ U := fun x hx => (hsub0 hx).1
  have hV0O : V0 ≤ O := fun x hx => (hsub0 hx).2
  have hs : W.presheaf.germ V0 q hqV0 (W.presheaf.map (homOfLE hV0U).op g) ∈
      IdealSheafData.stalk X q := by
    rw [TopCat.Presheaf.germ_res_apply]; exact hg
  obtain ⟨f₁, u, hf₁, hu, hsu⟩ := IdealSheafData.exists_mul_germ_eq_of_mem_stalk X ⟨V0, hV0⟩ hqV0 hs
  obtain ⟨W1, hqW1, iU, iV, hW1⟩ := TopCat.Presheaf.germ_eq W.presheaf q hqV0 hqV0
    (W.presheaf.map (homOfLE hV0U).op g * u) f₁ (by rw [map_mul]; exact hsu)
  have hqu : q ∈ W.basicOpen u := (W.mem_basicOpen u q hqV0).2 hu
  obtain ⟨V2, hV2, hqV2, hsub2⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := q)
    (U := W1 ⊓ W.basicOpen u) ⟨hqW1, hqu⟩
  have hV2W1 : V2 ≤ W1 := fun x hx => (hsub2 hx).1
  have hV2bo : V2 ≤ W.basicOpen u := fun x hx => (hsub2 hx).2
  have hW1V0 : W1 ≤ V0 := leOfHom iU
  have hV2V0 : V2 ≤ V0 := hV2W1.trans hW1V0
  have hV2U : V2 ≤ U := hV2V0.trans hV0U
  refine ⟨⟨V2, hV2⟩, hqV2, hV2U, hV2V0.trans hV0O, ?_⟩
  -- restrict the relation `g₀ u = f₁` to `V2`
  have hrel : W.presheaf.map (homOfLE hV2U).op g *
      W.presheaf.map (homOfLE hV2V0).op u = W.presheaf.map (homOfLE hV2V0).op f₁ := by
    have e1 : iU = homOfLE hW1V0 := Subsingleton.elim _ _
    have e2 : iV = homOfLE hW1V0 := Subsingleton.elim _ _
    rw [e1, e2] at hW1
    have h1 := congrArg (W.presheaf.map (homOfLE hV2W1).op) hW1
    simp only [map_mul, res_res] at h1
    exact h1
  have hunit : IsUnit (W.presheaf.map (homOfLE hV2V0).op u) := by
    have h0 := RingedSpace.isUnit_res_basicOpen (X := W.toRingedSpace) u
    have h1 := h0.map (W.presheaf.map (homOfLE hV2bo).op).hom
    have e := res_res hV2bo (Scheme.basicOpen_le W u) u
    convert h1 using 1
    exact e.symm
  have hf₂ : W.presheaf.map (homOfLE hV2V0).op f₁ ∈ X.ideal ⟨V2, hV2⟩ := by
    rw [← X.map_ideal (U := ⟨V2, hV2⟩) (V := ⟨V0, hV0⟩) hV2V0]
    exact Ideal.mem_map_of_mem _ hf₁
  obtain ⟨v, hv⟩ := hunit.exists_right_inv
  have : W.presheaf.map (homOfLE hV2U).op g = W.presheaf.map (homOfLE hV2V0).op f₁ * v := by
    rw [← hrel, mul_assoc, hv, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ hf₂

theorem iter_succ' {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c}
    (U : W.Opens) (j : ℕ) (g : Γ(W, U)) :
    (D.d (X := op U))^[j + 1] g = D.d (X := op U) ((D.d (X := op U))^[j] g) :=
  Function.iterate_succ_apply' (fun x : Γ(W, U) => D.d (X := op U) x) j g

theorem res_iter {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c}
    {A B' : W.Opens} (h : A ≤ B') (j : ℕ) (g : Γ(W, B')) :
    W.presheaf.map (homOfLE h).op ((D.d (X := op B'))^[j] g) =
      (D.d (X := op A))^[j] (W.presheaf.map (homOfLE h).op g) := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    rw [iter_succ', iter_succ']
    exact (D.d_map (homOfLE h).op _).symm.trans (congrArg _ (ih g))

/-- Restriction of the truncated Taylor expansion. -/
theorem res_taylor {k : Type u} [Field k] [CharZero k] (sB : B ⟶ Spec (.of k))
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h : Γ(W, ⊤)}
    {A B' : W.Opens} (hAB : A ≤ B') (N : ℕ) (g : Γ(W, B')) :
    W.presheaf.map (homOfLE hAB).op (∑ j ∈ Finset.range N,
        Ring.inverse (j.factorial : Γ(W, B')) * (D.d (X := op B'))^[j] g *
          W.presheaf.map (homOfLE (le_top : B' ≤ ⊤)).op h ^ j) =
      ∑ j ∈ Finset.range N, Ring.inverse (j.factorial : Γ(W, A)) * (D.d (X := op A))^[j]
        (W.presheaf.map (homOfLE hAB).op g) *
          W.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op h ^ j := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_pow,
    (isUnit_factorial sB f B' j).map_ringInverse (W.presheaf.map (homOfLE hAB).op).hom,
    res_iter, res_res]
  simp

theorem stalk_eq_top_iff_notMem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : X) : IdealSheafData.stalk I x = ⊤ ↔ x ∉ I.support := by
  have : IdealSheafData.stalk I x = I.stalkIdeal x := by
    unfold IdealSheafData.stalk Scheme.IdealSheafData.stalkIdeal
    rw [iSup_subtype']
    rfl
  rw [this, I.stalkIdeal_eq_top_iff]



section Charts


theorem toSpecΓ_comp_SpecMap {X : Scheme.{u}} {R : CommRingCat.{u}} (g : X ⟶ Spec R) :
    X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) = g := by
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality]
  simp



theorem mapDomain_comp_algebraMap {k : Type u} [Field k] {M N : Type u} [AddCommMonoid M]
    [AddCommMonoid N] (θ : M →+ N) :
    CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)) ≫
      CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ) =
      CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N)) := by
  ext a
  simp [AddMonoidAlgebra.mapDomainRingHom]

theorem lft_comp_model {k : Type u} [Field k] {T U : Scheme.{u}} {r m : ℕ} {Q : Type u}
    [AddCommMonoid Q] [AddMonoid.FG Q]
    (uV : T ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) [Smooth uV]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (ψ : U ⟶ 𝔸(ULift.{u} (Fin m); pullback uV
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))) [Etale ψ] :
    LocallyOfFiniteType (ψ ≫ (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫
      pullback.snd uV (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q)))) := by
  haveI h1 : Algebra.FiniteType k (AddMonoidAlgebra k Q) := inferInstance
  haveI : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k Q)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 h1)
  haveI : LocallyOfFiniteType uV := inferInstance
  haveI : LocallyOfFiniteType (pullback.snd uV
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) := inferInstance
  infer_instance


/-- If `A → B` is a map of `k`-algebras with `B` of finite type over the field `k`, then the
preimage of a maximal ideal of `B` is a maximal ideal of `A`. -/
theorem isMaximal_comap_of_finiteType {k A B : Type*} [Field k] [CommRing A] [CommRing B]
    (κA : k →+* A) (κB : k →+* B) (hκB : κB.FiniteType) (α : A →+* B)
    (hα : α.comp κA = κB) (Q : Ideal B) [hQ : Q.IsMaximal] : (Q.comap α).IsMaximal := by
  letI : Algebra k A := κA.toAlgebra
  letI : Algebra k B := κB.toAlgebra
  haveI : Algebra.FiniteType k B := hκB
  have hcomm : ∀ a : k, α (algebraMap k A a) = algebraMap k B a := fun a =>
    congrArg (fun g => g a) hα
  let αa : A →ₐ[k] B := { α with commutes' := hcomm }
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  haveI : Algebra.FiniteType k (B ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) Ideal.Quotient.mk_surjective
  haveI : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  haveI : (Q.comap α).IsPrime := Ideal.comap_isPrime α Q
  let β : A ⧸ Q.comap α →ₐ[k] B ⧸ Q := Ideal.quotientMapₐ Q αa le_rfl
  have hβ : Function.Injective β := Ideal.quotientMap_injective
  haveI : Module.Finite k (A ⧸ Q.comap α) := Module.Finite.of_injective β.toLinearMap hβ
  haveI : Algebra.IsIntegral k (A ⧸ Q.comap α) := Algebra.IsIntegral.of_finite k _
  have hfield : IsField (A ⧸ Q.comap α) :=
    isField_of_isIntegral_of_isField' (Field.toIsField k)
  exact Ideal.Quotient.maximal_of_isField _ hfield

/-- Local form of `isClosed_singleton_image`: over an affine open `V` containing `φ p`, the point
`φ p` corresponds to a maximal ideal. -/
theorem exists_maximal_of_closed_image {k : Type u} [Field k] {X U : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (φ : U ⟶ X) [LocallyOfFiniteType (φ ≫ s)] (p : U)
    (hp : IsClosed ({p} : Set U)) (V : X.Opens) (hVa : IsAffineOpen V) (hV : φ.base p ∈ V) :
    ∃ Y : PrimeSpectrum Γ(X, V), Y.asIdeal.IsMaximal ∧ hVa.fromSpec Y = φ.base p := by
  obtain ⟨V', hV', hpV', hsub⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := p)
    (U := φ ⁻¹ᵁ V) hV
  have hle : V' ≤ φ ⁻¹ᵁ V := fun x hx => hsub hx
  let q' : PrimeSpectrum Γ(U, V') := hV'.primeIdealOf ⟨p, hpV'⟩
  have hq'p : hV'.fromSpec q' = p := hV'.fromSpec_primeIdealOf ⟨p, hpV'⟩
  have hq'max : q'.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have : ({q'} : Set (PrimeSpectrum Γ(U, V'))) = hV'.fromSpec ⁻¹' {p} := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; exact hq'p
      · intro hx
        exact hV'.fromSpec.isOpenEmbedding.injective (hx.trans hq'p.symm)
    rw [this]
    exact hp.preimage hV'.fromSpec.continuous
  let α : Γ(X, V) →+* Γ(U, V') := (φ.appLE V V' hle).hom
  let κA : k →+* Γ(X, V) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ V (by simp)).hom
  let κB : k →+* Γ(U, V') :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (φ ≫ s).appLE ⊤ V' (by simp)).hom
  have hκ : α.comp κA = κB := by
    have h0 := Scheme.Hom.appLE_comp_appLE φ s ⊤ V V' (by simp) hle
    have e : ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ V (by simp)) ≫ φ.appLE V V' hle =
        (Scheme.ΓSpecIso (.of k)).inv ≫ (φ ≫ s).appLE ⊤ V' (by simp) := by
      rw [Category.assoc, h0]
    exact congrArg (fun t => t.hom) e
  have hFT : κB.FiniteType := by
    have h1 := HasRingHomProperty.appLE @LocallyOfFiniteType (φ ≫ s) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨V', hV'⟩ (by simp)
    have h2 : ((Scheme.ΓSpecIso (.of k)).inv.hom).FiniteType :=
      RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2
    exact RingHom.FiniteType.comp h1 h2
  haveI := hq'max
  have hmax := isMaximal_comap_of_finiteType κA κB hFT α hκ q'.asIdeal
  refine ⟨PrimeSpectrum.comap α q', hmax, ?_⟩
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec φ hVa hV' hle
  have h3 := congrArg (fun F => F q') h1
  exact h3.trans (congrArg φ.base hq'p)

/-- A closed point of a scheme `U` with `U → X → Spec k` locally of finite type maps to a closed
point of `X`. -/
theorem isClosed_singleton_image {k : Type u} [Field k] {X U : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (φ : U ⟶ X) [LocallyOfFiniteType (φ ≫ s)] (p : U)
    (hp : IsClosed ({p} : Set U)) : IsClosed ({φ.base p} : Set X) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := z) (U := ⊤) trivial
  have hyV : φ.base p ∈ V := by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hz V V.isOpen hzV
    rw [Set.mem_singleton_iff] at hw'
    rwa [← hw']
  obtain ⟨Y, hY, hYy⟩ := exists_maximal_of_closed_image s φ p hp V hV hyV
  obtain ⟨Z, hZ⟩ : ∃ Z : ↥(Spec Γ(X, V)), hV.fromSpec Z = z := by
    have : z ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hzV
    exact this
  let Y' : ↥(Spec Γ(X, V)) := Y
  have hYy' : hV.fromSpec Y' = φ.base p := hYy
  have hYcl : IsClosed ({Y'} : Set ↥(Spec Γ(X, V))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal Y).2 hY
  have hZcl : Z ∈ closure ({Y'} : Set ↥(Spec Γ(X, V))) := by
    have h1 : hV.fromSpec Z ∈ closure (hV.fromSpec '' ({Y'} : Set ↥(Spec Γ(X, V)))) := by
      rw [Set.image_singleton, hYy', hZ]
      exact hz
    have h2 := hV.fromSpec.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image
      ({Y'} : Set ↥(Spec Γ(X, V)))
    rw [h2]
    exact h1
  rw [hYcl.closure_eq, Set.mem_singleton_iff] at hZcl
  rw [← hZ, hZcl, hYy']
  exact Set.mem_singleton _

end Charts



end Schemes

end MMP.HomogenizedIdealGluing
