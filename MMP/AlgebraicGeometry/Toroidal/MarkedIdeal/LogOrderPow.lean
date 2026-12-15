module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.LogOrderMul
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange

/-!
# The logarithmic order of a power of an ideal sheaf

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero
(`IsLogSmoothOver`), and let `𝒳 ⊆ 𝒪_W` be an ideal sheaf. At every point `w ∈ W` the relative
logarithmic order is multiplicative on powers: `logord_{𝒳ⁿ/B}(w) = n · logord_{𝒳/B}(w)`.

The inequality `≥` follows by applying `le_logOrder_mul` `n - 1` times. For the inequality `≤`,
when `b = logord_{𝒳/B}(w)` is finite, the values at `w` of composites of `b` log derivations
applied to a germ `g ∈ 𝒳_w` form a symmetric `κ(w)`-multilinear form on `𝒟_{W/B,w} ⊗ κ(w)`, which
is nonzero for some `g`. By polarization in characteristic zero there is a single log derivation
`δ` with `δᵇ(g)(w) ≠ 0`, and the Leibniz rule gives
`δⁿᵇ(gⁿ)(w) = ((nb)! / (b!)ⁿ) · (δᵇ(g)(w))ⁿ ≠ 0`.

## Main results

* `IsLogSmoothOver.logOrder_pow`: `logOrder f D_W (𝒳 ^ n) w = n * logOrder f D_W 𝒳 w`.

## Implementation notes

* The power `𝒳 ^ n` is taken in the semiring `W.IdealSheafData`
  (`AlgebraicGeometry.Scheme.IdealSheafData.instIdemCommSemiring`); the product is in `ℕ∞`, so
  `n * ⊤ = ⊤` for `n ≥ 1`.
* [ATW20] assume `n ≥ 1`. The case `n = 0` also holds: `𝒳 ^ 0` is the unit ideal, whose log
  order is `0` everywhere, and `0 * logord_{𝒳/B}(w) = 0` in `ℕ∞`. So this hypothesis is dropped.
* [ATW20] assume `𝒳` coherent. This is automatic: `W` is locally of finite type over `k`, so
  locally Noetherian, and every quasi-coherent ideal sheaf on it is coherent. So this hypothesis
  is dropped too.
* [ATW20] work over `ℂ`. Characteristic zero is required: over `𝔽_p` the ideal `(x)` of
  `𝔸¹` has log order `1` but `(x)ᵖ = (xᵖ)` has infinite log order. Log smoothness is kept as
  well, since it makes `𝒟_{W/B}` coherent and hence makes the derivative ideals
  `logDerivativeIdeal` contain their generators.
* The polarization is done on an affine open `V` over which the derivative ideals are given by
  composites of ring-level log derivations. These form an `Γ(W, V)`-module closed under the Lie
  bracket (it consists of the derivations killing `Γ(B, R)` and preserving `D_W(V)`), so the
  composite of `b` of them is, modulo the prime `P` of the point `w`, a symmetric multilinear
  form as soon as all composites of fewer than `b` of them kill `g` modulo `P`.

## References

* [ATW20] D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization
  of ideals*, arXiv:2003.03659
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace LogOrderPowAux

section Polarization

private theorem polarization {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {b : ℕ}
    (F : MultilinearMap R (fun _ : Fin b => M) N)
    (hF : ∀ (σ : Equiv.Perm (Fin b)) (v : Fin b → M), F (v ∘ σ) = F v) (v : Fin b → M) :
    ∑ U : Finset (Fin b), ((-1 : ℤ) ^ U.card) • F (fun _ => ∑ i ∈ Finset.univ \ U, v i) =
      (b.factorial) • F v := by
  classical
  have h1 : ∀ U : Finset (Fin b), F (fun _ => ∑ i ∈ Finset.univ \ U, v i) =
      ∑ r ∈ Fintype.piFinset (fun _ : Fin b => Finset.univ \ U), F (fun j => v (r j)) := by
    intro U
    exact MultilinearMap.map_sum_finset F (fun (_ : Fin b) (i : Fin b) => v i)
      (fun _ => Finset.univ \ U)
  simp_rw [h1, Finset.smul_sum]
  rw [Finset.sum_comm' (t' := (Finset.univ : Finset (Fin b → Fin b)))
    (s' := fun r => (Finset.univ : Finset (Finset (Fin b))).filter
      (fun U => ∀ j, r j ∉ U))]
  · have h2 : ∀ r : Fin b → Fin b,
        ∑ U ∈ (Finset.univ : Finset (Finset (Fin b))).filter (fun U => ∀ j, r j ∉ U),
          ((-1 : ℤ) ^ U.card) • F (fun j => v (r j)) =
        (if Finset.univ.image r = Finset.univ then (1 : ℤ) else 0) • F (fun j => v (r j)) := by
      intro r
      rw [← Finset.sum_smul]
      congr 1
      have : (Finset.univ : Finset (Finset (Fin b))).filter (fun U => ∀ j, r j ∉ U) =
          (Finset.univ \ Finset.univ.image r).powerset := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
          Finset.subset_iff, Finset.mem_sdiff, Finset.mem_image, not_exists]
        refine ⟨fun h x hx y => ?_, fun h j hj => h hj j rfl⟩
        rintro rfl
        exact h y hx
      rw [this, Finset.sum_powerset_neg_one_pow_card]
      by_cases hr : Finset.univ.image r = Finset.univ
      · simp [hr]
      · have : Finset.univ \ Finset.univ.image r ≠ ∅ := fun h =>
          hr (Finset.Subset.antisymm (Finset.subset_univ _)
            (Finset.sdiff_eq_empty_iff_subset.1 h))
        simp [hr, this]
    rw [Finset.sum_congr rfl (fun r _ => h2 r)]
    have h3 : ∀ r : Fin b → Fin b,
        (if Finset.univ.image r = Finset.univ then (1 : ℤ) else 0) • F (fun j => v (r j)) =
          if Function.Bijective r then F (fun j => v (r j)) else 0 := by
      intro r
      have : (Finset.univ.image r = Finset.univ) ↔ Function.Bijective r := by
        rw [Function.Bijective, ← Finite.injective_iff_surjective, and_self,
          Finite.injective_iff_surjective, Finset.eq_univ_iff_forall]
        simp [Function.Surjective]
      by_cases hr : Function.Bijective r
      · rw [if_pos (this.2 hr), if_pos hr, one_smul]
      · have : ¬ (Finset.univ.image r = Finset.univ) := fun h => hr (this.1 h)
        rw [if_neg this, if_neg hr, zero_smul]
    rw [Finset.sum_congr rfl (fun r _ => h3 r), ← Finset.sum_filter]
    have h4 : ∑ r ∈ Finset.univ.filter (fun r : Fin b → Fin b => Function.Bijective r),
        F (fun j => v (r j)) = ∑ σ : Equiv.Perm (Fin b), F (fun j => v (σ j)) := by
      symm
      refine Finset.sum_bij (fun σ _ => (σ : Fin b → Fin b)) ?_ ?_ ?_ ?_
      · intro σ _
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩
      · intro σ _ τ _ h
        exact Equiv.ext (congrFun h)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact ⟨Equiv.ofBijective r hr, Finset.mem_univ _, rfl⟩
      · intro σ _
        rfl
    rw [h4]
    have h5 : ∀ σ : Equiv.Perm (Fin b), F (fun j => v (σ j)) = F v := fun σ => hF σ v
    rw [Finset.sum_congr rfl (fun σ _ => h5 σ), Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin]
  · intro U r
    simp [Fintype.mem_piFinset]

end Polarization

section Words

variable {A : Type*} [CommRing A]

/-- The composite `v 0 ∘ ⋯ ∘ v (n-1)` of a tuple of derivations, applied to `x`. -/
private def wd {n : ℕ} (v : Fin n → Derivation ℤ A A) (x : A) : A :=
  (List.ofFn v).foldr (fun d h => d h) x

private theorem wd_zero (v : Fin 0 → Derivation ℤ A A) (x : A) : wd v x = x := by simp [wd]

private theorem wd_succ {n : ℕ} (v : Fin (n + 1) → Derivation ℤ A A) (x : A) :
    wd v x = v 0 (wd (fun i => v i.succ) x) := by
  simp [wd, List.ofFn_succ]

private theorem wd_const (δ : Derivation ℤ A A) (n : ℕ) (x : A) :
    wd (fun _ : Fin n => δ) x = (⇑δ)^[n] x := by
  induction n generalizing x with
  | zero => simp [wd_zero]
  | succ n ih => rw [wd_succ, ih, Function.iterate_succ_apply']

variable (M : Submodule A (Derivation ℤ A A))

/-- The ideal generated by the composites of fewer than `m` derivations of `M` applied to `y`. -/
private def gen (m : ℕ) (y : A) : Ideal A :=
  Ideal.span {z | ∃ (k : ℕ) (_ : k < m) (v : Fin k → Derivation ℤ A A), (∀ i, v i ∈ M) ∧
    z = wd v y}

private theorem gen_mono {m m' : ℕ} (h : m ≤ m') (y : A) : gen M m y ≤ gen M m' y :=
  Ideal.span_mono fun _ ⟨k, hk, v, hv, hz⟩ => ⟨k, hk.trans_le h, v, hv, hz⟩

private theorem wd_mem_gen {n : ℕ} {v : Fin n → Derivation ℤ A A} (hv : ∀ i, v i ∈ M) (y : A) :
    wd v y ∈ gen M (n + 1) y :=
  Ideal.subset_span ⟨n, Nat.lt_succ_self n, v, hv, rfl⟩

private theorem apply_mem_gen {d : Derivation ℤ A A} (hd : d ∈ M) {m : ℕ} {y x : A}
    (hx : x ∈ gen M m y) : d x ∈ gen M (m + 1) y := by
  unfold gen at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, v, hv, rfl⟩ := hx
    refine Ideal.subset_span ⟨k + 1, by omega, Fin.cons d v, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hd
      · simpa using hv j
    · rw [wd_succ]
      simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul c x hxm hx =>
    rw [smul_eq_mul, Derivation.leibniz]
    refine Ideal.add_mem _ ?_ ?_
    · simp only [smul_eq_mul]
      exact Ideal.mul_mem_left _ _ hx
    · simp only [smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (gen_mono M (Nat.le_succ m) y hxm)

private theorem wd_update_add {n : ℕ} (u : Fin n → Derivation ℤ A A) (i : Fin n)
    (x y : Derivation ℤ A A) (z : A) :
    wd (Function.update u i (x + y)) z =
      wd (Function.update u i x) z + wd (Function.update u i y) z := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : ∀ w : Derivation ℤ A A, (fun k : Fin n => Function.update u 0 w k.succ) =
          fun k => u k.succ := fun w => by
        funext k; exact Function.update_of_ne (Fin.succ_ne_zero k) _ _
      rw [wd_succ, wd_succ, wd_succ, h, h, h]
      simp [Derivation.add_apply]
    · have h0 : ∀ w : Derivation ℤ A A, Function.update u j.succ w 0 = u 0 := fun w =>
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have ht : ∀ w : Derivation ℤ A A, (fun k : Fin n => Function.update u j.succ w k.succ) =
          Function.update (fun k => u k.succ) j w := fun w => Fin.tail_update_succ u j w
      rw [wd_succ, wd_succ, wd_succ, h0, h0, h0, ht, ht, ht, ih, map_add]

private theorem wd_update_smul {n : ℕ} (u : Fin n → Derivation ℤ A A)
    (hu : ∀ j, u j ∈ M) (i : Fin n) (c : A) (x : Derivation ℤ A A) (hx : x ∈ M) (z : A) :
    wd (Function.update u i (c • x)) z - c * wd (Function.update u i x) z ∈ gen M n z := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : ∀ w : Derivation ℤ A A, (fun k : Fin n => Function.update u 0 w k.succ) =
          fun k => u k.succ := fun w => by
        funext k; exact Function.update_of_ne (Fin.succ_ne_zero k) _ _
      rw [wd_succ, wd_succ, h, h]
      simp
    · have h0 : ∀ w : Derivation ℤ A A, Function.update u j.succ w 0 = u 0 := fun w =>
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have ht : ∀ w : Derivation ℤ A A, (fun k : Fin n => Function.update u j.succ w k.succ) =
          Function.update (fun k => u k.succ) j w := fun w => Fin.tail_update_succ u j w
      rw [wd_succ, wd_succ, h0, h0, ht, ht]
      set W' := wd (Function.update (fun k => u k.succ) j (c • x)) z with hW'
      set Z := wd (Function.update (fun k => u k.succ) j x) z with hZ
      have he : W' - c * Z ∈ gen M n z := ih (fun k => u k.succ) (fun k => hu _) j
      have hZm : Z ∈ gen M (n + 1) z := by
        refine wd_mem_gen M (fun k => ?_) z
        by_cases hk : k = j
        · subst hk; simpa using hx
        · rw [Function.update_of_ne hk]; exact hu _
      have h1 := apply_mem_gen M (hu 0) he
      have : u 0 W' - c * u 0 Z = u 0 (W' - c * Z) + u 0 c * Z := by
        simp only [map_sub, Derivation.leibniz, smul_eq_mul]
        ring
      rw [this]
      exact Ideal.add_mem _ h1 (Ideal.mul_mem_left _ _ hZm)

private theorem wd_swap (hM : ∀ d ∈ M, ∀ e ∈ M, ⁅d, e⁆ ∈ M) {n : ℕ}
    (u : Fin (n + 1) → Derivation ℤ A A)
    (hu : ∀ j, u j ∈ M) (i : Fin n) (z : A) :
    wd (u ∘ Equiv.swap i.castSucc i.succ) z - wd u z ∈ gen M (n + 1) z := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have e0 : (Equiv.swap (0 : Fin (n + 2)) 1) 0 = 1 := Equiv.swap_apply_left _ _
      have e1 : (Equiv.swap (0 : Fin (n + 2)) 1) 1 = 0 := Equiv.swap_apply_right _ _
      have e2 : ∀ k : Fin n, (Equiv.swap (0 : Fin (n + 2)) 1) k.succ.succ = k.succ.succ := by
        intro k
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · exact (Fin.succ_ne_zero _)
        · intro h
          have := congrArg Fin.val h
          simp at this
      have hc : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
      have hs : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := rfl
      rw [hc, hs]
      have hv : ∀ w : Fin (n + 2) → Derivation ℤ A A, wd w z =
          w 0 (w 1 (wd (fun k : Fin n => w k.succ.succ) z)) := by
        intro w
        rw [wd_succ, wd_succ]
        rfl
      rw [hv, hv]
      simp only [Function.comp_apply, e0, e1, e2]
      have : u 1 (u 0 (wd (fun k : Fin n => u k.succ.succ) z)) -
          u 0 (u 1 (wd (fun k : Fin n => u k.succ.succ) z)) =
          wd (Fin.cons ⁅u 1, u 0⁆ (fun k : Fin n => u k.succ.succ) :
            Fin (n + 1) → Derivation ℤ A A) z := by
        rw [wd_succ]
        simp [Derivation.commutator_apply]
      rw [this]
      exact wd_mem_gen M (fun k => by
        refine Fin.cases ?_ (fun j => ?_) k
        · simpa using hM _ (hu 1) _ (hu 0)
        · simpa using hu _) z
    · have hs1 : (j.succ : Fin (n + 1)).castSucc = j.castSucc.succ := (Fin.succ_castSucc j).symm
      rw [hs1]
      have hσ : ∀ k : Fin (n + 1), (Equiv.swap j.castSucc.succ j.succ.succ) k.succ =
          ((Equiv.swap j.castSucc j.succ) k).succ := by
        intro k
        exact (Fin.succ_injective _).map_swap j.castSucc j.succ k |>.symm
      have h0 : (Equiv.swap j.castSucc.succ j.succ.succ) 0 = 0 := by
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · exact (Fin.succ_ne_zero _).symm
        · exact (Fin.succ_ne_zero _).symm
      rw [wd_succ (u ∘ Equiv.swap j.castSucc.succ j.succ.succ) z, wd_succ u z]
      simp only [Function.comp_apply, h0, hσ]
      rw [← map_sub]
      exact apply_mem_gen M (hu 0) (ih (fun k => u k.succ) (fun k => hu _) j)

private theorem coe_update_sub {n : ℕ} (w : Fin n → M) (i : Fin n) (x : M) :
    (fun k => ((Function.update w i x k : M) : Derivation ℤ A A)) =
      Function.update (fun k => (w k : Derivation ℤ A A)) i (x : Derivation ℤ A A) := by
  funext k
  exact Function.apply_update (fun _ (y : M) => (y : Derivation ℤ A A)) w i x k

/-- Polarization: if `g` is killed mod `P` by all composites of fewer than `b` derivations of `M`
and some composite of `b` of them does not kill it, then a single derivation `δ` does. -/
private theorem exists_diag (hM : ∀ d ∈ M, ∀ e ∈ M, ⁅d, e⁆ ∈ M) (P : Ideal A) [hP : P.IsPrime]
    (hchar : ∀ m : ℕ, m ≠ 0 → (m : A) ∉ P) {b : ℕ} {g : A} (hlow : gen M b g ≤ P)
    (v : Fin b → Derivation ℤ A A) (hv : ∀ i, v i ∈ M) (hne : wd v g ∉ P) :
    ∃ δ ∈ M, wd (fun _ : Fin b => δ) g ∉ P := by
  classical
  let F : MultilinearMap A (fun _ : Fin b => M) (A ⧸ P) :=
    { toFun := fun w => Ideal.Quotient.mk P (wd (fun i => ((w i : M) : Derivation ℤ A A)) g)
      map_update_add' := by
        intro inst w i x y
        obtain rfl : inst = instDecidableEqFin b := Subsingleton.elim _ _
        rw [coe_update_sub M w i (x + y), coe_update_sub M w i x, coe_update_sub M w i y,
          Submodule.coe_add, wd_update_add, map_add]
      map_update_smul' := by
        intro inst w i c x
        obtain rfl : inst = instDecidableEqFin b := Subsingleton.elim _ _
        rw [coe_update_sub M w i (c • x), coe_update_sub M w i x, Submodule.coe_smul]
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq]
        exact hlow (wd_update_smul M (fun k => ((w k : M) : Derivation ℤ A A))
          (fun k => (w k).2) i c _ x.2 g) }
  have hF : ∀ w : Fin b → M, F w = Ideal.Quotient.mk P
      (wd (fun i => ((w i : M) : Derivation ℤ A A)) g) := fun w => rfl
  have hsym : ∀ (σ : Equiv.Perm (Fin b)) (w : Fin b → M), F (w ∘ σ) = F w := by
    cases b with
    | zero =>
      intro σ w
      have : σ = 1 := Subsingleton.elim _ _
      subst this
      rfl
    | succ n =>
      intro σ
      have hσ : σ ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hσ using Submonoid.closure_induction with
      | mem σ hσ =>
        obtain ⟨i, rfl⟩ := hσ
        intro w
        rw [hF, hF, Ideal.Quotient.eq]
        exact hlow (wd_swap M hM (fun k => ((w k : M) : Derivation ℤ A A)) (fun k => (w k).2) i g)
      | one => intro w; rfl
      | mul σ τ _ _ hσ hτ =>
        intro w
        have : (w ∘ ⇑(σ * τ)) = (w ∘ σ) ∘ τ := rfl
        rw [this, hτ, hσ]
  by_contra hcon
  push Not at hcon
  have hpol := polarization F hsym (fun i => ⟨v i, hv i⟩)
  have hzero : ∀ U : Finset (Fin b),
      F (fun _ => ∑ i ∈ Finset.univ \ U, (⟨v i, hv i⟩ : M)) = 0 := by
    intro U
    rw [hF, Ideal.Quotient.eq_zero_iff_mem]
    exact hcon _ (∑ i ∈ Finset.univ \ U, (⟨v i, hv i⟩ : M)).2
  rw [Finset.sum_eq_zero fun U _ => by rw [hzero U, smul_zero]] at hpol
  have h2 : (b.factorial : A ⧸ P) * Ideal.Quotient.mk P (wd v g) = 0 := by
    have : F (fun i => ⟨v i, hv i⟩) = Ideal.Quotient.mk P (wd v g) := rfl
    rw [this, nsmul_eq_mul] at hpol
    exact hpol.symm
  rcases mul_eq_zero.1 h2 with h | h
  · exact hchar b.factorial (Nat.factorial_ne_zero b)
      ((Ideal.Quotient.eq_zero_iff_mem (I := P) (a := (b.factorial : A))).1
        (by rw [map_natCast]; exact h))
  · exact hne (Ideal.Quotient.eq_zero_iff_mem.1 h)

end Words

section Power

open Finset

variable {A : Type*} [CommRing A]

private theorem iter_leibniz (δ : Derivation ℤ A A) (N : ℕ) (x y : A) :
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

private theorem pow_step (P : Ideal A) [hP : P.IsPrime] (hchar : ∀ m : ℕ, m ≠ 0 → (m : A) ∉ P)
    (δ : Derivation ℤ A A) (g : A) (b : ℕ) (hlow : ∀ j < b, (⇑δ)^[j] g ∈ P)
    (hb : (⇑δ)^[b] g ∉ P) (n : ℕ) :
    (∀ j < n * b, (⇑δ)^[j] (g ^ n) ∈ P) ∧
      ∃ c : ℕ, c ≠ 0 ∧ (⇑δ)^[n * b] (g ^ n) - c * ((⇑δ)^[b] g) ^ n ∈ P := by
  induction n with
  | zero => exact ⟨fun j hj => absurd hj (by simp), 1, one_ne_zero, by simp⟩
  | succ n ih =>
    obtain ⟨ih1, c, hc, ih2⟩ := ih
    have hN : (n + 1) * b = n * b + b := by ring
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [pow_succ, iter_leibniz]
      refine Ideal.sum_mem _ fun ij hij => ?_
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      refine nsmul_mem ?_ _
      by_cases h1 : ij.1 < n * b
      · exact Ideal.mul_mem_right _ _ (ih1 _ h1)
      · refine Ideal.mul_mem_left _ _ (hlow _ ?_)
        omega
    · refine ⟨(n * b + b).choose (n * b) * c, ?_, ?_⟩
      · exact Nat.mul_ne_zero (Nat.choose_pos (by omega)).ne' hc
      · rw [hN, pow_succ g n, pow_succ ((⇑δ)^[b] g) n, iter_leibniz]
        have hmem : (n * b, b) ∈ antidiagonal (n * b + b) := by
          simp [HasAntidiagonal.mem_antidiagonal]
        rw [← Finset.add_sum_erase _ _ hmem]
        have hR : ∑ ij ∈ (antidiagonal (n * b + b)).erase (n * b, b),
            (n * b + b).choose ij.1 • ((⇑δ)^[ij.1] (g ^ n) * (⇑δ)^[ij.2] g) ∈ P := by
          refine Ideal.sum_mem _ fun ij hij => ?_
          rw [Finset.mem_erase, HasAntidiagonal.mem_antidiagonal] at hij
          obtain ⟨hne, hsum⟩ := hij
          refine nsmul_mem ?_ _
          by_cases h1 : ij.1 < n * b
          · exact Ideal.mul_mem_right _ _ (ih1 _ h1)
          · refine Ideal.mul_mem_left _ _ (hlow _ ?_)
            have : ij.1 ≠ n * b := fun h => hne (Prod.ext h (by omega))
            omega
        have key : ((n * b + b).choose (n * b) • ((⇑δ)^[n * b] (g ^ n) * (⇑δ)^[b] g) +
            ∑ ij ∈ (antidiagonal (n * b + b)).erase (n * b, b),
              (n * b + b).choose ij.1 • ((⇑δ)^[ij.1] (g ^ n) * (⇑δ)^[ij.2] g)) -
            (((n * b + b).choose (n * b) * c : ℕ) : A) * (((⇑δ)^[b] g) ^ n * (⇑δ)^[b] g) =
            (∑ ij ∈ (antidiagonal (n * b + b)).erase (n * b, b),
              (n * b + b).choose ij.1 • ((⇑δ)^[ij.1] (g ^ n) * (⇑δ)^[ij.2] g)) +
            ((n * b + b).choose (n * b) : A) *
              ((⇑δ)^[n * b] (g ^ n) - c * ((⇑δ)^[b] g) ^ n) * (⇑δ)^[b] g := by
          simp only [nsmul_eq_mul]
          push_cast
          ring
        simp only []
        rw [key]
        exact Ideal.add_mem _ hR (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ih2))

/-- The single-derivation power step: one `δ ∈ M` with `δ^{nb}(g^n) ∉ P`. -/
private theorem exists_pow_word (M : Submodule A (Derivation ℤ A A))
    (hM : ∀ d ∈ M, ∀ e ∈ M, ⁅d, e⁆ ∈ M) (P : Ideal A) [hP : P.IsPrime]
    (hchar : ∀ m : ℕ, m ≠ 0 → (m : A) ∉ P) {b : ℕ} {g : A} (hlow : gen M b g ≤ P)
    (v : Fin b → Derivation ℤ A A) (hv : ∀ i, v i ∈ M) (hne : wd v g ∉ P) (n : ℕ) :
    ∃ δ ∈ M, (⇑δ)^[n * b] (g ^ n) ∉ P := by
  obtain ⟨δ, hδM, hδ⟩ := exists_diag M hM P hchar hlow v hv hne
  refine ⟨δ, hδM, ?_⟩
  have hlow' : ∀ j < b, (⇑δ)^[j] g ∈ P := by
    intro j hj
    rw [← wd_const]
    exact hlow (gen_mono M (Nat.succ_le_of_lt hj) g (wd_mem_gen M (fun _ => hδM) g))
  have hb' : (⇑δ)^[b] g ∉ P := by
    rw [← wd_const]
    exact hδ
  obtain ⟨-, c, hc, hcc⟩ := pow_step P hchar δ g b hlow' hb' n
  intro hmem
  have h1 : (c : A) * ((⇑δ)^[b] g) ^ n ∈ P := by
    have := P.sub_mem hmem hcc
    simpa using this
  rcases (Ideal.IsPrime.mem_or_mem hP h1) with h | h
  · exact hchar c hc h
  · exact hb' (hP.mem_of_pow_mem n h)

end Power

section Bridge

open DerivCompAux

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

private theorem stalk_data (hW : IsLogSmoothOver sB DB f DW) (w : W) :
    ∃ (V : W.affineOpens) (hx : w ∈ V.1) (R : B.affineOpens) (_ : V.1 ≤ f ⁻¹ᵁ R.1),
      ∀ (I : W.IdealSheafData) (a : ℕ),
        IdealSheafData.stalk (logDerivativeIdeal f DW a I) w =
          Ideal.map (W.presheaf.germ V.1 w hx).hom (Aid f DW I a V) := by
  obtain ⟨U, hU, hcover⟩ := exists_global_good_cover f
  have hw : w ∈ ⨆ x, (U x).1 := by rw [hcover]; trivial
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.1 hw
  obtain ⟨R, hR⟩ := hU x
  refine ⟨U x, hx, R, hR, fun I a => ?_⟩
  rw [logDerivativeIdeal_eq_Qsheaf hW I a, IdealSheafData.stalk_eq_map_germ _ w (U x) hx]
  show Ideal.map _ ((Qsheaf hW I a).ideal (U x)) = _
  rw [Qsheaf_ideal_of_good hW I a (U x) (hU x)]

private theorem Mmod_bracket {R : B.affineOpens} {V : W.affineOpens} (hV : V.1 ≤ f ⁻¹ᵁ R.1)
    {d e : Derivation ℤ Γ(W, V.1) Γ(W, V.1)} (hd : d ∈ Mmod f DW V) (he : e ∈ Mmod f DW V) :
    ⁅d, e⁆ ∈ Mmod f DW V := by
  have hset := LogDerEtaleAux.span_set_eq f R V hV DW
  have key : ∀ d ∈ Mmod f DW V, (∀ r, d (f.appLE R.1 V.1 hV r) = 0) ∧
      ∀ x ∈ DW.ideal V, d x ∈ DW.ideal V := by
    intro d hd
    unfold Mmod at hd
    induction hd using Submodule.span_induction with
    | mem d hd => exact (Set.ext_iff.1 hset d).1 hd
    | zero => exact ⟨fun r => by simp, fun x hx => by simp⟩
    | add d e _ _ hd he =>
      refine ⟨fun r => ?_, fun x hx => ?_⟩
      · rw [Derivation.add_apply, hd.1 r, he.1 r, add_zero]
      · rw [Derivation.add_apply]; exact Ideal.add_mem _ (hd.2 x hx) (he.2 x hx)
    | smul c d _ hd =>
      refine ⟨fun r => ?_, fun x hx => ?_⟩
      · rw [Derivation.smul_apply, hd.1 r, smul_zero]
      · rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hd.2 x hx)
  obtain ⟨k1, p1⟩ := key d hd
  obtain ⟨k2, p2⟩ := key e he
  have hmem : ⁅d, e⁆ ∈ Gset f DW V := by
    refine (Set.ext_iff.1 hset ⁅d, e⁆).2 ⟨fun r => ?_, fun x hx => ?_⟩
    · rw [Derivation.commutator_apply, k1 r, k2 r, map_zero, map_zero, sub_zero]
    · rw [Derivation.commutator_apply]
      exact Ideal.sub_mem _ (p1 _ (p2 x hx)) (p2 _ (p1 x hx))
  exact Submodule.subset_span hmem

private theorem natCast_isUnit_stalk [CharZero k] (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (w : W)
    (m : ℕ) (hm : m ≠ 0) : IsUnit (m : W.presheaf.stalk w) := by
  let ψ : k →+* W.presheaf.stalk w :=
    (W.presheaf.germ ⊤ w trivial).hom.comp
      (((f ≫ sB).appTop).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  have : (m : W.presheaf.stalk w) = ψ (m : k) := (map_natCast ψ m).symm
  rw [this]
  exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 hm)).map ψ

private theorem map_eq_top_iff_not_le_comap {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing S] (φ : R →+* S) (J : Ideal R) :
    Ideal.map φ J = ⊤ ↔ ¬ J ≤ Ideal.comap φ (IsLocalRing.maximalIdeal S) := by
  rw [← Ideal.map_le_iff_le_comap]
  refine ⟨fun h h2 => ?_, fun h => by_contra fun h2 => h (IsLocalRing.le_maximalIdeal h2)⟩
  rw [h] at h2
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 h2)

private theorem Aid_le_and_not_le_of_logOrder_eq {X : W.IdealSheafData} {w : W}
    {V : W.affineOpens} {P : Ideal Γ(W, V.1)} {b : ℕ} (hb : logOrder f DW X w = b)
    (hS : ∀ a : ℕ, IdealSheafData.stalk (logDerivativeIdeal f DW a X) w = ⊤ ↔
      ¬ Aid f DW X a V ≤ P) :
    (∀ a < b, Aid f DW X a V ≤ P) ∧ ¬ Aid f DW X b V ≤ P := by
  have hlt : ∀ a < b, Aid f DW X a V ≤ P := by
    intro a ha
    by_contra hcon
    have h2 : logOrder f DW X w ≤ (a : ℕ∞) := iInf₂_le a ((hS a).2 hcon)
    rw [hb] at h2
    have := Nat.cast_le.1 h2
    omega
  refine ⟨hlt, fun hcon => ?_⟩
  have hge : ((b + 1 : ℕ) : ℕ∞) ≤ logOrder f DW X w := by
    refine le_iInf₂ fun a ha => ?_
    have hna : ¬ Aid f DW X a V ≤ P := (hS a).1 ha
    have hab : b + 1 ≤ a := by
      by_contra hle
      have hle' : a ≤ b := by omega
      rcases hle'.lt_or_eq with h | h
      · exact hna (hlt a h)
      · rw [h] at hna
        exact hna hcon
    exact_mod_cast hab
  rw [hb] at hge
  have := Nat.cast_le.1 hge
  omega

private theorem exists_word_not_mem {X : W.IdealSheafData} {V : W.affineOpens}
    {P : Ideal Γ(W, V.1)} {b : ℕ} (hlow : ∀ g ∈ X.ideal V, gen (Mmod f DW V) b g ≤ P)
    (hbtop : ¬ Aid f DW X b V ≤ P) :
    ∃ g ∈ X.ideal V, ∃ v : Fin b → Derivation ℤ Γ(W, V.1) Γ(W, V.1),
      (∀ i, v i ∈ Mmod f DW V) ∧ wd v g ∉ P := by
  by_contra hcon
  push Not at hcon
  apply hbtop
  refine Ideal.span_le.2 ?_
  rintro z ⟨l, hl, hdl, g, hg, rfl⟩
  have hl' : ∀ i : Fin l.length, l.get i ∈ Mmod f DW V := fun i =>
    Submodule.subset_span (hdl _ (List.get_mem l i))
  have hz : l.foldr (fun d h => d h) g = wd l.get g := by
    rw [wd, List.ofFn_get]
  rw [hz]
  rcases hl.lt_or_eq with h | h
  · exact hlow g hg (gen_mono _ (Nat.succ_le_of_lt h) g (wd_mem_gen _ hl' g))
  · have key : ∀ (m : ℕ) (v : Fin m → Derivation ℤ Γ(W, V.1) Γ(W, V.1)),
        (∀ i, v i ∈ Mmod f DW V) → m = b → wd v g ∈ P := by
      rintro m v hv rfl
      exact hcon g hg v hv
    exact key _ _ hl' h

private theorem iter_mem_Aid {I : W.IdealSheafData} {V : W.affineOpens}
    {δ : Derivation ℤ Γ(W, V.1) Γ(W, V.1)} (hδ : δ ∈ Mmod f DW V) (m : ℕ)
    {g : Γ(W, V.1)} (hg : g ∈ I.ideal V) : (⇑δ)^[m] g ∈ Aid f DW I m V := by
  have h1 := foldr_mem_Aid (f := f) (DW := DW) (I := I) (a := 0) (V := V)
    (l := List.replicate m δ)
    (fun d hd => by rw [List.eq_of_mem_replicate hd]; exact hδ)
    (ideal_le_Aid (f := f) (DW := DW) I 0 V hg)
  rw [List.length_replicate, zero_add] at h1
  have h2 : (List.replicate m δ).foldr (fun d h => d h) g = (⇑δ)^[m] g := by
    rw [← wd_const, wd, List.ofFn_const]
  rwa [h2] at h1

end Bridge

end LogOrderPowAux

open LogOrderPowAux DerivCompAux in
private theorem logOrder_pow_le {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) (X : W.IdealSheafData) (n : ℕ)
    (w : W) (b : ℕ) (hb : logOrder f DW X w = b) :
    logOrder f DW (X ^ n) w ≤ ((n * b : ℕ) : ℕ∞) := by
  obtain ⟨V, hx, R, hV, hst⟩ := stalk_data hW w
  set φ := (W.presheaf.germ V.1 w hx).hom
  set P : Ideal Γ(W, V.1) := Ideal.comap φ (IsLocalRing.maximalIdeal (W.presheaf.stalk w))
  haveI hP : P.IsPrime := inferInstance
  have htop_iff : ∀ J : Ideal Γ(W, V.1), Ideal.map φ J = ⊤ ↔ ¬ J ≤ P := fun J =>
    map_eq_top_iff_not_le_comap φ J
  have hchar : ∀ m : ℕ, m ≠ 0 → (m : Γ(W, V.1)) ∉ P := by
    intro m hm hmem
    have h1 : φ (m : Γ(W, V.1)) ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk w) := hmem
    rw [map_natCast] at h1
    exact (IsLocalRing.notMem_maximalIdeal.2 (natCast_isUnit_stalk sB f w m hm)) h1
  have hS : ∀ (I : W.IdealSheafData) (a : ℕ),
      IdealSheafData.stalk (logDerivativeIdeal f DW a I) w = ⊤ ↔ ¬ Aid f DW I a V ≤ P := by
    intro I a
    rw [hst, htop_iff]
  obtain ⟨hlt, hbtop⟩ := Aid_le_and_not_le_of_logOrder_eq hb fun a => hS X a
  have hM : ∀ d ∈ Mmod f DW V, ∀ e ∈ Mmod f DW V, ⁅d, e⁆ ∈ Mmod f DW V :=
    fun d hd e he => Mmod_bracket hV hd he
  have hlow : ∀ g ∈ X.ideal V, gen (Mmod f DW V) b g ≤ P := by
    intro g hg
    refine Ideal.span_le.2 ?_
    rintro z ⟨j, hj, v, hv, rfl⟩
    have h1 : wd v g ∈ Aid f DW X (0 + (List.ofFn v).length) V :=
      foldr_mem_Aid (f := f) (DW := DW) (I := X) (a := 0) (V := V) (l := List.ofFn v)
        (fun d hd => by
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
          exact hv i)
        (ideal_le_Aid (f := f) (DW := DW) X 0 V hg)
    rw [List.length_ofFn, zero_add] at h1
    exact hlt j hj h1
  obtain ⟨g, hg, v, hv, hne⟩ := exists_word_not_mem hlow hbtop
  obtain ⟨δ, hδM, hδ⟩ := exists_pow_word (Mmod f DW V) hM P hchar (hlow g hg) v hv hne n
  have hgn : g ^ n ∈ (X ^ n).ideal V := by
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Ideal.pow_mem_pow hg n
  have hfin : ¬ Aid f DW (X ^ n) (n * b) V ≤ P := fun h =>
    hδ (h (iter_mem_Aid hδM (n * b) hgn))
  exact iInf₂_le (n * b) ((hS (X ^ n) (n * b)).2 hfin)

open LogOrderPowAux DerivCompAux in
private theorem logOrder_one_le {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) (w : W) :
    logOrder f DW (1 : W.IdealSheafData) w ≤ 0 := by
  obtain ⟨V, hx, R, hV, hst⟩ := stalk_data hW w
  have h0 : (1 : W.IdealSheafData).ideal V = ⊤ := by simp
  have hA : Aid f DW (1 : W.IdealSheafData) 0 V = ⊤ :=
    top_le_iff.1 (h0 ▸ ideal_le_Aid (f := f) (DW := DW) 1 0 V)
  have h : IdealSheafData.stalk (logDerivativeIdeal f DW 0 (1 : W.IdealSheafData)) w = ⊤ := by
    rw [hst, hA, Ideal.map_top]
  have h2 : logOrder f DW (1 : W.IdealSheafData) w ≤ ((0 : ℕ) : ℕ∞) := iInf₂_le 0 h
  rwa [Nat.cast_zero] at h2

/-- *The log order of a power*: on a log smooth `B`-scheme `(W, D_W, f)` over a field of
characteristic zero, the relative logarithmic order of the power `𝒳 ^ n` of an ideal sheaf `𝒳` at
a point `w` is `n` times the relative logarithmic order of `𝒳` at `w`. -/
@[mmp "lem_tzn1_mk_log_order_power"]
public theorem IsLogSmoothOver.logOrder_pow {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) (X : W.IdealSheafData) (n : ℕ)
    (w : W) :
    logOrder f DW (X ^ n) w = n * logOrder f DW X w := by
  have hge : (n : ℕ∞) * logOrder f DW X w ≤ logOrder f DW (X ^ n) w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc ((n + 1 : ℕ) : ℕ∞) * logOrder f DW X w
          = n * logOrder f DW X w + logOrder f DW X w := by push_cast; ring
        _ ≤ logOrder f DW (X ^ n) w + logOrder f DW X w := add_le_add_left ih _
        _ ≤ logOrder f DW (X ^ n * X) w := le_logOrder_mul h (X ^ n) X w
  refine le_antisymm ?_ hge
  by_cases htop : logOrder f DW X w = ⊤
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero]
      simpa using logOrder_one_le h w
    · rw [htop, ENat.mul_top (Nat.cast_ne_zero.2 hn.ne')]
      exact le_top
  · obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 htop
    have := logOrder_pow_le h X n w b hb.symm
    rw [← hb]
    simpa using this

end MMP

end
