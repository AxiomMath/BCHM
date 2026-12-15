module
public import Mathlib
public import MMP.Attr
public import MMP.LinearAlgebra.LatticePairing

/-!
# The barycentric chambers are unimodular

Let `e₁, …, eₙ` be a basis of a lattice `N`, let `0 ≤ c ≤ n`, and let `π` be a permutation of
`{1, …, c}`. For `K ⊆ {1, …, n}` write `e_K = ∑_{k ∈ K} e_k`. Then the vectors
`f_l = e_{π({l, …, c})}` for `1 ≤ l ≤ c`, together with `e_{c+1}, …, eₙ`, form a basis of `N`:
in the basis `e_{π(1)}, …, e_{π(c)}` the `f_l` have a unitriangular matrix, and explicitly
`e_{π(l)} = f_l - f_{l+1}` for `l < c` and `e_{π(c)} = f_c`.

## Main results

* `Module.Basis.exists_barycentric_basis`: the family `f₁, …, f_c, e_{c+1}, …, eₙ` is a basis
  of `N`.

## Implementation notes

The statement is proved for a free module over an arbitrary ring `R`, the case of a lattice being
`R = ℤ`. Indices are shifted to start at `0`: the basis is `e : Module.Basis (Fin n) R N`, the
permutation is `π : Equiv.Perm (Fin c)`, the vector `e_{π(k)}` is `e (Fin.castLE hc (π k))`, and
the `i`-th vector of the new basis is `∑_{k ≥ i} e_{π(k)}` for `i < c` and `e i` for `i ≥ c`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11]
-/

open Finset

@[expose] public section

namespace MMP

private lemma exists_perm_ext {n c : ℕ} (hc : c ≤ n) (π : Equiv.Perm (Fin c)) :
    ∃ σ : Equiv.Perm (Fin n), (∀ k : Fin c, σ (Fin.castLE hc k) = Fin.castLE hc (π k)) ∧
      ∀ i : Fin n, c ≤ i.val → σ i = i := by
  let f : Fin n → Fin n := fun i =>
    if h : i.val < c then Fin.castLE hc (π ⟨i, h⟩) else i
  have inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val < c <;> by_cases hb : b.val < c <;>
      simp only [f, ha, hb, dif_pos, dif_neg, not_false_eq_true] at hab
    · have := π.injective (Fin.castLE_injective hc hab)
      exact Fin.ext (by simpa using congrArg Fin.val this)
    · have := congrArg Fin.val hab
      simp at this
      omega
    · have := congrArg Fin.val hab
      simp at this
      omega
    · exact hab
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), ?_, ?_⟩
  · intro k
    simp [f]
  · intro i hi
    simp [f, not_lt.2 hi]

private def ext0 {N : Type*} [Zero N] {n : ℕ} (E : Fin n → N) (m : ℕ) : N :=
  if h : m < n then E ⟨m, h⟩ else 0

private lemma core {R N : Type*} [Ring R] [AddCommGroup N] [Module R N] {n c : ℕ}
    (E : _root_.Module.Basis (Fin n) R N) (hc : c ≤ n) :
    ∃ b : _root_.Module.Basis (Fin n) R N, ∀ i : Fin n,
      b i = if (i : ℕ) < c then ∑ k ∈ Ico (i : ℕ) c, ext0 (fun j => E j) k else E i := by
  set E' : ℕ → N := ext0 (fun j => E j) with hE'def
  have hE' : ∀ i : Fin n, E' i.val = E i := by intro i; simp [E', ext0]
  have hE'0 : ∀ m, n ≤ m → E' m = 0 := by intro m hm; simp [E', ext0, not_lt.2 hm]
  set V : ℕ → N := fun m => ∑ k ∈ Ico m c, E' k with hV
  have hV0 : ∀ m, c ≤ m → V m = 0 := by
    intro m hm; simp [V, Ico_eq_empty_of_le hm]
  have hVs : ∀ m, m < c → V m = E' m + V (m + 1) := by
    intro m hm; simp only [V]; exact Finset.sum_eq_sum_Ico_succ_bot hm _
  set v' : ℕ → N := fun m => if m < c then V m else E' m with hv'
  set T : N →ₗ[R] N := E.constr ℕ (fun i => v' i.val) with hTdef
  set S : N →ₗ[R] N := E.constr ℕ (fun k => E' k.val - if k.val + 1 < c then E' (k.val + 1) else 0)
    with hSdef
  have hT : ∀ m, T (E' m) = v' m := by
    intro m
    by_cases hm : m < n
    · have := hE' ⟨m, hm⟩
      simp only at this
      rw [this]; simp [T]
    · rw [hE'0 m (not_lt.1 hm)]
      have : ¬ m < c := fun h => hm (lt_of_lt_of_le h hc)
      simp [v', this, hE'0 m (not_lt.1 hm)]
  have hS : ∀ m, m < n → S (E' m) = E' m - if m + 1 < c then E' (m + 1) else 0 := by
    intro m hm
    have := hE' ⟨m, hm⟩
    simp only at this
    rw [this]; simp [S]
    rw [this]
  have hSV : ∀ d m, m + d = c → S (V m) = if m < c then E' m else 0 := by
    intro d
    induction d with
    | zero =>
      intro m hm
      simp at hm
      subst hm
      simp [hV0 m le_rfl]
    | succ d ih =>
      intro m hm
      have hmc : m < c := by omega
      have h1 := ih (m + 1) (by omega)
      rw [hVs m hmc, map_add, h1, hS m (lt_of_lt_of_le hmc hc)]
      simp only [hmc, if_true]
      abel
  have hST : S ∘ₗ T = LinearMap.id := by
    apply E.ext
    intro i
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [← hE' i, hT, hv']
    by_cases hi : i.val < c
    · simp only [hi, if_true]
      rw [hSV (c - i.val) i.val (by omega)]
      simp [hi]
    · simp only [hi, if_false]
      rw [hS i.val i.isLt]
      have : ¬ i.val + 1 < c := by omega
      simp [hi, this]
  have hTS : T ∘ₗ S = LinearMap.id := by
    apply E.ext
    intro k
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [← hE' k, hS k.val k.isLt, map_sub, hT]
    by_cases hk : k.val < c
    · by_cases hk1 : k.val + 1 < c
      · simp only [hk1, if_true, hT, hv', hk, hVs k.val hk]
        abel
      · simp only [hk1, if_false, hv', hk, hVs k.val hk, hV0 (k.val + 1) (not_lt.1 hk1)]
        simp
    · have : ¬ k.val + 1 < c := by omega
      simp [this, hv', hk]
  refine ⟨E.map (LinearEquiv.ofLinear T S hTS hST), ?_⟩
  intro i
  simp only [Module.Basis.map_apply, LinearEquiv.ofLinear_apply]
  rw [← hE' i, hT, hv']

/-- Let `e` be a basis of `N` indexed by `Fin n`, `c ≤ n` and `π` a permutation of `Fin c`.
Then the vectors `∑_{k ≥ i} e (π k)` for `i < c`, together with `e i` for `c ≤ i < n`, form a
basis of `N`. -/
@[mmp "lem_tsr_res2_barycentric_basis"]
public theorem Module.Basis.exists_barycentric_basis {R N : Type*} [Ring R] [AddCommGroup N]
    [Module R N] {n c : ℕ} (e : _root_.Module.Basis (Fin n) R N) (hc : c ≤ n)
    (π : Equiv.Perm (Fin c)) :
    ∃ b : _root_.Module.Basis (Fin n) R N, ∀ i : Fin n,
      b i = if h : (i : ℕ) < c then ∑ k ∈ Ici (⟨i, h⟩ : Fin c), e (Fin.castLE hc (π k))
        else e i := by
  obtain ⟨σ, hσ1, hσ2⟩ := exists_perm_ext hc π
  obtain ⟨b, hb⟩ := core (e.reindex σ.symm) hc
  refine ⟨b, fun i => ?_⟩
  rw [hb]
  by_cases h : (i : ℕ) < c
  · simp only [h, dif_pos, if_true]
    symm
    apply Finset.sum_nbij (fun k : Fin c => (k : ℕ))
    · intro k hk
      simp only [Finset.mem_Ici, Fin.le_def] at hk
      simp only [Finset.mem_Ico]
      exact ⟨hk, k.isLt⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro m hm
      simp only [Finset.coe_Ico, Set.mem_Ico] at hm
      exact ⟨⟨m, hm.2⟩, by simp [Fin.le_def, hm.1], rfl⟩
    · intro k _
      have hk : (k : ℕ) < n := lt_of_lt_of_le k.isLt hc
      simp only [ext0, hk, dif_pos]
      have := hσ1 k
      have hk' : (⟨(k : ℕ), hk⟩ : Fin n) = Fin.castLE hc k := rfl
      simp [hk', this]
  · simp only [h, dif_neg, not_false_eq_true]
    simp [hσ2 i (not_lt.1 h)]

end MMP

end
