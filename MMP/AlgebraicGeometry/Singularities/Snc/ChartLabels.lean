module
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart

/-!
# Labels of an snc chart of a sum of prime and effective divisors

Let `B` be a smooth variety, `I` a finite set, `D_i` (`i ∈ I`) prime divisors and `H_{ij}`
(`i ∈ I`, `1 ≤ j ≤ n`) effective divisors on `B` such that
`G = ∑_i D_i + ∑_{i,j} H_{ij}` is a reduced snc divisor and any two distinct components of each
`H_{ij}` are disjoint. Let `(q : V ⟶ B, b'', z, λ)` be an snc chart of `(B, G)` at `b` with `r`
coordinates. Every label `λ(l)` is a component of the reduced divisor `G`, so it is either exactly
one `D_i` or a component of exactly one `H_{ij}`. Recording which, we get a map
`κ : {1, …, r} → I × {0, 1, …, n}`, with `κ(l) = (i, 0)` when `λ(l) = D_i` and `κ(l) = (i, j)`
when `λ(l)` is a component of `H_{ij}`. It is injective: two labels in the same `H_{ij}` both
pass through `b`, so they meet, hence coincide.

## Main results

* `IsSNCChart.exists_injective_labelIndex`: the injective map `κ`.

## Implementation notes

* The indices `1 ≤ j ≤ n` of `H_{ij}` are `j : Fin n`, and `{0, 1, …, n}` is `Fin (n + 1)`, with
  `H_{ij}` sent to `j.succ`; the index `0` is reserved for `D_i`.
* "`λ(l)` is a component of `H_{ij}`" is `(λ l).1 ∈ (H i j).support`.
* The point `b` need not be closed: the argument only uses that the labels pass through `b`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- Counting the coefficient of a component `P` of a reduced divisor
`∑ i, D i + ∑ i j, H i j` with `H i j` effective: exactly one summand contains `P`. -/
private theorem exists_labelIndex_aux {X : Type*} {I : Type*} [Fintype I] {n : ℕ} (D : I → X)
    (H : I → Fin n → (X →₀ ℤ)) (G : X →₀ ℤ)
    (hG : G = ∑ i, Finsupp.single (D i) 1 + ∑ i, ∑ j, H i j)
    (hH0 : ∀ i j, 0 ≤ H i j) (P : X) (hP : G P = 1) :
    ∃ κ : I × Fin (n + 1), (∀ i, P = D i ↔ κ = (i, 0)) ∧
      (∀ i (j : Fin n), P ∈ (H i j).support ↔ κ = (i, j.succ)) := by
  classical
  let f : I × Fin (n + 1) → ℤ := fun p =>
    Fin.cases (motive := fun _ => ℤ) (if D p.1 = P then 1 else 0) (fun j => H p.1 j P) p.2
  have hf0 : ∀ p, 0 ≤ f p := by
    rintro ⟨i, j⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [f, Fin.cases_zero]; split_ifs <;> norm_num
    · simpa [f] using hH0 i j P
  have hsum : ∑ p, f p = 1 := by
    rw [← hP, hG, Fintype.sum_prod_type]
    simp only [Finsupp.coe_add, Finsupp.finset_sum_apply, Pi.add_apply, Finsupp.single_apply,
      Fin.sum_univ_succ, f, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib]
  have hex : ∃ p, f p ≠ 0 := by
    by_contra h
    have h' : ∀ p, f p = 0 := fun p => by_contra (fun hh => h ⟨p, hh⟩)
    simp [h'] at hsum
  obtain ⟨p0, hp0⟩ := hex
  have huniq : ∀ q, f q ≠ 0 → q = p0 := by
    intro q hq
    by_contra hne
    have h1 : f p0 + f q ≤ ∑ p, f p := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ {p0, q})
        (fun p _ _ => hf0 p)
      rwa [Finset.sum_pair (Ne.symm hne)] at this
    have := hf0 p0
    have := hf0 q
    omega
  refine ⟨p0, fun i => ?_, fun i j => ?_⟩
  · constructor
    · intro h
      symm
      apply huniq
      simp [f, h]
    · intro h
      subst h
      simpa [f, eq_comm] using hp0
  · constructor
    · intro h
      symm
      apply huniq
      simp only [f, Fin.cases_succ]
      simpa using h
    · intro h
      subst h
      simpa [f] using hp0

/-- **Labels of an snc chart.** If `G = ∑_i D_i + ∑_{i,j} H_{ij}` is a reduced snc divisor, the
`H_{ij}` effective with pairwise disjoint components, and `(q, b'', z, λ)` is an snc chart of
`(B, G)` at `b`, then there is an injective `κ : Fin r → I × Fin (n + 1)` with
`λ(l) = D_i ↔ κ(l) = (i, 0)` and `λ(l) ∈ H_{ij} ↔ κ(l) = (i, j + 1)`. -/
@[mmp "lem_tsr_ak_kummer_local_labels"]
public theorem IsSNCChart.exists_injective_labelIndex
    {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {I : Type*} [Fintype I] {n : ℕ} (D : I → Mori.PrimeDivisor B)
    (H : I → Fin n → Divisor B) (G : Divisor B)
    (hG : G = ∑ i, Finsupp.single (D i) 1 + ∑ i, ∑ j, H i j) (hBG : IsSNCPair sB G)
    (hH0 : ∀ i j, 0 ≤ H i j)
    (hHsm : ∀ i j, ∀ E ∈ (H i j).support, ∀ E' ∈ (H i j).support, E ≠ E' →
      Disjoint E.support E'.support)
    {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b'' : V} {r : ℕ}
    {z : Fin r → Γ(V, ⊤)} {lab : Fin r → {E : Mori.PrimeDivisor B // E ∈ G.support ∧ b ∈ E.support}}
    (hc : IsSNCChart sB G b q b'' z lab) :
    ∃ κ : Fin r → I × Fin (n + 1), Function.Injective κ ∧
      (∀ l i, (lab l).1 = D i ↔ κ l = (i, 0)) ∧
      (∀ l i (j : Fin n), (lab l).1 ∈ (H i j).support ↔ κ l = (i, j.succ)) := by
  have hP : ∀ l, G (lab l).1 = 1 := fun l =>
    (hBG.isSNCDivisor.1 (lab l).1).resolve_left (Finsupp.mem_support_iff.mp (lab l).2.1)
  choose κ hκ using fun l => exists_labelIndex_aux D H G hG hH0 (lab l).1 (hP l)
  refine ⟨κ, ?_, fun l i => (hκ l).1 i, fun l i j => (hκ l).2 i j⟩
  intro l l' hll
  apply hc.injective
  apply Subtype.ext
  have key : ∀ (i : I) (j : Fin (n + 1)), κ l = (i, j) → κ l' = (i, j) →
      (lab l).1 = (lab l').1 := by
    intro i j h h'
    refine Fin.cases ?_ (fun j => ?_) j h h'
    · intro h h'
      exact ((hκ l).1 i |>.mpr h).trans ((hκ l').1 i |>.mpr h').symm
    · intro h h'
      by_contra hne
      have h1 := ((hκ l).2 i j).mpr h
      have h2 := ((hκ l').2 i j).mpr h'
      exact Set.disjoint_left.mp (hHsm i j _ h1 _ h2 hne) (lab l).2.2 (lab l').2.2
  exact key _ _ rfl hll.symm

end MMP
