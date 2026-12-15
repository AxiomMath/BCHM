module
public import Mathlib
public import MMP.Attr

/-!
# Iterated derivatives of elements of a spanned ideal

Let `R` be a commutative semiring, `A` a commutative `R`-algebra, `E` a set of `R`-derivations of
`A` and `G` a subset of `A`. If `h ∈ Ideal.span G` and `δ₁, …, δⱼ ∈ Submodule.span A E`, then
`δ₁(δ₂(⋯ δⱼ(h)⋯))` lies in the ideal of `A` spanned by all `e₁(e₂(⋯ eₖ(g)⋯))` with `k ≤ j`,
`e₁, …, eₖ ∈ E` and `g ∈ G`.

## Main results

* `Derivation.foldr_apply_mem_span_foldr`: for `h ∈ Ideal.span G` and a list `l` of elements of
  `Submodule.span A E`, `l.foldr (fun δ x ↦ δ x) h` lies in the ideal spanned by all
  `l'.foldr (fun e x ↦ e x) g` with `l'` a list of elements of `E` of length at most `l.length` and
  `g ∈ G`.

## Implementation notes

* An iterated derivative `δ₁(δ₂(⋯ δⱼ(h)⋯))` is written as `List.foldr` over `[δ₁, …, δⱼ]`.
* `Derivation.foldr_apply_mem_span_foldr` is stated for `R`-derivations of a commutative
  `R`-algebra `A`. Absolute derivations of a commutative ring `A` are exactly its `ℤ`-derivations,
  so taking `R = ℤ` covers absolute derivations.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

namespace MMP

private def genSet {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (E : Set (Derivation R A A)) (G : Set A) (k : ℕ) : Set A :=
  {s | ∃ l' : List (Derivation R A A), l'.length ≤ k ∧ (∀ e ∈ l', e ∈ E) ∧
        ∃ g ∈ G, l'.foldr (fun e x ↦ e x) g = s}

private lemma genSet_mono {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (E : Set (Derivation R A A)) (G : Set A) {k m : ℕ} (hkm : k ≤ m) :
    Ideal.span (genSet E G k) ≤ Ideal.span (genSet E G m) := by
  apply Ideal.span_mono
  rintro s ⟨l', h1, h2, g, hg⟩
  exact ⟨l', h1.trans hkm, h2, g, hg⟩

private lemma apply_mem_genSet {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (E : Set (Derivation R A A)) (G : Set A) (k : ℕ) :
    ∀ δ ∈ Submodule.span A E, ∀ x ∈ Ideal.span (genSet E G k),
      δ x ∈ Ideal.span (genSet E G (k + 1)) := by
  intro δ hδ
  induction hδ using Submodule.span_induction with
  | mem e he =>
    intro x hx
    induction hx using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨l', h1, h2, g, hg, rfl⟩ := hs
      apply Ideal.subset_span
      refine ⟨e :: l', by simpa using h1, ?_, g, hg, rfl⟩
      intro e' he'
      rcases List.mem_cons.1 he' with rfl | h
      · exact he
      · exact h2 e' h
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a y hy hy' =>
      have : e (a • y) = a • e y + y • e a := Derivation.leibniz e a y
      rw [this]
      refine add_mem (Ideal.mul_mem_left _ _ hy') ?_
      exact Ideal.mul_mem_right _ _ (genSet_mono E G (Nat.le_succ k) hy)
  | zero => intro x _; simp
  | add D1 D2 _ _ h1 h2 =>
    intro x hx
    rw [Derivation.add_apply]; exact add_mem (h1 x hx) (h2 x hx)
  | smul c D _ hD =>
    intro x hx
    rw [Derivation.smul_apply]; exact Ideal.mul_mem_left _ _ (hD x hx)

/-- If `h ∈ Ideal.span G` and every derivation in the list `l = [δ₁, …, δⱼ]` lies in
`Submodule.span A E`, then `δ₁(δ₂(⋯ δⱼ(h)⋯))` lies in the ideal spanned by all `e₁(e₂(⋯ eₖ(g)⋯))`
with `k ≤ j`, `e₁, …, eₖ ∈ E` and `g ∈ G`. -/
@[mmp "lem_tzn1_derivative_ideal_generators_algebra"]
public theorem Derivation.foldr_apply_mem_span_foldr {R A : Type*} [CommSemiring R]
    [CommSemiring A] [Algebra R A] (E : Set (Derivation R A A)) (G : Set A) {h : A}
    (hh : h ∈ Ideal.span G) (l : List (Derivation R A A))
    (hl : ∀ δ ∈ l, δ ∈ Submodule.span A E) :
    l.foldr (fun δ x ↦ δ x) h ∈ Ideal.span
      {s | ∃ l' : List (Derivation R A A), l'.length ≤ l.length ∧ (∀ e ∈ l', e ∈ E) ∧
        ∃ g ∈ G, l'.foldr (fun e x ↦ e x) g = s} := by
  induction l with
  | nil =>
    refine Ideal.span_mono ?_ hh
    intro g hg
    exact ⟨[], by simp, by simp, g, hg, rfl⟩
  | cons δ l ih =>
    have ih' := ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))
    exact apply_mem_genSet E G l.length δ (hl δ List.mem_cons_self) _ ih'

end MMP
