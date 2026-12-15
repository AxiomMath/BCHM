module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.FormalCompletion.GradedLocalModel

/-!
# Almost all graded pieces of the graded local model lie in a power of `𝔫`

Let `A = 𝒪_{V,b} ⊗_{k[ℕ^r]} k[Q] = ⨁_{c ∈ Γ_f} A_c` be the graded local model of a toroidal chart
(`ToroidalChartOverBase.gradedLocalModel`) and `𝔫 = 𝔪_b A + (χ^q : 0 ≠ q ∈ Q)`. For every `N`,
all but finitely many classes `c ∈ Γ_f` satisfy `A_c ⊆ 𝔫^N`.

Indeed, let `g_1, …, g_t` be nonzero generators of the finitely generated monoid `Q`. Only
finitely many `q ∈ Q` are sums of fewer than `N` of the `g_k`, so only finitely many classes
contain such a `q`. For any other class `c`, every `q ∈ Q_c` is a sum of at least `N` of the
`g_k`, so `χ^q` is a product of at least `N` elements `χ^{g_k}` of `𝔫` and lies in `𝔫^N`; hence
so does the `𝒪_{V,b}`-span `A_c` of these monomials.

## Main results

* `ToroidalChartOverBase.finite_setOf_not_gradedLocalModel_le_pow`: for every `N`, the set of
  classes `c` with `A_c ⊄ 𝔫^N` is finite.

## Implementation notes

* [ATW_relative] states the result for exact sharp charts. Only the finite generation of the toric
  monoid `Q` is needed, so the result is stated for an arbitrary toroidal chart; for a sharp chart
  `c` it applies to `c.toToroidalChartOverBase`. It is also stated for every `N : ℕ`, the case
  `N = 0` being trivial since `𝔫 ^ 0 = ⊤`.
* As in `ToroidalChartOverBase.gradedLocalModel`, `𝒪_{V,b}` is the stalk `𝒪_{B,b}`, `A` is the
  quotient of the monoid algebra `𝒪_{B,b}[Q]` by the relations `χ^{θ(e_i)} = u_i`, and
  `𝔫 = Ideal.map (algebraMap 𝒪_{B,b} A) 𝔪_b ⊔ Ideal.span {χ^q : q ≠ 0}`. The inclusion
  `A_c ⊆ 𝔫^N A` is the inclusion of `𝒪_{B,b}`-submodules
  `A_c ≤ (𝔫 ^ N).restrictScalars 𝒪_{B,b}`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

private lemma exists_finite_set_mem_pow {Q A : Type*} [AddCommMonoid Q] [AddMonoid.FG Q]
    [CommSemiring A] (I : Ideal A) (χ : Q → A) (hadd : ∀ a b, χ (a + b) = χ a * χ b)
    (hI : ∀ q, q ≠ 0 → χ q ∈ I) (N : ℕ) :
    ∃ S : Set Q, S.Finite ∧ ∀ q, q ∉ S → χ q ∈ I ^ N := by
  obtain ⟨s, hs⟩ := (inferInstance : AddMonoid.FG Q).out
  have key : ∀ q : Q, q = 0 ∨ ∃ g ∈ s, g ≠ 0 ∧ ∃ q', q = g + q' := by
    intro q
    have hq : q ∈ AddSubsemigroup.closure (s : Set Q) := by rw [hs]; trivial
    induction hq using AddSubsemigroup.closure_induction with
    | mem x hx =>
      by_cases h : x = 0
      · exact Or.inl h
      · exact Or.inr ⟨x, hx, h, 0, by simp⟩
    | add x y _ _ hx hy =>
      rcases hx with rfl | ⟨g, hg, hg0, q', rfl⟩
      · simpa using hy
      · exact Or.inr ⟨g, hg, hg0, q' + y, by rw [add_assoc]⟩
  induction N with
  | zero => exact ⟨∅, Set.finite_empty, fun q _ => by simp⟩
  | succ N ih =>
    obtain ⟨S, hS, h⟩ := ih
    refine ⟨insert 0 (Set.image2 (· + ·) (s : Set Q) S), ?_, ?_⟩
    · exact (Set.Finite.image2 _ s.finite_toSet hS).insert 0
    · intro q hq
      rw [Set.mem_insert_iff, not_or] at hq
      rcases key q with h0 | ⟨g, hg, hg0, q', rfl⟩
      · exact absurd h0 hq.1
      · have : q' ∉ S := fun hq' => hq.2 ⟨g, hg, q', hq', rfl⟩
        rw [hadd, pow_succ']
        exact Ideal.mul_mem_mul (hI g hg0) (h q' this)

/-- In the graded local model `A = ⨁_c A_c` of a toroidal chart, with
`𝔫 = 𝔪_b A + (χ^q : 0 ≠ q ∈ Q)`, for every `N` all but finitely many classes `c ∈ Γ_f`
satisfy `A_c ⊆ 𝔫^N`. -/
@[mmp "lem_tzn1_or_formal_grading_tail"]
public theorem ToroidalChartOverBase.finite_setOf_not_gradedLocalModel_le_pow {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (N : ℕ) :
    {γ | ¬ c.gradedLocalModel γ ≤
      ((Ideal.map (algebraMap (B.presheaf.stalk (f.base w)) _)
          (IsLocalRing.maximalIdeal (B.presheaf.stalk (f.base w))) ⊔
        Ideal.span ((fun q ↦ Ideal.Quotient.mk _
          (AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q q)) '' {q | q ≠ 0})) ^ N
        ).restrictScalars (B.presheaf.stalk (f.base w))}.Finite := by
  classical
  obtain ⟨S, hS, hSq⟩ := exists_finite_set_mem_pow (Q := c.Q)
    (A := AddMonoidAlgebra (B.presheaf.stalk (f.base w)) c.Q ⧸
          Ideal.span (Set.range fun i : Fin c.r ↦
            AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q (c.θ (Finsupp.single ⟨i⟩ 1)) -
              algebraMap (B.presheaf.stalk (f.base w)) (AddMonoidAlgebra _ c.Q)
                (B.presheaf.germ c.V (f.base w) c.isBaseChart.mem (c.u i))))
    (Ideal.map (algebraMap (B.presheaf.stalk (f.base w)) _)
          (IsLocalRing.maximalIdeal (B.presheaf.stalk (f.base w))) ⊔
        Ideal.span ((fun q ↦ Ideal.Quotient.mk _
          (AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q q)) '' {q | q ≠ 0}))
    (fun q ↦ Ideal.Quotient.mk _
          (AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q q))
    (fun a b ↦ by
      rw [← map_mul]
      congr 1
      simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single])
    (fun q hq ↦ Ideal.mem_sup_right (Ideal.subset_span ⟨q, hq, rfl⟩)) N
  refine (hS.image fun q ↦ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q) :
    Algebra.GrothendieckAddGroup c.Q ⧸
        (AddCommGroup.torsion (Algebra.GrothendieckAddGroup c.Q ⧸
          (Algebra.GrothendieckAddGroup.lift
            ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range)).comap
          (QuotientAddGroup.mk' _))).subset ?_
  intro γ hγ
  by_contra hmem
  apply hγ
  unfold ToroidalChartOverBase.gradedLocalModel
  rw [Submodule.span_le]
  rintro _ ⟨q, hq, rfl⟩
  have hqS : q ∉ S := fun h ↦ hmem ⟨q, h, hq⟩
  exact hSq q hqS

end MMP
