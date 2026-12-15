module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.RegularEmbedding.ConesBlowups
public import MMP.AlgebraicGeometry.ProjectiveSpectrum.ConeAlgebraGeneration

/-!
Helpers of card `lem_tzn1_qt_proj_projective_pieces_finite`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_proj_projective_pieces_finite` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_proj_projective_pieces_finite

universe u

open CategoryTheory AlgebraicGeometry Opposite Stacks.RelativeProj




/-- In a graded commutative ring that is a finitely generated algebra over its degree-zero part,
every homogeneous piece is spanned over the degree-zero part by finitely many elements. -/
theorem exists_finset_span_piece {S σ : Type*} [CommRing S] [SetLike σ S]
    [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜] [Algebra.FiniteType (𝒜 0) S] (e : ℕ) :
    ∃ F : Finset S, (∀ f ∈ F, f ∈ 𝒜 e) ∧
      ∀ z ∈ 𝒜 e, z ∈ Submodule.span (𝒜 0) (F : Set S) := by
  classical
  obtain ⟨s, hs, hdeg⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero 𝒜
  choose! n hn0 hnmem using hdeg
  have key : ∀ z : S, ∃ (c : 𝒜 0) (w : S → S),
      z = algebraMap (𝒜 0) S c + ∑ x ∈ s, w x * x := by
    let I : Ideal S := Ideal.span (s : Set S)
    let T : Subalgebra (𝒜 0) S :=
      { carrier := {z | ∃ c : 𝒜 0, z - algebraMap (𝒜 0) S c ∈ I}
        mul_mem' := by
          rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
          refine ⟨c * c', ?_⟩
          have : a * b - algebraMap (𝒜 0) S (c * c') =
              a * (b - algebraMap (𝒜 0) S c') + algebraMap (𝒜 0) S c' *
                (a - algebraMap (𝒜 0) S c) := by
            rw [map_mul]; ring
          rw [this]
          exact I.add_mem (I.mul_mem_left _ hc') (I.mul_mem_left _ hc)
        add_mem' := by
          rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
          refine ⟨c + c', ?_⟩
          have : a + b - algebraMap (𝒜 0) S (c + c') =
              (a - algebraMap (𝒜 0) S c) + (b - algebraMap (𝒜 0) S c') := by
            rw [map_add]; ring
          rw [this]; exact I.add_mem hc hc'
        one_mem' := ⟨1, by simp⟩
        zero_mem' := ⟨0, by simp⟩
        algebraMap_mem' := fun c => ⟨c, by simp⟩ }
    have hT : (⊤ : Subalgebra (𝒜 0) S) ≤ T := by
      rw [← hs, Algebra.adjoin_le_iff]
      intro x hx
      exact ⟨0, by simpa using Ideal.subset_span hx⟩
    intro z
    obtain ⟨c, hc⟩ := hT (Algebra.mem_top : z ∈ (⊤ : Subalgebra (𝒜 0) S))
    obtain ⟨w, -, hw⟩ := Submodule.mem_span_finset.1 (show z - algebraMap (𝒜 0) S c ∈
      Submodule.span S (s : Set S) from hc)
    refine ⟨c, w, ?_⟩
    simp only [smul_eq_mul] at hw
    rw [hw]; ring
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  rcases Nat.eq_zero_or_pos e with rfl | he
  · refine ⟨{1}, by simpa using SetLike.one_mem_graded 𝒜, fun z hz => ?_⟩
    have : z = (⟨z, hz⟩ : 𝒜 0) • (1 : S) := by simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · have IH : ∀ x ∈ s, ∃ F : Finset S, (∀ f ∈ F, f ∈ 𝒜 (e - n x)) ∧
        ∀ z ∈ 𝒜 (e - n x), z ∈ Submodule.span (𝒜 0) (F : Set S) :=
      fun x hx => ih (e - n x) (Nat.sub_lt he (Nat.pos_of_ne_zero (hn0 x hx)))
    choose! F hF1 hF2 using IH
    refine ⟨(s.filter (fun x => n x ≤ e)).biUnion (fun x => (F x).image (fun f => x * f)),
      ?_, ?_⟩
    · intro f hf
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hf
      obtain ⟨x, ⟨hxs, hxe⟩, g, hg, rfl⟩ := hf
      have := SetLike.mul_mem_graded (hnmem x hxs) (hF1 x hxs g hg)
      rwa [Nat.add_sub_cancel' hxe] at this
    · intro z hz
      obtain ⟨c, w, hcw⟩ := key z
      have h2 := congrArg (GradedRing.proj 𝒜 e) hcw
      rw [map_add, map_sum] at h2
      have hz' : (GradedRing.proj 𝒜 e) z = z := by
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hz]
      have hc' : (GradedRing.proj 𝒜 e) (algebraMap (𝒜 0) S c) = 0 := by
        rw [GradedRing.proj_apply]
        exact DirectSum.decompose_of_mem_ne 𝒜 (i := 0) c.2 (Nat.pos_iff_ne_zero.mp he).symm
      have hterm : ∀ x ∈ s, (GradedRing.proj 𝒜 e) (w x * x) =
          if n x ≤ e then x * ((DirectSum.decompose 𝒜 (w x) (e - n x) : 𝒜 (e - n x)) : S)
            else 0 := by
        intro x hx
        rw [mul_comm, GradedRing.proj_apply]
        by_cases h : n x ≤ e
        · rw [if_pos h]
          exact DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 (hnmem x hx) h
        · rw [if_neg h]
          exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 (hnmem x hx) h
      rw [hz', hc', zero_add, Finset.sum_congr rfl hterm] at h2
      rw [h2]
      refine Submodule.sum_mem _ fun x hx => ?_
      split_ifs with h
      · have hy := hF2 x hx _ (SetLike.coe_mem (DirectSum.decompose 𝒜 (w x) (e - n x)))
        have hm : x * ((DirectSum.decompose 𝒜 (w x) (e - n x) : 𝒜 (e - n x)) : S) ∈
            Submodule.map (LinearMap.mulLeft (𝒜 0) x) (Submodule.span (𝒜 0) (F x : Set S)) :=
          Submodule.mem_map_of_mem hy
        rw [Submodule.map_span] at hm
        refine Submodule.span_mono ?_ hm
        rintro _ ⟨g, hg, rfl⟩
        simp only [Finset.coe_biUnion, Finset.coe_filter, Finset.coe_image, Set.mem_iUnion,
          Set.mem_image, Finset.mem_coe, Set.mem_setOf_eq]
        exact ⟨x, ⟨hx, h⟩, g, hg, rfl⟩
      · exact Submodule.zero_mem _

/-- The homogeneous piece `𝒜_e`, read as an `𝒪_Y`-module on the scheme `Y`. -/
abbrev pieceModules (R : Situation.{u}) (e : ℕ) : R.base.Modules :=
  R.algebra.piece (e : ℤ)


end Helpers_lem_tzn1_qt_proj_projective_pieces_finite
