module

public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.Henselian.ArtinApproximation

/-!
Helpers of card `lem_tzn1_qt_henselization_cotangent`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_henselization_cotangent` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_henselization_cotangent

open IsLocalRing



theorem exists_sub_mem_maximalIdeal_henselization {R : Type*} [CommRing R] [IsLocalRing R]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] :
    ∀ x : Rh, ∃ r : R, x - algebraMap R Rh r ∈ maximalIdeal Rh := by
  obtain ⟨e, he⟩ :=
    IsHenselization.exists_residueFieldEquiv (R := R) (L := ResidueField R) (Rh := Rh)
  intro x
  obtain ⟨y, hy⟩ := e.surjective (residue Rh x)
  obtain ⟨r, rfl⟩ := residue_surjective y
  refine ⟨r, ?_⟩
  have h := he r
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [← residue_eq_zero_iff, map_sub, ← hy, ← h, sub_self]

theorem exists_sub_mem_maximalIdeal_pow_henselization {R : Type*} [CommRing R]
    [IsLocalRing R] {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] (k : ℕ) :
    ∀ x : Rh, ∃ r : R, x - algebraMap R Rh r ∈ maximalIdeal Rh ^ k := by
  induction k with
  | zero => intro x; exact ⟨0, by simp⟩
  | succ k ih =>
    intro x
    obtain ⟨r, hr⟩ := ih x
    have key : ∀ y ∈ Ideal.map (algebraMap R Rh) (maximalIdeal R ^ k),
        y ∈ maximalIdeal Rh ^ k ∧
          ∃ s : R, y - algebraMap R Rh s ∈ maximalIdeal Rh ^ (k + 1) := by
      intro y hy'
      refine Submodule.span_induction (p := fun y _ => y ∈ maximalIdeal Rh ^ k ∧
        ∃ s : R, y - algebraMap R Rh s ∈ maximalIdeal Rh ^ (k + 1)) ?_ ?_ ?_ ?_ hy'
      · rintro _ ⟨c, hc, rfl⟩
        refine ⟨?_, c, by simp⟩
        rw [← IsHenselization.map_maximalIdeal (R := R) (L := ResidueField R) (Rh := Rh),
          ← Ideal.map_pow]
        exact Ideal.mem_map_of_mem _ hc
      · exact ⟨zero_mem _, 0, by simp⟩
      · rintro a b _ _ ⟨ha, s, hs⟩ ⟨hb, t, ht⟩
        refine ⟨add_mem ha hb, s + t, ?_⟩
        have := add_mem hs ht
        convert this using 1
        simp; ring
      · rintro z y _ ⟨hy1, s, hs⟩
        obtain ⟨t, ht⟩ := exists_sub_mem_maximalIdeal_henselization (R := R) z
        refine ⟨Ideal.mul_mem_left _ _ hy1, t * s, ?_⟩
        have h1 : algebraMap R Rh t * (y - algebraMap R Rh s) ∈ maximalIdeal Rh ^ (k + 1) :=
          Ideal.mul_mem_left _ _ hs
        have h2 : (z - algebraMap R Rh t) * y ∈ maximalIdeal Rh ^ (k + 1) := by
          rw [pow_succ']; exact Ideal.mul_mem_mul ht hy1
        have := add_mem h1 h2
        convert this using 1
        simp; ring
    have hr' : x - algebraMap R Rh r ∈ Ideal.map (algebraMap R Rh) (maximalIdeal R ^ k) := by
      rwa [Ideal.map_pow, IsHenselization.map_maximalIdeal (L := ResidueField R)]
    obtain ⟨-, s, hs⟩ := key _ hr'
    refine ⟨r + s, ?_⟩
    convert hs using 1
    simp; ring

end Helpers_lem_tzn1_qt_henselization_cotangent
