module
public import MMP.Attr
public import MMP.RingTheory.Henselian.ArtinApproximation
public import StacksFrontier.RingTheory.Henselian.Henselization.Defs

/-!
# Infinitesimal neighbourhoods of a local ring and of its henselization agree

Let `(R, 𝔪)` be a local ring and `R → Rʰ` its henselization, with maximal ideal `𝔪ʰ`. For every
`k`, the induced map `R ⧸ 𝔪 ^ k → Rʰ ⧸ (𝔪ʰ) ^ k` is an isomorphism. Comparing `k = 2` with
`k = 1`, the cotangent spaces `𝔪 / 𝔪 ^ 2` and `𝔪ʰ / (𝔪ʰ) ^ 2` are identified.

## Main results

* `bijective_quotientMap_maximalIdeal_pow_henselization`: the canonical map
  `R ⧸ 𝔪 ^ k → Rʰ ⧸ (𝔪ʰ) ^ k` is bijective, for every `k : ℕ`.

## Implementation notes

* A henselization of `R` is a local `R`-algebra `Rʰ` satisfying
  `IsLocalRing.IsHenselization R (IsLocalRing.ResidueField R) Rʰ`.
* The map is `Ideal.quotientMap` of `algebraMap R Rʰ`; that `𝔪 ^ k` lands in `(𝔪ʰ) ^ k` follows
  from `𝔪 Rʰ = 𝔪ʰ` (`IsLocalRing.IsHenselization.map_maximalIdeal`).
* The case `k = 0`, where both quotients are zero rings, is included; it is trivially true.

## References

* [Stacks Project, Tag 07QM](https://stacks.math.columbia.edu/tag/07QM)
-/

open IsLocalRing

namespace MMP

private theorem exists_sub_mem_maximalIdeal_henselization {R : Type*} [CommRing R] [IsLocalRing R]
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

private theorem exists_sub_mem_maximalIdeal_pow_henselization {R : Type*} [CommRing R]
    [IsLocalRing R] {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] (k : ℕ) :
    ∀ x : Rh, ∃ r : R, x - algebraMap R Rh r ∈ maximalIdeal Rh ^ k := by
  induction k with
  | zero => exact fun x => ⟨0, by simp⟩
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
          rw [pow_succ']
          exact Ideal.mul_mem_mul ht hy1
        have := add_mem h1 h2
        convert this using 1
        simp; ring
    have hr' : x - algebraMap R Rh r ∈ Ideal.map (algebraMap R Rh) (maximalIdeal R ^ k) := by
      rwa [Ideal.map_pow, IsHenselization.map_maximalIdeal (L := ResidueField R)]
    obtain ⟨-, s, hs⟩ := key _ hr'
    refine ⟨r + s, ?_⟩
    convert hs using 1
    simp; ring

/-- For a henselization `Rʰ` of a local ring `R`, the canonical map
`R ⧸ 𝔪 ^ k → Rʰ ⧸ (𝔪ʰ) ^ k` is bijective for every `k`. -/
@[mmp "lem_tzn1_qt_henselization_cotangent"]
public theorem bijective_quotientMap_maximalIdeal_pow_henselization
    {R : Type*} [CommRing R] [IsLocalRing R]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] (k : ℕ) :
    Function.Bijective (Ideal.quotientMap (maximalIdeal Rh ^ k) (algebraMap R Rh)
      ((pow_le_pow_left' (Ideal.map_le_iff_le_comap.mp
        (IsHenselization.map_maximalIdeal (L := ResidueField R)).le) k).trans
        (Ideal.le_comap_pow _ k))) := by
  constructor
  · apply Ideal.quotientMap_injective'
    haveI := IsHenselization.faithfullyFlat (R := R) (L := ResidueField R) (Rh := Rh)
    have := Ideal.comap_map_eq_self_of_faithfullyFlat (B := Rh) (maximalIdeal R ^ k)
    rw [Ideal.map_pow, IsHenselization.map_maximalIdeal (L := ResidueField R)] at this
    exact this.le
  · intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨r, hr⟩ := exists_sub_mem_maximalIdeal_pow_henselization (R := R) k x
    refine ⟨Ideal.Quotient.mk _ r, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    simpa using neg_mem hr

end MMP
