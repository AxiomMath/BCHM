module
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique

/-!
# Restrictions of Cartier divisors to prime divisors

Let `X` be a Noetherian integral normal scheme, `P : PrimeDivisor X`, and `j : S ⟶ X` a closed
immersion of an integral normal scheme with image the support of `P`. If `L` is a Cartier divisor
on `X` with pull-back `L'` along `j` (`Mori.Divisor.IsPullback`), then every restriction of `L`
to `S` (`Mori.RDivisor.IsRestriction`) equals `Divisor.toRDivisor L'`.

## Main results

* `Mori.Divisor.IsPullback.isRestriction_toRDivisor_iff`: if `L'` is the pull-back of the Cartier
  divisor `L` along `j`, then an ℝ-divisor `G` on `S` is a restriction of `L` to `S` if and only if
  `G = Divisor.toRDivisor L'`.

## Implementation notes

The predicate `L.IsPullback j hB L'` takes as an argument a proof `hB` that `j` maps the generic
point of `S` outside `L.supp`. Since `j` maps the generic point of `S` to `P.genericPoint`, `hB`
implies `L.coeff P = 0`, so `L.coeff P = 0` is not a separate hypothesis. By
`Mori.RDivisor.existsUnique_isRestriction`, a restriction of `L` to `S` exists and is unique.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- Let `X` be a Noetherian integral normal scheme, `P : PrimeDivisor X` and `j : S ⟶ X` a
closed immersion of an integral normal scheme with image the support of `P`. If `L'` is the
pull-back of a Cartier divisor `L` on `X` along `j`, then `G` is a restriction of `L` to `S` if
and only if `G = Divisor.toRDivisor L'`. -/
@[mmp "lem_bpr_restriction_cartier"]
public theorem Divisor.IsPullback.isRestriction_toRDivisor_iff {X S : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral S]
    [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} [IsClosedImmersion j]
    {P : PrimeDivisor X} (hP : Set.range j.base = (P.support : Set X))
    {L : Divisor X} (hL : L.IsCartier)
    {hB : ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ L.supp}
    {L' : Divisor S} (hL' : L.IsPullback j hB L') (G : RDivisor S) :
    (Divisor.toRDivisor L).IsRestriction j P G ↔ G = Divisor.toRDivisor L' := by
  classical
  haveI : CompactSpace S := j.isClosedEmbedding.compactSpace
  have hLP : L.coeff P = 0 := by
    by_contra hne
    let Z : irreducibleComponents S := ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩
    have hξ : P.genericPoint ∈ Set.range j.base := by
      rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    obtain ⟨s, hs⟩ := hξ
    have h1 : j (componentGenericPoint S Z) ⤳ P.genericPoint := by
      rw [← hs]
      exact j.base.hom.map_specializes
        ((isGenericPoint_componentGenericPoint S Z).specializes (Set.mem_univ s))
    have h2 : j (componentGenericPoint S Z) ∈ Set.range j.base := ⟨_, rfl⟩
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      ← specializes_iff_mem_closure] at h2
    have h3 : j (componentGenericPoint S Z) = P.genericPoint := (h1.antisymm h2).eq
    refine hB Z (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, hne, ?_⟩)
    rw [h3, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hcart : Flips.IsCartierCombination (Divisor.toRDivisor L) :=
    ⟨1, fun _ => 1, fun _ => L, fun _ => hL, by simp [Divisor.toRDivisor]⟩
  have hex := RDivisor.existsUnique_isRestriction j P hP (Divisor.toRDivisor L) hcart
    (by rw [Divisor.coeff_toRDivisor, hLP]; simp)
  have hres : (Divisor.toRDivisor L).IsRestriction j P (Divisor.toRDivisor L') :=
    ⟨1, fun _ => 1, fun _ => L, fun _ => L', fun _ => hL, fun _ => hLP, by simp,
      fun _ => ⟨hB, hL'⟩, by simp⟩
  constructor
  · intro h
    exact hex.unique h hres
  · rintro rfl
    exact hres

end MMP.Mori
