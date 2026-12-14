module

public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts

/-!
# Exceptional prime divisors and pull-backs of `ℝ`-Cartier divisors

Two elementary facts about the notions of *Flips and abundance*, §2.

A prime divisor `G` of `W` exceptional over `Y` for a proper birational morphism `q : W ⟶ Y` has
centre `q(G)` of codimension at least two, so the generic point of `q(G)` is not the generic
point of a prime divisor of `Y`, which has coheight one.

A divisor `D` admitting an `ℝ`-Cartier pull-back `G` (`MMP.Flips.IsRCartierPullback`) comes with
a presentation `D = ∑ r_j L_j` by Cartier divisors `L_j`, so it is `ℝ`-Cartier.

## Main results

* `MMP.Flips.IsExceptionalPrimeDivisor.map_genericPoint_ne`: the image of the generic point of an
  exceptional prime divisor is not the generic point of a prime divisor.
* `MMP.Flips.IsRCartierPullback.isRCartier`, `MMP.Flips.IsRCartierPullback.isCartierCombination`:
  a divisor with an `ℝ`-Cartier pull-back is `ℝ`-Cartier.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.4.1, 2.9
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- The image under `q` of the generic point of a prime divisor `G` of `W` exceptional over `Y`
is not the generic point of a prime divisor `Q` of `Y`: the closure of `q(η_G)` has codimension at
least two, while `η_Q` has coheight one. -/
theorem IsExceptionalPrimeDivisor.map_genericPoint_ne {k : Type u} [Field k] {W Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [CompactSpace Y] [LocallyOfFiniteType sY] {q : W ⟶ Y}
    {G : Mori.PrimeDivisor W} (h : IsExceptionalPrimeDivisor sY q G) (Q : Mori.PrimeDivisor Y) :
    q G.genericPoint ≠ Q.genericPoint := by
  obtain ⟨hW, hq, hp, hex⟩ := h
  intro heq
  unfold ProperDivisorOver.IsExceptional at hex
  rw [ProperDivisorOver.center_eq_toDivisorOver_center,
    Mori.DivisorOver.center_eq_closure_genericPoint] at hex
  change topologicalKrullDim (closure {q G.genericPoint} : Set Y) + 2 ≤ _ at hex
  have h1 := topologicalKrullDim_closure_singleton_add_coheight sY Q.genericPoint
  rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint] at h1
  have hne := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sY
  have hbot : topologicalKrullDim (closure {Q.genericPoint} : Set Y) ≠ ⊥ := by
    rw [topologicalKrullDim_closure_singleton_eq_trdeg k Y sY]
    exact WithBot.coe_ne_bot
  rw [heq, ← h1] at hex
  rw [← h1] at hne
  generalize topologicalKrullDim (closure {Q.genericPoint} : Set Y) = a at hex hne hbot
  lift a to ℕ∞ using hbot
  lift a to ℕ using fun ha => hne (by simp [ha])
  rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl] at hex
  norm_cast at hex
  omega

section Pullback

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y]
  [IsNormal Y] {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y}

/-- A divisor with an `ℝ`-Cartier pull-back is `ℝ`-Cartier. -/
theorem IsRCartierPullback.isRCartier (h : IsRCartierPullback f D G) :
    MMP.Fourfold.RDivisor.IsRCartier D := by
  obtain ⟨m, r, L, -, hL, rfl, -, -⟩ := h
  exact ⟨m, r, L, hL, MMP.Fourfold.coeff_sum_smul_toRDivisor r L⟩

/-- A divisor with an `ℝ`-Cartier pull-back is an `ℝ`-combination of Cartier divisors. -/
theorem IsRCartierPullback.isCartierCombination (h : IsRCartierPullback f D G) :
    IsCartierCombination D := by
  obtain ⟨m, r, L, -, hL, rfl, -, -⟩ := h
  exact ⟨m, r, L, hL, rfl⟩

end Pullback

end MMP.Flips
