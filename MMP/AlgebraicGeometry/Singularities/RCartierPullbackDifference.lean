module

public import MMP.AlgebraicGeometry.Divisor.DivisorialPullback
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso

/-!
# The difference of two `ℝ`-Cartier pull-backs

Let `W` be a normal integral Noetherian scheme, `p : W ⟶ X` and `q : W ⟶ Y` morphisms to normal
Noetherian schemes, and `p^* D`, `q^* D'` `ℝ`-Cartier pull-backs (`MMP.Flips.IsRCartierPullback`)
of `ℝ`-divisors `D` on `X` and `D'` on `Y`. Each of them is an `ℝ`-combination of pull-backs of
Cartier divisors, and the pull-back of a Cartier divisor is Cartier, so `p^* D - q^* D'` is an
`ℝ`-combination of Cartier divisors on `W`. Such a combination is its own pull-back along the
identity of `W`.

On a common resolution `(W, p, q)` of a birational map, this makes `p^*(K_X + Δ) - q^*(K_Y + Γ)`
an `ℝ`-Cartier divisor on `W` with a pull-back to every model of `W`, the identity included.

## Main results

* `MMP.Flips.IsRCartierPullback.isRCartierPullback_id_sub`: `p^* D - q^* D'` is an `ℝ`-Cartier
  pull-back of itself along `𝟙 W`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

variable {X Y W : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral W] [IsLocallyNoetherian W]
  [IsNormal W] [CompactSpace W]

/-- The difference `p^* D - q^* D'` of two `ℝ`-Cartier pull-backs to `W` is an `ℝ`-Cartier
pull-back of itself along the identity of `W`: it is the combination, with coefficients `r` and
`-s`, of the pull-backs `p^* L_j` and `q^* M_i` of the Cartier divisors presenting `D` and `D'`,
which are Cartier. -/
theorem IsRCartierPullback.isRCartierPullback_id_sub {p : W ⟶ X} {q : W ⟶ Y} {D : RDivisor X}
    {D' : RDivisor Y} {pD qD : RDivisor W} (hpD : IsRCartierPullback p D pD)
    (hqD : IsRCartierPullback q D' qD) :
    IsRCartierPullback (𝟙 W) (pD - qD) (pD - qD) := by
  obtain ⟨m, r, L, L', hL, -, hpb, rfl⟩ := hpD
  obtain ⟨m', s, M, M', hM, -, hqb, rfl⟩ := hqD
  have hc : ∀ j, (Fin.append L' M' j).IsCartier := Fin.addCases
    (fun j => by
      obtain ⟨hB, h⟩ := hpb j
      simpa [← h.pullback_eq (hL j)] using (hL j).isCartier_pullback p hB)
    (fun i => by
      obtain ⟨hB, h⟩ := hqb i
      simpa [← h.pullback_eq (hM i)] using (hM i).isCartier_pullback q hB)
  have hsum : ∑ j, r j • Divisor.toRDivisor (L' j) - ∑ i, s i • Divisor.toRDivisor (M' i) =
      ∑ j, Fin.append r (-s) j • Divisor.toRDivisor (Fin.append L' M' j) := by
    simp [Fin.sum_univ_add, sub_eq_add_neg, Finset.sum_neg_distrib]
  exact ⟨m + m', Fin.append r (-s), _, _, hc, hsum, fun j =>
    ⟨map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 W) _,
      Divisor.isPullback_id _ _⟩, hsum⟩

end MMP.Flips
