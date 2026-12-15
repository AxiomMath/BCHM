module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity

/-!
# Additivity of the different along `ℝ`-Cartier divisors

Let `k` be a field, `X` a normal integral scheme of finite type over `k` with structure morphism
`sX : X ⟶ Spec k`, `P` a prime divisor on `X`, and `j : S ⟶ X` a closed immersion of a normal
integral scheme `S` with image `P`. Fix `n : ℕ`. For an `ℝ`-divisor `B` on `X`, write `Diff_S(B)`
for the different of `B` on `S` computed with rational forms of degree `n + 1` on `X` and `n` on
`S` (`RDivisor.IsFormIndependentDifferent`), and for an `ℝ`-divisor `D` on `X`, write `D|_S` for
its restriction to `S` (`RDivisor.IsRestriction`). If `D` is `ℝ`-Cartier
(`Flips.IsCartierCombination`) with coefficient zero along `P`, then
`Diff_S(B + D) = Diff_S(B) + D|_S`.

## Main results

* `RDivisor.IsFormIndependentDifferent.isFormIndependentDifferent_add_iff`: if `Θ = Diff_S(B)` and
  `G = D|_S`, then `Θ' = Diff_S(B + D)` if and only if `Θ' = Θ + G`.

## Implementation notes

The different and the restriction are predicates on `ℝ`-divisors of `S`, so the equality
`Diff_S(B + D) = Diff_S(B) + D|_S` is stated as: given `Θ = Diff_S(B)` and `G = D|_S`, an
`ℝ`-divisor `Θ'` on `S` is `Diff_S(B + D)` if and only if `Θ' = Θ + G`. No separate hypothesis
on `D` is needed: an `ℝ`-divisor with a restriction to `S` is a real combination of Cartier
divisors with coefficient zero along `P`, hence `ℝ`-Cartier with coefficient zero along `P`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Aux

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

private theorem toRDivisor_eq_mapCoeffs_aux (L : Divisor X) :
    Divisor.toRDivisor L = L.mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero := by
  ext E
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_mapCoeffs]

private theorem isCartierCombination_add_aux {D₁ D₂ : RDivisor X}
    (h₁ : MMP.Flips.IsCartierCombination D₁) (h₂ : MMP.Flips.IsCartierCombination D₂) :
    MMP.Flips.IsCartierCombination (D₁ + D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem isCartierCombination_sub_aux {D D' : RDivisor X}
    (h : MMP.Flips.IsCartierCombination D) (h' : MMP.Flips.IsCartierCombination D') :
    MMP.Flips.IsCartierCombination (D - D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r (-r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]

section Restriction

variable {S : Scheme.{u}} [IsLocallyNoetherian S] [IsNormal S]

private theorem isCartierCombination_of_isRestriction {j : S ⟶ X} {P : PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) :
    MMP.Flips.IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, -, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs_aux]⟩

private theorem coeff_eq_zero_of_isRestriction {j : S ⟶ X} {P : PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, h0, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor,
    h0 i]
  simp

private theorem add_add_of_isRestriction {j : S ⟶ X} {P : PrimeDivisor X}
    {A D : RDivisor X} {Θ G R : RDivisor S}
    (h : A.IsRestriction j P (Θ + R)) (hG : D.IsRestriction j P G) :
    (A + D).IsRestriction j P (Θ + G + R) := by
  have h3 := RDivisor.IsRestriction.smul_add_smul h hG 1 1
  simp only [one_smul] at h3
  rwa [add_right_comm Θ R G] at h3

end Restriction

end Aux

/-- **Additivity of the different along `ℝ`-Cartier divisors.** Let `k` be a field, `X` a normal
integral scheme of finite type over `k` with structure morphism `sX`, and `j : S ⟶ X` a closed
immersion of a normal integral scheme of finite type over `k` with image the prime divisor `P`. Let
`B` and `D` be `ℝ`-divisors on `X`. If `Θ = Diff_S(B)`, computed with forms of degree `n + 1` on
`X` and `n` on `S`, and `G = D|_S` is a restriction of `D` to `S`, then an `ℝ`-divisor `Θ'` on `S`
is `Diff_S(B + D)` if and only if `Θ' = Θ + G`; that is, `Diff_S(B + D) = Diff_S(B) + D|_S`. -/
@[mmp "lem_bnv_different_linear"]
public theorem RDivisor.IsFormIndependentDifferent.isFormIndependentDifferent_add_iff
    {k : Type u} [Field k] {X S : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]
    {j : S ⟶ X} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sX)]
    {P : PrimeDivisor X} (hP : Set.range j.base = (P.support : Set X)) {n : ℕ}
    {B D : RDivisor X} {Θ G : RDivisor S}
    (hΘ : RDivisor.IsFormIndependentDifferent sX j P n B Θ)
    (hG : D.IsRestriction j P G) (Θ' : RDivisor S) :
    RDivisor.IsFormIndependentDifferent sX j P n (B + D) Θ' ↔ Θ' = Θ + G := by
  classical
  have hDc := isCartierCombination_of_isRestriction hG
  constructor
  · intro hΘ'
    obtain ⟨σ, ρ, hσ, hρ, hres, hc⟩ := hΘ.1
    have hc' : MMP.Flips.IsCartierCombination
        (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + (B + D)) := by
      rw [← add_assoc]; exact isCartierCombination_add_aux hc hDc
    have h1 : RDivisor.IsRestriction j P
        (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + (B + D))
        (Θ' + Divisor.toRDivisor (formDivisor (j ≫ sX) ρ)) := hΘ'.2 σ ρ hσ hρ hres hc'
    obtain ⟨G0, -, huniq⟩ := RDivisor.existsUnique_isRestriction j P hP _ hc'
      (coeff_eq_zero_of_isRestriction h1)
    have e2 := huniq (Θ + G + Divisor.toRDivisor (formDivisor (j ≫ sX) ρ)) (by
      rw [← add_assoc _ B D]
      exact add_add_of_isRestriction (hΘ.2 σ ρ hσ hρ hres hc) hG)
    exact add_right_cancel ((huniq _ h1).trans e2.symm)
  · rintro rfl
    refine ⟨?_, ?_⟩
    · obtain ⟨σ, ρ, hσ, hρ, hres, hc⟩ := hΘ.1
      refine ⟨σ, ρ, hσ, hρ, hres, ?_⟩
      rw [← add_assoc]; exact isCartierCombination_add_aux hc hDc
    · intro σ' ρ' hσ' hρ' hres' hc'
      have hc0 : MMP.Flips.IsCartierCombination
          (Divisor.toRDivisor (formDivisor sX σ') + Finsupp.single P 1 + B) := by
        have e : Divisor.toRDivisor (formDivisor sX σ') + Finsupp.single P 1 + B =
            Divisor.toRDivisor (formDivisor sX σ') + Finsupp.single P 1 + (B + D) - D := by
          abel
        rw [e]
        exact isCartierCombination_sub_aux hc' hDc
      unfold RDivisor.IsDifferent
      rw [← add_assoc _ B D]
      exact add_add_of_isRestriction (hΘ.2 σ' ρ' hσ' hρ' hres' hc0) hG

end MMP.Mori

end
