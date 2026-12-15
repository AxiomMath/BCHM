module
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.OrderFunction
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# Log discrepancies and a Cartier boundary

Let `X` be a normal variety over `k`, `D` a Cartier divisor on `X`, `t` a real number, `U ⊆ X`
an open set and `h ∈ k(X)` a function with `coeff_Γ(D) = ord_Γ(h)` for every prime divisor `Γ`
meeting `U`, so that `h` is a local equation of `D` on `U`. For a divisor `(Y, f, E)` over `X`
with `f(η_E) ∈ U`, the log discrepancies of `E` with respect to `(X, tD)` and `(X, 0)` differ by
`t · ord_E(h)`:
`a(E; X, tD) = a(E; X, 0) - t · ord_E(h)`.

Indeed, the coefficient of `E` in the pull-back `f^*D` is `ord_E(f^*h)`, since `h` is a local
equation of `D` near `f(η_E)`; adding `tD` to the boundary subtracts `t · coeff_E(f^*D)` from the
log discrepancy.

## Main results

* `Intersection.isLogDiscrepancy_smul_iff`: `a` is a log discrepancy of `E` with respect to
  `(X, tD)` if and only if `a + t · ord_E(h)` is one with respect to `(X, 0)`.

## Implementation notes

* "`a` is the log discrepancy" is the predicate `Intersection.IsLogDiscrepancy`, which chooses the
  canonical divisors `K_X = div(ω)` and `K_Y = div(f^*ω)` by one nonzero rational top form `ω`, as
  in [AK00]. The identity of values is therefore stated as an equivalence of predicates: the log
  discrepancies of `E` for `(X, tD)` are exactly those for `(X, 0)` shifted by `-t · ord_E(h)`. In
  particular one exists if and only if the other does, and over a field where log discrepancies are
  unique this is the identity `a(E; X, tD) = a(E; X, 0) - t · ord_E(h)`.
* In [AK00] this identity is stated under the further assumptions that `div(ω)` is Cartier for a
  fixed nonzero top form `ω`, that `D` is effective, that `t ∈ ℚ_{≥ 0}`, that `h ≠ 0`, that `f` is
  proper and that the base field is `ℂ`. The equivalence holds without these: normality of `X` and
  properness of `f` are part of `Intersection.IsLogDiscrepancy` on both sides, the Cartier
  condition on `K_X + tD` and on `K_X` are equivalent because `D` is Cartier, and the computation
  of `coeff_E(f^*D)` uses only that `h` is a local equation of `D` near `f(η_E)`. When `h = 0` the
  hypothesis forces `D` to vanish near `f(η_E)`, and `ord_E(0)` is read as `0`.
* The boundary `tD` is the `ℝ`-divisor `t • Divisor.toRDivisor D`; a rational `t` and a `ℚ`-divisor
  boundary `QDivisor.toRDivisor (t • Divisor.toQDivisor D)` give the same `ℝ`-divisor.
* `ord_Γ(h)` is Mathlib's order of vanishing `AlgebraicGeometry.Scheme.ord` at the generic point of
  `Γ`, and `ord_E(h)` is `Mori.DivisorOver.orderFunction`, with value in `ℤ` through
  `WithTop.untop₀`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.25
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Intersection

open MMP.Mori (Divisor DivisorOver)

open scoped Classical in
/-- The coefficient along a prime divisor `F` of a pull-back `f^*D` of a divisor `D` with local
equation `h` near `f(η_F)` is the order of `f^*h` along `F`, read as `0` for `h = 0`. -/
private theorem coeff_pullback_eq_ite {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (f : Y ⟶ X) [IsDominant f]
    {D : Divisor X} {U : X.Opens} {h : X.functionField}
    (hh : ∀ Γ : MMP.Mori.PrimeDivisor X, (Γ.support ∩ U).Nonempty →
      D.coeff Γ = X.ord h Γ.genericPoint)
    (F : MMP.Mori.PrimeDivisor Y) (hF : f F.genericPoint ∈ U)
    {hD0 : ∀ Z : irreducibleComponents Y,
      f (MMP.Mori.componentGenericPoint Y Z) ∉ D.supp}
    {D' : Divisor Y} (hp : D.IsPullback f hD0 D') :
    D'.coeff F = if h = 0 then 0 else Y.ord (functionFieldMap f h) F.genericPoint := by
  classical
  by_cases h0 : h = 0
  · have hl : D.IsLocalEquation U 1 := by
      intro Γ hΓ
      rw [hh Γ hΓ, h0, Scheme.ord_zero, MMP.Mori.PrimeDivisor.ord_one]
      rfl
    have := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' f hp hl F hF
    rw [this, if_pos h0]
    simp [map_one]
  · let ψ : (MMP.Mori.RationalFunctions X)ˣ :=
      Units.mapEquiv (MMP.Mori.rationalFunctionsEquivFunctionField X).symm.toMulEquiv
        (Units.mk0 h h0)
    have hψ : MMP.Mori.rationalFunctionsEquivFunctionField X ψ = h := by
      simp [ψ]
    have hl : D.IsLocalEquation U ψ := by
      intro Γ hΓ
      rw [hh Γ hΓ,
        Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField',
        hψ]
    have := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' f hp hl F hF
    rw [this, hψ, if_neg h0]

/-- **Log discrepancies and a Cartier boundary.** Let `X` be a normal variety, `D` a Cartier
divisor on `X`, `h ∈ k(X)` with `coeff_Γ(D) = ord_Γ(h)` for every prime divisor `Γ` meeting an open
set `U`, and `(Y, f, E)` a divisor over `X` with `f(η_E) ∈ U`. Then for every real `t`, a real
number `a` is the log discrepancy `a(E; X, tD)` if and only if `a + t · ord_E(h)` is the log
discrepancy `a(E; X, 0)`; that is, `a(E; X, tD) = a(E; X, 0) - t · ord_E(h)`. -/
@[mmp "lem_tsr_ws_logdisc_boundary"]
public theorem isLogDiscrepancy_smul_iff {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {n : ℕ}
    {D : Divisor X} (hD : D.IsCartier) {U : X.Opens} {h : X.functionField}
    (hh : ∀ Γ : MMP.Mori.PrimeDivisor X, (Γ.support ∩ U).Nonempty →
      D.coeff Γ = X.ord h Γ.genericPoint)
    (E : DivisorOver k sX) (hE : E.f E.E.genericPoint ∈ U) (t a : ℝ) :
    IsLogDiscrepancy sX n (t • Divisor.toRDivisor D) E a ↔
      IsLogDiscrepancy sX n 0 E (a + t * ((E.orderFunction h).untop₀ : ℝ)) := by
  classical
  haveI := E.isIntegral
  haveI := E.isLocallyNoetherian
  haveI := E.isNormal
  haveI := E.isDominant
  have hcoeff : ∀ {hD0 : ∀ Z : irreducibleComponents E.Y,
      E.f (MMP.Mori.componentGenericPoint E.Y Z) ∉ D.supp} {D' : Divisor E.Y},
      D.IsPullback E.f hD0 D' → (D'.coeff E.E : ℝ) = ((E.orderFunction h).untop₀ : ℝ) := by
    intro hD0 D' hp
    have := coeff_pullback_eq_ite E.f hh E.E hE hp
    by_cases h0 : h = 0
    · simp [this, h0, MMP.Mori.DivisorOver.orderFunction]
    · rw [this, if_neg h0]
      simp [MMP.Mori.DivisorOver.orderFunction, h0]
  have hcomp : CompactSpace E.Y := by
    have := E.isNormalVariety.1
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  obtain ⟨D', hD'⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f hD
  have hD'c := hcoeff hD'
  have hDc : ∀ Γ, ((t • Divisor.toRDivisor D).coeff Γ) = t * (D.coeff Γ : ℝ) := fun Γ => by
    simp
  have h0c : ∀ Γ, ((0 : MMP.Mori.RDivisor X).coeff Γ) = 0 := fun Γ => by simp
  constructor
  · rintro ⟨hX, hf, ω, hω0, hK, m, r, C, C', hCc, hsum, hpb, ha⟩
    refine ⟨hX, hf, ω, hω0, hK, m + 1, Fin.snoc (α := fun _ => ℝ) r (-t),
      Fin.snoc (α := fun _ => Divisor X) C D, Fin.snoc (α := fun _ => Divisor E.Y) C' D',
      ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hD
      · simpa using hCc j
    · intro Γ
      have := hsum Γ
      rw [hDc] at this
      rw [Fin.sum_univ_castSucc, h0c]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      linarith
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact ⟨MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp E.f D, hD'⟩
      · simpa using hpb j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hD'c] at *
      linarith
  · rintro ⟨hX, hf, ω, hω0, hK, m, r, C, C', hCc, hsum, hpb, ha⟩
    refine ⟨hX, hf, ω, hω0, hK, m + 1, Fin.snoc (α := fun _ => ℝ) r t,
      Fin.snoc (α := fun _ => Divisor X) C D, Fin.snoc (α := fun _ => Divisor E.Y) C' D',
      ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hD
      · simpa using hCc j
    · intro Γ
      have := hsum Γ
      rw [h0c] at this
      rw [Fin.sum_univ_castSucc, hDc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      linarith
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact ⟨MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp E.f D, hD'⟩
      · simpa using hpb j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hD'c]
      linarith

end MMP.Intersection

end
