module

public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancyLocal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.LogSmoothCentre

/-!
# A dlt pair with zero round-down is klt

Let `(X, Δ)` be a divisorially log terminal pair with `⌊Δ⌋ = 0`, that is, every coefficient of
`Δ` is less than one. Then `(X, Δ)` is Kawamata log terminal: every divisor `F` of `k(X)` with
nonempty center on `X` has log discrepancy `a_ℓ(F, X, Δ) > 0`. A dlt pair comes with a closed
subset `Z ⊆ X` such that `(X ∖ Z, Δ|_{X ∖ Z})` is log smooth and every divisor with center in `Z`
has positive log discrepancy. For a divisor whose center is not contained in `Z`, the log
discrepancy is computed on the log smooth pair `(X ∖ Z, Δ|_{X ∖ Z})`, where a non-positive log
discrepancy would force a component of coefficient one.

## Main results

* `IsDivisoriallyLogTerminal.isKawamataLogTerminal`: a dlt pair with `⌊Δ⌋ = 0` is klt, for every
  canonical divisor `K` with `K + Δ` `ℝ`-Cartier.

## Implementation notes

Kawamata log terminality `IsKawamataLogTerminal sX n K Δ` is stated with an explicit canonical
divisor `K` of dimension `n`; the result holds for every such `K` with `K + Δ` `ℝ`-Cartier. The
base field is any perfect field, over which the log discrepancy is well defined, whereas [BCHM]
works over `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A divisorially log terminal pair `(X, Δ)` with `⌊Δ⌋ = 0` is Kawamata log terminal: for every
canonical divisor `K` of `X` of dimension `n` with `K + Δ` `ℝ`-Cartier, `(X, Δ)` is klt with
respect to `K`. -/
@[mmp "lem_bcv_dlt_zero_floor_klt"]
public theorem IsDivisoriallyLogTerminal.isKawamataLogTerminal [PerfectField k] {Δ : RDivisor X}
    (h : IsDivisoriallyLogTerminal sX Δ) (hΔ : DivisorWithCoeffs.roundDown Δ = 0) {n : ℕ}
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ)) :
    IsKawamataLogTerminal sX n K Δ := by
  have hX : IsNormalVariety k sX := h.isNormalVariety
  have hlt : ∀ P, Δ.coeff P < 1 := by
    intro P
    have h1 := DivisorWithCoeffs.coeff_roundDown Δ P
    rw [hΔ] at h1
    have h0 : (0 : DivisorWithCoeffs ℤ X).coeff P = 0 := rfl
    rw [h0] at h1
    exact ((Int.floor_eq_zero_iff (a := Δ.coeff P)).1 h1.symm).2
  refine ⟨⟨hX, h.isBoundary⟩, hK, hKΔ, fun F _ b hb => ?_⟩
  by_contra hneg
  obtain ⟨Z, hZlog, hZpos⟩ := h.exists_closeds
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨-, -, -, E, -, -, -, -, hEF, -⟩ := id ha
  have hbE : IsLogDiscrepancy sX n K Δ E.valuation (1 + a) := by
    rw [hEF]; exact ⟨a, ha, rfl⟩
  by_cases hc : (E.center : Set X) ⊆ Z
  · exact hneg (hZpos n K E hc (1 + a) hbE)
  · have hEU : E.f E.E.genericPoint ∈ (Z.compl : X.Opens) := by
      by_contra hnot
      refine hc ?_
      rw [ProperDivisorOver.center_eq_toDivisorOver_center,
        DivisorOver.center_eq_closure_genericPoint]
      refine closure_minimal (Set.singleton_subset_iff.2 ?_) Z.isClosed
      by_contra hz
      exact hnot hz
    have hU : ((E.center : Set X) ∩ (Z.compl : X.Opens)).Nonempty := by
      refine ⟨E.f E.E.genericPoint, ?_, hEU⟩
      rw [ProperDivisorOver.center_eq_toDivisorOver_center,
        DivisorOver.center_eq_closure_genericPoint]
      exact subset_closure rfl
    haveI : Nonempty (Z.compl : X.Opens) := ⟨⟨_, hEU⟩⟩
    have hUv : IsNormalVariety k (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) :=
      hZlog.isLogPair.isNormalVariety
    haveI : CompactSpace (Z.compl : X.Opens) := by
      haveI : AlgebraicGeometry.IsVariety k (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) := hUv.1
      exact QuasiCompact.compactSpace_of_compactSpace (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX)
    obtain ⟨hY, hf, hp, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen E _ hU
    have hres := (ProperDivisorOver.isLogDiscrepancy_restrict_iff hX hK hKΔ E _ hU hY hf E' hE'
      (1 + a)).2 hbE
    obtain ⟨P, hP, -⟩ := hZlog.exists_coeff_eq_one_of_isLogDiscrepancy_nonpos
      (fun P => by
        rw [DivisorWithCoeffs.coeff_restrictOpen]
        exact (h.isBoundary _).2) _ hres (not_lt.1 hneg)
    rw [DivisorWithCoeffs.coeff_restrictOpen] at hP
    exact (hlt _).ne hP

end MMP.BCHM
