module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Negativity.ProperBirational
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
Cartier combinations and numerically trivial divisors, used to show neutral models are log terminal.
Used in `MMP/AlgebraicGeometry/MMP/SpecialFiniteness/NeutralModelLogTerminal.lean`.
-/

@[expose] public section

namespace MMP.NeutralModelLogTerminal

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section Aux

/-- A pull-back of an `ℝ`-Cartier divisor is `ℝ`-Cartier. -/
theorem isCartierCombination_of_isRCartierPullback' {X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, hpb, rfl⟩ := h
  exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), rfl⟩

theorem isRCartier_of_isCartierCombination {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D : RDivisor X} (h : IsCartierCombination D) :
    MMP.Fourfold.RDivisor.IsRCartier D := by
  obtain ⟨m, r, L, hL, hD⟩ := h
  have hD' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hD
  exact ⟨m, r, L, hL, fun Γ => by rw [hD', MMP.Fourfold.coeff_sum_smul_toRDivisor]⟩


section Rle

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]






end Rle

/-- A contraction is dominant: `𝒪_Z ⟶ q_* 𝒪_W` being an isomorphism forces `q` to be
surjective. -/
theorem isDominant_of_isContraction {k : Type} [Field k] {Z W : Scheme.{0}}
    {sZ : Z ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)} {q : W ⟶ Z}
    (hc : IsContraction k sZ sW q) : IsDominant q := by
  haveI := hc.isProper
  haveI : IsIntegral Z := hc.isVariety_target.toIsIntegral
  have hcl : IsClosed (Set.range q) := q.isClosedMap.isClosed_range
  have hsurj : Set.range q = Set.univ := by
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z, z ∉ Set.range q := by
      by_contra h
      exact hne (Set.eq_univ_of_forall fun z => by_contra fun hz => h ⟨z, hz⟩)
    let U : Z.Opens := ⟨(Set.range q)ᶜ, hcl.isOpen_compl⟩
    have hbot : q ⁻¹ᵁ U = ⊥ := by
      refine TopologicalSpace.Opens.ext (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · exact absurd ⟨x, rfl⟩ (show q x ∈ (Set.range q)ᶜ from hx)
      · exact hx.elim
    haveI : Nonempty U := ⟨⟨z, hz⟩⟩
    haveI : IsDomain Γ(Z, U) := IsIntegral.component_integral U
    haveI := hc.isIso_app U
    haveI : Subsingleton Γ(W, q ⁻¹ᵁ U) := by rw [hbot]; infer_instance
    have hb := (ConcreteCategory.isIso_iff_bijective (q.app U)).1 (hc.isIso_app U)
    haveI : Subsingleton Γ(Z, U) := hb.1.subsingleton
    exact not_subsingleton Γ(Z, U) ‹_›
  exact ⟨by rw [DenseRange, hsurj]; exact dense_univ⟩

end Aux

section Semiample


end Semiample

section Canonical


/-- `toRDivisor` is injective. -/
theorem toRDivisor_injective_iv {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2


end Canonical

section Nef

variable {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]


theorem isCartierCombination_add_smul' {D N : RDivisor X} (hD : IsCartierCombination D)
    (hN : IsCartierCombination N) (c : ℝ) : IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

theorem eq_zero_of_isNumericallyTrivialOver' {f : X ⟶ Y} {N : RDivisor X}
    (hN : IsNumericallyTrivialOver ℂ sX f N) {C : ProperCurve sX} (hC : C.IsContractedBy f)
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : IsRIntersectionNumber ℂ sX N r L C x) : x = 0 :=
  hN.2.2 C hC m r L x 0 Fin.elim0 Fin.elim0 0 hx
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩




end Nef

section StageS



end StageS

section Exceptional











end Exceptional

section LinSys

variable {X U : Scheme.{0}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]





end LinSys

section Core


end Core

end MMP.NeutralModelLogTerminal
