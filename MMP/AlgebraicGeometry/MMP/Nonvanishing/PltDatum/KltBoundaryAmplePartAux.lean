module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.MMP.Flip.FlippedCurveDiscrepancy
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBaseTwist
public import MMP.AlgebraicGeometry.MMP.Flip.RelativePicardNumberOne
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier
public import MMP.AlgebraicGeometry.Divisor.LinearlyTrivialOver

/-!
Helpers of card `lem_bnv_plt_section_klt_boundary`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bnv_plt_section_klt_boundary` is a card.
-/

@[expose] public section

namespace Helpers_lem_bnv_plt_section_klt_boundary

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips




section Aux




theorem toRDivisor_smul_aux {Y : Scheme.{0}} (q : ℚ) (D : QDivisor Y) :
    QDivisor.toRDivisor (q • D) = (q : ℝ) • QDivisor.toRDivisor D := by
  ext Q
  change (((q • D) Q : ℚ) : ℝ) = (q : ℝ) * ((D Q : ℚ) : ℝ)
  simp



open scoped Classical in





/-- `A - (m - 1) c H` is ample if `A` and `A - m c H` are. -/
theorem isRelativelyAmple_sub_aux {X : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] {sX : X ⟶ Spec (.of ℂ)} {A H : RDivisor X} {m : ℕ} (hm : 0 < m) (c : ℝ)
    (hA : IsRelativelyAmple sX A) (hAH : IsRelativelyAmple sX (A - ((m : ℝ) * c) • H)) :
    IsRelativelyAmple sX (A - (((m : ℝ) - 1) * c) • H) := by
  rcases Nat.lt_or_ge 1 m with h2 | h1
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast h2
    have hmpos : (0 : ℝ) < m := by linarith
    have e : A - (((m : ℝ) - 1) * c) • H =
        (1 / (m : ℝ)) • A + (((m : ℝ) - 1) / m) • (A - ((m : ℝ) * c) • H) := by
      refine Finsupp.ext fun P => ?_
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e]
    exact (hA.smul (by positivity)).add (hAH.smul (by apply div_pos <;> linarith))
  · have : m = 1 := by omega
    subst this
    simpa using hA


end Aux

end Helpers_lem_bnv_plt_section_klt_boundary
