module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.Analysis.Complex.CauchyTransformRungeMontel

/-!
Helpers of card `lem_bfm_pseff_pushforward`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfm_pseff_pushforward` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfm_pseff_pushforward

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori





section Aux


/-- A sum of two relatively ample `ℝ`-divisors is relatively ample. -/
theorem isRelativelyAmple_add_aux {Y Z : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] {g : Y ⟶ Z} {A A' : RDivisor Y} (hA : MMP.Flips.IsRelativelyAmple g A)
    (hA' : MMP.Flips.IsRelativelyAmple g A') : MMP.Flips.IsRelativelyAmple g (A + A') := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨m', r', L', -, hr', hL', rfl⟩ := hA'
  refine ⟨m + m', Fin.append r r', Fin.append L L', by omega, fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hr j
    · simpa using hr' j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]; simp

/-- A positive multiple of a relatively ample Cartier divisor is relatively ample. -/
theorem isRelativelyAmple_smul_toRDivisor_aux {Y Z : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {g : Y ⟶ Z} {r : ℝ} (hr : 0 < r) {L : Divisor Y}
    (hL : MMP.Flips.IsRelativelyAmpleCartier g L) :
    MMP.Flips.IsRelativelyAmple g (r • Divisor.toRDivisor L) :=
  ⟨1, fun _ => r, fun _ => L, le_rfl, fun _ => hr, fun _ => hL, by simp⟩


/-- A scheme separated over a field is separated. -/
theorem isSeparated_of_isSeparated_aux {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsSeparated sX] : X.IsSeparated := by
  refine ⟨?_⟩
  rw [show (Limits.terminal.from X) = sX ≫ Limits.terminal.from (Spec (.of k)) from
    Limits.terminal.hom_ext _ _]
  infer_instance


end Aux

end Helpers_lem_bfm_pseff_pushforward
