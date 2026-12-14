module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.NumericallyTrivialNef
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections

/-!
Helpers of card `lem_bfm_cover_local`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfm_cover_local` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfm_cover_local

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips











theorem exists_pos_le_forall' {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, c ≤ f j := by
  by_cases hne : Nonempty ι
  · obtain ⟨j₀, hj₀⟩ := Finite.exists_min f
    exact ⟨f j₀, hf j₀, hj₀⟩
  · exact ⟨1, one_pos, fun j => (hne ⟨j⟩).elim⟩

theorem qdivisor_toRDivisor_smul {Y : Scheme.{0}} (c : ℚ) (D : QDivisor Y) :
    QDivisor.toRDivisor (c • D) = (c : ℝ) • QDivisor.toRDivisor D := by
  ext Γ
  show (((c • D).coeff Γ : ℚ) : ℝ) = (c : ℝ) * ((D.coeff Γ : ℚ) : ℝ)
  simp [DivisorWithCoeffs.coeff_apply]


theorem isLogCanonical_of_klt' {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {n : ℕ} {K : Divisor Y} {Θ : RDivisor Y} (hklt : IsKawamataLogTerminal sY n K Θ) :
    IsLogCanonical sY n K Θ :=
  ⟨hklt.1, hklt.2.1, hklt.2.2.1, fun F hF a ha => by
    have := hklt.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
    linarith⟩
















theorem compHom_compHom' {X Y Z T : Scheme.{0}} (φ : X.RationalMap Y) (f : Y ⟶ Z)
    (g : Z ⟶ T) : (φ.compHom f).compHom g = φ.compHom (f ≫ g) := by
  obtain ⟨φ', rfl⟩ := φ.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  rfl


end Helpers_lem_bfm_cover_local
