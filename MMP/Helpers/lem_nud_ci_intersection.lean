module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.OneCycles

/-!
Helpers of card `lem_nud_ci_intersection`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_nud_ci_intersection` is a card.
-/

@[expose] public section

namespace Helpers_lem_nud_ci_intersection

universe u

open CategoryTheory AlgebraicGeometry




theorem map_comap_sup {X : Scheme.{u}} (W Z : X.IdealSheafData) :
    (Z.comap W.subschemeι).map W.subschemeι = W ⊔ Z := by
  have hle : W ≤ W ⊔ Z := le_sup_left
  apply le_antisymm
  · set ι := W.subschemeι
    let q := Scheme.IdealSheafData.inclusion hle
    have hq : q ≫ ι = (W ⊔ Z).subschemeι := Scheme.IdealSheafData.inclusion_subschemeι hle
    let q' : (W ⊔ Z).subscheme ⟶ Limits.pullback ι Z.subschemeι :=
      Limits.pullback.lift q (Scheme.IdealSheafData.inclusion (le_sup_right : Z ≤ W ⊔ Z)) (by
        rw [hq]; exact (Scheme.IdealSheafData.inclusion_subschemeι _).symm)
    have h1 : Z.comap ι ≤ q.ker := by
      have : q = q' ≫ Limits.pullback.fst ι Z.subschemeι := by simp [q']
      rw [this]
      exact Scheme.Hom.le_ker_comp q' _
    have h2 : (Z.comap ι).map ι ≤ q.ker.map ι := Scheme.IdealSheafData.map_mono ι h1
    calc _ ≤ q.ker.map ι := h2
      _ = (q ≫ ι).ker := Scheme.IdealSheafData.map_ker _ _
      _ = W ⊔ Z := by rw [hq, Scheme.IdealSheafData.ker_subschemeι]
  · refine sup_le ?_ ?_
    · calc W = W.subschemeι.ker := (Scheme.IdealSheafData.ker_subschemeι W).symm
        _ ≤ _ := Scheme.Hom.le_ker_comp _ _
    · exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl


/-- Closed immersions with the same kernel have the same dimension. -/
theorem topologicalKrullDim_eq_of_ker_eq {X Z Z' : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (i' : Z' ⟶ X) [IsClosedImmersion i'] (h : i.ker = i'.ker) :
    topologicalKrullDim Z = topologicalKrullDim Z' := by
  haveI := IsClosedImmersion.isIso_lift i' i h.symm
  exact (Scheme.homeoOfIso (asIso (IsClosedImmersion.lift i' i h.symm.le))).isHomeomorph.topologicalKrullDim_eq


/-- The family `B₁, …, B_d, L, …, L` with `m` copies of `L`. -/
noncomputable abbrev ciFamily {X : Scheme.{u}} (L : X.Modules) (d : ℕ)
    (B : Fin d → X.Modules) (m : ℕ) : Fin (d + m) → X.Modules :=
  Fin.append B fun _ : Fin m => L

theorem ciFamily_last {X : Scheme.{u}} (L : X.Modules) (d : ℕ) (B : Fin d → X.Modules)
    (m : ℕ) : ciFamily L d B (m + 1) (Fin.last (d + m)) = L := by
  have h1 : (Fin.last (d + m) : Fin (d + (m + 1))) = Fin.natAdd d (Fin.last m) := Fin.ext rfl
  rw [h1]
  exact Fin.append_right B _ _

theorem ciFamily_castSucc {X : Scheme.{u}} (L : X.Modules) (d : ℕ)
    (B : Fin d → X.Modules) (m : ℕ) (t : Fin (d + m)) :
    ciFamily L d B (m + 1) (Fin.castSucc t) = ciFamily L d B m t := by
  induction t using Fin.addCases with
  | left a =>
    have h1 : (Fin.castSucc (Fin.castAdd m a) : Fin (d + (m + 1))) = Fin.castAdd (m + 1) a :=
      Fin.ext rfl
    rw [h1]
    exact (Fin.append_left B _ a).trans (Fin.append_left B _ a).symm
  | right b =>
    have h1 : (Fin.castSucc (Fin.natAdd d b) : Fin (d + (m + 1))) =
        Fin.natAdd d (Fin.castSucc b) := Fin.ext rfl
    rw [h1]
    exact (Fin.append_right B (fun _ : Fin (m + 1) => L) (Fin.castSucc b)).trans
      (Fin.append_right B (fun _ : Fin m => L) b).symm


theorem ciFamily_zero {X : Scheme.{u}} (L : X.Modules) (d : ℕ) (B : Fin d → X.Modules) :
    ciFamily L d B 0 = B := by
  funext t
  exact Fin.append_left B (fun _ : Fin 0 => L) t



end Helpers_lem_nud_ci_intersection
