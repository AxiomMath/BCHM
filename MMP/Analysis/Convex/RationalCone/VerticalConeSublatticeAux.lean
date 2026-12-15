module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tsr_ak_upstairs_chart_vertical_pair`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_ak_upstairs_chart_vertical_pair` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_ak_upstairs_chart_vertical_pair

open TensorProduct




theorem inj_base {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N) :
    Function.Injective (N₁.subtype.baseChange ℝ) :=
  Module.Flat.lTensor_preserves_injective_linearMap _ N₁.injective_subtype

theorem tf_quot {N ι : Type*} [AddCommGroup N] (g : N →ₗ[ℤ] (ι → ℤ)) :
    Module.IsTorsionFree ℤ (N ⧸ LinearMap.ker g) := by
  refine ⟨fun r hr => ?_⟩
  have hr0 : r ≠ 0 := isRegular_iff_ne_zero.1 hr
  intro x y hxy
  induction x using Submodule.Quotient.induction_on with | _ x =>
  induction y using Submodule.Quotient.induction_on with | _ y =>
  have h : (Submodule.Quotient.mk (r • x - r • y) : N ⧸ LinearMap.ker g) = 0 := by
    simpa [sub_eq_zero] using hxy
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at h
  have : r • (g (x - y)) = 0 := by simpa [smul_sub] using h
  have h2 : g (x - y) = 0 := by
    rcases smul_eq_zero.1 this with h | h
    · exact absurd h hr0
    · exact h
  have : x - y ∈ LinearMap.ker g := h2
  rw [← sub_eq_zero]
  rw [← Submodule.Quotient.mk_sub]
  exact (Submodule.Quotient.mk_eq_zero _).2 this

theorem exists_retraction {N ι : Type*} [AddCommGroup N] [Module.Finite ℤ N]
    (g : N →ₗ[ℤ] (ι → ℤ)) :
    ∃ π : N →ₗ[ℤ] LinearMap.ker g, π ∘ₗ (LinearMap.ker g).subtype = LinearMap.id := by
  haveI := tf_quot g
  haveI : Module.Free ℤ (N ⧸ LinearMap.ker g) := Module.free_of_finite_type_torsion_free'
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (LinearMap.ker g).mkQ LinearMap.id
    (LinearMap.ker g).mkQ_surjective
  have key : ∀ n, n - h ((LinearMap.ker g).mkQ n) ∈ LinearMap.ker g := by
    intro n
    have := LinearMap.congr_fun hh ((LinearMap.ker g).mkQ n)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, this, sub_self]
  refine ⟨LinearMap.codRestrict _ (LinearMap.id - h ∘ₗ (LinearMap.ker g).mkQ) key, ?_⟩
  ext n
  have h0 : (Submodule.Quotient.mk (n : N) : N ⧸ LinearMap.ker g) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 n.2
  simp [h0]

theorem dual_retract {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N) (π : N →ₗ[ℤ] N₁)
    (hπ : π ∘ₗ N₁.subtype = LinearMap.id) (m₁ : ℝ ⊗[ℤ] Module.Dual ℤ N₁) :
    (N₁.subtype.dualMap).baseChange ℝ ((π.dualMap).baseChange ℝ m₁) = m₁ := by
  induction m₁ using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c f =>
    simp only [LinearMap.baseChange_tmul]
    congr 1
    ext x
    simp [LinearMap.dualMap_apply]
    have := LinearMap.congr_fun hπ x
    simp at this
    rw [this]


theorem map_hull_single {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N) (v : N₁) :
    (PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v}).map (N₁.subtype.baseChange ℝ) =
      PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] (v : N)} := by
  ext y
  rw [PointedCone.mem_map, PointedCone.mem_hull_singleton]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr, rfl⟩ := PointedCone.mem_hull_singleton.1 hx
    exact ⟨r, hr, by simp⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r • (1 : ℝ) ⊗ₜ[ℤ] v, PointedCone.mem_hull_singleton.2 ⟨r, hr, rfl⟩, by simp⟩


theorem pre_of_map {N : Type*} [AddCommGroup N] (N₁ : Submodule ℤ N) (v : N₁)
    (h : TensorProduct.mk ℤ ℝ N 1 ⁻¹'
      (((PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v}).map (N₁.subtype.baseChange ℝ) :
        _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] N)) =
      Set.range (fun n : ℕ => n • (v : N))) :
    TensorProduct.mk ℤ ℝ N₁ 1 ⁻¹'
      ((PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} : _root_.PointedCone ℝ _) : Set (ℝ ⊗[ℤ] N₁)) =
      Set.range (fun n : ℕ => n • v) := by
  ext n
  constructor
  · intro hn
    have : (↑n : N) ∈ Set.range (fun n : ℕ => n • (v : N)) := by
      rw [← h]
      exact PointedCone.mem_map.2 ⟨_, hn, by simp⟩
    obtain ⟨c, hc⟩ := this
    exact ⟨c, Subtype.ext (by simpa using hc)⟩
  · rintro ⟨c, rfl⟩
    exact PointedCone.mem_hull_singleton.2 ⟨c, by positivity, by simp [Nat.cast_smul_eq_nsmul]⟩

theorem dual_smul_basis {k r : ℕ} (hr : r ≤ k) (u : Module.Basis (Fin k) ℤ (Fin k → ℤ))
    (m : ℤ) (j : Fin r) (l : Fin k) :
    u.dualBasis l (m • u (Fin.castLE hr j)) = if Fin.castLE hr j = l then m else 0 := by
  rw [Module.Basis.coe_dualBasis, map_smul]
  by_cases h : Fin.castLE hr j = l
  · subst h; simp
  · simp [h, Module.Basis.coord_apply, Finsupp.single_apply, Ne.symm h]

end Helpers_lem_tsr_ak_upstairs_chart_vertical_pair
