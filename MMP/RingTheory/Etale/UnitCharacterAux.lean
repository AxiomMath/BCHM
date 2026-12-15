module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_base_change_chart_unit_character`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_base_change_chart_unit_character` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_base_change_chart_unit_character

universe u v w

open Algebra.GrothendieckAddGroup

section aux


theorem lift_of_apply' {M G : Type*} [AddCommMonoid M] [AddCommGroup G] (f : M →+ G)
    (a : M) : lift f (of a) = f a := by
  have h := DFunLike.congr_fun (Equiv.symm_apply_apply (lift (M := M) (G := G)) f) a
  rwa [lift_symm_apply] at h

theorem exists_int_functionals {G : Type v} [AddCommGroup G] [Module.Finite ℤ G]
    {ι : Type w} [Finite ι] [DecidableEq ι] (ψ : (ι →₀ ℤ) →ₗ[ℤ] G) (hψ : Function.Injective ψ) :
    ∃ (d : ℕ) (z : ι → G →+ ℤ), d ≠ 0 ∧
      ∀ i j, z i (ψ (Finsupp.single j 1)) = if i = j then (d : ℤ) else 0 := by
  haveI : Module.Injective ℤ ℚ := (Module.Baer.of_divisible ℚ).injective
  haveI := Fintype.ofFinite ι
  have hext : ∀ i, ∃ h : G →ₗ[ℤ] ℚ, ∀ f, h (ψ f) = (f i : ℚ) := by
    intro i
    obtain ⟨h, hh⟩ := Module.Injective.extension_property ℤ ℚ (ι →₀ ℤ) G ψ hψ
      ((Algebra.linearMap ℤ ℚ).comp (Finsupp.lapply i))
    refine ⟨h, fun f => ?_⟩
    have := LinearMap.congr_fun hh f
    simpa using this
  choose h hh using hext
  obtain ⟨s, hs⟩ := (Module.finite_def.1 (inferInstance : Module.Finite ℤ G))
  let d : ℕ := ∏ i, ∏ x ∈ s, (h i x).den
  have hd : d ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun x _ => (h i x).den_nz
  have hint : ∀ i x, ∃ n : ℤ, (n : ℚ) = d * h i x := by
    intro i
    let T : Submodule ℤ G :=
      Submodule.comap ((d : ℤ) • h i) (LinearMap.range (Algebra.linearMap ℤ ℚ))
    have hsT : (s : Set G) ⊆ T := by
      intro x hx
      have h1 : (h i x).den ∣ d :=
        (Finset.dvd_prod_of_mem (fun x => (h i x).den) hx).trans
          (Finset.dvd_prod_of_mem (fun i => ∏ x ∈ s, (h i x).den) (Finset.mem_univ i))
      obtain ⟨c, hc⟩ := h1
      refine ⟨c * (h i x).num, ?_⟩
      have := Rat.mul_den_eq_num (h i x)
      simp only [Algebra.linearMap_apply, LinearMap.smul_apply, zsmul_eq_mul, eq_intCast,
        Int.cast_natCast]
      rw [show (d : ℚ) = (h i x).den * c by exact_mod_cast hc]
      push_cast
      rw [← this]; ring
    have hle : (⊤ : Submodule ℤ G) ≤ T := by
      rw [← hs]; exact Submodule.span_le.2 hsT
    intro x
    obtain ⟨n, hn⟩ := Submodule.mem_comap.1 (hle (Submodule.mem_top (x := x)))
    refine ⟨n, ?_⟩
    simpa using hn
  choose zf hz using hint
  let z : ι → G →+ ℤ := fun i => AddMonoidHom.mk' (zf i) (fun a b => by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_add, hz, hz, hz, map_add, mul_add])
  refine ⟨d, z, hd, fun i j => ?_⟩
  apply Int.cast_injective (α := ℚ)
  show ((zf i _ : ℤ) : ℚ) = _
  rw [hz, hh, Finsupp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem exists_injective_linearMap {Q : Type v} [AddCommMonoid Q] {ι : Type w}
    [DecidableEq ι] (θ : (ι →₀ ℕ) →+ Q)
    (hθ : Function.Injective (lift ((of (M := Q)).comp θ))) :
    ∃ ψ : (ι →₀ ℤ) →ₗ[ℤ] Algebra.GrothendieckAddGroup Q, Function.Injective ψ ∧
      ∀ i, ψ (Finsupp.single i 1) = of (θ (Finsupp.single i 1)) := by
  let ψ : (ι →₀ ℤ) →ₗ[ℤ] Algebra.GrothendieckAddGroup Q :=
    Finsupp.linearCombination ℤ (fun i => of (θ (Finsupp.single i 1)))
  have hψe : ∀ i, ψ (Finsupp.single i 1) = of (θ (Finsupp.single i 1)) := fun i => by
    simp [ψ, Finsupp.linearCombination_single]
  let c : (ι →₀ ℕ) →+ (ι →₀ ℤ) := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
  have hc : ∀ a : ι →₀ ℕ, ψ (c a) = of (θ a) := by
    intro a
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single i n =>
      have h1 : (Finsupp.single i n : ι →₀ ℕ) = n • Finsupp.single i 1 := by
        simp [Finsupp.smul_single]
      have h2 : c (Finsupp.single i n) = Finsupp.single i (n : ℤ) := by
        simp [c]
      have h3 : (Finsupp.single i (n : ℤ) : ι →₀ ℤ) = n • Finsupp.single i 1 := by
        simp [Finsupp.smul_single]
      rw [h2, h1, h3, map_nsmul, map_nsmul, map_nsmul, hψe]
  refine ⟨ψ, ?_, hψe⟩
  rw [injective_iff_map_eq_zero]
  intro f hf
  let a : ι →₀ ℕ := Finsupp.mapRange Int.toNat rfl f
  let b : ι →₀ ℕ := Finsupp.mapRange Int.toNat rfl (-f)
  have hf' : f = c a - c b := by
    ext i
    simp [c, a, b]
  have h1 : of (θ a) = of (θ b) := by
    have : ψ (c a) = ψ (c b) := by
      rw [← sub_eq_zero, ← map_sub, ← hf', hf]
    rwa [hc, hc] at this
  have h2 : (of a : Algebra.GrothendieckAddGroup (ι →₀ ℕ)) = of b := by
    apply hθ
    rw [lift_of_apply', lift_of_apply']
    exact h1
  have h3 : a = b := of_injective h2
  rw [hf', h3, sub_self]

theorem finite_index {Q : Type v} [AddCommMonoid Q] [AddMonoid.FG Q] {ι : Type w}
    (ψ : (ι →₀ ℤ) →ₗ[ℤ] Algebra.GrothendieckAddGroup Q) (hψ : Function.Injective ψ) :
    Finite ι := by
  haveI : Module.Finite ℤ (Algebra.GrothendieckAddGroup Q) :=
    Module.Finite.iff_addGroup_fg.2 (AddGroup.fg_iff_addMonoid_fg.2 inferInstance)
  haveI : Module.Finite ℤ (ι →₀ ℤ) := Module.Finite.equiv (LinearEquiv.ofInjective ψ hψ).symm
  exact Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ι ℤ (ι →₀ ℤ))

end aux

end Helpers_lem_tzn1_base_change_chart_unit_character
