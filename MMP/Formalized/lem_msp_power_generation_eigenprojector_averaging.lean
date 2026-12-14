module
public import Mathlib
public import MMP.Attr

/-!
# Averaging projectors onto character eigenspaces

Let `Γ` be a finite group whose order is invertible in a commutative ring `𝒪`, let
`χ : Γ →* 𝒪ˣ` be a character and let `ρ : Γ →* End_𝒪(M)` be a representation of `Γ` on an
`𝒪`-module `M`. The averaging operator `e = |Γ|⁻¹ ∑_g χ(g)⁻¹ ρ(g)` is an `𝒪`-linear
endomorphism of `M` with values in the `χ`-eigenspace `F = {u | ρ(g) u = χ(g) u for all g}`,
and it is the identity on `F`. Hence `e` is idempotent with image `F`, and for every
`Γ`-stable submodule `M' ⊆ M` the image `e(M')` is `F ∩ M'`.

## Main results

* `eigenprojector_averaging`: the properties of the averaging operator `e`.

## Implementation notes

* The operator `e` is taken as an element of `M →ₗ[𝒪] M` equal to the averaging sum, so its
  `𝒪`-linearity is part of its type.
-/

namespace MMP.Flips

/-- The averaging operator `e = |Γ|⁻¹ ∑_g χ(g)⁻¹ ρ(g)` of a character `χ` of a finite group `Γ`
of invertible order maps `M` into the `χ`-eigenspace of `ρ`, is the identity on that eigenspace,
is idempotent with image the eigenspace, and maps each `Γ`-stable submodule `M'` onto the
intersection of the eigenspace with `M'`. -/
@[mmp "lem_msp_power_generation_eigenprojector_averaging"]
public theorem eigenprojector_averaging {𝒪 Γ M : Type*} [CommRing 𝒪] [Group Γ] [Fintype Γ]
    [Invertible (Fintype.card Γ : 𝒪)] [AddCommGroup M] [Module 𝒪 M]
    (χ : Γ →* 𝒪ˣ) (ρ : Representation 𝒪 Γ M) (e : M →ₗ[𝒪] M)
    (he : e = ⅟(Fintype.card Γ : 𝒪) • ∑ g : Γ, (((χ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g) :
    (∀ u : M, ∀ g : Γ, ρ g (e u) = (χ g : 𝒪) • e u) ∧
    (∀ u : M, (∀ g : Γ, ρ g u = (χ g : 𝒪) • u) → e u = u) ∧
    e ∘ₗ e = e ∧
    Set.range e = {u : M | ∀ g : Γ, ρ g u = (χ g : 𝒪) • u} ∧
    ∀ M' : Submodule 𝒪 M, (∀ g : Γ, ∀ u ∈ M', ρ g u ∈ M') →
      e '' (M' : Set M) = {u : M | ∀ g : Γ, ρ g u = (χ g : 𝒪) • u} ∩ (M' : Set M) := by
  have heu : ∀ u, e u = ⅟(Fintype.card Γ : 𝒪) • ∑ g : Γ, (((χ g)⁻¹ : 𝒪ˣ) : 𝒪) • ρ g u := by
    intro u
    rw [he]
    simp [LinearMap.sum_apply]
  have h1 : ∀ u : M, ∀ g : Γ, ρ g (e u) = (χ g : 𝒪) • e u := by
    intro u g'
    rw [heu, map_smul, map_sum, smul_comm (χ g' : 𝒪)]
    congr 1
    rw [Finset.smul_sum,
      ← Equiv.sum_comp (Equiv.mulLeft g')
        (fun y => (χ g' : 𝒪) • (((χ y)⁻¹ : 𝒪ˣ) : 𝒪) • ρ y u)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulLeft, map_smul, ← Module.End.mul_apply, ← map_mul, map_mul,
      mul_inv_rev, Units.val_mul, smul_smul]
    rw [mul_left_comm]
    simp
  have h2 : ∀ u : M, (∀ g : Γ, ρ g u = (χ g : 𝒪) • u) → e u = u := by
    intro u hu
    rw [heu]
    simp only [hu, smul_smul, Units.inv_mul, one_smul, Finset.sum_const, Finset.card_univ,
      Finset.sum_const]
    rw [← Nat.cast_smul_eq_nsmul 𝒪, smul_smul, invOf_mul_self, one_smul]
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · ext u
    exact h2 _ (h1 u)
  · ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact h1 v
    · intro hu
      exact ⟨u, h2 u hu⟩
  · intro M' hM'
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨h1 v, ?_⟩
      rw [heu]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
      exact Submodule.smul_mem _ _ (hM' g v hv)
    · rintro ⟨hu, hu'⟩
      exact ⟨u, hu', h2 u hu⟩

end MMP.Flips
