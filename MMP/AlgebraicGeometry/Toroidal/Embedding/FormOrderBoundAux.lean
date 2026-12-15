module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness

/-!
Helpers of card `lem_tsr_sing_toroidal_form_bound`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_sing_toroidal_form_bound` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_sing_toroidal_form_bound

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori
open CategoryTheory.Limits TensorProduct




section Helpers



/-- **Comparing two forms along a divisor over `X`.** If `ord_Γ(τ) = ord_Γ(τ')` along every
prime divisor `Γ` through `f(η_E)`, then `ord_E(f^*τ) = ord_E(f^*τ')`: the ratio `τ / τ'` is a
unit at `f(η_E)` by algebraic Hartogs. -/
theorem ordPullback_eq_of_forall {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX)
    {n : ℕ} (hn : topologicalKrullDim X = n) (D : DivisorOver k sX)
    {τ τ' : RationalPluriForms sX n 1} (hτ : τ ≠ 0) (hτ' : τ' ≠ 0)
    (hord : ∀ Γ : MMP.Mori.PrimeDivisor X, D.f D.E.genericPoint ∈ Γ.support →
      Γ.ordForm τ = Γ.ordForm τ') :
    D.ordPullback τ = D.ordPullback τ' := by
  let := functionFieldAlgebra sX
  have := D.isIntegral
  have := D.isLocallyNoetherian
  have := D.isNormal
  have := D.isDominant
  have : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  obtain ⟨b, N, hN⟩ := D.exists_ordPullback_eq hX hn
  set c := (ZTensorPower.basis b 1).repr τ () with hc_def
  set c' := (ZTensorPower.basis b 1).repr τ' () with hc'_def
  have hc : c ≠ 0 := repr_ne_zero_of_ne_zero b hτ
  have hc' : c' ≠ 0 := repr_ne_zero_of_ne_zero b hτ'
  set g : X.functionField := c ^ (1 : ℤ) * c' ^ (-(1 : ℤ)) with hg_def
  have hg : g ≠ 0 := mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ hc')
  have hord' : ∀ Γ : MMP.Mori.PrimeDivisor X, D.f D.E.genericPoint ∈ Γ.support →
      X.ord g Γ.genericPoint = 0 := by
    intro Γ hΓ
    obtain ⟨NΓ, hNΓ⟩ := Γ.exists_ordForm_eq_ord_add_mul hd b
    have f1 : (Γ.ordForm τ : ℚ) = (X.ord c Γ.genericPoint : ℚ) + (1 : ℤ) * NΓ := by
      exact_mod_cast hNΓ 1 τ hτ
    have f2 : (Γ.ordForm τ' : ℚ) = (X.ord c' Γ.genericPoint : ℚ) + (1 : ℤ) * NΓ := by
      exact_mod_cast hNΓ 1 τ' hτ'
    have e : (Γ.ordForm τ : ℚ) = Γ.ordForm τ' := by exact_mod_cast hord Γ hΓ
    rw [hg_def, Scheme.ord_mul (zpow_ne_zero _ hc) (zpow_ne_zero _ hc'), ord_zpow _ hc,
      ord_zpow _ hc']
    have : (((1 : ℤ) : ℚ) * X.ord c Γ.genericPoint +
        -((1 : ℤ) : ℚ) * X.ord c' Γ.genericPoint) = 0 := by
      push_cast
      linear_combination e - f1 + f2
    exact_mod_cast this
  obtain ⟨u, hu, hug⟩ := exists_isUnit_algebraMap_stalk_eq_of_forall_ord_eq_zero _ hg hord'
  have hY0 : D.Y.ord (functionFieldMap D.f g) D.E.genericPoint = 0 := by
    rw [← hug, functionFieldMap_algebraMap_stalk]
    exact D.E.ord_algebraMap_of_isUnit (hu.map _)
  have hfc : functionFieldMap D.f c ≠ 0 := (map_ne_zero _).mpr hc
  have hfc' : functionFieldMap D.f c' ≠ 0 := (map_ne_zero _).mpr hc'
  rw [hg_def, map_mul, map_zpow₀, map_zpow₀,
    Scheme.ord_mul (zpow_ne_zero _ hfc) (zpow_ne_zero _ hfc'), ord_zpow _ hfc, ord_zpow _ hfc']
    at hY0
  have h1 : D.ordPullback τ =
      D.Y.ord (functionFieldMap D.f c) D.E.genericPoint + (1 : ℤ) * N := hN 1 τ hτ
  have h2 : D.ordPullback τ' =
      D.Y.ord (functionFieldMap D.f c') D.E.genericPoint + (1 : ℤ) * N := hN 1 τ' hτ'
  rw [h1, h2]
  push_cast at hY0 ⊢
  linarith

/-- **The bound transported along an equality of structure morphisms.** On a normal variety `W`,
if the orders of two nonzero rational `1`-canonical forms `τ₁`, `τ₂` (over equal structure
morphisms) agree along the prime divisors through `f(η_E)`, and `τ₂` has `ord_E(f^*τ₂) ≥ -1` for
all divisors over `W`, then `ord_E(f^*τ₁) ≥ -1`. -/
theorem neg_one_le_ordPullback_of_forall {W : Scheme.{0}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] {s₁ s₂ : W ⟶ Spec (.of ℂ)} (h : s₂ = s₁)
    (hW : IsNormalVariety ℂ s₁) {n : ℕ} (hn : topologicalKrullDim W = n)
    {τ₁ : RationalPluriForms s₁ n 1} {τ₂ : RationalPluriForms s₂ n 1} (h₁ : τ₁ ≠ 0)
    (h₂ : τ₂ ≠ 0) (D : DivisorOver ℂ s₁)
    (hord : ∀ Γ : MMP.Mori.PrimeDivisor W, D.f D.E.genericPoint ∈ Γ.support →
      Γ.ordForm τ₁ = Γ.ordForm τ₂)
    (hlc : ∀ D₂ : DivisorOver ℂ s₂, -1 ≤ D₂.ordPullback τ₂) : -1 ≤ D.ordPullback τ₁ := by
  subst h
  rw [ordPullback_eq_of_forall hW hn D h₁ h₂ hord]
  exact hlc D

section Toric

variable {k : Type u} [Field k] {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}

theorem free_of_isPerfPair_aux' {M : Type u} [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] : Module.Free ℤ M ∧ Module.Finite ℤ M :=
  ⟨Module.Free.of_equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm,
    Module.Finite.equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm⟩

theorem isAddTorsionFree_aux' {M : Type u} [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] : IsAddTorsionFree M := by
  haveI : Module.Free ℤ M := (free_of_isPerfPair_aux' p).1
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this



end Toric

section Chart

lemma etale_comp_fst {X S V W : Scheme.{u}} (f : X ⟶ S) (z : V ⟶ S) [Etale z]
    (c : W ⟶ CategoryTheory.Limits.pullback f z) [Etale c] :
    Etale (c ≫ CategoryTheory.Limits.pullback.fst f z) := by
  haveI : Etale (CategoryTheory.Limits.pullback.fst f z) :=
    MorphismProperty.of_isPullback (P := @Etale)
      (CategoryTheory.IsPullback.of_hasPullback f z).flip inferInstance
  infer_instance


variable (k : Type u) [Field k] {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {n : ℕ}



theorem comp_fst_structure {Xs A V W : Scheme.{u}} {ξ : Xs ⟶ A} {z : V ⟶ A}
    (c : W ⟶ pullback ξ z) {B : Scheme.{u}} (pA : A ⟶ B) (sV : V ⟶ B) (hz : z ≫ pA = sV)
    (sσ : Xs ⟶ B) (hξ : ξ ≫ pA = sσ) :
    c ≫ pullback.fst ξ z ≫ sσ = c ≫ pullback.snd ξ z ≫ sV := by
  rw [← hξ, ← hz, ← Category.assoc (pullback.fst ξ z), pullback.condition, Category.assoc]




end Chart

end Helpers

end Helpers_lem_tsr_sing_toroidal_form_bound
