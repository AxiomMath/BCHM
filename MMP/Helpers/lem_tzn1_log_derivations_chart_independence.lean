module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_log_derivations_chart_independence`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_log_derivations_chart_independence` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_log_derivations_chart_independence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite




theorem indep_gen_ext {Q : Type*} [AddCommMonoid Q]
    {N : AddSubgroup (Algebra.GrothendieckAddGroup Q)} {k : Type*} [AddCommGroup k]
    (l₁ l₂ : (Algebra.GrothendieckAddGroup Q ⧸ N) →+ k)
    (h : ∀ q, l₁ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)) =
      l₂ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) : l₁ = l₂ := by
  have key : l₁.comp (QuotientAddGroup.mk' N) = l₂.comp (QuotientAddGroup.mk' N) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    ext q
    exact h q
  apply AddMonoidHom.ext
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact DFunLike.congr_fun key x

theorem indep_lin_alg {k : Type*} [Field k] {ι Q G : Type*} [Fintype ι] [AddCommGroup G]
    (ℓ : ι → (G →+ k)) (e : Q → G)
    (hgen : ∀ l₁ l₂ : G →+ k, (∀ q, l₁ (e q) = l₂ (e q)) → l₁ = l₂)
    (hli : LinearIndependent k ℓ) {R : Type*} [CommRing R] (κ : k →+* R) (b : ι → R)
    (h : ∀ q, ∑ i, b i * κ (ℓ i (e q)) = 0) : b = 0 := by
  classical
  let E : Q → Module.Dual k (ι → k) := fun q => ∑ i, ℓ i (e q) • LinearMap.proj i
  have hE : ∀ q (v : ι → k), E q v = ∑ i, ℓ i (e q) * v i := by
    intro q v; simp [E]
  have hspan : Submodule.span k (Set.range E) = ⊤ := by
    by_contra hne
    have hlt : Submodule.span k (Set.range E) < ⊤ := lt_top_iff_ne_top.2 hne
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
    obtain ⟨v, hv'⟩ := (Module.evalEquiv k (ι → k)).surjective f
    have hv : ∀ q, E q v = 0 := by
      intro q
      have h1 : f (E q) ∈ Submodule.map f (Submodule.span k (Set.range E)) :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨q, rfl⟩)
      rw [hmap, Submodule.mem_bot] at h1
      rw [← hv'] at h1
      simpa using h1
    have hv0 : v = 0 := by
      have h0 : ∑ i, v i • ℓ i = 0 := by
        apply hgen
        intro q
        simp only [AddMonoidHom.coe_finset_sum, AddMonoidHom.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, map_zero, AddMonoidHom.zero_apply]
        have := hv q
        rw [hE] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have := Fintype.linearIndependent_iff.1 hli v h0
      ext i; exact this i
    apply hf
    rw [← hv', hv0]; simp
  have key : ∀ φ ∈ Submodule.span k (Set.range E), ∑ i, b i * κ (φ (Pi.single i 1)) = 0 := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, rfl⟩ := hx
      have := h q
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hE]
      simp [Pi.single_apply]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [LinearMap.add_apply, map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      simp only [LinearMap.smul_apply, smul_eq_mul, map_mul]
      calc ∑ i, b i * (κ a * κ (x (Pi.single i 1))) = κ a * ∑ i, b i * κ (x (Pi.single i 1)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hx, mul_zero]
  funext j
  have := key (LinearMap.proj j) (by rw [hspan]; trivial)
  simpa [Pi.single_apply] using this

theorem indep_d_restrict {X S : Scheme.{u}} (g : X ⟶ S)
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (U₁ : X.Opens)
    (x : Γ(X, ⊤)) :
    D.d (X := op U₁) (X.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op x) =
      X.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op (D.d (X := op ⊤) x) :=
  D.d_map (X := op ⊤) (Y := op U₁) (homOfLE (le_top : U₁ ≤ ⊤)).op x

end Helpers_lem_tzn1_log_derivations_chart_independence
