module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutCone
public import MMP.Analysis.Convex.RationalCone.DualRationalPolyhedral
public import MMP.Analysis.Convex.RationalCone.Duality

/-!
# The pushout cone is a cone

Let `N` be a lattice, `σ ⊆ N_ℝ` a strictly convex rational polyhedral cone, `φ : N → ℤ^ι` a
homomorphism and `h` an `ι × κ` integer matrix. Let `N_h = {(n, c) ∈ N × ℤ^κ : φ(n) = h c}` be the
lattice `pushoutDual φ h`, and let `π_{N,ℝ} : (N_h)_ℝ → N_ℝ` and `φ_{h,ℝ} : (N_h)_ℝ → ℝ^κ` be the
base changes to `ℝ` of the two projections. The pushout cone `pushoutCone σ φ h`,
`σ_h = {u ∈ (N_h)_ℝ : π_{N,ℝ}(u) ∈ σ, φ_{h,ℝ}(u) ∈ ℝ^κ_{≥0}}`, is again a cone in `(N_h)_ℝ`: it is
rational polyhedral and strictly convex.

## Main results

* `PointedCone.IsRationalPolyhedral.isRationalPolyhedral_pushoutCone_and_salient`: if `σ` is
  rational polyhedral and salient, then so is `pushoutCone σ φ h`.

## Implementation notes

The real vector space `N_ℝ` is generalized to `𝕜 ⊗[ℤ] N` for a linearly ordered field `𝕜`, and
a cone in `(N_h)_𝕜` is a pointed cone that is `PointedCone.IsRationalPolyhedral` and whose
underlying convex cone is `ConvexCone.Salient`.

Abramovich and Karu state the result for a weakly semistable cone `(σ, φ)` and a matrix `h`
with nonnegative entries. Neither is needed: `σ_h` is the preimage of the cone `σ × 𝕜^κ_{≥0}` under
the injective map `(N_h)_𝕜 → N_𝕜 × 𝕜^κ`, so it is strictly convex, and it is cut out by finitely
many lattice half-spaces of `(N_h)_𝕜` (the pullbacks of the facet inequalities of `σ` and the
coordinate inequalities), so it is rational polyhedral. Only that `σ` is itself a cone is used.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open TensorProduct

public section

namespace MMP

private lemma pairing_id_baseChange_comp {𝕜 K K' : Type*} [CommRing 𝕜] [AddCommGroup K]
    [AddCommGroup K'] (g : K' →ₗ[ℤ] K) (f : Module.Dual ℤ K) (u : 𝕜 ⊗[ℤ] K') :
    pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ K' →ₗ[ℤ] Module.Dual ℤ K')
        ((1 : 𝕜) ⊗ₜ[ℤ] (f ∘ₗ g)) u =
      pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ K →ₗ[ℤ] Module.Dual ℤ K)
        ((1 : 𝕜) ⊗ₜ[ℤ] f) (g.baseChange 𝕜 u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private lemma pairing_id_flip_baseChange_comp {𝕜 K K' : Type*} [CommRing 𝕜] [AddCommGroup K]
    [AddCommGroup K'] (g : K' →ₗ[ℤ] K) (f : Module.Dual ℤ K) (u : 𝕜 ⊗[ℤ] K') :
    pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ K →ₗ[ℤ] Module.Dual ℤ K).flip
        (g.baseChange 𝕜 u) ((1 : 𝕜) ⊗ₜ[ℤ] f) =
      pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ K' →ₗ[ℤ] Module.Dual ℤ K')
        ((1 : 𝕜) ⊗ₜ[ℤ] (f ∘ₗ g)) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [mul_comm]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private lemma eq_zero_of_pairing_proj {𝕜 κ : Type*} [CommRing 𝕜] [Fintype κ]
    (y : 𝕜 ⊗[ℤ] (κ → ℤ))
    (hy : ∀ l : κ, pairingBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip y
      ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ)) = 0) : y = 0 := by
  classical
  have key : ∀ y : 𝕜 ⊗[ℤ] (κ → ℤ), y = ∑ l, (pairingBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip y
      ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ))) •
        ((1 : 𝕜) ⊗ₜ[ℤ] (Pi.single l (1 : ℤ) : κ → ℤ)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      have hx : x = ∑ l, x l • (Pi.single l (1 : ℤ) : κ → ℤ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hv : pairingBaseChange 𝕜
          (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip (a ⊗ₜ[ℤ] x)
          ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ)) = a * (x l : 𝕜) := by
        simp [mul_comm]
      rw [hv, TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, zsmul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    | add x y hx hy =>
      conv_lhs => rw [hx, hy]
      simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
  exact (key y).trans (Finset.sum_eq_zero fun l _ => by rw [hy l, zero_smul])

private lemma eq_zero_of_pushout {𝕜 N ι κ : Type*} [CommRing 𝕜] [Module.Flat ℤ 𝕜]
    [AddCommGroup N] [Fintype κ] (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (u : 𝕜 ⊗[ℤ] pushoutDual φ h)
    (h1 : (LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜 u = 0)
    (h2 : ∀ l : κ, pairingBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip
      ((LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜 u)
      ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ)) = 0) : u = 0 := by
  have h3 := eq_zero_of_pairing_proj _ h2
  have hinj : Function.Injective ((pushoutDual φ h).subtype.baseChange 𝕜) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  refine hinj ?_
  have hid : (LinearMap.id : N × (κ → ℤ) →ₗ[ℤ] N × (κ → ℤ)) =
      LinearMap.inl ℤ N (κ → ℤ) ∘ₗ LinearMap.fst ℤ N (κ → ℤ) +
        LinearMap.inr ℤ N (κ → ℤ) ∘ₗ LinearMap.snd ℤ N (κ → ℤ) := by
    ext <;> simp
  have := LinearMap.congr_fun (congrArg (LinearMap.baseChange 𝕜) hid)
    ((pushoutDual φ h).subtype.baseChange 𝕜 u)
  rw [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_comp,
    LinearMap.baseChange_id] at this
  have e1 : (LinearMap.fst ℤ N (κ → ℤ)).baseChange 𝕜
      ((pushoutDual φ h).subtype.baseChange 𝕜 u) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; exact h1
  have e2 : (LinearMap.snd ℤ N (κ → ℤ)).baseChange 𝕜
      ((pushoutDual φ h).subtype.baseChange 𝕜 u) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]; exact h3
  rw [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, e1,
    e2, LinearMap.map_zero, LinearMap.map_zero, add_zero] at this
  rw [this, LinearMap.map_zero]

private lemma exists_finset_mem_iff {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ) :
    ∃ F : Finset (Module.Dual ℤ N), ∀ w : 𝕜 ⊗[ℤ] N, w ∈ σ ↔ ∀ f ∈ F, 0 ≤
      pairingBaseChange 𝕜 (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((1 : 𝕜) ⊗ₜ[ℤ] f) w := by
  obtain ⟨F, hF⟩ := PointedCone.IsRationalPolyhedral.dualConeBaseChange hσ
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip
  have hdd := PointedCone.IsRationalPolyhedral.dualConeBaseChange_dualConeBaseChange_flip
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσ
  refine ⟨F, fun w => ?_⟩
  rw [← SetLike.mem_coe, ← hdd]
  change w ∈ PointedCone.dual _ _ ↔ _
  rw [hF, PointedCone.dual_hull, PointedCone.mem_dual]
  simp

private lemma mem_pushoutCone_iff_aux {𝕜 N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N] [Fintype κ]
    (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (u : 𝕜 ⊗[ℤ] pushoutDual φ h) :
    u ∈ pushoutCone σ φ h ↔
      ((LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜 u ∈ σ ∧
      ∀ l : κ, 0 ≤ pairingBaseChange 𝕜
        (LinearMap.id : Module.Dual ℤ (κ → ℤ) →ₗ[ℤ] Module.Dual ℤ (κ → ℤ)).flip
        ((LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype).baseChange 𝕜 u)
        ((1 : 𝕜) ⊗ₜ[ℤ] (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ))) := by
  refine and_congr Iff.rfl ?_
  change _ ∈ PointedCone.dual _ _ ↔ _
  rw [PointedCone.mem_dual]
  simp

/-- The pushout cone of a rational polyhedral cone is rational polyhedral. -/
public theorem isRationalPolyhedral_pushoutCone
    {𝕜 N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype κ]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) :
    PointedCone.IsRationalPolyhedral (pushoutCone σ φ h) := by
  classical
  obtain ⟨F, hF⟩ := exists_finset_mem_iff hσ
  set π : pushoutDual φ h →ₗ[ℤ] N := LinearMap.fst ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype
  set ψ : pushoutDual φ h →ₗ[ℤ] (κ → ℤ) :=
    LinearMap.snd ℤ N (κ → ℤ) ∘ₗ (pushoutDual φ h).subtype
  let T : Finset (Module.Dual ℤ (pushoutDual φ h)) :=
    F.image (fun f => f ∘ₗ π) ∪
      Finset.univ.image (fun l : κ => (LinearMap.proj l : (κ → ℤ) →ₗ[ℤ] ℤ) ∘ₗ ψ)
  let C : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] Module.Dual ℤ (pushoutDual φ h)) :=
    _root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (T : Set _))
  have hEq : pushoutCone σ φ h = MMP.dualConeBaseChange 𝕜
      (LinearMap.id : Module.Dual ℤ (pushoutDual φ h) →ₗ[ℤ] Module.Dual ℤ (pushoutDual φ h))
      (C : Set (𝕜 ⊗[ℤ] Module.Dual ℤ (pushoutDual φ h))) := by
    ext u
    change u ∈ pushoutCone σ φ h ↔ u ∈ PointedCone.dual _ _
    rw [PointedCone.dual_hull, PointedCone.mem_dual, mem_pushoutCone_iff_aux, hF]
    simp only [Set.forall_mem_image, Finset.mem_coe, T, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩ t ht
      rcases ht with ⟨f, hf, rfl⟩ | ⟨l, rfl⟩
      · rw [pairing_id_baseChange_comp]
        exact h1 f hf
      · rw [← pairing_id_flip_baseChange_comp]
        exact h2 l
    · intro H
      refine ⟨fun f hf => ?_, fun l => ?_⟩
      · rw [← pairing_id_baseChange_comp]
        exact H (Or.inl ⟨f, hf, rfl⟩)
      · have := H (Or.inr ⟨l, rfl⟩)
        rwa [pairing_id_flip_baseChange_comp]
  have hfin : Module.Finite ℤ (pushoutDual φ h) :=
    Module.Finite.of_injective (pushoutDual φ h).subtype Subtype.val_injective
  rw [hEq]
  exact PointedCone.IsRationalPolyhedral.dualConeBaseChange ⟨T, rfl⟩ _

/-- The pushout cone of a salient cone is salient. -/
public theorem salient_pushoutCone
    {𝕜 N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup N] [Fintype κ]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) :
    ((pushoutCone σ φ h : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] pushoutDual φ h)) :
      ConvexCone 𝕜 (𝕜 ⊗[ℤ] pushoutDual φ h)).Salient := by
  intro u hu hu0 hneg
  obtain ⟨h1, h2⟩ := (mem_pushoutCone_iff_aux σ φ h u).1 hu
  obtain ⟨h1', h2'⟩ := (mem_pushoutCone_iff_aux σ φ h (-u)).1 hneg
  simp only [LinearMap.map_neg] at h1' h2'
  refine hu0 (eq_zero_of_pushout φ h u ?_ fun l => ?_)
  · by_contra hne
    exact hσs _ h1 hne h1'
  · refine le_antisymm ?_ (h2 l)
    have := h2' l
    rwa [LinearMap.neg_apply, neg_nonneg] at this

/-- The pushout cone `σ_h ⊆ 𝕜 ⊗[ℤ] N_h` of a strictly convex rational polyhedral cone
`σ ⊆ 𝕜 ⊗[ℤ] N` along `φ : N → ℤ^ι` and `h : Matrix ι κ ℤ` is a cone: it is rational polyhedral
and strictly convex. -/
@[mmp "lem_tsr_ws_pushout_cone_is_cone"]
public theorem PointedCone.IsRationalPolyhedral.isRationalPolyhedral_pushoutCone_and_salient
    {𝕜 N ι κ : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype κ]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) :
    PointedCone.IsRationalPolyhedral (pushoutCone σ φ h) ∧
      ((pushoutCone σ φ h : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] pushoutDual φ h)) :
        ConvexCone 𝕜 (𝕜 ⊗[ℤ] pushoutDual φ h)).Salient :=
  ⟨isRationalPolyhedral_pushoutCone hσ φ h, salient_pushoutCone hσs φ h⟩

end MMP

end
