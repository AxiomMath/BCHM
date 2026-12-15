module
public import MMP.Analysis.Convex.RationalCone.CutConeDual
public import MMP.Analysis.Convex.Fan.LinearityCone
public import MMP.Analysis.Convex.RationalCone.ToricMonoidDualPresentation

/-!
# Pulling back a linearity subdivision along a lattice map

Let `φ : N → N'` be a homomorphism of lattices with dual map `φ^* : M' → M`, let `σ ⊆ N_ℝ` and
`σ' ⊆ N'_ℝ` be cones with `φ_ℝ(σ) ⊆ σ'`, and let `A' ⊆ M'` be finite and nonempty. For `u ∈ σ`
the order functions satisfy `ψ_{φ^*A'}(u) = ψ_{A'}(φ_ℝ u)`, so the linearity cone of `φ^* a'` for
`φ^* A'` is `σ ∩ φ_ℝ⁻¹(σ'_{a'})`. Computing its dual cone, every cone `κ` of the linearity
subdivision `Σ_{φ^*A'}` of `σ` is of the form `κ = F ∩ φ_ℝ⁻¹(τ')`, where `F` is a face of `σ` and
`τ' ∈ Σ_{A'}` is a cone of the linearity subdivision of `σ'`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_eq_inter_preimage_of_mem_linearitySubdivision_image`:
  every `κ ∈ linearitySubdivision 𝕜 p σ (A'.image ψ) _` is `F ∩ (φ.baseChange 𝕜)⁻¹' τ'` with
  `PointedCone.IsExposedFaceOf p F σ` and `τ' ∈ linearitySubdivision 𝕜 p' σ' A' hA'`.

## Implementation notes

As for `image_subset_toricMonoid_of_mapsTo`, the lattices `N`, `N'` with their dual lattices `M`,
`M'` are encoded as perfect pairings `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, `p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ`, and the
dual map `φ^*` is a map `ψ : M' →ₗ[ℤ] M` with `p (ψ m') u = p' m' (φ u)`; for the evaluation
pairings it is `φ.dualMap`. The real extension `φ_ℝ` is `φ.baseChange 𝕜` for a linearly ordered
field `𝕜`, and `φ^* A'` is the finset `A'.image ψ`.

The cone `σ` is assumed rational polyhedral but not strictly convex, and `σ'` rational polyhedral
and strictly convex. The hypothesis `A' ⊆ P_{σ'}` of [KKMS73], which gives `φ^* A' ⊆ P_σ`
(`image_subset_toricMonoid_of_mapsTo`), is not needed and is not imposed. The equality
`κ = F ∩ φ_ℝ⁻¹(τ')` is an equality of underlying sets.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

section Aux

variable {R 𝕜 M N M' N' : Type*} [CommRing R] [Field 𝕜] [Algebra R 𝕜]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

private lemma pairingBaseChange_flip_apply (p : M →ₗ[R] N →ₗ[R] R) (u : 𝕜 ⊗[R] N)
    (m : 𝕜 ⊗[R] M) :
    pairingBaseChange 𝕜 p.flip u m = pairingBaseChange 𝕜 p m u := by
  have : pairingBaseChange 𝕜 p.flip = (pairingBaseChange 𝕜 p).flip := by
    apply TensorProduct.AlgebraTensorModule.curry_injective
    ext l l'
    simp
  rw [this]
  rfl

private lemma pairingBaseChange_baseChange_apply {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} {φ : N →ₗ[R] N'} {ψ : M' →ₗ[R] M}
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) (y : 𝕜 ⊗[R] M') (u : 𝕜 ⊗[R] N) :
    pairingBaseChange 𝕜 p (ψ.baseChange 𝕜 y) u =
      pairingBaseChange 𝕜 p' y (φ.baseChange 𝕜 u) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul c m' =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul d n => simp [hφψ]

private lemma pairingBaseChange_one_tmul_apply {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} {φ : N →ₗ[R] N'} {ψ : M' →ₗ[R] M}
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) (m' : M') (u : 𝕜 ⊗[R] N) :
    pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[R] ψ m') u =
      pairingBaseChange 𝕜 p' ((1 : 𝕜) ⊗ₜ[R] m') (φ.baseChange 𝕜 u) := by
  simpa using pairingBaseChange_baseChange_apply (𝕜 := 𝕜) hφψ ((1 : 𝕜) ⊗ₜ[R] m') u

private lemma pairingBaseChange_flip_add_baseChange_apply {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} {φ : N →ₗ[R] N'} {ψ : M' →ₗ[R] M}
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) (u : 𝕜 ⊗[R] N) (w₁ : 𝕜 ⊗[R] M)
    (w₂ : 𝕜 ⊗[R] M') :
    pairingBaseChange 𝕜 p.flip u (w₁ + ψ.baseChange 𝕜 w₂) =
      pairingBaseChange 𝕜 p.flip u w₁ + pairingBaseChange 𝕜 p'.flip (φ.baseChange 𝕜 u) w₂ := by
  simp only [map_add, pairingBaseChange_flip_apply, pairingBaseChange_baseChange_apply hφψ]

private lemma exists_pointedCone_coe_eq_inter_ker [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (p : M →ₗ[R] N →ₗ[R] R) (X : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N)) (m : 𝕜 ⊗[R] M) :
    ∃ F : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N), (F : Set (𝕜 ⊗[R] N)) =
      (X : Set (𝕜 ⊗[R] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u m = 0} := by
  refine ⟨X ⊓ dualConeBaseChange 𝕜 p {m, -m}, ?_⟩
  ext u
  simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq,
    PointedCone.mem_dual, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    map_neg, LinearMap.neg_apply, pairingBaseChange_flip_apply]
  constructor
  · rintro ⟨hu, h1, h2⟩
    exact ⟨hu, le_antisymm (by linarith) h1⟩
  · rintro ⟨hu, h⟩
    exact ⟨hu, h.ge, by rw [h]; simp⟩

private lemma exists_baseChange_eq_of_mem_hull [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (ψ : M' →ₗ[R] M) (S : Finset M') :
    ∀ x ∈ PointedCone.hull 𝕜 (Set.range fun j : S => (1 : 𝕜) ⊗ₜ[R] ψ j.1),
      ∃ y ∈ PointedCone.hull 𝕜 ((fun m => (1 : 𝕜) ⊗ₜ[R] m) '' (S : Set M')),
        ψ.baseChange 𝕜 y = x := by
  intro x hx
  unfold PointedCone.hull at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨(1 : 𝕜) ⊗ₜ[R] j.1, Submodule.subset_span ⟨j.1, j.2, rfl⟩, by simp⟩
  | zero => exact ⟨0, zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨c • a, Submodule.smul_mem _ _ ha, LinearMap.map_smul_of_tower _ _ _⟩

end Aux

/-- Pull-back of a linearity subdivision along a lattice map: let `φ : N →ₗ[ℤ] N'` be a map of
lattices with dual map `ψ : M' →ₗ[ℤ] M` (`p (ψ m') u = p' m' (φ u)`), let `σ ⊆ 𝕜 ⊗[ℤ] N` be a
rational polyhedral cone and `σ' ⊆ 𝕜 ⊗[ℤ] N'` a strictly convex rational polyhedral cone with
`φ_𝕜(σ) ⊆ σ'`, and let `A' ⊆ M'` be finite and nonempty. Then every cone `κ` of the linearity
subdivision `Σ_{ψ A'}` of `σ` is `F ∩ φ_𝕜⁻¹(τ')` for a face `F` of `σ` and a cone `τ' ∈ Σ_{A'}`
of the linearity subdivision of `σ'`. -/
@[mmp "lem_tsr_linearity_pullback"]
public theorem PointedCone.IsRationalPolyhedral.exists_eq_inter_preimage_of_mem_linearitySubdivision_image
    {𝕜 M N M' N' : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [DecidableEq M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    [AddCommGroup M'] [AddCommGroup N'] [Module.Free ℤ N'] [Module.Finite ℤ N']
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ} [p'.IsPerfPair]
    {φ : N →ₗ[ℤ] N'} {ψ : M' →ₗ[ℤ] M} (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u))
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} {σ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N')}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσ' : PointedCone.IsRationalPolyhedral σ')
    (hσ's : (σ' : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N')).Salient)
    (hσσ' : Set.MapsTo (φ.baseChange 𝕜) (σ : Set (𝕜 ⊗[ℤ] N)) (σ' : Set (𝕜 ⊗[ℤ] N')))
    {A' : Finset M'} (hA' : A'.Nonempty) {κ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hκ : κ ∈ linearitySubdivision 𝕜 p σ (A'.image ψ) (hA'.image ψ)) :
    ∃ F : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsExposedFaceOf p F σ ∧
      ∃ τ' ∈ linearitySubdivision 𝕜 p' σ' A' hA',
        (κ : Set (𝕜 ⊗[ℤ] N)) = (F : Set (𝕜 ⊗[ℤ] N)) ∩ φ.baseChange 𝕜 ⁻¹' (τ' : Set (𝕜 ⊗[ℤ] N')) := by
  classical
  obtain ⟨a, ha, σa, hσa, w, hw, hκw⟩ := hκ
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
  have hpair1 := pairingBaseChange_one_tmul_apply (𝕜 := 𝕜) hφψ
  have hord : ∀ u, orderFunction 𝕜 p (A'.image ψ) (hA'.image ψ) u =
      orderFunction 𝕜 p' A' hA' (φ.baseChange 𝕜 u) := fun u => by
    simp only [orderFunction, Finset.inf'_image, Function.comp_def, hpair1]
  obtain ⟨σ'a, hσ'a, hσ'a_rp, -⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearityCone p' hσ' hσ's A' hA' ha'
  obtain ⟨S, -, hSdual, hSeq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_finset_subset_toricMonoid_dual_eq_hull p' hσ'a_rp
  have hσa' : ∀ u, u ∈ σa ↔ u ∈ σ ∧ φ.baseChange 𝕜 u ∈ σ'a := by
    intro u
    have h1 : u ∈ σa ↔ u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] ψ a') u =
        orderFunction 𝕜 p (A'.image ψ) (hA'.image ψ) u := by
      rw [← SetLike.mem_coe, hσa]; rfl
    rw [h1, hord, hpair1]
    refine and_congr_right fun hu => ?_
    rw [← SetLike.mem_coe (x := φ.baseChange 𝕜 u), hσ'a]
    exact ⟨fun h => ⟨hσσ' hu, h⟩, fun h => h.2⟩
  have hQ : σa = σ ⊓ _root_.MMP.dualConeBaseChange 𝕜 p
      (Set.range fun j : S => (1 : 𝕜) ⊗ₜ[ℤ] ψ j.1) := by
    ext u
    rw [hσa' u, Submodule.mem_inf]
    refine and_congr_right fun _ => ?_
    rw [hSeq, PointedCone.mem_dual, PointedCone.mem_dual]
    simp only [Set.forall_mem_image, Finset.mem_coe, Set.forall_mem_range, hpair1]
    exact ⟨fun h j => h j.2, fun h j hj => h ⟨j, hj⟩⟩
  have hdual :=
    PointedCone.IsRationalPolyhedral.dualConeBaseChange_flip_inf_dualConeBaseChange_range p hσ
      (fun j : S => ψ j.1)
  rw [← hQ] at hdual
  rw [hdual] at hw
  obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨w₂', hw₂', rfl⟩ := exists_baseChange_eq_of_mem_hull ψ S w₂ hw₂
  rw [← hSdual] at hw₂'
  obtain ⟨F, hF⟩ := exists_pointedCone_coe_eq_inter_ker (𝕜 := 𝕜) p σ w₁
  obtain ⟨τ', hτ'⟩ := exists_pointedCone_coe_eq_inter_ker (𝕜 := 𝕜) p' σ'a w₂'
  refine ⟨F, ⟨w₁, hw₁, hF⟩, τ', ⟨a', ha', σ'a, hσ'a, w₂', hw₂', hτ'⟩, ?_⟩
  rw [hκw, hF, hτ']
  ext u
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_setOf_eq, Set.mem_preimage]
  rw [hσa' u, pairingBaseChange_flip_add_baseChange_apply hφψ]
  constructor
  · rintro ⟨⟨hu, hφu⟩, h0⟩
    have n1 := PointedCone.mem_dual.1 hw₁ hu
    have n2 := PointedCone.mem_dual.1 hw₂' hφu
    exact ⟨⟨hu, by linarith⟩, hφu, by linarith⟩
  · rintro ⟨⟨hu, h1⟩, hφu, h2⟩
    exact ⟨⟨hu, hφu⟩, by rw [h1, h2, add_zero]⟩

end MMP

end
