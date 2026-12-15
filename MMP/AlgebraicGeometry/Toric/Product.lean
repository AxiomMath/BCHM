module
public import MMP.Analysis.Convex.RationalCone.ProductToricMonoid
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebra
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra

/-!
# The coordinate ring of a product of affine toric varieties

Let `N₁, N₂` be lattices with duals `M₁, M₂`, and let `σᵢ ⊆ (Nᵢ)_ℝ` be cones. The `ℂ`-linear map
`ℂ[P_{σ₁}] ⊗_ℂ ℂ[P_{σ₂}] → ℂ[P_{σ₁ × σ₂}]`, `χ^{m₁} ⊗ χ^{m₂} ↦ χ^{(m₁, m₂)}`, is an isomorphism
of rings. Indeed `P_{σ₁ × σ₂} = P_{σ₁} × P_{σ₂}`, and the map sends the basis
`{χ^{m₁} ⊗ χ^{m₂}}` of the source bijectively onto the basis `{χ^{(m₁, m₂)}}` of the target,
compatibly with multiplication. Hence `X_{σ₁ × σ₂} ≅ X_{σ₁} × X_{σ₂}`.

## Main results

* `exists_algEquiv_tensorProduct_supportedSubalgebra_prodBaseChange`: there is a `k`-algebra
  isomorphism `k[P_{σ₁}] ⊗[k] k[P_{σ₂}] ≃ₐ[k] k[P_{σ₁ × σ₂}]` sending `χ^{m₁} ⊗ₜ χ^{m₂}` to
  `χ^{(m₁, m₂)}`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative semiring `k`, the reals by an
arbitrary ordered commutative semiring `𝕜`, the integers by a commutative semiring `R`, and the
lattice dualities by arbitrary pairings `pᵢ : Mᵢ →ₗ[R] Nᵢ →ₗ[R] R`; the cones `σᵢ` are arbitrary
pointed cones. The pairing on `(M₁ × M₂) × (N₁ × N₂)` is
`⟨(m₁, m₂), (u₁, u₂)⟩ = p₁ m₁ u₁ + p₂ m₂ u₂`, written as in `toricMonoid_prodBaseChange`.

A `k`-linear map out of `k[P_{σ₁}] ⊗[k] k[P_{σ₂}]` is determined by its values on the elements
`χ^{m₁} ⊗ₜ χ^{m₂}`, which span it; so the statement that the map of the source is a ring
isomorphism is the existence of a `k`-algebra isomorphism with these values. The value
`χ^{(m₁, m₂)}` is stated after the inclusion `k[P_{σ₁ × σ₂}] ⊆ k[M₁ × M₂]`.

## References

* D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*, §1.2
* W. Fulton, *Introduction to Toric Varieties*, §1.3
-/

open TensorProduct

@[expose] public section

namespace MMP

section Aux

variable {k M₁ M₂ : Type*} [CommSemiring k] [AddCommMonoid M₁] [AddCommMonoid M₂]

/-- The algebra map `k[M₁] ⊗ k[M₂] → k[M₁ × M₂]`. -/
private noncomputable def prodMapAux (k M₁ M₂ : Type*) [CommSemiring k] [AddCommMonoid M₁]
    [AddCommMonoid M₂] :
    AddMonoidAlgebra k M₁ ⊗[k] AddMonoidAlgebra k M₂ →ₐ[k] AddMonoidAlgebra k (M₁ × M₂) :=
  Algebra.TensorProduct.productMap
    (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl M₁ M₂))
    (AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inr M₁ M₂))

private lemma prodMapAux_eq (x : AddMonoidAlgebra k M₁ ⊗[k] AddMonoidAlgebra k M₂) :
    prodMapAux k M₁ M₂ x = AddMonoidAlgebra.tensorEquiv k x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.add_tmul, map_add, map_add, hx, hy]
    | single m r =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
      | single n s =>
        rw [AddMonoidAlgebra.tensorEquiv_single_tmul_single]
        simp [prodMapAux, AddMonoidAlgebra.mapDomainAlgHom, AddMonoidAlgebra.single_mul_single]

private lemma single_mem_supportedSubalgebra {S : AddSubmonoid M₁} {m : M₁} (hm : m ∈ S) (r : k) :
    AddMonoidAlgebra.single m r ∈ supportedSubalgebra k S := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)

private lemma mem_supportedSubalgebra_induction {S : AddSubmonoid M₁} {x : AddMonoidAlgebra k M₁}
    (hx : x ∈ supportedSubalgebra k S) (P : AddMonoidAlgebra k M₁ → Prop)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (r : k) x, P x → P (r • x))
    (hsingle : ∀ m ∈ S, P (AddMonoidAlgebra.single m 1)) : P x := by
  have hx' : x ∈ AddMonoidAlgebra.supported k k (S : Set M₁) := hx
  rw [AddMonoidAlgebra.supported_eq_span_single] at hx'
  refine Submodule.span_induction ?_ h0 (fun x y _ _ => hadd x y) (fun r x _ => hsmul r x) hx'
  rintro _ ⟨m, hm, rfl⟩
  exact hsingle m hm

private lemma mapDomain_inl_mem (S₁ : AddSubmonoid M₁) (S₂ : AddSubmonoid M₂)
    {x : AddMonoidAlgebra k M₁} (hx : x ∈ supportedSubalgebra k S₁) :
    AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl M₁ M₂) x ∈
      supportedSubalgebra k (S₁.prod S₂) := by
  refine mem_supportedSubalgebra_induction hx
    (fun y => AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl M₁ M₂) y ∈
      supportedSubalgebra k (S₁.prod S₂))
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => ?_)
    (fun r x hx => ?_) (fun m hm => ?_)
  · rw [map_add]; exact add_mem hx hy
  · rw [map_smul]; exact Subalgebra.smul_mem _ hx r
  · have : AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inl M₁ M₂)
        (AddMonoidAlgebra.single m 1) = AddMonoidAlgebra.single (m, 0) 1 :=
      AddMonoidAlgebra.mapDomain_single
    rw [this]
    exact single_mem_supportedSubalgebra (S := S₁.prod S₂) ⟨hm, S₂.zero_mem⟩ 1

private lemma mapDomain_inr_mem (S₁ : AddSubmonoid M₁) (S₂ : AddSubmonoid M₂)
    {x : AddMonoidAlgebra k M₂} (hx : x ∈ supportedSubalgebra k S₂) :
    AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inr M₁ M₂) x ∈
      supportedSubalgebra k (S₁.prod S₂) := by
  refine mem_supportedSubalgebra_induction hx
    (fun y => AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inr M₁ M₂) y ∈
      supportedSubalgebra k (S₁.prod S₂))
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => ?_)
    (fun r x hx => ?_) (fun m hm => ?_)
  · rw [map_add]; exact add_mem hx hy
  · rw [map_smul]; exact Subalgebra.smul_mem _ hx r
  · have : AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.inr M₁ M₂)
        (AddMonoidAlgebra.single m 1) = AddMonoidAlgebra.single (0, m) 1 :=
      AddMonoidAlgebra.mapDomain_single
    rw [this]
    exact single_mem_supportedSubalgebra (S := S₁.prod S₂) ⟨S₁.zero_mem, hm⟩ 1

private lemma prodMapAux_mem (S₁ : AddSubmonoid M₁) (S₂ : AddSubmonoid M₂)
    (x : supportedSubalgebra k S₁ ⊗[k] supportedSubalgebra k S₂) :
    prodMapAux k M₁ M₂ (Algebra.TensorProduct.map (supportedSubalgebra k S₁).val
      (supportedSubalgebra k S₂).val x) ∈ supportedSubalgebra k (S₁.prod S₂) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, prodMapAux, Algebra.TensorProduct.productMap_apply_tmul]
    exact mul_mem (mapDomain_inl_mem S₁ S₂ a.2) (mapDomain_inr_mem S₁ S₂ b.2)

private instance flat_supportedSubalgebra (S : AddSubmonoid M₁) :
    Module.Flat k (supportedSubalgebra k S) :=
  Module.Flat.of_linearEquiv (AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) (S : Set M₁))

/-- The `k`-algebra map `k[S₁] ⊗ k[S₂] → k[S₁ × S₂]` inside `k[M₁ × M₂]`. -/
private noncomputable def prodAlgHomAux (S₁ : AddSubmonoid M₁) (S₂ : AddSubmonoid M₂) :
    supportedSubalgebra k S₁ ⊗[k] supportedSubalgebra k S₂ →ₐ[k]
      supportedSubalgebra k (S₁.prod S₂) :=
  ((prodMapAux k M₁ M₂).comp (Algebra.TensorProduct.map (supportedSubalgebra k S₁).val
    (supportedSubalgebra k S₂).val)).codRestrict _ (prodMapAux_mem S₁ S₂)

private lemma coe_prodAlgHomAux (S₁ : AddSubmonoid M₁) (S₂ : AddSubmonoid M₂)
    (x : supportedSubalgebra k S₁ ⊗[k] supportedSubalgebra k S₂) :
    (prodAlgHomAux S₁ S₂ x : AddMonoidAlgebra k (M₁ × M₂)) =
      AddMonoidAlgebra.tensorEquiv k (TensorProduct.map
        (supportedSubalgebra k S₁).val.toLinearMap (supportedSubalgebra k S₂).val.toLinearMap x) := by
  rw [← prodMapAux_eq]
  rfl

private lemma prodAlgHomAux_bijective (S₁ : AddSubmonoid M₁) (S₂ : AddSubmonoid M₂) :
    Function.Bijective (prodAlgHomAux (k := k) S₁ S₂) := by
  constructor
  · intro x y h
    have h' := congrArg Subtype.val h
    rw [coe_prodAlgHomAux, coe_prodAlgHomAux] at h'
    exact TensorProduct.map_injective_of_flat_flat _ _ Subtype.val_injective Subtype.val_injective
      ((AddMonoidAlgebra.tensorEquiv k).injective h')
  · intro y
    have hy : (y : AddMonoidAlgebra k (M₁ × M₂)) ∈
        (LinearMap.range (prodAlgHomAux (k := k) S₁ S₂).toLinearMap).map
          (supportedSubalgebra k (S₁.prod S₂)).val.toLinearMap := by
      have hy' : (y : AddMonoidAlgebra k (M₁ × M₂)) ∈
          AddMonoidAlgebra.supported k k ((S₁.prod S₂ : AddSubmonoid (M₁ × M₂)) : Set (M₁ × M₂)) :=
        y.2
      rw [AddMonoidAlgebra.supported_eq_span_single] at hy'
      refine Submodule.span_le.2 ?_ hy'
      rintro _ ⟨⟨m₁, m₂⟩, hm, rfl⟩
      refine ⟨⟨_, single_mem_supportedSubalgebra (S := S₁.prod S₂) hm 1⟩,
        ⟨⟨_, single_mem_supportedSubalgebra (S := S₁) hm.1 1⟩ ⊗ₜ
          ⟨_, single_mem_supportedSubalgebra (S := S₂) hm.2 1⟩, ?_⟩, rfl⟩
      apply Subtype.ext
      rw [AlgHom.toLinearMap_apply, coe_prodAlgHomAux]
      simp [AddMonoidAlgebra.tensorEquiv_single_tmul_single]
    obtain ⟨z, ⟨x, rfl⟩, hz⟩ := hy
    exact ⟨x, Subtype.ext hz⟩

end Aux

/-- **The coordinate ring of a product of affine toric varieties.** For pointed cones
`σ₁ ⊆ 𝕜 ⊗[R] N₁` and `σ₂ ⊆ 𝕜 ⊗[R] N₂`, there is a `k`-algebra isomorphism
`k[P_{σ₁}] ⊗[k] k[P_{σ₂}] ≃ₐ[k] k[P_{σ₁ × σ₂}]` sending `χ^{m₁} ⊗ₜ χ^{m₂}` to `χ^{(m₁, m₂)}`. -/
@[mmp "lem_tsr_toric_product"]
public theorem exists_algEquiv_tensorProduct_supportedSubalgebra_prodBaseChange
    {k R 𝕜 M₁ M₂ N₁ N₂ : Type*} [CommSemiring k] [CommSemiring R]
    [CommSemiring 𝕜] [PartialOrder 𝕜] [IsOrderedRing 𝕜] [Algebra R 𝕜]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N₁] [Module R N₁] [AddCommMonoid N₂] [Module R N₂]
    (p₁ : M₁ →ₗ[R] N₁ →ₗ[R] R) (p₂ : M₂ →ₗ[R] N₂ →ₗ[R] R)
    (σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N₁)) (σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[R] N₂)) :
    ∃ e : supportedSubalgebra k (toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[R] N₁))) ⊗[k]
          supportedSubalgebra k (toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[R] N₂))) ≃ₐ[k]
        supportedSubalgebra k (toricMonoid 𝕜
          (p₁.compl₁₂ (LinearMap.fst R M₁ M₂) (LinearMap.fst R N₁ N₂) +
            p₂.compl₁₂ (LinearMap.snd R M₁ M₂) (LinearMap.snd R N₁ N₂))
          (PointedCone.prodBaseChange σ₁ σ₂ : Set (𝕜 ⊗[R] (N₁ × N₂)))),
      ∀ (m₁ : M₁) (hm₁ : m₁ ∈ toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[R] N₁)))
        (m₂ : M₂) (hm₂ : m₂ ∈ toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[R] N₂))),
        (e ((⟨AddMonoidAlgebra.of' k M₁ m₁, by
              classical
              rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
              exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
                (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm₁)⟩ :
              supportedSubalgebra k (toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[R] N₁)))) ⊗ₜ[k]
            (⟨AddMonoidAlgebra.of' k M₂ m₂, by
              classical
              rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
              exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
                (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm₂)⟩ :
              supportedSubalgebra k (toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[R] N₂))))) :
          AddMonoidAlgebra k (M₁ × M₂)) = AddMonoidAlgebra.of' k (M₁ × M₂) (m₁, m₂) := by
  rw [toricMonoid_prodBaseChange]
  refine ⟨AlgEquiv.ofBijective (prodAlgHomAux _ _) (prodAlgHomAux_bijective _ _), ?_⟩
  intro m₁ hm₁ m₂ hm₂
  rw [AlgEquiv.ofBijective_apply, coe_prodAlgHomAux]
  simp [AddMonoidAlgebra.tensorEquiv_single_tmul_single, AddMonoidAlgebra.of']

end MMP

end
