module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.AlgebraicGeometry.Toric.Product
public import MMP.Analysis.Convex.RationalCone.ProductToricMonoid
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.Analysis.Convex.RationalCone.GeneratedByRays
public import MMP.AlgebraicGeometry.Toric.Boundary.InteriorMonomial

/-!
# The toric boundary of a product of affine toric varieties

Let `N₁, N₂` be lattices with duals `M₁, M₂`, and let `σᵢ ⊆ (Nᵢ)_ℝ` be strictly convex rational
polyhedral cones. The ring isomorphism `ℂ[P_{σ₁}] ⊗_ℂ ℂ[P_{σ₂}] ≅ ℂ[P_{σ₁ × σ₂}]`,
`χ^{m₁} ⊗ χ^{m₂} ↦ χ^{(m₁, m₂)}`, induces an isomorphism `X_{σ₁ × σ₂} ≅ X_{σ₁} × X_{σ₂}`. It maps
the toric boundary `∂X_{σ₁ × σ₂}` onto `pr₁⁻¹(∂X_{σ₁}) ∪ pr₂⁻¹(∂X_{σ₂})`.

## Main results

* `image_support_toricBoundary_prodBaseChange`: for any `k`-algebra isomorphism
  `e : k[P_{σ₁}] ⊗[k] k[P_{σ₂}] ≃ₐ[k] k[P_{σ₁ × σ₂}]` sending `χ^{m₁} ⊗ₜ χ^{m₂}` to `χ^{(m₁, m₂)}`,
  the induced isomorphism `X_{σ₁ × σ₂} ⟶ X_{σ₁} ×_{Spec k} X_{σ₂}` maps the support of
  `toricBoundary` of `σ₁ × σ₂` onto the union of the preimages of the supports of `toricBoundary`
  of `σ₁` and `σ₂` under the two projections.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative ring `k` and `ℝ` by an arbitrary
linearly ordered field `𝕜`; each lattice duality is a perfect pairing `pᵢ : Mᵢ →ₗ[ℤ] Nᵢ →ₗ[ℤ] ℤ`
with `Nᵢ` finite and free, and the cones are salient rational polyhedral pointed cones. The pairing
on `(M₁ × M₂) × (N₁ × N₂)` is `⟨(m₁, m₂), (u₁, u₂)⟩ = p₁ m₁ u₁ + p₂ m₂ u₂`, as in
`exists_algEquiv_tensorProduct_supportedSubalgebra_prodBaseChange`.

The ring isomorphism is any `e` sending `χ^{m₁} ⊗ₜ χ^{m₂}` to `χ^{(m₁, m₂)}`, which determines it;
`exists_algEquiv_tensorProduct_supportedSubalgebra_prodBaseChange` provides one. The product
`X_{σ₁} × X_{σ₂}` is the fibre product over `Spec k`, and the isomorphism of schemes is `Spec` of
`e` followed by the inverse of `AlgebraicGeometry.pullbackSpecIso`. The toric boundaries are
compared as sets, through the supports of their ideal sheaves; the projections are
`CategoryTheory.Limits.pullback.fst` and `CategoryTheory.Limits.pullback.snd`. Since `pullback`
lives in a single universe of schemes, `k`, `M₁` and `M₂` share a universe.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.1, §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct AlgebraicGeometry CategoryTheory Limits

@[expose] public section

namespace MMP

universe u

private lemma bijective_prod_pairing {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup N₁] [AddCommGroup N₂]
    (p₁ : M₁ →ₗ[ℤ] N₁ →ₗ[ℤ] ℤ) (hp₁ : Function.Bijective p₁)
    (p₂ : M₂ →ₗ[ℤ] N₂ →ₗ[ℤ] ℤ) (hp₂ : Function.Bijective p₂) :
    Function.Bijective (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
      p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂)) := by
  constructor
  · intro a b h
    have h1 : p₁ a.1 = p₁ b.1 := by
      ext n₁
      simpa using LinearMap.congr_fun h (n₁, 0)
    have h2 : p₂ a.2 = p₂ b.2 := by
      ext n₂
      simpa using LinearMap.congr_fun h (0, n₂)
    exact Prod.ext (hp₁.1 h1) (hp₂.1 h2)
  · intro f
    obtain ⟨m₁, hm₁⟩ := hp₁.2 (f.comp (LinearMap.inl ℤ N₁ N₂))
    obtain ⟨m₂, hm₂⟩ := hp₂.2 (f.comp (LinearMap.inr ℤ N₁ N₂))
    refine ⟨(m₁, m₂), ?_⟩
    refine LinearMap.ext fun x => ?_
    obtain ⟨n₁, n₂⟩ := x
    have e1 := LinearMap.congr_fun hm₁ n₁
    have e2 := LinearMap.congr_fun hm₂ n₂
    simp at e1 e2 ⊢
    rw [e1, e2, ← map_add]; simp

private lemma isPerfPair_prod_pairing {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup N₁] [AddCommGroup N₂]
    (p₁ : M₁ →ₗ[ℤ] N₁ →ₗ[ℤ] ℤ) [p₁.IsPerfPair] (p₂ : M₂ →ₗ[ℤ] N₂ →ₗ[ℤ] ℤ) [p₂.IsPerfPair] :
    (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
      p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂)).IsPerfPair := by
  refine ⟨bijective_prod_pairing p₁ (LinearMap.IsPerfPair.bijective_left p₁) p₂
    (LinearMap.IsPerfPair.bijective_left p₂), ?_⟩
  have := bijective_prod_pairing p₁.flip (LinearMap.IsPerfPair.bijective_right p₁) p₂.flip
    (LinearMap.IsPerfPair.bijective_right p₂)
  convert this using 1
  ext <;> simp

private lemma exists_finset_prod_hull {𝕜 N₁ N₂ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N₁] [AddCommGroup N₂] (S₁ : Finset N₁) (S₂ : Finset N₂) :
    ∃ S : Finset (N₁ × N₂), (_root_.PointedCone.comap
      (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂).toLinearMap
      ((_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (S₁ : Set N₁))).prod
        (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (S₂ : Set N₂))))) =
    _root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (S : Set (N₁ × N₂))) := by
  classical
  refine ⟨S₁.image (fun a => (a, 0)) ∪ S₂.image (fun b => (0, b)), ?_⟩
  set e := TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ with he
  set T : Set (𝕜 ⊗[ℤ] (N₁ × N₂)) := (fun l => (1 : 𝕜) ⊗ₜ[ℤ] l) ''
    (↑(S₁.image (fun a => (a, 0)) ∪ S₂.image (fun b => (0, b))) : Set (N₁ × N₂)) with hT
  have hz : ((0 : 𝕜 ⊗[ℤ] N₁), (0 : 𝕜 ⊗[ℤ] N₂)) = 0 := rfl
  have hadd : ∀ x y : 𝕜 ⊗[ℤ] N₁, e.symm (x + y, 0) = e.symm (x, 0) + e.symm (y, 0) := by
    intro x y; rw [← map_add]; simp
  have hadd' : ∀ x y : 𝕜 ⊗[ℤ] N₂, e.symm (0, x + y) = e.symm (0, x) + e.symm (0, y) := by
    intro x y; rw [← map_add]; simp
  apply le_antisymm
  · intro u hu
    obtain ⟨hu1, hu2⟩ : (e u).1 ∈ _root_.PointedCone.hull 𝕜
          ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (S₁ : Set N₁)) ∧
        (e u).2 ∈ _root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] l) '' (S₂ : Set N₂)) := hu
    have hu_eq : u = e.symm ((e u).1, 0) + e.symm (0, (e u).2) := by
      rw [← map_add]; simp
    rw [hu_eq]
    refine add_mem ?_ ?_
    · refine Submodule.span_induction
        (p := fun x _ => e.symm (x, 0) ∈ _root_.PointedCone.hull 𝕜 T) ?_ ?_ ?_ ?_ hu1
      · rintro _ ⟨l, hl, rfl⟩
        apply Submodule.subset_span
        refine ⟨(l, 0), ?_, ?_⟩
        · exact Finset.mem_coe.2 (Finset.mem_union_left _
            (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hl)))
        · exact (e.symm_apply_eq.2 (by simp [he])).symm
      · rw [hz, map_zero]; exact zero_mem _
      · intro x y _ _ hx hy
        rw [hadd]; exact add_mem hx hy
      · rintro ⟨c, hc⟩ x _ hx
        have : e.symm ((⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) • x, 0) =
            (⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) • e.symm (x, 0) := by
          show e.symm (c • x, c • (0 : 𝕜 ⊗[ℤ] N₂)) = c • _
          rw [← smul_zero c, ← Prod.smul_mk, map_smul]
        rw [this]; exact Submodule.smul_mem _ _ hx
    · refine Submodule.span_induction
        (p := fun x _ => e.symm (0, x) ∈ _root_.PointedCone.hull 𝕜 T) ?_ ?_ ?_ ?_ hu2
      · rintro _ ⟨l, hl, rfl⟩
        apply Submodule.subset_span
        refine ⟨(0, l), ?_, ?_⟩
        · exact Finset.mem_coe.2 (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hl)))
        · exact (e.symm_apply_eq.2 (by simp [he])).symm
      · rw [hz, map_zero]; exact zero_mem _
      · intro x y _ _ hx hy
        rw [hadd']; exact add_mem hx hy
      · rintro ⟨c, hc⟩ x _ hx
        have : e.symm (0, (⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) • x) =
            (⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) • e.symm (0, x) := by
          show e.symm (c • (0 : 𝕜 ⊗[ℤ] N₁), c • x) = c • _
          rw [← smul_zero c, ← Prod.smul_mk, map_smul]
        rw [this]; exact Submodule.smul_mem _ _ hx
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    have hab' := Finset.mem_coe.1 hab
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hab'
    rcases hab' with ⟨l, hl, h⟩ | ⟨l, hl, h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      refine ⟨?_, ?_⟩
      · show (e ((1:𝕜) ⊗ₜ[ℤ] (l, (0 : N₂)))).1 ∈ _
        simp [he]
        exact Submodule.subset_span ⟨l, hl, rfl⟩
      · show (e ((1:𝕜) ⊗ₜ[ℤ] (l, (0 : N₂)))).2 ∈ _
        simp [he]
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      refine ⟨?_, ?_⟩
      · show (e ((1:𝕜) ⊗ₜ[ℤ] ((0 : N₁), l))).1 ∈ _
        simp [he]
      · show (e ((1:𝕜) ⊗ₜ[ℤ] ((0 : N₁), l))).2 ∈ _
        simp [he]
        exact Submodule.subset_span ⟨l, hl, rfl⟩

private lemma isRationalPolyhedral_prodBaseChange {𝕜 N₁ N₂ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N₁] [AddCommGroup N₂]
    {σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂)}
    (hσ₁ : PointedCone.IsRationalPolyhedral σ₁) (hσ₂ : PointedCone.IsRationalPolyhedral σ₂) :
    PointedCone.IsRationalPolyhedral (PointedCone.prodBaseChange σ₁ σ₂) := by
  obtain ⟨S₁, h₁⟩ := hσ₁
  obtain ⟨S₂, h₂⟩ := hσ₂
  obtain ⟨S, hS⟩ := exists_finset_prod_hull (𝕜 := 𝕜) S₁ S₂
  refine ⟨S, ?_⟩
  rw [h₁, h₂]
  exact hS

private lemma salient_prodBaseChange {𝕜 N₁ N₂ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup N₁] [AddCommGroup N₂]
    {σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂)}
    (h₁ : (σ₁ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N₁)).Salient) (h₂ : (σ₂ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N₂)).Salient) :
    ((PointedCone.prodBaseChange σ₁ σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] (N₁ × N₂))) :
      ConvexCone 𝕜 (𝕜 ⊗[ℤ] (N₁ × N₂))).Salient := by
  intro x hx hx0 hnx
  have hx' : (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ x).1 ∈ σ₁ ∧
      (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ x).2 ∈ σ₂ := hx
  have hnx' : (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ (-x)).1 ∈ σ₁ ∧
      (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ (-x)).2 ∈ σ₂ := hnx
  rw [map_neg] at hnx'
  have a1 : (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ x).1 = 0 := by
    by_contra h
    exact h₁ _ hx'.1 h hnx'.1
  have a2 : (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ x).2 = 0 := by
    by_contra h
    exact h₂ _ hx'.2 h hnx'.2
  apply hx0
  apply (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂).injective
  exact Prod.ext a1 a2

private lemma image_zeroLocus_aux {k A₁ A₂ A : Type u} [CommRing k] [CommRing A₁] [CommRing A₂]
    [CommRing A] [Algebra k A₁] [Algebra k A₂] [Algebra k A]
    (e : A₁ ⊗[k] A₂ ≃ₐ[k] A) (a : A₁) (b : A₂) :
    (Spec.map (CommRingCat.ofHom (e : _ →+* _)) ≫ (pullbackSpecIso k A₁ A₂).inv).base ''
        (PrimeSpectrum.zeroLocus {e (a ⊗ₜ[k] b)} : Set (PrimeSpectrum A)) =
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))).base ⁻¹'
          (PrimeSpectrum.zeroLocus {a} : Set (PrimeSpectrum A₁)) ∪
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))).base ⁻¹'
          (PrimeSpectrum.zeroLocus {b} : Set (PrimeSpectrum A₂)) := by
  have hfst : ∀ z : PrimeSpectrum (A₁ ⊗[k] A₂),
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))).base
        ((pullbackSpecIso k A₁ A₂).inv.base z) =
      PrimeSpectrum.comap Algebra.TensorProduct.includeLeftRingHom z := by
    intro z
    have := Scheme.Hom.comp_apply (pullbackSpecIso k A₁ A₂).inv
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))) z
    rw [pullbackSpecIso_inv_fst] at this
    exact this.symm
  have hsnd : ∀ z : PrimeSpectrum (A₁ ⊗[k] A₂),
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))).base
        ((pullbackSpecIso k A₁ A₂).inv.base z) =
      PrimeSpectrum.comap (Algebra.TensorProduct.includeRight : A₂ →ₐ[k] A₁ ⊗[k] A₂).toRingHom z := by
    intro z
    have := Scheme.Hom.comp_apply (pullbackSpecIso k A₁ A₂).inv
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))) z
    rw [pullbackSpecIso_inv_snd] at this
    exact this.symm
  have hy : ∀ y, (pullbackSpecIso k A₁ A₂).inv.base ((pullbackSpecIso k A₁ A₂).hom.base y) = y := by
    intro y
    have := Scheme.Hom.comp_apply (pullbackSpecIso k A₁ A₂).hom (pullbackSpecIso k A₁ A₂).inv y
    rw [Iso.hom_inv_id] at this
    exact this.symm
  have hy' : ∀ z, (pullbackSpecIso k A₁ A₂).hom.base ((pullbackSpecIso k A₁ A₂).inv.base z) = z := by
    intro z
    have := Scheme.Hom.comp_apply (pullbackSpecIso k A₁ A₂).inv (pullbackSpecIso k A₁ A₂).hom z
    rw [Iso.inv_hom_id] at this
    exact this.symm
  have key : ∀ z : PrimeSpectrum (A₁ ⊗[k] A₂),
      (pullbackSpecIso k A₁ A₂).inv.base z ∈
        (Spec.map (CommRingCat.ofHom (e : _ →+* _)) ≫ (pullbackSpecIso k A₁ A₂).inv).base ''
        (PrimeSpectrum.zeroLocus {e (a ⊗ₜ[k] b)} : Set (PrimeSpectrum A)) ↔
      (pullbackSpecIso k A₁ A₂).inv.base z ∈
        (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))).base ⁻¹'
          (PrimeSpectrum.zeroLocus {a} : Set (PrimeSpectrum A₁)) ∪
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))).base ⁻¹'
          (PrimeSpectrum.zeroLocus {b} : Set (PrimeSpectrum A₂)) := by
    intro z
    have hL : a ∈ ((pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))).base
        ((pullbackSpecIso k A₁ A₂).inv.base z) : PrimeSpectrum A₁).asIdeal ↔
        Algebra.TensorProduct.includeLeftRingHom a ∈ z.asIdeal := by
      have h := congrArg (fun t : PrimeSpectrum A₁ => a ∈ t.asIdeal) (hfst z)
      exact (Iff.of_eq h).trans Iff.rfl
    have hR : b ∈ ((pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A₁)))
          (Spec.map (CommRingCat.ofHom (algebraMap k A₂)))).base
        ((pullbackSpecIso k A₁ A₂).inv.base z) : PrimeSpectrum A₂).asIdeal ↔
        (Algebra.TensorProduct.includeRight : A₂ →ₐ[k] A₁ ⊗[k] A₂).toRingHom b ∈ z.asIdeal := by
      have h := congrArg (fun t : PrimeSpectrum A₂ => b ∈ t.asIdeal) (hsnd z)
      exact (Iff.of_eq h).trans Iff.rfl
    constructor
    · intro hmem
      obtain ⟨x, hx, hxz⟩ : ∃ x : PrimeSpectrum A, x ∈ PrimeSpectrum.zeroLocus {e (a ⊗ₜ[k] b)} ∧
          (pullbackSpecIso k A₁ A₂).inv.base (PrimeSpectrum.comap (e : _ →+* _) x) =
            (pullbackSpecIso k A₁ A₂).inv.base z := hmem
      have hxz' : PrimeSpectrum.comap (e : _ →+* _) x = z := by
        have := congrArg (pullbackSpecIso k A₁ A₂).hom.base hxz
        exact (hy' (PrimeSpectrum.comap (e : _ →+* _) x)).symm.trans (this.trans (hy' z))
      subst hxz'
      have hx' : e (a ⊗ₜ[k] b) ∈ x.asIdeal :=
        Set.singleton_subset_iff.1 ((PrimeSpectrum.mem_zeroLocus _ _).1 hx)
      have : e ((a ⊗ₜ[k] (1 : A₂)) * ((1 : A₁) ⊗ₜ[k] b)) ∈ x.asIdeal := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; exact hx'
      rw [map_mul] at this
      rcases x.isPrime.mem_or_mem this with h | h
      · exact Or.inl ((PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 (hL.2 h)))
      · exact Or.inr ((PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 (hR.2 h)))
    · intro h
      have hcomap : PrimeSpectrum.comap (e : _ →+* _)
          (PrimeSpectrum.comap (e.symm : A →+* _) z) = z :=
        PrimeSpectrum.ext (Ideal.ext fun r => by
          change (e.symm : A →+* _) (e r) ∈ z.asIdeal ↔ r ∈ z.asIdeal
          simp)
      refine ⟨PrimeSpectrum.comap (e.symm : A →+* _) z, ?_, ?_⟩
      · refine (PrimeSpectrum.mem_zeroLocus _ _).2 (Set.singleton_subset_iff.2 ?_)
        change (e.symm : A →+* _) (e (a ⊗ₜ[k] b)) ∈ z.asIdeal
        have : (e.symm : A →+* _) (e (a ⊗ₜ[k] b)) =
            (a ⊗ₜ[k] (1 : A₂)) * ((1 : A₁) ⊗ₜ[k] b) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [this]
        rcases h with h | h
        · exact z.asIdeal.mul_mem_right _
            (hL.1 (Set.singleton_subset_iff.1 ((PrimeSpectrum.mem_zeroLocus _ _).1 h)))
        · exact z.asIdeal.mul_mem_left _
            (hR.1 (Set.singleton_subset_iff.1 ((PrimeSpectrum.mem_zeroLocus _ _).1 h)))
      · exact congrArg (fun t => (pullbackSpecIso k A₁ A₂).inv.base t) hcomap
  ext y
  have := key ((pullbackSpecIso k A₁ A₂).hom.base y)
  rwa [hy] at this

private lemma eq_zero_of_pairing_eq_zero {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {m₀ : M}
    (hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v) :
    ∀ u ∈ (σ : Set (𝕜 ⊗[ℤ] N)),
      pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0 → u = 0 := by
  have key : ∀ (l : N) (x : M), pairingBaseChange 𝕜 p.flip ((1 : 𝕜) ⊗ₜ[ℤ] l)
      ((1 : 𝕜) ⊗ₜ[ℤ] x) = ((p x l : ℤ) : 𝕜) := by
    intro l x
    simp
  intro u hu h0
  have e := PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p hσ hσs
  have hu' : u ∈ _root_.PointedCone.hull 𝕜 ((fun v : N => (1 : 𝕜) ⊗ₜ[ℤ] v) ''
    {v | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}}) := by
    rw [← e]; exact hu
  have := Submodule.span_induction
    (p := fun u _ => 0 ≤ pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₀) ∧
      (pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0 → u = 0)) ?_ ?_ ?_ ?_ hu'
  · exact this.2 h0
  · rintro _ ⟨v, ⟨ρ, hρ1, hρ2, hρ3⟩, rfl⟩
    have h1 := hray ρ v hρ1 hρ2 hρ3
    rw [key]
    have h2 : (1 : 𝕜) ≤ ((p m₀ v : ℤ) : 𝕜) := by exact_mod_cast h1
    refine ⟨by linarith, fun h => by linarith⟩
  · simp
  · intro a b _ _ ha hb
    rw [map_add, LinearMap.add_apply]
    refine ⟨add_nonneg ha.1 hb.1, fun h => ?_⟩
    have h1 : pairingBaseChange 𝕜 p.flip a ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0 := by linarith [ha.1, hb.1]
    have h2 : pairingBaseChange 𝕜 p.flip b ((1 : 𝕜) ⊗ₜ[ℤ] m₀) = 0 := by linarith [ha.1, hb.1]
    rw [ha.2 h1, hb.2 h2, add_zero]
  · rintro ⟨c, hc⟩ y _ hy
    show 0 ≤ pairingBaseChange 𝕜 p.flip (c • y) _ ∧ (pairingBaseChange 𝕜 p.flip (c • y) _ = 0 →
      (⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) • y = 0)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine ⟨mul_nonneg hc hy.1, fun h => ?_⟩
    rcases mul_eq_zero.1 h with hc0 | hy0
    · have : (⟨c, hc⟩ : {c : 𝕜 // 0 ≤ c}) = 0 := Subtype.ext hc0
      rw [this, zero_smul]
    · rw [hy.2 hy0]; simp

private lemma one_le_pairing_prod {𝕜 M₁ M₂ N₁ N₂ : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup N₁]
    [AddCommGroup N₂]
    (p₁ : M₁ →ₗ[ℤ] N₁ →ₗ[ℤ] ℤ) (p₂ : M₂ →ₗ[ℤ] N₂ →ₗ[ℤ] ℤ)
    {σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂)}
    {m₁ : M₁} {m₂ : M₂}
    (hm₁ : m₁ ∈ toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[ℤ] N₁)))
    (hm₂ : m₂ ∈ toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[ℤ] N₂)))
    (hk₁ : ∀ u ∈ (σ₁ : Set (𝕜 ⊗[ℤ] N₁)),
      pairingBaseChange 𝕜 p₁.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₁) = 0 → u = 0)
    (hk₂ : ∀ u ∈ (σ₂ : Set (𝕜 ⊗[ℤ] N₂)),
      pairingBaseChange 𝕜 p₂.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₂) = 0 → u = 0)
    (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] (N₁ × N₂))) (v : N₁ × N₂)
    (hρσ : ((ρ : Set (𝕜 ⊗[ℤ] (N₁ × N₂)))) ⊆
      (PointedCone.prodBaseChange σ₁ σ₂ : Set (𝕜 ⊗[ℤ] (N₁ × N₂))))
    (hrank : Module.finrank 𝕜 (Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] (N₁ × N₂)))) = 1)
    (hρv : ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}) :
    1 ≤ (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
      p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂)) (m₁, m₂) v := by
  have key₁ : ∀ (l : N₁) (x : M₁), pairingBaseChange 𝕜 p₁.flip ((1 : 𝕜) ⊗ₜ[ℤ] l)
      ((1 : 𝕜) ⊗ₜ[ℤ] x) = ((p₁ x l : ℤ) : 𝕜) := by
    intro l x; simp
  have key₂ : ∀ (l : N₂) (x : M₂), pairingBaseChange 𝕜 p₂.flip ((1 : 𝕜) ⊗ₜ[ℤ] l)
      ((1 : 𝕜) ⊗ₜ[ℤ] x) = ((p₂ x l : ℤ) : 𝕜) := by
    intro l x; simp
  have hval : (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
      p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂)) (m₁, m₂) v =
      p₁ m₁ v.1 + p₂ m₂ v.2 := by simp
  rw [hval]
  have h1v : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (ρ : Set (𝕜 ⊗[ℤ] (N₁ × N₂))) := by
    rw [hρv]; exact Submodule.subset_span rfl
  have hσv : (1 : 𝕜) ⊗ₜ[ℤ] v ∈ (PointedCone.prodBaseChange σ₁ σ₂ : Set (𝕜 ⊗[ℤ] (N₁ × N₂))) :=
    hρσ h1v
  have hv : (1 : 𝕜) ⊗ₜ[ℤ] v.1 ∈ σ₁ ∧ (1 : 𝕜) ⊗ₜ[ℤ] v.2 ∈ σ₂ := by
    have : (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ ((1 : 𝕜) ⊗ₜ[ℤ] v)).1 ∈ σ₁ ∧
        (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂ ((1 : 𝕜) ⊗ₜ[ℤ] v)).2 ∈ σ₂ := hσv
    simpa using this
  have hm₁' : ∀ u ∈ (σ₁ : Set (𝕜 ⊗[ℤ] N₁)),
      0 ≤ pairingBaseChange 𝕜 p₁.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₁) := hm₁
  have hm₂' : ∀ u ∈ (σ₂ : Set (𝕜 ⊗[ℤ] N₂)),
      0 ≤ pairingBaseChange 𝕜 p₂.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m₂) := hm₂
  have n₁ : 0 ≤ p₁ m₁ v.1 := by
    have := hm₁' _ hv.1
    rw [key₁] at this
    exact_mod_cast this
  have n₂ : 0 ≤ p₂ m₂ v.2 := by
    have := hm₂' _ hv.2
    rw [key₂] at this
    exact_mod_cast this
  by_contra hlt
  have z₁ : p₁ m₁ v.1 = 0 := by omega
  have z₂ : p₂ m₂ v.2 = 0 := by omega
  have w₁ : (1 : 𝕜) ⊗ₜ[ℤ] v.1 = 0 :=
    hk₁ _ hv.1 (by rw [key₁, z₁]; simp)
  have w₂ : (1 : 𝕜) ⊗ₜ[ℤ] v.2 = 0 :=
    hk₂ _ hv.2 (by rw [key₂, z₂]; simp)
  have w : (1 : 𝕜) ⊗ₜ[ℤ] v = 0 := by
    apply (TensorProduct.prodRight ℤ 𝕜 𝕜 N₁ N₂).injective
    simp [w₁, w₂]
  rw [w] at hρv
  have hbot : (ρ : Set (𝕜 ⊗[ℤ] (N₁ × N₂))) = {0} := by
    have h0 : _root_.PointedCone.hull 𝕜 {(0 : 𝕜 ⊗[ℤ] (N₁ × N₂))} = ⊥ :=
      Submodule.span_zero_singleton _
    rw [hρv, h0]
    simp
  rw [hbot, Submodule.span_zero_singleton, finrank_bot] at hrank
  exact absurd hrank (by norm_num)

/-- **The boundary of a product.** Let `σ₁ ⊆ 𝕜 ⊗[ℤ] N₁` and `σ₂ ⊆ 𝕜 ⊗[ℤ] N₂` be salient rational
polyhedral cones and let `e : k[P_{σ₁}] ⊗[k] k[P_{σ₂}] ≃ₐ[k] k[P_{σ₁ × σ₂}]` send
`χ^{m₁} ⊗ₜ χ^{m₂}` to `χ^{(m₁, m₂)}`. Then the induced isomorphism
`X_{σ₁ × σ₂} ⟶ X_{σ₁} ×_{Spec k} X_{σ₂}` maps the toric boundary `∂X_{σ₁ × σ₂}` onto
`pr₁⁻¹(∂X_{σ₁}) ∪ pr₂⁻¹(∂X_{σ₂})`, as sets. -/
@[mmp "lem_tsr_toric_product_boundary"]
public theorem image_support_toricBoundary_prodBaseChange
    {k : Type u} [CommRing k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M₁ M₂ : Type u} [AddCommGroup M₁] [AddCommGroup M₂]
    {N₁ N₂ : Type*} [AddCommGroup N₁] [AddCommGroup N₂]
    [Module.Free ℤ N₁] [Module.Finite ℤ N₁] [Module.Free ℤ N₂] [Module.Finite ℤ N₂]
    (p₁ : M₁ →ₗ[ℤ] N₁ →ₗ[ℤ] ℤ) [p₁.IsPerfPair] (p₂ : M₂ →ₗ[ℤ] N₂ →ₗ[ℤ] ℤ) [p₂.IsPerfPair]
    {σ₁ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)} {σ₂ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂)}
    (hσ₁ : PointedCone.IsRationalPolyhedral σ₁) (hσ₁s : (σ₁ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N₁)).Salient)
    (hσ₂ : PointedCone.IsRationalPolyhedral σ₂) (hσ₂s : (σ₂ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N₂)).Salient)
    (e : supportedSubalgebra k (toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[ℤ] N₁))) ⊗[k]
          supportedSubalgebra k (toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[ℤ] N₂))) ≃ₐ[k]
        supportedSubalgebra k (toricMonoid 𝕜
          (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
            p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂))
          (PointedCone.prodBaseChange σ₁ σ₂ : Set (𝕜 ⊗[ℤ] (N₁ × N₂)))))
    (he : ∀ (m₁ : M₁) (hm₁ : m₁ ∈ toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[ℤ] N₁)))
        (m₂ : M₂) (hm₂ : m₂ ∈ toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[ℤ] N₂))),
        (e ((⟨AddMonoidAlgebra.of' k M₁ m₁, by
              classical
              rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
              exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
                (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm₁)⟩ :
              supportedSubalgebra k (toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[ℤ] N₁)))) ⊗ₜ[k]
            (⟨AddMonoidAlgebra.of' k M₂ m₂, by
              classical
              rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
              exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
                (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm₂)⟩ :
              supportedSubalgebra k (toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[ℤ] N₂))))) :
          AddMonoidAlgebra k (M₁ × M₂)) = AddMonoidAlgebra.of' k (M₁ × M₂) (m₁, m₂)) :
    (Spec.map (CommRingCat.ofHom (e : _ →+* _)) ≫
        (pullbackSpecIso k (supportedSubalgebra k (toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[ℤ] N₁))))
          (supportedSubalgebra k (toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[ℤ] N₂))))).inv).base ''
        ((toricBoundary k 𝕜
            (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
              p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂))
            (PointedCone.prodBaseChange σ₁ σ₂)).support :
          Set (affineToricVariety k 𝕜
            (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
              p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂))
            (PointedCone.prodBaseChange σ₁ σ₂ : Set (𝕜 ⊗[ℤ] (N₁ × N₂))))) =
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k
            (supportedSubalgebra k (toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[ℤ] N₁)))))))
          (Spec.map (CommRingCat.ofHom (algebraMap k
            (supportedSubalgebra k (toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[ℤ] N₂)))))))).base ⁻¹'
          ((toricBoundary k 𝕜 p₁ σ₁).support :
            Set (affineToricVariety k 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[ℤ] N₁)))) ∪
        (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k
            (supportedSubalgebra k (toricMonoid 𝕜 p₁ (σ₁ : Set (𝕜 ⊗[ℤ] N₁)))))))
          (Spec.map (CommRingCat.ofHom (algebraMap k
            (supportedSubalgebra k (toricMonoid 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[ℤ] N₂)))))))).base ⁻¹'
          ((toricBoundary k 𝕜 p₂ σ₂).support :
            Set (affineToricVariety k 𝕜 p₂ (σ₂ : Set (𝕜 ⊗[ℤ] N₂)))) := by
  obtain ⟨m₁, hm₁, hr₁⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p₁ hσ₁ hσ₁s
  obtain ⟨m₂, hm₂, hr₂⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p₂ hσ₂ hσ₂s
  have hray₁ : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₁)) (v : N₁), PointedCone.IsRayOf p₁ ρ σ₁ →
      TensorProduct.mk ℤ 𝕜 N₁ 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N₁)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p₁ m₁ v :=
    fun ρ v hρ _ h => hr₁ ρ hρ v h
  have hray₂ : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N₂)) (v : N₂), PointedCone.IsRayOf p₂ ρ σ₂ →
      TensorProduct.mk ℤ 𝕜 N₂ 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N₂)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p₂ m₂ v :=
    fun ρ v hρ _ h => hr₂ ρ hρ v h
  haveI := isPerfPair_prod_pairing p₁ p₂
  have hσ := isRationalPolyhedral_prodBaseChange hσ₁ hσ₂
  have hσs := salient_prodBaseChange hσ₁s hσ₂s
  have hm : (m₁, m₂) ∈ toricMonoid 𝕜
      (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
        p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂))
      (PointedCone.prodBaseChange σ₁ σ₂ : Set (𝕜 ⊗[ℤ] (N₁ × N₂))) := by
    rw [toricMonoid_prodBaseChange]
    exact AddSubmonoid.mem_prod.2 ⟨hm₁, hm₂⟩
  have hk₁ := eq_zero_of_pairing_eq_zero p₁ hσ₁ hσ₁s hray₁
  have hk₂ := eq_zero_of_pairing_eq_zero p₂ hσ₂ hσ₂s hray₂
  have hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] (N₁ × N₂))) (v : N₁ × N₂),
      PointedCone.IsRayOf (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
        p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂)) ρ
        (PointedCone.prodBaseChange σ₁ σ₂) →
      TensorProduct.mk ℤ 𝕜 (N₁ × N₂) 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] (N₁ × N₂))) =
        Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} →
      1 ≤ (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
        p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂)) (m₁, m₂) v := by
    intro ρ v hρ _ hρv
    obtain ⟨⟨m, _, hρeq⟩, hrank⟩ := hρ
    refine one_le_pairing_prod p₁ p₂ hm₁ hm₂ hk₁ hk₂ ρ v ?_ hrank hρv
    intro x hx
    rw [hρeq] at hx
    exact hx.1
  rw [PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus (k := k) _ hσ hσs hm
      hray,
    PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus (k := k) p₁ hσ₁ hσ₁s hm₁
      hray₁,
    PointedCone.IsRationalPolyhedral.support_toricBoundary_eq_zeroLocus (k := k) p₂ hσ₂ hσ₂s hm₂
      hray₂]
  have hf := he m₁ hm₁ m₂ hm₂
  rw [show (⟨AddMonoidAlgebra.of' k (M₁ × M₂) (m₁, m₂), _⟩ : supportedSubalgebra k (toricMonoid 𝕜
      (p₁.compl₁₂ (LinearMap.fst ℤ M₁ M₂) (LinearMap.fst ℤ N₁ N₂) +
        p₂.compl₁₂ (LinearMap.snd ℤ M₁ M₂) (LinearMap.snd ℤ N₁ N₂))
      (PointedCone.prodBaseChange σ₁ σ₂ : Set (𝕜 ⊗[ℤ] (N₁ × N₂))))) =
    e (_ ⊗ₜ[k] _) from Subtype.ext hf.symm]
  exact image_zeroLocus_aux e _ _

end MMP

end
