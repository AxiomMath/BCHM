module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.LinearAlgebra.LatticePairing
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.TorusIsogenyKernel
public import MMP.RingTheory.Etale.AddMonoidAlgebra

/-!
# Isogenies of tori are torsors under their kernel

Let `ψ : N₂ → N''` be an injective homomorphism of lattices, with dual map `ψ^* : M'' → M₂`,
and let `T_ψ : T_{N₂} → T_{N''}` be its toric morphism, `Spec` of `χ^{m''} ↦ χ^{ψ^* m''}`.
The group `K` of characters `κ : M₂ → kˣ` trivial on `ψ^* M''` is the kernel of `T_ψ` on
`k`-points, and a character `κ` acts on `T_{N₂}` by the translation `t ↦ κ t`, which is `Spec`
of the `k`-algebra automorphism `χ^m ↦ κ(m) χ^m` of `k[M₂]`. Then `T_ψ` is a `K`-torsor: the
morphism `⨆_{κ ∈ K} T_{N₂} → T_{N₂} ×_{T_{N''}} T_{N₂}` which is `t ↦ (κ t, t)` on the
`κ`-th copy is an isomorphism. On coordinate rings this is the isomorphism
`k[M₂] ⊗_{k[M'']} k[M₂] ≅ k[M₂] ⊗_k k[M₂ / ψ^* M''] ≅ ∏_{κ ∈ K} k[M₂]`, the second step being
the discrete Fourier transform of the finite group `M₂ / ψ^* M''`, whose character group is `K`.

## Main results

* `exists_sigmaIso_pullback_toricMorphism_of_injective`: for an injective `ψ`, there is an
  isomorphism from the coproduct of copies of `T_{N₂}` indexed by `K` to the fibre product
  `T_{N₂} ×_{T_{N''}} T_{N₂}` whose components on the `κ`-th copy are the translation by `κ` and
  the identity.

## Implementation notes

* The torus `T_N` is the affine toric variety `affineToricVariety k ℝ LinearMap.id {0}` of the
  zero cone, with the evaluation pairing on `M = Module.Dual ℤ N`, and `T_ψ` is `toricMorphism`
  for `ψ` and its dual map `ψ.dualMap`. The coordinate ring of `T_N` is the subalgebra `k[P_{0}]`
  of `k[M]`, which is all of `k[M]`; the translation by `κ` is `Spec` of the restriction to it of
  `AddMonoidAlgebra.lift` of `m ↦ κ(m) χ^m`.
* The morphism `⨆_κ T_{N₂} → T_{N₂} ×_{T_{N''}} T_{N₂}` is determined by its two components on
  each copy, so "this morphism is an isomorphism" is stated as the existence of an isomorphism
  with these components.
* The field `ℂ` is replaced by an algebraically closed field of characteristic zero. The
  hypothesis that `N₂` and `N''` have the same rank is not needed: the fibre product only
  depends on the image `ψ^* M''`, whose cokernel is finite as soon as `ψ` is injective.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
-/

open AlgebraicGeometry CategoryTheory Limits

public section

universe u v

open TensorProduct

namespace MMP

/-- The `B`-algebra map `S ⊗[B] S → (K → S)`, `a ⊗ b ↦ (a * τ κ b)_κ`. -/
private noncomputable abbrev tensorPsi {B S : Type*} [CommRing B] [CommRing S] [Algebra B S]
    {K : Type*} (τ : K → (S →ₐ[B] S)) : S ⊗[B] S →ₐ[B] (K → S) :=
  Algebra.TensorProduct.lift (Pi.algHom B (fun _ : K => S) (fun _ => AlgHom.id B S))
    (Pi.algHom B (fun _ : K => S) τ) (fun _ _ => Commute.all _ _)

private theorem tensorPsi_tmul {B S : Type*} [CommRing B] [CommRing S] [Algebra B S] {K : Type*}
    (τ : K → (S →ₐ[B] S)) (a b : S) (κ : K) : tensorPsi τ (a ⊗ₜ b) κ = a * τ κ b := by
  simp [tensorPsi]

private theorem tensorPsi_smul {B S : Type*} [CommRing B] [CommRing S] [Algebra B S] {K : Type*}
    (τ : K → (S →ₐ[B] S)) (a : S) (x : S ⊗[B] S) :
    tensorPsi τ (a • x) = a • tensorPsi τ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s t =>
    ext κ
    simp [TensorProduct.smul_tmul', tensorPsi_tmul, mul_assoc]
  | add x y hx hy => simp [smul_add, hx, hy]

/-- An `S`-linear surjection between free `S`-modules of the same finite rank is bijective. -/
private theorem bijective_tensorPsi_of_surjective {B S : Type*} [CommRing B] [CommRing S]
    [Algebra B S] {G K : Type*} [Finite G] [Finite K] (b : Module.Basis G B S)
    (hcard : Nat.card K = Nat.card G) (τ : K → (S →ₐ[B] S))
    (hsurj : Function.Surjective (tensorPsi τ)) : Function.Bijective (tensorPsi τ) := by
  classical
  let Ψl : (S ⊗[B] S) →ₗ[S] (K → S) :=
    { toFun := tensorPsi τ
      map_add' := map_add _
      map_smul' := fun a x => tensorPsi_smul τ a x }
  let bT : Module.Basis G S (S ⊗[B] S) := Algebra.TensorProduct.basis S b
  haveI : Module.Finite S (S ⊗[B] S) := Module.Finite.of_basis bT
  obtain ⟨eq⟩ : Nonempty (G ≃ K) := Finite.card_eq.mp hcard.symm
  let Q : (K → S) ≃ₗ[S] (G → S) := LinearEquiv.funCongrLeft S S eq
  let F : (S ⊗[B] S) →ₗ[S] (S ⊗[B] S) :=
    (bT.equivFun.symm.toLinearMap).comp (Q.toLinearMap.comp Ψl)
  have hF : Function.Surjective F := by
    intro y
    obtain ⟨x, hx⟩ := hsurj (Q.symm (bT.equivFun y))
    refine ⟨x, ?_⟩
    change bT.equivFun.symm (Q (tensorPsi τ x)) = y
    rw [hx, LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  have hinj : Function.Injective F := OrzechProperty.injective_of_surjective_endomorphism F hF
  refine ⟨?_, hsurj⟩
  intro x y hxy
  apply hinj
  change bT.equivFun.symm (Q (tensorPsi τ x)) = bT.equivFun.symm (Q (tensorPsi τ y))
  rw [hxy]

/-- If `S ⊗[B] S → (K → S)` is bijective, the coproduct of `K` copies of `Spec S` is the fibre
product `Spec S ×_{Spec B} Spec S`. -/
private theorem isPullback_sigma_desc_of_bijective {B S : Type (max u v)} [CommRing B]
    [CommRing S] [Algebra B S] {K : Type (max u v)} [Finite K] (τ : K → (S →ₐ[B] S))
    (hΨ : Function.Bijective (tensorPsi τ)) :
    IsPullback (Sigma.desc (fun κ : K => Spec.map (CommRingCat.ofHom (τ κ).toRingHom)))
      (Sigma.desc (fun _ : K => 𝟙 (Spec (CommRingCat.of S))))
      (Spec.map (CommRingCat.ofHom (algebraMap B S)))
      (Spec.map (CommRingCat.ofHom (algebraMap B S))) := by
  classical
  set Ψ : S ⊗[B] S →ₐ[B] (K → S) := tensorPsi τ with hΨdef
  let e : S ⊗[B] S ≃+* (K → S) :=
    (Algebra.TensorProduct.comm B S S).toRingEquiv.trans (RingEquiv.ofBijective Ψ hΨ)
  have he : ∀ x, e x = Ψ ((Algebra.TensorProduct.comm B S S) x) := fun x => rfl
  let i : (∐ fun _ : K => Spec (CommRingCat.of S)) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap B S)))
      (Spec.map (CommRingCat.ofHom (algebraMap B S))) :=
    asIso (sigmaSpec (fun _ : K => CommRingCat.of S)) ≪≫
      (Scheme.Spec.mapIso (e.toCommRingCatIso).op) ≪≫ (pullbackSpecIso B S S).symm
  have h2 : (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom =
      Spec.map e.toCommRingCatIso.hom := rfl
  have w1 : i.hom ≫ pullback.fst _ _ =
      Sigma.desc (fun κ : K => Spec.map (CommRingCat.ofHom (τ κ).toRingHom)) := by
    refine Sigma.hom_ext _ _ (fun κ => ?_)
    have h1 : (pullbackSpecIso B S S).inv ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) := by
      rw [Iso.inv_comp_eq, pullbackSpecIso_hom_fst]
    simp only [i, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, h1, Sigma.ι_desc,
      ι_sigmaSpec_assoc, h2]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    simp [he, hΨdef]
  have w2 : i.hom ≫ pullback.snd _ _ =
      Sigma.desc (fun _ : K => 𝟙 (Spec (CommRingCat.of S))) := by
    refine Sigma.hom_ext _ _ (fun κ => ?_)
    have h1 : (pullbackSpecIso B S S).inv ≫ pullback.snd _ _ =
        Spec.map (CommRingCat.ofHom
          (↑(Algebra.TensorProduct.includeRight : S →ₐ[B] S ⊗[B] S) : S →+* S ⊗[B] S)) := by
      rw [Iso.inv_comp_eq, pullbackSpecIso_hom_snd]
    simp only [i, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc, h1, Sigma.ι_desc,
      ι_sigmaSpec_assoc, h2]
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp [he, hΨdef]
  exact IsPullback.of_iso_pullback ⟨by
    rw [← w1, ← w2, Category.assoc, Category.assoc, pullback.condition]⟩ i w1 w2

/-- The sum of a nontrivial character of `M`, trivial on `j(A)`, over a set of coset
representatives of `M ⧸ j(A)` vanishes. -/
private theorem sum_char_eq_zero {k : Type*} [Field k] {M A : Type*} [AddCommGroup M]
    [AddCommGroup A] (j : A →+ M) [Fintype (M ⧸ j.range)] (s : (M ⧸ j.range) → M)
    (hs : ∀ g, ((s g : M) : M ⧸ j.range) = g) (ξ : Multiplicative M →* kˣ)
    (hξ : ∀ a, ξ (Multiplicative.ofAdd (j a)) = 1) (hne : ξ ≠ 1) :
    ∑ g : M ⧸ j.range, ((ξ (Multiplicative.ofAdd (s g)) : kˣ) : k) = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, ξ x ≠ 1 := by
    by_contra h
    exact hne (MonoidHom.ext fun y => by_contra fun hy => h ⟨y, hy⟩)
  set m0 : M := Multiplicative.toAdd x with hm0
  have hx' : ξ (Multiplicative.ofAdd m0) ≠ 1 := by simpa [hm0] using hx
  have key : ∀ g : M ⧸ j.range, ξ (Multiplicative.ofAdd (s g + m0)) =
      ξ (Multiplicative.ofAdd (s (g + (m0 : M ⧸ j.range)))) := by
    intro g
    have h1 : (((s (g + (m0 : M ⧸ j.range))) : M) : M ⧸ j.range) =
        ((s g + m0 : M) : M ⧸ j.range) := by
      rw [hs, QuotientAddGroup.mk_add, hs]
    obtain ⟨a, ha⟩ : ∃ a, j a = s (g + (m0 : M ⧸ j.range)) - (s g + m0) := by
      have : s (g + (m0 : M ⧸ j.range)) - (s g + m0) ∈ j.range := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, h1, sub_self]
      exact this
    have : Multiplicative.ofAdd (s (g + (m0 : M ⧸ j.range))) =
        Multiplicative.ofAdd (s g + m0) * Multiplicative.ofAdd (j a) := by
      rw [ha]; simp [← ofAdd_add]
    rw [this, map_mul, hξ, mul_one]
  have hsum : ∑ g : M ⧸ j.range,
      ((ξ (Multiplicative.ofAdd (s (g + (m0 : M ⧸ j.range)))) : kˣ) : k)
      = ∑ g : M ⧸ j.range, ((ξ (Multiplicative.ofAdd (s g)) : kˣ) : k) :=
    Equiv.sum_comp (Equiv.addRight (m0 : M ⧸ j.range))
      (fun g => ((ξ (Multiplicative.ofAdd (s g)) : kˣ) : k))
  have hmul : ((ξ (Multiplicative.ofAdd m0) : kˣ) : k) *
      ∑ g : M ⧸ j.range, ((ξ (Multiplicative.ofAdd (s g)) : kˣ) : k) =
      ∑ g : M ⧸ j.range, ((ξ (Multiplicative.ofAdd (s g)) : kˣ) : k) := by
    rw [Finset.mul_sum, ← hsum]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [← key, ofAdd_add, map_mul, Units.val_mul, mul_comm]
  have hne1 : ((ξ (Multiplicative.ofAdd m0) : kˣ) : k) - 1 ≠ 0 := by
    intro h
    apply hx'
    ext
    simpa [sub_eq_zero] using h
  have : (((ξ (Multiplicative.ofAdd m0) : kˣ) : k) - 1) *
      ∑ g : M ⧸ j.range, ((ξ (Multiplicative.ofAdd (s g)) : kˣ) : k) = 0 := by
    rw [sub_mul, hmul, one_mul, sub_self]
  exact (mul_eq_zero.1 this).resolve_left hne1

/-- Fourier inversion: `S ⊗[B] S → (K → S)` is surjective when the twists `τ κ` multiply the
monomial `χ^m` by the values of the characters `ρ κ`, which are the characters of `M ⧸ j(A)`. -/
private theorem surjective_tensorPsi {k : Type*} [Field k] [CharZero k] {M A : Type*}
    [AddCommGroup M] [AddCommGroup A] (j : A →+ M) [Finite (M ⧸ j.range)] {K : Type*} [Finite K]
    (ρ : K → (Multiplicative M →* kˣ)) (hρ : Function.Injective ρ)
    (hρ1 : ∀ κ a, ρ κ (Multiplicative.ofAdd (j a)) = 1)
    {B : Type*} [CommRing B] [Algebra B (AddMonoidAlgebra k M)]
    (τ : K → (AddMonoidAlgebra k M →ₐ[B] AddMonoidAlgebra k M))
    (hτ : ∀ κ m c, τ κ (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single m (c * ((ρ κ (Multiplicative.ofAdd m) : kˣ) : k))) :
    Function.Surjective (tensorPsi τ) := by
  classical
  haveI : Fintype (M ⧸ j.range) := Fintype.ofFinite _
  haveI : Fintype K := Fintype.ofFinite _
  let S := AddMonoidAlgebra k M
  let s : (M ⧸ j.range) → M := fun g => Quotient.out g
  have hs : ∀ g, ((s g : M) : M ⧸ j.range) = g := fun g => QuotientAddGroup.out_eq' g
  set c : k := ((Fintype.card (M ⧸ j.range) : ℕ) : k)⁻¹ with hc
  have hcard : ((Fintype.card (M ⧸ j.range) : ℕ) : k) ≠ 0 := by
    have : Fintype.card (M ⧸ j.range) ≠ 0 := Fintype.card_ne_zero
    exact_mod_cast this
  have hy : ∀ κ₀ : K, ∃ y : S ⊗[B] S, tensorPsi τ y = Pi.single κ₀ (1 : S) := by
    intro κ₀
    refine ⟨∑ g : M ⧸ j.range, (AddMonoidAlgebra.single (-(s g))
      (c * (((ρ κ₀ (Multiplicative.ofAdd (s g)))⁻¹ : kˣ) : k)) : S) ⊗ₜ[B]
        (AddMonoidAlgebra.single (s g) (1 : k) : S), ?_⟩
    funext κ
    rw [map_sum, Finset.sum_apply]
    simp only [tensorPsi_tmul, hτ, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
    have hS : ∀ f : (M ⧸ j.range) → k, ∑ x, (AddMonoidAlgebra.single (0 : M) (f x) : S) =
        AddMonoidAlgebra.single 0 (∑ x, f x) := fun f =>
      (map_sum (AddMonoidAlgebra.singleAddHom (0 : M) : k →+ AddMonoidAlgebra k M) f
        Finset.univ).symm
    rw [hS]
    by_cases hκ : κ = κ₀
    · subst hκ
      have : ∀ x : M ⧸ j.range, c * (((ρ κ (Multiplicative.ofAdd (s x)))⁻¹ : kˣ) : k) *
          ((ρ κ (Multiplicative.ofAdd (s x)) : kˣ) : k) = c := by
        intro x
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hc, mul_inv_cancel₀ hcard, Pi.single_eq_same]
      rfl
    · have hξ : ρ κ * (ρ κ₀)⁻¹ ≠ 1 := by
        intro h
        exact hκ (hρ (mul_inv_eq_one.1 h))
      have h0 := sum_char_eq_zero j s hs (ρ κ * (ρ κ₀)⁻¹)
        (fun a => by simp [hρ1]) hξ
      have : ∀ x : M ⧸ j.range, c * (((ρ κ₀ (Multiplicative.ofAdd (s x)))⁻¹ : kˣ) : k) *
          ((ρ κ (Multiplicative.ofAdd (s x)) : kˣ) : k) =
          c * (((ρ κ * (ρ κ₀)⁻¹) (Multiplicative.ofAdd (s x)) : kˣ) : k) := by
        intro x
        simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul]
        ring
      simp only [this, ← Finset.mul_sum, h0, mul_zero, Pi.single_eq_of_ne hκ]
      exact AddMonoidAlgebra.single_zero _
  intro v
  choose y hy using hy
  refine ⟨∑ κ, v κ • y κ, ?_⟩
  rw [map_sum]
  simp only [tensorPsi_smul, hy]
  ext κ
  simp [Finset.sum_apply, Pi.single_apply]

/-- If `i` is a monomorphism, a pullback square over `f`, `g` is one over `f ≫ i`, `g ≫ i`. -/
private theorem isPullback_comp_mono {C : Type*} [Category C] [HasPullbacks C]
    {P X Y W Z : C} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ W} {g : Y ⟶ W} (i : W ⟶ Z) [Mono i]
    (h : IsPullback fst snd f g) : IsPullback fst snd (f ≫ i) (g ≫ i) := by
  have hl : IsPullback (pullback.fst f g) (pullback.snd f g) (f ≫ i) (g ≫ i) :=
    IsPullback.of_isLimit (pullbackIsPullbackOfCompMono f g i)
  exact hl.of_iso h.isoPullback.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- The `k`-algebra automorphism `χ^m ↦ κ(m) χ^m` of `k[M]`. -/
private noncomputable def twist (k : Type*) [Field k] {M : Type*} [AddCommGroup M]
    (κ : Multiplicative M →* kˣ) : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k M :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k M) M
    (((algebraMap k (AddMonoidAlgebra k M)).toMonoidHom.comp ((Units.coeHom k).comp κ)) *
      AddMonoidAlgebra.of k M)

private theorem twist_single (k : Type*) [Field k] {M : Type*} [AddCommGroup M]
    (κ : Multiplicative M →* kˣ) (m : M) (c : k) :
    twist k κ (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single m (c * ((κ (Multiplicative.ofAdd m) : kˣ) : k)) := by
  simp only [twist, AddMonoidAlgebra.lift_single, MonoidHom.mul_apply, MonoidHom.coe_comp,
    Function.comp_apply, Units.coeHom_apply, AddMonoidAlgebra.of_apply]
  simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.smul_single]

/-- The torsor statement for the group algebras of an injection `j : A →+ M` with finite cokernel
and the characters of `M` trivial on `j(A)`. -/
private theorem isPullback_twist {k : Type u} [Field k] [CharZero k] {M A : Type v}
    [AddCommGroup M] [AddCommGroup A] (j : A →+ M) (hj : Function.Injective j)
    [Finite (M ⧸ j.range)] {K : Type (max u v)} [Finite K]
    (ρ : K → (Multiplicative M →* kˣ)) (hρ : Function.Injective ρ)
    (hρ1 : ∀ κ a, ρ κ (Multiplicative.ofAdd (j a)) = 1)
    (hcard : Nat.card K = Nat.card (M ⧸ j.range)) :
    IsPullback
      (Sigma.desc (fun κ : K => Spec.map (CommRingCat.ofHom (twist k (ρ κ)).toRingHom)))
      (Sigma.desc (fun _ : K => 𝟙 (Spec (CommRingCat.of (AddMonoidAlgebra k M)))))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k j).toRingHom))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k j).toRingHom)) := by
  letI : Algebra (AddMonoidAlgebra k A) (AddMonoidAlgebra k M) :=
    (AddMonoidAlgebra.mapDomainAlgHom k k j :
      AddMonoidAlgebra k A →ₐ[k] AddMonoidAlgebra k M).toRingHom.toAlgebra
  have hcomm : ∀ κ b, twist k (ρ κ) (algebraMap (AddMonoidAlgebra k A) (AddMonoidAlgebra k M) b) =
      algebraMap (AddMonoidAlgebra k A) (AddMonoidAlgebra k M) b := by
    intro κ b
    change twist k (ρ κ) (AddMonoidAlgebra.mapDomainAlgHom k k j b) =
      AddMonoidAlgebra.mapDomainAlgHom k k j b
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | single a c =>
      simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
        twist_single, hρ1]
  let τ : K → (AddMonoidAlgebra k M →ₐ[AddMonoidAlgebra k A] AddMonoidAlgebra k M) :=
    fun κ => { (twist k (ρ κ)).toRingHom with commutes' := hcomm κ }
  obtain ⟨T⟩ := AddMonoidAlgebra.nonempty_linearEquiv_mapDomain (k := k) j hj
  let b : Module.Basis (M ⧸ j.range) (AddMonoidAlgebra k A) (AddMonoidAlgebra k M) :=
    Finsupp.basisSingleOne.map T
  have hsurj := surjective_tensorPsi j ρ hρ hρ1 τ (fun κ m c => twist_single k (ρ κ) m c)
  have hbij := bijective_tensorPsi_of_surjective b hcard τ hsurj
  have key := isPullback_sigma_desc_of_bijective.{u, v} (B := AddMonoidAlgebra k A)
    (S := AddMonoidAlgebra k M) (K := K) τ hbij
  exact key

/-- The torsor statement for the group algebras of an arbitrary homomorphism `f : P →+ M` with
finite cokernel and the characters of `M` trivial on `f(P)`: the map `k[P] → k[M]` factors through
the surjection `k[P] → k[f(P)]`, so the fibre products over `Spec k[P]` and `Spec k[f(P)]`
agree. -/
private theorem isPullback_twist_of_finite_range {k : Type u} [Field k] [CharZero k]
    {M P : Type v} [AddCommGroup M] [AddCommGroup P] (f : P →+ M)
    [Finite (M ⧸ f.range)] {K : Type (max u v)} [Finite K]
    (ρ : K → (Multiplicative M →* kˣ)) (hρ : Function.Injective ρ)
    (hρ1 : ∀ κ a, ρ κ (Multiplicative.ofAdd (f a)) = 1)
    (hcard : Nat.card K = Nat.card (M ⧸ f.range)) :
    IsPullback
      (Sigma.desc (fun κ : K => Spec.map (CommRingCat.ofHom (twist k (ρ κ)).toRingHom)))
      (Sigma.desc (fun _ : K => 𝟙 (Spec (CommRingCat.of (AddMonoidAlgebra k M)))))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k f).toRingHom))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k f).toRingHom)) := by
  have hr : f.range.subtype.range = f.range := AddSubgroup.range_subtype _
  have h1 : Finite (M ⧸ f.range.subtype.range) := by rw [hr]; infer_instance
  have h := isPullback_twist (k := k) f.range.subtype f.range.subtype_injective ρ hρ
    (fun κ a => by
      obtain ⟨p, hp⟩ := a.2
      have : (a : M) = f p := hp.symm
      change ρ κ (Multiplicative.ofAdd (a : M)) = 1
      rw [this]; exact hρ1 κ p)
    (by rw [hcard, hr])
  have hq : Function.Surjective
      (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k f.rangeRestrict).toRingHom) := by
    intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
    | single b c =>
      obtain ⟨a, rfl⟩ := AddMonoidHom.rangeRestrict_surjective f b
      exact ⟨AddMonoidAlgebra.single a c, by
        simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single]⟩
  haveI := IsClosedImmersion.spec_of_surjective _ hq
  have h2 := isPullback_comp_mono
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k f.rangeRestrict).toRingHom))
    h
  have h3 : Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainAlgHom k k f.range.subtype).toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainAlgHom k k f.rangeRestrict).toRingHom) =
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k f).toRingHom) := by
    rw [← Spec.map_comp]
    congr 2
    rw [← AddMonoidHom.subtype_comp_rangeRestrict f, AddMonoidAlgebra.mapDomainAlgHom_comp]
    rfl
  rwa [h3] at h2

/-- A pullback square of the form `(∐ τ, ∐ 𝟙, f, f)` is transported along isomorphisms of the
objects compatible with `f` and `τ`. -/
private theorem isPullback_desc_of_iso {C : Type*} [Category C] {K : Type*} {T0 T B0 B : C}
    [HasCoproductsOfShape K C]
    (α : T0 ⟶ T) (β : B0 ⟶ B) [IsIso α] [IsIso β] (f0 : T0 ⟶ B0) (f : T ⟶ B)
    (τ0 : K → (T0 ⟶ T0)) (τ : K → (T ⟶ T)) (hf : α ≫ f = f0 ≫ β)
    (hτ : ∀ κ, α ≫ τ κ = τ0 κ ≫ α)
    (h : IsPullback (Sigma.desc τ0) (Sigma.desc fun _ => 𝟙 T0) f0 f0) :
    IsPullback (Sigma.desc τ) (Sigma.desc fun _ => 𝟙 T) f f := by
  refine h.of_iso (Sigma.mapIso (fun _ => asIso α)) (asIso α) (asIso α) (asIso β) ?_ ?_ hf.symm
    hf.symm
  · refine Sigma.hom_ext _ _ (fun κ => ?_)
    simp [hτ]
  · refine Sigma.hom_ext _ _ (fun κ => ?_)
    simp

/-- **Isogenies of tori are torsors under their kernel.** Let `ψ : N₂ →ₗ[ℤ] N''` be an injective
homomorphism of lattices, `T_ψ : T_{N₂} ⟶ T_{N''}` its toric morphism on the zero cones, and `K`
the group of characters `κ : M₂ → kˣ` of `M₂ = Module.Dual ℤ N₂` that are trivial on the image
of the dual map `ψ.dualMap`. For `κ ∈ K` let `τ κ : T_{N₂} ⟶ T_{N₂}` be the translation by `κ`,
`Spec` of `χ^m ↦ κ(m) χ^m`. Then there is an isomorphism `∐_{κ ∈ K} T_{N₂} ≅ T_{N₂} ×_{T_{N''}}
T_{N₂}` which on the `κ`-th copy is `(τ κ, 𝟙)`, i.e. `t ↦ (κ t, t)`. -/
@[mmp "lem_tsr_ak_isogeny_torsor"]
public theorem exists_sigmaIso_pullback_toricMorphism_of_injective (k : Type u) [Field k]
    [IsAlgClosed k] [CharZero k] {N₂ N'' : Type v} [AddCommGroup N₂] [Module.Free ℤ N₂]
    [Module.Finite ℤ N₂] [AddCommGroup N''] [Module.Free ℤ N''] [Module.Finite ℤ N'']
    (ψ : N₂ →ₗ[ℤ] N'') (hψ : Function.Injective ψ) :
    let T : Scheme.{max u v} :=
      affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂) {0}
    let Tψ : T ⟶ affineToricVariety k ℝ
        (LinearMap.id : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N'') {0} :=
      toricMorphism k ℝ
        (p := (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂))
        (p' := (LinearMap.id : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N''))
        ψ ψ.dualMap (fun _ _ => rfl) (σ := {0}) (σ' := {0})
        (fun _ hx => by simp_all)
    let K := {κ : Multiplicative (Module.Dual ℤ N₂) →* kˣ //
      ∀ m : Module.Dual ℤ N'', κ (Multiplicative.ofAdd (ψ.dualMap m)) = 1}
    let τ : K → (T ⟶ T) := fun κ =>
      Spec.map <| CommRingCat.ofHom <| AlgHom.toRingHom <|
        ((AddMonoidAlgebra.lift k (AddMonoidAlgebra k (Module.Dual ℤ N₂)) (Module.Dual ℤ N₂)
            (((algebraMap k (AddMonoidAlgebra k (Module.Dual ℤ N₂))).toMonoidHom.comp
              ((Units.coeHom k).comp κ.1)) * AddMonoidAlgebra.of k (Module.Dual ℤ N₂))).comp
          (supportedSubalgebra k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂) {0})).val).codRestrict
          (supportedSubalgebra k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂) {0}))
          (fun _ => by simp [AddMonoidAlgebra.mem_supported])
    ∃ e : ∐ (fun _ : K => T) ≅ pullback Tψ Tψ, ∀ κ : K,
      Sigma.ι (fun _ : K => T) κ ≫ e.hom ≫ pullback.fst Tψ Tψ = τ κ ∧
        Sigma.ι (fun _ : K => T) κ ≫ e.hom ≫ pullback.snd Tψ Tψ = 𝟙 T := by
  intro T Tψ K τ
  have hfin := finite_and_card_characters_trivial_on_range_dualMap k ψ hψ
  set f : Module.Dual ℤ N'' →+ Module.Dual ℤ N₂ := ψ.dualMap.toAddMonoidHom with hf
  haveI hG : Finite (Module.Dual ℤ N₂ ⧸ LinearMap.range ψ.dualMap) := hfin.1
  haveI : Finite (Module.Dual ℤ N₂ ⧸ f.range) := hfin.1
  haveI : Finite K := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hfin.2]
    exact Nat.card_pos.ne'
  have P0 := isPullback_twist_of_finite_range (k := k) f (fun κ : K => κ.1)
    Subtype.val_injective (fun κ a => κ.2 a) hfin.2
  have hS : ∀ (N : Type v) [AddCommGroup N] (x : AddMonoidAlgebra k (Module.Dual ℤ N)),
      x ∈ supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) {0}) := by
    intro N _ x
    simp [AddMonoidAlgebra.mem_supported]
  have hbij : ∀ (N : Type v) [AddCommGroup N], Function.Bijective
      (Subalgebra.val (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) {0}))) := by
    intro N _
    refine ⟨Subtype.val_injective, fun x => ⟨⟨x, hS N x⟩, rfl⟩⟩
  let α : Spec (CommRingCat.of (AddMonoidAlgebra k (Module.Dual ℤ N₂))) ⟶ T :=
    Spec.map (CommRingCat.ofHom (Subalgebra.val (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂) {0}))).toRingHom)
  let β : Spec (CommRingCat.of (AddMonoidAlgebra k (Module.Dual ℤ N''))) ⟶
      affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N'') {0} :=
    Spec.map (CommRingCat.ofHom (Subalgebra.val (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N'') {0}))).toRingHom)
  haveI : IsIso α := by
    haveI : IsIso (CommRingCat.ofHom (Subalgebra.val (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N₂ →ₗ[ℤ] Module.Dual ℤ N₂) {0}))).toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (hbij N₂)
    infer_instance
  haveI : IsIso β := by
    haveI : IsIso (CommRingCat.ofHom (Subalgebra.val (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N'') {0}))).toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (hbij N'')
    infer_instance
  have key : IsPullback (Sigma.desc τ) (Sigma.desc fun _ : K => 𝟙 T) Tψ Tψ := by
    refine isPullback_desc_of_iso α β
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainAlgHom k k f).toRingHom)) Tψ
      (fun κ : K => Spec.map (CommRingCat.ofHom (twist k κ.1).toRingHom)) τ ?_ ?_ P0
    · simp only [α, β, Tψ, toricMorphism]
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
    · intro κ
      simp only [α, τ]
      rw [← Spec.map_comp, ← Spec.map_comp]
      rfl
  exact ⟨key.isoPullback, fun κ => ⟨by simp, by simp⟩⟩

end MMP

end
