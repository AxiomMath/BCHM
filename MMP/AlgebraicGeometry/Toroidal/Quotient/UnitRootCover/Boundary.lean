module
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.MonoidUnitRootsEtale
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# The boundary of the root cover

Let `P` be a toric monoid (`IsToricAddMonoid`), viewed inside the `ℚ`-vector space `Pᵍᵖ ⊗ ℚ`, let
`Θ` be a subgroup of `Pᵍᵖ ⊗ ℚ` consisting of units of `P` (for instance `Θ = Θ_J = θᵍᵖ(ℤ^J)` for
`θ : ℕ^r → P` with `θᵍᵖ` injective and `J = {j : θ(e_j) ∈ P^×}`), let `N ≥ 1`,
`(1/N)Θ = {x ∈ Pᵍᵖ ⊗ ℚ : N x ∈ Θ}` and `P' = P + (1/N)Θ`. Let `P° ⊆ Pᵍᵖ ⊗ ℚ` be a toric submonoid
such that `(p, t) ↦ p + t` is a bijection `P° × (1/N)Θ → P'`. Let `ρ : Spec k[P'] → 𝔸_P` and
`σ : Spec k[P'] → 𝔸_{P°}` be induced by `P ⊆ P'` and `P° ⊆ P'`. Then the scheme-theoretic preimages
`ρ⁻¹(∂𝔸_P)` and `σ⁻¹(∂𝔸_{P°})` of the toric boundaries agree.

Both preimages have the same support, because every monomial `χ^t`, `t ∈ (1/N)Θ`, is a unit of
`k[P']`, so a point of `Spec k[P']` lies over the torus of `𝔸_P` if and only if it lies over the
torus of `𝔸_{P°}`; and both are reduced, `ρ` being étale and `σ` smooth.

## Main results

* `IsToricAddMonoid.comap_monoidToricBoundary_eq_of_bijOn`: the equality
  `ρ⁻¹(∂𝔸_P) = σ⁻¹(∂𝔸_{P°})` of ideal sheaves on `Spec k[P']`.

## Implementation notes

* `Pᵍᵖ ⊗ ℚ` is `ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P`, and `P` maps to it by
  `p ↦ 1 ⊗ₜ of p`. `(1/N)Θ` is the preimage `Θ.comap (nsmulAddMonoidHom N)`, and
  `P' = P + (1/N)Θ` is the supremum of the two submonoids.
* The statement depends on `θ` only through the subgroup `Θ_J`, so it is stated for any
  subgroup `Θ` of `Pᵍᵖ ⊗ ℚ` contained in the image of the units of `P`; `Θ_J` is such a subgroup.
* A closed subscheme is recorded by its ideal sheaf, the toric boundary is `monoidToricBoundary`,
  and the scheme-theoretic preimage is `AlgebraicGeometry.Scheme.IdealSheafData.comap`.
* The inclusion `P° ≤ P'` follows from the bijection, as `0 ∈ (1/N)Θ`; the morphism `σ` is formed
  with an arbitrary proof of it.
* Abramovich and Temkin work over `ℂ` with `N ≥ 1`. Here `k` is any commutative ring in which `N`
  is a unit.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open AlgebraicGeometry TensorProduct

namespace MMP

universe u

section LaurentSmooth

/-- The exponent map `ℕ^ι → M`, `d ↦ ∑ i, d i • b i`, defined through the coordinates of `b`. -/
private noncomputable def expMapAux {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M)
    (d : ι →₀ ℕ) : M :=
  b.repr.symm (d.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero)

private lemma expMapAux_eq {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M)
    (d : ι →₀ ℕ) : expMapAux b d = ∑ i ∈ d.support, d i • b i := by
  unfold expMapAux
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  simp [Finsupp.sum]

private lemma expMapAux_injective {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M) :
    Function.Injective (expMapAux b) := by
  intro d d' h
  have := b.repr.symm.injective h
  ext i
  have := congrArg (fun v => v i) this
  simpa using this

private lemma exists_expMapAux {M ι : Type*} [AddCommGroup M] [Fintype ι] (b : Module.Basis ι ℤ M)
    (m : M) : ∃ (n : ℕ) (d : ι →₀ ℕ), expMapAux b d = m + n • ∑ i, b i := by
  classical
  refine ⟨∑ i, (b.repr m i).natAbs, Finsupp.equivFunOnFinite.symm fun i =>
    (b.repr m i + ∑ j, ((b.repr m j).natAbs : ℤ)).toNat, ?_⟩
  apply b.repr.injective
  unfold expMapAux
  rw [LinearEquiv.apply_symm_apply]
  ext i
  simp [map_sum, Module.Basis.repr_self, Finsupp.single_apply]
  have h1 : |b.repr m i| ≤ ∑ x, |b.repr m x| :=
    Finset.single_le_sum (f := fun x => |b.repr m x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := neg_abs_le (b.repr m i)
  linarith

private lemma prod_single_aux {k M ι : Type*} [CommRing k] [AddCommMonoid M] (s : Finset ι)
    (g : ι → M) :
    ∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : k))
      = AddMonoidAlgebra.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single]
    simp

private lemma aeval_monomial_eq_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (d : ι →₀ ℕ) (c : k) :
    MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i))
        (MvPolynomial.monomial d c)
      = AddMonoidAlgebra.single (expMapAux b d) c := by
  rw [MvPolynomial.aeval_monomial, expMapAux_eq]
  simp only [Finsupp.prod, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow, one_pow]
  rw [prod_single_aux d.support (fun i => d i • b i)]
  rw [AddMonoidAlgebra.coe_algebraMap]
  simp [AddMonoidAlgebra.single_mul_single]

private lemma aeval_eq_mapDomain_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (p : MvPolynomial ι k) :
    MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) p
      = AddMonoidAlgebra.mapDomain (expMapAux b) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have : (MvPolynomial.monomial d c : MvPolynomial ι k) = AddMonoidAlgebra.single d c := rfl
    rw [aeval_monomial_eq_aux, this]
    simp
  | add p q hp hq => rw [map_add, hp, hq, ← AddMonoidAlgebra.mapDomain_add]

private lemma aeval_injective_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) :
    Function.Injective (MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i))) := by
  intro p q h
  rw [aeval_eq_mapDomain_aux, aeval_eq_mapDomain_aux] at h
  exact AddMonoidAlgebra.mapDomain_injective (expMapAux_injective b) h

private lemma aeval_prod_X_aux {k M ι : Type*} [CommRing k] [AddCommGroup M] [Fintype ι]
    (b : Module.Basis ι ℤ M) :
    MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i))
        (∏ i, MvPolynomial.X i : MvPolynomial ι k)
      = AddMonoidAlgebra.single (∑ i, b i) 1 := by
  rw [map_prod]
  simp only [MvPolynomial.aeval_X, AddMonoidAlgebra.of'_apply]
  exact prod_single_aux Finset.univ b

private lemma isUnit_single_aux {k M : Type*} [CommRing k] [AddCommGroup M] (m : M) :
    IsUnit (AddMonoidAlgebra.single m (1 : k)) := by
  refine isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-m) 1, ?_⟩
  rw [AddMonoidAlgebra.single_mul_single]
  simp [AddMonoidAlgebra.one_def]

private lemma surj_aux_aux {k M ι : Type*} [CommRing k] [AddCommGroup M] [Fintype ι]
    (b : Module.Basis ι ℤ M) (z : AddMonoidAlgebra k M) :
    ∃ (n : ℕ) (p : MvPolynomial ι k),
      z * (AddMonoidAlgebra.single (∑ i, b i) (1 : k)) ^ n
        = MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) p := by
  classical
  have hs := aeval_prod_X_aux (k := k) b
  induction z using AddMonoidAlgebra.induction_on with
  | add z w hz hw =>
    obtain ⟨n, p, hp⟩ := hz
    obtain ⟨n', p', hp'⟩ := hw
    refine ⟨n + n', p * (∏ i, MvPolynomial.X i) ^ n' + p' * (∏ i, MvPolynomial.X i) ^ n, ?_⟩
    simp only [map_add, map_mul, map_pow, hs, ← hp, ← hp']
    ring
  | smul r z hz =>
    obtain ⟨n, p, hp⟩ := hz
    refine ⟨n, MvPolynomial.C r * p, ?_⟩
    rw [map_mul, MvPolynomial.aeval_C, ← hp, smul_mul_assoc, Algebra.smul_def]
  | of m =>
    obtain ⟨n, d, hd⟩ := exists_expMapAux b m
    refine ⟨n, MvPolynomial.monomial d 1, ?_⟩
    rw [aeval_monomial_eq_aux, hd, AddMonoidAlgebra.single_pow]
    simp [AddMonoidAlgebra.single_mul_single]

/-- The group algebra of a free abelian group of finite rank is smooth over any base ring: it is
the localization of a polynomial ring at the product of the variables. -/
private theorem algebraSmooth_addMonoidAlgebra_of_free {k : Type*} [CommRing k] {M : Type*}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Algebra.Smooth k (AddMonoidAlgebra k M) := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  letI : Algebra (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) (AddMonoidAlgebra k M) :=
    (MvPolynomial.aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).toRingHom.toAlgebra
  have halg : ∀ p : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k,
      algebraMap (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) (AddMonoidAlgebra k M) p
      = MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) p := fun p => rfl
  haveI hloc : IsLocalization.Away
      (∏ i, MvPolynomial.X i : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      rw [halg, map_pow, aeval_prod_X_aux]
      exact (isUnit_single_aux _).pow n
    · intro z
      obtain ⟨n, p, hp⟩ := surj_aux_aux b z
      refine ⟨(p, ⟨(∏ i, MvPolynomial.X i) ^ n, n, rfl⟩), ?_⟩
      simp only [halg, map_pow, aeval_prod_X_aux]
      exact hp
    · intro x y h
      exact ⟨1, by rw [aeval_injective_aux b h]⟩
  haveI : IsScalarTower k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) := IsScalarTower.of_algebraMap_eq (fun r => by
    simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.Smooth (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) :=
    Algebra.Smooth.of_isLocalization_Away
      (∏ i, MvPolynomial.X i : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
  exact Algebra.Smooth.comp k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) _

end LaurentSmooth

section SmoothInclusion

/-- If `P'` is the direct sum of a submonoid `Po` and a free finitely generated group `T` of an
abelian group `V`, then `k[Po] → k[P']` is smooth: `k[P'] = k[Po] ⊗ k[T]` is the base change of
the smooth `k`-algebra `k[T]`. -/
private theorem smooth_mapDomainRingHom_inclusion {k : Type u} [CommRing k] {V : Type u}
    [AddCommGroup V] (Po P' : AddSubmonoid V) (T : AddSubgroup V) (hPoP' : Po ≤ P')
    (hTP' : ∀ t ∈ T, t ∈ P')
    (hbij : Set.BijOn (fun x : V × V ↦ x.1 + x.2) ((Po : Set V) ×ˢ (T : Set V)) (P' : Set V))
    [Module.Free ℤ T] [Module.Finite ℤ T] :
    (AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hPoP')).Smooth := by
  classical
  let jT : T →+ P' := T.subtype.codRestrict P' fun x => hTP' x x.2
  let g : (Po × T) →+ P' := (AddSubmonoid.inclusion hPoP').coprod jT
  have hgval : ∀ x : Po × T, ((g x : P') : V) = (x.1 : V) + (x.2 : V) := fun x => rfl
  have hg : Function.Bijective g := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h1 : (x.1 : V) + (x.2 : V) = (y.1 : V) + (y.2 : V) := by
        rw [← hgval, ← hgval, hxy]
      have h2 := hbij.injOn (show ((x.1 : V), (x.2 : V)) ∈ _ from ⟨x.1.2, x.2.2⟩)
        (show ((y.1 : V), (y.2 : V)) ∈ _ from ⟨y.1.2, y.2.2⟩) h1
      have h3 : (x.1 : V) = y.1 := congrArg Prod.fst h2
      have h4 : (x.2 : V) = y.2 := congrArg Prod.snd h2
      exact Prod.ext (Subtype.ext h3) (Subtype.ext h4)
    · obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hbij.surjOn y.2
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext (by rw [hgval]; exact hab)⟩
  let e : (Po × T) ≃+ P' := AddEquiv.ofBijective g hg
  let l : AddMonoidAlgebra k Po ⊗[k] AddMonoidAlgebra k T ≃ₗ[k] AddMonoidAlgebra k P' :=
    (AddMonoidAlgebra.tensorEquiv k).trans (AddMonoidAlgebra.domCongr k k e).toLinearEquiv
  let L : AddMonoidAlgebra k Po ⊗[k] AddMonoidAlgebra k T →ₐ[k] AddMonoidAlgebra k P' :=
    Algebra.TensorProduct.lift
      (AddMonoidAlgebra.mapDomainAlgHom k k (AddSubmonoid.inclusion hPoP'))
      (AddMonoidAlgebra.mapDomainAlgHom k k jT) (fun _ _ => Commute.all _ _)
  have hLl : L.toLinearMap = l.toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add a a' ha ha' => simp only [TensorProduct.add_tmul, map_add, ha, ha']
    | single m r =>
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add b b' hb hb' => simp only [TensorProduct.tmul_add, map_add, hb, hb']
      | single n s =>
        simp only [LinearMap.coe_coe, AlgHom.toLinearMap_apply, L, Algebra.TensorProduct.lift_tmul,
          AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
          AddMonoidAlgebra.single_mul_single, LinearMap.coe_coe, LinearEquiv.coe_coe, l,
          LinearEquiv.trans_apply, AddMonoidAlgebra.tensorEquiv_single_tmul_single]
        exact (AddMonoidAlgebra.domCongr_single (R := k) (A := k) e (m, n) (r * s)).symm
  have hLbij : Function.Bijective L := by
    have h : ⇑L = ⇑l := congrArg DFunLike.coe hLl
    rw [h]
    exact l.bijective
  let Ee := AlgEquiv.ofBijective L hLbij
  haveI : Algebra.Smooth k (AddMonoidAlgebra k T) := algebraSmooth_addMonoidAlgebra_of_free
  haveI : Algebra.Smooth (AddMonoidAlgebra k Po)
      (AddMonoidAlgebra k Po ⊗[k] AddMonoidAlgebra k T) :=
    Algebra.Smooth.baseChange k (AddMonoidAlgebra k T) (AddMonoidAlgebra k Po)
  have h1 : (algebraMap (AddMonoidAlgebra k Po)
      (AddMonoidAlgebra k Po ⊗[k] AddMonoidAlgebra k T)).Smooth :=
    RingHom.smooth_algebraMap.2 inferInstance
  have h2 := RingHom.Smooth.respectsIso.1 _ Ee.toRingEquiv h1
  have heq : AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hPoP') =
      Ee.toRingEquiv.toRingHom.comp (algebraMap (AddMonoidAlgebra k Po)
        (AddMonoidAlgebra k Po ⊗[k] AddMonoidAlgebra k T)) := by
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    show _ = L (x ⊗ₜ[k] 1)
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl
  rw [heq]
  exact h2

end SmoothInclusion

section Roots

/-- `(1/N)Θ` is a free abelian group of finite rank when `Θ` consists of units of a toric monoid
and `N ≠ 0`. -/
private lemma finite_and_free_comap_nsmul {P : Type u} [AddCommMonoid P] [IsToricAddMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P))
    (hΘ : ∀ x ∈ Θ, ∃ w : AddUnits P,
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (w : P) = x)
    {N : ℕ} (hN : N ≠ 0) :
    Module.Finite ℤ ↥(Θ.comap (nsmulAddMonoidHom N)) ∧
      Module.Free ℤ ↥(Θ.comap (nsmulAddMonoidHom N)) := by
  let Θ' := Θ.comap (nsmulAddMonoidHom N)
  let ιG : Algebra.GrothendieckAddGroup P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
    (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom
  let Θ₀ : AddSubgroup (Algebra.GrothendieckAddGroup P) := Θ.comap ιG
  haveI : Module.Finite ℤ ↥Θ₀ :=
    Module.Finite.of_injective (Θ₀.subtype.toIntLinearMap) Subtype.val_injective
  let m₀ : ↥Θ₀ →+ ↥Θ := (ιG.comp Θ₀.subtype).codRestrict Θ fun x => x.2
  haveI : Module.Finite ℤ ↥Θ := by
    refine Module.Finite.of_surjective m₀.toIntLinearMap ?_
    intro y
    obtain ⟨w, hw⟩ := hΘ y y.2
    exact ⟨⟨Algebra.GrothendieckAddGroup.of (w : P), by
      show ιG _ ∈ Θ
      have h1 : ιG (Algebra.GrothendieckAddGroup.of (w : P)) = (y : ℚ ⊗[ℤ] _) := hw
      rw [h1]
      exact y.2⟩, Subtype.ext hw⟩
  let m : ↥Θ' →+ ↥Θ := (nsmulAddMonoidHom N : _ →+ _).comp Θ'.subtype |>.codRestrict Θ
    fun b => b.2
  haveI : Module.Finite ℤ ↥Θ' := by
    refine Module.Finite.of_injective m.toIntLinearMap ?_
    intro b b' hbb
    have h1 : N • (b : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) =
        N • (b' : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := congrArg Subtype.val hbb
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h1
    exact Subtype.ext (smul_right_injective _ (Nat.cast_ne_zero.2 hN) h1)
  haveI : Module.IsTorsionFree ℤ ↥Θ' := ⟨fun r hr => by
    have hr0 : r ≠ 0 := (isRegular_iff_ne_zero.1 hr)
    intro a b h
    have h1 : r • (a : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) =
        r • (b : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := congrArg Subtype.val h
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h1
    exact Subtype.ext (smul_right_injective _ (Int.cast_ne_zero.2 hr0) h1)⟩
  exact ⟨inferInstance, Module.free_of_finite_type_torsion_free'⟩

end Roots

section Torus

private lemma exists_add_eq_nsmul_sum_aux {Q ι : Type*} [AddCommMonoid Q] [Fintype ι] (g : ι → Q)
    (hg : AddSubmonoid.closure (Set.range g) = ⊤) (c : Q) :
    ∃ (n : ℕ) (c' : Q), c + c' = n • ∑ i, g i := by
  classical
  have hc : c ∈ AddSubmonoid.closure (Set.range g) := by rw [hg]; trivial
  induction hc using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, ∑ j ∈ Finset.univ.erase i, g j, by
      rw [one_nsmul, Finset.add_sum_erase _ _ (Finset.mem_univ i)]⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha⟩ := hx
    obtain ⟨m, b, hb⟩ := hy
    exact ⟨n + m, a + b, by rw [add_nsmul, ← ha, ← hb]; abel⟩

/-- A finitely generated monoid has a finite generating family indexed by a `Fintype`. -/
private lemma exists_fintype_closure_range_eq_top (Q : Type u) [AddCommMonoid Q]
    [AddMonoid.FG Q] :
    ∃ (S : Type u) (_ : Fintype S) (g : S → Q), AddSubmonoid.closure (Set.range g) = ⊤ := by
  classical
  obtain ⟨S, hS, hfin⟩ :=
    (AddSubmonoid.fg_iff _).1 (AddMonoid.fg_def.1 (inferInstance : AddMonoid.FG Q))
  haveI : Fintype S := hfin.fintype
  refine ⟨S, inferInstance, fun i => (i : Q), ?_⟩
  rw [show Set.range (fun i : S => (i : Q)) = S by ext x; simp]
  exact hS

/-- A point of `Spec k[Q]` lies in the torus `Spec k[Qᵍᵖ]` exactly when no monomial `χ^q` vanishes
at it, for a finitely generated monoid `Q`. -/
private lemma mem_range_torus_iff {k : Type u} [CommRing k] {Q : Type u} [AddCommMonoid Q]
    [AddMonoid.FG Q] (z : Spec (.of (AddMonoidAlgebra k Q))) :
    z ∈ Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base ↔
      ∀ q : Q, AddMonoidAlgebra.of' k Q q ∉ z.asIdeal := by
  classical
  obtain ⟨S, _, g, hg⟩ := exists_fintype_closure_range_eq_top Q
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k g hg
  rw [hrange]
  refine Iff.trans (b := AddMonoidAlgebra.of' k Q (∑ i : S, g i) ∉ z.asIdeal) Iff.rfl ?_
  refine ⟨fun h q hq => h ?_, fun h => h _⟩
  obtain ⟨n, c', hn⟩ := exists_add_eq_nsmul_sum_aux g hg q
  have h1 : AddMonoidAlgebra.of' k Q q * AddMonoidAlgebra.of' k Q c' =
      (AddMonoidAlgebra.of' k Q (∑ i : S, g i)) ^ n := by
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow, hn]
    simp
  exact z.isPrime.mem_of_pow_mem n (h1 ▸ z.asIdeal.mul_mem_right _ hq)

/-- The torus of a finitely generated monoid is open in `Spec k[Q]`. -/
private lemma isOpen_range_torus {k : Type u} [CommRing k] {Q : Type u} [AddCommMonoid Q]
    [AddMonoid.FG Q] :
    IsOpen (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base) := by
  obtain ⟨S, _, g, hg⟩ := exists_fintype_closure_range_eq_top Q
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k g hg
  rw [hrange]
  exact (PrimeSpectrum.basicOpen _).isOpen

/-- The preimage of the torus of `Spec k[Q]` under the morphism induced by `g : Q → M`. -/
private lemma mem_preimage_range_torus_iff {k : Type u} [CommRing k] {Q M : Type u}
    [AddCommMonoid Q] [AddCommMonoid M] [AddMonoid.FG Q] (g : Q →+ M)
    (z : Spec (.of (AddMonoidAlgebra k M))) :
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g))).base z ∈
      Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base ↔
      ∀ q : Q, AddMonoidAlgebra.of' k M (g q) ∉ z.asIdeal := by
  rw [mem_range_torus_iff]
  refine forall_congr' fun q => not_congr ?_
  show AddMonoidAlgebra.mapDomainRingHom k g (AddMonoidAlgebra.of' k Q q) ∈ z.asIdeal ↔ _
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]

/-- A monomial `χ^t` with `t` in a subgroup `T ⊆ P'` is a unit of `k[P']`. -/
private lemma isUnit_of'_of_mem {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V]
    (P' : AddSubmonoid V) (T : AddSubgroup V) (hT : ∀ t ∈ T, t ∈ P') (t : P')
    (ht : (t : V) ∈ T) : IsUnit (AddMonoidAlgebra.of' k P' t) := by
  refine isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.of' k P' ⟨-(t : V), hT _ (T.neg_mem ht)⟩, ?_⟩
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single,
    mul_one]
  have : t + (⟨-(t : V), hT _ (T.neg_mem ht)⟩ : P') = 0 := Subtype.ext (by simp)
  rw [this]
  rfl

/-- If every element of `P'` is `j p + t` with `t ∈ T`, then a prime ideal of `k[P']` contains no
monomial `χ^{j p}` exactly when it contains no monomial at all. -/
private lemma forall_of'_notMem_iff {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V]
    (P' : AddSubmonoid V) (T : AddSubgroup V) (hT : ∀ t ∈ T, t ∈ P') {R : Type*} (j : R → P')
    (hj : ∀ x : P', ∃ r : R, ∃ t : P', (t : V) ∈ T ∧ x = j r + t)
    (I : Ideal (AddMonoidAlgebra k P')) :
    (∀ r : R, AddMonoidAlgebra.of' k P' (j r) ∉ I) ↔ ∀ x : P', AddMonoidAlgebra.of' k P' x ∉ I := by
  refine ⟨fun h x hx => ?_, fun h r => h _⟩
  obtain ⟨r, t, ht, rfl⟩ := hj x
  refine h r ?_
  have hu := isUnit_of'_of_mem (k := k) P' T hT t ht
  have hmul : AddMonoidAlgebra.of' k P' (j r + t) =
      AddMonoidAlgebra.of' k P' (j r) * AddMonoidAlgebra.of' k P' t := by
    simp only [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single, mul_one]
  rw [hmul] at hx
  exact (Ideal.mul_unit_mem_iff_mem I hu).1 hx

end Torus

/-- **The boundary of the root cover.** Let `P` be a toric monoid, `Θ` a subgroup of `Pᵍᵖ ⊗ ℚ`
contained in the image of the units of `P`, `N` a natural number invertible in `k`,
`T = (1/N)Θ = {t : N • t ∈ Θ}` and `P' = P + T ⊆ Pᵍᵖ ⊗ ℚ`. Let `P° ⊆ Pᵍᵖ ⊗ ℚ` be a toric
submonoid such that `(p, t) ↦ p + t` is a bijection `P° × T → P'`. Then the scheme-theoretic
preimages of the toric boundaries `∂𝔸_P` and `∂𝔸_{P°}` under the morphisms
`ρ : Spec k[P'] ⟶ Spec k[P]` and `σ : Spec k[P'] ⟶ Spec k[P°]` induced by `P ⊆ P'` and
`P° ⊆ P'` coincide. -/
@[mmp "lem_tzn1_qt_drop_units_boundary"]
public theorem IsToricAddMonoid.comap_monoidToricBoundary_eq_of_bijOn
    (k : Type u) [CommRing k] {P : Type u} [AddCommMonoid P] [IsToricAddMonoid P]
    (Θ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P))
    (hΘ : ∀ x ∈ Θ, ∃ w : AddUnits P,
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (w : P) = x)
    (N : ℕ) (hN : IsUnit (N : k))
    (Po : AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) [IsToricAddMonoid Po] :
    -- the map `P → Pᵍᵖ ⊗ ℚ`, `p ↦ 1 ⊗ p`
    let ι : P →+ ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P :=
      (TensorProduct.mk ℤ ℚ (Algebra.GrothendieckAddGroup P) 1).toAddMonoidHom.comp
        Algebra.GrothendieckAddGroup.of
    -- `T = (1/N)Θ = {t | N • t ∈ Θ}`
    let T : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
      Θ.comap (nsmulAddMonoidHom N)
    -- the monoid `P' = P + (1/N)Θ`
    let P' : AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
      AddMonoidHom.mrange ι ⊔ T.toAddSubmonoid
    -- `(p, t) ↦ p + t` is a bijection `P° × (1/N)Θ → P'`
    Set.BijOn (fun x : (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ×
        (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ↦ x.1 + x.2)
      ((Po : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) ×ˢ
        (T : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)))
      (P' : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) →
    ∀ hPoP' : Po ≤ P',
    -- `ρ : Spec k[P'] ⟶ 𝔸_P` and `σ : Spec k[P'] ⟶ 𝔸_{P°}`
    let ρ : Spec (.of (AddMonoidAlgebra k P')) ⟶ Spec (.of (AddMonoidAlgebra k P)) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (ι.codRestrict P' fun p ↦
          AddSubmonoid.mem_sup_left (AddMonoidHom.mem_mrange.2 ⟨p, rfl⟩))))
    let σ : Spec (.of (AddMonoidAlgebra k P')) ⟶ Spec (.of (AddMonoidAlgebra k Po)) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (AddSubmonoid.inclusion hPoP')))
    (monoidToricBoundary k P).comap ρ = (monoidToricBoundary k Po).comap σ := by
  intro ι T P' hbij hPoP' ρ σ
  have hTP' : ∀ t ∈ T, t ∈ P' := fun t ht => AddSubmonoid.mem_sup_right ht
  let jP : P →+ P' := ι.codRestrict P' fun p ↦
    AddSubmonoid.mem_sup_left (AddMonoidHom.mem_mrange.2 ⟨p, rfl⟩)
  let jPo : Po →+ P' := AddSubmonoid.inclusion hPoP'
  haveI hρ : Etale ρ := etale_spec_map_mapDomainRingHom_sup_comap_nsmul k Θ hΘ N hN
  haveI hσ : Smooth σ := by
    change Smooth (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k jPo)))
    rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
    by_cases hk : Subsingleton k
    · haveI := hk
      haveI : Subsingleton (AddMonoidAlgebra k P') := Module.subsingleton k _
      haveI : Subsingleton (AddMonoidAlgebra k Po) := Module.subsingleton k _
      exact RingHom.Smooth.of_bijective
        ⟨fun x y _ => Subsingleton.elim _ _, fun s => ⟨0, Subsingleton.elim _ _⟩⟩
    · have hN0 : N ≠ 0 := by
        rintro rfl
        rw [Nat.cast_zero] at hN
        exact hk (subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hN))
      obtain ⟨hfin, hfree⟩ := finite_and_free_comap_nsmul Θ hΘ hN0
      haveI : Module.Finite ℤ ↥T := hfin
      haveI : Module.Free ℤ ↥T := hfree
      exact smooth_mapDomainRingHom_inclusion (k := k) Po P' T hPoP' hTP' hbij
  let RP : Set (Spec (.of (AddMonoidAlgebra k P))) :=
    Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := P))))).base
  let RPo : Set (Spec (.of (AddMonoidAlgebra k Po))) :=
    Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Po))))).base
  have hRP : IsOpen RP := isOpen_range_torus
  have hRPo : IsOpen RPo := isOpen_range_torus
  have hP : ∀ x : P', ∃ p : P, ∃ t : P', (t : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ∈ T ∧
      x = jP p + t := by
    intro x
    obtain ⟨y, hy, w, hw, hyw⟩ := AddSubmonoid.mem_sup.1 x.2
    obtain ⟨p, hp⟩ := AddMonoidHom.mem_mrange.1 hy
    exact ⟨p, ⟨w, hTP' w hw⟩, hw, Subtype.ext (by rw [← hyw, ← hp]; rfl)⟩
  have hPo : ∀ x : P', ∃ r : Po, ∃ t : P', (t : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ∈ T ∧
      x = jPo r + t := by
    intro x
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hbij.surjOn x.2
    exact ⟨⟨a, ha⟩, ⟨b, hTP' b hb⟩, hb, Subtype.ext hab.symm⟩
  have hker : ∀ z : Spec (.of (AddMonoidAlgebra k P')),
      ρ.base z ∈ RP ↔ σ.base z ∈ RPo := by
    intro z
    have h1 := mem_preimage_range_torus_iff (k := k) jP z
    have h2 := mem_preimage_range_torus_iff (k := k) jPo z
    refine h1.trans (Iff.trans ?_ h2.symm)
    rw [forall_of'_notMem_iff P' T hTP' jP hP z.asIdeal,
      forall_of'_notMem_iff P' T hTP' jPo hPo z.asIdeal]
  have eP : monoidToricBoundary k P =
      Scheme.IdealSheafData.vanishingIdeal ⟨RPᶜ, hRP.isClosed_compl⟩ := by
    unfold monoidToricBoundary
    congr 1
    exact TopologicalSpace.Closeds.ext hRP.isClosed_compl.closure_eq
  have ePo : monoidToricBoundary k Po =
      Scheme.IdealSheafData.vanishingIdeal ⟨RPoᶜ, hRPo.isClosed_compl⟩ := by
    unfold monoidToricBoundary
    congr 1
    exact TopologicalSpace.Closeds.ext hRPo.isClosed_compl.closure_eq
  rw [eP, ePo,
    Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth ρ _
      ⟨ρ.base ⁻¹' RPᶜ, hRP.isClosed_compl.preimage ρ.continuous⟩ rfl,
    Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth σ _
      ⟨σ.base ⁻¹' RPoᶜ, hRPo.isClosed_compl.preimage σ.continuous⟩ rfl]
  congr 1
  refine TopologicalSpace.Closeds.ext ?_
  ext z
  exact not_congr (hker z)

end MMP
