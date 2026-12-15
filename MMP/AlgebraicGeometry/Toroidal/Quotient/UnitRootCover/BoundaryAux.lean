module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
Helpers of card `lem_tzn1_qt_drop_units_boundary`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_drop_units_boundary` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_drop_units_boundary

universe u

open AlgebraicGeometry TensorProduct




section LaurentSmooth

/-- The exponent map `ℕ^ι → M`, `d ↦ ∑ i, d i • b i`, defined through the coordinates of `b`. -/
noncomputable def expMapAux {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M)
    (d : ι →₀ ℕ) : M :=
  b.repr.symm (d.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero)

lemma expMapAux_eq {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M)
    (d : ι →₀ ℕ) : expMapAux b d = ∑ i ∈ d.support, d i • b i := by
  unfold expMapAux
  rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (by simp)]
  simp [Finsupp.sum]

lemma expMapAux_injective {M ι : Type*} [AddCommGroup M] (b : Module.Basis ι ℤ M) :
    Function.Injective (expMapAux b) := by
  intro d d' h
  have := b.repr.symm.injective h
  ext i
  have := congrArg (fun v => v i) this
  simpa using this

lemma exists_expMapAux {M ι : Type*} [AddCommGroup M] [Fintype ι] (b : Module.Basis ι ℤ M)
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

lemma prod_single_aux {k M ι : Type*} [CommRing k] [AddCommMonoid M] (s : Finset ι)
    (g : ι → M) :
    ∏ i ∈ s, (AddMonoidAlgebra.single (g i) (1 : k))
      = AddMonoidAlgebra.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, AddMonoidAlgebra.single_mul_single]
    simp

lemma aeval_monomial_eq_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (d : ι →₀ ℕ) (c : k) :
    MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i))
        (MvPolynomial.monomial d c)
      = AddMonoidAlgebra.single (expMapAux b d) c := by
  rw [MvPolynomial.aeval_monomial, expMapAux_eq]
  simp only [Finsupp.prod, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_pow, one_pow]
  rw [prod_single_aux d.support (fun i => d i • b i)]
  rw [AddMonoidAlgebra.coe_algebraMap]
  simp [AddMonoidAlgebra.single_mul_single]

lemma aeval_eq_mapDomain_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) (p : MvPolynomial ι k) :
    MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i)) p
      = AddMonoidAlgebra.mapDomain (expMapAux b) p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    have : (MvPolynomial.monomial d c : MvPolynomial ι k) = AddMonoidAlgebra.single d c := rfl
    rw [aeval_monomial_eq_aux, this]
    simp
  | add p q hp hq => rw [map_add, hp, hq, ← AddMonoidAlgebra.mapDomain_add]

lemma aeval_injective_aux {k M ι : Type*} [CommRing k] [AddCommGroup M]
    (b : Module.Basis ι ℤ M) :
    Function.Injective (MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i))) := by
  intro p q h
  rw [aeval_eq_mapDomain_aux, aeval_eq_mapDomain_aux] at h
  exact AddMonoidAlgebra.mapDomain_injective (expMapAux_injective b) h

lemma aeval_prod_X_aux {k M ι : Type*} [CommRing k] [AddCommGroup M] [Fintype ι]
    (b : Module.Basis ι ℤ M) :
    MvPolynomial.aeval (R := k) (fun i ↦ AddMonoidAlgebra.of' k M (b i))
        (∏ i, MvPolynomial.X i : MvPolynomial ι k)
      = AddMonoidAlgebra.single (∑ i, b i) 1 := by
  rw [map_prod]
  simp only [MvPolynomial.aeval_X, AddMonoidAlgebra.of'_apply]
  exact prod_single_aux Finset.univ b

lemma isUnit_single_aux {k M : Type*} [CommRing k] [AddCommGroup M] (m : M) :
    IsUnit (AddMonoidAlgebra.single m (1 : k)) := by
  refine isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (-m) 1, ?_⟩
  rw [AddMonoidAlgebra.single_mul_single]
  simp [AddMonoidAlgebra.one_def]

lemma surj_aux_aux {k M ι : Type*} [CommRing k] [AddCommGroup M] [Fintype ι]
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
theorem algebraSmooth_addMonoidAlgebra_of_free {k : Type*} [CommRing k] {M : Type*}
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
theorem smooth_mapDomainRingHom_inclusion {k : Type u} [CommRing k] {V : Type u}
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


end Roots

section Torus

lemma exists_add_eq_nsmul_sum_aux {Q ι : Type*} [AddCommMonoid Q] [Fintype ι] (g : ι → Q)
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




/-- A monomial `χ^t` with `t` in a subgroup `T ⊆ P'` is a unit of `k[P']`. -/
lemma isUnit_of'_of_mem {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V]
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
lemma forall_of'_notMem_iff {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V]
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

end Helpers_lem_tzn1_qt_drop_units_boundary
