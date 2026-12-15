module
public import MMP.Formalized.def_tzn1_qt_pushout_monoid
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Monoid algebras of pushouts of commutative monoids

Let `a : R →+ P` and `c : R →+ Q` be homomorphisms of commutative monoids, and let `k` be a
commutative semiring. Make `k[P]` and `k[Q]` algebras over `k[R]` through `χ^r ↦ χ^{a r}` and
`χ^r ↦ χ^{c r}`. Then `χ^p ⊗ χ^q ↦ χ^{[p, q]}` is a well-defined isomorphism of `k`-algebras
`k[P] ⊗_{k[R]} k[Q] ≃ k[P ⊕_R Q]`.

## Main results

* `AddCommMonoid.Pushout.exists_addMonoidAlgebra_tensorProduct_algEquiv`: the monoid algebra of
  the pushout `P ⊕_R Q` is the tensor product `k[P] ⊗_{k[R]} k[Q]`.

## Implementation notes

* [J. Włodarczyk, *Cobordant blow-ups*] works over `ℂ`; the statement is made over an arbitrary
  commutative semiring `k`.
* The `k[R]`-algebra structures on `k[P]` and `k[Q]` are arguments, pinned down by the condition
  that `algebraMap` sends `single r 1` to `single (a r) 1` (resp. `single (c r) 1`) together with
  the scalar towers `k → k[R] → k[P]` and `k → k[R] → k[Q]`; these determine the structures as
  the ones induced by `AddMonoidAlgebra.mapDomainAlgHom`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open TensorProduct

namespace MMP

private lemma algHom_ext_single' {k M B : Type*} [CommSemiring k] [AddMonoid M] [Semiring B]
    [Algebra k B] {φ ψ : AddMonoidAlgebra k M →ₐ[k] B}
    (h : ∀ m, φ (AddMonoidAlgebra.single m 1) = ψ (AddMonoidAlgebra.single m 1)) : φ = ψ := by
  refine AddMonoidAlgebra.algHom_ext h ?_
  refine AlgHom.ext fun x => ?_
  have e : (AddMonoidAlgebra.single 0 x : AddMonoidAlgebra k M) =
      x • AddMonoidAlgebra.single 0 1 := by
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp only [AlgHom.comp_apply, AddMonoidAlgebra.singleZeroAlgHom_apply, e, map_smul, h]

private lemma pushout_mk_rel {R P Q : Type*} [AddCommMonoid R] [AddCommMonoid P]
    [AddCommMonoid Q] (a : R →+ P) (c : R →+ Q) (r : R) (p : P) (q : Q) :
    (((a r + p, q) : P × Q) : AddCommMonoid.Pushout a c) =
      (((p, c r + q) : P × Q) : AddCommMonoid.Pushout a c) := by
  rw [AddCon.eq]
  exact AddConGen.Rel.of _ _ ⟨r, p, q, rfl, rfl⟩

private lemma pushout_mk_add {R P Q : Type*} [AddCommMonoid R] [AddCommMonoid P]
    [AddCommMonoid Q] (a : R →+ P) (c : R →+ Q) (p p' : P) (q q' : Q) :
    (((p + p', q + q') : P × Q) : AddCommMonoid.Pushout a c) =
      (((p, q) : P × Q) : AddCommMonoid.Pushout a c) +
        (((p', q') : P × Q) : AddCommMonoid.Pushout a c) := rfl

private lemma algebraMap_eq_mapDomainAlgHom {k R P : Type*} [CommSemiring k] [AddCommMonoid R]
    [AddCommMonoid P] (a : R →+ P)
    [Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)]
    [IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)]
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (s : AddMonoidAlgebra k R) :
    algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P) s =
      AddMonoidAlgebra.mapDomainAlgHom k k a s := by
  have : (IsScalarTower.toAlgHom k (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)) =
      AddMonoidAlgebra.mapDomainAlgHom k k a := by
    refine algHom_ext_single' fun r => ?_
    simpa [AddMonoidAlgebra.mapDomainAlgHom, AddMonoidAlgebra.mapDomain_single] using ha r
  exact DFunLike.congr_fun this s

section inv

variable {k R P Q : Type*} [CommSemiring k] [AddCommMonoid R] [AddCommMonoid P]
    [AddCommMonoid Q] (a : R →+ P) (c : R →+ Q)
    [Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)]
    [Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)]

private lemma single_add_tmul_eq
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (hc : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (c r) 1) (r : R) (p : P) (q : Q) :
    (AddMonoidAlgebra.single (a r + p) 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single q 1 : AddMonoidAlgebra k Q) =
      (AddMonoidAlgebra.single p 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single (c r + q) 1 : AddMonoidAlgebra k Q) := by
  have h1 : (AddMonoidAlgebra.single (a r + p) 1 : AddMonoidAlgebra k P) =
      (AddMonoidAlgebra.single r 1 : AddMonoidAlgebra k R) •
        (AddMonoidAlgebra.single p 1 : AddMonoidAlgebra k P) := by
    rw [Algebra.smul_def, ha, AddMonoidAlgebra.single_mul_single, one_mul]
  have h2 : (AddMonoidAlgebra.single (c r + q) 1 : AddMonoidAlgebra k Q) =
      (AddMonoidAlgebra.single r 1 : AddMonoidAlgebra k R) •
        (AddMonoidAlgebra.single q 1 : AddMonoidAlgebra k Q) := by
    rw [Algebra.smul_def, hc, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [h1, h2, TensorProduct.smul_tmul]

/-- The additive map `(p, q) ↦ χ^p ⊗ χ^q` on `P × Q`, with values in the additive version of the
tensor product. -/
private noncomputable def tmulAddHom :
    P × Q →+ Additive (AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R] AddMonoidAlgebra k Q) where
  toFun x := Additive.ofMul
    ((AddMonoidAlgebra.single x.1 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
      (AddMonoidAlgebra.single x.2 1 : AddMonoidAlgebra k Q))
  map_zero' := by
    show Additive.ofMul _ = Additive.ofMul 1
    congr 1
  map_add' x y := by
    show Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    change (AddMonoidAlgebra.single (x + y).1 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single (x + y).2 1 : AddMonoidAlgebra k Q) =
      ((AddMonoidAlgebra.single x.1 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single x.2 1 : AddMonoidAlgebra k Q)) *
      ((AddMonoidAlgebra.single y.1 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single y.2 1 : AddMonoidAlgebra k Q))
    rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, mul_one]
    rfl

variable [IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)]
    [IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)]

/-- The `k`-algebra map `k[P ⊕_R Q] → k[P] ⊗_{k[R]} k[Q]` sending `χ^{[p, q]}` to `χ^p ⊗ χ^q`. -/
private noncomputable def invHom
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (hc : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (c r) 1) :
    AddMonoidAlgebra k (AddCommMonoid.Pushout a c) →ₐ[k]
      AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R] AddMonoidAlgebra k Q :=
  AddMonoidAlgebra.lift k _ _ (AddMonoidHom.toMultiplicativeLeft
    (AddCon.lift _ (tmulAddHom (k := k) (R := R) (P := P) (Q := Q)) (by
      refine AddCon.addConGen_le.2 ?_
      rintro x y ⟨r, p, q, rfl, rfl⟩
      show Additive.ofMul _ = Additive.ofMul _
      congr 1
      exact single_add_tmul_eq a c ha hc r p q)))

private lemma invHom_single
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (hc : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (c r) 1) (p : P) (q : Q) :
    invHom a c ha hc (AddMonoidAlgebra.single (((p, q) : P × Q) : AddCommMonoid.Pushout a c) 1) =
      (AddMonoidAlgebra.single p 1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R]
        (AddMonoidAlgebra.single q 1 : AddMonoidAlgebra k Q) := by
  simp only [invHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The inclusion `P → P ⊕_R Q`, `p ↦ [p, 0]`. -/
private def inclP : P →+ AddCommMonoid.Pushout a c :=
  (AddCon.mk' _).comp (AddMonoidHom.inl P Q)

/-- The inclusion `Q → P ⊕_R Q`, `q ↦ [0, q]`. -/
private def inclQ : Q →+ AddCommMonoid.Pushout a c :=
  (AddCon.mk' _).comp (AddMonoidHom.inr P Q)

private lemma inclP_add_inclQ (p : P) (q : Q) :
    inclP a c p + inclQ a c q = (((p, q) : P × Q) : AddCommMonoid.Pushout a c) := by
  show (((p, 0) : P × Q) : AddCommMonoid.Pushout a c) +
    (((0, q) : P × Q) : AddCommMonoid.Pushout a c) = _
  rw [← pushout_mk_add]
  simp

private lemma inclP_comp_eq : (inclP a c).comp a = (inclQ a c).comp c := by
  ext r
  have := pushout_mk_rel a c r 0 0
  simpa [inclP, inclQ] using this

private lemma exists_fwd
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (hc : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (c r) 1) :
    ∃ Φ : AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R] AddMonoidAlgebra k Q →ₐ[k]
        AddMonoidAlgebra k (AddCommMonoid.Pushout a c),
      ∀ x y, Φ (x ⊗ₜ y) = AddMonoidAlgebra.mapDomainAlgHom k k (inclP a c) x *
        AddMonoidAlgebra.mapDomainAlgHom k k (inclQ a c) y := by
  letI : Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k (AddCommMonoid.Pushout a c)) :=
    (AddMonoidAlgebra.mapDomainAlgHom k k ((inclP a c).comp a)).toRingHom.toAlgebra
  haveI : IsScalarTower k (AddMonoidAlgebra k R)
      (AddMonoidAlgebra k (AddCommMonoid.Pushout a c)) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      ((AddMonoidAlgebra.mapDomainAlgHom k k ((inclP a c).comp a)).commutes x).symm
  let f : AddMonoidAlgebra k P →ₐ[AddMonoidAlgebra k R]
      AddMonoidAlgebra k (AddCommMonoid.Pushout a c) :=
    { (AddMonoidAlgebra.mapDomainAlgHom k k (inclP a c)).toRingHom with
      commutes' := fun s => by
        change AddMonoidAlgebra.mapDomainAlgHom k k (inclP a c)
          (algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P) s) =
            AddMonoidAlgebra.mapDomainAlgHom k k ((inclP a c).comp a) s
        rw [algebraMap_eq_mapDomainAlgHom a ha, AddMonoidAlgebra.mapDomainAlgHom_comp]
        rfl }
  let g : AddMonoidAlgebra k Q →ₐ[AddMonoidAlgebra k R]
      AddMonoidAlgebra k (AddCommMonoid.Pushout a c) :=
    { (AddMonoidAlgebra.mapDomainAlgHom k k (inclQ a c)).toRingHom with
      commutes' := fun s => by
        change AddMonoidAlgebra.mapDomainAlgHom k k (inclQ a c)
          (algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q) s) =
            AddMonoidAlgebra.mapDomainAlgHom k k ((inclP a c).comp a) s
        rw [algebraMap_eq_mapDomainAlgHom c hc, inclP_comp_eq,
          AddMonoidAlgebra.mapDomainAlgHom_comp]
        rfl }
  exact ⟨(Algebra.TensorProduct.productLeftAlgHom f g).restrictScalars k, fun x y => rfl⟩

private lemma fwd_single (p : P) (q : Q)
    (Φ : AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R] AddMonoidAlgebra k Q →ₐ[k]
        AddMonoidAlgebra k (AddCommMonoid.Pushout a c))
    (hΦ : ∀ x y, Φ (x ⊗ₜ y) = AddMonoidAlgebra.mapDomainAlgHom k k (inclP a c) x *
        AddMonoidAlgebra.mapDomainAlgHom k k (inclQ a c) y) :
    Φ (AddMonoidAlgebra.single p 1 ⊗ₜ AddMonoidAlgebra.single q 1) =
      AddMonoidAlgebra.single (((p, q) : P × Q) : AddCommMonoid.Pushout a c) 1 := by
  rw [hΦ]
  simp only [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.single_mul_single, mul_one, inclP_add_inclQ]

private lemma invHom_mapDomain_inclP
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (hc : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (c r) 1)
    (x : AddMonoidAlgebra k P) :
    invHom a c ha hc (AddMonoidAlgebra.mapDomainAlgHom k k (inclP a c) x) =
      x ⊗ₜ[AddMonoidAlgebra k R] (1 : AddMonoidAlgebra k Q) := by
  have : (invHom a c ha hc).comp (AddMonoidAlgebra.mapDomainAlgHom k k (inclP a c)) =
      (Algebra.TensorProduct.includeLeft :
        AddMonoidAlgebra k P →ₐ[k] AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R]
          AddMonoidAlgebra k Q) := by
    refine algHom_ext_single' fun p => ?_
    simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, Algebra.TensorProduct.includeLeft_apply]
    exact (invHom_single a c ha hc p 0).trans (by rw [AddMonoidAlgebra.one_def])
  exact (DFunLike.congr_fun this x).trans (Algebra.TensorProduct.includeLeft_apply x)

private lemma invHom_mapDomain_inclQ
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (hc : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (c r) 1)
    (y : AddMonoidAlgebra k Q) :
    invHom a c ha hc (AddMonoidAlgebra.mapDomainAlgHom k k (inclQ a c) y) =
      (1 : AddMonoidAlgebra k P) ⊗ₜ[AddMonoidAlgebra k R] y := by
  have : (invHom a c ha hc).comp (AddMonoidAlgebra.mapDomainAlgHom k k (inclQ a c)) =
      ((Algebra.TensorProduct.includeRight :
        AddMonoidAlgebra k Q →ₐ[AddMonoidAlgebra k R] AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R]
          AddMonoidAlgebra k Q).restrictScalars k) := by
    refine algHom_ext_single' fun q => ?_
    simp only [AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
      AddMonoidAlgebra.mapDomain_single, AlgHom.coe_restrictScalars',
      Algebra.TensorProduct.includeRight_apply]
    exact (invHom_single a c ha hc 0 q).trans (by rw [AddMonoidAlgebra.one_def])
  exact (DFunLike.congr_fun this y).trans (Algebra.TensorProduct.includeRight_apply y)

end inv

/-- **Monoid algebra of a pushout.** For homomorphisms `a : R →+ P`, `c : R →+ Q` of commutative
monoids, with `k[P]`, `k[Q]` algebras over `k[R]` via `χ^r ↦ χ^{a r}`, `χ^r ↦ χ^{c r}`, there is
an isomorphism of `k`-algebras `k[P] ⊗_{k[R]} k[Q] ≃ₐ[k] k[P ⊕_R Q]` sending `χ^p ⊗ χ^q` to
`χ^{[p, q]}`. -/
@[mmp "lem_tzn1_qt_monoid_algebra_pushout"]
public theorem AddCommMonoid.Pushout.exists_addMonoidAlgebra_tensorProduct_algEquiv
    {k R P Q : Type*} [CommSemiring k] [AddCommMonoid R] [AddCommMonoid P]
    [AddCommMonoid Q] (a : R →+ P) (c : R →+ Q)
    [Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)]
    [Algebra (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)]
    [IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)]
    [IsScalarTower k (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)]
    (ha : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k P)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (a r) 1)
    (hc : ∀ r, algebraMap (AddMonoidAlgebra k R) (AddMonoidAlgebra k Q)
      (AddMonoidAlgebra.single r 1) = AddMonoidAlgebra.single (c r) 1) :
    ∃ e : AddMonoidAlgebra k P ⊗[AddMonoidAlgebra k R] AddMonoidAlgebra k Q ≃ₐ[k]
        AddMonoidAlgebra k (AddCommMonoid.Pushout a c),
      ∀ p q, e (AddMonoidAlgebra.single p 1 ⊗ₜ AddMonoidAlgebra.single q 1) =
        AddMonoidAlgebra.single (((p, q) : P × Q) : AddCommMonoid.Pushout a c) 1 := by
  obtain ⟨Φ, hΦ⟩ := exists_fwd a c ha hc
  refine ⟨AlgEquiv.ofAlgHom Φ (invHom a c ha hc) ?_ ?_, fun p q => fwd_single a c p q Φ hΦ⟩
  · refine algHom_ext_single' fun x => ?_
    refine AddCon.induction_on x fun ⟨p, q⟩ => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [invHom_single, fwd_single a c p q Φ hΦ]
  · refine AlgHom.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      rw [hΦ, map_mul, invHom_mapDomain_inclP a c ha hc, invHom_mapDomain_inclQ a c ha hc,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at hx hy ⊢
      rw [hx, hy]

end MMP
