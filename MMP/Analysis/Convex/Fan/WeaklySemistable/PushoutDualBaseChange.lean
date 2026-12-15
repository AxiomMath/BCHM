module
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutDual
public import MMP.Analysis.Convex.Fan.WeaklySemistable.PushoutLattice

/-!
# Duality for the pushout lattice

Let `p : M × N → ℤ` be a perfect pairing with `N` free of finite rank, `φ : N → ℤ^ι` a homomorphism
and `h` an `ι × κ` integer matrix, and let `M_h = (M ⊕ ℤ^κ) / {(m, -a h) : ⟨m, -⟩ = a · φ(-)}` be
the pushout lattice (`pushoutLattice`). For a commutative ring `Λ`, the pairs
`(n, c) ∈ (Λ ⊗ N) × Λ^κ` with `φ_Λ(n) = h c` (`pushoutDual` over `Λ`) are exactly the homomorphisms
`M_h → Λ`: the rule `[m, c'] ↦ ⟨m, n⟩ + ∑_l c'_l c_l` is well defined on `M_h` and gives a
`Λ`-linear bijection onto `Hom_ℤ(M_h, Λ)`.

## Main results

* `exists_linearEquiv_pushoutDual_baseChange`: the duality between the base-changed pushout dual
  and `Hom_ℤ(M_h, Λ)`.

## Implementation notes

`φ_Λ : Λ ⊗ N → Λ^ι` is `φ.baseChange Λ` followed by `TensorProduct.piScalarRight`, and `h` acts on
`Λ^κ` as the matrix `h.map Int.cast` by `*ᵥ`, so the base-changed pushout dual is `pushoutDual`
over `Λ` itself. The pairing `⟨m, n⟩` of `m ∈ M` with `n ∈ Λ ⊗ N` is
`pairingBaseChange Λ p (1 ⊗ₜ m) n`. Well-definedness and bijectivity are stated together as the
existence of a linear equivalence whose values on classes `[m, c']` are given by the formula.

The duality holds for an arbitrary commutative ring `Λ` and an arbitrary integer matrix `h`,
with no sign condition on its entries. The lattice hypotheses are that `N` is free of finite rank
and `p` is a perfect pairing; finiteness is needed, since for `N = ℤ^(ℕ)`, `M = ℤ^ℕ` and `Λ = ℝ`
the duality fails.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), arXiv:alg-geom/9707012.
-/

open Matrix TensorProduct

@[expose] public section

namespace MMP

section Aux

variable {M N ι κ : Type*} [AddCommGroup M] [AddCommGroup N]

private lemma pairing_eq_dot [Fintype ι] [DecidableEq ι] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (Λ : Type*) [CommRing Λ] (a : ι → ℤ) (m : M)
    (hm : ∀ v, p m v = a ⬝ᵥ φ v) (n : Λ ⊗[ℤ] N) :
    pairingBaseChange Λ p (1 ⊗ₜ m) n =
      (fun j => (a j : Λ)) ⬝ᵥ ((piScalarRight ℤ Λ Λ ι).toLinearMap ∘ₗ φ.baseChange Λ) n := by
  induction n using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    simp [hm, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]
  | add x y hx hy => simp only [map_add, dotProduct_add, hx, hy]

private noncomputable def dualPart (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (Λ : Type*) [CommRing Λ]
    (n : Λ ⊗[ℤ] N) : M →ₗ[ℤ] Λ where
  toFun m := pairingBaseChange Λ p (1 ⊗ₜ m) n
  map_add' m m' := by simp [TensorProduct.tmul_add]
  map_smul' z m := by simp [TensorProduct.tmul_smul]

private noncomputable def cPart [Fintype κ] (Λ : Type*) [CommRing Λ] (c : κ → Λ) :
    (κ → ℤ) →ₗ[ℤ] Λ where
  toFun c' := ∑ l, (c' l : Λ) * c l
  map_add' c' c'' := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' z c' := by simp [Finset.mul_sum, mul_assoc]

private lemma rel_value [Fintype ι] [DecidableEq ι] [Fintype κ] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) (Λ : Type*) [CommRing Λ] (a : ι → ℤ) (m : M)
    (hm : ∀ v, p m v = a ⬝ᵥ φ v) (n : Λ ⊗[ℤ] N) (c : κ → Λ) :
    dualPart p Λ n m + cPart Λ c (-(a ᵥ* h)) =
      (fun j => (a j : Λ)) ⬝ᵥ
        (((piScalarRight ℤ Λ Λ ι).toLinearMap ∘ₗ φ.baseChange Λ) n -
          h.map (Int.cast : ℤ → Λ) *ᵥ c) := by
  have := pairing_eq_dot p φ Λ a m hm n
  rw [dotProduct_sub]
  simp only [dualPart, cPart, LinearMap.coe_mk, AddHom.coe_mk]
  rw [this]
  simp [dotProduct, vecMul, mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc, sub_eq_add_neg]
  rw [Finset.sum_comm]

private lemma expand (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (Λ : Type*) [CommRing Λ] {s : Type*}
    [Fintype s] (b : Module.Basis s ℤ N) (mi : s → M) (hmi : ∀ i, p (mi i) = b.coord i)
    (n : Λ ⊗[ℤ] N) :
    n = ∑ i, pairingBaseChange Λ p (1 ⊗ₜ mi i) n ⊗ₜ b i := by
  induction n using TensorProduct.induction_on with
  | zero => simp
  | tmul r v =>
    have : ∀ i, pairingBaseChange Λ p (1 ⊗ₜ mi i) (r ⊗ₜ v) ⊗ₜ[ℤ] b i =
        r ⊗ₜ[ℤ] ((b.coord i v : ℤ) • (b i : N)) := by
      intro i
      simp [hmi, TensorProduct.tmul_smul, mul_comm]
      rw [← zsmul_eq_mul', TensorProduct.smul_tmul']
    simp only [this, ← TensorProduct.tmul_sum]
    simp only [Module.Basis.coord_apply, b.sum_repr v]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    rw [← hx, ← hy]

private lemma mem_pushoutDual_iff {R : Type*} [CommSemiring R] {N' : Type*} [AddCommMonoid N']
    [Module R N'] [Fintype κ] (φ : N' →ₗ[R] (ι → R)) (h : Matrix ι κ R) (x : N' × (κ → R)) :
    x ∈ pushoutDual φ h ↔ φ x.1 = h *ᵥ x.2 := by
  simp [LinearMap.mem_eqLocus]

variable [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The homomorphism `M_h → Λ` attached to a pair `(n, c)` with `φ_Λ n = h c`. -/
private noncomputable def pairMap (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (Λ : Type*) [CommRing Λ]
    (x : pushoutDual ((piScalarRight ℤ Λ Λ ι).toLinearMap ∘ₗ φ.baseChange Λ)
      (h.map (Int.cast : ℤ → Λ))) :
    pushoutLattice p φ h →ₗ[ℤ] Λ :=
  Submodule.liftQ _ ((dualPart p Λ x.1.1).coprod (cPart Λ x.1.2)) (by
    rw [Submodule.span_le]
    rintro y ⟨a, ha, hy⟩
    have hx := (mem_pushoutDual_iff _ _ x.1).1 x.2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coprod_apply]
    rw [hy, rel_value p φ h Λ a y.1 ha x.1.1 x.1.2, hx, sub_self, dotProduct_zero])

private lemma pairMap_mk (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (Λ : Type*) [CommRing Λ]
    (x : pushoutDual ((piScalarRight ℤ Λ Λ ι).toLinearMap ∘ₗ φ.baseChange Λ)
      (h.map (Int.cast : ℤ → Λ))) (m : M) (c' : κ → ℤ) :
    pairMap p φ h Λ x (Submodule.Quotient.mk (m, c')) =
      pairingBaseChange Λ p (1 ⊗ₜ m) x.1.1 + ∑ l, (c' l : Λ) * x.1.2 l := rfl

private lemma pairMap_ext (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (Λ : Type*) [CommRing Λ] (f g : pushoutLattice p φ h →ₗ[ℤ] Λ)
    (H : ∀ m c', f (Submodule.Quotient.mk (m, c')) = g (Submodule.Quotient.mk (m, c'))) :
    f = g := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨⟨m, c'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact H m c'

private noncomputable def pairMapLin (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (Λ : Type*) [CommRing Λ] :
    pushoutDual ((piScalarRight ℤ Λ Λ ι).toLinearMap ∘ₗ φ.baseChange Λ)
      (h.map (Int.cast : ℤ → Λ)) →ₗ[Λ] (pushoutLattice p φ h →ₗ[ℤ] Λ) where
  toFun := pairMap p φ h Λ
  map_add' x y := by
    refine pairMap_ext p φ h Λ _ _ fun m c' => ?_
    simp only [pairMap_mk, LinearMap.add_apply, Submodule.coe_add, Prod.fst_add, Prod.snd_add,
      map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    refine pairMap_ext p φ h Λ _ _ fun m c' => ?_
    simp only [pairMap_mk, RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul,
      Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [mul_add, Finset.mul_sum]
    simp only [mul_left_comm r]

private lemma eq_sum_smul_of_isPerfPair {s : Type*} [Fintype s] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] (b : Module.Basis s ℤ N) (mi : s → M) (hmi : ∀ i, p (mi i) = b.coord i)
    (m : M) : m = ∑ i, p m (b i) • mi i := by
  apply (LinearMap.IsPerfPair.bijective_left p).1
  rw [map_sum]
  simp only [map_smul, hmi]
  exact (b.sum_dual_apply_smul_coord (p m)).symm

private lemma map_prod_eq_add_sum [DecidableEq κ] (Λ : Type*) [CommRing Λ]
    (fm : (M × (κ → ℤ)) →ₗ[ℤ] Λ) (m : M) (c' : κ → ℤ) :
    fm (m, c') = fm (m, 0) + ∑ l, (c' l : Λ) * fm (0, Pi.single l 1) := by
  have hdec : (m, c') = (m, 0) + ∑ l, c' l • ((0 : M), (Pi.single l 1 : κ → ℤ)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hdec, map_add, map_sum]
  simp only [map_zsmul, zsmul_eq_mul]

private lemma map_mk_neg_vecMul (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (Λ : Type*) [CommRing Λ] (f : pushoutLattice p φ h →ₗ[ℤ] Λ)
    (a : ι → ℤ) (m : M) (hm : ∀ v, p m v = a ⬝ᵥ φ v) :
    f (Submodule.Quotient.mk (m, -(a ᵥ* h))) = 0 := by
  have h0 : (Submodule.Quotient.mk (m, -(a ᵥ* h)) : pushoutLattice p φ h) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span (show (m, -(a ᵥ* h)) ∈ {x : M × (κ → ℤ) | ∃ a : ι → ℤ,
        (∀ v, p x.1 v = a ⬝ᵥ φ v) ∧ x.2 = -(a ᵥ* h)} from ⟨a, hm, rfl⟩))
  rw [h0, map_zero]

private lemma mem_pushoutDual_of_hom [DecidableEq κ] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ) (Λ : Type*) [CommRing Λ]
    (f : pushoutLattice p φ h →ₗ[ℤ] Λ) (n : Λ ⊗[ℤ] N)
    (hn : ∀ m, pairingBaseChange Λ p (1 ⊗ₜ m) n = f (Submodule.Quotient.mk (m, 0))) :
    (n, fun l => f (Submodule.Quotient.mk (0, Pi.single l 1))) ∈
      pushoutDual ((piScalarRight ℤ Λ Λ ι).toLinearMap ∘ₗ φ.baseChange Λ)
        (h.map (Int.cast : ℤ → Λ)) := by
  have hsurj := (LinearMap.IsPerfPair.bijective_left p).2
  rw [mem_pushoutDual_iff]
  funext j
  let a : ι → ℤ := Pi.single j 1
  let g : N →ₗ[ℤ] ℤ :=
    { toFun := fun v => a ⬝ᵥ φ v
      map_add' := fun v w => by simp [dotProduct_add]
      map_smul' := fun z v => by
        simp only [map_smul, dotProduct_smul, smul_eq_mul, RingHom.id_apply] }
  obtain ⟨m, hm⟩ := hsurj g
  have hm' : ∀ v, p m v = a ⬝ᵥ φ v := fun v => by rw [hm]; rfl
  have hv := rel_value p φ h Λ a m hm' n fun l => f (Submodule.Quotient.mk (0, Pi.single l 1))
  have hz' : dualPart p Λ n m +
      cPart Λ (fun l => f (Submodule.Quotient.mk (0, Pi.single l 1))) (-(a ᵥ* h)) = 0 := by
    rw [show dualPart p Λ n m = f (Submodule.Quotient.mk (m, 0)) from hn m]
    exact (map_prod_eq_add_sum Λ (f ∘ₗ Submodule.mkQ _) m (-(a ᵥ* h))).symm.trans
      (map_mk_neg_vecMul p φ h Λ f a m hm')
  rw [hz'] at hv
  simp only [a, dotProduct, Pi.sub_apply, Pi.single_apply, apply_ite, Int.cast_one,
    Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at hv
  exact sub_eq_zero.1 hv.symm

private lemma pairMapLin_injective [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (Λ : Type*) [CommRing Λ] : Function.Injective (pairMapLin p φ h Λ) := by
  classical
  let b := Module.Free.chooseBasis ℤ N
  have hsurj := (LinearMap.IsPerfPair.bijective_left p).2
  choose mi hmi using fun i => hsurj (b.coord i)
  have hexp := expand p Λ b mi hmi
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : pairMap p φ h Λ x = 0 := hx
  have h1 : ∀ m, pairingBaseChange Λ p (1 ⊗ₜ m) x.1.1 = 0 := by
    intro m
    have := congrArg (fun f => f (Submodule.Quotient.mk (m, 0))) hx'
    simpa [pairMap_mk] using this
  have h2 : ∀ l, x.1.2 l = 0 := by
    intro l
    have := congrArg (fun f => f (Submodule.Quotient.mk (0, Pi.single l 1))) hx'
    simpa [pairMap_mk, Pi.single_apply] using this
  have h3 : x.1.1 = 0 :=
    (hexp _).trans (by simp only [h1, TensorProduct.zero_tmul, Finset.sum_const_zero])
  exact Subtype.ext (Prod.ext h3 (funext h2))

private lemma pairMapLin_surjective [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (φ : N →ₗ[ℤ] (ι → ℤ)) (h : Matrix ι κ ℤ)
    (Λ : Type*) [CommRing Λ] : Function.Surjective (pairMapLin p φ h Λ) := by
  classical
  intro f
  let b := Module.Free.chooseBasis ℤ N
  have hsurj := (LinearMap.IsPerfPair.bijective_left p).2
  choose mi hmi using fun i => hsurj (b.coord i)
  let fm : (M × (κ → ℤ)) →ₗ[ℤ] Λ := f ∘ₗ Submodule.mkQ _
  let n : Λ ⊗[ℤ] N := ∑ i, fm (mi i, 0) ⊗ₜ b i
  have hfm : ∀ m c', f (Submodule.Quotient.mk (m, c')) =
      fm (m, 0) + ∑ l, (c' l : Λ) * fm (0, Pi.single l 1) :=
    fun m c' => map_prod_eq_add_sum Λ fm m c'
  have hn : ∀ m, pairingBaseChange Λ p (1 ⊗ₜ m) n = fm (m, 0) := by
    intro m
    have h1 : fm (m, 0) = (fm ∘ₗ LinearMap.inl ℤ M (κ → ℤ)) m := rfl
    rw [h1]
    conv_rhs => rw [eq_sum_smul_of_isPerfPair p b mi hmi m]
    simp [n, map_sum, zsmul_eq_mul, mul_comm]
  refine ⟨⟨(n, fun l => fm (0, Pi.single l 1)), mem_pushoutDual_of_hom p φ h Λ f n hn⟩,
    pairMap_ext p φ h Λ _ _ fun m c' => ?_⟩
  rw [hfm, ← hn]
  exact pairMap_mk p φ h Λ _ m c'

end Aux

/-- **Duality for the pushout.** For a commutative ring `Λ`, the map sending
`(n, c) ∈ (Λ ⊗ N) × Λ^κ` with `φ_Λ n = h c` to the homomorphism
`[m, c'] ↦ ⟨m, n⟩ + ∑_l c'_l c_l` from the pushout lattice `M_h` to `Λ` is well defined and a
`Λ`-linear bijection onto `Hom_ℤ(M_h, Λ)`. -/
@[mmp "lem_tsr_ws_pushout_duality"]
public theorem exists_linearEquiv_pushoutDual_baseChange {M N ι κ : Type*} [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] [Fintype ι] [DecidableEq ι]
    [Fintype κ] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (φ : N →ₗ[ℤ] (ι → ℤ))
    (h : Matrix ι κ ℤ) (Λ : Type*) [CommRing Λ] :
    ∃ e : pushoutDual ((piScalarRight ℤ Λ Λ ι).toLinearMap ∘ₗ φ.baseChange Λ)
        (h.map (Int.cast : ℤ → Λ)) ≃ₗ[Λ] (pushoutLattice p φ h →ₗ[ℤ] Λ),
      ∀ x m c', e x (Submodule.Quotient.mk (m, c')) =
        pairingBaseChange Λ p (1 ⊗ₜ m) x.1.1 + ∑ l, (c' l : Λ) * x.1.2 l :=
  ⟨LinearEquiv.ofBijective (pairMapLin p φ h Λ)
    ⟨pairMapLin_injective p φ h Λ, pairMapLin_surjective p φ h Λ⟩,
    fun x m c' => pairMap_mk p φ h Λ x m c'⟩

end MMP

end
