module
public import MMP.AlgebraicGeometry.Divisor.Canonical.PluricanonicalForms
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import StacksFrontier.Algebra.Module.Projective.Determinant.Graded
public import StacksFrontier.Algebra.Module.Projective.Determinant.ShortExact.Construction
public import StacksFrontier.LinearAlgebra.ExteriorPower.BaseChange

/-!
# Top differentials of a fibre product of smooth morphisms

Let `k → A` be a ring map with `Ω_{A/k}` finite projective of constant rank `m` (for instance a
smooth map of relative dimension `m`), and let `A → B_i` (`i < s`) be formally smooth ring maps
with `Ω_{B_i/A}` finite of constant rank `d_i` (for instance smooth of relative dimension `d_i`).
Let `C` be the tensor product `B_0 ⊗_A ⋯ ⊗_A B_{s-1}`, that is, the coordinate ring of the fibre
product `Z = Z_0 ×_T ⋯ ×_T Z_{s-1}` of `Z_i = Spec B_i` over `T = Spec A`. With `n = ∑ᵢ dᵢ + m`
there is an isomorphism of `C`-modules
`Ω^n_{C/k} ≅ (⨂_{C,i} C ⊗_{B_i} Ω^{d_i}_{B_i/A}) ⊗_C (C ⊗_A Ω^m_{A/k})`,
that is, `Ω^n_{Z/k} ≅ p_0^*Ω^{d_0}_{Z_0/T} ⊗ ⋯ ⊗ p_{s-1}^*Ω^{d_{s-1}}_{Z_{s-1}/T} ⊗ g^*Ω^m_{T/k}`,
which sends `p_0^*θ_0 ∧ ⋯ ∧ p_{s-1}^*θ_{s-1} ∧ g^*ω` to
`(1 ⊗ θ̄_0) ⊗ ⋯ ⊗ (1 ⊗ θ̄_{s-1}) ⊗ (1 ⊗ ω)`, where `θ_i ∈ Ω^{d_i}_{B_i/k}` is any lift of the
relative top form `θ̄_i ∈ Ω^{d_i}_{B_i/A}`.

The isomorphism is built from the decomposition `Ω_{C/A} ≅ ⨁ᵢ C ⊗_{B_i} Ω_{B_i/A}` of the
differentials of a tensor product, the split exact cotangent sequence
`0 → C ⊗_A Ω_{A/k} → Ω_{C/k} → Ω_{C/A} → 0` of the smooth map `A → C`, and the multiplicativity of
top exterior powers of finite projective modules in split exact sequences.

## Main results

* `Mori.exists_linearEquiv_exteriorPower_kaehlerDifferential_tensor`: the isomorphism
  `Ω^n_{C/k} ≅ (⨂_{C,i} C ⊗_{B_i} Ω^{d_i}_{B_i/A}) ⊗_C (C ⊗_A Ω^m_{A/k})` of `C`-modules, with its
  value on wedges of pulled-back forms.

## Implementation notes

The isomorphism of `C`-modules is the affine-local form of the isomorphism of sheaves: on an affine
open `Spec A ⊆ T` and affine opens `Spec B_i ⊆ g_i⁻¹(Spec A)` the fibre product is `Spec C`, and
the sheaf isomorphism is glued from these, its value on wedges of local lifts being independent of
the chart. The ring `C` is any `A`-algebra receiving `A`-algebra maps `B_i → C` (the scalar towers
`A → B_i → C`) for which the induced map `⨂_A B_i → C`, `b_0 ⊗ ⋯ ⊗ b_{s-1} ↦ ∏ᵢ bᵢ`, is bijective.
Smoothness enters only through the hypotheses that `A → B_i` is formally smooth with `Ω_{B_i/A}`
finite (so finite projective) of rank `d_i` at every prime (`Module.rankAtStalk`), and `Ω_{A/k}` is
finite projective of rank `m` at every prime; for smooth maps of relative dimensions `d_i` and `m`
these are instances of `Algebra.Smooth` and the rank conditions. The base `k` is an arbitrary
commutative ring; a `T` smooth over `ℂ` of dimension `m` is the case `k = ℂ`. The rings `A`, `B_i`
and `C` lie in one universe, as the coordinate rings of affine opens of schemes in one universe do.
The pull-back of forms along `B_i → C` and `A → C` is `Mori.topFormsMap`, the wedge is the product
in the exterior algebra `ExteriorAlgebra C Ω[C⁄k]`, taken in the order `0, …, s - 1` of the factors
and then `ω`. The determinant line of a finite projective module `M` is the annihilator
`⨅ m, ker (ι m * ·)` of the degree-one elements in its exterior algebra; for constant rank `r` it
is `⋀^r M`.

## References

* [Stacks Project, Tags 02G1, 01V1, 02K4, 0FJB][stacks]
-/

open scoped TensorProduct

namespace MMP.Mori

set_option maxHeartbeats 4000000 in
/-- **Top differentials of a fibre product of smooth morphisms** (affine-local form). Let
`k → A` have `Ω_{A/k}` finite projective of constant rank `m`, let `A → B_i` be formally smooth
with `Ω_{B_i/A}` finite of constant rank `d_i` (both hold for smooth maps of these relative
dimensions), and let `C = B_0 ⊗_A ⋯ ⊗_A B_{s-1}`. Then there is an isomorphism of `C`-modules
`Ω^{∑ dᵢ + m}_{C/k} ≅ (⨂_{C,i} C ⊗_{B_i} Ω^{d_i}_{B_i/A}) ⊗_C (C ⊗_A Ω^m_{A/k})` sending
`p_0^*θ_0 ∧ ⋯ ∧ p_{s-1}^*θ_{s-1} ∧ g^*ω` to `(1 ⊗ θ̄_0) ⊗ ⋯ ⊗ (1 ⊗ θ̄_{s-1}) ⊗ (1 ⊗ ω)` for all
`θ_i ∈ Ω^{d_i}_{B_i/k}` with images `θ̄_i ∈ Ω^{d_i}_{B_i/A}` and all `ω ∈ Ω^m_{A/k}`. -/
@[mmp "lem_msp_stacks_smooth_top_differentials"]
public theorem exists_linearEquiv_exteriorPower_kaehlerDifferential_tensor.{u, v}
    {k : Type v} {A C : Type u} [CommRing k] [CommRing A] [CommRing C] [Algebra k A]
    [Algebra k C] [Algebra A C] [IsScalarTower k A C] {s : ℕ} (B : Fin s → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra k (B i)] [∀ i, Algebra A (B i)]
    [∀ i, IsScalarTower k A (B i)] [∀ i, Algebra (B i) C] [∀ i, IsScalarTower A (B i) C]
    [∀ i, IsScalarTower k (B i) C]
    (hC : Function.Bijective (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra A (Fin s) C).compLinearMap
        fun i => (IsScalarTower.toAlgHom A (B i) C).toLinearMap)))
    [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]]
    [∀ i, Algebra.FormallySmooth A (B i)] [∀ i, Module.Finite (B i) Ω[B i⁄A]] (m : ℕ)
    (d : Fin s → ℕ)
    (hm : ∀ p, Module.rankAtStalk (R := A) Ω[A⁄k] p = m)
    (hd : ∀ i p, Module.rankAtStalk (R := B i) Ω[B i⁄A] p = d i) :
    ∃ e : ⋀[C]^(∑ i, d i + m) Ω[C⁄k] ≃ₗ[C]
        (⨂[C] i, C ⊗[B i] ⋀[B i]^(d i) Ω[B i⁄A]) ⊗[C] (C ⊗[A] ⋀[A]^m Ω[A⁄k]),
      ∀ (θ : ∀ i, ⋀[B i]^(d i) Ω[B i⁄k]) (ω : ⋀[A]^m Ω[A⁄k]),
        (e.symm ((⨂ₜ[C] i, (1 : C) ⊗ₜ[B i]
            exteriorPower.map (d i) (KaehlerDifferential.map k A (B i) (B i)) (θ i)) ⊗ₜ[C]
              ((1 : C) ⊗ₜ[A] ω)) : ExteriorAlgebra C Ω[C⁄k]) =
          (List.ofFn fun i =>
              (topFormsMap k (B i) C (d i) (θ i) : ExteriorAlgebra C Ω[C⁄k])).prod *
            (topFormsMap k A C m ω : ExteriorAlgebra C Ω[C⁄k]) := by
  /- Determinant lines `⨅ m, ker (ι m * ·)` of modules over `C`. -/
  have memDet : ∀ (M : Type u) [AddCommGroup M] [Module C M] (z : ExteriorAlgebra C M),
      z ∈ (⨅ m : M, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))) ↔
        ∀ m, ExteriorAlgebra.ι C m * z = 0 := fun M _ _ z => by simp [Submodule.mem_iInf]
  have DetEq : ∀ (M : Type u) [AddCommGroup M] [Module C M] [Module.Finite C M]
      [Module.Projective C M] (r : ℕ), (∀ p, Module.rankAtStalk (R := C) M p = r) →
      (⨅ m : M, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))) = ⋀[C]^r M := by
    intro M _ _ _ _ r h
    have he : ProjectiveDeterminant.rankIdempotent (R := C) (M := M) r = 1 := by
      have hu := PrimeSpectrum.existsUnique_idempotent_basicOpen_eq_of_isClopen
        (ProjectiveDeterminant.rankLocus_isClopen (R := C) (M := M) r)
      refine hu.unique (ProjectiveDeterminant.rankIdempotent_spec r) ⟨IsIdempotentElem.one, ?_⟩
      ext p
      simp [ProjectiveDeterminant.rankLocus, h]
    apply le_antisymm
    · have hs : (Set.univ : Set (PrimeSpectrum C)) ⊆
          ⋃ n ∈ ({r} : Finset ℕ), ProjectiveDeterminant.rankLocus (R := C) M n := by
        intro p _
        simp [ProjectiveDeterminant.rankLocus, h]
      rw [← ProjectiveDeterminant.determinant_submodule_eq_annihilator,
        ProjectiveDeterminant.submodule_eq_iSup_finset_cover hs]
      refine iSup_le fun n => ?_
      obtain ⟨n, hn⟩ := n
      simp only [Finset.mem_singleton] at hn
      subst hn
      rw [ProjectiveDeterminant.component_eq_exteriorPower_inf_annihilator]
      exact inf_le_left
    · intro x hx
      rw [memDet]
      intro m
      have hmem : ExteriorAlgebra.ι C m * x ∈ ⋀[C]^(r + 1) M := by
        rw [show (⋀[C]^(r + 1) M) =
          LinearMap.range (ExteriorAlgebra.ι C : M →ₗ[C] ExteriorAlgebra C M) * (⋀[C]^r M) from
          pow_succ' _ _]
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ m) hx
      have := ProjectiveDeterminant.rankIdempotent_smul_eq_zero_of_mem_exteriorPower
        (Nat.lt_succ_self r) hmem
      rwa [he, one_smul] at this
  have detCongr : ∀ (M N : Type u) [AddCommGroup M] [Module C M] [AddCommGroup N] [Module C N]
      (e : M ≃ₗ[C] N),
      ∃ E : ↥(⨅ m : M, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))) ≃ₗ[C]
          ↥(⨅ m : N, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))),
        ∀ z, (E z : ExteriorAlgebra C N) = ExteriorAlgebra.map e.toLinearMap z := by
    intro M N _ _ _ _ e
    have hmem : ∀ (X Y : Type u) [AddCommGroup X] [Module C X] [AddCommGroup Y] [Module C Y]
        (f : X ≃ₗ[C] Y) (z : ExteriorAlgebra C X),
        z ∈ (⨅ m : X, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))) →
        ExteriorAlgebra.map f.toLinearMap z ∈
          (⨅ m : Y, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))) := by
      intro X Y _ _ _ _ f z hz
      rw [memDet] at hz ⊢
      intro n
      have : ExteriorAlgebra.ι C n =
          ExteriorAlgebra.map f.toLinearMap (ExteriorAlgebra.ι C (f.symm n)) := by
        simp [ExteriorAlgebra.map_apply_ι]
      rw [this, ← map_mul, hz, map_zero]
    have hinv : ∀ (X Y : Type u) [AddCommGroup X] [Module C X] [AddCommGroup Y] [Module C Y]
        (f : X ≃ₗ[C] Y) (z : ExteriorAlgebra C X),
        ExteriorAlgebra.map f.symm.toLinearMap (ExteriorAlgebra.map f.toLinearMap z) = z := by
      intro X Y _ _ _ _ f z
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      simp [ExteriorAlgebra.map_id]
    refine ⟨{ toFun := fun z => ⟨ExteriorAlgebra.map e.toLinearMap z, hmem M N e z z.2⟩
              invFun := fun z => ⟨ExteriorAlgebra.map e.symm.toLinearMap z,
                hmem N M e.symm z z.2⟩
              map_add' := fun x y => Subtype.ext (by simp)
              map_smul' := fun c x => Subtype.ext (by simp)
              left_inv := fun z => Subtype.ext (hinv M N e z)
              right_inv := fun z => Subtype.ext (by simpa using hinv N M e.symm z) },
      fun z => rfl⟩
  have detProd : ∀ (M N : Type u) [AddCommGroup M] [Module C M] [Module.Finite C M]
      [Module.Projective C M] [AddCommGroup N] [Module C N] [Module.Finite C N]
      [Module.Projective C N],
      ∃ E : ↥(⨅ m : M, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))) ⊗[C]
            ↥(⨅ m : N, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))) ≃ₗ[C]
          ↥(⨅ m : M × N, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))),
        ∀ x y, (E (x ⊗ₜ y) : ExteriorAlgebra C (M × N)) =
          ExteriorAlgebra.map (LinearMap.inl C M N) (x : ExteriorAlgebra C M) *
            ExteriorAlgebra.map (LinearMap.inr C M N) (y : ExteriorAlgebra C N) := by
    intro M N _ _ _ _ _ _ _ _
    obtain ⟨γ, hγ⟩ := ProjectiveDeterminant.determinantTensorDeterminantEquiv_of_exact
      (LinearMap.inl C M N) (LinearMap.snd C M N) LinearMap.inl_injective
      Function.Exact.inl_snd LinearMap.snd_surjective
    exact ⟨γ, fun x y => hγ x y _ (by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearMap.snd_comp_inr,
        ExteriorAlgebra.map_id, AlgHom.id_apply])⟩
  have mulComm : ∀ {p q : ℕ} {x y : ExteriorAlgebra C Ω[C⁄k]}, x ∈ ⋀[C]^p Ω[C⁄k] →
      y ∈ ⋀[C]^q Ω[C⁄k] → x * y = ((-1 : ℤˣ) ^ (q * p)) • (y * x) := by
    intro p q x y hx hy
    rw [← ExteriorAlgebra.ιMulti_span_fixedDegree] at hx hy
    induction hx using Submodule.span_induction with
    | mem a ha =>
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨u, rfl⟩ := ha
        obtain ⟨v, rfl⟩ := hb
        exact ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm C u v
      | zero => simp
      | add b c _ _ h1 h2 => rw [mul_add, add_mul, smul_add, h1, h2]
      | smul c b _ h => rw [mul_smul_comm, smul_mul_assoc, h, smul_comm]
    | zero => simp
    | add a b _ _ h1 h2 => rw [add_mul, mul_add, smul_add, h1, h2]
    | smul c a _ h => rw [smul_mul_assoc, mul_smul_comm, h, smul_comm]
  /- Finite products and tensor products indexed by `Fin n`. -/
  have projPi : ∀ (n : ℕ) (V : Fin n → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module C (V i)]
      [∀ i, Module.Projective C (V i)], Module.Projective C (∀ i, V i) := by
    intro n V _ _ _
    exact Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := C) (M := V))
  have piSplit : ∀ (n : ℕ) (N : Fin (n + 1) → Type u) [∀ i, AddCommGroup (N i)]
      [∀ i, Module C (N i)],
      ∃ E : (⨂[C] i, N i) ≃ₗ[C] N 0 ⊗[C] (⨂[C] i : Fin n, N i.succ),
        ∀ x : ∀ i, N i, E (⨂ₜ[C] i, x i) = x 0 ⊗ₜ (⨂ₜ[C] i : Fin n, x i.succ) := by
    intro n N _ _
    refine ⟨LinearEquiv.ofLinearMap
      (PiTensorProduct.lift (LinearMap.uncurryLeft
        { toFun := fun x => (TensorProduct.mk C (N 0) (⨂[C] i : Fin n, N i.succ) x).compMultilinearMap
            (PiTensorProduct.tprod C)
          map_add' := fun x y => by ext; simp [TensorProduct.add_tmul]
          map_smul' := fun c x => by ext; simp [TensorProduct.smul_tmul'] }))
      (TensorProduct.lift
        (PiTensorProduct.lift.toLinearMap ∘ₗ (PiTensorProduct.tprod C).curryLeft))
      (by
        refine TensorProduct.ext' fun x t => ?_
        induction t using PiTensorProduct.induction_on with
        | smul_tprod r y =>
          simp [TensorProduct.tmul_smul]
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add] at ha hb ⊢; rw [ha, hb])
      (by
        refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
        simp [Fin.cons_self_tail]), fun x => ?_⟩
    simp
    rfl
  have piDet : ∀ (n : ℕ) (M : Fin n → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module C (M i)]
      [∀ i, Module.Finite C (M i)] [∀ i, Module.Projective C (M i)],
      ∃ E : (⨂[C] i, ↥(⨅ m : M i, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))))
          ≃ₗ[C] ↥(⨅ m : (∀ i, M i), LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))),
        ∀ x : ∀ i, ↥(⨅ m : M i, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))),
          (E (⨂ₜ[C] i, x i) : ExteriorAlgebra C (∀ i, M i)) =
            (List.ofFn fun i => ExteriorAlgebra.map (LinearMap.single C M i)
              (x i : ExteriorAlgebra C (M i))).prod := by
    intro n
    induction n with
    | zero =>
      intro M _ _ _ _
      have htop : (⨅ m : (∀ i, M i),
          LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))) = ⊤ := by
        refine eq_top_iff.2 fun z _ => (memDet _ z).2 fun m => ?_
        rw [Subsingleton.elim m 0, map_zero, zero_mul]
      have hbij : Function.Bijective (Algebra.linearMap C (ExteriorAlgebra C (∀ i, M i))) := by
        refine ⟨(ExteriorAlgebra.algebraMap_leftInverse (∀ i, M i)).injective, fun z => ?_⟩
        induction z using ExteriorAlgebra.induction with
        | algebraMap r => exact ⟨r, rfl⟩
        | ι m => exact ⟨0, by rw [Subsingleton.elim m 0]; simp⟩
        | mul a b ha hb =>
          obtain ⟨x, rfl⟩ := ha
          obtain ⟨y, rfl⟩ := hb
          exact ⟨x * y, by simp⟩
        | add a b ha hb =>
          obtain ⟨x, rfl⟩ := ha
          obtain ⟨y, rfl⟩ := hb
          exact ⟨x + y, by simp⟩
      refine ⟨PiTensorProduct.isEmptyEquiv (Fin 0) ≪≫ₗ
        (LinearEquiv.ofBijective _ hbij) ≪≫ₗ (LinearEquiv.ofTop _ htop).symm, fun x => ?_⟩
      simp [LinearEquiv.ofTop_symm_apply]
    | succ n ih =>
      intro M _ _ _ _
      haveI : Module.Projective C (∀ i : Fin n, M i.succ) := projPi n _
      obtain ⟨E', hE'⟩ := ih (fun i => M i.succ)
      obtain ⟨S, hS⟩ := piSplit n
        (fun i => ↥(⨅ m : M i, LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C m))))
      obtain ⟨Pd, hPd⟩ := detProd (M 0) (∀ i : Fin n, M i.succ)
      obtain ⟨Cg, hCg⟩ := detCongr _ _ (Fin.consLinearEquiv C M)
      have hinl : (Fin.consLinearEquiv C M).toLinearMap ∘ₗ
          LinearMap.inl C (M 0) (∀ i : Fin n, M i.succ) = LinearMap.single C M 0 := by
        ext x j
        cases j using Fin.cases with
        | zero => simp
        | succ j => simp [Pi.single_apply, Fin.succ_ne_zero]
      have hinr : ∀ i : Fin n, (Fin.consLinearEquiv C M).toLinearMap ∘ₗ
          LinearMap.inr C (M 0) (∀ i : Fin n, M i.succ) ∘ₗ
            LinearMap.single C (fun i : Fin n => M i.succ) i = LinearMap.single C M i.succ := by
        intro i
        ext x j
        cases j using Fin.cases with
        | zero => simp [Pi.single_apply, (Fin.succ_ne_zero i).symm]
        | succ j =>
          by_cases h : j = i
          · subst h; simp
          · simp [Pi.single_eq_of_ne h,
              Pi.single_eq_of_ne (fun e => h (Fin.succ_injective _ e))]
      refine ⟨S ≪≫ₗ TensorProduct.congr (LinearEquiv.refl _ _) E' ≪≫ₗ Pd ≪≫ₗ Cg,
        fun x => ?_⟩
      simp only [LinearEquiv.trans_apply, hS, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, hCg, hPd, hE', map_mul, List.ofFn_succ,
        List.prod_cons, map_list_prod, List.map_ofFn]
      congr 1
      · rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hinl]
      · refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
        simp only [Function.comp_apply]
        rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
          ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc, hinr]
  /- The multiplication map `⨂_A B_i → C`. -/
  have hprod : ∀ (S : Type u) [CommRing S] [Algebra A S] (g : ∀ i, B i →ₐ[A] S),
      ∃ G : (⨂[A] i, B i) →ₐ[A] S, ∀ b : ∀ i, B i, G (⨂ₜ[A] i, b i) = ∏ i, g i (b i) := by
    intro S _ _ g
    refine ⟨PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra A (Fin s) S).compLinearMap fun i => (g i).toLinearMap)
      (by simp) (fun x y => by simp [Finset.prod_mul_distrib]), fun b => ?_⟩
    erw [PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod]
    simp
  have prodSingle : ∀ (S : Type u) [CommMonoid S] (f : ∀ i, B i → S), (∀ i, f i 1 = 1) →
      ∀ (i : Fin s) (b : B i), ∏ j, f j (Pi.mulSingle i b j) = f i b := by
    intro S _ f hf i b
    rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.mulSingle_eq_of_ne hj, hf]) (by simp)]
    simp
  obtain ⟨Φ, hΦ⟩ := hprod C (fun i => IsScalarTower.toAlgHom A (B i) C)
  have hΦ' : ∀ b : ∀ i, B i, Φ (⨂ₜ[A] i, b i) = ∏ i, algebraMap (B i) C (b i) := hΦ
  have hlin : Φ.toLinearMap = PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra A (Fin s) C).compLinearMap
        fun i => (IsScalarTower.toAlgHom A (B i) C).toLinearMap) :=
    PiTensorProduct.ext (MultilinearMap.ext fun b => by simp [hΦ])
  have hC' : Function.Bijective Φ := by
    rwa [← AlgHom.coe_toLinearMap, hlin]
  let e := AlgEquiv.ofBijective Φ hC'
  have hΦsingle : ∀ (i : Fin s) (b : B i),
      Φ (PiTensorProduct.singleAlgHom i b) = algebraMap (B i) C b := by
    intro i b
    rw [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply, hΦ']
    exact prodSingle C (fun j => algebraMap (B j) C) (fun j => map_one _) i b
  haveI : Algebra.FormallySmooth A C := by
    refine Algebra.FormallySmooth.of_comp_surjective fun S _ _ I hI f => ?_
    choose g hg using fun i => Algebra.FormallySmooth.comp_surjective A (B i) I hI
      (f.comp (IsScalarTower.toAlgHom A (B i) C))
    obtain ⟨G₀, hG₀⟩ := hprod S g
    have hG : ∀ (i : Fin s) (b : B i), (G₀.comp e.symm.toAlgHom) (algebraMap (B i) C b) =
        g i b := by
      intro i b
      have hs : e.symm (algebraMap (B i) C b) = PiTensorProduct.singleAlgHom i b := by
        rw [AlgEquiv.symm_apply_eq]
        exact (hΦsingle i b).symm
      rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hs, PiTensorProduct.singleAlgHom_apply,
        MonoidHom.mulSingle_apply, hG₀]
      exact prodSingle S (fun j => g j) (fun j => map_one _) i b
    refine ⟨G₀.comp e.symm.toAlgHom, ?_⟩
    have key : ((Ideal.Quotient.mkₐ A I).comp (G₀.comp e.symm.toAlgHom)).comp Φ =
        f.comp Φ :=
      PiTensorProduct.algHom_ext fun i => AlgHom.ext fun b => by
        simp only [AlgHom.comp_apply, hΦsingle]
        have := AlgHom.congr_fun (hg i) b
        simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
          Ideal.Quotient.mkₐ_eq_mk] at this ⊢
        exact (congrArg (Ideal.Quotient.mk I) (hG i b)).trans this
    ext c
    obtain ⟨t, rfl⟩ := hC'.2 c
    exact AlgHom.congr_fun key t
  have hadj : Algebra.adjoin A (⋃ i, Set.range (algebraMap (B i) C)) = ⊤ := by
    refine Algebra.eq_top_iff.2 fun c => ?_
    obtain ⟨t, rfl⟩ := hC'.2 c
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r b =>
      rw [map_smul, hΦ']
      exact Subalgebra.smul_mem _ (Subalgebra.prod_mem _ fun i _ =>
        Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨i, Set.mem_range_self _⟩)) r
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  /- `Ω_{C/A} ≅ ⨁ᵢ C ⊗_{B_i} Ω_{B_i/A}`. -/
  have baseExt : ∀ (j : Fin s) {N : Type u} [AddCommGroup N] [Module C N]
      {F G : C ⊗[B j] Ω[B j⁄A] →ₗ[C] N},
      (∀ b : B j, F ((1 : C) ⊗ₜ KaehlerDifferential.D A (B j) b) =
        G ((1 : C) ⊗ₜ KaehlerDifferential.D A (B j) b)) → F = G := by
    intro j N _ _ F G h
    ext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c m =>
      rw [show c ⊗ₜ[B j] m = c • ((1 : C) ⊗ₜ[B j] m) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, map_smul]
      congr 1
      have hm : m ∈ Submodule.span (B j) (Set.range (KaehlerDifferential.D A (B j))) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨b, rfl⟩ := hx
        exact h b
      | zero => simp
      | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
      | smul b x _ hx =>
        rw [TensorProduct.tmul_smul, ← algebraMap_smul C b, map_smul, map_smul, hx]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have tmulD : ∀ (j : Fin s) (x y : B j),
      (1 : C) ⊗ₜ[B j] KaehlerDifferential.D A (B j) (x * y) =
        algebraMap (B j) C x • ((1 : C) ⊗ₜ[B j] KaehlerDifferential.D A (B j) y) +
          algebraMap (B j) C y • ((1 : C) ⊗ₜ[B j] KaehlerDifferential.D A (B j) x) := by
    intro j x y
    rw [Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul,
      TensorProduct.tmul_smul, algebraMap_smul, algebraMap_smul]
  have hmu : ∀ i : Fin s, ∃ μ : MultilinearMap A B (C ⊗[B i] Ω[B i⁄A]), ∀ b : ∀ j, B j,
      μ b = (∏ j ∈ Finset.univ.erase i, algebraMap (B j) C (b j)) •
        ((1 : C) ⊗ₜ[B i] KaehlerDifferential.D A (B i) (b i)) := by
    intro i
    refine ⟨{ toFun := fun b => (∏ j ∈ Finset.univ.erase i,
                IsScalarTower.toAlgHom A (B j) C (b j)) •
                ((1 : C) ⊗ₜ[B i] KaehlerDifferential.D A (B i) (b i))
              map_update_add' := ?_
              map_update_smul' := ?_ }, fun b => rfl⟩
    · intro inst b j x y
      obtain rfl : inst = instDecidableEqFin s := Subsingleton.elim _ _
      by_cases h : j = i
      · subst h
        have hp : ∀ z : B j, ∏ l ∈ Finset.univ.erase j,
            IsScalarTower.toAlgHom A (B l) C (Function.update b j z l) =
              ∏ l ∈ Finset.univ.erase j, IsScalarTower.toAlgHom A (B l) C (b l) :=
          fun z => Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [hp, Function.update_self, map_add, TensorProduct.tmul_add, smul_add]
      · have hi : ∀ z : B j, Function.update b j z i = b i := fun z =>
          Function.update_of_ne (Ne.symm h) _ _
        have hp : ∀ z : B j, ∏ l ∈ Finset.univ.erase i,
            IsScalarTower.toAlgHom A (B l) C (Function.update b j z l) =
              IsScalarTower.toAlgHom A (B j) C z * ∏ l ∈ (Finset.univ.erase i).erase j,
                IsScalarTower.toAlgHom A (B l) C (b l) := fun z => by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩),
            Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [hp, hi, map_add, add_mul, add_smul]
    · intro inst b j c x
      obtain rfl : inst = instDecidableEqFin s := Subsingleton.elim _ _
      by_cases h : j = i
      · subst h
        have hp : ∀ z : B j, ∏ l ∈ Finset.univ.erase j,
            IsScalarTower.toAlgHom A (B l) C (Function.update b j z l) =
              ∏ l ∈ Finset.univ.erase j, IsScalarTower.toAlgHom A (B l) C (b l) :=
          fun z => Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [hp, Function.update_self]
        rw [Derivation.map_smul, TensorProduct.tmul_smul, smul_comm]
      · have hi : ∀ z : B j, Function.update b j z i = b i := fun z =>
          Function.update_of_ne (Ne.symm h) _ _
        have hp : ∀ z : B j, ∏ l ∈ Finset.univ.erase i,
            IsScalarTower.toAlgHom A (B l) C (Function.update b j z l) =
              IsScalarTower.toAlgHom A (B j) C z * ∏ l ∈ (Finset.univ.erase i).erase j,
                IsScalarTower.toAlgHom A (B l) C (b l) := fun z => by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨h, Finset.mem_univ j⟩),
            Function.update_self]
          congr 1
          exact Finset.prod_congr rfl fun l hl => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        simp only [hp, hi, map_smul, smul_mul_assoc, smul_assoc]
  have liftMul : ∀ (i : Fin s) (μ : MultilinearMap A B (C ⊗[B i] Ω[B i⁄A])),
      (∀ b : ∀ j, B j, μ b = (∏ j ∈ Finset.univ.erase i, algebraMap (B j) C (b j)) •
        ((1 : C) ⊗ₜ[B i] KaehlerDifferential.D A (B i) (b i))) →
      ∀ t t' : ⨂[A] j, B j, PiTensorProduct.lift μ (t * t') =
        Φ t • PiTensorProduct.lift μ t' + Φ t' • PiTensorProduct.lift μ t := by
    intro i μ hμ
    have muMul : ∀ x y : ∀ j, B j, μ (x * y) = (∏ l, algebraMap (B l) C (x l)) • μ y +
        (∏ l, algebraMap (B l) C (y l)) • μ x := by
      intro x y
      simp only [hμ, Pi.mul_apply, map_mul, Finset.prod_mul_distrib, tmulD]
      rw [← Finset.mul_prod_erase _ (fun l => algebraMap (B l) C (x l)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (fun l => algebraMap (B l) C (y l)) (Finset.mem_univ i)]
      simp only [smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    have tprodMul : ∀ x y : ∀ j, B j,
        PiTensorProduct.lift μ (PiTensorProduct.tprod A x * PiTensorProduct.tprod A y) =
          Φ (PiTensorProduct.tprod A x) • PiTensorProduct.lift μ (PiTensorProduct.tprod A y) +
            Φ (PiTensorProduct.tprod A y) •
              PiTensorProduct.lift μ (PiTensorProduct.tprod A x) := by
      intro x y
      rw [PiTensorProduct.tprod_mul_tprod, PiTensorProduct.lift.tprod, PiTensorProduct.lift.tprod,
        PiTensorProduct.lift.tprod, muMul, hΦ', hΦ']
    intro t t'
    induction t using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      induction t' using PiTensorProduct.induction_on with
      | smul_tprod r' y =>
        rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, tprodMul]
        rw [map_smul Φ r, map_smul Φ r',
          map_smul (PiTensorProduct.lift _) r, map_smul (PiTensorProduct.lift _) r']
        rw [smul_assoc, smul_assoc, smul_comm (Φ (PiTensorProduct.tprod A x)) r',
          smul_comm (Φ (PiTensorProduct.tprod A y)) r, smul_comm r' r, smul_add,
          smul_add]
      | add a b ha hb =>
        rw [mul_add, map_add, ha, hb, map_add, map_add, add_smul, smul_add]
        abel
    | add a b ha hb =>
      rw [add_mul, map_add, ha, hb, map_add, map_add, add_smul, smul_add]
      abel
  have hderiv : ∀ i : Fin s, ∃ D : Derivation A C (C ⊗[B i] Ω[B i⁄A]),
      ∀ (j : Fin s) (b : B j), D (algebraMap (B j) C b) =
        Pi.single (M := fun i => C ⊗[B i] Ω[B i⁄A]) j
          ((1 : C) ⊗ₜ[B j] KaehlerDifferential.D A (B j) b) i := by
    intro i
    obtain ⟨μ, hμ⟩ := hmu i
    have h1 : ∀ u, e.symm (Φ u) = u := e.symm_apply_apply
    refine ⟨Derivation.mk' ((PiTensorProduct.lift μ).comp e.symm.toLinearMap)
      (fun a b => ?_), fun j b => ?_⟩
    · obtain ⟨t, rfl⟩ := hC'.2 a
      obtain ⟨t', rfl⟩ := hC'.2 b
      simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply]
      rw [← map_mul, h1, h1, h1]
      exact liftMul i μ hμ t t'
    · rw [Derivation.coe_mk', LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
        ← hΦsingle j b, h1, PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
        PiTensorProduct.lift.tprod, hμ]
      by_cases h : i = j
      · subst h
        rw [Pi.single_eq_same, Pi.mulSingle_eq_same, Finset.prod_eq_one (fun l hl => by
          rw [Pi.mulSingle_eq_of_ne (Finset.ne_of_mem_erase hl), map_one]), one_smul]
      · rw [Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h, Derivation.map_one_eq_zero,
          TensorProduct.tmul_zero, smul_zero]
  choose D hD using hderiv
  obtain ⟨eP, heP⟩ : ∃ eP : (∀ i, C ⊗[B i] Ω[B i⁄A]) ≃ₗ[C] Ω[C⁄A],
      ∀ (j : Fin s) (x : C ⊗[B j] Ω[B j⁄A]),
        eP (Pi.single j x) = (KaehlerDifferential.map A A (B j) C).liftBaseChange C x := by
    let F : (∀ i, C ⊗[B i] Ω[B i⁄A]) →ₗ[C] Ω[C⁄A] :=
      LinearMap.lsum C (fun i => C ⊗[B i] Ω[B i⁄A]) C fun i =>
        (KaehlerDifferential.map A A (B i) C).liftBaseChange C
    let G : Ω[C⁄A] →ₗ[C] ∀ i, C ⊗[B i] Ω[B i⁄A] :=
      LinearMap.pi fun i => (D i).liftKaehlerDifferential
    have hF0 : ∀ (j : Fin s) (x : C ⊗[B j] Ω[B j⁄A]),
        F (Pi.single j x) = (KaehlerDifferential.map A A (B j) C).liftBaseChange C x := by
      intro j x
      simp only [F]
      rw [LinearMap.lsum_piSingle]
    have hF : ∀ (j : Fin s) (b : B j),
        F (Pi.single j ((1 : C) ⊗ₜ[B j] KaehlerDifferential.D A (B j) b)) =
          KaehlerDifferential.D A C (algebraMap (B j) C b) := by
      intro j b
      rw [hF0, LinearMap.liftBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
    have hG : ∀ (j : Fin s) (b : B j),
        G (KaehlerDifferential.D A C (algebraMap (B j) C b)) =
          Pi.single j ((1 : C) ⊗ₜ[B j] KaehlerDifferential.D A (B j) b) := by
      intro j b
      funext i
      simp only [G]
      rw [LinearMap.pi_apply, Derivation.liftKaehlerDifferential_comp_D, hD]
    refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_, fun j x => hF0 j x⟩
    · refine Derivation.liftKaehlerDifferential_unique _ _ ?_
      refine Derivation.ext_of_adjoin_eq_top _ hadj ?_
      intro x hx
      obtain ⟨j, b, rfl⟩ := Set.mem_iUnion.1 hx
      change (F ∘ₗ G) (KaehlerDifferential.D A C _) =
        (LinearMap.id : Ω[C⁄A] →ₗ[C] Ω[C⁄A]) (KaehlerDifferential.D A C _)
      rw [LinearMap.comp_apply, LinearMap.id_apply, hG, hF]
    · refine LinearMap.pi_ext' fun j => baseExt j fun b => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_single, hF, hG]
  /- Compatibility of the pull-backs of forms with the maps of differentials. -/
  have kaehlerCompat : ∀ (i : Fin s) (x : Ω[B i⁄k]),
      KaehlerDifferential.map k A C C (KaehlerDifferential.map k k (B i) C x) =
        KaehlerDifferential.map A A (B i) C (KaehlerDifferential.map k A (B i) (B i) x) := by
    intro i x
    have hx : x ∈ Submodule.span (B i) (Set.range (KaehlerDifferential.D k (B i))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      simp only [KaehlerDifferential.map_D]
      rfl
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, hy, hz]
    | smul b y _ hy =>
      rw [map_smul, ← algebraMap_smul C b, map_smul, hy, map_smul, map_smul, algebraMap_smul]
  have omegaCompat : ∀ (n : ℕ) (ω : ⋀[A]^n Ω[A⁄k]),
      ExteriorAlgebra.map (KaehlerDifferential.mapBaseChange k A C)
          (ExteriorAlgebra.exteriorPowerBaseChangeMap A C Ω[A⁄k] n ω :
            ExteriorAlgebra C (C ⊗[A] Ω[A⁄k])) =
        (topFormsMap k A C n ω : ExteriorAlgebra C Ω[C⁄k]) := by
    intro n ω
    have hω : ω ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hω using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      rw [ExteriorAlgebra.exteriorPowerBaseChangeMap_ιMulti, topFormsMap_ιMulti]
      simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext j
      simp
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, Submodule.coe_add, hy, hz]
    | smul a y _ hy =>
      rw [map_smul, map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        ← algebraMap_smul C a, ← algebraMap_smul C a, map_smul, hy]
  have thetaCompat : ∀ (i : Fin s) (n : ℕ) (θ : ⋀[B i]^n Ω[B i⁄k]),
      ExteriorAlgebra.map (KaehlerDifferential.map k A C C)
          (topFormsMap k (B i) C n θ : ExteriorAlgebra C Ω[C⁄k]) =
        ExteriorAlgebra.map (eP.toLinearMap ∘ₗ
            LinearMap.single C (fun i => C ⊗[B i] Ω[B i⁄A]) i)
          (ExteriorAlgebra.exteriorPowerBaseChangeMap (B i) C Ω[B i⁄A] n
            (exteriorPower.map n (KaehlerDifferential.map k A (B i) (B i)) θ) :
              ExteriorAlgebra C (C ⊗[B i] Ω[B i⁄A])) := by
    intro i n θ
    have hθ : θ ∈ Submodule.span (B i) (Set.range (exteriorPower.ιMulti (B i) n)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hθ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      rw [topFormsMap_ιMulti, exteriorPower.map_apply_ιMulti,
        ExteriorAlgebra.exteriorPowerBaseChangeMap_ιMulti]
      simp only [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext j
      simp only [Function.comp_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
        LinearMap.coe_single, heP, LinearMap.liftBaseChange_tmul, one_smul]
      exact kaehlerCompat i (v j)
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, Submodule.coe_add, hy, hz]
    | smul b y _ hy =>
      rw [map_smul, map_smul, map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
        ← algebraMap_smul C b, ← algebraMap_smul C b, map_smul, hy, map_smul]
  /- The cotangent sequence of `A → C` and the determinant lines. -/
  haveI : Module.Projective C (∀ i, C ⊗[B i] Ω[B i⁄A]) := projPi s _
  haveI : Module.Finite C Ω[C⁄A] := Module.Finite.equiv eP
  haveI : Module.Projective C Ω[C⁄A] := Module.Projective.of_equiv eP
  have hf : Function.Injective (KaehlerDifferential.mapBaseChange k A C) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k A C x).1 hx
    rw [Subsingleton.elim y 0, map_zero]
  have hfg := KaehlerDifferential.exact_mapBaseChange_map k A C
  have hg : Function.Surjective (KaehlerDifferential.map k A C C) :=
    KaehlerDifferential.map_surjective k A C
  obtain ⟨l, hl⟩ := Module.projective_lifting_property (KaehlerDifferential.map k A C C)
    LinearMap.id hg
  let eK := (hfg.splitSurjectiveEquiv hf ⟨l, hl⟩).1
  haveI : Module.Finite C Ω[C⁄k] := Module.Finite.equiv eK.symm
  haveI : Module.Projective C Ω[C⁄k] := Module.Projective.of_equiv eK.symm
  have hrP : ∀ i q, Module.rankAtStalk (R := C) (C ⊗[B i] Ω[B i⁄A]) q = d i := fun i q => by
    rw [Module.rankAtStalk_baseChange, hd]
  have hrQ : ∀ q, Module.rankAtStalk (R := C) (C ⊗[A] Ω[A⁄k]) q = m := fun q => by
    rw [Module.rankAtStalk_baseChange, hm]
  have hrCA : ∀ q, Module.rankAtStalk (R := C) Ω[C⁄A] q = ∑ i, d i := fun q => by
    rw [← congrFun (Module.rankAtStalk_eq_of_equiv eP) q, Module.rankAtStalk_pi,
      finsum_eq_sum_of_fintype]
    simp [hrP]
  have hrK : ∀ q, Module.rankAtStalk (R := C) Ω[C⁄k] q = ∑ i, d i + m := fun q => by
    rw [congrFun (Module.rankAtStalk_eq_of_equiv eK) q, Module.rankAtStalk_prod, Pi.add_apply,
      hrQ, hrCA, add_comm]
  have DP := fun i => DetEq (C ⊗[B i] Ω[B i⁄A]) (d i) (hrP i)
  have DQ := DetEq (C ⊗[A] Ω[A⁄k]) m hrQ
  have DK := DetEq Ω[C⁄k] (∑ i, d i + m) hrK
  obtain ⟨E', hE'⟩ := piDet s (fun i => C ⊗[B i] Ω[B i⁄A])
  obtain ⟨dE, hdE⟩ := detCongr _ _ eP
  let T1 := TensorProduct.congr (PiTensorProduct.congr fun i =>
        (ExteriorAlgebra.exteriorPowerBaseChange (B i) C Ω[B i⁄A] (d i)).trans
          (LinearEquiv.ofEq _ _ (DP i).symm))
      ((ExteriorAlgebra.exteriorPowerBaseChange A C Ω[A⁄k] m).trans
        (LinearEquiv.ofEq _ _ DQ.symm))
  let T2 := TensorProduct.congr (E'.trans dE)
    (LinearEquiv.refl C
      ↥(⨅ x : C ⊗[A] Ω[A⁄k], LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C x))))
  let T3 := TensorProduct.comm C
    ↥(⨅ x : Ω[C⁄A], LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C x)))
    ↥(⨅ x : C ⊗[A] Ω[A⁄k], LinearMap.ker (LinearMap.mulLeft C (ExteriorAlgebra.ι C x)))
  let γ := ProjectiveDeterminant.determinantTensorDeterminantEquiv_of_exact
    (KaehlerDifferential.mapBaseChange k A C) (KaehlerDifferential.map k A C C) hf hfg hg
  let T5 := LinearEquiv.ofEq _ _ DK
  let σ := DistribMulAction.toLinearEquiv C (⋀[C]^(∑ i, d i + m) Ω[C⁄k])
    ((-1 : ℤˣ) ^ ((∑ i, d i) * m))
  refine ⟨(T1.trans (T2.trans (T3.trans (γ.1.trans (T5.trans σ))))).symm, fun θ ω => ?_⟩
  rw [LinearEquiv.symm_symm]
  set Θ := (List.ofFn fun i => (topFormsMap k (B i) C (d i) (θ i) :
    ExteriorAlgebra C Ω[C⁄k])).prod with hΘ
  simp only [LinearEquiv.trans_apply, T1, T2, T3, TensorProduct.congr_tmul,
    PiTensorProduct.congr_tprod, TensorProduct.comm_tmul, LinearEquiv.refl_apply, σ, T5,
    DistribMulAction.toLinearEquiv_apply, Submodule.coe_smul_of_tower, LinearEquiv.coe_ofEq_apply]
  have hΘmem : Θ ∈ ⋀[C]^(∑ i, d i) Ω[C⁄k] := by
    have := SetLike.list_prod_ofFn_mem_graded (A := fun n => ⋀[C]^n Ω[C⁄k]) d _
      (fun j => (topFormsMap k (B j) C (d j) (θ j)).2)
    rwa [List.sum_ofFn] at this
  have hωmem := (topFormsMap k A C m ω).2
  rw [γ.2 _ _ Θ ?hy]
  · rw [LinearEquiv.coe_ofEq_apply, ExteriorAlgebra.exteriorPowerBaseChange_tmul, one_smul,
      omegaCompat, mulComm hωmem hΘmem, smul_smul, ← mul_pow, Int.units_mul_self,
      one_pow, one_smul]
  · rw [hdE, hE']
    simp only [LinearEquiv.coe_ofEq_apply, ExteriorAlgebra.exteriorPowerBaseChange_tmul,
      one_smul]
    rw [hΘ, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    simp only [Function.comp_apply]
    rw [thetaCompat i, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]

end MMP.Mori
