module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.Morphisms.Smooth.TopDifferentialsFibreProduct
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Morphisms.SmoothLocalRings

/-!
# The relative canonical divisor is locally the divisor of a relative form

Let `T` be a smooth variety of dimension `m` over a field `k` of characteristic zero, let
`h : V → T` be weakly semistable with respect to an snc divisor `Σ_T`, put `d = dim V - m`, and
let `V^sm ⊆ V` be the open set on which `h` is smooth. Let `Ω_V ≠ 0` be a rational top form on `V`,
`ω_T ≠ 0` a rational top form on `T`, and `K_{V/T} = div_V(Ω_V) - h^* div_T(ω_T)`. Then

* there is `θ̃ ∈ Ω^d_{k(V)/k}` with `Ω_V = θ̃ ∧ h^* ω_T`, and for every such `θ̃` its image `θ` in
  `Ω^d_{k(V)/k(T)}` is nonzero;
* for such `θ̃` and `θ`, a generator `β` of `Ω^m_T` and a generator `σ` of `Ω^d_{V^sm/T}` near the
  generic point of a prime divisor `Q` of `V` meeting `V^sm`, writing `θ = a σ` and `ω_T = g β`,
  the coefficient of `Q` in `K_{V/T}` is `ord_Q(a)`.

Both assertions follow from the isomorphism `Ω^{dim V}_{V^sm} ≅ Ω^d_{V^sm/T} ⊗ h^* Ω^m_T` sending
`θ̃ ∧ h^* ω` to `θ ⊗ h^* ω` (`Mori.exists_linearEquiv_exteriorPower_kaehlerDifferential_tensor`
with one factor): at the generic point it identifies `Ω^{dim V}_{k(V)/k}` with
`Ω^d_{k(V)/k(T)} ⊗ Ω^m_{k(T)/k}`, a line in which `ω_T` spans the second factor; and near `Q` it
turns `Ω_V = a · h^* g · τ`, for the generator `τ` corresponding to `σ ⊗ h^* β`, into
`ord_Q(Ω_V) = ord_Q(a) + ord_Q(h^* g)`, while `g` is a local equation of `div_T(ω_T)` near `h(Q)`.

## Main results

* `IsWeaklySemistableWithReducedFibres.exists_mul_pullback_eq_and_coeff_eq_ord`: `Ω_V` factors as
  `θ̃ ∧ h^* ω_T` with `θ ≠ 0`, and the coefficient of `Q` in `K_{V/T}` is `ord_Q(a)`.

## Implementation notes

* The base is any field `k` of characteristic zero rather than `ℂ`. The variety `V` is a `k`-scheme
  through `h ≫ s_T`, as in `IsWeaklySemistableWithReducedFibres`. The dimensions are `dim T = m`
  and `dim V = d + m`, which avoids truncated subtraction.
* Rational top forms are elements of `⋀^n Ω_{K/k}` for the function field `K`
  (`Mori.RationalTopForms`); the pull-back `h^* ω_T` is `Mori.topFormsMap` along `k(T) → k(V)`, the
  wedge is the product in `ExteriorAlgebra k(V) Ω[k(V)⁄k]`, and the image of `θ̃` in
  `Ω^d_{k(V)/k(T)}` is `exteriorPower.map d (KaehlerDifferential.map k k(T) k(V) k(V)) θ̃`.
* The pull-back `h^* div_T(ω_T)` is `Mori.Divisor.pullback`, which needs `div_T(ω_T)` Cartier; this
  holds as `T` is smooth, and is assumed.
* The generators `β` and `σ` are taken at stalks rather than on open sets `W_T ⊆ T` and
  `W ⊆ V^sm ∩ h⁻¹(W_T)`. The conclusion at a prime divisor `Q` meeting `W` only involves the stalks
  at the generic point `η_Q ∈ W` and at `h(η_Q) ∈ W_T`, and generators on `W`, `W_T` restrict to
  generators of these stalks, so the hypotheses are: `η_Q ∈ V^sm`, `β` generates
  `Ω^m_{𝒪_{T,h(η_Q)}/k}` and `σ` generates `Ω^d_{𝒪_{V,η_Q}/𝒪_{T,h(η_Q)}}`. The image of `σ` in
  `Ω^d_{k(V)/k(T)}` is taken through `Ω^d_{k(V)/𝒪_{T,h(η_Q)}} = Ω^d_{k(V)/k(T)}`.
* `V^sm` is Mathlib's `Scheme.Hom.smoothLocus`, which needs `LocallyOfFinitePresentation h`; the
  instances on `V` and `T` that the divisors of forms and the pull-back need are assumed (they
  follow from `V` being a normal variety and `T` a smooth variety).

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

open MMP.Mori MMP.Flips
open scoped TensorProduct

universe v

namespace RelFormAux

private theorem bijective_lift_fin_one (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Function.Bijective (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra A (Fin 1) B).compLinearMap
        fun _ => (IsScalarTower.toAlgHom A B B).toLinearMap)) := by
  have h : (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra A (Fin 1) B).compLinearMap
        fun _ => (IsScalarTower.toAlgHom A B B).toLinearMap)) =
      (PiTensorProduct.subsingletonEquiv (R := A) (s := fun _ : Fin 1 => B) 0).toLinearMap := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp
  rw [h]
  exact (PiTensorProduct.subsingletonEquiv (R := A) (s := fun _ : Fin 1 => B) 0).bijective

private theorem topFormsMap_id {k B : Type*} [CommRing k] [CommRing B] [Algebra k B] {d : ℕ}
    (x : ⋀[B]^d Ω[B⁄k]) : topFormsMap k B B d x = x := by
  have hmap : ∀ w : Ω[B⁄k], KaehlerDifferential.map k k B B w = w := by
    intro w
    have hw : w ∈ Submodule.span B (Set.range (KaehlerDifferential.D k B)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, rfl⟩ := hw
      simp [KaehlerDifferential.map_D]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hx]
  have hx : x ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B d (M := Ω[B⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [topFormsMap_ιMulti]
    congr 1
    funext i
    exact hmap (v i)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, hx]

private theorem top_iso {k : Type v} {A B : Type u} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]]
    [Algebra.FormallySmooth A B] [Module.Finite B Ω[B⁄A]] (m d : ℕ)
    (hm : ∀ p, Module.rankAtStalk (R := A) Ω[A⁄k] p = m)
    (hd : ∀ p, Module.rankAtStalk (R := B) Ω[B⁄A] p = d) :
    ∃ e : ⋀[B]^(d + m) Ω[B⁄k] ≃ₗ[B]
        (⨂[B] _ : Fin 1, B ⊗[B] ⋀[B]^d Ω[B⁄A]) ⊗[B] (B ⊗[A] ⋀[A]^m Ω[A⁄k]),
      ∀ (θ : ⋀[B]^d Ω[B⁄k]) (ω : ⋀[A]^m Ω[A⁄k]),
        ((e.symm ((⨂ₜ[B] _ : Fin 1, (1 : B) ⊗ₜ[B]
            exteriorPower.map d (KaehlerDifferential.map k A B B) θ) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] ω)) :
            ⋀[B]^(d + m) Ω[B⁄k]) : ExteriorAlgebra B Ω[B⁄k]) =
          (θ : ExteriorAlgebra B Ω[B⁄k]) * (topFormsMap k A B m ω : ExteriorAlgebra B Ω[B⁄k]) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_exteriorPower_kaehlerDifferential_tensor
    (k := k) (A := A) (C := B) (s := 1) (fun _ => B) (bijective_lift_fin_one A B) m
    (fun _ => d) hm (fun _ p => hd p)
  refine ⟨e, fun θ ω => ?_⟩
  have := he (fun _ => θ) ω
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    topFormsMap_id] at this
  exact this

/-- If `ω` spans `P` over `A`, every element of `(⨂[B] _ : Fin 1, B ⊗[B] M) ⊗[B] (B ⊗[A] P)` is
`(⨂ₜ (1 ⊗ₜ x)) ⊗ₜ (1 ⊗ₜ ω)` for some `x : M`. -/
private theorem exists_tprod_tmul_eq {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {M : Type*} [AddCommGroup M] [Module B M] {P : Type*} [AddCommGroup P] [Module A P] {ω : P}
    (hω : Submodule.span A {ω} = ⊤) (z : (⨂[B] _ : Fin 1, B ⊗[B] M) ⊗[B] (B ⊗[A] P)) :
    ∃ x : M, z = (⨂ₜ[B] _ : Fin 1, (1 : B) ⊗ₜ[B] x) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] ω) := by
  let ι₁ : M ≃ₗ[B] (⨂[B] _ : Fin 1, B ⊗[B] M) :=
    (TensorProduct.lid B M).symm.trans
      (PiTensorProduct.subsingletonEquiv (R := B) (s := fun _ : Fin 1 => B ⊗[B] M) 0).symm
  have hι : ∀ x, ι₁ x = ⨂ₜ[B] _ : Fin 1, (1 : B) ⊗ₜ[B] x := by
    intro x
    rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq,
      PiTensorProduct.subsingletonEquiv_apply_tprod]
    simp
  have hv : ∀ v : B ⊗[A] P, ∃ c : B, v = c • ((1 : B) ⊗ₜ[A] ω) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul b p =>
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hω ▸ Submodule.mem_top (x := p))
      refine ⟨a • b, ?_⟩
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨c', hc'⟩ := hy
      exact ⟨c + c', by rw [hc, hc', add_smul]⟩
  suffices h : ∃ x : M, z = ι₁ x ⊗ₜ[B] ((1 : B) ⊗ₜ[A] ω) by
    obtain ⟨x, hx⟩ := h
    exact ⟨x, by rw [hx, hι]⟩
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul u v =>
    obtain ⟨c, rfl⟩ := hv v
    refine ⟨c • ι₁.symm u, ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [ha, hb, map_add, TensorProduct.add_tmul]⟩

private theorem rankAtStalk_eq_of_finrank {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Free R M] {n : ℕ} (h : Module.finrank R M = n) (p : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) M p = n := by
  have := congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := M)) p
  simpa [h] using this

/-- `dim_L Ω_{L/K} = d` for function fields of transcendence degrees `m` and `d + m`. -/
private theorem finrank_relative {k : Type v} {K L : Type u} [Field k] [CharZero k] [Field K]
    [Field L] [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType k L] {m d : ℕ}
    (hK : (Algebra.trdeg k K).toNat = m) (hL : (Algebra.trdeg k L).toNat = d + m) :
    Module.finrank L Ω[L⁄K] = d := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp k K L
  have hadd := trdeg_add_eq k K (A := L)
  have hlt : Algebra.trdeg k L < Cardinal.aleph0 := trdeg_lt_aleph0 (K := k) (L := L)
  have hlt' := Cardinal.add_lt_aleph0_iff.mp (by rw [hadd]; exact hlt)
  rw [finrank_kaehlerDifferential_eq_trdeg K L]
  have := congrArg Cardinal.toNat hadd
  rw [Cardinal.toNat_add hlt'.1 hlt'.2, hK, hL] at this
  omega

set_option synthInstance.maxHeartbeats 400000 in
/-- Over fields `K ⊆ L` of transcendence degrees `m` and `d + m` over `k`, every top form on `L` is
a wedge `θ ∧ ω` with `ω ≠ 0` a top form of `K`, and the wedge `θ ∧ ω` only depends on the image of
`θ` in `Ω^d_{L/K}`. -/
private theorem generic_key {k : Type v} {K L : Type u} [Field k] [CharZero k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [Algebra.EssFiniteType k K] [Algebra.EssFiniteType k L] {m d : ℕ}
    (hK : (Algebra.trdeg k K).toNat = m) (hL : (Algebra.trdeg k L).toNat = d + m) :
    (∀ ω : ⋀[K]^m Ω[K⁄k], ω ≠ 0 → ∀ Ω : ⋀[L]^(d + m) Ω[L⁄k], ∃ θ : ⋀[L]^d Ω[L⁄k],
        (θ : ExteriorAlgebra L Ω[L⁄k]) * (topFormsMap k K L m ω : ExteriorAlgebra L Ω[L⁄k]) =
          (Ω : ExteriorAlgebra L Ω[L⁄k])) ∧
    (∀ (θ : ⋀[L]^d Ω[L⁄k]) (ω : ⋀[K]^m Ω[K⁄k]),
        exteriorPower.map d (KaehlerDifferential.map k K L L) θ = 0 →
        (θ : ExteriorAlgebra L Ω[L⁄k]) * (topFormsMap k K L m ω : ExteriorAlgebra L Ω[L⁄k]) =
          0) := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp k K L
  haveI : Module.Finite K Ω[K⁄k] := KaehlerDifferential.finite k K
  haveI : Module.Finite L Ω[L⁄K] := KaehlerDifferential.finite K L
  haveI : Algebra.FormallySmooth K L := Algebra.FormallySmooth.of_perfectField
  have hΩK : Module.finrank K Ω[K⁄k] = m :=
    (finrank_kaehlerDifferential_eq_trdeg k K).trans hK
  have hΩL : Module.finrank L Ω[L⁄K] = d := finrank_relative hK hL
  obtain ⟨e, he⟩ := top_iso (k := k) (A := K) (B := L) m d (rankAtStalk_eq_of_finrank hΩK)
    (rankAtStalk_eq_of_finrank hΩL)
  refine ⟨fun ω hω Ω => ?_, fun θ ω hθ => ?_⟩
  · have hfin : Module.finrank K (⋀[K]^m Ω[K⁄k]) = 1 := by
      rw [exteriorPower.finrank_eq, hΩK, Nat.choose_self]
    have hspan : Submodule.span K {ω} = ⊤ := by
      refine eq_top_iff.mpr fun w _ => ?_
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ω hω).mp hfin w
      exact Submodule.mem_span_singleton.mpr ⟨c, hc⟩
    obtain ⟨x, hx⟩ := exists_tprod_tmul_eq (A := K) (B := L) hspan (e Ω)
    obtain ⟨θ, hθ⟩ := exteriorPower.map_surjective (KaehlerDifferential.map_surjective k K L) x
    refine ⟨θ, ?_⟩
    have := he θ ω
    rw [hθ, ← hx, e.symm_apply_apply] at this
    exact this.symm
  · have h1 := he θ ω
    have h2 : (⨂ₜ[L] _ : Fin 1, (1 : L) ⊗ₜ[L]
        exteriorPower.map d (KaehlerDifferential.map k K L L) θ) = 0 := by
      rw [hθ]
      have : (fun _ : Fin 1 => (1 : L) ⊗ₜ[L] (0 : ⋀[L]^d Ω[L⁄K])) = 0 :=
        funext fun _ => TensorProduct.tmul_zero _ _
      rw [this]
      exact MultilinearMap.map_zero _
    have h3 : e.symm 0 = 0 := e.symm.map_zero
    rw [h2, TensorProduct.zero_tmul, h3, Submodule.coe_zero] at h1
    exact h1.symm

section Compat

variable {k : Type v} {A B K L : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing K]
  [CommRing L] [Algebra k A] [Algebra k B] [Algebra k K] [Algebra k L] [Algebra A B]
  [Algebra A K] [Algebra A L] [Algebra B L] [Algebra K L]
  [IsScalarTower k A B] [IsScalarTower k A K] [IsScalarTower k B L] [IsScalarTower A B L]
  [IsScalarTower A K L] [IsScalarTower k K L]

private noncomputable def algHomToExt : ExteriorAlgebra B Ω[B⁄k] →ₐ[B] ExteriorAlgebra L Ω[L⁄k] :=
  ExteriorAlgebra.lift B ⟨((ExteriorAlgebra.ι L (M := Ω[L⁄k])).restrictScalars B).comp
    (KaehlerDifferential.map k k B L), fun m => by
      simp⟩

private theorem algHomToExt_ι (w : Ω[B⁄k]) :
    algHomToExt (k := k) (B := B) (L := L) (ExteriorAlgebra.ι B w) =
      ExteriorAlgebra.ι L (KaehlerDifferential.map k k B L w) := by
  simp [algHomToExt]

private theorem coe_topFormsMap_eq {n : ℕ} (w : ⋀[B]^n Ω[B⁄k]) :
    (topFormsMap k B L n w : ExteriorAlgebra L Ω[L⁄k]) =
      algHomToExt (k := k) (B := B) (L := L) (w : ExteriorAlgebra B Ω[B⁄k]) := by
  have hw : w ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B n (M := Ω[B⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [topFormsMap_ιMulti, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    congr 2
    funext i
    simp [algHomToExt_ι]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, Submodule.coe_add, Submodule.coe_add, map_add, hx, hy]
  | smul a x _ hx =>
    rw [map_smul, Submodule.coe_smul_of_tower, hx, Submodule.coe_smul_of_tower, map_smul]

private theorem coe_topFormsMap_mul {p q : ℕ} (x : ⋀[B]^p Ω[B⁄k]) (y : ⋀[B]^q Ω[B⁄k])
    (z : ⋀[B]^(p + q) Ω[B⁄k]) (hz : (z : ExteriorAlgebra B Ω[B⁄k]) = x * y) :
    (topFormsMap k B L (p + q) z : ExteriorAlgebra L Ω[L⁄k]) =
      (topFormsMap k B L p x : ExteriorAlgebra L Ω[L⁄k]) *
        (topFormsMap k B L q y : ExteriorAlgebra L Ω[L⁄k]) := by
  rw [coe_topFormsMap_eq, coe_topFormsMap_eq, coe_topFormsMap_eq, hz, map_mul]

variable [IsScalarTower k A L]

private theorem kaehler_map_comp (w : Ω[A⁄k]) :
    KaehlerDifferential.map k k K L (KaehlerDifferential.map k k A K w) =
      KaehlerDifferential.map k k A L w := by
  have hw : w ∈ Submodule.span A (Set.range (KaehlerDifferential.D k A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, rfl⟩ := hw
    simp only [KaehlerDifferential.map_D]
    rw [← IsScalarTower.algebraMap_apply A K L x]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x _ hx =>
    simp only [map_smul, LinearMap.map_smul_of_tower, hx]

private theorem topFormsMap_comp {n : ℕ} (w : ⋀[A]^n Ω[A⁄k]) :
    topFormsMap k K L n (topFormsMap k A K n w) = topFormsMap k A L n w := by
  have hw : w ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n (M := Ω[A⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    simp only [topFormsMap_ιMulti, kaehler_map_comp]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x _ hx =>
    simp only [map_smul, LinearMap.map_smul_of_tower, hx]

private theorem kaehler_compat (w : Ω[B⁄k]) :
    KaehlerDifferential.map k K L L (KaehlerDifferential.map k k B L w) =
      KaehlerDifferential.map A K L L (KaehlerDifferential.map A A B L
        (KaehlerDifferential.map k A B B w)) := by
  have hw : w ∈ Submodule.span B (Set.range (KaehlerDifferential.D k B)) := by
    rw [KaehlerDifferential.span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, rfl⟩ := hw
    simp [KaehlerDifferential.map_D]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  | smul a x _ hx =>
    simp only [map_smul, LinearMap.map_smul_of_tower, hx]

private theorem exteriorPower_map_compat {d : ℕ} (σ : ⋀[B]^d Ω[B⁄k]) :
    exteriorPower.map d (KaehlerDifferential.map k K L L) (topFormsMap k B L d σ) =
      exteriorPower.map d (KaehlerDifferential.map A K L L)
        (topFormsMap A B L d (exteriorPower.map d (KaehlerDifferential.map k A B B) σ)) := by
  have hw : σ ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B d (M := Ω[B⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    simp only [topFormsMap_ιMulti, exteriorPower.map_apply_ιMulti]
    congr 1
    funext i
    exact kaehler_compat (A := A) (K := K) (v i)
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx =>
    simp only [map_smul, LinearMap.map_smul_of_tower, hx]

set_option synthInstance.maxHeartbeats 400000 in
/-- A generator of `Ω^{d+m}_{B/k}` whose image in `L` is the wedge of the lifts of generators, and
the expression of a wedge `θ ∧ ω` through it. -/
private theorem local_forms
    [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]]
    [Algebra.FormallySmooth A B] [Module.Finite B Ω[B⁄A]] {m d : ℕ}
    (hm : ∀ p, Module.rankAtStalk (R := A) Ω[A⁄k] p = m)
    (hd : ∀ p, Module.rankAtStalk (R := B) Ω[B⁄A] p = d)
    (hU : ∀ (θ : ⋀[L]^d Ω[L⁄k]) (ω : ⋀[K]^m Ω[K⁄k]),
        exteriorPower.map d (KaehlerDifferential.map k K L L) θ = 0 →
        (θ : ExteriorAlgebra L Ω[L⁄k]) * (topFormsMap k K L m ω : ExteriorAlgebra L Ω[L⁄k]) = 0)
    (θ : ⋀[L]^d Ω[L⁄k]) (ω : ⋀[K]^m Ω[K⁄k]) (Ω' : ⋀[L]^(d + m) Ω[L⁄k])
    (hΩ : (θ : ExteriorAlgebra L Ω[L⁄k]) * (topFormsMap k K L m ω : ExteriorAlgebra L Ω[L⁄k]) =
      (Ω' : ExteriorAlgebra L Ω[L⁄k]))
    (β : ⋀[A]^m Ω[A⁄k]) (hβ : Submodule.span A {β} = ⊤)
    (σ : ⋀[B]^d Ω[B⁄A]) (hσ : Submodule.span B {σ} = ⊤) (a : L) (g : K)
    (hθ : exteriorPower.map d (KaehlerDifferential.map k K L L) θ =
      a • exteriorPower.map d (KaehlerDifferential.map A K L L) (topFormsMap A B L d σ))
    (hω : ω = g • topFormsMap k A K m β) :
    ∃ τ : ⋀[B]^(d + m) Ω[B⁄k], Submodule.span B {τ} = ⊤ ∧
      (Ω' : ExteriorAlgebra L Ω[L⁄k]) =
        (a * algebraMap K L g) • (topFormsMap k B L (d + m) τ : ExteriorAlgebra L Ω[L⁄k]) := by
  obtain ⟨e, he⟩ := top_iso (k := k) (A := A) (B := B) m d hm hd
  obtain ⟨σ', hσ'⟩ := exteriorPower.map_surjective (KaehlerDifferential.map_surjective k A B) σ
  refine ⟨e.symm ((⨂ₜ[B] _ : Fin 1, (1 : B) ⊗ₜ[B] σ) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] β)), ?_, ?_⟩
  · refine eq_top_iff.mpr fun τ' _ => ?_
    obtain ⟨x, hx⟩ := exists_tprod_tmul_eq (A := A) (B := B) hβ (e τ')
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hσ ▸ Submodule.mem_top (x := x))
    have h1 : (⨂ₜ[B] _ : Fin 1, (1 : B) ⊗ₜ[B] (c • σ)) =
        c • ⨂ₜ[B] _ : Fin 1, (1 : B) ⊗ₜ[B] σ := by
      have e1 : ((1 : B) ⊗ₜ[B] (c • σ) : B ⊗[B] ⋀[B]^d Ω[B⁄A]) = c • ((1 : B) ⊗ₜ[B] σ) :=
        TensorProduct.tmul_smul c 1 σ
      have := (PiTensorProduct.tprod B
        (s := fun _ : Fin 1 => B ⊗[B] ⋀[B]^d Ω[B⁄A])).map_smul_univ
        (fun _ => c) (fun _ => (1 : B) ⊗ₜ[B] σ)
      simp only [Fin.prod_univ_one] at this
      simp only [e1]
      exact this
    have h3 : e τ' = c • ((⨂ₜ[B] _ : Fin 1, (1 : B) ⊗ₜ[B] σ) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] β)) := by
      rw [hx, h1, TensorProduct.smul_tmul']
    have h2 : τ' = c • e.symm ((⨂ₜ[B] _ : Fin 1, (1 : B) ⊗ₜ[B] σ) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] β)) := by
      have := congrArg e.symm h3
      rwa [e.symm_apply_apply, e.symm.map_smul] at this
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · have hτ := he σ' β
    rw [hσ'] at hτ
    have hL := coe_topFormsMap_mul (k := k) (B := B) (L := L) σ' (topFormsMap k A B m β)
      (e.symm ((⨂ₜ[B] _ : Fin 1, (1 : B) ⊗ₜ[B] σ) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] β))) hτ
    rw [topFormsMap_comp (k := k) (A := A) (K := B) (L := L)] at hL
    have hσL : exteriorPower.map d (KaehlerDifferential.map k K L L) (topFormsMap k B L d σ') =
        exteriorPower.map d (KaehlerDifferential.map A K L L) (topFormsMap A B L d σ) := by
      rw [exteriorPower_map_compat (A := A) (K := K), hσ']
    have hθ' : exteriorPower.map d (KaehlerDifferential.map k K L L)
        (θ - a • topFormsMap k B L d σ') = 0 := by
      rw [map_sub, hθ, map_smul, hσL, sub_self]
    have hdiff := hU _ ω hθ'
    rw [Submodule.coe_sub, sub_mul, sub_eq_zero] at hdiff
    have hpb : (topFormsMap k K L m ω : ExteriorAlgebra L Ω[L⁄k]) =
        algebraMap K L g • (topFormsMap k A L m β : ExteriorAlgebra L Ω[L⁄k]) := by
      rw [hω, map_smul, topFormsMap_comp (k := k) (A := A) (K := K) (L := L),
        Submodule.coe_smul_of_tower, algebraMap_smul]
    rw [← hΩ, hdiff, hpb, hL, Submodule.coe_smul, smul_mul_assoc, mul_smul_comm, smul_smul]

end Compat

/-- The coordinate of the `1`-canonical form `c • σ̄` along `σ̄` is `c`. -/
private theorem formCoeff_tprod_smul {k : Type*} [Field k] {A K : Type*} [CommRing A]
    [Algebra k A] [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
    {n : ℕ} {σ : ⋀[A]^n Ω[A⁄k]} (hσ : Submodule.span A {σ} = ⊤)
    (h0 : topFormsMap k A K n σ ≠ 0) (c : K) :
    formCoeff (m := 1) A hσ h0
      (PiTensorProduct.tprod K (fun _ : Fin 1 => c • topFormsMap k A K n σ) :
        ⨂[K]^1 (⋀[K]^n Ω[K⁄k])) = c := by
  have h1 : (PiTensorProduct.tprod K (fun _ : Fin 1 => c • topFormsMap k A K n σ) :
        ⨂[K]^1 (⋀[K]^n Ω[K⁄k])) =
      c • ZTensorPower.basis (topFormsBasis A hσ h0) 1 () := by
    change _ = c • ((ZTensorPower.basis (topFormsBasis A hσ h0) (.ofNat 1) () :
      ⨂[K]^1 (⋀[K]^n Ω[K⁄k])))
    rw [ZTensorPower.basis_ofNat, topFormsBasis_apply]
    have e := tprod_const_smul (n := 1) c (topFormsMap k A K n σ)
    rw [pow_one] at e
    exact e
  change (ZTensorPower.basis (topFormsBasis A hσ h0) 1).repr
    (PiTensorProduct.tprod K (fun _ : Fin 1 => c • topFormsMap k A K n σ) :
        ⨂[K]^1 (⋀[K]^n Ω[K⁄k])) () = c
  rw [h1]
  simp

/-- **Algebraic Hartogs for the function field.** A nonzero rational function with no zero or pole
along any prime divisor through `y` is the image of a unit of the local ring at `y`. -/
private theorem exists_unit_algebraMap_eq {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] (y : Y) (w : Y.functionField) (hw : w ≠ 0)
    (h : ∀ E : MMP.Mori.PrimeDivisor Y, y ∈ E.support → Y.ord w E.genericPoint = 0) :
    ∃ a : (Y.presheaf.stalk y)ˣ,
      algebraMap (Y.presheaf.stalk y) Y.functionField (a : Y.presheaf.stalk y) = w := by
  let φ : (RationalFunctions Y)ˣ :=
    Units.map ((rationalFunctionsEquivFunctionField Y).symm :
      Y.functionField →+* RationalFunctions Y).toMonoidHom (Units.mk0 w hw)
  have hφ : ((φ : (RationalFunctions Y)ˣ) : RationalFunctions Y) =
      (rationalFunctionsEquivFunctionField Y).symm w := rfl
  obtain ⟨a, ha⟩ := exists_unit_stalk_of_forall_ord_eq_zero (mem_pointComponent y) φ
    (fun E hE => by
      rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' E φ,
        hφ, RingEquiv.apply_symm_apply]
      exact h E hE)
  refine ⟨a, ?_⟩
  have hsp : componentGenericPoint Y (pointComponent y) ⤳ y :=
    (isGenericPoint_componentGenericPoint Y (pointComponent y)).specializes
      (mem_pointComponent y)
  rw [← MMP.Mori.algebraMap_stalkSpecializes hsp a.val]
  have e1 : (Y.presheaf.stalkSpecializes hsp).hom a.val =
      ((φ : (RationalFunctions Y)ˣ) : RationalFunctions Y) (pointComponent y) := ha
  rw [e1, hφ]
  exact Helpers_lem_voc_sections_non_positive.stalkSpecializes_rationalFunctionsEquivFunctionField_symm
    (pointComponent y) w

/-- The order of a rational top form along a prime divisor, from a generator of the local ring. -/
private theorem ordForm_eq_ord_of_smul {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {sX : X ⟶ Spec (.of k)} (E : MMP.Mori.PrimeDivisor X) {n : ℕ}
    (ω : RationalTopForms sX n) :
    letI := stalkAlgebra sX E.genericPoint
    letI := functionFieldAlgebra sX
    haveI := isScalarTower_stalk_functionField sX E.genericPoint
    ∀ (σ : ⋀[E.localRing]^n Ω[E.localRing⁄k]) (hσ : Submodule.span E.localRing {σ} = ⊤)
      (h0 : topFormsMap k E.localRing X.functionField n σ ≠ 0) (c : X.functionField),
      ω = c • topFormsMap k E.localRing X.functionField n σ →
      E.ordForm (ω.toPluriForms sX) = X.ord c E.genericPoint := by
  letI := stalkAlgebra sX E.genericPoint
  letI := functionFieldAlgebra sX
  haveI := isScalarTower_stalk_functionField sX E.genericPoint
  intro σ hσ h0 c hω
  rw [PrimeDivisor.ordForm_eq E _ hσ h0]
  congr 1
  have h1 : ω.toPluriForms sX = PiTensorProduct.tprod X.functionField
      (fun _ : Fin 1 => c • topFormsMap k E.localRing X.functionField n σ) := by
    change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 => (ω : ⋀[X.functionField]^n
      Ω[X.functionField⁄k])) = _
    rw [← hω]
    try rfl
  rw [h1]
  exact formCoeff_tprod_smul hσ h0 c

/-- The order of a rational top form along a prime divisor through `t`, from a generator of the
top forms of the local ring at `t`. -/
private theorem ordForm_eq_ord_of_stalk_generator {k : Type u} [Field k] {T : Scheme.{u}}
    [IsIntegral T] [IsLocallyNoetherian T] {sT : T ⟶ Spec (.of k)}
    (E : MMP.Mori.PrimeDivisor T) {t : T} (hspec : E.genericPoint ⤳ t) {m : ℕ}
    (ωT : RationalTopForms sT m) (hωT0 : ωT ≠ 0) :
    letI := stalkAlgebra sT t
    letI := functionFieldAlgebra sT
    haveI := isScalarTower_stalk_functionField sT t
    ∀ (β : ⋀[T.presheaf.stalk t]^m Ω[T.presheaf.stalk t⁄k]),
      Submodule.span (T.presheaf.stalk t) {β} = ⊤ → ∀ g : T.functionField,
      ωT = g • topFormsMap k (T.presheaf.stalk t) T.functionField m β →
      E.ordForm (ωT.toPluriForms sT) = T.ord g E.genericPoint := by
  letI := stalkAlgebra sT t
  letI := functionFieldAlgebra sT
  haveI := isScalarTower_stalk_functionField sT t
  intro β hβ g hg
  letI := stalkAlgebra sT E.genericPoint
  haveI := isScalarTower_stalk_functionField sT E.genericPoint
  letI : Algebra (T.presheaf.stalk t) E.localRing :=
    (T.presheaf.stalkSpecializes hspec).hom.toAlgebra
  have hinj : Function.Injective (algebraMap E.localRing T.functionField) :=
    IsFractionRing.injective _ _
  haveI : IsScalarTower (T.presheaf.stalk t) E.localRing T.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (MMP.Mori.algebraMap_stalkSpecializes hspec a).symm
  haveI : IsScalarTower k (T.presheaf.stalk t) E.localRing :=
    IsScalarTower.of_algebraMap_eq fun x => hinj (by
      rw [← IsScalarTower.algebraMap_apply k E.localRing T.functionField x,
        ← IsScalarTower.algebraMap_apply (T.presheaf.stalk t) E.localRing T.functionField,
        ← IsScalarTower.algebraMap_apply k (T.presheaf.stalk t) T.functionField x])
  obtain ⟨q, hq⟩ : E.genericPoint ∈ Set.range (T.fromSpecStalk t) := by
    rw [Scheme.range_fromSpecStalk]
    exact hspec
  haveI : IsLocalization.AtPrime E.localRing q.asIdeal :=
    Stacks.Chow.isLocalization_stalk_of_specializes hspec q hq
  have hβE := span_singleton_topFormsMap (k := k) (A := T.presheaf.stalk t) (K := E.localRing)
    (d := m) q.asIdeal.primeCompl hβ
  have hcomp := topFormsMap_comp (k := k) (A := T.presheaf.stalk t) (K := E.localRing)
    (L := T.functionField) (n := m) β
  have h0 : topFormsMap k E.localRing T.functionField m
      (topFormsMap k (T.presheaf.stalk t) E.localRing m β) ≠ 0 := by
    rw [hcomp]
    intro h0
    apply hωT0
    rw [hg, h0, smul_zero]
    try rfl
  exact ordForm_eq_ord_of_smul E ωT _ hβE h0 g (hg.trans (by rw [hcomp]))

/-- The coefficient along `Q` of the pull-back of `div(ω_T)` is the order of the pull-back of `g`,
for `ω_T = g β` with `β` a generator of the top forms of the local ring at `h(η_Q)`. -/
private theorem coeff_pullback_eq_ord {k : Type u} [Field k] {T V : Scheme.{u}}
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (h : V ⟶ T) [IsDominant h] {m : ℕ} (ωT : RationalTopForms sT m) (hωT0 : ωT ≠ 0)
    (hωT : (divisorOfForm (ωT.toPluriForms sT)).IsCartier) (Q : MMP.Mori.PrimeDivisor V) :
    letI := stalkAlgebra sT (h Q.genericPoint)
    letI := functionFieldAlgebra sT
    haveI := isScalarTower_stalk_functionField sT (h Q.genericPoint)
    ∀ (β : ⋀[T.presheaf.stalk (h Q.genericPoint)]^m
        Ω[T.presheaf.stalk (h Q.genericPoint)⁄k]),
      Submodule.span (T.presheaf.stalk (h Q.genericPoint)) {β} = ⊤ → ∀ g : T.functionField,
      ωT = g • topFormsMap k (T.presheaf.stalk (h Q.genericPoint)) T.functionField m β →
      ((divisorOfForm (ωT.toPluriForms sT)).pullback hωT
        (map_componentGenericPoint_notMem_supp_of_isDominant h _)).coeff Q =
        V.ord (functionFieldMap h g) Q.genericPoint := by
  letI := stalkAlgebra sT (h Q.genericPoint)
  letI := functionFieldAlgebra sT
  haveI := isScalarTower_stalk_functionField sT (h Q.genericPoint)
  intro β hβ g hg
  have hpb := Divisor.isPullback_pullback hωT
    (map_componentGenericPoint_notMem_supp_of_isDominant h (divisorOfForm (ωT.toPluriForms sT)))
  obtain ⟨U, hU, ψ, hψ⟩ := hωT (h Q.genericPoint)
  rw [Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' h hpb hψ Q hU]
  have hψK0 : rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T) ≠ 0 :=
    (ψ.isUnit.map (rationalFunctionsEquivFunctionField T)).ne_zero
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hωT0
    rw [hg, zero_smul]
    try rfl
  have hw0 : rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T) / g ≠ 0 :=
    div_ne_zero hψK0 hg0
  obtain ⟨a, ha⟩ := exists_unit_algebraMap_eq (h Q.genericPoint)
    (rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T) / g) hw0 (fun E hE => by
      have hspec : E.genericPoint ⤳ h Q.genericPoint := by
        rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact hE
      have h1 := hψ E ⟨_, hE, hU⟩
      rw [coeff_divisorOfForm,
        ordForm_eq_ord_of_stalk_generator E hspec ωT hωT0 β hβ g hg,
        Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField'] at h1
      have h2 := Scheme.ord_mul (x := E.genericPoint) hw0 hg0
      rw [div_mul_cancel₀ _ hg0] at h2
      omega)
  have hψ_eq : rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T) =
      g * algebraMap (T.presheaf.stalk (h Q.genericPoint)) T.functionField (a : _) := by
    rw [ha]
    field_simp
  have hfa : functionFieldMap h (algebraMap (T.presheaf.stalk (h Q.genericPoint))
      T.functionField (a : _)) ≠ 0 := by
    rw [functionFieldMap_algebraMap_stalk]
    exact (a.isUnit.map _).map _ |>.ne_zero
  have hfg : functionFieldMap h g ≠ 0 := (map_ne_zero_iff _ (functionFieldMap h).injective).mpr hg0
  have hord : V.ord (functionFieldMap h (algebraMap (T.presheaf.stalk (h Q.genericPoint))
      T.functionField (a : _))) Q.genericPoint = 0 := by
    rw [functionFieldMap_algebraMap_stalk]
    exact Q.ord_algebraMap_of_isUnit (a.isUnit.map _)
  rw [hψ_eq, map_mul, Scheme.ord_mul hfg hfa, hord, add_zero]

/-- The relative differentials of a formally smooth local homomorphism of domains with fraction
fields `K ⊆ L` are free of rank `dim_L Ω_{L/K}`. -/
private theorem finrank_local_relative {A B K L : Type u} [CommRing A] [IsDomain A] [CommRing B]
    [IsDomain B] [IsLocalRing B] [Field K] [Field L] [Algebra A B] [Algebra A K] [Algebra A L]
    [Algebra B L] [Algebra K L] [IsScalarTower A B L] [IsScalarTower A K L]
    [IsFractionRing A K] [IsFractionRing B L] [Algebra.FormallySmooth A B]
    [Module.Finite B Ω[B⁄A]] {d : ℕ} (hd : Module.finrank L Ω[L⁄K] = d) :
    Module.Free B Ω[B⁄A] ∧ Module.finrank B Ω[B⁄A] = d := by
  haveI : Module.Projective B Ω[B⁄A] := inferInstance
  haveI : Module.Free B Ω[B⁄A] := Module.free_of_flat_of_isLocalRing
  refine ⟨inferInstance, ?_⟩
  rw [← finrank_kaehlerDifferential_eq_of_isFractionRing (k := A) (A := B) (K := L)]
  have hbij : Function.Bijective (KaehlerDifferential.map A K L L) := by
    refine ⟨?_, KaehlerDifferential.map_surjective A K L⟩
    haveI : Algebra.FormallyUnramified A K :=
      Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A)
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨y, rfl⟩ := ((KaehlerDifferential.exact_mapBaseChange_map A K L) x).mp hx
    have : Subsingleton (L ⊗[K] Ω[K⁄A]) := inferInstance
    rw [Subsingleton.elim y 0, map_zero]
  rw [(LinearEquiv.ofBijective _ hbij).finrank_eq, hd]

/-- The local rings of a smooth variety of dimension `m` have free finite differentials of
rank `m`. -/
private theorem stalk_kaehler_T {k : Type u} [Field k] [CharZero k] {T : Scheme.{u}}
    [IsIntegral T] {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {m : ℕ}
    (hTdim : topologicalKrullDim T = m) (hsm : MMP.Mori.IsSmoothScheme sT)
    (hvar : AlgebraicGeometry.IsVariety k sT) (t : T) :
    letI := stalkAlgebra sT t
    Module.Free (T.presheaf.stalk t) Ω[(T.presheaf.stalk t)⁄k] ∧
      Module.Finite (T.presheaf.stalk t) Ω[(T.presheaf.stalk t)⁄k] ∧
      Module.finrank (T.presheaf.stalk t) Ω[(T.presheaf.stalk t)⁄k] = m := by
  letI := stalkAlgebra sT t
  letI := functionFieldAlgebra sT
  haveI := isScalarTower_stalk_functionField sT t
  haveI : MMP.Mori.IsVariety k sT := hvar
  haveI : Smooth sT := (MMP.Mori.isSmoothScheme_iff sT).mp hsm
  haveI := MMP.Intersection.smoothOfRelativeDimension_of_isVariety sT m hTdim
  obtain ⟨-, hfree, hfin⟩ :=
    MMP.FourfoldProofs.FractionalLogComplexProof.formallySmooth_free_finite_stalk sT (m := m) t
  refine ⟨hfree, hfin, ?_⟩
  haveI := essFiniteType_functionField (sX := sT)
  rw [← finrank_kaehlerDifferential_eq_of_isFractionRing (K := T.functionField),
    finrank_kaehlerDifferential_eq_trdeg k T.functionField,
    toNat_trdeg_functionField_of_topologicalKrullDim_eq hTdim]

/-- The coefficient of a prime divisor `Q` in the relative canonical divisor is the order of the
coefficient `a` of the relative form, given the generic-fibre factorization `hU`. -/
public theorem coeff_relativeCanonical_eq_ord
    {k : Type u} [Field k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h] [LocallyOfFiniteType (h ≫ sT)]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {ΩV : RationalTopForms (h ≫ sT) (d + m)} (hΩV : ΩV ≠ 0)
    {ωT : RationalTopForms sT m} (hωT0 : ωT ≠ 0)
    (hωT : (divisorOfForm (ωT.toPluriForms sT)).IsCartier) :
    letI := functionFieldAlgebra sT
    letI := functionFieldAlgebra (h ≫ sT)
    letI := functionFieldMapAlgebra h
    haveI := isScalarTower_functionFieldMap sT h
    (∀ (θ : ⋀[V.functionField]^d Ω[V.functionField⁄k]) (ω : ⋀[T.functionField]^m Ω[T.functionField⁄k]),
        exteriorPower.map d
            (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ = 0 →
          (θ : ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) *
              (topFormsMap k T.functionField V.functionField m ω :
                ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) = 0) →
      ∀ θ : ⋀[V.functionField]^d Ω[V.functionField⁄k],
        (θ : ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) *
            (topFormsMap k T.functionField V.functionField m ωT :
              ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) =
          ((show ⋀[V.functionField]^(d + m) Ω[V.functionField⁄k] from ΩV) :
            ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) →
      ∀ (Q : Mori.PrimeDivisor V), Q.genericPoint ∈ h.smoothLocus →
        letI := stalkAlgebra sT (h Q.genericPoint)
        haveI := isScalarTower_stalk_functionField sT (h Q.genericPoint)
        letI : Algebra (T.presheaf.stalk (h Q.genericPoint)) Q.localRing :=
          (h.stalkMap Q.genericPoint).hom.toAlgebra
        letI : Algebra (T.presheaf.stalk (h Q.genericPoint)) V.functionField :=
          ((algebraMap Q.localRing V.functionField).comp
            (algebraMap (T.presheaf.stalk (h Q.genericPoint)) Q.localRing)).toAlgebra
        haveI : IsScalarTower (T.presheaf.stalk (h Q.genericPoint)) Q.localRing
            V.functionField := IsScalarTower.of_algebraMap_eq' rfl
        haveI : IsScalarTower (T.presheaf.stalk (h Q.genericPoint)) T.functionField
            V.functionField := IsScalarTower.of_algebraMap_eq fun a =>
          (functionFieldMap_algebraMap_stalk h Q.genericPoint a).symm
        ∀ (β : ⋀[T.presheaf.stalk (h Q.genericPoint)]^m
            Ω[T.presheaf.stalk (h Q.genericPoint)⁄k]),
          Submodule.span (T.presheaf.stalk (h Q.genericPoint)) {β} = ⊤ →
        ∀ (σ : ⋀[Q.localRing]^d Ω[Q.localRing⁄T.presheaf.stalk (h Q.genericPoint)]),
          Submodule.span Q.localRing {σ} = ⊤ →
        ∀ (a : V.functionField) (g : T.functionField),
          exteriorPower.map d
              (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ =
            a • exteriorPower.map d
              (KaehlerDifferential.map (T.presheaf.stalk (h Q.genericPoint)) T.functionField
                V.functionField V.functionField)
              (topFormsMap (T.presheaf.stalk (h Q.genericPoint)) Q.localRing V.functionField
                d σ) →
          ωT = g • topFormsMap k (T.presheaf.stalk (h Q.genericPoint)) T.functionField m β →
          (divisorOfForm (ΩV.toPluriForms (h ≫ sT)) -
              (divisorOfForm (ωT.toPluriForms sT)).pullback hωT
                (map_componentGenericPoint_notMem_supp_of_isDominant h _)).coeff Q =
            V.ord a Q.genericPoint := by
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldMapAlgebra h
  haveI := isScalarTower_functionFieldMap sT h
  have hK : (Algebra.trdeg k T.functionField).toNat = m :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sT) hTdim
  have hL : (Algebra.trdeg k V.functionField).toNat = d + m :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := h ≫ sT) hVdim
  haveI := essFiniteType_functionField (sX := sT)
  haveI := essFiniteType_functionField (sX := h ≫ sT)
  intro hU θ hθ Q hQ β hβ σ hσ a g hθa hωg
  letI := stalkAlgebra sT (h Q.genericPoint)
  haveI := isScalarTower_stalk_functionField sT (h Q.genericPoint)
  letI : Algebra (T.presheaf.stalk (h Q.genericPoint)) Q.localRing :=
    (h.stalkMap Q.genericPoint).hom.toAlgebra
  letI : Algebra (T.presheaf.stalk (h Q.genericPoint)) V.functionField :=
    ((algebraMap Q.localRing V.functionField).comp
      (algebraMap (T.presheaf.stalk (h Q.genericPoint)) Q.localRing)).toAlgebra
  haveI : IsScalarTower (T.presheaf.stalk (h Q.genericPoint)) Q.localRing
      V.functionField := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower (T.presheaf.stalk (h Q.genericPoint)) T.functionField
      V.functionField := IsScalarTower.of_algebraMap_eq fun a =>
    (functionFieldMap_algebraMap_stalk h Q.genericPoint a).symm
  letI : Algebra k Q.localRing := stalkAlgebra (h ≫ sT) Q.genericPoint
  haveI : IsScalarTower k Q.localRing V.functionField :=
    isScalarTower_stalk_functionField (h ≫ sT) Q.genericPoint
  haveI : IsScalarTower k (T.presheaf.stalk (h Q.genericPoint)) V.functionField :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply k T.functionField V.functionField x,
        IsScalarTower.algebraMap_apply k (T.presheaf.stalk (h Q.genericPoint)) T.functionField x,
        IsScalarTower.algebraMap_apply (T.presheaf.stalk (h Q.genericPoint)) T.functionField
          V.functionField]
  haveI : IsScalarTower k (T.presheaf.stalk (h Q.genericPoint)) Q.localRing :=
    IsScalarTower.of_algebraMap_eq fun x =>
      IsFractionRing.injective Q.localRing V.functionField (by
        rw [← IsScalarTower.algebraMap_apply k Q.localRing V.functionField x,
          ← IsScalarTower.algebraMap_apply (T.presheaf.stalk (h Q.genericPoint)) Q.localRing
            V.functionField,
          ← IsScalarTower.algebraMap_apply k (T.presheaf.stalk (h Q.genericPoint))
            V.functionField x])
  obtain ⟨hAfree, hAfin, hAfr⟩ := RelFormAux.stalk_kaehler_T hTdim
    hh.isSNCPair.isSmoothScheme hh.isSNCPair.isVariety (h Q.genericPoint)
  haveI := hAfree
  haveI := hAfin
  haveI : Algebra.FormallySmooth (T.presheaf.stalk (h Q.genericPoint)) Q.localRing :=
    Scheme.Hom.mem_smoothLocus.mp hQ
  haveI : Algebra.EssFiniteType (T.presheaf.stalk (h Q.genericPoint)) Q.localRing :=
    LocallyOfFiniteType.stalkMap h Q.genericPoint
  haveI : Module.Finite Q.localRing Ω[Q.localRing⁄T.presheaf.stalk (h Q.genericPoint)] :=
    KaehlerDifferential.finite _ _
  obtain ⟨hBfree, hBfr⟩ := RelFormAux.finrank_local_relative
    (A := T.presheaf.stalk (h Q.genericPoint)) (B := Q.localRing) (K := T.functionField)
    (L := V.functionField) (RelFormAux.finrank_relative hK hL)
  obtain ⟨τ, hτ, hΩτ⟩ := RelFormAux.local_forms (k := k)
    (A := T.presheaf.stalk (h Q.genericPoint)) (B := Q.localRing) (K := T.functionField)
    (L := V.functionField) (RelFormAux.rankAtStalk_eq_of_finrank hAfr)
    (RelFormAux.rankAtStalk_eq_of_finrank hBfr) hU θ ωT ΩV hθ β hβ σ hσ a g hθa hωg
  have hτ0 : topFormsMap k Q.localRing V.functionField (d + m) τ ≠ 0 := by
    intro h0
    apply hΩV
    have h1 : ((show ⋀[V.functionField]^(d + m) Ω[V.functionField⁄k] from ΩV) :
        ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) = 0 := by
      rw [hΩτ, h0, Submodule.coe_zero, smul_zero]
    exact (Subtype.ext h1 : (show ⋀[V.functionField]^(d + m) Ω[V.functionField⁄k] from ΩV) = 0)
  have hΩeq : ΩV = (a * algebraMap T.functionField V.functionField g) •
      topFormsMap k Q.localRing V.functionField (d + m) τ :=
    Subtype.ext (by rw [Submodule.coe_smul]; exact hΩτ)
  have hord := RelFormAux.ordForm_eq_ord_of_smul Q ΩV τ hτ hτ0 _ hΩeq
  have hpbc := RelFormAux.coeff_pullback_eq_ord h ωT hωT0 hωT Q β hβ g hωg
  have hmul0 : a * algebraMap T.functionField V.functionField g ≠ 0 := by
    intro h0
    apply hΩV
    rw [hΩeq, h0, zero_smul]
    try rfl
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hmul0
  have hg0 : algebraMap T.functionField V.functionField g ≠ 0 := right_ne_zero_of_mul hmul0
  have hfm : algebraMap T.functionField V.functionField g = functionFieldMap h g := rfl
  rw [DivisorWithCoeffs.coeff_sub, coeff_divisorOfForm, hord, hpbc, ← hfm,
    Scheme.ord_mul ha0 hg0]
  ring

end RelFormAux

set_option maxHeartbeats 4000000 in
/-- **The relative canonical divisor is locally the divisor of a relative form.** Let `h : V ⟶ T`
be weakly semistable with respect to `Σ_T`, over a field `k` of characteristic zero, with
`dim T = m` and `dim V = d + m`; let `Ω_V ≠ 0` and `ω_T ≠ 0` be rational top forms on `V` and `T`,
and `K_{V/T} = div_V(Ω_V) - h^* div_T(ω_T)`. Then

* `Ω_V = θ̃ ∧ h^* ω_T` for some `θ̃ ∈ Ω^d_{k(V)/k}`, and the image `θ` in `Ω^d_{k(V)/k(T)}` of
  every such `θ̃` is nonzero;
* for every such `θ̃`, every prime divisor `Q` of `V` whose generic point `η_Q` lies in the smooth
  locus of `h`, every generator `β` of `Ω^m_{𝒪_{T,h(η_Q)}/k}` and every generator `σ` of
  `Ω^d_{𝒪_{V,η_Q}/𝒪_{T,h(η_Q)}}`, if `θ = a σ` and `ω_T = g β` then
  `coeff_Q(K_{V/T}) = ord_Q(a)`. -/
@[mmp "lem_msp_power_canonical_relative_form"]
public theorem IsWeaklySemistableWithReducedFibres.exists_mul_pullback_eq_and_coeff_eq_ord
    {k : Type u} [Field k] [CharZero k] {m d : ℕ}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (hTdim : topologicalKrullDim T = m)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {h : V ⟶ T} [IsDominant h] [LocallyOfFinitePresentation h] [LocallyOfFiniteType (h ≫ sT)]
    (hVdim : topologicalKrullDim V = (d + m : ℕ))
    {SigmaT : Divisor T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {ΩV : RationalTopForms (h ≫ sT) (d + m)} (hΩV : ΩV ≠ 0)
    {ωT : RationalTopForms sT m} (hωT0 : ωT ≠ 0)
    (hωT : (divisorOfForm (ωT.toPluriForms sT)).IsCartier) :
    letI := functionFieldAlgebra sT
    letI := functionFieldAlgebra (h ≫ sT)
    letI := functionFieldMapAlgebra h
    haveI := isScalarTower_functionFieldMap sT h
    (∃ θ : ⋀[V.functionField]^d Ω[V.functionField⁄k],
        (θ : ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) *
            (topFormsMap k T.functionField V.functionField m ωT :
              ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) =
          ((show ⋀[V.functionField]^(d + m) Ω[V.functionField⁄k] from ΩV) :
            ExteriorAlgebra V.functionField Ω[V.functionField⁄k])) ∧
      ∀ θ : ⋀[V.functionField]^d Ω[V.functionField⁄k],
        (θ : ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) *
            (topFormsMap k T.functionField V.functionField m ωT :
              ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) =
          ((show ⋀[V.functionField]^(d + m) Ω[V.functionField⁄k] from ΩV) :
            ExteriorAlgebra V.functionField Ω[V.functionField⁄k]) →
        exteriorPower.map d
            (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ ≠ 0 ∧
          ∀ (Q : Mori.PrimeDivisor V), Q.genericPoint ∈ h.smoothLocus →
            letI := stalkAlgebra sT (h Q.genericPoint)
            haveI := isScalarTower_stalk_functionField sT (h Q.genericPoint)
            letI : Algebra (T.presheaf.stalk (h Q.genericPoint)) Q.localRing :=
              (h.stalkMap Q.genericPoint).hom.toAlgebra
            letI : Algebra (T.presheaf.stalk (h Q.genericPoint)) V.functionField :=
              ((algebraMap Q.localRing V.functionField).comp
                (algebraMap (T.presheaf.stalk (h Q.genericPoint)) Q.localRing)).toAlgebra
            haveI : IsScalarTower (T.presheaf.stalk (h Q.genericPoint)) Q.localRing
                V.functionField := IsScalarTower.of_algebraMap_eq' rfl
            haveI : IsScalarTower (T.presheaf.stalk (h Q.genericPoint)) T.functionField
                V.functionField := IsScalarTower.of_algebraMap_eq fun a =>
              (functionFieldMap_algebraMap_stalk h Q.genericPoint a).symm
            ∀ (β : ⋀[T.presheaf.stalk (h Q.genericPoint)]^m
                Ω[T.presheaf.stalk (h Q.genericPoint)⁄k]),
              Submodule.span (T.presheaf.stalk (h Q.genericPoint)) {β} = ⊤ →
            ∀ (σ : ⋀[Q.localRing]^d Ω[Q.localRing⁄T.presheaf.stalk (h Q.genericPoint)]),
              Submodule.span Q.localRing {σ} = ⊤ →
            ∀ (a : V.functionField) (g : T.functionField),
              exteriorPower.map d
                  (KaehlerDifferential.map k T.functionField V.functionField V.functionField) θ =
                a • exteriorPower.map d
                  (KaehlerDifferential.map (T.presheaf.stalk (h Q.genericPoint)) T.functionField
                    V.functionField V.functionField)
                  (topFormsMap (T.presheaf.stalk (h Q.genericPoint)) Q.localRing V.functionField
                    d σ) →
              ωT = g • topFormsMap k (T.presheaf.stalk (h Q.genericPoint)) T.functionField m β →
              (divisorOfForm (ΩV.toPluriForms (h ≫ sT)) -
                  (divisorOfForm (ωT.toPluriForms sT)).pullback hωT
                    (map_componentGenericPoint_notMem_supp_of_isDominant h _)).coeff Q =
                V.ord a Q.genericPoint := by
  letI := functionFieldAlgebra sT
  letI := functionFieldAlgebra (h ≫ sT)
  letI := functionFieldMapAlgebra h
  haveI := isScalarTower_functionFieldMap sT h
  have hK : (Algebra.trdeg k T.functionField).toNat = m :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sT) hTdim
  have hL : (Algebra.trdeg k V.functionField).toNat = d + m :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := h ≫ sT) hVdim
  haveI := essFiniteType_functionField (sX := sT)
  haveI := essFiniteType_functionField (sX := h ≫ sT)
  obtain ⟨hE, hU⟩ :=
    RelFormAux.generic_key (k := k) (K := T.functionField) (L := V.functionField) hK hL
  refine ⟨hE ωT hωT0 ΩV, fun θ hθ => ⟨?_, ?_⟩⟩
  · intro h0
    apply hΩV
    have h1 := hU θ ωT h0
    have h3 : (show ⋀[V.functionField]^(d + m) Ω[V.functionField⁄k] from ΩV) = 0 :=
      Subtype.ext (hθ.symm.trans h1)
    exact h3
  · exact RelFormAux.coeff_relativeCanonical_eq_ord (m := m) (d := d) hTdim hVdim hh hΩV hωT0 hωT
      hU θ hθ

end MMP

end
