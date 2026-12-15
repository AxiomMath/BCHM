module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# Derivative ideals under strict smooth pullback

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) and `g : W' ⟶ W` a smooth
morphism, and give `W'` the log smooth structure `(W', g⁻¹(D_W)_red, g ≫ f)` of
`IsLogSmoothOver.comp_of_smooth`. Then forming logarithmic derivative ideals commutes with pulling
back along `g`: for every ideal sheaf `ℐ ⊆ 𝒪_W` and every `a ≥ 0`,
`𝒟^{(≤ a)}_{W'/B}(ℐ 𝒪_{W'}) = 𝒟^{(≤ a)}_{W/B}(ℐ) 𝒪_{W'}`.

## Main results

* `IsLogSmoothOver.logDerivativeIdeal_comap_of_smooth`: for `g` smooth,
  `logDerivativeIdeal (g ≫ f) (D_W.comap g).radical a (ℐ.comap g)` equals
  `(logDerivativeIdeal f D_W a ℐ).comap g`.

## Implementation notes

* The extension `ℐ 𝒪_{W'}` of an ideal sheaf `ℐ` along `g` is its pullback `ℐ.comap g`, the ideal
  sheaf of the scheme-theoretic preimage of the closed subscheme cut out by `ℐ`; the boundary
  `g⁻¹(D_W)_red` of `W'` is `(D_W.comap g).radical`.
* Abramovich, Temkin and Włodarczyk work over `ℂ`. The characteristic zero hypothesis
  `[CharZero k]` is kept, although the equality holds without it: over an affine open `V ⊆ W`
  lying over an affine open of the base, a logarithmic derivation of `V` lifts along the smooth
  ring map `Γ(V) → Γ(V')` (formal smoothness), and conversely every logarithmic derivation of `V'`
  restricts to a combination of lifts (flat base change of the finitely presented module of Kähler
  differentials, together with the kernel description of logarithmic derivations).

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace StrictSmoothDerivAux

open KaehlerDifferential TensorProduct

/-! ### Ring-level lemmas -/

/-- Derivations lift along a formally smooth ring map. -/
private theorem exists_lift_derivation {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    [Algebra.FormallySmooth A A'] (d : Derivation ℤ A A) :
    ∃ d' : Derivation ℤ A' A', ∀ a, d' (algebraMap A A' a) = algebraMap A A' (d a) := by
  let tw : A →+* TrivSqZeroExt A' A' :=
    { toFun := fun a => TrivSqZeroExt.inl (algebraMap A A' a) +
        TrivSqZeroExt.inr (algebraMap A A' (d a))
      map_one' := by
        apply TrivSqZeroExt.ext <;>
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.fst_one, TrivSqZeroExt.snd_one, map_one, d.map_one_eq_zero, map_zero,
            add_zero]
      map_mul' := fun a b => by
        apply TrivSqZeroExt.ext
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
            TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, d.leibniz, smul_eq_mul, map_add,
            map_mul, op_smul_eq_smul, MulOpposite.op_zero, zero_smul, zero_add, add_zero, mul_zero]
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul,
            TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, d.leibniz, smul_eq_mul, map_add,
            map_mul, op_smul_eq_smul, MulOpposite.op_zero, zero_smul, zero_add, add_zero,
            mul_zero, smul_zero, zero_mul]
      map_zero' := by
        apply TrivSqZeroExt.ext <;>
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
            TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero, map_zero, add_zero]
      map_add' := fun a b => by
        apply TrivSqZeroExt.ext <;>
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, map_add] <;> abel }
  letI : Algebra A (TrivSqZeroExt A' A') := tw.toAlgebra
  let g : TrivSqZeroExt A' A' →ₐ[A] A' :=
    { toFun := TrivSqZeroExt.fst
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_zero' := by simp
      map_add' := fun x y => by simp
      commutes' := fun a => by
        show TrivSqZeroExt.fst (tw a) = _
        simp only [tw, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.fst_add,
          TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero] }
  have hg : Function.Surjective g := fun x => ⟨TrivSqZeroExt.inl x, TrivSqZeroExt.fst_inl A' x⟩
  have hn : IsNilpotent (RingHom.ker (g : TrivSqZeroExt A' A' →ₐ[A] A').toRingHom) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    apply TrivSqZeroExt.ext <;> simp [TrivSqZeroExt.snd_mul, hx', hy']
  let σ : A' →ₐ[A] TrivSqZeroExt A' A' :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A A') g hg hn
  have hσ : ∀ x, (σ x).fst = x := fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A A') g hg hn x
  have hσa : ∀ a, σ (algebraMap A A' a) = tw a := fun a => σ.commutes a
  refine ⟨Derivation.mk'
    { toFun := fun x => (σ x).snd
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp } (fun x y => ?_), fun a => ?_⟩
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, hσ, smul_eq_mul,
      op_smul_eq_smul]
  · show (σ (algebraMap A A' a)).snd = _
    rw [hσa]
    simp only [tw, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, TrivSqZeroExt.snd_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

section FlatBaseChange

variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra A A']
  [Algebra R A'] [IsScalarTower R A A'] [Module.Flat A A'] [Module.FinitePresentation A Ω[A⁄R]]

/-- Flat base change of derivations out of a finitely presented module of differentials. -/
private noncomputable def derFlatEquiv : A' ⊗[A] Derivation R A A ≃ₗ[A] Derivation R A A' :=
  (TensorProduct.congr (LinearEquiv.refl A A')
      (KaehlerDifferential.linearMapEquivDerivation R A).symm) ≪≫ₗ
    ((Module.FinitePresentation.isBaseChange_map A Ω[A⁄R] A A').equiv.restrictScalars A) ≪≫ₗ
    ((LinearEquiv.arrowCongr (LinearEquiv.refl A' _)
      (TensorProduct.AlgebraTensorModule.rid A A' A')).restrictScalars A) ≪≫ₗ
    ((LinearMap.liftBaseChangeEquiv (R := A) (M := Ω[A⁄R]) (N := A') A').symm.restrictScalars A)
      ≪≫ₗ (KaehlerDifferential.linearMapEquivDerivation R A)

private theorem derFlatEquiv_tmul (a' : A') (d : Derivation R A A) (x : A) :
    derFlatEquiv (R := R) (A := A) (A' := A') (a' ⊗ₜ d) x = a' * algebraMap A A' (d x) := by
  simp [derFlatEquiv]
  rw [Algebra.smul_def, mul_comm]

end FlatBaseChange

/-- The values of a derivation on generators of an ideal, modulo an ideal. -/
private noncomputable def kappaD {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] {n : ℕ} (K : Ideal B)
    (g : Fin n → A) : Derivation R A B →ₗ[A] (Fin n → B ⧸ K) where
  toFun d := fun i => Ideal.Quotient.mk _ (d (g i))
  map_add' d e := by ext i; simp
  map_smul' c d := by
    ext i
    simp [Algebra.smul_def]

private theorem kappaD_apply {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] {n : ℕ} (K : Ideal B)
    (g : Fin n → A) (d : Derivation R A B) (i : Fin n) :
    kappaD K g d i = Ideal.Quotient.mk _ (d (g i)) := rfl

section FlatBaseChange

variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra A A']
  [Algebra R A'] [IsScalarTower R A A'] [Module.Flat A A'] [Module.FinitePresentation A Ω[A⁄R]]

/-- Over a flat algebra `A'` of `A`, with `Ω[A⁄R]` finitely presented, a derivation `A → A'`
preserving an ideal `J` (up to `A'`) is an `A'`-combination of derivations `A → A` preserving
`J`. -/
private theorem exists_list_of_logDerivation (J : Ideal A) (hJ : J.FG) (e : Derivation R A A')
    (he : ∀ x ∈ J, e x ∈ J.map (algebraMap A A')) :
    ∃ l : List (A' × Derivation R A A), (∀ p ∈ l, ∀ x ∈ J, p.2 x ∈ J) ∧
      ∀ x, e x = (l.map fun p => p.1 * algebraMap A A' (p.2 x)).sum := by
  classical
  obtain ⟨n, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hJ
  have hg' : J = Ideal.span (Set.range g) := hg.symm
  let κ : Derivation R A A →ₗ[A] (Fin n → A ⧸ J) := kappaD J g
  let κ' : Derivation R A A' →ₗ[A] (Fin n → A' ⧸ J.map (algebraMap A A')) :=
    kappaD (J.map (algebraMap A A')) g
  let ι₁ : A' ⊗[A] (Fin n → A ⧸ J) ≃ₗ[A'] (Fin n → A' ⧸ J.map (algebraMap A A')) :=
    (TensorProduct.piRight A A' A' (fun _ : Fin n => A ⧸ J)) ≪≫ₗ
      LinearEquiv.piCongrRight (fun _ =>
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' J).symm.toLinearEquiv)
  have comm : ∀ y, κ' (derFlatEquiv y) =
      ι₁ (TensorProduct.AlgebraTensorModule.lTensor A' A' κ y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a' d =>
      ext i
      simp only [κ', κ, ι₁, kappaD_apply, derFlatEquiv_tmul, LinearEquiv.trans_apply,
        TensorProduct.AlgebraTensorModule.lTensor_tmul, TensorProduct.piRight_apply,
        TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply]
      show _ = (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A' J).symm
        (a' ⊗ₜ[A] Ideal.Quotient.mk J (d (g i)))
      rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def, mul_comm]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hκe : κ' e = 0 := by
    ext i
    simp only [κ', kappaD_apply, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact he _ (hg' ▸ Ideal.subset_span ⟨i, rfl⟩)
  have hy : TensorProduct.AlgebraTensorModule.lTensor A' A' κ (derFlatEquiv.symm e) = 0 := by
    apply ι₁.injective
    rw [← comm, LinearEquiv.apply_symm_apply, hκe, map_zero]
  have hy' : derFlatEquiv.symm e ∈
      LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor A' A' κ) := hy
  rw [Module.Flat.ker_lTensor_eq A' A' κ] at hy'
  obtain ⟨z, hz⟩ := hy'
  have hlog : ∀ d ∈ LinearMap.ker κ, ∀ x ∈ J, d x ∈ J := by
    intro d hd x hx
    have h1 : ∀ i, d (g i) ∈ J := by
      intro i
      have := congrFun (LinearMap.mem_ker.1 hd) i
      simpa [κ, kappaD_apply, Ideal.Quotient.eq_zero_iff_mem] using this
    rw [hg'] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h1 i
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
    | smul c x hxm hx =>
      rw [smul_eq_mul, Derivation.leibniz]
      simp only [smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ ?_)
      rwa [hg']
  have key : ∀ z : A' ⊗[A] LinearMap.ker κ, ∃ l : List (A' × Derivation R A A),
      (∀ p ∈ l, ∀ x ∈ J, p.2 x ∈ J) ∧ ∀ x,
        derFlatEquiv (TensorProduct.AlgebraTensorModule.lTensor A' A'
            (LinearMap.ker κ).subtype z) x =
          (l.map fun p => p.1 * algebraMap A A' (p.2 x)).sum := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨[], by simp, fun x => by simp⟩
    | tmul a' d =>
      refine ⟨[(a', (d : Derivation R A A))], ?_, fun x => ?_⟩
      · intro p hp
        rw [List.mem_singleton] at hp
        rw [hp]
        exact hlog d d.2
      · simp only [TensorProduct.AlgebraTensorModule.lTensor_tmul, Submodule.subtype_apply,
          derFlatEquiv_tmul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    | add x y hx hy =>
      obtain ⟨l1, hl1, h1⟩ := hx
      obtain ⟨l2, hl2, h2⟩ := hy
      refine ⟨l1 ++ l2, ?_, fun z => ?_⟩
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hl1 p hp
        · exact hl2 p hp
      · rw [map_add, map_add, Derivation.add_apply, h1, h2, List.map_append, List.sum_append]
  obtain ⟨l, hl, hx⟩ := key z
  refine ⟨l, hl, fun x => ?_⟩
  have := hx x
  rw [hz, LinearEquiv.apply_symm_apply] at this
  exact this

end FlatBaseChange

/-- A derivation compatible with a derivation preserving `J` preserves `J A'`. -/
private theorem derivation_map_mem {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    (J : Ideal A) (d : Derivation ℤ A A) (hd : ∀ x ∈ J, d x ∈ J) (d' : Derivation ℤ A' A')
    (h : ∀ a, d' (algebraMap A A' a) = algebraMap A A' (d a)) :
    ∀ x ∈ J.map (algebraMap A A'), d' x ∈ J.map (algebraMap A A') := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    rw [h]
    exact Ideal.mem_map_of_mem _ (hd y hy)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul c x hxm hx =>
    rw [smul_eq_mul, Derivation.leibniz]
    simp only [smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hxm)

/-- Logarithmic derivations lift along a formally smooth ring map. -/
private theorem ring_lift {A A' : Type*} [CommRing A] [CommRing A'] [Algebra A A']
    [Algebra.FormallySmooth A A'] (J : Ideal A) (d : Derivation ℤ A A) (hd : ∀ x ∈ J, d x ∈ J) :
    ∃ d' : Derivation ℤ A' A', (∀ a, d' (algebraMap A A' a) = algebraMap A A' (d a)) ∧
      ∀ x ∈ J.map (algebraMap A A'), d' x ∈ J.map (algebraMap A A') := by
  obtain ⟨d', h⟩ := exists_lift_derivation (A' := A') d
  exact ⟨d', h, derivation_map_mem J d hd d' h⟩

/-- A logarithmic derivation of `A'` restricts to a combination of logarithmic derivations of
`A`, when `A'` is flat over `A` and `Ω[A⁄R]` is finitely presented. -/
private theorem ring_restrict {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra A A'] [Algebra R A'] [IsScalarTower R A A'] [Module.Flat A A']
    [Module.FinitePresentation A Ω[A⁄R]] (J : Ideal A) (hJ : J.FG) (d' : Derivation ℤ A' A')
    (hR : ∀ r : R, d' (algebraMap A A' (algebraMap R A r)) = 0)
    (hJ' : ∀ x ∈ J.map (algebraMap A A'), d' x ∈ J.map (algebraMap A A')) :
    ∃ l : List (A' × Derivation ℤ A A),
      (∀ p ∈ l, (∀ r : R, p.2 (algebraMap R A r) = 0) ∧ ∀ x ∈ J, p.2 x ∈ J) ∧
      ∀ y, d' (algebraMap A A' y) = (l.map fun p => p.1 * algebraMap A A' (p.2 y)).sum := by
  let d'R : Derivation R A' A' :=
    { toFun := d'
      map_add' := d'.map_add
      map_smul' := fun r x => by
        have h0 : d' (algebraMap R A' r) = 0 := by
          rw [IsScalarTower.algebraMap_apply R A A']; exact hR r
        show d' (r • x) = r • d' x
        rw [Algebra.smul_def, Algebra.smul_def, d'.leibniz, h0]
        simp
      map_one_eq_zero' := d'.map_one_eq_zero
      leibniz' := d'.leibniz }
  let e : Derivation R A A' := d'R.compAlgebraMap A
  obtain ⟨l, hl, hsum⟩ := exists_list_of_logDerivation J hJ e
    (fun x hx => hJ' _ (Ideal.mem_map_of_mem _ hx))
  refine ⟨l.map fun p => (p.1, p.2.restrictScalars ℤ), ?_, fun y => ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ⟨fun r => q.2.map_algebraMap r, hl q hq⟩
  · rw [List.map_map]
    exact hsum y

/-! ### Comparison of derivative ideals along a ring map -/

section Compare

open DerivCompAux

variable {B W W' : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B}
  {D' : W'.IdealSheafData}

private theorem step_mem_map (I : W.IdealSheafData) (V : W.affineOpens) (V' : W'.affineOpens)
    (α : Γ(W, V.1) →+* Γ(W', V'.1))
    (hb : ∀ d' ∈ Gset f' D' V', ∃ l : List (Γ(W', V'.1) × Derivation ℤ Γ(W, V.1) Γ(W, V.1)),
      (∀ p ∈ l, p.2 ∈ Mmod f DW V) ∧ ∀ y, d' (α y) = (l.map fun p => p.1 * α (p.2 y)).sum)
    {d' : Derivation ℤ Γ(W', V'.1) Γ(W', V'.1)} (hd' : d' ∈ Gset f' D' V') {k : ℕ}
    {x : Γ(W', V'.1)} (hx : x ∈ (Aid f DW I k V).map α) :
    d' x ∈ (Aid f DW I (k + 1) V).map α := by
  obtain ⟨l, hl, hsum⟩ := hb d' hd'
  have hx' : x ∈ Submodule.span Γ(W', V'.1) (α '' (Aid f DW I k V : Set Γ(W, V.1))) := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hsum y]
    refine list_sum_mem fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Mmod_apply_mem_Aid (hl p hp) hy))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul c x hxm hx =>
    rw [smul_eq_mul, Derivation.leibniz]
    refine Ideal.add_mem _ ?_ ?_
    · simp only [smul_eq_mul]
      exact Ideal.mul_mem_left _ _ hx
    · simp only [smul_eq_mul]
      exact Ideal.mul_mem_right _ _
        (Ideal.map_mono (Aid_mono I (Nat.le_succ k) V) (show x ∈ (Aid f DW I k V).map α from hxm))

/-- Comparison of the derivative ideals of two affine opens along a ring map `α`. -/
private theorem Aid_eq_map (I : W.IdealSheafData) (I' : W'.IdealSheafData) (V : W.affineOpens)
    (V' : W'.affineOpens) (α : Γ(W, V.1) →+* Γ(W', V'.1))
    (hI : I'.ideal V' = (I.ideal V).map α)
    (ha : ∀ d ∈ Gset f DW V, ∃ d' ∈ Gset f' D' V', ∀ y, d' (α y) = α (d y))
    (hb : ∀ d' ∈ Gset f' D' V', ∃ l : List (Γ(W', V'.1) × Derivation ℤ Γ(W, V.1) Γ(W, V.1)),
      (∀ p ∈ l, p.2 ∈ Mmod f DW V) ∧ ∀ y, d' (α y) = (l.map fun p => p.1 * α (p.2 y)).sum)
    (a : ℕ) :
    Aid f' D' I' a V' = (Aid f DW I a V).map α := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro x ⟨l, hl, hdl, g, hg, rfl⟩
    have key : ∀ (l : List (Derivation ℤ Γ(W', V'.1) Γ(W', V'.1))),
        (∀ d ∈ l, d ∈ Gset f' D' V') →
        ∀ g ∈ I'.ideal V', l.foldr (fun d h => d h) g ∈ (Aid f DW I l.length V).map α := by
      intro l
      induction l with
      | nil =>
        intro _ g hg
        rw [hI] at hg
        exact Ideal.map_mono (ideal_le_Aid I 0 V) hg
      | cons d l ih =>
        intro hl g hg
        simp only [List.foldr_cons, List.length_cons]
        exact step_mem_map I V V' α hb (hl d (by simp))
          (ih (fun e he => hl e (by simp [he])) g hg)
    exact Ideal.map_mono (Aid_mono I hl V) (key l hdl g hg)
  · rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro x ⟨l, hl, hdl, g, hg, rfl⟩
    have key : ∀ (l : List (Derivation ℤ Γ(W, V.1) Γ(W, V.1))), (∀ d ∈ l, d ∈ Gset f DW V) →
        ∃ l' : List (Derivation ℤ Γ(W', V'.1) Γ(W', V'.1)), l'.length = l.length ∧
          (∀ d ∈ l', d ∈ Gset f' D' V') ∧
          ∀ g, α (l.foldr (fun d h => d h) g) = l'.foldr (fun d h => d h) (α g) := by
      intro l
      induction l with
      | nil => exact fun _ => ⟨[], rfl, by simp, fun g => rfl⟩
      | cons d l ih =>
        intro hl
        obtain ⟨l', hlen, hl'm, hl'⟩ := ih (fun e he => hl e (by simp [he]))
        obtain ⟨E, hE, hEd⟩ := ha d (hl d (by simp))
        refine ⟨E :: l', by simp [hlen], ?_, fun g => ?_⟩
        · intro e he
          rcases List.mem_cons.1 he with rfl | he
          · exact hE
          · exact hl'm e he
        · simp only [List.foldr_cons]
          rw [← hEd, hl']
    obtain ⟨l', hlen, hl'm, hl'⟩ := key l hdl
    show α (l.foldr (fun d h => d h) g) ∈ Aid f' D' I' a V'
    rw [hl']
    refine Ideal.subset_span ⟨l', hlen ▸ hl, hl'm, α g, ?_, rfl⟩
    rw [hI]
    exact Ideal.mem_map_of_mem _ hg

end Compare

/-! ### The comparison over affine opens -/

section Geometry

open DerivCompAux

variable {k : Type u} [Field k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- The inverse image of a reduced closed subscheme under a smooth morphism is reduced, so its
radical is itself. -/
private theorem radical_comap_eq (hred : IsReduced DW.subscheme) (g : W' ⟶ W) [Smooth g] :
    (DW.comap g).radical = DW.comap g := by
  obtain ⟨T, e⟩ : ∃ T, DW = Scheme.IdealSheafData.vanishingIdeal T :=
    ⟨_, Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme DW _ rfl⟩
  subst e
  rw [Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth g T
    ⟨g.base ⁻¹' (T : Set W), T.isClosed.preimage g.continuous⟩ rfl]
  exact Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl

private theorem Aid_comap_eq (hW : IsLogSmoothOver sB DB f DW) (g : W' ⟶ W) [Smooth g]
    (I : W.IdealSheafData) (a : ℕ) (R : B.affineOpens) (V : W.affineOpens)
    (hV : V.1 ≤ f ⁻¹ᵁ R.1) (V' : W'.affineOpens) (hV' : V'.1 ≤ g ⁻¹ᵁ V.1) :
    Aid (g ≫ f) (DW.comap g).radical (I.comap g) a V' =
      (Aid f DW I a V).map (g.appLE V.1 V'.1 hV').hom := by
  rw [radical_comap_eq hW.isReduced g]
  have hRV' : V'.1 ≤ (g ≫ f) ⁻¹ᵁ R.1 := hV'.trans (g.preimage_mono hV)
  letI : Algebra Γ(W, V.1) Γ(W', V'.1) := (g.appLE V.1 V'.1 hV').hom.toAlgebra
  letI : Algebra Γ(B, R.1) Γ(W, V.1) := (f.appLE R.1 V.1 hV).hom.toAlgebra
  letI : Algebra Γ(B, R.1) Γ(W', V'.1) :=
    ((algebraMap Γ(W, V.1) Γ(W', V'.1)).comp (algebraMap Γ(B, R.1) Γ(W, V.1))).toAlgebra
  haveI : IsScalarTower Γ(B, R.1) Γ(W, V.1) Γ(W', V'.1) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hNoeth, hFin⟩ := LogDerEtaleAux.finiteness hW R V hV
  haveI : IsNoetherianRing Γ(W, V.1) := hNoeth
  haveI : Module.Finite Γ(W, V.1) Ω[Γ(W, V.1)⁄Γ(B, R.1)] := hFin
  haveI : Module.FinitePresentation Γ(W, V.1) Ω[Γ(W, V.1)⁄Γ(B, R.1)] :=
    Module.finitePresentation_of_finite _ _
  have hsm : RingHom.Smooth (g.appLE V.1 V'.1 hV').hom :=
    HasRingHomProperty.appLE @Smooth g inferInstance V V' hV'
  haveI : Algebra.Smooth Γ(W, V.1) Γ(W', V'.1) := hsm
  haveI : Module.Flat Γ(W, V.1) Γ(W', V'.1) := hsm.flat
  have hJfg : (DW.ideal V).FG := IsNoetherian.noetherian _
  have hGV : ∀ d, d ∈ Gset f DW V ↔ (∀ r : Γ(B, R.1), d (f.appLE R.1 V.1 hV r) = 0) ∧
      ∀ x ∈ DW.ideal V, d x ∈ DW.ideal V := fun d =>
    Set.ext_iff.1 (LogDerEtaleAux.span_set_eq f R V hV DW) d
  have hGV' : ∀ d, d ∈ Gset (g ≫ f) (DW.comap g) V' ↔
      (∀ r : Γ(B, R.1), d ((g ≫ f).appLE R.1 V'.1 hRV' r) = 0) ∧
        ∀ x ∈ (DW.comap g).ideal V', d x ∈ (DW.comap g).ideal V' := fun d =>
    Set.ext_iff.1 (LogDerEtaleAux.span_set_eq (g ≫ f) R V' hRV' (DW.comap g)) d
  have hI : (DW.comap g).ideal V' = (DW.ideal V).map (algebraMap Γ(W, V.1) Γ(W', V'.1)) :=
    Stacks.IdealSheaf.ideal_comap_appLE DW g V V' hV'
  have hcomp : ∀ r, (g ≫ f).appLE R.1 V'.1 hRV' r =
      algebraMap Γ(W, V.1) Γ(W', V'.1) (f.appLE R.1 V.1 hV r) := by
    intro r
    rw [← Scheme.Hom.appLE_comp_appLE g f R.1 V.1 V'.1 hV hV']
    rfl
  refine Aid_eq_map I (I.comap g) V V' (algebraMap Γ(W, V.1) Γ(W', V'.1))
    (Stacks.IdealSheaf.ideal_comap_appLE I g V V' hV') ?_ ?_ a
  · intro d hd
    obtain ⟨hk, hp⟩ := (hGV d).1 hd
    obtain ⟨d', h1, h2⟩ := ring_lift (A' := Γ(W', V'.1)) (DW.ideal V) d hp
    refine ⟨d', (hGV' d').2 ⟨fun r => ?_, ?_⟩, h1⟩
    · rw [hcomp, h1, hk, map_zero]
    · rw [hI]; exact h2
  · intro d' hd'
    obtain ⟨hk, hp⟩ := (hGV' d').1 hd'
    rw [hI] at hp
    obtain ⟨l, hl, hsum⟩ := ring_restrict (R := Γ(B, R.1)) (DW.ideal V) hJfg d'
      (fun r => by have := hk r; rwa [hcomp] at this) hp
    exact ⟨l, fun p hp => Submodule.subset_span ((hGV p.2).2 (hl p hp)), hsum⟩

end Geometry

end StrictSmoothDerivAux

/-- **Derivative ideals under strict smooth pullback.** If `(W, D_W, f)` is a log smooth
`B`-scheme and `g : W' ⟶ W` is smooth, then for the log smooth structure
`(W', g⁻¹(D_W)_red, g ≫ f)` on `W'`, every ideal sheaf `ℐ` on `W` and every `a`,
`𝒟^{(≤ a)}_{W'/B}(ℐ 𝒪_{W'}) = 𝒟^{(≤ a)}_{W/B}(ℐ) 𝒪_{W'}`. -/
@[mmp "lem_tzn1_strict_smooth_derivations"]
public theorem IsLogSmoothOver.logDerivativeIdeal_comap_of_smooth {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) (g : W' ⟶ W)
    [Smooth g] (I : W.IdealSheafData) (a : ℕ) :
    logDerivativeIdeal (g ≫ f) (DW.comap g).radical a (I.comap g) =
      (logDerivativeIdeal f DW a I).comap g := by
  have hW' := h.comp_of_smooth g
  have H : ∀ w' : W', ∃ (R : B.affineOpens) (V : W.affineOpens) (hV : V.1 ≤ f ⁻¹ᵁ R.1)
      (V' : W'.affineOpens) (hV' : V'.1 ≤ g ⁻¹ᵁ V.1), w' ∈ V'.1 := by
    intro w'
    obtain ⟨R, hR, hxR, -⟩ := exists_isAffineOpen_mem_and_subset (X := B) (x := f (g w'))
      (U := ⊤) trivial
    obtain ⟨V, hV, hxV, hVsub⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := g w')
      (U := f ⁻¹ᵁ R) hxR
    obtain ⟨V', hV', hxV', hV'sub⟩ := exists_isAffineOpen_mem_and_subset (X := W') (x := w')
      (U := g ⁻¹ᵁ V) hxV
    exact ⟨⟨R, hR⟩, ⟨V, hV⟩, hVsub, ⟨V', hV'⟩, hV'sub, hxV'⟩
  choose R V hV V' hV' hmem using H
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top V' ?_ fun w' => ?_
  · refine top_unique fun x _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, hmem x⟩
  · have hgood : (V' w').1 ≤ (g ≫ f) ⁻¹ᵁ (R w').1 := (hV' w').trans (g.preimage_mono (hV w'))
    rw [DerivCompAux.logDerivativeIdeal_eq_Qsheaf hW' (I.comap g) a,
      DerivCompAux.Qsheaf_ideal_of_good hW' (I.comap g) a (V' w') ⟨R w', hgood⟩,
      Stacks.IdealSheaf.ideal_comap_appLE _ g (V w') (V' w') (hV' w'),
      DerivCompAux.logDerivativeIdeal_eq_Qsheaf h I a,
      DerivCompAux.Qsheaf_ideal_of_good h I a (V w') ⟨R w', hV w'⟩]
    exact StrictSmoothDerivAux.Aid_comap_eq h g I a (R w') (V w') (hV w') (V' w') (hV' w')

end MMP
