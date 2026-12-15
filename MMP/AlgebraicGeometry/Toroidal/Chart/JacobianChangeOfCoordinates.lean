module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartExt

/-!
# Replacing chart coordinates by functions with invertible Jacobian

Let `(V, u, Q, θ, m, φ : U ⟶ W, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of
`(W, D_W, f)` at `w`, with model `M = M₀ × 𝔸^m`, `M₀ = V ×_{𝔸^r} 𝔸_Q`, and let `x ∈ U` with
`φ(x) = w`. Write `z_1, …, z_m` and `χ^q` (`q ∈ Q`) for the pullbacks along `ψ` of the
coordinates of `𝔸^m` and of the monomials of `k[Q]`, and `∂/∂z_c` for the derivations of `𝒪_U`
relative to `B` with `∂z_j/∂z_c = δ_{cj}` and `∂χ^q/∂z_c = 0`
(`ToroidalChartOverBase.exists_basis_pullback_logDerivations`).

Let `l ≤ m` and `g_1, …, g_l ∈ 𝒪(U)` with `det (∂g_i/∂z_c (x))_{i, c ≤ l} ≠ 0`, and let
`ψ'' : U ⟶ M` be the morphism over `M₀` with the same component in `M₀` as `ψ` and with
coordinates `(g_1, …, g_l, z_{l+1}, …, z_m)`. Then there is an open neighbourhood `U'' ⊆ U` of
`x` such that `(V, u, Q, θ, m, φ|_{U''}, ψ''|_{U''})` is a toroidal chart at `w`.

## Main results

* `ToroidalChartOverBase.exists_isChart_of_det_coordDerivation_ne_zero`: the restricted data
  satisfy the conditions of a toroidal chart on a neighbourhood of `x`.

## Implementation notes

* The model `M`, the projection `pr_V` and the boundary are written exactly as in the fields
  `ψ`, `pr_comp_ψ` and `comap_eq` of `ToroidalChartOverBase`. The morphism `ψ''` is
  `AffineSpace.homOfVector` of `ψ` followed by the structure morphism `M ⟶ M₀`, with coordinate
  vector `g_{j+1}` in place `j < l` and the pullback of the `j`-th coordinate otherwise.
* The derivations `∂/∂z_c` are taken as any family with the stated values on the `z_j` and the
  `χ^q`; such a family exists and is unique by
  `ToroidalChartOverBase.exists_basis_pullback_logDerivations`. The value of a function at `x`
  is its image in the residue field (`AlgebraicGeometry.Scheme.evaluation`).
* The conclusion lists the conditions of `ToroidalChartOverBase` involving `φ|_{U''}` and
  `ψ''|_{U''}`, in the form of the corresponding fields; the remaining fields concern only
  `(V, u, Q, θ)` and are those of the given chart. The restrictions are the compositions with
  the inclusion `U''.ι`.
* The base field is an arbitrary field, whereas Abramovich–Temkin–Włodarczyk work over `ℂ`. The
  argument (Jacobian criterion for étaleness of a morphism of smooth `M₀`-schemes at a point) is
  characteristic free.
* The Jacobian criterion is proved by the infinitesimal lifting property. If `A` is étale over
  `R[T_1, …, T_n]` through `z`, and `D_c` are the `R`-derivations of `A` with `D_c z_j = δ_{cj}`,
  then the lifts of a map `A → C/N` (`N² = 0`) to `C` form a torsor under `N^n`, acted on through
  the `D_c`. For `g : ι → A` the lifts sending `g_j` to prescribed elements are therefore
  unique and exist as soon as the matrix `(D_c g_j)` is invertible, so `R[T] → A_s`,
  `T_j ↦ g_j`, is étale for `s = det (D_c g_j)`. The scheme-level statement follows by restricting
  to affine opens of `M₀` and `U` and using that the derivations kill the pullbacks of the local
  sections of `M₀`, because they kill the monomials `χ^q` and the sections pulled back from the
  base.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

namespace CbCoord

/-! ### Algebra: a Jacobian criterion for étale ring maps -/

/-- Lifting along an étale `P = R[ι]`-algebra with prescribed images of the variables. -/
private theorem lift_exists_unique {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type u} (z : ι → A)
    (hz : (MvPolynomial.aeval z : MvPolynomial ι R →ₐ[R] A).toRingHom.Etale)
    (C : Type u) [CommRing C] (N : Ideal C) (hN : N ^ 2 = ⊥) (ρ : R →+* C)
    (u : A →+* C ⧸ N) (hu : u.comp (algebraMap R A) = (Ideal.Quotient.mk N).comp ρ)
    (t : ι → C) (ht : ∀ i, Ideal.Quotient.mk N (t i) = u (z i)) :
    ∃! ũ : A →+* C, ũ.comp (algebraMap R A) = ρ ∧ (Ideal.Quotient.mk N).comp ũ = u ∧
      ∀ i, ũ (z i) = t i := by
  letI : Algebra (MvPolynomial ι R) A :=
    (MvPolynomial.aeval z : MvPolynomial ι R →ₐ[R] A).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial ι R) A := hz
  letI ρP : Algebra (MvPolynomial ι R) C := (MvPolynomial.eval₂Hom ρ t).toAlgebra
  have hσ : ∀ p : MvPolynomial ι R, algebraMap (MvPolynomial ι R) A p = MvPolynomial.aeval z p :=
    fun p => rfl
  have hρ : ∀ p : MvPolynomial ι R,
      algebraMap (MvPolynomial ι R) C p = MvPolynomial.eval₂Hom ρ t p := fun p => rfl
  have hcomm : ∀ p : MvPolynomial ι R, u (algebraMap (MvPolynomial ι R) A p) =
      algebraMap (MvPolynomial ι R) (C ⧸ N) p := by
    have : u.comp (algebraMap (MvPolynomial ι R) A) =
        (Ideal.Quotient.mk N).comp (MvPolynomial.eval₂Hom ρ t) := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · have := congrArg (fun F => F r) hu
        simpa [hσ] using this
      · simpa [hσ] using (ht i).symm
    intro p
    exact (congrArg (fun F => F p) this).trans rfl
  let û : A →ₐ[MvPolynomial ι R] C ⧸ N := { u with commutes' := hcomm }
  have hbij := (Algebra.FormallyEtale.iff_comp_bijective (R := MvPolynomial ι R)
    (A := A)).mp inferInstance (B := C) N hN
  obtain ⟨ũ', hũ'⟩ := hbij.2 û
  refine ⟨ũ'.toRingHom, ⟨?_, ?_, ?_⟩, ?_⟩
  · ext r
    have := ũ'.commutes (MvPolynomial.C r)
    simpa [hσ, hρ] using this
  · ext a
    have := congrArg (fun F => F a) hũ'
    exact this
  · intro i
    have := ũ'.commutes (MvPolynomial.X i)
    simpa [hσ, hρ] using this
  · rintro ũ₂ ⟨h1, h2, h3⟩
    have hc : ∀ p : MvPolynomial ι R, ũ₂ (algebraMap (MvPolynomial ι R) A p) =
        algebraMap (MvPolynomial ι R) C p := by
      have : ũ₂.comp (algebraMap (MvPolynomial ι R) A) = MvPolynomial.eval₂Hom ρ t := by
        refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
        · have := congrArg (fun F => F r) h1
          simpa [hσ] using this
        · simpa [hσ] using h3 i
      intro p
      have := congrArg (fun F => F p) this
      simpa [hσ, hρ] using this
    let ũ₂' : A →ₐ[MvPolynomial ι R] C := { ũ₂ with commutes' := hc }
    have : ũ₂' = ũ' := by
      apply hbij.1
      rw [hũ']
      ext a
      have := congrArg (fun F => F a) h2
      exact this
    ext a
    exact congrArg (fun F => F a) this

/-- The twist of a ring homomorphism `ũ : A → C` by derivations `D c` and `ε c ∈ N`, where
`N² = 0`: `a ↦ ũ a + ∑ ε c * ũ (D c a)`. -/
private def twistHom {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing C]
    {ι : Type*} [Fintype ι] (N : Ideal C) (hN : N ^ 2 = ⊥) (ũ : A →+* C)
    (D : ι → Derivation R A A) (ε : ι → C) (hε : ∀ i, ε i ∈ N) : A →+* C where
  toFun a := ũ a + ∑ c, ε c * ũ (D c a)
  map_one' := by simp
  map_zero' := by simp
  map_add' a b := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_mul' a b := by
    have h0 : ∀ c c', ε c * ε c' = 0 := by
      intro c c'
      have : ε c * ε c' ∈ N ^ 2 := by
        rw [pow_two]; exact Ideal.mul_mem_mul (hε c) (hε c')
      rw [hN] at this
      simpa using this
    have key : (∑ c, ε c * ũ (D c a)) * (∑ c, ε c * ũ (D c b)) = 0 := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_
      calc ε c * ũ (D c a) * (ε c' * ũ (D c' b))
          = (ε c * ε c') * (ũ (D c a) * ũ (D c' b)) := by ring
        _ = 0 := by rw [h0, zero_mul]
    have e1 : ∀ c, ε c * ũ (D c (a * b)) =
        ũ a * (ε c * ũ (D c b)) + ũ b * (ε c * ũ (D c a)) := by
      intro c
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul]
      ring
    simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum, map_mul]
    linear_combination (-1 : C) * key

private theorem isUnit_of_isUnit_mk' {C : Type*} [CommRing C] (N : Ideal C) (hN : N ^ 2 = ⊥)
    {x : C} (hx : IsUnit (Ideal.Quotient.mk N x)) : IsUnit x := by
  obtain ⟨y', hy⟩ := Ideal.Quotient.mk_surjective (↑(hx.unit⁻¹) : C ⧸ N)
  have h1 : Ideal.Quotient.mk N (x * y') = 1 := by
    rw [map_mul, hy]
    exact hx.mul_val_inv
  have hn : x * y' - 1 ∈ N := by
    rw [← Ideal.Quotient.eq]
    simpa using h1
  have hn2 : (x * y' - 1) * (x * y' - 1) = 0 := by
    have : (x * y' - 1) * (x * y' - 1) ∈ N ^ 2 := by
      rw [pow_two]; exact Ideal.mul_mem_mul hn hn
    rw [hN] at this
    simpa using this
  refine IsUnit.of_mul_eq_one (y' * (2 - x * y')) ?_
  linear_combination (-1 : C) * hn2

private theorem solve_aux {C : Type*} [CommRing C] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι C) (hM : IsUnit M.det) (N : Ideal C) (e : ι → C) (he : ∀ i, e i ∈ N) :
    ∃ ε : ι → C, (∀ i, ε i ∈ N) ∧ M.mulVec ε = e := by
  refine ⟨M⁻¹.mulVec e, fun i => ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact Ideal.sum_mem _ fun j _ => N.mul_mem_left _ (he j)
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]

private theorem solve_inj {C : Type*} [CommRing C] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι C) (hM : IsUnit M.det) (ε : ι → C) (h : M.mulVec ε = 0) : ε = 0 := by
  have := congrArg (M⁻¹.mulVec) h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec] at this
  simpa using this

section twist

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing C] {ι : Type*}
    [Fintype ι] (N : Ideal C) (hN : N ^ 2 = ⊥) (ũ : A →+* C) (D : ι → Derivation R A A)
    (ε : ι → C) (hε : ∀ i, ε i ∈ N)

private theorem twistHom_apply (a : A) :
    twistHom N hN ũ D ε hε a = ũ a + ∑ c, ε c * ũ (D c a) := rfl

private theorem twistHom_algebraMap (r : R) :
    twistHom N hN ũ D ε hε (algebraMap R A r) = ũ (algebraMap R A r) := by
  simp [twistHom_apply]

private theorem mk_twistHom (a : A) :
    Ideal.Quotient.mk N (twistHom N hN ũ D ε hε a) = Ideal.Quotient.mk N (ũ a) := by
  rw [twistHom_apply, map_add]
  have : Ideal.Quotient.mk N (∑ c, ε c * ũ (D c a)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.sum_mem _ fun c _ => N.mul_mem_right _ (hε c)
  rw [this, add_zero]

private theorem twistHom_var [DecidableEq ι] (z : ι → A)
    (hD : ∀ c j, D c (z j) = if c = j then 1 else 0) (i : ι) :
    twistHom N hN ũ D ε hε (z i) = ũ (z i) + ε i := by
  simp [twistHom_apply, hD]

private theorem twistHom_mulVec (g : ι → A) [DecidableEq ι] (j : ι) :
    twistHom N hN ũ D ε hε (g j) =
      ũ (g j) + (Matrix.of fun j c => ũ (D c (g j))).mulVec ε j := by
  simp only [twistHom_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

end twist

private theorem formallyEtale_away {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type u} [Fintype ι] [DecidableEq ι] (z g : ι → A)
    (hz : (MvPolynomial.aeval z : MvPolynomial ι R →ₐ[R] A).toRingHom.Etale)
    (D : ι → Derivation R A A) (hD : ∀ c j, D c (z j) = if c = j then 1 else 0)
    (s : A) (hs : s = (Matrix.of fun j c => D c (g j)).det)
    (A' : Type u) [CommRing A'] [Algebra A A'] [IsLocalization.Away s A'] :
    @Algebra.FormallyEtale (MvPolynomial ι R) A' _ _
      (((algebraMap A A').comp
        (MvPolynomial.aeval g : MvPolynomial ι R →ₐ[R] A).toRingHom).toAlgebra) := by
  letI τalg : Algebra (MvPolynomial ι R) A' := ((algebraMap A A').comp
    (MvPolynomial.aeval g : MvPolynomial ι R →ₐ[R] A).toRingHom).toAlgebra
  have hτ : ∀ p : MvPolynomial ι R, algebraMap (MvPolynomial ι R) A' p =
      algebraMap A A' (MvPolynomial.aeval g p) := fun _ => rfl
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro C _ _ N hN
  let ρ : R →+* C := (algebraMap (MvPolynomial ι R) C).comp (algebraMap R (MvPolynomial ι R))
  let y : ι → C := fun i => algebraMap (MvPolynomial ι R) C (MvPolynomial.X i)
  have hMatdet : ∀ ũ : A →+* C, (Matrix.of fun j c => ũ (D c (g j))).det = ũ s := by
    intro ũ
    rw [hs, RingHom.map_det]
    rfl
  have hP : ∀ ũ : A →+* C, ũ.comp (algebraMap R A) = ρ → (∀ j, ũ (g j) = y j) →
      ∀ p : MvPolynomial ι R, ũ (MvPolynomial.aeval g p) = algebraMap (MvPolynomial ι R) C p := by
    intro ũ h1 h2 p
    have : ũ.comp (MvPolynomial.aeval g : MvPolynomial ι R →ₐ[R] A).toRingHom =
        algebraMap (MvPolynomial ι R) C := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · have := congrArg (fun F => F r) h1
        simpa [ρ] using this
      · simpa [y] using h2 i
    exact congrArg (fun F => F p) this
  have hAlg : ∀ ũ : A' →ₐ[MvPolynomial ι R] C, ∀ p : MvPolynomial ι R,
      ũ (algebraMap A A' (MvPolynomial.aeval g p)) = algebraMap (MvPolynomial ι R) C p := by
    intro ũ p
    simpa [hτ] using ũ.commutes p
  have hAlgR : ∀ ũ : A' →ₐ[MvPolynomial ι R] C,
      (ũ.toRingHom.comp (algebraMap A A')).comp (algebraMap R A) = ρ := by
    intro ũ
    ext r
    have := hAlg ũ (MvPolynomial.C r)
    simpa [ρ] using this
  have hAlgG : ∀ ũ : A' →ₐ[MvPolynomial ι R] C, ∀ j,
      (ũ.toRingHom.comp (algebraMap A A')) (g j) = y j := by
    intro ũ j
    have := hAlg ũ (MvPolynomial.X j)
    simpa [y] using this
  have hAlgS : ∀ ũ : A' →ₐ[MvPolynomial ι R] C,
      IsUnit ((ũ.toRingHom.comp (algebraMap A A')) s) := by
    intro ũ
    exact (IsLocalization.Away.algebraMap_isUnit (S := A') s).map ũ.toRingHom
  constructor
  · intro ũ₁ ũ₂ h
    set a₁ : A →+* C := ũ₁.toRingHom.comp (algebraMap A A') with ha₁
    set a₂ : A →+* C := ũ₂.toRingHom.comp (algebraMap A A') with ha₂
    have hmk : ∀ x : A, Ideal.Quotient.mk N (a₁ x) = Ideal.Quotient.mk N (a₂ x) := by
      intro x
      exact congrArg (fun F => F (algebraMap A A' x)) h
    have hεN : ∀ i, a₂ (z i) - a₁ (z i) ∈ N := fun i => by
      rw [← Ideal.Quotient.eq]
      exact (hmk (z i)).symm
    have hdet : IsUnit (Matrix.of fun j c => a₁ (D c (g j))).det := by
      rw [hMatdet]; exact hAlgS ũ₁
    have hu : ((Ideal.Quotient.mk N).comp a₁).comp (algebraMap R A) =
        (Ideal.Quotient.mk N).comp ρ := by
      rw [RingHom.comp_assoc, hAlgR ũ₁]
    have hu1 : ∀ i, Ideal.Quotient.mk N (a₂ (z i)) = ((Ideal.Quotient.mk N).comp a₁) (z i) :=
      fun i => (hmk (z i)).symm
    obtain ⟨ũ0, -, huniq⟩ := lift_exists_unique z hz C N hN ρ ((Ideal.Quotient.mk N).comp a₁) hu
      (fun i => a₂ (z i)) hu1
    have hA₂ : a₂ = ũ0 := huniq a₂ ⟨hAlgR ũ₂, by ext x; exact (hmk x).symm, fun i => rfl⟩
    set ε : ι → C := fun i => a₂ (z i) - a₁ (z i) with hε
    have hT : twistHom N hN a₁ D ε hεN = a₂ := by
      rw [hA₂]
      refine huniq _ ⟨?_, ?_, ?_⟩
      · ext r
        rw [RingHom.comp_apply, twistHom_algebraMap]
        exact congrArg (fun F => F r) (hAlgR ũ₁)
      · ext x
        exact mk_twistHom N hN a₁ D ε hεN x
      · intro i
        rw [twistHom_var N hN a₁ D ε hεN z hD]
        simp [hε]
    have hε0 : ε = 0 := by
      refine solve_inj _ hdet ε ?_
      funext j
      have h1 := twistHom_mulVec N hN a₁ D ε hεN g j
      rw [hT, hAlgG ũ₂ j] at h1
      have h2 : a₁ (g j) = y j := hAlgG ũ₁ j
      rw [h2] at h1
      simpa using h1
    have hzz : ∀ i, a₂ (z i) = a₁ (z i) := fun i => by
      have := congrFun hε0 i
      simpa [hε, sub_eq_zero] using this
    have ha : a₁ = a₂ := by
      obtain ⟨ũ1, -, hu1'⟩ := lift_exists_unique z hz C N hN ρ ((Ideal.Quotient.mk N).comp a₁) hu
        (fun i => a₁ (z i)) (fun i => rfl)
      have e1 : a₁ = ũ1 := hu1' a₁ ⟨hAlgR ũ₁, rfl, fun i => rfl⟩
      have e2 : a₂ = ũ1 := hu1' a₂ ⟨hAlgR ũ₂, by ext x; exact (hmk x).symm, hzz⟩
      rw [e1, e2]
    have : ũ₁.toRingHom = ũ₂.toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers s) ha
    exact AlgHom.ext fun x => congrArg (fun F => F x) this
  · intro u'
    set u₀ : A →+* C ⧸ N := u'.toRingHom.comp (algebraMap A A') with hu₀
    have hAlgQ : ∀ p : MvPolynomial ι R, u' (algebraMap A A' (MvPolynomial.aeval g p)) =
        Ideal.Quotient.mk N (algebraMap (MvPolynomial ι R) C p) := by
      intro p
      have := u'.commutes p
      simpa [hτ] using this
    have hu₀R : u₀.comp (algebraMap R A) = (Ideal.Quotient.mk N).comp ρ := by
      ext r
      have := hAlgQ (MvPolynomial.C r)
      simpa [hu₀, ρ] using this
    have hu₀g : ∀ j, u₀ (g j) = Ideal.Quotient.mk N (y j) := by
      intro j
      have := hAlgQ (MvPolynomial.X j)
      simpa [hu₀, y] using this
    have hu₀s : IsUnit (u₀ s) :=
      (IsLocalization.Away.algebraMap_isUnit (S := A') s).map u'.toRingHom
    choose t0 ht0 using fun i => Ideal.Quotient.mk_surjective (u₀ (z i))
    obtain ⟨ũ0, ⟨h1, h2, h3⟩, -⟩ := lift_exists_unique z hz C N hN ρ u₀ hu₀R t0 ht0
    have hdet : IsUnit (Matrix.of fun j c => ũ0 (D c (g j))).det := by
      rw [hMatdet]
      refine isUnit_of_isUnit_mk' N hN ?_
      have := congrArg (fun F => F s) h2
      rw [show Ideal.Quotient.mk N (ũ0 s) = u₀ s from this]
      exact hu₀s
    have he : ∀ j, y j - ũ0 (g j) ∈ N := by
      intro j
      rw [← Ideal.Quotient.eq]
      have := congrArg (fun F => F (g j)) h2
      simp only [RingHom.comp_apply] at this
      rw [this, hu₀g]
    obtain ⟨ε, hεN, hε⟩ := solve_aux _ hdet N (fun j => y j - ũ0 (g j)) he
    set ũ1 := twistHom N hN ũ0 D ε hεN with hũ1
    have h11 : ũ1.comp (algebraMap R A) = ρ := by
      ext r
      rw [RingHom.comp_apply, hũ1, twistHom_algebraMap]
      exact congrArg (fun F => F r) h1
    have h12 : (Ideal.Quotient.mk N).comp ũ1 = u₀ := by
      ext x
      exact (mk_twistHom N hN ũ0 D ε hεN x).trans (congrArg (fun F => F x) h2)
    have h13 : ∀ j, ũ1 (g j) = y j := by
      intro j
      rw [hũ1, twistHom_mulVec N hN ũ0 D ε hεN g j, hε]
      ring
    have hs1 : IsUnit (ũ1 s) := by
      refine isUnit_of_isUnit_mk' N hN ?_
      have := congrArg (fun F => F s) h12
      rw [show Ideal.Quotient.mk N (ũ1 s) = u₀ s from this]
      exact hu₀s
    let ũ' : A' →+* C := IsLocalization.Away.lift s hs1
    have hlift : ũ'.comp (algebraMap A A') = ũ1 := IsLocalization.Away.lift_comp s hs1
    have hc : ∀ p : MvPolynomial ι R, ũ' (algebraMap (MvPolynomial ι R) A' p) =
        algebraMap (MvPolynomial ι R) C p := by
      intro p
      have e1 : ũ' (algebraMap A A' (MvPolynomial.aeval g p)) = ũ1 (MvPolynomial.aeval g p) :=
        congrArg (fun F => F (MvPolynomial.aeval g p)) hlift
      rw [hτ, e1]
      exact hP ũ1 h11 h13 p
    refine ⟨{ ũ' with commutes' := hc }, ?_⟩
    refine AlgHom.ext fun x => ?_
    have : (Ideal.Quotient.mk N).comp ũ' = u'.toRingHom := by
      refine IsLocalization.ringHom_ext (Submonoid.powers s) ?_
      rw [RingHom.comp_assoc, hlift, h12]
    exact congrArg (fun F => F x) this

/-- **Jacobian criterion.** If `A` is étale over `R[ι]` through `z`, `D c` are the `R`-derivations
dual to the coordinates `z`, and `g : ι → A` has Jacobian determinant `s`, then `R[ι] → A_s`,
`X i ↦ g i`, is étale. -/
private theorem etale_away {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] {ι : Type u}
    [Fintype ι] [DecidableEq ι] (z g : ι → A)
    (hz : (MvPolynomial.aeval z : MvPolynomial ι R →ₐ[R] A).toRingHom.Etale)
    (D : ι → Derivation R A A) (hD : ∀ c j, D c (z j) = if c = j then 1 else 0)
    (s : A) (hs : s = (Matrix.of fun j c => D c (g j)).det)
    (A' : Type u) [CommRing A'] [Algebra A A'] [IsLocalization.Away s A'] :
    ((algebraMap A A').comp
      (MvPolynomial.aeval g : MvPolynomial ι R →ₐ[R] A).toRingHom).Etale := by
  have hF := formallyEtale_away z g hz D hD s hs A'
  have hFP_RA : Algebra.FinitePresentation R A := by
    letI σz : Algebra (MvPolynomial ι R) A :=
      (MvPolynomial.aeval z : MvPolynomial ι R →ₐ[R] A).toRingHom.toAlgebra
    haveI : Algebra.Etale (MvPolynomial ι R) A := hz
    haveI : IsScalarTower R (MvPolynomial ι R) A :=
      IsScalarTower.of_algebraMap_eq fun r => (MvPolynomial.aeval_C z r).symm
    exact Algebra.FinitePresentation.trans R (MvPolynomial ι R) A
  letI σg : Algebra (MvPolynomial ι R) A :=
    (MvPolynomial.aeval g : MvPolynomial ι R →ₐ[R] A).toRingHom.toAlgebra
  haveI : IsScalarTower R (MvPolynomial ι R) A :=
    IsScalarTower.of_algebraMap_eq fun r => (MvPolynomial.aeval_C g r).symm
  haveI hFP1 : Algebra.FinitePresentation (MvPolynomial ι R) A :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R (MvPolynomial ι R) A
  letI τalg : Algebra (MvPolynomial ι R) A' := ((algebraMap A A').comp
    (MvPolynomial.aeval g : MvPolynomial ι R →ₐ[R] A).toRingHom).toAlgebra
  haveI : IsScalarTower (MvPolynomial ι R) A A' := IsScalarTower.of_algebraMap_eq fun p => rfl
  haveI hFP2 : Algebra.FinitePresentation A A' := IsLocalization.Away.finitePresentation s
  haveI : Algebra.FinitePresentation (MvPolynomial ι R) A' :=
    Algebra.FinitePresentation.trans (MvPolynomial ι R) A A'
  show Algebra.Etale (MvPolynomial ι R) A'
  exact Algebra.Etale.mk hF inferInstance

/-! ### Schemes: étaleness of a map over an affine-space bundle -/

private theorem theta_bijective {Sa : Scheme.{u}} [IsAffine Sa] (n : Type u) :
    Function.Bijective (MvPolynomial.eval₂Hom (R := Γ(Sa, ⊤)) (S₁ := Γ(𝔸(n; Sa), ⊤))
      (Scheme.Hom.appTop (𝔸(n; Sa) ↘ Sa)).hom (AffineSpace.coord Sa)) := by
  have e : CommRingCat.ofHom (MvPolynomial.eval₂Hom (R := Γ(Sa, ⊤)) (S₁ := Γ(𝔸(n; Sa), ⊤))
      (Scheme.Hom.appTop (𝔸(n; Sa) ↘ Sa)).hom (AffineSpace.coord Sa)) =
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n Γ(Sa, ⊤)))).inv ≫
        (AffineSpace.isoOfIsAffine n Sa).hom.appTop := by
    rw [AffineSpace.isoOfIsAffine_hom_appTop]
    simp
  have h1 : IsIso (Scheme.Hom.appTop (AffineSpace.isoOfIsAffine n Sa).hom) := by
    show IsIso (Scheme.Γ.map (AffineSpace.isoOfIsAffine n Sa).hom.op)
    infer_instance
  have : IsIso (CommRingCat.ofHom (MvPolynomial.eval₂Hom (R := Γ(Sa, ⊤)) (S₁ := Γ(𝔸(n; Sa), ⊤))
      (Scheme.Hom.appTop (𝔸(n; Sa) ↘ Sa)).hom (AffineSpace.coord Sa))) := by
    rw [e]; infer_instance
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-- A derivation of `𝒪_X`, evaluated on global sections. -/
private def dTop {Ua S : Scheme.{u}} {t : Ua ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit Ua.presheaf).Derivation t.c) :
    Γ(Ua, ⊤) →+ Γ(Ua, ⊤) :=
  D.d (X := op ⊤)

private theorem dTop_mul {Ua S : Scheme.{u}} {t : Ua ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit Ua.presheaf).Derivation t.c) (a b : Γ(Ua, ⊤)) :
    dTop D (a * b) = a * dTop D b + b * dTop D a := D.d_mul (X := op ⊤) a b

/-- A derivation of `𝒪_X` killing a subring of constants, as an algebra derivation. -/
private def topDerivation {Ua S : Scheme.{u}} {t : Ua ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit Ua.presheaf).Derivation t.c)
    (R : Type u) [CommRing R] [Algebra R Γ(Ua, ⊤)]
    (hk : ∀ r : R, dTop D (algebraMap R Γ(Ua, ⊤) r) = 0) :
    Derivation R Γ(Ua, ⊤) Γ(Ua, ⊤) :=
  Derivation.mk'
    { toFun := dTop D
      map_add' := map_add _
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, Algebra.smul_def, dTop_mul, hk, mul_zero, add_zero] }
    (fun a b => dTop_mul D a b)

private theorem topIso_comp {X : Scheme.{u}} (U : X.Opens) :
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ U.topIso.inv = U.ι.appTop := by
  rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop]
  erw [← X.presheaf.map_comp]
  rfl

private theorem isLocalization_top_basicOpen {X : Scheme.{u}} [IsAffine X] (f : Γ(X, ⊤)) :
    @IsLocalization.Away Γ(X, ⊤) _ f Γ((X.basicOpen f).toScheme, ⊤) _
      (X.basicOpen f).ι.appTop.hom.toAlgebra := by
  have h := (isAffineOpen_top X).isLocalization_basicOpen f
  letI : Algebra Γ(X, ⊤) Γ((X.basicOpen f).toScheme, ⊤) := (X.basicOpen f).ι.appTop.hom.toAlgebra
  let e : Γ(X, X.basicOpen f) ≃ₐ[Γ(X, ⊤)] Γ((X.basicOpen f).toScheme, ⊤) :=
    { (X.basicOpen f).topIso.symm.commRingCatIsoToRingEquiv with
      commutes' := fun r => by
        have := congrArg (fun F => F r) (congrArg CommRingCat.Hom.hom (topIso_comp (X.basicOpen f)))
        exact this }
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers f) e

private theorem topDerivation_apply {Ua S : Scheme.{u}} {t : Ua ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit Ua.presheaf).Derivation t.c)
    (R : Type u) [CommRing R] [Algebra R Γ(Ua, ⊤)]
    (hk : ∀ r : R, dTop D (algebraMap R Γ(Ua, ⊤) r) = 0) (a : Γ(Ua, ⊤)) :
    topDerivation D R hk a = dTop D a := rfl

/-- The affine core: over an affine base `Sa`, if `ψ1` is étale, `ψ2` is another map over the same
base, and the derivations `D c` kill the base and are dual to the coordinates of `ψ1`, then `ψ2` is
étale away from the vanishing locus of the Jacobian determinant. -/
private theorem etale_basicOpen_det {Sa Ua S : Scheme.{u}} [IsAffine Sa] [IsAffine Ua] {n : Type u}
    [Fintype n] [DecidableEq n] (q₀ : Ua ⟶ Sa) (ψ1 ψ2 : Ua ⟶ 𝔸(n; Sa)) [Etale ψ1]
    (h1 : ψ1 ≫ (𝔸(n; Sa) ↘ Sa) = q₀) (h2 : ψ2 ≫ (𝔸(n; Sa) ↘ Sa) = q₀) {t : Ua ⟶ S}
    (D : n → (PresheafOfModulesOfCommRing.unit Ua.presheaf).Derivation t.c)
    (hkill : ∀ c (r : Γ(Sa, ⊤)), dTop (D c) (q₀.appTop r) = 0)
    (hD : ∀ c j, dTop (D c) (ψ1.appTop (AffineSpace.coord Sa j)) = if c = j then 1 else 0) :
    Etale ((Ua.basicOpen (Matrix.of fun j c =>
      dTop (D c) (ψ2.appTop (AffineSpace.coord Sa j))).det).ι ≫ ψ2) := by
  classical
  letI : Algebra Γ(Sa, ⊤) Γ(Ua, ⊤) := q₀.appTop.hom.toAlgebra
  have hk : ∀ c, ∀ r : Γ(Sa, ⊤), dTop (D c) (algebraMap Γ(Sa, ⊤) Γ(Ua, ⊤) r) = 0 :=
    fun c r => hkill c r
  let D' : n → Derivation Γ(Sa, ⊤) Γ(Ua, ⊤) Γ(Ua, ⊤) := fun c => topDerivation (D c) _ (hk c)
  let θ := MvPolynomial.eval₂Hom (R := Γ(Sa, ⊤)) (S₁ := Γ(𝔸(n; Sa), ⊤))
    (Scheme.Hom.appTop (𝔸(n; Sa) ↘ Sa)).hom (AffineSpace.coord Sa)
  have hθb : Function.Bijective θ := theta_bijective (Sa := Sa) n
  have key : ∀ ψ : Ua ⟶ 𝔸(n; Sa), ψ ≫ (𝔸(n; Sa) ↘ Sa) = q₀ →
      ψ.appTop.hom.comp θ = (MvPolynomial.aeval (fun j => ψ.appTop (AffineSpace.coord Sa j)) :
        MvPolynomial n Γ(Sa, ⊤) →ₐ[Γ(Sa, ⊤)] Γ(Ua, ⊤)).toRingHom := by
    intro ψ hψ
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · have := congrArg (fun F => F.appTop r) hψ
      simp only [Scheme.Hom.comp_appTop] at this
      show ψ.appTop.hom (θ (MvPolynomial.C r)) =
        (MvPolynomial.aeval _).toRingHom (MvPolynomial.C r)
      rw [show θ (MvPolynomial.C r) = _ from MvPolynomial.eval₂Hom_C _ _ _]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
      exact this
    · simp [θ]
  have hz : (MvPolynomial.aeval (fun j => ψ1.appTop (AffineSpace.coord Sa j)) :
      MvPolynomial n Γ(Sa, ⊤) →ₐ[Γ(Sa, ⊤)] Γ(Ua, ⊤)).toRingHom.Etale := by
    rw [← key ψ1 h1]
    have h := (HasRingHomProperty.iff_of_isAffine (P := @Etale) (f := ψ1)).1 inferInstance
    exact RingHom.Etale.respectsIso.2 ψ1.appTop.hom (RingEquiv.ofBijective θ hθb) h
  have hUa : IsAffineOpen (Ua.basicOpen (Matrix.of fun j c =>
      dTop (D c) (ψ2.appTop (AffineSpace.coord Sa j))).det) := (isAffineOpen_top Ua).basicOpen _
  haveI : IsAffine (Ua.basicOpen (Matrix.of fun j c =>
      dTop (D c) (ψ2.appTop (AffineSpace.coord Sa j))).det).toScheme := hUa
  set s := (Matrix.of fun j c => dTop (D c) (ψ2.appTop (AffineSpace.coord Sa j))).det with hs
  letI : Algebra Γ(Ua, ⊤) Γ((Ua.basicOpen s).toScheme, ⊤) :=
    (Ua.basicOpen s).ι.appTop.hom.toAlgebra
  haveI loc := isLocalization_top_basicOpen (X := Ua) s
  have hE := etale_away (R := Γ(Sa, ⊤)) (fun j => ψ1.appTop (AffineSpace.coord Sa j))
    (fun j => ψ2.appTop (AffineSpace.coord Sa j)) hz D'
    (fun c j => by rw [topDerivation_apply]; exact hD c j) s hs Γ((Ua.basicOpen s).toScheme, ⊤)
  have h3 := (RingHom.Etale.respectsIso.2 _ (RingEquiv.ofBijective θ hθb).symm hE)
  have h4 : ((algebraMap Γ(Ua, ⊤) Γ((Ua.basicOpen s).toScheme, ⊤)).comp
      (MvPolynomial.aeval (fun j => ψ2.appTop (AffineSpace.coord Sa j)) :
        MvPolynomial n Γ(Sa, ⊤) →ₐ[Γ(Sa, ⊤)] Γ(Ua, ⊤)).toRingHom).comp
        (RingEquiv.ofBijective θ hθb).symm.toRingHom =
      ((Ua.basicOpen s).ι ≫ ψ2).appTop.hom := by
    rw [← key ψ2 h2, Scheme.Hom.comp_appTop]
    ext x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    have e : θ ((RingEquiv.ofBijective θ hθb).symm x) = x :=
      (RingEquiv.ofBijective θ hθb).apply_symm_apply x
    rw [e]
    rfl
  rw [h4] at h3
  exact (HasRingHomProperty.iff_of_isAffine (P := @Etale)).2 h3

private theorem appLE_top_eq' {S : Scheme.{u}} (V : S.Opens) (y : Γ(S, V)) (h : ⊤ ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ h y = V.topIso.inv y := by
  rw [Scheme.Opens.topIso_inv]
  simp only [Scheme.Hom.appLE, Scheme.Opens.ι_app, CommRingCat.comp_apply,
    Scheme.Opens.toScheme_presheaf_map]
  erw [← S.presheaf.map_comp]
  rfl

private theorem appTop_eq_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (h : ⊤ ≤ f ⁻¹ᵁ ⊤) :
    f.appTop = f.appLE ⊤ ⊤ h := by
  have : (homOfLE h).op = 𝟙 (op (⊤ : X.Opens)) := rfl
  simp only [Scheme.Hom.appLE]
  erw [this, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens)
    (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

private theorem kill_top {M₀ U S : Scheme.{u}} {t : U ⟶ S} (ψ0 : U ⟶ M₀) (S₀ : M₀.Opens)
    (U₀ : U.Opens) (e : U₀ ≤ ψ0 ⁻¹ᵁ S₀) (q₀ : U₀.toScheme ⟶ S₀.toScheme)
    (hq : q₀ ≫ S₀.ι = U₀.ι ≫ ψ0)
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation t.c)
    (R : (PresheafOfModulesOfCommRing.unit U₀.toScheme.presheaf).Derivation (U₀.ι ≫ t).c)
    (hR : ∀ (Y : U.Opens) (b : Γ(U, Y)),
      R.d (X := op (U₀.ι ⁻¹ᵁ Y)) (U₀.ι.app Y b) = U₀.ι.app Y (D.d (X := op Y) b))
    (hkill : ∀ (Y : M₀.Opens) (V : U.Opens) (e : V ≤ ψ0 ⁻¹ᵁ Y) (r : Γ(M₀, Y)),
      D.d (X := op V) (ψ0.appLE Y V e r) = 0) (r : Γ(S₀.toScheme, ⊤)) :
    dTop R (q₀.appTop r) = 0 := by
  obtain ⟨r', hr'⟩ : ∃ r' : Γ(M₀, S₀), S₀.ι.appLE S₀ ⊤ (by simp) r' = r :=
    ⟨S₀.topIso.hom r, by rw [appLE_top_eq']; exact Iso.hom_inv_id_apply _ _⟩
  subst hr'
  have h1 : q₀.appTop (S₀.ι.appLE S₀ ⊤ (by simp) r') =
      (q₀ ≫ S₀.ι).appLE S₀ ⊤ (by simp) r' := by
    rw [appTop_eq_appLE q₀ (by simp),
      ← Scheme.Hom.appLE_comp_appLE q₀ S₀.ι S₀ ⊤ ⊤ (by simp) (by simp)]
    rfl
  have h2 : (q₀ ≫ S₀.ι).appLE S₀ ⊤ (by simp) r' =
      (U₀.ι ≫ ψ0).appLE S₀ ⊤ (fun y _ => e y.2) r' :=
    congrArg (fun F => F r') (congrArg CommRingCat.Hom.hom (appLE_congr_hom hq S₀ ⊤ _ _))
  rw [h1, h2, ← Scheme.Hom.appLE_comp_appLE U₀.ι ψ0 S₀ U₀ ⊤ e (by simp)]
  have hb := hkill S₀ U₀ e r'
  show R.d (X := op ⊤) (U₀.toScheme.presheaf.map (homOfLE (by simp : ⊤ ≤ U₀.ι ⁻¹ᵁ U₀)).op
    (U₀.ι.app U₀ (ψ0.appLE S₀ U₀ e r'))) = 0
  rw [R.d_map, hR U₀ (ψ0.appLE S₀ U₀ e r'), hb]
  erw [map_zero, map_zero]
  rfl

/-- Restriction of a derivation to an open subscheme. -/
private theorem exists_restrict_top {U S : Scheme.{u}} (U₀ : U.Opens) (t : U ⟶ S)
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation t.c) :
    ∃ R : (PresheafOfModulesOfCommRing.unit U₀.toScheme.presheaf).Derivation (U₀.ι ≫ t).c,
      ∀ (Y : U.Opens) (b : Γ(U, Y)),
        R.d (X := op (U₀.ι ⁻¹ᵁ Y)) (U₀.ι.app Y b) = U₀.ι.app Y (D.d (X := op Y) b) :=
  (MMP.Etale.existsUnique_derivation_extension U₀.ι t D).exists

/-- If `ψ` is étale over the affine-space bundle `𝔸(n; M₀)` and `ψ''` is another map over `M₀`,
and derivations killing `M₀` are dual to the coordinates of `ψ`, then `ψ''` is étale near every
point where the Jacobian determinant does not vanish. -/
private theorem exists_etale_restrict {M₀ U S : Scheme.{u}} {n : Type u} [Fintype n]
    [DecidableEq n]
    (ψ ψ'' : U ⟶ 𝔸(n; M₀)) [Etale ψ]
    (hover : ψ'' ≫ (𝔸(n; M₀) ↘ M₀) = ψ ≫ (𝔸(n; M₀) ↘ M₀)) {t : U ⟶ S}
    (D : n → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation t.c)
    (hkill : ∀ c (Y : M₀.Opens) (V : U.Opens) (e : V ≤ (ψ ≫ (𝔸(n; M₀) ↘ M₀)) ⁻¹ᵁ Y)
      (r : Γ(M₀, Y)), (D c).d (X := op V) ((ψ ≫ (𝔸(n; M₀) ↘ M₀)).appLE Y V e r) = 0)
    (hD : ∀ c j, dTop (D c) (ψ.appTop (AffineSpace.coord M₀ j)) = if c = j then 1 else 0)
    (x : U)
    (hx : U.evaluation ⊤ x trivial (Matrix.of fun j c =>
      dTop (D c) (ψ''.appTop (AffineSpace.coord M₀ j))).det ≠ 0) :
    ∃ U'' : U.Opens, x ∈ U'' ∧ Etale (U''.ι ≫ ψ'') := by
  classical
  set p : 𝔸(n; M₀) ⟶ M₀ := 𝔸(n; M₀) ↘ M₀ with hp
  set ψ0 : U ⟶ M₀ := ψ ≫ p with hψ0
  set a : Γ(U, ⊤) := (Matrix.of fun j c =>
    dTop (D c) (ψ''.appTop (AffineSpace.coord M₀ j))).det with ha
  have hxa : x ∈ U.basicOpen a := by
    by_contra h
    exact hx ((Scheme.evaluation_eq_zero_iff_notMem_basicOpen U (U := ⊤) x trivial a).2 h)
  obtain ⟨S₀, hS₀, hxS₀, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := M₀) (x := ψ0 x) (U := ⊤) trivial
  obtain ⟨U₀, hU₀, hxU₀, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (X := U) (x := x) (U := ψ0 ⁻¹ᵁ S₀) hxS₀
  haveI : IsAffine S₀.toScheme := hS₀
  haveI : IsAffine U₀.toScheme := hU₀
  have e : U₀ ≤ ψ0 ⁻¹ᵁ S₀ := fun y hy => hsub hy
  let q₀ : U₀.toScheme ⟶ S₀.toScheme := ψ0.resLE S₀ U₀ e
  have hq : q₀ ≫ S₀.ι = U₀.ι ≫ ψ0 := Scheme.Hom.resLE_comp_ι ψ0 e
  let j := AffineSpace.map n S₀.ι
  have hpb := AffineSpace.isPullback_map (n := n) S₀.ι
  haveI : IsOpenImmersion j :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) hpb.flip
      inferInstance
  have c1 : (U₀.ι ≫ ψ) ≫ p = q₀ ≫ S₀.ι := by rw [hq, Category.assoc]
  have c2 : (U₀.ι ≫ ψ'') ≫ p = q₀ ≫ S₀.ι := by rw [hq, Category.assoc, hover]
  let ψ1 : U₀.toScheme ⟶ 𝔸(n; S₀.toScheme) := hpb.lift (U₀.ι ≫ ψ) q₀ c1
  let ψ2 : U₀.toScheme ⟶ 𝔸(n; S₀.toScheme) := hpb.lift (U₀.ι ≫ ψ'') q₀ c2
  have hψ1j : ψ1 ≫ j = U₀.ι ≫ ψ := hpb.lift_fst _ _ _
  have hψ2j : ψ2 ≫ j = U₀.ι ≫ ψ'' := hpb.lift_fst _ _ _
  have hψ1q : ψ1 ≫ (𝔸(n; S₀.toScheme) ↘ S₀.toScheme) = q₀ := hpb.lift_snd _ _ _
  have hψ2q : ψ2 ≫ (𝔸(n; S₀.toScheme) ↘ S₀.toScheme) = q₀ := hpb.lift_snd _ _ _
  haveI : Etale ψ1 := MorphismProperty.of_postcomp @Etale (W' := @Etale) ψ1 j
    (inferInstance : Etale j) (by rw [hψ1j]; infer_instance)
  choose Rc hRc using fun c => exists_restrict_top U₀ t (D c)
  have F1 : ∀ c (b : Γ(U, ⊤)), dTop (Rc c) (U₀.ι.appTop b) = U₀.ι.appTop (dTop (D c) b) :=
    fun c b => hRc c ⊤ b
  have hcoord : ∀ (ψ' : U ⟶ 𝔸(n; M₀)) (ψ'' : U₀.toScheme ⟶ 𝔸(n; S₀.toScheme)),
      ψ'' ≫ j = U₀.ι ≫ ψ' → ∀ i, ψ''.appTop (AffineSpace.coord S₀.toScheme i) =
        U₀.ι.appTop (ψ'.appTop (AffineSpace.coord M₀ i)) := by
    intro ψ' ψ''' h i
    have := congrArg (fun F => F.appTop (AffineSpace.coord M₀ i)) h
    simp only [Scheme.Hom.comp_appTop] at this
    rw [← AffineSpace.map_appTop_coord S₀.ι i]
    exact this
  have hD' : ∀ c i, dTop (Rc c) (ψ1.appTop (AffineSpace.coord S₀.toScheme i)) =
      if c = i then 1 else 0 := by
    intro c i
    rw [hcoord ψ ψ1 hψ1j i, F1, hD]
    split_ifs <;> simp
  have hkill' : ∀ c (r : Γ(S₀.toScheme, ⊤)), dTop (Rc c) (q₀.appTop r) = 0 :=
    fun c r => kill_top ψ0 S₀ U₀ e q₀ hq (D c) (Rc c) (hRc c) (hkill c) r
  have T := etale_basicOpen_det (Sa := S₀.toScheme) (Ua := U₀.toScheme) q₀ ψ1 ψ2 hψ1q hψ2q
    Rc hkill' hD'
  have hmat : (Matrix.of fun j c => dTop (Rc c) (ψ2.appTop (AffineSpace.coord S₀.toScheme j))) =
      U₀.ι.appTop.hom.mapMatrix (Matrix.of fun j c =>
        dTop (D c) (ψ''.appTop (AffineSpace.coord M₀ j))) := by
    ext j c
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [hcoord ψ'' ψ2 hψ2j j, F1]
  have hs : (Matrix.of fun j c =>
      dTop (Rc c) (ψ2.appTop (AffineSpace.coord S₀.toScheme j))).det = U₀.ι.appTop a := by
    rw [hmat, ha, ← RingHom.map_det]
  rw [hs] at T
  set U₁ := U₀.toScheme.basicOpen (U₀.ι.appTop a) with hU₁
  let x' : U₀.toScheme := ⟨x, hxU₀⟩
  have hx' : x' ∈ U₁ := by
    have h := Scheme.preimage_basicOpen U₀.ι (U := ⊤) a
    have hx0 : x' ∈ U₀.ι ⁻¹ᵁ U.basicOpen a := hxa
    rw [h] at hx0
    exact hx0
  refine ⟨U₀.ι ''ᵁ U₁, ⟨x', hx', rfl⟩, ?_⟩
  have hiso := Scheme.Hom.isoImage_hom_ι U₀.ι U₁
  have hE : Etale ((Scheme.Hom.isoImage U₀.ι U₁).hom ≫ (U₀.ι ''ᵁ U₁).ι ≫ ψ'') := by
    rw [← Category.assoc, hiso, Category.assoc, ← hψ2j, ← Category.assoc]
    haveI := T
    infer_instance
  have : (U₀.ι ''ᵁ U₁).ι ≫ ψ'' = (Scheme.Hom.isoImage U₀.ι U₁).inv ≫
      ((Scheme.Hom.isoImage U₀.ι U₁).hom ≫ (U₀.ι ''ᵁ U₁).ι ≫ ψ'') := by simp
  rw [this]
  haveI := hE
  infer_instance

/-! ### Derivations killing the monomials kill the pullbacks from `V ×_{𝔸^r} 𝔸_Q` -/

/-- A derivation of `𝒪_{U'}` relative to `B` which kills the pullbacks of the coordinates and of a
generating set of `k[Q]` kills the pullbacks of all local sections of `M = 𝔸^n_{V ×_{𝔸^r} 𝔸_Q}`. -/
private theorem kill_aux {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs B : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (n : Type u) (e : Vs ⟶ B) [IsOpenImmersion e] (sB : B ⟶ Spec K)
    (κ : K ⟶ AQ) (hk : prQ β a n ≫ Spec.map κ = prV β a n ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    {U' : Scheme.{u}} (φ' : U' ⟶ 𝔸(n; pullback a (Spec.map β))) (t : U' ⟶ B)
    (E : φ' ≫ prV β a n ≫ e = t)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (hz : ∀ i : n, D.d (X := op ⊤) (φ'.appTop (AffineSpace.coord _ i)) = 0)
    (hQ : ∀ x ∈ G,
      D.d (X := op ⊤) (φ'.appTop ((prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x))) = 0)
    (W : (𝔸(n; pullback a (Spec.map β))).Opens) (b : Γ(𝔸(n; pullback a (Spec.map β)), W)) :
    D.d (X := op (φ' ⁻¹ᵁ W)) (φ'.app W b) = 0 := by
  subst E
  have hV : ∀ (Y : Vs.Opens) (r : Γ(Vs, Y)),
      (prV β a n).app Y r ∈ killSubring φ' D (prV β a n ⁻¹ᵁ Y) :=
    fun Y r => kill_pullback φ' (prV β a n) e _ rfl D Y r
  have hz' : ∀ i : n, AffineSpace.coord _ i ∈ killSubring φ' D ⊤ := fun i => by
    show D.d (X := op (φ' ⁻¹ᵁ ⊤)) (φ'.app ⊤ _) = 0
    exact hz i
  have hQ' : ∀ x : AQ, (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv x) ∈
      killSubring φ' D ⊤ := by
    let ρ : AQ →+* Γ(𝔸(n; pullback a (Spec.map β)), ⊤) :=
      ((Scheme.ΓSpecIso AQ).inv ≫ (prQ β a n).appTop).hom
    have hsub : Subring.closure (G ∪ Set.range κ) ≤ (killSubring φ' D ⊤).comap ρ := by
      rw [Subring.closure_le]
      rintro x (hx | ⟨c, rfl⟩)
      · exact hQ x hx
      · show D.d (X := op (φ' ⁻¹ᵁ ⊤)) (φ'.app ⊤ _) = 0
        have h1 : (prQ β a n).appTop ((Scheme.ΓSpecIso AQ).inv (κ c)) =
            (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := by
          rw [← hk]
          exact congrArg (prQ β a n).appTop
            (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality κ) c)
        have h1' : ρ (κ c) = (prV β a n ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := h1
        rw [h1']
        exact D.d_app (X := op ⊤) (sB.appTop ((Scheme.ΓSpecIso K).inv c))
    rw [hG] at hsub
    exact fun x => hsub (Subring.mem_top x)
  have := kill_all (D := D) β a n φ' hV hQ' hz' W
  have hb : b ∈ killSubring φ' D W := this ▸ Subring.mem_top b
  exact hb

section chart

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

noncomputable section

/-- The morphism `V → 𝔸^r` of the base chart of a toroidal chart. -/
private abbrev uVc (c : ToroidalChartOverBase sB DB f DW w) :
    c.V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤))

/-- The morphism `𝔸_Q → 𝔸^r` of a toroidal chart. -/
private abbrev θAc (c : ToroidalChartOverBase sB DB f DW w) :
    Spec (CommRingCat.of (AddMonoidAlgebra k c.Q)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))

/-- The scheme `M₀ = V ×_{𝔸^r} 𝔸_Q`. -/
private abbrev M0c (c : ToroidalChartOverBase sB DB f DW w) : Scheme.{u} :=
  pullback (uVc c) (θAc c)

/-- A derivation of `𝒪_U` relative to `B` killing the monomials `χ^q` kills the pullbacks along
`ψ` of all local sections of `V ×_{𝔸^r} 𝔸_Q`. -/
private theorem kill_chart (c : ToroidalChartOverBase sB DB f DW w)
    (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
    (hχ : ∀ q : c.Q, D.d (X := op ⊤)
      ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uVc c) (θAc c)).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) = 0)
    (Y : (M0c c).Opens)
    (V : c.U.Opens) (e : V ≤ (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _)) ⁻¹ᵁ Y)
    (r : Γ(M0c c, Y)) :
    D.d (X := op V) ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _)).appLE Y V e r) = 0 := by
  haveI := c.etale_ψ
  let φu : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
      Γ(c.V.toScheme, ⊤) := CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down))
  let β : CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
      CommRingCat.of (AddMonoidAlgebra k c.Q) :=
    CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)
  let κ₀ : CommRingCat.of k ⟶ CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) :=
    CommRingCat.ofHom (algebraMap k _)
  let κ : CommRingCat.of k ⟶ CommRingCat.of (AddMonoidAlgebra k c.Q) :=
    CommRingCat.ofHom (algebraMap k _)
  have hκ : κ₀ ≫ β = κ := algebraMap_comp_mapDomain k _ _ c.θ
  have hφ : κ₀ ≫ φu = (Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    exact MvPolynomial.eval₂Hom_C _ _ x
  have hk := hk_aux β φu (ULift.{u} (Fin c.m)) κ₀ κ hκ (c.V.ι ≫ sB) hφ
  let p : 𝔸(ULift.{u} (Fin c.m); M0c c) ⟶ M0c c := 𝔸(ULift.{u} (Fin c.m); M0c c) ↘ M0c c
  let ψp : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); M0c c) :=
    AffineSpace.homOfVector (c.ψ ≫ p) (fun _ => 0)
  have hψp : ψp ≫ p = c.ψ ≫ p := AffineSpace.homOfVector_over _ _
  have hE : ψp ≫ prV β (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (ULift.{u} (Fin c.m)) ≫ c.V.ι =
      c.φ ≫ f := by
    rw [← c.pr_comp_ψ]
    have := congrArg (fun m => m ≫ pullback.fst (uVc c) (θAc c) ≫ c.V.ι) hψp
    simpa only [Category.assoc, p] using this
  have key := kill_aux β (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (ULift.{u} (Fin c.m)) c.V.ι sB κ
    hk (Set.range (AddMonoidAlgebra.of' k c.Q)) (closure_of'_union_range k c.Q) ψp (c.φ ≫ f) hE D
    (fun i => by rw [AffineSpace.homOfVector_appTop_coord]; exact map_zero _)
    (by
      rintro x ⟨q, rfl⟩
      have h1 : ψp.appTop ((prQ β (c.V.toScheme.toSpecΓ ≫ Spec.map φu)
          (ULift.{u} (Fin c.m))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) =
          (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd (uVc c) (θAc c)).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
              (AddMonoidAlgebra.of' k c.Q q)) := by
        have h2 : ψp ≫ p ≫ pullback.snd (uVc c) (θAc c) =
            c.ψ ≫ p ≫ pullback.snd (uVc c) (θAc c) := by
          rw [← Category.assoc, hψp, Category.assoc]
        have h3 := congrArg (fun F => F.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.of' k c.Q q))) h2
        simp only [Scheme.Hom.comp_appTop] at h3
        exact h3
      rw [h1]
      exact hχ q)
    (p ⁻¹ᵁ Y) (p.app Y r)
  rw [appLE_congr_hom hψp.symm Y V e (by rw [hψp]; exact e), Scheme.Hom.comp_appLE]
  show D.d (X := op V) (c.U.presheaf.map (homOfLE _).op (ψp.app (p ⁻¹ᵁ Y) (p.app Y r))) = 0
  rw [D.d_map, key]
  exact map_zero _

end

end chart

/-! ### A block determinant -/

private theorem det_block {A : Type*} [CommRing A] {m l : ℕ} (hl : l ≤ m)
    (F : Matrix (ULift (Fin m)) (ULift (Fin m)) A) (M : Matrix (Fin l) (Fin l) A)
    (h1 : ∀ (j c : ULift (Fin m)) (hj : j.down.val < l) (hc : c.down.val < l),
      F j c = M ⟨j.down.val, hj⟩ ⟨c.down.val, hc⟩)
    (h2 : ∀ (j c : ULift (Fin m)), l ≤ j.down.val → c.down.val < l → F j c = 0)
    (h3 : ∀ (j c : ULift (Fin m)), l ≤ j.down.val → l ≤ c.down.val →
      F j c = if j = c then 1 else 0) :
    F.det = M.det := by
  let e : Fin l ⊕ Fin (m - l) ≃ ULift (Fin m) :=
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hl))).trans Equiv.ulift.symm
  have he1 : ∀ i : Fin l, (e (Sum.inl i)).down.val = i.val := fun i => by
    simp [e, finSumFinEquiv]
  have he2 : ∀ i : Fin (m - l), (e (Sum.inr i)).down.val = l + i.val := fun i => by
    simp [e, finSumFinEquiv]
  have hfb : F.submatrix e e = Matrix.fromBlocks M (F.submatrix e e).toBlocks₁₂ 0 1 := by
    ext (i | i) (c | c)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
      rw [h1 _ _ (by rw [he1]; exact i.2) (by rw [he1]; exact c.2)]
      congr 1 <;> ext <;> simp [he1]
    · rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact h2 _ _ (by rw [he2]; omega) (by rw [he1]; exact c.2)
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [h3 _ _ (by rw [he2]; omega) (by rw [he2]; omega)]
      by_cases h : i = c
      · subst h; simp
      · have : e (Sum.inr i) ≠ e (Sum.inr c) := fun h' => h (Sum.inr_injective (e.injective h'))
        simp [this, h]
  rw [← Matrix.det_submatrix_equiv_self e F, hfb, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
    mul_one]

end CbCoord

/-- **Replacing chart coordinates by functions with invertible Jacobian.** Let `c` be a toroidal
chart at `w`, `x` a point of its source over `w`, `l ≤ m` and `g_1, …, g_l` global functions on
`U` whose Jacobian `det (∂g_i/∂z_c (x))_{i, c ≤ l}` with respect to the coordinate derivations
`∂/∂z_c` is nonzero. Let `ψ''` have the components of `ψ` in `V ×_{𝔸^r} 𝔸_Q` and in the
coordinates `z_{l+1}, …, z_m`, and `g_1, …, g_l` as its first `l` coordinates. Then on some open
neighbourhood `U''` of `x` the restrictions of `φ` and `ψ''` satisfy the conditions of a toroidal
chart with the same `(V, u, Q, θ, m)`. -/
@[mmp "lem_tzn1_cb_submanifold_chart_coordinates"]
public theorem ToroidalChartOverBase.exists_isChart_of_det_coordDerivation_ne_zero
    {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    (x : c.U) (hx : c.φ.base x = w) {l : ℕ} (hl : l ≤ c.m) (g : Fin l → Γ(c.U, ⊤)) :
    let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
    let z : Fin c.m → Γ(c.U, ⊤) := fun j ↦ c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)
    let ψ'' := AffineSpace.homOfVector (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ pullback
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))))
      (fun j : ULift.{u} (Fin c.m) ↦
        if h : j.down.val < l then g ⟨j.down.val, h⟩ else c.ψ.appTop (AffineSpace.coord _ j))
    ∀ dz : Fin c.m → (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c,
      (∀ j i, (dz j).d (X := op ⊤) (z i) = if j = i then (1 : Γ(c.U, ⊤)) else 0) →
      (∀ j q, (dz j).d (X := op ⊤) (χ q) = 0) →
      c.U.evaluation ⊤ x trivial (Matrix.det (Matrix.of fun i j : Fin l ↦
        ((dz (Fin.castLE hl j)).d (X := op ⊤) (g i) : Γ(c.U, ⊤)))) ≠ 0 →
      ∃ U'' : c.U.Opens, x ∈ U'' ∧
        Etale (U''.ι ≫ c.φ) ∧ w ∈ Set.range (U''.ι ≫ c.φ).base ∧
        Set.range ((U''.ι ≫ c.φ) ≫ f).base ⊆ (c.V : Set B) ∧ Etale (U''.ι ≫ ψ'') ∧
        (U''.ι ≫ ψ'') ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.fst
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) ≫ c.V.ι =
          (U''.ι ≫ c.φ) ≫ f ∧
        DW.comap (U''.ι ≫ c.φ) = ((monoidToricBoundary k c.Q).comap
          ((𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))).comap
          (U''.ι ≫ ψ'') := by
  intro χ z ψ'' dz hz hχ hdet
  classical
  haveI := c.etale_ψ
  haveI := c.etale_φ
  set p : 𝔸(ULift.{u} (Fin c.m); CbCoord.M0c c) ⟶ CbCoord.M0c c :=
    𝔸(ULift.{u} (Fin c.m); CbCoord.M0c c) ↘ CbCoord.M0c c with hp
  have hover : ψ'' ≫ p = c.ψ ≫ p := AffineSpace.homOfVector_over _ _
  let D : ULift.{u} (Fin c.m) →
      (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c :=
    fun i => dz i.down
  have hkill : ∀ i (Y : (CbCoord.M0c c).Opens) (V : c.U.Opens) (e : V ≤ (c.ψ ≫ p) ⁻¹ᵁ Y)
      (r : Γ(CbCoord.M0c c, Y)),
      (D i).d (X := op V) ((c.ψ ≫ p).appLE Y V e r) = 0 :=
    fun i Y V e r => CbCoord.kill_chart c (dz i.down) (fun q => hχ i.down q) Y V e r
  have hD : ∀ i j, CbCoord.dTop (D i) (c.ψ.appTop (AffineSpace.coord _ j)) =
      if i = j then 1 else 0 := by
    intro i j
    have h1 := hz i.down j.down
    have e : (if i.down = j.down then (1 : Γ(c.U, ⊤)) else 0) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h; simp
      · have h' : i.down ≠ j.down := fun h'' => h (ULift.ext h'')
        simp [h, h']
    exact h1.trans e
  have hv : ∀ j : ULift.{u} (Fin c.m), ψ''.appTop (AffineSpace.coord _ j) =
      if h : j.down.val < l then g ⟨j.down.val, h⟩ else c.ψ.appTop (AffineSpace.coord _ j) :=
    fun j => AffineSpace.homOfVector_appTop_coord _ _ j
  have hF : (Matrix.of fun j i => CbCoord.dTop (D i) (ψ''.appTop (AffineSpace.coord _ j))).det =
      (Matrix.of fun i j : Fin l ↦ CbCoord.dTop (dz (Fin.castLE hl j)) (g i)).det := by
    refine CbCoord.det_block hl _ _ ?_ ?_ ?_
    · intro j i hj hi
      have : Fin.castLE hl ⟨i.down.val, hi⟩ = i.down := Fin.ext rfl
      simp only [Matrix.of_apply, hv, dif_pos hj, this]
      rfl
    · intro j i hj hi
      simp only [Matrix.of_apply, hv, dif_neg (not_lt.2 hj)]
      rw [hD]
      have h' : i ≠ j := fun h => by
        subst h; omega
      simp [h']
    · intro j i hj hi
      simp only [Matrix.of_apply, hv, dif_neg (not_lt.2 hj)]
      rw [hD]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := fun h'' => h h''.symm
        simp [h, h']
  have hx' : c.U.evaluation ⊤ x trivial (Matrix.of fun j i =>
      CbCoord.dTop (D i) (ψ''.appTop (AffineSpace.coord _ j))).det ≠ 0 := by
    rw [hF]; exact hdet
  obtain ⟨U'', hxU, hEt⟩ := CbCoord.exists_etale_restrict (M₀ := CbCoord.M0c c) c.ψ ψ'' hover D
    hkill hD x hx'
  have e1 : ψ'' ≫ p ≫ pullback.fst (CbCoord.uVc c) (CbCoord.θAc c) ≫ c.V.ι = c.φ ≫ f := by
    rw [← Category.assoc ψ'' p, hover, Category.assoc]
    exact c.pr_comp_ψ
  have key : ∀ ψ' : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); CbCoord.M0c c), ψ' ≫ p = c.ψ ≫ p →
      ((monoidToricBoundary k c.Q).comap (p ≫ pullback.snd (CbCoord.uVc c) (CbCoord.θAc c))).comap
        ψ' = ((monoidToricBoundary k c.Q).comap
          (p ≫ pullback.snd (CbCoord.uVc c) (CbCoord.θAc c))).comap c.ψ := by
    intro ψ' hψ'
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      ← Category.assoc ψ' p, hψ', Category.assoc]
  refine ⟨U'', hxU, inferInstance, ⟨⟨x, hxU⟩, hx⟩, ?_, hEt, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact c.range_subset ⟨U''.ι.base y, rfl⟩
  · simp only [Category.assoc]
    rw [e1]
  · calc DW.comap (U''.ι ≫ c.φ) = (DW.comap c.φ).comap U''.ι :=
          Scheme.IdealSheafData.comap_comp _ _ _
      _ = (((monoidToricBoundary k c.Q).comap
            (p ≫ pullback.snd (CbCoord.uVc c) (CbCoord.θAc c))).comap c.ψ).comap U''.ι := by
          rw [c.comap_eq]
      _ = (((monoidToricBoundary k c.Q).comap
            (p ≫ pullback.snd (CbCoord.uVc c) (CbCoord.θAc c))).comap ψ'').comap U''.ι := by
          rw [key ψ'' hover]
      _ = ((monoidToricBoundary k c.Q).comap
            (p ≫ pullback.snd (CbCoord.uVc c) (CbCoord.θAc c))).comap (U''.ι ≫ ψ'') :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm

end MMP
