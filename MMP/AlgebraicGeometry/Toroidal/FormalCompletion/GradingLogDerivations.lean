module
public import MMP.AlgebraicGeometry.Toroidal.FormalCompletion.GradedLocalModel
public import MMP.AlgebraicGeometry.Toroidal.FormalCompletion.CoordinateDerivations
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartCoordWeightAux
import all MMP.AlgebraicGeometry.Toroidal.FormalCompletion.CoordinateDerivations

/-!
# The logarithmic derivations on the formal grading

Let `(V, u, Q, θ, m, φ, ψ)` with point `x̃ ∈ U` be a sharp chart (`SharpChartOverBase`) at a point
`w` of a `B`-scheme `(W, D_W, f)` over a field `k` of characteristic zero, `b = f(w)`. Let
`A = ⨁_{γ ∈ Γ_f} A_γ` be the graded local model of the chart
(`ToroidalChartOverBase.gradedLocalModel`), graded by `Γ_f = Qᵍᵖ / L_sat` for the saturated base
lattice `L_sat`, with ideal `𝔫 = 𝔪_b A + (χ^q : 0 ≠ q ∈ Q)`, `Â` its `𝔫`-adic completion and `Â_γ`
the closure of `A_γ` in `Â`, so that `𝒪̂_{U,x̃} ≅ Â[[t_1, …, t_m]]` with `t_j = ψ^* z_j - a_j`
(`SharpChartOverBase.exists_adicCompletion_ringEquiv_mvPowerSeries`).

For `ℓ ∈ Hom(Qᵍᵖ / θᵍᵖ(ℤ^r), k)`, the basis derivation `δ_ℓ` of `𝒪_U` relative to `B`
(`ToroidalChartOverBase.exists_basis_pullback_logDerivations`) kills `𝒪_V` and the `z_j` and
multiplies `χ^q` by `ℓ(q)`. Since `k` is torsion free, `ℓ` vanishes on the finite group
`L_sat / θᵍᵖ(ℤ^r)`, so it factors through `Γ_f`. The derivation `δ_ℓ` extends to `𝒪̂_{U,x̃}`, and
under `𝒪̂_{U,x̃} ≅ Â[[t]]` the extension acts on `h_γ t^α`, `h_γ ∈ Â_γ`, by multiplication with
`ℓ(γ)`.

## Main results

* `SharpChartOverBase.exists_derivation_adicCompletion_monomial_eq`: `ℓ` factors through `Γ_f`, and
  `δ_ℓ` extends to a derivation `δ̂_ℓ` of `𝒪̂_{U,x̃}` with `δ̂_ℓ (h_γ t^α) = ℓ(γ) h_γ t^α` for
  `h_γ ∈ Â_γ`.

## Implementation notes

* As in `SharpChartOverBase.exists_derivation_adicCompletion_eq_pderiv`, completed local rings are
  `AdicCompletion (IsLocalRing.maximalIdeal R) R`, `Â` is `AdicCompletion 𝔫 A` and `Â[[t]]` is
  `MvPowerSeries (Fin m) Â`; `h t^α` is `MvPowerSeries.monomial α h`.
* `Â_γ` is the closure of `A_γ` for the `𝔫`-adic topology: `h ∈ Â_γ` when for every `n` some
  `a ∈ A_γ` has `h - a ∈ 𝔫ⁿ Â`.
* The derivation `δ_ℓ` is any derivation `D` of `𝒪_U` relative to `B` with `D(z_l) = 0` and
  `D(χ^q) = ℓ(q) χ^q` on global sections; by the uniqueness clause of
  `ToroidalChartOverBase.exists_basis_pullback_logDerivations` it is the basis derivation. The
  scalar `ℓ(q) ∈ k` acts through the structure morphism `B ⟶ Spec k`.
* The identification `𝒪̂_{U,x̃} ≅ Â[[t]]` is any ring isomorphism `e` with the compatibilities of
  `SharpChartOverBase.exists_adicCompletion_ringEquiv_mvPowerSeries`; the conclusion holds for
  every such `e`, so the hypothesis `κ(x̃) = κ(b)` and the exactness of the chart are not assumed.
* "Extends to `𝒪̂_{U,x̃}`" is the existence of a derivation `δ̂_ℓ` of `𝒪̂_{U,x̃}` agreeing with
  `δ_ℓ` on the image of every section of `𝒪_U` near `x̃`. Any such extension maps `𝒦 𝒪̂_{U,x̃}`
  into itself whenever `δ_ℓ` preserves an ideal `𝒦` of `𝒪_U`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Opposite

universe u

namespace MMP

namespace FormalLogDerAux

/-- A derivation of `R` preserving an ideal `J` induces a derivation of `R ⧸ J`. -/
private theorem exists_derivation_quotient {R : Type*} [CommRing R] (J : Ideal R)
    (δ : Derivation ℤ R R) (h : ∀ x ∈ J, δ x ∈ J) :
    ∃ δ' : Derivation ℤ (R ⧸ J) (R ⧸ J),
      ∀ r, δ' (Ideal.Quotient.mk J r) = Ideal.Quotient.mk J (δ r) := by
  let f : R ⧸ J →+ R ⧸ J :=
    QuotientAddGroup.map J.toAddSubgroup J.toAddSubgroup (δ : R →ₗ[ℤ] R).toAddMonoidHom
      (fun x hx => h x hx)
  have hf : ∀ r, f.toIntLinearMap (Ideal.Quotient.mk J r) = Ideal.Quotient.mk J (δ r) :=
    fun r => rfl
  refine ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap f) (fun a b => ?_), hf⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, hf, hf, hf, Derivation.leibniz]
  simp [smul_eq_mul]

/-- A derivation preserving an ideal preserves its powers. -/
private theorem derivation_mem_pow {R : Type*} [CommRing R] (𝔞 : Ideal R) (δ : Derivation ℤ R R)
    (h : ∀ x ∈ 𝔞, δ x ∈ 𝔞) (n : ℕ) : ∀ x ∈ 𝔞 ^ n, δ x ∈ 𝔞 ^ n := by
  induction n with
  | zero => intro x _; simp
  | succ n ih =>
    intro x hx
    rw [pow_succ'] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_mul ha (ih b hb)) ?_
      rw [mul_comm b]
      exact Ideal.mul_mem_mul (h a ha) hb
    · rw [map_add]; exact Ideal.add_mem _ hx hy

/-- A derivation sending a generating set of an ideal into the ideal preserves the ideal. -/
private theorem derivation_mem_span {R : Type*} [CommRing R] (S : Set R) (δ : Derivation ℤ R R)
    (h : ∀ x ∈ S, δ x ∈ Ideal.span S) : ∀ x ∈ Ideal.span S, δ x ∈ Ideal.span S := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y hx hy ihx ihy => rw [map_add]; exact Ideal.add_mem _ ihx ihy
  | smul a x hx ihx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ihx) (Ideal.mul_mem_right _ _ hx)

/-- A derivation of `R` preserving an ideal `𝔞` induces a derivation of the `𝔞`-adic completion,
compatible with the truncations. -/
private theorem exists_derivation_adicCompletion {R : Type*} [CommRing R] (𝔞 : Ideal R)
    (δ : Derivation ℤ R R) (h : ∀ x ∈ 𝔞, δ x ∈ 𝔞) :
    ∃ δ' : Derivation ℤ (AdicCompletion 𝔞 R) (AdicCompletion 𝔞 R),
      ∀ (n : ℕ) (x : AdicCompletion 𝔞 R) (r : R),
        x.val n = Ideal.Quotient.mk (𝔞 ^ n • ⊤ : Ideal R) r →
          (δ' x).val n = Ideal.Quotient.mk (𝔞 ^ n • ⊤ : Ideal R) (δ r) := by
  have h1 : ∀ n : ℕ, ∃ δn : Derivation ℤ (R ⧸ (𝔞 ^ n • ⊤ : Ideal R)) (R ⧸ (𝔞 ^ n • ⊤ : Ideal R)),
      ∀ r, δn (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (δ r) := fun n =>
    exists_derivation_quotient _ δ (fun x hx => by
      rw [smul_eq_mul, Ideal.mul_top] at hx ⊢
      exact derivation_mem_pow 𝔞 δ h n x hx)
  choose δn hδn using h1
  have key : ∀ {m n : ℕ} (hmn : m ≤ n) (y : R ⧸ (𝔞 ^ n • ⊤ : Ideal R)),
      AdicCompletion.transitionMap 𝔞 R hmn (δn n y) =
        δn m (AdicCompletion.transitionMap 𝔞 R hmn y) := by
    intro m n hmn y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    have e1 : ∀ s : R, AdicCompletion.transitionMap 𝔞 R hmn
        (Ideal.Quotient.mk (𝔞 ^ n • ⊤ : Ideal R) s) =
        Ideal.Quotient.mk (𝔞 ^ m • ⊤ : Ideal R) s := fun s => rfl
    rw [hδn, e1, e1, hδn]
  let f : AdicCompletion 𝔞 R → AdicCompletion 𝔞 R := fun x =>
    ⟨fun n => δn n (x.val n), fun {m n} hmn => by rw [key hmn, x.property hmn]⟩
  have hf : ∀ n x, (f x).val n = δn n (x.val n) := fun n x => rfl
  let g : AdicCompletion 𝔞 R →+ AdicCompletion 𝔞 R :=
    { toFun := f
      map_zero' := by ext n; rw [hf]; simp
      map_add' := fun x y => by ext n; rw [hf]; simp [hf] }
  have hg : ∀ x, g x = f x := fun _ => rfl
  refine ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap g) (fun a b => ?_), ?_⟩
  · ext n
    show (f (a * b)).val n = _
    rw [hf]
    simp [hg, hf, smul_eq_mul, Derivation.leibniz]
  · intro n x r hx
    show (f x).val n = _
    rw [hf, hx, hδn]

/-- Applying a derivation coefficientwise gives a derivation of the power series ring. -/
private theorem exists_derivation_mvPowerSeries {σ R : Type*} [CommRing R] [DecidableEq σ]
    (δ : Derivation ℤ R R) :
    ∃ E : Derivation ℤ (MvPowerSeries σ R) (MvPowerSeries σ R),
      ∀ (f : MvPowerSeries σ R) (n : σ →₀ ℕ),
        MvPowerSeries.coeff n (E f) = δ (MvPowerSeries.coeff n f) := by
  let F : MvPowerSeries σ R → MvPowerSeries σ R := fun f =>
    (fun n => δ (MvPowerSeries.coeff n f) : (σ →₀ ℕ) → R)
  have hF : ∀ f n, MvPowerSeries.coeff n (F f) = δ (MvPowerSeries.coeff n f) := fun f n => rfl
  let g : MvPowerSeries σ R →+ MvPowerSeries σ R :=
    { toFun := F
      map_zero' := by ext n; rw [hF]; simp
      map_add' := fun x y => by ext n; rw [hF]; simp [hF] }
  have hg : ∀ f n, MvPowerSeries.coeff n (g f) = δ (MvPowerSeries.coeff n f) := fun f n => rfl
  refine ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap g) (fun a b => ?_), fun f n => hg f n⟩
  ext n
  show MvPowerSeries.coeff n (g (a * b)) = MvPowerSeries.coeff n (a * g b + b * g a)
  rw [hg, MvPowerSeries.coeff_mul, map_sum, mul_comm b, map_add, MvPowerSeries.coeff_mul,
    MvPowerSeries.coeff_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp only [Derivation.leibniz, hg, smul_eq_mul]; ring

/-- The derivations on `P ⧸ (S)` and on the completion at `𝔫 = 𝔪 P + (t q : q ∈ Z)` induced by a
derivation `d` of `P` which kills the image of `𝒪` and multiplies `t q` by `cc q`. -/
private theorem exists_weight_derivation_aux {𝒪 P Qs : Type*} [CommRing 𝒪] [CommRing P]
    [Algebra 𝒪 P] (d : Derivation ℤ P P) (hd1 : ∀ o : 𝒪, d (algebraMap 𝒪 P o) = 0)
    (t : Qs → P) (cc : Qs → P) (hdt : ∀ q, d (t q) = cc q * t q) (Z : Set Qs)
    (S : Set P) (hS : ∀ s ∈ S, d s ∈ Ideal.span S) (𝔪 : Ideal 𝒪) :
    ∃ (dA : Derivation ℤ (P ⧸ Ideal.span S) (P ⧸ Ideal.span S))
      (dC : Derivation ℤ
        (AdicCompletion (Ideal.map (algebraMap 𝒪 (P ⧸ Ideal.span S)) 𝔪 ⊔
          Ideal.span ((fun q ↦ Ideal.Quotient.mk (Ideal.span S) (t q)) '' Z)) (P ⧸ Ideal.span S))
        (AdicCompletion (Ideal.map (algebraMap 𝒪 (P ⧸ Ideal.span S)) 𝔪 ⊔
          Ideal.span ((fun q ↦ Ideal.Quotient.mk (Ideal.span S) (t q)) '' Z)) (P ⧸ Ideal.span S))),
      (∀ o : 𝒪, dA (algebraMap 𝒪 _ o) = 0) ∧
      (∀ q, dA (Ideal.Quotient.mk _ (t q)) =
        Ideal.Quotient.mk _ (cc q) * Ideal.Quotient.mk _ (t q)) ∧
      ∀ (n : ℕ) x (r : P ⧸ Ideal.span S),
        x.val n = Ideal.Quotient.mk (_ ^ n • ⊤ : Ideal _) r →
          (dC x).val n = Ideal.Quotient.mk (_ ^ n • ⊤ : Ideal _) (dA r) := by
  obtain ⟨dA, hdA⟩ := exists_derivation_quotient (Ideal.span S) d (derivation_mem_span S d hS)
  have hA1 : ∀ o : 𝒪, dA (algebraMap 𝒪 _ o) = 0 := by
    intro o
    have : algebraMap 𝒪 (P ⧸ Ideal.span S) o = Ideal.Quotient.mk _ (algebraMap 𝒪 P o) := rfl
    rw [this, hdA, hd1, map_zero]
  have hA2 : ∀ q, dA (Ideal.Quotient.mk _ (t q)) =
      Ideal.Quotient.mk _ (cc q) * Ideal.Quotient.mk _ (t q) := by
    intro q
    rw [hdA, hdt, map_mul]
  have hn : ∀ x ∈ (Ideal.map (algebraMap 𝒪 (P ⧸ Ideal.span S)) 𝔪 ⊔
          Ideal.span ((fun q ↦ Ideal.Quotient.mk (Ideal.span S) (t q)) '' Z)),
      dA x ∈ (Ideal.map (algebraMap 𝒪 (P ⧸ Ideal.span S)) 𝔪 ⊔
          Ideal.span ((fun q ↦ Ideal.Quotient.mk (Ideal.span S) (t q)) '' Z)) := by
    rw [Ideal.map, ← Ideal.span_union]
    refine derivation_mem_span _ dA ?_
    rintro s (⟨m, hm, rfl⟩ | ⟨q, hq, rfl⟩)
    · show dA (algebraMap 𝒪 (P ⧸ Ideal.span S) m) ∈ _
      rw [hA1]; exact Ideal.zero_mem _
    · show dA (Ideal.Quotient.mk (Ideal.span S) (t q)) ∈ _
      rw [hA2]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨q, hq, rfl⟩))
  obtain ⟨dC, hdC⟩ := exists_derivation_adicCompletion _ dA hn
  exact ⟨dA, dC, hA1, hA2, hdC⟩

open Helpers_lem_tzn1_log_derivations_chart_existence in
/-- The weight derivation `∑ bₙ χⁿ ↦ ∑ cc(n) bₙ χⁿ` of `𝒪[Q]`, as an integral derivation. -/
private theorem exists_weight_derivation {𝒪 Q : Type*} [CommRing 𝒪] [AddCommMonoid Q]
    (cc : Q →+ 𝒪) :
    ∃ d : Derivation ℤ (AddMonoidAlgebra 𝒪 Q) (AddMonoidAlgebra 𝒪 Q),
      (∀ o : 𝒪, d (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q) o) = 0) ∧
      ∀ q, d (AddMonoidAlgebra.of' 𝒪 Q q) =
        algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q) (cc q) * AddMonoidAlgebra.of' 𝒪 Q q := by
  refine ⟨(wtDer (0 : Derivation 𝒪 𝒪 𝒪) cc).restrictScalars ℤ, fun o => ?_, fun q => ?_⟩
  · have : algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q) o = AddMonoidAlgebra.single 0 o := rfl
    rw [this]
    simp [wtDer_single]
  · unfold AddMonoidAlgebra.of'
    simp [wtDer_single, AddMonoidAlgebra.single_mul_single]

/-- The weight derivation preserves the ideal of relations `χ^{θ i} - u i`. -/
private theorem weight_derivation_mem_span {𝒪 Q ι : Type*} [CommRing 𝒪] [AddCommMonoid Q]
    (cc : Q →+ 𝒪) (d : Derivation ℤ (AddMonoidAlgebra 𝒪 Q) (AddMonoidAlgebra 𝒪 Q))
    (hd1 : ∀ o : 𝒪, d (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q) o) = 0)
    (hd2 : ∀ q, d (AddMonoidAlgebra.of' 𝒪 Q q) =
      algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q) (cc q) * AddMonoidAlgebra.of' 𝒪 Q q)
    (θ : ι → Q) (u : ι → 𝒪) (hθ : ∀ i, cc (θ i) = 0) :
    ∀ s ∈ Set.range (fun i ↦ AddMonoidAlgebra.of' 𝒪 Q (θ i) -
      algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q) (u i)),
      d s ∈ Ideal.span (Set.range (fun i ↦ AddMonoidAlgebra.of' 𝒪 Q (θ i) -
        algebraMap 𝒪 (AddMonoidAlgebra 𝒪 Q) (u i))) := by
  rintro s ⟨i, rfl⟩
  rw [map_sub, hd2, hd1, hθ, map_zero, zero_mul, sub_zero]
  exact Ideal.zero_mem _

section CoefficientwiseDerivation

variable {σ R : Type*} [CommRing R] [DecidableEq σ] {δ : R → R}
  {E : MvPowerSeries σ R → MvPowerSeries σ R}
  (hE : ∀ (f : MvPowerSeries σ R) (n : σ →₀ ℕ),
    MvPowerSeries.coeff n (E f) = δ (MvPowerSeries.coeff n f))

include hE in
private theorem coeffwise_C (h0 : δ 0 = 0) (r : R) :
    E (MvPowerSeries.C r) = MvPowerSeries.C (δ r) := by
  ext n
  rw [hE]
  simp only [MvPowerSeries.coeff_C]
  split_ifs <;> simp [h0]

include hE in
private theorem coeffwise_X (h0 : δ 0 = 0) (h1 : δ 1 = 0) (l : σ) :
    E (MvPowerSeries.X l) = 0 := by
  ext n
  rw [hE]
  simp only [MvPowerSeries.coeff_X]
  split_ifs <;> simp [h0, h1]

include hE in
private theorem coeffwise_monomial (h0 : δ 0 = 0) (α : σ →₀ ℕ) (h : R) :
    E (MvPowerSeries.monomial α h) = MvPowerSeries.monomial α (δ h) := by
  ext n
  rw [hE]
  simp only [MvPowerSeries.coeff_monomial]
  split_ifs <;> simp [h0]

end CoefficientwiseDerivation

private theorem C_mul_monomial' {σ R : Type*} [CommRing R] [DecidableEq σ] (a h : R)
    (α : σ →₀ ℕ) :
    MvPowerSeries.C a * MvPowerSeries.monomial α h = MvPowerSeries.monomial α (a * h) := by
  ext n
  rw [MvPowerSeries.coeff_C_mul]
  simp only [MvPowerSeries.coeff_monomial]
  split_ifs <;> simp

/-- If a derivation of `R` multiplies a set `T` by `a`, then the induced derivation of the
completion multiplies the closure of `T` by `a`. -/
private theorem derivation_adicCompletion_eq_of_closure {R : Type*} [CommRing R] (𝔞 : Ideal R)
    (δ : R → R) (δ' : AdicCompletion 𝔞 R → AdicCompletion 𝔞 R)
    (hδ' : ∀ (n : ℕ) (x : AdicCompletion 𝔞 R) (r : R),
      x.val n = Ideal.Quotient.mk (𝔞 ^ n • ⊤ : Ideal R) r →
        (δ' x).val n = Ideal.Quotient.mk (𝔞 ^ n • ⊤ : Ideal R) (δ r))
    (T : Set R) (a : R) (hT : ∀ y ∈ T, δ y = a * y) (h : AdicCompletion 𝔞 R)
    (hh : ∀ n : ℕ, ∃ y ∈ T, h - AdicCompletion.of 𝔞 R y ∈
      (𝔞 ^ n • ⊤ : Submodule R (AdicCompletion 𝔞 R))) :
    δ' h = algebraMap R (AdicCompletion 𝔞 R) a * h := by
  ext n
  obtain ⟨y, hy, hmem⟩ := hh n
  have hker := AdicCompletion.pow_smul_top_le_ker_eval (I := 𝔞) (M := R) n hmem
  have hval : h.val n = Ideal.Quotient.mk (𝔞 ^ n • ⊤ : Ideal R) y := by
    have h0 : AdicCompletion.eval 𝔞 R n (h - AdicCompletion.of 𝔞 R y) = 0 := hker
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [hδ' n h y hval, hT y hy, AdicCompletion.val_mul, hval]
  rfl

/-- A derivation killing the image of `𝒪` and multiplying a set `s` by the image of `λ ∈ 𝒪`
multiplies the `𝒪`-span of `s` by the image of `λ`. -/
private theorem derivation_mul_of_mem_span {𝒪 A : Type*} [CommRing 𝒪] [CommRing A] [Algebra 𝒪 A]
    (dA : Derivation ℤ A A) (hA1 : ∀ o : 𝒪, dA (algebraMap 𝒪 A o) = 0) (s : Set A) (lam : 𝒪)
    (hs : ∀ y ∈ s, dA y = algebraMap 𝒪 A lam * y) :
    ∀ y ∈ Submodule.span 𝒪 s, dA y = algebraMap 𝒪 A lam * y := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, mul_add]
  | smul o x _ ihx =>
    rw [Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hA1, ihx]
    ring

/-- A homomorphism from `Qᵍᵖ ⧸ θᵍᵖ` to a field of characteristic zero factors through the
quotient by the preimage of the torsion subgroup. -/
private theorem exists_factor_torsion {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    {k : Type*} [Field k] [CharZero k] (ℓ : G ⧸ H →+ k) :
    ∃ ℓ' : G ⧸ (AddCommGroup.torsion (G ⧸ H)).comap (QuotientAddGroup.mk' H) →+ k,
      ℓ'.comp (QuotientAddGroup.mk' ((AddCommGroup.torsion (G ⧸ H)).comap
        (QuotientAddGroup.mk' H))) = ℓ.comp (QuotientAddGroup.mk' H) := by
  refine ⟨QuotientAddGroup.lift _ (ℓ.comp (QuotientAddGroup.mk' H)) ?_, ?_⟩
  · intro x hx
    have h1 : IsOfFinAddOrder (QuotientAddGroup.mk' H x) :=
      (AddCommGroup.mem_torsion _).1 (AddSubgroup.mem_comap.1 hx)
    have h2 : IsOfFinAddOrder (ℓ (QuotientAddGroup.mk' H x)) :=
      AddMonoidHom.isOfFinAddOrder ℓ h1
    exact (isOfFinAddOrder_iff_eq_zero _).1 h2
  · ext x
    rfl

end FormalLogDerAux

set_option maxHeartbeats 1600000 in
/-- **The logarithmic derivations on the formal grading.** Let `c` be a sharp chart over a field
`k` of characteristic zero, with graded local model `A = ⨁_{γ ∈ Γ_f} A_γ`, ideal
`𝔫 = 𝔪_b A + (χ^q : q ≠ 0)` and `Â_γ` the closure of `A_γ` in `Â`, and let
`ℓ : Qᵍᵖ / θᵍᵖ(ℤ^r) →+ k`. Then `ℓ` factors through `ℓ' : Γ_f →+ k`, and if `D = δ_ℓ` is a
derivation of `𝒪_U` relative to `B` with `D(z_l) = 0` and `D(χ^q) = ℓ(q) χ^q`, then for every
isomorphism `e : 𝒪̂_{U,x̃} ≅ Â[[t_1, …, t_m]]` sending the elements of `𝒪_{B,b}` and the monomials
`χ^q` to constants and `t_l = ψ^* z_l - a_l` to the variable `t_l`, `D` extends to a derivation
`D̂` of `𝒪̂_{U,x̃}` with `D̂ (h t^α) = ℓ'(γ) h t^α` for all `h ∈ Â_γ`. -/
@[mmp "lem_tzn1_or_formal_derivations"]
public theorem SharpChartOverBase.exists_derivation_adicCompletion_monomial_eq {k : Type u}
    [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {w : W} (c : SharpChartOverBase sB DB f DW w)
    (a : Fin c.m → B.presheaf.stalk (f.base w)) :
    let 𝒪 := B.presheaf.stalk (f.base w)
    let I : Ideal (AddMonoidAlgebra 𝒪 c.Q) := Ideal.span (Set.range fun i : Fin c.r ↦
      AddMonoidAlgebra.of' 𝒪 c.Q (c.θ (Finsupp.single ⟨i⟩ 1)) -
        algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q)
          (B.presheaf.germ c.V (f.base w) c.isBaseChart.mem (c.u i)))
    let 𝔫 : Ideal (AddMonoidAlgebra 𝒪 c.Q ⧸ I) := Ideal.map (algebraMap 𝒪 _) (maximalIdeal 𝒪) ⊔
      Ideal.span ((fun q ↦ Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q)) '' {q | q ≠ 0})
    let χ : c.Q → Γ(c.U, ⊤) := fun q ↦
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
    let z : Fin c.m → Γ(c.U, ⊤) := fun l ↦ c.ψ.appTop (AffineSpace.coord _ ⟨l⟩)
    let const : k → Γ(c.U, ⊤) := fun r ↦ (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv r)
    let κ : k → 𝒪 := fun r ↦ B.presheaf.germ ⊤ (f.base w) trivial
      (sB.appTop ((Scheme.ΓSpecIso (.of k)).inv r))
    let θgp := (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range
    let Lsat := (AddCommGroup.torsion (Algebra.GrothendieckAddGroup c.Q ⧸ θgp)).comap
      (QuotientAddGroup.mk' θgp)
    ∀ ℓ : Algebra.GrothendieckAddGroup c.Q ⧸ θgp →+ k,
    ∃ ℓ' : Algebra.GrothendieckAddGroup c.Q ⧸ Lsat →+ k,
      ℓ'.comp (QuotientAddGroup.mk' Lsat) = ℓ.comp (QuotientAddGroup.mk' θgp) ∧
      ∀ (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c),
        (∀ l, D.d (X := op ⊤) (z l) = 0) →
        (∀ q, D.d (X := op ⊤) (χ q) =
          const (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) * χ q) →
      ∀ (e : AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x) ≃+*
          MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I))),
        (∀ x : 𝒪, e (algebraMap _ _ (((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
            (c.φ ≫ f).stalkMap c.x).hom x)) =
          MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
            (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) x))) →
        (∀ q : c.Q, e (algebraMap _ _ (c.U.presheaf.germ ⊤ c.x trivial (χ q))) =
          MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
            (Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q)))) →
        (∀ l, e (algebraMap _ _ (c.U.presheaf.germ ⊤ c.x trivial (z l) -
          ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
            (c.φ ≫ f).stalkMap c.x).hom (a l))) = MvPowerSeries.X l) →
        ∃ Dc : Derivation ℤ
            (AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x))
            (AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x)),
          (∀ (U' : c.U.Opens) (hx : c.x ∈ U') (s : Γ(c.U, U')),
            Dc (algebraMap _ _ (c.U.presheaf.germ U' c.x hx s)) =
              algebraMap _ _ (c.U.presheaf.germ U' c.x hx (D.d (X := op U') s))) ∧
          ∀ (γ : Algebra.GrothendieckAddGroup c.Q ⧸ Lsat)
            (h : AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)),
            (∀ n : ℕ, ∃ y ∈ c.gradedLocalModel γ, h - AdicCompletion.of 𝔫 _ y ∈
              (𝔫 ^ n • ⊤ : Submodule (AddMonoidAlgebra 𝒪 c.Q ⧸ I)
                (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)))) →
            ∀ α : Fin c.m →₀ ℕ,
              e (Dc (e.symm (MvPowerSeries.monomial α h))) =
                MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
                  (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) (κ (ℓ' γ)))) *
                  MvPowerSeries.monomial α h := by
  intro 𝒪 I 𝔫 χ z const κ θgp Lsat ℓ
  have hfac := FormalLogDerAux.exists_factor_torsion (G := Algebra.GrothendieckAddGroup c.Q)
    (k := k) θgp ℓ
  obtain ⟨ℓ', hℓ'⟩ := hfac
  refine ⟨ℓ', hℓ', ?_⟩
  intro D hDz hDχ e h1 h2 h3
  let κR : k →+* 𝒪 := ((B.presheaf.germ ⊤ (f.base w) trivial).hom).comp
    (sB.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  let cc : c.Q →+ 𝒪 := (κR : k →+ 𝒪).comp
    (ℓ.comp ((QuotientAddGroup.mk' θgp).comp Algebra.GrothendieckAddGroup.of))
  have hmem : ∀ s, Algebra.GrothendieckAddGroup.of (c.θ s) ∈ θgp := fun s =>
    ⟨Algebra.GrothendieckAddGroup.of s, DFunLike.congr_fun
      (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)) s⟩
  have hθ : ∀ s, cc (c.θ s) = 0 := fun s => by
    have hz0 : QuotientAddGroup.mk' θgp (Algebra.GrothendieckAddGroup.of (c.θ s)) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 (hmem s)
    show κR (ℓ (QuotientAddGroup.mk' θgp (Algebra.GrothendieckAddGroup.of (c.θ s)))) = 0
    rw [hz0, map_zero, map_zero]
  have hwd := FormalLogDerAux.exists_weight_derivation (𝒪 := 𝒪) (Q := c.Q) cc
  have hS := FormalLogDerAux.weight_derivation_mem_span cc hwd.choose hwd.choose_spec.1
    hwd.choose_spec.2 (fun i : Fin c.r => c.θ (Finsupp.single ⟨i⟩ 1))
    (fun i : Fin c.r => B.presheaf.germ c.V (f.base w) c.isBaseChart.mem (c.u i))
    (fun i => hθ _)
  have hAux := FormalLogDerAux.exists_weight_derivation_aux (𝒪 := 𝒪)
    (P := AddMonoidAlgebra 𝒪 c.Q) hwd.choose hwd.choose_spec.1 (AddMonoidAlgebra.of' 𝒪 c.Q)
    (fun q => algebraMap 𝒪 _ (cc q)) hwd.choose_spec.2 {q | q ≠ 0} _ hS (maximalIdeal 𝒪)
  let dA : Derivation ℤ (AddMonoidAlgebra 𝒪 c.Q ⧸ I) (AddMonoidAlgebra 𝒪 c.Q ⧸ I) :=
    hAux.choose
  let dC : Derivation ℤ (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I))
      (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) := hAux.choose_spec.choose
  have hA1 : ∀ o : 𝒪, dA (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) o) = 0 :=
    hAux.choose_spec.choose_spec.1
  have hA2 : ∀ q : c.Q, dA (Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q)) =
      algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) (cc q) *
        Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q) :=
    hAux.choose_spec.choose_spec.2.1
  have hdC : ∀ (n : ℕ) (x : AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I))
      (r : AddMonoidAlgebra 𝒪 c.Q ⧸ I),
      x.val n = Ideal.Quotient.mk (𝔫 ^ n • ⊤ : Ideal (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) r →
        (dC x).val n = Ideal.Quotient.mk (𝔫 ^ n • ⊤ : Ideal (AddMonoidAlgebra 𝒪 c.Q ⧸ I))
          (dA r) := hAux.choose_spec.choose_spec.2.2
  have hEx := FormalLogDerAux.exists_derivation_mvPowerSeries (σ := Fin c.m) dC
  let E : Derivation ℤ (MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)))
      (MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I))) := hEx.choose
  have hE : ∀ (f : MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)))
      (n : Fin c.m →₀ ℕ), MvPowerSeries.coeff n (E f) = dC (MvPowerSeries.coeff n f) :=
    hEx.choose_spec
  have hdCof : ∀ y : AddMonoidAlgebra 𝒪 c.Q ⧸ I,
      dC (algebraMap _ (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) y) =
        algebraMap _ (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) (dA y) := fun y => by
    ext n
    exact hdC n _ y rfl
  let ε : c.U.presheaf.stalk c.x →+*
      MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) :=
    (e : _ ≃+* _).toRingHom.comp (algebraMap (c.U.presheaf.stalk c.x)
      (AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x)))
  let pd : MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) →+
      MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) :=
    E.toLinearMap.toAddMonoidHom
  have hpd : ∀ y, pd y = E y := fun y => rfl
  have hpdm : ∀ a b, pd (a * b) = a * pd b + b * pd a := fun a b => by
    simpa [hpd, smul_eq_mul] using E.leibniz a b
  have hbw : (c.φ ≫ f).base c.x = f.base w := by simp [c.φ_x]
  have key : ∀ (Z : B.Opens) (r₀ : Γ(B, Z)) (hZ : (c.φ ≫ f).base c.x ∈ Z) (hb : f.base w ∈ Z),
      ((B.presheaf.stalkCongr (Inseparable.of_eq hbw)).inv ≫
        (c.φ ≫ f).stalkMap c.x).hom (B.presheaf.germ Z (f.base w) hb r₀) =
        c.U.presheaf.germ ((c.φ ≫ f) ⁻¹ᵁ Z) c.x hZ ((c.φ ≫ f).app Z r₀) := by
    intro Z r₀ hZ hb
    calc _ = ((B.presheaf.germ Z (f.base w) hb ≫ (B.presheaf.stalkCongr
          (Inseparable.of_eq hbw)).inv) ≫ (c.φ ≫ f).stalkMap c.x).hom r₀ := rfl
      _ = ((B.presheaf.germ Z ((c.φ ≫ f).base c.x) hZ) ≫ (c.φ ≫ f).stalkMap c.x).hom r₀ := by
        rw [FormalDerivAux.germ_stalkCongr_inv (X := B) (Inseparable.of_eq hbw) hZ hb]
      _ = _ := by rw [Scheme.Hom.germ_stalkMap (c.φ ≫ f) Z c.x hZ]; rfl
  have main := FormalDerivAux.chart_kill c.toToroidalChartOverBase c.x ε pd hpdm D ?_ ?_ ?_
  rotate_left
  · intro Z r₀ hZ
    have hb : f.base w ∈ Z := hbw ▸ hZ
    show pd (e (algebraMap _ _ _)) = 0
    rw [← key Z r₀ hZ hb, h1 (B.presheaf.germ Z (f.base w) hb r₀), hpd,
      FormalLogDerAux.coeffwise_C hE (map_zero dC), hdCof, hA1, map_zero, map_zero]
  · intro l
    have hb := h1 (a l)
    have hX := h3 l
    have hz1 : ε (c.U.presheaf.germ ⊤ c.x trivial
        (FormalDerivAux.zF c.toToroidalChartOverBase l)) =
        MvPowerSeries.X l + MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
          (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) (a l))) := by
      have h := congrArg₂ (· + ·) hX hb
      beta_reduce at h
      rw [← map_add e, ← map_add (algebraMap _ _), sub_add_cancel] at h
      exact h
    have hD : (D.d (X := op ⊤) (FormalDerivAux.zF c.toToroidalChartOverBase l) : Γ(c.U, ⊤)) =
        0 := hDz l
    have hL : ε (c.U.presheaf.germ ⊤ c.x trivial
        (D.d (X := op ⊤) (FormalDerivAux.zF c.toToroidalChartOverBase l))) = 0 :=
      (congrArg (fun s => ε (c.U.presheaf.germ ⊤ c.x trivial s)) hD).trans
        ((congrArg ε (map_zero _)).trans (map_zero _))
    have hR : pd (ε (c.U.presheaf.germ ⊤ c.x trivial
        (FormalDerivAux.zF c.toToroidalChartOverBase l))) = 0 := by
      rw [hz1, map_add, hpd, hpd, FormalLogDerAux.coeffwise_X hE (map_zero dC)
        (Derivation.map_one_eq_zero dC), FormalLogDerAux.coeffwise_C hE (map_zero dC), hdCof, hA1,
        map_zero, map_zero, add_zero]
    exact hL.trans hR.symm
  · intro q
    have hDq : (D.d (X := op ⊤) (FormalDerivAux.chiF c.toToroidalChartOverBase q) : Γ(c.U, ⊤)) =
        const (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) *
          FormalDerivAux.chiF c.toToroidalChartOverBase q := hDχ q
    have hc : ε (c.U.presheaf.germ ⊤ c.x trivial
        (const (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))))) =
        MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
          (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) (cc q))) := by
      have hb : f.base w ∈ (⊤ : B.Opens) := trivial
      have hk := key ⊤ (sB.appTop ((Scheme.ΓSpecIso (.of k)).inv
        (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))))) trivial hb
      have hh : c.U.presheaf.germ ⊤ c.x trivial
          (const (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)))) =
          ((B.presheaf.stalkCongr (Inseparable.of_eq hbw)).inv ≫
            (c.φ ≫ f).stalkMap c.x).hom (cc q) := hk.symm
      exact (congrArg (fun s => e (algebraMap _ _ s)) hh).trans (h1 (cc q))
    have h2e : ε (c.U.presheaf.germ ⊤ c.x trivial
        (FormalDerivAux.chiF c.toToroidalChartOverBase q)) =
        MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
          (Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q))) := h2 q
    have step : ε (c.U.presheaf.germ ⊤ c.x trivial
        (D.d (X := op ⊤) (FormalDerivAux.chiF c.toToroidalChartOverBase q))) =
        ε (c.U.presheaf.germ ⊤ c.x trivial
          (const (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))))) *
        ε (c.U.presheaf.germ ⊤ c.x trivial (FormalDerivAux.chiF c.toToroidalChartOverBase q)) :=
      (congrArg (fun s => ε (c.U.presheaf.germ ⊤ c.x trivial s)) hDq).trans
        ((congrArg ε (map_mul _ _ _)).trans (map_mul ε _ _))
    rw [step, hc, h2e, hpd, FormalLogDerAux.coeffwise_C hE (map_zero dC), hdCof, hA2]
    simp only [map_mul]
  refine ⟨Derivation.mk' (AddMonoidHom.toIntLinearMap
    (e.symm.toRingHom.toAddMonoidHom.comp (pd.comp e.toRingHom.toAddMonoidHom))) (fun a b => ?_),
    ?_, ?_⟩
  · show e.symm (pd (e (a * b))) = a • e.symm (pd (e b)) + b • e.symm (pd (e a))
    rw [map_mul, hpdm, map_add, map_mul, map_mul, e.symm_apply_apply, e.symm_apply_apply,
      smul_eq_mul, smul_eq_mul]
  · intro U' hx s
    apply e.injective
    show e (e.symm (pd (e (algebraMap _ _ (c.U.presheaf.germ U' c.x hx s))))) =
      e (algebraMap _ _ (c.U.presheaf.germ U' c.x hx (D.d (X := op U') s)))
    rw [e.apply_symm_apply]
    exact (main U' hx s).symm
  · intro γ h hh α
    have hT : ∀ y ∈ c.gradedLocalModel γ,
        dA y = algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) (κ (ℓ' γ)) * y := by
      refine FormalLogDerAux.derivation_mul_of_mem_span dA hA1 _ _ ?_
      rintro _ ⟨q, hq, rfl⟩
      show dA (Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q)) = _
      rw [hA2 q]
      subst hq
      have hℓq := DFunLike.congr_fun hℓ' (Algebra.GrothendieckAddGroup.of q)
      have hcq : cc q = κ (ℓ' (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q))) :=
        congrArg κR hℓq.symm
      rw [hcq]
    have hcl := FormalLogDerAux.derivation_adicCompletion_eq_of_closure 𝔫 dA dC hdC
      (c.gradedLocalModel γ : Set (AddMonoidAlgebra 𝒪 c.Q ⧸ I)) _ hT h hh
    show e (e.symm (pd (e (e.symm (MvPowerSeries.monomial α h))))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply, hpd,
      FormalLogDerAux.coeffwise_monomial hE (map_zero dC), FormalLogDerAux.C_mul_monomial']
    exact congrArg (MvPowerSeries.monomial α) hcl

end MMP
