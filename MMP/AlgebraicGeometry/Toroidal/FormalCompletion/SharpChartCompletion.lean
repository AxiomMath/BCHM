module
public import MMP.AlgebraicGeometry.Toroidal.SharpChart.Defs
public import MMP.RingTheory.Etale.CompletionTrivialResidueExtension

/-!
# The completed local ring at a point of a sharp chart with trivial residue extension

Let `(V, u, Q, θ, m, φ, ψ)` with point `x̃ ∈ U` be a sharp chart (`SharpChartOverBase`) of a
`B`-scheme `(W, D_W, f)` at `w`, put `b = f(w)` and suppose `κ(x̃) = κ(b)`. Let
`A = 𝒪_{B,b} ⊗_{k[ℕ^r]} k[Q]` be the graded local model of the chart
(`ToroidalChartOverBase.gradedLocalModel`), `𝔫 = 𝔪_b A + (χ^q : 0 ≠ q ∈ Q)` and `Â` the `𝔫`-adic
completion of `A`. Let `a_j ∈ 𝒪_{B,b}` lift `z_j(ψ(x̃)) ∈ κ(b)` and `t_j = ψ^* z_j - a_j`. Then `φ`
and `ψ` induce isomorphisms `𝒪̂_{W,w} ≅ 𝒪̂_{U,x̃} ≅ Â[[t_1, …, t_m]]`, under which the monomials
`χ^q` and the elements of `𝒪_{B,b}` correspond to their pullbacks along `ψ`, and `t_j` to the
variable `t_j`.

Since `φ` and `ψ` are étale and all residue field extensions are trivial, the completed local
rings of `W` at `w`, of `U` at `x̃` and of `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` at `y = ψ(x̃)` agree. The
point `y` lies over the point `y'` of `V ×_{𝔸^r} 𝔸_Q` over `b` at which all `χ^q`, `q ≠ 0`,
vanish, whose local ring is `A_𝔫` with `A / 𝔫 = κ(b)`; and `y` is the rational point `z = a(b)` of
the fibre `𝔸^m_{κ(b)}` over `y'`.

## Main results

* `SharpChartOverBase.exists_adicCompletion_ringEquiv_mvPowerSeries`: the isomorphisms
  `𝒪̂_{W,w} ≅ 𝒪̂_{U,x̃} ≅ Â[[t_1, …, t_m]]` and their compatibilities.

## Implementation notes

* Completed local rings are `AdicCompletion (IsLocalRing.maximalIdeal R) R` of the stalks `R`,
  and `Â[[t_1, …, t_m]]` is `MvPowerSeries (Fin m) Â` with `Â = AdicCompletion 𝔫 A`. The ring
  `A` and the ideal `𝔫` are those of `ToroidalChartOverBase.gradedLocalModel`:
  `A = 𝒪_{B,b}[Q] / (χ^{θ(e_i)} - u_i)` and `𝔫 = 𝔪_b A ⊔ (χ^q : q ≠ 0)`.
* That the isomorphisms are induced by `φ` and `ψ` is expressed by their compatibilities: the
  first extends the stalk map `𝒪_{W,w} → 𝒪_{U,x̃}` of `φ`; the second sends the germ at `x̃` of
  the pullback of `χ^q`, the image of `a ∈ 𝒪_{B,b}` and `t_j` to the constants `χ^q` and `a` and
  to the variable `t_j`. These determine the second isomorphism, as ring isomorphisms of complete
  local rings are continuous. Elements of `𝒪_{B,b}` are pulled back along `f ∘ φ`, which agrees
  with `pr_V ∘ ψ`. Since `φ(x̃) = w` and `f(φ(x̃)) = b` hold only propositionally, the stalks are
  identified by `TopCat.Presheaf.stalkCongr`.
* The condition `κ(x̃) = κ(b)` is that the map of residue fields induced by `f ∘ φ` is an
  isomorphism. That `a_j` lifts `z_j(ψ(x̃))` is stated as `t_j ∈ 𝔪_{x̃}`, which is equivalent
  since `κ(ψ(x̃)) → κ(x̃)` is injective.
* No exactness of the sharp chart and no log smoothness of `(W, D_W)` over `B` is assumed,
  unlike in [ATW_relative]; neither hypothesis is needed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

universe u

namespace MMP

namespace FormalCompletionAux

section Polynomial

open MvPolynomial

variable {A : Type*} [CommRing A] (I : Ideal A) {σ : Type*}

/-- The ideal `I + (X_i)` of `A[X_i]`: the polynomials whose constant coefficient lies in `I`. -/
private noncomputable abbrev idealP : Ideal (MvPolynomial σ A) := Ideal.comap constantCoeff I

private lemma mem_idealP {f : MvPolynomial σ A} : f ∈ idealP I ↔ constantCoeff f ∈ I := Iff.rfl

private lemma coeff_mem_of_mem_idealP {f : MvPolynomial σ A} (hf : f ∈ idealP I)
    (e : σ →₀ ℕ) : f.coeff e ∈ I ^ (1 - e.degree) := by
  by_cases he : e = 0
  · subst he
    simpa [mem_idealP, constantCoeff_eq] using hf
  · have : 1 ≤ e.degree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      exact he ((Finsupp.degree_eq_zero_iff _).mp h0)
    have : 1 - e.degree = 0 := by omega
    simp [this]

private lemma coeff_mem_of_mem_idealP_pow [DecidableEq σ] (N : ℕ) :
    ∀ f ∈ (idealP I : Ideal (MvPolynomial σ A)) ^ N, ∀ d : σ →₀ ℕ,
      f.coeff d ∈ I ^ (N - d.degree) := by
  induction N with
  | zero => intro f _ d; simp
  | succ N ih =>
    intro f hf d
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun g hg h hh => ?_) (fun a b ha hb => ?_)
    · rw [coeff_mul]
      refine Ideal.sum_mem _ (fun x hx => ?_)
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have h1 := ih g hg x.1
      have h2 := coeff_mem_of_mem_idealP I hh x.2
      have h3 := Ideal.mul_mem_mul h1 h2
      rw [← pow_add] at h3
      refine Ideal.pow_le_pow_right ?_ h3
      have : d.degree = x.1.degree + x.2.degree := by
        rw [← hx', map_add]
      omega
    · simp only [MvPolynomial.coeff_add]; exact add_mem ha hb

private lemma X_mem_idealP (i : σ) : (X i : MvPolynomial σ A) ∈ idealP I := by
  show constantCoeff (X i) ∈ I
  simp

private lemma C_mem_idealP_pow {k : ℕ} {a : A} (ha : a ∈ I ^ k) :
    (C a : MvPolynomial σ A) ∈ (idealP I) ^ k := by
  have h1 : (C a : MvPolynomial σ A) ∈ Ideal.map C (I ^ k) := Ideal.mem_map_of_mem _ ha
  rw [Ideal.map_pow] at h1
  refine Ideal.pow_right_mono ?_ k h1
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  show constantCoeff (C a) ∈ I
  simpa using ha

private lemma monomial_mem_idealP_pow [DecidableEq σ] (d : σ →₀ ℕ) :
    (monomial d (1 : A)) ∈ (idealP I) ^ d.degree := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f hf hb ih =>
    rw [monomial_single_add, map_add, Finsupp.degree_single, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (X_mem_idealP I a) b) ih

private lemma mem_idealP_pow_of_coeff [DecidableEq σ] (N : ℕ) (f : MvPolynomial σ A)
    (hf : ∀ d, f.coeff d ∈ I ^ (N - d.degree)) : f ∈ (idealP I) ^ N := by
  rw [f.as_sum]
  refine Ideal.sum_mem _ (fun d _ => ?_)
  have h1 : (monomial d (f.coeff d)) = C (f.coeff d) * monomial d 1 := by
    rw [C_mul_monomial, mul_one]
  rw [h1]
  have := Ideal.mul_mem_mul (C_mem_idealP_pow I (hf d)) (monomial_mem_idealP_pow I d)
  rw [← pow_add] at this
  refine Ideal.pow_le_pow_right ?_ this
  omega

section completion

variable (σ)

/-- The ring map `A/I^n → A[X]/(I + (X))^n`. -/
private noncomputable def qC (n : ℕ) :
    A ⧸ I ^ n →+* MvPolynomial σ A ⧸ (idealP I : Ideal (MvPolynomial σ A)) ^ n :=
  Ideal.quotientMap ((idealP I) ^ n) C (fun _ ha => C_mem_idealP_pow I ha)

private lemma qC_mk (n : ℕ) (a : A) :
    qC I σ n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (C a) :=
  Ideal.quotientMap_mk

/-- The ring map `(A/I^n)[X] → A[X]/(I + (X))^n`. -/
private noncomputable def γ (n : ℕ) :
    MvPolynomial σ (A ⧸ I ^ n) →+* MvPolynomial σ A ⧸ (idealP I : Ideal (MvPolynomial σ A)) ^ n :=
  eval₂Hom (qC I σ n) (fun i => Ideal.Quotient.mk _ (X i))

private lemma γ_comp_map (n : ℕ) :
    (γ I σ n).comp (MvPolynomial.map (Ideal.Quotient.mk (I ^ n))) = Ideal.Quotient.mk _ := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · simp [γ, qC_mk]
  · simp [γ]

private lemma γ_map_mk (n : ℕ) (P : MvPolynomial σ A) :
    γ I σ n (MvPolynomial.map (Ideal.Quotient.mk (I ^ n)) P) = Ideal.Quotient.mk _ P :=
  congrArg (fun f => f P) (γ_comp_map I σ n)

private lemma factorPow_mk {R : Type*} [CommRing R] (J : Ideal R) {m n : ℕ}
    (h : m ≤ n) (x : R) :
    Ideal.Quotient.factorPow J h (Ideal.Quotient.mk (J ^ n) x) = Ideal.Quotient.mk (J ^ m) x :=
  rfl

/-- Evaluation of the completion in `A/I^n` as a ring homomorphism. -/
private noncomputable def evA (n : ℕ) : AdicCompletion I A →+* A ⧸ I ^ n :=
  (AdicCompletion.evalₐ I n : AdicCompletion I A →ₐ[A] A ⧸ I ^ n).toRingHom

private lemma factorPow_evA {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factorPow I h (evA I n x) = evA I m x := by
  induction x using AdicCompletion.induction_on with
  | h x =>
    simp only [evA, RingHom.coe_coe, AdicCompletion.evalₐ_mk]
    exact AdicCompletion.Ideal.mk_eq_mk I h x

/-- The ring map `Â[X] → A[X]/(I + (X))^n`. -/
private noncomputable def α (n : ℕ) :
    MvPolynomial σ (AdicCompletion I A) →+*
      MvPolynomial σ A ⧸ (idealP I : Ideal (MvPolynomial σ A)) ^ n :=
  (γ I σ n).comp (MvPolynomial.map (evA I n))

private lemma α_C (n : ℕ) (a : AdicCompletion I A) :
    α I σ n (C a) = qC I σ n (evA I n a) := by
  simp [α, γ]

private lemma α_X (n : ℕ) (i : σ) :
    α I σ n (X i) = Ideal.Quotient.mk _ (X i) := by
  simp [α, γ]

private lemma idealOfVars_pow_le_ker_α (n : ℕ) :
    (idealOfVars σ (AdicCompletion I A)) ^ n ≤ RingHom.ker (α I σ n) := by
  intro f hf
  rw [RingHom.mem_ker]
  have h1 : Ideal.map (α I σ n) (idealOfVars σ (AdicCompletion I A)) ≤
      Ideal.map (Ideal.Quotient.mk ((idealP I : Ideal (MvPolynomial σ A)) ^ n)) (idealP I) := by
    rw [idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [α_X]
    exact Ideal.mem_map_of_mem _ (X_mem_idealP I i)
  have h2 : (Ideal.map (Ideal.Quotient.mk ((idealP I : Ideal (MvPolynomial σ A)) ^ n))
      (idealP I)) ^ n = ⊥ := by
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self _
  have h3 : α I σ n f ∈ Ideal.map (α I σ n) ((idealOfVars σ (AdicCompletion I A)) ^ n) :=
    Ideal.mem_map_of_mem _ hf
  rw [Ideal.map_pow] at h3
  have h4 := Ideal.pow_right_mono h1 n h3
  rw [h2] at h4
  simpa using h4

/-- The ring map `Â[X]/(X)^n → A[X]/(I + (X))^n`. -/
private noncomputable def αbar (n : ℕ) :
    MvPolynomial σ (AdicCompletion I A) ⧸ (idealOfVars σ (AdicCompletion I A)) ^ n →+*
      MvPolynomial σ A ⧸ (idealP I : Ideal (MvPolynomial σ A)) ^ n :=
  Ideal.Quotient.lift _ (α I σ n) (idealOfVars_pow_le_ker_α I σ n)

private lemma αbar_mk (n : ℕ) (f : MvPolynomial σ (AdicCompletion I A)) :
    αbar I σ n (Ideal.Quotient.mk _ f) = α I σ n f := rfl

private lemma αbar_compat {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (idealP I : Ideal (MvPolynomial σ A)) h).comp (αbar I σ n) =
      (αbar I σ m).comp (Ideal.Quotient.factorPow (idealOfVars σ (AdicCompletion I A)) h) := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_))
  · have e1 : Ideal.Quotient.factorPow I h (evA I n a) = evA I m a := factorPow_evA I h a
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (evA I n a)
    simp only [RingHom.comp_apply, αbar_mk, α_C, factorPow_mk]
    rw [← e1, ← ha', qC_mk]
    show Ideal.Quotient.factorPow _ h (Ideal.Quotient.mk _ (C a')) = qC I σ m
      (Ideal.Quotient.mk _ a')
    rw [qC_mk]; rfl
  · simp [αbar_mk, α_X, factorPow_mk]

private lemma evalₐ_toAdicCompletion {σ : Type*} {R : Type*} [CommRing R] [Finite σ] (n : ℕ)
    (p : MvPowerSeries σ R) :
    AdicCompletion.evalₐ (idealOfVars σ R) n (MvPowerSeries.toAdicCompletion σ R p) =
      Ideal.Quotient.mk (idealOfVars σ R ^ n) (MvPowerSeries.truncTotal n p) := by
  have h := @MvPowerSeries.toAdicCompletion_apply_eq_mk_truncTotal σ R _ _ n p
  simp [AdicCompletion.evalₐ]
  change Ideal.Quotient.factor _ (AdicCompletion.eval (idealOfVars σ R) (MvPolynomial σ R) n
    (MvPowerSeries.toAdicCompletion σ R p)) = _
  rw [AdicCompletion.eval_apply, h, Ideal.Quotient.factor_mk]

variable [Finite σ]

/-- The `n`-th level of the map `Â[[X]] → completion of A[X]`. -/
private noncomputable def Ψn (n : ℕ) :
    MvPowerSeries σ (AdicCompletion I A) →+*
      MvPolynomial σ A ⧸ (idealP I : Ideal (MvPolynomial σ A)) ^ n :=
  (αbar I σ n).comp ((AdicCompletion.evalₐ (idealOfVars σ (AdicCompletion I A)) n).toRingHom.comp
    (MvPowerSeries.toAdicCompletionAlgEquiv σ (AdicCompletion I A)).toAlgHom.toRingHom)

private lemma Ψn_apply (n : ℕ) (p : MvPowerSeries σ (AdicCompletion I A)) :
    Ψn I σ n p = α I σ n (MvPowerSeries.truncTotal n p) := by
  simp [Ψn, evalₐ_toAdicCompletion, αbar_mk]

private lemma Ψn_compat {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow (idealP I : Ideal (MvPolynomial σ A)) h).comp (Ψn I σ n) =
      Ψn I σ m := by
  ext p
  have h1 := congrArg (fun f => f (AdicCompletion.evalₐ (idealOfVars σ (AdicCompletion I A)) n
    ((MvPowerSeries.toAdicCompletionAlgEquiv σ (AdicCompletion I A)) p)))
    (αbar_compat I σ h)
  have h2 : Ideal.Quotient.factorPow (idealOfVars σ (AdicCompletion I A)) h
      (AdicCompletion.evalₐ (idealOfVars σ (AdicCompletion I A)) n
        ((MvPowerSeries.toAdicCompletionAlgEquiv σ (AdicCompletion I A)) p)) =
      AdicCompletion.evalₐ (idealOfVars σ (AdicCompletion I A)) m
        ((MvPowerSeries.toAdicCompletionAlgEquiv σ (AdicCompletion I A)) p) :=
    factorPow_evA _ h _
  simp only [RingHom.comp_apply] at h1
  rw [h2] at h1
  exact h1

/-- The ring map from power series over `Â` to the `(I + (X))`-adic completion of `A[X]`. -/
private noncomputable def Ψ : MvPowerSeries σ (AdicCompletion I A) →+*
    AdicCompletion (idealP I : Ideal (MvPolynomial σ A)) (MvPolynomial σ A) :=
  AdicCompletion.liftRingHom (idealP I) (Ψn I σ) (fun {_ _} h => Ψn_compat I σ h)

private lemma evalₐ_Ψ (n : ℕ) (p : MvPowerSeries σ (AdicCompletion I A)) :
    AdicCompletion.evalₐ (idealP I : Ideal (MvPolynomial σ A)) n (Ψ I σ p) = Ψn I σ n p :=
  AdicCompletion.evalₐ_liftRingHom (idealP I) (Ψn I σ) (fun {_ _} h => Ψn_compat I σ h) n p

section bijective

variable [DecidableEq σ]

private lemma evA_coeff_eq_zero_of_α_eq_zero (n : ℕ) (P : MvPolynomial σ (AdicCompletion I A))
    (h : α I σ n P = 0) (d : σ →₀ ℕ) : evA I (n - d.degree) (P.coeff d) = 0 := by
  obtain ⟨Q', hQ'⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk (I ^ n))
    Ideal.Quotient.mk_surjective (P.map (evA I n))
  have h1 : α I σ n P = Ideal.Quotient.mk _ Q' := by
    rw [α, RingHom.comp_apply, ← hQ', γ_map_mk]
  rw [h1, Ideal.Quotient.eq_zero_iff_mem] at h
  have h2 := coeff_mem_of_mem_idealP_pow I n Q' h d
  have h3 : evA I n (P.coeff d) = Ideal.Quotient.mk _ (Q'.coeff d) := by
    have := congrArg (fun F => F.coeff d) hQ'
    simpa [coeff_map] using this.symm
  rw [← factorPow_evA I (Nat.sub_le n d.degree), h3, factorPow_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact h2

private lemma Ψ_injective : Function.Injective (Ψ I σ) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine MvPowerSeries.ext (fun d => ?_)
  rw [map_zero]
  refine AdicCompletion.ext_evalₐ (fun k => ?_)
  rw [map_zero]
  have hn : α I σ (k + d.degree + 1) (MvPowerSeries.truncTotal (k + d.degree + 1) p) = 0 := by
    have := congrArg (AdicCompletion.evalₐ (idealP I : Ideal (MvPolynomial σ A))
      (k + d.degree + 1)) hp
    rw [evalₐ_Ψ, Ψn_apply, map_zero] at this
    exact this
  have h1 := evA_coeff_eq_zero_of_α_eq_zero I σ _ _ hn d
  rw [MvPowerSeries.coeff_truncTotal p (by omega)] at h1
  have e : k + d.degree + 1 - d.degree = k + 1 := by omega
  rw [e] at h1
  have h2 := factorPow_evA I (Nat.le_succ k) (MvPowerSeries.coeff d p)
  rw [h1, map_zero] at h2
  exact h2.symm

private lemma coeff_sub_mem_of_cauchy {s : ℕ → MvPolynomial σ A}
    (hs : AdicCompletion.IsAdicCauchy (idealP I : Ideal (MvPolynomial σ A))
      (MvPolynomial σ A) s) {m n : ℕ} (h : m ≤ n) (d : σ →₀ ℕ) :
    (s m - s n).coeff d ∈ I ^ (m - d.degree) := by
  have := SModEq.sub_mem.mp (hs h)
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at this
  exact coeff_mem_of_mem_idealP_pow I m _ this d

private lemma Ψ_surjective : Function.Surjective (Ψ I σ) := by
  intro x
  obtain ⟨X, rfl⟩ := AdicCompletion.mk_surjective (idealP I : Ideal (MvPolynomial σ A))
    (MvPolynomial σ A) x
  have hs : AdicCompletion.IsAdicCauchy (idealP I : Ideal (MvPolynomial σ A))
    (MvPolynomial σ A) X.1 := X.property
  set s : ℕ → MvPolynomial σ A := X.1 with hsdef
  have hcauchy : ∀ d : σ →₀ ℕ, AdicCompletion.IsAdicCauchy I A
      (fun k => (s (k + d.degree)).coeff d) := by
    intro d m n h
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
    have := coeff_sub_mem_of_cauchy I σ hs (Nat.add_le_add_right h d.degree) d
    rwa [coeff_sub, Nat.add_sub_cancel] at this
  let pd : MvPowerSeries σ (AdicCompletion I A) := fun d =>
    AdicCompletion.mk I A ⟨fun k => (s (k + d.degree)).coeff d, hcauchy d⟩
  refine ⟨pd, ?_⟩
  refine AdicCompletion.ext_evalₐ (fun n => ?_)
  rw [evalₐ_Ψ, Ψn_apply, AdicCompletion.evalₐ_mk]
  obtain ⟨Q', hQ'⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk (I ^ n))
    Ideal.Quotient.mk_surjective ((MvPowerSeries.truncTotal n pd).map (evA I n))
  have h1 : α I σ n (MvPowerSeries.truncTotal n pd) = Ideal.Quotient.mk _ Q' := by
    rw [α, RingHom.comp_apply, ← hQ', γ_map_mk]
  rw [h1, Ideal.Quotient.eq]
  refine mem_idealP_pow_of_coeff I n _ (fun d => ?_)
  by_cases hd : d.degree < n
  · rw [coeff_sub]
    have h2 : Ideal.Quotient.mk (I ^ n) (Q'.coeff d) =
        Ideal.Quotient.mk (I ^ n) ((s (n + d.degree)).coeff d) := by
      have := congrArg (fun F => F.coeff d) hQ'
      simp only [coeff_map] at this
      rw [this, MvPowerSeries.coeff_truncTotal pd hd]
      show evA I n (pd d) = _
      exact AdicCompletion.evalₐ_mk I n ⟨_, hcauchy d⟩
    rw [Ideal.Quotient.eq] at h2
    have h3 := coeff_sub_mem_of_cauchy I σ hs (Nat.le_add_right n d.degree) d
    rw [coeff_sub] at h3
    have h4 : (Q'.coeff d - (s (n + d.degree)).coeff d) ∈ I ^ (n - d.degree) :=
      Ideal.pow_le_pow_right (Nat.sub_le n d.degree) h2
    have h5 := add_mem h4 (Ideal.neg_mem_iff _ |>.mpr h3)
    convert h5 using 1
    ring
  · have : n - d.degree = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hd)
    rw [this]; simp

private lemma Ψn_coe (n : ℕ) (q : MvPolynomial σ (AdicCompletion I A)) :
    Ψn I σ n (q : MvPowerSeries σ (AdicCompletion I A)) = α I σ n q := by
  have h : MvPowerSeries.toAdicCompletionAlgEquiv σ (AdicCompletion I A)
      (q : MvPowerSeries σ (AdicCompletion I A)) =
      AdicCompletion.of (idealOfVars σ (AdicCompletion I A)) _ q := by
    rw [MvPowerSeries.toAdicCompletionAlgEquiv_apply, MvPowerSeries.toAdicCompletion_coe]
  show αbar I σ n (AdicCompletion.evalₐ (idealOfVars σ (AdicCompletion I A)) n
    (MvPowerSeries.toAdicCompletionAlgEquiv σ (AdicCompletion I A)
      (q : MvPowerSeries σ (AdicCompletion I A)))) = _
  rw [h, AdicCompletion.evalₐ_of, αbar_mk]

private lemma Ψ_C (a : A) :
    Ψ I σ (MvPowerSeries.C (algebraMap A (AdicCompletion I A) a)) =
      algebraMap (MvPolynomial σ A) (AdicCompletion (idealP I : Ideal (MvPolynomial σ A))
        (MvPolynomial σ A)) (C a) := by
  refine AdicCompletion.ext_evalₐ (fun n => ?_)
  rw [evalₐ_Ψ, ← MvPolynomial.coe_C, Ψn_coe, α_C, AdicCompletion.algebraMap_apply]
  simp [evA, qC_mk]

private lemma Ψ_X (i : σ) :
    Ψ I σ (MvPowerSeries.X i) =
      algebraMap (MvPolynomial σ A) (AdicCompletion (idealP I : Ideal (MvPolynomial σ A))
        (MvPolynomial σ A)) (X i) := by
  refine AdicCompletion.ext_evalₐ (fun n => ?_)
  rw [evalₐ_Ψ, ← MvPolynomial.coe_X, Ψn_coe, α_X, AdicCompletion.algebraMap_apply]
  simp

/-- The completion of `A[X_1, …, X_m]` at `I + (X_1, …, X_m)` is `Â[[X_1, …, X_m]]`. -/
private theorem exists_ringEquiv_idealP :
    ∃ e : AdicCompletion (idealP I : Ideal (MvPolynomial σ A)) (MvPolynomial σ A) ≃+*
        MvPowerSeries σ (AdicCompletion I A),
      (∀ a : A, e (algebraMap (MvPolynomial σ A) _ (C a)) =
        MvPowerSeries.C (algebraMap A (AdicCompletion I A) a)) ∧
      (∀ i : σ, e (algebraMap (MvPolynomial σ A) _ (X i)) = MvPowerSeries.X i) := by
  let eq := RingEquiv.ofBijective (Ψ I σ) ⟨Ψ_injective I σ, Ψ_surjective I σ⟩
  refine ⟨eq.symm, fun a => ?_, fun i => ?_⟩
  · rw [← Ψ_C]; exact eq.symm_apply_apply _
  · rw [← Ψ_X]; exact eq.symm_apply_apply _

end bijective

end completion

end Polynomial

end FormalCompletionAux

section Etale

open scoped TensorProduct

/-- If `g : X ⟶ Y` is étale at `x` and `κ(g x) → κ(x)` is surjective, the completed local rings
agree. -/
private lemma exists_adicCompletion_equiv_stalkMap_of_etale {X Y : Scheme.{u}} (g : X ⟶ Y)
    [Etale g] (x : X) (hk : Function.Surjective (ResidueField.map (g.stalkMap x).hom)) :
    ∃ e : AdicCompletion (maximalIdeal (Y.presheaf.stalk (g x))) (Y.presheaf.stalk (g x)) ≃+*
      AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x),
      ∀ a, e (algebraMap _ _ a) = algebraMap _ _ ((g.stalkMap x).hom a) := by
  obtain ⟨Y₀, hY₀, hyY₀, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := g x)
    (U := ⊤) trivial
  obtain ⟨X₀, hX₀, hxX₀, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x)
    (U := g ⁻¹ᵁ Y₀) (by simpa using hyY₀)
  have hle : X₀ ≤ g ⁻¹ᵁ Y₀ := hsub
  let φ : Γ(Y, Y₀) →+* Γ(X, X₀) := (g.appLE Y₀ X₀ hle).hom
  letI : Algebra Γ(Y, Y₀) Γ(X, X₀) := φ.toAlgebra
  haveI : Algebra.Etale Γ(Y, Y₀) Γ(X, X₀) := Etale.etale_appLE (f := g) hY₀ hX₀ hle
  let p := hY₀.primeIdealOf ⟨g x, hyY₀⟩
  let q := hX₀.primeIdealOf ⟨x, hxX₀⟩
  letI : Algebra Γ(Y, Y₀) (Y.presheaf.stalk (g x)) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨g x, hyY₀⟩ : Y₀)
  letI : Algebra Γ(X, X₀) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxX₀⟩ : X₀)
  haveI hA : IsLocalization.AtPrime (Y.presheaf.stalk (g x)) p.asIdeal :=
    hY₀.isLocalization_stalk ⟨g x, hyY₀⟩
  haveI hA' : IsLocalization.AtPrime (X.presheaf.stalk x) q.asIdeal :=
    hX₀.isLocalization_stalk ⟨x, hxX₀⟩
  letI : Algebra (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  letI : Algebra Γ(Y, Y₀) (X.presheaf.stalk x) :=
    ((algebraMap Γ(X, X₀) (X.presheaf.stalk x)).comp φ).toAlgebra
  haveI : IsScalarTower Γ(Y, Y₀) Γ(X, X₀) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower Γ(Y, Y₀) (Y.presheaf.stalk (g x)) (X.presheaf.stalk x) := by
    refine IsScalarTower.of_algebraMap_eq (fun d => ?_)
    show (X.presheaf.germ X₀ x hxX₀).hom ((g.appLE Y₀ X₀ hle).hom d) =
      (g.stalkMap x).hom ((Y.presheaf.germ Y₀ (g x) hyY₀).hom d)
    rw [Scheme.Hom.germ_stalkMap_apply]
    simp [Scheme.Hom.appLE]
  haveI : Algebra.Etale (Y.presheaf.stalk (g x))
      (Y.presheaf.stalk (g x) ⊗[Γ(Y, Y₀)] Γ(X, X₀)) :=
    Algebra.Etale.baseChange Γ(Y, Y₀) Γ(X, X₀) (Y.presheaf.stalk (g x))
  letI : Algebra (Y.presheaf.stalk (g x) ⊗[Γ(Y, Y₀)] Γ(X, X₀)) (X.presheaf.stalk x) :=
    (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom Γ(Y, Y₀) (Y.presheaf.stalk (g x)) (X.presheaf.stalk x))
      (IsScalarTower.toAlgHom Γ(Y, Y₀) Γ(X, X₀) (X.presheaf.stalk x))).toRingHom.toAlgebra
  haveI : IsScalarTower (Y.presheaf.stalk (g x))
      (Y.presheaf.stalk (g x) ⊗[Γ(Y, Y₀)] Γ(X, X₀)) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply])
  letI : Algebra Γ(X, X₀) (Y.presheaf.stalk (g x) ⊗[Γ(Y, Y₀)] Γ(X, X₀)) :=
    Algebra.TensorProduct.rightAlgebra
  haveI : IsScalarTower Γ(X, X₀) (Y.presheaf.stalk (g x) ⊗[Γ(Y, Y₀)] Γ(X, X₀))
      (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.right_algebraMap_apply])
  have hM : (p.asIdeal.primeCompl).map (algebraMap Γ(Y, Y₀) Γ(X, X₀)) ≤
      q.asIdeal.primeCompl := by
    rintro _ ⟨d, hd, rfl⟩
    have hu : IsUnit (algebraMap Γ(Y, Y₀) (Y.presheaf.stalk (g x)) d) :=
      IsLocalization.map_units (Y.presheaf.stalk (g x)) (⟨d, hd⟩ : p.asIdeal.primeCompl)
    have hu' := hu.map (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x))
    rw [← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply Γ(Y, Y₀) Γ(X, X₀) (X.presheaf.stalk x)] at hu'
    show algebraMap Γ(Y, Y₀) Γ(X, X₀) d ∉ q.asIdeal
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk x) q.asIdeal]
    exact IsLocalRing.notMem_maximalIdeal.mpr hu'
  haveI : IsLocalization (Algebra.algebraMapSubmonoid Γ(X, X₀) p.asIdeal.primeCompl)
      (Y.presheaf.stalk (g x) ⊗[Γ(Y, Y₀)] Γ(X, X₀)) :=
    IsLocalization.tensorRight _ p.asIdeal.primeCompl
  haveI := IsLocalization.isLocalization_of_submonoid_le
    (Y.presheaf.stalk (g x) ⊗[Γ(Y, Y₀)] Γ(X, X₀)) (X.presheaf.stalk x)
    (Algebra.algebraMapSubmonoid Γ(X, X₀) p.asIdeal.primeCompl) q.asIdeal.primeCompl hM
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (g x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  obtain ⟨e, he⟩ := MMP.exists_ringEquiv_adicCompletion_of_etale
    (A := Y.presheaf.stalk (g x)) (A' := X.presheaf.stalk x)
    (Y.presheaf.stalk (g x) ⊗[Γ(Y, Y₀)] Γ(X, X₀))
    (Submonoid.map (algebraMap Γ(X, X₀) (Y.presheaf.stalk (g x) ⊗[Γ(Y, Y₀)] Γ(X, X₀)))
      q.asIdeal.primeCompl) hk
  exact ⟨e, he⟩

/-- If `κ(f (g x)) → κ(x)` is an isomorphism, then `κ(g x) → κ(x)` is surjective. -/
private lemma surjective_residueMap_of_isIso_comp {X Y Z : Scheme} (g : X ⟶ Y) (f : Y ⟶ Z)
    (x : X) (h : IsIso ((g ≫ f).residueFieldMap x)) :
    Function.Surjective (ResidueField.map (g.stalkMap x).hom) := by
  have hb : Function.Bijective ((g ≫ f).residueFieldMap x).hom :=
    ConcreteCategory.bijective_of_isIso _
  intro r
  obtain ⟨s, hs⟩ := hb.2 r
  obtain ⟨s0, rfl⟩ := residue_surjective s
  refine ⟨residue _ ((f.stalkMap (g x)).hom s0), ?_⟩
  rw [ResidueField.map_residue]
  rw [← hs]
  have : ((g ≫ f).residueFieldMap x).hom (residue _ s0) =
      residue _ (((g ≫ f).stalkMap x).hom s0) :=
    ResidueField.map_residue _ _
  rw [this, Scheme.Hom.stalkMap_comp]
  rfl

/-- The completed local ring at an étale point with trivial residue extension, with the stalk
identified along `g x = w`. -/
private lemma exists_adicCompletion_equiv_stalkMap_of_etale_of_eq {X Y : Scheme.{u}} (g : X ⟶ Y)
    [Etale g] (x : X) (w : Y) (hw : g x = w)
    (hk : Function.Surjective (ResidueField.map (g.stalkMap x).hom)) :
    ∃ e : AdicCompletion (maximalIdeal (Y.presheaf.stalk w)) (Y.presheaf.stalk w) ≃+*
      AdicCompletion (maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x),
      ∀ r, e (algebraMap _ _ r) = algebraMap _ _
        (((Y.presheaf.stalkCongr (.of_eq hw)).inv ≫ g.stalkMap x).hom r) := by
  subst hw
  obtain ⟨e, he⟩ := exists_adicCompletion_equiv_stalkMap_of_etale g x hk
  refine ⟨e, fun r => ?_⟩
  rw [he]
  simp [TopCat.Presheaf.stalkCongr]

/-- Completing a ring at a maximal ideal and completing its localization at that ideal give the
same complete ring. -/
private theorem exists_adicCompletion_equiv_of_isLocalization {R S : Type*} [CommRing R]
    [CommRing S] [IsLocalRing S] (P : Ideal R) [P.IsMaximal] [Algebra R S]
    [IsLocalization.AtPrime S P] :
    ∃ e : AdicCompletion P R ≃+* AdicCompletion (maximalIdeal S) S,
      ∀ x : R, e (algebraMap R (AdicCompletion P R) x) =
        algebraMap S (AdicCompletion (maximalIdeal S) S) (algebraMap R S x) := by
  classical
  let e : ∀ n, R ⧸ P ^ n ≃+* S ⧸ maximalIdeal S ^ n := fun n =>
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow P S n).toRingEquiv
  have he_mk : ∀ n (x : R), e n (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (algebraMap R S x) :=
    fun n x => IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk P S n x
  have hev : ∀ {k n : ℕ} (h : k ≤ n) (x : AdicCompletion P R),
      Ideal.Quotient.factorPow P h (AdicCompletion.evalₐ P n x) = AdicCompletion.evalₐ P k x := by
    intro k n h x
    induction x using AdicCompletion.induction_on with
    | h x =>
      simp only [AdicCompletion.evalₐ_mk]
      exact AdicCompletion.Ideal.mk_eq_mk P h x
  have hev' : ∀ {k n : ℕ} (h : k ≤ n) (x : AdicCompletion (maximalIdeal S) S),
      Ideal.Quotient.factorPow (maximalIdeal S) h (AdicCompletion.evalₐ (maximalIdeal S) n x) =
        AdicCompletion.evalₐ (maximalIdeal S) k x := by
    intro k n h x
    induction x using AdicCompletion.induction_on with
    | h x =>
      simp only [AdicCompletion.evalₐ_mk]
      exact AdicCompletion.Ideal.mk_eq_mk (maximalIdeal S) h x
  have he_comm : ∀ {k n : ℕ} (h : k ≤ n) (x : R ⧸ P ^ n),
      Ideal.Quotient.factorPow (maximalIdeal S) h (e n x) =
        e k (Ideal.Quotient.factorPow P h x) := by
    intro k n h x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    have : Ideal.Quotient.factorPow P h (Ideal.Quotient.mk (P ^ n) x) =
        Ideal.Quotient.mk (P ^ k) x := rfl
    rw [this, he_mk, he_mk]
    rfl
  have he_comm' : ∀ {k n : ℕ} (h : k ≤ n) (x : S ⧸ maximalIdeal S ^ n),
      Ideal.Quotient.factorPow P h ((e n).symm x) =
        (e k).symm (Ideal.Quotient.factorPow (maximalIdeal S) h x) := by
    intro k n h x
    apply (e k).injective
    rw [← he_comm, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  let Φ : AdicCompletion P R →+* AdicCompletion (maximalIdeal S) S :=
    AdicCompletion.liftRingHom (maximalIdeal S) (fun n =>
      (e n : R ⧸ P ^ n →+* S ⧸ maximalIdeal S ^ n).comp
      (AdicCompletion.evalₐ P n : AdicCompletion P R →+* R ⧸ P ^ n)) (fun h => by
        ext x; simp [he_comm, hev])
  let Ψ : AdicCompletion (maximalIdeal S) S →+* AdicCompletion P R :=
    AdicCompletion.liftRingHom P (fun n =>
      ((e n).symm : S ⧸ maximalIdeal S ^ n →+* R ⧸ P ^ n).comp
      (AdicCompletion.evalₐ (maximalIdeal S) n :
        AdicCompletion (maximalIdeal S) S →+* S ⧸ maximalIdeal S ^ n)) (fun h => by
        ext x; simp [he_comm', hev'])
  have hΦ : ∀ n x, AdicCompletion.evalₐ (maximalIdeal S) n (Φ x) =
      e n (AdicCompletion.evalₐ P n x) := fun n x => by simp [Φ]
  have hΨ : ∀ n x, AdicCompletion.evalₐ P n (Ψ x) =
      (e n).symm (AdicCompletion.evalₐ (maximalIdeal S) n x) := fun n x => by simp [Ψ]
  refine ⟨RingEquiv.ofRingHom Φ Ψ ?_ ?_, fun x => ?_⟩
  · refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
    simp [hΦ, hΨ]
  · refine RingHom.ext fun x => AdicCompletion.ext_evalₐ fun n => ?_
    simp [hΦ, hΨ]
  · refine AdicCompletion.ext_evalₐ fun n => ?_
    simp [RingEquiv.ofRingHom, hΦ, AdicCompletion.algebraMap_apply, he_mk]

end Etale

namespace FormalCompletionGeo

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- The ring map `k[x_1, …, x_r] → Γ(V, 𝒪)`, `x_i ↦ u_i`. -/
private noncomputable abbrev εV (c : ToroidalChartOverBase sB DB f DW w) :
    CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤) :=
  CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down))

/-- The morphism `u : V → 𝔸^r`. -/
private noncomputable abbrev uV (c : ToroidalChartOverBase sB DB f DW w) :
    c.V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  c.V.toScheme.toSpecΓ ≫ Spec.map (εV c)

/-- The morphism `𝔸_Q → 𝔸^r`. -/
private noncomputable abbrev θMap (c : ToroidalChartOverBase sB DB f DW w) :
    Spec (CommRingCat.of (AddMonoidAlgebra k c.Q)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))

/-- `V ×_{𝔸^r} 𝔸_Q`. -/
private noncomputable abbrev SS (c : ToroidalChartOverBase sB DB f DW w) : Scheme.{u} :=
  pullback (uV c) (θMap c)

/-- `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. -/
private noncomputable abbrev MM (c : ToroidalChartOverBase sB DB f DW w) : Scheme.{u} :=
  𝔸(ULift.{u} (Fin c.m); SS c)

/-- `pr_V : M → V`. -/
private noncomputable abbrev prV (c : ToroidalChartOverBase sB DB f DW w) :
    MM c ⟶ c.V.toScheme := (𝔸(ULift.{u} (Fin c.m); SS c) ↘ _) ≫ pullback.fst (uV c) (θMap c)

/-- `M → 𝔸_Q`. -/
private noncomputable abbrev prQ (c : ToroidalChartOverBase sB DB f DW w) :
    MM c ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k c.Q)) :=
  (𝔸(ULift.{u} (Fin c.m); SS c) ↘ _) ≫ pullback.snd (uV c) (θMap c)

/-- `M → B`. -/
private noncomputable abbrev pB (c : ToroidalChartOverBase sB DB f DW w) : MM c ⟶ B :=
  prV c ≫ c.V.ι

/-- Two morphisms `Spec T ⟶ M` agree if they agree after `pr_V`, after `M → 𝔸_Q` and on the
coordinates. -/
private lemma hom_ext_MM (c : ToroidalChartOverBase sB DB f DW w) {T : CommRingCat.{u}}
    {g₁ g₂ : Spec T ⟶ MM c} (hV : g₁ ≫ pB c = g₂ ≫ pB c)
    (hQ : (g₁ ≫ prQ c).appTop = (g₂ ≫ prQ c).appTop)
    (hξ : ∀ j, g₁.appTop (AffineSpace.coord (SS c) j) = g₂.appTop (AffineSpace.coord (SS c) j)) :
    g₁ = g₂ := by
  refine AffineSpace.hom_ext ?_ hξ
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact (cancel_mono c.V.ι).mp (by simpa [pB, Category.assoc] using hV)
  · rw [Category.assoc, Category.assoc]
    exact ext_to_Spec (by simpa [Scheme.Hom.comp_appTop] using hQ)

private lemma eq_Spec_map_of_appTop {R S : CommRingCat} (g : Spec S ⟶ Spec R) :
    g = Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso S).hom) := by
  refine ext_to_Spec ?_
  have := Scheme.ΓSpecIso_inv_naturality
    ((Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso S).hom)
  simp only [Scheme.Γ_map, Quiver.Hom.unop_op]
  refine Eq.trans ?_ this
  simp

/-- The germ map `Γ(V, 𝒪) → 𝒪_{B,b}`. -/
private noncomputable abbrev gV (c : ToroidalChartOverBase sB DB f DW w) (b : B) (hb : b ∈ c.V) :
    Γ(c.V.toScheme, ⊤) ⟶ B.presheaf.stalk b := c.V.topIso.hom ≫ B.presheaf.germ c.V b hb

/-- The structure map `k → 𝒪_{B,b}`. -/
private noncomputable def kO (c : ToroidalChartOverBase sB DB f DW w) (b : B) (hb : b ∈ c.V) :
    k →+* B.presheaf.stalk b :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop ≫ gV c b hb).hom

/-- The germ of `u_i` in `𝒪_{B,b}`. -/
private noncomputable abbrev germU (c : ToroidalChartOverBase sB DB f DW w) (b : B) (hb : b ∈ c.V)
    (i : Fin c.r) : B.presheaf.stalk b := B.presheaf.germ c.V b hb (c.u i)

/-- Data of a morphism `Spec T → M` over `Spec 𝒪_{B,b}`. -/
private structure PtData (c : ToroidalChartOverBase sB DB f DW w) (b : B) (hb : b ∈ c.V)
    (T : Type u) [CommRing T] where
  β : B.presheaf.stalk b →+* T
  κ : AddMonoidAlgebra k c.Q →+* T
  ξ : Fin c.m → T
  hk : κ.comp (algebraMap k _) = β.comp (kO c b hb)
  hu : ∀ i : Fin c.r, κ (AddMonoidAlgebra.of' k c.Q (c.θ (Finsupp.single ⟨i⟩ 1))) =
    β (germU c b hb i)

section FP

variable (c : ToroidalChartOverBase sB DB f DW w) (b : B) (hb : b ∈ c.V)
  {T : Type u} [CommRing T]

private lemma εV_C (r : k) :
    (B.presheaf.germ c.V b hb).hom ((c.V.topIso.hom).hom ((εV c).hom (MvPolynomial.C r))) =
      kO c b hb r := by
  have : (εV c).hom (MvPolynomial.C r) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom r :=
    MvPolynomial.eval₂Hom_C _ _ _
  rw [this]
  rfl

private lemma εV_X (i : ULift.{u} (Fin c.r)) :
    (B.presheaf.germ c.V b hb).hom ((c.V.topIso.hom).hom ((εV c).hom (MvPolynomial.X i))) =
      germU c b hb i.down := by
  have : (εV c).hom (MvPolynomial.X i) = c.V.topIso.inv (c.u i.down) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [this, Iso.inv_hom_id_apply]

private lemma mapDomain_X (i : ULift.{u} (Fin c.r)) :
    (AddMonoidAlgebra.mapDomainRingHom k c.θ) (MvPolynomial.X i) =
      AddMonoidAlgebra.of' k c.Q (c.θ (Finsupp.single i 1)) := by
  simp [MvPolynomial.X, MvPolynomial.monomial, AddMonoidAlgebra.of'_apply]

private lemma mapDomain_C (r : k) :
    (AddMonoidAlgebra.mapDomainRingHom k c.θ) (MvPolynomial.C r) =
      algebraMap k (AddMonoidAlgebra k c.Q) r :=
  congrArg (fun F => F r)
    (AddMonoidAlgebra.mapDomainRingHom_comp_algebraMap (A := k) (R := k) c.θ)

/-- The compatibility of two ring maps from `𝒪_{B,b}` and `k[Q]` as ring maps. -/
private lemma ring_compat_iff (β : B.presheaf.stalk b →+* T) (κ : AddMonoidAlgebra k c.Q →+* T) :
    ((εV c ≫ c.V.topIso.hom ≫ B.presheaf.germ c.V b hb) ≫ CommRingCat.ofHom β =
      CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ) ≫ CommRingCat.ofHom κ) ↔
    (κ.comp (algebraMap k _) = β.comp (kO c b hb) ∧ ∀ i : Fin c.r,
      κ (AddMonoidAlgebra.of' k c.Q (c.θ (Finsupp.single ⟨i⟩ 1))) = β (germU c b hb i)) := by
  constructor
  · intro h
    have h' := congrArg CommRingCat.Hom.hom h
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at h'
    refine ⟨RingHom.ext fun r => ?_, fun i => ?_⟩
    · have := RingHom.congr_fun h' (MvPolynomial.C r)
      simp only [RingHom.comp_apply] at this ⊢
      rw [mapDomain_C] at this
      rw [← this]
      exact congrArg β (εV_C c b hb r)
    · have := RingHom.congr_fun h' (MvPolynomial.X ⟨i⟩)
      simp only [RingHom.comp_apply] at this
      rw [mapDomain_X] at this
      rw [← this]
      exact congrArg β (εV_X c b hb ⟨i⟩)
  · rintro ⟨hk, hu⟩
    refine CommRingCat.hom_ext ?_
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply]
      rw [mapDomain_C, ← RingHom.comp_apply κ, hk]
      exact congrArg β (εV_C c b hb r)
    · simp only [RingHom.comp_apply]
      rw [mapDomain_X, hu i.down]
      exact congrArg β (εV_X c b hb i)

/-- The compatibility of `Spec β`, `Spec κ` with the maps to `𝔸^r`. -/
private lemma uV_compat_iff (β : B.presheaf.stalk b →+* T) (κ : AddMonoidAlgebra k c.Q →+* T) :
    ((Spec.map (CommRingCat.ofHom β) ≫ c.V.fromSpecStalkOfMem b hb) ≫ uV c =
      Spec.map (CommRingCat.ofHom κ) ≫ θMap c) ↔
    ((εV c ≫ c.V.topIso.hom ≫ B.presheaf.germ c.V b hb) ≫ CommRingCat.ofHom β =
      CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ) ≫ CommRingCat.ofHom κ) := by
  have h0 := Scheme.Opens.fromSpecStalkOfMem_toSpecΓ c.V b hb
  rw [Scheme.Opens.toSpecΓ] at h0
  have h1 : c.V.fromSpecStalkOfMem b hb ≫ c.V.toScheme.toSpecΓ =
      Spec.map (B.presheaf.germ c.V b hb) ≫ Spec.map c.V.topIso.hom := by
    rw [← h0]
    simp only [Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.comp_id]
  have h2 : c.V.fromSpecStalkOfMem b hb ≫ uV c =
      Spec.map (εV c ≫ c.V.topIso.hom ≫ B.presheaf.germ c.V b hb) := by
    rw [← Category.assoc, h1, Category.assoc]
    simp only [Spec.map_comp, Category.assoc]
  rw [Category.assoc, h2, ← Spec.map_comp, ← Spec.map_comp]
  exact ⟨fun h => Spec.map_injective h, congrArg Spec.map⟩

private lemma uV_compat (d : PtData c b hb T) :
    (Spec.map (CommRingCat.ofHom d.β) ≫ c.V.fromSpecStalkOfMem b hb) ≫ uV c =
      Spec.map (CommRingCat.ofHom d.κ) ≫ θMap c :=
  (uV_compat_iff c b hb d.β d.κ).mpr ((ring_compat_iff c b hb d.β d.κ).mpr ⟨d.hk, d.hu⟩)

/-- The morphism `Spec T → M` attached to point data. -/
private noncomputable def mkMM (d : PtData c b hb T) : Spec (.of T) ⟶ MM c :=
  AffineSpace.homOfVector (pullback.lift
    (Spec.map (CommRingCat.ofHom d.β) ≫ c.V.fromSpecStalkOfMem b hb)
    (Spec.map (CommRingCat.ofHom d.κ)) (uV_compat c b hb d))
    (fun j : ULift.{u} (Fin c.m) => (Scheme.ΓSpecIso (.of T)).inv (d.ξ j.down))

private lemma mkMM_pB (d : PtData c b hb T) :
    mkMM c b hb d ≫ pB c = Spec.map (CommRingCat.ofHom d.β) ≫ B.fromSpecStalk b := by
  simp only [mkMM, pB, prV, Category.assoc, AffineSpace.homOfVector_over_assoc,
    pullback.lift_fst_assoc, Scheme.Opens.fromSpecStalkOfMem_ι]

private lemma mkMM_prQ (d : PtData c b hb T) :
    mkMM c b hb d ≫ prQ c = Spec.map (CommRingCat.ofHom d.κ) := by
  simp only [mkMM, prQ, Category.assoc, AffineSpace.homOfVector_over_assoc,
    pullback.lift_snd]

private lemma mkMM_coord (d : PtData c b hb T) (j : ULift.{u} (Fin c.m)) :
    (mkMM c b hb d).appTop (AffineSpace.coord (SS c) j) =
      (Scheme.ΓSpecIso (.of T)).inv (d.ξ j.down) := by
  simp only [mkMM, AffineSpace.homOfVector_appTop_coord]

/-- Every morphism `Spec T → M` over `Spec 𝒪_{B,b}` comes from point data. -/
private lemma exists_ptData_of_hom (g : Spec (.of T) ⟶ MM c) (β : B.presheaf.stalk b →+* T)
    (hβ : g ≫ pB c = Spec.map (CommRingCat.ofHom β) ≫ B.fromSpecStalk b) :
    ∃ d : PtData c b hb T, d.β = β ∧ mkMM c b hb d = g := by
  have hV : g ≫ prV c = Spec.map (CommRingCat.ofHom β) ≫ c.V.fromSpecStalkOfMem b hb := by
    refine (cancel_mono c.V.ι).mp ?_
    simpa [pB, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι] using hβ
  obtain ⟨κ', hκ'⟩ : ∃ κ' : CommRingCat.of (AddMonoidAlgebra k c.Q) ⟶ CommRingCat.of T,
      g ≫ prQ c = Spec.map κ' := ⟨_, eq_Spec_map_of_appTop (g ≫ prQ c)⟩
  have hcond : (Spec.map (CommRingCat.ofHom β) ≫ c.V.fromSpecStalkOfMem b hb) ≫ uV c =
      Spec.map κ' ≫ θMap c := by
    have key : prV c ≫ uV c = prQ c ≫ θMap c := by
      unfold prV prQ
      rw [Category.assoc, Category.assoc, pullback.condition]
    rw [← hV, ← hκ']
    simp only [Category.assoc, key]
  have hring := (uV_compat_iff c b hb β κ'.hom).mp (by simpa using hcond)
  obtain ⟨hk, hu⟩ := (ring_compat_iff c b hb β κ'.hom).mp hring
  let d : PtData c b hb T := ⟨β, κ'.hom, fun j =>
    (Scheme.ΓSpecIso (.of T)).hom (g.appTop (AffineSpace.coord (SS c) ⟨j⟩)), hk, hu⟩
  refine ⟨d, rfl, ?_⟩
  refine hom_ext_MM c ?_ ?_ ?_
  · exact (mkMM_pB c b hb d).trans hβ.symm
  · rw [mkMM_prQ, hκ']
    simp [d]
  · intro j
    rw [mkMM_coord]
    simp [d]

private lemma appTop_Spec_map_inv {R S : CommRingCat.{u}} (φ : R ⟶ S) (r : R) :
    (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv r) = (Scheme.ΓSpecIso S).inv (φ r) := by
  have := Scheme.ΓSpecIso_inv_naturality φ
  exact (congrArg (fun F => F.hom r) this).symm

/-- Push forward point data along a ring map. -/
private noncomputable def PtData.map {T' : Type u} [CommRing T'] (d : PtData c b hb T)
    (σ : T →+* T') : PtData c b hb T' where
  β := σ.comp d.β
  κ := σ.comp d.κ
  ξ := fun j => σ (d.ξ j)
  hk := by rw [RingHom.comp_assoc, d.hk, ← RingHom.comp_assoc]
  hu := fun i => by
    show σ (d.κ (AddMonoidAlgebra.of' k c.Q (c.θ (Finsupp.single ⟨i⟩ 1)))) =
      σ (d.β (germU c b hb i))
    rw [d.hu i]

private lemma mkMM_map {T' : Type u} [CommRing T'] (d : PtData c b hb T) (σ : T →+* T') :
    Spec.map (CommRingCat.ofHom σ) ≫ mkMM c b hb d = mkMM c b hb (d.map c b hb σ) := by
  refine hom_ext_MM c ?_ ?_ ?_
  · rw [Category.assoc, mkMM_pB, mkMM_pB, ← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [Category.assoc, mkMM_prQ, mkMM_prQ, ← Spec.map_comp]
    rfl
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, mkMM_coord, mkMM_coord,
      appTop_Spec_map_inv]
    rfl

private lemma mkMM_inj {d₁ d₂ : PtData c b hb T} (h : mkMM c b hb d₁ = mkMM c b hb d₂) :
    d₁.κ = d₂.κ ∧ (∀ j, d₁.ξ j = d₂.ξ j) ∧
      Spec.map (CommRingCat.ofHom d₁.β) ≫ B.fromSpecStalk b =
        Spec.map (CommRingCat.ofHom d₂.β) ≫ B.fromSpecStalk b := by
  refine ⟨?_, fun j => ?_, ?_⟩
  · have := congrArg (· ≫ prQ c) h
    simp only [mkMM_prQ] at this
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  · have := congrArg (fun g => g.appTop (AffineSpace.coord (SS c) ⟨j⟩)) h
    simp only [mkMM_coord] at this
    simpa using congrArg (ConcreteCategory.hom (Scheme.ΓSpecIso (.of T)).hom) this
  · rw [← mkMM_pB, ← mkMM_pB, h]

private lemma PtData.ext' {d₁ d₂ : PtData c b hb T} (hβ : d₁.β = d₂.β) (hκ : d₁.κ = d₂.κ)
    (hξ : ∀ j, d₁.ξ j = d₂.ξ j) : d₁ = d₂ := by
  rcases d₁ with ⟨β₁, κ₁, ξ₁, hk₁, hu₁⟩
  rcases d₂ with ⟨β₂, κ₂, ξ₂, hk₂, hu₂⟩
  dsimp only at hβ hκ hξ
  subst hβ hκ
  have : ξ₁ = ξ₂ := funext hξ
  subst this
  rfl

end FP

section Model

variable (c : ToroidalChartOverBase sB DB f DW w) (b : B) (hb : b ∈ c.V)

/-- The ideal `(χ^{θ e_i} - u_i)` of `𝒪_{B,b}[Q]`. -/
private noncomputable abbrev relIdeal : Ideal (AddMonoidAlgebra (B.presheaf.stalk b) c.Q) :=
  Ideal.span (Set.range fun i : Fin c.r ↦
    AddMonoidAlgebra.of' (B.presheaf.stalk b) c.Q (c.θ (Finsupp.single ⟨i⟩ 1)) -
      algebraMap (B.presheaf.stalk b) (AddMonoidAlgebra (B.presheaf.stalk b) c.Q)
        (germU c b hb i))

/-- The model ring `A = 𝒪_{B,b} ⊗_{k[ℕ^r]} k[Q] = 𝒪_{B,b}[Q] / (χ^{θ e_i} - u_i)`. -/
private abbrev modelRing : Type u :=
  AddMonoidAlgebra (B.presheaf.stalk b) c.Q ⧸ relIdeal c b hb

variable {c b hb} {T : Type u} [CommRing T]

/-- The monoid homomorphism `q ↦ κ(χ^q)`. -/
private noncomputable def PtData.chi (d : PtData c b hb T) : Multiplicative c.Q →* T :=
  d.κ.toMonoidHom.comp (AddMonoidAlgebra.of k c.Q)

private lemma PtData.chi_apply (d : PtData c b hb T) (q : c.Q) :
    d.chi (Multiplicative.ofAdd q) = d.κ (AddMonoidAlgebra.of' k c.Q q) := by
  simp [PtData.chi, AddMonoidAlgebra.of_apply, AddMonoidAlgebra.of'_apply]

/-- The ring map `𝒪_{B,b}[Q] → T`. -/
private noncomputable def PtData.lamA0 (d : PtData c b hb T) :
    AddMonoidAlgebra (B.presheaf.stalk b) c.Q →+* T :=
  AddMonoidAlgebra.liftNCRingHom d.β d.chi (fun _ _ => Commute.all _ _)

private lemma PtData.lamA0_single (d : PtData c b hb T) (q : c.Q) (x : B.presheaf.stalk b) :
    d.lamA0 (AddMonoidAlgebra.single q x) = d.β x * d.κ (AddMonoidAlgebra.of' k c.Q q) := by
  rw [PtData.lamA0, AddMonoidAlgebra.liftNCRingHom_single, PtData.chi_apply]

private lemma PtData.lamA0_algebraMap (d : PtData c b hb T) (x : B.presheaf.stalk b) :
    d.lamA0 (algebraMap (B.presheaf.stalk b) (AddMonoidAlgebra (B.presheaf.stalk b) c.Q) x) =
      d.β x := by
  have : algebraMap (B.presheaf.stalk b) (AddMonoidAlgebra (B.presheaf.stalk b) c.Q) x =
      AddMonoidAlgebra.single 0 x := by
    simp [AddMonoidAlgebra.coe_algebraMap]
  rw [this, d.lamA0_single]
  have : AddMonoidAlgebra.of' k c.Q (0 : c.Q) = 1 := by
    rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  rw [this, map_one, mul_one]

private lemma PtData.lamA0_relIdeal (d : PtData c b hb T) :
    relIdeal c b hb ≤ RingHom.ker d.lamA0 := by
  rw [relIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
  have h1 : d.lamA0 (AddMonoidAlgebra.of' (B.presheaf.stalk b) c.Q (c.θ (Finsupp.single ⟨i⟩ 1))) =
      d.κ (AddMonoidAlgebra.of' k c.Q (c.θ (Finsupp.single ⟨i⟩ 1))) := by
    rw [AddMonoidAlgebra.of'_apply, d.lamA0_single, map_one, one_mul]
  rw [h1, d.lamA0_algebraMap, d.hu i, sub_self]

/-- The ring map `A → T`. -/
private noncomputable def PtData.lamA (d : PtData c b hb T) : modelRing c b hb →+* T :=
  Ideal.Quotient.lift (relIdeal c b hb) d.lamA0 (fun _ hx => d.lamA0_relIdeal hx)

private lemma PtData.lamA_mk (d : PtData c b hb T) (x : AddMonoidAlgebra (B.presheaf.stalk b) c.Q) :
    d.lamA (Ideal.Quotient.mk _ x) = d.lamA0 x := rfl

private lemma PtData.lamA_algebraMap (d : PtData c b hb T) (x : B.presheaf.stalk b) :
    d.lamA (algebraMap (B.presheaf.stalk b) (modelRing c b hb) x) = d.β x := by
  rw [IsScalarTower.algebraMap_apply (B.presheaf.stalk b)
    (AddMonoidAlgebra (B.presheaf.stalk b) c.Q) (modelRing c b hb)]
  exact d.lamA0_algebraMap x

private lemma PtData.lamA_chi (d : PtData c b hb T) (q : c.Q) :
    d.lamA (Ideal.Quotient.mk _ (AddMonoidAlgebra.of' (B.presheaf.stalk b) c.Q q)) =
      d.κ (AddMonoidAlgebra.of' k c.Q q) := by
  rw [d.lamA_mk, AddMonoidAlgebra.of'_apply, d.lamA0_single, map_one, one_mul]

/-- The ring map `A[t_1, …, t_m] → T`, `t_j ↦ ξ_j - β(a_j)`. -/
private noncomputable def PtData.lam (d : PtData c b hb T) (a : Fin c.m → B.presheaf.stalk b) :
    MvPolynomial (Fin c.m) (modelRing c b hb) →+* T :=
  MvPolynomial.eval₂Hom d.lamA (fun j => d.ξ j - d.β (a j))

private lemma PtData.lam_C (d : PtData c b hb T) (a : Fin c.m → B.presheaf.stalk b)
    (x : modelRing c b hb) : d.lam a (MvPolynomial.C x) = d.lamA x := by
  simp [PtData.lam]

private lemma PtData.lam_X (d : PtData c b hb T) (a : Fin c.m → B.presheaf.stalk b) (j : Fin c.m) :
    d.lam a (MvPolynomial.X j) = d.ξ j - d.β (a j) := by
  simp [PtData.lam]

private lemma PtData.lamA0_comp_mapRingHom (d : PtData c b hb T) :
    d.lamA0.comp (AddMonoidAlgebra.mapRingHom c.Q (kO c b hb)) = d.κ := by
  refine AddMonoidAlgebra.ringHom_ext (fun r => ?_) (fun q => ?_)
  · simp only [RingHom.comp_apply]
    rw [AddMonoidAlgebra.mapRingHom_single, d.lamA0_single, AddMonoidAlgebra.of'_apply]
    have h1 := RingHom.congr_fun d.hk r
    simp only [RingHom.comp_apply] at h1
    have e0 : algebraMap k (AddMonoidAlgebra k c.Q) r = AddMonoidAlgebra.single 0 r := by
      simp [AddMonoidAlgebra.coe_algebraMap]
    rw [e0] at h1
    rw [← AddMonoidAlgebra.one_def, map_one, mul_one, h1]
  · simp only [RingHom.comp_apply]
    rw [AddMonoidAlgebra.mapRingHom_single, map_one, d.lamA0_single, map_one, one_mul,
      AddMonoidAlgebra.of'_apply]

variable (c b hb) in
/-- The ideal `𝔫 = 𝔪_b A + (χ^q : q ≠ 0)`. -/
private noncomputable abbrev modelIdeal : Ideal (modelRing c b hb) :=
  Ideal.map (algebraMap (B.presheaf.stalk b) (modelRing c b hb))
      (maximalIdeal (B.presheaf.stalk b)) ⊔
    Ideal.span ((fun q ↦ Ideal.Quotient.mk (relIdeal c b hb)
      (AddMonoidAlgebra.of' (B.presheaf.stalk b) c.Q q)) '' {q | q ≠ 0})

/-- The canonical point data attached to a ring map `φ : A[t] → T`, `ξ_j = φ(t_j) + a_j`. -/
private noncomputable def canData (a : Fin c.m → B.presheaf.stalk b)
    (φ : MvPolynomial (Fin c.m) (modelRing c b hb) →+* T) : PtData c b hb T where
  β := φ.comp (MvPolynomial.C.comp (algebraMap (B.presheaf.stalk b) (modelRing c b hb)))
  κ := φ.comp (MvPolynomial.C.comp ((Ideal.Quotient.mk (relIdeal c b hb)).comp
    (AddMonoidAlgebra.mapRingHom c.Q (kO c b hb))))
  ξ := fun j => φ (MvPolynomial.X j) +
    φ (MvPolynomial.C (algebraMap (B.presheaf.stalk b) (modelRing c b hb) (a j)))
  hk := by
    refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply]
    rw [← RingHom.comp_apply (AddMonoidAlgebra.mapRingHom c.Q (kO c b hb)),
      AddMonoidAlgebra.mapRingHom_comp_algebraMap]
    rfl
  hu := fun i => by
    simp only [RingHom.comp_apply]
    have h1 : (AddMonoidAlgebra.mapRingHom c.Q (kO c b hb))
        (AddMonoidAlgebra.of' k c.Q (c.θ (Finsupp.single ⟨i⟩ 1))) =
        AddMonoidAlgebra.of' (B.presheaf.stalk b) c.Q (c.θ (Finsupp.single ⟨i⟩ 1)) := by
      rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply,
        AddMonoidAlgebra.mapRingHom_single, map_one]
    rw [h1]
    congr 2
    refine (Ideal.Quotient.eq.mpr ?_)
    exact Ideal.subset_span ⟨i, rfl⟩

private lemma mapRingHom_of' (q : c.Q) :
    AddMonoidAlgebra.mapRingHom c.Q (kO c b hb) (AddMonoidAlgebra.of' k c.Q q) =
      AddMonoidAlgebra.of' (B.presheaf.stalk b) c.Q q := by
  rw [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.of'_apply,
    AddMonoidAlgebra.mapRingHom_single, map_one]

private lemma canData_β_apply (a : Fin c.m → B.presheaf.stalk b)
    (φ : MvPolynomial (Fin c.m) (modelRing c b hb) →+* T) (x : B.presheaf.stalk b) :
    (canData a φ).β x =
      φ (MvPolynomial.C (algebraMap (B.presheaf.stalk b) (modelRing c b hb) x)) := rfl

private lemma canData_κ_apply (a : Fin c.m → B.presheaf.stalk b)
    (φ : MvPolynomial (Fin c.m) (modelRing c b hb) →+* T) (x : AddMonoidAlgebra k c.Q) :
    (canData a φ).κ x = φ (MvPolynomial.C (Ideal.Quotient.mk (relIdeal c b hb)
      (AddMonoidAlgebra.mapRingHom c.Q (kO c b hb) x))) := rfl

private lemma canData_ξ_apply (a : Fin c.m → B.presheaf.stalk b)
    (φ : MvPolynomial (Fin c.m) (modelRing c b hb) →+* T) (j : Fin c.m) :
    (canData a φ).ξ j = φ (MvPolynomial.X j) +
      φ (MvPolynomial.C (algebraMap (B.presheaf.stalk b) (modelRing c b hb) (a j))) := rfl

private lemma map_β_apply {T' : Type u} [CommRing T'] (d : PtData c b hb T) (σ : T →+* T')
    (x : B.presheaf.stalk b) : (d.map c b hb σ).β x = σ (d.β x) := rfl

private lemma map_κ_apply {T' : Type u} [CommRing T'] (d : PtData c b hb T) (σ : T →+* T')
    (x : AddMonoidAlgebra k c.Q) : (d.map c b hb σ).κ x = σ (d.κ x) := rfl

private lemma map_ξ_apply {T' : Type u} [CommRing T'] (d : PtData c b hb T) (σ : T →+* T')
    (j : Fin c.m) : (d.map c b hb σ).ξ j = σ (d.ξ j) := rfl

private lemma ringHom_ext_model {T' : Type u} [CommRing T']
    {g₁ g₂ : MvPolynomial (Fin c.m) (modelRing c b hb) →+* T'}
    (hβ : ∀ x : B.presheaf.stalk b,
      g₁ (MvPolynomial.C (algebraMap (B.presheaf.stalk b) (modelRing c b hb) x)) =
        g₂ (MvPolynomial.C (algebraMap (B.presheaf.stalk b) (modelRing c b hb) x)))
    (hκ : ∀ q : c.Q, g₁ (MvPolynomial.C (Ideal.Quotient.mk (relIdeal c b hb)
        (AddMonoidAlgebra.of' (B.presheaf.stalk b) c.Q q))) =
      g₂ (MvPolynomial.C (Ideal.Quotient.mk (relIdeal c b hb)
        (AddMonoidAlgebra.of' (B.presheaf.stalk b) c.Q q))))
    (hX : ∀ j, g₁ (MvPolynomial.X j) = g₂ (MvPolynomial.X j)) : g₁ = g₂ := by
  refine MvPolynomial.ringHom_ext (fun a' => ?_) hX
  have : g₁.comp MvPolynomial.C = g₂.comp MvPolynomial.C := by
    refine Ideal.Quotient.ringHom_ext (AddMonoidAlgebra.ringHom_ext (fun x => ?_) (fun q => ?_))
    · have := hβ x
      simp only [RingHom.comp_apply]
      have e : Ideal.Quotient.mk (relIdeal c b hb) (AddMonoidAlgebra.single 0 x) =
          algebraMap (B.presheaf.stalk b) (modelRing c b hb) x := by
        rw [IsScalarTower.algebraMap_apply (B.presheaf.stalk b)
          (AddMonoidAlgebra (B.presheaf.stalk b) c.Q) (modelRing c b hb)]
        congr 1
      rw [e]
      exact this
    · simpa [AddMonoidAlgebra.of'_apply] using hκ q
  exact RingHom.congr_fun this a'

variable (c b hb) in
/-- The ideal `𝔫 + (t_1, …, t_m)` of `A[t_1, …, t_m]`. -/
private noncomputable abbrev PP : Ideal (MvPolynomial (Fin c.m) (modelRing c b hb)) :=
  Ideal.comap MvPolynomial.constantCoeff (modelIdeal c b hb)

private lemma PP_isMaximal (hmax : (modelIdeal c b hb).IsMaximal) :
    (PP c b hb).IsMaximal := by
  haveI := hmax
  exact Ideal.comap_isMaximal_of_surjective MvPolynomial.constantCoeff
    (fun a => ⟨MvPolynomial.C a, by simp⟩)

private lemma PP_le_comap {O : Type u} [CommRing O] [IsLocalRing O]
    (lam : MvPolynomial (Fin c.m) (modelRing c b hb) →+* O)
    (hC : ∀ x ∈ modelIdeal c b hb, lam (MvPolynomial.C x) ∈ maximalIdeal O)
    (hX : ∀ j, lam (MvPolynomial.X j) ∈ maximalIdeal O) :
    PP c b hb ≤ Ideal.comap lam (maximalIdeal O) := by
  intro f hf
  have hf' : f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈
      Ideal.span (Set.range (MvPolynomial.X : Fin c.m →
        MvPolynomial (Fin c.m) (modelRing c b hb))) := by
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    have h0 : m = 0 := by
      ext i
      simpa using hcon i (Set.mem_univ i)
    subst h0
    rw [MvPolynomial.mem_support_iff] at hm
    apply hm
    simp [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, ← MvPolynomial.constantCoeff_eq]
  have hspan : Ideal.span (Set.range (MvPolynomial.X : Fin c.m →
      MvPolynomial (Fin c.m) (modelRing c b hb))) ≤ Ideal.comap lam (maximalIdeal O) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hX j
  have h1 : MvPolynomial.C (MvPolynomial.constantCoeff f) ∈ Ideal.comap lam (maximalIdeal O) :=
    hC _ hf
  have h2 := hspan hf'
  have := Ideal.add_mem _ h1 h2
  simpa using this

private lemma lam_mem_of_modelIdeal {O : Type u} [CommRing O] [IsLocalRing O]
    (d : PtData c b hb O) (a : Fin c.m → B.presheaf.stalk b) [IsLocalHom d.β]
    (hχ : ∀ q : c.Q, q ≠ 0 → d.κ (AddMonoidAlgebra.of' k c.Q q) ∈ maximalIdeal O) :
    ∀ x ∈ modelIdeal c b hb, d.lam a (MvPolynomial.C x) ∈ maximalIdeal O := by
  have : modelIdeal c b hb ≤ Ideal.comap (d.lam a |>.comp MvPolynomial.C) (maximalIdeal O) := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simp only [Ideal.mem_comap, RingHom.comp_apply, PtData.lam_C, PtData.lamA_algebraMap]
      by_contra h
      exact (IsLocalRing.mem_maximalIdeal _ |>.mp hx) (IsLocalHom.map_nonunit _
        (IsLocalRing.notMem_maximalIdeal.mp h))
    · rw [Ideal.span_le]
      rintro _ ⟨q, hq, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, PtData.lam_C,
        PtData.lamA_chi]
      exact hχ q hq
  intro x hx
  exact this hx

end Model

section Yoneda

variable (c : ToroidalChartOverBase sB DB f DW w) (b : B) (hb : b ∈ c.V)

/-- Local ring homs out of a stalk are determined by the induced map on spectra. -/
private lemma localHom_eq_of_spec_eq' {X : Scheme.{u}} (x : X) {T : Type u} [CommRing T]
    [IsLocalRing T] (σ₁ σ₂ : X.presheaf.stalk x ⟶ CommRingCat.of T)
    [IsLocalHom σ₁.hom] [IsLocalHom σ₂.hom]
    (h : Spec.map σ₁ ≫ X.fromSpecStalk x = Spec.map σ₂ ≫ X.fromSpecStalk x) : σ₁ = σ₂ := by
  have h1 := (SpecToEquivOfLocalRing X (.of T)).symm.injective
    (a₁ := ⟨x, ⟨σ₁, ‹_›⟩⟩) (a₂ := ⟨x, ⟨σ₂, ‹_›⟩⟩)
    (by rw [SpecToEquivOfLocalRing_symm_apply, SpecToEquivOfLocalRing_symm_apply]; exact h)
  have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  exact Subtype.ext_iff.mp h2

private lemma localHom_eq_of_spec_eq {T : Type u} [CommRing T] [IsLocalRing T]
    (β₁ β₂ : B.presheaf.stalk b →+* T) [IsLocalHom β₁] [IsLocalHom β₂]
    (h : Spec.map (CommRingCat.ofHom β₁) ≫ B.fromSpecStalk b =
      Spec.map (CommRingCat.ofHom β₂) ≫ B.fromSpecStalk b) : β₁ = β₂ :=
  congrArg CommRingCat.Hom.hom (localHom_eq_of_spec_eq' b (CommRingCat.ofHom β₁)
    (CommRingCat.ofHom β₂) h)

/-- A morphism out of the spectrum of a local ring, sending the closed point to `y`, factors
through the stalk at `y`. -/
private lemma exists_local_of_point_eq {X : Scheme.{u}} {T : CommRingCat.{u}} [IsLocalRing T]
    (g : Spec T ⟶ X) (y : X) (h : g (closedPoint T) = y) :
    ∃ σ : X.presheaf.stalk y ⟶ T, IsLocalHom σ.hom ∧ Spec.map σ ≫ X.fromSpecStalk y = g := by
  subst h
  exact ⟨Scheme.stalkClosedPointTo g, Scheme.isLocalHom_stalkClosedPointTo g,
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk g⟩

private theorem exists_ringEquiv_stalk_MM [hP : (PP c b hb).IsPrime]
    (hmaxP : (PP c b hb).IsMaximal) (a : Fin c.m → B.presheaf.stalk b) (y : MM c)
    (d : PtData c b hb ((MM c).presheaf.stalk y))
    (hd : mkMM c b hb d = (MM c).fromSpecStalk y) [IsLocalHom d.β]
    (hχ : ∀ q : c.Q, q ≠ 0 →
      d.κ (AddMonoidAlgebra.of' k c.Q q) ∈ maximalIdeal ((MM c).presheaf.stalk y))
    (ht : ∀ j, d.ξ j - d.β (a j) ∈ maximalIdeal ((MM c).presheaf.stalk y)) :
    ∃ e : Localization.AtPrime (PP c b hb) ≃+* ((MM c).presheaf.stalk y),
      e.toRingHom.comp (algebraMap _ _) = d.lam a := by
  classical
  have hC := lam_mem_of_modelIdeal d a hχ
  have hX : ∀ j, d.lam a (MvPolynomial.X j) ∈ maximalIdeal ((MM c).presheaf.stalk y) :=
    fun j => by rw [d.lam_X]; exact ht j
  have hle := PP_le_comap (d.lam a) hC hX
  have hcomap : Ideal.comap (d.lam a) (maximalIdeal ((MM c).presheaf.stalk y)) = PP c b hb :=
    (hmaxP.eq_of_le (Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top) hle).symm
  have hunit : ∀ s : (PP c b hb).primeCompl, IsUnit (d.lam a s) := by
    intro s
    by_contra h
    have hs : (s : MvPolynomial (Fin c.m) (modelRing c b hb)) ∈
        Ideal.comap (d.lam a) (maximalIdeal ((MM c).presheaf.stalk y)) :=
      (IsLocalRing.mem_maximalIdeal _).mpr h
    rw [hcomap] at hs
    exact s.2 hs
  let ρ : Localization.AtPrime (PP c b hb) →+* (MM c).presheaf.stalk y :=
    IsLocalization.lift hunit
  have hρ : ρ.comp (algebraMap _ _) = d.lam a := IsLocalization.lift_comp hunit
  have hρ' : ∀ x, ρ (algebraMap _ _ x) = d.lam a x := fun x => RingHom.congr_fun hρ x
  haveI hρloc : IsLocalHom ρ := by
    refine ⟨fun x hx => ?_⟩
    obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective (PP c b hb).primeCompl x
    have hz := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (PP c b hb)) hunit f
      (ρ (IsLocalization.mk' _ f s)) s).mp rfl
    have hfu : IsUnit (d.lam a f) := by
      rw [hz]
      exact (hunit s).mul hx
    have hf : f ∈ (PP c b hb).primeCompl := by
      intro hf
      exact (IsLocalRing.mem_maximalIdeal _).mp (hle hf) hfu
    exact (IsLocalization.AtPrime.isUnit_mk'_iff (Localization.AtPrime (PP c b hb)) (PP c b hb)
      f s).mpr hf
  obtain ⟨dΛ, hdΛ⟩ : ∃ dΛ : PtData c b hb (Localization.AtPrime (PP c b hb)),
      dΛ = canData a (algebraMap (MvPolynomial (Fin c.m) (modelRing c b hb)) _) := ⟨_, rfl⟩
  have hmap : dΛ.map c b hb ρ = d := by
    refine PtData.ext' c b hb ?_ ?_ ?_
    · refine RingHom.ext fun x => ?_
      rw [map_β_apply, hdΛ, canData_β_apply, hρ', d.lam_C, d.lamA_algebraMap]
    · refine RingHom.ext fun x => ?_
      rw [map_κ_apply, hdΛ, canData_κ_apply, hρ', d.lam_C, d.lamA_mk]
      exact RingHom.congr_fun d.lamA0_comp_mapRingHom x
    · intro j
      rw [map_ξ_apply, hdΛ, canData_ξ_apply, RingHom.map_add, hρ', hρ', d.lam_X, d.lam_C,
        d.lamA_algebraMap]
      ring
  have hspec : Spec.map (CommRingCat.ofHom ρ) ≫ mkMM c b hb dΛ = (MM c).fromSpecStalk y := by
    rw [mkMM_map, hmap, hd]
  have hclosed : (mkMM c b hb dΛ) (closedPoint (Localization.AtPrime (PP c b hb))) = y := by
    have h2 : (Spec.map (CommRingCat.ofHom ρ))
        (show ↥(Spec ((MM c).presheaf.stalk y)) from closedPoint _) =
        closedPoint (Localization.AtPrime (PP c b hb)) := IsLocalRing.comap_closedPoint ρ
    calc (mkMM c b hb dΛ) (closedPoint (Localization.AtPrime (PP c b hb)))
        = (mkMM c b hb dΛ) ((Spec.map (CommRingCat.ofHom ρ))
            (show ↥(Spec ((MM c).presheaf.stalk y)) from closedPoint _)) := by rw [h2]
      _ = (Spec.map (CommRingCat.ofHom ρ) ≫ mkMM c b hb dΛ)
            (show ↥(Spec ((MM c).presheaf.stalk y)) from closedPoint _) :=
          (Scheme.Hom.comp_apply _ _ _).symm
      _ = ((MM c).fromSpecStalk y) (show ↥(Spec ((MM c).presheaf.stalk y)) from closedPoint _) := by
          rw [hspec]
      _ = y := Scheme.fromSpecStalk_closedPoint
  obtain ⟨σM, hσloc, hσM⟩ := exists_local_of_point_eq
    (T := CommRingCat.of (Localization.AtPrime (PP c b hb))) (mkMM c b hb dΛ) y hclosed
  haveI : IsLocalHom σM.hom := hσloc
  have hβΛ : IsLocalHom dΛ.β := by
    have h1 : ρ.comp dΛ.β = d.β := congrArg PtData.β hmap
    haveI : IsLocalHom (ρ.comp dΛ.β) := by rw [h1]; infer_instance
    exact isLocalHom_of_comp dΛ.β ρ
  have hτspec : Spec.map (CommRingCat.ofHom (σM.hom.comp ρ)) ≫ mkMM c b hb dΛ =
      mkMM c b hb dΛ := by
    have e : CommRingCat.ofHom (σM.hom.comp ρ) = CommRingCat.ofHom ρ ≫ σM := rfl
    rw [e, Spec.map_comp, Category.assoc, hspec, hσM]
  have hdata : dΛ.map c b hb (σM.hom.comp ρ) = dΛ := by
    have hm : mkMM c b hb (dΛ.map c b hb (σM.hom.comp ρ)) = mkMM c b hb dΛ := by
      rw [← mkMM_map]; exact hτspec
    obtain ⟨hκ', hξ', hβ'⟩ := mkMM_inj c b hb hm
    refine PtData.ext' c b hb ?_ hκ' hξ'
    haveI : IsLocalHom (dΛ.map c b hb (σM.hom.comp ρ)).β :=
      (inferInstance : IsLocalHom ((σM.hom.comp ρ).comp dΛ.β))
    exact localHom_eq_of_spec_eq b _ _ hβ'
  have hτid : σM.hom.comp ρ = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (PP c b hb).primeCompl ?_
    have hβ1 : ∀ x : B.presheaf.stalk b, σM.hom (ρ (algebraMap
        (MvPolynomial (Fin c.m) (modelRing c b hb)) (Localization.AtPrime (PP c b hb))
        (MvPolynomial.C (algebraMap (B.presheaf.stalk b) (modelRing c b hb) x)))) =
        algebraMap (MvPolynomial (Fin c.m) (modelRing c b hb))
          (Localization.AtPrime (PP c b hb))
          (MvPolynomial.C (algebraMap (B.presheaf.stalk b) (modelRing c b hb) x)) := by
      intro x
      have := congrArg (fun F => F.β x) hdata
      simp only at this
      rw [map_β_apply, hdΛ, canData_β_apply] at this
      exact this
    refine ringHom_ext_model (fun x => ?_) (fun q => ?_) (fun j => ?_)
    · simpa using hβ1 x
    · have := congrArg (fun F => F.κ (AddMonoidAlgebra.of' k c.Q q)) hdata
      simp only at this
      rw [map_κ_apply, hdΛ, canData_κ_apply, mapRingHom_of'] at this
      simpa using this
    · have := congrArg (fun F => F.ξ j) hdata
      simp only at this
      rw [map_ξ_apply, hdΛ, canData_ξ_apply, RingHom.map_add] at this
      have h2 := hβ1 (a j)
      simp only [RingHom.comp_apply, RingHom.id_apply] at this ⊢
      rw [h2] at this
      exact add_right_cancel this
  have hρσ : σM ≫ CommRingCat.ofHom ρ = 𝟙 _ := by
    haveI : IsLocalHom (σM ≫ CommRingCat.ofHom ρ).hom :=
      (inferInstance : IsLocalHom (ρ.comp σM.hom))
    haveI : IsLocalHom (CommRingCat.Hom.hom (𝟙 ((MM c).presheaf.stalk y))) :=
      (inferInstance : IsLocalHom (RingHom.id _))
    refine localHom_eq_of_spec_eq' y _ _ ?_
    rw [Spec.map_comp, Category.assoc, hσM, hspec, Spec.map_id]
    exact (Category.id_comp _).symm
  refine ⟨RingEquiv.ofRingHom ρ σM.hom (congrArg CommRingCat.Hom.hom hρσ) hτid, ?_⟩
  exact hρ

/-- The point data of the canonical morphism `Spec 𝒪_{M,y} → M`. -/
private lemma exists_ptData_stalk (y : MM c) (hy : pB c y = b) :
    ∃ d : PtData c b hb ((MM c).presheaf.stalk y), mkMM c b hb d = (MM c).fromSpecStalk y ∧
      d.β = ((B.presheaf.stalkCongr (.of_eq hy)).inv ≫ (pB c).stalkMap y).hom := by
  have hβ : (MM c).fromSpecStalk y ≫ pB c = Spec.map (CommRingCat.ofHom
      ((B.presheaf.stalkCongr (.of_eq hy)).inv ≫ (pB c).stalkMap y).hom) ≫
        B.fromSpecStalk b := by
    rw [CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc]
    have h1 : Spec.map ((B.presheaf.stalkCongr (.of_eq hy)).inv) ≫ B.fromSpecStalk b =
        B.fromSpecStalk (pB c y) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (Inseparable.of_eq hy).specializes
    rw [h1, Scheme.SpecMap_stalkMap_fromSpecStalk]
  obtain ⟨d, hdβ, hd⟩ := exists_ptData_of_hom c b hb (T := ((MM c).presheaf.stalk y))
    ((MM c).fromSpecStalk y) _ hβ
  exact ⟨d, hd, hdβ⟩

end Yoneda

section Maximal

variable (c : SharpChartOverBase sB DB f DW w)

private lemma germU_mem_maximalIdeal (i : Fin c.r) :
    germU c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem i ∈
      maximalIdeal (B.presheaf.stalk (f.base w)) := by
  have h := c.not_mem_basicOpen_u i
  rw [Scheme.mem_basicOpen B (c.u i) (f.base w) c.isBaseChart.mem] at h
  exact (IsLocalRing.mem_maximalIdeal _).mpr h

private lemma modelIdeal_isMaximal :
    (modelIdeal c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem).IsMaximal := by
  classical
  set c' := c.toToroidalChartOverBase
  set hb := c.isBaseChart.mem
  set R := B.presheaf.stalk (f.base w)
  have hsharp : ∀ q : c.Q, IsAddUnit q → q = 0 := fun q hq => hq.eq_zero
  let χ₀ : Multiplicative c.Q →* IsLocalRing.ResidueField R :=
    { toFun := fun q => if q.toAdd = 0 then 1 else 0
      map_one' := by simp
      map_mul' := fun q q' => by
        by_cases h : q.toAdd + q'.toAdd = 0
        · have h1 : q.toAdd = 0 := hsharp _ (IsAddUnit.of_add_eq_zero _ h)
          have h2 : q'.toAdd = 0 := hsharp _ (IsAddUnit.of_add_eq_zero _ (by rwa [add_comm] at h))
          simp [h1, h2]
        · by_cases h1 : q.toAdd = 0
          · have h2 : q'.toAdd ≠ 0 := fun h2 => h (by rw [h1, h2, add_zero])
            simp [h1, h2]
          · simp [h1] }
  let π0 : AddMonoidAlgebra R c.Q →+* IsLocalRing.ResidueField R :=
    AddMonoidAlgebra.liftNCRingHom (IsLocalRing.residue R) χ₀ (fun _ _ => Commute.all _ _)
  have hπ0 : ∀ (q : c.Q) (x : R), π0 (AddMonoidAlgebra.single q x) =
      IsLocalRing.residue R x * (if q = 0 then 1 else 0) := by
    intro q x
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    rfl
  have hrel : relIdeal c' (f.base w) hb ≤ RingHom.ker π0 := by
    rw [relIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub]
    have hθ : c.θ (Finsupp.single ⟨i⟩ 1) ≠ 0 := fun h0 =>
      c.not_isAddUnit ⟨i⟩ (by rw [h0]; exact isAddUnit_zero)
    have e1 : π0 (AddMonoidAlgebra.of' R c.Q (c.θ (Finsupp.single ⟨i⟩ 1))) = 0 := by
      rw [AddMonoidAlgebra.of'_apply, hπ0]
      simp [hθ]
    have e2 : π0 (algebraMap R (AddMonoidAlgebra R c.Q) (germU c' (f.base w) hb i)) = 0 := by
      have : algebraMap R (AddMonoidAlgebra R c.Q) (germU c' (f.base w) hb i) =
          AddMonoidAlgebra.single 0 (germU c' (f.base w) hb i) := by
        simp [AddMonoidAlgebra.coe_algebraMap]
      rw [this, hπ0, (IsLocalRing.residue_eq_zero_iff _).mpr (germU_mem_maximalIdeal c i)]
      simp
    rw [e1, e2, sub_zero]
  let π : modelRing c' (f.base w) hb →+* IsLocalRing.ResidueField R :=
    Ideal.Quotient.lift _ π0 (fun _ hx => hrel hx)
  have hπmk : ∀ g, π (Ideal.Quotient.mk _ g) = π0 g := fun g => rfl
  have hπalg : ∀ r : R, π (algebraMap R (modelRing c' (f.base w) hb) r) =
      IsLocalRing.residue R r := by
    intro r
    change π (Ideal.Quotient.mk _ (algebraMap R (AddMonoidAlgebra R c.Q) r)) = _
    rw [hπmk]
    have : algebraMap R (AddMonoidAlgebra R c.Q) r = AddMonoidAlgebra.single 0 r := by
      simp [AddMonoidAlgebra.coe_algebraMap]
    rw [this, hπ0]
    simp
  have hmk_alg : ∀ r : R, Ideal.Quotient.mk (relIdeal c' (f.base w) hb)
      (algebraMap R (AddMonoidAlgebra R c.Q) r) =
      algebraMap R (modelRing c' (f.base w) hb) r := fun r => rfl
  have hker_le : modelIdeal c' (f.base w) hb ≤ RingHom.ker π := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, RingHom.mem_ker, hπalg]
      exact (IsLocalRing.residue_eq_zero_iff _).mpr hr
    · rw [Ideal.span_le]
      rintro _ ⟨q, hq, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, hπmk, AddMonoidAlgebra.of'_apply, hπ0]
      have hq' : q ≠ 0 := hq
      simp [hq']
  have hker : RingHom.ker π = modelIdeal c' (f.base w) hb := by
    apply le_antisymm
    · intro x hx
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
      have claim : ∀ g : AddMonoidAlgebra R c.Q, ∃ r : R,
          Ideal.Quotient.mk (relIdeal c' (f.base w) hb) g -
            algebraMap R (modelRing c' (f.base w) hb) r ∈ modelIdeal c' (f.base w) hb := by
        intro g
        refine AddMonoidAlgebra.induction_on (motive := fun g => ∃ r : R,
          Ideal.Quotient.mk (relIdeal c' (f.base w) hb) g -
            algebraMap R (modelRing c' (f.base w) hb) r ∈ modelIdeal c' (f.base w) hb) g ?_ ?_ ?_
        · intro m
          by_cases hm : m = 0
          · subst hm
            refine ⟨1, ?_⟩
            rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd, ← AddMonoidAlgebra.one_def,
              map_one, map_one, sub_self]
            exact zero_mem _
          · refine ⟨0, ?_⟩
            rw [map_zero, sub_zero, AddMonoidAlgebra.of_apply, toAdd_ofAdd]
            exact Ideal.mem_sup_right (Ideal.subset_span ⟨m, hm, rfl⟩)
        · rintro x y ⟨r, hr⟩ ⟨s, hs⟩
          refine ⟨r + s, ?_⟩
          have := add_mem hr hs
          rw [map_add, map_add]
          convert this using 1
          ring
        · rintro r x ⟨s, hs⟩
          refine ⟨r * s, ?_⟩
          have := Ideal.mul_mem_left (modelIdeal c' (f.base w) hb)
            (algebraMap R (modelRing c' (f.base w) hb) r) hs
          rw [Algebra.smul_def, map_mul, map_mul, hmk_alg]
          convert this using 1
          ring
      obtain ⟨r, hr⟩ := claim g
      have hπr : π (algebraMap R (modelRing c' (f.base w) hb) r) = 0 := by
        have h1 : π (Ideal.Quotient.mk (relIdeal c' (f.base w) hb) g -
            algebraMap R (modelRing c' (f.base w) hb) r) = 0 := by
          have : modelIdeal c' (f.base w) hb ≤ RingHom.ker π := hker_le
          exact this hr
        rw [map_sub, sub_eq_zero] at h1
        rw [← h1]
        exact hx
      rw [hπalg, IsLocalRing.residue_eq_zero_iff] at hπr
      have hr' : algebraMap R (modelRing c' (f.base w) hb) r ∈ modelIdeal c' (f.base w) hb :=
        Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hπr)
      have := add_mem hr hr'
      simpa using this
    · exact hker_le
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective π (fun z => by
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective z
    exact ⟨algebraMap R _ r, hπalg r⟩)

end Maximal

section Main

private lemma appTop_fromSpecStalk_apply (X : Scheme.{u}) (x : X) (s : Γ(X, ⊤)) :
    (X.fromSpecStalk x).appTop s =
      (Scheme.ΓSpecIso (X.presheaf.stalk x)).inv (X.presheaf.germ ⊤ x trivial s) := by
  rw [Scheme.fromSpecStalk_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply]
  have : ∀ (t : Γ(Spec (X.presheaf.stalk x), ⊤)),
      (Spec (X.presheaf.stalk x)).presheaf.map (homOfLE (le_refl ⊤)).op t = t := by
    intro t
    have h : homOfLE (le_refl (⊤ : (Spec (X.presheaf.stalk x)).Opens)) = 𝟙 _ := rfl
    simp [h]
  exact this _

private lemma stalkMap_comp_congr_inv {X Y Z : Scheme.{u}} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z)
    (h : X ⟶ Z) (hh : g₁ ≫ g₂ = h) (x : X) (b : Z) (h1 : g₂ (g₁ x) = b) (h2 : h x = b) :
    (Z.presheaf.stalkCongr (Inseparable.of_eq h1)).inv ≫ g₂.stalkMap (g₁ x) ≫ g₁.stalkMap x =
      (Z.presheaf.stalkCongr (Inseparable.of_eq h2)).inv ≫ h.stalkMap x := by
  subst hh
  exact congrArg (fun F => (Z.presheaf.stalkCongr (Inseparable.of_eq h1)).inv ≫ F)
    (Scheme.Hom.stalkMap_comp g₁ g₂ x).symm

private lemma isIso_residueFieldMap_congr {X Y : Scheme.{u}} {g₁ g₂ : X ⟶ Y} (h : g₁ = g₂)
    (x : X) : IsIso (g₁.residueFieldMap x) ↔ IsIso (g₂.residueFieldMap x) := by
  subst h; rfl

variable (c : SharpChartOverBase sB DB f DW w)

private lemma ptData_ξ_eq {b : B} {hb : b ∈ c.V} (y : MM c.toToroidalChartOverBase)
    (d : PtData c.toToroidalChartOverBase b hb ((MM c.toToroidalChartOverBase).presheaf.stalk y))
    (hd : mkMM c.toToroidalChartOverBase b hb d =
      (MM c.toToroidalChartOverBase).fromSpecStalk y) (j : Fin c.m) :
    d.ξ j = (MM c.toToroidalChartOverBase).presheaf.germ ⊤ y trivial
      (AffineSpace.coord (SS c.toToroidalChartOverBase) ⟨j⟩) := by
  have h1 := mkMM_coord c.toToroidalChartOverBase b hb d ⟨j⟩
  rw [hd, appTop_fromSpecStalk_apply] at h1
  exact ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
    ((MM c.toToroidalChartOverBase).presheaf.stalk y)).inv).1 h1).symm

private lemma ptData_κ_eq {b : B} {hb : b ∈ c.V} (y : MM c.toToroidalChartOverBase)
    (d : PtData c.toToroidalChartOverBase b hb ((MM c.toToroidalChartOverBase).presheaf.stalk y))
    (hd : mkMM c.toToroidalChartOverBase b hb d =
      (MM c.toToroidalChartOverBase).fromSpecStalk y) (q : c.Q) :
    d.κ (AddMonoidAlgebra.of' k c.Q q) = (MM c.toToroidalChartOverBase).presheaf.germ ⊤ y trivial
      ((prQ c.toToroidalChartOverBase).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) := by
  have h1 := appTop_Spec_map_inv (CommRingCat.ofHom d.κ) (AddMonoidAlgebra.of' k c.Q q)
  have h2 := mkMM_prQ c.toToroidalChartOverBase b hb d
  rw [← h2, hd, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    appTop_fromSpecStalk_apply] at h1
  have h3 : (Scheme.ΓSpecIso ((MM c.toToroidalChartOverBase).presheaf.stalk y)).inv
      (d.κ (AddMonoidAlgebra.of' k c.Q q)) =
      (Scheme.ΓSpecIso ((MM c.toToroidalChartOverBase).presheaf.stalk y)).inv
        ((MM c.toToroidalChartOverBase).presheaf.germ ⊤ y trivial
          ((prQ c.toToroidalChartOverBase).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
              (AddMonoidAlgebra.of' k c.Q q)))) := h1.symm
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
    ((MM c.toToroidalChartOverBase).presheaf.stalk y)).inv).1 h3

private lemma sigma_compat (hy : pB c.toToroidalChartOverBase (c.ψ c.x) = f.base w) :
    (B.presheaf.stalkCongr (x := pB c.toToroidalChartOverBase (c.ψ c.x)) (y := f.base w)
      (Inseparable.of_eq hy)).inv ≫ (pB c.toToroidalChartOverBase).stalkMap (c.ψ c.x) ≫
        c.ψ.stalkMap c.x =
      (B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫ (c.φ ≫ f).stalkMap c.x := by
  have hpB : c.ψ ≫ pB c.toToroidalChartOverBase = c.φ ≫ f := c.pr_comp_ψ
  have h2 : (c.φ ≫ f) c.x = f.base w := by
    show f.base (c.φ.base c.x) = f.base w
    rw [c.φ_x]
  exact stalkMap_comp_congr_inv c.ψ (pB c.toToroidalChartOverBase) (c.φ ≫ f) hpB c.x
    (f.base w) hy h2

private lemma beta_sm (hy : pB c.toToroidalChartOverBase (c.ψ c.x) = f.base w)
    {hb : f.base w ∈ c.V}
    (d : PtData c.toToroidalChartOverBase (f.base w) hb
      ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x)))
    (hdβ : d.β = ((B.presheaf.stalkCongr (.of_eq hy)).inv ≫
      (pB c.toToroidalChartOverBase).stalkMap (c.ψ c.x)).hom)
    (x' : B.presheaf.stalk (f.base w)) :
    (c.ψ.stalkMap c.x).hom (d.β x') = ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
      (c.φ ≫ f).stalkMap c.x).hom x' := by
  rw [← sigma_compat c hy, hdβ]
  rfl

private lemma xi_sm {b : B} {hb : b ∈ c.V}
    (d : PtData c.toToroidalChartOverBase b hb
      ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x)))
    (hd : mkMM c.toToroidalChartOverBase b hb d =
      (MM c.toToroidalChartOverBase).fromSpecStalk (c.ψ c.x)) (j : Fin c.m) :
    (c.ψ.stalkMap c.x).hom (d.ξ j) =
      c.U.presheaf.germ ⊤ c.x trivial (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) := by
  rw [ptData_ξ_eq c (c.ψ c.x) d hd j]
  exact Scheme.Hom.germ_stalkMap_apply c.ψ ⊤ c.x trivial _

private lemma kappa_sm {b : B} {hb : b ∈ c.V}
    (d : PtData c.toToroidalChartOverBase b hb
      ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x)))
    (hd : mkMM c.toToroidalChartOverBase b hb d =
      (MM c.toToroidalChartOverBase).fromSpecStalk (c.ψ c.x)) (q : c.Q) :
    (c.ψ.stalkMap c.x).hom (d.κ (AddMonoidAlgebra.of' k c.Q q)) =
      c.U.presheaf.germ ⊤ c.x trivial ((c.ψ ≫ prQ c.toToroidalChartOverBase).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) := by
  rw [ptData_κ_eq c (c.ψ c.x) d hd q]
  exact Scheme.Hom.germ_stalkMap_apply c.ψ ⊤ c.x trivial _

private lemma isLocalHom_ptData_β (hy : pB c.toToroidalChartOverBase (c.ψ c.x) = f.base w)
    {hb : f.base w ∈ c.V}
    (d : PtData c.toToroidalChartOverBase (f.base w) hb
      ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x)))
    (hdβ : d.β = ((B.presheaf.stalkCongr (.of_eq hy)).inv ≫
      (pB c.toToroidalChartOverBase).stalkMap (c.ψ c.x)).hom) : IsLocalHom d.β := by
  have key : IsLocalHom ((B.presheaf.stalkCongr (.of_eq hy)).inv ≫
      (pB c.toToroidalChartOverBase).stalkMap (c.ψ c.x)).hom := by
    show IsLocalHom (((pB c.toToroidalChartOverBase).stalkMap (c.ψ c.x)).hom.comp
      (B.presheaf.stalkCongr (.of_eq hy)).inv.hom)
    infer_instance
  exact Eq.mpr (congrArg IsLocalHom hdβ) key

private lemma ht_aux (hy : pB c.toToroidalChartOverBase (c.ψ c.x) = f.base w)
    (a : Fin c.m → B.presheaf.stalk (f.base w))
    (ha : ∀ j, c.U.presheaf.germ ⊤ c.x trivial (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) -
        ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom (a j) ∈ maximalIdeal (c.U.presheaf.stalk c.x))
    {hb : f.base w ∈ c.V}
    (d : PtData c.toToroidalChartOverBase (f.base w) hb
      ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x)))
    (hd : mkMM c.toToroidalChartOverBase (f.base w) hb d =
      (MM c.toToroidalChartOverBase).fromSpecStalk (c.ψ c.x))
    (hdβ : d.β = ((B.presheaf.stalkCongr (.of_eq hy)).inv ≫
      (pB c.toToroidalChartOverBase).stalkMap (c.ψ c.x)).hom) (j : Fin c.m) :
    d.ξ j - d.β (a j) ∈ maximalIdeal ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x)) := by
  by_contra hnot
  have hunit := IsLocalRing.notMem_maximalIdeal.mp hnot
  have h1 := hunit.map (c.ψ.stalkMap c.x).hom
  rw [map_sub, xi_sm c d hd j, beta_sm c hy d hdβ] at h1
  exact (IsLocalRing.mem_maximalIdeal _).mp (ha j) h1

private lemma hχ_aux {b : B} {hb : b ∈ c.V}
    (d : PtData c.toToroidalChartOverBase b hb
      ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x)))
    (hd : mkMM c.toToroidalChartOverBase b hb d =
      (MM c.toToroidalChartOverBase).fromSpecStalk (c.ψ c.x)) (q : c.Q) (hq : q ≠ 0) :
    d.κ (AddMonoidAlgebra.of' k c.Q q) ∈
      maximalIdeal ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x)) := by
  rw [ptData_κ_eq c (c.ψ c.x) d hd q]
  by_contra hh
  have hnu := c.not_mem_basicOpen_monomial q hq
  have key := Scheme.mem_basicOpen (Spec (.of (AddMonoidAlgebra k c.Q))) (U := ⊤)
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
    ((c.ψ ≫ prQ c.toToroidalChartOverBase) c.x) trivial
  refine hnu (key.mpr ?_)
  have this : ((prQ c.toToroidalChartOverBase).stalkMap (c.ψ c.x)).hom
      ((Spec (.of (AddMonoidAlgebra k c.Q))).presheaf.germ ⊤
        ((prQ c.toToroidalChartOverBase) (c.ψ c.x)) trivial
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) =
      (MM c.toToroidalChartOverBase).presheaf.germ ⊤ (c.ψ c.x) trivial
        ((prQ c.toToroidalChartOverBase).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) :=
    Scheme.Hom.germ_stalkMap_apply (prQ c.toToroidalChartOverBase) ⊤ (c.ψ c.x) trivial
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))
  rw [← this] at hh
  exact (inferInstance : IsLocalHom
    ((prQ c.toToroidalChartOverBase).stalkMap (c.ψ c.x)).hom).map_nonunit _
    (IsLocalRing.notMem_maximalIdeal.mp hh)

set_option maxHeartbeats 3200000 in
private theorem geo_main (hκ : IsIso ((c.φ ≫ f).residueFieldMap c.x))
    (a : Fin c.m → B.presheaf.stalk (f.base w))
    (ha : ∀ j, c.U.presheaf.germ ⊤ c.x trivial (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) -
        ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom (a j) ∈ maximalIdeal (c.U.presheaf.stalk c.x)) :
    ∃ lam : MvPolynomial (Fin c.m)
        (modelRing c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem) →+*
          c.U.presheaf.stalk c.x,
      (∀ x : B.presheaf.stalk (f.base w), lam (MvPolynomial.C (algebraMap _ _ x)) =
        ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom x) ∧
      (∀ q : c.Q, lam (MvPolynomial.C (Ideal.Quotient.mk _
          (AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q q))) =
        c.U.presheaf.germ ⊤ c.x trivial ((c.ψ ≫ prQ c.toToroidalChartOverBase).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.of' k c.Q q)))) ∧
      (∀ j, lam (MvPolynomial.X j) =
        c.U.presheaf.germ ⊤ c.x trivial (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) -
        ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom (a j)) ∧
      ∃ e : AdicCompletion (PP c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem)
          (MvPolynomial (Fin c.m)
            (modelRing c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem)) ≃+*
        AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x),
        ∀ g, e (algebraMap _ _ g) = algebraMap _ _ (lam g) := by
  classical
  have hb : f.base w ∈ c.toToroidalChartOverBase.V := c.isBaseChart.mem
  haveI := c.etale_ψ
  have hpB : c.ψ ≫ pB c.toToroidalChartOverBase = c.φ ≫ f := c.pr_comp_ψ
  have hy : pB c.toToroidalChartOverBase (c.ψ c.x) = f.base w := by
    have h1 : pB c.toToroidalChartOverBase (c.ψ c.x) = (c.φ ≫ f) c.x :=
      (Scheme.Hom.comp_apply c.ψ (pB c.toToroidalChartOverBase) c.x).symm.trans
        (congrArg (fun (g : c.U ⟶ B) => g c.x) hpB)
    refine h1.trans ((Scheme.Hom.comp_apply c.φ f c.x).trans ?_)
    show f.base (c.φ.base c.x) = f.base w
    rw [c.φ_x]
  obtain ⟨d, hd, hdβ⟩ := exists_ptData_stalk c.toToroidalChartOverBase (f.base w)
    c.isBaseChart.mem (c.ψ c.x) hy
  haveI hβloc : IsLocalHom d.β := isLocalHom_ptData_β c hy d hdβ
  have hmax := modelIdeal_isMaximal c
  haveI hPmax : (PP c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem).IsMaximal :=
    PP_isMaximal hmax
  haveI hPprime : (PP c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem).IsPrime :=
    hPmax.isPrime
  obtain ⟨e0, he0⟩ := exists_ringEquiv_stalk_MM c.toToroidalChartOverBase (f.base w)
    c.isBaseChart.mem hPmax a (c.ψ c.x) d hd (fun q hq => hχ_aux c d hd q hq)
    (fun j => ht_aux c hy a ha d hd hdβ j)
  letI : Algebra (MvPolynomial (Fin c.m)
      (modelRing c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem))
      ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x)) := (d.lam a).toAlgebra
  haveI : IsLocalization.AtPrime ((MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x))
      (PP c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem) :=
    IsLocalization.isLocalization_of_algEquiv
      (PP c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem).primeCompl
      (AlgEquiv.ofRingEquiv (f := e0) (fun x => RingHom.congr_fun he0 x))
  obtain ⟨eL, heL⟩ := exists_adicCompletion_equiv_of_isLocalization
    (R := MvPolynomial (Fin c.m)
      (modelRing c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem))
    (S := (MM c.toToroidalChartOverBase).presheaf.stalk (c.ψ c.x))
    (PP c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem)
  have hk := surjective_residueMap_of_isIso_comp c.ψ (pB c.toToroidalChartOverBase) c.x
    ((isIso_residueFieldMap_congr hpB c.x).mpr hκ)
  obtain ⟨e2, he2⟩ := exists_adicCompletion_equiv_stalkMap_of_etale c.ψ c.x hk
  refine ⟨(c.ψ.stalkMap c.x).hom.comp (d.lam a), ?_, ?_, ?_, eL.trans e2, ?_⟩
  · intro x'
    rw [RingHom.comp_apply, d.lam_C, d.lamA_algebraMap]
    exact beta_sm c hy d hdβ x'
  · intro q
    rw [RingHom.comp_apply, d.lam_C, d.lamA_chi]
    exact kappa_sm c d hd q
  · intro j
    rw [RingHom.comp_apply, d.lam_X, map_sub, xi_sm c d hd j, beta_sm c hy d hdβ]
  · intro g
    rw [RingEquiv.trans_apply, heL g]
    exact he2 _

end Main

end FormalCompletionGeo

/-- The first isomorphism of completed local rings. -/
private lemma exists_e₁ {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : SharpChartOverBase sB DB f DW w) (hκ : IsIso ((c.φ ≫ f).residueFieldMap c.x)) :
    ∃ e₁ : AdicCompletion (maximalIdeal (W.presheaf.stalk w)) (W.presheaf.stalk w) ≃+*
        AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x),
      ∀ g : W.presheaf.stalk w, e₁ (algebraMap _ _ g) = algebraMap _ _
        (((W.presheaf.stalkCongr (.of_eq c.φ_x)).inv ≫ c.φ.stalkMap c.x).hom g) := by
  haveI := c.etale_φ
  exact exists_adicCompletion_equiv_stalkMap_of_etale_of_eq c.φ c.x w c.φ_x
    (surjective_residueMap_of_isIso_comp c.φ f c.x hκ)

/-- The second isomorphism of completed local rings. -/
private theorem exists_e₂ {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : SharpChartOverBase sB DB f DW w)
    (hκ : IsIso ((c.φ ≫ f).residueFieldMap c.x))
    (a : Fin c.m → B.presheaf.stalk (f.base w))
    (ha : ∀ j, c.U.presheaf.germ ⊤ c.x trivial (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) -
        ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom (a j) ∈ maximalIdeal (c.U.presheaf.stalk c.x)) :
    ∃ e₂ : AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x) ≃+*
        MvPowerSeries (Fin c.m) (AdicCompletion
          (FormalCompletionGeo.modelIdeal c.toToroidalChartOverBase (f.base w)
            c.isBaseChart.mem)
          (FormalCompletionGeo.modelRing c.toToroidalChartOverBase (f.base w)
            c.isBaseChart.mem)),
      (∀ b : B.presheaf.stalk (f.base w), e₂ (algebraMap _ _
          (((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
            (c.φ ≫ f).stalkMap c.x).hom b)) =
        MvPowerSeries.C (algebraMap _ _ (algebraMap (B.presheaf.stalk (f.base w))
          (FormalCompletionGeo.modelRing c.toToroidalChartOverBase (f.base w)
            c.isBaseChart.mem) b))) ∧
      (∀ q : c.Q, e₂ (algebraMap _ _ (c.U.presheaf.germ ⊤ c.x trivial
          ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
              (AddMonoidAlgebra.of' k c.Q q))))) =
        MvPowerSeries.C (algebraMap _ _ (Ideal.Quotient.mk (FormalCompletionGeo.relIdeal
          c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem)
          (AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q q)))) ∧
      (∀ j, e₂ (algebraMap _ _ (c.U.presheaf.germ ⊤ c.x trivial
          (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) -
        ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom (a j))) = MvPowerSeries.X j) := by
  obtain ⟨lam, hO, hQ, hX, e, he⟩ := FormalCompletionGeo.geo_main c hκ a ha
  obtain ⟨eΨ, hΨC, hΨX⟩ := FormalCompletionAux.exists_ringEquiv_idealP
    (FormalCompletionGeo.modelIdeal c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem)
    (Fin c.m)
  refine ⟨e.symm.trans eΨ, fun b' => ?_, fun q => ?_, fun j => ?_⟩
  · have key : (e.symm.trans eΨ) (algebraMap _ _ (lam (MvPolynomial.C
        (algebraMap (B.presheaf.stalk (f.base w)) (FormalCompletionGeo.modelRing
          c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem) b')))) =
        MvPowerSeries.C (algebraMap _ _ (algebraMap (B.presheaf.stalk (f.base w))
          (FormalCompletionGeo.modelRing c.toToroidalChartOverBase (f.base w)
            c.isBaseChart.mem) b')) := by
      rw [← he, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
      exact hΨC _
    rw [hO b'] at key
    exact key
  · have key : (e.symm.trans eΨ) (algebraMap _ _ (lam (MvPolynomial.C
        (Ideal.Quotient.mk (FormalCompletionGeo.relIdeal c.toToroidalChartOverBase (f.base w)
          c.isBaseChart.mem) (AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q q))))) =
        MvPowerSeries.C (algebraMap _ _ (Ideal.Quotient.mk (FormalCompletionGeo.relIdeal
          c.toToroidalChartOverBase (f.base w) c.isBaseChart.mem)
          (AddMonoidAlgebra.of' (B.presheaf.stalk (f.base w)) c.Q q))) := by
      rw [← he, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
      exact hΨC _
    rw [hQ q] at key
    exact key
  · have key : (e.symm.trans eΨ) (algebraMap _ _ (lam (MvPolynomial.X j))) =
        MvPowerSeries.X j := by
      rw [← he, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
      exact hΨX j
    rw [hX j] at key
    exact key

/-- **Completed local ring at a point with trivial residue extension.** Let `c` be a sharp chart at
`w` with point `x̃` such that `κ(x̃) = κ(b)`, `b = f(w)`, let `A` be its graded local model with
ideal `𝔫 = 𝔪_b A + (χ^q : q ≠ 0)`, and let `a_j ∈ 𝒪_{B,b}` be such that
`t_j = ψ^* z_j - a_j` vanishes at `x̃`. Then there are ring isomorphisms
`𝒪̂_{W,w} ≅ 𝒪̂_{U,x̃} ≅ Â[[t_1, …, t_m]]`, the first extending the stalk map of `φ`, the second
sending the pullbacks of `χ^q`, the pullbacks of elements of `𝒪_{B,b}` and `t_j` to `χ^q`,
those elements, and the variable `t_j`. -/
@[mmp "lem_tzn1_or_formal_completion"]
public theorem SharpChartOverBase.exists_adicCompletion_ringEquiv_mvPowerSeries {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : SharpChartOverBase sB DB f DW w)
    (hκ : IsIso ((c.φ ≫ f).residueFieldMap c.x))
    (a : Fin c.m → B.presheaf.stalk (f.base w))
    (ha : ∀ j, c.U.presheaf.germ ⊤ c.x trivial (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) -
        ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom (a j) ∈ maximalIdeal (c.U.presheaf.stalk c.x)) :
    let 𝒪 := B.presheaf.stalk (f.base w)
    let I : Ideal (AddMonoidAlgebra 𝒪 c.Q) := Ideal.span (Set.range fun i : Fin c.r ↦
      AddMonoidAlgebra.of' 𝒪 c.Q (c.θ (Finsupp.single ⟨i⟩ 1)) -
        algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q)
          (B.presheaf.germ c.V (f.base w) c.isBaseChart.mem (c.u i)))
    let 𝔫 : Ideal (AddMonoidAlgebra 𝒪 c.Q ⧸ I) := Ideal.map (algebraMap 𝒪 _) (maximalIdeal 𝒪) ⊔
      Ideal.span ((fun q ↦ Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q)) '' {q | q ≠ 0})
    ∃ (e₁ : AdicCompletion (maximalIdeal (W.presheaf.stalk w)) (W.presheaf.stalk w) ≃+*
        AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x))
      (e₂ : AdicCompletion (maximalIdeal (c.U.presheaf.stalk c.x)) (c.U.presheaf.stalk c.x) ≃+*
        MvPowerSeries (Fin c.m) (AdicCompletion 𝔫 (AddMonoidAlgebra 𝒪 c.Q ⧸ I))),
      (∀ g : W.presheaf.stalk w, e₁ (algebraMap _ _ g) = algebraMap _ _
        (((W.presheaf.stalkCongr (.of_eq c.φ_x)).inv ≫ c.φ.stalkMap c.x).hom g)) ∧
      (∀ b : 𝒪, e₂ (algebraMap _ _ (((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom b)) =
        MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
          (algebraMap 𝒪 (AddMonoidAlgebra 𝒪 c.Q ⧸ I) b))) ∧
      (∀ q : c.Q, e₂ (algebraMap _ _ (c.U.presheaf.germ ⊤ c.x trivial
          ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
            (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
              (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
                fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
                CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                  Γ(c.V.toScheme, ⊤)))
            (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
            ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
              (AddMonoidAlgebra.of' k c.Q q))))) =
        MvPowerSeries.C (algebraMap _ (AdicCompletion 𝔫 _)
          (Ideal.Quotient.mk I (AddMonoidAlgebra.of' 𝒪 c.Q q)))) ∧
      (∀ j, e₂ (algebraMap _ _ (c.U.presheaf.germ ⊤ c.x trivial
          (c.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) -
        ((B.presheaf.stalkCongr (.of_eq (by simp [c.φ_x]))).inv ≫
          (c.φ ≫ f).stalkMap c.x).hom (a j))) = MvPowerSeries.X j) :=
  (exists_e₁ c hκ).elim fun e₁ he₁ => (exists_e₂ c hκ a ha).elim fun e₂ h =>
    ⟨e₁, e₂, he₁, h.1, h.2.1, h.2.2⟩

end MMP
