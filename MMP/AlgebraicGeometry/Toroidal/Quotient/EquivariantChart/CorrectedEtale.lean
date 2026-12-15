module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.HenselizationAction
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCoordinateRing
public import MMP.AlgebraicGeometry.Morphisms.Etale.CompletedLocalRingIsoAux
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.HenselizationAction
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.HenselizationMonomialNeZero

/-!
# The corrected chart map is étale at the fixed point

Let a group `k`-scheme `G` (in Abramovich–Karu, a finite subgroup `H` of the torus) act on a
`B`-scheme `(S, D_S, f)`, toroidally at a `k`-point `w` (`IsToroidalActionAt`), and let
`(S̃, ξ, w̃, V, u, Q, θ, m, ψ₀)` be an equivariant chart neighbourhood of `w`
(`EquivariantChartNeighborhood`), with model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Write `ρ_h` for the
pullback along `x ↦ h · x` on `𝒪(S̃)`, `χ^q = ψ₀^* χ^q` and `z_j = ψ₀^* z_j`, `F` for the face of
the image of `ψ₀(w̃)` in `𝔸_Q`, `R` for a henselization of `𝒪_{S̃,w̃}` with maximal ideal `𝔪_R`,
`𝔞` for the sum of the branches of `ξ⁻¹(D_S)` at `w̃` and `K̄` for the image of `𝔞` in
`E = 𝔪_R / 𝔪_R²`.

Let `υ(q)` (`q ∈ Q`) be functions on `S̃` with `υ(q)(w̃) = 1`, and `[υ(q) - 1] ∈ K̄` for `q ∈ F`,
and let `ψ : S̃ → M` be a morphism with `pr_V ∘ ψ = f ∘ ξ`, `ψ^* χ^q = υ(q) χ^q` and
`ψ^* z_j = |H|⁻¹ ∑_{h ∈ H} ρ_h(z_j)`. Then `ψ` is étale at `w̃`.

The proof compares `ψ` with `ψ₀` on completed local rings: `ψ(w̃) = ψ₀(w̃)`, and the cotangent
map of `β = (ψ̂₀^*)⁻¹ ∘ ψ̂^*` is `id + ν` with `ν(E) ⊆ K̄ ⊆ K'` and `ν(K') = 0`, so `ν² = 0` and
`β` is an automorphism.

## Main results

* `EquivariantChartNeighborhood.exists_mem_etale_of_monomial_eq_mul`: the corrected map `ψ` is
  étale on a neighbourhood of `w̃`.

## Implementation notes

* The conventions are those of `EquivariantChartNeighborhood.henselization_action` and
  `EquivariantChartNeighborhood.exists_equivariant_map_model`. Points of `G` are `k`-points `h`,
  acting on `S̃` by `lift (toUnit _ ≫ h) (𝟙 _) ≫ ModObj.smul`, and `ρ_h` is `appTop` of this
  morphism. The point `w̃` is `w'(∗)`. The number `|H|` is the number of `k`-points of `G` and the
  sum over `H` is a `finsum` over them; the constant `|H|⁻¹` is pulled back from `Spec k`.
* A function `g` on `S̃` takes the value `1` at `w̃` when `w̃^* g = 1`. For `x` vanishing at `w̃`,
  `[x] ∈ K̄` exactly when `ι x ∈ 𝔞 ⊔ 𝔪_R²`, with `ι : 𝒪(S̃) → R` the canonical map, as in
  `EquivariantChartNeighborhood.henselization_action`.
* "`ψ` is étale at `w̃`" is the existence of an open `U ∋ w̃` with `U.ι ≫ ψ` étale, as in
  `IsToroidalActionAt.exists_equivariant_chart`.
* Abramovich–Karu take `υ` to be a homomorphism `Qᵍᵖ → 𝒪(S̃)ˣ` and ask `[υ(b) - 1] ∈ K̄` for
  `b ∈ Fᵍᵖ`. Only the values `υ(q)`, `q ∈ Q`, enter, and neither multiplicativity nor
  invertibility is used, so here `υ` is any function `Q → 𝒪(S̃)` and the condition is asked for
  `q ∈ F`.
* The group of Abramovich–Karu is a finite subgroup of the torus over an algebraically closed
  field of characteristic zero. The statement is made for any group `k`-scheme `G` over any field
  `k` whose number of `k`-points is finite and invertible in `k`, which is what the averaging
  uses. Log smoothness of `(S, D_S, f)` is not assumed: the chart provides everything used.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry IsLocalRing

universe u

namespace MMP

/-! ### Algebra: perturbing a formally étale local map -/

private theorem injective_of_surjective_ringHom {C : Type*} [CommRing C] [IsNoetherianRing C]
    (σ : C →+* C) (hs : Function.Surjective σ) : Function.Injective σ := by
  let K : ℕ →o Ideal C := ⟨fun n => RingHom.ker (σ ^ n), fun i j hij x hx => by
    have hx' : (σ ^ i) x = 0 := hx
    show (σ ^ j) x = 0
    rw [show j = (j - i) + i by omega, pow_add, RingHom.mul_def, RingHom.comp_apply, hx',
      map_zero]⟩
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian (R := C) (M := C)).mpr inferInstance K
  have hsurj : ∀ n : ℕ, Function.Surjective (σ ^ n) := by
    intro n
    induction n with
    | zero => exact Function.surjective_id
    | succ n ih =>
      rw [pow_succ', RingHom.mul_def, RingHom.coe_comp]
      exact hs.comp ih
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := hsurj N x
  have hy : y ∈ K (N + 1) := by
    show (σ ^ (N + 1)) y = 0
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply]
    exact hx
  rw [← hN (N + 1) (by omega)] at hy
  exact hy

private theorem exists_ringEquiv_adicCompletion_of_bijective_levels {A B : Type*} [CommRing A]
    [CommRing B] (I : Ideal A) (J : Ideal B) (φ : A →+* B) (hle : ∀ n, I ^ n ≤ (J ^ n).comap φ)
    (hbij : ∀ n, Function.Bijective (Ideal.quotientMap (J ^ n) φ (hle n))) :
    ∃ e : AdicCompletion I A ≃+* AdicCompletion J B,
      ∀ r : A, e (algebraMap A (AdicCompletion I A) r) =
        algebraMap B (AdicCompletion J B) (φ r) := by
  let Φ : ∀ n, A ⧸ I ^ n →+* B ⧸ J ^ n := fun n => Ideal.quotientMap (J ^ n) φ (hle n)
  let E : ∀ n, A ⧸ I ^ n ≃+* B ⧸ J ^ n := fun n => RingEquiv.ofBijective (Φ n) (hbij n)
  have hΦfac : ∀ {m n : ℕ} (h : m ≤ n) (x : A ⧸ I ^ n),
      Ideal.Quotient.factorPow J h (Φ n x) = Φ m (Ideal.Quotient.factorPow I h x) := by
    intro m n h x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hEfac : ∀ {m n : ℕ} (h : m ≤ n) (y : B ⧸ J ^ n),
      Ideal.Quotient.factorPow I h ((E n).symm y) =
        (E m).symm (Ideal.Quotient.factorPow J h y) := by
    intro m n h y
    apply (E m).injective
    rw [RingEquiv.apply_symm_apply]
    have := hΦfac h ((E n).symm y)
    have e1 : Φ n ((E n).symm y) = y := (E n).apply_symm_apply y
    rw [e1] at this
    exact this.symm
  let F : AdicCompletion I A →+* AdicCompletion J B :=
    AdicCompletion.liftRingHom J
      (fun n => (Φ n).comp (AdicCompletion.evalₐ I n).toRingHom)
      (fun {m n} h => by
        refine RingHom.ext fun x => ?_
        show Ideal.Quotient.factorPow J h (Φ n (AdicCompletion.evalₐ I n x)) =
          Φ m (AdicCompletion.evalₐ I m x)
        rw [hΦfac, Helpers_lem_tzn1_qt_etale_completions.factorPow_evalₐ])
  let G : AdicCompletion J B →+* AdicCompletion I A :=
    AdicCompletion.liftRingHom I
      (fun n => ((E n).symm : B ⧸ J ^ n →+* A ⧸ I ^ n).comp
        (AdicCompletion.evalₐ J n).toRingHom)
      (fun {m n} h => by
        refine RingHom.ext fun x => ?_
        show Ideal.Quotient.factorPow I h ((E n).symm (AdicCompletion.evalₐ J n x)) =
          (E m).symm (AdicCompletion.evalₐ J m x)
        rw [hEfac, Helpers_lem_tzn1_qt_etale_completions.factorPow_evalₐ])
  have hF : ∀ n x, AdicCompletion.evalₐ J n (F x) = Φ n (AdicCompletion.evalₐ I n x) :=
    fun n x => AdicCompletion.evalₐ_liftRingHom _ _ _ n x
  have hG : ∀ n y, AdicCompletion.evalₐ I n (G y) = (E n).symm (AdicCompletion.evalₐ J n y) :=
    fun n y => AdicCompletion.evalₐ_liftRingHom _ _ _ n y
  refine ⟨RingEquiv.ofBijective F ⟨fun x y hxy => ?_, fun y => ⟨G y, ?_⟩⟩, fun r => ?_⟩
  · refine Helpers_lem_tzn1_qt_etale_completions.adicCompletion_ext_evalₐ fun n => ?_
    have := congr(AdicCompletion.evalₐ J n $hxy)
    rw [hF, hF] at this
    exact (hbij n).1 this
  · refine Helpers_lem_tzn1_qt_etale_completions.adicCompletion_ext_evalₐ fun n => ?_
    rw [hF, hG]
    exact (E n).apply_symm_apply _
  · refine Helpers_lem_tzn1_qt_etale_completions.adicCompletion_ext_evalₐ fun n => ?_
    change AdicCompletion.evalₐ J n (F _) = _
    rw [hF, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
      AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
    rfl

private theorem exists_sub_mem_pow_of_map_eq {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B)
    (hmap : (maximalIdeal A).map φ = maximalIdeal B)
    (hres : ∀ b : B, ∃ a : A, b - φ a ∈ maximalIdeal B) :
    ∀ n : ℕ, ∀ b : B, ∃ a : A, b - φ a ∈ maximalIdeal B ^ n := by
  have hpow : ∀ n : ℕ, ∀ p ∈ maximalIdeal A ^ n, φ p ∈ maximalIdeal B ^ n := by
    intro n p hp
    have := Ideal.mem_map_of_mem φ hp
    rwa [Ideal.map_pow, hmap] at this
  have step : ∀ n : ℕ, ∀ c ∈ maximalIdeal B ^ n,
      ∃ p ∈ maximalIdeal A ^ n, c - φ p ∈ maximalIdeal B ^ (n + 1) := by
    intro n c hc
    rw [← hmap, ← Ideal.map_pow] at hc
    have hc' : c ∈ Submodule.span B (φ '' ((maximalIdeal A ^ n : Ideal A) : Set A)) := hc
    clear hc
    induction hc' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      exact ⟨p, hp, by simp⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp, h1⟩ := hx
      obtain ⟨q, hq, h2⟩ := hy
      refine ⟨p + q, add_mem hp hq, ?_⟩
      have : x + y - φ (p + q) = (x - φ p) + (y - φ q) := by rw [map_add]; ring
      rw [this]; exact add_mem h1 h2
    | smul r x _ hx =>
      obtain ⟨p, hp, h1⟩ := hx
      obtain ⟨a, ha⟩ := hres r
      refine ⟨a * p, Ideal.mul_mem_left _ _ hp, ?_⟩
      have : r • x - φ (a * p) = r * (x - φ p) + (r - φ a) * φ p := by
        simp only [smul_eq_mul, map_mul]; ring
      rw [this]
      refine add_mem (Ideal.mul_mem_left _ _ h1) ?_
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha (hpow n p hp)
  intro n
  induction n with
  | zero => intro b; exact ⟨0, by simp⟩
  | succ n ih =>
    intro b
    obtain ⟨a, ha⟩ := ih b
    obtain ⟨p, _, hp⟩ := step n _ ha
    refine ⟨a + p, ?_⟩
    have : b - φ (a + p) = (b - φ a) - φ p := by rw [map_add]; ring
    rw [this]; exact hp

/-- **Perturbing a formally étale local map.** Let `φ₀ : A → B` be a formally étale map of
noetherian local rings, and `φ` another local ring map, essentially of finite type, inducing a
surjection on residue rings and congruent to `φ₀` modulo `𝔪_B`, such that
`φ₀(𝔪_A) ⊆ φ(𝔪_A) B + 𝔪_B²`. Then `φ` is formally étale. -/
private theorem formallyEtale_of_perturb {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    (φ₀ φ : A →+* B) [IsLocalHom φ₀] [IsLocalHom φ]
    (hFE : φ₀.FormallyEtale)
    (hres : ∀ b : B, ∃ a : A, b - φ a ∈ maximalIdeal B)
    (hφ : ∀ a : A, φ a - φ₀ a ∈ maximalIdeal B)
    (hcot : ∀ a ∈ maximalIdeal A, φ₀ a ∈ (maximalIdeal A).map φ ⊔ maximalIdeal B ^ 2)
    (hft : @Algebra.EssFiniteType A B _ _ φ.toAlgebra) : φ.FormallyEtale := by
  have hle₀ : ∀ n, maximalIdeal A ^ n ≤ (maximalIdeal B ^ n).comap φ₀ := fun n => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (map_maximalIdeal_le φ₀) n
  have hle : ∀ n, maximalIdeal A ^ n ≤ (maximalIdeal B ^ n).comap φ := fun n => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono (map_maximalIdeal_le φ) n
  have hres₀ : ∀ b : B, ∃ a : A, b - φ₀ a ∈ maximalIdeal B := fun b => by
    obtain ⟨a, ha⟩ := hres b
    refine ⟨a, ?_⟩
    have : b - φ₀ a = (b - φ a) + (φ a - φ₀ a) := by ring
    rw [this]; exact add_mem ha (hφ a)
  obtain ⟨Ψ, hΨ1, hΨ2⟩ : ∃ Ψ : ∀ n, B ⧸ maximalIdeal B ^ n →+* A ⧸ maximalIdeal A ^ n,
      (∀ n x, Ψ n (Ideal.quotientMap (maximalIdeal B ^ n) φ₀ (hle₀ n) x) = x) ∧
      (∀ n y, Ideal.quotientMap (maximalIdeal B ^ n) φ₀ (hle₀ n) (Ψ n y) = y) := by
    letI := φ₀.toAlgebra
    haveI : Algebra.FormallyEtale A B := hFE
    haveI : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ₀›
    choose ψ hψ using
      Helpers_lem_tzn1_qt_etale_completions.exists_psi (A := A) (B := B) hres₀
    exact ⟨fun n => (ψ n).toRingHom,
      fun n x => Helpers_lem_tzn1_qt_etale_completions.psi_phi (ψ := ψ) n x,
      fun n y => Helpers_lem_tzn1_qt_etale_completions.phi_psi hψ n y⟩
  have h2 : ∀ b : B, ∃ a : A, b - φ₀ a ∈ maximalIdeal B ^ 2 := by
    intro b
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective (Ψ 2 (Ideal.Quotient.mk _ b))
    refine ⟨a', ?_⟩
    have := hΨ2 2 (Ideal.Quotient.mk _ b)
    rw [← ha', Ideal.quotientMap_mk, Ideal.Quotient.eq] at this
    have := neg_mem this
    simpa using this
  have hnk : ∀ a, φ₀ a ∈ maximalIdeal B → a ∈ maximalIdeal A := by
    intro a ha
    rw [← IsLocalRing.maximalIdeal_comap φ₀]
    exact ha
  have hcot' : maximalIdeal B ≤ (maximalIdeal A).map φ ⊔ maximalIdeal B ^ 2 := by
    intro b hb
    obtain ⟨a, ha⟩ := h2 b
    have h1 : φ₀ a ∈ maximalIdeal B := by
      have : φ₀ a = b - (b - φ₀ a) := by ring
      rw [this]; exact sub_mem hb (Ideal.pow_le_self (by norm_num) ha)
    have := hcot a (hnk a h1)
    have hb' : b = φ₀ a + (b - φ₀ a) := by ring
    rw [hb']
    exact add_mem this (Ideal.mem_sup_right ha)
  have hmapEq : (maximalIdeal A).map φ = maximalIdeal B := by
    refine le_antisymm (map_maximalIdeal_le φ) ?_
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (R := B) (M := B)
      (I := maximalIdeal B) (N := (maximalIdeal A).map φ) (N' := maximalIdeal B)
      (IsNoetherian.noetherian _) ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · rw [smul_eq_mul, ← pow_two]
      exact hcot'
  have hsurj := exists_sub_mem_pow_of_map_eq φ hmapEq hres
  have hbij : ∀ n, Function.Bijective (Ideal.quotientMap (maximalIdeal B ^ n) φ (hle n)) := by
    intro n
    have hs : Function.Surjective (Ideal.quotientMap (maximalIdeal B ^ n) φ (hle n)) := by
      intro y
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := hsurj n b
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
      have := neg_mem ha
      simpa using this
    refine ⟨?_, hs⟩
    have hΨs : Function.Surjective (Ψ n) := fun x =>
      ⟨Ideal.quotientMap (maximalIdeal B ^ n) φ₀ (hle₀ n) x, hΨ1 n x⟩
    have := injective_of_surjective_ringHom
      ((Ψ n).comp (Ideal.quotientMap (maximalIdeal B ^ n) φ (hle n))) (hΨs.comp hs)
    exact Function.Injective.of_comp this
  obtain ⟨e, he⟩ := exists_ringEquiv_adicCompletion_of_bijective_levels (maximalIdeal A)
    (maximalIdeal B) φ hle hbij
  letI := φ.toAlgebra
  haveI : Algebra.EssFiniteType A B := hft
  haveI : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  haveI := Helpers_lem_tzn1_qt_etale_completions.formallyEtale_of_ringEquiv_adicCompletion
    (A := A) (B := B) hres e he
  exact (RingHom.formallyEtale_algebraMap).2 this

private theorem map_pow_mem {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] (n : ℕ) {z : A}
    (hz : z ∈ maximalIdeal A ^ n) : φ z ∈ maximalIdeal B ^ n := by
  have := Ideal.mem_map_of_mem φ hz
  rw [Ideal.map_pow] at this
  exact Ideal.pow_right_mono (map_maximalIdeal_le φ) n this

/-! ### Geometry at a `k`-point -/

/-- The ideal of functions on `X` vanishing at `x`. -/
private noncomputable abbrev pointIdeal (X : Scheme.{u}) (x : X) : Ideal Γ(X, ⊤) :=
  (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.Γgerm x).hom

private theorem exists_sub_germ_mem_pow {X : Scheme.{u}} [IsAffine X] (x : X)
    (hx : IsClosed ({x} : Set X)) (n : ℕ) (a : X.presheaf.stalk x) :
    ∃ t : Γ(X, ⊤), a - (X.presheaf.Γgerm x).hom t ∈ maximalIdeal (X.presheaf.stalk x) ^ n := by
  letI : Algebra Γ(X, ⊤) (X.presheaf.stalk x) := (X.presheaf.Γgerm x).hom.toAlgebra
  haveI hloc := isLocalization_Γgerm x
  haveI hmax : ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.IsMaximal :=
    (isAffineOpen_top X).primeIdealOf_isMaximal_of_isClosed ⟨x, trivial⟩ hx
  obtain ⟨z, hz⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow
    ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal (X.presheaf.stalk x) n).surjective
    (Ideal.Quotient.mk _ a)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨t, ?_⟩
  rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk, Ideal.Quotient.eq] at hz
  have h2 : (algebraMap Γ(X, ⊤) (X.presheaf.stalk x)) t = (X.presheaf.Γgerm x).hom t := rfl
  rw [h2] at hz
  have := neg_mem hz
  rwa [neg_sub] at this

/-- The stalk map along `ψ₀`, precomposed with the identification of the stalks at the images of
a point under `ψ` and `ψ₀`, which agree. -/
private theorem germ_transport {X Y : Scheme.{u}} (ψ₀ ψ : X ⟶ Y) (x : X) (hxy : ψ x = ψ₀ x)
    (t : Γ(Y, ⊤)) :
    ((Y.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom ≫ ψ₀.stalkMap x).hom
        (Y.presheaf.germ ⊤ (ψ x) trivial t) =
      X.presheaf.germ ⊤ x trivial (ψ₀.appTop t) := by
  have h1 := Scheme.Hom.germ_stalkMap_apply ψ₀ ⊤ x (by simp) t
  have e : (Y.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom
      (Y.presheaf.germ ⊤ (ψ x) trivial t) = Y.presheaf.germ ⊤ (ψ₀ x) trivial t :=
    TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf (U := ⊤) (y := ψ x) trivial
      (x := ψ₀ x) (Inseparable.of_eq hxy.symm).specializes t
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [e]
  exact h1

/-- A function pulled back from `Spec R` along `G` whose coordinate lies in the prime of the
image point vanishes at the point. -/
private theorem germ_appTop_mem_maximalIdeal {X : Scheme.{u}} {R : CommRingCat.{u}}
    (G : X ⟶ Spec R) (x : X) (r : R) (hr : r ∈ (G x).asIdeal) :
    X.presheaf.germ ⊤ x trivial (G.appTop ((Scheme.ΓSpecIso R).inv r)) ∈
      maximalIdeal (X.presheaf.stalk x) := by
  haveI : (G x).asIdeal.IsPrime := (G x).isPrime
  have h1 := Scheme.Hom.germ_stalkMap_apply G ⊤ x trivial ((Scheme.ΓSpecIso R).inv r)
  have h2 : (Spec R).presheaf.germ ⊤ (G x) trivial ((Scheme.ΓSpecIso R).inv r) ∈
      maximalIdeal ((Spec R).presheaf.stalk (G x)) := by
    have h3 := ConcreteCategory.congr_hom (Spec.germ_stalkMapIso_hom (R := R) (G x))
      ((Scheme.ΓSpecIso R).inv r)
    simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at h3
    have h4 : algebraMap R (Localization.AtPrime (G x).asIdeal) r ∈
        maximalIdeal (Localization.AtPrime (G x).asIdeal) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (G x).asIdeal r).2 hr
    rw [mem_maximalIdeal, mem_nonunits_iff] at h4 ⊢
    intro hu
    apply h4
    have := hu.map (Spec.stalkIso R (G x)).hom.hom
    have h3' : (Spec.stalkIso R (G x)).hom.hom
      ((Spec R).presheaf.germ ⊤ (G x) trivial ((Scheme.ΓSpecIso R).inv r)) =
        algebraMap R (Localization.AtPrime (G x).asIdeal) r := h3
    rwa [h3'] at this
  have := Ideal.mem_map_of_mem (G.stalkMap x).hom h2
  have h5 := map_maximalIdeal_le (G.stalkMap x).hom this
  rw [h1] at h5
  exact h5

/-- Units of the stalk at a `k`-point are detected by the evaluation at the point. -/
private theorem isUnit_germ_iff {k : Type u} [Field k] {U : Scheme.{u}} (p : Spec (.of k) ⟶ U)
    (z : Spec (.of k)) (γ : Γ(U, ⊤)) :
    IsUnit (U.presheaf.germ ⊤ (p z) trivial γ) ↔
      IsUnit ((Spec (.of k)).presheaf.germ ⊤ z trivial (p.appTop γ)) := by
  have h1 := Scheme.Hom.germ_stalkMap_apply p ⊤ z trivial γ
  rw [← isUnit_map_iff (p.stalkMap z).hom, h1]
  exact Iff.rfl

private theorem isUnit_germ_of_eval_eq_one {k : Type u} [Field k] {U : Scheme.{u}}
    (p : Spec (.of k) ⟶ U) (z : Spec (.of k)) (γ : Γ(U, ⊤)) (h : p.appTop γ = 1) :
    IsUnit (U.presheaf.germ ⊤ (p z) trivial γ) := by
  rw [isUnit_germ_iff, h, map_one]
  exact isUnit_one

private theorem mem_pointIdeal_of_eval_eq_zero {k : Type u} [Field k] {U : Scheme.{u}}
    (p : Spec (.of k) ⟶ U) (z : Spec (.of k)) (γ : Γ(U, ⊤)) (h : p.appTop γ = 0) :
    γ ∈ pointIdeal U (p z) := by
  show _ ∈ maximalIdeal _
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' := (isUnit_germ_iff p z γ).1 hu
  rw [h, map_zero] at hu'
  exact not_isUnit_zero hu'

private theorem eval_eq_zero_of_mem_pointIdeal {k : Type u} [Field k] {U : Scheme.{u}}
    (p : Spec (.of k) ⟶ U) (z : Spec (.of k)) (γ : Γ(U, ⊤)) (h : γ ∈ pointIdeal U (p z)) :
    p.appTop γ = 0 := by
  by_contra hne
  have hu : IsUnit (p.appTop γ) := by
    let e := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
    have : e (p.appTop γ) ≠ 0 := fun h0 => hne (e.injective (by rw [h0, map_zero]))
    have h2 : IsUnit (e (p.appTop γ)) := isUnit_iff_ne_zero.2 this
    exact (MulEquiv.isUnit_map e.toMulEquiv).1 h2
  have := (isUnit_germ_iff p z γ).2 (hu.map _)
  have h3 : U.presheaf.germ ⊤ (p z) trivial γ ∈ maximalIdeal (U.presheaf.stalk _) := h
  rw [mem_maximalIdeal, mem_nonunits_iff] at h3
  exact h3 this

/-- If the image in a henselization of a function `γ` lies in `𝔞 + 𝔪_R²`, where `𝔞` is contained in
`J R + 𝔪_R²` for an ideal `J` of functions vanishing at the point, then `γ ∈ J + 𝔪²`, provided
the map of cotangent spaces is injective. -/
private theorem mem_sup_of_image_mem {X : Scheme.{u}} [IsAffine X] (x : X)
    (hx : IsClosed ({x} : Set X)) (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra (X.presheaf.stalk x) R]
    [IsLocalRing.IsHenselization (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) R]
    (J : Ideal Γ(X, ⊤)) (hJ : J ≤ pointIdeal X x) (𝔞 : Ideal R)
    (h𝔞 : 𝔞 ≤ J.map ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom) ⊔
      maximalIdeal R ^ 2)
    (hι : pointIdeal X x ≤ (maximalIdeal R).comap
      ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom).toIntAlgHom)
    (hinj : Function.Injective (Ideal.mapCotangent (pointIdeal X x) (maximalIdeal R)
      ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom).toIntAlgHom hι))
    (γ : Γ(X, ⊤))
    (hγ : ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom) γ ∈
      𝔞 ⊔ maximalIdeal R ^ 2) :
    γ ∈ J ⊔ pointIdeal X x ^ 2 := by
  set ι' : Γ(X, ⊤) →+* R := (algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom
    with hι'
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk x) R) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField (X.presheaf.stalk x))
  have hm : ∀ z ∈ pointIdeal X x, ι' z ∈ maximalIdeal R := fun z hz =>
    map_maximalIdeal_le (algebraMap _ R) (Ideal.mem_map_of_mem _ hz)
  have hres : ∀ r : R, ∃ g : Γ(X, ⊤), r - ι' g ∈ maximalIdeal R := by
    intro r
    have hb := bijective_quotientMap_maximalIdeal_pow_henselization
      (R := X.presheaf.stalk x) (Rh := R) 1
    obtain ⟨z, hz⟩ := hb.2 (Ideal.Quotient.mk _ r)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨g, hg⟩ := exists_sub_germ_mem_pow x hx 1 b
    refine ⟨g, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, pow_one] at hz
    rw [pow_one] at hg
    have h1 : algebraMap _ R (b - (X.presheaf.Γgerm x).hom g) ∈ maximalIdeal R :=
      map_maximalIdeal_le (algebraMap _ R) (Ideal.mem_map_of_mem _ hg)
    have : r - ι' g = -(algebraMap _ R b - r) +
        algebraMap _ R (b - (X.presheaf.Γgerm x).hom g) := by
      simp only [hι', RingHom.comp_apply, map_sub]; ring
    rw [this]
    exact add_mem (neg_mem hz) h1
  have hmapm : J.map ι' ≤ maximalIdeal R :=
    Ideal.map_le_iff_le_comap.2 (fun z hz => hm z (hJ hz))
  have hsub : 𝔞 ⊔ maximalIdeal R ^ 2 ≤ maximalIdeal R :=
    sup_le (h𝔞.trans (sup_le hmapm (Ideal.pow_le_self (by norm_num))))
      (Ideal.pow_le_self (by norm_num))
  have hγm : γ ∈ pointIdeal X x := by
    have : (X.presheaf.Γgerm x).hom γ ∈ (maximalIdeal R).comap (algebraMap _ R) := hsub hγ
    rwa [IsLocalRing.maximalIdeal_comap] at this
  have hγ' : ι' γ ∈ J.map ι' ⊔ maximalIdeal R ^ 2 := (sup_le h𝔞 le_sup_right) hγ
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 hγ'
  have hclaim : ∀ w ∈ J.map ι', ∃ j ∈ J, w - ι' j ∈ maximalIdeal R ^ 2 := by
    intro w hw
    have hw' : w ∈ Submodule.span R (ι' '' (J : Set Γ(X, ⊤))) := hw
    clear hw
    induction hw' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact ⟨j, hj, by simp⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨j, hj, h1⟩ := hy
      obtain ⟨j', hj', h2⟩ := hz
      refine ⟨j + j', add_mem hj hj', ?_⟩
      have : y + z - ι' (j + j') = (y - ι' j) + (z - ι' j') := by rw [map_add]; ring
      rw [this]; exact add_mem h1 h2
    | smul r y _ hy =>
      obtain ⟨j, hj, h1⟩ := hy
      obtain ⟨g, hg⟩ := hres r
      refine ⟨g * j, Ideal.mul_mem_left _ _ hj, ?_⟩
      have hy1 : y ∈ maximalIdeal R := by
        have : y = ι' j + (y - ι' j) := by ring
        rw [this]
        exact add_mem (hm j (hJ hj)) (Ideal.pow_le_self (by norm_num) h1)
      have : r • y - ι' (g * j) = ι' g * (y - ι' j) + (r - ι' g) * y := by
        simp only [smul_eq_mul, map_mul]; ring
      rw [this]
      refine add_mem (Ideal.mul_mem_left _ _ h1) ?_
      rw [pow_two]
      exact Ideal.mul_mem_mul hg hy1
  obtain ⟨j, hj, hj2⟩ := hclaim u hu
  have hmem : γ - j ∈ pointIdeal X x := sub_mem hγm (hJ hj)
  have himg : ι' (γ - j) ∈ maximalIdeal R ^ 2 := by
    have : ι' (γ - j) = (u - ι' j) + v := by rw [map_sub, ← huv]; ring
    rw [this]; exact add_mem hj2 hv
  have h0 : Ideal.mapCotangent (pointIdeal X x) (maximalIdeal R) ι'.toIntAlgHom hι
      ((pointIdeal X x).toCotangent ⟨γ - j, hmem⟩) = 0 := by
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero]
    exact himg
  have h1 := hinj (h0.trans (map_zero _).symm)
  rw [Ideal.toCotangent_eq_zero] at h1
  have : γ = j + (γ - j) := by ring
  rw [this]
  exact add_mem (Ideal.mem_sup_left hj) (Ideal.mem_sup_right h1)

/-- **Perturbation of an étale map at a `k`-point.** Let `ψ₀, ψ : U ⟶ M` be morphisms of
`k`-schemes locally of finite type, `ψ₀` étale, agreeing at a `k`-point `x` of `U`, such that
`ψ₀^* t - ψ^* t ∈ 𝔍 + 𝔪_x²` for all functions `t` on `M`, where `𝔍` is generated by functions
`g_i` vanishing at `x` which are, up to a unit at `x`, pullbacks by `ψ` of functions vanishing at
`ψ(x)`. Then `ψ` is étale near `x`. -/
private theorem exists_mem_etale_of_perturb {k : Type u} [Field k] {U M : Scheme.{u}}
    [IsAffine U] [IsAffine M]
    (sU : U ⟶ Spec (.of k)) (sM : M ⟶ Spec (.of k))
    [LocallyOfFiniteType sU] [LocallyOfFiniteType sM]
    (ψ₀ ψ : U ⟶ M) (h₀ : ψ₀ ≫ sM = sU) (h : ψ ≫ sM = sU) [Etale ψ₀]
    (p : Spec (.of k) ⟶ U) (hp : p ≫ sU = 𝟙 _)
    (hxy : ψ (p (closedPoint k)) = ψ₀ (p (closedPoint k)))
    {ι : Type*} (g : ι → Γ(U, ⊤))
    (hd : ∀ t : Γ(M, ⊤), ψ₀.appTop t - ψ.appTop t ∈
      Ideal.span (Set.range g) ⊔ pointIdeal U (p (closedPoint k)) ^ 2)
    (hg : ∀ i, g i ∈ pointIdeal U (p (closedPoint k)))
    (hgψ : ∀ i, ∃ (t : Γ(M, ⊤)) (u : Γ(U, ⊤)),
      IsUnit (U.presheaf.germ ⊤ (p (closedPoint k)) trivial u) ∧
      M.presheaf.germ ⊤ (ψ (p (closedPoint k))) trivial t ∈
        maximalIdeal (M.presheaf.stalk (ψ (p (closedPoint k)))) ∧
      ψ.appTop t = u * g i) :
    ∃ W : U.Opens, p (closedPoint k) ∈ W ∧ Etale (W.ι ≫ ψ) := by
  set x : U := p (closedPoint k) with hx
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian sM
  haveI : LocallyOfFiniteType (ψ ≫ sM) := by rw [h]; infer_instance
  haveI : LocallyOfFiniteType ψ := locallyOfFiniteType_of_comp ψ sM
  haveI : LocallyOfFinitePresentation (ψ ≫ sM) := by rw [h]; infer_instance
  have hyc : IsClosed ({ψ x} : Set M) :=
    isClosed_singleton_of_section sM (p ≫ ψ) (by rw [Category.assoc, h, hp])
  let φ : M.presheaf.stalk (ψ x) →+* U.presheaf.stalk x := (ψ.stalkMap x).hom
  let φ₀ : M.presheaf.stalk (ψ x) →+* U.presheaf.stalk x :=
    ((M.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom ≫ ψ₀.stalkMap x).hom
  haveI : IsLocalHom φ := inferInstance
  haveI : IsLocalHom φ₀ := by
    haveI : IsLocalHom (M.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom.hom :=
      isLocalHom_of_iso _
    show IsLocalHom ((ψ₀.stalkMap x).hom.comp
      (M.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom.hom)
    infer_instance
  have hFE : φ₀.FormallyEtale := by
    have h1 := Helpers_lem_tzn1_qt_etale_completions.stalkMap_formallyEtale ψ₀ x
    exact (Helpers_lem_tzn1_qt_etale_completions.ringHom_formallyEtale_respectsIso.cancel_left_isIso
      (M.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom (ψ₀.stalkMap x)).2 h1
  have hφ₀germ : ∀ t : Γ(M, ⊤), φ₀ (M.presheaf.germ ⊤ (ψ x) trivial t) =
      U.presheaf.germ ⊤ x trivial (ψ₀.appTop t) := fun t => germ_transport ψ₀ ψ x hxy t
  have hφgerm : ∀ t : Γ(M, ⊤), φ (M.presheaf.germ ⊤ (ψ x) trivial t) =
      U.presheaf.germ ⊤ x trivial (ψ.appTop t) := fun t =>
    Scheme.Hom.germ_stalkMap_apply ψ ⊤ x (by simp) t
  have hres : ∀ b : U.presheaf.stalk x, ∃ a : M.presheaf.stalk (ψ x),
      b - φ a ∈ maximalIdeal _ := by
    intro b
    have hs := residueField_map_stalkMap_surjective_of_point sU sM ψ h p hp
    obtain ⟨z, hz⟩ := hs (IsLocalRing.residue _ b)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    refine ⟨a, ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    rw [IsLocalRing.ResidueField.map_residue] at hz
    exact hz.symm
  have hdm : ∀ t : Γ(M, ⊤), ψ₀.appTop t - ψ.appTop t ∈ pointIdeal U x := by
    intro t
    have hle : Ideal.span (Set.range g) ⊔ pointIdeal U x ^ 2 ≤ pointIdeal U x := by
      refine sup_le (Ideal.span_le.2 ?_) (Ideal.pow_le_self (by norm_num))
      rintro _ ⟨i, rfl⟩
      exact hg i
    exact hle (hd t)
  have hφdiff : ∀ a : M.presheaf.stalk (ψ x), φ a - φ₀ a ∈ maximalIdeal _ := by
    intro a
    obtain ⟨t, ht⟩ := exists_sub_germ_mem_pow (ψ x) hyc 1 a
    rw [pow_one] at ht
    have e1 : φ a - φ₀ a = (φ (a - (M.presheaf.Γgerm (ψ x)).hom t) -
        φ₀ (a - (M.presheaf.Γgerm (ψ x)).hom t)) -
        (U.presheaf.Γgerm x).hom (ψ₀.appTop t - ψ.appTop t) := by
      have e2 : (M.presheaf.Γgerm (ψ x)).hom t = M.presheaf.germ ⊤ (ψ x) trivial t := rfl
      have e3 : (U.presheaf.Γgerm x).hom (ψ₀.appTop t - ψ.appTop t) =
          U.presheaf.germ ⊤ x trivial (ψ₀.appTop t) -
            U.presheaf.germ ⊤ x trivial (ψ.appTop t) := by
        rw [map_sub]; rfl
      rw [e3, map_sub, map_sub, e2, hφ₀germ, hφgerm]
      ring
    rw [e1]
    refine sub_mem (sub_mem ?_ ?_) (hdm t)
    · exact map_maximalIdeal_le φ (Ideal.mem_map_of_mem φ ht)
    · exact map_maximalIdeal_le φ₀ (Ideal.mem_map_of_mem φ₀ ht)
  have hcot : ∀ a ∈ maximalIdeal (M.presheaf.stalk (ψ x)),
      φ₀ a ∈ (maximalIdeal (M.presheaf.stalk (ψ x))).map φ ⊔
        maximalIdeal (U.presheaf.stalk x) ^ 2 := by
    intro a ha
    obtain ⟨t, ht⟩ := exists_sub_germ_mem_pow (ψ x) hyc 2 a
    have ht1 : (M.presheaf.Γgerm (ψ x)).hom t ∈ maximalIdeal (M.presheaf.stalk (ψ x)) := by
      have h2 : a - (M.presheaf.Γgerm (ψ x)).hom t ∈ maximalIdeal (M.presheaf.stalk (ψ x)) :=
        Ideal.pow_le_self (by norm_num) ht
      have := sub_mem ha h2
      simpa using this
    set L : Ideal (U.presheaf.stalk x) :=
      (maximalIdeal (M.presheaf.stalk (ψ x))).map φ ⊔ maximalIdeal (U.presheaf.stalk x) ^ 2
      with hL
    have hgL : ∀ i, (U.presheaf.Γgerm x).hom (g i) ∈ L := by
      intro i
      obtain ⟨t', u, hu, ht', hψ⟩ := hgψ i
      have e1 : φ (M.presheaf.germ ⊤ (ψ x) trivial t') =
          U.presheaf.germ ⊤ x trivial u * (U.presheaf.Γgerm x).hom (g i) := by
        rw [hφgerm, hψ, map_mul]; rfl
      have h1 : φ (M.presheaf.germ ⊤ (ψ x) trivial t') ∈
          (maximalIdeal (M.presheaf.stalk (ψ x))).map φ :=
        Ideal.mem_map_of_mem φ ht'
      rw [e1] at h1
      have : (U.presheaf.Γgerm x).hom (g i) =
          ↑hu.unit⁻¹ * (U.presheaf.germ ⊤ x trivial u * (U.presheaf.Γgerm x).hom (g i)) := by
        rw [← mul_assoc]; simp
      rw [this]
      exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ h1)
    have hdL : (U.presheaf.Γgerm x).hom (ψ₀.appTop t - ψ.appTop t) ∈ L := by
      have hmem := hd t
      have hle : Ideal.span (Set.range g) ⊔ pointIdeal U x ^ 2 ≤
          L.comap (U.presheaf.Γgerm x).hom := by
        refine sup_le (Ideal.span_le.2 ?_) ?_
        · rintro _ ⟨i, rfl⟩
          exact hgL i
        · intro z hz
          have h1 : (U.presheaf.Γgerm x).hom z ∈ maximalIdeal (U.presheaf.stalk x) ^ 2 := by
            have := Ideal.mem_map_of_mem (U.presheaf.Γgerm x).hom hz
            rw [Ideal.map_pow] at this
            refine Ideal.pow_right_mono ?_ 2 this
            exact Ideal.map_le_iff_le_comap.2 le_rfl
          exact Ideal.mem_sup_right h1
      exact hle hmem
    have e1 : φ₀ a = φ₀ (a - (M.presheaf.Γgerm (ψ x)).hom t) +
        (φ (M.presheaf.germ ⊤ (ψ x) trivial t) +
          (U.presheaf.Γgerm x).hom (ψ₀.appTop t - ψ.appTop t)) := by
      have e2 : (M.presheaf.Γgerm (ψ x)).hom t = M.presheaf.germ ⊤ (ψ x) trivial t := rfl
      have e3 : (U.presheaf.Γgerm x).hom (ψ₀.appTop t - ψ.appTop t) =
          U.presheaf.germ ⊤ x trivial (ψ₀.appTop t) -
            U.presheaf.germ ⊤ x trivial (ψ.appTop t) := by
        rw [map_sub]; rfl
      rw [e3, map_sub, e2, hφ₀germ, hφgerm]
      ring
    rw [e1]
    refine add_mem (Ideal.mem_sup_right (map_pow_mem φ₀ 2 ht)) (add_mem ?_ hdL)
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem φ ht1)
  have hft : @Algebra.EssFiniteType _ _ _ _ φ.toAlgebra := LocallyOfFiniteType.stalkMap ψ x
  have hFE' : φ.FormallyEtale :=
    formallyEtale_of_perturb φ₀ φ hFE hres hφdiff hcot hft
  exact Helpers_lem_tzn1_qt_etale_completions.exists_etale_of_formallyEtale_stalkMap ψ sM x hFE'

/-- The subring of `t` with `f t - g t ∈ I`, for ring maps `f, g` and an ideal `I`. -/
private def perturbSubring {R S : Type*} [CommRing R] [CommRing S] (f g : R →+* S) (I : Ideal S) :
    Subring R where
  carrier := {t | f t - g t ∈ I}
  mul_mem' {t₁ t₂} h1 h2 := by
    have : f (t₁ * t₂) - g (t₁ * t₂) = (f t₁ - g t₁) * f t₂ + g t₁ * (f t₂ - g t₂) := by
      rw [map_mul, map_mul]; ring
    show f (t₁ * t₂) - g (t₁ * t₂) ∈ I
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h2)
  one_mem' := by
    show f 1 - g 1 ∈ I
    rw [map_one, map_one, sub_self]; exact zero_mem _
  add_mem' {t₁ t₂} h1 h2 := by
    have : f (t₁ + t₂) - g (t₁ + t₂) = (f t₁ - g t₁) + (f t₂ - g t₂) := by
      rw [map_add, map_add]; ring
    show f (t₁ + t₂) - g (t₁ + t₂) ∈ I
    rw [this]
    exact add_mem h1 h2
  zero_mem' := by
    show f 0 - g 0 ∈ I
    rw [map_zero, map_zero, sub_self]; exact zero_mem _
  neg_mem' {t} h1 := by
    have : f (-t) - g (-t) = -(f t - g t) := by rw [map_neg, map_neg]; ring
    show f (-t) - g (-t) ∈ I
    rw [this]
    exact neg_mem h1

private theorem mem_perturbSubring {R S : Type*} [CommRing R] [CommRing S] (f g : R →+* S)
    (I : Ideal S) (t : R) : t ∈ perturbSubring f g I ↔ f t - g t ∈ I := Iff.rfl

private theorem sub_mem_of_eq {Γ : Type*} [CommRing Γ] (I : Ideal Γ) {x y : Γ} (h : x = y) :
    x - y ∈ I := by
  simp [h]

private theorem sub_mem_of_eq_mul {Γ : Type*} [CommRing Γ] (I : Ideal Γ) (x y u : Γ)
    (hy : y = u * x) (h : u - 1 ∈ I ∨ x ∈ I) : x - y ∈ I := by
  have : x - y = -((u - 1) * x) := by rw [hy]; ring
  rw [this]
  rcases h with h | h
  · exact neg_mem (Ideal.mul_mem_right _ _ h)
  · exact neg_mem (Ideal.mul_mem_left _ _ h)

private theorem sub_mem_of_eq_mul_sum {Γ : Type*} [CommRing Γ] (I : Ideal Γ) {ι : Type*}
    [Fintype ι] (z y e : Γ) (r : ι → Γ) (hN : e * (Fintype.card ι : Γ) = 1)
    (hr : ∀ h, r h - z ∈ I) (hy : y = e * ∑ h, r h) : z - y ∈ I := by
  rw [hy]
  have : z - e * ∑ h, r h = -(e * ∑ h, (r h - z)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination (-z) * hN
  rw [this]
  exact neg_mem (Ideal.mul_mem_left _ _ (sum_mem fun h _ => hr h))

set_option maxHeartbeats 2000000 in
/-- **The corrected chart map is étale at the fixed point.** Let `G` act on `(S, D_S, f)`,
toroidally at the `k`-point `w`, with finitely many `k`-points, their number invertible in `k`,
and let `c` be an equivariant chart neighbourhood of `w`, with fixed point `w̃` and a
henselization `R` of `𝒪_{S̃,w̃}`. Let `υ : Q → 𝒪(S̃)` take the value `1` at `w̃`, with
`ι (υ q - 1) ∈ 𝔞 ⊔ 𝔪_R²` for `q` in the face `F`, and let `ψ : S̃ ⟶ M` satisfy
`pr_V ∘ ψ = f ∘ ξ`, `ψ^* χ^q = υ(q) ψ₀^* χ^q` and `ψ^* z_j = |G(k)|⁻¹ ∑_h ρ_h(ψ₀^* z_j)`. Then
`ψ` is étale on an open neighbourhood of `w̃`. -/
@[mmp "lem_tzn1_qt_equivariant_chart_etale"]
public theorem EquivariantChartNeighborhood.exists_mem_etale_of_monomial_eq_mul {k : Type u}
    [Field k] {G : Over (Spec (.of k))} [GrpObj G] {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : S ⟶ B} [ModObj G (Over.mk (f ≫ sB))] {DS : S.IdealSheafData}
    {w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)}
    (htor : IsToroidalActionAt G (f ≫ sB) DS w)
    (hG : (Nat.card (𝟙_ (Over (Spec (.of k))) ⟶ G) : k) ≠ 0)
    (c : EquivariantChartNeighborhood G sB DB f DS w)
    (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k))) R]
    [IsLocalRing.IsHenselization (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k)))) R] :
    -- the canonical map `ι : 𝒪(S̃) → R`
    let ι : Γ(c.U, ⊤) →+* R :=
      (algebraMap (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k))) R).comp
        (c.U.presheaf.Γgerm (c.w'.left (IsLocalRing.closedPoint k))).hom
    -- the sum `𝔞` of the branches of `ξ⁻¹(D_S)` at `w̃`
    let 𝔞 : Ideal R :=
      sSup (IdealSheafData.branches (DS.comap c.φ) (c.w'.left (IsLocalRing.closedPoint k)) R)
    -- the morphism `u : V ⟶ 𝔸^r`
    let a : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤))
    -- the morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`
    let b : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    -- the projection `ϖ : M ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b
    -- the monomial `χ^q` on `M`
    let mono : c.Q → Γ(𝔸(ULift.{u} (Fin c.m); pullback a b), ⊤) := fun q ↦
      prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q))
    -- the face `F` of the image of `ψ₀(w̃)` in `𝔸_Q`
    let F : AddSubmonoid c.Q :=
      faceOfPoint k c.Q (prQ.base (c.ψ.base (c.w'.left (IsLocalRing.closedPoint k))))
    -- `ρ_h`, the pullback along `x ↦ h · x` on `S̃`
    let ρ : (𝟙_ (Over (Spec (.of k))) ⟶ G) → Γ(c.U, ⊤) → Γ(c.U, ⊤) := fun h ↦
      (lift (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h) (𝟙 _) ≫
        ModObj.smul (M := G) (X := Over.mk (c.φ ≫ f ≫ sB))).left.appTop
    -- the average `y'_j = |H|⁻¹ ∑_h ρ_h(z_j)` of `z_j = ψ₀^* z_j`
    let y' : ULift.{u} (Fin c.m) → Γ(c.U, ⊤) := fun j ↦
      (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv
          ((Nat.card (𝟙_ (Over (Spec (.of k))) ⟶ G) : k)⁻¹)) *
        ∑ᶠ h, ρ h (c.ψ.appTop (AffineSpace.coord (pullback a b) j))
    ∀ (υ : c.Q → Γ(c.U, ⊤)) (ψ : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b)),
      (∀ q : c.Q, c.w'.left.appTop (υ q) = 1) →
      (∀ q ∈ F, ι (υ q - 1) ∈ 𝔞 ⊔ IsLocalRing.maximalIdeal R ^ 2) →
      ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫ c.V.ι =
        c.φ ≫ f →
      (∀ q : c.Q, ψ.appTop (mono q) = υ q * c.ψ.appTop (mono q)) →
      (∀ j : ULift.{u} (Fin c.m), ψ.appTop (AffineSpace.coord (pullback a b) j) = y' j) →
      ∃ U : c.U.Opens, c.w'.left (IsLocalRing.closedPoint k) ∈ U ∧ Etale (U.ι ≫ ψ) := by
  intro ι 𝔞 a b prQ mono F ρ y' υ ψ hυ1 hυF hpr hmono hcoord
  have hp : c.w'.left ≫ (c.φ ≫ f ≫ sB) = 𝟙 _ := Over.w c.w'
  haveI := c.isModHom
  haveI : Etale (Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) c.φ).left :=
    c.etale_φ
  haveI : IsAffine (Over.mk (c.φ ≫ f ≫ sB)).left := c.isAffine_U
  letI : Algebra ((Over.mk (c.φ ≫ f ≫ sB)).left.presheaf.stalk
      (c.w'.left (IsLocalRing.closedPoint k))) R :=
    inferInstanceAs (Algebra (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k))) R)
  haveI : IsLocalRing.IsHenselization ((Over.mk (c.φ ≫ f ≫ sB)).left.presheaf.stalk
      (c.w'.left (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField ((Over.mk (c.φ ≫ f ≫ sB)).left.presheaf.stalk
      (c.w'.left (IsLocalRing.closedPoint k)))) R :=
    inferInstanceAs (IsLocalRing.IsHenselization (c.U.presheaf.stalk
      (c.w'.left (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k)))) R)
  obtain ⟨hex, hab⟩ := toroidal_core (G := G) (f ≫ sB)
    (Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) c.φ rfl) DS w c.w'
    c.isFixed c.w'_comp htor R
  have hb : ∀ (h : 𝟙_ (Over (Spec (.of k))) ⟶ G) (y : Γ(c.U, ⊤)),
      y ∈ pointIdeal c.U (c.w'.left (IsLocalRing.closedPoint k)) →
        ι (ρ h y) - ι y ∈ 𝔞 ⊔ IsLocalRing.maximalIdeal R ^ 2 := by
    intro h y hy
    obtain ⟨σ, hσ⟩ := hex h
    have := (hab h σ hσ).2 y hy
    have e : σ (ι y) = ι (ρ h y) := congrArg (fun F => F y) hσ
    rw [← e]
    exact this
  have hc : 𝔞 ≤ Ideal.span ((fun q ↦ ι (c.ψ.appTop (mono q))) '' {q | q ∉ F}) ⊔
      IsLocalRing.maximalIdeal R ^ 2 := by
    haveI := c.etale_ψ
    have hψ : c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫
        pullback.fst a b ≫ c.V.ι ≫ sB) = c.φ ≫ f ≫ sB := by
      simpa only [Category.assoc] using congrArg (fun t => t ≫ sB) c.pr_comp_ψ
    have key := branches_comap_le_map (c.φ ≫ f ≫ sB) ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘
        pullback a b) ≫ pullback.fst a b ≫ c.V.ι ≫ sB) c.ψ hψ c.w'.left hp
      ((monoidToricBoundary k c.Q).comap prQ)
      (faceIdeal k c.Q (prQ.base (c.ψ.base (c.w'.left (IsLocalRing.closedPoint k)))))
      (prQ.appTop.hom.comp (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv.hom)
      (fun Rm _ _ _ _ => IsBaseChart.branches_toroidalModel_le_map_faceIdeal c.isBaseChart c.Q
        c.θ c.m (c.ψ.base (c.w'.left (IsLocalRing.closedPoint k))) Rm) R
    refine le_sup_of_le_left (sSup_le fun 𝔭 h𝔭 => ?_)
    rw [c.comap_eq] at h𝔭
    refine (key 𝔭 h𝔭).trans ?_
    refine (Ideal.map_mono (faceIdeal_le_span _)).trans ?_
    rw [Ideal.map_span]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨q, hq, rfl⟩
  obtain ⟨hι, hbij⟩ := cotangent_bijective (c.w'.left (IsLocalRing.closedPoint k))
    (isClosed_singleton_of_section (c.φ ≫ f ≫ sB) c.w'.left hp) R
  obtain ⟨hMaff, -, hclosure⟩ := IsAffineOpen.coordinateRing_affineSpace_pullback sB
    c.isAffineOpen_V (fun i : ULift.{u} (Fin c.r) => c.u i.down) c.θ (ULift.{u} (Fin c.m))
  haveI : IsAffine 𝔸(ULift.{u} (Fin c.m); pullback a b) := hMaff
  let sU : c.U ⟶ Spec (.of k) := c.φ ≫ f ≫ sB
  let sM : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ Spec (.of k) :=
    (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫ c.V.ι ≫ sB
  have hlftU : LocallyOfFiniteType sU := by
    have := c.toToroidalChartOverBase.locallyOfFiniteType_aux'
    rwa [Category.assoc] at this
  have hlftM : LocallyOfFiniteType sM := by
    haveI hV : LocallyOfFiniteType (c.V.ι ≫ sB) :=
      locallyOfFiniteType_ι_comp_aux' sB c.V c.u c.isBaseChart
    haveI : AddMonoid.FG c.Q := inferInstance
    haveI : LocallyOfFiniteType b := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      refine RingHom.FiniteType.of_comp_finiteType
        (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) ?_
      have : (AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
          (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) =
          algebraMap k (AddMonoidAlgebra k c.Q) :=
        (AddMonoidAlgebra.mapDomainAlgHom k k c.θ).comp_algebraMap
      show ((AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
          (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).FiniteType
      rw [this]
      exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k c.Q)
    haveI : LocallyOfFiniteType (pullback.fst a b) := inferInstance
    haveI : LocallyOfFiniteType (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) :=
      inferInstance
    show LocallyOfFiniteType ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫
      pullback.fst a b ≫ c.V.ι ≫ sB)
    infer_instance
  have h₀ : c.ψ ≫ sM = sU := by
    simpa only [Category.assoc] using congrArg (fun t => t ≫ sB) c.pr_comp_ψ
  have hψsM : ψ ≫ sM = sU := by
    simpa only [Category.assoc] using congrArg (fun t => t ≫ sB) hpr
  have hxc : IsClosed ({c.w'.left (IsLocalRing.closedPoint k)} : Set c.U) :=
    isClosed_singleton_of_section sU c.w'.left hp
  have hev : ∀ s : Γ(Spec (.of k), ⊤), c.w'.left.appTop (sU.appTop s) = s := by
    intro s
    have := congrArg Scheme.Hom.appTop hp
    rw [Scheme.Hom.comp_appTop] at this
    exact ConcreteCategory.congr_hom this s
  have hρc : ∀ (h : 𝟙_ (Over (Spec (.of k))) ⟶ G) (s : Γ(Spec (.of k), ⊤)),
      ρ h (sU.appTop s) = sU.appTop s := by
    intro h s
    have hw := Over.w (lift (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h) (𝟙 _) ≫
      ModObj.smul (M := G) (X := Over.mk (c.φ ≫ f ≫ sB)))
    have := congrArg Scheme.Hom.appTop hw
    rw [Scheme.Hom.comp_appTop] at this
    exact ConcreteCategory.congr_hom this s
  have hρsub : ∀ (h : 𝟙_ (Over (Spec (.of k))) ⟶ G) (x y : Γ(c.U, ⊤)),
      ρ h (x - y) = ρ h x - ρ h y := fun h x y =>
    map_sub (ConcreteCategory.hom (Scheme.Hom.appTop
      (Over.Hom.left (lift (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h) (𝟙 _) ≫
        ModObj.smul (M := G) (X := Over.mk (c.φ ≫ f ≫ sB)))))) x y
  let gfam : {q : c.Q // q ∉ F} → Γ(c.U, ⊤) := fun q => c.ψ.appTop (mono q.1)
  let J : Ideal Γ(c.U, ⊤) := Ideal.span (Set.range gfam)
  have hgm : ∀ i, gfam i ∈ pointIdeal c.U (c.w'.left (IsLocalRing.closedPoint k)) := by
    rintro ⟨q, hq⟩
    have hr : AddMonoidAlgebra.of' k c.Q q ∈
        ((c.ψ ≫ prQ) (c.w'.left (IsLocalRing.closedPoint k))).asIdeal := not_not.1 hq
    exact germ_appTop_mem_maximalIdeal (c.ψ ≫ prQ) _ _ hr
  have hJ𝔪 : J ≤ pointIdeal c.U (c.w'.left (IsLocalRing.closedPoint k)) :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hgm i)
  have h𝔞 : 𝔞 ≤ J.map ι ⊔ IsLocalRing.maximalIdeal R ^ 2 := by
    have : Ideal.span ((fun q ↦ ι (c.ψ.appTop (mono q))) '' {q | q ∉ F}) ≤ J.map ι := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨q, hq, rfl⟩
      exact Ideal.mem_map_of_mem ι (Ideal.subset_span ⟨⟨q, hq⟩, rfl⟩)
    exact hc.trans (sup_le_sup_right this _)
  have Kp : ∀ γ : Γ(c.U, ⊤), ι γ ∈ 𝔞 ⊔ IsLocalRing.maximalIdeal R ^ 2 →
      γ ∈ J ⊔ pointIdeal c.U (c.w'.left (IsLocalRing.closedPoint k)) ^ 2 := fun γ hγ =>
    mem_sup_of_image_mem (c.w'.left (IsLocalRing.closedPoint k)) hxc R J hJ𝔪 𝔞 h𝔞 hι hbij.1 γ hγ
  have hρ : ∀ (h : 𝟙_ (Over (Spec (.of k))) ⟶ G) (γ : Γ(c.U, ⊤)),
      ρ h γ - γ ∈ J ⊔ pointIdeal c.U (c.w'.left (IsLocalRing.closedPoint k)) ^ 2 := by
    intro h γ
    have h1 : γ - sU.appTop (c.w'.left.appTop γ) ∈
        pointIdeal c.U (c.w'.left (IsLocalRing.closedPoint k)) := by
      refine mem_pointIdeal_of_eval_eq_zero c.w'.left _ _ ?_
      rw [map_sub, hev, sub_self]
    have h3 := hb h _ h1
    have h4 : ρ h γ - γ = ρ h (γ - sU.appTop (c.w'.left.appTop γ)) -
        (γ - sU.appTop (c.w'.left.appTop γ)) := by
      rw [hρsub, hρc]; ring
    rw [h4]
    refine Kp _ ?_
    rw [map_sub]
    exact h3
  let IΓ : Ideal Γ(c.U, ⊤) :=
    J ⊔ pointIdeal c.U (c.w'.left (IsLocalRing.closedPoint k)) ^ 2
  have hgen : ∀ S : Subring Γ(𝔸(ULift.{u} (Fin c.m); pullback a b), ⊤),
      (∀ c' : k, ((Scheme.ΓSpecIso (.of k)).inv ≫ sM.appTop).hom c' ∈ S) →
      (∀ f' : Γ(c.V.toScheme, ⊤),
        ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b).appTop f'
          ∈ S) →
      (∀ q, mono q ∈ S) → (∀ j, AffineSpace.coord (pullback a b) j ∈ S) → ∀ t, t ∈ S := by
    intro S h1 h2 h3 h4 t
    have key : ∀ T : Set Γ(𝔸(ULift.{u} (Fin c.m); pullback a b), ⊤),
        Subring.closure T = ⊤ → T ⊆ S → ∀ t, t ∈ S := by
      intro T hT hTS t
      have : t ∈ Subring.closure T := by rw [hT]; exact Subring.mem_top t
      exact Subring.closure_le.2 hTS this
    refine key _ hclosure ?_ t
    rintro z (((⟨c', rfl⟩ | ⟨f', rfl⟩) | ⟨q, rfl⟩) | ⟨j, rfl⟩)
    exacts [h1 c', h2 f', h3 q, h4 j]
  have hfin : Finite (𝟙_ (Over (Spec (.of k))) ⟶ G) :=
    Nat.finite_of_card_ne_zero (fun h0 => hG (by rw [h0]; simp))
  haveI := Fintype.ofFinite (𝟙_ (Over (Spec (.of k))) ⟶ G)
  let ν : k →+* Γ(c.U, ⊤) := sU.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hN : ν ((Nat.card (𝟙_ (Over (Spec (.of k))) ⟶ G) : k)⁻¹) *
      (Fintype.card (𝟙_ (Over (Spec (.of k))) ⟶ G) : Γ(c.U, ⊤)) = 1 := by
    rw [← Nat.card_eq_fintype_card, ← map_natCast ν, ← map_mul, inv_mul_cancel₀ hG, map_one]
  have hSd : ∀ t : Γ(𝔸(ULift.{u} (Fin c.m); pullback a b), ⊤), c.ψ.appTop t - ψ.appTop t ∈ IΓ := by
    intro t
    refine hgen (perturbSubring c.ψ.appTop.hom ψ.appTop.hom IΓ) ?_ ?_ ?_ ?_ t
    · intro c'
      refine (mem_perturbSubring _ _ _ _).2 ?_
      have e : ∀ ψ' : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b), ψ' ≫ sM = sU →
          ψ'.appTop (((Scheme.ΓSpecIso (.of k)).inv ≫ sM.appTop).hom c') =
            ((Scheme.ΓSpecIso (.of k)).inv ≫ sU.appTop).hom c' := by
        intro ψ' h'
        have := ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop ψ' sM)
          ((Scheme.ΓSpecIso (.of k)).inv c')
        rw [h'] at this
        exact this.symm
      exact sub_mem_of_eq IΓ ((e c.ψ h₀).trans (e ψ hψsM).symm)
    · intro f'
      refine (mem_perturbSubring _ _ _ _).2 ?_
      have e : ψ ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b) =
          c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b) := by
        rw [← cancel_mono c.V.ι]
        simp only [Category.assoc]
        rw [hpr, c.pr_comp_ψ]
      have e2 : ∀ ψ' : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b),
          ψ'.appTop
            (((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b).appTop
              f') =
          (ψ' ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫
            pullback.fst a b)).appTop f' := fun ψ' =>
        (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop ψ' _) f').symm
      exact sub_mem_of_eq IΓ ((e2 c.ψ).trans
        ((congrArg (fun m => Scheme.Hom.appTop m f') e.symm).trans (e2 ψ).symm))
    · intro q
      refine (mem_perturbSubring _ _ _ _).2 ?_
      refine sub_mem_of_eq_mul IΓ _ _ (υ q) (hmono q) ?_
      by_cases hq : q ∈ F
      · exact Or.inl (Kp _ (hυF q hq))
      · exact Or.inr (Ideal.mem_sup_left (Ideal.subset_span ⟨⟨q, hq⟩, rfl⟩))
    · intro j
      refine (mem_perturbSubring _ _ _ _).2 ?_
      refine sub_mem_of_eq_mul_sum IΓ _ _ _
        (fun h => ρ h (c.ψ.appTop (AffineSpace.coord (pullback a b) j))) hN (fun h => hρ h _) ?_
      exact (hcoord j).trans (congrArg (fun s => _ * s)
        (finsum_eq_sum_of_fintype (fun h => ρ h (c.ψ.appTop (AffineSpace.coord (pullback a b) j)))))
  have hdm : ∀ t : Γ(𝔸(ULift.{u} (Fin c.m); pullback a b), ⊤), c.ψ.appTop t - ψ.appTop t ∈
      pointIdeal c.U (c.w'.left (IsLocalRing.closedPoint k)) := fun t =>
    (sup_le hJ𝔪 (Ideal.pow_le_self (by norm_num))) (hSd t)
  have hevt : ∀ t : Γ(𝔸(ULift.{u} (Fin c.m); pullback a b), ⊤),
      c.w'.left.appTop (c.ψ.appTop t) = c.w'.left.appTop (ψ.appTop t) := fun t => by
    have := eval_eq_zero_of_mem_pointIdeal c.w'.left (IsLocalRing.closedPoint k) _ (hdm t)
    rwa [map_sub, sub_eq_zero] at this
  have hpsi : c.w'.left ≫ c.ψ = c.w'.left ≫ ψ := by
    have hap : (c.w'.left ≫ c.ψ).appTop = (c.w'.left ≫ ψ).appTop :=
      (Scheme.Hom.comp_appTop _ _).trans
        ((CommRingCat.hom_ext (RingHom.ext hevt) :
          c.ψ.appTop ≫ c.w'.left.appTop = ψ.appTop ≫ c.w'.left.appTop).trans
          (Scheme.Hom.comp_appTop _ _).symm)
    have e1 : (c.w'.left ≫ c.ψ) ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b)).toSpecΓ =
        (c.w'.left ≫ ψ) ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b)).toSpecΓ :=
      (Scheme.toSpecΓ_naturality (c.w'.left ≫ c.ψ)).trans
        ((congrArg (fun m => (Spec (.of k)).toSpecΓ ≫ Spec.map m) hap).trans
          (Scheme.toSpecΓ_naturality (c.w'.left ≫ ψ)).symm)
    exact (cancel_mono _).1 e1
  have hxy : ψ (c.w'.left (IsLocalRing.closedPoint k)) =
      c.ψ (c.w'.left (IsLocalRing.closedPoint k)) :=
    (congrArg (fun m => m.base (IsLocalRing.closedPoint k)) hpsi).symm
  have hgψ : ∀ i : {q : c.Q // q ∉ F}, ∃ (t : Γ(𝔸(ULift.{u} (Fin c.m); pullback a b), ⊤))
      (u : Γ(c.U, ⊤)),
      IsUnit (c.U.presheaf.germ ⊤ (c.w'.left (IsLocalRing.closedPoint k)) trivial u) ∧
      (𝔸(ULift.{u} (Fin c.m); pullback a b)).presheaf.germ ⊤
        (ψ (c.w'.left (IsLocalRing.closedPoint k))) trivial t ∈
        IsLocalRing.maximalIdeal
          ((𝔸(ULift.{u} (Fin c.m); pullback a b)).presheaf.stalk
            (ψ (c.w'.left (IsLocalRing.closedPoint k)))) ∧
      ψ.appTop t = u * gfam i := by
    rintro ⟨q, hq⟩
    refine ⟨mono q, υ q, isUnit_germ_of_eval_eq_one c.w'.left _ _ (hυ1 q), ?_, hmono q⟩
    have hr : AddMonoidAlgebra.of' k c.Q q ∈
        (prQ (ψ (c.w'.left (IsLocalRing.closedPoint k)))).asIdeal := by
      rw [hxy]; exact not_not.1 hq
    exact germ_appTop_mem_maximalIdeal prQ _ _ hr
  haveI := c.etale_ψ
  exact exists_mem_etale_of_perturb sU sM c.ψ ψ h₀ hψsM c.w'.left hp hxy gfam hSd hgm hgψ

end MMP
