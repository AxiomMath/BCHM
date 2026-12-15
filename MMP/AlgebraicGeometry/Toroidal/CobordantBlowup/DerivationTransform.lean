module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebra
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealDerivation
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.RingTheory.Derivation.Radical
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionAux
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealCoherentAux
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.EulerDerivationLog
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp

/-!
# Transformed derivations on a cobordant blow-up

Let `k` be a field of characteristic zero, let `B` be a `k`-scheme with a divisor `D_B`, and let
`(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`). Let `K` be an ideal sheaf on `W` and
`d` a natural number such that `J = K^{1/d}` is a centre on `W` (`IsToroidalCentre`), and let
`σ : W' ⟶ W` be its cobordant blow-up, with exceptional coordinate `s` (`IsCobordantBlowup`) and
boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`, so that `(W', D_{W'}, f ∘ σ)` is also log smooth
(`IsCobordantBlowup.isLogSmoothOver`). Let `∂` be a logarithmic derivation of `W` relative to `B`
over an open `W₀ ⊆ W` (`IsLogDerivation`), and extend it to `𝒪_{W₀}[s, s⁻¹]` by `∂(s) = 0`. Then
the derivation `s∂`, which sends `∑ₙ gₙ sⁿ` to `∑ₙ ∂(gₙ) sⁿ⁺¹`, maps the Rees algebra
`A(J)|_{W₀}` (`weightedReesAlgebra`) into itself, and induces a logarithmic derivation of `W'`
relative to `B` over `σ⁻¹(W₀)`: it kills `s` and sends `σ^* g` to `s · σ^*(∂ g)`.

## Main results

* `IsCobordantBlowup.exists_isLogDerivation_transform`: `s∂` preserves `A(J)(U)` for every affine
  open `U ⊆ W₀`, and there is a logarithmic derivation of `W'` over `σ⁻¹(W₀)`, along `D_{W'}` and
  relative to `f ∘ σ`, which kills `s` and sends `σ^* g` to `s · σ^*(∂ g)`.

## Implementation notes

* Over an affine open `U ⊆ W₀`, the Laurent variable of `Γ(W, U)[T;T⁻¹]` is `T = s`, and `s∂` is
  the map `∑ₙ gₙ Tⁿ ↦ ∑ₙ ∂(gₙ) Tⁿ⁺¹`. The value `∂(g)` of a section `g ∈ Γ(W, U)` is computed on
  the open subscheme `W₀` and transported back to `U = W₀ ∩ U`.
* The induced derivation of `𝒪_{W'}` is characterised by its values `0` on `s` and
  `s · σ^*(∂ g)` on the pullbacks `σ^* g`; it is the transformed derivation `s∂` of `∂`. These
  values determine a derivation of `𝒪_{W'}`, since `W'` is covered by localisations of the rings
  `A(J)(U)`, whose elements are sums of `g s^{-e}` with `s^e · g s^{-e} = σ^* g`, and `s` is a
  non-zero-divisor on `W'`.
* The base field is any field `k` of characteristic zero, rather than `ℂ` as in [ATW_relative].
  Characteristic zero gives that a derivation preserving an ideal preserves its radical, and that
  logarithmic derivatives lower the weight of the sections of a centre
  (`IsToroidalCentre.logDerivativeIdeal_weightedSectionIdeal_le`).

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory AlgebraicGeometry Opposite LaurentPolynomial

universe u

namespace MMP

namespace CbDerivExtAux

section Laurent

variable {R : Type*} [CommRing R]

private noncomputable def coeffHom : R[T;T⁻¹] →+ (ℤ →₀ R) where
  toFun x := x.coeff
  map_zero' := by simp
  map_add' x y := AddMonoidAlgebra.coeff_add x y

private noncomputable def laurentAdd (D : Derivation ℤ R R) : R[T;T⁻¹] →+ R[T;T⁻¹] :=
  (Finsupp.liftAddHom (fun n : ℤ => (AddMonoidAlgebra.singleAddHom (n + 1)).comp
    D.toLinearMap.toAddMonoidHom)).comp coeffHom

private theorem laurentAdd_apply (D : Derivation ℤ R R) (x : R[T;T⁻¹]) :
    laurentAdd D x = ∑ n ∈ x.coeff.support, AddMonoidAlgebra.single (n + 1) (D (x.coeff n)) := by
  simp only [laurentAdd, AddMonoidHom.comp_apply, Finsupp.liftAddHom_apply, Finsupp.sum]
  rfl

private theorem laurentAdd_single (D : Derivation ℤ R R) (a : ℤ) (r : R) :
    laurentAdd D (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single (a + 1) (D r) := by
  rw [laurentAdd_apply, AddMonoidAlgebra.coeff_single]
  by_cases hr : r = 0
  · subst hr; simp
  · rw [Finsupp.support_single_ne_zero _ hr]; simp

private theorem laurentAdd_mul (D : Derivation ℤ R R) (x y : R[T;T⁻¹]) :
    laurentAdd D (x * y) = x * laurentAdd D y + y * laurentAdd D x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add]; ring
  | single a r =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add]; ring
    | single b r' =>
      rw [AddMonoidAlgebra.single_mul_single, laurentAdd_single, laurentAdd_single,
        laurentAdd_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        D.leibniz]
      simp only [smul_eq_mul]
      have e1 : a + (b + 1) = a + b + 1 := by ring
      have e2 : b + (a + 1) = a + b + 1 := by ring
      rw [e1, e2, AddMonoidAlgebra.single_add]

/-- The derivation `s∂` of `R[T;T⁻¹]`: `∑ gₙ Tⁿ ↦ ∑ ∂(gₙ) Tⁿ⁺¹`. -/
private noncomputable def laurentDer (D : Derivation ℤ R R) : Derivation ℤ R[T;T⁻¹] R[T;T⁻¹] :=
  Derivation.mk' (laurentAdd D).toIntLinearMap (fun x y => by
    simpa using laurentAdd_mul D x y)

private theorem laurentDer_apply (D : Derivation ℤ R R) (x : R[T;T⁻¹]) :
    laurentDer D x = ∑ n ∈ x.coeff.support, AddMonoidAlgebra.single (n + 1) (D (x.coeff n)) :=
  laurentAdd_apply D x

private theorem laurentDer_single (D : Derivation ℤ R R) (a : ℤ) (r : R) :
    laurentDer D (AddMonoidAlgebra.single a r) = AddMonoidAlgebra.single (a + 1) (D r) :=
  laurentAdd_single D a r

private theorem laurentDer_C (D : Derivation ℤ R R) (r : R) :
    laurentDer D (C r) = C (D r) * T 1 := by
  have := laurentDer_single D 0 r
  rw [single_eq_C_mul_T, single_eq_C_mul_T] at this
  simpa using this

private theorem laurentDer_T (D : Derivation ℤ R R) (n : ℤ) : laurentDer D (T n) = 0 := by
  have := laurentDer_single D n 1
  rw [single_eq_C_mul_T] at this
  simpa using this

private theorem coeff_laurentDer (D : Derivation ℤ R R) (x : R[T;T⁻¹]) (m : ℤ) :
    (laurentDer D x).coeff (m + 1) = D (x.coeff m) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [(laurentDer D).map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [hx, hy, (D).map_add]
  | single a r =>
    rw [laurentDer_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases h : a = m
    · subst h; simp
    · have : ¬ (a + 1 = m + 1) := by omega
      simp [Finsupp.single_apply, h, this]

end Laurent

section KRing

variable {R : Type*} [CommRing R] (dR : Derivation ℤ R R) (A : Subalgebra R R[T;T⁻¹])
  (hstab : ∀ a ∈ A, laurentDer dR a ∈ A)

/-- The restriction of `s∂` to a stable subalgebra. -/
private noncomputable def subDer : Derivation ℤ A A :=
  Derivation.mk' (AddMonoidHom.mk' (fun a : A => (⟨laurentDer dR a, hstab a a.2⟩ : A))
    (fun a b => Subtype.ext (by simp))).toIntLinearMap (fun a b => Subtype.ext (by
      show laurentDer dR ((a * b : A) : R[T;T⁻¹]) = _
      simp [Derivation.leibniz]))

private theorem subDer_coe (a : A) : ((subDer dR A hstab a : A) : R[T;T⁻¹]) = laurentDer dR a := rfl

variable {dR A hstab}

private theorem subDer_algebraMap (x0 : A) (hx0 : (x0 : R[T;T⁻¹]) = T 1) (g : R) :
    subDer dR A hstab (algebraMap R A g) = algebraMap R A (dR g) * x0 := by
  apply Subtype.ext
  rw [subDer_coe]
  simp only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, hx0]
  have : (algebraMap R R[T;T⁻¹]) g = LaurentPolynomial.C g := rfl
  rw [this, laurentDer_C]
  rfl

private theorem subDer_x0 (x0 : A) (hx0 : (x0 : R[T;T⁻¹]) = T 1) : subDer dR A hstab x0 = 0 := by
  apply Subtype.ext
  rw [subDer_coe, hx0, laurentDer_T]
  rfl

private theorem toLaurent_eq_aeval (p : Polynomial R) :
    Polynomial.toLaurent p = Polynomial.aeval (T 1 : R[T;T⁻¹]) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial]

/-- A derivation `D` of `B` kills `s` and sends `τ^* g` to `s τ^*(∂ g)` only if it extends `s∂`
along the chart `α : A → B`, provided `s` is a non-zero-divisor. -/
private theorem K_forward {B : Type*} [CommRing B] (x0 : A) (hx0 : (x0 : R[T;T⁻¹]) = T 1)
    (α : A →+* B) (τs : R →+* B) (hα : ∀ g, α (algebraMap R A g) = τs g)
    (sB : B) (hs : α x0 = sB) (hnzd : sB ∈ nonZeroDivisors B) (D : Derivation ℤ B B)
    (hD0 : D sB = 0) (hDg : ∀ g, D (τs g) = sB * τs (dR g)) (a : A) :
    D (α a) = α (subDer dR A hstab a) := by
  have hQ : ∀ b ∈ Algebra.adjoin R ({x0} : Set A), D (α b) = α (subDer dR A hstab b) := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx, subDer_x0 x0 hx0, hs, hD0, map_zero]
    | algebraMap g =>
      rw [subDer_algebraMap x0 hx0, hα, hDg, map_mul, hα, hs, mul_comm]
    | add x y _ _ hx hy =>
      rw [α.map_add, D.map_add, (subDer dR A hstab).map_add, α.map_add, hx, hy]
    | mul x y _ _ hx hy =>
      rw [α.map_mul, D.leibniz, (subDer dR A hstab).leibniz]
      simp only [smul_eq_mul, α.map_add, α.map_mul]
      rw [hx, hy]
  obtain ⟨N, f', hf'⟩ := LaurentPolynomial.exists_T_pow (a : R[T;T⁻¹])
  set b : A := Polynomial.aeval x0 f' with hb
  have hbmem : b ∈ Algebra.adjoin R ({x0} : Set A) := Polynomial.aeval_mem_adjoin_singleton R x0
  have hbcoe : (b : R[T;T⁻¹]) = (a : R[T;T⁻¹]) * T N := by
    have e1 : (b : R[T;T⁻¹]) = Polynomial.aeval (T 1 : R[T;T⁻¹]) f' := by
      rw [← hx0]; exact (Polynomial.aeval_algHom_apply A.val x0 f').symm
    rw [e1, ← toLaurent_eq_aeval, hf']
  have hba : b = a * x0 ^ N := by
    apply Subtype.ext
    rw [hbcoe, Subalgebra.coe_mul, Subalgebra.coe_pow, hx0, T_pow, mul_one]
  have h1 := hQ b hbmem
  have hΔ : subDer dR A hstab (a * x0 ^ N) = x0 ^ N * subDer dR A hstab a := by
    rw [(subDer dR A hstab).leibniz, (subDer dR A hstab).leibniz_pow, subDer_x0 x0 hx0]
    simp [mul_comm]
  have hD : D (α a * sB ^ N) = sB ^ N * D (α a) := by
    rw [D.leibniz, D.leibniz_pow, hD0]
    simp [mul_comm]
  rw [hba, hΔ, α.map_mul, α.map_mul, α.map_pow, hs, hD] at h1
  have : (D (α a) - α (subDer dR A hstab a)) * sB ^ N = 0 := by
    linear_combination h1
  have h2 := (mem_nonZeroDivisors_iff.1 (pow_mem hnzd N)).2 _ this
  exact sub_eq_zero.1 h2

private theorem K_backward {B : Type*} [CommRing B] (x0 : A) (hx0 : (x0 : R[T;T⁻¹]) = T 1)
    (α : A →+* B) (τs : R →+* B) (hα : ∀ g, α (algebraMap R A g) = τs g)
    (sB : B) (hs : α x0 = sB) (D : Derivation ℤ B B)
    (h : ∀ a : A, D (α a) = α (subDer dR A hstab a)) :
    D sB = 0 ∧ ∀ g, D (τs g) = sB * τs (dR g) := by
  refine ⟨?_, fun g => ?_⟩
  · rw [← hs, h, subDer_x0 x0 hx0, map_zero]
  · rw [← hα, h, subDer_algebraMap x0 hx0, map_mul, hα, hs, mul_comm]

end KRing

section Glue

open Helpers_lem_tzn1_etale_derivations

variable {X : Scheme.{u}}

/-- `t` is the extension of the section `s` over `W`: on every affine open `P ⊆ W` carrying a
good local derivation `D`, the restriction of `t` is `D` applied to the restriction of `s`. -/
private def GExtRel (Good : ∀ P : X.Opens, Derivation ℤ Γ(X, P) Γ(X, P) → Prop)
    (W : X.Opens) (s t : Γ(X, W)) : Prop :=
  ∀ (P : X.Opens) (_ : IsAffineOpen P) (h : P ≤ W) (D : Derivation ℤ Γ(X, P) Γ(X, P)),
    Good P D → resMap h t = D (resMap h s)

variable (Good : ∀ P : X.Opens, Derivation ℤ Γ(X, P) Γ(X, P) → Prop)
  (loc : ∀ (x : X) (O : X.Opens), x ∈ O → ∃ P : X.Opens, IsAffineOpen P ∧ x ∈ P ∧ P ≤ O ∧
    ∃ D, Good P D)
  (cmp : ∀ (P P' : X.Opens), IsAffineOpen P → IsAffineOpen P' → ∀ (h : P' ≤ P)
    (D : Derivation ℤ Γ(X, P) Γ(X, P)) (D' : Derivation ℤ Γ(X, P') Γ(X, P')), Good P D →
    Good P' D' → ∀ a, resMap h (D a) = D' (resMap h a))

include loc in
private theorem gExtRel_unique {W : X.Opens} {s t t' : Γ(X, W)} (h : GExtRel Good W s t)
    (h' : GExtRel Good W s t') : t = t' := by
  apply ext_of_local
  intro y hy
  obtain ⟨P, hP, hyP, hPW, D, hD⟩ := loc y W hy
  exact ⟨P, hPW, hyP, by rw [h P hP hPW D hD, h' P hP hPW D hD]⟩

include loc cmp in
private theorem gExtRel_exists (W : X.Opens) (s : Γ(X, W)) : ∃ t, GExtRel Good W s t := by
  have : ∀ x : W, ∃ P : X.Opens, IsAffineOpen P ∧ (x : X) ∈ P ∧ P ≤ W ∧ ∃ D, Good P D :=
    fun x => loc x W x.2
  choose P hP hx hPW hD using this
  choose D hD using hD
  let sf : ∀ x : W, Γ(X, P x) := fun x => D x (resMap (hPW x) s)
  have hcomp : TopCat.Presheaf.IsCompatible X.presheaf P sf := by
    intro x y
    show resMap inf_le_left (sf x) = resMap inf_le_right (sf y)
    apply ext_of_local
    intro z hz
    obtain ⟨Q, hQ, hzQ, hQle, E, hE⟩ := loc z _ hz
    refine ⟨Q, hQle, hzQ, ?_⟩
    rw [resMap_comp, resMap_comp]
    simp only [sf]
    rw [cmp _ _ (hP x) hQ (hQle.trans inf_le_left) _ _ (hD x) hE,
      cmp _ _ (hP y) hQ (hQle.trans inf_le_right) _ _ (hD y) hE, resMap_comp, resMap_comp]
  obtain ⟨t, ht'⟩ : ∃ t : Γ(X, W), ∀ x, resMap (hPW x) t = sf x := by
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf P W
      (fun x => homOfLE (hPW x)) (fun y hy => TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩) sf hcomp
    exact ⟨t, ht⟩
  refine ⟨t, fun Q hQ hQW E hE => ?_⟩
  apply ext_of_local
  intro z hz
  obtain ⟨Q', hQ', hzQ', hQ'le, E', hE'⟩ := loc z (Q ⊓ P ⟨z, hQW hz⟩) ⟨hz, hx ⟨z, hQW hz⟩⟩
  refine ⟨Q', hQ'le.trans inf_le_left, hzQ', ?_⟩
  have e1 : resMap (hQ'le.trans inf_le_left) (resMap hQW t) =
      resMap (hQ'le.trans inf_le_right) (resMap (hPW ⟨z, hQW hz⟩) t) := by
    rw [resMap_comp, resMap_comp]
  rw [e1, ht' ⟨z, hQW hz⟩]
  simp only [sf]
  rw [cmp _ _ (hP _) hQ' (hQ'le.trans inf_le_right) _ _ (hD _) hE',
    cmp _ _ hQ hQ' (hQ'le.trans inf_le_left) _ _ hE hE']
  simp only [resMap_comp]

include loc cmp in
/-- Local derivations satisfying a compatible local existence condition glue to a family of
derivations of all the rings of sections. -/
private theorem exists_family_of_local :
    ∃ δ : ∀ V : X.Opens, Derivation ℤ Γ(X, V) Γ(X, V),
      (∀ (V V' : X.Opens) (h : V' ≤ V) (a : Γ(X, V)), resMap h (δ V a) = δ V' (resMap h a)) ∧
      ∀ (P : X.Opens), IsAffineOpen P → ∀ D, Good P D → δ P = D := by
  have H : ∀ (W : X.Opens) (s : Γ(X, W)), ∃! t, GExtRel Good W s t := fun W s => by
    obtain ⟨t, ht⟩ := gExtRel_exists Good loc cmp W s
    exact ⟨t, ht, fun t' h' => gExtRel_unique Good loc h' ht⟩
  choose t ht hu using H
  have hadd : ∀ (W : X.Opens) (a b : Γ(X, W)), t W (a + b) = t W a + t W b := fun W a b =>
    (hu W (a + b) (t W a + t W b) (fun P hP h D hD => by
      rw [(resMap h).map_add, (resMap h).map_add, D.map_add, ht W a P hP h D hD,
        ht W b P hP h D hD])).symm
  have hmul : ∀ (W : X.Opens) (a b : Γ(X, W)), t W (a * b) = a * t W b + b * t W a := fun W a b =>
    (hu W (a * b) (a * t W b + b * t W a) (fun P hP h D hD => by
      rw [(resMap h).map_add, (resMap h).map_mul, (resMap h).map_mul, (resMap h).map_mul,
        D.leibniz, ht W a P hP h D hD, ht W b P hP h D hD, smul_eq_mul, smul_eq_mul])).symm
  refine ⟨fun V => Derivation.mk' (AddMonoidHom.mk' (t V) (hadd V)).toIntLinearMap
    (fun a b => by
      show t V (a * b) = a • t V b + b • t V a
      rw [smul_eq_mul, smul_eq_mul]
      exact hmul V a b), ?_, ?_⟩
  · intro V V' h a
    show resMap h (t V a) = t V' (resMap h a)
    refine (hu V' (resMap h a) (resMap h (t V a)) (fun P hP h' D hD => ?_))
    rw [resMap_comp, ht V a P hP (h'.trans h) D hD, resMap_comp]
  · intro P hP D hD
    ext a
    show t P a = D a
    symm
    refine hu P a (D a) (fun Q hQ h' E hE => ?_)
    exact cmp P Q hP hQ h' D E hD hE a

end Glue

section Transfer

open Helpers_lem_tzn1_etale_derivations

private theorem ring_transfer {G C : Type*} [CommRing G] [CommRing C] (d : Derivation ℤ G G)
    (ψ : G →+* C) (E : Derivation ℤ C C) (sQ : C) (f x₀ x₁ : G) (n : ℕ)
    (hx : x₁ * f ^ n = x₀) (hu : IsUnit (ψ f)) (hEf : E (ψ f) = sQ * ψ (d f))
    (hE0 : E (ψ x₀) = sQ * ψ (d x₀)) : E (ψ x₁) = sQ * ψ (d x₁) := by
  have h1 : d x₀ = x₁ * (n * f ^ (n - 1) * d f) + f ^ n * d x₁ := by
    rw [← hx, d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  have h2 : E (ψ x₀) = ψ x₁ * (n * ψ f ^ (n - 1) * E (ψ f)) + ψ f ^ n * E (ψ x₁) := by
    rw [← hx, map_mul, map_pow, E.leibniz, E.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  rw [h1] at hE0
  simp only [map_add, map_mul, map_pow, map_natCast] at hE0
  rw [hEf] at h2
  have h3 : ψ f ^ n * (E (ψ x₁) - sQ * ψ (d x₁)) = 0 := by
    linear_combination h2.symm.trans hE0
  have h4 := (hu.pow n).mul_right_eq_zero.1 h3
  exact sub_eq_zero.1 h4

variable {X W : Scheme.{u}} (τ : X ⟶ W) (sX : Γ(X, ⊤)) (W₀ : W.Opens)
  (dd : ∀ U : W.Opens, U ≤ W₀ → Derivation ℤ Γ(W, U) Γ(W, U))

/-- The restriction of the global section `s` to `P`. -/
private noncomputable abbrev sRes (P : X.Opens) : Γ(X, P) := resMap (le_top : P ≤ ⊤) sX

/-- A good local derivation on `P`: it kills `s` and sends `τ^* g` to `s τ^*(∂ g)`. -/
private def IsGoodAt (P : X.Opens) (D : Derivation ℤ Γ(X, P) Γ(X, P)) : Prop :=
  D (sRes sX P) = 0 ∧ ∀ (U : W.Opens) (hU : U ≤ W₀) (hP : P ≤ τ ⁻¹ᵁ U) (g : Γ(W, U)),
    D (τ.appLE U P hP g) = sRes sX P * τ.appLE U P hP (dd U hU g)

variable {τ sX W₀ dd}

private theorem good_transfer
    (hdd : ∀ {U U' : W.Opens} (hU : U ≤ W₀) (h : U' ≤ U) (g : Γ(W, U)),
      resMap h (dd U hU g) = dd U' (h.trans hU) (resMap h g))
    {P : X.Opens} (hP : IsAffineOpen P) {U₀ : W.Opens} (hU₀ : IsAffineOpen U₀)
    (hU₀W : U₀ ≤ W₀) (hP₀ : P ≤ τ ⁻¹ᵁ U₀) (D : Derivation ℤ Γ(X, P) Γ(X, P))
    (hg0 : ∀ g : Γ(W, U₀), D (τ.appLE U₀ P hP₀ g) =
      sRes sX P * τ.appLE U₀ P hP₀ (dd U₀ hU₀W g))
    (U₁ : W.Opens) (hU₁ : U₁ ≤ W₀) (hP₁ : P ≤ τ ⁻¹ᵁ U₁) (g₁ : Γ(W, U₁)) :
    D (τ.appLE U₁ P hP₁ g₁) = sRes sX P * τ.appLE U₁ P hP₁ (dd U₁ hU₁ g₁) := by
  apply ext_of_local
  intro y hy
  obtain ⟨f, hfU₁, hyf⟩ := hU₀.exists_basicOpen_le (V := U₁) ⟨τ y, hP₁ hy⟩ (hP₀ hy)
  set B := W.basicOpen f with hB
  have hBU₀ : B ≤ U₀ := W.basicOpen_le f
  set F : Γ(X, P) := τ.appLE U₀ P hP₀ f with hF
  have hQeq : X.basicOpen F = P ⊓ τ ⁻¹ᵁ B := by
    have : F = X.presheaf.map (homOfLE hP₀).op (τ.app U₀ f) := rfl
    rw [this, Scheme.basicOpen_res, hB, Scheme.preimage_basicOpen]
  set Q := X.basicOpen F with hQ
  have hQP : Q ≤ P := X.basicOpen_le F
  have hQaff : IsAffineOpen Q := hP.basicOpen F
  have hQB : Q ≤ τ ⁻¹ᵁ B := hQeq ▸ inf_le_right
  have hyQ : y ∈ Q := by
    rw [hQeq]; exact ⟨hy, hyf⟩
  refine ⟨Q, hQP, hyQ, ?_⟩
  obtain ⟨E, hE⟩ := exists_derivation_of_etale (resMap hQP) (etale_res hP hQaff hQP) D
  have hBW₀ : B ≤ W₀ := hBU₀.trans hU₀W
  have hBU₁ : B ≤ U₁ := hfU₁
  let ψ : Γ(W, B) →+* Γ(X, Q) := (τ.appLE B Q hQB).hom
  let ρ : Γ(X, P) →+* Γ(X, Q) := resMap hQP
  have hψ : ∀ (U : W.Opens) (hBU : B ≤ U) (hPU : P ≤ τ ⁻¹ᵁ U) (g : Γ(W, U)),
      ψ (resMap hBU g) = ρ (τ.appLE U P hPU g) := by
    intro U hBU hPU g
    show τ.appLE B Q hQB (resMap hBU g) = resMap hQP (τ.appLE U P hPU g)
    rw [appLE_resMap τ hQB hBU g, resMap_appLE τ hPU hQP g]
  have hρs : ρ (sRes sX P) = sRes sX Q := resMap_comp _ _ _
  have key : ∀ g : Γ(W, U₀), E (ψ (resMap hBU₀ g)) =
      sRes sX Q * ψ (dd B hBW₀ (resMap hBU₀ g)) := by
    intro g
    rw [hψ U₀ hBU₀ hP₀ g, hE, hg0 g, map_mul, hρs, ← hdd hU₀W hBU₀ g,
      hψ U₀ hBU₀ hP₀ (dd U₀ hU₀W g)]
  haveI := hU₀.isLocalization_basicOpen f
  obtain ⟨n, g₀, hn⟩ := IsLocalization.Away.surj f (resMap hBU₁ g₁ : Γ(W, W.basicOpen f))
  have hu : IsUnit (ψ (resMap hBU₀ f)) := by
    rw [hψ U₀ hBU₀ hP₀ f]
    exact RingedSpace.isUnit_res_basicOpen X.toRingedSpace F
  have := ring_transfer (dd B hBW₀) ψ E (sRes sX Q) (resMap hBU₀ f) (resMap hBU₀ g₀)
    (resMap hBU₁ g₁) n hn hu (key f) (key g₀)
  rw [hψ U₁ hBU₁ hP₁ g₁, hE, ← hdd hU₁ hBU₁ g₁, hψ U₁ hBU₁ hP₁ (dd U₁ hU₁ g₁)] at this
  rw [← hρs, ← map_mul] at this
  exact this

end Transfer

section Family

open Helpers_lem_tzn1_etale_derivations

variable {X W : Scheme.{u}} (τ : X ⟶ W) (sX : Γ(X, ⊤)) (W₀ : W.Opens)
  (dd : ∀ U : W.Opens, U ≤ W₀ → Derivation ℤ Γ(W, U) Γ(W, U))

/-- Chart data over an open `U`: the subalgebra `A(J)(U)` of `Γ(W,U)[T;T⁻¹]` stable under `s∂`,
with étale maps `A → Γ(X, P)` for the affine opens `P ⊆ τ⁻¹ U`. -/
private structure ChartData (U : W.Opens) (dU : Derivation ℤ Γ(W, U) Γ(W, U)) where
  A : Subalgebra Γ(W, U) Γ(W, U)[T;T⁻¹]
  hstab : ∀ a ∈ A, laurentDer dU a ∈ A
  x0 : A
  hx0 : (x0 : Γ(W, U)[T;T⁻¹]) = T 1
  α : ∀ P : X.Opens, IsAffineOpen P → P ≤ τ ⁻¹ᵁ U → (A →+* Γ(X, P))
  etale : ∀ P hP h, (α P hP h).Etale
  comp : ∀ (P P' : X.Opens) (hP : IsAffineOpen P) (hP' : IsAffineOpen P') (h : P ≤ τ ⁻¹ᵁ U)
    (h' : P' ≤ τ ⁻¹ᵁ U) (hle : P' ≤ P) (a : A), α P' hP' h' a = resMap hle (α P hP h a)
  alg : ∀ P hP h g, α P hP h (algebraMap _ A g) = τ.appLE U P h g
  sx : ∀ P hP h, α P hP h x0 = sRes sX P

variable {τ sX W₀ dd}

/-- A good local derivation on a chartable affine open. -/
private def IsGoodC (P : X.Opens) (D : Derivation ℤ Γ(X, P) Γ(X, P)) : Prop :=
  (∃ U : W.Opens, IsAffineOpen U ∧ U ≤ W₀ ∧ P ≤ τ ⁻¹ᵁ U) ∧ IsGoodAt τ sX W₀ dd P D

private theorem loc_good
    (hdd : ∀ {U U' : W.Opens} (hU : U ≤ W₀) (h : U' ≤ U) (g : Γ(W, U)),
      resMap h (dd U hU g) = dd U' (h.trans hU) (resMap h g))
    (hcov : ∀ x : X, τ x ∈ W₀)
    (hchart : ∀ (U : W.Opens), IsAffineOpen U → ∀ (hU : U ≤ W₀),
      Nonempty (ChartData τ sX U (dd U hU)))
    (x : X) (O : X.Opens) (hx : x ∈ O) :
    ∃ P : X.Opens, IsAffineOpen P ∧ x ∈ P ∧ P ≤ O ∧
      ∃ D, IsGoodC (τ := τ) (sX := sX) (dd := dd) P D := by
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (x := τ x) (U := W₀) (hcov x)
  have hUW' : U ≤ W₀ := hUW
  obtain ⟨P, hP, hxP, hPle⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := O ⊓ τ ⁻¹ᵁ U)
    ⟨hx, hxU⟩
  have hPO : P ≤ O := fun a ha => (hPle ha).1
  have hPU : P ≤ τ ⁻¹ᵁ U := fun a ha => (hPle ha).2
  let c := (hchart U hU hUW').some
  obtain ⟨D, hD⟩ := exists_derivation_of_etale (c.α P hP hPU) (c.etale P hP hPU)
    (subDer (dd U hUW') c.A c.hstab)
  obtain ⟨hD0, hDg⟩ := K_backward c.x0 c.hx0 (c.α P hP hPU) (τ.appLE U P hPU).hom
    (fun g => c.alg P hP hPU g) (sRes sX P) (c.sx P hP hPU) D hD
  exact ⟨P, hP, hxP, hPO, D, ⟨U, hU, hUW', hPU⟩, hD0, fun U₁ hU₁ hP₁ g₁ =>
    good_transfer hdd hP hU hUW' hPU D hDg U₁ hU₁ hP₁ g₁⟩

private theorem cmp_good
    (hnzd : ∀ P : X.Opens, sRes sX P ∈ nonZeroDivisors Γ(X, P))
    (hchart : ∀ (U : W.Opens), IsAffineOpen U → ∀ (hU : U ≤ W₀),
      Nonempty (ChartData τ sX U (dd U hU)))
    (P P' : X.Opens) (hP : IsAffineOpen P) (hP' : IsAffineOpen P') (h : P' ≤ P)
    (D : Derivation ℤ Γ(X, P) Γ(X, P)) (D' : Derivation ℤ Γ(X, P') Γ(X, P'))
    (hD : IsGoodC (τ := τ) (sX := sX) (dd := dd) P D)
    (hD' : IsGoodC (τ := τ) (sX := sX) (dd := dd) P' D') (a : Γ(X, P)) :
    resMap h (D a) = D' (resMap h a) := by
  obtain ⟨⟨U, hU, hUW, hPU⟩, hD0, hDg⟩ := hD
  obtain ⟨-, hD'0, hD'g⟩ := hD'
  have hP'U : P' ≤ τ ⁻¹ᵁ U := h.trans hPU
  let c := (hchart U hU hUW).some
  have key := eq_of_etale (c.α P hP hPU) (resMap h) (c.etale P hP hPU)
    ((resMap h).toAddMonoidHom.comp D.toLinearMap.toAddMonoidHom)
    (D'.toLinearMap.toAddMonoidHom.comp (resMap h).toAddMonoidHom)
    (fun x y => by simp [D.leibniz]) (fun x y => by simp [D'.leibniz]) (fun b => by
      show resMap h (D (c.α P hP hPU b)) = D' (resMap h (c.α P hP hPU b))
      have e1 := K_forward (hstab := c.hstab) c.x0 c.hx0 (c.α P hP hPU) (τ.appLE U P hPU).hom
        (fun g => c.alg P hP hPU g) (sRes sX P) (c.sx P hP hPU) (hnzd P) D hD0
        (fun g => hDg U hUW hPU g) b
      have e2 := K_forward (hstab := c.hstab) c.x0 c.hx0 (c.α P' hP' hP'U) (τ.appLE U P' hP'U).hom
          (fun g => c.alg P' hP' hP'U g) (sRes sX P') (c.sx P' hP' hP'U) (hnzd P') D' hD'0
          (fun g => hD'g U hUW hP'U g) b
      rw [e1, ← c.comp P P' hP hP' hPU hP'U h, ← c.comp P P' hP hP' hPU hP'U h b, e2])
  exact DFunLike.congr_fun key a

/-- The glued family of derivations of `𝒪_X` with the two defining properties: it kills `s` and
sends `τ^* g` to `s τ^*(∂ g)`. -/
private theorem exists_good_family
    (hdd : ∀ {U U' : W.Opens} (hU : U ≤ W₀) (h : U' ≤ U) (g : Γ(W, U)),
      resMap h (dd U hU g) = dd U' (h.trans hU) (resMap h g))
    (hcov : ∀ x : X, τ x ∈ W₀)
    (hnzd : ∀ P : X.Opens, sRes sX P ∈ nonZeroDivisors Γ(X, P))
    (hchart : ∀ (U : W.Opens), IsAffineOpen U → ∀ (hU : U ≤ W₀),
      Nonempty (ChartData τ sX U (dd U hU))) :
    ∃ δ : ∀ V : X.Opens, Derivation ℤ Γ(X, V) Γ(X, V),
      (∀ (V V' : X.Opens) (h : V' ≤ V) (a : Γ(X, V)), resMap h (δ V a) = δ V' (resMap h a)) ∧
      (∀ V, δ V (sRes sX V) = 0) ∧
      ∀ (V : X.Opens) (U : W.Opens) (hU : U ≤ W₀) (hUV : V ≤ τ ⁻¹ᵁ U) (g : Γ(W, U)),
        δ V (τ.appLE U V hUV g) = sRes sX V * τ.appLE U V hUV (dd U hU g) := by
  obtain ⟨δ, hδ, hδP⟩ := exists_family_of_local
    (fun P D => IsGoodC (τ := τ) (sX := sX) (dd := dd) P D) (loc_good hdd hcov hchart)
    (fun P P' hP hP' h D D' hD hD' a => cmp_good hnzd hchart P P' hP hP' h D D' hD hD' a)
  refine ⟨δ, hδ, fun V => ?_, fun V U hU hUV g => ?_⟩
  · apply ext_of_local
    intro y hy
    obtain ⟨P, hP, hyP, hPV, D, hD⟩ := loc_good hdd hcov hchart y V hy
    refine ⟨P, hPV, hyP, ?_⟩
    rw [hδ V P hPV, map_zero]
    have h1 : resMap hPV (sRes sX V) = sRes sX P := resMap_comp _ _ _
    rw [h1, hδP P hP D hD]
    exact hD.2.1
  · apply ext_of_local
    intro y hy
    obtain ⟨P, hP, hyP, hPV, D, hD⟩ := loc_good hdd hcov hchart y V hy
    refine ⟨P, hPV, hyP, ?_⟩
    have h1 : resMap hPV (sRes sX V) = sRes sX P := resMap_comp _ _ _
    rw [hδ V P hPV, (resMap hPV).map_mul, h1, resMap_appLE τ hUV hPV g,
      resMap_appLE τ hUV hPV (dd U hU g), hδP P hP D hD, hD.2.2 U hU (hPV.trans hUV) g]

end Family

section Action

open Helpers_lem_tzn1_mk_derivative_ideal_coherent

variable {W : Scheme.{u}}

private theorem imgle (W₀ : W.Opens) (U : W.Opens) : W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ U) ≤ U := by
  rintro _ ⟨z, hz, rfl⟩; exact hz

private theorem appIso_inv_app' {W₀ : W.Opens} (U : W.Opens) (z : Γ(W, U)) :
    (W₀.ι.appIso (W₀.ι ⁻¹ᵁ U)).inv (W₀.ι.app U z) =
      W.presheaf.map (homOfLE (imgle W₀ U)).op z := by
  have hle : (W₀.ι ⁻¹ᵁ U) ≤ W₀.ι ⁻¹ᵁ (W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ U)) :=
    (W₀.ι.preimage_image_eq _).ge
  have h1 : (W₀.ι.appIso (W₀.ι ⁻¹ᵁ U)).hom (W.presheaf.map (homOfLE (imgle W₀ U)).op z) =
      W₀.ι.app U z := by
    rw [Scheme.Hom.appIso_hom']
    show W₀.toScheme.presheaf.map (homOfLE hle).op
      (W₀.ι.app (W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ U)) (W.presheaf.map (homOfLE (imgle W₀ U)).op z)) = _
    rw [app_rs]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp,
      Subsingleton.elim (homOfLE hle ≫ homOfLE (W₀.ι.preimage_mono (imgle W₀ U))) (𝟙 _), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  rw [← h1]
  exact Iso.hom_inv_id_apply _ _

/-- The action of a local derivation on the sections over an open `U ⊆ W₀` is a derivation. -/
private noncomputable def ddDer {B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (D : Der f W₀)
    (U : W.Opens) (hU : U ≤ W₀) : Derivation ℤ Γ(W, U) Γ(W, U) :=
  Derivation.mk' (AddMonoidHom.mk' (act D U hU) (act_add D hU)).toIntLinearMap (fun a b => by
    show act D U hU (a * b) = a • act D U hU b + b • act D U hU a
    rw [act_mul, smul_eq_mul, smul_eq_mul])

private theorem ddDer_apply {B : Scheme.{u}} {f : W ⟶ B} {W₀ : W.Opens} (D : Der f W₀)
    (U : W.Opens) (hU : U ≤ W₀) (g : Γ(W, U)) : ddDer D U hU g = act D U hU g := rfl

variable {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData}

/-- A logarithmic derivation sends sections of an ideal sheaf `I` into the derivative ideal
`𝒟^{(≤ 1)}(I)`. -/
private theorem act_mem_logDerivativeIdeal (hW : IsLogSmoothOver sB DB f DW) {W₀ : W.Opens}
    (D : Der f W₀) (hD : IsLogDerivation (DW.comap W₀.ι) D) (I : W.IdealSheafData)
    (U : W.affineOpens) (hU : U.1 ≤ W₀) {x : Γ(W, U.1)} (hx : x ∈ I.ideal U) :
    act D U.1 hU x ∈ (logDerivativeIdeal f DW 1 I).ideal U := by
  have hIn : DerivCompAux.InS f DW 1 I (logDerivativeIdeal f DW 1 I) := by
    rw [DerivCompAux.logDerivativeIdeal_eq_Qsheaf hW I 1]
    exact DerivCompAux.Qsheaf_mem hW I 1
  let V : W₀.toScheme.affineOpens := ⟨W₀.ι ⁻¹ᵁ U.1,
    U.2.preimage_of_isOpenImmersion W₀.ι (by rwa [Scheme.Opens.opensRange_ι])⟩
  have hg : W₀.ι.app U.1 x ∈ (I.comap W₀.ι).ideal V := by
    rw [mem_comap_iff, appIso_inv_app']
    rw [← I.map_ideal (U := imgAff W₀ V) (V := U) (imgle W₀ U.1)]
    exact Ideal.mem_map_of_mem _ hx
  have h2 := hIn W₀ [D] (le_of_eq List.length_singleton) (by
    intro δ hδ
    simp only [List.mem_singleton] at hδ
    subst hδ
    exact ⟨Set.mem_univ _, hD⟩) V _ hg
  simp only [List.foldr_cons, List.foldr_nil] at h2
  rw [mem_comap_iff] at h2
  rw [← (logDerivativeIdeal f DW 1 I).map_ideal (U := U) (V := imgAff W₀ V)
    (le_image_preimage hU)]
  exact Ideal.mem_map_of_mem _ h2

/-- The derivation `s∂` preserves the Rees algebra. -/
private theorem laurentDer_mem_weightedReesAlgebra {K : W.IdealSheafData} {d : ℕ}
    (hW : IsLogSmoothOver sB DB f DW) (hK : IsToroidalCentre sB DB f DW K d) [CharZero k]
    {W₀ : W.Opens} (D : Der f W₀) (hD : IsLogDerivation (DW.comap W₀.ι) D)
    (U : W.affineOpens) (hU : U.1 ≤ W₀) {g : Γ(W, U.1)[T;T⁻¹]}
    (hg : g ∈ weightedReesAlgebra K d U) :
    laurentDer (ddDer D U.1 hU) g ∈ weightedReesAlgebra K d U := by
  intro e
  have h1 : (-e : ℤ) = (-(e + 1)) + 1 := by ring
  rw [h1, coeff_laurentDer, ddDer_apply]
  have h2 := hg (e + 1)
  have h3 := act_mem_logDerivativeIdeal hW D hD (weightedSectionIdeal K d (e + 1)) U hU h2
  have h4 := IsToroidalCentre.logDerivativeIdeal_weightedSectionIdeal_le hW hK 1 (e + 1)
  have h5 : e + 1 - ((1 : ℕ) : ℤ) = e := by push_cast; ring
  rw [h5] at h4
  exact h4 U h3

end Action

section Geometry

open Helpers_lem_tzn1_etale_derivations Helpers_lem_tzn1_mk_derivative_ideal_coherent

private theorem chart_restrict {W W' X : Scheme.{u}} (σ : W' ⟶ W) (ι : X ⟶ W') [IsOpenImmersion ι]
    (U : W.affineOpens) {A : Type u} [CommRing A] [Algebra Γ(W, U.1) A]
    (j : (σ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A)) [IsOpenImmersion j]
    (hcomm : σ ∣_ U.1 ≫ U.2.isoSpec.hom =
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U.1) A)))
    (x0 : A) (s : Γ(W', ⊤))
    (hxs : j.appTop ((Scheme.ΓSpecIso (.of A)).inv x0) = (σ ⁻¹ᵁ U.1).ι.appTop s) :
    ∃ (j'' : ((ι ≫ σ) ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A)) (_ : IsOpenImmersion j''),
      (ι ≫ σ) ∣_ U.1 ≫ U.2.isoSpec.hom =
        j'' ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U.1) A)) ∧
      j''.appTop ((Scheme.ΓSpecIso (.of A)).inv x0) = ((ι ≫ σ) ⁻¹ᵁ U.1).ι.appTop (ι.appTop s) := by
  let q : (ι ⁻¹ᵁ σ ⁻¹ᵁ U.1).toScheme ⟶ (σ ⁻¹ᵁ U.1).toScheme := ι ∣_ (σ ⁻¹ᵁ U.1)
  haveI hq : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion (ι ∣_ (σ ⁻¹ᵁ U.1)))
  haveI hqj : IsOpenImmersion (q ≫ j) := inferInstance
  have key : q.appTop ((σ ⁻¹ᵁ U.1).ι.appTop s) = (ι ⁻¹ᵁ σ ⁻¹ᵁ U.1).ι.appTop (ι.appTop s) := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    have : q ≫ (σ ⁻¹ᵁ U.1).ι = (ι ⁻¹ᵁ σ ⁻¹ᵁ U.1).ι ≫ ι := morphismRestrict_ι ι (σ ⁻¹ᵁ U.1)
    rw [this, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  refine ⟨q ≫ j, hqj, ?_, ?_⟩
  · exact (congrArg (· ≫ U.2.isoSpec.hom) (morphismRestrict_comp ι σ U.1)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun m => (ι ∣_ (σ ⁻¹ᵁ U.1)) ≫ m) hcomm).trans (Category.assoc _ _ _).symm))
  · show (q ≫ j).appTop _ = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hxs]
    exact key

/-- The ring map `A → Γ(X, P)` induced by a chart `j` of `τ⁻¹ U` into `Spec A`. -/
private noncomputable def chartMap {X W : Scheme.{u}} (τ : X ⟶ W) (U : W.affineOpens) {A : Type u}
    [CommRing A] (j : (τ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A)) (P : X.Opens) (h : P ≤ τ ⁻¹ᵁ U.1) :
    A →+* Γ(X, P) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ (X.homOfLE h ≫ j).appTop ≫ P.topIso.hom).hom

private theorem chartMap_apply {X W : Scheme.{u}} (τ : X ⟶ W) (U : W.affineOpens) {A : Type u}
    [CommRing A] (j : (τ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A)) (P : X.Opens) (h : P ≤ τ ⁻¹ᵁ U.1)
    (a : A) : chartMap τ U j P h a =
      resMap h ((τ ⁻¹ᵁ U.1).topIso.hom (j.appTop ((Scheme.ΓSpecIso (.of A)).inv a))) := by
  unfold chartMap
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, Scheme.Hom.comp_appTop]
  exact EulerLogAux.topIso_homOfLE h _

private theorem chartMap_etale {X W : Scheme.{u}} (τ : X ⟶ W) (U : W.affineOpens) {A : Type u}
    [CommRing A] (j : (τ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A)) [IsOpenImmersion j] (P : X.Opens)
    (hP : IsAffineOpen P) (h : P ≤ τ ⁻¹ᵁ U.1) : (chartMap τ U j P h).Etale := by
  haveI : IsAffine P.toScheme := hP
  haveI : Etale (X.homOfLE h ≫ j) := inferInstance
  have h1 := HasRingHomProperty.appTop @Etale (X.homOfLE h ≫ j) inferInstance
  have e1 : RingHom.Etale (Scheme.ΓSpecIso (.of A)).inv.hom :=
    RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have e2 : RingHom.Etale P.topIso.hom.hom :=
    RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have inner := RingHom.Etale.stableUnderComposition _ _ h1 e2
  unfold chartMap
  simp only [CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _ e1 inner

private theorem chartMap_alg {X W : Scheme.{u}} (τ : X ⟶ W) (U : W.affineOpens) {A : Type u}
    [CommRing A] [Algebra Γ(W, U.1) A] (j : (τ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A))
    (hcomm : τ ∣_ U.1 ≫ U.2.isoSpec.hom =
      j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, U.1) A)))
    (P : X.Opens) (h : P ≤ τ ⁻¹ᵁ U.1) (g : Γ(W, U.1)) :
    chartMap τ U j P h (algebraMap Γ(W, U.1) A g) = τ.appLE U.1 P h g := by
  rw [chartMap_apply, EulerLogAux.appTop_comm τ U.1 U.2 j hcomm g, ← resMap_appLE τ le_rfl h g,
    EulerLogAux.appLE_preimage_eq τ U.1 g]

private theorem chartMap_sx {X W : Scheme.{u}} (τ : X ⟶ W) (U : W.affineOpens) {A : Type u}
    [CommRing A] (j : (τ ⁻¹ᵁ U.1).toScheme ⟶ Spec (.of A)) (x0 : A) (sX : Γ(X, ⊤))
    (hxs : j.appTop ((Scheme.ΓSpecIso (.of A)).inv x0) = (τ ⁻¹ᵁ U.1).ι.appTop sX)
    (P : X.Opens) (h : P ≤ τ ⁻¹ᵁ U.1) : chartMap τ U j P h x0 = sRes sX P := by
  rw [chartMap_apply, hxs, EulerLogAux.topIso_ι_appTop]
  exact resMap_comp _ _ _

variable {k : Type u} [Field k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- The chart data of the cobordant blow-up over an affine open `U ⊆ W₀`. -/
private theorem chartData_nonempty (hW : IsLogSmoothOver sB DB f DW) [CharZero k]
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (W₀ : W.Opens) (D : Der f W₀)
    (hD : IsLogDerivation (DW.comap W₀.ι) D) (U : W.Opens) (hU : IsAffineOpen U)
    (hUW : U ≤ W₀) :
    Nonempty (ChartData ((σ ⁻¹ᵁ W₀).ι ≫ σ) ((σ ⁻¹ᵁ W₀).ι.appTop s) U (ddDer D U hUW)) := by
  obtain ⟨j, hj, -, hcomm, ⟨x0, hx0, hxs⟩, -⟩ := hσ.exists_chart ⟨U, hU⟩
  obtain ⟨j'', hj'', hcomm'', hxs''⟩ := chart_restrict σ (σ ⁻¹ᵁ W₀).ι ⟨U, hU⟩ j hcomm x0 s hxs
  haveI := hj''
  have hT1 : (T 1 : Γ(W, U)[T;T⁻¹]) ∈ Algebra.adjoin Γ(W, U)
      (weightedReesAlgebra K d ⟨U, hU⟩ : Set Γ(W, U)[T;T⁻¹]) := hx0 ▸ x0.2
  refine ⟨{ A := Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d ⟨U, hU⟩ : Set Γ(W, U)[T;T⁻¹])
            hstab := ?_
            x0 := x0
            hx0 := hx0
            α := fun P hP h => chartMap ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⟨U, hU⟩ j'' P h
            etale := fun P hP h => chartMap_etale _ ⟨U, hU⟩ j'' P hP h
            comp := fun P P' hP hP' h h' hle a => ?_
            alg := fun P hP h g => chartMap_alg _ ⟨U, hU⟩ j'' hcomm'' P h g
            sx := fun P hP h => chartMap_sx _ ⟨U, hU⟩ j'' x0 _ hxs'' P h }⟩
  · intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem g hg =>
      exact Algebra.subset_adjoin
        (laurentDer_mem_weightedReesAlgebra hW hK D hD ⟨U, hU⟩ hUW hg)
    | algebraMap r =>
      have : (algebraMap Γ(W, U) Γ(W, U)[T;T⁻¹]) r = LaurentPolynomial.C r := rfl
      rw [this, laurentDer_C]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hT1
    | add x y _ _ hx hy => rw [(laurentDer _).map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      rw [(laurentDer _).leibniz, smul_eq_mul, smul_eq_mul]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ‹_› hy) (Subalgebra.mul_mem _ ‹_› hx)
  · show chartMap _ ⟨U, hU⟩ j'' P' h' a = resMap hle (chartMap _ ⟨U, hU⟩ j'' P h a)
    rw [chartMap_apply, chartMap_apply, resMap_comp]

end Geometry

section Final

open Helpers_lem_tzn1_etale_derivations Helpers_lem_tzn1_mk_derivative_ideal_coherent

variable {W B : Scheme.{u}} {f : W ⟶ B}

/-- A derivation relative to `f` kills the sections pulled back from the base. -/
private theorem act_kills_base {W₀ : W.Opens} (D : Der f W₀) (V : B.Opens) (b : Γ(B, V))
    (U : W.Opens) (hU : U ≤ W₀) (hUV : U ≤ f ⁻¹ᵁ V) :
    act D U hU (f.appLE V U hUV b) = 0 := by
  have h1 : W₀.ι.app U (f.appLE V U hUV b) =
      W₀.toScheme.presheaf.map (homOfLE (W₀.ι.preimage_mono hUV)).op ((W₀.ι ≫ f).app V b) := by
    have e : f.appLE V U hUV b = rs hUV (f.app V b) := rfl
    rw [e, app_rs]
    rfl
  have hz : D.d (X := op ((W₀.ι ≫ f) ⁻¹ᵁ V)) ((W₀.ι ≫ f).app V b) = 0 := D.d_app (X := op V) b
  have h2 : dd D (W₀.ι ⁻¹ᵁ U) (W₀.ι.app U (f.appLE V U hUV b)) = 0 := by
    rw [h1]
    exact (D.d_map (homOfLE (W₀.ι.preimage_mono hUV)).op ((W₀.ι ≫ f).app V b)).trans
      ((congrArg (fun y => (W₀.toScheme.presheaf.map
        (homOfLE (W₀.ι.preimage_mono hUV)).op).hom y) hz).trans (map_zero _))
  apply app_injective W₀ U hU
  rw [app_act, map_zero]
  exact h2

end Final

section Log

open Helpers_lem_tzn1_etale_derivations Helpers_lem_tzn1_mk_derivative_ideal_coherent

private theorem ideal_comap_equiv_symm {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (e : A ≃+* B) (φ : B →+* A) (hφ : ∀ b, φ b = e.symm b) (σ' : C →+* A) (I : Ideal C) (s : A) :
    Ideal.comap φ (Ideal.map σ' I ⊓ Ideal.span {s}).radical =
      (Ideal.map ((e : A →+* B).comp σ') I ⊓ Ideal.span {e s}).radical := by
  have hφ' : φ = (e.symm : B →+* A) := RingHom.ext hφ
  subst hφ'
  rw [Ideal.comap_radical, Ideal.comap_inf]
  congr 2
  · show Ideal.comap e.symm (Ideal.map σ' I) = _
    rw [Ideal.comap_symm]
    exact Ideal.map_map σ' (e : A →+* B)
  · show Ideal.comap e.symm (Ideal.span {s}) = _
    rw [Ideal.comap_symm, Ideal.map_span, Set.image_singleton]

private theorem comap_radical_ideal {W W' X : Scheme.{u}} (σ : W' ⟶ W) (ι : X ⟶ W')
    [IsOpenImmersion ι] (DW : W.IdealSheafData) (s : Γ(W', ⊤)) (U : W.affineOpens)
    (P : X.affineOpens) (h : P.1 ≤ (ι ≫ σ) ⁻¹ᵁ U.1) :
    ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap ι).ideal P =
      (Ideal.map ((ι ≫ σ).appLE U.1 P.1 h).hom (DW.ideal U) ⊓
        Ideal.span {sRes (ι.appTop s) P.1}).radical := by
  have hP' : IsAffineOpen (ι ''ᵁ P.1) := P.2.image_of_isOpenImmersion ι
  have hP'σ : ι ''ᵁ P.1 ≤ σ ⁻¹ᵁ U.1 := by rintro _ ⟨z, hz, rfl⟩; exact h hz
  have hle : P.1 ≤ ι ⁻¹ᵁ (ι ''ᵁ P.1) := (ι.preimage_image_eq _).ge
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hinf : ∀ V : W'.affineOpens,
      ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical).ideal V =
        ((DW.comap σ).ideal V ⊓
          (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).ideal V).radical :=
    fun V => by rw [Scheme.IdealSheafData.radical_ideal]; rfl
  rw [hinf, Stacks.IdealSheaf.ideal_comap_appLE DW σ U ⟨_, hP'⟩ hP'σ,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
    ideal_comap_equiv_symm (ι.appIso P.1).commRingCatIsoToRingEquiv (ι.appIso P.1).inv.hom
      (fun b => rfl)]
  have hc1 : ((ι.appIso P.1).commRingCatIsoToRingEquiv : _ →+* _).comp
      (σ.appLE U.1 (ι ''ᵁ P.1) hP'σ).hom = ((ι ≫ σ).appLE U.1 P.1 h).hom := by
    refine RingHom.ext fun g => ?_
    have := Scheme.Hom.appLE_comp_appLE ι σ U.1 (ι ''ᵁ P.1) P.1 hP'σ hle
    have h2 := congrArg (fun φ => φ.hom g) this
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
    refine Eq.trans ?_ h2
    show (ι.appIso P.1).hom (σ.appLE U.1 (ι ''ᵁ P.1) hP'σ g) = _
    rw [Scheme.Hom.appIso_hom']
  have hc2 : (ι.appIso P.1).commRingCatIsoToRingEquiv
      (W'.presheaf.map (homOfLE le_top).op s) = sRes (ι.appTop s) P.1 := by
    have := Scheme.Hom.map_appLE ι hle (homOfLE (le_top : ι ''ᵁ P.1 ≤ ⊤)).op
    have h2 := congrArg (fun φ => φ.hom s) this
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
    refine Eq.trans ?_ h2
    show (ι.appIso P.1).hom (W'.presheaf.map (homOfLE le_top).op s) = _
    rw [Scheme.Hom.appIso_hom']
  rw [hc1, hc2]

private theorem map_stable {R B : Type*} [CommRing R] [CommRing B] (ρ : R →+* B)
    (E : Derivation ℤ B B) (J : Ideal R) (hJ : ∀ g ∈ J, E (ρ g) ∈ Ideal.map ρ J) :
    ∀ z ∈ Ideal.map ρ J, E z ∈ Ideal.map ρ J := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact hJ a ha
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul c x hxm hx =>
    change E (c * x) ∈ _
    rw [Derivation.leibniz]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ c hx) (Ideal.mul_mem_right _ _ hxm)

variable {W : Scheme.{u}} {B : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- A logarithmic derivation sends sections of the boundary ideal into the boundary ideal. -/
private theorem act_mem_ideal {W₀ : W.Opens} (D : Der f W₀)
    (hD : IsLogDerivation (DW.comap W₀.ι) D) (U : W.affineOpens) (hU : U.1 ≤ W₀)
    {x : Γ(W, U.1)} (hx : x ∈ DW.ideal U) : act D U.1 hU x ∈ DW.ideal U := by
  let V : W₀.toScheme.affineOpens := ⟨W₀.ι ⁻¹ᵁ U.1,
    U.2.preimage_of_isOpenImmersion W₀.ι (by rwa [Scheme.Opens.opensRange_ι])⟩
  have hg : W₀.ι.app U.1 x ∈ (DW.comap W₀.ι).ideal V := by
    rw [mem_comap_iff, appIso_inv_app']
    rw [← DW.map_ideal (U := imgAff W₀ V) (V := U) (imgle W₀ U.1)]
    exact Ideal.mem_map_of_mem _ hx
  have h2 := (mem_comap_iff DW W₀ V _).1 (hD V _ hg)
  rw [← DW.map_ideal (U := U) (V := imgAff W₀ V) (le_image_preimage hU)]
  exact Ideal.mem_map_of_mem _ h2

/-- The derivation built from the family is logarithmic along the boundary of the blow-up. -/
private theorem isLogDerivation_of_family {W' : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    (W₀ : W.Opens) (D : Der f W₀) (hD : IsLogDerivation (DW.comap W₀.ι) D)
    (δ : (PresheafOfModulesOfCommRing.unit (σ ⁻¹ᵁ W₀).toScheme.presheaf).Derivation
      ((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f).c)
    (hQ : ∀ P : (σ ⁻¹ᵁ W₀).toScheme.Opens, Algebra ℚ Γ((σ ⁻¹ᵁ W₀).toScheme, P))
    (hδs : ∀ V : (σ ⁻¹ᵁ W₀).toScheme.Opens,
      δ.d (X := op V) (sRes ((σ ⁻¹ᵁ W₀).ι.appTop s) V) = 0)
    (hδg : ∀ (V : (σ ⁻¹ᵁ W₀).toScheme.Opens) (U : W.Opens) (hU : U ≤ W₀)
      (hUV : V ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)),
      δ.d (X := op V) (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V hUV g) =
        sRes ((σ ⁻¹ᵁ W₀).ι.appTop s) V * ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V hUV (ddDer D U hU g)) :
    IsLogDerivation ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
      (σ ⁻¹ᵁ W₀).ι) δ := by
  refine EulerLogAux.global_log δ _ ?_
  intro x
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset
    (x := ((σ ⁻¹ᵁ W₀).ι ≫ σ) x) (U := W₀) x.2
  obtain ⟨P, hP, hxP, hPle⟩ := exists_isAffineOpen_mem_and_subset (x := x)
    (U := ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U) hxU
  have hPU : P ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U := hPle
  have hUW' : U ≤ W₀ := hUW
  refine ⟨⟨P, hP⟩, hxP, fun r hr => ?_⟩
  rw [comap_radical_ideal σ (σ ⁻¹ᵁ W₀).ι DW s ⟨U, hU⟩ ⟨P, hP⟩ hPU] at hr ⊢
  letI := hQ P
  have hJ0 := map_stable (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U P hPU).hom (derAt δ P) (DW.ideal ⟨U, hU⟩)
    (fun g hg => by
      rw [show derAt δ P (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U P hPU g) =
        sRes ((σ ⁻¹ᵁ W₀).ι.appTop s) P * ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U P hPU (ddDer D U hUW' g) from
        hδg P U hUW' hPU g]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (act_mem_ideal D hD ⟨U, hU⟩ hUW' hg)))
  have hS : ∀ z ∈ Ideal.span {sRes ((σ ⁻¹ᵁ W₀).ι.appTop s) P},
      derAt δ P z ∈ Ideal.span {sRes ((σ ⁻¹ᵁ W₀).ι.appTop s) P} := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    rw [(derAt δ P).leibniz, smul_eq_mul, smul_eq_mul]
    have h0 : derAt δ P (sRes ((σ ⁻¹ᵁ W₀).ι.appTop s) P) = 0 := hδs P
    rw [h0, mul_zero, zero_add]
    exact Ideal.mem_span_singleton'.2 ⟨derAt δ P c, mul_comm _ _⟩
  exact MMP.Derivation.map_mem_radical (derAt δ P) _
    (fun z hz => Ideal.mem_inf.2 ⟨hJ0 z (Ideal.mem_inf.1 hz).1, hS z (Ideal.mem_inf.1 hz).2⟩) hr

end Log

end CbDerivExtAux

/-- **Transformed derivations.** Let `J = K^{1/d}` be a centre on a log smooth `B`-scheme
`(W, D_W, f)` over a field of characteristic zero, `σ : W' ⟶ W` its cobordant blow-up with
exceptional coordinate `s`, and `∂` a logarithmic derivation of `W` relative to `B` over an open
`W₀ ⊆ W`. Then `s∂ : ∑ₙ gₙ sⁿ ↦ ∑ₙ ∂(gₙ) sⁿ⁺¹` maps `A(J)(U)` into itself for every affine open
`U ⊆ W₀`, and there is a logarithmic derivation of `W'` over `σ⁻¹(W₀)`, relative to `f ∘ σ` and
along `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`, which kills `s` and sends `σ^* g` to `s · σ^*(∂ g)`. -/
@[mmp "lem_tzn1_cb_derivation_extension"]
public theorem IsCobordantBlowup.exists_isLogDerivation_transform {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (W₀ : W.Opens)
    (D : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hD : IsLogDerivation (DW.comap W₀.ι) D) :
    (∀ (U : W.affineOpens) (hU : U.1 ≤ W₀), ∀ g ∈ weightedReesAlgebra K d U,
      ∑ n ∈ g.coeff.support,
          C (W.presheaf.map (homOfLE (by
              rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
                inf_eq_right.2 hU]) : U.1 ⟶ W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ U.1)).op
            ((W₀.ι.appIso (W₀.ι ⁻¹ᵁ U.1)).inv
              (D.d (X := op (W₀.ι ⁻¹ᵁ U.1)) (W₀.ι.app U.1 (g.coeff n))))) * T (n + 1) ∈
        weightedReesAlgebra K d U) ∧
    ∃ δ : (PresheafOfModulesOfCommRing.unit (σ ⁻¹ᵁ W₀).toScheme.presheaf).Derivation
        ((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f).c,
      IsLogDerivation ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
        (σ ⁻¹ᵁ W₀).ι) δ ∧
      ∀ V' : (σ ⁻¹ᵁ W₀).toScheme.Opens,
        δ.d (X := op V') ((σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (by simp) s) = 0 ∧
        ∀ (U : W.Opens) (hU : U ≤ W₀) (hUV : V' ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)),
          δ.d (X := op V') (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V' hUV g) =
            (σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (by simp) s *
              ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE (W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ U)) V'
                (by rwa [Scheme.Hom.image_preimage_eq_opensRange_inf,
                  Scheme.Opens.opensRange_ι, inf_eq_right.2 hU])
                ((W₀.ι.appIso (W₀.ι ⁻¹ᵁ U)).inv
                  (D.d (X := op (W₀.ι ⁻¹ᵁ U)) (W₀.ι.app U g))) := by
  classical
  refine ⟨fun U hU g hg => ?_, ?_⟩
  · have h1 := CbDerivExtAux.laurentDer_mem_weightedReesAlgebra hW hK D hD U hU hg
    rw [CbDerivExtAux.laurentDer_apply] at h1
    convert h1 using 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [single_eq_C_mul_T]
    rfl
  · have hdd : ∀ {U U' : W.Opens} (hU : U ≤ W₀) (h : U' ≤ U) (g : Γ(W, U)),
        Helpers_lem_tzn1_etale_derivations.resMap h (CbDerivExtAux.ddDer D U hU g) =
          CbDerivExtAux.ddDer D U' (h.trans hU)
            (Helpers_lem_tzn1_etale_derivations.resMap h g) :=
      fun hU h g => (Helpers_lem_tzn1_mk_derivative_ideal_coherent.act_res D hU h g).symm
    have hcov : ∀ x : (σ ⁻¹ᵁ W₀).toScheme, ((σ ⁻¹ᵁ W₀).ι ≫ σ) x ∈ W₀ := fun x => x.2
    have hnzd : ∀ P : (σ ⁻¹ᵁ W₀).toScheme.Opens,
        CbDerivExtAux.sRes ((σ ⁻¹ᵁ W₀).ι.appTop s) P ∈ nonZeroDivisors Γ((σ ⁻¹ᵁ W₀).toScheme, P) :=
      fun P => hσ.appLE_mem_nonZeroDivisors (σ ⁻¹ᵁ W₀).ι P
    obtain ⟨δf, hδres, hδs, hδg⟩ := CbDerivExtAux.exists_good_family
      (τ := (σ ⁻¹ᵁ W₀).ι ≫ σ) (sX := (σ ⁻¹ᵁ W₀).ι.appTop s) (W₀ := W₀)
      (dd := fun U hU => CbDerivExtAux.ddDer D U hU) hdd hcov hnzd
      (fun U hU hUW => CbDerivExtAux.chartData_nonempty hW hK hσ W₀ D hD U hU hUW)
    have hkill : ∀ (V : B.Opens) (b : Γ(B, V)),
        δf (((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f) ⁻¹ᵁ V) (((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f).app V b) = 0 := by
      intro V b
      have hUW : f ⁻¹ᵁ V ⊓ W₀ ≤ W₀ := inf_le_right
      have hUf : f ⁻¹ᵁ V ⊓ W₀ ≤ f ⁻¹ᵁ V := inf_le_left
      have hUV' : ((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f) ⁻¹ᵁ V ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ (f ⁻¹ᵁ V ⊓ W₀) :=
        fun x hx => ⟨hx, x.2⟩
      have e : ((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f).app V b =
          ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE (f ⁻¹ᵁ V ⊓ W₀) _ hUV' (f.appLE V _ hUf b) := by
        have h1 := Scheme.Hom.appLE_comp_appLE ((σ ⁻¹ᵁ W₀).ι ≫ σ) f V (f ⁻¹ᵁ V ⊓ W₀)
          (((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f) ⁻¹ᵁ V) hUf hUV'
        have h2 := congrArg (fun φ => φ.hom b) h1
        simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
        rw [h2]
        exact congrArg (fun φ => φ.hom b)
          (Scheme.Hom.app_eq_appLE (((σ ⁻¹ᵁ W₀).ι ≫ σ) ≫ f) (U := V))
      rw [e, hδg _ _ hUW hUV', CbDerivExtAux.ddDer_apply,
        CbDerivExtAux.act_kills_base D V b _ hUW hUf, map_zero, mul_zero]
    refine ⟨{ d := fun {Y} => AddMonoidHom.mk' (δf Y.unop) (δf Y.unop).map_add
              d_mul := fun {Y} a b => by
                have := (δf Y.unop).leibniz a b
                rw [smul_eq_mul, smul_eq_mul] at this
                exact this
              d_map := fun {Y Y'} g x => (hδres _ _ (leOfHom g.unop) x).symm
              d_app := fun {Y} a => hkill Y.unop a }, ?_, fun V' => ⟨?_, ?_⟩⟩
    · refine CbDerivExtAux.isLogDerivation_of_family σ s W₀ D hD _ ?_ (fun V => hδs V)
        (fun V U hU hUV g => hδg V U hU hUV g)
      intro P
      let qX : (σ ⁻¹ᵁ W₀).toScheme ⟶ Spec (.of k) :=
        ((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f) ≫ sB
      let ρ : k →+* Γ((σ ⁻¹ᵁ W₀).toScheme, P) :=
        ((σ ⁻¹ᵁ W₀).toScheme.presheaf.map (homOfLE le_top).op).hom.comp
          (qX.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
      exact (ρ.comp (algebraMap ℚ k)).toAlgebra
    · exact hδs V'
    · intro U hU hUV g
      refine (hδg V' U hU hUV g).trans ?_
      congr 1
      exact Helpers_lem_tzn1_etale_derivations.appLE_resMap ((σ ⁻¹ᵁ W₀).ι ≫ σ) hUV
        (Helpers_lem_tzn1_mk_derivative_ideal_coherent.le_image_preimage hU) _

end MMP
