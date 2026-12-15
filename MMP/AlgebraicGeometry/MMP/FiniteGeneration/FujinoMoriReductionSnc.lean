module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.IitakaDimension
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.SectionRing
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.Multiple
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.IitakaFibrationExists
public import MMP.AlgebraicGeometry.Singularities.Snc.KltOfCoeffLtOne
public import MMP.AlgebraicGeometry.Singularities.CrepantModelKlt
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.CrepantModelSections
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.HorizontalSectionsNonzero
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.HorizontalSectionsRankOne
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.MonomialBound
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.CanonicalBundleFormula
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.ModuliPartNef
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.InducedModuliPartQDivisor
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.InducedQDivisor
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.DiscriminantNegativePart
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.NefModuliKltBoundary
public import MMP.AlgebraicGeometry.Divisor.IitakaDimension.SectionSandwich
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.LinEquiv
public import MMP.AlgebraicGeometry.Singularities.UniformLowDiscrepanciesNearKlt
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Resolution.Surface.PointBlowupCurvePullback
public import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.LogDiscrepancyVector
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriModelExists
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Positivity.BigAmplePlusEffective
public import MMP.AlgebraicGeometry.Intersection.EulerCharacteristicNumerical
public import MMP.AlgebraicGeometry.Analytic.PluriformIntegrableGauge
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafIso
public import MMP.AlgebraicGeometry.Divisor.PrimeDivisorCodimension
import all MMP.AlgebraicGeometry.Divisor.IitakaDimension.IitakaFibrationExists

/-!
# The Fujino–Mori reduction for snc pairs

Let `X` be a smooth projective variety over `ℂ`, `K_X = div_X(Ω)` for a nonzero rational top form
`Ω`, and `Δ ≥ 0` a `ℚ`-divisor on `X` whose coefficients are `< 1` and whose support lies in that
of an snc divisor `S`. If `κ(X, K_X + Δ) ≥ 1`, then there are a smooth projective variety `W` with
`dim W = κ(X, K_X + Δ)`, a canonical divisor `K_W` and a `ℚ`-divisor `Δ_W ≥ 0` on `W` such that
`(W, Δ_W)` is klt and `K_W + Δ_W` is big, and integers `e, e' ≥ 1` with an isomorphism of graded
`ℂ`-algebras `R(X, K_X + Δ)^{(e)} ≅ R(W, K_W + Δ_W)^{(e')}` of Veronese subalgebras of the section
rings.

The proof passes to an Iitaka fibration `f : X' ⟶ Y` of `K_X + Δ` on a log resolution, applies
the canonical bundle formula to `f`, makes the moduli part nef on a smooth model `W` of the base,
and perturbs the resulting boundary into a klt boundary `Δ_W` with `K_W + Δ_W` big, whose section
ring agrees with that of `K_X + Δ` in degrees divisible by a suitable integer.

## Main results

* `Flips.exists_isBigOver_sectionRing_ringEquiv_of_isSNCDivisor`: the reduction.

## Implementation notes

* "`K_X = div_X(Ω)` for a rational top form" is a nonzero `Ω` among the rational `n`-forms with
  `n = dim X`. Fujino–Mori also fix an integer `b₀ ≥ 1` with `b₀Δ` integral; such an integer
  exists for every `ℚ`-divisor, so it is not a hypothesis here. The support of `Δ` is only
  required to lie in that of the snc divisor `S`, which contains the case of equal supports.
* For a divisor `D` and an integer `c ≥ 1`, the degree-`i` part of the Veronese subalgebra
  `R(Z, D)^{(c)}` is `H⁰(Z, 𝒪_Z(⌊icD⌋))`, which is the degree-`i` part of `R(Z, cD)`; so
  `R(Z, D)^{(c)} = R(Z, cD)` as graded algebras, and the isomorphism of Veronese subalgebras is
  stated as one between `R(X, e(K_X + Δ))` and `R(W, e'(K_W + Δ_W))`. As in
  `Flips.exists_isKltTrivialFibration_of_horizontalSections`, an isomorphism of graded
  `ℂ`-algebras is a ring isomorphism of the section rings (`Mori.DivisorWithCoeffs.sectionRing`,
  subalgebras of `K(X)[t]` and `K(W)[t]`) that sends each constant `c ∈ ℂ` to `c` (through
  `Mori.scalarsToGlobalSections`) and preserves homogeneity of every degree `m`.
* The klt condition on `(W, Δ_W)` is `Flips.IsKawamataLogTerminal` for the canonical divisor
  `K_W` of dimension `d = dim W`, and bigness is `Mori.RDivisor.IsBigOver` along the structure
  morphism of `W`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Theorem 5.2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

/-! ### Graded isomorphisms of section rings -/

section SectionRingIso

open Opposite

/-- A ring homomorphism `ι : R → S` and an element `u ∈ S` induce `p ↦ ∑ ι(p_m) u^m T^m`. -/
private theorem fmr_exists_twist {R S : Type*} [CommRing R] [CommRing S] (ι : R →+* S) (u : S) :
    ∃ Φ : Polynomial R →+* Polynomial S,
      ∀ (p : Polynomial R) (m : ℕ), (Φ p).coeff m = ι (p.coeff m) * u ^ m :=
  ⟨(Polynomial.compRingHom (Polynomial.C u * Polynomial.X)).comp (Polynomial.mapRingHom ι),
    fun p m => by
      show ((p.map ι).comp (Polynomial.C u * Polynomial.X)).coeff m = _
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map]⟩

/-- An injective ring homomorphism of polynomial rings carrying a subalgebra onto another restricts
to an isomorphism of these. -/
private theorem fmr_exists_ringEquiv_of_map {A₁ A₂ R S : Type*} [CommRing A₁] [CommRing A₂]
    [CommRing R] [CommRing S] [Algebra A₁ (Polynomial R)] [Algebra A₂ (Polynomial S)]
    (T₁ : Subalgebra A₁ (Polynomial R)) (T₂ : Subalgebra A₂ (Polynomial S))
    (Φ : Polynomial R →+* Polynomial S) (hinj : Function.Injective Φ)
    (h1 : ∀ p ∈ T₁, Φ p ∈ T₂) (h2 : ∀ q ∈ T₂, ∃ p ∈ T₁, Φ p = q) :
    ∃ e : T₁ ≃+* T₂, ∀ p : T₁, ((e p : T₂) : Polynomial S) = Φ p := by
  let g : T₁ →+* T₂ := (Φ.comp T₁.val.toRingHom).codRestrict T₂ (fun p => h1 p p.2)
  have hg : Function.Bijective g := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · apply Subtype.ext
      apply hinj
      exact congrArg Subtype.val hpq
    · obtain ⟨p, hp, hpq⟩ := h2 q q.2
      exact ⟨⟨p, hp⟩, Subtype.ext hpq⟩
  exact ⟨RingEquiv.ofBijective g hg, fun p => rfl⟩

/-- The image of a global section of `𝒪_X` in `K(X)` is its germ at the generic point. -/
private theorem fmr_rEF_algebraMap {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (s : Γ(X, ⊤)) :
    rationalFunctionsEquivFunctionField X (rationalFunctionsPresheafTopEquiv X
      (algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (op ⊤)) s)) =
      X.germToFunctionField ⊤ s := by
  apply (rationalFunctionsEquivFunctionField X).symm.injective
  rw [RingEquiv.symm_apply_apply]
  funext Z
  have := Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    (X := X) ⊤ s (by simp) Z trivial
  exact this.symm

/-- The pull-back of a constant `c ∈ ℂ` along a morphism of `ℂ`-schemes is `c`. -/
private theorem fmr_functionFieldMap_scalar {X Z : Scheme.{0}} [IsIntegral X] [IsIntegral Z]
    (sX : X ⟶ Spec (.of ℂ)) (sZ : Z ⟶ Spec (.of ℂ)) (g : Z ⟶ X) [IsDominant g]
    (hg : g ≫ sX = sZ) (c : ℂ) :
    functionFieldMap g (X.germToFunctionField ⊤ (scalarsToGlobalSections ℂ sX c)) =
      Z.germToFunctionField ⊤ (scalarsToGlobalSections ℂ sZ c) := by
  haveI : Nonempty (g ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨genericPoint Z, by simp⟩⟩
  have h1 : functionFieldMap g (X.germToFunctionField ⊤ (scalarsToGlobalSections ℂ sX c)) =
      Z.germToFunctionField ⊤ (g.appTop (scalarsToGlobalSections ℂ sX c)) :=
    AlgebraicGeometry.functionFieldMap_germToFunctionField_app g (V := (⊤ : X.Opens)) _
  rw [h1]
  refine congrArg (ConcreteCategory.hom (Z.germToFunctionField ⊤)) ?_
  subst hg
  simp [scalarsToGlobalSections, Scheme.Hom.comp_appTop]
  rfl

/-- Membership in `H⁰(X, 𝒪_X(N))` read in the function field. -/
private theorem fmr_mem_iff {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (N : Divisor X) (x : (rationalFunctionsPresheaf X).obj (op ⊤)) :
    x ∈ N.divisorialSubmodule ⊤ ↔
      rationalFunctionsEquivFunctionField X (rationalFunctionsPresheafTopEquiv X x) ∈
        Set.range (fun ψ : N.divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions ψ)) := by
  refine ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨ψ, hψ⟩ => ?_⟩
  have : ψ.1 = x := (rationalFunctionsPresheafTopEquiv X).injective
    ((rationalFunctionsEquivFunctionField X).injective hψ)
  exact this ▸ ψ.2

set_option maxHeartbeats 1000000 in
/-- **Graded isomorphisms from twisted pull-backs.** Let `g : Z ⟶ X` be a dominant morphism of
`ℂ`-schemes, `u ∈ k(Z)^×`, and `D`, `D'` `ℚ`-divisors on `X`, `Z` such that, for every `i ≥ 0`,
`x ↦ u^i g^*x` maps `H⁰(X, ⌊iD⌋)` onto `H⁰(Z, ⌊iD'⌋)` inside the function fields. Then
`R(X, D) ≅ R(Z, D')` as graded `ℂ`-algebras. -/
private theorem fmr_ringEquiv_of_image_eq {X Z : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (sX : X ⟶ Spec (.of ℂ)) (sZ : Z ⟶ Spec (.of ℂ)) (g : Z ⟶ X) [IsDominant g]
    (hg : g ≫ sX = sZ) (u : Z.functionField) (hu : u ≠ 0) (D : QDivisor X) (D' : QDivisor Z)
    (h : ∀ i : ℕ, (fun x => u ^ i * functionFieldMap g x) '' Set.range
        (fun φ : (i • D).roundDown.divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) =
      Set.range (fun ψ : (i • D').roundDown.divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField Z (Divisor.sectionToRationalFunctions ψ))) :
    ∃ e : D.sectionRing ≃+* D'.sectionRing,
      (∀ c : ℂ, e (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
        algebraMap _ _ (scalarsToGlobalSections ℂ sZ c)) ∧
      ∀ (p : D.sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
          (e p : Polynomial ((rationalFunctionsPresheaf Z).obj (.op ⊤))).support ⊆ {m}) := by
  classical
  obtain ⟨AX, hAX⟩ : ∃ AX : ((rationalFunctionsPresheaf X).obj (op ⊤)) ≃+* X.functionField,
      ∀ x, AX x = rationalFunctionsEquivFunctionField X (rationalFunctionsPresheafTopEquiv X x) :=
    ⟨(rationalFunctionsPresheafTopEquiv X).trans (rationalFunctionsEquivFunctionField X),
      fun _ => rfl⟩
  obtain ⟨AZ, hAZ⟩ : ∃ AZ : ((rationalFunctionsPresheaf Z).obj (op ⊤)) ≃+* Z.functionField,
      ∀ x, AZ x = rationalFunctionsEquivFunctionField Z (rationalFunctionsPresheafTopEquiv Z x) :=
    ⟨(rationalFunctionsPresheafTopEquiv Z).trans (rationalFunctionsEquivFunctionField Z),
      fun _ => rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : ((rationalFunctionsPresheaf X).obj (op ⊤)) →+*
      ((rationalFunctionsPresheaf Z).obj (op ⊤)), ∀ x, AZ (ι x) = functionFieldMap g (AX x) :=
    ⟨AZ.symm.toRingHom.comp ((functionFieldMap g).comp AX.toRingHom), fun x => by simp⟩
  obtain ⟨Φ, hΦ⟩ := fmr_exists_twist ι (AZ.symm u)
  have hAΦ : ∀ p m, AZ ((Φ p).coeff m) = u ^ m * functionFieldMap g (AX (p.coeff m)) :=
    fun p m => by rw [hΦ, map_mul, map_pow, hι, RingEquiv.apply_symm_apply, mul_comm]
  have hgi : ∀ m : ℕ, Function.Injective (fun a : X.functionField =>
      u ^ m * functionFieldMap g a) := fun m a b hab =>
    (functionFieldMap g).injective (mul_left_cancel₀ (pow_ne_zero m hu) hab)
  have hrX : ∀ (m : ℕ) (x : (rationalFunctionsPresheaf X).obj (op ⊤)),
      x ∈ (m • D).roundDown.divisorialSubmodule ⊤ ↔ AX x ∈ Set.range
        (fun φ : (m • D).roundDown.divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) :=
    fun m x => by rw [hAX]; exact fmr_mem_iff _ x
  have hrZ : ∀ (m : ℕ) (x : (rationalFunctionsPresheaf Z).obj (op ⊤)),
      x ∈ (m • D').roundDown.divisorialSubmodule ⊤ ↔ AZ x ∈ Set.range
        (fun φ : (m • D').roundDown.divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField Z (Divisor.sectionToRationalFunctions φ)) :=
    fun m x => by rw [hAZ]; exact fmr_mem_iff _ x
  have hK : ∀ (m : ℕ) (x : (rationalFunctionsPresheaf X).obj (op ⊤)),
      x ∈ (m • D).roundDown.divisorialSubmodule ⊤ ↔
        AZ.symm (u ^ m * functionFieldMap g (AX x)) ∈
          (m • D').roundDown.divisorialSubmodule ⊤ := by
    intro m x
    rw [hrX, hrZ, RingEquiv.apply_symm_apply, ← h m]
    exact ⟨fun hx => ⟨_, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => by rwa [← hgi m hyx]⟩
  have hS : ∀ (m : ℕ) (y : (rationalFunctionsPresheaf Z).obj (op ⊤)),
      y ∈ (m • D').roundDown.divisorialSubmodule ⊤ →
      ∃ x : (rationalFunctionsPresheaf X).obj (op ⊤),
        AZ.symm (u ^ m * functionFieldMap g (AX x)) = y ∧
          x ∈ (m • D).roundDown.divisorialSubmodule ⊤ := by
    intro m y hy
    have hy' := (hrZ m y).1 hy
    rw [← h m] at hy'
    obtain ⟨a, ha, hay⟩ := hy'
    refine ⟨AX.symm a, ?_, ?_⟩
    · rw [RingEquiv.apply_symm_apply]
      simp only at hay
      rw [hay, RingEquiv.symm_apply_apply]
    · rw [hrX, RingEquiv.apply_symm_apply]; exact ha
  have hcoe : ∀ p m, (Φ p).coeff m = AZ.symm (u ^ m * functionFieldMap g (AX (p.coeff m))) :=
    fun p m => by rw [← hAΦ, RingEquiv.symm_apply_apply]
  have hΦinj : Function.Injective Φ := by
    intro p q hpq
    ext m
    have := congrArg (fun r => AZ (r.coeff m)) hpq
    simp only [hAΦ] at this
    exact AX.injective (hgi m this)
  have hcz : ∀ p j, (Φ p).coeff j ≠ 0 ↔ p.coeff j ≠ 0 := by
    intro p j
    rw [hcoe, Ne, Ne, map_eq_zero_iff _ AZ.symm.injective, mul_eq_zero, not_or,
      map_eq_zero_iff _ (functionFieldMap g).injective, map_eq_zero_iff _ AX.injective]
    exact ⟨fun h => h.2, fun h => ⟨pow_ne_zero j hu, h⟩⟩
  have hmem1 : ∀ p ∈ D.sectionRing, Φ p ∈ D'.sectionRing := by
    intro p hp m
    rw [hcoe]
    exact (hK m _).1 (hp m)
  have hmem2 : ∀ q ∈ D'.sectionRing, ∃ p ∈ D.sectionRing, Φ p = q := by
    intro q hq
    choose x hx1 hx2 using fun m => hS m (q.coeff m) (hq m)
    obtain ⟨p, hpc⟩ : ∃ p : Polynomial ((rationalFunctionsPresheaf X).obj (op ⊤)),
        ∀ m, p.coeff m = if m < q.natDegree + 1 then x m else 0 :=
      ⟨∑ m ∈ Finset.range (q.natDegree + 1), Polynomial.monomial m (x m), fun m => by
        simp [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]⟩
    refine ⟨p, ?_, ?_⟩
    · intro m
      rw [hpc]
      split_ifs
      · exact hx2 m
      · exact Submodule.zero_mem _
    · ext m
      rw [hcoe, hpc]
      split_ifs with hm
      · exact hx1 m
      · rw [map_zero, map_zero, mul_zero, map_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  obtain ⟨e, he⟩ := fmr_exists_ringEquiv_of_map D.sectionRing D'.sectionRing Φ hΦinj hmem1 hmem2
  have hΦC : ∀ a, Φ (Polynomial.C a) = Polynomial.C (ι a) := by
    intro a
    ext m
    rw [hΦ, Polynomial.coeff_C, Polynomial.coeff_C]
    split_ifs with hm
    · subst hm; simp
    · simp
  refine ⟨e, ?_, ?_⟩
  · intro c
    apply Subtype.ext
    rw [he]
    simp only [Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply]
    rw [hΦC]
    congr 1
    apply AZ.injective
    rw [hι, hAX, hAZ, fmr_rEF_algebraMap, fmr_rEF_algebraMap]
    exact fmr_functionFieldMap_scalar sX sZ g hg c
  · intro p m
    rw [he]
    constructor
    · intro h j hj
      exact h (Polynomial.mem_support_iff.2 ((hcz p j).1 (Polynomial.mem_support_iff.1 hj)))
    · intro h j hj
      exact h (Polynomial.mem_support_iff.2 ((hcz p j).2 (Polynomial.mem_support_iff.1 hj)))

/-- `m • (s • D) = (s * m) • D` for `ℚ`-divisors. -/
private theorem fmr_nsmul_qsmul {X : Scheme.{0}} (D : QDivisor X) (s m : ℕ) :
    m • ((s : ℚ) • D) = (s * m) • D := by
  ext P
  simp [DivisorWithCoeffs.coeff_smul]
  ring

/-- `expand s q` has support in `{s m}` if and only if `q` has support in `{m}`. -/
private theorem fmr_support_expand_subset {R : Type*} [CommRing R] (q : Polynomial R) {s : ℕ}
    (hs : 0 < s) (m : ℕ) :
    (Polynomial.expand R s q).support ⊆ {s * m} ↔ q.support ⊆ {m} := by
  constructor
  · intro h j hj
    have : (Polynomial.expand R s q).coeff (s * j) ≠ 0 := by
      rw [mul_comm, Polynomial.coeff_expand_mul hs]; exact Polynomial.mem_support_iff.1 hj
    have := h (Polynomial.mem_support_iff.2 this)
    rw [Finset.mem_singleton] at this ⊢
    exact Nat.eq_of_mul_eq_mul_left hs this
  · intro h j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_expand hs] at hj
    split_ifs at hj with hdj
    · have := h (Polynomial.mem_support_iff.2 hj)
      rw [Finset.mem_singleton] at this ⊢
      rw [← this, Nat.mul_div_cancel' hdj]
    · exact absurd rfl hj

/-- A graded isomorphism of section rings maps polynomials with support in a set of degrees to
polynomials with support in the same set. -/
private theorem fmr_coeff_eq_zero_of_graded {X Z : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    {D1 : QDivisor X} {D2 : QDivisor Z} (e : D1.sectionRing ≃+* D2.sectionRing)
    (he2 : ∀ (p : D1.sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
          (e p : Polynomial ((rationalFunctionsPresheaf Z).obj (.op ⊤))).support ⊆ {m}))
    (p : D1.sectionRing) (i : ℕ)
    (hi : (p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).coeff i = 0) :
    (e p : Polynomial ((rationalFunctionsPresheaf Z).obj (.op ⊤))).coeff i = 0 := by
  classical
  set q := (p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))) with hq
  have hmon : ∀ j, Polynomial.monomial j (q.coeff j) ∈ D1.sectionRing := by
    intro j m
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; exact p.2 j
    · exact Submodule.zero_mem _
  have hsum : p = ∑ j ∈ q.support, (⟨_, hmon j⟩ : D1.sectionRing) := by
    apply Subtype.ext
    rw [← hq]
    simp only [AddSubmonoidClass.coe_finset_sum]
    exact q.as_sum_support
  rw [hsum, map_sum, AddSubmonoidClass.coe_finset_sum, Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hsup : (⟨_, hmon j⟩ : D1.sectionRing).1.support ⊆ {j} :=
    show (Polynomial.monomial j (q.coeff j)).support ⊆ {j} from Polynomial.support_monomial' _ _
  have := (he2 _ j).1 hsup
  by_cases hij : i = j
  · subst hij
    rw [Polynomial.mem_support_iff] at hj
    exact absurd hi hj
  · exact Polynomial.notMem_support_iff.1 fun h => hij (Finset.mem_singleton.1 (this h))

set_option maxHeartbeats 1000000 in
/-- **Veronese subrings.** A graded isomorphism `R(X, D₁) ≅ R(Z, D₂)` of `ℂ`-algebras induces one
`R(X, sD₁) ≅ R(Z, sD₂)`, through `R(Z, sD) = R(Z, D)^{(s)}`. -/
private theorem fmr_veronese {X Z : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (sX : X ⟶ Spec (.of ℂ)) (sZ : Z ⟶ Spec (.of ℂ)) {D1 : QDivisor X} {D2 : QDivisor Z}
    (e : D1.sectionRing ≃+* D2.sectionRing)
    (he1 : ∀ c : ℂ, e (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
        algebraMap _ _ (scalarsToGlobalSections ℂ sZ c))
    (he2 : ∀ (p : D1.sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
          (e p : Polynomial ((rationalFunctionsPresheaf Z).obj (.op ⊤))).support ⊆ {m}))
    (s : ℕ) (hs : 0 < s) :
    ∃ e' : ((s : ℚ) • D1).sectionRing ≃+* ((s : ℚ) • D2).sectionRing,
      (∀ c : ℂ, e' (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
        algebraMap _ _ (scalarsToGlobalSections ℂ sZ c)) ∧
      ∀ (p : ((s : ℚ) • D1).sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
          (e' p : Polynomial ((rationalFunctionsPresheaf Z).obj (.op ⊤))).support ⊆ {m}) := by
  classical
  -- the expansion `R(sD) → R(D)` on both sides
  have hexp : ∀ {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
      (D : QDivisor Y) (p : Polynomial ((rationalFunctionsPresheaf Y).obj (.op ⊤))),
      p ∈ ((s : ℚ) • D).sectionRing → Polynomial.expand _ s p ∈ D.sectionRing := by
    intro Y _ _ _ D p hp j
    rw [Polynomial.coeff_expand hs]
    split_ifs with hj
    · obtain ⟨t, rfl⟩ := hj
      rw [Nat.mul_div_cancel_left _ hs, ← fmr_nsmul_qsmul]
      exact hp t
    · exact Submodule.zero_mem _
  have hcon : ∀ {Y : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
      (D : QDivisor Y) (q : Polynomial ((rationalFunctionsPresheaf Y).obj (.op ⊤))),
      q ∈ D.sectionRing → Polynomial.contract s q ∈ ((s : ℚ) • D).sectionRing := by
    intro Y _ _ _ D q hq m
    rw [Polynomial.coeff_contract hs.ne', fmr_nsmul_qsmul, mul_comm]
    exact hq (m * s)
  have hec : ∀ {Y : Scheme.{0}} (q : Polynomial ((rationalFunctionsPresheaf Y).obj (.op ⊤))),
      (∀ j, ¬ s ∣ j → q.coeff j = 0) → Polynomial.expand _ s (Polynomial.contract s q) = q := by
    intro Y q hq
    ext n
    rw [Polynomial.coeff_expand hs]
    split_ifs with h
    · rw [Polynomial.coeff_contract hs.ne', Nat.div_mul_cancel h]
    · exact (hq n h).symm
  -- graded isomorphisms preserve the polynomials supported on multiples of `s`
  have hmul : ∀ {Y Y' : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
      [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] {E : QDivisor Y} {E' : QDivisor Y'}
      (f : E.sectionRing ≃+* E'.sectionRing)
      (_ : ∀ (p : E.sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf Y).obj (.op ⊤))).support ⊆ {m} ↔
          (f p : Polynomial ((rationalFunctionsPresheaf Y').obj (.op ⊤))).support ⊆ {m}))
      (p : E.sectionRing),
      (∀ j, ¬ s ∣ j → (p : Polynomial ((rationalFunctionsPresheaf Y).obj (.op ⊤))).coeff j = 0) →
      ∀ j, ¬ s ∣ j → (f p : Polynomial ((rationalFunctionsPresheaf Y').obj (.op ⊤))).coeff j = 0 :=
    fun f hf p hp j hj => fmr_coeff_eq_zero_of_graded f hf p j (hp j hj)
  have he2' : ∀ (p : D2.sectionRing) (m : ℕ),
      ((p : Polynomial ((rationalFunctionsPresheaf Z).obj (.op ⊤))).support ⊆ {m} ↔
        (e.symm p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m}) :=
    fun p m => by rw [he2 (e.symm p) m, RingEquiv.apply_symm_apply]
  have hexpdiv : ∀ {Y : Scheme.{0}} (p : Polynomial ((rationalFunctionsPresheaf Y).obj (.op ⊤))),
      ∀ j, ¬ s ∣ j → (Polynomial.expand _ s p).coeff j = 0 := by
    intro Y p j hj
    rw [Polynomial.coeff_expand hs, if_neg hj]
  -- the maps
  let F : ((s : ℚ) • D1).sectionRing → ((s : ℚ) • D2).sectionRing := fun p =>
    ⟨Polynomial.contract s (e ⟨_, hexp D1 p.1 p.2⟩ : Polynomial _),
      hcon D2 _ (e ⟨_, hexp D1 p.1 p.2⟩).2⟩
  let G : ((s : ℚ) • D2).sectionRing → ((s : ℚ) • D1).sectionRing := fun q =>
    ⟨Polynomial.contract s (e.symm ⟨_, hexp D2 q.1 q.2⟩ : Polynomial _),
      hcon D1 _ (e.symm ⟨_, hexp D2 q.1 q.2⟩).2⟩
  have hF : ∀ p, Polynomial.expand _ s (F p).1 = (e ⟨_, hexp D1 p.1 p.2⟩).1 := fun p =>
    hec (e ⟨_, hexp D1 p.1 p.2⟩).1 (hmul e he2 ⟨_, hexp D1 p.1 p.2⟩ (hexpdiv _))
  have hG : ∀ q, Polynomial.expand _ s (G q).1 = (e.symm ⟨_, hexp D2 q.1 q.2⟩).1 := fun q =>
    hec (e.symm ⟨_, hexp D2 q.1 q.2⟩).1 (hmul e.symm he2' ⟨_, hexp D2 q.1 q.2⟩ (hexpdiv _))
  have hinjX : ∀ a b : ((s : ℚ) • D1).sectionRing,
      Polynomial.expand _ s a.1 = Polynomial.expand _ s b.1 → a = b :=
    fun a b h => Subtype.ext (Polynomial.expand_injective hs h)
  have hinjZ : ∀ a b : ((s : ℚ) • D2).sectionRing,
      Polynomial.expand _ s a.1 = Polynomial.expand _ s b.1 → a = b :=
    fun a b h => Subtype.ext (Polynomial.expand_injective hs h)
  have hGF : ∀ p, G (F p) = p := fun p => hinjX _ _ (by
    rw [hG]
    have : (⟨_, hexp D2 (F p).1 (F p).2⟩ : D2.sectionRing) = e ⟨_, hexp D1 p.1 p.2⟩ :=
      Subtype.ext (hF p)
    rw [this, RingEquiv.symm_apply_apply])
  have hFG : ∀ q, F (G q) = q := fun q => hinjZ _ _ (by
    rw [hF]
    have : (⟨_, hexp D1 (G q).1 (G q).2⟩ : D1.sectionRing) = e.symm ⟨_, hexp D2 q.1 q.2⟩ :=
      Subtype.ext (hG q)
    rw [this, RingEquiv.apply_symm_apply])
  have hFmul : ∀ a b, F (a * b) = F a * F b := fun a b => hinjZ _ _ (by
    have h1 : (⟨_, hexp D1 (a * b).1 (a * b).2⟩ : D1.sectionRing) =
        ⟨_, hexp D1 a.1 a.2⟩ * ⟨_, hexp D1 b.1 b.2⟩ :=
      Subtype.ext (by simp [Subalgebra.coe_mul, map_mul])
    rw [hF (a * b), h1, map_mul, Subalgebra.coe_mul]
    show _ = Polynomial.expand _ s ((F a).1 * (F b).1)
    rw [map_mul, hF, hF])
  have hFadd : ∀ a b, F (a + b) = F a + F b := fun a b => hinjZ _ _ (by
    have h1 : (⟨_, hexp D1 (a + b).1 (a + b).2⟩ : D1.sectionRing) =
        ⟨_, hexp D1 a.1 a.2⟩ + ⟨_, hexp D1 b.1 b.2⟩ :=
      Subtype.ext (by simp [Subalgebra.coe_add, map_add])
    rw [hF (a + b), h1, map_add, Subalgebra.coe_add]
    show _ = Polynomial.expand _ s ((F a).1 + (F b).1)
    rw [map_add, hF, hF])
  let e' : ((s : ℚ) • D1).sectionRing ≃+* ((s : ℚ) • D2).sectionRing :=
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG,
      map_mul' := hFmul, map_add' := hFadd }
  refine ⟨e', ?_, ?_⟩
  · intro c
    apply hinjZ
    change Polynomial.expand _ s (F _).1 = _
    rw [hF]
    have : (⟨_, hexp D1 _ (algebraMap Γ(X, ⊤) ((s : ℚ) • D1).sectionRing
        (scalarsToGlobalSections ℂ sX c)).2⟩ : D1.sectionRing) =
        algebraMap Γ(X, ⊤) D1.sectionRing (scalarsToGlobalSections ℂ sX c) :=
      Subtype.ext (by simp [Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply])
    rw [this, he1]
    simp [Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply]
  · intro p m
    change _ ↔ (F p).1.support ⊆ {m}
    rw [← fmr_support_expand_subset p.1 hs m, ← fmr_support_expand_subset (F p).1 hs m, hF]
    exact he2 ⟨_, hexp D1 p.1 p.2⟩ (s * m)

/-- `fmr_veronese` with the source divisor given up to equality. -/
private theorem fmr_veronese' {X Z : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (sX : X ⟶ Spec (.of ℂ)) (sZ : Z ⟶ Spec (.of ℂ)) {D1 : QDivisor X} {D2 : QDivisor Z}
    (e : D1.sectionRing ≃+* D2.sectionRing)
    (he1 : ∀ c : ℂ, e (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
        algebraMap _ _ (scalarsToGlobalSections ℂ sZ c))
    (he2 : ∀ (p : D1.sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
          (e p : Polynomial ((rationalFunctionsPresheaf Z).obj (.op ⊤))).support ⊆ {m}))
    (s : ℕ) (hs : 0 < s) (E1 : QDivisor X) (hE1 : (s : ℚ) • D1 = E1) :
    ∃ e' : E1.sectionRing ≃+* ((s : ℚ) • D2).sectionRing,
      (∀ c : ℂ, e' (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
        algebraMap _ _ (scalarsToGlobalSections ℂ sZ c)) ∧
      ∀ (p : E1.sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
          (e' p : Polynomial ((rationalFunctionsPresheaf Z).obj (.op ⊤))).support ⊆ {m}) := by
  subst hE1
  exact fmr_veronese sX sZ e he1 he2 s hs

set_option maxHeartbeats 1000000 in
/-- A graded isomorphism of section rings of `ℂ`-algebras gives, in each degree `m`, an injective
`ℂ`-linear map `H⁰(X, ⌊mD₁⌋) → H⁰(Z, ⌊mD₂⌋)`; so `h⁰(X, ⌊mD₁⌋) ≤ h⁰(Z, ⌊mD₂⌋)`. -/
private theorem fmr_rank_le_of_ringEquiv {X Z : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    (sX : X ⟶ Spec (.of ℂ)) (sZ : Z ⟶ Spec (.of ℂ)) {D1 : QDivisor X} {D2 : QDivisor Z}
    (e : D1.sectionRing ≃+* D2.sectionRing)
    (he1 : ∀ c : ℂ, e (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
        algebraMap _ _ (scalarsToGlobalSections ℂ sZ c))
    (he2 : ∀ (p : D1.sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
          (e p : Polynomial ((rationalFunctionsPresheaf Z).obj (.op ⊤))).support ⊆ {m}))
    (m : ℕ) :
    letI : Module ℂ ((m • D1).roundDown.divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections ℂ sX)
    letI : Module ℂ ((m • D2).roundDown.divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections ℂ sZ)
    Module.rank ℂ ((m • D1).roundDown.divisorialSubmodule ⊤) ≤
      Module.rank ℂ ((m • D2).roundDown.divisorialSubmodule ⊤) := by
  classical
  letI : Module ℂ ((m • D1).roundDown.divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections ℂ sX)
  letI : Module ℂ ((m • D2).roundDown.divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections ℂ sZ)
  have hmon : ∀ x : (m • D1).roundDown.divisorialSubmodule ⊤,
      Polynomial.monomial m x.1 ∈ D1.sectionRing := by
    intro x j
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; exact x.2
    · exact Submodule.zero_mem _
  let T : (m • D1).roundDown.divisorialSubmodule ⊤ → (m • D2).roundDown.divisorialSubmodule ⊤ :=
    fun x => ⟨(e ⟨_, hmon x⟩).1.coeff m, (e ⟨_, hmon x⟩).2 m⟩
  have hTadd : ∀ x y, T (x + y) = T x + T y := fun x y => by
    apply Subtype.ext
    have : (⟨_, hmon (x + y)⟩ : D1.sectionRing) = ⟨_, hmon x⟩ + ⟨_, hmon y⟩ :=
      Subtype.ext (by simp)
    show (e ⟨_, hmon (x + y)⟩).1.coeff m = (e ⟨_, hmon x⟩).1.coeff m + (e ⟨_, hmon y⟩).1.coeff m
    rw [this, map_add, Subalgebra.coe_add, Polynomial.coeff_add]
  have hTsmul : ∀ (c : ℂ) x, T (c • x) = c • T x := fun c x => by
    apply Subtype.ext
    have h1 : (⟨_, hmon (c • x)⟩ : D1.sectionRing) =
        algebraMap _ _ (scalarsToGlobalSections ℂ sX c) * ⟨_, hmon x⟩ := by
      apply Subtype.ext
      change Polynomial.monomial m ((scalarsToGlobalSections ℂ sX c) • x.1) = _
      rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply,
        Algebra.smul_def, ← Polynomial.C_mul_monomial]
    change (e ⟨_, hmon (c • x)⟩).1.coeff m =
      (scalarsToGlobalSections ℂ sZ c) • (e ⟨_, hmon x⟩).1.coeff m
    rw [h1, map_mul, he1, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, Algebra.smul_def]
  let Tl : (m • D1).roundDown.divisorialSubmodule ⊤ →ₗ[ℂ]
      (m • D2).roundDown.divisorialSubmodule ⊤ :=
    { toFun := T, map_add' := hTadd, map_smul' := hTsmul }
  refine LinearMap.rank_le_of_injective Tl fun x y hxy => ?_
  have hsub : ∀ z, (e ⟨_, hmon z⟩).1.support ⊆ {m} := fun z =>
    (he2 ⟨_, hmon z⟩ m).1 (show (Polynomial.monomial m z.1).support ⊆ {m} from
      Polynomial.support_monomial' _ _)
  have hval : ∀ z, (e ⟨_, hmon z⟩).1 =
      Polynomial.monomial m ((e ⟨_, hmon z⟩).1.coeff m) := fun z => by
    ext j
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · exact congrArg (fun t => (e ⟨_, hmon z⟩).1.coeff t) h.symm
    · exact Polynomial.notMem_support_iff.1 fun hj => h (Finset.mem_singleton.1 (hsub z hj)).symm
  have hT : ∀ z, (Tl z).1 = (e ⟨_, hmon z⟩).1.coeff m := fun _ => rfl
  have : e ⟨_, hmon x⟩ = e ⟨_, hmon y⟩ := by
    apply Subtype.ext
    rw [hval x, hval y, ← hT, ← hT, hxy]
  have := congrArg Subtype.val (e.injective this)
  exact Subtype.ext (Polynomial.monomial_injective m this)

end SectionRingIso

/-! ### The steps of the reduction -/

section Steps

/-- Some positive multiple of a `ℚ`-divisor is integral. -/
private theorem fmrc_exists_nsmul_eq_toQDivisor {X : Scheme.{0}} (Δ : QDivisor X) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∃ E : Divisor X, Divisor.toQDivisor E = b₀ • Δ := by
  classical
  set m : ℕ := ∏ E ∈ Δ.support, (Δ E).den with hm
  have hint : ∀ E, ∃ n : ℤ, (m • Δ).coeff E = n := by
    intro E
    by_cases hE : E ∈ Δ.support
    · obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun E => (Δ E).den) hE
      refine ⟨(c : ℤ) * (Δ E).num, ?_⟩
      rw [DivisorWithCoeffs.coeff_smul, nsmul_eq_mul, DivisorWithCoeffs.coeff_apply]
      have h1 : ((Δ E).den : ℚ) * Δ E = (Δ E).num := Rat.den_mul_eq_num _
      have h2 : (m : ℚ) = ((Δ E).den : ℚ) * c := by exact_mod_cast hc
      push_cast
      rw [h2, ← h1]
      ring
    · refine ⟨0, ?_⟩
      rw [Finsupp.notMem_support_iff] at hE
      simp [DivisorWithCoeffs.coeff_apply, hE]
  have hmpos : 0 < m := Finset.prod_pos fun E _ => (Δ E).den_pos
  obtain ⟨E, hE⟩ := (QDivisor.mem_range_toQDivisor_iff _).2 hint
  exact ⟨m, hmpos, E, hE⟩

/-- Rounding down `m D` does not depend on whether `D` is read as a `ℚ`- or an `ℝ`-divisor. -/
private theorem fmrc_roundDown_nsmul_toRDivisor {Y : Scheme.{0}} (m : ℕ) (D : QDivisor Y) :
    DivisorWithCoeffs.roundDown (m • QDivisor.toRDivisor D) =
      DivisorWithCoeffs.roundDown (m • D) := by
  ext E
  simp only [DivisorWithCoeffs.coeff_roundDown]
  simp
  rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.floor_cast]

/-- `(c a) (P + E) = c (a P + a E)` for `ℚ`-divisors. -/
private theorem fmrc_smul_add_eq {X : Scheme.{0}} (P E : QDivisor X) (c a : ℕ) :
    ((c * a : ℕ) : ℚ) • (P + E) = c • (a • P + a • E) := by
  refine Finsupp.ext fun Q => ?_
  change DivisorWithCoeffs.coeff _ Q = DivisorWithCoeffs.coeff _ Q
  simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add, nsmul_eq_mul,
    smul_eq_mul]
  push_cast
  ring

/-- The `ℝ`-divisor of an effective `ℚ`-divisor is effective. -/
private theorem fmrc_isEffective_toRDivisor {X : Scheme.{0}} {Δ : QDivisor X} (hΔ : 0 ≤ Δ) :
    (QDivisor.toRDivisor Δ).IsEffective := fun P => by
  rw [QDivisor.coeff_toRDivisor]
  exact_mod_cast DivisorWithCoeffs.isEffective_iff_nonneg.2 hΔ P

/-- A nonnegative multiple of an effective `ℚ`-divisor is effective. -/
private theorem fmrc_smul_nonneg {X : Scheme.{0}} {E : QDivisor X} (hE : 0 ≤ E) (c : ℕ) :
    0 ≤ (c : ℚ) • E :=
  DivisorWithCoeffs.isEffective_iff_nonneg.1 fun Q => by
    rw [DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (DivisorWithCoeffs.isEffective_iff_nonneg.2 hE Q)

/-- The pull-back of `m • D` is `m` times the pull-back of `D`. -/
private theorem fmrc_isPullback_nsmul {X X' : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (μ : X' ⟶ X) {D : QDivisor X}
    (hD : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ D.supp)
    {L' : QDivisor X'} (hL' : D.IsPullback μ hD L') (m : ℕ)
    (hm : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ (m • D).supp) :
    (m • D).IsPullback μ hm (m • L') := by
  intro n hn D₀ hD₀ hc
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have : D₀ = 0 := Divisor.toQDivisor_injective (by rw [hD₀]; simp)
    subst this
    exact ⟨0, by simp, Divisor.isPullback_zero _⟩
  · have h' : Divisor.toQDivisor D₀ = ((n * m : ℕ) : ℤ) • D := by
      rw [hD₀, ← natCast_zsmul D m, ← mul_smul]
      push_cast
      rfl
    obtain ⟨D', h1, h2⟩ := hL' (n * m) (Nat.mul_pos hn hm0) D₀ h' hc
    refine ⟨D', ?_, h2⟩
    rw [h1, ← natCast_zsmul L' m, ← mul_smul]
    push_cast
    rfl

/-- Pull-backs of equal divisors are equal. -/
private theorem fmrc_isPullback_congr {X X' : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (μ : X' ⟶ X) {D₁ D₂ : QDivisor X} (h : D₁ = D₂) {L₁ L₂ : QDivisor X'} (hL : L₁ = L₂)
    (hD₁ : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ D₁.supp)
    (hD₂ : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ D₂.supp) :
    D₁.IsPullback μ hD₁ L₁ → D₂.IsPullback μ hD₂ L₂ := by
  subst h; subst hL; exact id

/-- On a smooth normal variety, the divisor of a nonzero rational top form is canonical. -/
private theorem fmrc_isCanonicalDivisor_divisorOfForm {Y : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {sY : Y ⟶ Spec (.of ℂ)}
    [LocallyOfFiniteType sY] (hY : IsNormalVariety ℂ sY) (hsm : IsSmoothScheme sY) {n : ℕ}
    (hn : topologicalKrullDim Y = n) {ω : RationalPluriForms sY n 1} (hω : ω ≠ 0) :
    (divisorOfForm ω).IsCanonicalDivisor sY n := by
  haveI := hY.1
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme sY hsm hn
  exact hK₀.of_linearlyEquivalent <| by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hω

/-- A prime divisor whose support lies in `Supp G` is a component of `G`. -/
private theorem fmrc_mem_support_of_support_subset_supp {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {G : Divisor X} {Q : Mori.PrimeDivisor X}
    (h : (Q.support : Set X) ⊆ G.supp) : Q ∈ G.support := by
  have hη : Q.genericPoint ∈ (Q.support : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨E', hE', hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp (h hη)
  rw [MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hmem] at hE'
  exact Finsupp.mem_support_iff.2 hE'

open TopologicalSpace MMP.Fourfold in
/-- A prime divisor which a proper birational morphism `h` onto a normal variety does not map onto
a prime divisor lies over a point of coheight at least two. -/
private theorem fmrc_two_le_coheight_of_transformPrimeDivisor_eq_none {Y Z : Scheme.{0}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Z]
    {sZ : Z ⟶ Spec (.of ℂ)} (hZn : IsNormalVariety ℂ sZ) {h : Y ⟶ Z} [IsProper h]
    (hYv : MMP.Mori.IsVariety ℂ (h ≫ sZ)) (hhb : IsBirationalMorphism h)
    {P : MMP.Mori.PrimeDivisor Y}
    (hP : RationalMap.transformPrimeDivisor h.toRationalMap P = none) :
    2 ≤ Order.coheight (h P.genericPoint) := by
  haveI := isSeparated_toTerminal_of_isNormalVariety hZn
  haveI : IsDominant h := hhb.isDominant
  haveI : IsNormal Z := hZn.2
  haveI : LocallyOfFiniteType sZ := hZn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  by_contra hlt
  have hle : Order.coheight (h P.genericPoint) ≤ 1 := by
    by_contra h1
    exact hlt (Order.add_one_le_of_lt (not_le.mp h1))
  have hmem := MMP.Mori.mem_biregularLocus_of_ringKrullDim_stalk_le_one hZn h hYv hhb
    (by rw [ringKrullDim_stalk_eq_coheight]; exact_mod_cast hle)
  have hco : Order.coheight (h P.genericPoint) = 1 := by
    rw [MMP.Positivity.coheight_map_of_mem_biregularLocus h hmem, P.coheight_genericPoint]
  have := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff h P
      (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hco)).mpr
      (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hco).symm
  rw [hP] at this
  cases this

/-- A prime divisor of `X'` which `μ` does not map onto a prime divisor of `X` is
`μ`-exceptional. -/
private theorem fmrc_isExceptionalPrimeDivisor_of_transform_eq_none {X X' : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] (hXn : IsNormalVariety ℂ sX) (μ : X' ⟶ X) [IsProper μ]
    (hX'n : IsNormalVariety ℂ (μ ≫ sX)) (hμ : IsBirationalMorphism μ) (Q : Mori.PrimeDivisor X')
    (hQ : RationalMap.transformPrimeDivisor μ.toRationalMap Q = none) :
    IsExceptionalPrimeDivisor sX μ Q := by
  haveI : LocallyOfFiniteType sX := hXn.1.toLocallyOfFiniteType
  have h2 := fmrc_two_le_coheight_of_transformPrimeDivisor_eq_none hXn hX'n.1 hμ hQ
  refine ⟨hX'n, hμ, ‹_›, ?_⟩
  by_contra hne
  exact ProperDivisorOver.not_two_le_coheight_of_not_isExceptional _ hne h2

/-- **Steps 1–2 (the Iitaka fibration and the crepant model) and the inputs of Step 3.** With
`l = κ(X, K_X + Δ)`: an integer `b ≥ 1`, a smooth projective model `μ : X' ⟶ X` with an
Iitaka fibration `f : X' ⟶ Y`, `dim Y = l`, and the crepant boundary `Δ'` with `(X', Δ')` klt,
`bΔ'` integral and the hypotheses of the canonical bundle formula for `(f, Δ', b)`; the sections of
`ib(K_X + Δ)` and `ib(K_{X'} + Δ')` agree under `μ^*`; and `h⁰(X, ⌊ i m₁ b (K_X + Δ) ⌋)` is at
least `binom(i + l, l)`. -/
private theorem fmr_xside {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hsm : IsSmoothScheme sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0)
    {S : Divisor X} (hS : IsSNCDivisor sX S) (Δ : QDivisor X) (hΔ : 0 ≤ Δ)
    (hΔS : ∀ P, Δ.coeff P ≠ 0 → P ∈ S.support) (hΔ1 : ∀ P, Δ.coeff P < 1)
    (hκ : 1 ≤ RDivisor.iitakaDimension sX
      (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + Δ))) :
    ∃ (l b : ℕ) (X' : Scheme.{0}) (_ : IsIntegral X') (_ : IsLocallyNoetherian X')
      (_ : IsNormal X') (_ : CompactSpace X') (μ : X' ⟶ X) (_ : IsDominant μ)
      (_ : LocallyOfFiniteType (μ ≫ sX)) (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
      (_ : IsIntegral Y) (_ : IsLocallyNoetherian Y) (_ : IsNormal Y) (f : X' ⟶ Y)
      (_ : IsDominant f) (Δ' : QDivisor X'),
      RDivisor.iitakaDimension sX
        (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) = l ∧ 1 ≤ l ∧
      1 ≤ b ∧ topologicalKrullDim Y = l ∧
      Mori.IsProjectiveVariety ℂ (μ ≫ sX) ∧ Mori.IsProjectiveVariety ℂ sY ∧
      IsContraction ℂ sY (μ ≫ sX) f ∧ pullbackRationalPluriForms sX μ Ω ≠ 0 ∧
      IsKawamataLogTerminal (μ ≫ sX) n (divisorOfForm (pullbackRationalPluriForms sX μ Ω))
        (QDivisor.toRDivisor Δ') ∧
      (∀ P, ∃ m : ℤ, (b : ℚ) * Δ'.coeff P = m) ∧
      (letI := functionFieldMapAlgebra f;
        horizontalSections f ((b : ℚ) •
          (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ')) ≠ ⊥) ∧
      (∀ i : ℕ, 1 ≤ i → letI := functionFieldMapAlgebra f;
        Module.rank Y.functionField
          (horizontalSections f (((i * b : ℕ) : ℚ) •
            (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ'))) ≤ 1) ∧
      (∀ i : ℕ, (fun x => (1 : X'.functionField) ^ i * functionFieldMap μ x) '' Set.range
          (fun φ : (i • ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ))).roundDown.divisorialSubmodule ⊤ =>
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) =
        Set.range (fun ψ : (i • ((b : ℚ) • (Divisor.toQDivisor
            (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ'))).roundDown.divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField X' (Divisor.sectionToRationalFunctions ψ))) ∧
      ∃ m₁ : ℕ, 1 ≤ m₁ ∧ ∀ i : ℕ,
        letI : Module ℂ (((i * m₁) • ((b : ℚ) •
            (Divisor.toQDivisor (divisorOfForm Ω) + Δ))).roundDown.divisorialSubmodule ⊤) :=
          Module.compHom _ (scalarsToGlobalSections ℂ sX);
        (((i + l).choose l : ℕ) : Cardinal) ≤ Module.rank ℂ (((i * m₁) • ((b : ℚ) •
            (Divisor.toQDivisor (divisorOfForm Ω) + Δ))).roundDown.divisorialSubmodule ⊤) := by
  classical
  haveI hXv : Mori.IsVariety ℂ sX := hX.toIsVariety
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  -- `b₀ ≥ 1` with `b₀Δ` integral, and the integral divisor `L = b₀(K_X + Δ)`
  obtain ⟨b₀, hb₀, EΔ, hEΔ⟩ := fmrc_exists_nsmul_eq_toQDivisor Δ
  have hL : Divisor.toQDivisor (b₀ • divisorOfForm Ω + EΔ) =
      b₀ • (Divisor.toQDivisor (divisorOfForm Ω) + Δ) := by
    rw [map_add, map_nsmul, hEΔ, smul_add]
  have hLR : Divisor.toRDivisor (b₀ • divisorOfForm Ω + EΔ) =
      b₀ • QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + Δ) := by
    rw [← QDivisor.toRDivisor_toQDivisor, hL, map_nsmul]
  have hκL : RDivisor.iitakaDimension sX (Divisor.toRDivisor (b₀ • divisorOfForm Ω + EΔ)) =
      RDivisor.iitakaDimension sX
        (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) := by
    rw [hLR]; exact RDivisor.iitakaDimension_nsmul sX _ hb₀
  have hκ0 : 0 ≤ RDivisor.iitakaDimension sX
      (Divisor.toRDivisor (b₀ • divisorOfForm Ω + EΔ)) := by
    rw [hκL]; exact zero_le_one.trans hκ
  -- Step 1: the Iitaka fibration
  obtain ⟨m₀, X', _, _, _, _, μ, _, Y, sY, _, _, _, _, f, _, A, u, hI, G, hGsnc, hGΔ, hGexc⟩ :=
    MMP.Mori.Divisor.exists_isIitakaFibration hX hsm (b₀ • divisorOfForm Ω + EΔ) hκ0 Δ
  haveI hX'v : Mori.IsVariety ℂ (μ ≫ sX) := hI.isProjectiveVariety.toIsVariety
  haveI : LocallyOfFiniteType (μ ≫ sX) := hX'v.toLocallyOfFiniteType
  have hX'n : IsNormalVariety ℂ (μ ≫ sX) := ⟨hX'v, inferInstance⟩
  have hμb : IsBirationalMorphism μ := hI.isBirationalMorphism
  haveI : IsProper sX := isProper_of_isProjectiveMorphism sX hX.isProjective
  haveI : IsProper (μ ≫ sX) :=
    isProper_of_isProjectiveMorphism (μ ≫ sX) hI.isProjectiveVariety.isProjective
  haveI : IsProper μ := IsProper.of_comp μ sX
  haveI := hI.isSmoothVariety
  have hX'sm : IsSmoothScheme (μ ≫ sX) := (isSmoothScheme_iff _).mpr inferInstance
  have hn' : topologicalKrullDim X' = n :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (μ ≫ sX) hμb).symm.trans hn
  have hm₀ : 1 ≤ m₀ := hI.one_le
  -- Step 2: the crepant model
  have hK : (divisorOfForm Ω).IsCanonicalDivisor sX n :=
    fmrc_isCanonicalDivisor_divisorOfForm hXn hsm hn hΩ
  have hkltX : IsKawamataLogTerminal sX n (divisorOfForm Ω) (QDivisor.toRDivisor Δ) :=
    isKawamataLogTerminal_of_isSNCDivisor sX hXv hsm hS (fmrc_isEffective_toRDivisor hΔ)
      (fun P hP => hΔS P (by simpa [QDivisor.coeff_toRDivisor] using hP))
      (fun P => by rw [QDivisor.coeff_toRDivisor]; exact_mod_cast hΔ1 P) hK
  have hb₀c : ((b₀ : ℤ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).IsCartierDivisor :=
    ⟨b₀ • divisorOfForm Ω + EΔ, by rw [hL, natCast_zsmul],
      MMP.Fourfold.isCartier_of_isSmoothScheme hsm _⟩
  have hG : ∀ Q : Mori.PrimeDivisor X',
      (RationalMap.transformPrimeDivisor μ.toRationalMap Q = none ∨
        (Q.support : Set X') ⊆ μ ⁻¹' (Δ.supp : Set X)) → Q ∈ G.support := by
    rintro Q (hQ | hQ)
    · exact fmrc_mem_support_of_support_subset_supp
        (hGexc Q (fmrc_isExceptionalPrimeDivisor_of_transform_eq_none hXn μ hX'n hμb Q hQ))
    · exact fmrc_mem_support_of_support_subset_supp (hQ.trans hGΔ)
  obtain ⟨Δ', E, hΔ'0, hE0, ⟨hB, P, hP, hcrep⟩, hEt, hΔ'G, hΔ'1, hb₀Δ'⟩ :=
    IsKawamataLogTerminal.exists_isPullback_add_exceptional sX Ω hΩ Δ hkltX b₀ hb₀ hb₀c μ hμb
      hX'n G hG
  have hΩ' : pullbackRationalPluriForms sX μ Ω ≠ 0 :=
    MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' μ
      hμb.functionFieldMap_bijective
      (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn) hΩ
  have hK' : (divisorOfForm (pullbackRationalPluriForms sX μ Ω)).IsCanonicalDivisor (μ ≫ sX) n :=
    fmrc_isCanonicalDivisor_divisorOfForm hX'n hX'sm hn' hΩ'
  have hklt' : IsKawamataLogTerminal (μ ≫ sX) n
      (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) (QDivisor.toRDivisor Δ') :=
    isKawamataLogTerminal_of_isSNCDivisor (μ ≫ sX) hX'v hX'sm hGsnc
      (fmrc_isEffective_toRDivisor hΔ'0)
      (fun Q hQ => hΔ'G Q (by simpa [QDivisor.coeff_toRDivisor] using hQ))
      (fun Q => by rw [QDivisor.coeff_toRDivisor]; exact_mod_cast hΔ'1 Q) hK'
  have hbΔ' : ∀ Q, ∃ m : ℤ, ((m₀ * b₀ : ℕ) : ℚ) * Δ'.coeff Q = m := fun Q => by
    obtain ⟨m, hm⟩ := hb₀Δ' Q
    exact ⟨m₀ * m, by push_cast; rw [mul_assoc, hm]⟩
  -- the pull-back `M = b₀P` of `L` and the exceptional part `b₀E`
  have hBL : ∀ Z : irreducibleComponents X',
      μ (componentGenericPoint X' Z) ∉ (Divisor.toQDivisor (b₀ • divisorOfForm Ω + EΔ)).supp :=
    fun Z => MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' μ _ Z
  have hLP : (Divisor.toQDivisor (b₀ • divisorOfForm Ω + EΔ)).IsPullback μ hBL (b₀ • P) :=
    fmrc_isPullback_congr μ hL.symm rfl _ _ (fmrc_isPullback_nsmul μ hB hP b₀
      (fun Z => MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant'
        μ _ Z))
  have hE'0 : 0 ≤ b₀ • E := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]; exact fmrc_smul_nonneg hE0 b₀
  have hμE' : RationalMap.transformDivisor (X := X') μ.toRationalMap (b₀ • E) = 0 := by
    rw [map_nsmul, hEt, smul_zero]
  -- Step 3: the inputs of the canonical bundle formula
  have hV : letI := functionFieldMapAlgebra f
      horizontalSections f (((m₀ * b₀ : ℕ) : ℚ) •
        (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ')) ≠ ⊥ := by
    letI := functionFieldMapAlgebra f
    rw [hcrep, fmrc_smul_add_eq]
    exact hI.horizontalSections_ne_bot hBL hLP hE'0
  have hrank : ∀ i : ℕ, 1 ≤ i → letI := functionFieldMapAlgebra f;
      Module.rank Y.functionField
        (horizontalSections f (((i * (m₀ * b₀) : ℕ) : ℚ) •
          (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ'))) ≤ 1 := by
    intro i hi
    letI := functionFieldMapAlgebra f
    rw [hcrep, ← mul_assoc, fmrc_smul_add_eq]
    exact hI.rank_horizontalSections_le_one hXn hBL hLP hE'0 hμE' (Nat.mul_pos hi hm₀)
  -- the crepant identification of sections
  have hbD : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉
      (((m₀ * b₀ : ℕ) : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).supp :=
    fun Z => MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' μ _ Z
  have hbDP : (((m₀ * b₀ : ℕ) : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).IsPullback μ hbD
      (((m₀ * b₀ : ℕ) : ℚ) • P) :=
    fmrc_isPullback_congr μ (Nat.cast_smul_eq_nsmul ℚ _ _).symm
      (Nat.cast_smul_eq_nsmul ℚ _ _).symm _ _ (fmrc_isPullback_nsmul μ hB hP (m₀ * b₀)
        (fun Z => MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant'
          μ _ Z))
  have hbEt : RationalMap.transformDivisor (X := X') μ.toRationalMap
      (((m₀ * b₀ : ℕ) : ℚ) • E) = 0 := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, hEt, smul_zero]
  have hsec := fun i => image_sections_roundDown_nsmul_eq_of_isPullback_add hXn μ hX'n hμb
    (MMP.Fourfold.isQCartier_of_isSmoothScheme hsm _) hbD hbDP (fmrc_smul_nonneg hE0 _) hbEt
    (D' := ((m₀ * b₀ : ℕ) : ℚ) •
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ'))
    (by rw [hcrep, smul_add]) i
  -- the supremum defining `κ` is attained, and the growth bound
  have hbR : QDivisor.toRDivisor (((m₀ * b₀ : ℕ) : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) =
      (m₀ * b₀) • QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + Δ) := by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  have hκb : RDivisor.iitakaDimension sX
      (QDivisor.toRDivisor (((m₀ * b₀ : ℕ) : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ))) =
      RDivisor.iitakaDimension sX
        (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) := by
    rw [hbR]; exact RDivisor.iitakaDimension_nsmul sX _ (Nat.mul_pos hm₀ hb₀)
  obtain ⟨m₁, l, hm₁, hm₁ne, hκl, htr⟩ := MMP.Mori.Divisor.exists_m₀ (sX := sX)
    (QDivisor.toRDivisor (((m₀ * b₀ : ℕ) : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)))
    (by rw [hκb]; exact zero_le_one.trans hκ)
  rw [fmrc_roundDown_nsmul_toRDivisor] at hm₁ne htr
  rw [hκb] at hκl
  have hl : RDivisor.iitakaDimension sX
      (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) = l := by
    rw [hκl]; rfl
  have hl1 : 1 ≤ l := by
    have h1 := hκ
    rw [hl] at h1
    exact_mod_cast h1
  have hYl : topologicalKrullDim Y = l := hI.topologicalKrullDim_eq.trans (hκL.trans hl)
  refine ⟨l, m₀ * b₀, X', inferInstance, inferInstance, inferInstance, inferInstance, μ,
    inferInstance, inferInstance, Y, sY, inferInstance, inferInstance, inferInstance, f,
    inferInstance, Δ', hl, hl1, Nat.mul_pos hm₀ hb₀, hYl, hI.isProjectiveVariety,
    hI.isProjectiveVariety_target, hI.isContraction, hΩ', hklt', hbΔ', hV, hrank,
    fun i => by simpa using hsec i, m₁, hm₁, fun i => ?_⟩
  exact DivisorWithCoeffs.choose_le_rank_sections_roundDown_of_le_trdeg sX
    (((m₀ * b₀ : ℕ) : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) m₁ l hm₁ne
    (Cardinal.toENat_eq_natCast.1 htr).ge i

/-- A variety over a field has finite dimension. -/
private theorem fmr_exists_dim {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [CompactSpace X] :
    ∃ n : ℕ, topologicalKrullDim X = n := by
  have h1 := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX
  induction hd : topologicalKrullDim X using WithBot.recBotCoe with
  | bot =>
    exact ((Order.krullDim_eq_bot_iff.mp hd).false
      (⟨closure {genericPoint X}, isIrreducible_singleton.closure, isClosed_closure⟩ :
        TopologicalSpace.IrreducibleCloseds X)).elim
  | coe d =>
    lift d to ℕ using fun h => h1 (by rw [hd, h]; rfl)
    exact ⟨d, rfl⟩

/-- The pull-back of `m • D` is `m` times the pull-back of `D`. -/
private theorem fmr_isPullback_nsmul {X X' : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (μ : X' ⟶ X) {D : QDivisor X}
    (hD : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ D.supp)
    {L' : QDivisor X'} (hL' : D.IsPullback μ hD L') (m : ℕ)
    (hm : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ (m • D).supp) :
    (m • D).IsPullback μ hm (m • L') := by
  intro n hn D₀ hD₀ hc
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have : D₀ = 0 := Divisor.toQDivisor_injective (by rw [hD₀]; simp)
    subst this
    exact ⟨0, by simp, Divisor.isPullback_zero _⟩
  · have h' : Divisor.toQDivisor D₀ = ((n * m : ℕ) : ℤ) • D := by
      rw [hD₀, ← natCast_zsmul D m, ← mul_smul]
      push_cast
      rfl
    obtain ⟨D', h1, h2⟩ := hL' (n * m) (Nat.mul_pos hn hm0) D₀ h' hc
    refine ⟨D', ?_, h2⟩
    rw [h1, ← natCast_zsmul L' m, ← mul_smul]
    push_cast
    rfl

/-- Pull-backs of equal divisors are equal. -/
private theorem fmr_isPullback_congr {X X' : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (μ : X' ⟶ X) {D₁ D₂ : QDivisor X} (h : D₁ = D₂) {L₁ L₂ : QDivisor X'} (hL : L₁ = L₂)
    (hD₁ : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ D₁.supp)
    (hD₂ : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ D₂.supp) :
    D₁.IsPullback μ hD₁ L₁ → D₂.IsPullback μ hD₂ L₂ := by
  subst h; subst hL; exact id

/-- If `D₀ = m • D` for an integral divisor `D₀`, then `D = m⁻¹ • D₀` as `ℝ`-divisors. -/
private theorem fmra_toRDivisor_eq_inv_smul {X : Scheme.{0}} {D : QDivisor X} {D₀ : Divisor X}
    {m : ℕ} (hm : (m : ℝ) ≠ 0) (h : Divisor.toQDivisor D₀ = (m : ℤ) • D) :
    QDivisor.toRDivisor D = (m : ℝ)⁻¹ • Divisor.toRDivisor D₀ := by
  ext P
  have := congrArg (fun T : QDivisor X => T.coeff P) h
  simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
    Int.cast_natCast] at this
  simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
    smul_eq_mul]
  rw [show ((D₀.coeff P : ℤ) : ℝ) = (((D₀.coeff P : ℤ) : ℚ) : ℝ) by push_cast; rfl, this]
  push_cast
  field_simp

/-- The pull-back of a `ℚ`-Cartier `ℚ`-divisor is an `ℝ`-Cartier pull-back. -/
private theorem fmra_isRCartierPullback_of_isPullback {X Y : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] {f : Y ⟶ X} {D : QDivisor X}
    (hDq : D.IsQCartier) {hB : ∀ Z, f (componentGenericPoint Y Z) ∉ D.supp} {G : QDivisor Y}
    (hG : D.IsPullback f hB G) :
    IsRCartierPullback f (QDivisor.toRDivisor D) (QDivisor.toRDivisor G) := by
  have hm := QDivisor.cartierIndex_pos hDq
  obtain ⟨D₀, hD₀, hD₀c⟩ := QDivisor.isCartierDivisor_cartierIndex_smul hDq
  obtain ⟨D₀', hD₀', hp⟩ := hG _ hm D₀ hD₀ hD₀c
  have hmR : ((D.cartierIndex hDq : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨1, fun _ => ((D.cartierIndex hDq : ℕ) : ℝ)⁻¹, fun _ => D₀, fun _ => D₀',
    fun _ => hD₀c, ?_, fun _ => ⟨_, hp⟩, ?_⟩
  · rw [Fin.sum_univ_one]
    exact fmra_toRDivisor_eq_inv_smul hmR hD₀
  · rw [Fin.sum_univ_one]
    exact fmra_toRDivisor_eq_inv_smul hmR hD₀'

/-- For a klt-trivial fibration `f : (Xs, B) → C`, with rational form `Ω`, unit `φ` and
`ℚ`-divisor `D`, and a proper birational morphism `ρ : W ⟶ C` from a normal variety `W`, there
are a normal integral scheme `X'` with a dominant morphism `νX : X' ⟶ Xs`, a morphism
`f' : X' ⟶ W`, a `ℚ`-divisor `B'` on `X'`, a unit `φ'` of `K(X')` and a `ℚ`-divisor `D'` on `W`
such that `f' : (X', B') → W`, with `νX` and `(φ', D')`, is the fibration induced by `ρ`
(`Flips.IsInducedFibration`). -/
private theorem fmr_exists_isInducedFibration {Xs : Scheme.{0}} {sXs : Xs ⟶ Spec (.of ℂ)}
    [IsIntegral Xs] [IsLocallyNoetherian Xs] [IsNormal Xs] [CompactSpace Xs]
    [LocallyOfFiniteType sXs]
    {C : Scheme.{0}} {sC : C ⟶ Spec (.of ℂ)} [IsIntegral C] [IsLocallyNoetherian C] [IsNormal C]
    {f : Xs ⟶ C} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sXs n 1} {B : QDivisor Xs}
    {r : ℕ} {φ : (RationalFunctions Xs)ˣ} {D : QDivisor C}
    (h : IsKltTrivialFibration sXs sC f n Ω B r φ D)
    {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    (hW : IsNormalVariety ℂ sW) {ρ : W ⟶ C} (hρs : ρ ≫ sC = sW) [IsProper ρ]
    (hρ : IsBirationalMorphism ρ) :
    ∃ (X' : Scheme.{0}) (_ : IsIntegral X') (_ : IsLocallyNoetherian X') (_ : IsNormal X')
      (_ : CompactSpace X') (νX : X' ⟶ Xs) (_ : IsDominant νX)
      (_ : LocallyOfFiniteType (νX ≫ sXs)) (f' : X' ⟶ W) (B' : QDivisor X')
      (φ' : (RationalFunctions X')ˣ) (D' : QDivisor W),
      IsInducedFibration sXs f ρ n Ω (QDivisor.toRDivisor B) φ D νX f'
        (QDivisor.toRDivisor B') φ' D' := by
  classical
  have hf : IsContraction ℂ sC sXs f := h.1
  have hWv : Mori.IsVariety ℂ sW := hW.1
  haveI : IsDominant ρ := hρ.isDominant
  haveI := hWv.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace sW
  have hZv := isIntegral_inducedClosure hf hWv ρ
  haveI hZi : IsIntegral (inducedClosure f ρ).subscheme := hZv.toIsIntegral
  obtain ⟨hNi, hNln, hNn, hNc, hνd, hνlft, -⟩ := indNorm_facts hf ρ hρs hZv
  haveI := hNi
  haveI := hNln
  haveI := hNn
  haveI := hNc
  haveI := hνd
  haveI := hνlft
  have hq : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier := h.2.2.2.2.2.1
  have hDq : D.IsQCartier := h.2.2.2.2.2.2.2.1
  have hKB : ∀ Z : irreducibleComponents (indNorm f ρ), indν f ρ (componentGenericPoint _ Z) ∉
      (Divisor.toQDivisor (divisorOfForm Ω) + B).supp := fun Z =>
    MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' _ _ Z
  set M : QDivisor (indNorm f ρ) := (Divisor.toQDivisor (divisorOfForm Ω) + B).pullback hq hKB
    with hMdef
  have hM : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsPullback (indν f ρ) hKB M :=
    QDivisor.isPullback_pullback hq hKB
  set K' : Divisor (indNorm f ρ) := divisorOfForm (pullbackRationalPluriForms sXs (indν f ρ) Ω)
    with hK'
  have hDρ : ∀ T : irreducibleComponents W, ρ (componentGenericPoint W T) ∉ D.supp := fun T =>
    MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' ρ D T
  have hDP : D.IsPullback ρ hDρ (D.pullback hDq hDρ) := QDivisor.isPullback_pullback hDq hDρ
  have hRC : IsRCartierPullback (indν f ρ)
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B)
      (Divisor.toRDivisor K' + QDivisor.toRDivisor (M - Divisor.toQDivisor K')) := by
    have h1 := fmra_isRCartierPullback_of_isPullback hq hM
    have e1 : QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + B) =
        Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B := by
      rw [map_add, QDivisor.toRDivisor_toQDivisor]
    have e2 : QDivisor.toRDivisor M =
        Divisor.toRDivisor K' + QDivisor.toRDivisor (M - Divisor.toQDivisor K') := by
      rw [map_sub, QDivisor.toRDivisor_toQDivisor]; abel
    rw [← e1, ← e2]
    exact h1
  refine ⟨indNorm f ρ, hNi, hNln, hNn, hNc, indν f ρ, hνd, hνlft, indf f ρ,
    M - Divisor.toQDivisor K', unitPullback (indν f ρ) φ, D.pullback hDq hDρ, ?_⟩
  unfold IsInducedFibration
  exact ⟨hZi, Iso.refl _, (Category.id_comp _).symm, (Category.id_comp _).symm, hRC, rfl,
    hDρ, hDP⟩

/-- **Step 4 (the model).** For the klt-trivial fibration `f : (X, B) → C` of the canonical bundle
formula over a smooth projective `C`, with `a_ℓ(F, X, B) > 0` and `B_C + N ≥ 0`: a smooth
projective `W` with a projective birational `ρ : W ⟶ C`, a canonical divisor `K_W`, an snc divisor
`Σ_W`, the discriminant `B_W = B⁺ - B⁻` (supported in `Σ_W`, coefficients `< 1`) and the nef moduli
part `M_W` of the fibration induced by `ρ`, with `K_W + B_W + M_W = P = ρ^*D`, and an effective
`ρ`-exceptional `E_W` with `B⁻ ≤ ρ^*N + E_W`; moreover `ρ^*(bD) = bP` and `ρ^*` identifies the
sections of `ibD` on `C` and of `ibP` on `W`. -/
private theorem fmr_wside {Xs : Scheme.{0}} {sXs : Xs ⟶ Spec (.of ℂ)} [IsIntegral Xs]
    [IsLocallyNoetherian Xs] [IsNormal Xs] [CompactSpace Xs] [LocallyOfFiniteType sXs]
    {C : Scheme.{0}} {sC : C ⟶ Spec (.of ℂ)} [IsIntegral C] [IsLocallyNoetherian C] [IsNormal C]
    {f : Xs ⟶ C} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sXs n 1} {B : QDivisor Xs}
    {b : ℕ} {φ : (RationalFunctions Xs)ˣ} {D N : QDivisor C}
    (h : IsKltTrivialFibration sXs sC f n Ω B b φ D) (hXs : Mori.IsProjectiveVariety ℂ sXs)
    (hC : Mori.IsProjectiveVariety ℂ sC) (hCsm : IsSmoothScheme sC)
    (hlog : ∀ F : Valuation Xs.functionField ℤᵐ⁰, HasNonemptyCenter ℂ sXs F →
      ∀ a : ℝ, IsLogDiscrepancy sXs n (divisorOfForm Ω) (QDivisor.toRDivisor B) F a → 0 < a)
    (hN0 : 0 ≤ N)
    (hBN : ∀ P, 0 ≤ discriminant sXs f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P +
      (N.coeff P : ℝ)) :
    ∃ (W : Scheme.{0}) (sW : W ⟶ Spec (.of ℂ)) (_ : IsIntegral W) (_ : IsLocallyNoetherian W)
      (_ : IsNormal W) (_ : CompactSpace W) (_ : LocallyOfFiniteType sW) (ρ : W ⟶ C)
      (_ : IsProper ρ) (_ : IsDominant ρ) (d : ℕ) (KW SW : Divisor W)
      (Bp Bm M P NW EW : QDivisor W),
      Mori.IsProjectiveVariety ℂ sW ∧ IsSmoothScheme sW ∧ ρ ≫ sC = sW ∧
      IsBirationalMorphism ρ ∧ IsNormalVariety ℂ sC ∧ IsNormalVariety ℂ sW ∧
      topologicalKrullDim W = topologicalKrullDim C ∧
      KW.IsCanonicalDivisor sW d ∧ IsSNCDivisor sW SW ∧
      Divisor.toQDivisor KW + (Bp - Bm) + M = P ∧
      (∀ Q, (Bp - Bm).coeff Q ≠ 0 → Q ∈ SW.support) ∧ (∀ Q, (Bp - Bm).coeff Q < 1) ∧
      M.IsNef ℂ sW ∧ 0 ≤ Bp ∧ 0 ≤ Bm ∧ (∀ Q, Bp.coeff Q = 0 ∨ Bm.coeff Q = 0) ∧
      (∃ hD : ∀ T : irreducibleComponents W, ρ (componentGenericPoint W T) ∉ ((b : ℚ) • D).supp,
        ((b : ℚ) • D).IsPullback ρ hD ((b : ℚ) • P)) ∧
      (∃ hN : ∀ T : irreducibleComponents W, ρ (componentGenericPoint W T) ∉ N.supp,
        N.IsPullback ρ hN NW) ∧
      0 ≤ EW ∧ RationalMap.transformDivisor ρ.toRationalMap EW = 0 ∧ Bm ≤ NW + EW ∧
      ∀ i : ℕ, (fun x => (1 : W.functionField) ^ i * functionFieldMap ρ x) '' Set.range
          (fun φ : (i • ((b : ℚ) • D)).roundDown.divisorialSubmodule ⊤ =>
            rationalFunctionsEquivFunctionField C (Divisor.sectionToRationalFunctions φ)) =
        Set.range (fun ψ : (i • ((b : ℚ) • P)).roundDown.divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField W (Divisor.sectionToRationalFunctions ψ)) := by
  classical
  haveI : Mori.IsVariety ℂ sC := hC.toIsVariety
  have hCn : IsNormalVariety ℂ sC := ⟨inferInstance, inferInstance⟩
  have hlog' : ∀ (F : Valuation Xs.functionField ℤᵐ⁰) (a : ℝ),
      IsLogDiscrepancy sXs n (divisorOfForm Ω) (QDivisor.toRDivisor B) F a → 0 < a := by
    intro F a ha
    obtain ⟨a', ha', -⟩ := id ha
    exact hlog F ha'.2.2.1 a ha
  obtain ⟨W, sW, _, _, _, _, ρ, SW, hWp, hWsm, hρs, hρp, hρb, hSW, hall⟩ :=
    h.exists_isNef_moduliPart hXs hC hlog'
  haveI : Mori.IsVariety ℂ sW := hWp.toIsVariety
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace sW
  haveI : IsProper sW := isProper_of_isProjectiveMorphism sW hWp.isProjective
  haveI : IsProper (ρ ≫ sC) := hρs ▸ inferInstance
  haveI : IsProper ρ := IsProper.of_comp ρ sC
  haveI : IsDominant ρ := hρb.isDominant
  have hWn : IsNormalVariety ℂ sW := ⟨inferInstance, inferInstance⟩
  have hdimCW := MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sC sW hρb
  obtain ⟨d, hd⟩ := fmr_exists_dim sW
  obtain ⟨KW, hKW⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isSmoothScheme sW hWsm hd
  obtain ⟨X', _, _, _, _, νX, _, _, f', B', φ', P, hind⟩ :=
    fmr_exists_isInducedFibration h hWn hρs hρb
  obtain ⟨hMnef, hBSW, hB1⟩ := hall X' νX f' B' φ' P hind
  obtain ⟨M, hMc, hMn⟩ := hMnef d KW hKW
  have hfin : letI := functionFieldMapAlgebra ρ
      Module.Finite C.functionField W.functionField := by
    letI := functionFieldMapAlgebra ρ
    exact Module.Finite.of_surjective (Algebra.linearMap C.functionField W.functionField)
      (MMP.Mori.IsBirationalMorphism.functionFieldMap_bijective hρb).2
  obtain ⟨BW, hBW⟩ := h.exists_qDivisor_discriminant_eq_of_isInducedFibration hWn hρs hfin hind
  have hind' := hind
  unfold IsInducedFibration at hind'
  obtain ⟨_, _, _, _, _, _, hDρ, hDP⟩ := hind'
  set Bp : QDivisor W := BW.mapCoeffs (fun q => max q 0) (by simp) with hBpdef
  set Bm : QDivisor W := BW.mapCoeffs (fun q => max (-q) 0) (by simp) with hBmdef
  have hBpm : Bp - Bm = BW := by
    ext Q
    simp only [hBpdef, hBmdef, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_mapCoeffs]
    rcases le_total (BW.coeff Q) 0 with h0 | h0
    · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)]; ring
    · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0)]; ring
  have hNq := MMP.Fourfold.isQCartier_of_isSmoothScheme hCsm N
  have hNρ : ∀ T : irreducibleComponents W, ρ (componentGenericPoint W T) ∉ N.supp :=
    fun T => MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' ρ N T
  obtain ⟨NW, hNW, -⟩ := hNq.existsUnique_isPullback hNρ
  have hBWc : ∀ Q : Mori.PrimeDivisor W,
      discriminant (νX ≫ sXs) f' n (divisorOfForm (pullbackRationalPluriForms sXs νX Ω))
        (QDivisor.toRDivisor B') Q = ((Bp.coeff Q - Bm.coeff Q : ℚ) : ℝ) := fun Q => by
    rw [hBW Q, ← DivisorWithCoeffs.coeff_sub, hBpm]
  have hBp0 : 0 ≤ Bp := DivisorWithCoeffs.isEffective_iff_nonneg.1 fun Q => by
    simp [hBpdef]
  have hBm0 : 0 ≤ Bm := DivisorWithCoeffs.isEffective_iff_nonneg.1 fun Q => by
    simp [hBmdef]
  have hBpm' : ∀ Q, Bp.coeff Q = 0 ∨ Bm.coeff Q = 0 := fun Q => by
    simp only [hBpdef, hBmdef, DivisorWithCoeffs.coeff_mapCoeffs]
    rcases le_total (BW.coeff Q) 0 with h0 | h0
    · left; exact max_eq_right h0
    · right; exact max_eq_right (neg_nonpos.2 h0)
  obtain ⟨EW, hEW0, hEWt, hBmle⟩ :=
    h.exists_le_pullback_add_of_isInducedFibration hN0 hNq hBN hWn hρs hρb hNρ hNW hind hBp0
      hBm0 hBpm' hBWc
  -- the pull-back of `bD`
  have hbD : (b : ℚ) • D = b • D := Nat.cast_smul_eq_nsmul ℚ b D
  have hbP : (b : ℚ) • P = b • P := Nat.cast_smul_eq_nsmul ℚ b P
  have hbDρ : ∀ T : irreducibleComponents W, ρ (componentGenericPoint W T) ∉ ((b : ℚ) • D).supp :=
    fun T => MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' ρ _ T
  have hbDP : ((b : ℚ) • D).IsPullback ρ hbDρ ((b : ℚ) • P) := by
    have := fmr_isPullback_nsmul ρ hDρ hDP b (by rw [← hbD]; exact hbDρ)
    exact fmr_isPullback_congr ρ hbD.symm hbP.symm _ _ this
  have hbDq := MMP.Fourfold.isQCartier_of_isSmoothScheme hCsm ((b : ℚ) • D)
  have hsec := fun i => image_sections_roundDown_nsmul_eq_of_isPullback_add hCn ρ
    (by rw [hρs]; exact hWn) hρb hbDq hbDρ hbDP le_rfl (by simp) (add_zero _).symm i
  refine ⟨W, sW, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ρ,
    inferInstance, inferInstance, d, KW, SW, Bp, Bm, M, P, NW, EW, hWp, hWsm, hρs, hρb, hCn, hWn,
    hdimCW.symm, hKW, hSW, ?_, ?_, ?_, hMn, hBp0, hBm0, hBpm', ⟨hbDρ, hbDP⟩, ⟨hNρ, hNW⟩, hEW0,
    hEWt, hBmle, fun i => by simpa using hsec i⟩
  · rw [hBpm]
    ext Q
    have h1 := hMc Q
    have h2 := hBW Q
    simp only [moduliPart, Pi.sub_apply, QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor]
      at h1
    rw [h2] at h1
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor]
    have e1 : (QDivisor.toRDivisor P) Q = (P.coeff Q : ℝ) := rfl
    have e2 : (Divisor.toRDivisor KW) Q = (KW.coeff Q : ℝ) := rfl
    have : (M.coeff Q : ℝ) = ((P.coeff Q - KW.coeff Q - BW.coeff Q : ℚ) : ℝ) := by
      rw [← h1, e1, e2]; push_cast; ring
    have := Rat.cast_injective this
    rw [this]; ring
  · intro Q hQ
    rw [hBpm] at hQ
    exact hBSW Q (by rw [hBW Q]; exact_mod_cast hQ)
  · intro Q
    rw [hBpm]
    have := hB1 Q
    rw [hBW Q] at this
    exact_mod_cast this

/-- A positive multiple of a `ℚ`-divisor is integral. -/
private theorem fmrb_exists_pos_nsmul_eq_toQDivisor {X : Scheme.{0}} (B : QDivisor X) :
    ∃ (N : ℕ) (W : Divisor X), 0 < N ∧ Divisor.toQDivisor W = (N : ℚ) • B := by
  classical
  set N : ℕ := ∏ P ∈ B.support, (B P).den with hN
  have hden : ∀ P, (B P).den ∣ N := fun P => by
    by_cases hP : P ∈ B.support
    · exact Finset.dvd_prod_of_mem _ hP
    · rw [Finsupp.notMem_support_iff.mp hP]; exact one_dvd _
  refine ⟨N, Finsupp.onFinset B.support (fun P => ((N / (B P).den : ℕ) : ℤ) * (B P).num)
    (fun P hP => by
      by_contra h
      rw [Finsupp.notMem_support_iff.mp h] at hP
      simp at hP), Finset.prod_pos fun P _ => (B P).den_pos, ?_⟩
  ext P
  have hd : ((B P).den : ℚ) ≠ 0 := by exact_mod_cast (B P).den_pos.ne'
  have hc : ((N / (B P).den : ℕ) : ℚ) * (B P).num = (N : ℚ) * B P := by
    rw [Nat.cast_div (hden P) hd, div_mul_eq_mul_div, mul_div_assoc, Rat.num_div_den]
  change ((((N / (B P).den : ℕ) : ℤ) * (B P).num : ℤ) : ℚ) = (N : ℚ) * B P
  push_cast
  exact hc

/-- An `R`-linear equivalence between `R`-modules that are `k`-vector spaces through a ring map
`φ : k →+* R` preserves the `k`-dimension. -/
private theorem fmrb_finrank_compHom_eq {k : Type} [Field k] {R : Type} [CommRing R]
    (φ : k →+* R) {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M ≃ₗ[R] N) :
    (letI := Module.compHom M φ; Module.finrank k M) =
      (letI := Module.compHom N φ; Module.finrank k N) := by
  letI := Module.compHom M φ
  letI := Module.compHom N φ
  let g' : M ≃ₗ[k] N :=
    { g.toEquiv with map_add' := g.map_add, map_smul' := fun c x => g.map_smul (φ c) x }
  exact g'.finrank_eq

/-- `h⁰` of a Cartier divisor `A` equals `h⁰` of a divisor `D` with `𝒪_X(A) ≅ 𝒪_X(D)`. -/
private theorem fmrb_cartierH0_eq_h0 {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ))
    [IsLocallyNoetherian X] [IsNormal X] (A : X.CartierDivisor) (D : Divisor X)
    (e : MMP.CartierDivisor.sheaf A ≅ D.divisorialSheaf) :
    cartierH0 ℂ sX A = D.h0 ℂ sX :=
  fmrb_finrank_compHom_eq (scalarsToGlobalSections ℂ sX)
    (Scheme.Modules.sectionsLinearEquivOfIso e ⊤)

/-- `binom(Nj + d, d) > j^d / (2 d!)` for `N ≥ 1`. -/
private theorem fmrb_choose_bound (d N j : ℕ) (hN : 0 < N) :
    (1 / (2 * (d.factorial : ℝ))) * (j : ℝ) ^ d < (((N * j + d).choose d : ℕ) : ℝ) := by
  have h1 : (((j + d + 1 - d : ℕ) : ℝ) ^ d) / (d.factorial : ℝ) ≤ (((j + d).choose d : ℕ) : ℝ) :=
    Nat.pow_le_choose d (j + d)
  have h2 : (((j + d).choose d : ℕ) : ℝ) ≤ (((N * j + d).choose d : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose d (by nlinarith : j + d ≤ N * j + d)
  have h3 : (j + d + 1 - d : ℕ) = j + 1 := by omega
  rw [h3] at h1
  have hf : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have hj : (j : ℝ) ^ d ≤ ((j + 1 : ℕ) : ℝ) ^ d := by
    gcongr; push_cast; linarith
  have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ d := by positivity
  have : (1 / (2 * (d.factorial : ℝ))) * (j : ℝ) ^ d < ((j + 1 : ℕ) : ℝ) ^ d / d.factorial := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) hf]
    nlinarith
  linarith

/-- **Kodaira's lemma for maximal growth.** On a smooth projective variety `W` of dimension
`d` over `ℂ`, if `h⁰(W, ⌊icP⌋) ≥ binom(i + d, d)` for all `i`, then some multiple `mP` is an
integral divisor `D ∼ A + E` with `A` an effective ample Cartier divisor and `E ≥ 0`. -/
private theorem fmr_kodaira {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    (hW : Mori.IsProjectiveVariety ℂ sW) (hsm : IsSmoothScheme sW) {d : ℕ}
    (hd : topologicalKrullDim W = d) (P : QDivisor W) {c : ℕ} (hc : 1 ≤ c)
    (hgrow : ∀ i : ℕ,
      letI : Module ℂ (((i * c) • P).roundDown.divisorialSubmodule ⊤) :=
        Module.compHom _ (scalarsToGlobalSections ℂ sW);
      (((i + d).choose d : ℕ) : Cardinal) ≤
        Module.rank ℂ (((i * c) • P).roundDown.divisorialSubmodule ⊤)) :
    ∃ m : ℕ, 0 < m ∧ ∃ D A E : Divisor W, Divisor.toQDivisor D = (m : ℚ) • P ∧
      ∃ hA : A.IsCartier, A.IsAmple hA ∧ 0 ≤ A ∧ 0 ≤ E ∧ D.LinearlyEquivalent (A + E) :=
  open MMP.FourfoldProofs.Km2cEulerCharacteristicNumericalProof in by
  classical
  haveI : IsNoetherian W := ⟨⟩
  have hPV := (Mori.isProjectiveVariety_iff ℂ sW).1 hW
  haveI : AlgebraicGeometry.IsVariety ℂ sW := hPV.1
  haveI : IsSmoothVariety ℂ sW :=
    (isSmoothVariety_iff ℂ sW).2 ⟨hPV.1, (Mori.isSmoothScheme_iff sW).1 hsm⟩
  haveI : IsProper sW := isProper_of_isProjectiveMorphism _ hPV.2
  obtain ⟨hcart, -, hbij, hiso, -, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sW
  have hiso' : ∀ τ : W.CartierDivisor,
      Nonempty ((weilOfCartier W τ).divisorialSheaf ≅ MMP.CartierDivisor.sheaf τ) := hiso
  obtain ⟨N, D₀, hN, hD₀⟩ := fmrb_exists_pos_nsmul_eq_toQDivisor P
  set D₁ : Divisor W := c • D₀ with hD₁
  obtain ⟨τ, hτ⟩ := hbij.2 D₁
  change weilOfCartier W τ = D₁ at hτ
  have hint : ∀ j : ℕ, (((N * j) * c) • P).roundDown = j • D₁ := by
    intro j
    have : ((N * j) * c) • P = Divisor.toQDivisor (j • D₁) := by
      rw [hD₁, map_nsmul, map_nsmul, hD₀, fmr_nsmul_qsmul, smul_smul]
      congr 1; ring
    rw [this]
    refine DivisorWithCoeffs.ext' fun _ => ?_
    simp
    rw [show (j : ℚ) = ((j : ℤ) : ℚ) by simp, ← Int.cast_mul, Int.floor_intCast]
  have hgrow' : ∀ j : ℕ,
      (((N * j + d).choose d : ℕ) : ℝ) ≤ (cartierH0 ℂ sW (j • τ) : ℝ) := by
    intro j
    obtain ⟨e⟩ := hiso' (j • τ)
    rw [map_nsmul, hτ] at e
    rw [fmrb_cartierH0_eq_h0 sW _ _ e.symm]
    have h := hgrow (N * j)
    rw [hint j] at h
    letI : Module ℂ ((j • D₁).divisorialSubmodule ⊤) :=
      Module.compHom _ (scalarsToGlobalSections ℂ sW)
    haveI : FiniteDimensional ℂ ((j • D₁).divisorialSubmodule ⊤) :=
      MMP.Fourfold.finiteDimensional_sections sW _ (hcart _)
    rw [← Module.finrank_eq_rank] at h
    unfold Divisor.h0
    exact_mod_cast h
  have hc' : (0 : ℝ) < 1 / (2 * (d.factorial : ℝ)) := by
    have : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
    positivity
  have hinf : {j : ℕ | 1 / (2 * (d.factorial : ℝ)) * (j : ℝ) ^ d <
      (cartierH0 ℂ sW (j • τ) : ℝ)}.Infinite :=
    Set.infinite_of_forall_exists_gt fun a =>
      ⟨a + 1, lt_of_lt_of_le (fmrb_choose_bound d N (a + 1) hN) (hgrow' _), by omega⟩
  obtain ⟨m, hm, A, E, hA, hAamp, hE, hlin⟩ :=
    MMP.Mori.exists_linearlyEquivalent_ample_add_effective sW hW hd τ ⟨_, hc', hinf⟩
  refine ⟨N * (m * c), Nat.mul_pos hN (Nat.mul_pos hm hc), m • D₁, weilOfCartier W A,
    weilOfCartier W E, ?_, hcart _, ?_, ?_, ?_, ?_⟩
  · rw [hD₁, map_nsmul, map_nsmul, hD₀, fmr_nsmul_qsmul, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ]
    congr 1; push_cast; ring
  · obtain ⟨eA⟩ := hiso' A
    haveI := (hcart (weilOfCartier W A)).isInvertibleModule_divisorialSheaf
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _ eA).mpr hAamp
  · intro Q
    change (0 : ℤ) ≤
      DivisorWithCoeffs.coeff (weilDivisorEquivFinsupp (cartierWeilDivisor A) : Divisor W) Q
    exact (MMP.Intersection.isWeilDivisorOfCartier_cartierWeilDivisor A
      Q).nonneg_of_isEffective hA
  · intro Q
    change (0 : ℤ) ≤
      DivisorWithCoeffs.coeff (weilDivisorEquivFinsupp (cartierWeilDivisor E) : Divisor W) Q
    exact (MMP.Intersection.isWeilDivisorOfCartier_cartierWeilDivisor E
      Q).nonneg_of_isEffective hE
  · obtain ⟨φ, hφ⟩ := MMP.Intersection.mem_principalSubgroup_iff.mp hlin
    have e1 : MMP.CartierDivisor.sheaf (A + E) ≅ MMP.CartierDivisor.sheaf (m • τ) :=
      MMP.CartierDivisor.sheafAddPrincipalIso (A + E) φ ≪≫
        eqToIso (by rw [hφ, add_sub_cancel])
    obtain ⟨eτ⟩ := hiso' (m • τ)
    obtain ⟨eAE⟩ := hiso' (A + E)
    rw [map_nsmul, hτ] at eτ
    rw [map_add] at eAE
    exact MMP.Flips.linearlyEquivalent_of_divisorialSheaf_iso (eτ ≪≫ e1.symm ≪≫ eAE.symm)

/-- **Step 9 (bigness).** If `K_W + Δ_W ∼_ℚ (1 + ε)P + B⁻` with `B⁻ ≥ 0`, `ε > 0`, and
`mP ∼ A + E` with `A` ample and `E ≥ 0`, then `K_W + Δ_W` is big. -/
private theorem fmr_big {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    (hW : Mori.IsProjectiveVariety ℂ sW) {KW : Divisor W} {ΔW P Bm : QDivisor W} (hBm : 0 ≤ Bm)
    {ε : ℚ} (hε : 0 < ε)
    (hlin : (Divisor.toQDivisor KW + ΔW).QLinearlyEquivalent ((1 + ε) • P + Bm))
    {m : ℕ} (hm : 0 < m) {D A E : Divisor W} (hD : Divisor.toQDivisor D = (m : ℚ) • P)
    (hA : A.IsCartier) (hAamp : A.IsAmple hA) (hE : 0 ≤ E) (hDAE : D.LinearlyEquivalent (A + E)) :
    (Divisor.toRDivisor KW + QDivisor.toRDivisor ΔW).IsBigOver sW := by
  classical
  obtain ⟨r, hr, φ, hφ⟩ := hlin
  obtain ⟨ψ, hψ⟩ := hDAE
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hφc : ∀ Q, (r : ℚ) * ((KW.coeff Q : ℚ) + ΔW.coeff Q - ((1 + ε) * P.coeff Q + Bm.coeff Q)) =
      ((principalDivisor φ).coeff Q : ℚ) := fun Q => by
    have := congrArg (fun T : QDivisor W => T.coeff Q) hφ
    simpa [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
      DivisorWithCoeffs.coeff_sub] using this
  have hψc : ∀ Q, (D.coeff Q : ℤ) - (A.coeff Q + E.coeff Q) = (principalDivisor ψ).coeff Q :=
    fun Q => by
      have := congrArg (fun T : Divisor W => T.coeff Q) hψ
      simpa [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_sub] using this
  have hDc : ∀ Q, (D.coeff Q : ℚ) = m * P.coeff Q := fun Q => by
    have := congrArg (fun T : QDivisor W => T.coeff Q) hD
    simpa [DivisorWithCoeffs.coeff_smul] using this
  set c : ℝ := ((1 + ε : ℚ) : ℝ) / m with hc
  have hc0 : 0 < c := div_pos (by exact_mod_cast (by linarith : (0 : ℚ) < 1 + ε))
    (by exact_mod_cast hm)
  -- `A` is ample over `Spec ℂ`
  have hAr : MMP.Flips.IsRelativelyAmpleCartier sW A := by
    haveI := hA.isInvertibleModule_divisorialSheaf
    refine ⟨hA, fun V hV => ?_⟩
    haveI : QuasiCompact sW := quasiCompact_of_compactSpace sW
    have hcpt : IsCompact (sW ⁻¹' (V : Set (Spec (.of ℂ)))) :=
      QuasiCompact.isCompact_preimage (f := sW) V V.isOpen hV.isCompact
    haveI : IsIso (⊤ : W.Opens).ι := by
      rw [← Scheme.topIso_hom]; infer_instance
    exact Stacks.RelativeAmpleComposition.isAmple_restrict_of_le (le_top) _
      (Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso _ _ hAamp)
      (isCompact_iff_compactSpace.1 hcpt)
  have hproj : IsGrothendieckProjective sW :=
    ((Mori.isProjectiveVariety_iff ℂ sW).1 hW).2.isProjective
  refine RDivisor.isBigOver_of_rLinearlyEquivalent_ample_add_nonneg sW hproj
    (A := c • Divisor.toRDivisor A) (E := c • Divisor.toRDivisor E + QDivisor.toRDivisor Bm)
    ⟨1, fun _ => c, fun _ => A, le_rfl, fun _ => hc0, fun _ => hAr, by simp⟩ ?_ ?_
  · rw [← DivisorWithCoeffs.isEffective_iff_nonneg]
    intro Q
    have h1 : (0 : ℝ) ≤ (E.coeff Q : ℝ) := by
      exact_mod_cast DivisorWithCoeffs.isEffective_iff_nonneg.2 hE Q
    have h2 : (0 : ℝ) ≤ (Bm.coeff Q : ℝ) := by
      exact_mod_cast DivisorWithCoeffs.isEffective_iff_nonneg.2 hBm Q
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_zero, smul_eq_mul]
    positivity
  · refine ⟨2, ![(r : ℝ)⁻¹, c], ![φ, ψ], ?_⟩
    ext Q
    have h1 := hφc Q
    have h2 := hψc Q
    have h3 := hDc Q
    have h1' : (r : ℝ) * ((KW.coeff Q : ℝ) + (ΔW.coeff Q : ℝ) - (((1 + ε : ℚ) : ℝ) * P.coeff Q +
        Bm.coeff Q)) = ((principalDivisor φ).coeff Q : ℝ) := by exact_mod_cast h1
    have h2' : (D.coeff Q : ℝ) - (A.coeff Q + E.coeff Q) = ((principalDivisor ψ).coeff Q : ℝ) := by
      exact_mod_cast h2
    have h3' : (D.coeff Q : ℝ) = m * (P.coeff Q : ℝ) := by exact_mod_cast h3
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, smul_eq_mul]
    rw [← h1', ← h2', h3', hc]
    field_simp
    ring

end Steps

/-- **The Fujino–Mori reduction for snc pairs.** Let `X` be a smooth projective variety of
dimension `n` over `ℂ`, `K_X = div_X(Ω)` for a nonzero rational `n`-form `Ω`, `S` an snc divisor
and `Δ ≥ 0` a `ℚ`-divisor supported on `S` with all coefficients `< 1`, such that
`κ(X, K_X + Δ) ≥ 1`. Then there are a smooth projective variety `W` with `dim W = κ(X, K_X + Δ)`, a
canonical divisor `K_W` and a `ℚ`-divisor `Δ_W ≥ 0` on `W` with `(W, Δ_W)` klt and `K_W + Δ_W` big,
and integers `e, e' ≥ 1` with `R(X, e(K_X + Δ)) ≅ R(W, e'(K_W + Δ_W))` as graded `ℂ`-algebras, that
is, `R(X, K_X + Δ)^{(e)} ≅ R(W, K_W + Δ_W)^{(e')}`. -/
@[mmp "thm_iit_fm_reduction_snc"]
public theorem exists_isBigOver_sectionRing_ringEquiv_of_isSNCDivisor {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) (hsm : IsSmoothScheme sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0)
    {S : Divisor X} (hS : IsSNCDivisor sX S) (Δ : QDivisor X) (hΔ : 0 ≤ Δ)
    (hΔS : ∀ P, Δ.coeff P ≠ 0 → P ∈ S.support) (hΔ1 : ∀ P, Δ.coeff P < 1)
    (hκ : 1 ≤ RDivisor.iitakaDimension sX
      (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + Δ))) :
    ∃ (W : Scheme.{0}) (sW : W ⟶ Spec (.of ℂ)) (_ : IsIntegral W) (_ : IsLocallyNoetherian W)
      (_ : IsNormal W) (_ : CompactSpace W) (_ : LocallyOfFiniteType sW) (d : ℕ)
      (KW : Divisor W) (ΔW : QDivisor W) (e e' : ℕ),
      Mori.IsProjectiveVariety ℂ sW ∧ IsSmoothScheme sW ∧
      topologicalKrullDim W = RDivisor.iitakaDimension sX
        (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) ∧
      0 ≤ ΔW ∧ IsKawamataLogTerminal sW d KW (QDivisor.toRDivisor ΔW) ∧
      (Divisor.toRDivisor KW + QDivisor.toRDivisor ΔW).IsBigOver sW ∧
      1 ≤ e ∧ 1 ≤ e' ∧
      ∃ φ : ((e : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).sectionRing ≃+*
          ((e' : ℚ) • (Divisor.toQDivisor KW + ΔW)).sectionRing,
        (∀ c : ℂ, φ (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
          algebraMap _ _ (scalarsToGlobalSections ℂ sW c)) ∧
        ∀ (p : ((e : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).sectionRing) (m : ℕ),
          ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
            (φ p : Polynomial ((rationalFunctionsPresheaf W).obj (.op ⊤))).support ⊆ {m}) := by
  classical
  -- Steps 1–2: the Iitaka fibration and the crepant model
  obtain ⟨l, b, X', _, _, _, _, μ, _, _, Y, sY, _, _, _, f, _, Δ', hl, hl1, hb, hYdim, hX'p, hYp,
    hfc, hΩ', hklt', hbΔ', hV, hrank, hsec, m₁, hm₁, hgrow⟩ :=
    fmr_xside sX hX hsm hn Ω hΩ hS Δ hΔ hΔS hΔ1 hκ
  -- Step 3: the canonical bundle formula
  obtain ⟨C', sC, _, _, _, σ, hCp, hCsm, hσs, hσp, hσb, X'', ν, _, _, _, _, _, _, f'', _, B', φ',
    D', N, hX''p, hνb, hcomm, hkt, hN0, hlog, ⟨e₂, he₂1, he₂2⟩, hBN, hDN⟩ :=
    exists_isKltTrivialFibration_of_horizontalSections (μ ≫ sX) sY hX'p hYp f hfc n
      (pullbackRationalPluriForms sX μ Ω) hΩ' Δ' hklt' b hb hbΔ' hV hrank
  -- `R(X, b(K_X + Δ)) ≅ R(X', b(K_{X'} + Δ')) ≅ R(C', bD')`
  obtain ⟨e₁, he₁1, he₁2⟩ := fmr_ringEquiv_of_image_eq sX (μ ≫ sX) μ rfl 1 one_ne_zero _ _ hsec
  have he₁₂1 : ∀ c : ℂ, (e₁.trans e₂) (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
      algebraMap _ _ (scalarsToGlobalSections ℂ sC c) := fun c => by
    rw [RingEquiv.trans_apply, he₁1, he₂1]
  have he₁₂2 := fun p m => (he₁2 p m).trans (he₂2 (e₁ p) m)
  -- Step 4: the model
  obtain ⟨W, sW, _, _, _, _, _, ρ, _, _, d, KW, SW, Bp, Bm, M, P, NW, EW, hWp, hWsm, hρs, hρb,
    hCn, hWn, hWdim, hKW, hSW, hKBMP, hBS, hB1, hM, hBp, hBm, hBpm, ⟨hDρ, hPD⟩, ⟨hNρ, hNW⟩, hEW0,
    hEWt, hBmle, hsecW⟩ := fmr_wside hkt hX''p hCp hCsm hlog hN0 hBN
  obtain ⟨e₅, he₅1, he₅2⟩ := fmr_ringEquiv_of_image_eq sC sW ρ hρs 1 one_ne_zero _ _ hsecW
  -- dimensions
  haveI : Mori.IsVariety ℂ sY := hYp.toIsVariety
  haveI : Mori.IsVariety ℂ sC := hCp.toIsVariety
  have hYC := MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY sC hσb
  have hWl : topologicalKrullDim W = l := by rw [hWdim, ← hYC, hYdim]
  -- Step 5: growth on the model
  obtain ⟨m₂, hm₂, DW, A₁, E₁, hDW, hA₁, hA₁amp, hA₁0, hE₁0, hDAE⟩ :=
    fmr_kodaira hWp hWsm hWl ((b : ℚ) • P) hm₁ fun i => (hgrow i).trans
      ((fmr_rank_le_of_ringEquiv sX sC _ he₁₂1 he₁₂2 (i * m₁)).trans
        (fmr_rank_le_of_ringEquiv sC sW e₅ he₅1 he₅2 (i * m₁)))
  have hDW' : Divisor.toQDivisor DW = ((m₂ * b : ℕ) : ℚ) • P := by
    rw [hDW, smul_smul, Nat.cast_mul]
  -- Step 6: the boundary
  obtain ⟨ε, hε, ΔW, hΔW, hkltW, hlinW⟩ :=
    exists_isKawamataLogTerminal_qLinearlyEquivalent_one_add_smul_add hWp hWsm hKW hSW hKBMP
      hBS hB1 hM (DivisorWithCoeffs.isEffective_iff_nonneg.2 hBp)
      (DivisorWithCoeffs.isEffective_iff_nonneg.2 hBm) hBpm rfl (Nat.mul_pos hm₂ hb) hDW' hA₁
      hA₁amp hA₁0 hE₁0 hDAE
  -- Step 7: the sandwich
  have hL : (Divisor.toQDivisor KW + ΔW).QLinearlyEquivalent
      (((1 + ε) / b : ℚ) • ((b : ℚ) • P) + Bm) := by
    have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hb)
    have : ((1 + ε) / b : ℚ) • ((b : ℚ) • P) = (1 + ε) • P := by
      rw [smul_smul, div_mul_cancel₀ _ hb0]
    rw [this]
    exact hlinW
  obtain ⟨mS, sS, uS, hmS, hsS, -, -, hrange⟩ :=
    exists_range_sections_eq_pow_mul_functionFieldMap hCn hCsm ρ (by rw [hρs]; exact hWn) hρb b hb
      ((b : ℚ) • D') N hN0 hDN hDρ hPD hNρ hNW hBm hEW0 hEWt hBmle ε hε.le _ hL
  have h3 : ∀ i : ℕ, (fun x => ((uS⁻¹ : W.functionFieldˣ) : W.functionField) ^ i *
        functionFieldMap ρ x) '' Set.range
        (fun φ : (i • ((sS : ℚ) • ((b : ℚ) • D'))).roundDown.divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField C' (Divisor.sectionToRationalFunctions φ)) =
      Set.range (fun ψ : (i • ((mS : ℚ) •
          (Divisor.toQDivisor KW + ΔW))).roundDown.divisorialSubmodule ⊤ =>
        rationalFunctionsEquivFunctionField W (Divisor.sectionToRationalFunctions ψ)) := by
    intro i
    rw [fmr_nsmul_qsmul ((b : ℚ) • D') sS i, fmr_nsmul_qsmul (Divisor.toQDivisor KW + ΔW) mS i,
      mul_comm sS i, mul_comm mS i, hrange i,
      ← Set.range_comp]
    congr 1
  obtain ⟨e₃, he₃1, he₃2⟩ := fmr_ringEquiv_of_image_eq sC sW ρ hρs _ (Units.ne_zero _) _ _ h3
  -- Step 8: the Veronese chain
  have hEq : (sS : ℚ) • ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) =
      ((b * sS : ℕ) : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ) := by
    rw [smul_smul, Nat.cast_mul, mul_comm]
  obtain ⟨e₄, he₄1, he₄2⟩ := fmr_veronese' sX sC _ he₁₂1 he₁₂2 sS hsS _ hEq
  refine ⟨W, sW, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, d, KW,
    ΔW, b * sS, mS, hWp, hWsm, by rw [hWl, hl], DivisorWithCoeffs.isEffective_iff_nonneg.1 hΔW,
    hkltW, ?_, Nat.mul_pos hb hsS, hmS, ?_⟩
  · -- Step 9: bigness
    exact fmr_big hWp hBm hε hlinW (Nat.mul_pos hm₂ hb) hDW' hA₁ hA₁amp hE₁0 hDAE
  · exact ⟨e₄.trans e₃, fun c => by rw [RingEquiv.trans_apply, he₄1, he₃1],
      fun p m => (he₄2 p m).trans (he₃2 (e₄ p) m)⟩

end MMP.Flips

end
