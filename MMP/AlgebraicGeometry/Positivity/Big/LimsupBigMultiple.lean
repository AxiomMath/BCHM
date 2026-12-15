module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemma
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Positivity.NefBigOfAmpleApproximation

/-!
# `lim sup` bigness of a `ℚ`-divisor implies bigness of a multiple

Let `X` be a smooth projective variety of dimension `n` over `ℂ` and `D` a `ℚ`-divisor on `X` with
`limsup_m h⁰(X, 𝒪_X(⌊mD⌋)) / mⁿ > 0`. Then there is an integer `N > 0` such that `ND` is an
integral Cartier divisor with `h⁰(X, 𝒪_X(mND)) > c mⁿ` for some `c > 0` and every large `m`, so `D`
satisfies `Mori.QDivisor.IsBig`.

## Main results

* `Mori.QDivisor.isBig_of_isBigOver`: a `ℚ`-divisor whose associated `ℝ`-divisor is big over
  `Spec ℂ` is big.

## Implementation notes

Varieties are over `ℂ`, so `X` lives in `Scheme.{0}`, and smoothness of `X` is
`AlgebraicGeometry.IsSmoothVariety` of the structure morphism `sX : X ⟶ Spec ℂ`. The instances
`IsLocallyNoetherian X`, `CompactSpace X` and `IsNormal X` follow from it; they are assumed because
`Mori.QDivisor` and `Mori.QDivisor.IsBig` are stated under them. The `lim sup` bigness
`Mori.RDivisor.IsBigOver` is applied to the `ℝ`-divisor `QDivisor.toRDivisor D` along `sX`; it
includes the projectivity of `sX`, so `X` being projective is not a separate hypothesis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, §3.1][BCHM]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*, 2.59–2.60][KollarMori]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.QDivisor

section Helpers

open RingedSpaceModuleAdjunction Stacks.Ample Stacks.RelativeVeryAmple

/-- An injective `R`-linear map between `R`-modules that are `k`-vector spaces through a ring map
`φ : k →+* R` does not decrease the `k`-dimension. -/
private theorem finrank_compHom_le_bk {k : Type u} [Field k] {R : Type u} [CommRing R]
    (φ : k →+* R) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] N)
    (hg : Function.Injective g) (hN : letI := Module.compHom N φ; FiniteDimensional k N) :
    (letI := Module.compHom M φ; Module.finrank k M) ≤
      (letI := Module.compHom N φ; Module.finrank k N) := by
  letI := Module.compHom M φ
  letI := Module.compHom N φ
  let g' : M →ₗ[k] N :=
    { toFun := g, map_add' := g.map_add, map_smul' := fun c x => g.map_smul (φ c) x }
  exact LinearMap.finrank_le_finrank_of_injective (f := g') hg

/-- An `R`-linear equivalence between `R`-modules that are `k`-vector spaces through a ring map
`φ : k →+* R` preserves the `k`-dimension. -/
private theorem finrank_compHom_eq_bk {k : Type u} [Field k] {R : Type u} [CommRing R]
    (φ : k →+* R) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M ≃ₗ[R] N) :
    (letI := Module.compHom M φ; Module.finrank k M) =
      (letI := Module.compHom N φ; Module.finrank k N) := by
  letI := Module.compHom M φ
  letI := Module.compHom N φ
  let g' : M ≃ₗ[k] N :=
    { g.toEquiv with map_add' := g.map_add, map_smul' := fun c x => g.map_smul (φ c) x }
  exact g'.finrank_eq

/-- The `Γ(X, 𝒪_X)`-linear isomorphism `Γ(X, L) ≃ Γ(X, L')` induced by an isomorphism `L ≅ L'`. -/
private noncomputable def sectionsLinearEquiv_bk {X : Scheme.{u}} {L L' : X.Modules}
    (e : L ≅ L') : Γ(L, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(L', ⊤) where
  toFun := e.hom.app ⊤
  invFun := e.inv.app ⊤
  map_add' := map_add _
  map_smul' _ s := Scheme.Modules.Hom.app_smul e.hom _ s
  left_inv s := by
    change ((e.hom ≫ e.inv).app ⊤) s = s
    rw [Iso.hom_inv_id]
    rfl
  right_inv s := by
    change ((e.inv ≫ e.hom).app ⊤) s = s
    rw [Iso.inv_hom_id]
    rfl

private theorem scalarsToGlobalSections_eq_appLE_bk {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) :
    scalarsToGlobalSections k sX =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom := by
  have : sX.appLE ⊤ ⊤ (by simp) = sX.appTop := by
    simp [Scheme.Hom.appLE]
    exact Category.comp_id _
  rw [this]
  rfl

/-- The global sections of `𝒪_X(D)`, `D` Cartier on a proper `k`-scheme, are finite over `k`. -/
private theorem finite_divisorialSubmodule_top_bk {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (sX : X ⟶ Spec (.of k)) [IsProper sX] [CompactSpace X]
    {D : Divisor X} (hD : D.IsCartier) :
    letI := Module.compHom (D.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX);
    Module.Finite k (D.divisorialSubmodule ⊤) := by
  have := hD.isInvertibleModule_divisorialSheaf
  have := Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank k sX
    D.divisorialSheaf 1
  have := finiteDimensional_cohomologyOverField_of_isProper k sX D.divisorialSheaf 0
  have e := (cohomologyOverFieldZeroLinearIso k sX D.divisorialSheaf).toLinearEquiv
  have key : ∀ ψ : k →+* Γ(X, ⊤),
      ψ = ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom →
        (letI := Module.compHom (D.divisorialSubmodule ⊤) ψ;
          Module.Finite k (D.divisorialSubmodule ⊤)) := by
    rintro ψ rfl
    have := Module.Finite.equiv e
    exact this
  exact key _ (scalarsToGlobalSections_eq_appLE_bk sX)

/-- An injective `R`-linear map into a `R`-module that is finite over `k` (through `φ : k →+* R`)
has finite source. -/
private theorem finite_compHom_of_injective_bk {k : Type u} [Field k] {R : Type u} [CommRing R]
    (φ : k →+* R) {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M →ₗ[R] N)
    (hg : Function.Injective g) (hN : letI := Module.compHom N φ; Module.Finite k N) :
    letI := Module.compHom M φ; Module.Finite k M := by
  letI := Module.compHom M φ
  letI := Module.compHom N φ
  let g' : M →ₗ[k] N :=
    { toFun := g, map_add' := g.map_add, map_smul' := fun c x => g.map_smul (φ c) x }
  exact Module.Finite.of_injective g' hg

/-- Sections of `𝒪_X(W)` form a finite-dimensional `k`-space if `W ≤ G` for a Cartier divisor `G`
on a proper `k`-scheme. -/
private theorem finite_divisorialSubmodule_top_of_le_bk {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (sX : X ⟶ Spec (.of k)) [IsProper sX] [CompactSpace X]
    {W G : Divisor X} (hG : G.IsCartier) (hWG : W ≤ G) :
    letI := Module.compHom (W.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX);
    Module.Finite k (W.divisorialSubmodule ⊤) :=
  finite_compHom_of_injective_bk (scalarsToGlobalSections k sX)
    (Submodule.inclusion (Divisor.divisorialSubmodule_mono hWG ⊤))
    (Submodule.inclusion_injective _) (finite_divisorialSubmodule_top_bk sX hG)

/-- If `V - div φ ≤ W ≤ G` with `G` Cartier, then `h⁰(V) ≤ h⁰(W)`: multiplication by `φ` embeds
the sections of `𝒪_X(V)` into those of `𝒪_X(W)`. -/
private theorem h0_le_of_sub_principalDivisor_le_bk {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral X]
    (sX : X ⟶ Spec (.of k)) [IsProper sX] {V W G : Divisor X} (hG : G.IsCartier) (hWG : W ≤ G)
    (φ : (RationalFunctions X)ˣ) (hle : V - principalDivisor φ ≤ W) :
    V.h0 k sX ≤ W.h0 k sX := by
  let g₁ := Divisor.divisorialMulLinearMap (D := V) (D' := V - principalDivisor φ) φ
    (fun E => by
      rw [DivisorWithCoeffs.coeff_sub, coeff_principalDivisor]; ring) ⊤
  let g := Submodule.inclusion (Divisor.divisorialSubmodule_mono hle ⊤) ∘ₗ g₁
  have hg : Function.Injective g := by
    intro a b hab
    have h1 : (g₁ a).1 = (g₁ b).1 := congrArg (fun x => x.1) hab
    apply Subtype.ext
    funext Z
    have h2 := congrFun h1 Z
    simp only [g₁, Divisor.coe_divisorialMulLinearMap_apply] at h2
    have hu : IsUnit ((φ : RationalFunctions X) Z.1) := (Pi.isUnit_iff.mp φ.isUnit) Z.1
    exact hu.mul_left_cancel h2
  exact finrank_compHom_le_bk (scalarsToGlobalSections k sX) g hg
    (finite_divisorialSubmodule_top_of_le_bk sX hG hWG)

/-- `𝒪_X((n + 1) A) ≅ 𝒪_X((n + 1) D)` if `𝒪_X(A) ≅ 𝒪_X(D)`, for a Cartier divisor `D`. -/
private noncomputable def sheafSuccNsmulIso_bk {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X]
    (A : X.CartierDivisor) (D : Divisor X) (hD : D.IsCartier)
    (e : MMP.CartierDivisor.sheaf A ≅ D.divisorialSheaf) :
    ∀ n : ℕ, MMP.CartierDivisor.sheaf ((n + 1) • A) ≅
      ((n + 1) • D).divisorialSheaf
  | 0 => eqToIso (by rw [zero_add, one_smul]) ≪≫ e ≪≫ eqToIso (by rw [zero_add, one_smul])
  | n + 1 => eqToIso (by rw [succ_nsmul]) ≪≫
      (MMP.CartierDivisorSheaf.sheafMulIso ((n + 1) • A) A).symm ≪≫
      Stacks.RelativeVeryAmple.tensorModulesMapIso X (sheafSuccNsmulIso_bk A D hD e n) e ≪≫
      (hD.nsmul (n + 1)).divisorialSheafTensorIso hD ≪≫ eqToIso (by rw [← succ_nsmul])

/-- **Ample divisors grow.** An ample Cartier divisor `H` on a projective variety of dimension
`d` has `h⁰(mH) > c mᵈ` for some `c > 0` and all `m ≫ 0`. -/
private theorem exists_lt_h0_of_isAmple_bk {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (sX : X ⟶ Spec (.of k)) [MMP.Mori.IsProjectiveVariety k sX]
    (H : Divisor X) (hH : H.IsCartier) (hamp : H.IsAmple hH) :
    ∃ d : ℕ, topologicalKrullDim X = d ∧ ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℤ, 0 < k₀ ∧
      ∀ m : ℤ, k₀ ≤ m → c * (m : ℝ) ^ d < ((m • H).h0 k sX : ℝ) := by
  haveI : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety k sX).toIsIntegral
  haveI := hH.isInvertibleModule_divisorialSheaf
  obtain ⟨A, ⟨eA⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf H.divisorialSheaf
  have hA : Stacks.Ample.IsAmple X (MMP.CartierDivisor.sheaf A) :=
    (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).mp
      (Scheme.Modules.isAmple_of_iso eA
        ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X _).mpr hamp))
  obtain ⟨d, hd, c, hc, k₀, hk⟩ :=
    isBigCartier_of_linearlyEquivalent_add (E := 0) (m := 1) ‹_› one_pos hA
      MMP.Intersection.isEffective_zero (by
        simpa using MMP.Intersection.LinearlyEquivalent.refl _)
  refine ⟨d, hd, c, hc, max k₀ 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = ((j + 1 : ℕ) : ℤ) :=
    ⟨m.toNat - 1, by have := le_of_max_le_right hm; omega⟩
  have h := hk _ (le_of_max_le_left hm)
  have e1 : cartierH0 k sX (((j + 1 : ℕ) : ℤ) • A) = (((j + 1 : ℕ) : ℤ) • H).h0 k sX := by
    rw [natCast_zsmul, natCast_zsmul]
    exact finrank_compHom_eq_bk (scalarsToGlobalSections k sX)
      (sectionsLinearEquiv_bk (sheafSuccNsmulIso_bk A H hH eA.symm j))
  rw [e1] at h
  exact h

/-- A Cartier divisor which is ample over an affine base has an ample divisorial sheaf. -/
private theorem isAmple_of_isRelativelyAmpleCartier_bk {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {S : Scheme.{u}} [IsAffine S] {f : X ⟶ S} {L : Divisor X}
    (h : MMP.Flips.IsRelativelyAmpleCartier f L) : L.IsAmple h.1 := by
  obtain ⟨hL, hamp⟩ := h
  haveI := hL.isInvertibleModule_divisorialSheaf
  exact Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hamp ⊤ (isAffineOpen_top _))

/-- If `D' = sH + E' + div ψ` with `H` ample Cartier, `s > 0`, `E' ≥ 0`, then `D'` is big. -/
private theorem isBig_of_eq_add_bk {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (sX : X ⟶ Spec (.of k)) [MMP.Mori.IsProjectiveVariety k sX]
    (hcart : ∀ B : Divisor X, B.IsCartier)
    {H : Divisor X} (hH : H.IsCartier) (hamp : H.IsAmple hH) {s : ℕ} (hs : 0 < s)
    {E' D' : Divisor X} (hE' : 0 ≤ E') (ψ : (RationalFunctions X)ˣ)
    (hD' : D' = s • H + E' + principalDivisor ψ) : D'.IsBig k sX := by
  haveI : IsIntegral X := (inferInstance : AlgebraicGeometry.IsVariety k sX).toIsIntegral
  haveI : IsProper sX :=
    isProper_of_isProjectiveMorphism sX (inferInstance : IsProjectiveVariety k sX).isProjective
  obtain ⟨d, hd, c, hc, k₀, hk₀, hk⟩ := exists_lt_h0_of_isAmple_bk sX H hH hamp
  refine ⟨d, hd, c, hc, k₀, fun m hm => ?_⟩
  have hm0 : 0 < m := lt_of_lt_of_le hk₀ hm
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hms1 : m ≤ m * (s : ℤ) := le_mul_of_one_le_right hm0.le hs1
  have h1 := hk (m * (s : ℤ)) (le_trans hm hms1)
  have h2 : ((m * (s : ℤ)) • H).h0 k sX ≤ (m • D').h0 k sX := by
    refine h0_le_of_sub_principalDivisor_le_bk sX (hcart (m • D')) le_rfl (ψ ^ (-m)) ?_
    intro P
    change ((m * (s : ℤ)) • H - principalDivisor (ψ ^ (-m))).coeff P ≤ (m • D').coeff P
    have hEP : (0 : ℤ) ≤ E'.coeff P := hE' P
    simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul,
      coeff_principalDivisor, PrimeDivisor.ord_zpow, hD', DivisorWithCoeffs.coeff_add,
      smul_eq_mul, nsmul_eq_mul]
    nlinarith [mul_nonneg hm0.le hEP]
  calc c * (m : ℝ) ^ d ≤ c * (((m * (s : ℤ) : ℤ) : ℝ)) ^ d := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact_mod_cast hm0.le)
          (by exact_mod_cast hms1) d) hc.le
    _ < _ := h1
    _ ≤ _ := by exact_mod_cast h2

/-- The order along a prime divisor of a product of integral powers. -/
private theorem ord_prod_zpow_bk {ι : Type*} {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] (P : PrimeDivisor X) (s : Finset ι) (φ : ι → (RationalFunctions X)ˣ)
    (n : ι → ℤ) :
    P.ord (∏ i ∈ s, φ i ^ n i) = ∑ i ∈ s, n i * P.ord (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PrimeDivisor.ord_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PrimeDivisor.ord_mul, ih,
      PrimeDivisor.ord_zpow, smul_eq_mul]

/-- A common denominator `m * a` of a finite set of rational numbers, a multiple of `m`. -/
private theorem exists_common_den_bk (s : Finset ℚ) (m : ℕ) (hm : 0 < m) :
    ∃ a : ℕ, 0 < a ∧ ∀ x ∈ s, ∃ z : ℤ, ((m * a : ℕ) : ℚ) * x = z := by
  refine ⟨∏ x ∈ s, x.den, Finset.prod_pos fun x _ => x.den_pos, fun x hx => ?_⟩
  have h := Finset.mul_prod_erase s (fun y : ℚ => y.den) hx
  refine ⟨(m : ℤ) * (∏ y ∈ s.erase x, y.den : ℕ) * x.num, ?_⟩
  have e := Rat.mul_den_eq_num x
  rw [Nat.cast_mul, ← h]
  push_cast
  calc (m : ℚ) * ((x.den : ℚ) * ∏ y ∈ s.erase x, (y.den : ℚ)) * x
      = (m : ℚ) * (∏ y ∈ s.erase x, (y.den : ℚ)) * (x * x.den) := by ring
    _ = _ := by rw [e]

end Helpers

/-- Let `X` be a smooth projective variety over `ℂ` with structure morphism `sX` and `D` a
`ℚ`-divisor on `X` which is big over `Spec ℂ` along `sX` (as an `ℝ`-divisor, in the `lim sup`
sense). Then `D` is big: some positive multiple of `D` is a big Cartier divisor. -/
@[mmp "lem_bnv_big_km"]
public theorem isBig_of_isBigOver {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {D : QDivisor X} (hD : (QDivisor.toRDivisor D).IsBigOver sX) :
    D.IsBig ℂ sX := by
  classical
  have hvar : IsVariety ℂ sX := inferInstance
  haveI : IsIntegral X := hvar.toIsIntegral
  haveI : MMP.Mori.IsProjectiveVariety ℂ sX :=
    (isProjectiveVariety_iff_isProjective' ℂ sX).2 ⟨hvar, hD.1⟩
  have hcart : ∀ B : Divisor X, B.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety ℂ sX).1
  obtain ⟨m, hm, H, hH0, hHamp, E, hE0, k, q, φ, hDE⟩ :=
    hD.exists_qLinearlyEquivalent_inv_smul_add_nonneg
  have hHa : H.IsAmple hHamp.1 := isAmple_of_isRelativelyAmpleCartier_bk hHamp
  have hm0 : 0 < m := hm
  have hcoef : ∀ P : PrimeDivisor X, (D.coeff P : ℝ) - (m : ℝ)⁻¹ * (H.coeff P : ℝ) - E.coeff P =
      ∑ i, (q i : ℝ) * (P.ord (φ i) : ℝ) := by
    intro P
    have h := DFunLike.congr_fun hDE P
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul,
      Pi.smul_apply, Finsupp.finset_sum_apply, smul_eq_mul] at h
    have e1 : (QDivisor.toRDivisor D) P = (D.coeff P : ℝ) := rfl
    have e2 : (Divisor.toRDivisor H) P = (H.coeff P : ℝ) := rfl
    have e3 : ∀ i, (Divisor.toRDivisor (principalDivisor (φ i))) P = (P.ord (φ i) : ℝ) :=
      fun i => rfl
    simp only [e1, e2, e3] at h
    have e4 : E.coeff P = E P := rfl
    rw [e4]
    linarith
  set s : Finset ℚ := D.support.image (fun P => D P) ∪ Finset.univ.image q ∪ {0} with hs
  obtain ⟨a, ha0, hden⟩ := exists_common_den_bk s m hm0
  set N : ℕ := m * a with hN
  have hDmem : ∀ P, D P ∈ s := fun P => by
    by_cases hP : P ∈ D.support
    · simp only [hs, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl ⟨P, hP, rfl⟩)
    · have : D P = 0 := Finsupp.notMem_support_iff.mp hP
      simp [hs, this]
  have hqmem : ∀ i, q i ∈ s := fun i => by
    simp only [hs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  choose z hz using fun P => hden (D P) (hDmem P)
  choose n hn using fun i => hden (q i) (hqmem i)
  let D' : Divisor X := D.mapCoeffs (fun x : ℚ => ⌊(N : ℚ) * x⌋) (by simp)
  let E' : Divisor X := E.mapCoeffs (fun r : ℝ => ⌊(N : ℝ) * r⌋) (by simp)
  have hD'c : ∀ P, D'.coeff P = z P := fun P => by
    change ⌊(N : ℚ) * D P⌋ = z P
    rw [hz P, Int.floor_intCast]
  have hE'0 : 0 ≤ E' := fun P => by
    have h : (0 : ℝ) ≤ E.coeff P := hE0 P
    change (0 : ℤ) ≤ E'.coeff P
    simp only [E', DivisorWithCoeffs.coeff_mapCoeffs]
    exact Int.floor_nonneg.2 (mul_nonneg (Nat.cast_nonneg _) h)
  set ψ : (RationalFunctions X)ˣ := ∏ i, φ i ^ n i with hψ
  have key : D' = a • H + E' + principalDivisor ψ := by
    refine DivisorWithCoeffs.ext' fun P => ?_
    have hzR : (N : ℝ) * (D.coeff P : ℝ) = (z P : ℝ) := by
      have := hz P
      rw [DivisorWithCoeffs.coeff_apply]
      exact_mod_cast this
    have hnR : ∀ i, (N : ℝ) * (q i : ℝ) = (n i : ℝ) := fun i => by
      have := hn i
      exact_mod_cast this
    have hNm : (N : ℝ) * (m : ℝ)⁻¹ = a := by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
      simp only [hN]; push_cast; field_simp
    have h1 := congrArg (fun t => (N : ℝ) * t) (hcoef P)
    simp only [mul_sub, Finset.mul_sum] at h1
    have h2 : ∑ i, (N : ℝ) * ((q i : ℝ) * (P.ord (φ i) : ℝ)) =
        ∑ i, (n i : ℝ) * (P.ord (φ i) : ℝ) :=
      Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hnR i]
    rw [h2] at h1
    have hw : (N : ℝ) * E.coeff P =
        ((z P - a * H.coeff P - ∑ i, n i * P.ord (φ i) : ℤ) : ℝ) := by
      push_cast
      have h3 : (N : ℝ) * ((m : ℝ)⁻¹ * (H.coeff P : ℝ)) = a * (H.coeff P : ℝ) := by
        rw [← mul_assoc, hNm]
      linarith
    have hE'P : E'.coeff P = z P - a * H.coeff P - ∑ i, n i * P.ord (φ i) := by
      simp only [E', DivisorWithCoeffs.coeff_mapCoeffs]
      rw [hw, Int.floor_intCast]
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      coeff_principalDivisor, hψ, ord_prod_zpow_bk, hE'P, hD'c, nsmul_eq_mul]
    ring
  have hbig : D'.IsBig ℂ sX := isBig_of_eq_add_bk sX hcart hHamp.1 hHa ha0 hE'0 ψ key
  refine ⟨N, Nat.mul_pos hm0 ha0, D', ?_, hcart D', hbig⟩
  refine DivisorWithCoeffs.ext' fun P => ?_
  rw [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, hD'c, smul_eq_mul,
    DivisorWithCoeffs.coeff_apply, hz P]

end MMP.Mori.QDivisor

end
