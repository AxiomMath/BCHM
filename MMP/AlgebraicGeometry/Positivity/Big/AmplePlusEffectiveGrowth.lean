module
public import MMP.AlgebraicGeometry.Positivity.Big.EffectiveCartierDominating
public import MMP.AlgebraicGeometry.Intersection.PairingSeparation
public import MMP.AlgebraicGeometry.Positivity.BigNefCartier

/-!
# Ample plus effective `ℝ`-divisors have sections of maximal growth

Let `k` be a field, `Y` a normal integral scheme projective over `Spec k`, of dimension `d`, and
let `D = ∑ⱼ aⱼ Aⱼ + R + ∑ᵢ rᵢ div(φᵢ)` be an `ℝ`-divisor on `Y`, with ample Cartier divisors
`A₁, …, A_p` (`p ≥ 1`), real `aⱼ > 0`, an effective `ℝ`-divisor `R`, real `rᵢ` and `φᵢ ∈ k(Y)^×`.
Then there are `c > 0` and infinitely many integers `m ≥ 1` with `h⁰(Y, 𝒪_Y(⌊mD⌋)) > c mᵈ`.

To prove `RDivisor.exists_pos_infinite_lt_h0_roundDown`, write `D = M⁻¹ A₁ + X` for a positive
integer `M` and an `ℝ`-divisor `X` such that, for a fixed effective divisor `F` and every `m`, some
`χ ∈ k(Y)^×` satisfies `m X + div χ ≥ -F`. The divisor `F` is dominated by an effective divisor
linearly equivalent to a multiple of `A₁`, and the growth of `h⁰(Y, 𝒪_Y(j A₁))` in `j` bounds
`h⁰(Y, 𝒪_Y(⌊mD⌋))` from below.

## Main results

* `RDivisor.exists_pos_infinite_lt_h0_roundDown`: if `D` is ample plus effective plus a real
  combination of principal divisors, then `h⁰(Y, 𝒪_Y(⌊mD⌋)) > c mᵈ` for some `c > 0` and infinitely
  many `m ≥ 1`.

## Implementation notes

In `RDivisor.exists_pos_infinite_lt_h0_roundDown`, the ample part `∑ⱼ aⱼ Aⱼ` of `D` is an
`ℝ`-divisor `A` with `Flips.IsRelativelyAmple sY A`, where `sY : Y ⟶ Spec k` is the structure
morphism. `Flips.IsRelativelyAmple sY A` holds exactly when `A = ∑ⱼ aⱼ Aⱼ` with `p ≥ 1`, `aⱼ > 0`
and each `Aⱼ` a Cartier divisor ample over `Spec k`. Projectivity and normality of `Y` are
`IsProjectiveVariety k sY` and `IsNormal Y`, and `d` is `topologicalKrullDim Y`. Here `h⁰` is
`Divisor.h0` and `⌊mD⌋` is `DivisorWithCoeffs.roundDown`. For some `c > 0`,
`RDivisor.exists_pos_infinite_lt_h0_roundDown` asserts that the set of positive natural numbers `m`
with `h⁰(Y, 𝒪_Y(⌊mD⌋)) > c mᵈ` is infinite.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

section Helpers

open RingedSpaceModuleAdjunction Stacks.Ample Stacks.RelativeVeryAmple

/-- An injective `R`-linear map between `R`-modules that are `k`-vector spaces through a ring map
`φ : k →+* R` does not decrease the `k`-dimension. -/
private theorem finrank_compHom_le' {k : Type u} [Field k] {R : Type u} [CommRing R] (φ : k →+* R)
    {M N : Type u}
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
private theorem finrank_compHom_eq' {k : Type u} [Field k] {R : Type u} [CommRing R] (φ : k →+* R)
    {M N : Type u}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (g : M ≃ₗ[R] N) :
    (letI := Module.compHom M φ; Module.finrank k M) =
      (letI := Module.compHom N φ; Module.finrank k N) := by
  letI := Module.compHom M φ
  letI := Module.compHom N φ
  let g' : M ≃ₗ[k] N :=
    { g.toEquiv with map_add' := g.map_add, map_smul' := fun c x => g.map_smul (φ c) x }
  exact g'.finrank_eq

/-- The `Γ(X, 𝒪_X)`-linear isomorphism `Γ(X, L) ≃ Γ(X, L')` induced by an isomorphism `L ≅ L'`. -/
private noncomputable def sectionsLinearEquiv' {X : Scheme.{u}} {L L' : X.Modules} (e : L ≅ L') :
    Γ(L, ⊤) ≃ₗ[Γ(X, ⊤)] Γ(L', ⊤) where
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

private theorem scalarsToGlobalSections_eq_appLE' {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) :
    scalarsToGlobalSections k sX =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appLE ⊤ ⊤ (by simp)).hom := by
  have : sX.appLE ⊤ ⊤ (by simp) = sX.appTop := by
    simp [Scheme.Hom.appLE]
    exact Category.comp_id _
  rw [this]
  rfl

/-- The global sections of `𝒪_X(D)`, `D` Cartier on a proper `k`-scheme, are finite over `k`. -/
private theorem finite_divisorialSubmodule_top' {k : Type u} [Field k] {X : Scheme.{u}}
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
  exact key _ (scalarsToGlobalSections_eq_appLE' sX)

/-- An injective `R`-linear map into a `R`-module that is finite over `k` (through `φ : k →+* R`)
has finite source. -/
private theorem finite_compHom_of_injective {k : Type u} [Field k] {R : Type u} [CommRing R]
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
private theorem finite_divisorialSubmodule_top_of_le {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (sX : X ⟶ Spec (.of k)) [IsProper sX] [CompactSpace X]
    {W G : Divisor X} (hG : G.IsCartier) (hWG : W ≤ G) :
    letI := Module.compHom (W.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX);
    Module.Finite k (W.divisorialSubmodule ⊤) :=
  finite_compHom_of_injective (scalarsToGlobalSections k sX)
    (Submodule.inclusion (Divisor.divisorialSubmodule_mono hWG ⊤))
    (Submodule.inclusion_injective _) (finite_divisorialSubmodule_top' sX hG)

/-- If `V - div φ ≤ W ≤ G` with `G` Cartier, then `h⁰(V) ≤ h⁰(W)`: multiplication by `φ` embeds
the sections of `𝒪_X(V)` into those of `𝒪_X(W)`. -/
private theorem h0_le_of_sub_principalDivisor_le {k : Type u} [Field k] {X : Scheme.{u}}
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
  exact finrank_compHom_le' (scalarsToGlobalSections k sX) g hg
    (finite_divisorialSubmodule_top_of_le sX hG hWG)

/-- A divisor with `h⁰ > 0` has a nonzero global section. -/
private theorem exists_ne_zero_of_h0_pos' {k : Type u} [Field k] {X : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] (sX : X ⟶ Spec (.of k)) {D : Divisor X}
    (h : 0 < D.h0 k sX) : ∃ σ : D.divisorialSubmodule ⊤, σ ≠ 0 := by
  by_contra hne
  simp only [ne_eq, not_exists, not_not] at hne
  haveI : Subsingleton (D.divisorialSubmodule ⊤) := ⟨fun a b => (hne a).trans (hne b).symm⟩
  unfold Divisor.h0 at h
  letI := Module.compHom (D.divisorialSubmodule ⊤) (scalarsToGlobalSections k sX)
  rw [Module.finrank_zero_of_subsingleton] at h
  exact lt_irrefl 0 h

/-- `𝒪_X((n + 1) A) ≅ 𝒪_X((n + 1) D)` if `𝒪_X(A) ≅ 𝒪_X(D)`, for a Cartier divisor `D`. -/
private noncomputable def sheafSuccNsmulIso' {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X]
    (A : X.CartierDivisor) (D : Divisor X) (hD : D.IsCartier)
    (e : MMP.CartierDivisor.sheaf A ≅ D.divisorialSheaf) :
    ∀ n : ℕ, MMP.CartierDivisor.sheaf ((n + 1) • A) ≅
      ((n + 1) • D).divisorialSheaf
  | 0 => eqToIso (by rw [zero_add, one_smul]) ≪≫ e ≪≫ eqToIso (by rw [zero_add, one_smul])
  | n + 1 => eqToIso (by rw [succ_nsmul]) ≪≫
      (MMP.CartierDivisorSheaf.sheafMulIso ((n + 1) • A) A).symm ≪≫
      Stacks.RelativeVeryAmple.tensorModulesMapIso X (sheafSuccNsmulIso' A D hD e n) e ≪≫
      (hD.nsmul (n + 1)).divisorialSheafTensorIso hD ≪≫ eqToIso (by rw [← succ_nsmul])

/-- **Ample divisors grow.** An ample Cartier divisor `H` on a projective variety of dimension
`d` has `h⁰(mH) > c mᵈ` for some `c > 0` and all `m ≫ 0`. -/
private theorem exists_lt_h0_of_isAmple' {k : Type u} [Field k] {X : Scheme.{u}}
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
    exact finrank_compHom_eq' (scalarsToGlobalSections k sX)
      (sectionsLinearEquiv' (sheafSuccNsmulIso' A H hH eA.symm j))
  rwa [e1] at h

/-- A prime divisor is not the generic point of an integral scheme. -/
private theorem genericPoint_ne_genericPoint' {Y : Scheme.{u}} [IsIntegral Y]
    (P : PrimeDivisor Y) : P.genericPoint ≠ genericPoint Y := by
  intro h
  have h1 : Order.coheight P.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
  rw [h] at h1
  have : Order.coheight (genericPoint Y) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y _
    exact (genericPoint_spec Y).specializes (Set.mem_univ y)
  rw [this] at h1
  exact zero_ne_one h1

/-- A Cartier divisor which is ample over `Spec k` has an ample divisorial sheaf. -/
private theorem isAmple_divisorialSheaf_of_isRelativelyAmpleCartier' {k : Type u} [Field k]
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {s : Y ⟶ Spec (.of k)} {L : Divisor Y} (h : MMP.Flips.IsRelativelyAmpleCartier s L) :
    haveI := h.1.isInvertibleModule_divisorialSheaf
    Stacks.Ample.IsAmple Y L.divisorialSheaf := by
  obtain ⟨hL, hamp⟩ := h
  haveI := hL.isInvertibleModule_divisorialSheaf
  exact Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hamp ⊤ (isAffineOpen_top _))

/-- `𝒪_Y(mA) ≅ 𝒪_Y(A)^{⊗ m}` for a Cartier divisor `A`. -/
private noncomputable def divisorialSheafNsmulIso' {V : Scheme.{u}} [IsLocallyNoetherian V]
    [IsNormal V] [CompactSpace V] {A : Divisor V} (hA : A.IsCartier) (m : ℕ) :
    haveI := hA.isInvertibleModule_divisorialSheaf
    (m • A).divisorialSheaf ≅ Stacks.Ample.tensorPowModule V A.divisorialSheaf (m : ℤ) := by
  haveI := hA.isInvertibleModule_divisorialSheaf
  induction m with
  | zero =>
    exact eqToIso (by rw [zero_smul]) ≪≫ Divisor.divisorialSheafZeroIso ≪≫
      (Stacks.Ample.tensorPowModuleZeroIso V A.divisorialSheaf).symm
  | succ n ih =>
    exact eqToIso (by rw [succ_nsmul]) ≪≫
      ((hA.nsmul n).divisorialSheafTensorIso hA).symm ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso ih).app _ ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso
        (Stacks.Ample.tensorPowModuleOneIso V A.divisorialSheaf).symm ≪≫
      Stacks.Ample.tensorPowModuleAddIso V A.divisorialSheaf (n : ℤ) 1 ≪≫
      eqToIso (by push_cast; rfl)

section ZeroDivisor

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X] [CompactSpace X]

/-- A nonzero section `σ` of `𝒪_X(M)` is the rational function `φ` with `div φ + M = (σ)₀`;
multiplication by `φ⁻¹` carries it to the section `1` of `𝒪_X((σ)₀)`. -/
private theorem divisorialSheafMulIso_app_eq_oneSection' {M : Divisor X}
    (σ : M.divisorialSubmodule ⊤) (hσ : σ ≠ 0) :
    ((Divisor.divisorialSheafMulIso (D := M) (D' := M.zeroDivisor σ hσ)
        (Divisor.isUnit_sectionToRationalFunctions hσ).unit⁻¹ fun E => by
          rw [Divisor.zeroDivisor_eq, DivisorWithCoeffs.coeff_add, coeff_principalDivisor,
            PrimeDivisor.ord_inv]; ring).hom.app ⊤ σ) =
      MMP.Threefold.Mori.oneSection (M.zeroDivisor_nonneg σ hσ) := by
  refine Subtype.ext (funext fun Z => ?_)
  change ((Divisor.isUnit_sectionToRationalFunctions hσ).unit⁻¹ : (RationalFunctions X)ˣ).1 Z.1 *
      σ.1 Z = ((Divisor.structureSheafToDivisorialSheaf _).app ⊤ (1 : Γ(X, ⊤))).1 Z
  rw [Divisor.coe_structureSheafToDivisorialSheaf_app, map_one]
  have h1 : σ.1 Z = ((Divisor.isUnit_sectionToRationalFunctions hσ).unit :
      RationalFunctions X) Z.1 := rfl
  rw [h1, ← Pi.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rfl

/-- The nonvanishing locus of a section of `𝒪_X(M)` is the complement of its divisor of zeros,
for a Cartier divisor `M`. -/
private theorem nonvanishingLocus_eq_compl_supp_zeroDivisor' {M : Divisor X} (hM : M.IsCartier)
    (σ : M.divisorialSubmodule ⊤) (hσ : σ ≠ 0) :
    haveI := hM.isInvertibleModule_divisorialSheaf
    Stacks.Ample.nonvanishingLocus M.divisorialSheaf σ = ((M.zeroDivisor σ hσ).supp : Set X)ᶜ := by
  haveI := hM.isInvertibleModule_divisorialSheaf
  have hZc : (M.zeroDivisor σ hσ).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hM
  haveI := hZc.isInvertibleModule_divisorialSheaf
  rw [← Stacks.CokernelSupport.nonvanishingLocus_iso_app (Divisor.divisorialSheafMulIso (D := M)
    (D' := M.zeroDivisor σ hσ) (Divisor.isUnit_sectionToRationalFunctions hσ).unit⁻¹ fun E => by
      rw [Divisor.zeroDivisor_eq, DivisorWithCoeffs.coeff_add, coeff_principalDivisor,
        PrimeDivisor.ord_inv]; ring) σ]
  rw [divisorialSheafMulIso_app_eq_oneSection' σ hσ]
  exact MMP.Threefold.Mori.nonvanishingLocus_oneSection _ hZc

/-- On a normal integral scheme with an ample Cartier divisor `H`, every prime divisor `P` is
contained in the support of the divisor of zeros of a section of some `𝒪_X(nH)`: there are `n` and
a rational function `φ` with `div φ + nH ≥ 0` and coefficient at least one along `P`. -/
private theorem exists_nsmul_principalDivisor_nonneg_one_le_coeff {H : Divisor X}
    (hH : H.IsCartier)
    (hamp : haveI := hH.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X H.divisorialSheaf) (P : PrimeDivisor X) :
    ∃ (n : ℕ) (φ : (RationalFunctions X)ˣ), 0 ≤ principalDivisor φ + n • H ∧
      1 ≤ (principalDivisor φ + n • H).coeff P := by
  haveI := hH.isInvertibleModule_divisorialSheaf
  have hη : genericPoint X ∈ (closure {P.genericPoint} : Set X)ᶜ := by
    intro h
    exact genericPoint_ne_genericPoint' P
      ((specializes_iff_mem_closure.mpr h).antisymm
        ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
  obtain ⟨n, -, s, -, hηs, hsW⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite
      H.divisorialSheaf hamp (Set.finite_singleton (genericPoint X))
      ⟨(closure {P.genericPoint})ᶜ, isClosed_closure.isOpen_compl⟩
      (Set.singleton_subset_iff.2 hη)
  haveI := (hH.nsmul n).isInvertibleModule_divisorialSheaf
  let e := divisorialSheafNsmulIso' hH n
  let σ : (n • H).divisorialSubmodule ⊤ := e.inv.app ⊤ s
  have hnv : Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf σ =
      Stacks.Ample.nonvanishingLocus (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ))
        s :=
    (Stacks.CokernelSupport.nonvanishingLocus_iso_app e.symm s)
  have hηnv : genericPoint X ∈ Stacks.Ample.nonvanishingLocus
      (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ)) s := by
    rw [← Stacks.AmpleTheory.coe_powNonvanishingOpen]
    exact hηs rfl
  have hσ : σ ≠ 0 := by
    intro h0
    have h1 : genericPoint X ∈ Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf σ := by
      rwa [hnv]
    have h4 : ∀ t : Γ((n • H).divisorialSheaf, ⊤), t = 0 →
        genericPoint X ∉ Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf t := by
      intro t ht
      rw [ht, Stacks.Ample.nonvanishingLocus_zero]
      exact id
    exact h4 σ h0 h1
  have hPnv : P.genericPoint ∉ Stacks.Ample.nonvanishingLocus
      (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ)) s := by
    intro h
    rw [← Stacks.AmpleTheory.coe_powNonvanishingOpen] at h
    exact hsW h (subset_closure rfl)
  have hPsupp : P.genericPoint ∈ (((n • H).zeroDivisor σ hσ).supp : Set X) := by
    by_contra hnot
    apply hPnv
    rwa [← hnv, nonvanishingLocus_eq_compl_supp_zeroDivisor' (hH.nsmul n) σ hσ]
  refine ⟨n, (Divisor.isUnit_sectionToRationalFunctions hσ).unit, ?_, ?_⟩
  · rw [← Divisor.zeroDivisor_eq (n • H) σ hσ]
    exact (n • H).zeroDivisor_nonneg σ hσ
  · rw [← Divisor.zeroDivisor_eq (n • H) σ hσ]
    obtain ⟨E, hE, hPE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hPsupp
    have hEP : E = P := by
      refine AlgebraicGeometry.PrimeDivisor.genericPoint_injective ?_
      by_contra hne
      have hspec : E.genericPoint ⤳ P.genericPoint := by
        rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact hPE
      have hlt : P.genericPoint < E.genericPoint :=
        lt_iff_le_not_ge.2 ⟨hspec, fun h => hne (hspec.antisymm h).eq⟩
      have h1 := Order.coheight_add_one_le hlt
      rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint,
        AlgebraicGeometry.PrimeDivisor.coheight_genericPoint] at h1
      exact absurd h1 (by decide)
    subst hEP
    have hnn := (n • H).zeroDivisor_nonneg σ hσ E
    have : ((n • H).zeroDivisor σ hσ).coeff E ≠ 0 := hE
    change (0 : ℤ) ≤ ((n • H).zeroDivisor σ hσ).coeff E at hnn
    omega

/-- `div (φ ^ n) = n • div φ`. -/
private theorem principalDivisor_pow' (φ : (RationalFunctions X)ˣ) (n : ℕ) :
    principalDivisor (φ ^ n) = n • principalDivisor φ := by
  induction n with
  | zero => simp [principalDivisor_one]
  | succ n ih => rw [pow_succ, principalDivisor_mul, ih, succ_nsmul]

/-- For an ample Cartier divisor `H` and a divisor `F ≥ 0`, there are `n` and `ψ` with
`F ≤ div ψ + nH` coefficientwise. -/
private theorem exists_principalDivisor_add_nsmul_coeff_ge {H : Divisor X} (hH : H.IsCartier)
    (hamp : haveI := hH.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X H.divisorialSheaf) (F : Divisor X) (hF : 0 ≤ F) :
    ∃ (n : ℕ) (ψ : (RationalFunctions X)ˣ), ∀ P : PrimeDivisor X,
      F.coeff P ≤ (principalDivisor ψ + n • H).coeff P := by
  classical
  have key : ∀ s : Finset (PrimeDivisor X), ∃ (n : ℕ) (ψ : (RationalFunctions X)ˣ),
      0 ≤ principalDivisor ψ + n • H ∧
        ∀ P ∈ s, ((F.coeff P).toNat : ℤ) ≤ (principalDivisor ψ + n • H).coeff P := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 1, by simp [principalDivisor_one], fun P hP => by simp at hP⟩
    | insert a s ha ih =>
      obtain ⟨n, ψ, h0, hs⟩ := ih
      obtain ⟨na, ψa, ha0, ha1⟩ :=
        exists_nsmul_principalDivisor_nonneg_one_le_coeff hH hamp a
      set c := (F.coeff a).toNat with hc
      have hEq : principalDivisor (ψ * ψa ^ c) + (n + c * na) • H =
          (principalDivisor ψ + n • H) + c • (principalDivisor ψa + na • H) := by
        rw [principalDivisor_mul, principalDivisor_pow', add_nsmul, mul_smul, smul_add]
        abel
      refine ⟨n + c * na, ψ * ψa ^ c, ?_, ?_⟩
      · rw [hEq]
        exact add_nonneg h0 (nsmul_nonneg ha0 c)
      · intro P hP
        rw [hEq]
        have hcoe : ∀ (A B : Divisor X) (j : ℕ) (Q : PrimeDivisor X),
            (A + j • B).coeff Q = A.coeff Q + (j : ℤ) * B.coeff Q := by
          intro A B j Q
          simp [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul]
        rw [hcoe]
        have hB : 0 ≤ (principalDivisor ψa + na • H).coeff P := ha0 P
        have hA : 0 ≤ (principalDivisor ψ + n • H).coeff P := h0 P
        rcases Finset.mem_insert.1 hP with rfl | hPs
        · have : (0 : ℤ) ≤ (c : ℤ) * ((principalDivisor ψa + na • H).coeff P - 1) :=
            mul_nonneg (by positivity) (by omega)
          nlinarith
        · have := hs P hPs
          have : (0 : ℤ) ≤ (c : ℤ) * (principalDivisor ψa + na • H).coeff P :=
            mul_nonneg (by positivity) hB
          omega
  obtain ⟨n, ψ, h0, hs⟩ := key F.support
  refine ⟨n, ψ, fun P => ?_⟩
  by_cases hP : P ∈ F.support
  · exact (Int.self_le_toNat _).trans (hs P hP)
  · have : F.coeff P = 0 := Finsupp.notMem_support_iff.mp hP
    rw [this]
    exact h0 P

end ZeroDivisor

section Good

variable {k : Type u} [Field k] {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
  [CompactSpace Y]

private theorem ord_one' (P : PrimeDivisor Y) : P.ord (1 : (RationalFunctions Y)ˣ) = 0 := by
  have := coeff_principalDivisor (1 : (RationalFunctions Y)ˣ) P
  rw [principalDivisor_one] at this
  exact this.symm

private theorem ord_zpow' (P : PrimeDivisor Y) (χ : (RationalFunctions Y)ˣ) (z : ℤ) :
    P.ord (χ ^ z) = z * P.ord χ := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, PrimeDivisor.ord_pow]; simp
  · rw [zpow_neg, zpow_natCast, PrimeDivisor.ord_inv, PrimeDivisor.ord_pow]; simp

/-- An `ℝ`-divisor `X` is *good* if, up to a fixed effective integral divisor `F`, every multiple
`mX` can be corrected by a principal divisor to an effective one: for every `m` there is a rational
function `χ` with `m X + div χ ≥ -F`. -/
private def Good (X : RDivisor Y) : Prop :=
  ∃ F : Divisor Y, 0 ≤ F ∧ ∀ m : ℕ, ∃ χ : (RationalFunctions Y)ˣ, ∀ P : PrimeDivisor Y,
    -(F.coeff P : ℝ) ≤ (m : ℝ) * X.coeff P + (P.ord χ : ℝ)

private theorem good_of_nonneg {X : RDivisor Y} (h : 0 ≤ X) : Good X := by
  refine ⟨0, le_rfl, fun m => ⟨1, fun P => ?_⟩⟩
  have : 0 ≤ X.coeff P := h P
  rw [ord_one']
  simp only [DivisorWithCoeffs.coeff_zero, Int.cast_zero, neg_zero, Int.cast_zero, add_zero]
  positivity

private theorem good_add {X X' : RDivisor Y} (h : Good X) (h' : Good X') : Good (X + X') := by
  obtain ⟨F, hF, hm⟩ := h
  obtain ⟨F', hF', hm'⟩ := h'
  refine ⟨F + F', add_nonneg hF hF', fun m => ?_⟩
  obtain ⟨χ, hχ⟩ := hm m
  obtain ⟨χ', hχ'⟩ := hm' m
  refine ⟨χ * χ', fun P => ?_⟩
  have h1 := hχ P
  have h2 := hχ' P
  rw [PrimeDivisor.ord_mul, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add]
  push_cast
  linarith

private theorem good_zero : Good (0 : RDivisor Y) := good_of_nonneg le_rfl

private theorem good_sum {ι : Type*} (s : Finset ι) (f : ι → RDivisor Y)
    (h : ∀ i ∈ s, Good (f i)) : Good (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact good_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem good_smul_principalDivisor (e : ℝ) (χ₀ : (RationalFunctions Y)ˣ) :
    Good (e • Divisor.toRDivisor (principalDivisor χ₀)) := by
  refine ⟨(principalDivisor χ₀).mapCoeffs (fun x : ℤ => |x|) (by simp), fun P => ?_, fun m => ?_⟩
  · have h := DivisorWithCoeffs.coeff_mapCoeffs (fun x : ℤ => |x|) (by simp)
      (principalDivisor χ₀) P
    exact le_of_le_of_eq (abs_nonneg _) h.symm
  · refine ⟨χ₀ ^ (-⌊(m : ℝ) * e⌋), fun P => ?_⟩
    rw [ord_zpow', DivisorWithCoeffs.coeff_mapCoeffs, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, coeff_principalDivisor]
    have h1 := Int.floor_le ((m : ℝ) * e)
    have h2 := Int.lt_floor_add_one ((m : ℝ) * e)
    set c : ℝ := (P.ord χ₀ : ℝ) with hc
    set t : ℝ := (m : ℝ) * e - ⌊(m : ℝ) * e⌋ with ht
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t < 1 := by linarith
    have : (|P.ord χ₀| : ℤ) = |c| := by simp [hc]
    push_cast
    simp only [smul_eq_mul]
    have key : -|c| ≤ t * c := by
      rcases abs_cases c with ⟨h, _⟩ | ⟨h, hneg⟩
      · rw [h]; nlinarith
      · rw [h]; nlinarith
    have e1 : (m : ℝ) * (e * c) + (-(⌊(m : ℝ) * e⌋ : ℝ)) * c = t * c := by
      rw [ht]; ring
    rw [e1]
    simpa [hc] using key

private theorem coeff_nsmul' (A : Divisor Y) (j : ℕ) (Q : PrimeDivisor Y) :
    (j • A).coeff Q = (j : ℤ) * A.coeff Q := by
  simp [DivisorWithCoeffs.coeff_smul]

/-- An ample Cartier divisor has a positive multiple linearly equivalent to an effective
divisor. -/
private theorem exists_nsmul_principalDivisor_nonneg {sY : Y ⟶ Spec (.of k)}
    [MMP.Mori.IsProjectiveVariety k sY] {H : Divisor Y} (hH : H.IsCartier) (hamp : H.IsAmple hH) :
    ∃ (N : ℕ) (ψ : (RationalFunctions Y)ˣ), 1 ≤ N ∧ 0 ≤ principalDivisor ψ + N • H := by
  haveI : IsIntegral Y := (inferInstance : AlgebraicGeometry.IsVariety k sY).toIsIntegral
  obtain ⟨d, -, c, hc, k₀, hk₀, hk⟩ := exists_lt_h0_of_isAmple' sY H hH hamp
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, (N : ℤ) = k₀ := ⟨k₀.toNat, Int.toNat_of_nonneg hk₀.le⟩
  have h := hk (N : ℤ) le_rfl
  have hpos : 0 < c * ((N : ℤ) : ℝ) ^ d := by
    have : (0 : ℝ) < ((N : ℤ) : ℝ) := by exact_mod_cast hk₀
    positivity
  have hh : 0 < (((N : ℤ)) • H).h0 k sY := by exact_mod_cast hpos.trans h
  obtain ⟨σ, hσ⟩ := exists_ne_zero_of_h0_pos' sY hh
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (RationalFunctions Y)ˣ, 0 ≤ principalDivisor ψ + (N : ℤ) • H :=
    ⟨_, by
      have := ((N : ℤ) • H).zeroDivisor_nonneg σ hσ
      rwa [Divisor.zeroDivisor_eq] at this⟩
  rw [natCast_zsmul] at hψ
  exact ⟨N, ψ, by omega, hψ⟩

private theorem good_smul_toRDivisor_of_isAmple {sY : Y ⟶ Spec (.of k)}
    [MMP.Mori.IsProjectiveVariety k sY] {A : Divisor Y} (hA : A.IsCartier) (hamp : A.IsAmple hA)
    {c : ℝ} (hc : 0 ≤ c) : Good (c • Divisor.toRDivisor A) := by
  obtain ⟨N, ψ, hN, hE⟩ := exists_nsmul_principalDivisor_nonneg (sY := sY) hA hamp
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : Good ((c / N) • Divisor.toRDivisor (principalDivisor ψ + N • A)) := by
    refine good_of_nonneg fun P => ?_
    have h0 : 0 ≤ (principalDivisor ψ + N • A).coeff P := hE P
    change (0 : ℝ) ≤ ((c / N) • Divisor.toRDivisor (principalDivisor ψ + N • A)).coeff P
    rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
    have : (0 : ℝ) ≤ ((principalDivisor ψ + N • A).coeff P : ℝ) := by exact_mod_cast h0
    positivity
  have h2 : Good ((-(c / N)) • Divisor.toRDivisor (principalDivisor ψ)) :=
    good_smul_principalDivisor _ _
  have hEq : c • Divisor.toRDivisor A =
      (c / N) • Divisor.toRDivisor (principalDivisor ψ + N • A) +
        (-(c / N)) • Divisor.toRDivisor (principalDivisor ψ) := by
    refine DivisorWithCoeffs.ext' fun P => ?_
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, coeff_principalDivisor, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    push_cast
    ring
  rw [hEq]
  exact good_add h1 h2

end Good

/-- If `D = M⁻¹ H + X` with `H` ample Cartier and `Good X`, then `h⁰(⌊mD⌋) > c mᵈ` for infinitely
many `m`. -/
private theorem exists_pos_infinite_of_good {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] {sY : Y ⟶ Spec (.of k)}
    (hY : IsProjectiveVariety k sY) {d : ℕ} (hd : topologicalKrullDim Y = d)
    {H : Divisor Y} (hH : Flips.IsRelativelyAmpleCartier sY H) {M : ℕ} (hM : 0 < M)
    {X D : RDivisor Y} (hX : Good X) (hD : D = ((M : ℝ)⁻¹) • Divisor.toRDivisor H + X) :
    ∃ c : ℝ, 0 < c ∧
      {m : ℕ | 0 < m ∧
        c * (m : ℝ) ^ d < (Divisor.h0 k sY (DivisorWithCoeffs.roundDown ((m : ℝ) • D)) : ℝ)}.Infinite := by
  haveI : IsIntegral Y := hY.toIsIntegral
  haveI : IsProper sY := isProper_of_isProjectiveMorphism sY hY.isProjective
  haveI := hY
  have hHc : H.IsCartier := hH.1
  have hamp := isAmple_divisorialSheaf_of_isRelativelyAmpleCartier' hH
  obtain ⟨GD, hGDc, -, hGD⟩ := exists_isCartier_isEffective_coeff_le sY
    (AlgebraicGeometry.IsProjectiveMorphism.isProjective hY.isProjective) hH D
  obtain ⟨F, hF0, hFm⟩ := hX
  obtain ⟨n₁, ψ, hψ⟩ := exists_principalDivisor_add_nsmul_coeff_ge hHc hamp F hF0
  obtain ⟨d', hd', c₁, hc₁, k₀, hk₀, hgrow⟩ := exists_lt_h0_of_isAmple' sY H hHc hamp
  have hdd : d' = d := by exact_mod_cast hd'.symm.trans hd
  subst hdd
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨c₁ / (2 * M) ^ d', by positivity, ?_⟩
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  set n : ℕ := a + 2 * n₁ + k₀.toNat + 1 with hn
  have hMn : n ≤ M * n := Nat.le_mul_of_pos_left n hM
  have hnn : n₁ ≤ n := by omega
  have hk0n : k₀ ≤ ((n - n₁ : ℕ) : ℤ) := by
    have := Int.self_le_toNat k₀
    omega
  obtain ⟨χ, hχ⟩ := hFm (M * n)
  have hDP : ∀ P : PrimeDivisor Y,
      D.coeff P = (M : ℝ)⁻¹ * (H.coeff P : ℝ) + X.coeff P := by
    intro P
    rw [hD, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
  have hle : ((n - n₁ : ℕ) • H) - principalDivisor (ψ * χ) ≤
      DivisorWithCoeffs.roundDown (((M * n : ℕ) : ℝ) • D) := by
    intro P
    change (((n - n₁ : ℕ) • H) - principalDivisor (ψ * χ)).coeff P ≤
      (DivisorWithCoeffs.roundDown (((M * n : ℕ) : ℝ) • D)).coeff P
    rw [DivisorWithCoeffs.coeff_sub, coeff_principalDivisor, PrimeDivisor.ord_mul,
      DivisorWithCoeffs.coeff_roundDown, coeff_nsmul', DivisorWithCoeffs.coeff_smul, smul_eq_mul,
      hDP]
    apply Int.le_floor.mpr
    have h1 := hχ P
    push_cast at h1
    have h2 : (F.coeff P : ℝ) ≤ (P.ord ψ : ℝ) + n₁ * (H.coeff P : ℝ) := by
      have := hψ P
      rw [DivisorWithCoeffs.coeff_add, coeff_principalDivisor, coeff_nsmul'] at this
      exact_mod_cast this
    have h3 : ((M : ℝ) * n) * ((M : ℝ)⁻¹ * (H.coeff P : ℝ)) = n * (H.coeff P : ℝ) := by
      field_simp
    push_cast [Nat.cast_sub hnn]
    nlinarith [h1, h2, h3]
  have hWG : DivisorWithCoeffs.roundDown (((M * n : ℕ) : ℝ) • D) ≤ (M * n) • GD := by
    intro P
    change (DivisorWithCoeffs.roundDown (((M * n : ℕ) : ℝ) • D)).coeff P ≤
      ((M * n) • GD).coeff P
    rw [DivisorWithCoeffs.coeff_roundDown, coeff_nsmul', DivisorWithCoeffs.coeff_smul,
      smul_eq_mul]
    have h1 := Int.floor_le (((M * n : ℕ) : ℝ) * D.coeff P)
    have h2 : (((M * n : ℕ) : ℝ) * D.coeff P) ≤ (((M * n : ℕ) : ℤ) : ℝ) * (GD.coeff P : ℝ) := by
      have := hGD P
      push_cast
      exact mul_le_mul_of_nonneg_left this (by positivity)
    exact_mod_cast h1.trans h2
  have hh0 := h0_le_of_sub_principalDivisor_le sY (hGDc.nsmul (M * n)) hWG (ψ * χ) hle
  have hgr := hgrow ((n - n₁ : ℕ) : ℤ) hk0n
  rw [natCast_zsmul] at hgr
  have hnpos : 0 < M * n := by omega
  refine ⟨M * n, ⟨hnpos, ?_⟩, by omega⟩
  have hhalf : (n : ℝ) / 2 ≤ (((n - n₁ : ℕ) : ℤ) : ℝ) := by
    push_cast [Nat.cast_sub hnn]
    have : (2 * n₁ : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * n₁ ≤ n)
    linarith
  have e2 : ((M : ℝ) * n) / (2 * M) = (n : ℝ) / 2 := by field_simp
  calc c₁ / (2 * M) ^ d' * (((M * n : ℕ) : ℝ)) ^ d'
      = c₁ * (((M : ℝ) * n) / (2 * M)) ^ d' := by push_cast; rw [div_pow]; ring
    _ = c₁ * ((n : ℝ) / 2) ^ d' := by rw [e2]
    _ ≤ c₁ * (((n - n₁ : ℕ) : ℤ) : ℝ) ^ d' :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhalf d') hc₁.le
    _ < (((n - n₁ : ℕ) • H).h0 k sY : ℝ) := hgr
    _ ≤ _ := by exact_mod_cast hh0

end Helpers

/-- Let `Y` be a normal projective variety of dimension `d` over a field `k` and
`D = A + R + ∑ᵢ rᵢ div(φᵢ)` with `A = ∑ⱼ aⱼ Aⱼ` a positive real combination of ample Cartier
divisors, `R ≥ 0`, `rᵢ ∈ ℝ` and `φᵢ ∈ k(Y)^×`. Then there is `c > 0` such that
`h⁰(Y, 𝒪_Y(⌊mD⌋)) > c mᵈ` for infinitely many integers `m ≥ 1`. -/
@[mmp "lem_bpr_ample_effective_growth_field"]
public theorem exists_pos_infinite_lt_h0_roundDown {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] {sY : Y ⟶ Spec (.of k)}
    (hY : IsProjectiveVariety k sY) {d : ℕ} (hd : topologicalKrullDim Y = d)
    {A R D : RDivisor Y} (hA : Flips.IsRelativelyAmple sY A) (hR : 0 ≤ R)
    {q : ℕ} (r : Fin q → ℝ) (φ : Fin q → (RationalFunctions Y)ˣ)
    (hD : D = A + R + ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i))) :
    ∃ c : ℝ, 0 < c ∧
      {m : ℕ | 0 < m ∧
        c * (m : ℝ) ^ d < (Divisor.h0 k sY (DivisorWithCoeffs.roundDown ((m : ℝ) • D)) : ℝ)}.Infinite := by
  classical
  haveI : IsIntegral Y := hY.toIsIntegral
  haveI := hY
  obtain ⟨p, a, L, hp, ha, hL, hAeq⟩ := hA
  let j0 : Fin p := ⟨0, hp⟩
  obtain ⟨M', hM'⟩ := exists_nat_one_div_lt (ha j0)
  have hMpos : 0 < M' + 1 := Nat.succ_pos M'
  have hMinv : (((M' + 1 : ℕ) : ℝ))⁻¹ < a j0 := by
    push_cast
    rwa [one_div] at hM'
  set M : ℕ := M' + 1 with hMdef
  let a' : Fin p → ℝ := fun j => a j - if j = j0 then ((M : ℝ))⁻¹ else 0
  have ha' : ∀ j, 0 ≤ a' j := by
    intro j
    by_cases h : j = j0
    · subst h
      simp only [a', if_true]
      linarith
    · simp only [a', h, if_false, sub_zero]
      exact (ha j).le
  have hsum : ∑ j, a j • Divisor.toRDivisor (L j) =
      ((M : ℝ)⁻¹) • Divisor.toRDivisor (L j0) + ∑ j, a' j • Divisor.toRDivisor (L j) := by
    have h1 : ∀ j, a j • Divisor.toRDivisor (L j) = a' j • Divisor.toRDivisor (L j) +
        (if j = j0 then ((M : ℝ)⁻¹) • Divisor.toRDivisor (L j0) else 0) := by
      intro j
      by_cases h : j = j0
      · subst h
        simp only [a', if_true]
        rw [sub_smul]
        abel
      · simp [a', h]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_add_distrib, Finset.sum_ite_eq' ]
    simp only [Finset.mem_univ, if_true]
    abel
  have hgood : Good (∑ j, a' j • Divisor.toRDivisor (L j) + R +
      ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i))) := by
    refine good_add (good_add (good_sum _ _ fun j _ => ?_) (good_of_nonneg hR))
      (good_sum _ _ fun i _ => good_smul_principalDivisor _ _)
    exact good_smul_toRDivisor_of_isAmple (sY := sY) (hL j).1
      (isAmple_divisorialSheaf_of_isRelativelyAmpleCartier' (hL j)) (ha' j)
  refine exists_pos_infinite_of_good hY hd (hL j0) hMpos hgood ?_
  rw [hD, hAeq, hsum]
  abel

end RDivisor

end MMP.Mori
