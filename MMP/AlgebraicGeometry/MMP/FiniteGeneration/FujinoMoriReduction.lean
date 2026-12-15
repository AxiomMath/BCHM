module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Positivity.Big.IitakaDimension
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.SectionRing
public import MMP.AlgebraicGeometry.Singularities.PairClasses
import MMP.AlgebraicGeometry.MMP.FiniteGeneration.FujinoMoriReductionSnc
import MMP.AlgebraicGeometry.Divisor.IitakaDimension.ZeroVeronese
import MMP.AlgebraicGeometry.Singularities.CrepantModelKlt
import MMP.AlgebraicGeometry.Divisor.IitakaDimension.CrepantModel
import MMP.AlgebraicGeometry.Divisor.IitakaDimension.CrepantModelSections
import MMP.AlgebraicGeometry.Divisor.Canonical.ExistsDivisorOfForm
import MMP.AlgebraicGeometry.Singularities.Snc.KltOfCoeffLtOne
import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBig
import MMP.AlgebraicGeometry.Morphisms.ProjectivePermanence
import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalLocus
import MMP.AlgebraicGeometry.Singularities.FiniteLowDiscrepancyKlt
import MMP.AlgebraicGeometry.MMP.Flip.FlipLocus
import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.LogDiscrepancyVector
import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
import MMP.AlgebraicGeometry.Divisor.SNC
import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
import MMP.AlgebraicGeometry.Morphisms.HProjective

/-!
# The Fujino–Mori reduction

For a klt log variety `(X, Δ)` over `ℂ`, with `X` projective, `Δ` an effective `ℚ`-divisor,
`K_X + Δ` `ℚ`-Cartier and Iitaka dimension `κ(X, K_X + Δ) = l` non-negative, there are a normal
projective variety `C` of dimension `l`, a canonical divisor `K_C` and an effective `ℚ`-divisor
`Δ_C` on `C` such that `(C, Δ_C)` is klt, `K_C + Δ_C` is `ℚ`-Cartier and big, and some Veronese
subring of the log canonical ring `R(X, K_X + Δ)` is isomorphic, as a graded `ℂ`-algebra, to some
Veronese subring of `R(C, K_C + Δ_C)`, so that finite generation of `R(X, K_X + Δ)` reduces to the
case of a big adjoint divisor.

## Main results

* `Flips.IsKawamataLogTerminal.exists_isBigOver_ringEquiv_sectionRing`: a Veronese subring of
  `R(X, K_X + Δ)` is isomorphic to a Veronese subring of `R(C, K_C + Δ_C)` for a klt pair
  `(C, Δ_C)` of dimension `κ(X, K_X + Δ)` with `K_C + Δ_C` big.

## Implementation notes

* All schemes are over `ℂ` and lie in `Scheme.{0}`.
* Effectivity of `Δ` and `Δ_C`, normality of `X` and `C`, and the fact that `K_X`, `K_C` are
  canonical divisors are part of `Flips.IsKawamataLogTerminal` (the boundary is effective and the
  divisor is canonical of the given dimension). Effectivity of `Δ_C` and `dim C = l` are repeated
  in the conclusion.
* The `e`-th Veronese subring `R(X, D)^{(e)} = ⨁_i H⁰(X, 𝒪_X(⌊ieD⌋))` is written as the section
  ring `R(X, eD)`, which has the same degree-`i` part `H⁰(X, 𝒪_X(⌊i(eD)⌋))`; the two are isomorphic
  graded algebras by `σ t^{ei} ↦ σ t^i`.
* The section rings are `Γ(X, 𝒪_X)`- and `Γ(C, 𝒪_C)`-subalgebras of `K(X)[t]` and `K(C)[t]`
  (`Mori.DivisorWithCoeffs.sectionRing`). An isomorphism of graded `ℂ`-algebras is a ring
  isomorphism sending the constant `c ∈ k` (through `Mori.scalarsToGlobalSections`) to the constant
  `c` and preserving homogeneity: `p` is homogeneous of degree `m` (its support is contained in
  `{m}`) if and only if its image is.
* Bigness of `K_C + Δ_C` is `Mori.RDivisor.IsBigOver` along the structure morphism of `C`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Theorem 5.2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-! ### The point `Spec ℂ` -/

section Point

/-- The point `Spec ℂ` is normal. -/
private theorem fmr_isNormal_spec : IsNormal (Spec (.of ℂ)) :=
  isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed ℂ)

/-- The point `Spec ℂ` has dimension zero. -/
private theorem fmr_topologicalKrullDim_spec : topologicalKrullDim (Spec (.of ℂ)) = 0 := by
  change topologicalKrullDim (PrimeSpectrum ℂ) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]

/-- The point `Spec ℂ` has no prime divisors. -/
private theorem fmr_isEmpty_primeDivisor : IsEmpty (Mori.PrimeDivisor (Spec (.of ℂ))) := by
  refine ⟨fun P => ?_⟩
  have h2 : ringKrullDim ((Spec (.of ℂ)).presheaf.stalk P.genericPoint) ≤
      topologicalKrullDim (Spec (.of ℂ)) := by
    rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk (Spec (.of ℂ))]
    exact le_iSup (fun y : Spec (.of ℂ) => ringKrullDim ((Spec (.of ℂ)).presheaf.stalk y)) _
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, fmr_topologicalKrullDim_spec,
    P.coheight_genericPoint] at h2
  exact absurd h2 (by decide)

/-- Every divisor on the point is zero. -/
private theorem fmr_eq_zero_spec {R : Type*} [Zero R] (D : DivisorWithCoeffs R (Spec (.of ℂ))) :
    D = 0 :=
  DivisorWithCoeffs.ext' fun P => (fmr_isEmpty_primeDivisor.false P).elim

/-- The point is a variety over `ℂ`. -/
private theorem fmr_isVariety_spec : Mori.IsVariety ℂ (𝟙 (Spec (.of ℂ))) :=
  (Mori.isVariety_iff ℂ _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- The point is a projective variety over `ℂ`. -/
private theorem fmr_isProjectiveVariety_spec : Mori.IsProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) :=
  (Mori.isProjectiveVariety_iff ℂ _).mpr
    ⟨fmr_isVariety_spec, MMP.isProjectiveMorphism_of_isClosedImmersion _⟩

/-- The point is smooth over `ℂ`. -/
private theorem fmr_isSmoothScheme_spec : IsSmoothScheme (𝟙 (Spec (.of ℂ))) :=
  (isSmoothScheme_iff _).mpr inferInstance

/-- The zero divisor of the point is snc. -/
private theorem fmr_isSNCDivisor_zero_spec :
    IsSNCDivisor (𝟙 (Spec (.of ℂ))) (0 : Divisor (Spec (.of ℂ))) := by
  refine ⟨fun E => Or.inl rfl, fun E hE => by simp at hE, fun p _ => ?_⟩
  have := isRegularLocalRing_stalk_of_smooth_over_field (𝟙 (Spec (.of ℂ))) p
  obtain ⟨n, z, hz⟩ := exists_isRegularSystemOfParameters ((Spec (.of ℂ)).presheaf.stalk p)
  exact ⟨n, z, fun E => absurd E.2.1 (by simp), hz, fun E => absurd E.2.1 (by simp),
    fun E => absurd E.2.1 (by simp)⟩

/-- Every Cartier divisor is ample relative to an isomorphism. -/
private theorem fmr_isRelativelyAmpleCartier_of_isIso {X Y : Scheme.{0}} [CompactSpace X]
    [IsLocallyNoetherian X] [IsNormal X] (e : X ⟶ Y) [IsIso e] {L : Divisor X}
    (hL : L.IsCartier) : IsRelativelyAmpleCartier e L := by
  haveI := hL.isInvertibleModule_divisorialSheaf
  refine ⟨hL, fun V hV => ?_⟩
  haveI : IsAffine (e ⁻¹ᵁ V) := hV.preimage e
  have hinv : Stacks.Ample.IsInvertibleModule (e ⁻¹ᵁ V).toScheme
      ((RingedSpaceModuleAdjunction.modulePullback (e ⁻¹ᵁ V).ι.toLRSHom.toShHom).obj
        L.divisorialSheaf) := inferInstance
  exact (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).mpr
    (@AlgebraicGeometry.Scheme.Modules.isAmple_of_isAffine_of_isInvertible _ _ _ _ hinv)

/-- The zero divisor of the point is big. -/
private theorem fmr_isBigOver_zero_spec :
    haveI := fmr_isNormal_spec
    RDivisor.IsBigOver (𝟙 (Spec (.of ℂ))) 0 := by
  haveI := fmr_isNormal_spec
  have hA : IsRelativelyAmple (𝟙 (Spec (.of ℂ))) (0 : RDivisor (Spec (.of ℂ))) :=
    ⟨1, fun _ => 1, fun _ => 0, le_rfl, fun _ => one_pos,
      fun _ => fmr_isRelativelyAmpleCartier_of_isIso (𝟙 _) Divisor.isCartier_zero, by simp⟩
  exact RDivisor.isBigOver_of_rLinearlyEquivalent_ample_add_nonneg (k := ℂ) (𝟙 _)
    (MMP.isGrothendieckProjective_permanence.1 _ inferInstance) hA le_rfl
    ⟨0, Fin.elim0, Fin.elim0, by simp⟩

/-- Every rational function of the point is a section of every divisorial sheaf. -/
private theorem fmr_mem_divisorialSubmodule_spec (D : Divisor (Spec (.of ℂ)))
    (x : (rationalFunctionsPresheaf (Spec (.of ℂ))).obj (Opposite.op ⊤)) :
    haveI := fmr_isNormal_spec
    x ∈ D.divisorialSubmodule ⊤ := by
  haveI := fmr_isNormal_spec
  set g := rationalFunctionsEquivFunctionField _ (rationalFunctionsPresheafTopEquiv _ x) with hg
  have key := Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' D ⊤ g
  have hid : ∀ y, (rationalFunctionsPresheaf (Spec (.of ℂ))).map
      (homOfLE le_top : (⊤ : (Spec (.of ℂ)).Opens) ⟶ ⊤).op y = y := fun y => by
    have : (homOfLE le_top : (⊤ : (Spec (.of ℂ)).Opens) ⟶ ⊤) = 𝟙 _ := rfl
    rw [this, op_id, CategoryTheory.Functor.map_id]
    rfl
  simp only [hid] at key
  have hx : (rationalFunctionsPresheafTopEquiv _).symm
      ((rationalFunctionsEquivFunctionField _).symm g) = x := by
    rw [hg, RingEquiv.symm_apply_apply]
    exact (rationalFunctionsPresheafTopEquiv _).symm_apply_apply _
  rw [hx] at key
  exact key.mpr fun E => (fmr_isEmpty_primeDivisor.false E).elim

/-- Every polynomial lies in every section ring of the point. -/
private theorem fmr_mem_sectionRing_spec (D : QDivisor (Spec (.of ℂ)))
    (q : Polynomial ((rationalFunctionsPresheaf (Spec (.of ℂ))).obj (Opposite.op ⊤))) :
    haveI := fmr_isNormal_spec
    q ∈ D.sectionRing := by
  haveI := fmr_isNormal_spec
  exact fun m => fmr_mem_divisorialSubmodule_spec _ _

/-- The image of a global section of `𝒪_X` in `K(X)` is its germ at the generic point. -/
private theorem fmr_rationalFunctionsEquivFunctionField_algebraMap {X : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] (s : Γ(X, ⊤)) :
    rationalFunctionsEquivFunctionField X (rationalFunctionsPresheafTopEquiv X
      (algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (Opposite.op ⊤)) s)) =
      X.germToFunctionField ⊤ s := by
  apply (rationalFunctionsEquivFunctionField X).symm.injective
  rw [RingEquiv.symm_apply_apply]
  funext Z
  have := Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    (X := X) ⊤ s (by simp) Z trivial
  exact this.symm

/-- The constants `ℂ` are all the rational functions of the point. -/
private theorem fmr_bijective_scalars_spec :
    haveI := fmr_isNormal_spec
    Function.Bijective (fun c : ℂ => algebraMap Γ(Spec (.of ℂ), ⊤)
      ((rationalFunctionsPresheaf (Spec (.of ℂ))).obj (Opposite.op ⊤))
      (scalarsToGlobalSections ℂ (𝟙 (Spec (.of ℂ))) c)) := by
  haveI := fmr_isNormal_spec
  set AX := (rationalFunctionsPresheafTopEquiv (Spec (.of ℂ))).trans
    (rationalFunctionsEquivFunctionField (Spec (.of ℂ)))
  set g : ℂ →+* (Spec (.of ℂ)).functionField :=
    ((Spec (.of ℂ)).germToFunctionField ⊤).hom.comp (scalarsToGlobalSections ℂ (𝟙 _))
  have hcomp : ∀ c, AX (algebraMap Γ(Spec (.of ℂ), ⊤)
      ((rationalFunctionsPresheaf (Spec (.of ℂ))).obj (Opposite.op ⊤))
      (scalarsToGlobalSections ℂ (𝟙 (Spec (.of ℂ))) c)) = g c := fun c => by
    simp only [AX, RingEquiv.trans_apply]
    exact fmr_rationalFunctionsEquivFunctionField_algebraMap _
  have hg : Function.Bijective g := by
    refine ⟨g.injective, fun y => ?_⟩
    haveI : Nonempty (⊤ : (Spec (.of ℂ)).Opens) := ⟨⟨genericPoint _, trivial⟩⟩
    haveI := functionField_isFractionRing_of_isAffineOpen (Spec (.of ℂ)) ⊤ (isAffineOpen_top _)
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(Spec (.of ℂ), ⊤)) y
    set eΓ : ℂ ≃+* Γ(Spec (.of ℂ), ⊤) := (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv
    have hscal : ∀ c, scalarsToGlobalSections ℂ (𝟙 (Spec (.of ℂ))) c = eΓ c := fun c => by
      simp [scalarsToGlobalSections, eΓ]
      rfl
    obtain ⟨a', rfl⟩ := eΓ.surjective a
    obtain ⟨b', hb'eq⟩ := eΓ.surjective (b : Γ(Spec (.of ℂ), ⊤))
    have hb' : b' ≠ 0 := fun h => by
      have := nonZeroDivisors.ne_zero b.2
      rw [← hb'eq, h, map_zero] at this
      exact this rfl
    refine ⟨a' * b'⁻¹, ?_⟩
    simp only [g, RingHom.comp_apply, hscal, map_mul]
    have hab' : y * (Spec (.of ℂ)).germToFunctionField ⊤ (eΓ b') =
        (Spec (.of ℂ)).germToFunctionField ⊤ (eΓ a') := by
      rw [hb'eq]
      exact hab
    have hinv : (Spec (.of ℂ)).germToFunctionField ⊤ (eΓ b') *
        (Spec (.of ℂ)).germToFunctionField ⊤ (eΓ b'⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hb', map_one, map_one]
    rw [← hab', mul_assoc, hinv, mul_one]
  have hAX : ∀ c, algebraMap Γ(Spec (.of ℂ), ⊤)
      ((rationalFunctionsPresheaf (Spec (.of ℂ))).obj (Opposite.op ⊤))
      (scalarsToGlobalSections ℂ (𝟙 (Spec (.of ℂ))) c) = AX.symm (g c) := fun c => by
    rw [← hcomp, RingEquiv.symm_apply_apply]
  have : (fun c : ℂ => algebraMap Γ(Spec (.of ℂ), ⊤)
      ((rationalFunctionsPresheaf (Spec (.of ℂ))).obj (Opposite.op ⊤))
      (scalarsToGlobalSections ℂ (𝟙 (Spec (.of ℂ))) c)) = AX.symm ∘ g := funext hAX
  rw [this]
  exact AX.symm.bijective.comp hg

end Point

/-! ### Veronese subrings and section rings -/

section Veronese

open Polynomial

/-- `m • (e • D) = (m e) • D`. -/
private theorem fmr_nsmul_smul {X : Scheme.{0}} (D : QDivisor X) (m e : ℕ) :
    m • ((e : ℚ) • D) = (m * e) • D := by
  rw [← Nat.cast_smul_eq_nsmul ℚ m, ← Nat.cast_smul_eq_nsmul ℚ (m * e), smul_smul,
    Nat.cast_mul]

/-- The round-down of an integral multiple of a `ℚ`-divisor does not see the cast to `ℝ`. -/
private theorem fmr_roundDown_nsmul_toRDivisor {X : Scheme.{0}} (D : QDivisor X) (m : ℕ) :
    DivisorWithCoeffs.roundDown (m • QDivisor.toRDivisor D) =
      DivisorWithCoeffs.roundDown (m • D) := by
  refine DivisorWithCoeffs.ext' fun P => ?_
  simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_smul,
    QDivisor.coeff_toRDivisor, nsmul_eq_mul]
  rw [← Rat.floor_cast (α := ℝ)]
  push_cast
  rfl

/-- The support of an expansion. -/
private theorem fmr_support_expand_subset_iff {R : Type*} [CommRing R] {e : ℕ} (he : 0 < e)
    (p : R[X]) (m : ℕ) : (expand R e p).support ⊆ {e * m} ↔ p.support ⊆ {m} := by
  constructor
  · intro h j hj
    have hj' : (expand R e p).coeff (e * j) ≠ 0 := by
      rw [coeff_expand_mul' he]
      exact mem_support_iff.mp hj
    have := h (mem_support_iff.mpr hj')
    rw [Finset.mem_singleton] at this ⊢
    exact Nat.eq_of_mul_eq_mul_left he this
  · intro h n hn
    have hn' := mem_support_iff.mp hn
    rw [coeff_expand he] at hn'
    split_ifs at hn' with hdiv
    · obtain ⟨j, rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left _ he] at hn'
      have := h (mem_support_iff.mpr hn')
      rw [Finset.mem_singleton] at this ⊢
      rw [this]
    · exact absurd rfl hn'

/-- **The Veronese ring of Iitaka dimension zero, on the point.** If `κ(X, D) = 0`, some
`R(X, eD)` is isomorphic as a graded `ℂ`-algebra to any section ring of the point. -/
private theorem fmr_zero_ringEquiv {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsProper sX] (D : QDivisor X)
    (hD : RDivisor.iitakaDimension sX (QDivisor.toRDivisor D) = 0)
    (D₀ : QDivisor (Spec (.of ℂ))) :
    haveI := fmr_isNormal_spec
    ∃ e : ℕ, 1 ≤ e ∧ ∃ φ : DivisorWithCoeffs.sectionRing ((e : ℚ) • D) ≃+*
        DivisorWithCoeffs.sectionRing D₀,
      (∀ c : ℂ, φ (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
        algebraMap _ _ (scalarsToGlobalSections ℂ (𝟙 (Spec (.of ℂ))) c)) ∧
      ∀ (p : DivisorWithCoeffs.sectionRing ((e : ℚ) • D)) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
          (φ p : Polynomial ((rationalFunctionsPresheaf (Spec (.of ℂ))).obj (.op ⊤))).support ⊆
            {m}) := by
  haveI := fmr_isNormal_spec
  classical
  obtain ⟨e, he, φ₀, hφinj, hφC, hφdeg, hφrange⟩ :=
    RDivisor.exists_ringHom_polynomial_veronese_of_iitakaDimension_eq_zero sX
      (QDivisor.toRDivisor D) hD
  refine ⟨e, he, ?_⟩
  set S := DivisorWithCoeffs.sectionRing ((e : ℚ) • D) with hS
  have hsec : ∀ (j : ℕ) (x : (rationalFunctionsPresheaf X).obj (.op ⊤)),
      x ∈ (DivisorWithCoeffs.roundDown (j • ((e : ℚ) • D))).divisorialSubmodule ⊤ ↔
        x ∈ (DivisorWithCoeffs.roundDown ((e * j) • QDivisor.toRDivisor D)).divisorialSubmodule
          ⊤ := by
    intro j x
    rw [fmr_roundDown_nsmul_toRDivisor, fmr_nsmul_smul, mul_comm]
  have hexp_mem : ∀ p ∈ S, expand _ e p ∈ φ₀.range := by
    intro p hp
    have h1 : expand _ e p ∈ DivisorWithCoeffs.sectionRing (QDivisor.toRDivisor D) := by
      intro n
      rw [coeff_expand he]
      split_ifs with hdiv
      · obtain ⟨j, rfl⟩ := hdiv
        rw [Nat.mul_div_cancel_left _ he]
        exact (hsec j _).mp (hp j)
      · exact Submodule.zero_mem _
    have h2 : ∀ n : ℕ, ¬ e ∣ n → (expand _ e p).coeff n = 0 := fun n hn => by
      rw [coeff_expand he, if_neg hn]
    obtain ⟨c, hc⟩ := (hφrange (expand _ e p)).mpr ⟨h1, h2⟩
    exact ⟨c, hc⟩
  have hexp_surj : ∀ c, ∃ p ∈ S, expand _ e p = φ₀ c := by
    intro c
    obtain ⟨hc1, hc2⟩ := (hφrange (φ₀ c)).mp ⟨c, rfl⟩
    refine ⟨contract e (φ₀ c), fun j => ?_, ?_⟩
    · rw [coeff_contract he.ne', hsec, mul_comm]
      exact hc1 _
    · ext n
      rw [coeff_expand he]
      split_ifs with hdiv
      · rw [coeff_contract he.ne', Nat.div_mul_cancel hdiv]
      · exact (hc2 n hdiv).symm
  let h1 : S →+* φ₀.range :=
    ((expand _ e).toRingHom.comp S.val.toRingHom).codRestrict φ₀.range
      (fun p => hexp_mem p.1 p.2)
  have hh1 : Function.Bijective h1 := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · apply Subtype.ext
      exact (expand_injective he) (congrArg Subtype.val hpq)
    · obtain ⟨_, ⟨c, rfl⟩⟩ := q
      obtain ⟨p, hp, hpc⟩ := hexp_surj c
      exact ⟨⟨p, hp⟩, Subtype.ext hpc⟩
  let E1 : S ≃+* φ₀.range := RingEquiv.ofBijective h1 hh1
  let E2 : Polynomial ℂ ≃+* φ₀.range := RingEquiv.ofBijective φ₀.rangeRestrict
    ⟨fun a b h => hφinj (congrArg Subtype.val h), φ₀.rangeRestrict_surjective⟩
  let ι : ℂ ≃+* (rationalFunctionsPresheaf (Spec (.of ℂ))).obj (Opposite.op ⊤) :=
    RingEquiv.ofBijective
      ((algebraMap Γ(Spec (.of ℂ), ⊤) _).comp (scalarsToGlobalSections ℂ (𝟙 (Spec (.of ℂ)))))
      fmr_bijective_scalars_spec
  let E3 : Polynomial ℂ ≃+* Polynomial ((rationalFunctionsPresheaf (Spec (.of ℂ))).obj
      (Opposite.op ⊤)) := Polynomial.mapEquiv ι
  let E4 : DivisorWithCoeffs.sectionRing D₀ ≃+* Polynomial
      ((rationalFunctionsPresheaf (Spec (.of ℂ))).obj (Opposite.op ⊤)) :=
    RingEquiv.ofBijective (DivisorWithCoeffs.sectionRing D₀).val.toRingHom
      ⟨Subtype.val_injective, fun q => ⟨⟨q, fmr_mem_sectionRing_spec D₀ q⟩, rfl⟩⟩
  have hE1 : ∀ p : S, ((E1 p : φ₀.range) : Polynomial ((rationalFunctionsPresheaf X).obj
      (Opposite.op ⊤))) = expand ((rationalFunctionsPresheaf X).obj (Opposite.op ⊤)) e
        (p : Polynomial ((rationalFunctionsPresheaf X).obj (Opposite.op ⊤))) :=
    fun p => rfl
  have hE2 : ∀ c, ((E2 c : φ₀.range) : Polynomial ((rationalFunctionsPresheaf X).obj
      (Opposite.op ⊤))) = φ₀ c := fun c => rfl
  have hE2s : ∀ p : S, φ₀ (E2.symm (E1 p)) = expand ((rationalFunctionsPresheaf X).obj
      (Opposite.op ⊤)) e (p : Polynomial ((rationalFunctionsPresheaf X).obj
        (Opposite.op ⊤))) := fun p => by
    rw [← hE2, RingEquiv.apply_symm_apply, hE1]
  refine ⟨(E1.trans E2.symm).trans (E3.trans E4.symm), fun c => ?_, fun p m => ?_⟩
  · apply E4.injective
    simp only [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
    have hC : E2.symm (E1 (algebraMap _ S (scalarsToGlobalSections ℂ sX c))) =
        Polynomial.C c := by
      apply E2.injective
      rw [RingEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hE1, hE2, hφC]
      simp [Polynomial.algebraMap_apply]
    rw [hC]
    simp [E3, E4, ι, Polynomial.algebraMap_apply]
  · simp only [RingEquiv.trans_apply]
    have hval : ((E4.symm (E3 (E2.symm (E1 p))) : DivisorWithCoeffs.sectionRing D₀) :
        Polynomial _) = E3 (E2.symm (E1 p)) := by
      conv_rhs => rw [← E4.apply_symm_apply (E3 (E2.symm (E1 p)))]
      rfl
    rw [hval]
    have hE3 : E3 (E2.symm (E1 p)) = Polynomial.map (ι : ℂ →+* _) (E2.symm (E1 p)) :=
      Polynomial.mapEquiv_apply _ _
    rw [hE3, Polynomial.support_map_of_injective _ ι.injective, hφdeg, hE2s,
      fmr_support_expand_subset_iff he]

end Veronese

/-! ### Transfer of section rings along a crepant model -/

section Transfer

/-- A ring homomorphism between polynomial rings which is injective, and carries a subalgebra onto
another, restricts to an isomorphism of these. -/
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

/-- **Section rings along a birational morphism.** If `ν : X' ⟶ X` identifies the sections of
`⌊mM⌋` with those of `⌊mM'⌋` in every degree, `p ↦ ν^* p` is an isomorphism of graded
`ℂ`-algebras `R(X, M) ≅ R(X', M')`. -/
private theorem fmr_ringEquiv_of_image {X X' : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (sX : X ⟶ Spec (.of ℂ)) (ν : X' ⟶ X) [IsDominant ν] (M : QDivisor X) (M' : QDivisor X')
    (hB : ∀ m : ℕ, functionFieldMap ν '' Set.range
        (fun φ : (DivisorWithCoeffs.roundDown (m • M)).divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) =
      Set.range (fun ψ : (DivisorWithCoeffs.roundDown (m • M')).divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField X' (Divisor.sectionToRationalFunctions ψ))) :
    ∃ φ : M.sectionRing ≃+* M'.sectionRing,
      (∀ c : ℂ, φ (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
        algebraMap _ _ (scalarsToGlobalSections ℂ (ν ≫ sX) c)) ∧
      ∀ (p : M.sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
          (φ p : Polynomial ((rationalFunctionsPresheaf X').obj (.op ⊤))).support ⊆ {m}) := by
  classical
  set AX := (rationalFunctionsPresheafTopEquiv X).trans (rationalFunctionsEquivFunctionField X)
  set AX' := (rationalFunctionsPresheafTopEquiv X').trans
    (rationalFunctionsEquivFunctionField X')
  let ι : (rationalFunctionsPresheaf X).obj (Opposite.op ⊤) →+*
      (rationalFunctionsPresheaf X').obj (Opposite.op ⊤) :=
    AX'.symm.toRingHom.comp ((functionFieldMap ν).comp AX.toRingHom)
  have hι : ∀ x, AX' (ι x) = functionFieldMap ν (AX x) := fun x => by
    simp [ι]
  have hιinj : Function.Injective ι := fun x y h => by
    have := congrArg AX' h
    rw [hι, hι] at this
    exact AX.injective ((functionFieldMap ν).injective this)
  have hK : ∀ (m : ℕ) (x : (rationalFunctionsPresheaf X).obj (Opposite.op ⊤)),
      x ∈ (DivisorWithCoeffs.roundDown (m • M)).divisorialSubmodule ⊤ ↔
        ι x ∈ (DivisorWithCoeffs.roundDown (m • M')).divisorialSubmodule ⊤ := by
    intro m x
    constructor
    · intro hx
      have hmem : functionFieldMap ν (AX x) ∈ functionFieldMap ν '' Set.range
          (fun φ : (DivisorWithCoeffs.roundDown (m • M)).divisorialSubmodule ⊤ =>
            rationalFunctionsEquivFunctionField X (Divisor.sectionToRationalFunctions φ)) :=
        ⟨AX x, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      rw [hB m] at hmem
      obtain ⟨⟨y, hy⟩, hyx⟩ := hmem
      have : y = ι x := AX'.injective (by rw [hι]; exact hyx)
      rw [← this]
      exact hy
    · intro hx
      have hmem : AX' (ι x) ∈ Set.range
          (fun ψ : (DivisorWithCoeffs.roundDown (m • M')).divisorialSubmodule ⊤ =>
            rationalFunctionsEquivFunctionField X' (Divisor.sectionToRationalFunctions ψ)) :=
        ⟨⟨ι x, hx⟩, rfl⟩
      rw [← hB m, hι] at hmem
      obtain ⟨_, ⟨⟨y, hy⟩, rfl⟩, hyx⟩ := hmem
      have : y = x := AX.injective ((functionFieldMap ν).injective hyx)
      rw [← this]
      exact hy
  have hS : ∀ (m : ℕ) (y : (rationalFunctionsPresheaf X').obj (Opposite.op ⊤)),
      y ∈ (DivisorWithCoeffs.roundDown (m • M')).divisorialSubmodule ⊤ →
      ∃ x, ι x = y ∧ x ∈ (DivisorWithCoeffs.roundDown (m • M)).divisorialSubmodule ⊤ := by
    intro m y hy
    have hmem : AX' y ∈ Set.range
        (fun ψ : (DivisorWithCoeffs.roundDown (m • M')).divisorialSubmodule ⊤ =>
          rationalFunctionsEquivFunctionField X' (Divisor.sectionToRationalFunctions ψ)) :=
      ⟨⟨y, hy⟩, rfl⟩
    rw [← hB m] at hmem
    obtain ⟨_, ⟨⟨x, hx⟩, rfl⟩, hxy⟩ := hmem
    refine ⟨x, AX'.injective ?_, hx⟩
    rw [hι]
    exact hxy
  set Φ := Polynomial.mapRingHom ι
  have hΦinj : Function.Injective Φ := Polynomial.map_injective ι hιinj
  have hmem1 : ∀ p ∈ M.sectionRing, Φ p ∈ M'.sectionRing := by
    intro p hp m
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact (hK m _).1 (hp m)
  have hmem2 : ∀ q ∈ M'.sectionRing, ∃ p ∈ M.sectionRing, Φ p = q := by
    intro q hq
    choose x hx1 hx2 using fun m => hS m (q.coeff m) (hq m)
    obtain ⟨p, hpc⟩ : ∃ p : Polynomial ((rationalFunctionsPresheaf X).obj (Opposite.op ⊤)),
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
      rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, hpc]
      split_ifs with h
      · exact hx1 m
      · rw [map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  obtain ⟨e, he⟩ := fmr_exists_ringEquiv_of_map M.sectionRing M'.sectionRing Φ hΦinj hmem1 hmem2
  refine ⟨e, fun c => ?_, fun p m => ?_⟩
  · apply Subtype.ext
    rw [he]
    simp only [Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply, Φ,
      Polynomial.coe_mapRingHom, Polynomial.map_C]
    congr 1
    apply AX'.injective
    rw [hι]
    simp only [AX, AX', RingEquiv.trans_apply]
    rw [fmr_rationalFunctionsEquivFunctionField_algebraMap,
      fmr_rationalFunctionsEquivFunctionField_algebraMap]
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    haveI : Nonempty (ν ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨genericPoint X', trivial⟩⟩
    rw [AlgebraicGeometry.functionFieldMap_germToFunctionField_app ν (V := (⊤ : X.Opens))]
    refine congrArg (ConcreteCategory.hom (X'.germToFunctionField ⊤)) ?_
    first
      | rfl
      | (simp [scalarsToGlobalSections, Scheme.Hom.comp_appTop]; rfl)
  · rw [he]
    simp only [Φ, Polynomial.coe_mapRingHom]
    rw [Polynomial.support_map_of_injective _ hιinj]

end Transfer

/-! ### The crepant model -/

section Crepant

/-- The pull-back of a nonzero form along a birational morphism is nonzero. -/
private theorem fmr_pullbackRationalPluriForms_ne_zero {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX] (f : Y ⟶ X)
    [IsDominant f] (hf : IsBirationalMorphism f) {d : ℕ} (hd : topologicalKrullDim X = d)
    {m : ℤ} {τ : RationalPluriForms sX d m} (hτ : τ ≠ 0) :
    pullbackRationalPluriForms sX f τ ≠ 0 := by
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldMapAlgebra f
  have := isScalarTower_functionFieldMap sX f
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_bijective sX f hf.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq hd)
  intro h0
  have h1 : pullbackFormsAlong hω m τ = 0 := (pullbackForms_eq hω m τ).symm.trans h0
  exact smul_ne_zero ((map_ne_zero _).mpr (repr_ne_zero_of_ne_zero _ hτ))
    (Module.Basis.ne_zero _ _) h1

/-- **The snc divisor of a log resolution contains the exceptional divisors and the divisors over
the boundary.** -/
private theorem fmr_mem_support_of_isLogResolution {X X₀ : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (hX : IsNormalVariety ℂ sX) {n : ℕ} (hn : topologicalKrullDim X = n) (μ : X₀ ⟶ X)
    [IsProper μ] (hX₀ : IsNormalVariety ℂ (μ ≫ sX)) (hμ : IsBirationalMorphism μ)
    (Δ : QDivisor X) (G : Divisor X₀)
    (hG01 : ∀ P, G.coeff P = 0 ∨ G.coeff P = 1)
    (hGiff : ∀ P, G.coeff P = 1 ↔
      (birationalInverseTransform μ hμ (QDivisor.toRDivisor Δ)).coeff P ≠ 0 ∨
        IsExceptionalPrimeDivisor sX μ P)
    (Q : Mori.PrimeDivisor X₀)
    (hQ : RationalMap.transformPrimeDivisor μ.toRationalMap Q = none ∨
      (Q.support : Set X₀) ⊆ μ ⁻¹' (Δ.supp : Set X)) : Q ∈ G.support := by
  haveI : IsIntegral X₀ := hX₀.1.toIsIntegral
  haveI : IsReduced X₀ := inferInstance
  haveI := hX.1.isSeparated_terminal
  have h1 : G.coeff Q = 1 := by
    rw [hGiff]
    by_cases hex : Q.genericPoint ∈ (Mori.exceptionalSet μ : Set X₀)
    · exact Or.inr ((isExceptionalPrimeDivisor_iff hX hn hX₀ hμ Q).mpr hex)
    · left
      rw [coeff_birationalInverseTransform_ne_zero_iff hX _ hX₀ hμ Q hex,
        QDivisor.supp_toRDivisor]
      rcases hQ with hnone | hsub
      · exfalso
        have hb : μ Q.genericPoint ∈ Mori.biregularLocus μ := not_not.mp hex
        have hco : Order.coheight (μ Q.genericPoint) = 1 := by
          rw [MMP.Positivity.coheight_map_of_mem_biregularLocus μ hb, Q.coheight_genericPoint]
        have hsome := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff μ Q
          (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hco)).mpr
          (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hco).symm
        rw [hnone] at hsome
        exact absurd hsome (by simp)
      · apply hsub
        change Q.genericPoint ∈ Q.support
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact subset_closure rfl
  rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, h1]
  exact one_ne_zero

end Crepant

/-! ### The two cases -/

section Cases

/-- **The case `κ = 0`**: the point `Spec ℂ`. -/
private theorem fmr_zero {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) {K : Divisor X} {Δ : QDivisor X} {l : ℕ} (hl : l = 0)
    (hκ : RDivisor.iitakaDimension sX (QDivisor.toRDivisor (Divisor.toQDivisor K + Δ)) =
      ((l : ℕ∞) : WithBot ℕ∞)) :
    ∃ (C : Scheme.{0}) (sC : C ⟶ Spec (.of ℂ)) (_ : IsIntegral C) (_ : IsLocallyNoetherian C)
      (_ : IsNormal C) (_ : CompactSpace C) (_ : LocallyOfFiniteType sC)
      (KC : Divisor C) (ΔC : QDivisor C),
      Mori.IsProjectiveVariety ℂ sC ∧ topologicalKrullDim C = l ∧ 0 ≤ ΔC ∧
      (Divisor.toQDivisor KC + ΔC).IsQCartier ∧
      IsKawamataLogTerminal sC l KC (QDivisor.toRDivisor ΔC) ∧
      RDivisor.IsBigOver sC (QDivisor.toRDivisor (Divisor.toQDivisor KC + ΔC)) ∧
      ∃ (e e' : ℕ), 1 ≤ e ∧ 1 ≤ e' ∧
        ∃ φ : DivisorWithCoeffs.sectionRing ((e : ℚ) • (Divisor.toQDivisor K + Δ)) ≃+*
            DivisorWithCoeffs.sectionRing ((e' : ℚ) • (Divisor.toQDivisor KC + ΔC)),
          (∀ c : ℂ, φ (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
            algebraMap _ _ (scalarsToGlobalSections ℂ sC c)) ∧
          ∀ (p : DivisorWithCoeffs.sectionRing ((e : ℚ) • (Divisor.toQDivisor K + Δ))) (m : ℕ),
            ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
              (φ p : Polynomial ((rationalFunctionsPresheaf C).obj (.op ⊤))).support ⊆ {m}) := by
  subst hl
  haveI := fmr_isNormal_spec
  haveI := fmr_isVariety_spec
  haveI : IsProper sX :=
    isProper_of_isProjectiveMorphism _ ((Mori.isProjectiveVariety_iff ℂ sX).1 hX).2
  have hdim : topologicalKrullDim (Spec (.of ℂ)) = ((0 : ℕ) : WithBot ℕ∞) := by
    rw [fmr_topologicalKrullDim_spec]; rfl
  obtain ⟨KC, hKC⟩ := exists_isCanonicalDivisor_of_isSmoothScheme (𝟙 (Spec (.of ℂ)))
    fmr_isSmoothScheme_spec hdim
  have hκ0 : RDivisor.iitakaDimension sX (QDivisor.toRDivisor (Divisor.toQDivisor K + Δ)) = 0 := by
    rw [hκ]; rfl
  obtain ⟨e, he, φ, hφc, hφd⟩ := fmr_zero_ringEquiv sX _ hκ0
    (((1 : ℕ) : ℚ) • (Divisor.toQDivisor KC + 0))
  refine ⟨Spec (.of ℂ), 𝟙 _, inferInstance, inferInstance, fmr_isNormal_spec, inferInstance,
    inferInstance, KC, 0, fmr_isProjectiveVariety_spec, hdim, le_rfl, ?_, ?_, ?_,
    e, 1, he, le_rfl, φ, hφc, hφd⟩
  · rw [fmr_eq_zero_spec (Divisor.toQDivisor KC + 0)]
    exact ⟨1, one_ne_zero, ⟨0, by simp, Divisor.isCartier_zero⟩⟩
  · exact isKawamataLogTerminal_of_isSNCDivisor (𝟙 _) fmr_isVariety_spec fmr_isSmoothScheme_spec
      fmr_isSNCDivisor_zero_spec (fun P => (fmr_isEmpty_primeDivisor.false P).elim)
      (fun P => (fmr_isEmpty_primeDivisor.false P).elim)
      (fun P => (fmr_isEmpty_primeDivisor.false P).elim) hKC
  · rw [fmr_eq_zero_spec (QDivisor.toRDivisor (Divisor.toQDivisor KC + 0))]
    exact fmr_isBigOver_zero_spec

/-- **The case `κ ≥ 1`**: a log resolution, its crepant model and the snc reduction. -/
private theorem fmr_pos {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) {n : ℕ} {K : Divisor X} {Δ : QDivisor X}
    (hklt : IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Δ))
    (hq : (Divisor.toQDivisor K + Δ).IsQCartier) {l : ℕ} (hl : 1 ≤ l)
    (hκ : RDivisor.iitakaDimension sX (QDivisor.toRDivisor (Divisor.toQDivisor K + Δ)) =
      ((l : ℕ∞) : WithBot ℕ∞)) :
    ∃ (C : Scheme.{0}) (sC : C ⟶ Spec (.of ℂ)) (_ : IsIntegral C) (_ : IsLocallyNoetherian C)
      (_ : IsNormal C) (_ : CompactSpace C) (_ : LocallyOfFiniteType sC)
      (KC : Divisor C) (ΔC : QDivisor C),
      Mori.IsProjectiveVariety ℂ sC ∧ topologicalKrullDim C = l ∧ 0 ≤ ΔC ∧
      (Divisor.toQDivisor KC + ΔC).IsQCartier ∧
      IsKawamataLogTerminal sC l KC (QDivisor.toRDivisor ΔC) ∧
      RDivisor.IsBigOver sC (QDivisor.toRDivisor (Divisor.toQDivisor KC + ΔC)) ∧
      ∃ (e e' : ℕ), 1 ≤ e ∧ 1 ≤ e' ∧
        ∃ φ : DivisorWithCoeffs.sectionRing ((e : ℚ) • (Divisor.toQDivisor K + Δ)) ≃+*
            DivisorWithCoeffs.sectionRing ((e' : ℚ) • (Divisor.toQDivisor KC + ΔC)),
          (∀ c : ℂ, φ (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
            algebraMap _ _ (scalarsToGlobalSections ℂ sC c)) ∧
          ∀ (p : DivisorWithCoeffs.sectionRing ((e : ℚ) • (Divisor.toQDivisor K + Δ))) (m : ℕ),
            ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
              (φ p : Polynomial ((rationalFunctionsPresheaf C).obj (.op ⊤))).support ⊆ {m}) := by
  have hXn : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  have hK := hklt.2.1
  have hdimX : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨Ω, hΩ0, rfl⟩ := hK.exists_divisorOfForm_eq hXn
  obtain ⟨b₀, hb₀, hb₀c⟩ := hq.exists_pos
  obtain ⟨X₀, μ, hlog, hμp⟩ := MMP.Flips.exists_isLogResolution_isProjectiveMorphism sX hXn
    (QDivisor.toRDivisor Δ) hklt.1.isBoundary
  obtain ⟨-, hX₀v, hX₀sm, hμprop, hμb, G, hG01, hGiff, hGsnc⟩ := id hlog
  haveI : IsIntegral X₀ := hX₀v.toIsIntegral
  haveI : LocallyOfFiniteType (μ ≫ sX) := hX₀v.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X₀ := LocallyOfFiniteType.isLocallyNoetherian (μ ≫ sX)
  haveI : IsProper μ := hμprop
  haveI : IsDominant μ := hμb.isDominant
  obtain ⟨hX₀n, hdim₀, -⟩ := Mori.IsSmoothResolution.isNormalVariety hXn (f := μ)
    ⟨hμprop, hμb, hX₀sm⟩
  haveI : IsNormal X₀ := hX₀n.2
  haveI : QuasiCompact (μ ≫ sX) := hX₀v.toQuasiCompact
  haveI : CompactSpace X₀ := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sX)
  have hX₀proj : Mori.IsProjectiveVariety ℂ (μ ≫ sX) :=
    (Mori.isProjectiveVariety_iff ℂ _).2
      ⟨hX₀v, IsProjectiveMorphism.comp hμp ((Mori.isProjectiveVariety_iff ℂ sX).1 hX).2⟩
  have hdim₀n : topologicalKrullDim X₀ = n := hdim₀.trans hdimX
  have hΩ₀ : pullbackRationalPluriForms sX μ Ω ≠ 0 :=
    fmr_pullbackRationalPluriForms_ne_zero sX μ hμb hdimX hΩ0
  obtain ⟨Δ', E, hΔ'0, hE0, ⟨hB, P, hP, hPE⟩, hμE, hΔ'G, hΔ'1, -⟩ :=
    IsKawamataLogTerminal.exists_isPullback_add_exceptional sX Ω hΩ0 Δ hklt b₀ hb₀ hb₀c μ hμb
      hX₀n G (fun Q hQ => fmr_mem_support_of_isLogResolution hXn hdimX μ hX₀n hμb Δ G hG01
        hGiff Q hQ)
  have hκ' : RDivisor.iitakaDimension (μ ≫ sX) (QDivisor.toRDivisor
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ')) =
        ((l : ℕ∞) : WithBot ℕ∞) := by
    rw [iitakaDimension_eq_of_isPullback_add hXn μ hX₀n hμb hq hB hP hE0 hμE hPE, hκ]
  have hκ1 : 1 ≤ RDivisor.iitakaDimension (μ ≫ sX) (QDivisor.toRDivisor
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ')) := by
    rw [hκ']
    exact_mod_cast hl
  obtain ⟨W, sW, iW1, iW2, iW3, iW4, iW5, d, KW, ΔW, e, e', hWproj, hWsm, hWdim, hΔW0, hWklt,
      hWbig, he, he', φ₀, hφ₀c, hφ₀d⟩ :=
    exists_isBigOver_sectionRing_ringEquiv_of_isSNCDivisor (μ ≫ sX) hX₀proj hX₀sm hdim₀n
      (pullbackRationalPluriForms sX μ Ω) hΩ₀ hGsnc Δ' hΔ'0 hΔ'G hΔ'1 hκ1
  obtain ⟨ψ, hψc, hψd⟩ := fmr_ringEquiv_of_image sX μ
    ((e : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ))
    ((e : ℚ) • (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + Δ'))
    (fun m => by
      rw [fmr_nsmul_smul, fmr_nsmul_smul]
      exact image_sections_roundDown_nsmul_eq_of_isPullback_add hXn μ hX₀n hμb hq hB hP hE0
        hμE hPE (m * e))
  have hdl : d = l := by
    have h1 := hWklt.2.1.topologicalKrullDim_eq
    rw [hWdim, hκ'] at h1
    exact_mod_cast h1.symm
  subst hdl
  refine ⟨W, sW, iW1, iW2, iW3, iW4, iW5, KW, ΔW, hWproj, ?_, hΔW0,
    MMP.Fourfold.isQCartier_of_isSmoothScheme hWsm _, hWklt, ?_, e, e', he, he',
    ψ.trans φ₀, fun c => ?_, fun p m => ?_⟩
  · rw [hWdim, hκ']
    rfl
  · rw [map_add, QDivisor.toRDivisor_toQDivisor]
    exact hWbig
  · rw [RingEquiv.trans_apply, hψc, hφ₀c]
  · rw [RingEquiv.trans_apply, hψd, hφ₀d]

end Cases

/-- **The Fujino–Mori reduction.** Let `(X, Δ)` be a klt log variety over `ℂ`, with `X` projective,
`K_X` a canonical divisor, `Δ` a `ℚ`-divisor and `K_X + Δ` `ℚ`-Cartier, and assume
`κ(X, K_X + Δ) = l ≥ 0`. Then there are a normal projective variety `C` of dimension `l`, a
canonical divisor `K_C` and an effective `ℚ`-divisor `Δ_C` on `C` with `K_C + Δ_C` `ℚ`-Cartier,
`(C, Δ_C)` klt and `K_C + Δ_C` big, and integers `e, e' ≥ 1` with
`R(X, e(K_X + Δ)) ≅ R(C, e'(K_C + Δ_C))` as graded `ℂ`-algebras, i.e.
`R(X, K_X + Δ)^{(e)} ≅ R(C, K_C + Δ_C)^{(e')}`. -/
@[mmp "thm_iit_fm_reduction"]
public theorem IsKawamataLogTerminal.exists_isBigOver_ringEquiv_sectionRing
    {X : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) {n : ℕ} {K : Divisor X} {Δ : QDivisor X}
    (hklt : IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Δ))
    (hq : (Divisor.toQDivisor K + Δ).IsQCartier) {l : ℕ}
    (hκ : RDivisor.iitakaDimension sX (QDivisor.toRDivisor (Divisor.toQDivisor K + Δ)) =
      ((l : ℕ∞) : WithBot ℕ∞)) :
    ∃ (C : Scheme.{0}) (sC : C ⟶ Spec (.of ℂ)) (_ : IsIntegral C) (_ : IsLocallyNoetherian C)
      (_ : IsNormal C) (_ : CompactSpace C) (_ : LocallyOfFiniteType sC)
      (KC : Divisor C) (ΔC : QDivisor C),
      Mori.IsProjectiveVariety ℂ sC ∧ topologicalKrullDim C = l ∧ 0 ≤ ΔC ∧
      (Divisor.toQDivisor KC + ΔC).IsQCartier ∧
      IsKawamataLogTerminal sC l KC (QDivisor.toRDivisor ΔC) ∧
      RDivisor.IsBigOver sC (QDivisor.toRDivisor (Divisor.toQDivisor KC + ΔC)) ∧
      ∃ (e e' : ℕ), 1 ≤ e ∧ 1 ≤ e' ∧
        ∃ φ : DivisorWithCoeffs.sectionRing ((e : ℚ) • (Divisor.toQDivisor K + Δ)) ≃+*
            DivisorWithCoeffs.sectionRing ((e' : ℚ) • (Divisor.toQDivisor KC + ΔC)),
          (∀ c : ℂ, φ (algebraMap _ _ (scalarsToGlobalSections ℂ sX c)) =
            algebraMap _ _ (scalarsToGlobalSections ℂ sC c)) ∧
          ∀ (p : DivisorWithCoeffs.sectionRing ((e : ℚ) • (Divisor.toQDivisor K + Δ))) (m : ℕ),
            ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
              (φ p : Polynomial ((rationalFunctionsPresheaf C).obj (.op ⊤))).support ⊆ {m}) := by
  rcases Nat.eq_zero_or_pos l with hl | hl
  · exact fmr_zero sX hX hl hκ
  · exact fmr_pos sX hX hklt hq hl hκ

end MMP.Flips
