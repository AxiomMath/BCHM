module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.AlgebraicGeometry.Toroidal.RelativeParameters
public import MMP.AlgebraicGeometry.Toroidal.Chart.Centred
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.Parameters
import all MMP.AlgebraicGeometry.Morphisms.Etale.CotangentCriterion
import all MMP.AlgebraicGeometry.Toroidal.Chart.LogDerivationVanishing
import all MMP.AlgebraicGeometry.Toroidal.Chart.RelativeParametersJacobian
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartExt
import all MMP.AlgebraicGeometry.Toroidal.Chart.Centred

/-!
# A criterion for relative parameters

Let `k` be a field of characteristic zero, `B` a `k`-scheme with structure morphism
`sB : B ⟶ Spec k` and a divisor `DB`, and `f : W ⟶ B` a morphism with a boundary ideal sheaf `DW`
on `W` such that `(W, DW, f)` is log smooth over `(B, DB)` (`IsLogSmoothOver`). Let `w ∈ W` and let
`t` be an element of the maximal ideal `𝔪_{W,w}` of the local ring `𝒪_{W,w}`. Then `t` is a
relative parameter at `w` (`IsRelativeParameters`) if and only if there is a germ `δ` at `w` of a
logarithmic derivation of `𝒪_W` relative to `B` (`IsLogDerivation`) such that `δ(t)` is a unit of
`𝒪_{W,w}`.

## Main results

* `IsLogSmoothOver.isRelativeParameters_iff_exists_isUnit`: the criterion for a relative
  parameter.

## Implementation notes

* A germ `δ` of a logarithmic derivation is represented by an open neighbourhood `W₀` of `w` and
  a derivation `δ` of `𝒪_{W₀}` relative to `W₀ ↪ W ⟶ B` with
  `IsLogDerivation (DW.comap W₀.ι) δ`. Shrinking `W₀`, we may assume that `t` is the germ of a
  section `s ∈ 𝒪_W(W₀)`; then `δ(t)` is the germ at `w` of `δ(s)`. The local ring `𝒪_{W,w}` is
  identified with `𝒪_{W₀,w}` by the stalk map of the open immersion `W₀.ι`.
* A single relative parameter is the family `![t] : Fin 1 → 𝒪_{W,w}`.
* [AK00] work over `ℂ`; here `k` is an arbitrary field of characteristic zero. No hypothesis on
  the divisor `DB` is needed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace MMP

namespace ParamCrit

section Jacobian

open IsLocalRing KaehlerDifferential TensorProduct

variable {R0 : Type*} [CommRing R0] {ι : Type*} {B : Type*} [CommRing B] [Algebra R0 B]
  [IsLocalRing B]

/-- **Jacobian criterion with an arbitrary Jacobian matrix.** -/
private theorem formallyEtale_of_jacobian' [Fintype ι] [DecidableEq ι]
    [Algebra.FormallySmooth R0 B] [Module.Finite B Ω[B⁄R0]]
    (ζ ζ' : MvPolynomial ι R0 →ₐ[R0] B) (hζ : ζ.toRingHom.FormallyEtale)
    (J : Matrix ι ι B) (hJ : IsUnit J.det)
    (h : ∀ i, D R0 B (ζ' (MvPolynomial.X i)) = ∑ l, J i l • D R0 B (ζ (MvPolynomial.X l))) :
    ζ'.toRingHom.FormallyEtale := by
  classical
  obtain ⟨bζ, hbζ⟩ := MMP.exists_basis_kaehler ζ hζ
  letI : Algebra (MvPolynomial ι R0) B := ζ'.toRingHom.toAlgebra
  haveI : IsScalarTower R0 (MvPolynomial ι R0) B :=
    IsScalarTower.of_algebraMap_eq fun r => (ζ'.commutes r).symm
  haveI : Module.Finite (MvPolynomial ι R0) Ω[MvPolynomial ι R0⁄R0] :=
    Module.Finite.of_basis (mvPolynomialBasis R0 ι)
  show Algebra.FormallyEtale (MvPolynomial ι R0) B
  refine MMP.formallyEtale_of_bijective_baseChange_residueField (R := R0) ?_
  let κ := ResidueField B
  let e : Module.Basis ι κ (κ ⊗[B] Ω[B⁄R0]) := bζ.baseChange κ
  let w : ι → κ ⊗[B] Ω[B⁄R0] := fun i => (1 : κ) ⊗ₜ[B] D R0 B (ζ' (MvPolynomial.X i))
  have he : ∀ i, e i = (1 : κ) ⊗ₜ[B] D R0 B (ζ (MvPolynomial.X i)) := by
    intro i
    show (bζ.baseChange κ) i = _
    rw [Module.Basis.baseChange_apply, hbζ]
  have hw1 : ∀ p, w p = ∑ l, residue B (J p l) • e l := by
    intro p
    show (1 : κ) ⊗ₜ[B] D R0 B (ζ' (MvPolynomial.X p)) = _
    rw [h p, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MMP.tmul_smul_residue, he]
  let abar : Matrix ι ι κ := J.map (residue B)
  have hdet : IsUnit abar.det := by
    have hres : residue B J.det = abar.det := by
      have := (residue B).map_det J
      simpa [abar, RingHom.mapMatrix_apply] using this
    rw [← hres]
    exact isUnit_iff_ne_zero.2 ((residue_ne_zero_iff_isUnit _).2 hJ)
  have heK : ∀ l, e l ∈ Submodule.span κ (Set.range w) := by
    intro l
    have : e l = ∑ p, (abar⁻¹ l p) • w p := by
      simp_rw [hw1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have h3 : ∀ l', ∑ p, (abar⁻¹ l p * residue B (J p l')) =
          (1 : Matrix ι ι κ) l l' := by
        intro l'
        have := congrFun (congrFun (Matrix.nonsing_inv_mul abar hdet) l) l'
        simpa [Matrix.mul_apply, abar] using this
      simp_rw [← Finset.sum_smul, h3]
      simp [Matrix.one_apply]
    rw [this]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hspan : ⊤ ≤ Submodule.span κ (Set.range w) := by
    rw [← e.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact heK j
  have hwli : LinearIndependent κ w :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan
      (Module.finrank_eq_card_basis e).symm
  let bw : Module.Basis ι κ (κ ⊗[B] Ω[B⁄R0]) := Module.Basis.mk hwli hspan
  let bdom := ((mvPolynomialBasis R0 ι).baseChange B).baseChange κ
  have key : (mapBaseChange R0 (MvPolynomial ι R0) B).baseChange κ =
      (bdom.equiv bw (Equiv.refl ι) : _ →ₗ[κ] _) := by
    apply bdom.ext
    intro i
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply]
    simp only [bdom, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul,
      mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, mvPolynomialBasis_apply, w]
    rfl
  rw [key]
  exact (bdom.equiv bw (Equiv.refl ι)).bijective

end Jacobian

section Algebra

open KaehlerDifferential

/-- The Jacobian matrix of a modified coordinate system, from a derivation into a field. -/
private theorem exists_jacobian_matrix {R0 C K : Type*} [CommRing R0] [CommRing C] [Algebra R0 C]
    [Field K] [Algebra C K] [Module R0 K] [IsScalarTower R0 C K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ζ : MvPolynomial ι R0 →ₐ[R0] C)
    (hζ : ζ.toRingHom.FormallyEtale) (Ed : Derivation R0 C K) (j₀ : ι) (τ : C)
    (hz : ∀ l, Ed (ζ (MvPolynomial.X l)) = if l = j₀ then 1 else 0) (hτ : Ed τ ≠ 0) :
    ∃ J : Matrix ι ι C, algebraMap C K J.det ≠ 0 ∧
      ∀ i, D R0 C (if i = j₀ then τ else ζ (MvPolynomial.X i)) =
        ∑ l, J i l • D R0 C (ζ (MvPolynomial.X l)) := by
  classical
  obtain ⟨bC, hbC⟩ := MMP.exists_basis_kaehler ζ hζ
  let c : ι → C := fun l => bC.repr (D R0 C τ) l
  have hcτ : D R0 C τ = ∑ l, c l • bC l := (bC.sum_repr _).symm
  have hEτ : Ed τ = algebraMap C K (c j₀) := by
    have h1 : Ed τ = Ed.liftKaehlerDifferential (D R0 C τ) :=
      (Derivation.liftKaehlerDifferential_comp_D Ed τ).symm
    rw [h1, hcτ, map_sum]
    have hl : ∀ l, Ed.liftKaehlerDifferential (bC l) = if l = j₀ then 1 else 0 := by
      intro l
      rw [hbC l, Derivation.liftKaehlerDifferential_comp_D, hz]
    simp only [map_smul, hl]
    rw [Finset.sum_eq_single j₀]
    · simp [Algebra.smul_def]
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  let J : Matrix ι ι C := Matrix.updateRow 1 j₀ c
  refine ⟨J, ?_, ?_⟩
  · have hdet : J.det = c j₀ := by
      have h1 := Matrix.det_updateRow_sum (1 : Matrix ι ι C) j₀ c
      have h2 : ∑ k, c k • (1 : Matrix ι ι C) k = c := by
        funext l
        simp [Matrix.one_apply]
      rw [h2] at h1
      simpa using h1
    rw [hdet, ← hEτ]
    exact hτ
  · intro i
    by_cases hi : i = j₀
    · subst hi
      simp only [if_true, J, Matrix.updateRow_self]
      rw [hcτ]
      simp only [hbC]
    · simp only [hi, if_false, J, Matrix.updateRow_ne hi]
      rw [← hbC i]
      simp [Matrix.one_apply, hbC]

end Algebra

section Affine

open IsLocalRing KaehlerDifferential TensorProduct

set_option maxHeartbeats 1600000 in
/-- **Étaleness from a Jacobian matrix of differentials.** -/
private theorem exists_etale_of_jacobian' {ι : Type u} [Fintype ι] [DecidableEq ι]
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (ψ : X ⟶ 𝔸(ι; T)) [Etale ψ] (x : X)
    (z' : ι → Γ(X, ⊤)) (J : Matrix ι ι Γ(X, ⊤))
    (hJ : IsUnit (X.presheaf.germ ⊤ x trivial J.det))
    (h : letI : Algebra Γ(T, ⊤) Γ(X, ⊤) := (ψ ≫ (𝔸(ι; T) ↘ T)).appTop.hom.toAlgebra
      ∀ i, D Γ(T, ⊤) Γ(X, ⊤) (z' i) =
        ∑ l, J i l • D Γ(T, ⊤) Γ(X, ⊤) (ψ.appTop.hom (AffineSpace.coord T l))) :
    ∃ N : X.Opens, x ∈ N ∧
      Etale (N.ι ≫ AffineSpace.homOfVector (ψ ≫ (𝔸(ι; T) ↘ T)) z') := by
  classical
  obtain ⟨Eq, hEX, hEC⟩ := exists_ringEquiv_coord' (ι := ι) T
  set π : 𝔸(ι; T) ⟶ T := 𝔸(ι; T) ↘ T with hπ
  set ψ' : X ⟶ 𝔸(ι; T) := AffineSpace.homOfVector (ψ ≫ π) z' with hψ'
  have hψ'π : ψ' ≫ π = ψ ≫ π := AffineSpace.homOfVector_over _ _
  have hψ'c : ∀ j, ψ'.appTop.hom (AffineSpace.coord T j) = z' j := fun j =>
    AffineSpace.homOfVector_appTop_coord _ _ _
  let ρ : Γ(T, ⊤) →+* Γ(X, ⊤) := (ψ ≫ π).appTop.hom
  let ζ0 : MvPolynomial ι Γ(T, ⊤) →+* Γ(X, ⊤) := ψ.appTop.hom.comp Eq.toRingHom
  let ζ0' : MvPolynomial ι Γ(T, ⊤) →+* Γ(X, ⊤) := ψ'.appTop.hom.comp Eq.toRingHom
  have hζC : ∀ r, ζ0 (MvPolynomial.C r) = ρ r := by
    intro r
    show ψ.appTop.hom (Eq (MvPolynomial.C r)) = (ψ ≫ π).appTop.hom r
    rw [hEC, Scheme.Hom.comp_appTop]
    rfl
  have hζ'C : ∀ r, ζ0' (MvPolynomial.C r) = ρ r := by
    intro r
    show ψ'.appTop.hom (Eq (MvPolynomial.C r)) = (ψ ≫ π).appTop.hom r
    rw [hEC, ← hψ'π, Scheme.Hom.comp_appTop]
    rfl
  letI : Algebra Γ(T, ⊤) Γ(X, ⊤) := ρ.toAlgebra
  let ζ : MvPolynomial ι Γ(T, ⊤) →ₐ[Γ(T, ⊤)] Γ(X, ⊤) :=
    { ζ0 with commutes' := fun r => hζC r }
  let ζ' : MvPolynomial ι Γ(T, ⊤) →ₐ[Γ(T, ⊤)] Γ(X, ⊤) :=
    { ζ0' with commutes' := fun r => hζ'C r }
  let q : Ideal Γ(X, ⊤) := ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal
  haveI : q.IsPrime := inferInstance
  letI : Algebra Γ(X, ⊤) (X.presheaf.stalk x) := (X.presheaf.germ ⊤ x trivial).hom.toAlgebra
  haveI hloc : IsLocalization.AtPrime (X.presheaf.stalk x) q :=
    (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  letI : Algebra Γ(T, ⊤) (X.presheaf.stalk x) :=
    ((algebraMap Γ(X, ⊤) (X.presheaf.stalk x)).comp ρ).toAlgebra
  haveI : IsScalarTower Γ(T, ⊤) Γ(X, ⊤) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hψet : RingHom.Etale ψ.appTop.hom := HasRingHomProperty.appTop @Etale ψ inferInstance
  have hζ0 : ζ0.FormallyEtale :=
    RingHom.FormallyEtale.comp (MMP.ringEquiv_formallyEtale Eq)
      (MMP.ringHom_etale_formallyEtale hψet)
  haveI hFE : Algebra.FormallyEtale Γ(X, ⊤) (X.presheaf.stalk x) :=
    Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have hloc' : (algebraMap Γ(X, ⊤) (X.presheaf.stalk x)).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.mpr hFE
  let ζB : MvPolynomial ι Γ(T, ⊤) →ₐ[Γ(T, ⊤)] X.presheaf.stalk x :=
    (IsScalarTower.toAlgHom Γ(T, ⊤) Γ(X, ⊤) (X.presheaf.stalk x)).comp ζ
  let ζB' : MvPolynomial ι Γ(T, ⊤) →ₐ[Γ(T, ⊤)] X.presheaf.stalk x :=
    (IsScalarTower.toAlgHom Γ(T, ⊤) Γ(X, ⊤) (X.presheaf.stalk x)).comp ζ'
  have hζB : ζB.toRingHom.FormallyEtale := RingHom.FormallyEtale.comp hζ0 hloc'
  have hsm : RingHom.Smooth ρ := HasRingHomProperty.appTop @Smooth (ψ ≫ π) inferInstance
  haveI : Algebra.Smooth Γ(T, ⊤) Γ(X, ⊤) := RingHom.smooth_algebraMap.1 hsm
  haveI : Algebra.FormallySmooth Γ(T, ⊤) (X.presheaf.stalk x) :=
    Algebra.FormallySmooth.comp Γ(T, ⊤) Γ(X, ⊤) _
  haveI : Algebra.EssFiniteType Γ(X, ⊤) (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.of_isLocalization (X.presheaf.stalk x) q.primeCompl
  haveI : Algebra.EssFiniteType Γ(T, ⊤) (X.presheaf.stalk x) :=
    Algebra.EssFiniteType.comp Γ(T, ⊤) Γ(X, ⊤) _
  haveI : Module.Finite (X.presheaf.stalk x) Ω[(X.presheaf.stalk x)⁄Γ(T, ⊤)] :=
    KaehlerDifferential.finite _ _
  have hdetB : IsUnit ((X.presheaf.germ ⊤ x trivial).hom.mapMatrix J).det := by
    rw [← RingHom.map_det]
    exact hJ
  have hLE : ζB'.toRingHom.FormallyEtale := by
    refine formallyEtale_of_jacobian' (R0 := Γ(T, ⊤)) ζB ζB'
      hζB ((X.presheaf.germ ⊤ x trivial).hom.mapMatrix J) hdetB ?_
    intro i
    have h1 := congrArg (KaehlerDifferential.map Γ(T, ⊤) Γ(T, ⊤) Γ(X, ⊤) (X.presheaf.stalk x))
      (h i)
    rw [map_sum] at h1
    simp only [map_smul, KaehlerDifferential.map_D] at h1
    have e1 : ζB' (MvPolynomial.X i) = algebraMap Γ(X, ⊤) (X.presheaf.stalk x) (z' i) := by
      show algebraMap _ _ (ψ'.appTop.hom (Eq (MvPolynomial.X i))) = _
      rw [hEX, hψ'c]
    have e2 : ∀ l, ζB (MvPolynomial.X l) = algebraMap Γ(X, ⊤) (X.presheaf.stalk x)
        (ψ.appTop.hom (AffineSpace.coord T l)) := by
      intro l
      show algebraMap _ _ (ψ.appTop.hom (Eq (MvPolynomial.X l))) = _
      rw [hEX]
    rw [e1]
    simp_rw [e2, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact (algebraMap_smul _ _ _).symm
  letI : Algebra Γ(𝔸(ι; T), ⊤) Γ(X, ⊤) := ψ'.appTop.hom.toAlgebra
  letI : Algebra Γ(𝔸(ι; T), ⊤) (X.presheaf.stalk x) :=
    ((algebraMap Γ(X, ⊤) (X.presheaf.stalk x)).comp ψ'.appTop.hom).toAlgebra
  haveI : IsScalarTower Γ(𝔸(ι; T), ⊤) Γ(X, ⊤) (X.presheaf.stalk x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hFEY : Algebra.FormallyEtale Γ(𝔸(ι; T), ⊤) (X.presheaf.stalk x) := by
    rw [← RingHom.formallyEtale_algebraMap]
    refine RingHom.FormallyEtale.of_comp (f := Eq.toRingHom) ?_ ?_
    · exact RingHom.FormallyUnramified.of_surjective Eq.surjective
    · exact hLE
  have hEt := isEtaleAt_of_formallyEtale_localization (P := Γ(𝔸(ι; T), ⊤))
    (B1 := Γ(X, ⊤)) (B := X.presheaf.stalk x) q hFEY
  have hFP : ψ'.appTop.hom.FinitePresentation := by
    have h1 : (ψ' ≫ π).appTop.hom.FinitePresentation := by
      rw [hψ'π]
      exact HasRingHomProperty.appTop @LocallyOfFinitePresentation (ψ ≫ π) inferInstance
    have h2 : π.appTop.hom.FiniteType :=
      HasRingHomProperty.appTop @LocallyOfFiniteType π inferInstance
    refine RingHom.FinitePresentation.of_comp_finiteType π.appTop.hom ?_ h2
    rw [Scheme.Hom.comp_appTop] at h1
    exact h1
  exact exists_etale_of_isEtaleAt ψ' x hFP hEt

set_option maxHeartbeats 800000 in
/-- **Étaleness from a derivation with invertible Jacobian.** Let `ψ : X ⟶ 𝔸^ι_T` be an étale
morphism of affine schemes, and `E : Γ(X) → κ(x)` an additive map satisfying the Leibniz rule at
`x` which vanishes on the pullbacks of `Γ(T)` and takes the values `δ_{l j₀}` on the
coordinates `z_l`. If `E τ ≠ 0`, the morphism with the coordinate `z_{j₀}` replaced by `τ` is
étale near `x`. -/
private theorem exists_etale_of_derivation {ι : Type u} [Fintype ι] [DecidableEq ι]
    {T X : Scheme.{u}} [IsAffine T] [IsAffine X] (ψ : X ⟶ 𝔸(ι; T)) [Etale ψ] (x : X) (j₀ : ι)
    (τ : Γ(X, ⊤)) (E : Γ(X, ⊤) → X.residueField x)
    (hEadd : ∀ a b, E (a + b) = E a + E b)
    (hEmul : ∀ a b, E (a * b) =
      X.evaluation ⊤ x trivial a * E b + X.evaluation ⊤ x trivial b * E a)
    (hEρ : ∀ r : Γ(T, ⊤), E ((ψ ≫ (𝔸(ι; T) ↘ T)).appTop.hom r) = 0)
    (hEz : ∀ l, E (ψ.appTop.hom (AffineSpace.coord T l)) = if l = j₀ then 1 else 0)
    (hEτ : E τ ≠ 0) :
    ∃ N : X.Opens, x ∈ N ∧ Etale (N.ι ≫ AffineSpace.homOfVector (ψ ≫ (𝔸(ι; T) ↘ T))
      (fun l => if l = j₀ then τ else ψ.appTop.hom (AffineSpace.coord T l))) := by
  classical
  obtain ⟨Eq, hEX, hEC⟩ := exists_ringEquiv_coord' (ι := ι) T
  set π : 𝔸(ι; T) ⟶ T := 𝔸(ι; T) ↘ T with hπ
  let ρ : Γ(T, ⊤) →+* Γ(X, ⊤) := (ψ ≫ π).appTop.hom
  let ζ0 : MvPolynomial ι Γ(T, ⊤) →+* Γ(X, ⊤) := ψ.appTop.hom.comp Eq.toRingHom
  have hζC : ∀ r, ζ0 (MvPolynomial.C r) = ρ r := by
    intro r
    show ψ.appTop.hom (Eq (MvPolynomial.C r)) = (ψ ≫ π).appTop.hom r
    rw [hEC, Scheme.Hom.comp_appTop]
    rfl
  letI : Algebra Γ(T, ⊤) Γ(X, ⊤) := ρ.toAlgebra
  let ζ : MvPolynomial ι Γ(T, ⊤) →ₐ[Γ(T, ⊤)] Γ(X, ⊤) :=
    { ζ0 with commutes' := fun r => hζC r }
  have hψet : RingHom.Etale ψ.appTop.hom := HasRingHomProperty.appTop @Etale ψ inferInstance
  have hζ0 : ζ0.FormallyEtale :=
    RingHom.FormallyEtale.comp (MMP.ringEquiv_formallyEtale Eq)
      (MMP.ringHom_etale_formallyEtale hψet)
  letI : Algebra Γ(X, ⊤) (X.residueField x) := (X.evaluation ⊤ x trivial).hom.toAlgebra
  letI : Module Γ(T, ⊤) (X.residueField x) :=
    Module.compHom _ (algebraMap Γ(T, ⊤) Γ(X, ⊤))
  haveI : IsScalarTower Γ(T, ⊤) Γ(X, ⊤) (X.residueField x) :=
    ⟨fun a b n => by
      show (algebraMap Γ(T, ⊤) Γ(X, ⊤) a * b) • n =
        (algebraMap Γ(T, ⊤) Γ(X, ⊤) a) • (b • n)
      rw [mul_smul]⟩
  have hE1 : E 1 = 0 := by
    have h := hEmul 1 1
    simp only [one_mul, map_one] at h
    simpa using h
  let Ed : Derivation Γ(T, ⊤) Γ(X, ⊤) (X.residueField x) :=
    { toFun := E
      map_add' := hEadd
      map_smul' := fun r b => by
        show E (algebraMap Γ(T, ⊤) Γ(X, ⊤) r * b) =
          (algebraMap Γ(X, ⊤) (X.residueField x) (algebraMap Γ(T, ⊤) Γ(X, ⊤) r)) * E b
        rw [hEmul]
        have : E (algebraMap Γ(T, ⊤) Γ(X, ⊤) r) = 0 := hEρ r
        rw [this, mul_zero, add_zero]
        rfl
      map_one_eq_zero' := hE1
      leibniz' := fun a b => by
        show E (a * b) = a • E b + b • E a
        rw [hEmul]
        rfl }
  have hz : ∀ l, Ed (ζ (MvPolynomial.X l)) = if l = j₀ then 1 else 0 := by
    intro l
    show E (ψ.appTop.hom (Eq (MvPolynomial.X l))) = _
    rw [hEX]
    exact hEz l
  obtain ⟨J, hJdet, hJ⟩ := exists_jacobian_matrix ζ hζ0 Ed j₀ τ hz hEτ
  refine exists_etale_of_jacobian' ψ x _ J ?_ ?_
  · rw [← IsLocalRing.notMem_maximalIdeal, ← MMP.evaluation_eq_zero_iff]
    exact hJdet
  · intro i
    have h1 := hJ i
    have e : ∀ l, ζ (MvPolynomial.X l) = ψ.appTop.hom (AffineSpace.coord T l) := by
      intro l
      show ψ.appTop.hom (Eq (MvPolynomial.X l)) = _
      rw [hEX]
    simp only [e] at h1
    exact h1

end Affine

section Transport

private theorem bridge {S N : Scheme} (V : S.Opens) (h : N ⟶ V.toScheme) (r : Γ(V.toScheme, ⊤))
    (e : (⊤ : N.Opens) ≤ (h ≫ V.ι) ⁻¹ᵁ V) :
    (h ≫ V.ι).appLE V ⊤ e (V.topIso.hom r) = h.appTop r := by
  have h1 := Scheme.Hom.appLE_comp_appLE h V.ι V ⊤ ⊤ (by simp) le_top
  have e0 : Scheme.Hom.appLE h ⊤ ⊤ le_top = Scheme.Hom.appTop h := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    exact Category.comp_id _
  have h2 : Scheme.Hom.appLE V.ι V ⊤ (by simp) (V.topIso.hom r) = r := by
    have : Scheme.Hom.appLE V.ι V ⊤ (by simp) = V.topIso.inv := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    rw [this]
    exact Iso.hom_inv_id_apply _ _
  have h3 := congrArg (fun F => F.hom (V.topIso.hom r)) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  rw [h2, e0] at h3
  exact h3.symm

private theorem eval_restrict {N U B' : Scheme} (i : N ⟶ U) {t : U ⟶ B'}
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation t.c)
    (R : (PresheafOfModulesOfCommRing.unit N.presheaf).Derivation (i ≫ t).c)
    (hR : ∀ (Y : U.Opens) (a : Γ(U, Y)),
      R.d (X := op (i ⁻¹ᵁ Y)) (i.app Y a) = i.app Y (D.d (X := op Y) a))
    (x0 : N) (Y : U.Opens) (hY : i x0 ∈ Y) (a : Γ(U, Y)) :
    N.evaluation (i ⁻¹ᵁ Y) x0 hY (R.d (X := op (i ⁻¹ᵁ Y)) (i.app Y a)) =
      i.residueFieldMap x0 (U.evaluation Y (i x0) hY (D.d (X := op Y) a)) := by
  rw [hR Y a]
  exact (ConcreteCategory.congr_hom (Scheme.evaluation_naturality i x0 (V := Y) hY)
    (D.d (X := op Y) a)).symm

private theorem eval_pullback_T {N S B' : Scheme} (V : S.Opens) (h : N ⟶ V.toScheme) {t : N ⟶ B'}
    (R : (PresheafOfModulesOfCommRing.unit N.presheaf).Derivation t.c) (x0 : N)
    (hkill : ∀ (W₀ : S.Opens) (b : Γ(S, W₀)) (hx : x0 ∈ (h ≫ V.ι) ⁻¹ᵁ W₀),
      N.evaluation _ x0 hx (R.d (X := op ((h ≫ V.ι) ⁻¹ᵁ W₀)) ((h ≫ V.ι).app W₀ b)) = 0)
    (r : Γ(V.toScheme, ⊤)) :
    N.evaluation ⊤ x0 trivial (R.d (X := op ⊤) (h.appTop r)) = 0 := by
  have e : (⊤ : N.Opens) ≤ (h ≫ V.ι) ⁻¹ᵁ V := fun y _ => (h.base y).2
  have hx : x0 ∈ (h ≫ V.ι) ⁻¹ᵁ V := e trivial
  rw [← bridge V h r e]
  have h1 : (h ≫ V.ι).appLE V ⊤ e (V.topIso.hom r) =
      N.presheaf.map (homOfLE e).op ((h ≫ V.ι).app V (V.topIso.hom r)) := rfl
  rw [h1]
  have h2 := R.d_map (homOfLE e).op ((h ≫ V.ι).app V (V.topIso.hom r))
  have h3 : R.d (X := op ⊤) (N.presheaf.map (homOfLE e).op ((h ≫ V.ι).app V (V.topIso.hom r))) =
      N.presheaf.map (homOfLE e).op (R.d (X := op ((h ≫ V.ι) ⁻¹ᵁ V))
        ((h ≫ V.ι).app V (V.topIso.hom r))) := h2
  rw [h3]
  have h4 := CentredVanishing.eval_res x0 ((h ≫ V.ι) ⁻¹ᵁ V) ⊤ e trivial
    (R.d (X := op ((h ≫ V.ι) ⁻¹ᵁ V)) ((h ≫ V.ι).app V (V.topIso.hom r)))
  rw [h4]
  exact hkill V _ hx

private theorem eval_pullback_comp {N U S B' : Scheme} (i : N ⟶ U) {t : U ⟶ B'}
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation t.c)
    (R : (PresheafOfModulesOfCommRing.unit N.presheaf).Derivation (i ≫ t).c)
    (hR : ∀ (Y : U.Opens) (a : Γ(U, Y)),
      R.d (X := op (i ⁻¹ᵁ Y)) (i.app Y a) = i.app Y (D.d (X := op Y) a))
    (g : U ⟶ S) (x0 : N)
    (hρ : ∀ (W₀ : S.Opens) (b : Γ(S, W₀)) (hx : i x0 ∈ g ⁻¹ᵁ W₀),
      U.evaluation _ (i x0) hx (D.d (X := op (g ⁻¹ᵁ W₀)) (g.app W₀ b)) = 0)
    (W₀ : S.Opens) (b : Γ(S, W₀)) (hx : x0 ∈ (i ≫ g) ⁻¹ᵁ W₀) :
    N.evaluation _ x0 hx (R.d (X := op ((i ≫ g) ⁻¹ᵁ W₀)) ((i ≫ g).app W₀ b)) = 0 := by
  have e1 : (i ≫ g).app W₀ b = i.app (g ⁻¹ᵁ W₀) (g.app W₀ b) := by
    rw [Scheme.Hom.comp_app]
    rfl
  have h1 := eval_restrict i D R hR x0 (g ⁻¹ᵁ W₀) hx (g.app W₀ b)
  rw [hρ W₀ b hx] at h1
  rw [e1]
  exact h1.trans (map_zero (ConcreteCategory.hom (i.residueFieldMap x0)))

private theorem evalDer_add {N B' : Scheme} {t : N ⟶ B'} (x0 : N)
    (R : (PresheafOfModulesOfCommRing.unit N.presheaf).Derivation t.c) (a b : Γ(N, ⊤)) :
    N.evaluation ⊤ x0 trivial (R.d (X := op ⊤) (a + b)) =
      N.evaluation ⊤ x0 trivial (R.d (X := op ⊤) a) +
        N.evaluation ⊤ x0 trivial (R.d (X := op ⊤) b) := by
  have h1 : R.d (X := op ⊤) (a + b) = R.d (X := op ⊤) a + R.d (X := op ⊤) b := map_add _ _ _
  exact (congrArg (N.evaluation ⊤ x0 trivial).hom h1).trans (map_add _ _ _)

private theorem evalDer_mul {N B' : Scheme} {t : N ⟶ B'} (x0 : N)
    (R : (PresheafOfModulesOfCommRing.unit N.presheaf).Derivation t.c) (a b : Γ(N, ⊤)) :
    N.evaluation ⊤ x0 trivial (R.d (X := op ⊤) (a * b)) =
      N.evaluation ⊤ x0 trivial a * N.evaluation ⊤ x0 trivial (R.d (X := op ⊤) b) +
        N.evaluation ⊤ x0 trivial b * N.evaluation ⊤ x0 trivial (R.d (X := op ⊤) a) := by
  let dd : Γ(N, ⊤) → Γ(N, ⊤) := fun s => R.d (X := op ⊤) s
  have h1 : dd (a * b) = a * dd b + b * dd a := R.d_mul (X := op ⊤) a b
  exact (congrArg (N.evaluation ⊤ x0 trivial).hom h1).trans (by simp only [map_add, map_mul]; rfl)

set_option maxHeartbeats 1600000 in
/-- **Replacing a coordinate by a function with non-vanishing derivative.** Let `ψ : U ⟶ 𝔸^ι_S` be
étale and `D` a derivation of `𝒪_U` which, evaluated at `x`, kills the pullbacks of sections of `S`
and takes the values `δ_{l j₀}` on the coordinates `z_l`. If the value of `D τ` at `x` is nonzero,
then near `x` the morphism with the coordinate `z_{j₀}` replaced by `τ` is étale. -/
private theorem exists_chart_of_derivation {ι : Type u} [Fintype ι] [DecidableEq ι]
    {S U B' : Scheme.{u}}
    (ψ : U ⟶ 𝔸(ι; S)) [Etale ψ] (x : U) (j₀ : ι) (τ : Γ(U, ⊤)) {t : U ⟶ B'}
    (D : (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation t.c)
    (hρ : ∀ (W₀ : S.Opens) (b : Γ(S, W₀)) (hx : x ∈ (ψ ≫ (𝔸(ι; S) ↘ S)) ⁻¹ᵁ W₀),
      U.evaluation _ x hx (D.d (X := op ((ψ ≫ (𝔸(ι; S) ↘ S)) ⁻¹ᵁ W₀))
        ((ψ ≫ (𝔸(ι; S) ↘ S)).app W₀ b)) = 0)
    (hz : ∀ l, U.evaluation ⊤ x trivial
      (D.d (X := op ⊤) (ψ.appTop.hom (AffineSpace.coord S l))) = if l = j₀ then 1 else 0)
    (hτ : U.evaluation ⊤ x trivial (D.d (X := op ⊤) τ) ≠ 0) :
    ∃ (U'' : Scheme.{u}) (σ : U'' ⟶ U) (_ : IsOpenImmersion σ) (x'' : U'') (_ : σ.base x'' = x)
      (ψ'' : U'' ⟶ 𝔸(ι; S)), Etale ψ'' ∧
      ψ'' ≫ (𝔸(ι; S) ↘ S) = σ ≫ ψ ≫ (𝔸(ι; S) ↘ S) ∧
      ∀ l, ψ''.appTop.hom (AffineSpace.coord S l) =
        σ.appTop.hom (if l = j₀ then τ else ψ.appTop.hom (AffineSpace.coord S l)) := by
  classical
  set π : 𝔸(ι; S) ⟶ S := 𝔸(ι; S) ↘ S with hπ
  obtain ⟨V, hVaff, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (X := S)
    (x := (ψ ≫ π).base x) (U := ⊤) (by simp)
  haveI : IsAffine V.toScheme := hVaff
  let g : 𝔸(ι; V.toScheme) ⟶ 𝔸(ι; S) := AffineSpace.map _ V.ι
  haveI : IsOpenImmersion g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (AffineSpace.isPullback_map (n := ι) V.ι).flip (inferInstance : IsOpenImmersion V.ι)
  have hg : g ≫ π = (𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι :=
    (AffineSpace.isPullback_map (n := ι) V.ι).w
  have hpt : ψ.base x ∈ Set.range g.base := by
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := 𝔸(ι; S) ↘ S) (g := V.ι) (ψ.base x) ⟨(ψ ≫ π).base x, hxV⟩ rfl
    refine ⟨(AffineSpace.isPullback_map (n := ι) V.ι).isoPullback.inv z, ?_⟩
    have := (AffineSpace.isPullback_map (n := ι) V.ι).isoPullback_inv_fst
    rw [← hz1, ← this]
    rfl
  obtain ⟨N0, hN0, hxN0, hN0le⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := x)
    (U := ψ ⁻¹ᵁ g.opensRange) hpt
  haveI : IsAffine N0.toScheme := hN0
  have hrange : Set.range (N0.ι ≫ ψ).base ⊆ Set.range g.base := by
    rintro _ ⟨z, rfl⟩
    exact hN0le z.2
  let ψt : N0.toScheme ⟶ 𝔸(ι; V.toScheme) := IsOpenImmersion.lift g (N0.ι ≫ ψ) hrange
  have hψt : ψt ≫ g = N0.ι ≫ ψ := IsOpenImmersion.lift_fac g (N0.ι ≫ ψ) hrange
  haveI : Etale (N0.ι ≫ ψ) := inferInstance
  haveI : Etale ψt := MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) ψt g
    inferInstance (by rw [hψt]; infer_instance)
  obtain ⟨R, hR1, -⟩ := ChartMain.exists_restrict_app N0 t D
  let x0 : N0.toScheme := ⟨x, hxN0⟩
  have hres : ∀ (Y : U.Opens) (hY : x ∈ Y) (a : Γ(U, Y)),
      N0.toScheme.evaluation (N0.ι ⁻¹ᵁ Y) x0 hY (R.d (X := op (N0.ι ⁻¹ᵁ Y)) (N0.ι.app Y a)) =
        N0.ι.residueFieldMap x0 (U.evaluation Y x hY (D.d (X := op Y) a)) :=
    fun Y hY a => eval_restrict N0.ι D R hR1 x0 Y hY a
  let E0 : Γ(N0.toScheme, ⊤) → N0.toScheme.residueField x0 := fun b =>
    N0.toScheme.evaluation ⊤ x0 trivial (R.d (X := op ⊤) b)
  have hE0add : ∀ a b, E0 (a + b) = E0 a + E0 b := fun a b => evalDer_add x0 R a b
  have hE0mul : ∀ a b, E0 (a * b) =
      N0.toScheme.evaluation ⊤ x0 trivial a * E0 b +
        N0.toScheme.evaluation ⊤ x0 trivial b * E0 a := fun a b => evalDer_mul x0 R a b
  have hE0top : ∀ a : Γ(U, ⊤), E0 (N0.ι.appTop a) =
      N0.ι.residueFieldMap x0 (U.evaluation ⊤ x trivial (D.d (X := op ⊤) a)) := by
    intro a
    exact hres ⊤ trivial a
  have hcoord : ∀ l, ψt.appTop.hom (AffineSpace.coord V.toScheme l) =
      N0.ι.appTop.hom (ψ.appTop.hom (AffineSpace.coord S l)) := by
    intro l
    have : (ψt ≫ g).appTop.hom (AffineSpace.coord S l) =
        (N0.ι ≫ ψ).appTop.hom (AffineSpace.coord S l) := by rw [hψt]
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply] at this
    rw [← this]
    show ψt.appTop.hom _ = ψt.appTop.hom (g.appTop.hom _)
    rw [AffineSpace.map_appTop_coord]
  have hres0 : ∀ (q : N0.toScheme ⟶ S), q = N0.ι ≫ ψ ≫ π →
      ∀ (W₀ : S.Opens) (b : Γ(S, W₀)) (hx : x0 ∈ q ⁻¹ᵁ W₀),
        N0.toScheme.evaluation (q ⁻¹ᵁ W₀) x0 hx (R.d (X := op (q ⁻¹ᵁ W₀)) (q.app W₀ b)) = 0 := by
    intro q hq
    subst hq
    exact eval_pullback_comp N0.ι D R hR1 (ψ ≫ π) x0 hρ
  have hqT : (ψt ≫ (𝔸(ι; V.toScheme) ↘ V.toScheme)) ≫ V.ι = N0.ι ≫ ψ ≫ π := by
    rw [Category.assoc, ← hg, ← Category.assoc, hψt, Category.assoc]
  have hE0ρ : ∀ r : Γ(V.toScheme, ⊤),
      E0 ((ψt ≫ (𝔸(ι; V.toScheme) ↘ V.toScheme)).appTop.hom r) = 0 := fun r =>
    eval_pullback_T V (ψt ≫ (𝔸(ι; V.toScheme) ↘ V.toScheme)) R x0
      (fun W₀ b hx => hres0 _ hqT W₀ b hx) r
  have hE0z : ∀ l, E0 (ψt.appTop.hom (AffineSpace.coord V.toScheme l)) =
      if l = j₀ then 1 else 0 := by
    intro l
    rw [hcoord, hE0top, hz l]
    split_ifs
    · exact map_one (ConcreteCategory.hom (N0.ι.residueFieldMap x0))
    · exact map_zero (ConcreteCategory.hom (N0.ι.residueFieldMap x0))
  have hE0τ : E0 (N0.ι.appTop.hom τ) ≠ 0 := by
    rw [hE0top]
    exact (map_ne_zero_iff _ (N0.ι.residueFieldMap x0).hom.injective).2 hτ
  obtain ⟨N, hxN, hNet⟩ := exists_etale_of_derivation ψt x0 j₀ (N0.ι.appTop.hom τ) E0 hE0add
    hE0mul hE0ρ hE0z hE0τ
  let hv := AffineSpace.homOfVector (ψt ≫ (𝔸(ι; V.toScheme) ↘ V.toScheme))
    (fun l => if l = j₀ then N0.ι.appTop.hom τ else
      ψt.appTop.hom (AffineSpace.coord V.toScheme l))
  have hv1 : hv ≫ (𝔸(ι; V.toScheme) ↘ V.toScheme) = ψt ≫ (𝔸(ι; V.toScheme) ↘ V.toScheme) :=
    AffineSpace.homOfVector_over _ _
  refine ⟨N.toScheme, N.ι ≫ N0.ι, inferInstance, ⟨x0, hxN⟩, rfl, (N.ι ≫ hv) ≫ g, ?_, ?_, ?_⟩
  · haveI : Etale (N.ι ≫ hv) := hNet
    infer_instance
  · calc ((N.ι ≫ hv) ≫ g) ≫ π
        = N.ι ≫ (hv ≫ (𝔸(ι; V.toScheme) ↘ V.toScheme)) ≫ V.ι := by
          simp only [Category.assoc]; rw [hg]
      _ = N.ι ≫ (ψt ≫ g) ≫ π := by
          rw [hv1]; simp only [Category.assoc]; rw [hg]
      _ = (N.ι ≫ N0.ι) ≫ ψ ≫ π := by rw [hψt]; simp only [Category.assoc]
  · intro l
    have e1 : ((N.ι ≫ hv) ≫ g).appTop.hom (AffineSpace.coord S l) =
        N.ι.appTop.hom (hv.appTop.hom (AffineSpace.coord V.toScheme l)) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply]
      show N.ι.appTop.hom (hv.appTop.hom (g.appTop.hom _)) = _
      rw [AffineSpace.map_appTop_coord]
    rw [e1]
    have e2 : hv.appTop.hom (AffineSpace.coord V.toScheme l) =
        if l = j₀ then N0.ι.appTop.hom τ else ψt.appTop.hom (AffineSpace.coord V.toScheme l) :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    rw [e2]
    have e3 : (N.ι ≫ N0.ι).appTop.hom =
        N.ι.appTop.hom.comp N0.ι.appTop.hom := by
      rw [Scheme.Hom.comp_appTop]; rfl
    rw [e3]
    by_cases hl : l = j₀
    · simp only [hl, if_true]
      rfl
    · simp only [hl, if_false]
      rw [hcoord]
      rfl

end Transport

section Kill

set_option maxHeartbeats 800000 in
/-- **The coordinate derivations kill the pullbacks of the sections of `M₀`.** Let `c` be a
toroidal chart and `D` a derivation of `𝒪_U` relative to `B` with `D(χ^q) = 0` for all `q`. Then
the value at `x` of `D` on the pullback along `ψ` of every section of the model
`M₀ = V ×_{𝔸^r} 𝔸_Q` (over any open) vanishes. -/
private theorem eval_kill_pullback_chart {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (x : c.U)
    (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
    (hχ : ∀ q : c.Q, D.d (X := op ⊤) (chiSec c q) = 0)
    (W₀ : (pullback (uMorP sB c.V c.u) (aQP k c.θ)).Opens)
    (b : Γ(pullback (uMorP sB c.V c.u) (aQP k c.θ), W₀))
    (hx : x ∈ (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _)) ⁻¹ᵁ W₀) :
    c.U.evaluation _ x hx (D.d (X := op ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _)) ⁻¹ᵁ W₀))
      ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _)).app W₀ b)) = 0 := by
  classical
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
  have hk := hk_aux β φu PEmpty.{u+1} κ₀ κ hκ (c.V.ι ≫ sB) hφ
  let a : c.V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
    c.V.toScheme.toSpecΓ ≫ Spec.map φu
  let π₀ : 𝔸(ULift.{u} (Fin c.m); pullback a (Spec.map β)) ⟶ pullback a (Spec.map β) :=
    𝔸(ULift.{u} (Fin c.m); _) ↘ _
  let φ'' : c.U ⟶ 𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) :=
    AffineSpace.homOfVector (c.ψ ≫ π₀) (fun e => e.elim)
  have hφ''π : φ'' ≫ (𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) = c.ψ ≫ π₀ :=
    AffineSpace.homOfVector_over _ _
  have hE : φ'' ≫ prV β a PEmpty.{u+1} ≫ c.V.ι = c.φ ≫ f := by
    have h1 := c.pr_comp_ψ
    rw [← Category.assoc, ← Category.assoc, hφ''π]
    simpa only [Category.assoc] using h1
  have hV : ∀ (Y : c.V.toScheme.Opens) (r : Γ(c.V.toScheme, Y))
      (hx : x ∈ φ'' ⁻¹ᵁ (prV β a PEmpty.{u+1} ⁻¹ᵁ Y)),
      (prV β a PEmpty.{u+1}).app Y r ∈
        CentredVanishing.killAt φ'' D x (prV β a PEmpty.{u+1} ⁻¹ᵁ Y) hx := by
    intro Y r hx'
    have h : CentredVanishing.dd D (φ'' ⁻¹ᵁ (prV β a PEmpty.{u+1} ⁻¹ᵁ Y))
        (φ''.app (prV β a PEmpty.{u+1} ⁻¹ᵁ Y) ((prV β a PEmpty.{u+1}).app Y r)) = 0 :=
      kill_pullback φ'' (prV β a PEmpty.{u+1}) c.V.ι (c.φ ≫ f) hE D Y r
    show CentredVanishing.evD D x _ hx' (φ''.app _ ((prV β a PEmpty.{u+1}).app Y r)) = 0
    simp only [CentredVanishing.evD, h, map_zero]
  have hQ' : ∀ (g : AddMonoidAlgebra k c.Q) (hx : x ∈ φ'' ⁻¹ᵁ ⊤),
      (prQ β a PEmpty.{u+1}).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k c.Q))).inv g) ∈
        CentredVanishing.killAt φ'' D x ⊤ hx := by
    intro g hx'
    let ρ : AddMonoidAlgebra k c.Q →+*
        Γ(𝔸(PEmpty.{u+1}; pullback a (Spec.map β)), ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k c.Q))).inv ≫
        (prQ β a PEmpty.{u+1}).appTop).hom
    have hsub : Subring.closure (Set.range (AddMonoidAlgebra.of' k c.Q) ∪
        Set.range (algebraMap k (AddMonoidAlgebra k c.Q))) ≤
        (CentredVanishing.killAt φ'' D x ⊤ hx').comap ρ := by
      rw [Subring.closure_le]
      rintro g' (⟨q, rfl⟩ | ⟨c', rfl⟩)
      · have e1 : φ''.appTop.hom (ρ (AddMonoidAlgebra.of' k c.Q q)) = chiSec c q := by
          have h1 : φ'' ≫ prQ β a PEmpty.{u+1} = c.ψ ≫ π₀ ≫ pullback.snd a (Spec.map β) := by
            show φ'' ≫ (𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) ≫
              pullback.snd a (Spec.map β) = _
            rw [← Category.assoc, hφ''π, Category.assoc]
          have h2 := congrArg (fun m => m.appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k c.Q))).inv.hom
              (AddMonoidAlgebra.of' k c.Q q))) h1
          simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h2
          exact h2
        show CentredVanishing.evD D x _ hx' (φ''.app ⊤ (ρ (AddMonoidAlgebra.of' k c.Q q))) = 0
        have h3 : CentredVanishing.dd D (φ'' ⁻¹ᵁ ⊤) (φ''.app ⊤ (ρ (AddMonoidAlgebra.of' k c.Q q))) =
            0 := by
          have := hχ q
          rw [← e1] at this
          exact this
        simp only [CentredVanishing.evD, h3, map_zero]
      · have h1 : (prQ β a PEmpty.{u+1}).appTop ((Scheme.ΓSpecIso (CommRingCat.of
            (AddMonoidAlgebra k c.Q))).inv (κ c')) =
            (prV β a PEmpty.{u+1} ≫ c.V.ι ≫ sB).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c') := by
          rw [← hk]
          exact congrArg (prQ β a PEmpty.{u+1}).appTop
            (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality κ) c')
        have h1' : ρ (κ c') = (prV β a PEmpty.{u+1} ≫ c.V.ι ≫ sB).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c') := h1
        have e2 : φ''.appTop.hom ((prV β a PEmpty.{u+1} ≫ c.V.ι ≫ sB).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c')) =
            (c.φ ≫ f).appTop.hom (sB.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c')) := by
          have := congrArg (fun m => m.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c'))
            (show φ'' ≫ prV β a PEmpty.{u+1} ≫ c.V.ι ≫ sB = (c.φ ≫ f) ≫ sB by
              rw [← Category.assoc (prV β a PEmpty.{u+1}), ← Category.assoc φ'', hE])
          simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
          exact this
        have h2 : CentredVanishing.dd D (φ'' ⁻¹ᵁ ⊤) (φ''.app ⊤ ((prV β a PEmpty.{u+1} ≫ c.V.ι ≫ sB).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c'))) = 0 := by
          have := D.d_app (X := op ⊤) (sB.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c'))
          exact (congrArg (D.d (X := op ⊤)) e2).trans this
        show CentredVanishing.evD D x _ hx' (φ''.app ⊤ (ρ (κ c'))) = 0
        rw [h1']
        simp only [CentredVanishing.evD, h2, map_zero]
    rw [closure_of'_union_range k c.Q] at hsub
    exact hsub (Subring.mem_top g)
  have hz' : ∀ (i : PEmpty.{u+1}) (hx : x ∈ φ'' ⁻¹ᵁ ⊤),
      AffineSpace.coord (pullback a (Spec.map β)) i ∈ CentredVanishing.killAt φ'' D x ⊤ hx :=
    fun i => i.elim
  have hall := CentredVanishing.killAt_all D x β a PEmpty.{u+1} φ'' hV hQ' hz'
  suffices H : ∀ (q : c.U ⟶ pullback a (Spec.map β)),
      φ'' ≫ (𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) = q →
      ∀ (W₀ : (pullback a (Spec.map β)).Opens) (b : Γ(pullback a (Spec.map β), W₀))
        (hx : x ∈ q ⁻¹ᵁ W₀),
        c.U.evaluation _ x hx (D.d (X := op (q ⁻¹ᵁ W₀)) (q.app W₀ b)) = 0 from
    H _ hφ''π W₀ b hx
  intro q hq
  subst hq
  intro W₀ b hx
  have e1 : (φ'' ≫ (𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _)).app W₀ b =
      φ''.app ((𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) ⁻¹ᵁ W₀)
        ((𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _).app W₀ b) := by
    rw [Scheme.Hom.comp_app]
    rfl
  have hxW : x ∈ φ'' ⁻¹ᵁ ((𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) ⁻¹ᵁ W₀) := hx
  have hb : ((𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _).app W₀ b) ∈
      CentredVanishing.killAt φ'' D x ((𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) ⁻¹ᵁ W₀)
        hxW := (hall _ hxW) ▸ Subring.mem_top _
  rw [e1]
  exact hb

end Kill

section Chart

/-- The model `M₀ = V ×_{𝔸^r} 𝔸_Q` of a toroidal chart. -/
private noncomputable abbrev M0 {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) : Scheme.{u} :=
  pullback (uMorP sB c.V c.u) (aQP k c.θ)

/-- The projection `M = M₀ × 𝔸^m ⟶ M₀`. -/
private noncomputable abbrev prM {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) : modelP sB c.V c.u c.θ c.m ⟶ M0 c :=
  𝔸(ULift.{u} (Fin c.m); M0 c) ↘ M0 c

/-- Restricting a toroidal chart along an open immersion `σ` and replacing `ψ` by an étale map with
the same projection to `M₀` (after `σ`). -/
private noncomputable def replaceChart {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) {U' : Scheme.{u}} (σ : U' ⟶ c.U)
    [IsOpenImmersion σ]
    (ψ' : U' ⟶ modelP sB c.V c.u c.θ c.m) (hψet : Etale ψ')
    (hψ : ψ' ≫ prM c = σ ≫ c.ψ ≫ prM c)
    (x' : U') (hx' : (σ ≫ c.φ).base x' = w) : ToroidalChartOverBase sB DB f DW w :=
  haveI := c.etale_φ
  { c with
    U := U'
    φ := σ ≫ c.φ
    etale_φ := inferInstance
    mem_range := ⟨x', hx'⟩
    range_subset := by
      rintro _ ⟨z, rfl⟩
      exact c.range_subset ⟨σ.base z, rfl⟩
    ψ := ψ'
    etale_ψ := hψet
    pr_comp_ψ := by
      rw [← Category.assoc, hψ]
      simp only [Category.assoc]
      rw [c.pr_comp_ψ]
    comap_eq := by
      rw [Scheme.IdealSheafData.comap_comp, c.comap_eq, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
      congr 1
      rw [← Category.assoc ψ', hψ]
      simp only [Category.assoc] }

/-- The permutation of the coordinates of `𝔸^ι_S` is an automorphism over `S`. -/
private theorem exists_swap_iso {ι : Type u} [DecidableEq ι] (S : Scheme.{u}) (e : ι ≃ ι) :
    ∃ sw : 𝔸(ι; S) ⟶ 𝔸(ι; S), IsIso sw ∧ sw ≫ (𝔸(ι; S) ↘ S) = 𝔸(ι; S) ↘ S ∧
      ∀ l, sw.appTop.hom (AffineSpace.coord S l) = AffineSpace.coord S (e l) := by
  let sw : 𝔸(ι; S) ⟶ 𝔸(ι; S) :=
    AffineSpace.homOfVector (𝔸(ι; S) ↘ S) (fun l => AffineSpace.coord S (e l))
  have h1 : sw ≫ (𝔸(ι; S) ↘ S) = 𝔸(ι; S) ↘ S := AffineSpace.homOfVector_over _ _
  have h2 : ∀ l, sw.appTop.hom (AffineSpace.coord S l) = AffineSpace.coord S (e l) :=
    fun l => AffineSpace.homOfVector_appTop_coord _ _ _
  let sw' : 𝔸(ι; S) ⟶ 𝔸(ι; S) :=
    AffineSpace.homOfVector (𝔸(ι; S) ↘ S) (fun l => AffineSpace.coord S (e.symm l))
  have h1' : sw' ≫ (𝔸(ι; S) ↘ S) = 𝔸(ι; S) ↘ S := AffineSpace.homOfVector_over _ _
  have h2' : ∀ l, sw'.appTop.hom (AffineSpace.coord S l) = AffineSpace.coord S (e.symm l) :=
    fun l => AffineSpace.homOfVector_appTop_coord _ _ _
  refine ⟨sw, ⟨sw', ?_, ?_⟩, h1, h2⟩
  · refine AffineSpace.hom_ext (by rw [Category.assoc, h1', h1, Category.id_comp]) (fun l => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2', h2]
    simp
  · refine AffineSpace.hom_ext (by rw [Category.assoc, h1, h1', Category.id_comp]) (fun l => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, h2']
    simp

private theorem stalk_germ_comp {U'' U' W : Scheme.{u}} (σ : U'' ⟶ U') (g : U' ⟶ W) (x'' : U'')
    {w : W} (hx : g.base (σ.base x'') = w) (t : W.presheaf.stalk w) (τ : Γ(U', ⊤))
    (h : (g.stalkMap (σ.base x'')).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom t) =
      U'.presheaf.germ ⊤ (σ.base x'') trivial τ) :
    ((σ ≫ g).stalkMap x'').hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom t) =
      U''.presheaf.germ ⊤ x'' trivial (σ.appTop.hom τ) := by
  have e := congrArg (fun F => F.hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom t))
    (Scheme.Hom.stalkMap_comp σ g x'')
  exact e.trans ((congrArg (σ.stalkMap x'').hom h).trans
    (Scheme.Hom.germ_stalkMap_apply σ ⊤ x'' trivial τ))

private theorem stalk_mem_maximalIdeal_comp {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X) {w : Y}
    (hx : g.base x = w) (t : Y.presheaf.stalk w) (ht : t ∈ IsLocalRing.maximalIdeal _) :
    (g.stalkMap x).hom ((Y.presheaf.stalkCongr (.of_eq hx)).inv.hom t) ∈
      IsLocalRing.maximalIdeal _ := by
  haveI := JacobianAux.isLocalHom_rho g x hx
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ht ⊢
  intro hu
  exact ht (isUnit_of_map_unit
    ((g.stalkMap x).hom.comp (Y.presheaf.stalkCongr (.of_eq hx)).inv.hom) t hu)

set_option maxHeartbeats 1600000 in
/-- **A chart in which a given function is the first coordinate.** Let `c` be a toroidal chart,
`x ∈ U`, and `D` a derivation of `𝒪_U` relative to `B` with `D(χ^q) = 0` and
`D(z_l) = δ_{l j₀}`. If `D τ` does not vanish at `x`, there is a toroidal chart `c''`, an open
immersion `σ : c''.U ⟶ c.U` and `x''` over `x`, with `c''.φ = σ ≫ c.φ`, `1 ≤ c''.m`, and the first
coordinate of `c''` the pullback `σ^* τ`. -/
private theorem isRelativeParameters_of_chart {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (hx : c.φ.base x = w) (j₀ : Fin c.m)
    (τ : Γ(c.U, ⊤))
    (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
    (hχ : ∀ q : c.Q, D.d (X := op ⊤) (chiSec c q) = 0)
    (hz : ∀ l : Fin c.m, c.U.evaluation ⊤ x trivial
      (D.d (X := op ⊤) (c.ψ.appTop.hom (AffineSpace.coord _ ⟨l⟩))) = if l = j₀ then 1 else 0)
    (hτ : c.U.evaluation ⊤ x trivial (D.d (X := op ⊤) τ) ≠ 0)
    (t : W.presheaf.stalk w) (ht : t ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk w))
    (hgerm : (c.φ.stalkMap x).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom t) =
      c.U.presheaf.germ ⊤ x trivial τ) :
    IsRelativeParameters sB DB f DW ![t] := by
  classical
  haveI := c.etale_ψ
  have hpos : 0 < c.m := Fin.pos j₀
  obtain ⟨U'', σ, hσ, x'', hx'', ψ'', het, hover, hcoord⟩ :=
    exists_chart_of_derivation c.ψ x ⟨j₀⟩ τ D
      (fun W₀ b hx' => eval_kill_pullback_chart c x D hχ W₀ b hx')
      (fun l => by
        have := hz l.down
        simpa [ULift.ext_iff] using this)
      hτ
  haveI := het
  haveI := hσ
  let ι0 : ULift.{u} (Fin c.m) := ⟨⟨0, hpos⟩⟩
  obtain ⟨sw, hswiso, hsw1, hsw2⟩ := exists_swap_iso
    (pullback (uMorP sB c.V c.u) (aQP k c.θ)) (Equiv.swap ι0 ⟨j₀⟩)
  haveI := hswiso
  let ψ₃ : U'' ⟶ modelP sB c.V c.u c.θ c.m := ψ'' ≫ sw
  haveI : Etale ψ₃ := inferInstance
  have hψ₃ : ψ₃ ≫ prM c = σ ≫ c.ψ ≫ prM c := by
    show (ψ'' ≫ sw) ≫ prM c = _
    rw [Category.assoc, hsw1, hover]
  have hx''φ : (σ ≫ c.φ).base x'' = w := by
    show c.φ.base (σ.base x'') = w
    rw [hx'', hx]
  have hcoord0 : ψ₃.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hpos (0 : Fin 1)⟩) =
      σ.appTop.hom τ := by
    have hι0 : (⟨Fin.castLE hpos (0 : Fin 1)⟩ : ULift.{u} (Fin c.m)) = ι0 := rfl
    rw [hι0]
    have e1 : ψ₃.appTop.hom (AffineSpace.coord _ ι0) =
        ψ''.appTop.hom (sw.appTop.hom (AffineSpace.coord _ ι0)) := by
      show (ψ'' ≫ sw).appTop.hom _ = _
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    rw [e1, hsw2, Equiv.swap_apply_left, hcoord, if_pos rfl]
  subst hx''
  have hA : ((σ ≫ c.φ).stalkMap x'').hom
      ((W.presheaf.stalkCongr (.of_eq hx''φ)).inv.hom t) =
      U''.presheaf.germ ⊤ x'' trivial (σ.appTop.hom τ) :=
    stalk_germ_comp σ c.φ x'' hx t τ hgerm
  refine ⟨replaceChart c σ ψ₃ inferInstance hψ₃ x'' hx''φ, x'', hx''φ, hpos, fun i => ?_⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  refine ⟨?_, ?_⟩
  · show ((σ ≫ c.φ).stalkMap x'').hom ((W.presheaf.stalkCongr (.of_eq hx''φ)).inv.hom t) =
      U''.presheaf.germ ⊤ x'' trivial
        (ψ₃.appTop.hom (AffineSpace.coord _ ⟨Fin.castLE hpos (0 : Fin 1)⟩))
    rw [hcoord0]
    exact hA
  · show (Scheme.evaluation _ ⊤ (ψ₃.base x'') trivial
      (AffineSpace.coord _ ⟨Fin.castLE hpos (0 : Fin 1)⟩)) = 0
    rw [MMP.evaluation_eq_zero_iff_germ_mem ψ₃ x'', hcoord0, ← hA]
    exact stalk_mem_maximalIdeal_comp (σ ≫ c.φ) x'' hx''φ t ht

private theorem germ_unit_open_immersion {W : Scheme.{u}} (W₀ : W.Opens) {w : W} (hw : w ∈ W₀)
    (hwO : w ∈ W₀.ι ''ᵁ ⊤) (a : Γ(W₀.toScheme, ⊤)) :
    (W₀.ι.stalkMap ⟨w, hw⟩).hom (W.presheaf.germ (W₀.ι ''ᵁ ⊤) w hwO ((W₀.ι.appIso ⊤).inv a)) =
      W₀.toScheme.presheaf.germ ⊤ ⟨w, hw⟩ trivial a := by
  have h1 := Scheme.Hom.germ_stalkMap_apply W₀.ι (W₀.ι ''ᵁ ⊤) ⟨w, hw⟩ hwO
    ((W₀.ι.appIso ⊤).inv a)
  refine h1.trans ?_
  have h2 := congrArg (fun F => F.hom a) (Scheme.Hom.appIso_inv_app W₀.ι ⊤)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h2]
  exact TopCat.Presheaf.germ_res_apply W₀.toScheme.presheaf
    (U := W₀.ι ⁻¹ᵁ W₀.ι ''ᵁ ⊤) (V := ⊤) (eqToHom (by simp)) ⟨w, hw⟩ hwO a

private theorem stalkMap_inj_of_isOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (x : X) : Function.Injective (f.stalkMap x).hom :=
  haveI := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
  (ConcreteCategory.bijective_of_isIso (f.stalkMap x)).1

private theorem isUnit_of_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (a : Y.presheaf.stalk (f x))
    (h : IsUnit ((f.stalkMap x).hom a)) : IsUnit a :=
  (isUnit_map_iff (f.stalkMap x).hom a).1 h

private theorem eval_ne_zero_of_isUnit_germ {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X) {w : Y}
    (hx : g.base x = w) (O : Y.Opens) (hO : w ∈ O) (hxO : x ∈ g ⁻¹ᵁ O) (r : Γ(Y, O))
    (hr : IsUnit (Y.presheaf.germ O w hO r)) :
    X.evaluation (g ⁻¹ᵁ O) x hxO (g.app O r) ≠ 0 := by
  have h1 := JacobianAux.germ_app_eq_rho g x hx O hO hxO r
  have h2 : IsUnit (X.presheaf.germ (g ⁻¹ᵁ O) x hxO (g.app O r)) := by
    rw [h1]
    exact (hr.map (Y.presheaf.stalkCongr (.of_eq hx)).inv.hom).map (g.stalkMap x).hom
  rw [← Scheme.germ_residue X x hxO]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 h2

private theorem eval_lincomb_zero {X : Scheme.{u}} (U₁ : X.Opens) (x : X) (hx : x ∈ U₁)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (A : ι₁ → Γ(X, U₁)) (B : ι₂ → Γ(X, U₁))
    (P : ι₁ → Γ(X, U₁)) (Q : ι₂ → Γ(X, U₁))
    (hP : ∀ i, X.evaluation U₁ x hx (P i) = 0) (hQ : ∀ i, X.evaluation U₁ x hx (Q i) = 0) :
    X.evaluation U₁ x hx (∑ i, A i * P i + ∑ i, B i * Q i) = 0 := by
  rw [map_add, map_sum, map_sum]
  simp [map_mul, hP, hQ]

set_option maxHeartbeats 1600000 in
/-- **A coordinate derivation with non-vanishing derivative.** Let `c` be a toroidal chart whose
source is mapped into `W₀`, `x ∈ U` over `w` such that the derivations `δ_ℓ` take values in the
maximal ideal at `x` (`hcentred`), and `δ` a logarithmic derivation of `𝒪_{W₀}` with `δ(s)` a unit
at `w`. Then some coordinate derivation `∂/∂z_j` does not vanish at `x` on the pullback `τ` of
`s`. -/
private theorem exists_coord_derivation_ne_zero {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) (hx : c.φ.base x = w)
    (hcentred : ∀ (ℓ : (Algebra.GrothendieckAddGroup c.Q ⧸
        (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k)
      (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c),
      (∀ j : Fin c.m, D.d (X := op ⊤) (c.ψ.appTop.hom (AffineSpace.coord _ ⟨j⟩)) = 0) →
      (∀ q, D.d (X := op ⊤) (chiSec c q) =
        (c.φ ≫ f ≫ sB).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom
          (ℓ (QuotientAddGroup.mk (Algebra.GrothendieckAddGroup.of q)))) * chiSec c q) →
      ∀ (U₁ : c.U.Opens) (hx' : x ∈ U₁) (s : Γ(c.U, U₁)),
        c.U.evaluation U₁ x hx' (D.d (X := op U₁) s) = 0)
    (W₀ : W.Opens) (hW₀ : ∀ y : c.U, c.φ.base y ∈ W₀) (hw : w ∈ W₀)
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hδ : IsLogDerivation (DW.comap W₀.ι) δ) (s : Γ(W₀.toScheme, ⊤))
    (hs : IsUnit (W₀.toScheme.presheaf.germ ⊤ ⟨w, hw⟩ trivial (δ.d (X := op ⊤) s))) :
    ∃ (j : Fin c.m)
      (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
      (τ : Γ(c.U, ⊤)),
      (∀ q, D.d (X := op ⊤) (chiSec c q) = 0) ∧
      (∀ l : Fin c.m, c.U.evaluation ⊤ x trivial
        (D.d (X := op ⊤) (c.ψ.appTop.hom (AffineSpace.coord _ ⟨l⟩))) = if l = j then 1 else 0) ∧
      c.U.evaluation ⊤ x trivial (D.d (X := op ⊤) τ) ≠ 0 ∧
      ∀ t : W.presheaf.stalk w, (W₀.ι.stalkMap ⟨w, hw⟩).hom t =
          W₀.toScheme.presheaf.germ ⊤ ⟨w, hw⟩ trivial s →
        (c.φ.stalkMap x).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom t) =
          c.U.presheaf.germ ⊤ x trivial τ := by
  classical
  obtain ⟨_, _, dz, dℓ, h1, h2, h3, h4, hdz, hdℓ, hbasis⟩ :=
    ToroidalChartOverBase.exists_basis_pullback_logDerivations c
  haveI : Module.Finite k ((Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k) :=
    JacobianAux.finite_dual_chart c
  let bas := Module.Free.chooseBasis k ((Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k)
  obtain ⟨a, e, hae⟩ := (hbasis bas).1 W₀ δ hδ
  let O : W.Opens := W₀.ι ''ᵁ ⊤
  have hO : ∀ y : c.U, c.φ.base y ∈ O := fun y => ⟨⟨c.φ.base y, hW₀ y⟩, trivial, rfl⟩
  have hwO : w ∈ O := ⟨⟨w, hw⟩, trivial, rfl⟩
  have hxO : x ∈ c.φ ⁻¹ᵁ O := hO x
  let s' : Γ(W, O) := (W₀.ι.appIso ⊤).inv s
  have hae' := hae ⊤ s'
  have hs'inv : (W₀.ι.appIso ⊤).hom s' = s := Iso.inv_hom_id_apply _ _
  rw [hs'inv] at hae'
  -- the left side does not vanish at `x`
  have hLne : c.U.evaluation (c.φ ⁻¹ᵁ O) x hxO
      (c.φ.app O ((W₀.ι.appIso ⊤).inv (δ.d (X := op ⊤) s))) ≠ 0 := by
    refine eval_ne_zero_of_isUnit_germ c.φ x hx O hwO hxO _ ?_
    have h5 := germ_unit_open_immersion W₀ hw hwO (δ.d (X := op ⊤) s)
    refine isUnit_of_stalkMap W₀.ι ⟨w, hw⟩ _ ?_
    rw [h5]
    exact hs
  have hcent : ∀ i, c.U.evaluation (c.φ ⁻¹ᵁ O) x hxO
      ((dℓ (bas i)).d (X := op (c.φ ⁻¹ᵁ O)) (c.φ.app O s')) = 0 := fun i =>
    hcentred (bas i) (dℓ (bas i)) (h4 (bas i)) (fun q => h3 (bas i) q) (c.φ ⁻¹ᵁ O) hxO _
  have key : ∃ j : Fin c.m, c.U.evaluation (c.φ ⁻¹ᵁ O) x hxO
      ((dz j).d (X := op (c.φ ⁻¹ᵁ O)) (c.φ.app O s')) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    apply hLne
    rw [hae']
    exact eval_lincomb_zero (c.φ ⁻¹ᵁ O) x hxO _ _ _ _ hcon hcent
  obtain ⟨j, hj⟩ := key
  have hle : (⊤ : c.U.Opens) ≤ c.φ ⁻¹ᵁ O := fun y _ => hO y
  let τ : Γ(c.U, ⊤) := c.φ.appLE O ⊤ hle s'
  have hτ_eq : τ = c.U.presheaf.map (homOfLE hle).op (c.φ.app O s') := rfl
  refine ⟨j, dz j, τ, fun q => h2 j q, fun l => ?_, ?_, ?_⟩
  · rw [h1 j l]
    by_cases hjl : j = l
    · subst hjl; simp
    · have : ¬ l = j := fun h => hjl h.symm
      simp [hjl, this]
  · have h3 : (dz j).d (X := op ⊤) (c.U.presheaf.map (homOfLE hle).op (c.φ.app O s')) =
        c.U.presheaf.map (homOfLE hle).op ((dz j).d (X := op (c.φ ⁻¹ᵁ O)) (c.φ.app O s')) :=
      (dz j).d_map (homOfLE hle).op _
    have hx0 : x ∈ (⊤ : c.U.Opens) := trivial
    have h4 := CentredVanishing.eval_res x (c.φ ⁻¹ᵁ O) ⊤ hle hx0
      ((dz j).d (X := op (c.φ ⁻¹ᵁ O)) (c.φ.app O s'))
    rw [hτ_eq, h3]
    exact fun h0 => hj (h4.symm.trans h0)
  · intro t ht
    have h5 := germ_unit_open_immersion W₀ hw hwO s
    have htt : t = W.presheaf.germ O w hwO s' :=
      stalkMap_inj_of_isOpenImmersion W₀.ι ⟨w, hw⟩ (ht.trans h5.symm)
    rw [htt, ← JacobianAux.germ_app_eq_rho c.φ x hx O hwO hxO s']
    exact (TopCat.Presheaf.germ_res_apply c.U.presheaf (homOfLE hle) x trivial
      (c.φ.app O s')).symm

private theorem germ_stalkMap_appLE {X Y : Scheme.{u}} (j : X ⟶ Y) (x : X) (V : Y.Opens)
    (hxV : j.base x ∈ V) (le : (⊤ : X.Opens) ≤ j ⁻¹ᵁ V) (a : Γ(Y, V)) :
    (j.stalkMap x).hom (Y.presheaf.germ V (j.base x) hxV a) =
      X.presheaf.germ ⊤ x trivial (j.appLE V ⊤ le a) := by
  have h1 := Scheme.Hom.germ_stalkMap_apply j V x hxV a
  refine h1.trans ?_
  exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE le) x trivial (j.app V a)).symm

private theorem germ_unit_open_immersion' {W : Scheme.{u}} (W₀ : W.Opens) {w : W} (hw : w ∈ W₀)
    (V : W₀.toScheme.Opens) (hwV : w ∈ W₀.ι ''ᵁ V) (hV : (⟨w, hw⟩ : W₀.toScheme) ∈ V)
    (b : Γ(W₀.toScheme, V)) :
    (W₀.ι.stalkMap ⟨w, hw⟩).hom (W.presheaf.germ (W₀.ι ''ᵁ V) w hwV ((W₀.ι.appIso V).inv b)) =
      W₀.toScheme.presheaf.germ V ⟨w, hw⟩ hV b := by
  have h1 := Scheme.Hom.germ_stalkMap_apply W₀.ι (W₀.ι ''ᵁ V) ⟨w, hw⟩ hwV
    ((W₀.ι.appIso V).inv b)
  refine h1.trans ?_
  have h2 := congrArg (fun F => F.hom b) (Scheme.Hom.appIso_inv_app W₀.ι V)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h2]
  exact TopCat.Presheaf.germ_res_apply W₀.toScheme.presheaf
    (U := W₀.ι ⁻¹ᵁ W₀.ι ''ᵁ V) (V := V) (eqToHom (by simp)) ⟨w, hw⟩ hwV b

/-- Restricting a logarithmic derivation to the open `W₀.ι '' V`. -/
private theorem exists_restricted {B W : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData}
    (W₀ : W.Opens) {w : W} (hw : w ∈ W₀)
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hδ : IsLogDerivation (DW.comap W₀.ι) δ) (V : W₀.toScheme.Opens)
    (hwV : w ∈ W₀.ι ''ᵁ V) (σ : Γ(W, W₀.ι ''ᵁ V)) (t : W.presheaf.stalk w)
    (ht : W.presheaf.germ (W₀.ι ''ᵁ V) w hwV σ = t)
    (hu : IsUnit (W.presheaf.germ (W₀.ι ''ᵁ V) w hwV
      ((W₀.ι.appIso V).inv (δ.d (X := op V) ((W₀.ι.appIso V).hom σ))))) :
    ∃ (W₁ : W.Opens) (hw₁ : w ∈ W₁)
      (δ' : (PresheafOfModulesOfCommRing.unit W₁.toScheme.presheaf).Derivation (W₁.ι ≫ f).c)
      (_ : IsLogDerivation (DW.comap W₁.ι) δ') (s' : Γ(W₁.toScheme, ⊤)),
      (W₁.ι.stalkMap ⟨w, hw₁⟩).hom t = W₁.toScheme.presheaf.germ ⊤ ⟨w, hw₁⟩ trivial s' ∧
        IsUnit (W₁.toScheme.presheaf.germ ⊤ ⟨w, hw₁⟩ trivial (δ'.d (X := op ⊤) s')) := by
  classical
  let W₁ : W.Opens := W₀.ι ''ᵁ V
  have hle : W₁ ≤ W₀ := W₀.ι_image_le V
  let j : W₁.toScheme ⟶ W₀.toScheme := W.homOfLE hle
  have hj : j ≫ W₀.ι = W₁.ι := Scheme.homOfLE_ι W hle
  haveI : Etale j := inferInstance
  obtain ⟨δ'', hδ''1, -⟩ := Etale.existsUnique_derivation_extension j (W₀.ι ≫ f) δ
  obtain ⟨δ', hδ'⟩ := ChartMain.exists_cast
    (show j ≫ W₀.ι ≫ f = W₁.ι ≫ f by rw [← Category.assoc, hj]) δ''
  have hcomap : (DW.comap W₀.ι).comap j = DW.comap W₁.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hj]
  have hlog'' := Etale.derivation_d_mem_ideal_comap j (W₀.ι ≫ f) δ (DW.comap W₀.ι) hδ δ'' hδ''1
  have hlog : IsLogDerivation (DW.comap W₁.ι) δ' := by
    intro V' a ha
    rw [← hcomap] at ha ⊢
    rw [hδ']
    exact hlog'' V' a ha
  have hjV : ∀ y : W₁.toScheme, j.base y ∈ V := by
    intro y
    obtain ⟨z, hz, hzy⟩ := y.2
    have e : j.base y = z := Subtype.ext ((Scheme.homOfLE_apply hle y).trans hzy.symm)
    rw [e]
    exact hz
  have le : (⊤ : W₁.toScheme.Opens) ≤ j ⁻¹ᵁ V := fun y _ => hjV y
  have le₁ : (⊤ : W₁.toScheme.Opens) ≤ W₁.ι ⁻¹ᵁ W₁ := fun y _ => y.2
  have hw₁ : w ∈ W₁ := hwV
  let a : Γ(W₀.toScheme, V) := (W₀.ι.appIso V).hom σ
  have e₁ : V ≤ W₀.ι ⁻¹ᵁ W₁ := (W₀.ι.preimage_image_eq V).ge
  have hs'eq : W₁.ι.appLE W₁ ⊤ le₁ σ = j.appLE V ⊤ le a := by
    have key : ∀ (g : W₁.toScheme ⟶ W) (hg : j ≫ W₀.ι = g)
        (e : (⊤ : W₁.toScheme.Opens) ≤ g ⁻¹ᵁ W₁), g.appLE W₁ ⊤ e σ = j.appLE V ⊤ le a := by
      intro g hg e
      subst hg
      have h1 := Scheme.Hom.appLE_comp_appLE j W₀.ι W₁ V ⊤ e₁ le
      have h2 := congrArg (fun F => F.hom σ) h1
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
      have h3 : (W₀.ι.appIso V).hom = W₀.ι.appLE W₁ V e₁ := Scheme.Hom.appIso_hom' _ _
      show _ = j.appLE V ⊤ le ((W₀.ι.appIso V).hom σ)
      rw [h3]
      exact h2.symm
    exact key W₁.ι hj le₁
  have hδs : δ'.d (X := op ⊤) (j.appLE V ⊤ le a) = j.appLE V ⊤ le (δ.d (X := op V) a) := by
    have h3 := δ'.d_map (homOfLE le).op (j.app V a)
    refine h3.trans ?_
    rw [hδ' _ _, hδ''1 V a]
    rfl
  refine ⟨W₁, hw₁, δ', hlog, W₁.ι.appLE W₁ ⊤ le₁ σ, ?_, ?_⟩
  · rw [← ht]
    exact germ_stalkMap_appLE W₁.ι ⟨w, hw₁⟩ W₁ hw₁ le₁ σ
  · rw [hs'eq, hδs]
    have hV : (⟨w, hle hw₁⟩ : W₀.toScheme) ∈ V := by
      obtain ⟨z, hz, hzy⟩ := hwV
      have : z = ⟨w, hle hw₁⟩ := Subtype.ext hzy
      rw [← this]
      exact hz
    have h5 := germ_unit_open_immersion' W₀ (hle hw₁) V hwV hV (δ.d (X := op V) a)
    have hu0 : IsUnit (W₀.toScheme.presheaf.germ V ⟨w, hle hw₁⟩ hV (δ.d (X := op V) a)) := by
      rw [← h5]
      exact hu.map (W₀.ι.stalkMap ⟨w, hle hw₁⟩).hom
    have ej : j.base ⟨w, hw₁⟩ = ⟨w, hle hw₁⟩ := Subtype.ext (Scheme.homOfLE_apply hle ⟨w, hw₁⟩)
    have hu' : ∀ (p : W₀.toScheme) (hp : p ∈ V), p = ⟨w, hle hw₁⟩ →
        IsUnit (W₀.toScheme.presheaf.germ V p hp (δ.d (X := op V) a)) := by
      intro p hp hpe
      subst hpe
      exact hu0
    have h6 := germ_stalkMap_appLE j ⟨w, hw₁⟩ V (hjV ⟨w, hw₁⟩) le (δ.d (X := op V) a)
    rw [← h6]
    exact (hu' _ _ ej).map (j.stalkMap ⟨w, hw₁⟩).hom

private theorem Dx_germ_one {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (x : X)
    (Dx : X.presheaf.stalk x → X.presheaf.stalk x)
    (hDx : ∀ (U : X.Opens) (hx : x ∈ U) (s : Γ(X, U)),
      Dx (X.presheaf.germ U x hx s) = X.presheaf.germ U x hx (JacobianAux.dAt D U s))
    (z : Γ(X, ⊤)) (hz : JacobianAux.dAt D ⊤ z = 1) :
    Dx (X.presheaf.germ ⊤ x trivial z) = 1 := by
  rw [hDx ⊤ trivial z, hz, map_one]

private theorem exists_unit_summand {R : Type*} [CommRing R] [IsLocalRing R] {n : ℕ} (a y : Fin n → R)
    (h : ∑ s, a s * y s = 1) : ∃ s, IsUnit (y s) := by
  by_contra hcon
  simp only [not_exists] at hcon
  have hm : ∑ s, a s * y s ∈ IsLocalRing.maximalIdeal R :=
    Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _
      ((IsLocalRing.mem_maximalIdeal _).2 (hcon s))
  rw [h] at hm
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hm)

set_option maxHeartbeats 1600000 in
/-- **Relative parameters give a unit derivative.** -/
private theorem exists_of_isRelativeParameters {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {w : W} {t : W.presheaf.stalk w} (hrel : IsRelativeParameters sB DB f DW ![t]) :
    ∃ (W₁ : W.Opens) (hw₁ : w ∈ W₁)
      (δ' : (PresheafOfModulesOfCommRing.unit W₁.toScheme.presheaf).Derivation (W₁.ι ≫ f).c)
      (_ : IsLogDerivation (DW.comap W₁.ι) δ') (s' : Γ(W₁.toScheme, ⊤)),
      (W₁.ι.stalkMap ⟨w, hw₁⟩).hom t = W₁.toScheme.presheaf.germ ⊤ ⟨w, hw₁⟩ trivial s' ∧
        IsUnit (W₁.toScheme.presheaf.germ ⊤ ⟨w, hw₁⟩ trivial (δ'.d (X := op ⊤) s')) := by
  classical
  obtain ⟨c, x, hx, hn, h⟩ := hrel
  obtain ⟨h0, -⟩ := h 0
  clear h
  obtain ⟨-, -, dz, -, h1, -, -, -, hdz, -, -⟩ :=
    ToroidalChartOverBase.exists_basis_pullback_logDerivations c
  let j₀ : Fin c.m := Fin.castLE hn 0
  obtain ⟨Dx, hDx, -, -⟩ := JacobianAux.exists_stalkD (dz j₀) x
  obtain ⟨W₀, hw, n, δ, hδ, a, hrow⟩ :=
    JacobianAux.exists_row_data c.φ x hx (dz j₀) Dx hDx (hdz j₀ x)
  obtain ⟨V, hwV, σ, hσ⟩ := JacobianAux.exists_rep_in W₀ hw t
  have hrow' := hrow V hwV σ
  have hL : Dx ((c.φ.stalkMap x).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom
      (W.presheaf.germ _ w hwV σ))) = 1 := by
    rw [hσ]
    have h0' : (c.φ.stalkMap x).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom t) =
        c.U.presheaf.germ ⊤ x trivial (c.ψ.appTop.hom (AffineSpace.coord _ ⟨j₀⟩)) := h0
    rw [h0']
    refine Dx_germ_one (dz j₀) x Dx hDx _ ?_
    have h5 := h1 j₀ j₀
    show (dz j₀).d (X := op ⊤) _ = (1 : Γ(c.U, ⊤))
    rw [h5, if_pos rfl]
  rw [hL] at hrow'
  obtain ⟨s, hs⟩ := exists_unit_summand a _ hrow'.symm
  haveI := JacobianAux.isLocalHom_rho c.φ x hx
  have hu := isUnit_of_map_unit
    ((c.φ.stalkMap x).hom.comp (W.presheaf.stalkCongr (.of_eq hx)).inv.hom) _ hs
  exact exists_restricted W₀ hw (δ s) (hδ s) V hwV σ t hσ hu

set_option maxHeartbeats 1600000 in
/-- **A unit derivative gives relative parameters.** -/
private theorem isRelativeParameters_of_exists {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {w : W} {t : W.presheaf.stalk w}
    (ht : t ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk w))
    (W₀ : W.Opens) (hw : w ∈ W₀)
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hδ : IsLogDerivation (DW.comap W₀.ι) δ) (s : Γ(W₀.toScheme, ⊤))
    (hs1 : (W₀.ι.stalkMap ⟨w, hw⟩).hom t = W₀.toScheme.presheaf.germ ⊤ ⟨w, hw⟩ trivial s)
    (hs2 : IsUnit (W₀.toScheme.presheaf.germ ⊤ ⟨w, hw⟩ trivial (δ.d (X := op ⊤) s))) :
    IsRelativeParameters sB DB f DW ![t] := by
  classical
  obtain ⟨c₀⟩ := hW.nonempty_toroidalChartOverBase w
  obtain ⟨x₀, hx₀⟩ := c₀.mem_range
  haveI := c₀.etale_ψ
  let U₁ : c₀.U.Opens := c₀.φ ⁻¹ᵁ W₀
  have hxU₁ : x₀ ∈ U₁ := by
    show c₀.φ.base x₀ ∈ W₀
    rw [hx₀]
    exact hw
  have hψ₁ : (U₁.ι ≫ c₀.ψ) ≫ prM c₀ = U₁.ι ≫ c₀.ψ ≫ prM c₀ := Category.assoc _ _ _
  have hx₁ : (U₁.ι ≫ c₀.φ).base ⟨x₀, hxU₁⟩ = w := hx₀
  let c₁ := replaceChart c₀ U₁.ι (U₁.ι ≫ c₀.ψ) inferInstance hψ₁ ⟨x₀, hxU₁⟩ hx₁
  obtain ⟨c', x', γ, hγ, hm, hφ', hγx, hφ'x, hz, hq, hcentred⟩ :=
    ToroidalChartOverBase.exists_centred_chart c₁ ⟨x₀, hxU₁⟩ hx₁
  have hW₀' : ∀ y : c'.U, c'.φ.base y ∈ W₀ := fun y => by
    rw [hφ']
    exact (γ.base y).2
  obtain ⟨j, D, τ, hχ, hz', hτ, hgerm⟩ := exists_coord_derivation_ne_zero c' x' hφ'x
    (fun ℓ D h1 h2 => hcentred ℓ D h1 h2) W₀ hW₀' hw δ hδ s hs2
  exact isRelativeParameters_of_chart c' x' hφ'x j τ D hχ hz' hτ t ht (hgerm t hs1)

end Chart

end ParamCrit

/-- **Criterion for a relative parameter.** Let `(W, DW, f)` be a log smooth `B`-scheme over a
field of characteristic zero, `w ∈ W` and `t ∈ 𝔪_{W,w}`. Then `t` is a relative parameter at `w`
if and only if there are an open neighbourhood `W₀` of `w`, a logarithmic derivation `δ` of
`𝒪_{W₀}` relative to `B` and a section `s ∈ 𝒪_W(W₀)` with germ `t` at `w`, such that the germ of
`δ(s)` at `w` is a unit. -/
@[mmp "lem_tzn1_parameter_criterion"]
public theorem IsLogSmoothOver.isRelativeParameters_iff_exists_isUnit {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {w : W}
    {t : W.presheaf.stalk w} (ht : t ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk w)) :
    IsRelativeParameters sB DB f DW ![t] ↔
      ∃ (W₀ : W.Opens) (hw : w ∈ W₀)
        (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
        (_ : IsLogDerivation (DW.comap W₀.ι) δ) (s : Γ(W₀.toScheme, ⊤)),
        (W₀.ι.stalkMap ⟨w, hw⟩).hom t = W₀.toScheme.presheaf.germ ⊤ ⟨w, hw⟩ trivial s ∧
          IsUnit (W₀.toScheme.presheaf.germ ⊤ ⟨w, hw⟩ trivial (δ.d (X := op ⊤) s)) := by
  constructor
  · intro hrel
    exact ParamCrit.exists_of_isRelativeParameters hrel
  · rintro ⟨W₀, hw, δ, hδ, s, hs1, hs2⟩
    exact ParamCrit.isRelativeParameters_of_exists hW ht W₀ hw δ hδ s hs1 hs2

end MMP
