module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.AlgebraicGeometry.Toroidal.RelativeParameters
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.Chart.Centred
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartFunctoriality
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.ChartExtAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.ParametersAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.LocalDesingularization.CoordinatesIndependentAux
import all MMP.AlgebraicGeometry.Toroidal.RelativeParameters

/-!
# A Jacobian criterion for relative parameters

Let `(W, D_W, f)` be a log smooth scheme over `(B, D_B)` (`IsLogSmoothOver`), `w ∈ W`, and
`t_1, …, t_n` functions near `w` vanishing at `w`. If there are logarithmic derivations
`δ_1, …, δ_n` of `𝒪_W` relative to `B` near `w` (`IsLogDerivation`) such that the determinant
`det (δ_i(t_j))` does not vanish at `w`, then `t_1, …, t_n` are relative parameters at `w`
(`IsRelativeParameters`).

The proof passes to a centred toroidal chart at `w`, in which the logarithmic derivations are
spanned by the `∂/∂z_l` and by derivations `δ_ℓ` whose values all vanish at the image of `w`. The
Jacobian matrix `(∂t_j/∂z_l)` then has rank `n` at that point, and replacing `n` of the
coordinates `z_l` by the `t_j` gives a new étale chart by a Jacobian criterion for étaleness.

## Main results

* `IsRelativeParameters.of_det_derivation_ne_zero`: functions vanishing at `w` whose logarithmic
  Jacobian determinant does not vanish at `w` are relative parameters at `w`.

## Implementation notes

* Germs at `w` of finitely many functions and logarithmic derivations are represented on one
  common open neighbourhood `W₀` of `w`. The functions are sections `t j ∈ Γ(W, W₀)`, and the
  germs `t_j ∈ 𝔪_{W,w}` are their germs at `w`; that they lie in the maximal ideal is the
  vanishing of their values in the residue field `κ(w)`.
* A logarithmic derivation over `W₀` is, as in `IsLogDerivation`, a derivation of the structure
  presheaf of the open subscheme `W₀` relative to `W₀ ↪ W ⟶ B` mapping the restricted boundary
  ideal `D_W ∩ W₀` into itself. It is applied to `t j` through the identification
  `Γ(W₀, ⊤) ≅ Γ(W, W₀)` (`AlgebraicGeometry.Scheme.Opens.topIso`).
* The base field `k` is an arbitrary field of characteristic zero rather than `ℂ`. Characteristic
  zero is used in the construction of centred charts (finite étale isogenies of tori). No
  hypothesis that `(B, D_B)` is an SNC base is needed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KaehlerDifferential

universe u

namespace MMP

/-! ### Jacobian criterion for étaleness -/

private theorem formallyEtale_of_bijective_mapBaseChange
    {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
    [Algebra R B] [IsScalarTower R A B] [Algebra.FormallySmooth R B]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R A B)) :
    Algebra.FormallyEtale A B := by
  have hsurj := h.2
  have hinj := h.1
  have hΩ : Subsingleton Ω[B⁄A] := by
    refine ⟨fun a b => ?_⟩
    have : ∀ a : Ω[B⁄A], a = 0 := by
      intro a
      obtain ⟨a', rfl⟩ := KaehlerDifferential.map_surjective R A B a
      obtain ⟨p, rfl⟩ := hsurj a'
      exact (KaehlerDifferential.exact_mapBaseChange_map R A B _).2 ⟨p, rfl⟩
    rw [this a, this b]
  have hH : Subsingleton (Algebra.H1Cotangent A B) := by
    haveI : Subsingleton (Algebra.H1Cotangent R B) :=
      ((Algebra.formallySmooth_iff R B).1 inferInstance).2
    refine ⟨fun a b => ?_⟩
    have key : ∀ y : Algebra.H1Cotangent A B, y = 0 := by
      intro y
      have h0 : Algebra.H1Cotangent.δ R A B y = 0 := by
        apply hinj
        have := (Algebra.H1Cotangent.exact_δ_mapBaseChange R A B
          (Algebra.H1Cotangent.δ R A B y)).2 ⟨y, rfl⟩
        simpa using this
      obtain ⟨z, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ R A B y).1 h0
      rw [Subsingleton.elim z 0]; simp
    rw [key a, key b]
  exact (Algebra.formallyEtale_iff A B).2 ⟨hΩ, hH⟩

/-- **Jacobian criterion.** Let `ζ : R₀[X_ι] → B` be formally étale, `D_l` derivations of `B` over
`R₀` dual to the coordinates `ζ X_k`, and `ζ'` another `R₀`-algebra map. If the matrix
`(D_l (ζ' X_i))` is invertible, then `ζ'` is formally étale. -/
private theorem formallyEtale_of_derivation_matrix {R0 B : Type*} [CommRing R0] [CommRing B]
    [Algebra R0 B] {ι : Type*} [Fintype ι] [DecidableEq ι] [Algebra.FormallySmooth R0 B]
    (ζ ζ' : MvPolynomial ι R0 →ₐ[R0] B) (hζ : ζ.toRingHom.FormallyEtale)
    (D : ι → Derivation R0 B B)
    (hD : ∀ l k, D l (ζ (MvPolynomial.X k)) = if l = k then 1 else 0)
    (hC : IsUnit (Matrix.of fun i l => D l (ζ' (MvPolynomial.X i))).det) :
    ζ'.toRingHom.FormallyEtale := by
  classical
  letI : Algebra (MvPolynomial ι R0) B := ζ.toRingHom.toAlgebra
  haveI : IsScalarTower R0 (MvPolynomial ι R0) B :=
    IsScalarTower.of_algebraMap_eq fun r => (ζ.commutes r).symm
  haveI : Algebra.FormallyEtale (MvPolynomial ι R0) B := hζ
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale R0 (MvPolynomial ι R0) B
  let bζ : Module.Basis ι B Ω[B⁄R0] := hbc.basis (mvPolynomialBasis R0 ι)
  have hbζ : ∀ k, bζ k = KaehlerDifferential.D R0 B (ζ (MvPolynomial.X k)) := by
    intro k
    rw [IsBaseChange.basis_apply, mvPolynomialBasis_apply, KaehlerDifferential.map_D]
    rfl
  have hrepr : ∀ (ω : Ω[B⁄R0]) (l : ι), bζ.repr ω l = (D l).liftKaehlerDifferential ω := by
    intro ω l
    conv_rhs => rw [← bζ.sum_repr ω]
    rw [map_sum]
    simp only [map_smul, hbζ, Derivation.liftKaehlerDifferential_comp_D, hD, smul_eq_mul]
    simp
  let w : ι → Ω[B⁄R0] := fun i => KaehlerDifferential.D R0 B (ζ' (MvPolynomial.X i))
  have hw : IsUnit (bζ.det w) := by
    rw [Module.Basis.det_apply]
    have : bζ.toMatrix w = (Matrix.of fun i l => D l (ζ' (MvPolynomial.X i))).transpose := by
      ext i j
      rw [Module.Basis.toMatrix_apply, hrepr]
      simp [w, Derivation.liftKaehlerDifferential_comp_D]
    rw [this, Matrix.det_transpose]
    exact hC
  obtain ⟨hli, hspan⟩ := (bζ.is_basis_iff_det).2 hw
  let bw : Module.Basis ι B Ω[B⁄R0] := Module.Basis.mk hli hspan.ge
  letI : Algebra (MvPolynomial ι R0) B := ζ'.toRingHom.toAlgebra
  haveI : IsScalarTower R0 (MvPolynomial ι R0) B :=
    IsScalarTower.of_algebraMap_eq fun r => (ζ'.commutes r).symm
  show Algebra.FormallyEtale (MvPolynomial ι R0) B
  refine formallyEtale_of_bijective_mapBaseChange (R := R0) ?_
  let bdom := (mvPolynomialBasis R0 ι).baseChange B
  have key : KaehlerDifferential.mapBaseChange R0 (MvPolynomial ι R0) B =
      (bdom.equiv bw (Equiv.refl ι) : _ →ₗ[B] _) := by
    apply bdom.ext
    intro i
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.mk_apply]
    simp only [bdom, Module.Basis.baseChange_apply, mapBaseChange_tmul, one_smul,
      KaehlerDifferential.map_D, mvPolynomialBasis_apply, w]
    rfl
  rw [key]
  exact (bdom.equiv bw (Equiv.refl ι)).bijective

/-- The component of a derivation of `𝒪_X` at an open `U`, as an additive endomorphism of
`Γ(X, U)`. -/
private def dd {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (U : X.Opens) :
    Γ(X, U) →+ Γ(X, U) := D.d (X := op U)

private theorem dd_mul {X S : Scheme.{u}} {g : X ⟶ S}
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (U : X.Opens)
    (a b : Γ(X, U)) : dd D U (a * b) = a * dd D U b + b * dd D U a :=
  D.d_mul (X := op U) a b

/-- **Jacobian criterion for étaleness over an affine base.** Let `ψ : X ⟶ 𝔸^ι_T` be étale with
`X`, `T` affine, `D_l` derivations of `𝒪_X` killing the pullbacks of `Γ(T, ⊤)` and dual to the
coordinates `ψ^* z_k`, and `z'` new coordinates. If the matrix `(D_l z'_i)` has determinant not
vanishing at `x`, then the map with coordinates `z'` over `T` is étale near `x`. -/
private theorem exists_etale_of_derivation_matrix {S' T X : Scheme.{u}} [IsAffine T] [IsAffine X]
    {ι : Type u} [Fintype ι] [DecidableEq ι]
    (ψ : X ⟶ 𝔸(ι; T)) [Etale ψ] (g' : X ⟶ S')
    (D : ι → (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g'.c)
    (hkill : ∀ l (r : Γ(T, ⊤)),
      dd (D l) ⊤ ((ψ ≫ (𝔸(ι; T) ↘ T)).appTop r) = 0)
    (hD : ∀ l k, dd (D l) ⊤ (ψ.appTop (AffineSpace.coord T k)) =
      if l = k then (1 : Γ(X, ⊤)) else 0)
    (z' : ι → Γ(X, ⊤)) (x : X)
    (hx : x ∈ X.basicOpen (Matrix.of fun i l => dd (D l) ⊤ (z' i)).det) :
    ∃ N : X.Opens, x ∈ N ∧
      Etale (N.ι ≫ AffineSpace.homOfVector (ψ ≫ (𝔸(ι; T) ↘ T)) z') := by
  classical
  obtain ⟨E, hEX, hEC⟩ :=
    Helpers_lem_tzn1_al_local_desingularization_parameters.exists_ringEquiv_coord' (ι := ι) T
  set π : 𝔸(ι; T) ⟶ T := 𝔸(ι; T) ↘ T with hπ
  set ψ' : X ⟶ 𝔸(ι; T) := AffineSpace.homOfVector (ψ ≫ π) z' with hψ'
  have hψ'π : ψ' ≫ π = ψ ≫ π := AffineSpace.homOfVector_over _ _
  have hψ'c : ∀ j, ψ'.appTop (AffineSpace.coord T j) = z' j := fun j =>
    AffineSpace.homOfVector_appTop_coord _ _ _
  set r : Γ(X, ⊤) := (Matrix.of fun i l => dd (D l) ⊤ (z' i)).det with hr
  set N : X.Opens := X.basicOpen r with hN
  have hNaff : IsAffineOpen N := (isAffineOpen_top X).basicOpen r
  haveI : IsAffine N := hNaff
  refine ⟨N, hx, ?_⟩
  obtain ⟨R, hR⟩ : ∃ R : ι → (PresheafOfModulesOfCommRing.unit N.toScheme.presheaf).Derivation
      (N.ι ≫ g').c, ∀ l (Y : X.Opens) (a : Γ(X, Y)),
        (R l).d (X := op (N.ι ⁻¹ᵁ Y)) (N.ι.app Y a) = N.ι.app Y ((D l).d (X := op Y) a) := by
    choose R hR using fun l => (Etale.existsUnique_derivation_extension N.ι g' (D l)).exists
    exact ⟨R, hR⟩
  -- the ring `B = Γ(N, ⊤)` over `R0 = Γ(T, ⊤)`
  let ψN : N.toScheme ⟶ 𝔸(ι; T) := N.ι ≫ ψ
  let ψN' : N.toScheme ⟶ 𝔸(ι; T) := N.ι ≫ ψ'
  haveI : Etale ψN := inferInstance
  let ρ : Γ(T, ⊤) →+* Γ(N.toScheme, ⊤) := (N.ι ≫ ψ ≫ π).appTop.hom
  letI : Algebra Γ(T, ⊤) Γ(N.toScheme, ⊤) := ρ.toAlgebra
  have hρ : ∀ a : Γ(T, ⊤), ρ a = N.ι.appTop ((ψ ≫ π).appTop a) := fun a => rfl
  have hDρ : ∀ l (a : Γ(T, ⊤)), dd (R l) ⊤ (ρ a) = 0 := by
    intro l a
    have := hR l ⊤ ((ψ ≫ π).appTop a)
    rw [hρ]
    show (R l).d (X := op (N.ι ⁻¹ᵁ ⊤)) (N.ι.app ⊤ ((ψ ≫ π).appTop a)) = 0
    rw [this]
    have h0 := hkill l a
    change (D l).d (X := op ⊤) ((ψ ≫ π).appTop a) = 0 at h0
    rw [h0]
    exact map_zero _
  let D' : ι → Derivation Γ(T, ⊤) Γ(N.toScheme, ⊤) Γ(N.toScheme, ⊤) := fun l =>
    Derivation.mk' (R := Γ(T, ⊤)) (A := Γ(N.toScheme, ⊤)) (M := Γ(N.toScheme, ⊤))
      { toFun := fun b => dd (R l) ⊤ b
        map_add' := fun a b => map_add _ a b
        map_smul' := fun c b => by
          show dd (R l) ⊤ (ρ c * b) = ρ c * dd (R l) ⊤ b
          rw [dd_mul, hDρ, mul_zero, add_zero] }
      (fun a b => dd_mul (R l) ⊤ a b)
  have hD'apply : ∀ l b, D' l b = dd (R l) ⊤ b := fun l b => rfl
  -- values of the derivations on pullbacks of global sections
  have hRtop : ∀ l (a : Γ(X, ⊤)), dd (R l) ⊤ (N.ι.appTop a) = N.ι.appTop (dd (D l) ⊤ a) :=
    fun l a => hR l ⊤ a
  -- the algebra homomorphisms
  let ζ0 : MvPolynomial ι Γ(T, ⊤) →+* Γ(N.toScheme, ⊤) :=
    ψN.appTop.hom.comp (E : MvPolynomial ι Γ(T, ⊤) →+* _)
  let ζ0' : MvPolynomial ι Γ(T, ⊤) →+* Γ(N.toScheme, ⊤) :=
    ψN'.appTop.hom.comp (E : MvPolynomial ι Γ(T, ⊤) →+* _)
  have hζC : ∀ a : Γ(T, ⊤), ζ0 (MvPolynomial.C a) = ρ a := by
    intro a
    show ψN.appTop.hom (E (MvPolynomial.C a)) = _
    rw [hEC]
    rfl
  have hζ'C : ∀ a : Γ(T, ⊤), ζ0' (MvPolynomial.C a) = ρ a := by
    intro a
    show ψN'.appTop.hom (E (MvPolynomial.C a)) = _
    rw [hEC]
    have : N.ι ≫ ψ' ≫ π = N.ι ≫ ψ ≫ π := by rw [hψ'π]
    show (N.ι ≫ ψ').appTop.hom (π.appTop.hom a) = (N.ι ≫ ψ ≫ π).appTop.hom a
    rw [← this]
    rfl
  let ζ : MvPolynomial ι Γ(T, ⊤) →ₐ[Γ(T, ⊤)] Γ(N.toScheme, ⊤) :=
    { ζ0 with commutes' := fun a => hζC a }
  let ζ' : MvPolynomial ι Γ(T, ⊤) →ₐ[Γ(T, ⊤)] Γ(N.toScheme, ⊤) :=
    { ζ0' with commutes' := fun a => hζ'C a }
  have hζX : ∀ k, ζ (MvPolynomial.X k) = N.ι.appTop (ψ.appTop (AffineSpace.coord T k)) := by
    intro k
    show ψN.appTop.hom (E (MvPolynomial.X k)) = _
    rw [hEX]
    rfl
  have hζ'X : ∀ k, ζ' (MvPolynomial.X k) = N.ι.appTop (z' k) := by
    intro k
    show ψN'.appTop.hom (E (MvPolynomial.X k)) = _
    rw [hEX]
    show N.ι.appTop (ψ'.appTop (AffineSpace.coord T k)) = _
    rw [hψ'c]
  -- smoothness over `R0`
  have hsm : RingHom.Smooth ρ :=
    HasRingHomProperty.appTop @Smooth (N.ι ≫ ψ ≫ π) inferInstance
  haveI : Algebra.Smooth Γ(T, ⊤) Γ(N.toScheme, ⊤) := RingHom.smooth_algebraMap.1 hsm
  -- formal étaleness of `ζ`
  have hψNet : RingHom.Etale ψN.appTop.hom := HasRingHomProperty.appTop @Etale ψN inferInstance
  have hζ : ζ.toRingHom.FormallyEtale :=
    RingHom.FormallyEtale.comp
      (Helpers_lem_tzn1_al_local_desingularization_coordinates_independent.ringEquiv_formallyEtale E)
      (Helpers_lem_tzn1_al_local_desingularization_coordinates_independent.ringHom_etale_formallyEtale
        hψNet)
  have hD'ζ : ∀ l k, D' l (ζ (MvPolynomial.X k)) = if l = k then 1 else 0 := by
    intro l k
    rw [hD'apply, hζX, hRtop, hD]
    split_ifs <;> simp
  have hD'ζ' : ∀ i l, D' l (ζ' (MvPolynomial.X i)) = N.ι.appTop (dd (D l) ⊤ (z' i)) := by
    intro i l
    rw [hD'apply, hζ'X, hRtop]
  have hC : IsUnit (Matrix.of fun i l => D' l (ζ' (MvPolynomial.X i))).det := by
    have : (Matrix.of fun i l => D' l (ζ' (MvPolynomial.X i))) =
        (N.ι.appTop.hom).mapMatrix (Matrix.of fun i l => dd (D l) ⊤ (z' i)) := by
      ext i l
      simp [hD'ζ']
    rw [this, ← RingHom.map_det]
    have e : ∀ a : Γ(X, ⊤), N.ι.appTop a =
        N.topIso.inv (X.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op a) := by
      intro a
      rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_appTop]
      erw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    have h := X.toRingedSpace.isUnit_res_basicOpen r
    rw [hr] at h
    show IsUnit (N.ι.appTop _)
    rw [e]
    exact h.map N.topIso.inv.hom
  have hζ'et : ζ'.toRingHom.FormallyEtale :=
    formallyEtale_of_derivation_matrix ζ ζ' hζ D' hD'ζ hC
  have hFEψ : ψN'.appTop.hom.FormallyEtale :=
    RingHom.FormallyEtale.of_comp (f := (E : MvPolynomial ι Γ(T, ⊤) →+* _))
      (RingHom.FormallyUnramified.of_surjective E.surjective) hζ'et
  have hFP : ψN'.appTop.hom.FinitePresentation := by
    have h1 : (ψN' ≫ π).appTop.hom.FinitePresentation := by
      have : ψN' ≫ π = N.ι ≫ ψ ≫ π := by simp [ψN', hψ'π]
      rw [this]
      exact HasRingHomProperty.appTop @LocallyOfFinitePresentation (N.ι ≫ ψ ≫ π) inferInstance
    have h2 : π.appTop.hom.FiniteType :=
      HasRingHomProperty.appTop @LocallyOfFiniteType π inferInstance
    refine RingHom.FinitePresentation.of_comp_finiteType π.appTop.hom ?_ h2
    rw [Scheme.Hom.comp_appTop] at h1
    exact h1
  have hEt : RingHom.Etale ψN'.appTop.hom := by
    letI := ψN'.appTop.hom.toAlgebra
    haveI : Algebra.FormallyEtale Γ(𝔸(ι; T), ⊤) Γ(N.toScheme, ⊤) :=
      RingHom.formallyEtale_algebraMap.1 hFEψ
    haveI : Algebra.FinitePresentation Γ(𝔸(ι; T), ⊤) Γ(N.toScheme, ⊤) := hFP
    exact Algebra.Etale.mk
  exact HasRingHomProperty.iff_of_isAffine.2 hEt

/-! ### Derivations of a chart kill the pullbacks of the model over the monoid algebra -/

open Helpers_lem_tzn1_log_derivations_chart_uniqueness in
private theorem kill_M0 {K A0 AQ : CommRingCat.{u}} (β : A0 ⟶ AQ) {Vs B : Scheme.{u}}
    (a : Vs ⟶ Spec A0) (e : Vs ⟶ B) [IsOpenImmersion e] (sB : B ⟶ Spec K) (κ : K ⟶ AQ)
    (hk : prQ β a PEmpty.{u+1} ≫ Spec.map κ = prV β a PEmpty.{u+1} ≫ e ≫ sB)
    (G : Set AQ) (hG : Subring.closure (G ∪ Set.range κ) = ⊤)
    {U' : Scheme.{u}} (φ' : U' ⟶ pullback a (Spec.map β)) (t : U' ⟶ B)
    (E : φ' ≫ pullback.fst a (Spec.map β) ≫ e = t)
    (D : (PresheafOfModulesOfCommRing.unit U'.presheaf).Derivation t.c)
    (hQ : ∀ x ∈ G, D.d (X := op ⊤)
      (φ'.appTop ((pullback.snd a (Spec.map β)).appTop ((Scheme.ΓSpecIso AQ).inv x))) = 0)
    (Y : (pullback a (Spec.map β)).Opens) (s : Γ(pullback a (Spec.map β), Y)) :
    D.d (X := op (φ' ⁻¹ᵁ Y)) (φ'.app Y s) = 0 := by
  obtain ⟨φ'', hφ''⟩ : ∃ φ'' : U' ⟶ 𝔸(PEmpty.{u+1}; pullback a (Spec.map β)),
      φ'' ≫ (𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) = φ' :=
    ⟨AffineSpace.homOfVector φ' PEmpty.elim, AffineSpace.homOfVector_over _ _⟩
  subst hφ''
  have hV : ∀ (Y : Vs.Opens) (r : Γ(Vs, Y)),
      (prV β a PEmpty.{u+1}).app Y r ∈ killSubring φ'' D (prV β a PEmpty.{u+1} ⁻¹ᵁ Y) :=
    fun Y r => kill_pullback φ'' (prV β a PEmpty.{u+1}) e t
      (by simpa [prV, Category.assoc] using E) D Y r
  have hQ' : ∀ x : AQ, (prQ β a PEmpty.{u+1}).appTop ((Scheme.ΓSpecIso AQ).inv x) ∈
      killSubring φ'' D ⊤ := by
    let ρ : AQ →+* Γ(𝔸(PEmpty.{u+1}; pullback a (Spec.map β)), ⊤) :=
      ((Scheme.ΓSpecIso AQ).inv ≫ (prQ β a PEmpty.{u+1}).appTop).hom
    have hsub : Subring.closure (G ∪ Set.range κ) ≤ (killSubring φ'' D ⊤).comap ρ := by
      rw [Subring.closure_le]
      rintro x (hx | ⟨c, rfl⟩)
      · exact hQ x hx
      · show D.d (X := op (φ'' ⁻¹ᵁ ⊤)) (φ''.app ⊤ _) = 0
        have h1 : (prQ β a PEmpty.{u+1}).appTop ((Scheme.ΓSpecIso AQ).inv (κ c)) =
            (prV β a PEmpty.{u+1} ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := by
          rw [← hk]
          exact congrArg (prQ β a PEmpty.{u+1}).appTop
            (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality κ) c)
        have h1' : ρ (κ c) =
            (prV β a PEmpty.{u+1} ≫ e ≫ sB).appTop ((Scheme.ΓSpecIso K).inv c) := h1
        rw [h1']
        subst E
        exact D.d_app (X := op ⊤) (sB.appTop ((Scheme.ΓSpecIso K).inv c))
    rw [hG] at hsub
    exact fun x => hsub (Subring.mem_top x)
  have := kill_all D β a PEmpty.{u+1} φ'' hV hQ' (fun i => i.elim)
    ((𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) ⁻¹ᵁ Y)
  have hb : (𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _).app Y s ∈
      killSubring φ'' D ((𝔸(PEmpty.{u+1}; pullback a (Spec.map β)) ↘ _) ⁻¹ᵁ Y) :=
    this ▸ Subring.mem_top _
  exact hb

/-! ### Linear algebra over a field -/

/-- If `A * J` is invertible, then `J` has `n` rows forming an invertible matrix. -/
private theorem exists_rows_det_ne_zero {F : Type*} [Field F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (J : Matrix (Fin m) (Fin n) F) (h : (A * J).det ≠ 0) :
    ∃ σ : Fin n → Fin m, Function.Injective σ ∧ (J.submatrix σ id).det ≠ 0 := by
  classical
  have hrank : (A * J).rank = n := by
    have : IsUnit (A * J) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)
    simpa using Matrix.rank_of_isUnit _ this
  have h1 : n ≤ J.rank := by
    have h0 := Matrix.rank_mul_le_right A J
    rwa [hrank] at h0
  rw [Matrix.rank_eq_finrank_span_row] at h1
  have htop : Submodule.span F (Set.range J.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm
    · have := Submodule.finrank_le (Submodule.span F (Set.range J.row))
      simpa using this
    · simpa using h1
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent F (Set.range J.row)
  rw [htop] at hbspan
  haveI : Finite b := (Set.finite_range J.row).subset hbs
  haveI : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = n := by
    have h2 := finrank_span_eq_card hbli
    rw [Subtype.range_coe, hbspan] at h2
    simpa using h2.symm
  let e : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  have hex : ∀ p : Fin n, ∃ l : Fin m, J.row l = (e p).1 := fun p => hbs (e p).2
  choose σ hσ using hex
  have hrows : (J.submatrix σ id).row = fun p => (e p).1 := by
    funext p; funext j
    exact congrFun (hσ p) j
  have hli : LinearIndependent F (J.submatrix σ id).row := by
    rw [hrows]
    exact hbli.comp e e.injective
  refine ⟨σ, ?_, ?_⟩
  · intro p q hpq
    apply e.injective
    apply Subtype.ext
    rw [← hσ p, ← hσ q, hpq]
  · have : IsUnit (J.submatrix σ id) := (Matrix.linearIndependent_rows_iff_isUnit).1 hli
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero

/-- Completing the `n` rows of an invertible `n × n` minor of `J` by unit vectors gives an
invertible square matrix. -/
private theorem exists_perm_det_ne_zero {F : Type*} [Field F] {n m : ℕ} (hn : n ≤ m)
    (σ : Fin n → Fin m) (hσ : Function.Injective σ) (J : Matrix (Fin m) (Fin n) F)
    (hJ : (J.submatrix σ id).det ≠ 0) :
    ∃ π : Equiv.Perm (Fin m), (∀ p, π (Fin.castLE hn p) = σ p) ∧
      ∀ C : Matrix (Fin m) (Fin m) F, (∀ (i : Fin m) (h : i.val < n) l, C i l = J l ⟨i, h⟩) →
        (∀ i : Fin m, ¬ i.val < n → ∀ l, C i l = if l = π i then 1 else 0) → C.det ≠ 0 := by
  classical
  let e : Set.range (Fin.castLE hn) ≃ Set.range σ :=
    (Equiv.ofInjective _ (Fin.castLE_injective hn)).symm.trans (Equiv.ofInjective σ hσ)
  have hπ : ∀ p, e.extendSubtype (Fin.castLE hn p) = σ p := by
    intro p
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨p, rfl⟩]
    have : (⟨Fin.castLE hn p, ⟨p, rfl⟩⟩ : Set.range (Fin.castLE hn)) =
        Equiv.ofInjective _ (Fin.castLE_injective hn) p := rfl
    simp only [e, Equiv.trans_apply]
    rw [this, Equiv.symm_apply_apply]
    rfl
  refine ⟨e.extendSubtype, hπ, ?_⟩
  intro C hC1 hC2
  set π := e.extendSubtype with hπdef
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_injective_iff_isUnit]
  have hzero : ∀ v : Fin m → F, Matrix.vecMul v C = 0 → v = 0 := by
    intro v hv
    have hl : ∀ l, ∑ i, v i * C i l = 0 := fun l => by
      simpa [Matrix.vecMul, dotProduct] using congrFun hv l
    have h1 : ∀ p : Fin n, ∑ q : Fin n, J (σ p) q * v (Fin.castLE hn q) = 0 := by
      intro p
      have hp := hl (σ p)
      have hsum : ∑ q : Fin n, J (σ p) q * v (Fin.castLE hn q) = ∑ i, v i * C i (σ p) := by
        refine Fintype.sum_of_injective (Fin.castLE hn) (Fin.castLE_injective hn) _ _ ?_ ?_
        · intro i hi
          have hin : ¬ i.val < n := fun h => hi ⟨⟨i, h⟩, rfl⟩
          rw [hC2 i hin, if_neg, mul_zero]
          intro h
          apply hi
          refine ⟨p, ?_⟩
          apply π.injective
          rw [hπ p, ← h]
        · intro q
          rw [hC1 (Fin.castLE hn q) q.2 (σ p)]
          rw [mul_comm]
          rfl
      rw [hsum, hp]
    have h2 : ∀ q : Fin n, v (Fin.castLE hn q) = 0 := by
      have := Matrix.eq_zero_of_mulVec_eq_zero hJ (v := fun q => v (Fin.castLE hn q)) (by
        funext p
        simpa [Matrix.mulVec, dotProduct] using h1 p)
      exact fun q => congrFun this q
    funext i
    by_cases hi : i.val < n
    · have := h2 ⟨i, hi⟩
      simpa using this
    · have hli := hl (π i)
      rw [Finset.sum_eq_single i] at hli
      · rw [hC2 i hi, if_pos rfl, mul_one] at hli
        simpa using hli
      · intro i' _ hi'
        by_cases hi'n : i'.val < n
        · have := h2 ⟨i', hi'n⟩
          have e' : Fin.castLE hn ⟨i', hi'n⟩ = i' := rfl
          rw [e'] at this
          rw [this, zero_mul]
        · rw [hC2 i' hi'n, if_neg, mul_zero]
          intro h
          exact hi' (π.injective h).symm
      · simp
  intro v w hvw
  have := hzero (v - w) (by rw [Matrix.sub_vecMul]; simp only at hvw; rw [hvw, sub_self])
  exact sub_eq_zero.1 this

/-- The inverse of `appIso` on the top section of an open subscheme is a restriction of
`topIso`. -/
private theorem appIso_inv_eq (W : Scheme.{u}) (W₀ : W.Opens) (y : Γ(W₀.toScheme, ⊤)) :
    (W₀.ι.appIso ⊤).inv y =
      W.presheaf.map (homOfLE (W₀.ι_image_le ⊤)).op (W₀.topIso.hom y) := by
  have key : ∀ {A : (W.Opens)ᵒᵖ} (g : A ⟶ A) (z : W.presheaf.obj A),
      (W.presheaf.map g) z = z := fun {A} g z => by
    rw [Subsingleton.elim g (𝟙 A)]
    exact ConcreteCategory.congr_hom (W.presheaf.map_id A) z
  have h1 : (W₀.ι.appIso ⊤).hom
      (W.presheaf.map (homOfLE (W₀.ι_image_le ⊤)).op (W₀.topIso.hom y)) = y := by
    rw [Scheme.Hom.appIso_hom]
    simp only [Scheme.Opens.topIso_hom, Scheme.Opens.ι_app]
    erw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    erw [← Functor.map_comp]
    exact key _ y
  have := congrArg (W₀.ι.appIso ⊤).inv h1
  have h2 := Iso.hom_inv_id_apply (W₀.ι.appIso ⊤)
    (W.presheaf.map (homOfLE (W₀.ι_image_le ⊤)).op (W₀.topIso.hom y))
  exact (h2.symm.trans this).symm

/-! ### Auxiliary facts on sections, evaluations and derivations -/

private theorem exists_cast {X S : Scheme.{u}} {g g' : X ⟶ S} (h : g = g')
    (D : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) :
    ∃ D' : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g'.c,
      ∀ (Y : X.Opens) (s : Γ(X, Y)), D'.d (X := op Y) s = D.d (X := op Y) s := by
  subst h
  exact ⟨D, fun _ _ => rfl⟩

private theorem germ_app_eq_rho {X Y : Scheme.{u}} (g : X ⟶ Y) (x : X) {w : Y}
    (hx : g.base x = w) (O : Y.Opens) (hO : w ∈ O) (hxO : x ∈ g ⁻¹ᵁ O) (t : Γ(Y, O)) :
    X.presheaf.germ (g ⁻¹ᵁ O) x hxO (g.app O t) =
      (g.stalkMap x).hom
        ((Y.presheaf.stalkCongr (.of_eq hx)).inv.hom (Y.presheaf.germ O w hO t)) := by
  subst hx
  have := Scheme.Hom.germ_stalkMap g O x hO
  simp [← this]

private theorem app_res {X W : Scheme.{u}} (g : X ⟶ W) {V V' : W.Opens} (hle : V' ≤ V)
    (s : Γ(W, V)) :
    g.app V' (W.presheaf.map (homOfLE hle).op s) =
      X.presheaf.map (homOfLE (g.preimage_mono hle)).op (g.app V s) :=
  congrArg (fun F => F.hom s) (Scheme.Hom.naturality g (homOfLE hle).op)

/-- Evaluation of a section at two equal points. -/
private theorem evaluation_eq_zero_congr {X : Scheme.{u}} {V : X.Opens} (s : Γ(X, V)) {x y : X}
    (h : x = y) (hx : x ∈ V) (hy : y ∈ V) :
    X.evaluation V x hx s = 0 ↔ X.evaluation V y hy s = 0 := by
  subst h
  rfl

/-- Evaluation of a pulled-back section vanishes iff the evaluation of the section does. -/
private theorem evaluation_app_eq_zero_iff {U W : Scheme.{u}} (φ : U ⟶ W) {V : W.Opens}
    (s : Γ(W, V)) (x : U) (hx : φ x ∈ V) :
    U.evaluation (φ ⁻¹ᵁ V) x hx (φ.app V s) = 0 ↔ W.evaluation V (φ x) hx s = 0 := by
  have h1 := Scheme.evaluation_eq_zero_iff_notMem_basicOpen U x (show x ∈ φ ⁻¹ᵁ V from hx)
    (φ.app V s)
  have h2 := Scheme.evaluation_eq_zero_iff_notMem_basicOpen W (φ x) hx s
  rw [h1, h2, ← Scheme.preimage_basicOpen]
  rfl

/-- Evaluation commutes with restriction. -/
private theorem evaluation_res {U : Scheme.{u}} {V V' : U.Opens} (h : V' ≤ V) (x : U)
    (hx : x ∈ V') (a : Γ(U, V)) :
    U.evaluation V' x hx (U.presheaf.map (homOfLE h).op a) = U.evaluation V x (h hx) a := by
  simp only [Scheme.evaluation]
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply]
  congr 1
  exact U.presheaf.germ_res_apply (homOfLE h) x hx a

/-! ### Replacing coordinates of an étale chart -/

/-- Around a point of `U` there are an affine open `N0` and an affine open `T` of the base such
that the étale map `ψ` restricted to `N0` factors through `𝔸^m_T`. -/
private theorem exists_affine_chart_data {U S : Scheme.{u}} {m : ℕ}
    (ψ : U ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ] (x : U) (U₁ : U.Opens) (hxU₁ : x ∈ U₁) :
    ∃ (T : Scheme.{u}) (_ : IsAffine T) (fT : T ⟶ S) (_ : IsOpenImmersion fT)
      (N0 : U.Opens) (_ : IsAffineOpen N0) (_ : x ∈ N0) (_ : N0 ≤ U₁)
      (ψt : N0.toScheme ⟶ 𝔸(ULift.{u} (Fin m); T)) (_ : Etale ψt),
      ψt ≫ AffineSpace.map _ fT = N0.ι ≫ ψ := by
  obtain ⟨i0, s0, hs0⟩ := S.affineCover.exists_eq ((𝔸(ULift.{u} (Fin m); S) ↘ S) (ψ.base x))
  let T : Scheme.{u} := S.affineCover.X i0
  let fT : T ⟶ S := S.affineCover.f i0
  haveI : IsAffine T := inferInstance
  haveI : IsOpenImmersion fT := inferInstance
  let g : 𝔸(ULift.{u} (Fin m); T) ⟶ 𝔸(ULift.{u} (Fin m); S) := AffineSpace.map _ fT
  haveI : IsOpenImmersion g :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) fT).flip
      (inferInstance : IsOpenImmersion fT)
  have hpt : ψ.base x ∈ Set.range g.base := by
    obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := 𝔸(ULift.{u} (Fin m); S) ↘ S) (g := fT) (ψ.base x) s0 hs0.symm
    refine ⟨(AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) fT).isoPullback.inv z, ?_⟩
    have := (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) fT).isoPullback_inv_fst
    rw [← hz1, ← this]
    rfl
  obtain ⟨N0, hN0, hxN0, hN0le⟩ := exists_isAffineOpen_mem_and_subset (X := U) (x := x)
    (U := ψ ⁻¹ᵁ g.opensRange ⊓ U₁) ⟨hpt, hxU₁⟩
  have hN0ψ : N0 ≤ ψ ⁻¹ᵁ g.opensRange := fun z hz => (hN0le hz).1
  have hN0U : N0 ≤ U₁ := fun z hz => (hN0le hz).2
  have hrange : Set.range (N0.ι ≫ ψ).base ⊆ Set.range g.base := by
    rintro _ ⟨z, rfl⟩
    exact hN0ψ z.2
  let ψt : N0.toScheme ⟶ 𝔸(ULift.{u} (Fin m); T) := IsOpenImmersion.lift g (N0.ι ≫ ψ) hrange
  have hψt : ψt ≫ g = N0.ι ≫ ψ := IsOpenImmersion.lift_fac g (N0.ι ≫ ψ) hrange
  haveI : Etale (N0.ι ≫ ψ) := inferInstance
  haveI : Etale ψt := MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) ψt g
    inferInstance (by rw [hψt]; infer_instance)
  exact ⟨T, inferInstance, fT, inferInstance, N0, hN0, hxN0, hN0U, ψt, inferInstance, hψt⟩

/-- **New chart data, over an affine chart.** Let `ψ : U ⟶ 𝔸^m_S` be étale, `∂_j` derivations of
`𝒪_U` over `S` dual to the coordinates, and `τ_1, …, τ_n` sections over an open `U₁ ∋ x` vanishing
at `x` such that the matrix of the values `∂_{σ p} τ_q (x)` has non-zero determinant for some
injection `σ`. Then, replacing `m` coordinates by `τ` suitably, there is an étale map `ψ'` from an
open subscheme of `U` containing `x` with `ψ'^* z_i = τ_i` for `i < n`. -/
private theorem exists_new_chart_data_aux {U S T : Scheme.{u}} {m n : ℕ} (hn : n ≤ m)
    [IsAffine T] (fT : T ⟶ S) [IsOpenImmersion fT]
    (ψ : U ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ]
    (dz : Fin m → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation
      (ψ ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S)).c)
    (hdz : ∀ j l, dd (dz j) ⊤ (ψ.appTop (AffineSpace.coord S ⟨l⟩)) =
      if j = l then (1 : Γ(U, ⊤)) else 0)
    (x : U) (U₁ : U.Opens) (hxU₁ : x ∈ U₁) (τ : Fin n → Γ(U, U₁))
    (hτ : ∀ j, U.evaluation U₁ x hxU₁ (τ j) = 0)
    (σ₀ : Fin n → Fin m) (hσ₀ : Function.Injective σ₀)
    (hdet₀ : (Matrix.of fun p q => U.evaluation U₁ x hxU₁ (dd (dz (σ₀ p)) U₁ (τ q))).det ≠ 0)
    (N0 : U.Opens) (hN0 : IsAffineOpen N0) (hxN0 : x ∈ N0) (hN0U : N0 ≤ U₁)
    (ψt : N0.toScheme ⟶ 𝔸(ULift.{u} (Fin m); T)) [Etale ψt]
    (hψt : ψt ≫ AffineSpace.map _ fT = N0.ι ≫ ψ) :
    ∃ (X' : Scheme.{u}) (σ : X' ⟶ U) (_ : IsOpenImmersion σ)
      (ψ' : X' ⟶ 𝔸(ULift.{u} (Fin m); S)) (_ : Etale ψ') (x' : X') (hx' : σ.base x' ∈ U₁),
      ψ' ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) = σ ≫ ψ ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ∧
      σ.base x' = x ∧
      ∀ i : Fin n,
        X'.presheaf.germ ⊤ x' trivial (ψ'.appTop (AffineSpace.coord S ⟨Fin.castLE hn i⟩)) =
          (σ.stalkMap x').hom (U.presheaf.germ U₁ (σ.base x') hx' (τ i)) ∧
        Scheme.evaluation _ ⊤ (ψ'.base x') trivial
          (AffineSpace.coord S ⟨Fin.castLE hn i⟩) = 0 := by
  classical
  haveI : IsAffine N0.toScheme := hN0
  let g : 𝔸(ULift.{u} (Fin m); T) ⟶ 𝔸(ULift.{u} (Fin m); S) := AffineSpace.map _ fT
  have hg : g ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) = (𝔸(ULift.{u} (Fin m); T) ↘ T) ≫ fT :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) fT).w
  have hcoord : ∀ k, ψt.appTop (AffineSpace.coord T k) =
      N0.ι.appTop (ψ.appTop (AffineSpace.coord S k)) := by
    intro k
    have h1 : ψt.appTop.hom (g.appTop.hom (AffineSpace.coord S k)) =
        N0.ι.appTop (ψ.appTop (AffineSpace.coord S k)) := by
      have h0 : (ψt ≫ g).appTop.hom (AffineSpace.coord S k) =
          (N0.ι ≫ ψ).appTop.hom (AffineSpace.coord S k) := by rw [hψt]
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h0
      exact h0
    rw [← h1, AffineSpace.map_appTop_coord]
  let π : 𝔸(ULift.{u} (Fin m); S) ⟶ S := 𝔸(ULift.{u} (Fin m); S) ↘ S
  let πT : 𝔸(ULift.{u} (Fin m); T) ⟶ T := 𝔸(ULift.{u} (Fin m); T) ↘ T
  have heq : (ψt ≫ πT) ≫ fT = N0.ι ≫ ψ ≫ π := by
    calc (ψt ≫ πT) ≫ fT = ψt ≫ g ≫ π := by rw [Category.assoc, ← hg]
      _ = N0.ι ≫ ψ ≫ π := by rw [← Category.assoc, hψt, Category.assoc]
  -- restriction of the derivations to `N0`
  have hRex : ∀ j : Fin m, ∃ R : (PresheafOfModulesOfCommRing.unit N0.toScheme.presheaf).Derivation
      ((ψt ≫ πT) ≫ fT).c, ∀ (Y : U.Opens) (a : Γ(U, Y)),
        R.d (X := op (N0.ι ⁻¹ᵁ Y)) (N0.ι.app Y a) = N0.ι.app Y ((dz j).d (X := op Y) a) := by
    intro j
    obtain ⟨R0, hR0, -⟩ := Etale.existsUnique_derivation_extension N0.ι (ψ ≫ π) (dz j)
    obtain ⟨R, hR⟩ := exists_cast heq.symm R0
    refine ⟨R, fun Y a => ?_⟩
    rw [hR]
    exact hR0 Y a
  choose R hR using hRex
  let D : ULift.{u} (Fin m) → (PresheafOfModulesOfCommRing.unit N0.toScheme.presheaf).Derivation
      ((ψt ≫ πT) ≫ fT).c := fun l => R l.down
  have hkill : ∀ l (r : Γ(T, ⊤)), dd (D l) ⊤ ((ψt ≫ πT).appTop r) = 0 := by
    intro l r
    have := Helpers_lem_tzn1_log_derivations_chart_uniqueness.kill_pullback (𝟙 N0.toScheme)
      (ψt ≫ πT) fT ((ψt ≫ πT) ≫ fT) (by simp) (D l) ⊤ r
    exact this
  have hD : ∀ l k : ULift.{u} (Fin m), dd (D l) ⊤ (ψt.appTop (AffineSpace.coord T k)) =
      if l = k then (1 : Γ(N0.toScheme, ⊤)) else 0 := by
    intro l k
    rcases l with ⟨l⟩
    rcases k with ⟨k⟩
    rw [hcoord]
    refine (hR l ⊤ _).trans ?_
    show N0.ι.app ⊤ (dd (dz l) ⊤ _) = _
    rw [hdz l k]
    by_cases h : l = k
    · subst h
      rw [if_pos rfl, if_pos rfl, map_one]
      rfl
    · have h' : ¬ (ULift.up l = ULift.up k) := fun e => h (ULift.up.inj e)
      rw [if_neg h, if_neg h', map_zero]
      rfl
  -- the evaluation matrix at `x`
  let ev : Γ(U, U₁) →+* U.residueField x := (U.evaluation U₁ x hxU₁).hom
  let Jm : Matrix (Fin m) (Fin n) (U.residueField x) :=
    Matrix.of fun l q => ev (dd (dz l) U₁ (τ q))
  have hdet₀' : (Jm.submatrix σ₀ id).det ≠ 0 := hdet₀
  obtain ⟨π', hπ'1, hπ'2⟩ := exists_perm_det_ne_zero hn σ₀ hσ₀ Jm hdet₀'
  have hle : (⊤ : N0.toScheme.Opens) ≤ N0.ι ⁻¹ᵁ U₁ := fun z _ => hN0U z.2
  let Ψ : Γ(U, U₁) →+* Γ(N0.toScheme, ⊤) := (N0.ι.appLE U₁ ⊤ hle).hom
  let z'' : ULift.{u} (Fin m) → Γ(N0.toScheme, ⊤) := fun i =>
    if h : i.down.val < n then Ψ (τ ⟨i.down.val, h⟩)
    else ψt.appTop (AffineSpace.coord T ⟨π' i.down⟩)
  let Ĉ : Matrix (Fin m) (Fin m) Γ(U, U₁) := Matrix.of fun i l =>
    if h : i.val < n then dd (dz l) U₁ (τ ⟨i.val, h⟩) else if l = π' i then 1 else 0
  have hRΨ : ∀ l (a : Γ(U, U₁)), dd (R l) ⊤ (Ψ a) = Ψ (dd (dz l) U₁ a) := by
    intro l a
    have h1 := hR l U₁ a
    have h2 : Ψ a = N0.toScheme.presheaf.map (homOfLE hle).op (N0.ι.app U₁ a) := rfl
    rw [h2]
    show (R l).d (X := op ⊤) (N0.toScheme.presheaf.map (homOfLE hle).op (N0.ι.app U₁ a)) = _
    rw [(R l).d_map (X := op (N0.ι ⁻¹ᵁ U₁)) (Y := op ⊤) (homOfLE hle).op (N0.ι.app U₁ a), h1]
    rfl
  have hCΨ : (Matrix.of fun i l => dd (D l) ⊤ (z'' i)) =
      (Ψ.mapMatrix Ĉ).submatrix Equiv.ulift Equiv.ulift := by
    ext i l
    rcases i with ⟨i⟩
    rcases l with ⟨l⟩
    by_cases h : i.val < n
    · simp only [Matrix.of_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        z'', Ĉ, dif_pos h, Equiv.ulift_apply]
      exact hRΨ l _
    · simp only [Matrix.of_apply, Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
        z'', Ĉ, dif_neg h, Equiv.ulift_apply]
      rw [hD ⟨l⟩ ⟨π' i⟩]
      by_cases h' : l = π' i
      · rw [if_pos (by rw [h']), if_pos h', map_one]
      · rw [if_neg (fun e => h' (ULift.up.inj e)), if_neg h', map_zero]
  let x0 : N0.toScheme := ⟨x, hxN0⟩
  have hx0 : x0 ∈ N0.toScheme.basicOpen (Matrix.of fun i l => dd (D l) ⊤ (z'' i)).det := by
    refine not_not.1 (fun hnot => ?_)
    have ht : x0 ∈ (⊤ : N0.toScheme.Opens) := trivial
    have hz : N0.toScheme.evaluation ⊤ x0 ht
        (Matrix.of fun i l => dd (D l) ⊤ (z'' i)).det = 0 :=
      (Scheme.evaluation_eq_zero_iff_notMem_basicOpen N0.toScheme x0 ht _).2 hnot
    rw [hCΨ, Matrix.det_submatrix_equiv_self, ← RingHom.map_det] at hz
    have h3 : U.evaluation U₁ x hxU₁ Ĉ.det = 0 := by
      have e1 : Ψ Ĉ.det = N0.toScheme.presheaf.map (homOfLE hle).op (N0.ι.app U₁ Ĉ.det) := rfl
      rw [e1, evaluation_res hle] at hz
      exact (evaluation_app_eq_zero_iff N0.ι Ĉ.det x0 hxU₁).1 hz
    refine hπ'2 (ev.mapMatrix Ĉ) ?_ ?_ ?_
    · intro i h l
      show ev (Ĉ i l) = _
      simp only [Ĉ, Matrix.of_apply, dif_pos h, Jm]
    · intro i h l
      show ev (Ĉ i l) = _
      simp only [Ĉ, Matrix.of_apply, dif_neg h]
      by_cases h' : l = π' i
      · rw [if_pos h', if_pos h', map_one]
      · rw [if_neg h', if_neg h', map_zero]
    · rw [← RingHom.map_det]
      exact h3
  obtain ⟨N, hxN, hNet⟩ :=
    exists_etale_of_derivation_matrix ψt ((ψt ≫ πT) ≫ fT) D hkill hD z'' x0 hx0
  let ψ'' : N0.toScheme ⟶ 𝔸(ULift.{u} (Fin m); T) := AffineSpace.homOfVector (ψt ≫ πT) z''
  have hψ''π : ψ'' ≫ πT = ψt ≫ πT := AffineSpace.homOfVector_over _ _
  have hψ''c : ∀ k, ψ''.appTop (AffineSpace.coord T k) = z'' k := fun k =>
    AffineSpace.homOfVector_appTop_coord _ _ _
  haveI : Etale (N.ι ≫ ψ'') := hNet
  let σ : N.toScheme ⟶ U := N.ι ≫ N0.ι
  let x' : N.toScheme := ⟨x0, hxN⟩
  have hσx : σ.base x' = x := rfl
  have hle' : (⊤ : N.toScheme.Opens) ≤ σ ⁻¹ᵁ U₁ := fun z _ => hN0U (N.ι z).2
  refine ⟨N.toScheme, σ, inferInstance, (N.ι ≫ ψ'') ≫ g, inferInstance, x', hxU₁, ?_, hσx, ?_⟩
  · calc ((N.ι ≫ ψ'') ≫ g) ≫ π = N.ι ≫ ψ'' ≫ g ≫ π := by simp only [Category.assoc]
      _ = N.ι ≫ ψ'' ≫ πT ≫ fT := by rw [hg]
      _ = N.ι ≫ (ψ'' ≫ πT) ≫ fT := by simp only [Category.assoc]
      _ = N.ι ≫ (ψt ≫ πT) ≫ fT := by rw [hψ''π]
      _ = N.ι ≫ N0.ι ≫ ψ ≫ π := by rw [heq]
      _ = σ ≫ ψ ≫ π := (Category.assoc _ _ _).symm
  · intro i
    have hz : z'' ⟨Fin.castLE hn i⟩ = Ψ (τ i) := by
      have h : (Fin.castLE hn i).val < n := i.2
      simp only [z'', dif_pos h]
      rfl
    have hcoordNew : ((N.ι ≫ ψ'') ≫ g).appTop (AffineSpace.coord S ⟨Fin.castLE hn i⟩) =
        σ.appLE U₁ ⊤ hle' (τ i) := by
      have e1 : ((N.ι ≫ ψ'') ≫ g).appTop.hom (AffineSpace.coord S ⟨Fin.castLE hn i⟩) =
          N.ι.appTop.hom
            (ψ''.appTop.hom (g.appTop.hom (AffineSpace.coord S ⟨Fin.castLE hn i⟩))) := by
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
        rfl
      rw [e1, AffineSpace.map_appTop_coord, hψ''c, hz]
      have e2 := Scheme.Hom.appLE_comp_appLE N.ι N0.ι U₁ ⊤ ⊤ hle le_top
      have e3 : N.ι.appLE ⊤ ⊤ le_top = N.ι.appTop := by
        simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
        exact Category.comp_id _
      rw [e3] at e2
      have := congrArg (fun F => F.hom (τ i)) e2
      exact this
    have hgerm : N.toScheme.presheaf.germ ⊤ x' trivial
        (((N.ι ≫ ψ'') ≫ g).appTop (AffineSpace.coord S ⟨Fin.castLE hn i⟩)) =
        (σ.stalkMap x').hom (U.presheaf.germ U₁ (σ.base x') hxU₁ (τ i)) := by
      rw [hcoordNew, MMP.germ_appLE σ hle' (τ i) (Set.mem_univ x')]
      exact (Scheme.Hom.germ_stalkMap_apply σ U₁ x' hxU₁ (τ i)).symm
    refine ⟨hgerm, ?_⟩
    rw [Helpers_lem_tzn1_al_local_desingularization_parameters.evaluation_eq_zero_iff_germ_mem
      ((N.ι ≫ ψ'') ≫ g) x']
    show N.toScheme.presheaf.germ ⊤ x' trivial
      (((N.ι ≫ ψ'') ≫ g).appTop (AffineSpace.coord S ⟨Fin.castLE hn i⟩)) ∈ _
    rw [hgerm]
    have hmem : U.presheaf.germ U₁ (σ.base x') hxU₁ (τ i) ∈
        IsLocalRing.maximalIdeal (U.presheaf.stalk (σ.base x')) :=
      (IsLocalRing.residue_eq_zero_iff _).1 (hτ i)
    have : U.presheaf.germ U₁ (σ.base x') hxU₁ (τ i) ∈
        Ideal.comap (σ.stalkMap x').hom
          (IsLocalRing.maximalIdeal (N.toScheme.presheaf.stalk x')) := by
      rw [IsLocalRing.maximalIdeal_comap]
      exact hmem
    exact Ideal.mem_comap.1 this

private theorem exists_new_chart_data {U S : Scheme.{u}} {m n : ℕ} (hn : n ≤ m)
    (ψ : U ⟶ 𝔸(ULift.{u} (Fin m); S)) [Etale ψ]
    (dz : Fin m → (PresheafOfModulesOfCommRing.unit U.presheaf).Derivation
      (ψ ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S)).c)
    (hdz : ∀ j l, dd (dz j) ⊤ (ψ.appTop (AffineSpace.coord S ⟨l⟩)) =
      if j = l then (1 : Γ(U, ⊤)) else 0)
    (x : U) (U₁ : U.Opens) (hxU₁ : x ∈ U₁) (τ : Fin n → Γ(U, U₁))
    (hτ : ∀ j, U.evaluation U₁ x hxU₁ (τ j) = 0)
    (σ₀ : Fin n → Fin m) (hσ₀ : Function.Injective σ₀)
    (hdet₀ : (Matrix.of fun p q => U.evaluation U₁ x hxU₁ (dd (dz (σ₀ p)) U₁ (τ q))).det ≠ 0) :
    ∃ (X' : Scheme.{u}) (σ : X' ⟶ U) (_ : IsOpenImmersion σ)
      (ψ' : X' ⟶ 𝔸(ULift.{u} (Fin m); S)) (_ : Etale ψ') (x' : X') (hx' : σ.base x' ∈ U₁),
      ψ' ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) = σ ≫ ψ ≫ (𝔸(ULift.{u} (Fin m); S) ↘ S) ∧
      σ.base x' = x ∧
      ∀ i : Fin n,
        X'.presheaf.germ ⊤ x' trivial (ψ'.appTop (AffineSpace.coord S ⟨Fin.castLE hn i⟩)) =
          (σ.stalkMap x').hom (U.presheaf.germ U₁ (σ.base x') hx' (τ i)) ∧
        Scheme.evaluation _ ⊤ (ψ'.base x') trivial
          (AffineSpace.coord S ⟨Fin.castLE hn i⟩) = 0 := by
  obtain ⟨T, hT, fT, hfT, N0, hN0, hxN0, hN0U, ψt, hψtet, hψt⟩ :=
    exists_affine_chart_data ψ x U₁ hxU₁
  haveI := hT
  haveI := hfT
  haveI := hψtet
  exact exists_new_chart_data_aux hn fT ψ dz hdz x U₁ hxU₁ τ hτ σ₀ hσ₀ hdet₀ N0 hN0 hxN0 hN0U
    ψt hψt

/-! ### Derivations of a toroidal chart -/

/-- The scheme `V ×_{𝔸^r} 𝔸_Q` of the model of a toroidal chart. -/
private noncomputable abbrev chartBase {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) : Scheme.{u} :=
  pullback (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))

open Helpers_lem_tzn1_log_derivations_chart_uniqueness in
/-- A derivation of `𝒪_U` relative to `B` which kills the monomials `χ^q` is a derivation relative
to the model `V ×_{𝔸^r} 𝔸_Q` of the chart. -/
private theorem exists_rebase {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w)
    (D : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation (c.φ ≫ f).c)
    (hχ : ∀ q : c.Q, D.d (X := op ⊤)
        ((c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
          (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
                Γ(c.V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.of' k c.Q q))) = 0) :
    ∃ D' : (PresheafOfModulesOfCommRing.unit c.U.presheaf).Derivation
      (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); chartBase c) ↘ chartBase c)).c,
      ∀ (Y : c.U.Opens) (s : Γ(c.U, Y)), D'.d (X := op Y) s = D.d (X := op Y) s := by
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
  let M0 : Scheme.{u} := pullback (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (Spec.map β)
  have hE : (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); M0) ↘ M0)) ≫
      pullback.fst (c.V.toScheme.toSpecΓ ≫ Spec.map φu) (Spec.map β) ≫ c.V.ι = c.φ ≫ f := by
    have := c.pr_comp_ψ
    simpa only [Category.assoc] using this
  refine ⟨{ d := D.d, d_mul := D.d_mul, d_map := D.d_map, d_app := fun {Y} a => ?_ },
    fun Y s => rfl⟩
  exact kill_M0 β (c.V.toScheme.toSpecΓ ≫ Spec.map φu) c.V.ι sB κ hk
    (Set.range (AddMonoidAlgebra.of' k c.Q)) (closure_of'_union_range k c.Q)
    (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _)) (c.φ ≫ f) hE D
    (by rintro x ⟨q, rfl⟩; exact hχ q) Y.unop a

private theorem finite_addMonoidHom {k G : Type*} [Field k] [AddCommGroup G] [AddGroup.FG G] :
    Module.Finite k (G →+ k) := by
  haveI : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨s, hs⟩ := Module.finite_def.1 (inferInstance : Module.Finite ℤ G)
  let L : (G →+ k) →ₗ[k] (s → k) :=
    { toFun := fun φ i => φ i
      map_add' := fun φ ψ => rfl
      map_smul' := fun c φ => rfl }
  have hinj : Function.Injective L := by
    intro φ ψ h
    have h1 : ∀ i : s, φ i = ψ i := fun i => congrFun h i
    ext x
    have hx : x ∈ Submodule.span ℤ (s : Set G) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem a ha => exact h1 ⟨a, ha⟩
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul n a _ ha => simp [ha]
  exact Module.Finite.of_injective L hinj

private theorem finite_dual_chart {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) :
    Module.Finite k ((Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k) := by
  haveI : AddGroup.FG (Algebra.GrothendieckAddGroup c.Q) :=
    AddGroup.fg_iff_addMonoid_fg.2 inferInstance
  haveI : AddGroup.FG (Algebra.GrothendieckAddGroup c.Q ⧸
    (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) :=
    AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective _)
  exact finite_addMonoidHom

/-- **Criterion for several relative parameters.** Let `(W, D_W, f)` be a log smooth scheme over
`(B, D_B)`, `w` a point of an open `W₀ ⊆ W`, and `t_1, …, t_n ∈ Γ(W, W₀)` vanishing at `w`. If
there are logarithmic derivations `δ_1, …, δ_n` of `𝒪_{W₀}` relative to `B` such that
`det (δ_i(t_j))` does not vanish at `w`, then the germs of `t_1, …, t_n` at `w` are relative
parameters at `w`. -/
@[mmp "lem_tzn1_parameters_criterion_several"]
public theorem IsRelativeParameters.of_det_derivation_ne_zero {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (hW : IsLogSmoothOver sB DB f DW) (W₀ : W.Opens) {w : W}
    (hw : w ∈ W₀) {n : ℕ} (t : Fin n → Γ(W, W₀))
    (ht : ∀ j, W.evaluation W₀ w hw (t j) = 0)
    (δ : Fin n → (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hδ : ∀ i, IsLogDerivation (DW.comap W₀.ι) (δ i))
    (hdet : W.evaluation W₀ w hw (W₀.topIso.hom (Matrix.det (R := Γ(W₀.toScheme, ⊤))
      (Matrix.of fun i j ↦ (δ i).d (X := op ⊤) (W₀.topIso.inv (t j))))) ≠ 0) :
    IsRelativeParameters sB DB f DW (fun j ↦ W.presheaf.germ W₀ w hw (t j)) := by
  classical
  -- a centred toroidal chart at `w`
  obtain ⟨c₀⟩ := hW.nonempty_toroidalChartOverBase w
  obtain ⟨x₀, hx₀⟩ := c₀.mem_range
  obtain ⟨c, x, γ, hγ, hm, hφγ, hγx, hxw, hz, hq, hcent⟩ :=
    ToroidalChartOverBase.exists_centred_chart c₀ x₀ hx₀
  -- the derivations of the chart
  obtain ⟨-, -, dz, dℓ, hdz1, hdz2, hdℓ3, hdℓ4, -, -, hgen⟩ :=
    c.exists_basis_pullback_logDerivations
  haveI := finite_dual_chart c
  let b := Module.Free.chooseBasis k ((Algebra.GrothendieckAddGroup c.Q ⧸
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).range) →+ k)
  obtain ⟨hgen1, -⟩ := hgen b
  haveI := c.etale_ψ
  haveI := c.etale_φ
  have hxU₁ : x ∈ c.φ ⁻¹ᵁ (W₀.ι ''ᵁ ⊤) := by
    show c.φ.base x ∈ (W₀.ι ''ᵁ ⊤ : W.Opens)
    rw [hxw]
    exact ⟨⟨w, hw⟩, trivial, rfl⟩
  let U₁ : c.U.Opens := c.φ ⁻¹ᵁ (W₀.ι ''ᵁ ⊤)
  let s : Fin n → Γ(W, W₀.ι ''ᵁ ⊤) := fun j => (W₀.ι.appIso ⊤).inv (W₀.topIso.inv (t j))
  let τ : Fin n → Γ(c.U, U₁) := fun j => c.φ.app (W₀.ι ''ᵁ ⊤) (s j)
  let E : Matrix (Fin n) (Fin n) Γ(W₀.toScheme, ⊤) :=
    Matrix.of fun i j => (δ i).d (X := op ⊤) (W₀.topIso.inv (t j))
  let ev : Γ(c.U, U₁) →+* c.U.residueField x := (c.U.evaluation U₁ x hxU₁).hom
  let rU : Γ(c.U, c.φ ⁻¹ᵁ W₀) →+* Γ(c.U, U₁) :=
    (c.U.presheaf.map (homOfLE (c.φ.preimage_mono (W₀.ι_image_le ⊤))).op).hom
  choose a e hform using fun i => hgen1 W₀ (δ i) (hδ i)
  have hrel : ∀ i j, ev (c.φ.app (W₀.ι ''ᵁ ⊤) ((W₀.ι.appIso ⊤).inv (E i j))) =
      ∑ l : Fin c.m, ev (rU (a i l)) * ev (dd (dz l) U₁ (τ j)) := by
    intro i j
    have h1 := hform i ⊤ (s j)
    have h2 : (W₀.ι.appIso ⊤).hom (s j) = W₀.topIso.inv (t j) := Iso.inv_hom_id_apply _ _
    rw [h2] at h1
    have h3 := congrArg ev h1
    have h4 : ev (c.φ.app (W₀.ι ''ᵁ ⊤) ((W₀.ι.appIso ⊤).inv (E i j))) =
        ev (∑ l : Fin c.m, rU (a i l) * dd (dz l) U₁ (τ j) +
          ∑ k, rU (e i k) * dd (dℓ (b k)) U₁ (τ j)) := h3
    rw [h4, map_add, map_sum, map_sum]
    have h5 : ∀ k, ev (rU (e i k) * dd (dℓ (b k)) U₁ (τ j)) = 0 := by
      intro k
      have h6 : ev (dd (dℓ (b k)) U₁ (τ j)) = 0 :=
        hcent (b k) (dℓ (b k)) (hdℓ4 (b k)) (hdℓ3 (b k)) U₁ hxU₁ (τ j)
      rw [map_mul, h6, mul_zero]
    rw [Finset.sum_eq_zero (fun k _ => h5 k), add_zero]
    exact Finset.sum_congr rfl (fun l _ => map_mul ev _ _)
  let A : Matrix (Fin n) (Fin c.m) (c.U.residueField x) := Matrix.of fun i l => ev (rU (a i l))
  let J : Matrix (Fin c.m) (Fin n) (c.U.residueField x) :=
    Matrix.of fun l j => ev (dd (dz l) U₁ (τ j))
  let Φ : Γ(W₀.toScheme, ⊤) →+* c.U.residueField x :=
    ((W₀.ι.appIso ⊤).inv ≫ c.φ.app (W₀.ι ''ᵁ ⊤) ≫ c.U.evaluation U₁ x hxU₁).hom
  have hΦE : Φ.mapMatrix E = A * J := by
    ext i j
    rw [Matrix.mul_apply]
    exact hrel i j
  have hxφ : c.φ.base x ∈ (W₀.ι ''ᵁ ⊤ : W.Opens) := hxU₁
  have hdetA : (A * J).det ≠ 0 := by
    rw [← hΦE, ← RingHom.map_det]
    intro h0
    apply hdet
    have h1 : c.U.evaluation U₁ x hxU₁ (c.φ.app (W₀.ι ''ᵁ ⊤)
        ((W₀.ι.appIso ⊤).inv (Matrix.det E))) = 0 := h0
    rw [evaluation_app_eq_zero_iff c.φ _ x hxφ] at h1
    rw [appIso_inv_eq, evaluation_res (W₀.ι_image_le ⊤) _ hxφ] at h1
    exact (evaluation_eq_zero_congr _ hxw _ hw).1 h1
  obtain ⟨σ, hσinj, hσdet⟩ := exists_rows_det_ne_zero A J hdetA
  have hn : n ≤ c.m := by simpa using Fintype.card_le_of_injective σ hσinj
  -- rebase the derivations over the model
  choose dz' hdz' using fun l : Fin c.m => exists_rebase c (dz l) (fun q => hdz2 l q)
  have hdz'1 : ∀ j l : Fin c.m,
      dd (dz' j) ⊤ (c.ψ.appTop (AffineSpace.coord (chartBase c) ⟨l⟩)) =
        if j = l then (1 : Γ(c.U, ⊤)) else 0 := by
    intro j l
    exact (hdz' j ⊤ (c.ψ.appTop (AffineSpace.coord (chartBase c) ⟨l⟩))).trans (hdz1 j l)
  have hsτ : ∀ j, s j = W.presheaf.map (homOfLE (W₀.ι_image_le ⊤)).op (t j) := by
    intro j
    show (W₀.ι.appIso ⊤).inv (W₀.topIso.inv (t j)) = _
    rw [appIso_inv_eq]
    exact congrArg _ (Iso.inv_hom_id_apply _ _)
  have hτ : ∀ j, c.U.evaluation U₁ x hxU₁ (τ j) = 0 := by
    intro j
    show c.U.evaluation (c.φ ⁻¹ᵁ (W₀.ι ''ᵁ ⊤)) x hxU₁ (c.φ.app (W₀.ι ''ᵁ ⊤) (s j)) = 0
    rw [evaluation_app_eq_zero_iff c.φ _ x hxφ, hsτ, evaluation_res (W₀.ι_image_le ⊤) _ hxφ]
    exact (evaluation_eq_zero_congr _ hxw _ hw).2 (ht j)
  have hdet₀ : (Matrix.of fun p q =>
      c.U.evaluation U₁ x hxU₁ (dd (dz' (σ p)) U₁ (τ q))).det ≠ 0 := by
    have : (Matrix.of fun p q => c.U.evaluation U₁ x hxU₁ (dd (dz' (σ p)) U₁ (τ q))) =
        J.submatrix σ id := by
      ext p q
      show ev (dd (dz' (σ p)) U₁ (τ q)) = ev (dd (dz (σ p)) U₁ (τ q))
      rw [show dd (dz' (σ p)) U₁ (τ q) = dd (dz (σ p)) U₁ (τ q) from hdz' (σ p) U₁ (τ q)]
    rw [this]
    exact hσdet
  obtain ⟨X', σ', hσ'o, ψ', hψ'et, x', hx', hψ'π, hσ'x, hgerm⟩ :=
    exists_new_chart_data hn c.ψ dz' hdz'1 x U₁ hxU₁ τ hτ σ hσinj hdet₀
  haveI := hσ'o
  let c'' : ToroidalChartOverBase sB DB f DW w :=
    { c with
      U := X'
      φ := σ' ≫ c.φ
      etale_φ := inferInstance
      mem_range := ⟨x', by
        show c.φ.base (σ'.base x') = w
        rw [hσ'x]
        exact hxw⟩
      range_subset := by
        rintro _ ⟨z, rfl⟩
        exact c.range_subset ⟨σ'.base z, rfl⟩
      ψ := ψ'
      etale_ψ := hψ'et
      pr_comp_ψ := by
        rw [← Category.assoc, hψ'π]
        simp only [Category.assoc]
        rw [c.pr_comp_ψ]
      comap_eq := by
        rw [Scheme.IdealSheafData.comap_comp, c.comap_eq, ← Scheme.IdealSheafData.comap_comp,
          ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
        congr 1
        rw [← Category.assoc ψ', hψ'π]
        simp only [Category.assoc] }
  have hxw'' : c''.φ.base x' = w := by
    show c.φ.base (σ'.base x') = w
    rw [hσ'x]
    exact hxw
  unfold IsRelativeParameters
  refine ⟨c'', x', hxw'', hn, fun i => ⟨?_, (hgerm i).2⟩⟩
  refine Eq.trans ?_ (hgerm i).1.symm
  have hxO : x' ∈ c''.φ ⁻¹ᵁ W₀ := by
    show c''.φ.base x' ∈ (W₀ : Set W)
    rw [hxw'']
    exact hw
  rw [← germ_app_eq_rho c''.φ x' hxw'' W₀ hw hxO (t i)]
  have e2 : c''.φ.app W₀ (t i) = σ'.app (c.φ ⁻¹ᵁ W₀) (c.φ.app W₀ (t i)) := rfl
  rw [e2]
  have hxO' : σ'.base x' ∈ c.φ ⁻¹ᵁ W₀ := hxO
  have e3 := Scheme.Hom.germ_stalkMap_apply σ' (c.φ ⁻¹ᵁ W₀) x' hxO' (c.φ.app W₀ (t i))
  refine e3.symm.trans (congrArg (σ'.stalkMap x').hom ?_)
  show c.U.presheaf.germ (c.φ ⁻¹ᵁ W₀) (σ'.base x') hxO' (c.φ.app W₀ (t i)) =
    c.U.presheaf.germ (c.φ ⁻¹ᵁ (W₀.ι ''ᵁ ⊤)) (σ'.base x') hx' (c.φ.app (W₀.ι ''ᵁ ⊤) (s i))
  rw [hsτ i, app_res c.φ (W₀.ι_image_le ⊤) (t i)]
  exact (c.U.presheaf.germ_res_apply (homOfLE _) (σ'.base x') hx' _).symm

end MMP
