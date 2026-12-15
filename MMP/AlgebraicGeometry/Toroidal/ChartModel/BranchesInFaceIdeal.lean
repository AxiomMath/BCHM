module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.Defs
public import MMP.AlgebraicGeometry.Toric.FaceIdeal
public import MMP.RingTheory.Henselian.HenselizationNormalDomain
public import MMP.RingTheory.Henselian.HenselizationQuotientResidueField
public import MMP.AlgebraicGeometry.Toric.BoundaryPointFace
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranchesAux

/-!
# Branches of the model of a toroidal chart lie in the ideal of the face

Let `(V, u_1, …, u_r)` be a base chart of `(B, D_B)` (`IsBaseChart`), `Q` a toric monoid with a
homomorphism `θ : ℕ^r → Q` and `m ≥ 0`, and let `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` be the model of a
toroidal chart, with boundary `∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m` and projection `ϖ : M → 𝔸_Q`. For a point
`x ∈ M` with image `a = ϖ x`, face `F = F_a` (`faceOfPoint`) and henselization `R = 𝒪^h_{M,x}`,
every branch of `∂M` at `x` (`IdealSheafData.branches`) is contained in the extension `I_F R` of
the face ideal `I_F ⊆ k[Q]` (`faceIdeal`) along `k[Q] → 𝒪_{M,x} → R`.

## Main results

* `IsBaseChart.branches_toroidalModel_le_map_faceIdeal`: every branch of the boundary of the
  model `M` at `x` is contained in `I_{F_{ϖ x}} 𝒪^h_{M,x}`.

## Implementation notes

* The model, its boundary and the projection `ϖ` are written exactly as in `ToroidalChartOverBase`
  and `IsBaseChart.isLogSmoothOver_toroidalModel`.
* The henselization is an arbitrary local `𝒪_{M,x}`-algebra `R` with `IsLocalRing.IsHenselization`,
  as in `IdealSheafData.branches`. The ring map `k[Q] → R` is the global section `χ^q` of
  `Spec k[Q]` pulled back along `ϖ`, taken to its germ at `x` and then to `R`.
* Abramovich–Karu assume `x` closed and work over `ℂ`; here `x` is an arbitrary point and `k` an
  arbitrary field. The conditions on `θ` (injective group completion, no basis vector sent to a
  unit) are not needed and are omitted.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace MMP

section ModelBranchesAux

open Helpers_lem_tzn1_cb_branches_monomial

private theorem ι_mem_boundary_ideal_of_forall_mb {k Q : Type u} [Field k] [AddCommMonoid Q]
    [AddMonoid.FG Q] (r : AddMonoidAlgebra k Q)
    (hr : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      r ∈ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) :
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom r ∈
      (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  unfold monoidToricBoundary
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro x hx
  have hsupp : (isAffineOpen_top (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))).fromSpec x ∈
      ((monoidToricBoundary k Q).support : Set _) := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact hx
  obtain ⟨F, hFc, hFsat, hFne⟩ :=
    exists_addSaturated_ne_top_of_mem_support_monoidToricBoundary k Q _ hsupp
  have hle : Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) ≤
      Ideal.comap (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom x.asIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    have h1 : ¬ (q ∈ (F : Set Q)) := hq
    rw [hFc] at h1
    exact (eval_ne_zero_iff_notMem_aux x ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q q))).not_left.mp h1
  exact hle (hr F hFsat hFne)

private theorem comap_boundary_ideal_le_mb {k Q : Type u} [Field k] [AddCommMonoid Q]
    (F : AddSubmonoid Q) (hne : F ≠ ⊤)
    (hprime : (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)).IsPrime) :
    Ideal.comap (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
      ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩) ≤
      Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) := by
  set P := Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) with hP
  set ι := (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom with hι
  have hbij : Function.Bijective ι := ConcreteCategory.bijective_of_isIso _
  let e : AddMonoidAlgebra k Q ≃+* Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    RingEquiv.ofBijective ι hbij
  let x : Spec Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    ⟨Ideal.comap e.symm.toRingHom P, Ideal.comap_isPrime _ _⟩
  intro r hr
  unfold monoidToricBoundary at hr
  rw [Ideal.mem_comap, Scheme.IdealSheafData.vanishingIdeal_ideal,
    PrimeSpectrum.mem_vanishingIdeal] at hr
  have hxZ : (isAffineOpen_top (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))).fromSpec x ∈
      closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ := by
    refine subset_closure ?_
    obtain ⟨q, hq⟩ : ∃ q, q ∉ F := by
      by_contra hcon
      exact hne (eq_top_iff.2 fun q _ => by_contra fun h => hcon ⟨q, h⟩)
    have hs : ι (AddMonoidAlgebra.of' k Q q) ∈ x.asIdeal := by
      show e.symm.toRingHom (ι (AddMonoidAlgebra.of' k Q q)) ∈ P
      have : e.symm.toRingHom (ι (AddMonoidAlgebra.of' k Q q)) = AddMonoidAlgebra.of' k Q q :=
        e.symm_apply_apply _
      rw [this]
      exact Ideal.subset_span ⟨q, hq, rfl⟩
    rintro ⟨t, ht⟩
    have hu := isUnit_appTop_torus_aux (k := k) q
    have h1 : (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))) ⁻¹ᵁ
        (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen (ι (AddMonoidAlgebra.of' k Q q))
        = ⊤ := by
      rw [Scheme.preimage_basicOpen]
      exact Scheme.basicOpen_of_isUnit _ hu
    have h2 : t ∈ (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (Algebra.GrothendieckAddGroup.of (M := Q))))) ⁻¹ᵁ
        (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen (ι (AddMonoidAlgebra.of' k Q q)) := by
      rw [h1]; trivial
    have h3 : (isAffineOpen_top (Spec (CommRingCat.of (AddMonoidAlgebra k Q)))).fromSpec x ∈
        (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen (ι (AddMonoidAlgebra.of' k Q q)) := by
      rw [← ht]; exact h2
    exact (fromSpec_mem_basicOpen_iff_aux x _).1 h3 hs
  have := hr x hxZ
  have h4 : e.symm.toRingHom (ι r) ∈ P := this
  have h5 : e.symm.toRingHom (ι r) = r := e.symm_apply_apply _
  rwa [h5] at h4

private theorem map_le_of_map_ne_top_mb {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A] (p : Ideal S) [p.IsPrime]
    [IsLocalization.AtPrime A p] (P : Ideal R) (hne : P.map (algebraMap R A) ≠ ⊤) :
    P.map (algebraMap R S) ≤ p := by
  intro s hs
  by_contra hsn
  apply hne
  have hu : IsUnit (algebraMap S A s) :=
    IsLocalization.map_units A (⟨s, hsn⟩ : p.primeCompl)
  have hmem : algebraMap S A s ∈ P.map (algebraMap R A) := by
    have : P.map (algebraMap R A) = (P.map (algebraMap R S)).map (algebraMap S A) := by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    rw [this]
    exact Ideal.mem_map_of_mem _ hs
  exact Ideal.eq_top_of_isUnit_mem _ hmem hu

/-- If `ρ : Y ⟶ Spec R` is smooth and `R / P` is a normal domain, then the local ring of `Y` at a
point where `P` does not generate the unit ideal, modulo `P`, is a noetherian normal domain. -/
private theorem isNoetherianRing_isDomain_isIntegrallyClosed_stalk_quotient_mb {R : Type u}
    [CommRing R] [IsNoetherianRing R] {Y : Scheme.{u}} (ρ : Y ⟶ Spec (CommRingCat.of R))
    [Smooth ρ] (y : Y) (P : Ideal R) [IsDomain (R ⧸ P)] [IsIntegrallyClosed (R ⧸ P)]
    (hne : Ideal.map (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
      (Scheme.ΓSpecIso (.of R)).inv.hom) P ≠ ⊤) :
    IsNoetherianRing (Y.presheaf.stalk y ⧸ Ideal.map
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) P) ∧
    IsDomain (Y.presheaf.stalk y ⧸ Ideal.map
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) P) ∧
    IsIntegrallyClosed (Y.presheaf.stalk y ⧸ Ideal.map
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) P) := by
  obtain ⟨V, hyV, -⟩ := exists_affineOpens_le (x := y) (U := ⊤) trivial
  have hV : IsAffineOpen V.1 := V.2
  obtain ⟨y', rfl⟩ : ∃ y' : V.1, (y' : Y) = y := ⟨⟨y, hyV⟩, rfl⟩
  letI : Algebra R Γ(Y, V.1) :=
    ((Scheme.Hom.appLE ρ ⊤ V.1 le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom).toAlgebra
  haveI : Algebra.Smooth R Γ(Y, V.1) := by
    have h1 := HasRingHomProperty.appLE @Smooth ρ inferInstance ⟨⊤, isAffineOpen_top _⟩ V le_top
    have h2 : ((Scheme.Hom.appLE ρ ⊤ V.1 le_top).hom.comp
        (Scheme.ΓSpecIso (.of R)).inv.hom).Smooth :=
      RingHom.Smooth.comp (RingHom.Smooth.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)) h1
    exact RingHom.smooth_algebraMap.mp h2
  letI : Algebra R (Y.presheaf.stalk (y' : Y)) :=
    ((algebraMap Γ(Y, V.1) (Y.presheaf.stalk (y' : Y))).comp
      (algebraMap R Γ(Y, V.1))).toAlgebra
  haveI : IsScalarTower R Γ(Y, V.1) (Y.presheaf.stalk (y' : Y)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI hloc : IsLocalization.AtPrime (Y.presheaf.stalk (y' : Y)) (hV.primeIdealOf y').asIdeal :=
    hV.isLocalization_stalk y'
  have hσ : (((Y.presheaf.germ ⊤ (y' : Y) trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of R)).inv.hom) = algebraMap R (Y.presheaf.stalk (y' : Y)) := by
    ext t
    change _ = (Y.presheaf.germ V.1 (y' : Y) hyV).hom ((Scheme.Hom.appLE ρ ⊤ V.1 le_top).hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom t))
    exact (germ_appLE (W := ⊤) (U := V.1) ρ le_top _ hyV).symm
  rw [hσ] at hne ⊢
  obtain ⟨hdom, hint⟩ := isDomain_isIntegrallyClosed_quotient_localization_aux
    (R := R) (S := Γ(Y, V.1)) (A := Y.presheaf.stalk (y' : Y)) (hV.primeIdealOf y').asIdeal P
    (map_le_of_map_ne_top_mb (A := Y.presheaf.stalk (y' : Y)) (hV.primeIdealOf y').asIdeal P hne)
  refine ⟨?_, hdom, hint⟩
  haveI : IsNoetherianRing Γ(Y, V.1) := Algebra.FiniteType.isNoetherianRing R _
  haveI : IsNoetherianRing (Y.presheaf.stalk (y' : Y)) :=
    IsLocalization.isNoetherianRing (hV.primeIdealOf y').asIdeal.primeCompl _ inferInstance
  infer_instance

/-- If the quotient of a local ring `A` by `I` is a noetherian normal domain and `I` extends to a
proper ideal of a henselization `Hx` of `A`, then the extension of `I` to `Hx` is prime. -/
private theorem isPrime_map_of_quotient_normal_mb {A : Type u} [CommRing A] [IsLocalRing A]
    (Hx : Type v) [CommRing Hx] [IsLocalRing Hx] [Algebra A Hx]
    [IsLocalRing.IsHenselization A (IsLocalRing.ResidueField A) Hx] (I : Ideal A)
    (hne : I.map (algebraMap A Hx) ≠ ⊤) [IsNoetherianRing (A ⧸ I)] [IsDomain (A ⧸ I)]
    [IsIntegrallyClosed (A ⧸ I)] : (I.map (algebraMap A Hx)).IsPrime := by
  have hI : I ≤ IsLocalRing.maximalIdeal A := by
    refine IsLocalRing.le_maximalIdeal ?_
    rintro rfl
    exact hne (Ideal.map_top _)
  haveI : Nontrivial (A ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal A).ne_top hI)
  haveI : IsLocalRing (A ⧸ I) :=
    .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI : Nontrivial (Hx ⧸ I.map (algebraMap A Hx)) :=
    Ideal.Quotient.nontrivial_iff.mpr hne
  haveI : IsLocalRing (Hx ⧸ I.map (algebraMap A Hx)) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  haveI := isHenselization_quotient (R := A) (Rh := Hx) hI
  obtain ⟨-, hD, -⟩ := isNoetherianRing_and_isDomain_and_isIntegrallyClosed_of_isHenselization
    (A ⧸ I) (Hx ⧸ I.map (algebraMap A Hx))
  exact (Ideal.Quotient.isDomain_iff_prime _).1 hD

private theorem isPrime_map_span_compl_mb {k Q : Type u} [Field k] [AddCommMonoid Q]
    [IsToricAddMonoid Q] {Y : Scheme.{u}} (ρ : Y ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k Q)))
    [Smooth ρ] (y : Y) (R : Type v) [CommRing R] [IsLocalRing R] [Algebra (Y.presheaf.stalk y) R]
    [IsLocalRing.IsHenselization (Y.presheaf.stalk y)
      (IsLocalRing.ResidueField (Y.presheaf.stalk y)) R]
    (F : AddSubmonoid Q) (hF : F.AddSaturated)
    (hne : Ideal.map ((algebraMap (Y.presheaf.stalk y) R).comp
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom))
      (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) ≠ ⊤) :
    (Ideal.map ((algebraMap (Y.presheaf.stalk y) R).comp
      (((Y.presheaf.germ ⊤ y trivial).hom.comp (Scheme.Hom.appTop ρ).hom).comp
        (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom))
      (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))).IsPrime := by
  obtain ⟨-, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  obtain ⟨-, hD, hI⟩ := isDomain_isIntegrallyClosed_quotient_span_compl_of_addSaturated k Q F hF
  haveI := hN
  haveI := hD
  haveI := hI
  rw [← Ideal.map_map] at hne ⊢
  obtain ⟨hN', hD', hI'⟩ := isNoetherianRing_isDomain_isIntegrallyClosed_stalk_quotient_mb ρ y
    (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))
    fun h => hne (by rw [h, Ideal.map_top])
  haveI := hN'
  haveI := hD'
  haveI := hI'
  exact isPrime_map_of_quotient_normal_mb R _ hne

private theorem map_stalk_comap_monoidToricBoundary_mb {k Q : Type u} [Field k] [AddCommMonoid Q]
    {Y : Scheme.{u}} (ρ : Y ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k Q))) (y : Y)
    (R : Type v) [CommRing R] [Algebra (Y.presheaf.stalk y) R] :
    Ideal.map (algebraMap (Y.presheaf.stalk y) R)
      (IdealSheafData.stalk ((monoidToricBoundary k Q).comap ρ) y) =
    Ideal.map ((algebraMap (Y.presheaf.stalk y) R).comp
      ((Y.presheaf.germ ⊤ y trivial).hom.comp
        (ρ.appTop.hom.comp (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom)))
      (Ideal.comap (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
        ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩)) := by
  rw [Helpers_lem_tzn1_cb_branches_monomial.stalk_comap_top_aux]
  set ι : AddMonoidAlgebra k Q →+* Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
  set Ib : Ideal (AddMonoidAlgebra k Q) :=
    Ideal.comap ι ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩)
  have hsurj : Function.Surjective ι := (ConcreteCategory.bijective_of_isIso _).2
  have hJ : Ideal.map ι Ib = (monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩ :=
    Ideal.map_comap_of_surjective ι hsurj _
  rw [← hJ, Ideal.map_map, Ideal.map_map]
  exact congrArg (fun f => Ideal.map f Ib) (RingHom.ext fun t => rfl)

/-- If the point `y` of `Y` maps to a prime `p` of `k[Q]` not containing `χ^q`, then `χ^q` pulls
back to a unit in the stalk at `y`. -/
private theorem isUnit_germ_appTop_of_notMem_mb {k Q : Type u} [Field k] [AddCommMonoid Q]
    {Y : Scheme.{u}} (ρ : Y ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k Q))) (y : Y) (q : Q)
    (h : AddMonoidAlgebra.of' k Q q ∉ (ρ y).asIdeal) :
    IsUnit (Y.presheaf.germ ⊤ y trivial (ρ.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom (AddMonoidAlgebra.of' k Q q)))) := by
  have hmem : ρ y ∈ (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom (AddMonoidAlgebra.of' k Q q)) := by
    rw [basicOpen_eq_of_affine]
    exact (PrimeSpectrum.mem_basicOpen _ _).2 h
  have hmem' : y ∈ Y.basicOpen (ρ.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom (AddMonoidAlgebra.of' k Q q))) := by
    have : y ∈ ρ ⁻¹ᵁ (Spec (CommRingCat.of (AddMonoidAlgebra k Q))).basicOpen
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
          (AddMonoidAlgebra.of' k Q q)) := hmem
    rwa [Scheme.preimage_basicOpen] at this
  exact (Scheme.mem_basicOpen Y _ y (U := ⊤) trivial).1 hmem'

end ModelBranchesAux

/-- **Branches of a chart model lie in the face ideal.** Let `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` be the
model of a toroidal chart built from a base chart `(V, u)`, a toric monoid `Q` and
`θ : ℕ^r → Q`, with boundary `∂M` the preimage of `∂𝔸_Q` under the projection `ϖ : M → 𝔸_Q`.
For a point `x ∈ M` and a henselization `R` of `𝒪_{M,x}`, every branch of `∂M` at `x` is
contained in `I_F R`, where `F = F_{ϖ x}` is the face of `ϖ x` and `I_F` its ideal in `k[Q]`. -/
@[mmp "lem_tzn1_qt_model_branches"]
public theorem IsBaseChart.branches_toroidalModel_le_map_faceIdeal {k : Type u} [Field k]
    {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {b : B} {V : B.Opens}
    {r : ℕ} {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u)
    (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (m : ℕ)
    (x : 𝔸(ULift.{u} (Fin m); pullback
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))))
    (R : Type v) [CommRing R] [IsLocalRing R]
    [Algebra ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x) R]
    [IsLocalRing.IsHenselization ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x)
      (IsLocalRing.ResidueField ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x)) R] :
    -- the projection `ϖ : M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin m); _) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd
        (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
    -- the ring map `k[Q] → 𝒪_{M,x} → R`, `χ^q ↦ ϖ^* χ^q`
    let σ : AddMonoidAlgebra k Q →+* R :=
      (algebraMap ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x) R).comp
        (((𝔸(ULift.{u} (Fin m); _)).presheaf.germ ⊤ x trivial).hom.comp
          (prQ.appTop.hom.comp (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom))
    ∀ 𝔭 ∈ IdealSheafData.branches ((monoidToricBoundary k Q).comap prQ) x R,
      𝔭 ≤ (faceIdeal k Q (prQ x)).map σ := by
  intro prQ σ 𝔭 h𝔭
  haveI : Smooth (pullback.snd
      (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _) hV.smooth
  haveI hρ : Smooth prQ := by dsimp only [prQ]; infer_instance
  haveI := (isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q).2.1
  haveI : AddMonoid.FG Q := inferInstance
  set ι : AddMonoidAlgebra k Q →+* Γ(Spec (CommRingCat.of (AddMonoidAlgebra k Q)), ⊤) :=
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom
  set σ0 : AddMonoidAlgebra k Q →+* ((𝔸(ULift.{u} (Fin m); _)).presheaf.stalk x) :=
    ((𝔸(ULift.{u} (Fin m); _)).presheaf.germ ⊤ x trivial).hom.comp (prQ.appTop.hom.comp ι)
  set Ib : Ideal (AddMonoidAlgebra k Q) :=
    Ideal.comap ι ((monoidToricBoundary k Q).ideal ⟨⊤, isAffineOpen_top _⟩)
  have hI1 : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      Ib ≤ Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ) := fun F hF hne =>
    comap_boundary_ideal_le_mb F hne ((Ideal.Quotient.isDomain_iff_prime _).1
      (isDomain_isIntegrallyClosed_quotient_span_compl_of_addSaturated k Q F hF).2.1)
  have hprime : ∀ F : AddSubmonoid Q, F.AddSaturated → F ≠ ⊤ →
      Ideal.map ((algebraMap _ R).comp σ0)
        (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ)) ≠ ⊤ →
      (Ideal.map ((algebraMap _ R).comp σ0)
        (Ideal.span (AddMonoidAlgebra.of' k Q '' (F : Set Q)ᶜ))).IsPrime :=
    fun F hF _ hne' => isPrime_map_span_compl_mb prQ x R F hF hne'
  have hmin : 𝔭 ∈ (Ideal.map ((algebraMap _ R).comp σ0) Ib).minimalPrimes := by
    rw [show Ideal.map ((algebraMap _ R).comp σ0) Ib = Ideal.map (algebraMap _ R)
      (IdealSheafData.stalk ((monoidToricBoundary k Q).comap prQ) x) from
      (map_stalk_comap_monoidToricBoundary_mb prQ x R).symm]
    exact h𝔭
  obtain ⟨G, hG, hGne, hGeq⟩ :=
    Helpers_lem_tzn1_cb_branches_monomial.exists_face_of_mem_minimalPrimes_aux
      ((algebraMap _ R).comp σ0) Ib hI1 (fun r hr => ι_mem_boundary_ideal_of_forall_mb r hr) hprime 𝔭
      hmin
  have hle : Ideal.span (AddMonoidAlgebra.of' k Q '' (G : Set Q)ᶜ) ≤ faceIdeal k Q (prQ x) := by
    rw [Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    refine Submodule.subset_span ⟨q, ?_, rfl⟩
    intro hqF
    have hunitR : IsUnit ((algebraMap _ R).comp σ0 (AddMonoidAlgebra.of' k Q q)) :=
      (isUnit_germ_appTop_of_notMem_mb prQ x q hqF).map (algebraMap _ R)
    have hmem𝔭 : (algebraMap _ R).comp σ0 (AddMonoidAlgebra.of' k Q q) ∈ 𝔭 := by
      rw [hGeq]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨q, hq, rfl⟩)
    exact h𝔭.1.1.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem𝔭 hunitR)
  rw [hGeq]
  exact Ideal.map_mono hle

end MMP
