module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange

/-!
# Coherence of the sheaf of logarithmic derivations

Let $(W, D_W, f)$ be a log smooth $B$-scheme (`IsLogSmoothOver`). The $𝒪_W$-module $𝒟_{W/B}$
of logarithmic derivations relative to $B$ (`IsLogDerivation`) is coherent: over every affine
open $Spec A ⊆ W$ lying over an affine open $Spec R ⊆ B$, its module of sections is a finite
$A$-module, and for every affine open $Spec A' ⊆ Spec A$ the restriction map induces an
isomorphism $A' ⊗_A 𝒟_{W/B}(Spec A) ≅ 𝒟_{W/B}(Spec A')$.

## Main results

* `IsLogSmoothOver.logDerivations_coherent`: the sheaf $𝒟_{W/B}$ is coherent.

## Implementation notes

* A section of $𝒟_{W/B}$ over an affine open $Spec A$ is a derivation $δ$ of the open subscheme
  relative to $Spec A ↪ W ⟶ B$ satisfying `IsLogDerivation` for the restriction of $D_W$ to
  $Spec A$, recorded by the $ℤ$-derivation of $A = Γ(W, Spec A)$ it induces on global sections
  through `AlgebraicGeometry.Scheme.Opens.topIso`. The sections of $𝒟_{W/B}$ over $Spec A$ are
  the $A$-span of these derivations, a submodule of `Derivation ℤ A A`.
* Coherence is stated on the affine opens $Spec A$ lying over an affine open of $B$. These form a
  basis of the topology of $W$, and a sheaf of modules whose sections over such opens are finite
  modules compatible with base change to smaller affine opens is coherent.
* The isomorphism $A' ⊗_A 𝒟_{W/B}(Spec A) ≅ 𝒟_{W/B}(Spec A')$ is pinned down by its values on
  $A$: the image of $a' ⊗ δ$ sends the restriction of $a ∈ A$ to $a'$ times the restriction of
  $δ a$. A derivation of $A'$ is determined by these values, since $A → A'$ is étale.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite TensorProduct

universe u

namespace LogDerCoherentAux

section Descent

open KaehlerDifferential

/-- Descent of noetherianity and of finiteness of the Kähler differentials along a finite
jointly surjective family of étale algebras. -/
private theorem desc {R₀ A : Type u} [CommRing R₀] [CommRing A] [Algebra R₀ A]
    {ι : Type u} [Fintype ι] (C : ι → Type u) [∀ j, CommRing (C j)] [∀ j, Algebra A (C j)]
    [∀ j, Algebra R₀ (C j)] [∀ j, IsScalarTower R₀ A (C j)]
    [∀ j, Algebra.Etale A (C j)] [∀ j, IsNoetherianRing (C j)]
    [∀ j, Algebra.FinitePresentation R₀ (C j)]
    (hcov : ∀ p : PrimeSpectrum A, ∃ j, p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (C j)))) :
    IsNoetherianRing A ∧ Module.Finite A Ω[A⁄R₀] := by
  classical
  have hflat : Module.Flat A (∀ j, C j) := by
    have : Module.Flat A (DirectSum ι C) := inferInstance
    exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι C).symm
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap A (∀ j, C j))) := by
    intro p
    obtain ⟨j, q, hq⟩ := hcov p
    refine ⟨(q).comap (Pi.evalRingHom C j), ?_⟩
    rw [← hq]
    rfl
  haveI : Module.FaithfullyFlat A (∀ j, C j) := Module.FaithfullyFlat.of_comap_surjective hsurj
  haveI : Algebra.FormallyEtale A (∀ j, C j) :=
    (Algebra.FormallyEtale.pi_iff C).2 fun j => inferInstance
  haveI : IsNoetherianRing (∀ j, C j) := inferInstance
  haveI : Algebra.FinitePresentation R₀ (∀ j, C j) := Algebra.FinitePresentation.pi C
  refine ⟨?_, ?_⟩
  · have h : IsNoetherian (∀ j, C j) ((∀ j, C j) ⊗[A] A) :=
      isNoetherian_of_linearEquiv
        (TensorProduct.AlgebraTensorModule.rid A (∀ j, C j) (∀ j, C j)).symm
    exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat h
  · haveI : Module.Finite (∀ j, C j) Ω[(∀ j, C j)⁄R₀] := inferInstance
    haveI : Module.Finite (∀ j, C j) ((∀ j, C j) ⊗[A] Ω[A⁄R₀]) :=
      Module.Finite.equiv (tensorKaehlerEquivOfFormallyEtale R₀ A (∀ j, C j)).symm
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (∀ j, C j)

end Descent

section Charts

open CategoryTheory.Limits

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : MMP.Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

private theorem chart_ringHom_fp (c : MMP.ToroidalChartOverBase sB DB f DW w) :
    (AddMonoidAlgebra.mapDomainRingHom k c.θ).FinitePresentation := by
  haveI : AddMonoid.FG c.Q := inferInstance
  have h1 : Algebra.FiniteType k (AddMonoidAlgebra k c.Q) := inferInstance
  have h2 : (algebraMap k (AddMonoidAlgebra k c.Q)).FiniteType :=
    RingHom.finiteType_algebraMap.2 h1
  have h3 : (AddMonoidAlgebra.mapDomainRingHom k c.θ).FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k c.Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k c.θ).comp_algebraMap
    rwa [this]
  haveI : IsNoetherianRing (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) :=
    inferInstanceAs (IsNoetherianRing (MvPolynomial (ULift.{u} (Fin c.r)) k))
  exact (RingHom.FinitePresentation.of_finiteType).1 h3

private theorem chart_lfp (c : MMP.ToroidalChartOverBase sB DB f DW w) :
    LocallyOfFinitePresentation (c.φ ≫ f) := by
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI : LocallyOfFinitePresentation
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2 (chart_ringHom_fp c)
  rw [← c.pr_comp_ψ]
  infer_instance

private instance snd_lft {V X Y : Scheme.{u}} (u : V ⟶ X) (g : Y ⟶ X) [Smooth u] :
    LocallyOfFiniteType (pullback.snd u g) := by
  haveI : LocallyOfFiniteType u := inferInstance
  infer_instance

private theorem lft_chain {U P Z S : Scheme.{u}} {N : Type u} [Finite N] (ψ : U ⟶ 𝔸(N; P))
    [Etale ψ] (a : P ⟶ Z) [LocallyOfFiniteType a] (z : Z ⟶ S) [LocallyOfFiniteType z] :
    LocallyOfFiniteType (ψ ≫ (𝔸(N; P) ↘ P) ≫ a ≫ z) := by
  infer_instance

private theorem chart_isLocallyNoetherian (c : MMP.ToroidalChartOverBase sB DB f DW w) :
    IsLocallyNoetherian c.U := by
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := c.isBaseChart.smooth
  haveI : AddMonoid.FG c.Q := inferInstance
  haveI h1 : Algebra.FiniteType k (AddMonoidAlgebra k c.Q) := inferInstance
  haveI : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k c.Q)))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.2 h1)
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of k)) := inferInstance
  let s : c.U ⟶ Spec (CommRingCat.of k) := c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫
    pullback.snd (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k c.Q)))
  haveI : LocallyOfFiniteType s := lft_chain c.ψ _ _
  exact LocallyOfFiniteType.isLocallyNoetherian s

end Charts

section Cover

open KaehlerDifferential

private theorem comap_primeIdealOf {X Y : Scheme.{u}} (φ : X ⟶ Y) {V : Y.Opens} {W : X.Opens}
    (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ φ ⁻¹ᵁ V) (u : W) :
    PrimeSpectrum.comap (φ.appLE V W h).hom (hW.primeIdealOf u) =
      hV.primeIdealOf ⟨φ u, h u.2⟩ := by
  apply hV.fromSpec.isOpenEmbedding.injective
  rw [hV.fromSpec_primeIdealOf]
  calc hV.fromSpec (PrimeSpectrum.comap (φ.appLE V W h).hom (hW.primeIdealOf u))
      = ((Spec.map (φ.appLE V W h)) ≫ hV.fromSpec).base (hW.primeIdealOf u) := rfl
    _ = (hW.fromSpec ≫ φ).base (hW.primeIdealOf u) := by
      rw [IsAffineOpen.SpecMap_appLE_fromSpec φ hV hW h]
    _ = φ (hW.fromSpec (hW.primeIdealOf u)) := rfl
    _ = φ u := by rw [hW.fromSpec_primeIdealOf u]

private theorem isOpenMap_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) (h : Etale f) :
    IsOpenMap f.base := by
  haveI := h
  haveI : Flat f := inferInstance
  haveI : LocallyOfFinitePresentation f := inferInstance
  haveI : UniversallyOpen f := UniversallyOpen.of_flat f
  exact f.isOpenMap

private theorem primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) (hp : hU.fromSpec p ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec p, hp⟩ = p :=
  hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨hU.fromSpec p, hp⟩)

private theorem fromSpec_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (p : PrimeSpectrum Γ(X, U)) : hU.fromSpec p ∈ U := by
  have h : hU.fromSpec p ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
  rwa [hU.range_fromSpec] at h

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : MMP.Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

private theorem exists_chart_affine_nbhd (hW : MMP.IsLogSmoothOver sB DB f DW)
    (A : W.affineOpens) : ∀ w : A.1, ∃ (c : MMP.ToroidalChartOverBase sB DB f DW w) (u : c.U)
      (C : c.U.Opens), IsAffineOpen C ∧ u ∈ C ∧ C ≤ c.φ ⁻¹ᵁ A.1 ∧ c.φ u = w := by
  intro w
  obtain ⟨c⟩ := hW.nonempty_toroidalChartOverBase w
  obtain ⟨u, hu⟩ := c.mem_range
  have hu' : u ∈ c.φ ⁻¹ᵁ A.1 := by
    change c.φ u ∈ A.1
    rw [show c.φ u = (w : W) from hu]
    exact w.2
  obtain ⟨C, hC, huC, hCsub⟩ := exists_isAffineOpen_mem_and_subset hu'
  exact ⟨c, u, C, hC, huC, hCsub, hu⟩

/-- The ring of sections over an affine open of a log smooth scheme is noetherian, and its Kähler
differentials over the sections of an affine open of the base are finitely generated. -/
private theorem finiteness (hW : MMP.IsLogSmoothOver sB DB f DW) (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) :
    letI : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
    IsNoetherianRing Γ(W, A.1) ∧ Module.Finite Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] := by
  letI : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
  choose c u C haff huC hle hu using exists_chart_affine_nbhd hW A
  let S : A.1 → Set W := fun w => (c w).φ.base '' ((C w : Set (c w).U))
  have hopen : ∀ w, IsOpen (S w) := fun w =>
    isOpenMap_of_etale (c w).φ (c w).etale_φ _ (C w).isOpen
  have hcov : (A.1 : Set W) ⊆ ⋃ w, S w := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, u ⟨x, hx⟩, huC ⟨x, hx⟩, hu ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover A.2.isCompact S hopen hcov
  let C' : t → Type u := fun j => Γ((c j.1).U, C j.1)
  letI : ∀ j : t, Algebra Γ(W, A.1) (C' j) := fun j =>
    ((c j.1).φ.appLE A.1 (C j.1) (hle j.1)).hom.toAlgebra
  letI : ∀ j : t, Algebra Γ(B, R.1) (C' j) := fun j =>
    (algebraMap Γ(W, A.1) (C' j)).comp (algebraMap Γ(B, R.1) Γ(W, A.1)) |>.toAlgebra
  haveI : ∀ j : t, IsScalarTower Γ(B, R.1) Γ(W, A.1) (C' j) := fun j =>
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : ∀ j : t, Algebra.Etale Γ(W, A.1) (C' j) := fun j => by
    have := HasRingHomProperty.appLE @Etale (c j.1).φ (c j.1).etale_φ ⟨A.1, A.2⟩
      ⟨C j.1, haff j.1⟩ (hle j.1)
    exact RingHom.Etale.toAlgebra this
  haveI : ∀ j : t, IsNoetherianRing (C' j) := fun j => by
    haveI := chart_isLocallyNoetherian (c j.1)
    exact IsLocallyNoetherian.component_noetherian ⟨C j.1, haff j.1⟩
  haveI : ∀ j : t, Algebra.FinitePresentation Γ(B, R.1) (C' j) := fun j => by
    have hle' : C j.1 ≤ ((c j.1).φ ≫ f) ⁻¹ᵁ R.1 :=
      (hle j.1).trans (((c j.1).φ).preimage_mono hA)
    haveI := chart_lfp (c j.1)
    have := HasRingHomProperty.appLE @LocallyOfFinitePresentation ((c j.1).φ ≫ f) inferInstance
      ⟨R.1, R.2⟩ ⟨C j.1, haff j.1⟩ hle'
    have e : (((c j.1).φ ≫ f).appLE R.1 (C j.1) hle').hom =
        ((c j.1).φ.appLE A.1 (C j.1) (hle j.1)).hom.comp (f.appLE R.1 A.1 hA).hom := by
      rw [← Scheme.Hom.appLE_comp_appLE (c j.1).φ f R.1 A.1 (C j.1) hA (hle j.1)]
      rfl
    rwa [e] at this
  refine desc (R₀ := Γ(B, R.1)) (A := Γ(W, A.1)) (ι := t) C' ?_
  intro p
  have hpA : A.2.fromSpec p ∈ A.1 := fromSpec_mem A.2 p
  have hx : A.2.fromSpec p ∈ ⋃ i ∈ t, S i := ht hpA
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i, hi, u', hu'C, hu'φ⟩ := hx
  refine ⟨⟨i, hi⟩, (haff i).primeIdealOf ⟨u', hu'C⟩, ?_⟩
  have h1 := comap_primeIdealOf (c i).φ A.2 (haff i) (hle i) ⟨u', hu'C⟩
  have h2 : (A.2.primeIdealOf ⟨(c i).φ u', (hle i) hu'C⟩) = p := by
    have := primeIdealOf_fromSpec A.2 p hpA
    rw [← this]
    congr 1
    exact Subtype.ext hu'φ
  exact h1.trans h2

end Cover

section Main

/-- Restriction of scalars of a derivation to `ℤ`, as an `S`-linear map. -/
private def toInt (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] :
    Derivation R S S →ₗ[S] Derivation ℤ S S where
  toFun d := d.restrictScalars ℤ
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

private theorem mem_range_toInt (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {d : Derivation ℤ S S} (hk : ∀ r : R, d (algebraMap R S r) = 0) :
    d ∈ LinearMap.range (toInt R S) := by
  let d₀ : Derivation R S S :=
    { toLinearMap :=
        { toFun := d
          map_add' := d.map_add
          map_smul' := fun r x => by
            rw [Algebra.smul_def, RingHom.id_apply, Algebra.smul_def]
            have := d.leibniz (algebraMap R S r) x
            rw [hk r] at this
            simpa using this }
      map_one_eq_zero' := d.map_one_eq_zero
      leibniz' := fun a b => d.leibniz a b }
  exact ⟨d₀, rfl⟩

private theorem presheafDerivation_kills {X T : Scheme.{u}} (g : X ⟶ T) (R' : T.Opens)
    (hR : (⊤ : X.Opens) ≤ g ⁻¹ᵁ R')
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (r : Γ(T, R')) :
    δ.d (X := op ⊤) (g.appLE R' ⊤ hR r) = 0 := by
  have := δ.d_map (homOfLE hR).op (g.app R' r)
  have h2 := δ.d_app (X := op R') r
  refine this.trans ?_
  have h3 : δ.d (g.app R' r) = 0 := h2
  rw [h3]
  exact map_zero _

private theorem appLE_topIso {X T : Scheme.{u}} (h : X ⟶ T) (U : X.Opens) {R' : T.Opens}
    (hU : U ≤ h ⁻¹ᵁ R') (hU' : (⊤ : U.toScheme.Opens) ≤ (U.ι ≫ h) ⁻¹ᵁ R') (r : Γ(T, R')) :
    U.topIso.hom ((U.ι ≫ h).appLE R' ⊤ hU' r) = h.appLE R' U hU r := by
  have e1 : (U.ι ≫ h).appLE R' ⊤ hU' = h.appLE R' U hU ≫ U.ι.appLE U ⊤ (by simp) :=
    (Scheme.Hom.appLE_comp_appLE U.ι h R' U ⊤ hU (by simp)).symm
  have e2 : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  rw [e1, e2, CommRingCat.comp_apply]
  exact Iso.inv_hom_id_apply U.topIso _

private theorem finite_of_le_range (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing S] [Module.Finite S (KaehlerDifferential R S)]
    (N : Submodule S (Derivation ℤ S S)) (h : N ≤ LinearMap.range (toInt R S)) :
    Module.Finite S N := by
  haveI : Module.Finite S (KaehlerDifferential R S →ₗ[S] S) := inferInstance
  haveI : Module.Finite S (Derivation R S S) :=
    Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation R S)
  haveI : Module.Finite S (LinearMap.range (toInt R S)) := Module.IsNoetherian.finite S _
  haveI : Module.Finite S (N.comap (LinearMap.range (toInt R S)).subtype) :=
    Module.IsNoetherian.finite S _
  exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe h)

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : MMP.Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

private theorem finite_span (hW : MMP.IsLogSmoothOver sB DB f DW) (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) :
    Module.Finite Γ(W, A.1) (Submodule.span Γ(W, A.1)
      {d : Derivation ℤ Γ(W, A.1) Γ(W, A.1) |
        ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
            (A.1.ι ≫ f).c,
          MMP.IsLogDerivation (DW.comap A.1.ι) δ ∧
            ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}) := by
  letI : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
  obtain ⟨hNoeth, hFin⟩ := finiteness hW R A hA
  haveI : IsNoetherianRing Γ(W, A.1) := hNoeth
  haveI : Module.Finite Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] := hFin
  have hle : Submodule.span Γ(W, A.1)
      {d : Derivation ℤ Γ(W, A.1) Γ(W, A.1) |
        ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
            (A.1.ι ≫ f).c,
          MMP.IsLogDerivation (DW.comap A.1.ι) δ ∧
            ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))} ≤
      LinearMap.range (toInt Γ(B, R.1) Γ(W, A.1)) := by
    rw [Submodule.span_le]
    rintro d ⟨δ, -, hd⟩
    refine mem_range_toInt _ _ fun r => ?_
    haveI : IsAffine A.1.toScheme := A.2
    have hR : (⊤ : A.1.toScheme.Opens) ≤ (A.1.ι ≫ f) ⁻¹ᵁ R.1 := fun x _ => hA x.2
    have h0 := presheafDerivation_kills (A.1.ι ≫ f) R.1 hR δ r
    have h1 := appLE_topIso f A.1 hA hR r
    change d (f.appLE R.1 A.1 hA r) = 0
    rw [hd, ← h1, Iso.hom_inv_id_apply, h0]
    exact map_zero _
  exact finite_of_le_range Γ(B, R.1) Γ(W, A.1) _ hle

private theorem span_congr {f f' : W ⟶ B} {I I' : W.IdealSheafData} (hf : f = f') (hI : I = I')
    (V : W.affineOpens) :
    Submodule.span Γ(W, V.1)
      {d : Derivation ℤ Γ(W, V.1) Γ(W, V.1) |
        ∃ δ : (PresheafOfModulesOfCommRing.unit V.1.toScheme.presheaf).Derivation
            (V.1.ι ≫ f).c,
          MMP.IsLogDerivation (I.comap V.1.ι) δ ∧
            ∀ a, d a = V.1.topIso.hom (δ.d (X := op ⊤) (V.1.topIso.inv a))} =
    Submodule.span Γ(W, V.1)
      {d : Derivation ℤ Γ(W, V.1) Γ(W, V.1) |
        ∃ δ : (PresheafOfModulesOfCommRing.unit V.1.toScheme.presheaf).Derivation
            (V.1.ι ≫ f').c,
          MMP.IsLogDerivation (I'.comap V.1.ι) δ ∧
            ∀ a, d a = V.1.topIso.hom (δ.d (X := op ⊤) (V.1.topIso.inv a))} := by
  subst hf
  subst hI
  rfl

end Main

end LogDerCoherentAux

namespace MMP

/-- **The sheaf of logarithmic derivations is coherent.** Let `(W, D_W, f)` be a log smooth
`B`-scheme and `Spec A ⊆ W` an affine open lying over an affine open `Spec R ⊆ B`. The module
`𝒟_{W/B}(Spec A)` of logarithmic derivations relative to `B` over `Spec A` is a finite `A`-module,
and for every affine open `Spec A' ⊆ Spec A` the map `A' ⊗_A 𝒟_{W/B}(Spec A) → 𝒟_{W/B}(Spec A')`,
`a' ⊗ δ ↦ a' δ|_{Spec A'}`, is an isomorphism. Here the logarithmic derivations over an affine open
are recorded by the derivations they induce on the ring of sections. -/
@[mmp "lem_tzn1_mk_log_derivations_coherent"]
public theorem IsLogSmoothOver.logDerivations_coherent {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (R : B.affineOpens) (A : W.affineOpens)
    (hA : A.1 ≤ f ⁻¹ᵁ R.1) :
    let M : ∀ V : W.affineOpens, Submodule Γ(W, V.1) (Derivation ℤ Γ(W, V.1) Γ(W, V.1)) :=
      fun V ↦ Submodule.span _
        {d | ∃ δ : (PresheafOfModulesOfCommRing.unit V.1.toScheme.presheaf).Derivation
            (V.1.ι ≫ f).c,
          IsLogDerivation (DW.comap V.1.ι) δ ∧
            ∀ a, d a = V.1.topIso.hom (δ.d (X := op ⊤) (V.1.topIso.inv a))}
    Module.Finite Γ(W, A.1) (M A) ∧
      ∀ (A' : W.affineOpens) (hA' : A'.1 ≤ A.1),
        letI : Algebra Γ(W, A.1) Γ(W, A'.1) :=
          (W.presheaf.map (homOfLE hA').op).hom.toAlgebra
        ∃ e : Γ(W, A'.1) ⊗[Γ(W, A.1)] M A ≃ₗ[Γ(W, A'.1)] M A',
          ∀ (a' : Γ(W, A'.1)) (d : M A) (a : Γ(W, A.1)),
            (e (a' ⊗ₜ d) : Derivation ℤ Γ(W, A'.1) Γ(W, A'.1)) (algebraMap _ _ a) =
              a' * algebraMap _ _ ((d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a) := by
  intro M
  refine ⟨LogDerCoherentAux.finite_span hW R A hA, ?_⟩
  intro A' hA'
  have key := hW.exists_linearEquiv_tensorProduct_logDerivations (𝟙 W) R A hA A' hA'
  obtain ⟨e, he⟩ := key
  have hrad : (DW.comap (𝟙 W)).radical = DW := by
    rw [Scheme.IdealSheafData.comap_id]
    haveI := hW.isReduced
    have h1 := Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme DW DW.support rfl
    exact (h1.trans (Scheme.IdealSheafData.vanishingIdeal_support (I := DW))).symm
  have hMU := LogDerCoherentAux.span_congr (Category.id_comp f) hrad A'
  exact ⟨e ≪≫ₗ LinearEquiv.ofEq _ _ hMU, fun a' d a => he a' d a⟩

end MMP
