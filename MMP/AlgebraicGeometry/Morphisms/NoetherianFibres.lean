module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Fibres of morphisms from locally Noetherian schemes

Let `π : X ⟶ U` be a morphism of schemes with `X` locally Noetherian. For every point `u : U`,
the scheme-theoretic fibre `π.fiber u = X ×_U Spec κ(u)` is again locally Noetherian. No
finiteness hypothesis on `π` is needed.

The proof reduces to rings. If `S` is a Noetherian `R`-algebra and `𝔭` is a prime of `R`, then
`κ(𝔭) ⊗[R] S` is a quotient of the localization of `S` at the image of `R \ 𝔭`, so it is
Noetherian. This settles the case `Spec S ⟶ Spec R`. For a morphism `X ⟶ Spec R`, the fibre is
covered by the fibres of the restrictions of `π` to the affine opens of `X`. In general, `u`
lies in an affine open `V ⊆ U`, and the fibre of `π` over `u` is the fibre of `π⁻¹ V ⟶ V`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isLocallyNoetherian_fiber`: if `X` is locally Noetherian, then
  every fibre of a morphism `π : X ⟶ U` is locally Noetherian. This is an instance.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The fibre `κ(𝔭) ⊗[R] S` of a Noetherian `R`-algebra `S` is Noetherian, being a quotient of a
localization of `S`. -/
private theorem isNoetherianRing_fiber {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing S] (p : Ideal R) [p.IsPrime] : IsNoetherianRing (p.Fiber S) := by
  have := IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid S p.primeCompl)
    (Localization (Algebra.algebraMapSubmonoid S p.primeCompl)) inferInstance
  exact isNoetherianRing_of_ringEquiv _ (Ideal.Fiber.algEquivQuotient p).toRingEquiv.symm

/-- The fibres of a morphism `Spec S ⟶ Spec R` with `S` Noetherian are locally Noetherian. -/
private theorem isLocallyNoetherian_fiber_of_spec {R S : CommRingCat.{u}} [IsNoetherianRing S]
    (f : Spec S ⟶ Spec R) (p : PrimeSpectrum R) : IsLocallyNoetherian (f.fiber p) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  letI := φ.hom.toAlgebra
  have := isNoetherianRing_fiber (S := S) p.asIdeal
  exact isLocallyNoetherian_of_isOpenImmersion (Y := Spec (.of (p.asIdeal.Fiber S)))
    (Spec.fiberToSpecResidueFieldIso R S p).hom.left

/-- The fibres of a morphism `X ⟶ Spec R` from a locally Noetherian scheme are locally
Noetherian: the fibre is covered by the fibres of the restrictions to affine opens of `X`. -/
private theorem isLocallyNoetherian_fiber_of_affine {X : Scheme.{u}} [IsLocallyNoetherian X]
    {R : CommRingCat.{u}} (π : X ⟶ Spec R) (p : PrimeSpectrum R) :
    IsLocallyNoetherian (π.fiber p) := by
  rw [isLocallyNoetherian_iff_openCover (X.affineCover.pullback₂ (π.fiberι p))]
  intro i
  have : IsNoetherianRing _ := isLocallyNoetherian_Spec.mp <|
    @isLocallyNoetherian_of_isOpenImmersion _ _ (X.affineCover.f i) (X.affineCover.map_prop i) _
  let e : (X.affineCover.pullback₂ (π.fiberι p)).X i ≅ (X.affineCover.f i ≫ π).fiber p :=
    pullbackRightPullbackFstIso π (Spec R |>.fromSpecResidueField p) (X.affineCover.f i)
  exact @isLocallyNoetherian_of_isOpenImmersion _ _ e.hom inferInstance
    (isLocallyNoetherian_fiber_of_spec (X.affineCover.f i ≫ π) p)

/-- Every fibre of a morphism `π : X ⟶ U` from a locally Noetherian scheme is locally
Noetherian. -/
instance Scheme.Hom.isLocallyNoetherian_fiber {X U : Scheme.{u}} [IsLocallyNoetherian X]
    (π : X ⟶ U) (u : U) : IsLocallyNoetherian (π.fiber u) := by
  obtain ⟨i, v, rfl⟩ := U.affineCover.exists_eq u
  obtain ⟨m, _⟩ : ∃ m : (pullback.snd π (U.affineCover.f i)).fiber v ⟶ π.fiber _, IsIso m :=
    ⟨_, (isPullback_fiberToSpecResidueField_of_isPullback
      (IsPullback.of_hasPullback π (U.affineCover.f i)) v).isIso_fst_of_isIso⟩
  exact @isLocallyNoetherian_of_isOpenImmersion _ _ (inv m) inferInstance
    (isLocallyNoetherian_fiber_of_affine (pullback.snd π (U.affineCover.f i)) v)

end AlgebraicGeometry
