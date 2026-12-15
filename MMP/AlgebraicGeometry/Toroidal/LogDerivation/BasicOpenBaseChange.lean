module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange

/-!
# Logarithmic derivations on a basic open

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), `Spec R ⊆ B` and
`Spec A ⊆ f⁻¹(Spec R)` affine opens, and `h ∈ A`. Then the logarithmic derivations relative to `B`
over the basic open `D(h) = Spec A_h` are the localization at `h` of those over `Spec A`: the map
`A_h ⊗_A 𝒟_{W/B}(Spec A) → 𝒟_{W/B}(D(h))`, `c ⊗ δ ↦ c δ|_{D(h)}`, is an isomorphism.

## Main results

* `IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations_basicOpen`: the logarithmic
  derivations relative to `B` over `D(h)` are the base change to `A_h` of those over `Spec A`.

## Implementation notes

* As in `IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations`, a section of `𝒟_{W/B}`
  over an open `V ⊆ W` is a derivation `δ` of the open subscheme relative to `V ↪ W ⟶ B` with
  `IsLogDerivation (D_W.comap V.ι) δ`, and over an affine open it is recorded by the
  `ℤ`-derivation it induces on `Γ(W, V)` through `Scheme.Opens.topIso`.
* The ring `A_h` is `Γ(W, D(h))` with `D(h) = W.basicOpen h`, an `A`-algebra through the
  restriction map; it is a localization of `A` away from `h`
  (`IsAffineOpen.isLocalization_basicOpen`).
* The map `c ⊗ δ ↦ c δ|_{D(h)}` is pinned down by its values on the image of `A`: the image of
  `c ⊗ δ` sends `a|_{D(h)}` to `c · (δ a)|_{D(h)}`. A derivation of the localization `A_h` is
  determined by these values.
* The statement carries an affine open `Spec R ⊆ B` containing `f(Spec A)`, as in
  [Abramovich–Temkin–Włodarczyk].

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite TensorProduct

universe u

namespace MMP

/-- **Logarithmic derivations on a basic open.** Let `(W, D_W, f)` be a log smooth `B`-scheme,
`Spec R ⊆ B` and `Spec A ⊆ f⁻¹(Spec R)` affine opens and `h ∈ A`. Then the map
`A_h ⊗_A 𝒟_{W/B}(Spec A) → 𝒟_{W/B}(D(h))`, `c ⊗ δ ↦ c δ|_{D(h)}`, is an isomorphism. Here the
logarithmic derivations over an affine open are recorded by the derivations they induce on the
ring of sections, and `A_h = Γ(W, D(h))`. -/
@[mmp "lem_tzn1_derivative_ideal_generators_localization"]
public theorem IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations_basicOpen
    {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    (R : B.affineOpens) (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) (h : Γ(W, A.1)) :
    letI : Algebra Γ(W, A.1) Γ(W, W.basicOpen h) :=
      (W.presheaf.map (homOfLE (W.basicOpen_le h)).op).hom.toAlgebra
    let MA : Submodule Γ(W, A.1) (Derivation ℤ Γ(W, A.1) Γ(W, A.1)) := Submodule.span _
      {d | ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
          (A.1.ι ≫ f).c,
        IsLogDerivation (DW.comap A.1.ι) δ ∧
          ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}
    let Mh : Submodule Γ(W, W.basicOpen h)
        (Derivation ℤ Γ(W, W.basicOpen h) Γ(W, W.basicOpen h)) := Submodule.span _
      {d | ∃ δ : (PresheafOfModulesOfCommRing.unit (W.basicOpen h).toScheme.presheaf).Derivation
          ((W.basicOpen h).ι ≫ f).c,
        IsLogDerivation (DW.comap (W.basicOpen h).ι) δ ∧
          ∀ a, d a = (W.basicOpen h).topIso.hom
            (δ.d (X := op ⊤) ((W.basicOpen h).topIso.inv a))}
    ∃ e : Γ(W, W.basicOpen h) ⊗[Γ(W, A.1)] MA ≃ₗ[Γ(W, W.basicOpen h)] Mh,
      ∀ (c : Γ(W, W.basicOpen h)) (d : MA) (a : Γ(W, A.1)),
        (e (c ⊗ₜ d) : Derivation ℤ Γ(W, W.basicOpen h) Γ(W, W.basicOpen h))
            (algebraMap _ _ a) =
          c * algebraMap _ _ ((d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a) := by
  intro MA Mh
  letI inst : Algebra Γ(W, A.1) Γ(W, W.basicOpen h) :=
    (W.presheaf.map (homOfLE (W.basicOpen_le h)).op).hom.toAlgebra
  letI instR : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
  letI instR' : Algebra Γ(B, R.1) Γ(W, W.basicOpen h) :=
    ((algebraMap Γ(W, A.1) Γ(W, W.basicOpen h)).comp
      (algebraMap Γ(B, R.1) Γ(W, A.1))).toAlgebra
  haveI : IsScalarTower Γ(B, R.1) Γ(W, A.1) Γ(W, W.basicOpen h) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨hNoeth, hFin⟩ := LogDerEtaleAux.finiteness hW R A hA
  haveI : IsNoetherianRing Γ(W, A.1) := hNoeth
  haveI : Module.Finite Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] := hFin
  haveI : Module.FinitePresentation Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] :=
    Module.finitePresentation_of_finite _ _
  haveI : IsLocalization.Away h Γ(W, W.basicOpen h) := A.2.isLocalization_basicOpen h
  haveI : Algebra.Etale Γ(W, A.1) Γ(W, W.basicOpen h) :=
    Algebra.Etale.of_isLocalizationAway h
  have hJfg : (DW.ideal A).FG := IsNoetherian.noetherian _
  obtain ⟨e, he⟩ := LogDerEtaleAux.exists_logEquiv Γ(B, R.1) Γ(W, A.1) Γ(W, W.basicOpen h)
    (DW.ideal A) hJfg
  let U : W.affineOpens := ⟨W.basicOpen h, A.2.basicOpen h⟩
  have hU : U.1 ≤ f ⁻¹ᵁ R.1 := (W.basicOpen_le h).trans hA
  have hMA : MA = (LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, A.1) (DW.ideal A)).map
      (LogDerEtaleAux.toInt Γ(B, R.1) Γ(W, A.1)) :=
    LogDerEtaleAux.span_eq_map_toInt _ _ _ _ (LogDerEtaleAux.span_set_eq f R A hA DW)
  have hideal : DW.ideal U =
      (DW.ideal A).map (algebraMap Γ(W, A.1) Γ(W, W.basicOpen h)) :=
    (DW.map_ideal (U := U) (V := A) (W.basicOpen_le h)).symm
  have hr : ∀ r : Γ(B, R.1), f.appLE R.1 U.1 hU r =
      algebraMap Γ(B, R.1) Γ(W, W.basicOpen h) r := fun r => by
    show _ = (W.presheaf.map (homOfLE (W.basicOpen_le h)).op).hom
      ((f.appLE R.1 A.1 hA).hom r)
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
  have hMh : Mh = (LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, W.basicOpen h)
      ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(W, W.basicOpen h)))).map
      (LogDerEtaleAux.toInt Γ(B, R.1) Γ(W, W.basicOpen h)) := by
    refine LogDerEtaleAux.span_eq_map_toInt _ _ _ _ ?_
    refine (LogDerEtaleAux.span_set_eq f R U hU DW).trans ?_
    ext d
    simp only [Set.mem_setOf_eq, hideal, hr]
    exact Iff.rfl
  let eW : MA ≃ₗ[Γ(W, A.1)] LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, A.1) (DW.ideal A) :=
    (LinearEquiv.ofEq _ _ hMA) ≪≫ₗ
      (Submodule.equivMapOfInjective _
        (LogDerEtaleAux.toInt_injective Γ(B, R.1) Γ(W, A.1)) _).symm
  let eU : Mh ≃ₗ[Γ(W, W.basicOpen h)] LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, W.basicOpen h)
      ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(W, W.basicOpen h))) :=
    (LinearEquiv.ofEq _ _ hMh) ≪≫ₗ
      (Submodule.equivMapOfInjective _
        (LogDerEtaleAux.toInt_injective Γ(B, R.1) Γ(W, W.basicOpen h)) _).symm
  have hdW : ∀ d : MA, LogDerEtaleAux.toInt Γ(B, R.1) Γ(W, A.1)
        (eW d : Derivation Γ(B, R.1) Γ(W, A.1) Γ(W, A.1)) =
        (d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) := fun d =>
    congrArg Subtype.val ((Submodule.equivMapOfInjective _
        (LogDerEtaleAux.toInt_injective Γ(B, R.1) Γ(W, A.1))
        (LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, A.1) (DW.ideal A))).apply_symm_apply
      (LinearEquiv.ofEq _ _ hMA d))
  have hdU : ∀ y : LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, W.basicOpen h)
      ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(W, W.basicOpen h))),
      ((eU.symm y : Mh) : Derivation ℤ Γ(W, W.basicOpen h) Γ(W, W.basicOpen h)) =
        LogDerEtaleAux.toInt Γ(B, R.1) Γ(W, W.basicOpen h)
          (y : Derivation Γ(B, R.1) Γ(W, W.basicOpen h) Γ(W, W.basicOpen h)) := fun y => rfl
  refine ⟨(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) eW) ≪≫ₗ e ≪≫ₗ
    eU.symm, ?_⟩
  intro c d a
  simp only [LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply]
  rw [hdU]
  have h1 : ((e (c ⊗ₜ eW d) : LogDerEtaleAux.logSub Γ(B, R.1) Γ(W, W.basicOpen h)
      ((DW.ideal A).map (algebraMap Γ(W, A.1) Γ(W, W.basicOpen h)))) :
      Derivation Γ(B, R.1) Γ(W, W.basicOpen h) Γ(W, W.basicOpen h)) =
      LogDerEtaleAux.derEquiv Γ(B, R.1) Γ(W, A.1) Γ(W, W.basicOpen h)
        (c ⊗ₜ (eW d : Derivation Γ(B, R.1) Γ(W, A.1) Γ(W, A.1))) := he c (eW d)
  have h3 : ((eW d : Derivation Γ(B, R.1) Γ(W, A.1) Γ(W, A.1)) a) =
      (d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a :=
    congrArg (fun D : Derivation ℤ Γ(W, A.1) Γ(W, A.1) => D a) (hdW d)
  show ((e (c ⊗ₜ eW d) : Derivation Γ(B, R.1) Γ(W, W.basicOpen h) Γ(W, W.basicOpen h)))
    (algebraMap _ _ a) = _
  rw [h1, LogDerEtaleAux.derEquiv_tmul, h3]

end MMP
