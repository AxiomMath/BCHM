module
public import MMP.RingTheory.Henselian.FaithfullyFlatOfIsHenselization
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.Normal
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.RingTheory.Henselian.HenselizationNormalDomain

/-!
# Monomials are nonzero in the henselization of a toroidal chart

Let `f : W ⟶ B` be a morphism of schemes over a field `k`, with a divisor `D_B` on `B` and an
ideal sheaf `D_W` on `W`, and let `(V, u, Q, θ, m, φ : U ⟶ W, ψ)` be a toroidal chart of
`(W, D_W, f)` (`ToroidalChartOverBase`), where `ψ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is étale. For
`q ∈ Q` write `ψ^* χ^q` for the pullback along `ψ` and the projection `M ⟶ 𝔸_Q` of the monomial
`χ^q ∈ k[Q]`. Let `x ∈ U`, and let `𝒪^h_{W, φ x}` and `𝒪^h_{U, x}` be henselizations of the local
rings. Then `𝒪^h_{W, φ x}` is a noetherian normal domain, and for every `q ∈ Q` the image of
`ψ^* χ^q` in `𝒪^h_{U, x}` is nonzero.

## Main results

* `ToroidalChartOverBase.isNoetherianRing_and_isDomain_and_isIntegrallyClosed_and_ne_zero`:
  the henselization of `𝒪_{W, φ x}` is a noetherian normal domain and the monomials `ψ^* χ^q` are
  nonzero in the henselization of `𝒪_{U, x}`.

## Implementation notes

* As in `ToroidalChartOverBase.exists_addSaturated_eq_comap_span_of_mem_branches`, the
  henselizations are arbitrary local algebras `Hw`, `Hx` satisfying `IsLocalRing.IsHenselization`
  over the stalks.
* Abramovich–Karu state the nonvanishing for an element `χ̄^q ∈ 𝒪^h_{W, w}` whose image under the
  map of henselizations `φ^h` is the image of `ψ^* χ^q`. Since a ring homomorphism maps `0` to `0`,
  this follows from the nonvanishing of the image of `ψ^* χ^q` in `𝒪^h_{U, x}`, so the theorem is
  stated in `𝒪^h_{U, x}` and no map of henselizations is used.
* Abramovich–Karu work at a closed point `w` of a log smooth `W` with a chart at `w` and a closed
  point `x` over `w`. The conclusion holds at every point `x ∈ U` and its image `φ x`, from the
  chart alone: `U` is normal and locally of finite type over `k` (it is étale over the model `M`,
  which is smooth over the normal `𝔸_Q`), the stalk map `𝒪_{W, φ x} → 𝒪_{U, x}` is faithfully
  flat, and `ψ^* χ^q` cannot vanish near `x` because `ψ` and `M ⟶ 𝔸_Q` are open and `χ^q ≠ 0`
  in the domain `k[Q]`. So neither log smoothness, nor closedness of the points, nor an
  algebraically closed `k` is assumed; Abramovich–Karu work over `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v₁ v₂

namespace MMP

section MonomialAux

/-- The base chart morphism `V ⟶ 𝔸^r`. -/
private noncomputable def baseChartMap_aux' {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The structure morphism `𝔸^r ⟶ Spec k`. -/
private noncomputable abbrev affineSpaceToBase_aux' {k : Type u} [Field k] (r : ℕ) :
    Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))

private theorem baseChartMap_comp_aux' {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    baseChartMap_aux' sB V u ≫ affineSpaceToBase_aux' r = V.ι ≫ sB := by
  have h1 : (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) ≫
      CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop := by
    ext x
    simp [MvPolynomial.algebraMap_eq]
  dsimp only [baseChartMap_aux', affineSpaceToBase_aux']
  rw [Category.assoc]
  erw [← Spec.map_comp]
  erw [h1]
  rw [Spec.map_comp]
  exact (by
    intro X R s
    rw [← Scheme.toSpecΓ_naturality_assoc]
    simp : ∀ (X : Scheme.{u}) (R : CommRingCat.{u}) (s : X ⟶ Spec R),
      X.toSpecΓ ≫ Spec.map (s.appTop) ≫ Spec.map (Scheme.ΓSpecIso R).inv = s) _ _ _

private theorem locallyOfFiniteType_affineSpaceToBase_aux' {k : Type u} [Field k] (r : ℕ) :
    LocallyOfFiniteType (affineSpaceToBase_aux'.{u} (k := k) r) := by
  rw [affineSpaceToBase_aux', HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.2 inferInstance

private theorem locallyOfFiniteType_ι_comp_aux' {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V))
    {DB : Mori.Divisor B} {b : B}
    (hV : IsBaseChart sB DB b V u) : LocallyOfFiniteType (V.ι ≫ sB) := by
  haveI : Smooth (baseChartMap_aux' sB V u) := hV.smooth
  rw [← baseChartMap_comp_aux' sB V u]
  haveI h1 : LocallyOfFinitePresentation (baseChartMap_aux' sB V u) := inferInstance
  haveI h1' : LocallyOfFiniteType (baseChartMap_aux' sB V u) := inferInstance
  haveI h2 := locallyOfFiniteType_affineSpaceToBase_aux'.{u} (k := k) r
  exact locallyOfFiniteType_comp _ _

/-- The source of a toroidal chart is locally of finite type over `k`. -/
private theorem ToroidalChartOverBase.locallyOfFiniteType_aux' {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
    LocallyOfFiniteType ((c.φ ≫ f) ≫ sB) := by
  haveI := c.etale_ψ
  haveI := locallyOfFiniteType_ι_comp_aux' sB c.V c.u c.isBaseChart
  haveI : AddMonoid.FG c.Q := inferInstance
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k c.θ))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k c.Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k c.θ).comp_algebraMap
    show ((AddMonoidAlgebra.mapDomainRingHom k c.θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)))).FiniteType
    rw [this]
    exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k c.Q)
  have e := c.pr_comp_ψ
  rw [← e]
  simp only [Category.assoc]
  infer_instance

/-- The stalk of `W` at the image of a point of the source of a toroidal chart is a noetherian
normal domain. -/
private theorem ToroidalChartOverBase.stalk_aux {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (x : c.U) :
    IsNoetherianRing (W.presheaf.stalk (c.φ x)) ∧ IsDomain (W.presheaf.stalk (c.φ x)) ∧
      IsIntegrallyClosed (W.presheaf.stalk (c.φ x)) := by
  haveI := c.etale_φ
  haveI := c.etale_ψ
  haveI := c.locallyOfFiniteType_aux'
  haveI := c.isBaseChart.smooth
  haveI : IsNormal (𝔸(ULift.{u} (Fin c.m); pullback
    (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
        fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
        CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶ Γ(c.V.toScheme, ⊤)))
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))))) :=
    isNormal_affineSpace_pullback_of_smooth _ c.θ _
  haveI : IsNormal c.U := isNormal_of_etale c.ψ
  haveI : IsLocallyNoetherian c.U :=
    LocallyOfFiniteType.isLocallyNoetherian ((c.φ ≫ f) ≫ sB)
  letI : Algebra (W.presheaf.stalk (c.φ x)) (c.U.presheaf.stalk x) :=
    (Scheme.Hom.stalkMap c.φ x).hom.toAlgebra
  haveI : Module.Flat (W.presheaf.stalk (c.φ x)) (c.U.presheaf.stalk x) :=
    Flat.stalkMap c.φ x
  haveI : IsLocalHom (algebraMap (W.presheaf.stalk (c.φ x)) (c.U.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (Scheme.Hom.stalkMap c.φ x).hom)
  haveI : Module.FaithfullyFlat (W.presheaf.stalk (c.φ x)) (c.U.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  haveI : IsDomain (c.U.presheaf.stalk x) := IsNormal.stalk_isDomain x
  haveI : IsIntegrallyClosed (c.U.presheaf.stalk x) := IsNormal.stalk_normal x
  haveI : IsNoetherianRing (c.U.presheaf.stalk x) := inferInstance
  obtain ⟨h1, h2⟩ := isDomain_and_isIntegrallyClosed_of_faithfullyFlat
    (W.presheaf.stalk (c.φ x)) (c.U.presheaf.stalk x)
  exact ⟨Stacks.Depth.FlatLocalFibreRing.isNoetherianRing_of_flat_of_isLocalHom _
    (c.U.presheaf.stalk x), h1, h2⟩

/-- For a flat morphism `ρ : Y ⟶ Spec R` with `R` a domain, the map `R → 𝒪_{Y,y}` is injective. -/
private theorem germ_appTop_injective_aux {R : Type u} [CommRing R] [IsDomain R] {Y : Scheme.{u}}
    (ρ : Y ⟶ Spec (CommRingCat.of R)) [Flat ρ] (y : Y) :
    Function.Injective (fun a : R => Y.presheaf.germ ⊤ y trivial
      (ρ.appTop ((Scheme.ΓSpecIso (.of R)).inv a))) := by
  have h1 : Function.Injective (fun a : R => (Scheme.ΓSpecIso (.of R)).inv a) :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv).1
  haveI : AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of R)) := inferInstance
  have h2 := germ_injective_of_isIntegral (Spec (CommRingCat.of R)) (U := ⊤) (ρ y) trivial
  letI : Algebra ((Spec (CommRingCat.of R)).presheaf.stalk (ρ y)) (Y.presheaf.stalk y) :=
    (Scheme.Hom.stalkMap ρ y).hom.toAlgebra
  haveI : Module.Flat ((Spec (CommRingCat.of R)).presheaf.stalk (ρ y)) (Y.presheaf.stalk y) :=
    Flat.stalkMap ρ y
  haveI : IsLocalHom (algebraMap ((Spec (CommRingCat.of R)).presheaf.stalk (ρ y))
      (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (Scheme.Hom.stalkMap ρ y).hom)
  haveI : Module.FaithfullyFlat ((Spec (CommRingCat.of R)).presheaf.stalk (ρ y))
      (Y.presheaf.stalk y) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have h3 : Function.Injective (Scheme.Hom.stalkMap ρ y).hom :=
    (faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance
  have key : ∀ t, Y.presheaf.germ ⊤ y trivial (ρ.appTop t) =
      (Scheme.Hom.stalkMap ρ y).hom ((Spec (CommRingCat.of R)).presheaf.germ ⊤ (ρ y) trivial t) :=
    fun t => (Scheme.Hom.germ_stalkMap_apply ρ ⊤ y trivial t).symm
  intro a b hab
  apply h1
  apply h2
  apply h3
  simp only at hab ⊢
  rw [key, key] at hab
  exact hab

end MonomialAux

/-- **Monomials are nonzero in the henselization.** Let `c = (V, u, Q, θ, m, φ, ψ)` be a toroidal
chart of `(W, D_W, f)` over a field `k`, `x ∈ U` a point, and `Hw`, `Hx` henselizations of
`𝒪_{W, φ x}` and `𝒪_{U, x}`. Then `Hw` is a noetherian normal domain, and for every `q ∈ Q` the
image of `ψ^* χ^q` in `Hx` is nonzero; hence so is every `χ̄^q ∈ Hw` mapped to it by a ring
homomorphism `Hw → Hx`. -/
@[mmp "lem_tzn1_cb_monomial_nonzerodivisor"]
public theorem ToroidalChartOverBase.isNoetherianRing_and_isDomain_and_isIntegrallyClosed_and_ne_zero
    {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (x : c.U)
    (Hw : Type v₁) [CommRing Hw] [IsLocalRing Hw] [Algebra (W.presheaf.stalk (c.φ x)) Hw]
    [IsLocalRing.IsHenselization (W.presheaf.stalk (c.φ x))
      (IsLocalRing.ResidueField (W.presheaf.stalk (c.φ x))) Hw]
    (Hx : Type v₂) [CommRing Hx] [IsLocalRing Hx] [Algebra (c.U.presheaf.stalk x) Hx]
    [IsLocalRing.IsHenselization (c.U.presheaf.stalk x)
      (IsLocalRing.ResidueField (c.U.presheaf.stalk x)) Hx] :
    -- the projection `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin c.m); _) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))
    -- the image of `ψ^* χ^q` in the henselization `𝒪^h_{U,x}`
    let χ : c.Q → Hx := fun q ↦ algebraMap (c.U.presheaf.stalk x) Hx
      (c.U.presheaf.germ ⊤ x trivial ((c.ψ ≫ prQ).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))))
    IsNoetherianRing Hw ∧ IsDomain Hw ∧ IsIntegrallyClosed Hw ∧ ∀ q : c.Q, χ q ≠ 0 := by
  intro prQ χ
  obtain ⟨h1, h2, h3⟩ := c.stalk_aux x
  haveI := h1
  haveI := h2
  haveI := h3
  obtain ⟨hN, hD, hI⟩ := isNoetherianRing_and_isDomain_and_isIntegrallyClosed_of_isHenselization
    (W.presheaf.stalk (c.φ x)) Hw
  refine ⟨hN, hD, hI, fun q hq => ?_⟩
  haveI := c.etale_ψ
  haveI hu := c.isBaseChart.smooth
  haveI : Smooth (pullback.snd
      (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤)))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _) hu
  haveI hρ : Smooth (c.ψ ≫ prQ) := by
    dsimp only [prQ]
    infer_instance
  haveI : Flat (c.ψ ≫ prQ) := inferInstance
  obtain ⟨hdom, -, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k c.Q
  haveI := hdom
  have hinj := germ_appTop_injective_aux (c.ψ ≫ prQ) x
  haveI : Module.FaithfullyFlat (c.U.presheaf.stalk x) Hx := faithfullyFlat_of_isHenselization
  have hinjH : Function.Injective (algebraMap (c.U.presheaf.stalk x) Hx) :=
    (faithfulSMul_iff_algebraMap_injective _ _).1 inferInstance
  have hq' : algebraMap (c.U.presheaf.stalk x) Hx (c.U.presheaf.germ ⊤ x trivial
      ((c.ψ ≫ prQ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q)))) = algebraMap (c.U.presheaf.stalk x) Hx 0 := by
    rw [map_zero]; exact hq
  have h0 := hinjH hq'
  have h00 : (c.U.presheaf.germ ⊤ x trivial
      ((c.ψ ≫ prQ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (0 : AddMonoidAlgebra k c.Q)))) = 0 := by
    simp
  have := @hinj (AddMonoidAlgebra.of' k c.Q q) 0 (h0.trans h00.symm)
  exact (AddMonoidAlgebra.single_ne_zero.2 one_ne_zero) this

end MMP
