module
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationIso
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.BranchComponents
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Chart
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationBijectiveAux
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
import all MMP.AlgebraicGeometry.Toroidal.RelativeParameters

/-!
# Branches along a submanifold

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) over an algebraically closed field
`k`, and let `H ⊆ W` be a `B`-submanifold (`IsSubmanifoldOverBase`) with ideal sheaf `𝓘_H` and
boundary `D_H = (D_W ∩ H)_red`. For a closed point `x ∈ H`, the henselization of `𝒪_{H,x}` is
`𝒪ʰ_{W,x} / 𝓘_H 𝒪ʰ_{W,x}`, and the branches of `D_H` at `x` (`IdealSheafData.branches`) are the
images `(𝔭 + 𝓘_H) / 𝓘_H` of the branches `𝔭` of `D_W` at `x`.

## Main results

* `IsLogSmoothOver.branches_radical_comap_subschemeι_eq_image_map`: the branches of
  `(D_W.comap H.subschemeι).radical` at a closed point `y` of `H` are the images, under the map of
  henselizations `𝒪ʰ_{W,x} → 𝒪ʰ_{H,y}` induced by the closed immersion, of the branches of `D_W` at
  its image `x`.

## Implementation notes

* The subscheme `H` is its ideal sheaf `H : W.IdealSheafData`, with underlying scheme
  `H.subscheme` and closed immersion `H.subschemeι`; the closed point is a point `y` of
  `H.subscheme`, with image `x = H.subschemeι y` in `W`. The boundary `D_H` is the radical ideal
  sheaf `(D_W.comap H.subschemeι).radical`, as in `IsSubmanifoldOverBase`.
* Henselizations enter as local algebras `Hw`, `Hy` satisfying `IsLocalRing.IsHenselization`, and
  the quotient map `𝒪ʰ_{W,x} → 𝒪ʰ_{W,x} / 𝓘_H = 𝒪ʰ_{H,y}` as any ring homomorphism `π : Hw →+* Hy`
  compatible with the stalk map `𝒪_{W,x} → 𝒪_{H,y}`. By the universal property of henselization
  there is exactly one such `π`, and it is surjective with kernel `𝓘_H Hw` (Stacks Project,
  Tag 05WQ; `isHenselization_quotient_of_le_maximalIdeal`). The image `Ideal.map π 𝔭` is therefore
  the ideal `(𝔭 + 𝓘_H Hw) / 𝓘_H Hw`.
* The proof restricts a toroidal chart of `W` at `x`, in which the generators of `𝓘_H` are the
  first `n` affine coordinates, to a toroidal chart of `H`
  (`ToroidalChartOverBase.exists_chart_subscheme`) and describes the branches on both sides,
  through étale maps and the model of the chart
  (`IsBaseChart.branches_toroidalModel_eq_map_vanishingIdeal`), as the extensions of the reduced
  ideals of the components of `∂𝔸_Q` through one and the same point; the comparison map `π` is
  matched with the chart maps by the uniqueness of maps out of a henselization.
* Abramovich and Karu work over `ℂ` with all schemes of finite type; here `k` is any algebraically
  closed field and the base `B` is locally of finite type over `k`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
* The Stacks Project Authors, *The Stacks Project*, Tag 05WQ.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u v₁ v₂

namespace MMP

section HenselizationAux

open IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R] {Rh : Type*} [CommRing Rh] [IsLocalRing Rh]
  [Algebra R Rh] [IsHenselization R (ResidueField R) Rh]

/-- A local homomorphism from a local ring to a henselian local ring extends along a
henselization. -/
private theorem exists_hom_of_isHenselization {T : Type*} [CommRing T] [IsLocalRing T]
    [HenselianLocalRing T] (f : R →+* T) [IsLocalHom f] :
    ∃ g : Rh →+* T, g.comp (algebraMap R Rh) = f ∧ IsLocalHom g := by
  letI : Algebra R T := f.toAlgebra
  haveI : IsLocalHom (algebraMap R Rh) := IsHenselization.isLocalHom (L := ResidueField R)
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom f)
  have hind := IsHenselization.ind_etale (R := R) (ResidueField R) (Rh := Rh)
  have hres := (IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let g : Rh →ₐ[R] T := HenselianLocalRing.indEtaleAlgHom hind hres
  have hg : IsLocalHom g := HenselianLocalRing.isLocalHom_indEtaleAlgHom hind hres
  refine ⟨g.toRingHom, ?_, ?_⟩
  · ext r
    exact g.commutes r
  · exact (Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_algHom_iff g).1 hg

/-- Two local homomorphisms out of a henselization that agree on the base agree. -/
private theorem hom_ext_of_isHenselization {T : Type*} [CommRing T] [IsLocalRing T]
    [HenselianLocalRing T] (f : R →+* T) [IsLocalHom f] (g g' : Rh →+* T) [IsLocalHom g]
    [IsLocalHom g'] (hg : g.comp (algebraMap R Rh) = f) (hg' : g'.comp (algebraMap R Rh) = f) :
    g = g' := by
  letI : Algebra R T := f.toAlgebra
  haveI : IsLocalHom (algebraMap R Rh) := IsHenselization.isLocalHom (L := ResidueField R)
  haveI : IsLocalHom (algebraMap R T) := inferInstanceAs (IsLocalHom f)
  have hind := IsHenselization.ind_etale (R := R) (ResidueField R) (Rh := Rh)
  have hres := (IsHenselization.residueField_map_bijective (R := R) (Rh := Rh)).2
  let G : Rh →ₐ[R] T := { g with commutes' := fun r => RingHom.congr_fun hg r }
  let G' : Rh →ₐ[R] T := { g' with commutes' := fun r => RingHom.congr_fun hg' r }
  have h1 := HenselianLocalRing.indEtaleAlgHom_unique hind hres G
    ((Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_algHom_iff G).2 ‹IsLocalHom g›)
  have h2 := HenselianLocalRing.indEtaleAlgHom_unique hind hres G'
    ((Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_algHom_iff G').2 ‹IsLocalHom g'›)
  ext x
  exact congrArg (fun φ : Rh →ₐ[R] T => φ x) (h1.trans h2.symm)

end HenselizationAux

/-- A ring isomorphism carries the minimal primes of an ideal to those of its image. -/
private theorem minimalPrimes_map_of_bijective {A B : Type*} [CommRing A] [CommRing B]
    (g : A →+* B) (hg : Function.Bijective g) (I : Ideal A) :
    (Ideal.map g I).minimalPrimes = Ideal.map g '' I.minimalPrimes := by
  ext q
  constructor
  · intro hq
    let e : A ≃+* B := RingEquiv.ofBijective g hg
    have h1 := Helpers_lem_tzn1_cb_branches_monomial.map_mem_minimalPrimes_of_bijective_aux
      (e.symm : B →+* A) e.symm.bijective _ hq
    have h2 : Ideal.map (e.symm : B →+* A) (Ideal.map g I) = I := by
      rw [Ideal.map_map]
      have : (e.symm : B →+* A).comp g = RingHom.id A := by
        ext a; exact e.symm_apply_apply a
      rw [this, Ideal.map_id]
    rw [h2] at h1
    refine ⟨_, h1, ?_⟩
    rw [Ideal.map_map]
    have : g.comp (e.symm : B →+* A) = RingHom.id B := by
      ext b; exact e.apply_symm_apply b
    rw [this, Ideal.map_id]
  · rintro ⟨p, hp, rfl⟩
    exact Helpers_lem_tzn1_cb_branches_monomial.map_mem_minimalPrimes_of_bijective_aux g hg I hp

/-- Branches are carried along an étale morphism by the induced map of henselizations. -/
private theorem branches_comap_eq_image_of_etale {k : Type u} [Field k] [IsAlgClosed k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    (φ : Y ⟶ X) [Etale φ] (hφ : φ ≫ sX = sY) (D : X.IdealSheafData) {y : Y}
    (hy : IsClosed ({y} : Set Y)) {x : X} (hx : φ y = x)
    (Hx : Type v₁) [CommRing Hx] [IsLocalRing Hx] [Algebra (X.presheaf.stalk x) Hx]
    [IsLocalRing.IsHenselization (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) Hx]
    (Hy : Type v₂) [CommRing Hy] [IsLocalRing Hy] [Algebra (Y.presheaf.stalk y) Hy]
    [IsLocalRing.IsHenselization (Y.presheaf.stalk y)
      (IsLocalRing.ResidueField (Y.presheaf.stalk y)) Hy]
    (e : Hx →+* Hy)
    (he : e.comp (algebraMap (X.presheaf.stalk x) Hx) =
      (algebraMap (Y.presheaf.stalk y) Hy).comp
        ((φ.stalkMap y).hom.comp (X.presheaf.stalkCongr (.of_eq hx)).inv.hom)) :
    Function.Bijective e ∧
      IdealSheafData.branches (D.comap φ) y Hy = Ideal.map e '' IdealSheafData.branches D x Hx := by
  subst hx
  have hid : (X.presheaf.stalkCongr (.of_eq (rfl : φ y = φ y))).inv.hom = RingHom.id _ := by
    ext t
    simp [TopCat.Presheaf.stalkCongr]
  rw [hid, RingHom.comp_id] at he
  have hbij : Function.Bijective e :=
    bijective_henselizationMap_of_etale sY sX φ hφ hy Hx Hy e he
  refine ⟨hbij, ?_⟩
  show (Ideal.map (algebraMap _ Hy) (IdealSheafData.stalk (D.comap φ) y)).minimalPrimes = _
  rw [Helpers_lem_tzn1_cb_branches_monomial.stalk_comap_aux, Ideal.map_map, ← he,
    ← Ideal.map_map, minimalPrimes_map_of_bijective e hbij]

/-- The morphism `u : V ⟶ 𝔸^r` of a base chart. -/
private noncomputable abbrev uMapA {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    V.toScheme ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`. -/
private noncomputable abbrev θMapA (k : Type u) [Field k] {r : ℕ} {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) :
    Spec (CommRingCat.of (AddMonoidAlgebra k Q)) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))

/-- The model `V ×_{𝔸^r} 𝔸_Q × 𝔸^m` of a toroidal chart. -/
private noncomputable abbrev modelA {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) : Scheme.{u} :=
  𝔸(ULift.{u} (Fin m); pullback (uMapA sB V u) (θMapA k θ))

/-- The projection of the model to `𝔸_Q`. -/
private noncomputable abbrev prQA {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) :
    modelA sB V u θ m ⟶ Spec (CommRingCat.of (AddMonoidAlgebra k Q)) :=
  (𝔸(ULift.{u} (Fin m); pullback (uMapA sB V u) (θMapA k θ)) ↘ _) ≫
    pullback.snd (uMapA sB V u) (θMapA k θ)

/-- The projection of the model to the base `B`. -/
private noncomputable abbrev prBA {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) : modelA sB V u θ m ⟶ B :=
  (𝔸(ULift.{u} (Fin m); pullback (uMapA sB V u) (θMapA k θ)) ↘ _) ≫
    pullback.fst (uMapA sB V u) (θMapA k θ) ≫ V.ι

/-- The model of a toroidal chart is locally of finite type over `k`. -/
private theorem locallyOfFiniteType_prBA {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u) (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) :
    LocallyOfFiniteType (prBA sB V u θ m ≫ sB) := by
  haveI hsm : Smooth (Helpers_lem_tzn1_cb_branches_monomial.baseChartMap_aux sB V u) :=
    hV.smooth
  have hcomp : Helpers_lem_tzn1_cb_branches_monomial.baseChartMap_aux sB V u ≫
      Helpers_lem_tzn1_cb_branches_monomial.affineSpaceToBase_aux r =
      V.ι ≫ sB := Helpers_lem_tzn1_cb_branches_monomial.baseChartMap_comp_aux sB V u
  haveI : LocallyOfFiniteType (V.ι ≫ sB) := by
    rw [← hcomp]
    haveI h1 : LocallyOfFinitePresentation
      (Helpers_lem_tzn1_cb_branches_monomial.baseChartMap_aux sB V u) := inferInstance
    haveI h1' : LocallyOfFiniteType
      (Helpers_lem_tzn1_cb_branches_monomial.baseChartMap_aux sB V u) := inferInstance
    haveI h2 := Helpers_lem_tzn1_cb_branches_monomial.locallyOfFiniteType_affineSpaceToBase_aux.{u}
      (k := k) r
    exact locallyOfFiniteType_comp _ _
  haveI : AddMonoid.FG Q := inferInstance
  haveI : LocallyOfFiniteType (θMapA k θ) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k θ).comp_algebraMap
    show ((AddMonoidAlgebra.mapDomainRingHom k θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).FiniteType
    rw [this]
    exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k Q)
  show LocallyOfFiniteType (((𝔸(ULift.{u} (Fin m); pullback (uMapA sB V u) (θMapA k θ)) ↘ _) ≫
    pullback.fst (uMapA sB V u) (θMapA k θ) ≫ V.ι) ≫ sB)
  simp only [Category.assoc]
  infer_instance

/-- **Branches in a chart.** Let `φ : Y ⟶ X` and `ψ : Y ⟶ M` be étale with `φ⁻¹ D = ψ⁻¹ ∂M` for
the model `M` of a base chart, and `y ∈ Y` a closed point over `x`. Then the branches of `D` at
`x` are the extensions, along any lift `τ` of the ring map `k[Q] → 𝒪ʰ_{Y,y}` to `𝒪ʰ_{X,x}`, of the
reduced ideals of the components of `∂𝔸_Q` through `ϖ(ψ y)`. -/
private theorem branches_eq_of_chart {k : Type u} [Field k] [IsAlgClosed k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u) (Q : Type u) [AddCommMonoid Q]
    [IsToricAddMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ)
    {X Y : Scheme.{u}} (f' : X ⟶ B) (D : X.IdealSheafData)
    (φ : Y ⟶ X) [Etale φ] (ψ : Y ⟶ modelA sB V u θ m) [Etale ψ]
    (hpr : ψ ≫ prBA sB V u θ m = φ ≫ f')
    (hcomap : D.comap φ = ((monoidToricBoundary k Q).comap (prQA sB V u θ m)).comap ψ)
    {y : Y} (hy : IsClosed ({y} : Set Y)) {x : X} (hx : φ y = x)
    (Hx : Type v₁) [CommRing Hx] [IsLocalRing Hx] [Algebra (X.presheaf.stalk x) Hx]
    [IsLocalRing.IsHenselization (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) Hx]
    (Hy : Type v₂) [CommRing Hy] [IsLocalRing Hy] [Algebra (Y.presheaf.stalk y) Hy]
    [IsLocalRing.IsHenselization (Y.presheaf.stalk y)
      (IsLocalRing.ResidueField (Y.presheaf.stalk y)) Hy]
    (e : Hx →+* Hy)
    (he : e.comp (algebraMap (X.presheaf.stalk x) Hx) =
      (algebraMap (Y.presheaf.stalk y) Hy).comp
        ((φ.stalkMap y).hom.comp (X.presheaf.stalkCongr (.of_eq hx)).inv.hom)) :
    Function.Bijective e ∧ ∀ τ : AddMonoidAlgebra k Q →+* Hx,
      e.comp τ = (algebraMap (Y.presheaf.stalk y) Hy).comp
        ((Y.presheaf.germ ⊤ y trivial).hom.comp
          ((ψ ≫ prQA sB V u θ m).appTop.hom.comp
            (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom)) →
      IdealSheafData.branches D x Hx =
      {𝔭 | ∃ E : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
        Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆
            (monoidToricBoundary k Q).support) E ∧
        prQA sB V u θ m (ψ y) ∈ (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) ∧
        𝔭 = (PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k Q))))).map τ} := by
  haveI hlftM := locallyOfFiniteType_prBA hV Q θ m
  haveI hlft : LocallyOfFiniteType (ψ ≫ prBA sB V u θ m ≫ sB) := by
    haveI : LocallyOfFiniteType ψ := inferInstance
    exact locallyOfFiniteType_comp ψ _
  haveI : HenselianLocalRing Hy :=
    IsLocalRing.IsHenselization.henselian (Y.presheaf.stalk y)
      (IsLocalRing.ResidueField (Y.presheaf.stalk y))
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk y) Hy) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField (Y.presheaf.stalk y))
  obtain ⟨R, _, _, _, hR⟩ := IsLocalRing.exists_isHenselization_residueField
    ((modelA sB V u θ m).presheaf.stalk (ψ y))
  haveI := hR
  obtain ⟨e', he', -⟩ := exists_hom_of_isHenselization (Rh := R)
    ((algebraMap (Y.presheaf.stalk y) Hy).comp (ψ.stalkMap y).hom)
  have hid : ∀ (Z : Scheme.{u}) (z : Z),
      (Z.presheaf.stalkCongr (.of_eq (rfl : z = z))).inv.hom = RingHom.id _ := by
    intro Z z
    ext t
    simp [TopCat.Presheaf.stalkCongr]
  obtain ⟨hbe', hB2⟩ := branches_comap_eq_image_of_etale (prBA sB V u θ m ≫ sB)
    (ψ ≫ prBA sB V u θ m ≫ sB) ψ rfl ((monoidToricBoundary k Q).comap (prQA sB V u θ m)) hy
    (x := ψ y) rfl R Hy e' (by rw [hid, RingHom.comp_id]; exact he')
  obtain ⟨hbe, hB1⟩ := branches_comap_eq_image_of_etale (f' ≫ sB) (ψ ≫ prBA sB V u θ m ≫ sB) φ
    (by rw [← Category.assoc φ f' sB, ← hpr, Category.assoc]) D hy hx Hx Hy e he
  rw [hcomap] at hB1
  refine ⟨hbe, fun τ hτ => ?_⟩
  set σM : AddMonoidAlgebra k Q →+* R :=
    (algebraMap ((modelA sB V u θ m).presheaf.stalk (ψ y)) R).comp
      (((modelA sB V u θ m).presheaf.germ ⊤ (ψ y) trivial).hom.comp
        ((prQA sB V u θ m).appTop.hom.comp
          (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom)) with hσM
  have hmodel : IdealSheafData.branches ((monoidToricBoundary k Q).comap (prQA sB V u θ m))
      (ψ y) R =
      {𝔭 | ∃ E : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
        Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆
            (monoidToricBoundary k Q).support) E ∧
        prQA sB V u θ m (ψ y) ∈ (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) ∧
        𝔭 = (PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k Q))))).map σM} :=
    hV.branches_toroidalModel_eq_map_vanishingIdeal Q θ m (ψ y) R
  have hσ : e'.comp σM = e.comp τ := by
    rw [hτ]
    refine RingHom.ext fun s => ?_
    simp only [hσM, RingHom.comp_apply]
    have h1 := congrArg (fun g => g (((modelA sB V u θ m).presheaf.germ ⊤ (ψ y) trivial).hom
      ((prQA sB V u θ m).appTop.hom ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom s))))
      he'
    simp only [RingHom.comp_apply] at h1
    rw [h1]
    congr 1
    have h2 := Scheme.Hom.germ_stalkMap_apply ψ ⊤ y trivial
      ((prQA sB V u θ m).appTop.hom ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv.hom s))
    rw [h2]
    rfl
  have hinj : ∀ I J : Ideal Hx, Ideal.map e I = Ideal.map e J → I = J := by
    intro I J h
    have := congrArg (Ideal.comap e) h
    rwa [Ideal.comap_map_of_bijective e hbe, Ideal.comap_map_of_bijective e hbe] at this
  have hkey : Ideal.map e '' IdealSheafData.branches D x Hx =
      Ideal.map e' '' IdealSheafData.branches ((monoidToricBoundary k Q).comap
        (prQA sB V u θ m)) (ψ y) R := by
    rw [← hB1, hB2]
  rw [hmodel] at hkey
  ext 𝔭
  constructor
  · intro h𝔭
    have : Ideal.map e 𝔭 ∈ Ideal.map e '' IdealSheafData.branches D x Hx := ⟨𝔭, h𝔭, rfl⟩
    rw [hkey] at this
    obtain ⟨𝔮, ⟨E, hE, haE, rfl⟩, h𝔮⟩ := this
    refine ⟨E, hE, haE, hinj _ _ ?_⟩
    rw [← h𝔮, Ideal.map_map, Ideal.map_map, hσ]
  · rintro ⟨E, hE, haE, rfl⟩
    have : Ideal.map e (Ideal.map τ (PrimeSpectrum.vanishingIdeal
        (E : Set (Spec (.of (AddMonoidAlgebra k Q)))))) ∈
        Ideal.map e' '' {𝔭 | ∃ E : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))),
        Maximal (fun W : IrreducibleCloseds (Spec (.of (AddMonoidAlgebra k Q))) ↦
          (W : Set (Spec (.of (AddMonoidAlgebra k Q)))) ⊆
            (monoidToricBoundary k Q).support) E ∧
        prQA sB V u θ m (ψ y) ∈ (E : Set (Spec (.of (AddMonoidAlgebra k Q)))) ∧
        𝔭 = (PrimeSpectrum.vanishingIdeal (E : Set (Spec (.of (AddMonoidAlgebra k Q))))).map σM} :=
      ⟨_, ⟨E, hE, haE, rfl⟩, by rw [Ideal.map_map, Ideal.map_map, hσ]⟩
    rw [← hkey] at this
    obtain ⟨𝔭', h𝔭', h⟩ := this
    rw [← hinj _ _ h]
    exact h𝔭'

/-- If the stalk-level pullback of a section `s` along `φ` has the germ of `b` at `x`, then `φ^* s`
and `b` agree on an open neighbourhood of `x`. -/
private lemma exists_open_appLE_eq {X W : Scheme.{u}} (φ : X ⟶ W) (U : W.Opens) (x : X)
    (w : W) (hx : φ.base x = w) (hw : w ∈ U) (s : Γ(W, U)) (b : Γ(X, ⊤))
    (h : (φ.stalkMap x).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom
        (W.presheaf.germ U w hw s)) = X.presheaf.germ ⊤ x trivial b) :
    ∃ (N : X.Opens) (_ : x ∈ N) (hN : N ≤ φ ⁻¹ᵁ U),
      φ.appLE U N hN s = X.presheaf.map (homOfLE (le_top : N ≤ ⊤)).op b := by
  subst hx
  have h1 : (W.presheaf.stalkCongr (.of_eq rfl)).inv.hom (W.presheaf.germ U (φ.base x) hw s) =
      W.presheaf.germ U (φ.base x) hw s := by
    simp [TopCat.Presheaf.stalkCongr]
  rw [h1] at h
  have h2 : (φ.stalkMap x).hom (W.presheaf.germ U (φ.base x) hw s) =
      X.presheaf.germ (φ ⁻¹ᵁ U) x hw (φ.app U s) := by
    have := congrArg (fun t => t.hom s) (Scheme.Hom.germ_stalkMap φ U x hw)
    simpa using this
  rw [h2] at h
  obtain ⟨N, hxN, iU, iV, hN⟩ := TopCat.Presheaf.germ_eq X.presheaf x hw
    (show x ∈ (⊤ : X.Opens) from trivial) _ _ h
  refine ⟨N, hxN, leOfHom iU, ?_⟩
  have e1 : iV = homOfLE (le_top : N ≤ ⊤) := Subsingleton.elim _ _
  have e2 : iU = homOfLE (leOfHom iU) := Subsingleton.elim _ _
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.comp_apply]
  rw [e1, e2] at hN
  exact hN

/-- The inverse image of an ideal sheaf generated on an affine open `U` by sections `s_i` is the
ideal sheaf generated by the pull-backs of the `s_i`, when `g` maps into `U`. -/
private lemma comap_eq_ofIdealTop_span_appLE {X W : Scheme.{u}} (g : X ⟶ W) (U : W.affineOpens)
    (H : W.IdealSheafData) {n : ℕ} (s : Fin n → Γ(W, U.1))
    (hs : H.ideal U = Ideal.span (Set.range s)) (hg : (⊤ : X.Opens) ≤ g ⁻¹ᵁ U.1) :
    H.comap g = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span (Set.range fun i => g.appLE U.1 ⊤ hg (s i))) := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isAffineOpen H g U V (le_trans le_top hg), hs,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Ideal.map_span]
  congr 1
  rw [← Set.range_comp, ← Set.range_comp]
  congr 1
  funext i
  have h1 := Scheme.Hom.appLE_map g hg (homOfLE (le_top : V.1 ≤ ⊤)).op
  have h2 := congrArg (fun t => t.hom (s i)) h1
  exact h2.symm

private lemma appLE_top_top_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (b : Γ(Y, ⊤))
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) : (f.appLE ⊤ ⊤ e).hom b = f.appTop.hom b := by
  have h1 : X.presheaf.map (homOfLE e).op = 𝟙 _ := by
    have : (homOfLE e).op = 𝟙 (Opposite.op (⊤ : X.Opens)) := rfl
    rw [this]; exact X.presheaf.map_id _
  rw [Scheme.Hom.appLE, h1]
  rfl

/-- If `φ^* s_i` has the same germ at `x` as `b_i`, and the `s_i` generate `H` on the affine open
`U ∋ φ x`, then `H` pulled back to a small open neighbourhood of `x` is generated by the `b_i`. -/
private lemma exists_open_comap_eq {X W : Scheme.{u}} (φ : X ⟶ W) (U : W.affineOpens)
    (H : W.IdealSheafData) {n : ℕ} (s : Fin n → Γ(W, U.1))
    (hs : H.ideal U = Ideal.span (Set.range s)) (b : Fin n → Γ(X, ⊤)) (x : X) (w : W)
    (hx : φ.base x = w) (hw : w ∈ U.1)
    (h : ∀ i, (φ.stalkMap x).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom
        (W.presheaf.germ U.1 w hw (s i))) = X.presheaf.germ ⊤ x trivial (b i)) :
    ∃ Ux : X.Opens, x ∈ Ux ∧ H.comap (Ux.ι ≫ φ) = Scheme.IdealSheafData.ofIdealTop
      (Ideal.span (Set.range fun i => Ux.ι.appTop (b i))) := by
  choose N hxN hN he using fun i => exists_open_appLE_eq φ U.1 x w hx hw (s i) (b i) (h i)
  have hxU : x ∈ φ ⁻¹ᵁ U.1 := by
    show φ.base x ∈ U.1
    rw [hx]; exact hw
  let Ux : X.Opens := φ ⁻¹ᵁ U.1 ⊓ Finset.univ.inf N
  have hxUx : x ∈ Ux := by
    refine ⟨hxU, ?_⟩
    show x ∈ (Finset.univ.inf N : X.Opens)
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
    simpa using hxN
  have hle : ∀ i, Ux ≤ N i := fun i =>
    inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))
  have hUx : Ux ≤ φ ⁻¹ᵁ U.1 := inf_le_left
  have hg : (⊤ : Ux.toScheme.Opens) ≤ (Ux.ι ≫ φ) ⁻¹ᵁ U.1 := fun y _ => y.2.1
  refine ⟨Ux, hxUx, ?_⟩
  rw [comap_eq_ofIdealTop_span_appLE (Ux.ι ≫ φ) U H s hs hg]
  have key : (fun i => (Ux.ι ≫ φ).appLE U.1 ⊤ hg (s i)) = fun i => Ux.ι.appTop (b i) := by
    funext i
    have e1 := Scheme.Hom.appLE_map φ (hN i) (homOfLE (hle i)).op
    have e2 := congrArg (fun t => t.hom (s i)) e1
    have e3 : φ.appLE U.1 Ux hUx (s i) = X.presheaf.map (homOfLE (le_top : Ux ≤ ⊤)).op (b i) := by
      refine e2.symm.trans ?_
      show X.presheaf.map _ (φ.appLE U.1 (N i) (hN i) (s i)) = _
      rw [he i]
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    have e4 := Scheme.Hom.appLE_comp_appLE Ux.ι φ U.1 Ux ⊤ hUx (le_of_eq (by simp))
    have e5 := congrArg (fun t => t.hom (s i)) e4
    refine e5.symm.trans ?_
    show Ux.ι.appLE Ux ⊤ _ (φ.appLE U.1 Ux hUx (s i)) = _
    rw [e3, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
    exact appLE_top_top_apply Ux.ι (b i) _
  rw [key]

/-- A commutative square of schemes gives a commutative square of stalks, up to the canonical
identifications of stalks at equal points. -/
private theorem stalk_square {P Hs W' Ux' : Scheme.{u}} (φ2 : P ⟶ Hs) (ιH : Hs ⟶ W')
    (ιI : P ⟶ Ux') (φ1 : Ux' ⟶ W') (hsq : φ2 ≫ ιH = ιI ≫ φ1) {y2 : P} {y : Hs}
    (hy : φ2 y2 = y) (hx : φ1 (ιI y2) = ιH y) (t : W'.presheaf.stalk (ιH y)) :
    (φ2.stalkMap y2).hom ((Hs.presheaf.stalkCongr (.of_eq hy)).inv.hom ((ιH.stalkMap y).hom t)) =
      (ιI.stalkMap y2).hom ((φ1.stalkMap (ιI y2)).hom
        ((W'.presheaf.stalkCongr (.of_eq hx)).inv.hom t)) := by
  subst hy
  have h1 := Scheme.Hom.stalkMap_congr_hom (φ2 ≫ ιH) (ιI ≫ φ1) hsq y2
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h1
  have h2 := congrArg (fun g => g.hom t) h1
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  have h3 : (Hs.presheaf.stalkCongr (.of_eq (rfl : φ2 y2 = φ2 y2))).inv.hom = RingHom.id _ := by
    ext t
    simp [TopCat.Presheaf.stalkCongr]
  rw [h3, RingHom.id_apply]
  refine Eq.trans h2 ?_
  rfl

/-- A point over a closed point can be chosen closed in a scheme locally of finite type over a
field. -/
private theorem exists_isClosed_singleton_over {k : Type u} [Field k] {X Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY] (φ : Y ⟶ X) {y : X}
    (hy : IsClosed ({y} : Set X)) (z : Y) (hz : φ z = y) :
    ∃ z' : Y, IsClosed ({z'} : Set Y) ∧ φ z' = y := by
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace sY
  have h1 := JacobsonSpace.closure_inter_closedPoints (X := Y) (Z := closure {z}) isClosed_closure
  have hz1 : z ∈ closure (closure ({z} : Set Y) ∩ closedPoints Y) := by
    rw [h1]; exact subset_closure rfl
  have hne : (closure ({z} : Set Y) ∩ closedPoints Y).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hz1
    exact hz1
  obtain ⟨z', hz'cl, hz'closed⟩ := hne
  refine ⟨z', mem_closedPoints_iff.1 hz'closed, ?_⟩
  have h2 : φ z' ∈ closure ({φ z} : Set X) :=
    map_mem_closure φ.continuous hz'cl
      (fun a ha => by rw [Set.mem_singleton_iff.1 ha]; exact Set.mem_singleton _)
  rwa [hz, hy.closure_eq] at h2

private theorem exists_comp_eq_of_bijective {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (e : A →+* B) (he : Function.Bijective e) (σ : C →+* B) : ∃ τ : C →+* A, e.comp τ = σ := by
  refine ⟨((RingEquiv.ofBijective e he).symm : B →+* A).comp σ, ?_⟩
  exact RingHom.ext fun q => (RingEquiv.ofBijective e he).apply_symm_apply (σ q)

/-- **Branches along a submanifold.** Let `(W, D_W, f)` be a log smooth `B`-scheme over an
algebraically closed field `k`, `H` a `B`-submanifold of `W` and `y` a closed point of `H`. If
`Hw`, `Hy` are henselizations of `𝒪_{W, x}` (`x` the image of `y`) and of `𝒪_{H, y}`, and
`π : Hw →+* Hy` is compatible with the stalk map of the closed immersion `H ⟶ W`, then the
branches of `D_H = (D_W ∩ H)_red` at `y` are exactly the images `π(𝔭) Hy = (𝔭 + 𝓘_H) / 𝓘_H` of the
branches `𝔭` of `D_W` at `x`. -/
@[mmp "lem_tzn1_qt_submanifold_branches"]
public theorem IsLogSmoothOver.branches_radical_comap_subschemeι_eq_image_map {k : Type u}
    [Field k] [IsAlgClosed k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} [LocallyOfFiniteType sB]
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW)
    {H : W.IdealSheafData} {n : ℕ} (hH : IsSubmanifoldOverBase sB DB f DW H n)
    {y : H.subscheme} (hy : IsClosed ({y} : Set H.subscheme))
    (Hw : Type v₁) [CommRing Hw] [IsLocalRing Hw]
    [Algebra (W.presheaf.stalk (H.subschemeι y)) Hw]
    [IsLocalRing.IsHenselization (W.presheaf.stalk (H.subschemeι y))
      (IsLocalRing.ResidueField (W.presheaf.stalk (H.subschemeι y))) Hw]
    (Hy : Type v₂) [CommRing Hy] [IsLocalRing Hy] [Algebra (H.subscheme.presheaf.stalk y) Hy]
    [IsLocalRing.IsHenselization (H.subscheme.presheaf.stalk y)
      (IsLocalRing.ResidueField (H.subscheme.presheaf.stalk y)) Hy]
    (π : Hw →+* Hy)
    (hπ : π.comp (algebraMap (W.presheaf.stalk (H.subschemeι y)) Hw) =
      (algebraMap (H.subscheme.presheaf.stalk y) Hy).comp (H.subschemeι.stalkMap y).hom) :
    IdealSheafData.branches (DW.comap H.subschemeι).radical y Hy =
      Ideal.map π '' IdealSheafData.branches DW (H.subschemeι y) Hw := by
  have hxmem : H.subschemeι.base y ∈ H.support := by
    have h0 : H.subschemeι y ∈ Set.range H.subschemeι := ⟨y, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at h0
    exact h0
  unfold IsSubmanifoldOverBase at hH
  obtain ⟨U, hw, s, hrel, hid⟩ := hH _ hxmem
  unfold IsRelativeParameters at hrel
  obtain ⟨c, x', hx', hn, hgerm⟩ := hrel
  obtain ⟨Ux, hxU, hcomap⟩ := exists_open_comap_eq c.φ U H s hid
    (fun i => c.ψ.appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)) x' _ hx' hw
    (fun i => (hgerm i).1)
  obtain ⟨φH, ψH, h1, h2, h3, hE, hmem', hrange, hEψ, hpr, hcomap'⟩ :=
    ToroidalChartOverBase.exists_chart_subscheme H y c x' hx' Ux hxU hn hcomap
  haveI := hE
  haveI := hEψ
  haveI := c.etale_φ
  haveI := c.etale_ψ
  obtain ⟨y2', hy2'⟩ := hmem'
  haveI hlftY2 : LocallyOfFiniteType
      (ψH ≫ prBA sB c.V c.u c.θ (c.m - n) ≫ sB) := by
    haveI := locallyOfFiniteType_prBA c.isBaseChart c.Q c.θ (c.m - n)
    exact locallyOfFiniteType_comp ψH _
  obtain ⟨y2, hy2c, hy2⟩ := exists_isClosed_singleton_over
    (ψH ≫ prBA sB c.V c.u c.θ (c.m - n) ≫ sB) φH hy y2' hy2'
  have hx1c : IsClosed ({(H.comap (Ux.ι ≫ c.φ)).subschemeι y2} : Set Ux) := by
    have hce : Topology.IsClosedEmbedding (H.comap (Ux.ι ≫ c.φ)).subschemeι :=
      Scheme.Hom.isClosedEmbedding _
    have := hce.isClosedMap _ hy2c
    rwa [Set.image_singleton] at this
  have hx1 : (Ux.ι ≫ c.φ) ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2) = H.subschemeι y := by
    have key := congrArg (fun g : (H.comap (Ux.ι ≫ c.φ)).subscheme ⟶ W => g y2) h1
    simp only [Scheme.Hom.comp_apply] at key
    rw [hy2] at key
    exact key.symm
  obtain ⟨H1, _, _, _, hH1⟩ := IsLocalRing.exists_isHenselization_residueField
    (Ux.toScheme.presheaf.stalk ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2))
  haveI := hH1
  obtain ⟨H2, _, _, _, hH2⟩ := IsLocalRing.exists_isHenselization_residueField
    ((H.comap (Ux.ι ≫ c.φ)).subscheme.presheaf.stalk y2)
  haveI := hH2
  haveI : HenselianLocalRing H1 :=
    IsLocalRing.IsHenselization.henselian
      (Ux.toScheme.presheaf.stalk ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2))
      (IsLocalRing.ResidueField (Ux.toScheme.presheaf.stalk ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2)))
  haveI : HenselianLocalRing H2 :=
    IsLocalRing.IsHenselization.henselian
      ((H.comap (Ux.ι ≫ c.φ)).subscheme.presheaf.stalk y2)
      (IsLocalRing.ResidueField ((H.comap (Ux.ι ≫ c.φ)).subscheme.presheaf.stalk y2))
  haveI : IsLocalHom (algebraMap
      (Ux.toScheme.presheaf.stalk ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2)) H1) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField (Ux.toScheme.presheaf.stalk
        ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2)))
  haveI : IsLocalHom (algebraMap ((H.comap (Ux.ι ≫ c.φ)).subscheme.presheaf.stalk y2) H2) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField ((H.comap (Ux.ι ≫ c.φ)).subscheme.presheaf.stalk y2))
  obtain ⟨e1, he1, hl1⟩ := exists_hom_of_isHenselization (Rh := Hw)
    ((algebraMap _ H1).comp (((Ux.ι ≫ c.φ).stalkMap
      ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2)).hom.comp
        (W.presheaf.stalkCongr (.of_eq hx1)).inv.hom))
  obtain ⟨e2, he2, hl2⟩ := exists_hom_of_isHenselization (Rh := Hy)
    ((algebraMap _ H2).comp ((φH.stalkMap y2).hom.comp
        (H.subscheme.presheaf.stalkCongr (.of_eq hy2)).inv.hom))
  obtain ⟨ℓ, hℓ, hlℓ⟩ := exists_hom_of_isHenselization (Rh := H1)
    ((algebraMap _ H2).comp ((H.comap (Ux.ι ≫ c.φ)).subschemeι.stalkMap y2).hom)
  have hpr1 : (Ux.ι ≫ c.ψ) ≫ prBA sB c.V c.u c.θ c.m = (Ux.ι ≫ c.φ) ≫ f := by
    simpa only [Category.assoc] using congrArg (fun g => Ux.ι ≫ g) c.pr_comp_ψ
  have hcomap1 : DW.comap (Ux.ι ≫ c.φ) =
      ((monoidToricBoundary k c.Q).comap (prQA sB c.V c.u c.θ c.m)).comap (Ux.ι ≫ c.ψ) := by
    rw [Scheme.IdealSheafData.comap_comp, c.comap_eq, ← Scheme.IdealSheafData.comap_comp]
  obtain ⟨hbe1, hBW⟩ := branches_eq_of_chart c.isBaseChart c.Q c.θ c.m f DW (Ux.ι ≫ c.φ)
    (Ux.ι ≫ c.ψ) hpr1 hcomap1 hx1c hx1 Hw H1 e1 he1
  obtain ⟨hbe2, hBH⟩ := branches_eq_of_chart c.isBaseChart c.Q c.θ (c.m - n)
    (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical φH ψH hpr hcomap' hy2c hy2 Hy H2 e2 he2
  haveI hπl : IsLocalHom π := by
    haveI : IsLocalHom (algebraMap (H.subscheme.presheaf.stalk y) Hy) :=
      IsLocalRing.IsHenselization.isLocalHom
        (L := IsLocalRing.ResidueField (H.subscheme.presheaf.stalk y))
    exact Helpers_lem_tzn1_cb_henselization_etale.isLocalHom_of_isHenselization_compat
      (R := W.presheaf.stalk (H.subschemeι y)) (H.subschemeι.stalkMap y).hom π hπ
  haveI := hl1
  haveI := hl2
  haveI := hlℓ
  have hF : e2.comp π = ℓ.comp e1 := by
    refine hom_ext_of_isHenselization (R := W.presheaf.stalk (H.subschemeι y)) (Rh := Hw)
      (T := H2)
      ((algebraMap _ H2).comp ((φH.stalkMap y2).hom.comp
        ((H.subscheme.presheaf.stalkCongr (.of_eq hy2)).inv.hom.comp
          (H.subschemeι.stalkMap y).hom))) _ _ ?_ ?_
    · refine RingHom.ext fun t => ?_
      have h1' := RingHom.congr_fun hπ t
      have h2' := RingHom.congr_fun he2 ((H.subschemeι.stalkMap y).hom t)
      simp only [RingHom.comp_apply] at h1' h2' ⊢
      rw [h1', h2']
    · refine RingHom.ext fun t => ?_
      have h1' := RingHom.congr_fun he1 t
      have h2' := RingHom.congr_fun hℓ (((Ux.ι ≫ c.φ).stalkMap
        ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2)).hom
          ((W.presheaf.stalkCongr (.of_eq hx1)).inv.hom t))
      simp only [RingHom.comp_apply] at h1' h2' ⊢
      rw [h1', h2', stalk_square φH H.subschemeι (H.comap (Ux.ι ≫ c.φ)).subschemeι
        (Ux.ι ≫ c.φ) h1 hy2 hx1 t]
  have hmor : ψH ≫ prQA sB c.V c.u c.θ (c.m - n) =
      (H.comap (Ux.ι ≫ c.φ)).subschemeι ≫ (Ux.ι ≫ c.ψ) ≫ prQA sB c.V c.u c.θ c.m := by
    have := congrArg (· ≫ pullback.snd (uMapA sB c.V c.u) (θMapA k c.θ)) h2
    simpa only [Category.assoc] using this
  let σ1 : AddMonoidAlgebra k c.Q →+* H1 :=
    (algebraMap _ H1).comp
      ((Ux.toScheme.presheaf.germ ⊤ ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2) trivial).hom.comp
        (((Ux.ι ≫ c.ψ) ≫ prQA sB c.V c.u c.θ c.m).appTop.hom.comp
          (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv.hom))
  let σ2 : AddMonoidAlgebra k c.Q →+* H2 :=
    (algebraMap _ H2).comp
      (((H.comap (Ux.ι ≫ c.φ)).subscheme.presheaf.germ ⊤ y2 trivial).hom.comp
        ((ψH ≫ prQA sB c.V c.u c.θ (c.m - n)).appTop.hom.comp
          (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv.hom))
  obtain ⟨τ1, hτ1⟩ := exists_comp_eq_of_bijective e1 hbe1 σ1
  obtain ⟨τ2, hτ2⟩ := exists_comp_eq_of_bijective e2 hbe2 σ2
  have hBW' := hBW τ1 hτ1
  have hBH' := hBH τ2 hτ2
  have hS : ℓ.comp σ1 = σ2 := by
    refine RingHom.ext fun q => ?_
    suffices key : ∀ s : Γ(Spec (CommRingCat.of (AddMonoidAlgebra k c.Q)), ⊤),
        ℓ (algebraMap _ H1
          ((Ux.toScheme.presheaf.germ ⊤ ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2) trivial).hom
            (((Ux.ι ≫ c.ψ) ≫ prQA sB c.V c.u c.θ c.m).appTop.hom s))) =
        algebraMap _ H2
          (((H.comap (Ux.ι ≫ c.φ)).subscheme.presheaf.germ ⊤ y2 trivial).hom
            ((ψH ≫ prQA sB c.V c.u c.θ (c.m - n)).appTop.hom s)) from
      key _
    intro s
    have h1' : ℓ (algebraMap _ H1
        ((Ux.toScheme.presheaf.germ ⊤ ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2) trivial).hom
          (((Ux.ι ≫ c.ψ) ≫ prQA sB c.V c.u c.θ c.m).appTop.hom s))) =
        algebraMap _ H2 (((H.comap (Ux.ι ≫ c.φ)).subschemeι.stalkMap y2).hom
          ((Ux.toScheme.presheaf.germ ⊤ ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2) trivial).hom
            (((Ux.ι ≫ c.ψ) ≫ prQA sB c.V c.u c.θ c.m).appTop.hom s))) :=
      RingHom.congr_fun hℓ _
    have h2' : ((H.comap (Ux.ι ≫ c.φ)).subschemeι.stalkMap y2).hom
        ((Ux.toScheme.presheaf.germ ⊤ ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2) trivial).hom
          (((Ux.ι ≫ c.ψ) ≫ prQA sB c.V c.u c.θ c.m).appTop.hom s)) =
        ((H.comap (Ux.ι ≫ c.φ)).subscheme.presheaf.germ ⊤ y2 trivial).hom
          ((H.comap (Ux.ι ≫ c.φ)).subschemeι.appTop.hom
            (((Ux.ι ≫ c.ψ) ≫ prQA sB c.V c.u c.θ c.m).appTop.hom s)) :=
      Scheme.Hom.germ_stalkMap_apply _ ⊤ y2 trivial _
    have h3 : (ψH ≫ prQA sB c.V c.u c.θ (c.m - n)).appTop.hom s =
        (H.comap (Ux.ι ≫ c.φ)).subschemeι.appTop.hom
          (((Ux.ι ≫ c.ψ) ≫ prQA sB c.V c.u c.θ c.m).appTop.hom s) := by
      rw [hmor, Scheme.Hom.comp_appTop]
      rfl
    refine h1'.trans ?_
    rw [h2', h3]
  have hπτ : π.comp τ1 = τ2 := by
    refine RingHom.ext fun q => hbe2.1 ?_
    have a1 := RingHom.congr_fun hF (τ1 q)
    have a2 := RingHom.congr_fun hτ1 q
    have a3 := RingHom.congr_fun hS q
    have a4 := RingHom.congr_fun hτ2 q
    simp only [RingHom.comp_apply] at a1 a2 a3 a4 ⊢
    rw [a1, a2, a3, a4]
  have ha : prQA sB c.V c.u c.θ (c.m - n) (ψH y2) =
      prQA sB c.V c.u c.θ c.m ((Ux.ι ≫ c.ψ) ((H.comap (Ux.ι ≫ c.φ)).subschemeι y2)) := by
    have := congrArg (fun g => g y2) hmor
    simp only [Scheme.Hom.comp_apply] at this
    exact this
  rw [hBH', hBW']
  ext 𝔭
  constructor
  · rintro ⟨E, hE, haE, rfl⟩
    refine ⟨_, ⟨E, hE, ?_, rfl⟩, ?_⟩
    · rw [ha] at haE
      exact haE
    · rw [Ideal.map_map, hπτ]
  · rintro ⟨_, ⟨E, hE, haE, rfl⟩, rfl⟩
    refine ⟨E, hE, ?_, ?_⟩
    · rw [ha]
      exact haE
    · rw [Ideal.map_map, hπτ]

end MMP
