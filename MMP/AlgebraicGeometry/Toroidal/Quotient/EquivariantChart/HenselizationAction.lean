module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.Neighbourhood
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalActionIffAutomorphisms
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.BranchesInFaceIdeal
public import MMP.RingTheory.Henselian.HenselizationCotangent
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.HenselizationMonomialNeZero
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphismEtaleLocal
public import MMP.AlgebraicGeometry.Morphisms.Etale.HenselizationBijectiveAux
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphismEtaleLocalAux
import all MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphismEtaleLocal

/-!
# The action on the henselization at a fixed point of an equivariant chart neighbourhood

Let a group `k`-scheme `G` act on a log smooth `B`-scheme `(S, D_S, f)`, toroidally at a closed
point `w` (`IsToroidalActionAt`), and let `(S̃, ξ, w̃, V, u, Q, θ, m, ψ₀)` be an equivariant chart
neighbourhood of `w` (`EquivariantChartNeighborhood`). Let `R` be a henselization of `𝒪_{S̃,w̃}`,
with maximal ideal `𝔪_R`, let `𝔞` be the sum of the minimal primes of `𝔡 = 𝓘_{ξ⁻¹(D_S)} R`, let `F`
be the face of the image of `ψ₀(w̃)` in `𝔸_Q`, and for `h ∈ G` let `ρ_h` be the pullback along
`x ↦ h · x` on `𝒪(S̃)`. Then each `ρ_h` induces an automorphism of `R`, and

* (a) this automorphism maps every minimal prime of `𝔡` to itself;
* (b) `[ρ_h y] - [y]` lies in the image `K̄` of `𝔞` in `E = 𝔪_R / 𝔪_R²` for every `y ∈ 𝒪(S̃)`
  vanishing at `w̃`;
* (c) `K̄` is contained in the span `K'` of the classes of the `χ^q`, `q ∈ Q \ F`;
* (d) `R` is a noetherian normal local domain, and the canonical map
  `𝔪_{w̃} / 𝔪_{w̃}² → 𝔪_R / 𝔪_R²` from the cotangent space of `𝒪(S̃)` at `w̃` is bijective.

## Main results

* `EquivariantChartNeighborhood.henselization_action`: the statements (a)–(d).

## Implementation notes

* The conventions are those of `EquivariantChartNeighborhood`. Points of `G` are `k`-points `h`,
  acting on `S̃` by `lift (toUnit _ ≫ h) (𝟙 _) ≫ ModObj.smul`, and `ρ_h` is `appTop` of this
  morphism. The point `w̃` is `w'(∗)`. The henselization is any `𝒪_{S̃,w̃}`-algebra `R` with
  `IsLocalRing.IsHenselization`, as in `IsSimpleActionAt`.
* Since `S̃` is affine, the map `ι : 𝒪(S̃) → R` (the germ at `w̃` followed by `𝒪_{S̃,w̃} → R`)
  determines everything: an endomorphism `σ` of `R` is induced by `ρ_h` when
  `σ ∘ ι = ι ∘ ρ_h`. As `𝒪_{S̃,w̃}` is a localization of `𝒪(S̃)`, this is the same as
  compatibility with the stalk map, and `σ` is then unique. Statement (a) is made for every such
  `σ`. That `K̄` is `σ`-stable follows, since `σ` then fixes `𝔞` and the local `σ` maps `𝔪_R`
  into itself.
* `𝔞` is `sSup (IdealSheafData.branches (D_S.comap ξ) w̃ R)`, which is `⊥` if there are no
  branches, and `𝔞 ⊆ 𝔪_R`. For `x ∈ 𝔪_R` the class `[x]` lies in `K̄` exactly when `x ∈ 𝔞 ⊔ 𝔪_R²`,
  and `K̄ ⊆ K'` exactly when `𝔞 ≤ (χ^q : q ∉ F) R ⊔ 𝔪_R²`, because `R` acts on `E` through its
  residue field. Statements (b) and (c) are written in this form, as in `IsToroidalActionAt`.
* `𝔪_{w̃} ⊆ 𝒪(S̃)` is the preimage of the maximal ideal of `𝒪_{S̃,w̃}`, and the map of cotangent
  spaces in (d) is `Ideal.mapCotangent` for `ι` viewed as a `ℤ`-algebra map; its bijectivity is
  the identification `E = 𝔪_{w̃} / 𝔪_{w̃}²`.
* In [AK00] the group is a finite subgroup `H` of the torus; the statement is made for any
  group `k`-scheme `G`, over any field `k`, since the proof only uses that `w` is fixed and the
  action is toroidal at `w`. That `w` is fixed follows from the fixed point `w̃` over it and the
  equivariance of `ξ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

private theorem residueField_map_stalkMap_surjective_of_point {k : Type u} [Field k]
    {U W : Scheme.{u}} (sU : U ⟶ Spec (.of k)) (sW : W ⟶ Spec (.of k))
    (φ : U ⟶ W) (hφ : φ ≫ sW = sU) (p : Spec (.of k) ⟶ U) (hp : p ≫ sU = 𝟙 _) :
    Function.Surjective
      (IsLocalRing.ResidueField.map (φ.stalkMap (p (IsLocalRing.closedPoint k))).hom) := by
  set x : U := p (IsLocalRing.closedPoint k) with hx
  set α : U.residueField x ⟶ CommRingCat.of k :=
    Scheme.descResidueField (Scheme.stalkClosedPointTo p) with hα
  have hpα : Spec.map α ≫ U.fromSpecResidueField x = p :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k U p
  set a : CommRingCat.of k ⟶ W.residueField (φ x) :=
    Spec.preimage (W.fromSpecResidueField (φ x) ≫ sW) with ha
  have h1 : U.fromSpecResidueField x ≫ sU =
      Spec.map (φ.residueFieldMap x) ≫ Spec.map a := by
    rw [ha, Spec.map_preimage, ← Category.assoc,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, Category.assoc, hφ]
  have h3 : Spec.map α ≫ Spec.map (φ.residueFieldMap x) ≫ Spec.map a = 𝟙 _ := by
    rw [← h1, ← Category.assoc, hpα, hp]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id] at h3
  have h4 : (a ≫ φ.residueFieldMap x) ≫ α = 𝟙 _ := Spec.map_injective h3
  have h5 : ∀ c : k, α (φ.residueFieldMap x (a c)) = c := fun c => by
    have := congrArg (fun t => t c) (congrArg CommRingCat.Hom.hom h4)
    simpa using this
  intro y
  refine ⟨a (α y), ?_⟩
  exact (RingHom.injective α.hom) (h5 (α y))

private theorem bijective_of_etale_of_surj {X X' : Scheme.{u}} (g : X' ⟶ X) [Etale g] {x : X'}
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (g.stalkMap x).hom))
    (Hy : Type u) [CommRing Hy] [IsLocalRing Hy] [Algebra (X.presheaf.stalk (g x)) Hy]
    [IsLocalRing.IsHenselization (X.presheaf.stalk (g x))
      (IsLocalRing.ResidueField (X.presheaf.stalk (g x))) Hy]
    (Hx : Type u) [CommRing Hx] [IsLocalRing Hx] [Algebra (X'.presheaf.stalk x) Hx]
    [IsLocalRing.IsHenselization (X'.presheaf.stalk x)
      (IsLocalRing.ResidueField (X'.presheaf.stalk x)) Hx]
    (E : Hy →+* Hx)
    (hE : E.comp (algebraMap (X.presheaf.stalk (g x)) Hy) =
      (algebraMap (X'.presheaf.stalk x) Hx).comp (g.stalkMap x).hom) :
    Function.Bijective E := by
  letI : Algebra (X.presheaf.stalk (g x)) (X'.presheaf.stalk x) := (g.stalkMap x).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk (g x)) (X'.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap x).hom)
  exact Helpers_lem_tzn1_cb_henselization_etale.bijective_of_isHenselization_of_indEtale
    (indEtale_stalkMap_of_etale g x) hres Hy Hx E hE

/-- Toroidality of an endomorphism descends to an étale cover, for points with trivial residue
extension. -/
private theorem isToroidalEndomorphismAt_of_etale {X X' : Scheme.{u}} (g : X' ⟶ X) [Etale g]
    (D : X.IdealSheafData) (h : X ⟶ X) (h' : X' ⟶ X') (hcomm : h' ≫ g = g ≫ h)
    {x' : X'} (hx' : h' x' = x')
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (g.stalkMap x').hom))
    (hx : h (g x') = g x')
    (H : IsToroidalEndomorphismAt h D (g x') hx) :
    IsToroidalEndomorphismAt h' (D.comap g) x' hx' := by
  haveI hls : IsLocalHom
      ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ h.stalkMap (g x')).hom := by
    rw [CommRingCat.hom_comp]
    haveI : IsLocalHom (X.presheaf.stalkCongr (.of_eq hx.symm)).hom.hom :=
      isLocalHom_of_iso _
    infer_instance
  haveI hls' : IsLocalHom
      ((X'.presheaf.stalkCongr (.of_eq hx'.symm)).hom ≫ h'.stalkMap x').hom := by
    rw [CommRingCat.hom_comp]
    haveI : IsLocalHom (X'.presheaf.stalkCongr (.of_eq hx'.symm)).hom.hom :=
      isLocalHom_of_iso _
    infer_instance
  have hc : (g.stalkMap x').hom.comp
      ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ h.stalkMap (g x')).hom =
      ((X'.presheaf.stalkCongr (.of_eq hx'.symm)).hom ≫ h'.stalkMap x').hom.comp
        (g.stalkMap x').hom := by
    have e := congrArg CommRingCat.Hom.hom (stalkMap_compat g h h' hcomm hx' hx)
    simpa [CommRingCat.hom_comp, RingHom.comp_assoc] using e
  have hI : (IdealSheafData.stalk (D.comap g) x').radical =
      ((IdealSheafData.stalk D (g x')).map (g.stalkMap x').hom).radical := by
    rw [Helpers_lem_tzn1_cb_branches_monomial.stalk_comap_aux]
  change ToroidalCond ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ h.stalkMap (g x')).hom
      (IdealSheafData.stalk D (g x')) at H
  change ToroidalCond ((X'.presheaf.stalkCongr (.of_eq hx'.symm)).hom ≫ h'.stalkMap x').hom
      (IdealSheafData.stalk (D.comap g) x')
  refine (toroidalCond_iff_of_bijective (g.stalkMap x').hom _ _ hc _ _ hI ?_).1 H
  intro Rh Rh' _ _ _ _ _ _ _ _ E hE
  exact bijective_of_etale_of_surj g hres Rh Rh' E hE

private theorem isToroidalEndomorphismAt_of_etale' {X X' : Scheme.{u}} (g : X' ⟶ X) [Etale g]
    (D : X.IdealSheafData) (h : X ⟶ X) (h' : X' ⟶ X') (hcomm : h' ≫ g = g ≫ h)
    {x' : X'} (hx' : h' x' = x')
    (hres : Function.Surjective (IsLocalRing.ResidueField.map (g.stalkMap x').hom))
    {y : X} (hy : g x' = y) (hy' : h y = y)
    (H : IsToroidalEndomorphismAt h D y hy') :
    IsToroidalEndomorphismAt h' (D.comap g) x' hx' := by
  subst hy
  exact isToroidalEndomorphismAt_of_etale g D h h' hcomm hx' hres hy' H

/-- The stalk endomorphism induced by an endomorphism fixing `x` is compatible with global
sections. -/
private theorem stalkEnd_comp_Γgerm {X : Scheme.{u}} (a : X ⟶ X) {x : X} (hx : a x = x) :
    ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ a.stalkMap x).hom.comp
      (X.presheaf.Γgerm x).hom = (X.presheaf.Γgerm x).hom.comp a.appTop.hom := by
  ext t
  have h1 := Scheme.Hom.germ_stalkMap_apply a ⊤ x (by simp [hx]) t
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  have e : (X.presheaf.stalkCongr (.of_eq hx.symm)).hom (X.presheaf.germ ⊤ x trivial t) =
      X.presheaf.germ ⊤ (a x) (by simp [hx]) t :=
    TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf (U := ⊤) (y := x) trivial
      (x := a x) (Inseparable.of_eq hx).specializes t
  show (a.stalkMap x).hom ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom.hom
    (X.presheaf.germ ⊤ x trivial t)) = _
  rw [e, h1]
  rfl

/-- The stalk of an affine scheme at `x` is a localization of `Γ(X, ⊤)` at the prime of `x`. -/
private theorem isLocalization_Γgerm {X : Scheme.{u}} [IsAffine X] (x : X) :
    haveI := (X.presheaf.Γgerm x).hom.toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk x)
      ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal :=
  (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩

private theorem stalk_hom_ext {X : Scheme.{u}} [IsAffine X] (x : X) {T : Type*} [CommRing T]
    (F G : X.presheaf.stalk x →+* T)
    (h : F.comp (X.presheaf.Γgerm x).hom = G.comp (X.presheaf.Γgerm x).hom) : F = G := by
  letI := (X.presheaf.Γgerm x).hom.toAlgebra
  haveI := isLocalization_Γgerm x
  exact IsLocalization.ringHom_ext
    (((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.primeCompl) h

section Endo

variable {X : Scheme.{u}} [IsAffine X] {x : X} (R : Type u) [CommRing R] [IsLocalRing R]
  [Algebra (X.presheaf.stalk x) R]
  [IsLocalRing.IsHenselization (X.presheaf.stalk x)
    (IsLocalRing.ResidueField (X.presheaf.stalk x)) R]

/-- A ring endomorphism of the henselization is compatible with the stalk endomorphism iff it is
compatible with global sections. -/
private theorem comp_algebraMap_eq_iff (a : X ⟶ X) (hx : a x = x) (σ : R →+* R) :
    σ.comp (algebraMap (X.presheaf.stalk x) R) =
      (algebraMap (X.presheaf.stalk x) R).comp
        ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ a.stalkMap x).hom ↔
    σ.comp ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom) =
      ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom).comp a.appTop.hom := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← RingHom.comp_assoc, h, RingHom.comp_assoc, stalkEnd_comp_Γgerm a hx,
      ← RingHom.comp_assoc]
  · apply stalk_hom_ext x
    rw [RingHom.comp_assoc, RingHom.comp_assoc, h, RingHom.comp_assoc,
      stalkEnd_comp_Γgerm a hx]

private theorem exists_endo (a : X ⟶ X) (hx : a x = x) :
    ∃ σ : R →+* R, IsLocalHom σ ∧
      σ.comp ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom) =
        ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom).comp
          a.appTop.hom := by
  haveI : HenselianLocalRing R :=
    IsLocalRing.IsHenselization.henselian (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x))
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk x) R) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField (X.presheaf.stalk x))
  haveI hls : IsLocalHom
      ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ a.stalkMap x).hom := by
    rw [CommRingCat.hom_comp]
    haveI : IsLocalHom (X.presheaf.stalkCongr (.of_eq hx.symm)).hom.hom :=
      isLocalHom_of_iso _
    infer_instance
  obtain ⟨σ, hσl, hσ⟩ := exists_hom_of_isHenselization (R := X.presheaf.stalk x) (Rh := R)
    (T := R) ((algebraMap (X.presheaf.stalk x) R).comp
      ((X.presheaf.stalkCongr (.of_eq hx.symm)).hom ≫ a.stalkMap x).hom)
  exact ⟨σ, hσl, (comp_algebraMap_eq_iff R a hx σ).1 hσ⟩

private theorem endo_ext (F G : R →+* R) [IsLocalHom F] [IsLocalHom G]
    (h : F.comp ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom) =
      G.comp ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom)) : F = G := by
  haveI : HenselianLocalRing R :=
    IsLocalRing.IsHenselization.henselian (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x))
  exact hom_ext_of_isHenselization (R := X.presheaf.stalk x) (Rh := R) (T := R) F G
    (stalk_hom_ext x _ _ (by rw [RingHom.comp_assoc, RingHom.comp_assoc]; exact h))

private theorem exists_ringEquiv_endo (a a' : X ⟶ X) (hx : a x = x) (hx' : a' x = x)
    (hl : a ≫ a' = 𝟙 X) (hr : a' ≫ a = 𝟙 X) :
    ∃ σ : R ≃+* R,
      (σ : R →+* R).comp ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom) =
        ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom).comp
          a.appTop.hom := by
  obtain ⟨σ, hσl, hσ⟩ := exists_endo R a hx
  obtain ⟨σ', hσ'l, hσ'⟩ := exists_endo R a' hx'
  have e1 : (a ≫ a').appTop.hom = RingHom.id _ := by rw [hl]; rfl
  have e2 : (a' ≫ a).appTop.hom = RingHom.id _ := by rw [hr]; rfl
  rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp] at e1 e2
  haveI := hσl
  haveI := hσ'l
  refine ⟨RingEquiv.ofRingHom σ σ' ?_ ?_, hσ⟩
  · refine endo_ext (x := x) R _ _ ?_
    rw [RingHom.comp_assoc, hσ', ← RingHom.comp_assoc, hσ, RingHom.comp_assoc, e1]
    rfl
  · refine endo_ext (x := x) R _ _ ?_
    rw [RingHom.comp_assoc, hσ, ← RingHom.comp_assoc, hσ', RingHom.comp_assoc, e2]
    rfl

end Endo

section Act

attribute [local instance] Hom.group

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {G : C} [GrpObj G]
  {X : C} [ModObj G X]

private theorem comp_hom_smul {Y Z : C} (f : Y ⟶ Z) (m : Z ⟶ G) (z : Z ⟶ X) :
    f ≫ (m • z) = (f ≫ m) • (f ≫ z) := by
  simp only [Hom.smul_def, ← Category.assoc, comp_lift]

private theorem toUnit_comp_mul (h h' : 𝟙_ C ⟶ G) :
    (toUnit X ≫ h') * (toUnit X ≫ h) = toUnit X ≫ (h' * h) := by
  rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]

/-- The composite of the action morphisms of two points. -/
private theorem actOf_comp (h h' : 𝟙_ C ⟶ G) :
    ((toUnit X ≫ h) • 𝟙 X) ≫ ((toUnit X ≫ h') • 𝟙 X) = (toUnit X ≫ (h' * h)) • 𝟙 X := by
  have e : ((toUnit X ≫ h) • 𝟙 X) ≫ toUnit X ≫ h' = toUnit X ≫ h' := by
    rw [← Category.assoc, Subsingleton.elim (_ ≫ toUnit X) (toUnit X)]
  rw [comp_hom_smul, Category.comp_id, e, ← toUnit_comp_mul, mul_smul]

private theorem toUnit_comp_one : toUnit X ≫ (1 : 𝟙_ C ⟶ G) = 1 := by
  rw [Hom.one_def (X := 𝟙_ C), Hom.one_def (X := X), ← Category.assoc,
    Subsingleton.elim (toUnit X ≫ toUnit (𝟙_ C)) (toUnit X)]

private theorem actOf_inv_comp (h : 𝟙_ C ⟶ G) :
    ((toUnit X ≫ h) • 𝟙 X) ≫ ((toUnit X ≫ h⁻¹) • 𝟙 X) = 𝟙 X := by
  rw [actOf_comp, inv_mul_cancel, toUnit_comp_one, one_smul]

private theorem actOf_comp_inv (h : 𝟙_ C ⟶ G) :
    ((toUnit X ≫ h⁻¹) • 𝟙 X) ≫ ((toUnit X ≫ h) • 𝟙 X) = 𝟙 X := by
  rw [actOf_comp, mul_inv_cancel, toUnit_comp_one, one_smul]

/-- A point fixed by the action is fixed by the action morphism of every point of `G`. -/
private theorem comp_actOf_of_fixed {w : 𝟙_ C ⟶ X}
    (hw : lift (𝟙 G) (toUnit G ≫ w) ≫ ModObj.smul (M := G) = toUnit G ≫ w) (h : 𝟙_ C ⟶ G) :
    w ≫ ((toUnit X ≫ h) • 𝟙 X) = w := by
  rw [comp_hom_smul, Category.comp_id, ← Category.assoc, Subsingleton.elim (w ≫ toUnit X) (𝟙 _),
    Category.id_comp, Hom.smul_def]
  have : lift h w = h ≫ lift (𝟙 G) (toUnit G ≫ w) := by
    rw [comp_lift, Category.comp_id, ← Category.assoc,
      Subsingleton.elim (h ≫ toUnit G) (𝟙 _), Category.id_comp]
  rw [this, Category.assoc, hw, ← Category.assoc, Subsingleton.elim (h ≫ toUnit G) (𝟙 _),
    Category.id_comp]

/-- Equivariant morphisms commute with the action morphisms of points. -/
private theorem actOf_comp_hom {Y : C} [ModObj G Y] (f : X ⟶ Y) [IsModHom G f]
    (h : 𝟙_ C ⟶ G) :
    ((toUnit X ≫ h) • 𝟙 X) ≫ f = f ≫ ((toUnit Y ≫ h) • 𝟙 Y) := by
  rw [comp_hom_smul, Category.comp_id, ← Category.assoc, Subsingleton.elim (f ≫ toUnit Y) (toUnit X)]
  simp only [Hom.smul_def, Category.assoc, IsModHom.smul_hom]
  change lift (toUnit X ≫ h) (𝟙 X) ≫ (G ◁ f) ≫ _ = _
  rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]

/-- The action morphism of a point of `G`. -/
private abbrev actMor {C : Type*} [Category C] [CartesianMonoidalCategory C] {G : C} [GrpObj G]
    (h : 𝟙_ C ⟶ G) (X : C) [ModObj G X] : X ⟶ X := (toUnit X ≫ h) • 𝟙 X

end Act

section Core

attribute [local instance] Hom.group

private theorem toroidal_core {k : Type u} [Field k] {G : Over (Spec (.of k))} [GrpObj G]
    {S : Scheme.{u}} (sS : S ⟶ Spec (.of k)) {X : Over (Spec (.of k))}
    (fφ : X ⟶ Over.mk sS) [Etale fφ.left] [IsAffine X.left]
    [ModObj G (Over.mk sS)] [ModObj G X] [IsModHom G fφ]
    (DS : S.IdealSheafData) (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk sS)
    (w' : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hfix : lift (𝟙 G) (toUnit G ≫ w') ≫ ModObj.smul (M := G) (X := X) = toUnit G ≫ w')
    (hw : w' ≫ fφ = w)
    (htor : IsToroidalActionAt G sS DS w)
    (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra (X.left.presheaf.stalk (w'.left (IsLocalRing.closedPoint k))) R]
    [IsLocalRing.IsHenselization (X.left.presheaf.stalk (w'.left (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField (X.left.presheaf.stalk (w'.left (IsLocalRing.closedPoint k)))) R] :
    let ι : Γ(X.left, ⊤) →+* R :=
      (algebraMap (X.left.presheaf.stalk (w'.left (IsLocalRing.closedPoint k))) R).comp
        (X.left.presheaf.Γgerm (w'.left (IsLocalRing.closedPoint k))).hom
    let ρ : (𝟙_ (Over (Spec (.of k))) ⟶ G) → Γ(X.left, ⊤) →+* Γ(X.left, ⊤) := fun h ↦
      (lift (toUnit X ≫ h) (𝟙 _) ≫ ModObj.smul (M := G) (X := X)).left.appTop.hom
    (∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G, ∃ σ : R ≃+* R, (σ : R →+* R).comp ι = ι.comp (ρ h)) ∧
    (∀ (h : 𝟙_ (Over (Spec (.of k))) ⟶ G) (σ : R →+* R), σ.comp ι = ι.comp (ρ h) →
      (∀ 𝔭 ∈ IdealSheafData.branches (DS.comap fφ.left)
        (w'.left (IsLocalRing.closedPoint k)) R, 𝔭.map σ = 𝔭) ∧
      ∀ y ∈ (IsLocalRing.maximalIdeal
          (X.left.presheaf.stalk (w'.left (IsLocalRing.closedPoint k)))).comap
        (X.left.presheaf.Γgerm (w'.left (IsLocalRing.closedPoint k))).hom,
        σ (ι y) - ι y ∈ sSup (IdealSheafData.branches (DS.comap fφ.left)
          (w'.left (IsLocalRing.closedPoint k)) R) ⊔ IsLocalRing.maximalIdeal R ^ 2) := by
  intro ι ρ
  have hρ : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G, ρ h = (actMor h X).left.appTop.hom :=
    fun h => rfl
  have hfixpt : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G,
      (actMor h X).left (w'.left (IsLocalRing.closedPoint k)) =
      w'.left (IsLocalRing.closedPoint k) := by
    intro h
    have := congrArg (fun t => t.left (IsLocalRing.closedPoint k))
      (comp_actOf_of_fixed (X := X) hfix h)
    exact this
  have hl : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G,
      (actMor h X).left ≫ (actMor h⁻¹ X).left = 𝟙 _ := by
    intro h
    have := congrArg (fun t => t.left) (actOf_inv_comp (X := X) h)
    exact this
  have hr : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G,
      (actMor h⁻¹ X).left ≫ (actMor h X).left = 𝟙 _ := by
    intro h
    have := congrArg (fun t => t.left) (actOf_comp_inv (X := X) h)
    exact this
  have hcomm : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G,
      (actMor h X).left ≫ fφ.left = fφ.left ≫ (actMor h (Over.mk sS)).left := by
    intro h
    have := congrArg (fun t => t.left) (actOf_comp_hom (X := X) (Y := Over.mk sS) fφ h)
    exact this
  have hφx : fφ.left (w'.left (IsLocalRing.closedPoint k)) =
      w.left (IsLocalRing.closedPoint k) := by
    have := congrArg (fun t => t.left (IsLocalRing.closedPoint k)) hw
    exact this
  have hstab : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G, h ∈ pointStabilizer G (Over.mk sS) w := by
    intro h
    have e1 : w ≫ actMor h (Over.mk sS) = h • w := by
      rw [actMor, comp_hom_smul, Category.comp_id, ← Category.assoc,
        Subsingleton.elim (w ≫ toUnit _) (𝟙 _), Category.id_comp]
    have key : w ≫ actMor h (Over.mk sS) = w := by
      calc w ≫ actMor h (Over.mk sS) = (w' ≫ fφ) ≫ actMor h (Over.mk sS) := by rw [hw]
        _ = w' ≫ (actMor h X ≫ fφ) := by
            rw [Category.assoc, actOf_comp_hom (X := X) (Y := Over.mk sS) fφ h]
        _ = (w' ≫ actMor h X) ≫ fφ := by rw [Category.assoc]
        _ = w := by rw [comp_actOf_of_fixed (X := X) hfix h, hw]
    rw [MulAction.mem_stabilizer_iff, ← e1]
    exact key
  have hres : Function.Surjective (IsLocalRing.ResidueField.map
      (fφ.left.stalkMap (w'.left (IsLocalRing.closedPoint k))).hom) :=
    residueField_map_stalkMap_surjective_of_point X.hom sS fφ.left (Over.w fφ) w'.left (Over.w w')
  have hend : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G,
      IsToroidalEndomorphismAt (actMor h X).left (DS.comap fφ.left)
        (w'.left (IsLocalRing.closedPoint k)) (hfixpt h) := by
    intro h
    have H := (isToroidalActionAt_iff_forall_isToroidalEndomorphismAt G sS DS w).1 htor h
      (hstab h)
    exact isToroidalEndomorphismAt_of_etale' fφ.left DS _ _ (hcomm h) (hfixpt h) hres hφx _ H
  haveI : IsLocalHom
      (algebraMap (X.left.presheaf.stalk (w'.left (IsLocalRing.closedPoint k))) R) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField (X.left.presheaf.stalk (w'.left (IsLocalRing.closedPoint k))))
  refine ⟨fun h => ?_, fun h σ hσ => ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_ringEquiv_endo (x := w'.left (IsLocalRing.closedPoint k)) R
      (actMor h X).left (actMor h⁻¹ X).left (hfixpt h) (hfixpt h⁻¹) (hl h) (hr h)
    exact ⟨σ, by rw [hρ]; exact hσ⟩
  · rw [hρ] at hσ
    have hσ' := (comp_algebraMap_eq_iff R (actMor h X).left (hfixpt h) σ).2 hσ
    obtain ⟨h1, h2⟩ := hend h R σ hσ'
    refine ⟨h1, fun y hy => ?_⟩
    have hmem : ι y ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.map_maximalIdeal_le (algebraMap
        (X.left.presheaf.stalk (w'.left (IsLocalRing.closedPoint k))) R)
        (Ideal.mem_map_of_mem _ hy)
    rw [sup_comm]
    exact h2 (ι y) hmem

end Core

/-- Branches of a pulled back boundary along an étale morphism at a `k`-point, bounded by an ideal
extended from a ring of global sections of the target. -/
private theorem branches_comap_le_map {k : Type u} [Field k] {U M : Scheme.{u}}
    (sU : U ⟶ Spec (.of k)) (sM : M ⟶ Spec (.of k)) (ψ : U ⟶ M) [Etale ψ]
    (hψ : ψ ≫ sM = sU) (p : Spec (.of k) ⟶ U) (hp : p ≫ sU = 𝟙 _)
    (D : M.IdealSheafData) {Q0 : Type u} [CommRing Q0] (J : Ideal Q0) (s : Q0 →+* Γ(M, ⊤))
    (hbr : ∀ (Rm : Type u) [CommRing Rm] [IsLocalRing Rm]
      [Algebra (M.presheaf.stalk (ψ (p (IsLocalRing.closedPoint k)))) Rm]
      [IsLocalRing.IsHenselization (M.presheaf.stalk (ψ (p (IsLocalRing.closedPoint k))))
        (IsLocalRing.ResidueField (M.presheaf.stalk (ψ (p (IsLocalRing.closedPoint k))))) Rm],
      ∀ 𝔮 ∈ IdealSheafData.branches D (ψ (p (IsLocalRing.closedPoint k))) Rm,
        𝔮 ≤ J.map ((algebraMap (M.presheaf.stalk (ψ (p (IsLocalRing.closedPoint k)))) Rm).comp
          ((M.presheaf.Γgerm (ψ (p (IsLocalRing.closedPoint k)))).hom.comp s)))
    (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra (U.presheaf.stalk (p (IsLocalRing.closedPoint k))) R]
    [IsLocalRing.IsHenselization (U.presheaf.stalk (p (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField (U.presheaf.stalk (p (IsLocalRing.closedPoint k)))) R] :
    ∀ 𝔭 ∈ IdealSheafData.branches (D.comap ψ) (p (IsLocalRing.closedPoint k)) R,
      𝔭 ≤ J.map ((algebraMap (U.presheaf.stalk (p (IsLocalRing.closedPoint k))) R).comp
        ((U.presheaf.Γgerm (p (IsLocalRing.closedPoint k))).hom.comp
          (ψ.appTop.hom.comp s))) := by
  intro 𝔭 h𝔭
  obtain ⟨Rm, _, _, _, hRm⟩ := IsLocalRing.exists_isHenselization_residueField
    (M.presheaf.stalk (ψ (p (IsLocalRing.closedPoint k))))
  haveI : HenselianLocalRing R :=
    IsLocalRing.IsHenselization.henselian (U.presheaf.stalk (p (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField (U.presheaf.stalk (p (IsLocalRing.closedPoint k))))
  haveI : IsLocalHom (algebraMap (U.presheaf.stalk (p (IsLocalRing.closedPoint k))) R) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField (U.presheaf.stalk (p (IsLocalRing.closedPoint k))))
  haveI : IsLocalHom (algebraMap (M.presheaf.stalk (ψ (p (IsLocalRing.closedPoint k)))) Rm) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField (M.presheaf.stalk (ψ (p (IsLocalRing.closedPoint k)))))
  haveI : IsLocalHom (ψ.stalkMap (p (IsLocalRing.closedPoint k))).hom := inferInstance
  obtain ⟨E, hEl, hE⟩ := exists_hom_of_isHenselization
    (R := M.presheaf.stalk (ψ (p (IsLocalRing.closedPoint k)))) (Rh := Rm) (T := R)
    ((algebraMap (U.presheaf.stalk (p (IsLocalRing.closedPoint k))) R).comp
      (ψ.stalkMap (p (IsLocalRing.closedPoint k))).hom)
  have hres := residueField_map_stalkMap_surjective_of_point sU sM ψ hψ p hp
  have hbij : Function.Bijective E := bijective_of_etale_of_surj ψ hres Rm R E hE
  let Ee : Rm ≃+* R := RingEquiv.ofBijective E hbij
  have hEe : Ee.toRingHom.comp (algebraMap _ Rm) =
      (algebraMap _ R).comp (ψ.stalkMap (p (IsLocalRing.closedPoint k))).hom := hE
  have hI : (IdealSheafData.stalk (D.comap ψ) (p (IsLocalRing.closedPoint k))).radical =
      ((IdealSheafData.stalk D (ψ (p (IsLocalRing.closedPoint k)))).map
        (ψ.stalkMap (p (IsLocalRing.closedPoint k))).hom).radical := by
    rw [Helpers_lem_tzn1_cb_branches_monomial.stalk_comap_aux]
  have hB := Helpers_lem_tzn1_qt_toroidal_etale.branches_map_equiv
    (ψ.stalkMap (p (IsLocalRing.closedPoint k))).hom (algebraMap _ Rm) (algebraMap _ R) Ee hEe
    (IdealSheafData.stalk D (ψ (p (IsLocalRing.closedPoint k))))
    (IdealSheafData.stalk (D.comap ψ) (p (IsLocalRing.closedPoint k))) hI
  have h𝔭' : 𝔭 ∈ Ideal.map Ee ''
      IdealSheafData.branches D (ψ (p (IsLocalRing.closedPoint k))) Rm := by
    rw [← hB]; exact h𝔭
  obtain ⟨𝔮, h𝔮, rfl⟩ := h𝔭'
  have key := hbr Rm 𝔮 h𝔮
  have e : (algebraMap (U.presheaf.stalk (p (IsLocalRing.closedPoint k))) R).comp
        ((U.presheaf.Γgerm (p (IsLocalRing.closedPoint k))).hom.comp (ψ.appTop.hom.comp s)) =
      Ee.toRingHom.comp
        ((algebraMap (M.presheaf.stalk (ψ (p (IsLocalRing.closedPoint k)))) Rm).comp
          ((M.presheaf.Γgerm (ψ (p (IsLocalRing.closedPoint k)))).hom.comp s)) := by
    ext t
    have h1 : Ee (algebraMap _ Rm ((M.presheaf.Γgerm (ψ (p (IsLocalRing.closedPoint k)))).hom
        (s t))) = algebraMap _ R ((ψ.stalkMap (p (IsLocalRing.closedPoint k))).hom
        ((M.presheaf.Γgerm (ψ (p (IsLocalRing.closedPoint k)))).hom (s t))) :=
      congrArg (fun F => F ((M.presheaf.Γgerm (ψ (p (IsLocalRing.closedPoint k)))).hom (s t))) hEe
    have h2 := Scheme.Hom.germ_stalkMap_apply ψ ⊤ (p (IsLocalRing.closedPoint k)) trivial (s t)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [h1]
    exact congrArg (algebraMap _ R) h2.symm
  rw [e, ← Ideal.map_map]
  exact Ideal.map_mono key

private theorem bijective_mapCotangent_of_quotientMap {Γ R : Type*} [CommRing Γ] [CommRing R]
    (ε : Γ →+* R) (P : Ideal Γ) (m : Ideal R) (hP : P = m.comap ε)
    (hle : P ^ 2 ≤ (m ^ 2).comap ε) (hbij : Function.Bijective (Ideal.quotientMap (m ^ 2) ε hle)) :
    ∃ hι : P ≤ m.comap ε.toIntAlgHom,
      Function.Bijective (Ideal.mapCotangent P m ε.toIntAlgHom hι) := by
  have hι : P ≤ m.comap ε.toIntAlgHom := by rw [hP]; exact le_rfl
  refine ⟨hι, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective P c
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero] at hc
    rw [Ideal.toCotangent_eq_zero]
    have h1 : Ideal.quotientMap (m ^ 2) ε hle (Ideal.Quotient.mk (P ^ 2) (x : Γ)) =
        Ideal.quotientMap (m ^ 2) ε hle 0 := by
      rw [Ideal.quotientMap_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hc
    have h2 := hbij.1 h1
    rwa [Ideal.Quotient.eq_zero_iff_mem] at h2
  · intro c'
    obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective m c'
    obtain ⟨z, hz⟩ := hbij.2 (Ideal.Quotient.mk (m ^ 2) (y : R))
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hz
    have hεa : ε a ∈ m := by
      have h1 : ε a - (y : R) ∈ m := Ideal.pow_le_self (by norm_num) hz
      have := m.add_mem h1 y.2
      simpa using this
    have haP : a ∈ P := by rw [hP]; exact hεa
    refine ⟨Ideal.toCotangent P ⟨a, haP⟩, ?_⟩
    rw [Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq]
    exact hz

private theorem cotangent_bijective {X : Scheme.{u}} [IsAffine X] (x : X)
    (hx : IsClosed ({x} : Set X)) (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra (X.presheaf.stalk x) R]
    [IsLocalRing.IsHenselization (X.presheaf.stalk x)
      (IsLocalRing.ResidueField (X.presheaf.stalk x)) R] :
    ∃ hι : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.Γgerm x).hom ≤
        (IsLocalRing.maximalIdeal R).comap
          ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom).toIntAlgHom,
      Function.Bijective (Ideal.mapCotangent
        ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.Γgerm x).hom)
        (IsLocalRing.maximalIdeal R)
        ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom).toIntAlgHom hι) := by
  letI : Algebra Γ(X, ⊤) (X.presheaf.stalk x) := (X.presheaf.Γgerm x).hom.toAlgebra
  haveI hloc := isLocalization_Γgerm x
  have hp : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.Γgerm x).hom =
      ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal :=
    IsLocalization.AtPrime.comap_maximalIdeal (X.presheaf.stalk x) _
  haveI hmax : ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal.IsMaximal :=
    (isAffineOpen_top X).primeIdealOf_isMaximal_of_isClosed ⟨x, trivial⟩ hx
  rw [hp]
  haveI : IsLocalHom (algebraMap (X.presheaf.stalk x) R) :=
    IsLocalRing.IsHenselization.isLocalHom (L := IsLocalRing.ResidueField (X.presheaf.stalk x))
  have hP : ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal =
      (IsLocalRing.maximalIdeal R).comap
        ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom) := by
    rw [← hp, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap (algebraMap _ R)]
  have hle : (((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal) ^ 2 ≤
      (IsLocalRing.maximalIdeal R ^ 2).comap
        ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom) := by
    rw [hP]; exact Ideal.le_comap_pow _ 2
  refine bijective_mapCotangent_of_quotientMap _ _ _ hP hle ?_
  have hle' : IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ 2 ≤
      (IsLocalRing.maximalIdeal R ^ 2).comap (algebraMap (X.presheaf.stalk x) R) :=
    (pow_le_pow_left' (Ideal.map_le_iff_le_comap.mp
        (IsLocalRing.IsHenselization.map_maximalIdeal
          (L := IsLocalRing.ResidueField (X.presheaf.stalk x))).le) 2).trans
      (Ideal.le_comap_pow _ 2)
  have hb := (bijective_quotientMap_maximalIdeal_pow_henselization
    (R := X.presheaf.stalk x) (Rh := R) 2)
  have heq : ⇑(Ideal.quotientMap (IsLocalRing.maximalIdeal R ^ 2)
      ((algebraMap (X.presheaf.stalk x) R).comp (X.presheaf.Γgerm x).hom) hle) =
      ⇑(Ideal.quotientMap (IsLocalRing.maximalIdeal R ^ 2) (algebraMap (X.presheaf.stalk x) R)
        hle') ∘ ⇑(IsLocalization.AtPrime.equivQuotMaximalIdealPow
          ((isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩).asIdeal
          (X.presheaf.stalk x) 2) := by
    funext z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [Function.comp_apply, IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk,
      Ideal.quotientMap_mk]
    rfl
  rw [heq]
  exact hb.comp (IsLocalization.AtPrime.equivQuotMaximalIdealPow _ _ 2).bijective

/-- The henselization of the local ring of a toroidal chart source at a `k`-point is a noetherian
normal domain. -/
private theorem chart_isNoetherianRing_isDomain_isIntegrallyClosed {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w)
    (p : Spec (.of k) ⟶ c.U) (hp : p ≫ (c.φ ≫ f ≫ sB) = 𝟙 _)
    (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra (c.U.presheaf.stalk (p (IsLocalRing.closedPoint k))) R]
    [IsLocalRing.IsHenselization (c.U.presheaf.stalk (p (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField (c.U.presheaf.stalk (p (IsLocalRing.closedPoint k)))) R] :
    IsNoetherianRing R ∧ IsDomain R ∧ IsIntegrallyClosed R := by
  haveI := c.etale_φ
  obtain ⟨Rw, _, _, _, hRw⟩ := IsLocalRing.exists_isHenselization_residueField
    (W.presheaf.stalk (c.φ (p (IsLocalRing.closedPoint k))))
  haveI : HenselianLocalRing R :=
    IsLocalRing.IsHenselization.henselian (c.U.presheaf.stalk (p (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField (c.U.presheaf.stalk (p (IsLocalRing.closedPoint k))))
  haveI : IsLocalHom (algebraMap (c.U.presheaf.stalk (p (IsLocalRing.closedPoint k))) R) :=
    IsLocalRing.IsHenselization.isLocalHom
      (L := IsLocalRing.ResidueField (c.U.presheaf.stalk (p (IsLocalRing.closedPoint k))))
  obtain ⟨E, hEl, hE⟩ := exists_hom_of_isHenselization
    (R := W.presheaf.stalk (c.φ (p (IsLocalRing.closedPoint k)))) (Rh := Rw) (T := R)
    ((algebraMap (c.U.presheaf.stalk (p (IsLocalRing.closedPoint k))) R).comp
      (c.φ.stalkMap (p (IsLocalRing.closedPoint k))).hom)
  have hres := residueField_map_stalkMap_surjective_of_point (c.φ ≫ f ≫ sB) (f ≫ sB) c.φ
    rfl p hp
  have hbij : Function.Bijective E := bijective_of_etale_of_surj c.φ hres Rw R E hE
  obtain ⟨h1, h2, h3, -⟩ :=
    ToroidalChartOverBase.isNoetherianRing_and_isDomain_and_isIntegrallyClosed_and_ne_zero c
      (p (IsLocalRing.closedPoint k)) Rw R
  let Ee : Rw ≃+* R := RingEquiv.ofBijective E hbij
  haveI := h1
  haveI := h2
  haveI := h3
  exact ⟨isNoetherianRing_of_ringEquiv Rw Ee, Ee.symm.toMulEquiv.isDomain Rw,
    IsIntegrallyClosed.of_equiv Ee⟩

private theorem isClosed_singleton_of_section {k : Type u} [Field k] {U : Scheme.{u}} [IsAffine U]
    (s : U ⟶ Spec (.of k)) (p : Spec (.of k) ⟶ U) (hp : p ≫ s = 𝟙 _) :
    IsClosed ({p (IsLocalRing.closedPoint k)} : Set U) := by
  haveI : IsClosedImmersion (p ≫ s) := by rw [hp]; infer_instance
  haveI : IsClosedImmersion p := IsClosedImmersion.of_comp p s
  have h := (IsClosedImmersion.isClosedEmbedding p).isClosed_range
  convert h
  ext y
  simp only [Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro rfl; exact ⟨_, rfl⟩
  · rintro ⟨z, rfl⟩
    congr 1
    exact Subsingleton.elim _ _

/-- The face ideal of a point is contained in the ideal generated by the monomials outside the
face. -/
private theorem faceIdeal_le_span {k : Type*} [Field k] {Q : Type*} [AddCommMonoid Q]
    (a : Spec (.of (AddMonoidAlgebra k Q))) :
    faceIdeal k Q a ≤ Ideal.span (AddMonoidAlgebra.of' k Q '' (faceOfPoint k Q a : Set Q)ᶜ) := by
  intro x hx
  have : x ∈ Submodule.span k (AddMonoidAlgebra.of' k Q '' (faceOfPoint k Q a : Set Q)ᶜ) := hx
  have h2 : Submodule.span k (AddMonoidAlgebra.of' k Q '' (faceOfPoint k Q a : Set Q)ᶜ) ≤
      (Ideal.span (AddMonoidAlgebra.of' k Q '' (faceOfPoint k Q a : Set Q)ᶜ)).restrictScalars k :=
    Submodule.span_le.2 Ideal.subset_span
  exact h2 this

/-- **The action on the henselization at the fixed point.** Let `G` act on the log smooth
`B`-scheme `(S, D_S, f)`, toroidally at the `k`-point `w`, and let `c` be an equivariant chart
neighbourhood of `w`, with fixed point `w̃` and a henselization `R` of `𝒪_{S̃,w̃}`. Write
`ι : 𝒪(S̃) → R` for the canonical map and `ρ_h` for the action of `h` on `𝒪(S̃)`. Then each `ρ_h`
induces an automorphism of `R`; every endomorphism `σ` of `R` induced by `ρ_h` fixes each branch
of `ξ⁻¹(D_S)` at `w̃`; `ι (ρ_h y) - ι y ∈ 𝔞 ⊔ 𝔪_R²` for every `y` vanishing at `w̃`;
`𝔞 ≤ (χ^q : q ∉ F) R ⊔ 𝔪_R²`; and `R` is a noetherian normal domain whose cotangent space is that
of `𝒪(S̃)` at `w̃`. -/
@[mmp "lem_tzn1_qt_equivariant_chart_henselization"]
public theorem EquivariantChartNeighborhood.henselization_action {k : Type u} [Field k]
    {G : Over (Spec (.of k))} [GrpObj G] {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : S ⟶ B} [ModObj G (Over.mk (f ≫ sB))] {DS : S.IdealSheafData}
    {w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB)}
    (hS : IsLogSmoothOver sB DB f DS) (htor : IsToroidalActionAt G (f ≫ sB) DS w)
    (c : EquivariantChartNeighborhood G sB DB f DS w)
    (R : Type u) [CommRing R] [IsLocalRing R]
    [Algebra (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k))) R]
    [IsLocalRing.IsHenselization (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k)))) R] :
    -- the canonical map `ι : 𝒪(S̃) → R`
    let ι : Γ(c.U, ⊤) →+* R :=
      (algebraMap (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k))) R).comp
        (c.U.presheaf.Γgerm (c.w'.left (IsLocalRing.closedPoint k))).hom
    -- the action `ρ_h` of a `k`-point `h` of `G` on `𝒪(S̃)`
    let ρ : (𝟙_ (Over (Spec (.of k))) ⟶ G) → Γ(c.U, ⊤) →+* Γ(c.U, ⊤) := fun h ↦
      (lift (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h) (𝟙 _) ≫
        ModObj.smul (M := G) (X := Over.mk (c.φ ≫ f ≫ sB))).left.appTop.hom
    -- the ideal `𝔪_{w̃}` of functions on `S̃` vanishing at `w̃`
    let 𝔪 : Ideal Γ(c.U, ⊤) :=
      (IsLocalRing.maximalIdeal (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k)))).comap
        (c.U.presheaf.Γgerm (c.w'.left (IsLocalRing.closedPoint k))).hom
    -- the sum `𝔞` of the branches of `ξ⁻¹(D_S)` at `w̃`
    let 𝔞 : Ideal R :=
      sSup (IdealSheafData.branches (DS.comap c.φ) (c.w'.left (IsLocalRing.closedPoint k)) R)
    -- the morphisms `u : V ⟶ 𝔸^r`, `𝔸_Q ⟶ 𝔸^r` and the projection `M ⟶ 𝔸_Q`
    let a : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤))
    let b : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    let prQ : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b
    -- the functions `χ^q = ψ₀^* χ^q` on `S̃`
    let χ : c.Q → Γ(c.U, ⊤) := fun q ↦ c.ψ.appTop (prQ.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)))
    -- the face `F` of the image of `ψ₀(w̃)` in `𝔸_Q`
    let F : AddSubmonoid c.Q :=
      faceOfPoint k c.Q (prQ.base (c.ψ.base (c.w'.left (IsLocalRing.closedPoint k))))
    (∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ G, ∃ σ : R ≃+* R, (σ : R →+* R).comp ι = ι.comp (ρ h)) ∧
    -- (a)
    (∀ (h : 𝟙_ (Over (Spec (.of k))) ⟶ G) (σ : R →+* R), σ.comp ι = ι.comp (ρ h) →
      ∀ 𝔭 ∈ IdealSheafData.branches (DS.comap c.φ) (c.w'.left (IsLocalRing.closedPoint k)) R,
        𝔭.map σ = 𝔭) ∧
    -- (b)
    (∀ (h : 𝟙_ (Over (Spec (.of k))) ⟶ G), ∀ y ∈ 𝔪,
      ι (ρ h y) - ι y ∈ 𝔞 ⊔ IsLocalRing.maximalIdeal R ^ 2) ∧
    -- (c)
    𝔞 ≤ Ideal.span ((fun q ↦ ι (χ q)) '' {q | q ∉ F}) ⊔ IsLocalRing.maximalIdeal R ^ 2 ∧
    -- (d)
    (IsNoetherianRing R ∧ IsDomain R ∧ IsIntegrallyClosed R ∧
      ∃ hι : 𝔪 ≤ (IsLocalRing.maximalIdeal R).comap ι.toIntAlgHom,
        Function.Bijective (Ideal.mapCotangent 𝔪 (IsLocalRing.maximalIdeal R) ι.toIntAlgHom hι)) := by
  intro ι ρ 𝔪 𝔞 a b prQ χ F
  have hp : c.w'.left ≫ (c.φ ≫ f ≫ sB) = 𝟙 _ := Over.w c.w'
  haveI := c.isModHom
  haveI : Etale (Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) c.φ).left :=
    c.etale_φ
  haveI : IsAffine (Over.mk (c.φ ≫ f ≫ sB)).left := c.isAffine_U
  letI : Algebra ((Over.mk (c.φ ≫ f ≫ sB)).left.presheaf.stalk
      (c.w'.left (IsLocalRing.closedPoint k))) R :=
    inferInstanceAs (Algebra (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k))) R)
  haveI : IsLocalRing.IsHenselization ((Over.mk (c.φ ≫ f ≫ sB)).left.presheaf.stalk
      (c.w'.left (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField ((Over.mk (c.φ ≫ f ≫ sB)).left.presheaf.stalk
      (c.w'.left (IsLocalRing.closedPoint k)))) R :=
    inferInstanceAs (IsLocalRing.IsHenselization (c.U.presheaf.stalk
      (c.w'.left (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField (c.U.presheaf.stalk (c.w'.left (IsLocalRing.closedPoint k)))) R)
  obtain ⟨hex, hab⟩ := toroidal_core (G := G) (f ≫ sB)
    (Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) c.φ rfl) DS w c.w'
    c.isFixed c.w'_comp htor R
  refine ⟨hex, fun h σ hσ => (hab h σ hσ).1, fun h y hy => ?_, ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := hex h
    have := (hab h σ hσ).2 y hy
    have e : σ (ι y) = ι (ρ h y) := congrArg (fun F => F y) hσ
    rw [← e]
    exact this
  · haveI := c.etale_ψ
    have hψ : c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫
        pullback.fst a b ≫ c.V.ι ≫ sB) = c.φ ≫ f ≫ sB := by
      have h0 := congrArg (fun t => t ≫ sB) c.pr_comp_ψ
      simp only [Category.assoc] at h0
      exact h0
    have key := branches_comap_le_map (c.φ ≫ f ≫ sB) ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘
        pullback a b) ≫ pullback.fst a b ≫ c.V.ι ≫ sB) c.ψ hψ c.w'.left hp
      ((monoidToricBoundary k c.Q).comap prQ)
      (faceIdeal k c.Q (prQ.base (c.ψ.base (c.w'.left (IsLocalRing.closedPoint k)))))
      (prQ.appTop.hom.comp (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv.hom)
      (fun Rm _ _ _ _ => IsBaseChart.branches_toroidalModel_le_map_faceIdeal c.isBaseChart c.Q
        c.θ c.m (c.ψ.base (c.w'.left (IsLocalRing.closedPoint k))) Rm) R
    refine le_sup_of_le_left (sSup_le fun 𝔭 h𝔭 => ?_)
    rw [c.comap_eq] at h𝔭
    refine (key 𝔭 h𝔭).trans ?_
    refine (Ideal.map_mono (faceIdeal_le_span _)).trans ?_
    rw [Ideal.map_span, Set.image_image]
    refine Ideal.span_mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := chart_isNoetherianRing_isDomain_isIntegrallyClosed
      c.toToroidalChartOverBase c.w'.left hp R
    exact ⟨h1, h2, h3, cotangent_bijective (c.w'.left (IsLocalRing.closedPoint k))
      (isClosed_singleton_of_section (c.φ ≫ f ≫ sB) c.w'.left hp) R⟩

end MMP
