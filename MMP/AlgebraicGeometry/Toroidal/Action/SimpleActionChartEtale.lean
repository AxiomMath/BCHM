module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.WeightedStratumCoordinates
public import MMP.AlgebraicGeometry.Toroidal.Action.WeightedStratumCoordinatesAux
public import MMP.AlgebraicGeometry.Morphisms.Etale.CompletedLocalRingIsoAux
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.CorrectedEtale
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.HenselizationAction
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.HenselizationMonomialNeZero
import all MMP.AlgebraicGeometry.DiagonalizableAction.FiniteGroupCharacterGrading

/-!
# The equivariant map of a simple action is étale at the point

Let `H = Spec k[N]` be a finite diagonalizable group, with character group `X(H) = N`, over an
algebraically closed field `k` of characteristic zero. Let `c = (V, u, Q, θ, m, ξ : S̃ → S, ψ₀)` be
a toroidal chart (`ToroidalChartOverBase`) whose source `S̃` carries an `H`-action, and let `w̃` be
a `k`-point of `S̃`. Suppose given the data produced by
`IsSimpleActionAt.exists_toroidalChartOverBase_semiInvariantMonomial` and
`ToroidalChartOverBase.exists_semiInvariant_span_cotangentSpace_eq_top`:

* homomorphisms `χ : Qᵍᵖ → X(H)` and `υ : Qᵍᵖ → 𝒪(S̃)ˣ` with `υ(b)(w̃) = 1`, such that
  `g_q = υ(q) ψ₀^* χ^q` satisfies `ρ_h(g_q) = χ(q)(h) g_q`, `g_{θ(e_i)} = u_i ∘ f ∘ ξ`, and
  `g_q = ψ₀^* χ^q` for `q` in the face `F` of the image `a` of `ψ₀(w̃)` in `𝔸_Q`;
* functions `y_1, …, y_m` vanishing at `w̃`, with `ρ_h(y_j) = λ_j(h) y_j`, whose classes span the
  cotangent space `𝔪_{w̃}/𝔪_{w̃}²` modulo the classes of the pullbacks of `𝔪_{V, f(ξ(w̃))}` and of
  the `ψ₀^* χ^q - χ^q(ψ₀(w̃))`.

Then the assignments `(f ∘ ξ)^*` on `𝒪(V)`, `χ^q ↦ g_q` and `z_j ↦ y_j` define a morphism
`ψ : S̃ → M_P = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` with `pr_V ∘ ψ = f ∘ ξ`, `ψ^* χ^q = g_q` homogeneous of degree
`χ(q)`, `ψ^* z_j = y_j` homogeneous of degree `λ_j`, `ψ(w̃) = (f(ξ(w̃)), a, 0)`, and `ψ` is étale
at `w̃`.

## Main results

* `ToroidalChartOverBase.exists_homogeneous_modelMorphism_etale`: the semi-invariant monomials and
  coordinates of a toroidal chart define a morphism to the model which is `H`-equivariant (its
  pullbacks of the generators are homogeneous) and étale at the point.

## Implementation notes

* As in `ToroidalChartOverBase.exists_semiInvariant_span_cotangentSpace_eq_top`, the statement is
  made for an arbitrary toroidal chart `c` with an `H`-action on `c.U` and a `k`-point `w̃` of
  `c.U`; the data `χ`, `υ`, `y`, `λ` and their properties are hypotheses, in the form in which
  `IsSimpleActionAt.exists_toroidalChartOverBase_semiInvariantMonomial` and
  `ToroidalChartOverBase.exists_semiInvariant_span_cotangentSpace_eq_top` produce them. Neither the
  fixedness of `w̃` nor the affineness of `V` and `S̃` is needed: `ψ` is built from the universal
  properties of the fibre product and of the relative affine space.
* The character `χ : P = Q ⊕ ℕ^m → X(H)` is the pair `(χ ∘ of, λ)`, as in
  `IsSimpleActionAt.exists_equivariant_chart`. As there, the `H`-action on `M_P` is not
  constructed; `H`-equivariance of `ψ` is the homogeneity (`homogeneousSections`) of the pullbacks
  `ψ^* χ^q` and `ψ^* z_j` of the generators of `𝒪(M_P)` over `𝒪(V)`, on which `H` acts trivially.
  The pullbacks of functions on `V` are `(f ∘ ξ)^*`-pullbacks by `pr_V ∘ ψ = f ∘ ξ`; they are
  invariant as soon as `f` is `H`-invariant and `ξ` equivariant, which are hypotheses of the
  setting, not of this lemma, so that part is not stated.
* `ψ(w̃) = (f(ξ(w̃)), a, 0)` is stated componentwise on `k`-points: `pr_V ∘ ψ = pr_V ∘ ψ₀`, the
  `k`-points `w̃ ↦ ψ(w̃)` and `w̃ ↦ ψ₀(w̃)` have the same image in `𝔸_Q`, and every `z_j` vanishes
  at `ψ(w̃)`.
* "`ψ` is étale at `w̃`" is the existence of an open `U ∋ w̃` with `U.ι ≫ ψ` étale.
* [AT14] works over `ℂ`; the statement here is over any algebraically closed field `k` of
  characteristic zero.

## References

* [AT14] D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*, arXiv:1407.2629
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

section Aux

open IsLocalRing

/-- A morphism to an affine scheme is determined by the ring map on global sections. -/
private theorem hom_ext_spec {X : Scheme.{u}} {R : CommRingCat.{u}} (s t : X ⟶ Spec R)
    (h : (Scheme.ΓSpecIso R).inv ≫ s.appTop = (Scheme.ΓSpecIso R).inv ≫ t.appTop) : s = t := by
  have key : ∀ s : X ⟶ Spec R, s = X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ s.appTop) := by
    intro s
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc]
    simp
  rw [key s, key t, h]

private theorem appTop_toSpecΓ_spec {X : Scheme.{u}} {R : CommRingCat.{u}} (ρ : R ⟶ Γ(X, ⊤))
    (x : R) :
    (X.toSpecΓ ≫ Spec.map ρ).appTop ((Scheme.ΓSpecIso R).inv x) = ρ x := by
  have : (Scheme.ΓSpecIso R).inv ≫ (X.toSpecΓ ≫ Spec.map ρ).appTop = ρ := by
    rw [Scheme.Hom.comp_appTop]
    simp
  exact ConcreteCategory.congr_hom this x

/-- The translation of the relative affine space by constants from the base field. -/
private noncomputable def shiftAff {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (.of k))
    {n : Type u} (s : n → Γ(Spec (.of k), ⊤)) : 𝔸(n; S) ⟶ 𝔸(n; S) :=
  AffineSpace.homOfVector (𝔸(n; S) ↘ S) fun j ↦
    AffineSpace.coord S j + (𝔸(n; S) ↘ S ≫ σ).appTop (s j)

private theorem shiftAff_over {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (.of k))
    {n : Type u} (s : n → Γ(Spec (.of k), ⊤)) : shiftAff σ s ≫ 𝔸(n; S) ↘ S = 𝔸(n; S) ↘ S :=
  AffineSpace.homOfVector_over _ _

private theorem shiftAff_coord {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (.of k))
    {n : Type u} (s : n → Γ(Spec (.of k), ⊤)) (j : n) :
    (shiftAff σ s).appTop (AffineSpace.coord S j) =
      AffineSpace.coord S j + (𝔸(n; S) ↘ S ≫ σ).appTop (s j) :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private theorem shiftAff_comp {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (.of k))
    {n : Type u} (s s' : n → Γ(Spec (.of k), ⊤)) :
    shiftAff σ s ≫ shiftAff σ s' = shiftAff σ (s + s') := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, shiftAff_over, shiftAff_over, shiftAff_over]
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, shiftAff_coord σ s', map_add,
      shiftAff_coord σ s, shiftAff_coord σ (s + s')]
    have h1 : (shiftAff σ s).appTop ((𝔸(n; S) ↘ S ≫ σ).appTop (s' j)) =
        (𝔸(n; S) ↘ S ≫ σ).appTop (s' j) := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Category.assoc, shiftAff_over]
    rw [h1, Pi.add_apply, map_add]
    ring

private theorem shiftAff_zero {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (.of k))
    {n : Type u} : shiftAff σ (0 : n → Γ(Spec (.of k), ⊤)) = 𝟙 _ := by
  apply AffineSpace.hom_ext
  · rw [shiftAff_over, Category.id_comp]
  · intro j
    rw [shiftAff_coord]
    simp

private theorem shiftAff_over_assoc {k : Type u} [Field k] {S : Scheme.{u}}
    (σ : S ⟶ Spec (.of k)) {n : Type u} (s : n → Γ(Spec (.of k), ⊤)) {Z : Scheme.{u}}
    (h : S ⟶ Z) : shiftAff σ s ≫ 𝔸(n; S) ↘ S ≫ h = 𝔸(n; S) ↘ S ≫ h := by
  rw [← Category.assoc, shiftAff_over]

/-- The germ of a defect `g - s^*(p^* g)` at the image of a `k`-point is the image under the
stalk map of an element of the maximal ideal. -/
private theorem exists_defect_germ {k : Type u} [Field k] {U M : Scheme.{u}} (ψ : U ⟶ M)
    (sM : M ⟶ Spec (.of k)) (sU : U ⟶ Spec (.of k)) (hψs : ψ ≫ sM = sU)
    (w : Spec (.of k) ⟶ U) (hw : w ≫ sU = 𝟙 _) (g : Γ(M, ⊤)) :
    ∃ d ∈ maximalIdeal (M.presheaf.stalk (ψ (w (closedPoint k)))),
      (ψ.stalkMap (w (closedPoint k))).hom d =
        Helpers_lem_tzn1_qt_simple_chart_coordinates.germT U (w (closedPoint k))
          (ψ.appTop g - sU.appTop (w.appTop (ψ.appTop g))) := by
  refine ⟨Helpers_lem_tzn1_qt_simple_chart_coordinates.germT M (ψ (w (closedPoint k)))
    (g - sM.appTop ((w ≫ ψ).appTop g)), ?_,
    Helpers_lem_tzn1_qt_simple_chart_coordinates.stalkMap_germT_defect ψ sM sU hψs w
      (closedPoint k) g⟩
  refine Helpers_lem_tzn1_qt_simple_chart_coordinates.germ_mem_maximalIdeal_of_appTop_eq_zero
    (w ≫ ψ) (closedPoint k) _ ?_
  have h1 : (w ≫ ψ).appTop (sM.appTop ((w ≫ ψ).appTop g)) = (w ≫ ψ).appTop g := by
    have : (w ≫ ψ) ≫ sM = 𝟙 _ := by rw [Category.assoc, hψs, hw]
    have h2 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop this) ((w ≫ ψ).appTop g)
    rw [Scheme.Hom.comp_appTop] at h2
    exact h2
  rw [map_sub, h1, sub_self]

private instance shiftAff_isIso {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (.of k))
    {n : Type u} (s : n → Γ(Spec (.of k), ⊤)) : IsIso (shiftAff σ s) :=
  ⟨⟨shiftAff σ (-s), by rw [shiftAff_comp, add_neg_cancel, shiftAff_zero],
    by rw [shiftAff_comp, neg_add_cancel, shiftAff_zero]⟩⟩

/-- An étale map and another map over `k` agreeing at a `k`-point, with the second surjective on
cotangent spaces at the point, give an étale map near the point. -/
private theorem exists_mem_etale_of_cotangent {k : Type u} [Field k] {U M : Scheme.{u}}
    (sU : U ⟶ Spec (.of k)) (sM : M ⟶ Spec (.of k))
    [LocallyOfFiniteType sU] [LocallyOfFiniteType sM]
    (ψ₀ ψ : U ⟶ M) (h₀ : ψ₀ ≫ sM = sU) (h : ψ ≫ sM = sU) [Etale ψ₀]
    (p : Spec (.of k) ⟶ U) (hp : p ≫ sU = 𝟙 _) (hpψ : p ≫ ψ = p ≫ ψ₀)
    (hcot : maximalIdeal (U.presheaf.stalk (p (closedPoint k))) ≤
      (maximalIdeal (M.presheaf.stalk (ψ (p (closedPoint k))))).map
        (ψ.stalkMap (p (closedPoint k))).hom ⊔
        maximalIdeal (U.presheaf.stalk (p (closedPoint k))) ^ 2) :
    ∃ W : U.Opens, p (closedPoint k) ∈ W ∧ Etale (W.ι ≫ ψ) := by
  set x : U := p (closedPoint k) with hx
  haveI : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
  haveI : IsLocallyNoetherian M := LocallyOfFiniteType.isLocallyNoetherian sM
  haveI : LocallyOfFiniteType (ψ ≫ sM) := by rw [h]; infer_instance
  haveI : LocallyOfFiniteType ψ := locallyOfFiniteType_of_comp ψ sM
  haveI : LocallyOfFinitePresentation (ψ ≫ sM) := by rw [h]; infer_instance
  have hxy : ψ x = ψ₀ x := congrArg (fun t => t (closedPoint k)) hpψ
  let φ : M.presheaf.stalk (ψ x) →+* U.presheaf.stalk x := (ψ.stalkMap x).hom
  let φ₀ : M.presheaf.stalk (ψ x) →+* U.presheaf.stalk x :=
    ((M.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom ≫ ψ₀.stalkMap x).hom
  haveI : IsLocalHom φ := inferInstance
  haveI : IsLocalHom φ₀ := by
    haveI : IsLocalHom (M.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom.hom :=
      isLocalHom_of_iso _
    show IsLocalHom ((ψ₀.stalkMap x).hom.comp
      (M.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom.hom)
    infer_instance
  have hFE : φ₀.FormallyEtale := by
    have h1 := Helpers_lem_tzn1_qt_etale_completions.stalkMap_formallyEtale ψ₀ x
    exact (Helpers_lem_tzn1_qt_etale_completions.ringHom_formallyEtale_respectsIso.cancel_left_isIso
      (M.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom (ψ₀.stalkMap x)).2 h1
  have hres : ∀ b : U.presheaf.stalk x, ∃ a : M.presheaf.stalk (ψ x),
      b - φ a ∈ maximalIdeal _ := by
    intro b
    have hs := residueField_map_stalkMap_surjective_of_point sU sM ψ h p hp
    obtain ⟨z, hz⟩ := hs (IsLocalRing.residue _ b)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
    refine ⟨a, ?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    rw [IsLocalRing.ResidueField.map_residue] at hz
    exact hz.symm
  have hφdiff : ∀ a : M.presheaf.stalk (ψ x), φ a - φ₀ a ∈ maximalIdeal _ := by
    intro a
    let κ := (p.stalkMap (closedPoint k)).hom
    have e1 := Scheme.Hom.stalkMap_comp p ψ (closedPoint k)
    have e2 := Scheme.Hom.stalkMap_comp p ψ₀ (closedPoint k)
    have e3 := Scheme.Hom.stalkMap_congr_hom (p ≫ ψ) (p ≫ ψ₀) hpψ (closedPoint k)
    have k1 : κ (φ a) = ((p ≫ ψ).stalkMap (closedPoint k)).hom a :=
      (ConcreteCategory.congr_hom e1 a).symm
    have k2 : κ (φ₀ a) = ((p ≫ ψ).stalkMap (closedPoint k)).hom a := by
      have := ConcreteCategory.congr_hom e3 a
      have h4 := ConcreteCategory.congr_hom e2
        ((M.presheaf.stalkCongr (Inseparable.of_eq hxy)).hom a)
      rw [this]
      exact h4.symm
    have hk : κ (φ a - φ₀ a) = 0 := by rw [map_sub, k1, k2, sub_self]
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have := hu.map κ
    rw [hk] at this
    exact not_isUnit_zero this
  have hcot2 : ∀ a ∈ maximalIdeal (M.presheaf.stalk (ψ x)),
      φ₀ a ∈ (maximalIdeal (M.presheaf.stalk (ψ x))).map φ ⊔
        maximalIdeal (U.presheaf.stalk x) ^ 2 := by
    intro a ha
    exact hcot (map_nonunit φ₀ a (by simpa using ha))
  have hft : @Algebra.EssFiniteType _ _ _ _ φ.toAlgebra := LocallyOfFiniteType.stalkMap ψ x
  have hFE' : φ.FormallyEtale :=
    formallyEtale_of_perturb φ₀ φ hFE hres hφdiff hcot2 hft
  exact Helpers_lem_tzn1_qt_etale_completions.exists_etale_of_formallyEtale_stalkMap ψ sM x hFE'

/-- If the classes of elements of the maximal ideal that lie in an ideal `L` span the cotangent
space, then `L` contains the maximal ideal. -/
private theorem maximalIdeal_le_of_span {B : Type*} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] (L : Ideal B) (s : Set (maximalIdeal B)) (hs : ∀ e ∈ s, (e : B) ∈ L)
    (hspan : Submodule.span (ResidueField B)
      ((maximalIdeal B).toCotangent '' s : Set (CotangentSpace B)) = ⊤) :
    maximalIdeal B ≤ L := by
  rw [CotangentSpace.span_image_eq_top_iff] at hspan
  intro z hz
  have hmem : (⟨z, hz⟩ : maximalIdeal B) ∈ Submodule.span B s := by rw [hspan]; trivial
  have hle : Submodule.span B s ≤ Submodule.comap (maximalIdeal B).subtype L :=
    Submodule.span_le.2 hs
  exact hle hmem

section Model

open Helpers_lem_tzn1_qt_simple_chart_coordinates

variable {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (V : B.Opens) {r : ℕ}
  (u : Fin r → Γ(B, V)) {Q : Type u} [AddCommMonoid Q]
  (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) {U : Scheme.{u}}

private theorem aV_appTop (x : AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) :
    (aV sB V u).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv
      x) = phiV sB V u x :=
  appTop_toSpecΓ_spec (phiV sB V u) x

private theorem bQ_appTop (x : AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) :
    (bQ (k := k) θ).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv x) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.mapDomainRingHom k θ x) := by
  have := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
  exact (ConcreteCategory.congr_hom this x).symm

private theorem mapDomain_C (c : k) :
    AddMonoidAlgebra.mapDomainRingHom k θ (MvPolynomial.C c) =
      algebraMap k (AddMonoidAlgebra k Q) c := by
  have : (MvPolynomial.C c : MvPolynomial (ULift.{u} (Fin r)) k) =
      algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) c := rfl
  rw [this]
  exact (AddMonoidAlgebra.mapDomainAlgHom k k θ).commutes c

private theorem compat_model (ψ₁ : U ⟶ V.toScheme) (ρ : AddMonoidAlgebra k Q →+* Γ(U, ⊤))
    (hscal : ∀ c : k, ρ (algebraMap k _ c) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (ψ₁ ≫ V.ι ≫ sB).appTop) c)
    (hθ : ∀ i : ULift.{u} (Fin r), ρ (AddMonoidAlgebra.of' k Q (θ (Finsupp.single i 1))) =
      ψ₁.appTop (V.topIso.inv (u i.down))) :
    ψ₁ ≫ aV sB V u = (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ := by
  have hL : ∀ x, ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv ≫
      (ψ₁ ≫ aV sB V u).appTop) x = ψ₁.appTop (phiV sB V u x) := by
    intro x
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply, aV_appTop]
  have hR : ∀ x, ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv ≫
      ((U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ).appTop) x =
        ρ (AddMonoidAlgebra.mapDomainRingHom k θ x) := by
    intro x
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply, bQ_appTop,
      appTop_toSpecΓ_spec (CommRingCat.ofHom ρ)]
    rfl
  apply hom_ext_spec
  apply CommRingCat.hom_ext
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · show ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv ≫
      (ψ₁ ≫ aV sB V u).appTop) (MvPolynomial.C c) = ((Scheme.ΓSpecIso (.of
        (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv ≫
      ((U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ).appTop) (MvPolynomial.C c)
    rw [hL, hR]
    have h1 : phiV sB V u (MvPolynomial.C c) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop) c := MvPolynomial.eval₂_C _ _ _
    rw [h1, mapDomain_C, hscal]
    rw [Scheme.Hom.comp_appTop ψ₁ (V.ι ≫ sB)]
    rfl
  · show ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv ≫
      (ψ₁ ≫ aV sB V u).appTop) (MvPolynomial.X i) = ((Scheme.ΓSpecIso (.of
        (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv ≫
      ((U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ).appTop) (MvPolynomial.X i)
    rw [hL, hR]
    have h1 : phiV sB V u (MvPolynomial.X i) = V.topIso.inv (u i.down) :=
      MvPolynomial.eval₂_X _ _ _
    rw [h1]
    have h2 : AddMonoidAlgebra.mapDomainRingHom k θ (MvPolynomial.X i) =
        AddMonoidAlgebra.of' k Q (θ (Finsupp.single i 1)) := by
      have : (MvPolynomial.X i : MvPolynomial (ULift.{u} (Fin r)) k) =
        AddMonoidAlgebra.single (Finsupp.single i 1) 1 := rfl
      rw [this]
      show AddMonoidAlgebra.mapDomain θ _ = _
      rw [AddMonoidAlgebra.mapDomain_single]
      rfl
    rw [h2, hθ]

/-- The morphism `U ⟶ V ×_{𝔸^r} 𝔸_Q × 𝔸^m` with the prescribed components. -/
private noncomputable def modelMor (ψ₁ : U ⟶ V.toScheme) (ρ : AddMonoidAlgebra k Q →+* Γ(U, ⊤))
    (hc : ψ₁ ≫ aV sB V u = (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ)
    (y : Fin m → Γ(U, ⊤)) : U ⟶ Mdl sB V u θ m :=
  AffineSpace.homOfVector (pullback.lift ψ₁ (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) hc)
    (fun j : ULift.{u} (Fin m) ↦ y j.down)

private theorem modelMor_over (ψ₁ : U ⟶ V.toScheme) (ρ : AddMonoidAlgebra k Q →+* Γ(U, ⊤))
    (hc : ψ₁ ≫ aV sB V u = (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ)
    (y : Fin m → Γ(U, ⊤)) :
    modelMor sB V u θ m ψ₁ ρ hc y ≫ (Mdl sB V u θ m ↘ pullback (aV sB V u) (bQ (k := k) θ)) =
      pullback.lift ψ₁ (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) hc :=
  AffineSpace.homOfVector_over _ _

private theorem modelMor_prV (ψ₁ : U ⟶ V.toScheme) (ρ : AddMonoidAlgebra k Q →+* Γ(U, ⊤))
    (hc : ψ₁ ≫ aV sB V u = (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ)
    (y : Fin m → Γ(U, ⊤)) :
    modelMor sB V u θ m ψ₁ ρ hc y ≫ prVm sB V u θ m = ψ₁ := by
  rw [prVm, ← Category.assoc, modelMor_over, pullback.lift_fst]

private theorem modelMor_prQ (ψ₁ : U ⟶ V.toScheme) (ρ : AddMonoidAlgebra k Q →+* Γ(U, ⊤))
    (hc : ψ₁ ≫ aV sB V u = (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ)
    (y : Fin m → Γ(U, ⊤)) :
    modelMor sB V u θ m ψ₁ ρ hc y ≫ prQm sB V u θ m =
      U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ) := by
  rw [prQm, ← Category.assoc, modelMor_over, pullback.lift_snd]

private theorem modelMor_coord (ψ₁ : U ⟶ V.toScheme) (ρ : AddMonoidAlgebra k Q →+* Γ(U, ⊤))
    (hc : ψ₁ ≫ aV sB V u = (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ)
    (y : Fin m → Γ(U, ⊤)) (j : ULift.{u} (Fin m)) :
    (modelMor sB V u θ m ψ₁ ρ hc y).appTop (coordM sB V u θ m j) = y j.down :=
  AffineSpace.homOfVector_appTop_coord _ _ _

private theorem modelMor_monoM (ψ₁ : U ⟶ V.toScheme) (ρ : AddMonoidAlgebra k Q →+* Γ(U, ⊤))
    (hc : ψ₁ ≫ aV sB V u = (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρ)) ≫ bQ (k := k) θ)
    (y : Fin m → Γ(U, ⊤)) (q : Q) :
    (modelMor sB V u θ m ψ₁ ρ hc y).appTop (monoM sB V u θ m q) =
      ρ (AddMonoidAlgebra.of' k Q q) := by
  have := modelMor_prQ sB V u θ m ψ₁ ρ hc y
  have h2 : (modelMor sB V u θ m ψ₁ ρ hc y).appTop (monoM sB V u θ m q) =
      (modelMor sB V u θ m ψ₁ ρ hc y ≫ prQm sB V u θ m).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)) := by
    rw [Scheme.Hom.comp_appTop]; rfl
  rw [h2, this]
  exact appTop_toSpecΓ_spec (CommRingCat.ofHom ρ) _

/-- The constants of `𝔸_Q` pulled back to the model are those of `V`. -/
private theorem prQm_scalar (c : k) :
    (prQm sB V u θ m).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (algebraMap k (AddMonoidAlgebra k Q) c)) =
      (prVm sB V u θ m).appTop ((V.ι ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv c)) := by
  have hcond : prQm sB V u θ m ≫ bQ (k := k) θ = prVm sB V u θ m ≫ aV sB V u := by
    rw [prQm, prVm, Category.assoc, Category.assoc, pullback.condition]
  have h := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hcond) ((Scheme.ΓSpecIso (.of
    (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).inv (MvPolynomial.C c))
  rw [Scheme.Hom.comp_appTop (prQm sB V u θ m) (bQ (k := k) θ),
    Scheme.Hom.comp_appTop (prVm sB V u θ m) (aV sB V u), CommRingCat.comp_apply,
    CommRingCat.comp_apply, bQ_appTop, aV_appTop, mapDomain_C] at h
  have h1 : phiV sB V u (MvPolynomial.C c) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop) c := MvPolynomial.eval₂_C _ _ _
  rw [h1] at h
  exact h

end Model

/-- A function which is an eigenfunction under all `k`-points of a finite diagonalizable group is
homogeneous of the corresponding degree. -/
private theorem mem_homogeneousSections_of_rho {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    (s : Γ(X.left, ⊤)) (χ : N)
    (hs : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      (lift (toUnit X ≫ h) (𝟙 X) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := X)).left.appTop s =
        (toUnit X ≫ h).left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv
          (AddMonoidAlgebra.of' k N χ)) * s) :
    s ∈ homogeneousSections χ X ⊤ := by
  classical
  haveI : NeZero (AddMonoid.exponent N) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  haveI : HasEnoughRootsOfUnity k (AddMonoid.exponent N) := inferInstance
  refine mem_of_rho X (fun h => ?_)
  rw [← appTop_toUnit_pt]
  exact hs h

end Aux

set_option maxHeartbeats 4000000 in
/-- **The equivariant map of a simple action is étale at the point.** Let `c` be a toroidal chart
with an action of `H = Spec k[N]` on its source `S̃`, `w̃` a `k`-point of `S̃`, `χ : Qᵍᵖ → N` and
`υ : Qᵍᵖ → 𝒪(S̃)ˣ` with `υ(b)(w̃) = 1` such that `g_q = υ(q) ψ₀^* χ^q` is semi-invariant of
weight `χ(q)`, `g_{θ(e_i)} = u_i ∘ f ∘ ξ` and `g_q = ψ₀^* χ^q` on the face of `ψ₀(w̃)`, and let
`y_j` be semi-invariant of weight `λ_j`, vanishing at `w̃`, with
`𝔪/𝔪² = E₁ + ∑_j k [y_j]`. Then there is `ψ : S̃ ⟶ V ×_{𝔸^r} 𝔸_Q × 𝔸^m` with
`pr_V ∘ ψ = f ∘ ξ`, `ψ^* χ^q = g_q` homogeneous of degree `χ(q)`, `ψ^* z_j = y_j` homogeneous of
degree `λ_j`, `ψ(w̃) = (f(ξ(w̃)), a, 0)`, and `ψ` étale on a neighbourhood of `w̃`. -/
@[mmp "lem_tzn1_qt_simple_chart_etale"]
public theorem ToroidalChartOverBase.exists_homogeneous_modelMorphism_etale
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N]
    {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B}
    {DS : S.IdealSheafData} {s : S} (c : ToroidalChartOverBase sB DB f DS s)
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (Over.mk (c.φ ≫ f ≫ sB))]
    (w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (c.φ ≫ f ≫ sB))
    (χ : Algebra.GrothendieckAddGroup c.Q →+ N)
    (υ : Multiplicative (Algebra.GrothendieckAddGroup c.Q) →* (Γ(c.U, ⊤))ˣ)
    (y : Fin c.m → Γ(c.U, ⊤)) (wt : Fin c.m → N) :
    -- the point `w̃ ∈ S̃`
    let x : c.U := w'.left (IsLocalRing.closedPoint k)
    -- the morphism `u : V ⟶ 𝔸^r`
    let a : c.V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
            Γ(c.V.toScheme, ⊤))
    -- the morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`
    let b : Spec (.of (AddMonoidAlgebra k c.Q)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ))
    -- the projection `pr_V : V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ V`
    let prV : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ c.V.toScheme :=
      (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b
    -- the projection `ϖ : V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b
    -- the image `a₀ ∈ 𝔸_Q` of `ψ₀(w̃)`
    let a₀ : Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (w'.left ≫ c.ψ ≫ prQ) (IsLocalRing.closedPoint k)
    -- `ρ_h`, the pullback along `x ↦ h · x` on `𝒪(S̃)`
    let ρ : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) →
          Γ(c.U, ⊤) → Γ(c.U, ⊤) := fun h ↦
      (lift (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h) (𝟙 (Over.mk (c.φ ≫ f ≫ sB))) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (c.φ ≫ f ≫ sB))).left.appTop
    -- the value `λ(h)` of a character `λ ∈ N = X(H)` at `h`, as a constant function on `S̃`
    let chr : (𝟙_ (Over (Spec (.of k))) ⟶
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) → N → Γ(c.U, ⊤) :=
      fun h l ↦ (toUnit (Over.mk (c.φ ≫ f ≫ sB)) ≫ h).left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N l))
    -- the monomials `ψ₀^* χ^q` on `S̃`
    let mon : c.Q → Γ(c.U, ⊤) := fun q ↦ c.ψ.appTop (prQ.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)))
    -- `g_q = υ(q) ψ₀^* χ^q`
    let g : c.Q → Γ(c.U, ⊤) := fun q ↦
      (υ (.ofAdd (Algebra.GrothendieckAddGroup.of q)) : Γ(c.U, ⊤)) * mon q
    -- the germ at `w̃` of a function on `S̃`
    let germ : Γ(c.U, ⊤) → c.U.presheaf.stalk x := fun g ↦ c.U.presheaf.germ ⊤ x trivial g
    -- the constant function on `S̃` with the value of `g` at `w̃`
    let val : Γ(c.U, ⊤) → Γ(c.U, ⊤) := fun g ↦ (c.φ ≫ f ≫ sB).appTop (w'.left.appTop g)
    -- `υ(b)(w̃) = 1`
    (∀ b, w'.left.appTop (υ b : Γ(c.U, ⊤)) = 1) →
    -- `ρ_h(g_q) = χ(q)(h) g_q`
    (∀ h (q : c.Q), ρ h (g q) = chr h (χ (Algebra.GrothendieckAddGroup.of q)) * g q) →
    -- `g_{θ(e_i)} = u_i ∘ f ∘ ξ`
    (∀ i : ULift.{u} (Fin c.r), g (c.θ (Finsupp.single i 1)) =
      (c.ψ ≫ prV).appTop (c.V.topIso.inv (c.u i.down))) →
    -- `g_q = ψ₀^* χ^q` for `q ∈ F`
    (∀ q ∈ faceOfPoint k c.Q a₀, g q = mon q) →
    -- `y_j(w̃) = 0`
    (∀ j, w'.left.appTop (y j) = 0) →
    -- `ρ_h(y_j) = λ_j(h) y_j`
    (∀ h j, ρ h (y j) = chr h (wt j) * y j) →
    -- `E = E₁ + ∑_j k [y_j]`
    Submodule.span (IsLocalRing.ResidueField (c.U.presheaf.stalk x))
        (((IsLocalRing.maximalIdeal (c.U.presheaf.stalk x)).toCotangent ''
          {e | (e : c.U.presheaf.stalk x) ∈
            (c.ψ ≫ prV).stalkMap x '' (IsLocalRing.maximalIdeal
              (c.V.toScheme.presheaf.stalk ((c.ψ ≫ prV) x))) ∨
            (∃ q : c.Q, (e : c.U.presheaf.stalk x) = germ (mon q - val (mon q))) ∨
            ∃ j, (e : c.U.presheaf.stalk x) = germ (y j)}) :
          Set (IsLocalRing.CotangentSpace (c.U.presheaf.stalk x))) = ⊤ →
    ∃ ψ : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b),
      -- `pr_V ∘ ψ = f ∘ ξ`
      ψ ≫ prV ≫ c.V.ι = c.φ ≫ f ∧
      -- `ψ^* χ^q = g_q`, homogeneous of degree `χ(q)`
      (∀ q : c.Q, ψ.appTop (prQ.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) =
        g q) ∧
      (∀ q : c.Q, ψ.appTop (prQ.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) ∈
        homogeneousSections (χ (Algebra.GrothendieckAddGroup.of q)) (Over.mk (c.φ ≫ f ≫ sB)) ⊤) ∧
      -- `ψ^* z_j = y_j`, homogeneous of degree `λ_j`
      (∀ j : ULift.{u} (Fin c.m), ψ.appTop (AffineSpace.coord (pullback a b) j) = y j.down) ∧
      (∀ j : ULift.{u} (Fin c.m), ψ.appTop (AffineSpace.coord (pullback a b) j) ∈
        homogeneousSections (wt j.down) (Over.mk (c.φ ≫ f ≫ sB)) ⊤) ∧
      -- `ψ(w̃) = (f(ξ(w̃)), a, 0)`
      w'.left ≫ ψ ≫ prQ = w'.left ≫ c.ψ ≫ prQ ∧
      (∀ j : ULift.{u} (Fin c.m),
        w'.left.appTop (ψ.appTop (AffineSpace.coord (pullback a b) j)) = 0) ∧
      -- `ψ` is étale at `w̃`
      ∃ U : c.U.Opens, x ∈ U ∧ Etale (U.ι ≫ ψ) := by
  intro x a b prV prQ a₀ ρ chr mon g germ val hυ1 hρg hgθ hgF hy0 hρy hspan
  have hp : w'.left ≫ (c.φ ≫ f ≫ sB) = 𝟙 _ := Over.w w'
  have hψ₁ : (c.ψ ≫ prV) ≫ c.V.ι ≫ sB = c.φ ≫ f ≫ sB :=
    calc (c.ψ ≫ prV) ≫ c.V.ι ≫ sB = (c.ψ ≫ prV ≫ c.V.ι) ≫ sB := by simp only [Category.assoc]
      _ = (c.φ ≫ f) ≫ sB := congrArg (· ≫ sB) c.pr_comp_ψ
      _ = c.φ ≫ f ≫ sB := Category.assoc _ _ _
  let sig : k →+* Γ(c.U, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.φ ≫ f ≫ sB).appTop).hom
  let monR : AddMonoidAlgebra k c.Q →+* Γ(c.U, ⊤) :=
    ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv ≫ prQ.appTop ≫ c.ψ.appTop).hom
  let gm : Multiplicative c.Q →* Γ(c.U, ⊤) :=
    ((Units.coeHom Γ(c.U, ⊤)).comp (υ.comp (AddMonoidHom.toMultiplicative
      (Algebra.GrothendieckAddGroup.of (M := c.Q))))) *
      (monR.toMonoidHom.comp (AddMonoidAlgebra.of k c.Q))
  have hgm : ∀ q : c.Q, gm (Multiplicative.ofAdd q) = g q := fun q => rfl
  let ρQ : AddMonoidAlgebra k c.Q →+* Γ(c.U, ⊤) :=
    AddMonoidAlgebra.liftNCRingHom sig gm (fun _ _ => Commute.all _ _)
  have hρQ_of : ∀ q : c.Q, ρQ (AddMonoidAlgebra.of' k c.Q q) = g q := by
    intro q
    show AddMonoidAlgebra.liftNC sig.toAddMonoidHom gm (AddMonoidAlgebra.single q 1) = _
    rw [AddMonoidAlgebra.liftNC_single]
    show sig 1 * gm (Multiplicative.ofAdd q) = g q
    rw [map_one, one_mul]
    exact hgm q
  have hρQ_single : ∀ q : c.Q, ρQ (AddMonoidAlgebra.single q 1) = g q := by
    intro q
    show AddMonoidAlgebra.liftNC sig.toAddMonoidHom gm (AddMonoidAlgebra.single q 1) = _
    rw [AddMonoidAlgebra.liftNC_single]
    show sig 1 * gm (Multiplicative.ofAdd q) = g q
    rw [map_one, one_mul]
    exact hgm q
  have hρQ_alg : ∀ c' : k, ρQ (algebraMap k _ c') = sig c' := by
    intro c'
    show AddMonoidAlgebra.liftNC sig.toAddMonoidHom gm (AddMonoidAlgebra.single 0 c') = _
    rw [AddMonoidAlgebra.liftNC_single, ofAdd_zero, map_one, mul_one]
    rfl
  have hscal : ∀ c' : k, ρQ (algebraMap k _ c') =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ ((c.ψ ≫ prV) ≫ c.V.ι ≫ sB).appTop) c' := by
    intro c'
    rw [hψ₁]
    exact hρQ_alg c'
  have hθ : ∀ i : ULift.{u} (Fin c.r), ρQ (AddMonoidAlgebra.of' k c.Q
      (c.θ (Finsupp.single i 1))) = (c.ψ ≫ prV).appTop (c.V.topIso.inv (c.u i.down)) :=
    fun i => (hρQ_of _).trans (hgθ i)
  have hc := compat_model sB c.V c.u c.θ (c.ψ ≫ prV) ρQ hscal hθ
  obtain ⟨ψ, hψV, hψQ, hψmon, hψcoord⟩ : ∃ ψ : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b),
      ψ ≫ prV = c.ψ ≫ prV ∧
      ψ ≫ prQ = c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρQ) ∧
      (∀ q : c.Q, ψ.appTop (prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q))) = g q) ∧
      (∀ j : ULift.{u} (Fin c.m), ψ.appTop (AffineSpace.coord (pullback a b) j) = y j.down) :=
    ⟨modelMor sB c.V c.u c.θ c.m (c.ψ ≫ prV) ρQ hc y,
      modelMor_prV sB c.V c.u c.θ c.m (c.ψ ≫ prV) ρQ hc y,
      modelMor_prQ sB c.V c.u c.θ c.m (c.ψ ≫ prV) ρQ hc y,
      fun q => (modelMor_monoM sB c.V c.u c.θ c.m (c.ψ ≫ prV) ρQ hc y q).trans (hρQ_of q),
      modelMor_coord sB c.V c.u c.θ c.m (c.ψ ≫ prV) ρQ hc y⟩
  refine ⟨ψ, ?_⟩
  have hev : ∀ s' : Γ(Spec (.of k), ⊤), w'.left.appTop ((c.φ ≫ f ≫ sB).appTop s') = s' := by
    intro s'
    have := congrArg Scheme.Hom.appTop hp
    rw [Scheme.Hom.comp_appTop] at this
    exact ConcreteCategory.congr_hom this s'
  have hpt : w'.left ≫ (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρQ)) =
      w'.left ≫ c.ψ ≫ prQ := by
    have hL : ∀ x, ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv ≫
        (w'.left ≫ (c.U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom ρQ))).appTop) x =
          w'.left.appTop (ρQ x) := by
      intro x
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
        appTop_toSpecΓ_spec (CommRingCat.ofHom ρQ)]
      rfl
    have hR : ∀ x, ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv ≫
        (w'.left ≫ c.ψ ≫ prQ).appTop) x =
          w'.left.appTop (c.ψ.appTop (prQ.appTop ((Scheme.ΓSpecIso
            (.of (AddMonoidAlgebra k c.Q))).inv x))) := by
      intro x
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop c.ψ prQ]
      rfl
    apply hom_ext_spec
    apply CommRingCat.hom_ext
    refine AddMonoidAlgebra.ringHom_ext (fun b' => ?_) (fun q => ?_)
    · refine (hL _).trans (Eq.trans ?_ (hR _).symm)
      have e1 : ρQ (AddMonoidAlgebra.single 0 b') = sig b' := hρQ_alg b'
      have e2 : prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
          (AddMonoidAlgebra.single 0 b')) =
          prV.appTop ((c.V.ι ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv b')) :=
        prQm_scalar sB c.V c.u c.θ c.m b'
      have e3 : c.ψ.appTop (prV.appTop ((c.V.ι ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv b'))) =
          (c.φ ≫ f ≫ sB).appTop ((Scheme.ΓSpecIso (.of k)).inv b') := by
        have h5 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hψ₁)
          ((Scheme.ΓSpecIso (.of k)).inv b')
        rw [Scheme.Hom.comp_appTop (c.ψ ≫ prV) (c.V.ι ≫ sB), CommRingCat.comp_apply,
          Scheme.Hom.comp_appTop c.ψ prV, CommRingCat.comp_apply] at h5
        exact h5
      rw [e1, e2, e3]
      exact congrArg _ rfl
    · refine (hL (AddMonoidAlgebra.single q 1)).trans
        (Eq.trans ?_ (hR (AddMonoidAlgebra.single q 1)).symm)
      refine (congrArg w'.left.appTop (hρQ_single q)).trans ?_
      show w'.left.appTop ((υ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q)) :
        Γ(c.U, ⊤)) * mon q) = w'.left.appTop (mon q)
      rw [map_mul, hυ1, one_mul]
  refine ⟨?_, hψmon, ?_, hψcoord, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc]
    exact (congrArg (· ≫ c.V.ι) hψV).trans c.pr_comp_ψ
  · intro q
    rw [hψmon q]
    exact mem_homogeneousSections_of_rho _ _ _ (fun h => hρg h q)
  · intro j
    rw [hψcoord j]
    exact mem_homogeneousSections_of_rho _ _ _ (fun h => hρy h j.down)
  · rw [hψQ]
    exact hpt
  · intro j
    rw [hψcoord j]
    exact hy0 j.down
  · haveI hlftU : LocallyOfFiniteType (c.φ ≫ f ≫ sB) := by
      have := c.locallyOfFiniteType_aux'
      rwa [Category.assoc] at this
    let σ : Limits.pullback a b ⟶ Spec (.of k) := pullback.fst a b ≫ c.V.ι ≫ sB
    haveI hlftM : LocallyOfFiniteType
        ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ σ) := by
      haveI hV : LocallyOfFiniteType (c.V.ι ≫ sB) :=
        locallyOfFiniteType_ι_comp_aux' sB c.V c.u c.isBaseChart
      haveI : AddMonoid.FG c.Q := inferInstance
      haveI : LocallyOfFiniteType b := by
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
      haveI : LocallyOfFiniteType (pullback.fst a b) := inferInstance
      haveI : LocallyOfFiniteType (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) :=
        inferInstance
      show LocallyOfFiniteType ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫
        pullback.fst a b ≫ c.V.ι ≫ sB)
      infer_instance
    have hψ₀sM : c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ σ) =
        c.φ ≫ f ≫ sB :=
      calc c.ψ ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ σ)
          = (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫
              c.V.ι) ≫ sB := by simp only [σ, Category.assoc]
        _ = (c.φ ≫ f) ≫ sB := congrArg (· ≫ sB) c.pr_comp_ψ
        _ = c.φ ≫ f ≫ sB := Category.assoc _ _ _
    have hψsM : ψ ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ σ) =
        c.φ ≫ f ≫ sB :=
      calc ψ ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ σ)
          = (ψ ≫ prV) ≫ c.V.ι ≫ sB := by simp only [σ, prV, Category.assoc]
        _ = (c.ψ ≫ prV) ≫ c.V.ι ≫ sB := by rw [hψV]
        _ = c.φ ≫ f ≫ sB := hψ₁
    let s0 : ULift.{u} (Fin c.m) → Γ(Spec (.of k), ⊤) := fun j ↦
      -(w'.left.appTop (c.ψ.appTop (AffineSpace.coord (pullback a b) j)))
    let ψ₀' : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b) := c.ψ ≫ shiftAff σ s0
    haveI : Etale ψ₀' := by
      haveI := c.etale_ψ
      show Etale (c.ψ ≫ shiftAff σ s0)
      infer_instance
    have h₀' : ψ₀' ≫ ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ σ) =
        c.φ ≫ f ≫ sB := by
      rw [← hψ₀sM]
      simp only [ψ₀', Category.assoc, shiftAff_over_assoc]
    have hpψ : w'.left ≫ ψ = w'.left ≫ ψ₀' := by
      apply AffineSpace.hom_ext
      · apply pullback.hom_ext
        · simp only [ψ₀', Category.assoc, shiftAff_over_assoc]
          exact congrArg (w'.left ≫ ·) hψV
        · simp only [ψ₀', Category.assoc, shiftAff_over_assoc]
          exact (congrArg (w'.left ≫ ·) hψQ).trans hpt
      · intro j
        have e1 : (w'.left ≫ ψ).appTop (AffineSpace.coord (pullback a b) j) = 0 := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hψcoord j]
          exact hy0 j.down
        have e2 : (w'.left ≫ ψ₀').appTop (AffineSpace.coord (pullback a b) j) = 0 := by
          show (w'.left ≫ (c.ψ ≫ shiftAff σ s0)).appTop _ = 0
          rw [Scheme.Hom.comp_appTop w'.left (c.ψ ≫ shiftAff σ s0), CommRingCat.comp_apply,
            Scheme.Hom.comp_appTop c.ψ (shiftAff σ s0), CommRingCat.comp_apply, shiftAff_coord,
            map_add, map_add]
          have h3 : c.ψ.appTop ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b ≫ σ).appTop
              (s0 j)) = (c.φ ≫ f ≫ sB).appTop (s0 j) := by
            rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hψ₀sM]
          rw [h3, hev]
          show _ + -(w'.left.appTop (c.ψ.appTop (AffineSpace.coord (pullback a b) j))) = 0
          exact add_neg_cancel _
        rw [e1, e2]
    haveI : IsLocallyNoetherian c.U := LocallyOfFiniteType.isLocallyNoetherian (c.φ ≫ f ≫ sB)
    have hV : ∀ (F' : c.U ⟶ c.V.toScheme) (_ : ψ ≫ prV = F')
        (t : c.V.toScheme.presheaf.stalk (F' (w'.left (IsLocalRing.closedPoint k)))),
        t ∈ IsLocalRing.maximalIdeal _ →
          (F'.stalkMap (w'.left (IsLocalRing.closedPoint k))) t ∈
            (IsLocalRing.maximalIdeal ((𝔸(ULift.{u} (Fin c.m); pullback a b)).presheaf.stalk
              (ψ (w'.left (IsLocalRing.closedPoint k))))).map
              (ψ.stalkMap (w'.left (IsLocalRing.closedPoint k))).hom := by
      intro F' hF'
      subst hF'
      intro t ht
      have e := ConcreteCategory.congr_hom
        (Scheme.Hom.stalkMap_comp ψ prV (w'.left (IsLocalRing.closedPoint k))) t
      exact (congrArg (· ∈ _) e).mpr (Ideal.mem_map_of_mem _ (IsLocalRing.map_maximalIdeal_le
        (prV.stalkMap (ψ (w'.left (IsLocalRing.closedPoint k)))).hom (Ideal.mem_map_of_mem _ ht)))
    have hcot : IsLocalRing.maximalIdeal (c.U.presheaf.stalk (w'.left (IsLocalRing.closedPoint k))) ≤
        (IsLocalRing.maximalIdeal ((𝔸(ULift.{u} (Fin c.m); pullback a b)).presheaf.stalk
          (ψ (w'.left (IsLocalRing.closedPoint k))))).map
          (ψ.stalkMap (w'.left (IsLocalRing.closedPoint k))).hom ⊔
        IsLocalRing.maximalIdeal (c.U.presheaf.stalk (w'.left (IsLocalRing.closedPoint k))) ^ 2 := by
      refine maximalIdeal_le_of_span _ _ ?_ hspan
      rintro ⟨e, he⟩ hmem
      rcases hmem with ⟨t, ht, rfl⟩ | ⟨q, rfl⟩ | ⟨j, rfl⟩
      · exact Ideal.mem_sup_left (hV (c.ψ ≫ prV) hψV t ht)
      · obtain ⟨d, hd, hdφ⟩ := exists_defect_germ ψ
          ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ σ) (c.φ ≫ f ≫ sB) hψsM
          w'.left hp (prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
            (AddMonoidAlgebra.of' k c.Q q)))
        rw [hψmon q] at hdφ
        have hdg : germ (g q - val (g q)) =
            (ψ.stalkMap (w'.left (IsLocalRing.closedPoint k))).hom d := hdφ.symm
        have hmemd := (congrArg (· ∈ _) hdg).mpr (Ideal.mem_map_of_mem _ hd)
        obtain ⟨υq, hυq⟩ : ∃ z : Γ(c.U, ⊤), z =
            ↑(υ (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q))) := ⟨_, rfl⟩
        have hgq : g q = υq * mon q := by rw [hυq]
        have hυq1 : w'.left.appTop υq = 1 := by rw [hυq]; exact hυ1 _
        by_cases hqF : q ∈ faceOfPoint k c.Q a₀
        · have hq : germ (mon q - val (mon q)) = germ (g q - val (g q)) := by
            rw [hgF q hqF]
          exact Ideal.mem_sup_left ((congrArg (· ∈ _) hq).mpr hmemd)
        · have hr : AddMonoidAlgebra.of' k c.Q q ∈
              ((c.ψ ≫ prQ) (w'.left (IsLocalRing.closedPoint k))).asIdeal := not_not.1 hqF
          have hmg : germ (mon q) ∈
              IsLocalRing.maximalIdeal (c.U.presheaf.stalk (w'.left (IsLocalRing.closedPoint k))) :=
            germ_appTop_mem_maximalIdeal (c.ψ ≫ prQ) _ _ hr
          have hmon0 : w'.left.appTop (mon q) = 0 :=
            eval_eq_zero_of_mem_pointIdeal w'.left (IsLocalRing.closedPoint k) (mon q) hmg
          have hυm : germ (υq - 1) ∈
              IsLocalRing.maximalIdeal (c.U.presheaf.stalk (w'.left (IsLocalRing.closedPoint k))) :=
            mem_pointIdeal_of_eval_eq_zero (U := c.U) w'.left (IsLocalRing.closedPoint k) (υq - 1)
              (by rw [map_sub, hυq1, map_one, sub_self])
          have hv1 : val (mon q) = 0 := by
            show (c.φ ≫ f ≫ sB).appTop (w'.left.appTop (mon q)) = 0
            rw [hmon0, map_zero]
          have hv2 : val (g q) = 0 := by
            show (c.φ ≫ f ≫ sB).appTop (w'.left.appTop (g q)) = 0
            rw [hgq, map_mul, hmon0, mul_zero, map_zero]
          have key : germ (mon q - val (mon q)) - germ (g q - val (g q)) ∈
              IsLocalRing.maximalIdeal (c.U.presheaf.stalk (w'.left (IsLocalRing.closedPoint k)))
                ^ 2 := by
            rw [hv1, hv2, hgq]
            have e : germ (mon q - 0) - germ (υq * mon q - 0) = -(germ (υq - 1) * germ (mon q)) := by
              show (c.U.presheaf.germ ⊤ x trivial).hom (mon q - 0) -
                (c.U.presheaf.germ ⊤ x trivial).hom (υq * mon q - 0) =
                -((c.U.presheaf.germ ⊤ x trivial).hom (υq - 1) *
                  (c.U.presheaf.germ ⊤ x trivial).hom (mon q))
              rw [← map_sub, ← map_mul, ← map_neg]
              congr 1
              ring
            rw [e, pow_two]
            exact neg_mem (Ideal.mul_mem_mul hυm hmg)
          have hsum := add_mem (Ideal.mem_sup_left hmemd) (Ideal.mem_sup_right key)
          rwa [add_sub_cancel] at hsum
      · obtain ⟨d, hd, hdφ⟩ := exists_defect_germ ψ
          ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ σ) (c.φ ≫ f ≫ sB) hψsM
          w'.left hp (AffineSpace.coord (pullback a b) (ULift.up j))
        rw [hψcoord, hy0 j, map_zero, sub_zero] at hdφ
        have h1 : germ (y j) = (ψ.stalkMap (w'.left (IsLocalRing.closedPoint k))).hom d :=
          hdφ.symm
        exact Ideal.mem_sup_left ((congrArg (· ∈ _) h1).mpr (Ideal.mem_map_of_mem _ hd))
    exact exists_mem_etale_of_cotangent (c.φ ≫ f ≫ sB)
      ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ σ) ψ₀' ψ h₀' hψsM w'.left hp hpψ
      hcot

end MMP
