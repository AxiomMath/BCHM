module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.RationalBaseFace
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCharacterAction
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.RationalBaseFace
import all MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCharacterAction

/-!
# Reindexing a chart model along a bijection

Let `k` be a field, `B` a `k`-scheme, `V ⊆ B` an open subscheme, `u : E₁ → 𝒪(V)` a family of
functions, `θ : ℕ^{E₁} → P` a homomorphism of commutative monoids and `ι` a type. Write
`𝔸_P = Spec k[P]` and `𝔸^{E₁} = Spec k[ℕ^{E₁}]`; the family `u` defines a morphism `V → 𝔸^{E₁}` and
`θ` induces a morphism `𝔸_P → 𝔸^{E₁}`. The chart model of `(u, θ, ι)` is
`M = V ×_{𝔸^{E₁}} 𝔸_P × 𝔸^ι`, with projections `pr_V : M → V` and `ϖ : M → 𝔸_P`, coordinates `z_j`
on `𝔸^ι` and boundary `∂M = ϖ⁻¹(∂𝔸_P)`, where `∂𝔸_P` is the toric boundary of `𝔸_P`.

For a bijection `σ : E₂ ≃ E₁`, write `u^σ = u ∘ σ` and `θ^σ = θ ∘ σ_*`, where
`σ_* : ℕ^{E₂} ≅ ℕ^{E₁}` is the isomorphism induced by `σ`, and let `M^σ` be the chart model of
`(u^σ, θ^σ, ι)`.

There is an isomorphism `Φ : M ≅ M^σ` of `k`-schemes compatible with `pr_V`, `ϖ`, the `z_j` and the
boundaries; `θ^σ` is injective on group completions iff `θ` is, and `θ^σ(e_j)` is a unit iff
`θ(e_{σ j})` is, for the basis vectors `e_j` of `ℕ^{E₂}`.

Moreover, let `N` be a commutative monoid, `χ : P → N` a homomorphism and `w : ι → N`. An action of
`H = Spec k[N]` on `M` that is trivial on `V`, under which `ϖ^* t^p` has degree `χ(p)` for the
monomials `t^p ∈ k[P]` and `z_j` has degree `w_j`, transports along `Φ` to an action on `M^σ` that
is again trivial on `V`, under which `ϖ^* t^p` has degree `χ(p)` and `z_j` has degree `w_j`.

## Main results

* `exists_isIso_toroidalModel_reindex`: the chart models `M` and `M^σ` are isomorphic compatibly
  with projections, coordinates, boundaries and actions of `H`.

## Implementation notes

* The model `V ×_{𝔸^{E₁}} 𝔸_P × 𝔸^ι` is the relative affine space `𝔸(ι; V ×_{𝔸^{E₁}} 𝔸_P)`, and
  `∂M` is the preimage of `monoidToricBoundary k P` under `ϖ`. The index sets `E₁, E₂` are
  arbitrary types, whereas in [AT14] they are finite.
* In [AT14], `k = ℂ`, `V` is affine and `P` is toric; here `k` is any field, `V` any open subscheme
  and `P` any commutative monoid.
* `Φ` is a morphism in `Over (Spec k)`, and `Φ^* z_j = z_j` holds in global sections. The `z_j`
  may have arbitrary degrees `w : ι → N`; [AT14] treats the case `w = 0`.
* The transported action is expressed as an action on `M^σ` for which `Φ` is equivariant; since `Φ`
  is an isomorphism, such an action is unique.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*][AT14], arXiv:1407.2629
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

open GoodChart

/-- If `e : Y ≅ X` is compatible with morphisms `πY : Y ⟶ Z` and `πX : X ⟶ Z`, and the action of
`G` on `Y` is trivial over `Z`, then so is the action on `X` transported along `e`. -/
private theorem triv_of_modObjOfIso_reindex {k : Type u} [Field k] {G Y X : Over (Spec (.of k))}
    [MonObj G] [ModObj G Y] (e : Y ≅ X) {Z : Scheme.{u}} (πY : Y.left ⟶ Z) (πX : X.left ⟶ Z)
    (h : e.hom.left ≫ πX = πY)
    (ht : (ModObj.smul (M := G) (X := Y)).left ≫ πY = (snd G Y).left ≫ πY) :
    letI := modObjOfIso (G := G) e
    (ModObj.smul (M := G) (X := X)).left ≫ πX = (snd G X).left ≫ πX := by
  letI := modObjOfIso (G := G) e
  have hs : (ModObj.smul (M := G) (X := X)).left =
      (G ◁ e.inv).left ≫ (ModObj.smul (M := G) (X := Y)).left ≫ e.hom.left := by
    rw [modObjOfIso_smul]
    rfl
  have hsnd : (G ◁ e.inv).left ≫ (snd G Y).left = (snd G X).left ≫ e.inv.left :=
    congrArg Over.Hom.left (whiskerLeft_snd G e.inv)
  have hinv : e.inv.left ≫ πY = πX := by
    rw [← h, ← Category.assoc, ← Over.comp_left, e.inv_hom_id]
    simp
  rw [hs, Category.assoc, Category.assoc, h, ht, ← Category.assoc, hsnd, Category.assoc, hinv]

/-- **Reindexing a chart model.** Let `u : E₁ → 𝒪(V)`, `θ : ℕ^{E₁} → P`, and for a bijection
`σ : E₂ ≃ E₁` let `u^σ = u ∘ σ` and `θ^σ = θ ∘ σ_*`. Then `θ^σ` is injective on group completions
iff `θ` is, `θ^σ(e_j)` is a unit iff `θ(e_{σ j})` is, and there is an isomorphism of `k`-schemes
`Φ : M = V ×_{𝔸^{E₁}} 𝔸_P × 𝔸^ι ⟶ M^σ = V ×_{𝔸^{E₂}} 𝔸_P × 𝔸^ι` with `pr_V ∘ Φ = pr_V`,
`ϖ ∘ Φ = ϖ`, `Φ^* z_j = z_j` and `Φ⁻¹(∂M^σ) = ∂M`. Moreover, if `H = Spec k[N]` acts on `M`
trivially on `V`, with `ϖ^* t^p` of degree `χ(p)` and `z_j` of degree `w_j`, then `H` acts on
`M^σ` with `Φ` equivariant, trivially on `V`, with `ϖ^* t^p` of degree `χ(p)` and `z_j` of degree
`w_j`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_reindex"]
public theorem exists_isIso_toroidalModel_reindex {k : Type u} [Field k] {N : Type u}
    [AddCommMonoid N] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (V : B.Opens) {E₁ E₂ : Type u}
    (e : E₂ ≃ E₁) (u : E₁ → Γ(B, V)) (P : Type u) [AddCommMonoid P] (θ : (E₁ →₀ ℕ) →+ P)
    (ι : Type u) :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the morphism `u : V ⟶ 𝔸^{E₁}`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E₁ →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : E₁ ↦ V.topIso.inv (u i)) :
          CommRingCat.of (AddMonoidAlgebra k (E₁ →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `𝔸_P ⟶ 𝔸^{E₁}` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k P)) ⟶ Spec (.of (AddMonoidAlgebra k (E₁ →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- `θ^σ = θ ∘ σ_*`
    let θσ : (E₂ →₀ ℕ) →+ P := θ.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom
    -- the morphism `u^σ : V ⟶ 𝔸^{E₂}`
    let aσ : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E₂ →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun j : E₂ ↦ V.topIso.inv (u (e j))) :
          CommRingCat.of (AddMonoidAlgebra k (E₂ →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `𝔸_P ⟶ 𝔸^{E₂}` induced by `θ^σ`
    let cσ : Spec (.of (AddMonoidAlgebra k P)) ⟶ Spec (.of (AddMonoidAlgebra k (E₂ →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θσ))
    -- the projections `pr_V : M ⟶ V ⊆ B` and `ϖ : M ⟶ 𝔸_P`
    let prV : 𝔸(ι; pullback a c) ⟶ B := (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι
    let prP : 𝔸(ι; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k P)) :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    -- the projections `pr_V : M^σ ⟶ V ⊆ B` and `ϖ : M^σ ⟶ 𝔸_P`
    let prVσ : 𝔸(ι; pullback aσ cσ) ⟶ B :=
      (𝔸(ι; pullback aσ cσ) ↘ pullback aσ cσ) ≫ pullback.fst aσ cσ ≫ V.ι
    let prPσ : 𝔸(ι; pullback aσ cσ) ⟶ Spec (.of (AddMonoidAlgebra k P)) :=
      (𝔸(ι; pullback aσ cσ) ↘ pullback aσ cσ) ≫ pullback.snd aσ cσ
    -- the models `M` and `M^σ` as `k`-schemes
    let X : Over (Spec (.of k)) := Over.mk (prV ≫ sB)
    let Xσ : Over (Spec (.of k)) := Over.mk (prVσ ≫ sB)
    -- `(θ^σ)^gp` is injective iff `θ^gp` is
    (Function.Injective (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := P)).comp θσ)) ↔
      Function.Injective (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ))) ∧
    -- `θ^σ(e_j)` is a unit iff `θ(e_{σ j})` is
    (∀ j : E₂, IsAddUnit (θσ (Finsupp.single j 1)) ↔ IsAddUnit (θ (Finsupp.single (e j) 1))) ∧
    -- the isomorphism `Φ : M ⟶ M^σ`
    ∃ Φ : X ⟶ Xσ, IsIso Φ.left ∧
      Φ.left ≫ (𝔸(ι; pullback aσ cσ) ↘ pullback aσ cσ) ≫ pullback.fst aσ cσ =
        (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c ∧
      Φ.left ≫ prPσ = prP ∧
      (∀ j : ι, Φ.left.appTop (AffineSpace.coord (pullback aσ cσ) j) =
        AffineSpace.coord (pullback a c) j) ∧
      ((monoidToricBoundary k P).comap prPσ).comap Φ.left = (monoidToricBoundary k P).comap prP ∧
      -- transporting an action of `H` along `Φ`
      ∀ (χ : P →+ N) (w : ι → N) [ModObj G X],
        (ModObj.smul (M := G) (X := X)).left ≫
            (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
          (snd G X).left ≫ (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c →
        (∀ p : P, prP.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
            (AddMonoidAlgebra.of' k P p)) ∈ homogeneousSections (χ p) X ⊤) →
        (∀ j : ι, AffineSpace.coord (pullback a c) j ∈ homogeneousSections (w j) X ⊤) →
        ∃ _ : ModObj G Xσ, IsModHom G Φ ∧
          (ModObj.smul (M := G) (X := Xσ)).left ≫
              (𝔸(ι; pullback aσ cσ) ↘ pullback aσ cσ) ≫ pullback.fst aσ cσ =
            (snd G Xσ).left ≫ (𝔸(ι; pullback aσ cσ) ↘ pullback aσ cσ) ≫ pullback.fst aσ cσ ∧
          (∀ p : P, prPσ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
              (AddMonoidAlgebra.of' k P p)) ∈ homogeneousSections (χ p) Xσ ⊤) ∧
          (∀ j : ι, AffineSpace.coord (pullback aσ cσ) j ∈ homogeneousSections (w j) Xσ ⊤) := by
  intro G a c θσ aσ cσ prV prP prVσ prPσ X Xσ
  classical
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun h => ?_, fun h => lift_comp_equiv_injective (Finsupp.domCongr (M := ℕ) e) θ h⟩
    have h' := lift_comp_equiv_injective (Finsupp.domCongr (M := ℕ) e.symm) θσ h
    have hθ : θσ.comp (Finsupp.domCongr (M := ℕ) e.symm).toAddMonoidHom = θ := by
      refine AddMonoidHom.ext fun x => ?_
      simp only [θσ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      congr 1
      ext i
      simp [Finsupp.domCongr_apply]
    rwa [hθ] at h'
  · intro j
    have : θσ (Finsupp.single j 1) = θ (Finsupp.single (e j) 1) := by
      simp [θσ, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
    rw [this]
  let τe : (E₂ →₀ ℕ) ≃+ (E₁ →₀ ℕ) := Finsupp.domCongr (M := ℕ) e
  let Rr : AddMonoidAlgebra k (E₂ →₀ ℕ) ≃+* AddMonoidAlgebra k (E₁ →₀ ℕ) :=
    (AddMonoidAlgebra.domCongr k k τe).toRingEquiv
  let T : Spec (.of (AddMonoidAlgebra k (E₁ →₀ ℕ))) ⟶ Spec (.of (AddMonoidAlgebra k (E₂ →₀ ℕ))) :=
    Spec.map (CommRingCat.ofHom Rr.toRingHom)
  haveI hTiso : IsIso T := by
    have : CommRingCat.ofHom Rr.toRingHom = (RingEquiv.toCommRingCatIso Rr).hom := rfl
    show IsIso (Spec.map (CommRingCat.ofHom Rr.toRingHom))
    rw [this]
    infer_instance
  have hRr : Rr.toRingHom = AddMonoidAlgebra.mapDomainRingHom k τe.toAddMonoidHom := rfl
  have ha : aσ = a ≫ T := by
    simp only [aσ, a, T, Category.assoc]
    congr 1
    refine spec_map_eq_comp _ _ _ ?_
    refine CommRingCat.hom_ext ?_
    exact eval₂Hom_comp_domCongr (k := k) (Γ' := Γ(V.toScheme, ⊤)) e
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom (fun i => V.topIso.inv (u i))
  have hc : cσ = c ≫ T := by
    show Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (θ.comp τe.toAddMonoidHom))) = Spec.map (CommRingCat.ofHom
          (AddMonoidAlgebra.mapDomainRingHom k θ)) ≫ Spec.map (CommRingCat.ofHom Rr.toRingHom)
    rw [← Spec.map_comp, hRr, AddMonoidAlgebra.mapDomainRingHom_comp]
    rfl
  have hcond : pullback.fst a c ≫ aσ = pullback.snd a c ≫ cσ := by
    have e1 := congrArg (pullback.fst a c ≫ ·) ha
    have e2 := congrArg (pullback.snd a c ≫ ·) hc
    exact e1.trans (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T) pullback.condition).trans (Category.assoc _ _ _))).trans e2.symm)
  have hcond' : pullback.fst aσ cσ ≫ a = pullback.snd aσ cσ ≫ c := by
    refine (cancel_mono T).1 ?_
    have e1 := congrArg (pullback.fst aσ cσ ≫ ·) ha
    have e2 := congrArg (pullback.snd aσ cσ ≫ ·) hc
    simp only [Category.assoc] at e1 e2 ⊢
    rw [← e1, ← e2]
    exact pullback.condition
  let Φ₀ := pullback.lift (pullback.fst a c) (pullback.snd a c) hcond
  let Ψ₀ := pullback.lift (pullback.fst aσ cσ) (pullback.snd aσ cσ) hcond'
  have h1 : Φ₀ ≫ Ψ₀ = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, Φ₀, Ψ₀, pullback.lift_fst]
    · simp only [Category.assoc, Category.id_comp, Φ₀, Ψ₀, pullback.lift_snd]
  have h2 : Ψ₀ ≫ Φ₀ = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, Φ₀, Ψ₀, pullback.lift_fst]
    · simp only [Category.assoc, Category.id_comp, Φ₀, Ψ₀, pullback.lift_snd]
  have hΦ₀fst : Φ₀ ≫ pullback.fst aσ cσ = pullback.fst a c := pullback.lift_fst _ _ _
  have hΦ₀snd : Φ₀ ≫ pullback.snd aσ cσ = pullback.snd a c := pullback.lift_snd _ _ _
  let Φ' : 𝔸(ι; pullback a c) ⟶ 𝔸(ι; pullback aσ cσ) := AffineSpace.map ι Φ₀
  haveI hΦ'iso : IsIso Φ' :=
    ⟨⟨AffineSpace.map ι Ψ₀, by rw [← AffineSpace.map_comp, h1, AffineSpace.map_id],
      by rw [← AffineSpace.map_comp, h2, AffineSpace.map_id]⟩⟩
  have hF : Φ' ≫ (𝔸(ι; pullback aσ cσ) ↘ pullback aσ cσ) ≫ pullback.fst aσ cσ =
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c := by
    rw [← Category.assoc, AffineSpace.map_over, Category.assoc, hΦ₀fst]
  have hS : Φ' ≫ prPσ = prP := by
    simp only [prPσ, prP]
    rw [← Category.assoc, AffineSpace.map_over, Category.assoc, hΦ₀snd]
  have hPV : Φ' ≫ prVσ ≫ sB = prV ≫ sB := by
    simp only [prVσ, prV, Category.assoc]
    rw [reassoc_of% hF]
  let eiso : X ≅ Xσ := Over.isoMk (asIso Φ') hPV
  have hΦleft : eiso.hom.left = Φ' := rfl
  have hcoord : ∀ j : ι, Φ'.appTop (AffineSpace.coord (pullback aσ cσ) j) =
      AffineSpace.coord (pullback a c) j := fun j =>
    AffineSpace.homOfVector_appTop_coord _ _ j
  refine ⟨eiso.hom, hΦ'iso, hF, hS, hcoord, ?_, ?_⟩
  · rw [← Scheme.IdealSheafData.comap_comp, hΦleft, hS]
  · intro χ w instX hsm hχ hw
    letI instXσ : ModObj G Xσ := modObjOfIso (G := G) eiso
    have hpush : ∀ x : Γ(Xσ.left, ⊤), eiso.hom.left.appTop x = Φ'.appTop x := fun x => rfl
    refine ⟨instXσ, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_⟩
      have hsm' : ModObj.smul (M := G) (X := Xσ) =
          (G ◁ eiso.inv) ≫ ModObj.smul (M := G) (X := X) ≫ eiso.hom := modObjOfIso_smul eiso
      rw [hsm']
      simp
    · exact triv_of_modObjOfIso_reindex (G := G) eiso _ _ hF hsm
    · intro p
      refine (mem_homogeneousSections_modObjOfIso (χ p) instX eiso _).2 ?_
      have : eiso.hom.left.appTop (prPσ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
          (AddMonoidAlgebra.of' k P p))) = prP.appTop ((Scheme.ΓSpecIso
            (.of (AddMonoidAlgebra k P))).inv (AddMonoidAlgebra.of' k P p)) := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hΦleft, hS]
      rw [this]
      exact hχ p
    · intro j
      refine (mem_homogeneousSections_modObjOfIso (w j) instX eiso _).2 ?_
      rw [hpush, hcoord j]
      exact hw j

end MMP
