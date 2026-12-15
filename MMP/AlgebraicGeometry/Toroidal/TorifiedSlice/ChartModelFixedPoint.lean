module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.ToricBoundary
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.DiagonalizableAction.PointStabilizer
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphism
public import MMP.Algebra.Monoid.ToricMonoid
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.DropUnitBaseCoordinates
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.EquivarianceOnPoints
public import MMP.AlgebraicGeometry.Toroidal.ChartModel.ToroidalAction
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.BaseChartRestrict
public import MMP.AlgebraicGeometry.DiagonalizableAction.CyclicSubgroupFixedPoint
public import MMP.AlgebraicGeometry.DiagonalizableAction.CyclicSubgroupOfPoint
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.FiniteType
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.ChartModelReindex
public import MMP.AlgebraicGeometry.DiagonalizableAction.RestrictedAction
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAutomorphismEtaleLocal
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalActionIffAutomorphisms

/-!
# Elements fixing a point of a graded chart model are toroidal there

Let `H` be a finite diagonalizable group, `(V, u_1, …, u_r)` a base chart (`IsBaseChart`) with
`V` affine, `P` a toric monoid, `θ : ℕ^r → P` a homomorphism with `θᵍᵖ` injective,
`χ : P → X(H)` a homomorphism with `χ ∘ θ = 0` and `m ≥ 0`. Let `H` act on the model
`M = V ×_{𝔸^r} 𝔸_P × 𝔸^m` through `χ` on the monomials `χ^p` and trivially on `V` and `𝔸^m`, and
let `∂M = V ×_{𝔸^r} ∂𝔸_P × 𝔸^m`. Then every `h ∈ H` fixing a closed point `y ∈ M` acts on `M` by
an endomorphism which is toroidal at `y` with respect to `∂M` (`IsToroidalEndomorphismAt`).

Unlike `IsBaseChart.isToroidalActionAt_toroidalModel`, no `θ(e_i)` is required to be a non-unit
of `P`: the base coordinates sent to units are removed after restricting the action to the cyclic
subgroup `⟨h⟩`.

## Main results

* `IsBaseChart.isToroidalEndomorphismAt_toroidalModel`: an element of the stabilizer of a
  `k`-point `y` of the model acts by an endomorphism toroidal at `y` with respect to `∂M`.

## Implementation notes

* `H` is the diagonalizable group `Spec k[N]` of a finite abelian group `N = X(H)`, viewed over
  `Spec k`; the action is a `CategoryTheory.ModObj` structure, closed points are `k`-points, and
  `h ∈ H` with `h · y = y` is a `k`-point of `H` in `pointStabilizer`. The element `h` acts on `M`
  by `lift (toUnit _ ≫ h) (𝟙 _) ≫ ModObj.smul`; that this map fixes the point `y(∗)` is derived
  inside the statement from `h ∈ H_y`.
* The model `M`, its boundary and the projections `pr_V : M → V ⊆ B`, `ϖ : M → 𝔸_P` are written
  as in `IsBaseChart.exists_etale_roof_toroidalModel_of_isAddUnit`, and the action "through `χ`"
  is described by the properties that determine it: it commutes with the projection to `V`,
  `ϖ^* χ^p` is homogeneous of degree `χ(p)` (`homogeneousSections`) and the coordinates `z_j` of
  `𝔸^m` are invariant.
* The statement in [AT17] is over `ℂ`; here `k` is any algebraically closed field of
  characteristic zero.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal
  schemes*][AT17], arXiv:1407.2629
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

/-- A point of the underlying scheme fixed by an endomorphism: the closed point of a `k`-point
`x` with `x ≫ f = x` is fixed by `f.left`. -/
private lemma left_closedPoint_fixed {k : Type u} [Field k] {X : Over (Spec (.of k))}
    (f : X ⟶ X) (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (hx : x ≫ f = x) :
    f.left (x.left (IsLocalRing.closedPoint k)) = x.left (IsLocalRing.closedPoint k) := by
  conv_rhs => rw [← hx]
  rfl

private lemma isToroidalEndomorphismAt_congr {X : Scheme.{u}} {f g : X ⟶ X}
    {D : X.IdealSheafData} {x x' : X} (ef : f = g) (ex : x = x') (hf : f x = x) (hg : g x' = x')
    (H : IsToroidalEndomorphismAt f D x hf) : IsToroidalEndomorphismAt g D x' hg := by
  subst ef ex
  exact H

private lemma lft_of_smooth {X Y : Scheme.{u}} (f : X ⟶ Y) (h : Smooth f) :
    LocallyOfFiniteType f := by
  haveI := h
  infer_instance

private lemma lft_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (hf : LocallyOfFiniteType f)
    (hg : LocallyOfFiniteType g) : LocallyOfFiniteType (f ≫ g) := by
  haveI := hf
  haveI := hg
  infer_instance

/-- A `k`-point fixed by the whole group `G` is fixed by every `k`-point `g` of `G`. -/
private lemma point_fixed_of_group_fixed {k : Type u} [Field k] (G X : Over (Spec (.of k)))
    [GrpObj G] [ModObj G X] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hx : lift (𝟙 G) (toUnit G ≫ x) ≫ ModObj.smul (M := G) (X := X) = toUnit G ≫ x)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    x ≫ lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := G) (X := X) = x := by
  have hp : g ≫ toUnit G = 𝟙 _ := toUnit_unique _ _
  have t : x ≫ toUnit X = 𝟙 _ := toUnit_unique _ _
  have e1 : g ≫ lift (𝟙 G) (toUnit G ≫ x) = lift g x := by
    rw [comp_lift, Category.comp_id, ← Category.assoc, hp, Category.id_comp]
  have e2 : x ≫ lift (toUnit X ≫ g) (𝟙 X) = lift g x := by
    rw [comp_lift, ← Category.assoc, t, Category.id_comp, Category.comp_id]
  calc x ≫ lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := G) (X := X)
      = (x ≫ lift (toUnit X ≫ g) (𝟙 X)) ≫ ModObj.smul (M := G) (X := X) :=
        (Category.assoc _ _ _).symm
    _ = (g ≫ lift (𝟙 G) (toUnit G ≫ x)) ≫ ModObj.smul (M := G) (X := X) := by rw [e1, e2]
    _ = g ≫ lift (𝟙 G) (toUnit G ≫ x) ≫ ModObj.smul (M := G) (X := X) := Category.assoc _ _ _
    _ = x := by rw [hx, ← Category.assoc, hp, Category.id_comp]

/-- A `k`-point `x` with `σ_g ∘ x = x` has `g` in its stabilizer. -/
private lemma mem_pointStabilizer_of_comp {k : Type u} [Field k] (G X : Over (Spec (.of k)))
    [GrpObj G] [ModObj G X] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G)
    (hx : x ≫ lift (toUnit X ≫ g) (𝟙 X) ≫ ModObj.smul (M := G) (X := X) = x) :
    g ∈ pointStabilizer G X x := by
  rw [MulAction.mem_stabilizer_iff, Hom.smul_def]
  have t : x ≫ toUnit X = 𝟙 _ := toUnit_unique _ _
  have : x ≫ lift (toUnit X ≫ g) (𝟙 X) = lift g x := by
    rw [comp_lift, ← Category.assoc, t, Category.id_comp, Category.comp_id]
  rw [← this, Category.assoc]
  exact hx

/-- Restricting a base chart along an equality of opens. -/
private lemma isBaseChart_congr_opens {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Mori.Divisor B} {b : B} {W W' : B.Opens} (e : W = W') {r : ℕ}
    {u : Fin r → Γ(B, W)} (u' : Fin r → Γ(B, W'))
    (hu' : ∀ i, u' i = B.presheaf.map (eqToHom e.symm).op (u i))
    (hu : IsBaseChart sB D b W u) : IsBaseChart sB D b W' u' := by
  subst e
  have : u' = u := funext fun i => by rw [hu' i]; simp
  subst this
  exact hu

private lemma iInf_ulift_basicOpen_eq {B : Scheme.{u}} {W : B.Opens} {r : ℕ} (u : Fin r → Γ(B, W))
    (p : ULift.{u} (Fin r) → Prop) :
    (⨅ (j : ULift.{u} (Fin r)) (_ : p j), B.basicOpen (u j.down)) =
      ⨅ (j : Fin r) (_ : p ⟨j⟩), B.basicOpen (u j) := by
  apply le_antisymm
  · exact le_iInf₂ fun j hj => iInf₂_le (ULift.up j) hj
  · exact le_iInf₂ fun j hj => iInf₂_le j.down hj

/-- **Étale transport of toroidality of a point action.** Let `H' = Spec k[N']` act on `M`, `M̃`,
`M_s` and let `α : M̃ ⟶ M`, `ψ : M̃ ⟶ M_s` be equivariant étale morphisms with
`α⁻¹ D = ψ⁻¹ D_s`. If `ỹ` is a `k`-point of `M̃` fixed by the element `h`, and `h` acts on `M_s`
by an endomorphism toroidal at `ψ(ỹ)` with respect to `D_s`, then `h` acts on `M` by an
endomorphism toroidal at `α(ỹ)` with respect to `D`. -/
private theorem isToroidalEndomorphismAt_of_etale_roof {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {N' : Type u} [AddCommGroup N'] [Finite N'] (M Mt : Over (Spec (.of k)))
    {W : Scheme.{u}} (p : W ⟶ Spec (.of k))
    [ModObj ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) M]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) Mt]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (Over.mk p)]
    (α : Mt ⟶ M) (ψ : Mt ⟶ Over.mk p) [Etale α.left] [Etale ψ.left] [LocallyOfFiniteType Mt.hom]
    (hα : IsModHom ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) α)
    (hψ : IsModHom ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) ψ)
    (D : M.left.IdealSheafData) (Ds : W.IdealSheafData)
    (hD : D.comap α.left = Ds.comap ψ.left) (yt : 𝟙_ (Over (Spec (.of k))) ⟶ Mt)
    (h : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k)))
    (hfix : yt ≫ lift (toUnit Mt ≫ h) (𝟙 Mt) ≫ ModObj.smul
      (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := Mt) = yt)
    (hMT : IsToroidalActionAt ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) p Ds
      (yt ≫ ψ)) :
    ∃ hm : (lift (toUnit M ≫ h) (𝟙 M) ≫ ModObj.smul
      (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := M)).left
        (α.left (yt.left (IsLocalRing.closedPoint k))) = α.left (yt.left (IsLocalRing.closedPoint k)),
    IsToroidalEndomorphismAt (lift (toUnit M ≫ h) (𝟙 M) ≫ ModObj.smul
      (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := M)).left D
        (α.left (yt.left (IsLocalRing.closedPoint k))) hm := by
  have hcommO : ∀ {X Y : Over (Spec (.of k))}
      [ModObj ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) X]
      [ModObj ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) Y] (φ : X ⟶ Y),
      IsModHom ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) φ →
      (lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul
        (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := X)) ≫ φ =
        φ ≫ (lift (toUnit Y ≫ h) (𝟙 Y) ≫ ModObj.smul
        (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := Y)) := by
    intro X Y _ _ φ hφ
    have := (isModHom_iff_forall_point_smul_comp φ).1 hφ h
    simpa only [Category.assoc] using this
  have hcomm : ∀ {X Y : Over (Spec (.of k))}
      [ModObj ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) X]
      [ModObj ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) Y] (φ : X ⟶ Y),
      IsModHom ((Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) φ →
      (lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul
        (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := X)).left ≫
          φ.left = φ.left ≫ (lift (toUnit Y ≫ h) (𝟙 Y) ≫ ModObj.smul
        (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := Y)).left := by
    intro X Y _ _ φ hφ
    have := congrArg Over.Hom.left (hcommO φ hφ)
    simpa only [Over.comp_left] using this
  have hxt : (lift (toUnit Mt ≫ h) (𝟙 Mt) ≫ ModObj.smul
        (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := Mt)).left
        (yt.left (IsLocalRing.closedPoint k)) = yt.left (IsLocalRing.closedPoint k) :=
    left_closedPoint_fixed _ yt hfix
  have hcl : IsClosed ({yt.left (IsLocalRing.closedPoint k)} : Set Mt.left) := by
    refine ((finiteType_normalizedBlowUp_and_models k).2.1 Mt.hom _).2 ⟨yt.left, ?_, rfl⟩
    simpa using Over.w yt
  have hys : (yt ≫ ψ) ≫ (lift (toUnit (Over.mk p) ≫ h) (𝟙 (Over.mk p)) ≫ ModObj.smul
        (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := Over.mk p)) =
      yt ≫ ψ := by
    rw [Category.assoc, ← hcommO ψ hψ, ← Category.assoc, hfix]
  have htor := ((isToroidalActionAt_iff_forall_isToroidalEndomorphismAt _ p Ds (yt ≫ ψ)).1 hMT)
    h (mem_pointStabilizer_of_comp _ _ _ _ hys)
  have e1 := isToroidalEndomorphismAt_iff_of_etale (k := k) p Mt.hom ψ.left (Over.w ψ) Ds
    (Ds.comap ψ.left).radical rfl _ _ (hcomm ψ hψ) hcl hxt
  have e2 := isToroidalEndomorphismAt_iff_of_etale (k := k) M.hom Mt.hom α.left (Over.w α) D
    (Ds.comap ψ.left).radical (by rw [hD]) _ _ (hcomm α hα) hcl hxt
  have hm : (lift (toUnit M ≫ h) (𝟙 M) ≫ ModObj.smul
      (M := (Spec (.of (AddMonoidAlgebra k N'))).asOver (Spec (.of k))) (X := M)).left
        (α.left (yt.left (IsLocalRing.closedPoint k))) = α.left (yt.left (IsLocalRing.closedPoint k)) := by
    have := congrArg (fun f => f (yt.left (IsLocalRing.closedPoint k))) (hcomm α hα)
    simp only [Scheme.Hom.comp_apply] at this
    rw [← this, hxt]
  exact ⟨hm, e2.1 (e1.2 htor)⟩

set_option maxHeartbeats 2000000 in
/-- **Elements fixing a point of a graded chart model are toroidal there.** Let `H = Spec k[N]`
(`N` finite) act on the model `M = V ×_{𝔸^r} 𝔸_P × 𝔸^m` of a base chart `(V, u)` with `V` affine,
`P` toric and `θ : ℕ^r → P` injective on group completions, through `χ : P → N` (`χ ∘ θ = 0`) on
the `χ^p` and trivially on `V` and `𝔸^m`. Then for every `k`-point `y` of `M` and every `h` in the
stabilizer of `y`, `h` acts on `M` by an endomorphism toroidal at `y` with respect to
`∂M = V ×_{𝔸^r} ∂𝔸_P × 𝔸^m`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_chart_point"]
public theorem IsBaseChart.isToroidalEndomorphismAt_toroidalModel {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u) (hVaff : IsAffineOpen V)
    (P : Type u) [AddCommMonoid P] [IsToricAddMonoid P] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ P)
    (hθ : Function.Injective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ)))
    (χ : P →+ N) (hχ : χ.comp θ = 0) (m : ℕ) :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the morphism `u : V ⟶ 𝔸^r`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `𝔸_P ⟶ 𝔸^r` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k P)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- the projection `pr_V : M ⟶ V ⊆ B`
    let prV : 𝔸(ULift.{u} (Fin m); pullback a c) ⟶ B :=
      (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι
    -- the projection `ϖ : M ⟶ 𝔸_P`
    let prP : 𝔸(ULift.{u} (Fin m); pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k P)) :=
      (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    ∀ [ModObj G (Over.mk (prV ≫ sB))],
      -- `H` acts trivially on `V`
      (ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
        (snd G (Over.mk (prV ≫ sB))).left ≫
          (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c →
      -- `H` acts on `χ^p` through the character `χ(p)`
      (∀ p : P, prP.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
          (AddMonoidAlgebra.of' k P p)) ∈ homogeneousSections (χ p) (Over.mk (prV ≫ sB)) ⊤) →
      -- `H` acts trivially on `𝔸^m`
      (∀ j : ULift.{u} (Fin m), AffineSpace.coord (pullback a c) j ∈
          homogeneousSections (0 : N) (Over.mk (prV ≫ sB)) ⊤) →
      ∀ (y : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (prV ≫ sB))
        (h : 𝟙_ (Over (Spec (.of k))) ⟶ G) (hh : h ∈ pointStabilizer G (Over.mk (prV ≫ sB)) y),
        IsToroidalEndomorphismAt
          (lift (toUnit (Over.mk (prV ≫ sB)) ≫ h) (𝟙 _) ≫
            ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))).left
          ((monoidToricBoundary k P).comap prP)
          (y.left (IsLocalRing.closedPoint k)) (by
            rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hh
            have hx : y ≫ lift (toUnit (Over.mk (prV ≫ sB)) ≫ h) (𝟙 _) ≫
                ModObj.smul (M := G) (X := Over.mk (prV ≫ sB)) = y := by
              rw [← Category.assoc, comp_lift, ← Category.assoc,
                Subsingleton.elim (y ≫ toUnit _) (𝟙 _)]
              simpa using hh
            conv_rhs => rw [← hx]
            rfl) := by
  intro G a c prV prP inst h1 h2 h3 y h hh
  classical
  have hx : y ≫ lift (toUnit (Over.mk (prV ≫ sB)) ≫ h) (𝟙 _) ≫
      ModObj.smul (M := G) (X := Over.mk (prV ≫ sB)) = y := by
    rw [MulAction.mem_stabilizer_iff, Hom.smul_def] at hh
    rw [← Category.assoc, comp_lift, ← Category.assoc,
      Subsingleton.elim (y ≫ toUnit _) (𝟙 _)]
    simpa using hh
  let χh : N → k := fun n =>
    (Spec.preimage (h.left : Spec (.of k) ⟶ Spec (.of (AddMonoidAlgebra k N)))).hom
      (AddMonoidAlgebra.single n 1)
  have hχadd : ∀ a b, χh (a + b) = χh a * χh b := by
    intro a b
    have : AddMonoidAlgebra.single (a + b) (1 : k) =
        AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1 := by
      simp [AddMonoidAlgebra.single_mul_single]
    simp only [χh]
    rw [this, map_mul]
  have hχzero : χh 0 = 1 := by
    simp only [χh]
    rw [← AddMonoidAlgebra.one_def, map_one]
  let L : AddSubgroup N :=
    { carrier := {l | χh l = 1}
      zero_mem' := hχzero
      add_mem' := fun {a b} ha hb => by
        show χh (a + b) = 1
        rw [hχadd, show χh a = 1 from ha, show χh b = 1 from hb, one_mul]
      neg_mem' := fun {a} ha => by
        show χh (-a) = 1
        have := hχadd a (-a)
        rw [add_neg_cancel, hχzero, show χh a = 1 from ha, one_mul] at this
        exact this.symm }
  have hL : ∀ l : N, l ∈ L ↔
      (Spec.preimage (h.left : Spec (.of k) ⟶ Spec (.of (AddMonoidAlgebra k N)))).hom
        (AddMonoidAlgebra.single l 1) = 1 := fun l => Iff.rfl
  let G' := (Spec (.of (AddMonoidAlgebra k (N ⧸ L)))).asOver (Spec (.of k))
  let ρ : G' ⟶ G := ((bialgSpec (.of k)).map
    (CommBialgCat.ofHom (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' L))).op).hom
  haveI : IsMonHom ρ := Mon.Hom.isMonHom_hom _
  letI instR : ModObj G' (Over.mk (prV ≫ sB)) := Mod.scalarRestriction ρ _
  obtain ⟨Ract, Rhom, Rinv, Ropen, Rhomog, Rpt⟩ :=
    restrictedAction_spec_mapDomain (k := k) (QuotientAddGroup.mk' L) (Over.mk (prV ≫ sB))
  have h1' : (ModObj.smul (M := G') (X := Over.mk (prV ≫ sB))).left ≫
        (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c =
      (snd G' (Over.mk (prV ≫ sB))).left ≫
        (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c :=
    Rinv _ h1
  have h2' : ∀ p : P, prP.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv
      (AddMonoidAlgebra.of' k P p)) ∈
        homogeneousSections (((QuotientAddGroup.mk' L).comp χ) p) (Over.mk (prV ≫ sB)) ⊤ :=
    fun p => Rhomog ⊤ (χ p) (h2 p)
  have h3' : ∀ j : ULift.{u} (Fin m), AffineSpace.coord (pullback a c) j ∈
      homogeneousSections (0 : N ⧸ L) (Over.mk (prV ≫ sB)) ⊤ := fun j => by
    simpa using Rhomog ⊤ 0 (h3 j)
  have hyfix : lift (𝟙 G') (toUnit G' ≫ y) ≫
      ModObj.smul (M := G') (X := Over.mk (prV ≫ sB)) = toUnit G' ≫ y :=
    lift_smul_scalarRestriction_eq_toUnit_comp_of_fixed h L hL _ y hx
  have DU := IsBaseChart.exists_etale_roof_toroidalModel_of_isAddUnit (N := N ⧸ L) hV hVaff P θ hθ
    ((QuotientAddGroup.mk' L).comp χ)
    (by rw [AddMonoidHom.comp_assoc, hχ]; exact AddMonoidHom.comp_zero _) m
  have DU' := DU h1' h2' h3' y hyfix
  obtain ⟨P', _, _, θ', hθ', hθ'nu, χ', hχ'θ, instM, hM1, hM2, hM3, Mt, instMt, yt, α, β,
    hytfix, hαet, hαmod, hβet, hβmod, hytα, hαβV, hbd⟩ := DU'
  have hlft : LocallyOfFiniteType (V.ι ≫ sB) := by
    have e : a ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))) = V.ι ≫ sB :=
      Helpers_lem_tzn1_cb_monomial_nonzerodivisor.baseChartMap_comp_aux' sB V u
    rw [← e]
    have h2 : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.2
        (inferInstanceAs (Algebra.FiniteType k (MvPolynomial (ULift.{u} (Fin r)) k)))
    exact lft_comp a _ (lft_of_smooth a hV.smooth) h2
  haveI hc : LocallyOfFiniteType c := by
    show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k P) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k θ).comp_algebraMap
    show ((AddMonoidAlgebra.mapDomainRingHom k θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).FiniteType
    rw [this]
    exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k P)
  haveI hlftM : LocallyOfFiniteType (prV ≫ sB) := by
    have e : prV ≫ sB = (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫
        pullback.fst a c ≫ (V.ι ≫ sB) := by simp [prV]
    rw [e]
    haveI := hlft
    infer_instance
  haveI : LocallyOfFiniteType Mt.hom := by
    have e : Mt.hom = α.left ≫ prV ≫ sB := (Over.w α).symm
    rw [e]
    haveI := hαet
    infer_instance
  obtain ⟨-, -, -, hrange⟩ := isClosedImmersion_isMonHom_range_eq_zpowers_spec_mapDomain h L hL
  have hρ : ρ = (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainAlgHom k k (QuotientAddGroup.mk' L)).toRingHom)).asOver
        (Spec (.of k)) := by
    apply Over.OverMorphism.ext
    rfl
  obtain ⟨h', hh'⟩ := (Set.ext_iff.1 hrange h).2 (Subgroup.mem_zpowers h)
  have hh'ρ : h' ≫ ρ = h := by
    rw [hρ]
    exact hh'
  let V' : B.Opens := V ⊓ ⨅ (j : ULift.{u} (Fin r)) (_ : IsAddUnit (θ (Finsupp.single j 1))),
    B.basicOpen (u j.down)
  let I := {i : ULift.{u} (Fin r) // ¬ IsAddUnit (θ (Finsupp.single i 1))}
  let J₀ : Set (Fin r) := {j | IsAddUnit (θ (Finsupp.single (ULift.up j) 1))}
  let eqv : I ≃ {i : Fin r // i ∉ J₀} :=
    { toFun := fun i => ⟨i.1.down, i.2⟩
      invFun := fun i => ⟨⟨i.1⟩, i.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let σ0 : Fin (Nat.card I) ≃ I := (Finite.equivFin I).symm
  let σ : Fin (Nat.card I) ≃ {i : Fin r // i ∉ J₀} := σ0.trans eqv
  have hbc := IsBaseChart.isBaseChart_inf_iInf_basicOpen_and_mem hV J₀ σ
  have hb'mem := hbc.2 P θ rfl m (y.left (IsLocalRing.closedPoint k))
  have hVeq : (V ⊓ ⨅ (j : Fin r) (_ : j ∈ J₀), B.basicOpen (u j)) = V' := by
    show _ = V ⊓ ⨅ (j : ULift.{u} (Fin r)) (_ : IsAddUnit (θ (Finsupp.single j 1))),
      B.basicOpen (u j.down)
    rw [iInf_ulift_basicOpen_eq u (fun j => IsAddUnit (θ (Finsupp.single j 1)))]
    rfl
  have hVσ := isBaseChart_congr_opens hVeq
    (fun i : Fin (Nat.card I) => B.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op (u (σ i).1))
    (fun i => by
      rw [← CommRingCat.comp_apply, ← B.presheaf.map_comp]
      exact congrArg (fun f => (B.presheaf.map f) (u (σ i).1)) (Subsingleton.elim _ _))
    (hbc.1 _ hb'mem)
  let uI : I → Γ(B, V') := fun i =>
    B.presheaf.map (homOfLE (inf_le_left : V' ≤ V)).op (u i.1.down)
  let e : ULift.{u} (Fin (Nat.card I)) ≃ I := Equiv.ulift.trans σ0
  obtain ⟨hinjiff, hunitiff, Φ, hΦiso, hΦV, hΦP, hΦz, hΦbd, hΦact⟩ :=
    exists_isIso_toroidalModel_reindex (k := k) (N := N ⧸ L) sB V' e uI P' θ'
      (ULift.{u} (Fin m))
  obtain ⟨instXσ, hΦmod, hσ1, hσ2, hσ3⟩ := hΦact χ' (fun _ => 0) hM1 hM2 hM3
  let θσ : (ULift.{u} (Fin (Nat.card I)) →₀ ℕ) →+ P' :=
    θ'.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom
  have hθσ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P')).comp θσ)) := hinjiff.2 hθ'
  have hθσnu : ∀ i : ULift.{u} (Fin (Nat.card I)), ¬ IsAddUnit (θσ (Finsupp.single i 1)) :=
    fun i hi => hθ'nu (e i) ((hunitiff i).1 hi)
  have hχσ : χ'.comp θσ = 0 := by
    rw [← AddMonoidHom.comp_assoc, hχ'θ]
    exact AddMonoidHom.zero_comp _
  have MT := @IsBaseChart.isToroidalActionAt_toroidalModel _ _ _ _ _ _ _ _ _ _ _ hVσ P' _ _ θσ
    hθσ hθσnu χ' hχσ m instXσ
  haveI := hβmod
  haveI := hΦmod
  haveI : Etale (β ≫ Φ).left := by
    haveI := hβet
    haveI := hΦiso
    show Etale (β.left ≫ Φ.left)
    infer_instance
  have hψmod : IsModHom G' (β ≫ Φ) := inferInstance
  have hfixh : yt ≫ lift (toUnit Mt ≫ h') (𝟙 Mt) ≫ ModObj.smul (M := G') (X := Mt) = yt :=
    point_fixed_of_group_fixed G' Mt yt hytfix h'
  obtain ⟨hm, hT⟩ := isToroidalEndomorphismAt_of_etale_roof (Over.mk (prV ≫ sB)) Mt _ α (β ≫ Φ)
    hαmod hψmod ((monoidToricBoundary k P).comap prP) _
    (hbd.trans ((congrArg (fun I => I.comap β.left) hΦbd.symm).trans
      (Scheme.IdealSheafData.comap_comp _ β.left Φ.left).symm))
    yt h' hfixh (MT hσ1 hσ2 hσ3 (yt ≫ β ≫ Φ))
  have hσeq : lift (toUnit (Over.mk (prV ≫ sB)) ≫ h') (𝟙 _) ≫
        ModObj.smul (M := G') (X := Over.mk (prV ≫ sB)) =
      lift (toUnit (Over.mk (prV ≫ sB)) ≫ h) (𝟙 _) ≫
        ModObj.smul (M := G) (X := Over.mk (prV ≫ sB)) :=
    (Rpt h').trans (congrArg (fun g => lift (toUnit (Over.mk (prV ≫ sB)) ≫ g) (𝟙 _) ≫
      ModObj.smul (M := G) (X := Over.mk (prV ≫ sB))) hh'ρ)
  exact isToroidalEndomorphismAt_congr (congrArg Over.Hom.left hσeq)
    (congrArg (fun z : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (prV ≫ sB) =>
      z.left (IsLocalRing.closedPoint k)) hytα) hm _ hT

end MMP
