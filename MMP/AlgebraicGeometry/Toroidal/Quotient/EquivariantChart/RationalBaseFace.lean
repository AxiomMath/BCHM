module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.FaceOfPoint
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.EtaleNeighbourhood
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.ChartTransport
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.DropUnitBaseCoordinates
public import MMP.AlgebraicGeometry.Toric.LocalizationAtPoint
public import MMP.AlgebraicGeometry.Toroidal.SharpChart.BaseChartRestriction
import all MMP.AlgebraicGeometry.Toroidal.SharpChart.Exists
import all MMP.AlgebraicGeometry.Toroidal.SharpChart.BaseChartRestriction
import all MMP.AlgebraicGeometry.Toric.LocalizationAtPoint
import all MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.DropUnitBaseCoordinates
import all MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.RootChart
import all MMP.AlgebraicGeometry.Toroidal.SharpChart.UnitRootCover
import all MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.MonoidSplitting
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.NeighbourhoodExists

/-!
# Equivariant charts whose face at the point is rationally a base face

Let `H` be a finite subgroup of the torus acting on a log smooth `B`-scheme `(S, D_S, f)` over a
base `(B, D_B)`, and let `w ∈ S` be a closed point fixed by `H`. Then there is a toroidal chart
`(V, u, Q, θ, m, ξ : S̃ → S, ψ₀ : S̃ → V ×_{𝔸^r} 𝔸_Q × 𝔸^m)` of `(S, D_S, f)` at `w`
(`ToroidalChartOverBase`) such that

* `V` and `S̃` are affine, `S̃` carries an `H`-action for which `ξ` is `H`-equivariant, and `S̃`
  has a closed point `w̃` fixed by `H` with `ξ(w̃) = w`;
* every element `q` of the face `F_a` (`faceOfPoint`) of the image `a ∈ 𝔸_Q` of `ψ₀(w̃)` has a
  positive multiple `n q` in `θᵍᵖ(ℤ^r) ⊆ Qᵍᵖ`;
* all base coordinates vanish at `f(w)`: `u_i(f(w)) = 0` for `i = 1, …, r`.

The proof localizes the chart monoid at the point, removes the base coordinates `u_j` with
`θ(e_j)` a unit, extracts roots of the remaining units of the monoid which are not rationally
base monomials and moves them into the affine coordinates, and finally makes the étale map
equivariant by `ToroidalChartOverBase.exists_equivariant_etale_neighborhood`.

## Main results

* `IsLogSmoothOver.exists_equivariant_toroidalChartOverBase`: at an `H`-fixed closed point of a
  log smooth `B`-scheme there is a toroidal chart from an affine `H`-scheme with `H`-equivariant
  étale map, an `H`-fixed point over the given one at which the face is rationally contained in the
  image of the base monoid, and base coordinates vanishing at the image of the point.

## Implementation notes

* As in `ToroidalChartOverBase.exists_equivariant_etale_neighborhood`, the finite subgroup `H ⊆ T`
  is the diagonalizable group scheme `Spec k[N]` of a finite abelian group `N = X(H)`, viewed over
  `Spec k`; actions are `CategoryTheory.ModObj` structures, equivariance is
  `CategoryTheory.IsModHom`, closed points are `k`-points, and a `k`-point `w` is fixed by `H` when
  the orbit map `H → S, h ↦ h · w` is the constant map at `w`.
* The scheme `S̃` and the étale map `ξ` are the fields `U` and `φ` of the chart itself, so that
  "a toroidal chart whose étale map to `S` is `ξ`" holds by construction.
* The image `a` of `ψ₀(w̃)` in `𝔸_Q` is the image of the closed point of `Spec k` under
  `w̃ ≫ ψ₀ ≫ ϖ`, with `ϖ : V ×_{𝔸^r} 𝔸_Q × 𝔸^m → 𝔸_Q` the projection, written as in
  `ToroidalChartOverBase`. The subgroup `θᵍᵖ(ℤ^r)` is the range of
  `Algebra.GrothendieckAddGroup.lift (of ∘ θ)`, the map whose injectivity is required of a chart.
* A section `u_i ∈ 𝒪(V)` vanishes at the point `f(w) ∈ V` exactly when `f(w)` is not in its
  basic open set `B.basicOpen u_i`.
* The base field `k` is any algebraically closed field of characteristic zero. Neither the SNC
  condition on `(B, D_B)` nor the compatibility of the action with `f` and `D_S` (`IsLogAction`)
  is a hypothesis.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

namespace GoodChart

open SharpChartAux

section MonoidBasics

private theorem lift_comp_equiv_injective {M N Q : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [AddCommMonoid Q] (τ : M ≃+ N) (θ : N →+ Q)
    (h : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ))) :
    Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp (θ.comp τ.toAddMonoidHom))) := by
  let Lτ : Algebra.GrothendieckAddGroup M →+ Algebra.GrothendieckAddGroup N :=
    Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := N)).comp
      τ.toAddMonoidHom)
  let Lτ' : Algebra.GrothendieckAddGroup N →+ Algebra.GrothendieckAddGroup M :=
    Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := M)).comp
      τ.symm.toAddMonoidHom)
  have hl : Lτ'.comp Lτ = AddMonoidHom.id _ := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    rw [Algebra.GrothendieckAddGroup.lift_symm_apply, Algebra.GrothendieckAddGroup.lift_symm_apply]
    refine AddMonoidHom.ext fun a => ?_
    show Lτ' (Lτ (Algebra.GrothendieckAddGroup.of a)) = Algebra.GrothendieckAddGroup.of a
    rw [show Lτ (Algebra.GrothendieckAddGroup.of a) = Algebra.GrothendieckAddGroup.of (τ a) from
      lift_of_apply _ a]
    rw [show Lτ' (Algebra.GrothendieckAddGroup.of (τ a)) =
      Algebra.GrothendieckAddGroup.of (τ.symm (τ a)) from lift_of_apply _ _]
    simp
  have hLτ : Function.Injective Lτ := fun a b hab => by
    have := congrArg Lτ' hab
    rwa [← AddMonoidHom.comp_apply, hl, ← AddMonoidHom.comp_apply, hl] at this
  have h2 : (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp (θ.comp τ.toAddMonoidHom))) =
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)).comp Lτ := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    rw [Algebra.GrothendieckAddGroup.lift_symm_apply, Algebra.GrothendieckAddGroup.lift_symm_apply]
    refine AddMonoidHom.ext fun a => ?_
    show Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := Q)).comp (θ.comp τ.toAddMonoidHom))
          (Algebra.GrothendieckAddGroup.of a) = (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)) (Lτ (Algebra.GrothendieckAddGroup.of a))
    rw [lift_of_apply _ a, show Lτ (Algebra.GrothendieckAddGroup.of a) =
      Algebra.GrothendieckAddGroup.of (τ a) from lift_of_apply _ a, lift_of_apply _ (τ a)]
    rfl
  rw [h2]
  exact h.comp hLτ

private theorem lift_comp_injective {Q : Type*} [AddCommMonoid Q] [IsCancelAdd Q] {E : Type*}
    (N : AddSubmonoid (Algebra.GrothendieckAddGroup Q)) (incl : Q →+ N)
    (hincl : ∀ q, (incl q : Algebra.GrothendieckAddGroup Q) = Algebra.GrothendieckAddGroup.of q)
    (θ : (E →₀ ℕ) →+ Q)
    (hθ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ))) :
    Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := N)).comp (incl.comp θ))) := by
  have h1 : (Algebra.GrothendieckAddGroup.lift N.subtype).comp
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := N)).comp (incl.comp θ))) =
      Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    rw [Algebra.GrothendieckAddGroup.lift_symm_apply, Algebra.GrothendieckAddGroup.lift_symm_apply]
    refine AddMonoidHom.ext fun a => ?_
    show Algebra.GrothendieckAddGroup.lift N.subtype (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := N)).comp (incl.comp θ))
        (Algebra.GrothendieckAddGroup.of a)) = Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ) (Algebra.GrothendieckAddGroup.of a)
    rw [lift_of_apply ((Algebra.GrothendieckAddGroup.of (M := N)).comp (incl.comp θ)) a,
      lift_of_apply ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ) a]
    show Algebra.GrothendieckAddGroup.lift N.subtype
      (Algebra.GrothendieckAddGroup.of (incl (θ a))) = Algebra.GrothendieckAddGroup.of (θ a)
    rw [lift_of_apply N.subtype]
    exact hincl (θ a)
  have h2 : Function.Injective ((Algebra.GrothendieckAddGroup.lift N.subtype) ∘
      (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := N)).comp (incl.comp θ)))) := by
    rw [← AddMonoidHom.coe_comp, h1]; exact hθ
  exact Function.Injective.of_comp h2

end MonoidBasics

section Transfer

variable {k : Type u} [Field k] {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}

/-- Base chart data: an affine open `V` with functions `u_1, …, u_r` forming a base chart at
`b`. -/
private structure BD (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (b : B) where
  V : B.Opens
  hV : IsAffineOpen V
  r : ℕ
  u : Fin r → Γ(B, V)
  base : IsBaseChart sB DB b V u

/-- A toroidal chart without the non-unit condition, with a point over `p`. -/
private structure PCF (f : S ⟶ B) (DS : S.IdealSheafData) (p : Spec (.of k) ⟶ S)
    (D : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))) where
  Q : Type u
  [mon : AddCommMonoid Q]
  [tor : IsToricAddMonoid Q]
  θ : (ULift.{u} (Fin D.r) →₀ ℕ) →+ Q
  inj : Function.Injective
    (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ))
  m : ℕ
  U : Scheme.{u}
  φ : U ⟶ S
  etale_φ : Etale φ
  ψ : U ⟶ Mdl k (uMap sB D.V D.u) θ m
  etale_ψ : Etale ψ
  pr_comp : ψ ≫ modFst k (uMap sB D.V D.u) θ m ≫ D.V.ι = φ ≫ f
  comap_eq : DS.comap φ = ((monoidToricBoundary k Q).comap
    (modSnd k (uMap sB D.V D.u) θ m)).comap ψ
  x : Spec (.of k) ⟶ U
  hx : x ≫ φ = p

attribute [local instance] PCF.mon PCF.tor

/-- Transfer of a chart along an étale roof of models. -/
private theorem exists_transfer {f : S ⟶ B} {DS : S.IdealSheafData} {p : Spec (.of k) ⟶ S}
    {D D' : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))} (c : PCF f DS p D)
    {Q' : Type u} [AddCommMonoid Q'] (θ' : (ULift.{u} (Fin D'.r) →₀ ℕ) →+ Q') (m' : ℕ)
    {Mt : Scheme.{u}} (α : Mt ⟶ Mdl k (uMap sB D.V D.u) c.θ c.m) [Etale α]
    (β : Mt ⟶ Mdl k (uMap sB D'.V D'.u) θ' m') [Etale β]
    (hV : α ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι =
      β ≫ modFst k (uMap sB D'.V D'.u) θ' m' ≫ D'.V.ι)
    (hbd : ((monoidToricBoundary k c.Q).comap (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap α =
      ((monoidToricBoundary k Q').comap (modSnd k (uMap sB D'.V D'.u) θ' m')).comap β)
    (y : Spec (.of k) ⟶ Mt) (hy : y ≫ α = c.x ≫ c.ψ) :
    ∃ (U' : Scheme.{u}) (φ' : U' ⟶ S) (_ : Etale φ')
      (ψ' : U' ⟶ Mdl k (uMap sB D'.V D'.u) θ' m') (_ : Etale ψ') (x' : Spec (.of k) ⟶ U'),
      ψ' ≫ modFst k (uMap sB D'.V D'.u) θ' m' ≫ D'.V.ι = φ' ≫ f ∧
      DS.comap φ' = ((monoidToricBoundary k Q').comap (modSnd k (uMap sB D'.V D'.u) θ' m')).comap
        ψ' ∧ x' ≫ φ' = p ∧ x' ≫ ψ' = y ≫ β := by
  haveI := c.etale_ψ
  haveI := c.etale_φ
  refine ⟨pullback c.ψ α, pullback.fst c.ψ α ≫ c.φ, inferInstance, pullback.snd c.ψ α ≫ β,
    inferInstance, pullback.lift c.x y hy.symm, ?_, ?_, ?_, ?_⟩
  · calc (pullback.snd c.ψ α ≫ β) ≫ modFst k (uMap sB D'.V D'.u) θ' m' ≫ D'.V.ι
        = pullback.snd c.ψ α ≫ (β ≫ modFst k (uMap sB D'.V D'.u) θ' m' ≫ D'.V.ι) :=
          Category.assoc _ _ _
      _ = pullback.snd c.ψ α ≫ (α ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι) := by rw [hV]
      _ = (pullback.snd c.ψ α ≫ α) ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι :=
          (Category.assoc _ _ _).symm
      _ = (pullback.fst c.ψ α ≫ c.ψ) ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι := by
          rw [← pullback.condition]
      _ = pullback.fst c.ψ α ≫ (c.ψ ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι) :=
          Category.assoc _ _ _
      _ = pullback.fst c.ψ α ≫ c.φ ≫ f := by rw [c.pr_comp]
      _ = (pullback.fst c.ψ α ≫ c.φ) ≫ f := (Category.assoc _ _ _).symm
  · calc DS.comap (pullback.fst c.ψ α ≫ c.φ) = (DS.comap c.φ).comap (pullback.fst c.ψ α) :=
          Scheme.IdealSheafData.comap_comp _ _ _
      _ = ((((monoidToricBoundary k c.Q).comap (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap
            c.ψ).comap (pullback.fst c.ψ α)) := by rw [c.comap_eq]
      _ = ((monoidToricBoundary k c.Q).comap (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap
            (pullback.fst c.ψ α ≫ c.ψ) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = ((monoidToricBoundary k c.Q).comap (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap
            (pullback.snd c.ψ α ≫ α) := by rw [pullback.condition]
      _ = (((monoidToricBoundary k c.Q).comap (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap α).comap
            (pullback.snd c.ψ α) := Scheme.IdealSheafData.comap_comp _ _ _
      _ = (((monoidToricBoundary k Q').comap (modSnd k (uMap sB D'.V D'.u) θ' m')).comap β).comap
            (pullback.snd c.ψ α) := by rw [hbd]
      _ = ((monoidToricBoundary k Q').comap (modSnd k (uMap sB D'.V D'.u) θ' m')).comap
            (pullback.snd c.ψ α ≫ β) := (Scheme.IdealSheafData.comap_comp _ _ _).symm
  · simp [c.hx]
  · simp

section PointFacts

variable {f : S ⟶ B} {DS : S.IdealSheafData} {p : Spec (.of k) ⟶ S}
  {D : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))}

/-- The image of the point `x` of a chart in `𝔸_Q`. -/
private noncomputable def PCF.pt (c : PCF f DS p D) : Spec (.of (AddMonoidAlgebra k c.Q)) :=
  (c.x ≫ c.ψ ≫ modSnd k (uMap sB D.V D.u) c.θ c.m) (IsLocalRing.closedPoint k)

private theorem PCF.mem_face_iff (c : PCF f DS p D) (i : Fin D.r) :
    c.θ (Finsupp.single ⟨i⟩ 1) ∈ faceOfPoint k c.Q c.pt ↔
      f.base (p (IsLocalRing.closedPoint k)) ∈ B.basicOpen (D.u i) := by
  have h1 := mem_basicOpen_modSnd_iff (uMap sB D.V D.u) c.θ c.m
    ((c.x ≫ c.ψ) (IsLocalRing.closedPoint k)) (⟨i⟩ : ULift.{u} (Fin D.r))
  rw [uMap_appTop_coord, aux_mem_basicOpen_topIso_inv] at h1
  have h2 : c.θ (Finsupp.single ⟨i⟩ 1) ∈ faceOfPoint k c.Q c.pt ↔
      c.pt ∈ (Spec (.of (AddMonoidAlgebra k c.Q))).basicOpen
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
          (AddMonoidAlgebra.of' k c.Q (c.θ (Finsupp.single ⟨i⟩ 1)))) := by
    rw [basicOpen_eq_of_affine]
    exact Iff.rfl
  have hpt : c.pt = (modSnd k (uMap sB D.V D.u) c.θ c.m) ((c.x ≫ c.ψ) (IsLocalRing.closedPoint k)) :=
    rfl
  have h3 : ((modFst k (uMap sB D.V D.u) c.θ c.m) ((c.x ≫ c.ψ) (IsLocalRing.closedPoint k))).1 =
      f.base (p (IsLocalRing.closedPoint k)) := by
    have := congrArg (fun g => g (IsLocalRing.closedPoint k))
      (congrArg (c.x ≫ ·) c.pr_comp)
    simp only [← Category.assoc, c.hx] at this
    exact this
  rw [h2, hpt, h1, h3]

/-- A unit of `Q` lies in the face of every point. -/
private theorem PCF.mem_face_of_isAddUnit (c : PCF f DS p D) {q : c.Q} (hq : IsAddUnit q) :
    q ∈ faceOfPoint k c.Q c.pt := by
  obtain ⟨u, rfl⟩ := hq
  have h : IsUnit (AddMonoidAlgebra.of' k c.Q (u : c.Q)) := by
    refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.of' k c.Q ((-u : AddUnits c.Q) : c.Q)) ?_
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
    rfl
  intro hmem
  exact c.pt.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem h)

private theorem PCF.not_isAddUnit_of_not_mem (c : PCF f DS p D) (i : Fin D.r)
    (hi : f.base (p (IsLocalRing.closedPoint k)) ∉ B.basicOpen (D.u i)) :
    ¬ IsAddUnit (c.θ (Finsupp.single ⟨i⟩ 1)) := fun h =>
  hi ((c.mem_face_iff i).1 (c.mem_face_of_isAddUnit h))

end PointFacts

section Localize

variable {f : S ⟶ B} {DS : S.IdealSheafData} {p : Spec (.of k) ⟶ S}
  {D : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))}

private theorem exists_finset_closure_eq_top' (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q] :
    ∃ s : Finset Q, AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := IsAddFG.out (M := Q)
  have key : ∀ x, x ∈ AddSubsemigroup.closure (s : Set Q) →
      x ∈ AddSubmonoid.closure (s : Set Q) := by
    intro x hx
    induction hx using AddSubsemigroup.closure_induction with
    | mem x hx => exact AddSubmonoid.subset_closure hx
    | add x y _ _ hx hy => exact add_mem hx hy
  refine ⟨s, ?_⟩
  rw [Subtype.range_coe]
  exact eq_top_iff.2 fun x _ => key x (by rw [hs]; trivial)

set_option maxHeartbeats 1000000 in
private theorem exists_faceUnits (c : PCF f DS p D) :
    ∃ c' : PCF f DS p D, ∀ q ∈ faceOfPoint k c'.Q c'.pt, IsAddUnit q := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_closure_eq_top' c.Q
  let F := faceOfPoint k c.Q c.pt
  let Fgp : AddSubgroup (Algebra.GrothendieckAddGroup c.Q) :=
    AddSubgroup.closure (Algebra.GrothendieckAddGroup.of '' (F : Set c.Q))
  let Qx : AddSubmonoid (Algebra.GrothendieckAddGroup c.Q) :=
    AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := c.Q)) ⊔ Fgp.toAddSubmonoid
  let incl : c.Q →+ Qx := AddMonoidHom.codRestrict (Algebra.GrothendieckAddGroup.of (M := c.Q)) Qx
    fun q => AddSubmonoid.mem_sup_left ⟨q, rfl⟩
  let j := Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k incl))
  have hloc : IsToricAddMonoid Qx ∧ (∀ y : Qx, IsAddUnit y ↔ (y : Algebra.GrothendieckAddGroup c.Q) ∈ Fgp) ∧
      IsOpenImmersion j ∧ Set.range j.base =
        (PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k c.Q
          (∑ i ∈ Finset.univ.filter (fun i => (Subtype.val : s → c.Q) i ∈ F), (Subtype.val : s → c.Q) i)) :
          Set (PrimeSpectrum (AddMonoidAlgebra k c.Q))) ∧
      c.pt ∈ (PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k c.Q
          (∑ i ∈ Finset.univ.filter (fun i => (Subtype.val : s → c.Q) i ∈ F), (Subtype.val : s → c.Q) i)) :
          Set (PrimeSpectrum (AddMonoidAlgebra k c.Q))) ∧
      (monoidToricBoundary k c.Q).comap j = monoidToricBoundary k Qx :=
    isToricAddMonoid_and_isOpenImmersion_of_faceOfPoint k (Subtype.val : s → c.Q) hs c.pt
  obtain ⟨hQt, hunit, hopen, hrange, hmem, hbdQ⟩ := hloc
  haveI : IsToricAddMonoid Qx := hQt
  haveI := hopen
  haveI : IsCancelAdd c.Q := inferInstance
  have hincl : ∀ q, (incl q : Algebra.GrothendieckAddGroup c.Q) =
      Algebra.GrothendieckAddGroup.of q := fun q => rfl
  have inj' := lift_comp_injective Qx incl hincl c.θ c.inj
  obtain ⟨α, hα1, hα2, hα3, hαpb, hαet⟩ := exists_isPullback_affineSpace_pullback_mapDomain sB
    D.V (fun i : ULift.{u} (Fin D.r) => D.u i.down) c.θ incl (ULift.{u} (Fin c.m))
  haveI hαE : Etale α := hαet inferInstance
  haveI : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let a₀ : Spec (.of k) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
    c.x ≫ c.ψ ≫ modSnd k (uMap sB D.V D.u) c.θ c.m
  have hr : Set.range a₀ ⊆ Set.range j := by
    rintro _ ⟨z, rfl⟩
    have hz : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    subst hz
    have : c.pt ∈ Set.range j := by
      have h2 : c.pt ∈ Set.range j.base := by rw [hrange]; exact hmem
      exact h2
    exact this
  let a₁ : Spec (.of k) ⟶ Spec (.of (AddMonoidAlgebra k Qx)) := IsOpenImmersion.lift j a₀ hr
  have ha₁ : a₁ ≫ j = a₀ := IsOpenImmersion.lift_fac _ _ _
  let y : Spec (.of k) ⟶ 𝔸(ULift.{u} (Fin c.m); pullback (uMap sB D.V D.u)
      (thetaSpec k (incl.comp c.θ))) :=
    hαpb.lift (c.x ≫ c.ψ) a₁ (by
      rw [Category.assoc]
      exact ha₁.symm)
  have hy : y ≫ α = c.x ≫ c.ψ := hαpb.lift_fst _ _ _
  have hy2 : y ≫ modSnd k (uMap sB D.V D.u) (incl.comp c.θ) c.m = a₁ := hαpb.lift_snd _ _ _
  have hV : α ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι =
      𝟙 _ ≫ modFst k (uMap sB D.V D.u) (incl.comp c.θ) c.m ≫ D.V.ι := by
    rw [Category.id_comp, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ D.V.ι) hα1
  have hbd : ((monoidToricBoundary k c.Q).comap (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap α =
      ((monoidToricBoundary k Qx).comap
        (modSnd k (uMap sB D.V D.u) (incl.comp c.θ) c.m)).comap (𝟙 _) := by
    rw [Scheme.IdealSheafData.comap_id, ← Scheme.IdealSheafData.comap_comp, hα2,
      Scheme.IdealSheafData.comap_comp, hbdQ]
  obtain ⟨U', φ', hφ', ψ', hψ', x', hpr, hcomap, hxφ, hxψ⟩ :=
    exists_transfer c (incl.comp c.θ) c.m α (𝟙 _) hV hbd y hy
  let c' : PCF f DS p D :=
    { Q := Qx
      mon := inferInstance
      tor := hQt
      θ := incl.comp c.θ
      inj := inj'
      m := c.m
      U := U'
      φ := φ'
      etale_φ := hφ'
      ψ := ψ'
      etale_ψ := hψ'
      pr_comp := hpr
      comap_eq := hcomap
      x := x'
      hx := hxφ }
  refine ⟨c', ?_⟩
  have hpt : c'.pt = a₁ (IsLocalRing.closedPoint k) := by
    show ((x' ≫ ψ') ≫ modSnd k (uMap sB D.V D.u) (incl.comp c.θ) c.m) (IsLocalRing.closedPoint k)
      = _
    rw [hxψ, Category.comp_id, hy2]
  have hid : c'.pt.asIdeal = (a₁ (IsLocalRing.closedPoint k)).asIdeal :=
    congrArg PrimeSpectrum.asIdeal hpt
  have hjP : j.base (a₁ (IsLocalRing.closedPoint k)) = c.pt :=
    congrArg (fun m => m (IsLocalRing.closedPoint k)) ha₁
  intro q hq
  have hq' : AddMonoidAlgebra.of' k Qx (q : Qx) ∉ (a₁ (IsLocalRing.closedPoint k)).asIdeal := by
    have h0 : AddMonoidAlgebra.of' k Qx (q : Qx) ∉ c'.pt.asIdeal := hq
    rwa [hid] at h0
  rw [hunit]
  obtain ⟨y1, ⟨q0, rfl⟩, g, hg, hsum⟩ := AddSubmonoid.mem_sup.1 q.2
  have hgQ : g ∈ Qx := AddSubmonoid.mem_sup_right hg
  have hqeq : (q : Qx) = incl q0 + ⟨g, hgQ⟩ := Subtype.ext hsum.symm
  have h1 : AddMonoidAlgebra.mapDomainRingHom k incl (AddMonoidAlgebra.of' k c.Q q0) =
      AddMonoidAlgebra.of' k Qx (incl q0) := by
    simp [AddMonoidAlgebra.of'_apply]
  have hq0 : q0 ∈ F := by
    show AddMonoidAlgebra.of' k c.Q q0 ∉ c.pt.asIdeal
    intro hmem0
    rw [← hjP] at hmem0
    have h2 : AddMonoidAlgebra.of' k Qx (incl q0) ∈ (a₁ (IsLocalRing.closedPoint k)).asIdeal := by
      rw [← h1]
      exact hmem0
    apply hq'
    rw [hqeq]
    have : AddMonoidAlgebra.of' k Qx (incl q0 + ⟨g, hgQ⟩) =
        AddMonoidAlgebra.of' k Qx (incl q0) * AddMonoidAlgebra.of' k Qx ⟨g, hgQ⟩ := by
      simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
    rw [this]
    exact Ideal.mul_mem_right _ _ h2
  rw [← hsum]
  exact add_mem (AddSubgroup.subset_closure ⟨q0, hq0, rfl⟩) hg

end Localize

section Reindex

/-- The morphism `u : V ⟶ 𝔸^E` for an arbitrary index type. -/
private noncomputable abbrev uMapE {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {E : Type u} (u : E → Γ(B, V)) :
    V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : E ↦ V.topIso.inv (u i)) :
      CommRingCat.of (AddMonoidAlgebra k (E →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

private theorem uMap_eq_uMapE {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {r : ℕ} (u : Fin r → Γ(B, V)) :
    uMap sB V u = uMapE sB V (fun i : ULift.{u} (Fin r) => u i.down) := rfl

private theorem eval₂Hom_comp_domCongr {k : Type u} [Field k] {E₁ E₂ : Type u} (e : E₂ ≃ E₁)
    {Γ' : Type u} [CommRing Γ'] (ψk : k →+* Γ') (v : E₁ → Γ') :
    (MvPolynomial.eval₂Hom ψk (fun j => v (e j)) : MvPolynomial E₂ k →+* Γ') =
      (MvPolynomial.eval₂Hom ψk v : MvPolynomial E₁ k →+* Γ').comp
        (AddMonoidAlgebra.domCongr k k (Finsupp.domCongr (M := ℕ) e)).toRingEquiv.toRingHom := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
  · have hC : (AddMonoidAlgebra.domCongr k k (Finsupp.domCongr (M := ℕ) e)).toRingEquiv
        (MvPolynomial.C a : AddMonoidAlgebra k (E₂ →₀ ℕ)) = MvPolynomial.C a := by
      have := (AddMonoidAlgebra.domCongr k k (Finsupp.domCongr (M := ℕ) e)).commutes a
      simp only [MvPolynomial.algebraMap_eq] at this
      exact this
    show MvPolynomial.eval₂Hom ψk _ (MvPolynomial.C a) =
      MvPolynomial.eval₂Hom ψk v ((AddMonoidAlgebra.domCongr k k
        (Finsupp.domCongr (M := ℕ) e)).toRingEquiv (MvPolynomial.C a))
    rw [hC, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
  · have hX : (AddMonoidAlgebra.domCongr k k (Finsupp.domCongr (M := ℕ) e)).toRingEquiv
        (MvPolynomial.X j : AddMonoidAlgebra k (E₂ →₀ ℕ)) = MvPolynomial.X (e j) := by
      simp [MvPolynomial.X, MvPolynomial.monomial, AddMonoidAlgebra.domCongr_single,
        Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
    show MvPolynomial.eval₂Hom ψk _ (MvPolynomial.X j) =
      MvPolynomial.eval₂Hom ψk v ((AddMonoidAlgebra.domCongr k k
        (Finsupp.domCongr (M := ℕ) e)).toRingEquiv (MvPolynomial.X j))
    rw [hX, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']

private theorem spec_map_eq_comp {R₁ R₂ Γ' : CommRingCat.{u}} (φ₁ : R₂ ⟶ Γ') (φ₂ : R₁ ⟶ Γ')
    (ρ : R₂ ⟶ R₁) (h : φ₁ = ρ ≫ φ₂) : Spec.map φ₁ = Spec.map φ₂ ≫ Spec.map ρ := by
  subst h; exact Spec.map_comp _ _

/-- The model `V ×_{𝔸^E} 𝔸_Q × 𝔸^ι` for arbitrary index types. -/
private noncomputable abbrev MdlE (k : Type u) [Field k] {E Q : Type u} [AddCommMonoid Q] {X : Scheme.{u}}
    (g : X ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ)))) (θ : (E →₀ ℕ) →+ Q) (ι : Type u) :
    Scheme.{u} :=
  𝔸(ι; pullback g (thetaSpec k θ))

/-- The projection `M → V`. -/
private noncomputable abbrev modFstE (k : Type u) [Field k] {E Q : Type u} [AddCommMonoid Q]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ)))) (θ : (E →₀ ℕ) →+ Q)
    (ι : Type u) : MdlE k g θ ι ⟶ X :=
  (𝔸(ι; pullback g (thetaSpec k θ)) ↘ _) ≫ pullback.fst g (thetaSpec k θ)

/-- The projection `M → 𝔸_Q`. -/
private noncomputable abbrev modSndE (k : Type u) [Field k] {E Q : Type u} [AddCommMonoid Q]
    {X : Scheme.{u}} (g : X ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ)))) (θ : (E →₀ ℕ) →+ Q)
    (ι : Type u) : MdlE k g θ ι ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
  (𝔸(ι; pullback g (thetaSpec k θ)) ↘ _) ≫ pullback.snd g (thetaSpec k θ)

/-- Reindexing the base coordinates of a model by an equivalence. -/
private theorem exists_reindex_model {k : Type u} [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    (V : B.Opens) {E₁ E₂ : Type u} (e : E₂ ≃ E₁) (u₁ : E₁ → Γ(B, V))
    {P : Type u} [AddCommMonoid P] (θ₁ : (E₁ →₀ ℕ) →+ P) (ι : Type u) :
    ∃ Φ : MdlE k (uMapE sB V u₁) θ₁ ι ⟶
        MdlE k (uMapE sB V (fun j => u₁ (e j)))
          (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom) ι,
      IsIso Φ ∧
      Φ ≫ modFstE k (uMapE sB V (fun j => u₁ (e j)))
          (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom) ι =
        modFstE k (uMapE sB V u₁) θ₁ ι ∧
      Φ ≫ modSndE k (uMapE sB V (fun j => u₁ (e j)))
          (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom) ι =
        modSndE k (uMapE sB V u₁) θ₁ ι := by
  classical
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
  have ha : uMapE sB V (fun j => u₁ (e j)) = uMapE sB V u₁ ≫ T := by
    unfold uMapE
    simp only [T, Category.assoc]
    congr 1
    refine spec_map_eq_comp _ _ _ ?_
    refine CommRingCat.hom_ext ?_
    exact eval₂Hom_comp_domCongr (k := k) (Γ' := Γ(V.toScheme, ⊤)) e
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom (fun i => V.topIso.inv (u₁ i))
  have hc : thetaSpec k (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom) =
      thetaSpec k θ₁ ≫ T := by
    show Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
        (θ₁.comp τe.toAddMonoidHom))) = Spec.map (CommRingCat.ofHom
          (AddMonoidAlgebra.mapDomainRingHom k θ₁)) ≫ Spec.map (CommRingCat.ofHom Rr.toRingHom)
    rw [← Spec.map_comp, hRr, AddMonoidAlgebra.mapDomainRingHom_comp]
    rfl
  have hcond : pullback.fst (uMapE sB V u₁) (thetaSpec k θ₁) ≫ uMapE sB V (fun j => u₁ (e j)) =
      pullback.snd (uMapE sB V u₁) (thetaSpec k θ₁) ≫
        thetaSpec k (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom) := by
    have e1 := congrArg (pullback.fst (uMapE sB V u₁) (thetaSpec k θ₁) ≫ ·) ha
    have e2 := congrArg (pullback.snd (uMapE sB V u₁) (thetaSpec k θ₁) ≫ ·) hc
    exact e1.trans (((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T) pullback.condition).trans (Category.assoc _ _ _))).trans e2.symm)
  have hcond' : pullback.fst (uMapE sB V (fun j => u₁ (e j)))
      (thetaSpec k (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom)) ≫ uMapE sB V u₁ =
      pullback.snd (uMapE sB V (fun j => u₁ (e j)))
        (thetaSpec k (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom)) ≫ thetaSpec k θ₁ := by
    refine (cancel_mono T).1 ?_
    have e1 := congrArg (pullback.fst (uMapE sB V (fun j => u₁ (e j)))
      (thetaSpec k (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom)) ≫ ·) ha
    have e2 := congrArg (pullback.snd (uMapE sB V (fun j => u₁ (e j)))
      (thetaSpec k (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom)) ≫ ·) hc
    simp only [Category.assoc] at e1 e2 ⊢
    rw [← e1, ← e2]
    exact pullback.condition
  let Φ₀ := pullback.lift (pullback.fst (uMapE sB V u₁) (thetaSpec k θ₁))
    (pullback.snd (uMapE sB V u₁) (thetaSpec k θ₁)) hcond
  let Ψ₀ := pullback.lift (pullback.fst (uMapE sB V (fun j => u₁ (e j)))
      (thetaSpec k (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom)))
    (pullback.snd (uMapE sB V (fun j => u₁ (e j)))
      (thetaSpec k (θ₁.comp (Finsupp.domCongr (M := ℕ) e).toAddMonoidHom))) hcond'
  have h1 : Φ₀ ≫ Ψ₀ = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, Φ₀, Ψ₀, pullback.lift_fst]
    · simp only [Category.assoc, Category.id_comp, Φ₀, Ψ₀, pullback.lift_snd]
  have h2 : Ψ₀ ≫ Φ₀ = 𝟙 _ := by
    apply pullback.hom_ext
    · simp only [Category.assoc, Category.id_comp, Φ₀, Ψ₀, pullback.lift_fst]
    · simp only [Category.assoc, Category.id_comp, Φ₀, Ψ₀, pullback.lift_snd]
  refine ⟨AffineSpace.map ι Φ₀, ⟨⟨AffineSpace.map ι Ψ₀, ?_, ?_⟩⟩, ?_, ?_⟩
  · rw [← AffineSpace.map_comp, h1, AffineSpace.map_id]
  · rw [← AffineSpace.map_comp, h2, AffineSpace.map_id]
  · rw [← Category.assoc, AffineSpace.map_over, Category.assoc, pullback.lift_fst]
  · rw [← Category.assoc, AffineSpace.map_over, Category.assoc, pullback.lift_snd]

end Reindex

section MonoidComplement

open scoped TensorProduct

/-- For a chart `θ : ℕ^ι → P` whose unit and non-unit coordinates span disjoint subspaces, there
are `N > 0` and a toric submonoid `S` of `ℚ ⊗ Pᵍᵖ` containing the non-unit coordinates as
non-units, such that addition `S × {t | N t ∈ Θ_J} → ℚ ⊗ Pᵍᵖ` is injective with image
`P + {t | N t ∈ Θ_J}`, where `Θ_J` is generated by the unit coordinates; moreover some subspace
`A` disjoint from the span of the unit coordinates contains `S` and the non-unit coordinates. -/
private theorem exists_injOn_add_image_eq_with_complement {P : Type*}
    [AddCommMonoid P] [IsToricAddMonoid P] {ι : Type*} (θ : (ι →₀ ℕ) →+ P)
    (hdisj : Disjoint
      (Submodule.span ℚ (Set.range fun k : {k : ι // ¬ IsAddUnit (θ (Finsupp.single k 1))} =>
        iota P (θ (Finsupp.single k.1 1))))
      (Submodule.span ℚ (Set.range fun k : {k : ι // IsAddUnit (θ (Finsupp.single k 1))} =>
        iota P (θ (Finsupp.single k.1 1))))) :
    let ΘJ : AddSubgroup (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
      AddSubgroup.closure (Set.range fun j : {j : ι // IsAddUnit (θ (Finsupp.single j 1))} ↦
        (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (θ (Finsupp.single j.1 1)))
    ∃ N : ℕ, 0 < N ∧ ∃ S : AddSubmonoid (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P),
      IsToricAddMonoid S ∧
      (∀ i : ι, ¬ IsAddUnit (θ (Finsupp.single i 1)) →
        ∃ h : (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1)) ∈ S,
          ¬ IsAddUnit (⟨_, h⟩ : S)) ∧
      Set.InjOn (fun x : (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ×
          (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ↦ x.1 + x.2)
        ((S : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) ×ˢ {t | N • t ∈ ΘJ}) ∧
      (fun x : (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ×
          (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ↦ x.1 + x.2) ''
          ((S : Set (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) ×ˢ {t | N • t ∈ ΘJ}) =
        {x | ∃ p : P, ∃ t, N • t ∈ ΘJ ∧
          (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of p + t = x} ∧
      ∃ A : Submodule ℚ (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P),
        (∀ s ∈ S, s ∈ A) ∧
        Disjoint A (Submodule.span ℚ (Set.range fun k :
          {k : ι // IsAddUnit (θ (Finsupp.single k 1))} => iota P (θ (Finsupp.single k.1 1)))) ∧
        (∀ i : ι, ¬ IsAddUnit (θ (Finsupp.single i 1)) →
          iota P (θ (Finsupp.single i 1)) ∈ A) := by
  intro ΘJ
  classical
  obtain ⟨A, hA₀, hA⟩ := Disjoint.exists_isCompl hdisj
  set W : Submodule ℚ (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
    Submodule.span ℚ (Set.range fun k : {k : ι // IsAddUnit (θ (Finsupp.single k 1))} =>
      iota P (θ (Finsupp.single k.1 1))) with hW
  let σL : (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) →ₗ[ℚ]
      (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
    Submodule.IsCompl.projection A W hA
  have hσA : ∀ v, σL v ∈ A := fun v => Submodule.IsCompl.projection_apply_mem hA v
  have hσW : ∀ v, v - σL v ∈ W := by
    intro v
    have h := Submodule.IsCompl.projection_apply_mem hA.symm v
    rw [Submodule.IsCompl.projection_eq_self_sub_projection hA v] at h
    exact h
  have hσfix : ∀ a ∈ A, σL a = a := fun a ha =>
    (Submodule.IsCompl.projection_eq_self_iff hA a).mpr ha
  have hΘW : ∀ x ∈ ΘJ, x ∈ W := fun x hx =>
    (AddSubgroup.closure_le W.toAddSubgroup).mpr (fun y hy => Submodule.subset_span hy) hx
  have hK : ∀ x ∈ ΘJ, ∃ c : P, iota P c = x := fun x hx =>
    (exists_iota_eq_of_mem_closure θ hx).imp fun c hc => hc.2
  obtain ⟨N, hNpos, hN⟩ := exists_nsmul_mem_of_isAddFG (P := P) ΘJ
    (iota P - σL.toAddMonoidHom.comp (iota P)) (fun p => by
      obtain ⟨n, hn, hn'⟩ := exists_nsmul_mem_closure_of_mem_span _ (hσW (iota P p))
      exact ⟨n, hn, hn'⟩)
  have hNK : ∀ p, N • (iota P p - σL (iota P p)) ∈ ΘJ := fun p => hN p
  have htW : ∀ t, N • t ∈ ΘJ → t ∈ W := fun t ht => by
    have h1 := W.smul_mem ((N : ℚ)⁻¹) (hΘW _ ht)
    rwa [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by exact_mod_cast hNpos.ne')] at h1
  have hSA : ∀ s ∈ AddMonoidHom.mrange (σL.toAddMonoidHom.comp (iota P)), s ∈ A := by
    rintro s ⟨r, rfl⟩
    exact hσA _
  refine ⟨N, hNpos, AddMonoidHom.mrange (σL.toAddMonoidHom.comp (iota P)),
    isToricAddMonoid_mrange σL.toAddMonoidHom ΘJ hK hNpos.ne' hNK, ?_, ?_, ?_,
    ⟨A, hSA, hA.disjoint, fun i hi => hA₀ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)⟩⟩
  · intro i hi
    have hmem : iota P (θ (Finsupp.single i 1)) ∈ A :=
      hA₀ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    have hσ : σL (iota P (θ (Finsupp.single i 1))) = iota P (θ (Finsupp.single i 1)) :=
      hσfix _ hmem
    refine ⟨⟨θ (Finsupp.single i 1), hσ⟩, ?_⟩
    rintro ⟨u, hu⟩
    obtain ⟨r, hr⟩ := AddMonoidHom.mem_mrange.mp (-u).1.2
    have h0 : (u : AddMonoidHom.mrange (σL.toAddMonoidHom.comp (iota P))) + ((-u : AddUnits _) :
        AddMonoidHom.mrange (σL.toAddMonoidHom.comp (iota P))) = 0 := u.add_neg
    have h1 := congrArg Subtype.val h0
    rw [hu] at h1
    simp only [AddSubmonoid.coe_add, AddSubmonoid.coe_zero] at h1
    rw [← hr] at h1
    change iota P (θ (Finsupp.single i 1)) + σL (iota P r) = 0 at h1
    have h2 : jhom P (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1) + r)) =
        iota P r - σL (iota P r) := by
      have e : jhom P (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1) + r)) =
          iota P (θ (Finsupp.single i 1) + r) := rfl
      rw [e, map_add]
      have := eq_neg_of_add_eq_zero_left h1
      change _ = iota P r - σL (iota P r)
      rw [this]; abel
    have h3 : N • jhom P (Algebra.GrothendieckAddGroup.of (θ (Finsupp.single i 1) + r)) ∈ ΘJ := by
      rw [h2]; exact hNK r
    obtain ⟨c, hc, hcg⟩ := exists_isAddUnit_of_nsmul_mem ΘJ hK hNpos.ne' h3
    have := Algebra.GrothendieckAddGroup.of_injective hcg
    rw [this] at hc
    exact hi (isAddUnit_of_add_isAddUnit_left hc)
  · rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ h
    simp only at h
    have hsA' := hSA s hs
    have hsA'' := hSA s' hs'
    have h1 : s - s' = t' - t := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm t' s']; exact h
    have h2 : s - s' = 0 := by
      refine Submodule.disjoint_def.mp hA.disjoint _ (A.sub_mem hsA' hsA'') ?_
      rw [h1]
      exact W.sub_mem (htW _ ht') (htW _ ht)
    have h3 : s = s' := sub_eq_zero.mp h2
    subst h3
    have h4 : t = t' := add_left_cancel h
    rw [h4]
  · ext x
    constructor
    · rintro ⟨⟨s, t⟩, ⟨⟨r, hr⟩, ht⟩, rfl⟩
      refine ⟨r, t - (iota P r - σL (iota P r)), ?_, ?_⟩
      · rw [smul_sub]; exact ΘJ.sub_mem ht (hNK r)
      · have hr' : σL (iota P r) = s := hr
        change iota P r + (t - (iota P r - σL (iota P r))) = s + t
        rw [← hr']; abel
    · rintro ⟨p, t, ht, rfl⟩
      refine ⟨⟨σL (iota P p), t + (iota P p - σL (iota P p))⟩, ⟨⟨p, rfl⟩, ?_⟩, ?_⟩
      · change N • _ ∈ ΘJ
        rw [smul_add]; exact ΘJ.add_mem ht (hNK p)
      · change σL (iota P p) + (t + (iota P p - σL (iota P p))) = iota P p + t
        generalize σL (iota P p) = x
        generalize iota P p = y
        abel

end MonoidComplement

section UnitComplement

open scoped TensorProduct

private theorem exists_unit_of_mem_closure_units {P : Type u} [AddCommMonoid P]
    {x : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P}
    (hx : x ∈ AddSubgroup.closure (Set.range fun u : AddUnits P => iota P (u : P))) :
    ∃ u : AddUnits P, iota P (u : P) = x := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨u, rfl⟩ := hx; exact ⟨u, rfl⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨u', rfl⟩ := hy
    exact ⟨u + u', map_add _ _ _⟩
  | neg x _ hx =>
    obtain ⟨u, rfl⟩ := hx
    refine ⟨-u, ?_⟩
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add, ← AddUnits.val_add]
    simp

/-- A complement of `Θ_ℚ` in the rational span of the units, spanned by units. -/
private theorem exists_unit_complement {P : Type u} [AddCommMonoid P] [IsToricAddMonoid P]
    (Θq : Submodule ℚ (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P)) :
    ∃ (s : ℕ) (ψ : ULift.{u} (Fin s) → P), (∀ k, IsAddUnit (ψ k)) ∧
      LinearIndependent ℚ (fun k => iota P (ψ k)) ∧
      Disjoint (Submodule.span ℚ (Set.range fun k => iota P (ψ k))) Θq ∧
      ∀ p : P, IsAddUnit p →
        iota P p ∈ Submodule.span ℚ (Set.range fun k => iota P (ψ k)) ⊔ Θq := by
  classical
  haveI : Module.Finite ℤ (Algebra.GrothendieckAddGroup P) := inferInstance
  haveI : FiniteDimensional ℚ (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := inferInstance
  let f : AddUnits P → (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := fun u => iota P (u : P)
  let G : Submodule ℚ (ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := Submodule.span ℚ (Set.range f)
  let p0 : Submodule ℚ G := Θq.comap G.subtype
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p0
  let b := (Module.finBasis ℚ q).reindex Equiv.ulift.symm
  have hex : ∀ k, ∃ (n : ℕ) (u : AddUnits P), 0 < n ∧
      iota P (u : P) = n • (((b k : q) : G) : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := by
    intro k
    have hx : (((b k : q) : G) : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ∈
        Submodule.span ℚ (Set.range f) := ((b k : q) : G).2
    obtain ⟨n, hn, hmem⟩ := exists_nsmul_mem_closure_of_mem_span f hx
    obtain ⟨u, hu⟩ := exists_unit_of_mem_closure_units hmem
    exact ⟨n, u, hn, hu⟩
  choose n u hn hu using hex
  let ιq : q →ₗ[ℚ] ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P := G.subtype ∘ₗ q.subtype
  have hιq : ∀ x : q, ιq x = (((x : q) : G) : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) :=
    fun x => rfl
  have hu' : ∀ k, iota P ((u k : AddUnits P) : P) = (n k : ℚ) • ιq (b k) := by
    intro k
    rw [hu k, hιq, Nat.cast_smul_eq_nsmul ℚ]
  have hbspan : ∀ k, ιq (b k) ∈ Submodule.span ℚ
      (Set.range fun k => iota P (((u k : AddUnits P) : P))) := by
    intro k
    have hnk : (n k : ℚ) ≠ 0 := by exact_mod_cast (hn k).ne'
    have : ιq (b k) = ((n k : ℚ))⁻¹ • iota P ((u k : AddUnits P) : P) := by
      rw [hu' k, smul_smul, inv_mul_cancel₀ hnk, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨_, fun k => ((u k : AddUnits P) : P), fun k => (u k).isAddUnit, ?_, ?_, ?_⟩
  · have h1 : LinearIndependent ℚ (fun k => (b k : q)) := b.linearIndependent
    have hker : LinearMap.ker ιq = ⊥ := by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective.comp Subtype.val_injective
    have h3 := (h1.map' ιq hker).units_smul
      (fun k => Units.mk0 (n k : ℚ) (by exact_mod_cast (hn k).ne'))
    convert h3 using 1
    funext k
    simp [hu' k]
  · rw [Submodule.disjoint_def]
    intro v hv hvΘ
    have hv' : v ∈ q.map G.subtype := by
      refine (Submodule.span_le.2 ?_) hv
      rintro _ ⟨k, rfl⟩
      refine ⟨(n k) • ((b k : q) : G), q.nsmul_mem (b k).2 _, ?_⟩
      simp [hu k]
    obtain ⟨x, hxq, rfl⟩ := hv'
    have hx0 : x = 0 := Submodule.disjoint_def.1 hq.disjoint x hvΘ hxq
    simp [hx0]
  · intro p hp
    obtain ⟨w, rfl⟩ := hp
    have hxG : iota P (w : P) ∈ G := Submodule.subset_span ⟨w, rfl⟩
    have htop : (⟨iota P (w : P), hxG⟩ : G) ∈ p0 ⊔ q := by rw [hq.sup_eq_top]; trivial
    obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := Submodule.mem_sup.1 htop
    have hw : iota P (w : P) = (y₁ : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) +
        (y₂ : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) := congrArg Subtype.val hsum.symm
    have hy₂' : (y₂ : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) ∈ Submodule.span ℚ
        (Set.range fun k => iota P (((u k : AddUnits P) : P))) := by
      have h := b.sum_repr ⟨y₂, hy₂⟩
      have h2 := congrArg ιq h
      rw [map_sum] at h2
      have h3 : (y₂ : ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P) = ιq ⟨y₂, hy₂⟩ := rfl
      rw [h3, ← h2]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (hbspan i)
    rw [hw]
    exact Submodule.mem_sup.2 ⟨y₂, hy₂', y₁, hy₁, add_comm _ _⟩

end UnitComplement

section Step3Monoid

open scoped TensorProduct

/-- `Pᵍᵖ ⊗ ℚ`. -/
private abbrev Vq (P : Type u) [AddCommMonoid P] : Type u := ℚ ⊗[ℤ] Algebra.GrothendieckAddGroup P

/-- The lattice spanned by the units `ψ_k`. -/
private noncomputable def ΘΨ {P : Type u} [AddCommMonoid P] {κ : Type*} (ψ : κ → P) : AddSubgroup (Vq P) :=
  AddSubgroup.closure (Set.range fun k => iota P (ψ k))

/-- The lattice `(1/N) Θ_Ψ`. -/
private noncomputable def Tlat {P : Type u} [AddCommMonoid P] {κ : Type*} (ψ : κ → P) (N : ℕ) :
    AddSubgroup (Vq P) := (ΘΨ ψ).comap (nsmulAddMonoidHom N)

/-- The monoid `P + (1/N) Θ_Ψ`. -/
private noncomputable def QN {P : Type u} [AddCommMonoid P] {κ : Type*} (ψ : κ → P) (N : ℕ) :
    AddSubmonoid (Vq P) := AddMonoidHom.mrange (iota P) ⊔ (Tlat ψ N).toAddSubmonoid

/-- The coordinates `θ` followed by the units `ψ`. -/
private noncomputable def thetaPlus {P : Type u} [AddCommMonoid P] {E κ : Type u}
    (θ : (E →₀ ℕ) →+ P) (ψ : κ → P) : ((E ⊕ κ) →₀ ℕ) →+ P :=
  Finsupp.liftAddHom fun j => multiplesHom P (Sum.elim (fun i => θ (Finsupp.single i 1)) ψ j)

private theorem thetaPlus_inl {P : Type u} [AddCommMonoid P] {E κ : Type u}
    (θ : (E →₀ ℕ) →+ P) (ψ : κ → P) (i : E) :
    thetaPlus θ ψ (Finsupp.single (Sum.inl i) 1) = θ (Finsupp.single i 1) := by
  simp [thetaPlus]

private theorem thetaPlus_inr {P : Type u} [AddCommMonoid P] {E κ : Type u}
    (θ : (E →₀ ℕ) →+ P) (ψ : κ → P) (k : κ) :
    thetaPlus θ ψ (Finsupp.single (Sum.inr k) 1) = ψ k := by
  simp [thetaPlus]

/-- The data of Step 3: units `ψ_k`, a root order `N` and a complement monoid `S`. -/
private structure Step3Data {P : Type u} [AddCommMonoid P] [IsToricAddMonoid P] {E : Type u}
    (θ : (E →₀ ℕ) →+ P) where
  s : ℕ
  ψ : ULift.{u} (Fin s) → P
  N : ℕ
  S : AddSubmonoid (Vq P)
  isUnit_ψ : ∀ k, IsAddUnit (ψ k)
  N_pos : 0 < N
  isToric : IsToricAddMonoid S
  θ_mem : ∀ i, iota P (θ (Finsupp.single i 1)) ∈ S
  bij : Set.BijOn (fun x : Vq P × Vq P ↦ x.1 + x.2)
    ((S : Set (Vq P)) ×ˢ ((Tlat ψ N : AddSubgroup (Vq P)) : Set (Vq P)))
    ((QN ψ N : AddSubmonoid (Vq P)) : Set (Vq P))
  eT : (ULift.{u} (Fin s) → ℤ) ≃+ ↥(Tlat ψ N)
  face : ∀ x ∈ S, ∀ (p : P) (t : Vq P), t ∈ Tlat ψ N → x = iota P p + t → IsAddUnit p →
    ∃ n : ℕ, 0 < n ∧ n • x ∈
      AddSubgroup.closure (Set.range fun i : E => iota P (θ (Finsupp.single i 1)))

private theorem exists_eT {P : Type u} [AddCommMonoid P] {κ : Type u} [Fintype κ] (ψ : κ → P)
    (hli : LinearIndependent ℚ (fun k => iota P (ψ k))) (N : ℕ) (hN : 0 < N) :
    Nonempty ((κ → ℤ) ≃+ ↥(Tlat ψ N)) := by
  classical
  have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have hmem : ∀ c : κ → ℤ, (∑ k, c k • ((N : ℚ)⁻¹ • iota P (ψ k))) ∈ Tlat ψ N := by
    intro c
    show N • (∑ k, c k • ((N : ℚ)⁻¹ • iota P (ψ k))) ∈ ΘΨ ψ
    have : N • (∑ k, c k • ((N : ℚ)⁻¹ • iota P (ψ k))) = ∑ k, c k • iota P (ψ k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_comm N (c k), ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ hNq, one_smul]
    rw [this]
    refine AddSubgroup.sum_mem (ΘΨ ψ) (fun k _ => ?_)
    have hk : iota P (ψ k) ∈ ΘΨ ψ := AddSubgroup.subset_closure ⟨k, rfl⟩
    exact AddSubgroup.zsmul_mem (ΘΨ ψ) hk (c k)
  let f : (κ → ℤ) →+ ↥(Tlat ψ N) :=
    { toFun := fun c => ⟨∑ k, c k • ((N : ℚ)⁻¹ • iota P (ψ k)), hmem c⟩
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [add_smul, Finset.sum_add_distrib] }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : ∑ k, c k • ((N : ℚ)⁻¹ • iota P (ψ k)) = 0 := congrArg Subtype.val hc
    have h1 : ∑ k, ((c k : ℚ)) • iota P (ψ k) = 0 := by
      have : (N : ℚ) • ∑ k, c k • ((N : ℚ)⁻¹ • iota P (ψ k)) = 0 := by rw [h0, smul_zero]
      rw [Finset.smul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℚ, smul_comm (N : ℚ), smul_smul, smul_smul]
      congr 1
      field_simp
    have h2 := Fintype.linearIndependent_iff.1 hli (fun k => (c k : ℚ)) h1
    funext k
    exact_mod_cast h2 k
  have hsurj : Function.Surjective f := by
    rintro ⟨t, ht⟩
    have ht' : N • t ∈ Submodule.span ℤ (Set.range fun k => iota P (ψ k)) := by
      have : N • t ∈ AddSubgroup.closure (Set.range fun k => iota P (ψ k)) := ht
      rw [← Submodule.span_int_eq_addSubgroupClosure] at this
      exact this
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 ht'
    refine ⟨c, Subtype.ext ?_⟩
    show ∑ k, c k • ((N : ℚ)⁻¹ • iota P (ψ k)) = t
    have : ∑ k, c k • ((N : ℚ)⁻¹ • iota P (ψ k)) = (N : ℚ)⁻¹ • ∑ k, c k • iota P (ψ k) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_comm]
    rw [this, hc, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hNq, one_smul]
  exact ⟨AddEquiv.ofBijective f ⟨hinj, hsurj⟩⟩

set_option maxHeartbeats 1000000 in
private theorem exists_step3Data {P : Type u} [AddCommMonoid P] [IsToricAddMonoid P] {E : Type u}
    (θ : (E →₀ ℕ) →+ P) (hnu : ∀ i, ¬ IsAddUnit (θ (Finsupp.single i 1))) :
    Nonempty (Step3Data θ) := by
  classical
  obtain ⟨s, ψ, hψu, hli, hdisj, hface⟩ := exists_unit_complement
    (Submodule.span ℚ (Set.range fun i : E => iota P (θ (Finsupp.single i 1))))
  have hunit : ∀ j : E ⊕ ULift.{u} (Fin s), IsAddUnit (thetaPlus θ ψ (Finsupp.single j 1)) ↔ ∃ k, j = Sum.inr k := by
    intro j
    rcases j with i | k
    · rw [thetaPlus_inl]
      exact ⟨fun h => absurd h (hnu i), fun ⟨k, hk⟩ => by cases hk⟩
    · rw [thetaPlus_inr]
      exact ⟨fun _ => ⟨k, rfl⟩, fun _ => hψu k⟩
  have hrU : (Set.range fun j : {j : E ⊕ ULift.{u} (Fin s) //
      IsAddUnit (thetaPlus θ ψ (Finsupp.single j 1))} => iota P (thetaPlus θ ψ (Finsupp.single j.1 1)))
      = Set.range fun k => iota P (ψ k) := by
    ext x
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      obtain ⟨k, rfl⟩ := (hunit j).1 hj
      exact ⟨k, by simp [thetaPlus_inr]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨Sum.inr k, (hunit _).2 ⟨k, rfl⟩⟩, by simp [thetaPlus_inr]⟩
  have hrN : (Set.range fun j : {j : E ⊕ ULift.{u} (Fin s) //
      ¬ IsAddUnit (thetaPlus θ ψ (Finsupp.single j 1))} => iota P (thetaPlus θ ψ (Finsupp.single j.1 1)))
      = Set.range fun i : E => iota P (θ (Finsupp.single i 1)) := by
    ext x
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      rcases j with i | k
      · exact ⟨i, by simp [thetaPlus_inl]⟩
      · exact absurd ((hunit _).2 ⟨k, rfl⟩) hj
    · rintro ⟨i, rfl⟩
      exact ⟨⟨Sum.inl i, fun h => hnu i (by simpa [thetaPlus_inl] using h)⟩, by simp [thetaPlus_inl]⟩
  have hdisjP : Disjoint (Submodule.span ℚ (Set.range fun k :
      {k : E ⊕ ULift.{u} (Fin s) // ¬ IsAddUnit (thetaPlus θ ψ (Finsupp.single k 1))} =>
        iota P (thetaPlus θ ψ (Finsupp.single k.1 1))))
      (Submodule.span ℚ (Set.range fun k : {k : E ⊕ ULift.{u} (Fin s) //
        IsAddUnit (thetaPlus θ ψ (Finsupp.single k 1))} =>
          iota P (thetaPlus θ ψ (Finsupp.single k.1 1)))) := by
    rw [hrN, hrU]; exact hdisj.symm
  have hmain := exists_injOn_add_image_eq_with_complement (thetaPlus θ ψ) hdisjP
  dsimp only at hmain
  obtain ⟨N, hN, S, hStor, hSnu, hinj, himg, A, hSA, hAW, hAθ⟩ := hmain
  have hΘJ : AddSubgroup.closure (Set.range fun j : {j : E ⊕ ULift.{u} (Fin s) //
      IsAddUnit (thetaPlus θ ψ (Finsupp.single j 1))} =>
        (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (thetaPlus θ ψ (Finsupp.single j.1 1))) =
      ΘΨ ψ := by
    show AddSubgroup.closure (Set.range fun j : {j : E ⊕ ULift.{u} (Fin s) //
      IsAddUnit (thetaPlus θ ψ (Finsupp.single j 1))} =>
        iota P (thetaPlus θ ψ (Finsupp.single j.1 1))) = _
    rw [hrU]; rfl
  rw [hΘJ] at hinj himg
  have himg' : (fun x : Vq P × Vq P => x.1 + x.2) ''
      ((S : Set (Vq P)) ×ˢ {t | N • t ∈ ΘΨ ψ}) = ((QN ψ N : AddSubmonoid (Vq P)) : Set (Vq P)) := by
    rw [himg]
    ext x
    constructor
    · rintro ⟨p, t, ht, rfl⟩
      exact AddSubmonoid.mem_sup.2 ⟨iota P p, ⟨p, rfl⟩, t, ht, rfl⟩
    · intro hx
      obtain ⟨y, ⟨p, rfl⟩, t, ht, rfl⟩ := AddSubmonoid.mem_sup.1 hx
      exact ⟨p, t, ht, rfl⟩
  have hbij : Set.BijOn (fun x : Vq P × Vq P ↦ x.1 + x.2)
      ((S : Set (Vq P)) ×ˢ ((Tlat ψ N : AddSubgroup (Vq P)) : Set (Vq P)))
      ((QN ψ N : AddSubmonoid (Vq P)) : Set (Vq P)) := by
    refine Set.BijOn.mk ?_ hinj ?_
    · rw [← himg']; exact Set.mapsTo_image _ _
    · exact himg'.ge
  obtain ⟨eT⟩ := exists_eT ψ hli N hN
  have hAW' : Disjoint A (Submodule.span ℚ (Set.range fun k => iota P (ψ k))) := by
    rw [hrU] at hAW; exact hAW
  have hAΘ : Submodule.span ℚ (Set.range fun i : E => iota P (θ (Finsupp.single i 1))) ≤ A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have := hAθ (Sum.inl i) (fun h => hnu i (by simpa [thetaPlus_inl] using h))
    simpa [thetaPlus_inl] using this
  refine ⟨{ s := s
            ψ := ψ
            N := N
            S := S
            isUnit_ψ := hψu
            N_pos := hN
            isToric := hStor
            θ_mem := ?_
            bij := hbij
            eT := eT
            face := ?_ }⟩
  · intro i
    have h := (hSnu (Sum.inl i) (fun h => hnu i (by simpa [thetaPlus_inl] using h))).fst
    rw [thetaPlus_inl] at h
    exact h
  · intro x hx p t ht hxe hp
    have hNq : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have htW : t ∈ Submodule.span ℚ (Set.range fun k => iota P (ψ k)) := by
      have h1 : N • t ∈ Submodule.span ℚ (Set.range fun k => iota P (ψ k)) := by
        have : N • t ∈ ΘΨ ψ := ht
        refine (AddSubgroup.closure_le (Submodule.span ℚ (Set.range fun k => iota P (ψ k))).toAddSubgroup).2
          (fun y hy => Submodule.subset_span hy) this
      have h2 := Submodule.smul_mem _ ((N : ℚ)⁻¹) h1
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hNq, one_smul] at h2
    obtain ⟨w, hw, l, hl, hwl⟩ := Submodule.mem_sup.1 (hface p hp)
    have hxA : x ∈ A := hSA x hx
    have hlA : l ∈ A := hAΘ hl
    have h2 : x - l ∈ Submodule.span ℚ (Set.range fun k => iota P (ψ k)) := by
      have : x - l = w + t := by rw [hxe, ← hwl]; abel
      rw [this]
      exact Submodule.add_mem _ hw htW
    have h3 : x - l = 0 := Submodule.disjoint_def.1 hAW' _ (A.sub_mem hxA hlA) h2
    have hxl : x = l := sub_eq_zero.1 h3
    rw [hxl] at *
    exact exists_nsmul_mem_closure_of_mem_span _ hl

end Step3Monoid

section AbsorbTorus

/-- `Spec k[S × ℤ^κ] → 𝔸^κ_{Spec k[S]}` is an open immersion. -/
private theorem exists_openImmersion_laurent {k : Type u} [Field k] {S' Q' κ : Type u} [AddCommMonoid S']
    [AddCommMonoid Q'] [Fintype κ] (e : S' × (κ → ℤ) ≃+ Q') :
    ∃ j₀ : Spec (.of (AddMonoidAlgebra k Q')) ⟶ 𝔸(κ; Spec (.of (AddMonoidAlgebra k S'))),
      IsOpenImmersion j₀ ∧
      j₀ ≫ (𝔸(κ; Spec (.of (AddMonoidAlgebra k S'))) ↘ Spec (.of (AddMonoidAlgebra k S'))) =
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
          (e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))))) := by
  classical
  let e' : (κ → ℤ) × S' ≃+ Q' := (AddEquiv.prodComm).trans e
  let Θ : AddMonoidAlgebra (AddMonoidAlgebra k S') (κ → ℤ) ≃+* AddMonoidAlgebra k Q' :=
    (AddMonoidAlgebra.curryRingEquiv (R := k) (M := κ → ℤ) (N := S')).symm.trans
      (AddMonoidAlgebra.domCongr k k e').toRingEquiv
  let ρ : MvPolynomial κ (AddMonoidAlgebra k S') →+* AddMonoidAlgebra k Q' :=
    Θ.toRingHom.comp (RootCover.laurentHom (AddMonoidAlgebra k S') κ).toRingHom
  letI : Algebra (MvPolynomial κ (AddMonoidAlgebra k S')) (AddMonoidAlgebra k Q') := ρ.toAlgebra
  haveI : IsLocalization.Away (RootCover.laurentP (AddMonoidAlgebra k S') κ)
      (AddMonoidAlgebra k Q') := by
    letI := (RootCover.laurentHom (AddMonoidAlgebra k S') κ).toRingHom.toAlgebra
    have h := RootCover.laurent_isLocalization (AddMonoidAlgebra k S') κ
    exact IsLocalization.isLocalization_of_algEquiv
      (Submonoid.powers (RootCover.laurentP (AddMonoidAlgebra k S') κ))
      (AlgEquiv.ofRingEquiv (f := Θ) (fun x => rfl))
  have hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom ρ)) :=
    IsOpenImmersion.of_isLocalization (RootCover.laurentP (AddMonoidAlgebra k S') κ)
  refine ⟨Spec.map (CommRingCat.ofHom ρ) ≫
    (AffineSpace.SpecIso κ (CommRingCat.of (AddMonoidAlgebra k S'))).inv, ?_, ?_⟩
  · haveI := hopen
    infer_instance
  · rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    congr 1
    have hC : ∀ r : AddMonoidAlgebra k S',
        (MvPolynomial.C r : MvPolynomial κ (AddMonoidAlgebra k S')) =
          AddMonoidAlgebra.single 0 r := fun r => rfl
    refine CommRingCat.hom_ext (AddMonoidAlgebra.ringHom_ext (fun c => ?_) (fun s => ?_))
    · simp [ρ, Θ, e', RootCover.laurentHom, hC, AddMonoidAlgebra.mapDomain_single]
    · simp [ρ, Θ, e', RootCover.laurentHom, hC, AddMonoidAlgebra.mapDomain_single]

/-- Nested relative affine spaces are a relative affine space on the sum of the index sets. -/
private theorem exists_affineSpace_equiv_iso (X : Scheme.{u}) {ι₁ ι₂ : Type u} (e : ι₁ ≃ ι₂) :
    ∃ g : 𝔸(ι₁; X) ⟶ 𝔸(ι₂; X), IsIso g ∧ g ≫ (𝔸(ι₂; X) ↘ X) = (𝔸(ι₁; X) ↘ X) := by
  let g : 𝔸(ι₁; X) ⟶ 𝔸(ι₂; X) := AffineSpace.homOfVector (𝔸(ι₁; X) ↘ X)
    (fun j => AffineSpace.coord X (e.symm j))
  let g' : 𝔸(ι₂; X) ⟶ 𝔸(ι₁; X) := AffineSpace.homOfVector (𝔸(ι₂; X) ↘ X)
    (fun i => AffineSpace.coord X (e i))
  have hgg' : g ≫ g' = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.homOfVector_over, AffineSpace.homOfVector_over,
        Category.id_comp]
    · intro i
      show g.appTop (g'.appTop _) = _
      simp [g, g', AffineSpace.homOfVector_appTop_coord]
  have hg'g : g' ≫ g = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.homOfVector_over, AffineSpace.homOfVector_over,
        Category.id_comp]
    · intro j
      show g'.appTop (g.appTop _) = _
      simp [g, g', AffineSpace.homOfVector_appTop_coord]
  exact ⟨g, ⟨⟨g', hgg', hg'g⟩⟩, AffineSpace.homOfVector_over _ _⟩

private theorem exists_affineSpace_sum_iso (X : Scheme.{u}) (ι κ : Type u) :
    ∃ g : 𝔸(κ; 𝔸(ι; X)) ⟶ 𝔸(ι ⊕ κ; X), IsIso g ∧
      g ≫ (𝔸(ι ⊕ κ; X) ↘ X) = (𝔸(κ; 𝔸(ι; X)) ↘ 𝔸(ι; X)) ≫ (𝔸(ι; X) ↘ X) := by
  let π₁ : 𝔸(κ; 𝔸(ι; X)) ⟶ X := (𝔸(κ; 𝔸(ι; X)) ↘ 𝔸(ι; X)) ≫ (𝔸(ι; X) ↘ X)
  let g : 𝔸(κ; 𝔸(ι; X)) ⟶ 𝔸(ι ⊕ κ; X) := AffineSpace.homOfVector π₁
    (Sum.elim (fun i => (𝔸(κ; 𝔸(ι; X)) ↘ 𝔸(ι; X)).appTop (AffineSpace.coord X i))
      (fun j => AffineSpace.coord (𝔸(ι; X)) j))
  let g₀ : 𝔸(ι ⊕ κ; X) ⟶ 𝔸(ι; X) := AffineSpace.homOfVector (𝔸(ι ⊕ κ; X) ↘ X)
    (fun i => AffineSpace.coord X (Sum.inl i))
  let g' : 𝔸(ι ⊕ κ; X) ⟶ 𝔸(κ; 𝔸(ι; X)) := AffineSpace.homOfVector g₀
    (fun j => AffineSpace.coord X (Sum.inr j))
  have hg₀ : g ≫ g₀ = (𝔸(κ; 𝔸(ι; X)) ↘ 𝔸(ι; X)) := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.homOfVector_over]
      exact AffineSpace.homOfVector_over _ _
    · intro i
      rw [AffineSpace.comp_homOfVector]
      simp [g₀, g, AffineSpace.homOfVector_appTop_coord]
  have hgg' : g ≫ g' = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.homOfVector_over, hg₀, Category.id_comp]
    · intro j
      rw [AffineSpace.comp_homOfVector]
      simp [g', g, AffineSpace.homOfVector_appTop_coord]
  have hg'g : g' ≫ g = 𝟙 _ := by
    apply AffineSpace.hom_ext
    · rw [Category.assoc, AffineSpace.homOfVector_over, Category.id_comp]
      show g' ≫ ((𝔸(κ; 𝔸(ι; X)) ↘ 𝔸(ι; X)) ≫ (𝔸(ι; X) ↘ X)) = _
      rw [← Category.assoc, AffineSpace.homOfVector_over, AffineSpace.homOfVector_over]
    · intro c
      rcases c with i | j
      · have e1 : g'.appTop ((𝔸(κ; 𝔸(ι; X)) ↘ 𝔸(ι; X)).appTop (AffineSpace.coord X i)) =
            (g' ≫ (𝔸(κ; 𝔸(ι; X)) ↘ 𝔸(ι; X))).appTop (AffineSpace.coord X i) := rfl
        show g'.appTop (g.appTop _) = _
        simp only [g, AffineSpace.homOfVector_appTop_coord, Sum.elim_inl]
        rw [e1, AffineSpace.homOfVector_over]
        simp [g₀, AffineSpace.homOfVector_appTop_coord]
      · show g'.appTop (g.appTop _) = _
        simp only [g, AffineSpace.homOfVector_appTop_coord, Sum.elim_inr]
        simp [g', AffineSpace.homOfVector_appTop_coord]
  refine ⟨g, ⟨⟨g', hgg', hg'g⟩⟩, AffineSpace.homOfVector_over _ _⟩

end AbsorbTorus

section AbsorbTorus2

/-- Changing the monoid of a model is a base change (for an arbitrary morphism `a`). -/
private theorem exists_isPullback_model_map {k : Type u} [Field k] {E Q Q' : Type u} [AddCommMonoid Q]
    [AddCommMonoid Q'] {X : Scheme.{u}} (a : X ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))))
    (θ : (E →₀ ℕ) →+ Q) (g : Q →+ Q') (ι : Type u) :
    ∃ α : MdlE k a (g.comp θ) ι ⟶ MdlE k a θ ι,
      α ≫ modFstE k a θ ι = modFstE k a (g.comp θ) ι ∧
      α ≫ modSndE k a θ ι = modSndE k a (g.comp θ) ι ≫
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g)) ∧
      IsPullback α (modSndE k a (g.comp θ) ι) (modSndE k a θ ι)
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g))) := by
  have hc : thetaSpec k (g.comp θ) = Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k g)) ≫ thetaSpec k θ := by
    show Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k (g.comp θ))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AddMonoidAlgebra.mapDomainRingHom_comp]
  let β : pullback a (thetaSpec k (g.comp θ)) ⟶ pullback a (thetaSpec k θ) :=
    pullback.map a (thetaSpec k (g.comp θ)) a (thetaSpec k θ) (𝟙 _)
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g))) (𝟙 _) (by simp)
      (by simp [hc])
  have hβ1 : β ≫ pullback.fst a (thetaSpec k θ) = pullback.fst a (thetaSpec k (g.comp θ)) := by
    simp [β]
  have hβ2 : β ≫ pullback.snd a (thetaSpec k θ) = pullback.snd a (thetaSpec k (g.comp θ)) ≫
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g)) := by
    simp [β]
  have hsq : IsPullback β (pullback.snd a (thetaSpec k (g.comp θ))) (pullback.snd a (thetaSpec k θ))
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k g))) := by
    refine IsPullback.of_right (h₁₂ := pullback.fst a (thetaSpec k θ)) (v₁₃ := a)
      (h₂₂ := thetaSpec k θ) ?_ hβ2.symm.symm (IsPullback.of_hasPullback a (thetaSpec k θ))
    rw [hβ1, ← hc]
    exact IsPullback.of_hasPullback a (thetaSpec k (g.comp θ))
  have hA := AffineSpace.isPullback_map (n := ι) β
  refine ⟨AffineSpace.map ι β, ?_, ?_, hA.paste_vert hsq⟩
  · simp only [modFstE]
    rw [← Category.assoc, AffineSpace.map_over, Category.assoc, hβ1]
  · simp only [modSndE]
    rw [← Category.assoc, AffineSpace.map_over, Category.assoc, hβ2, Category.assoc]

/-- **Absorbing a torus factor into affine coordinates.** -/
private theorem exists_absorb_torus {k : Type u} [Field k] {E S' Q' κ : Type u} [AddCommMonoid S']
    [AddCommMonoid Q'] [Fintype κ] {X : Scheme.{u}}
    (a : X ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ)))) (θ : (E →₀ ℕ) →+ S')
    (e : S' × (κ → ℤ) ≃+ Q') (ι : Type u) :
    ∃ Φ : MdlE k a ((e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))).comp θ) ι ⟶
        MdlE k a θ (ι ⊕ κ),
      IsOpenImmersion Φ ∧
      Φ ≫ modFstE k a θ (ι ⊕ κ) =
        modFstE k a ((e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))).comp θ) ι ∧
      Φ ≫ modSndE k a θ (ι ⊕ κ) =
        modSndE k a ((e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))).comp θ) ι ≫
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
            (e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))))) := by
  obtain ⟨j₀, hj₀, hj₀over⟩ := exists_openImmersion_laurent (k := k) e
  obtain ⟨α₂, hα₂fst, hα₂snd, hα₂pb⟩ := exists_isPullback_model_map a θ
    (e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))) ι
  obtain ⟨g, hgiso, hgover⟩ := exists_affineSpace_sum_iso (pullback a (thetaSpec k θ)) ι κ
  haveI := hgiso
  haveI := hj₀
  have hPB := AffineSpace.isPullback_map (n := κ) (modSndE k a θ ι)
  have hw : (modSndE k a ((e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))).comp θ) ι ≫ j₀) ≫
      (𝔸(κ; Spec (.of (AddMonoidAlgebra k S'))) ↘ Spec (.of (AddMonoidAlgebra k S'))) =
      α₂ ≫ modSndE k a θ ι := by
    rw [Category.assoc, hj₀over, hα₂snd]
  let Φ' := hPB.lift (modSndE k a ((e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))).comp θ) ι ≫
    j₀) α₂ hw
  have hΦ'1 : Φ' ≫ AffineSpace.map κ (modSndE k a θ ι) =
      modSndE k a ((e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))).comp θ) ι ≫ j₀ :=
    hPB.lift_fst _ _ _
  have hΦ'2 : Φ' ≫ (𝔸(κ; MdlE k a θ ι) ↘ MdlE k a θ ι) = α₂ := hPB.lift_snd _ _ _
  have hbig : IsPullback (Φ' ≫ (𝔸(κ; MdlE k a θ ι) ↘ MdlE k a θ ι))
      (modSndE k a ((e.toAddMonoidHom.comp (AddMonoidHom.inl S' (κ → ℤ))).comp θ) ι)
      (modSndE k a θ ι) (j₀ ≫ (𝔸(κ; Spec (.of (AddMonoidAlgebra k S'))) ↘
        Spec (.of (AddMonoidAlgebra k S')))) := by
    rw [hΦ'2, hj₀over]; exact hα₂pb
  have hsq : IsPullback Φ' (modSndE k a ((e.toAddMonoidHom.comp
      (AddMonoidHom.inl S' (κ → ℤ))).comp θ) ι) (AffineSpace.map κ (modSndE k a θ ι)) j₀ :=
    IsPullback.of_right hbig hΦ'1 hPB.flip
  haveI : IsOpenImmersion Φ' := MorphismProperty.of_isPullback hsq.flip hj₀
  refine ⟨Φ' ≫ g, inferInstance, ?_, ?_⟩
  · simp only [modFstE]
    rw [Category.assoc, ← Category.assoc g, hgover, ← Category.assoc, ← Category.assoc Φ',
      hΦ'2]
    exact (Category.assoc _ _ _).trans hα₂fst
  · simp only [modSndE]
    rw [Category.assoc, ← Category.assoc g, hgover, ← Category.assoc, ← Category.assoc Φ',
      hΦ'2]
    exact (Category.assoc _ _ _).trans hα₂snd

end AbsorbTorus2

section DropUnits

variable [IsAlgClosed k] [CharZero k] {f : S ⟶ B} {DS : S.IdealSheafData} {p : Spec (.of k) ⟶ S}
  {D : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))}

private theorem IsBaseChart.restrict_vanishing' {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {D : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ} {u : Fin r → Γ(B, V)}
    (hV : IsBaseChart sB D b V u) {V' : B.Opens}
    (hV' : V' = V ⊓ ⨅ (j : Fin r) (_ : b ∈ B.basicOpen (u j)), B.basicOpen (u j))
    (hle : V' ≤ V) {r' : ℕ} (e : Fin r' ≃ {i : Fin r // b ∉ B.basicOpen (u i)}) :
    IsBaseChart sB D b V' (fun i ↦ B.presheaf.map (homOfLE hle).op (u (e i).1)) := by
  subst hV'
  exact hV.restrict_vanishing e

set_option maxHeartbeats 2000000 in
private theorem dropUnits_assemble (c : PCF f DS p D)
    (hF : ∀ q ∈ faceOfPoint k c.Q c.pt, IsAddUnit q) (V' : B.Opens)
    (hV' : V' = D.V ⊓ ⨅ (j : ULift.{u} (Fin D.r))
      (_ : IsAddUnit (c.θ (Finsupp.single j 1))), B.basicOpen (D.u j.down))
    (hle : V' ≤ D.V) {P' : Type u} [AddCommMonoid P'] [IsToricAddMonoid P']
    (θ' : ({i : ULift.{u} (Fin D.r) // ¬IsAddUnit (c.θ (Finsupp.single i 1))} →₀ ℕ) →+ P')
    (hinj' : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P')).comp θ')))
    {Mt : Scheme.{u}} (α : Mt ⟶ Mdl k (uMap sB D.V D.u) c.θ c.m) [Etale α]
    (β : Mt ⟶ MdlE k (uMapE sB V' (fun i : {i : ULift.{u} (Fin D.r) //
      ¬IsAddUnit (c.θ (Finsupp.single i 1))} => B.presheaf.map (homOfLE hle).op (D.u i.1.down)))
      θ' (ULift.{u} (Fin c.m))) [Etale β]
    (hVab : α ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι =
      β ≫ modFstE k (uMapE sB V' (fun i : {i : ULift.{u} (Fin D.r) //
      ¬IsAddUnit (c.θ (Finsupp.single i 1))} => B.presheaf.map (homOfLE hle).op (D.u i.1.down)))
      θ' (ULift.{u} (Fin c.m)) ≫ V'.ι)
    (hbd : ((monoidToricBoundary k c.Q).comap (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap α =
      ((monoidToricBoundary k P').comap (modSndE k (uMapE sB V' (fun i : {i : ULift.{u} (Fin D.r) //
      ¬IsAddUnit (c.θ (Finsupp.single i 1))} => B.presheaf.map (homOfLE hle).op (D.u i.1.down)))
      θ' (ULift.{u} (Fin c.m)))).comap β)
    (y : Spec (.of k) ⟶ Mt) (hy : y ≫ α = c.x ≫ c.ψ) :
    ∃ (D' : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))) (c' : PCF f DS p D'),
      ∀ i : Fin D'.r, f.base (p (IsLocalRing.closedPoint k)) ∉ B.basicOpen (D'.u i) := by
  classical
  have hJ : ∀ i : Fin D.r, IsAddUnit (c.θ (Finsupp.single ⟨i⟩ 1)) ↔
      f.base (p (IsLocalRing.closedPoint k)) ∈ B.basicOpen (D.u i) :=
    fun i => ⟨fun h => (c.mem_face_iff i).1 (c.mem_face_of_isAddUnit h),
      fun h => hF _ ((c.mem_face_iff i).2 h)⟩
  let Iset := {i : Fin D.r // f.base (p (IsLocalRing.closedPoint k)) ∉ B.basicOpen (D.u i)}
  let r' := Nat.card Iset
  let e0 : Fin r' ≃ Iset := (Finite.equivFin Iset).symm
  have hVV : V' = D.V ⊓ ⨅ (j : Fin D.r) (_ : f.base (p (IsLocalRing.closedPoint k)) ∈
      B.basicOpen (D.u j)), B.basicOpen (D.u j) := by
    apply SetLike.ext
    intro x
    rw [hV']
    refine (DropUnitsRootChart.mem_V' D.V (fun j : ULift.{u} (Fin D.r) => D.u j.down)
      {j | IsAddUnit (c.θ (Finsupp.single j 1))} x).trans ?_
    refine Iff.trans ?_ (mem_Vb_iff D.V D.u (f.base (p (IsLocalRing.closedPoint k))) x).symm
    refine and_congr Iff.rfl ⟨fun h j hj => h ⟨j⟩ ((hJ j).2 hj), fun h j hj => h j.down ((hJ j.down).1 hj)⟩
  have hV'aff : IsAffineOpen V' := by
    rw [hV']
    exact isAffineOpen_inf_iInf D.hV (fun i : ULift.{u} (Fin D.r) => D.u i.down)
      (fun j => IsAddUnit (c.θ (Finsupp.single j 1)))
  let D' : BD sB DB (f.base (p (IsLocalRing.closedPoint k))) :=
    ⟨V', hV'aff, r', fun i => B.presheaf.map (homOfLE hle).op (D.u (e0 i).1),
      IsBaseChart.restrict_vanishing' D.base hVV hle e0⟩
  let eE : ULift.{u} (Fin r') ≃ {i : ULift.{u} (Fin D.r) // ¬IsAddUnit (c.θ (Finsupp.single i 1))} :=
    { toFun := fun i => ⟨⟨(e0 i.down).1⟩, fun h => (e0 i.down).2 ((hJ _).1 h)⟩
      invFun := fun x => ⟨e0.symm ⟨x.1.down, fun h => x.2 ((hJ _).2 h)⟩⟩
      left_inv := fun i => by simp
      right_inv := fun x => by simp }
  obtain ⟨Φ, hΦiso, hΦ1, hΦ2⟩ := exists_reindex_model sB V' eE (fun i : {i : ULift.{u} (Fin D.r) //
      ¬IsAddUnit (c.θ (Finsupp.single i 1))} => B.presheaf.map (homOfLE hle).op (D.u i.1.down))
    θ' (ULift.{u} (Fin c.m))
  haveI := hΦiso
  let θ'' : (ULift.{u} (Fin D'.r) →₀ ℕ) →+ P' := θ'.comp (Finsupp.domCongr (M := ℕ) eE).toAddMonoidHom
  have hVab' : α ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι =
      (β ≫ Φ) ≫ modFst k (uMap sB D'.V D'.u) θ'' c.m ≫ D'.V.ι := by
    refine hVab.trans ?_
    have key := congrArg (fun g => β ≫ g ≫ V'.ι) hΦ1
    simp only [Category.assoc] at key ⊢
    exact key.symm
  have hbd' : ((monoidToricBoundary k c.Q).comap (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap α =
      ((monoidToricBoundary k P').comap (modSnd k (uMap sB D'.V D'.u) θ'' c.m)).comap (β ≫ Φ) := by
    refine hbd.trans ?_
    rw [← hΦ2, Scheme.IdealSheafData.comap_comp (monoidToricBoundary k P') Φ,
      ← Scheme.IdealSheafData.comap_comp _ β Φ]
  haveI : Etale (β ≫ Φ) := inferInstance
  obtain ⟨U', φ', hφ', ψ', hψ', x', hpr, hcomap, hxφ, hxψ⟩ :=
    exists_transfer (D' := D') c θ'' c.m α (β ≫ Φ) hVab' hbd' y hy
  let c' : PCF f DS p D' :=
    { Q := P'
      mon := inferInstance
      tor := inferInstance
      θ := θ''
      inj := lift_comp_equiv_injective (Finsupp.domCongr (M := ℕ) eE) θ' hinj'
      m := c.m
      U := U'
      φ := φ'
      etale_φ := hφ'
      ψ := ψ'
      etale_ψ := hψ'
      pr_comp := hpr
      comap_eq := hcomap
      x := x'
      hx := hxφ }
  refine ⟨D', c', fun i hmem => ?_⟩
  have h5 : f.base (p (IsLocalRing.closedPoint k)) ∈
      B.basicOpen (B.presheaf.map (homOfLE hle).op (D.u (e0 i).1)) := hmem
  rw [Scheme.basicOpen_res] at h5
  exact (e0 i).2 (TopologicalSpace.Opens.mem_inf.1 h5).2

set_option maxHeartbeats 1000000 in
private theorem exists_dropUnits (hp : p ≫ f ≫ sB = 𝟙 (Spec (.of k))) (c : PCF f DS p D)
    (hF : ∀ q ∈ faceOfPoint k c.Q c.pt, IsAddUnit q) :
    ∃ (D' : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))) (c' : PCF f DS p D'),
      ∀ i : Fin D'.r, f.base (p (IsLocalRing.closedPoint k)) ∉ B.basicOpen (D'.u i) := by
  classical
  have hχ : (0 : c.Q →+ PUnit.{u + 1}).comp c.θ = 0 :=
    AddMonoidHom.ext fun _ => Subsingleton.elim _ _
  obtain ⟨inst, h1, h2, h3⟩ := exists_modObj_toroidalModel_through sB D.hV
    (fun i : ULift.{u} (Fin D.r) => D.u i.down) c.θ (ULift.{u} (Fin c.m))
    (0 : c.Q →+ PUnit.{u + 1}) hχ
  letI := inst
  have key := IsBaseChart.exists_etale_roof_toroidalModel_of_isAddUnit (N := PUnit.{u + 1})
    D.base D.hV c.Q c.θ c.inj (0 : c.Q →+ PUnit.{u + 1}) hχ c.m h1 h2 h3
  have e1 : c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uMap sB D.V D.u) (thetaSpec k c.θ)) ↘
      pullback (uMap sB D.V D.u) (thetaSpec k c.θ)) ≫
        pullback.fst (uMap sB D.V D.u) (thetaSpec k c.θ) ≫ D.V.ι = c.φ ≫ f := by
    have := c.pr_comp
    simp only [modFst, Category.assoc] at this
    exact this
  have hw0 : (c.x ≫ c.ψ) ≫ ((𝔸(ULift.{u} (Fin c.m); pullback (uMap sB D.V D.u)
      (thetaSpec k c.θ)) ↘ pullback (uMap sB D.V D.u) (thetaSpec k c.θ)) ≫
        pullback.fst (uMap sB D.V D.u) (thetaSpec k c.θ) ≫ D.V.ι) ≫ sB = 𝟙 _ := by
    calc (c.x ≫ c.ψ) ≫ ((𝔸(ULift.{u} (Fin c.m); pullback (uMap sB D.V D.u)
      (thetaSpec k c.θ)) ↘ pullback (uMap sB D.V D.u) (thetaSpec k c.θ)) ≫
        pullback.fst (uMap sB D.V D.u) (thetaSpec k c.θ) ≫ D.V.ι) ≫ sB
        = c.x ≫ (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback (uMap sB D.V D.u)
      (thetaSpec k c.θ)) ↘ pullback (uMap sB D.V D.u) (thetaSpec k c.θ)) ≫
        pullback.fst (uMap sB D.V D.u) (thetaSpec k c.θ) ≫ D.V.ι) ≫ sB := by
          simp only [Category.assoc]
      _ = c.x ≫ (c.φ ≫ f) ≫ sB := by rw [e1]
      _ = (c.x ≫ c.φ) ≫ f ≫ sB := by simp only [Category.assoc]
      _ = p ≫ f ≫ sB := by rw [c.hx]
      _ = 𝟙 _ := hp
  have hfix := fun (y) => (toroidalModel_isFixed_iff sB D.V
    (fun i : ULift.{u} (Fin D.r) => D.u i.down) c.Q c.θ (0 : c.Q →+ PUnit.{u + 1})
    (ULift.{u} (Fin c.m)) h1 h2 h3 y).2 (fun q _ => Subsingleton.elim _ _)
  obtain ⟨P', mon', htor, θ', hinj', hnu', χ', hχ', hM⟩ :=
    key (Over.homMk (c.x ≫ c.ψ) hw0) (hfix _)
  obtain ⟨instM, -, -, -, Mt, instMt, yt, α, β, -, hαe, -, hβe, -, hyt, hVab, hbd⟩ := hM
  haveI := hαe
  haveI := hβe
  have hy' : yt.left ≫ α.left = c.x ≫ c.ψ := congrArg (fun g => g.left) hyt
  exact dropUnits_assemble c hF _ rfl inf_le_left θ' hinj' α.left β.left
    (by simpa only [modFst, modFstE, Category.assoc] using hVab)
    (by simpa only [modSnd, modSndE, Category.assoc] using hbd) yt.left hy'

end DropUnits

section Step3Assembly

open scoped TensorProduct

private theorem exists_thetaS {P : Type u} [AddCommMonoid P] {E : Type u} (θ : (E →₀ ℕ) →+ P)
    (S : AddSubmonoid (Vq P)) (hS : ∀ i, iota P (θ (Finsupp.single i 1)) ∈ S) :
    ∃ θS : (E →₀ ℕ) →+ S, (∀ a, (θS a : Vq P) = iota P (θ a)) ∧
      ∀ i, θS (Finsupp.single i 1) = ⟨iota P (θ (Finsupp.single i 1)), hS i⟩ := by
  have hgen : ∀ i, (Finsupp.liftAddHom fun i => multiplesHom S ⟨_, hS i⟩ :
      (E →₀ ℕ) →+ S) (Finsupp.single i 1) = ⟨iota P (θ (Finsupp.single i 1)), hS i⟩ := by
    intro i
    simp
  refine ⟨Finsupp.liftAddHom fun i => multiplesHom S ⟨_, hS i⟩, fun a => ?_, hgen⟩
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, AddSubmonoid.coe_add, ha, hb, map_add, map_add]
  | single i n =>
    have h1 : (Finsupp.single i n : E →₀ ℕ) = n • Finsupp.single i 1 :=
      (Finsupp.smul_single_one i n).symm
    rw [h1, map_nsmul, map_nsmul, hgen i]
    simp

private theorem gp_inj_of_mem {P : Type u} [AddCommMonoid P] [IsToricAddMonoid P] {E : Type u}
    (θ : (E →₀ ℕ) →+ P)
    (hθ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ)))
    (S : AddSubmonoid (Vq P)) (θS : (E →₀ ℕ) →+ S) (h : ∀ a, (θS a : Vq P) = iota P (θ a)) :
    Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := S)).comp θS)) := by
  have h1 : (Algebra.GrothendieckAddGroup.lift S.subtype).comp
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := S)).comp θS)) =
      (jhom P).comp (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ)) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    rw [Algebra.GrothendieckAddGroup.lift_symm_apply, Algebra.GrothendieckAddGroup.lift_symm_apply]
    refine AddMonoidHom.ext fun a => ?_
    show Algebra.GrothendieckAddGroup.lift S.subtype (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := S)).comp θS) (Algebra.GrothendieckAddGroup.of a)) =
      jhom P (Algebra.GrothendieckAddGroup.lift
        ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ) (Algebra.GrothendieckAddGroup.of a))
    rw [lift_of_apply _ a, lift_of_apply _ a]
    show Algebra.GrothendieckAddGroup.lift S.subtype
      (Algebra.GrothendieckAddGroup.of (θS a)) = jhom P (Algebra.GrothendieckAddGroup.of (θ a))
    rw [lift_of_apply S.subtype (θS a)]
    exact h a
  have h2 : Function.Injective ((Algebra.GrothendieckAddGroup.lift S.subtype) ∘
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := S)).comp θS))) := by
    rw [← AddMonoidHom.coe_comp, h1, AddMonoidHom.coe_comp]
    exact (jhom_injective P).comp hθ
  exact Function.Injective.of_comp h2

/-- The inclusion `P ⊆ P + (1/N)Θ_Ψ`. -/
private noncomputable def jQ {P : Type u} [AddCommMonoid P] {κ : Type u} (ψ : κ → P) (N : ℕ) :
    P →+ ↥(QN ψ N) :=
  (iota P).codRestrict (QN ψ N) fun p' => AddSubmonoid.mem_sup_left ⟨p', rfl⟩

private theorem exists_unit_decomp {P : Type u} [AddCommMonoid P] {κ : Type u} (ψ : κ → P) (N : ℕ)
    (S : AddSubmonoid (Vq P)) (hSQ : S ≤ QN ψ N) (k : Type u) [Field k]
    (b : PrimeSpectrum (AddMonoidAlgebra k ↥(QN ψ N))) (q : ↥S)
    (hq : AddMonoidAlgebra.of' k ↥S q ∉ (PrimeSpectrum.comap
      (AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hSQ)) b).asIdeal) :
    ∃ (p' : P) (t : Vq P), t ∈ Tlat ψ N ∧ (q : Vq P) = iota P p' + t ∧
      AddMonoidAlgebra.of' k P p' ∉ (PrimeSpectrum.comap
        (AddMonoidAlgebra.mapDomainRingHom k (jQ ψ N)) b).asIdeal := by
  obtain ⟨y, ⟨p', rfl⟩, t, ht, hqe⟩ := AddSubmonoid.mem_sup.1 (hSQ q.2)
  have hq' : AddSubmonoid.inclusion hSQ q = jQ ψ N p' + ⟨t, AddSubmonoid.mem_sup_right ht⟩ :=
    Subtype.ext hqe.symm
  refine ⟨p', t, ht, hqe.symm, fun hmem => hq ?_⟩
  show AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hSQ)
    (AddMonoidAlgebra.of' k ↥S q) ∈ b.asIdeal
  have h1 : AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hSQ)
      (AddMonoidAlgebra.of' k ↥S q) = AddMonoidAlgebra.of' k ↥(QN ψ N)
        (AddSubmonoid.inclusion hSQ q) := by
    simp [AddMonoidAlgebra.of'_apply]
  rw [h1, hq']
  have h2 : AddMonoidAlgebra.of' k ↥(QN ψ N) (jQ ψ N p' + ⟨t, AddSubmonoid.mem_sup_right ht⟩) =
      AddMonoidAlgebra.of' k ↥(QN ψ N) (jQ ψ N p') *
        AddMonoidAlgebra.of' k ↥(QN ψ N) ⟨t, AddSubmonoid.mem_sup_right ht⟩ := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  rw [h2]
  refine Ideal.mul_mem_right _ _ ?_
  have h3 : AddMonoidAlgebra.mapDomainRingHom k (jQ ψ N) (AddMonoidAlgebra.of' k P p') =
      AddMonoidAlgebra.of' k ↥(QN ψ N) (jQ ψ N p') := by
    simp [AddMonoidAlgebra.of'_apply]
  rw [← h3]
  exact hmem

private theorem exists_z_of_nsmul_mem {P : Type u} [AddCommMonoid P] {E : Type u} [Fintype E]
    (θ : (E →₀ ℕ) →+ P) (S : AddSubmonoid (Vq P)) (θS : (E →₀ ℕ) →+ S)
    (hθS : ∀ a, (θS a : Vq P) = iota P (θ a)) (q : ↥S) (n : ℕ)
    (h : n • (q : Vq P) ∈ AddSubgroup.closure (Set.range fun i : E => iota P (θ (Finsupp.single i 1)))) :
    ∃ z : Algebra.GrothendieckAddGroup (E →₀ ℕ), Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := S)).comp θS) z =
        n • Algebra.GrothendieckAddGroup.of q := by
  classical
  have h' : n • (q : Vq P) ∈ Submodule.span ℤ
      (Set.range fun i : E => iota P (θ (Finsupp.single i 1))) := by
    rw [← Submodule.span_int_eq_addSubgroupClosure] at h
    exact h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 h'
  refine ⟨∑ i, c i • Algebra.GrothendieckAddGroup.of (Finsupp.single i (1 : ℕ)), ?_⟩
  apply lift_injective S.subtype Subtype.val_injective
  simp only [map_sum, map_zsmul, map_nsmul]
  have h1 : ∀ i : E, Algebra.GrothendieckAddGroup.lift S.subtype (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := S)).comp θS)
        (Algebra.GrothendieckAddGroup.of (Finsupp.single i (1 : ℕ)))) =
      iota P (θ (Finsupp.single i 1)) := by
    intro i
    rw [lift_of_apply _ (Finsupp.single i (1 : ℕ))]
    show Algebra.GrothendieckAddGroup.lift S.subtype
      (Algebra.GrothendieckAddGroup.of (θS (Finsupp.single i 1))) = _
    rw [lift_of_apply S.subtype]
    exact hθS _
  rw [lift_of_apply S.subtype q]
  simp only [h1]
  exact hc

private theorem ΘΨ_unit {P : Type u} [AddCommMonoid P] {κ : Type u} (ψ : κ → P)
    (hψ : ∀ k, IsAddUnit (ψ k)) : ∀ x ∈ ΘΨ ψ, ∃ w : AddUnits P,
      (1 : ℚ) ⊗ₜ[ℤ] Algebra.GrothendieckAddGroup.of (w : P) = x := by
  intro x hx
  refine exists_unit_of_mem_closure_units (AddSubgroup.closure_mono ?_ hx)
  rintro _ ⟨k, rfl⟩
  obtain ⟨u, hu⟩ := hψ k
  exact ⟨u, by show iota P (u : P) = iota P (ψ k); rw [hu]⟩

private theorem surjective_spec_jQ {P : Type u} [AddCommMonoid P] [IsToricAddMonoid P] {κ : Type u}
    (ψ : κ → P) (hψ : ∀ k, IsAddUnit (ψ k)) (N : ℕ) (hN : 0 < N) (k : Type u) [Field k] :
    Function.Surjective (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (jQ ψ N)))).base := by
  classical
  have hjinj : Function.Injective (jQ ψ N) := fun a b h =>
    iota_injective P (congrArg Subtype.val h)
  have hinj : Function.Injective (AddMonoidAlgebra.mapDomainRingHom k (jQ ψ N)) :=
    AddMonoidAlgebra.mapDomain_injective hjinj
  have hint : (AddMonoidAlgebra.mapDomainRingHom k (jQ ψ N)).IsIntegral := by
    letI := (AddMonoidAlgebra.mapDomainRingHom k (jQ ψ N)).toAlgebra
    intro z
    show IsIntegral (AddMonoidAlgebra k P) z
    have halg : ∀ x : AddMonoidAlgebra k P, algebraMap (AddMonoidAlgebra k P)
        (AddMonoidAlgebra k ↥(QN ψ N)) x = AddMonoidAlgebra.mapDomain (jQ ψ N) x := fun x => rfl
    have h2 : ∀ c : k, IsIntegral (AddMonoidAlgebra k P)
        (AddMonoidAlgebra.single (0 : ↥(QN ψ N)) c) := by
      intro c
      have : AddMonoidAlgebra.single (0 : ↥(QN ψ N)) c = algebraMap (AddMonoidAlgebra k P)
          (AddMonoidAlgebra k ↥(QN ψ N)) (AddMonoidAlgebra.single 0 c) := by
        rw [halg, AddMonoidAlgebra.mapDomain_single, map_zero]
      rw [this]; exact isIntegral_algebraMap
    have hone : ∀ q : ↥(QN ψ N), IsIntegral (AddMonoidAlgebra k P)
        (AddMonoidAlgebra.single q (1 : k)) := by
      intro q
      obtain ⟨y, ⟨p', rfl⟩, t, ht, hq⟩ := AddSubmonoid.mem_sup.1 q.2
      have hq' : q = jQ ψ N p' + ⟨t, AddSubmonoid.mem_sup_right ht⟩ := Subtype.ext hq.symm
      obtain ⟨w, hw⟩ := ΘΨ_unit ψ hψ (N • t) ht
      have hNt : N • (⟨t, AddSubmonoid.mem_sup_right ht⟩ : ↥(QN ψ N)) = jQ ψ N (w : P) :=
        Subtype.ext (by
          show N • t = iota P (w : P)
          exact hw.symm)
      have hsingle : (AddMonoidAlgebra.single q (1 : k) : AddMonoidAlgebra k ↥(QN ψ N)) =
          AddMonoidAlgebra.single (jQ ψ N p') 1 *
            AddMonoidAlgebra.single (⟨t, AddSubmonoid.mem_sup_right ht⟩ : ↥(QN ψ N)) 1 := by
        rw [AddMonoidAlgebra.single_mul_single, hq', mul_one]
      rw [hsingle]
      refine IsIntegral.mul ?_ ?_
      · have : AddMonoidAlgebra.single (jQ ψ N p') (1 : k) = algebraMap (AddMonoidAlgebra k P)
            (AddMonoidAlgebra k ↥(QN ψ N)) (AddMonoidAlgebra.single p' 1) := by
          rw [halg, AddMonoidAlgebra.mapDomain_single]
        rw [this]; exact isIntegral_algebraMap
      · refine IsIntegral.of_pow hN ?_
        rw [AddMonoidAlgebra.single_pow, hNt, one_pow]
        have : AddMonoidAlgebra.single (jQ ψ N (w : P)) (1 : k) = algebraMap (AddMonoidAlgebra k P)
            (AddMonoidAlgebra k ↥(QN ψ N)) (AddMonoidAlgebra.single (w : P) 1) := by
          rw [halg, AddMonoidAlgebra.mapDomain_single]
        rw [this]; exact isIntegral_algebraMap
    induction z using AddMonoidAlgebra.induction_on with
    | of g =>
      rw [AddMonoidAlgebra.of_apply]
      exact hone _
    | add f g hf hg => exact hf.add hg
    | smul r f hf =>
      have : r • f = AddMonoidAlgebra.single 0 r * f := by
        rw [Algebra.smul_def, AddMonoidAlgebra.coe_algebraMap]; rfl
      rw [this]
      exact (h2 r).mul hf
  have hs := RingHom.IsIntegral.comap_surjective hint hinj
  exact hs

private theorem exists_equiv_step3 {P : Type u} [AddCommMonoid P] [IsToricAddMonoid P] {E : Type u}
    {θ : (E →₀ ℕ) →+ P} (d : Step3Data θ) (hSQ : d.S ≤ QN d.ψ d.N) :
    ∃ e : ↥d.S × (ULift.{u} (Fin d.s) → ℤ) ≃+ ↥(QN d.ψ d.N),
      e.toAddMonoidHom.comp (AddMonoidHom.inl ↥d.S (ULift.{u} (Fin d.s) → ℤ)) =
        AddSubmonoid.inclusion hSQ := by
  let incl : ↥d.S →+ ↥(QN d.ψ d.N) := AddSubmonoid.inclusion hSQ
  let eT' : (ULift.{u} (Fin d.s) → ℤ) →+ ↥(QN d.ψ d.N) :=
    ((Tlat d.ψ d.N).subtype.comp d.eT.toAddMonoidHom).codRestrict (QN d.ψ d.N)
      fun l => AddSubmonoid.mem_sup_right (d.eT l).2
  let F : ↥d.S × (ULift.{u} (Fin d.s) → ℤ) →+ ↥(QN d.ψ d.N) := incl.coprod eT'
  have hF : ∀ x, (F x : Vq P) = (x.1 : Vq P) + ((d.eT x.2 : ↥(Tlat d.ψ d.N)) : Vq P) := fun x => rfl
  have hbij : Function.Bijective F := by
    constructor
    · intro x y hxy
      have h1 : (x.1 : Vq P) + ((d.eT x.2 : ↥(Tlat d.ψ d.N)) : Vq P) =
          (y.1 : Vq P) + ((d.eT y.2 : ↥(Tlat d.ψ d.N)) : Vq P) := by
        rw [← hF, ← hF, hxy]
      have h2 := d.bij.injOn (x₁ := ((x.1 : Vq P), ((d.eT x.2 : ↥(Tlat d.ψ d.N)) : Vq P)))
        (x₂ := ((y.1 : Vq P), ((d.eT y.2 : ↥(Tlat d.ψ d.N)) : Vq P))) ⟨x.1.2, (d.eT x.2).2⟩
        ⟨y.1.2, (d.eT y.2).2⟩ h1
      have h3 : (x.1 : Vq P) = y.1 := congrArg Prod.fst h2
      have h4 : d.eT x.2 = d.eT y.2 := Subtype.ext (congrArg Prod.snd h2)
      exact Prod.ext (Subtype.ext h3) (d.eT.injective h4)
    · intro q
      obtain ⟨⟨s0, t0⟩, ⟨hs0, ht0⟩, hst⟩ := d.bij.surjOn (show (q : Vq P) ∈
        ((QN d.ψ d.N : AddSubmonoid (Vq P)) : Set (Vq P)) from q.2)
      obtain ⟨l, hl⟩ := d.eT.surjective ⟨t0, ht0⟩
      refine ⟨(⟨s0, hs0⟩, l), Subtype.ext ?_⟩
      rw [hF]
      show s0 + ((d.eT l : ↥(Tlat d.ψ d.N)) : Vq P) = q
      rw [hl]
      exact hst
  refine ⟨AddEquiv.ofBijective F hbij, ?_⟩
  ext x
  show (F (x, 0) : Vq P) = x
  rw [hF]
  simp

end Step3Assembly

section Step3Main

open scoped TensorProduct

variable [IsAlgClosed k] [CharZero k] {f : S ⟶ B} {DS : S.IdealSheafData} {p : Spec (.of k) ⟶ S}
  {D : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))}

set_option maxHeartbeats 4000000 in
private theorem exists_step3 (c : PCF f DS p D)
    (hF : ∀ q ∈ faceOfPoint k c.Q c.pt, IsAddUnit q)
    (hV : ∀ i : Fin D.r, f.base (p (IsLocalRing.closedPoint k)) ∉ B.basicOpen (D.u i)) :
    ∃ c' : PCF f DS p D, ∀ q ∈ faceOfPoint k c'.Q c'.pt, ∃ n : ℕ, 0 < n ∧
      ∃ z : Algebra.GrothendieckAddGroup (ULift.{u} (Fin D.r) →₀ ℕ),
        Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := c'.Q)).comp c'.θ) z =
            n • Algebra.GrothendieckAddGroup.of q := by
  classical
  have hnu : ∀ i : ULift.{u} (Fin D.r), ¬IsAddUnit (c.θ (Finsupp.single i 1)) := fun i =>
    c.not_isAddUnit_of_not_mem i.down (hV i.down)
  obtain ⟨d⟩ := exists_step3Data c.θ hnu
  haveI := d.isToric
  obtain ⟨θS, hθS, hθSgen⟩ := exists_thetaS c.θ d.S d.θ_mem
  have hSQ : d.S ≤ QN d.ψ d.N := by
    intro x hx
    have := d.bij.mapsTo (show (x, (0 : Vq c.Q)) ∈ ((d.S : Set (Vq c.Q)) ×ˢ
      ((Tlat d.ψ d.N : AddSubgroup (Vq c.Q)) : Set (Vq c.Q))) from
        ⟨hx, (Tlat d.ψ d.N).zero_mem⟩)
    simpa using this
  obtain ⟨e, he⟩ := exists_equiv_step3 d hSQ
  have hθN : (jQ d.ψ d.N).comp c.θ =
      (e.toAddMonoidHom.comp (AddMonoidHom.inl ↥d.S (ULift.{u} (Fin d.s) → ℤ))).comp θS := by
    rw [he]
    refine AddMonoidHom.ext fun a => Subtype.ext ?_
    show iota c.Q (c.θ a) = (θS a : Vq c.Q)
    rw [hθS]
  have hΘ := ΘΨ_unit d.ψ d.isUnit_ψ
  have hNk : IsUnit (d.N : k) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 d.N_pos.ne')
  have hetj : Etale (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (jQ d.ψ d.N)))) :=
    IsToricAddMonoid.etale_spec_map_mapDomainRingHom_sup_comap_nsmul k (ΘΨ d.ψ) hΘ d.N hNk
  have hbdj : (monoidToricBoundary k c.Q).comap (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (jQ d.ψ d.N)))) =
      (monoidToricBoundary k ↥d.S).comap (Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hSQ)))) :=
    IsToricAddMonoid.comap_monoidToricBoundary_eq_of_bijOn k (ΘΨ d.ψ) hΘ d.N hNk d.S d.bij hSQ
  obtain ⟨α, hαfst, hαsnd, hαpb⟩ := exists_isPullback_model_map (uMap sB D.V D.u) c.θ
    (jQ d.ψ d.N) (ULift.{u} (Fin c.m))
  haveI hαE : Etale α := MorphismProperty.of_isPullback hαpb.flip hetj
  obtain ⟨Φ, hΦoi, hΦfst, hΦsnd⟩ : ∃ Φ : MdlE k (uMap sB D.V D.u) ((jQ d.ψ d.N).comp c.θ)
      (ULift.{u} (Fin c.m)) ⟶ MdlE k (uMap sB D.V D.u) θS
        (ULift.{u} (Fin c.m) ⊕ ULift.{u} (Fin d.s)),
      IsOpenImmersion Φ ∧
      Φ ≫ modFstE k (uMap sB D.V D.u) θS (ULift.{u} (Fin c.m) ⊕ ULift.{u} (Fin d.s)) =
        modFstE k (uMap sB D.V D.u) ((jQ d.ψ d.N).comp c.θ) (ULift.{u} (Fin c.m)) ∧
      Φ ≫ modSndE k (uMap sB D.V D.u) θS (ULift.{u} (Fin c.m) ⊕ ULift.{u} (Fin d.s)) =
        modSndE k (uMap sB D.V D.u) ((jQ d.ψ d.N).comp c.θ) (ULift.{u} (Fin c.m)) ≫
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
            (e.toAddMonoidHom.comp (AddMonoidHom.inl ↥d.S (ULift.{u} (Fin d.s) → ℤ))))) := by
    rw [hθN]
    exact exists_absorb_torus (uMap sB D.V D.u) θS e (ULift.{u} (Fin c.m))
  haveI := hΦoi
  let eι : ULift.{u} (Fin c.m) ⊕ ULift.{u} (Fin d.s) ≃ ULift.{u} (Fin (c.m + d.s)) :=
    (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans (finSumFinEquiv.trans Equiv.ulift.symm)
  obtain ⟨gre, hgre, hgreover⟩ := exists_affineSpace_equiv_iso
    (pullback (uMap sB D.V D.u) (thetaSpec k θS)) eι
  haveI := hgre
  haveI : Etale (Φ ≫ gre) := inferInstance
  have hgreFst : gre ≫ modFst k (uMap sB D.V D.u) θS (c.m + d.s) =
      modFstE k (uMap sB D.V D.u) θS (ULift.{u} (Fin c.m) ⊕ ULift.{u} (Fin d.s)) := by
    show gre ≫ ((𝔸(ULift.{u} (Fin (c.m + d.s)); pullback (uMap sB D.V D.u) (thetaSpec k θS)) ↘ _) ≫
      pullback.fst _ _) = _
    rw [← Category.assoc, hgreover]
  have hgreSnd : gre ≫ modSnd k (uMap sB D.V D.u) θS (c.m + d.s) =
      modSndE k (uMap sB D.V D.u) θS (ULift.{u} (Fin c.m) ⊕ ULift.{u} (Fin d.s)) := by
    show gre ≫ ((𝔸(ULift.{u} (Fin (c.m + d.s)); pullback (uMap sB D.V D.u) (thetaSpec k θS)) ↘ _) ≫
      pullback.snd _ _) = _
    rw [← Category.assoc, hgreover]
  have hV' : α ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι =
      (Φ ≫ gre) ≫ modFst k (uMap sB D.V D.u) θS (c.m + d.s) ≫ D.V.ι := by
    have hA : α ≫ modFst k (uMap sB D.V D.u) c.θ c.m ≫ D.V.ι =
        modFstE k (uMap sB D.V D.u) ((jQ d.ψ d.N).comp c.θ) (ULift.{u} (Fin c.m)) ≫ D.V.ι := by
      rw [← Category.assoc]
      exact congrArg (· ≫ D.V.ι) hαfst
    have hB : (Φ ≫ gre) ≫ modFst k (uMap sB D.V D.u) θS (c.m + d.s) ≫ D.V.ι =
        modFstE k (uMap sB D.V D.u) ((jQ d.ψ d.N).comp c.θ) (ULift.{u} (Fin c.m)) ≫ D.V.ι := by
      rw [Category.assoc, ← Category.assoc gre, hgreFst, ← Category.assoc Φ, hΦfst]
    exact hA.trans hB.symm
  have hbd' : ((monoidToricBoundary k c.Q).comap (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap α =
      ((monoidToricBoundary k ↥d.S).comap (modSnd k (uMap sB D.V D.u) θS (c.m + d.s))).comap
        (Φ ≫ gre) := by
    have eL : ((monoidToricBoundary k c.Q).comap
        (modSnd k (uMap sB D.V D.u) c.θ c.m)).comap α =
        (monoidToricBoundary k c.Q).comap (α ≫ modSnd k (uMap sB D.V D.u) c.θ c.m) :=
      (Scheme.IdealSheafData.comap_comp _ _ _).symm
    have eR : ((monoidToricBoundary k ↥d.S).comap
        (modSnd k (uMap sB D.V D.u) θS (c.m + d.s))).comap (Φ ≫ gre) =
        (monoidToricBoundary k ↥d.S).comap ((Φ ≫ gre) ≫
          modSnd k (uMap sB D.V D.u) θS (c.m + d.s)) :=
      (Scheme.IdealSheafData.comap_comp _ _ _).symm
    rw [eL, eR]
    have h1 : α ≫ modSnd k (uMap sB D.V D.u) c.θ c.m = modSndE k (uMap sB D.V D.u)
        ((jQ d.ψ d.N).comp c.θ) (ULift.{u} (Fin c.m)) ≫ Spec.map (CommRingCat.ofHom
          (AddMonoidAlgebra.mapDomainRingHom k (jQ d.ψ d.N))) := hαsnd
    have h2 : (Φ ≫ gre) ≫ modSnd k (uMap sB D.V D.u) θS (c.m + d.s) =
        modSndE k (uMap sB D.V D.u) ((jQ d.ψ d.N).comp c.θ) (ULift.{u} (Fin c.m)) ≫
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
            (AddSubmonoid.inclusion hSQ))) := by
      rw [Category.assoc, hgreSnd, hΦsnd, he]
    rw [h1, h2]
    exact (Scheme.IdealSheafData.comap_comp _ _ _).trans
      ((congrArg (fun I => I.comap (modSndE k (uMap sB D.V D.u) ((jQ d.ψ d.N).comp c.θ)
        (ULift.{u} (Fin c.m)))) hbdj).trans (Scheme.IdealSheafData.comap_comp _ _ _).symm)
  have hh2 : (Φ ≫ gre) ≫ modSnd k (uMap sB D.V D.u) θS (c.m + d.s) =
      modSndE k (uMap sB D.V D.u) ((jQ d.ψ d.N).comp c.θ) (ULift.{u} (Fin c.m)) ≫
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
          (AddSubmonoid.inclusion hSQ))) := by
    rw [Category.assoc, hgreSnd, hΦsnd, he]
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (jQ d.ψ d.N)))) := inferInstance
  obtain ⟨b₃, hb₃⟩ := exists_lift_aux (Spec.map (CommRingCat.ofHom
      (AddMonoidAlgebra.mapDomainRingHom k (jQ d.ψ d.N))))
    (c.x ≫ c.ψ ≫ modSnd k (uMap sB D.V D.u) c.θ c.m) (by
      obtain ⟨z, hz⟩ := surjective_spec_jQ d.ψ d.isUnit_ψ d.N d.N_pos k
        ((c.x ≫ c.ψ ≫ modSnd k (uMap sB D.V D.u) c.θ c.m) (IsLocalRing.closedPoint k))
      exact ⟨z, hz⟩)
  let y₃ := hαpb.lift (c.x ≫ c.ψ) b₃ (by rw [Category.assoc]; exact hb₃.symm)
  have hy₃ : y₃ ≫ α = c.x ≫ c.ψ := hαpb.lift_fst _ _ _
  have hy₃' : y₃ ≫ modSndE k (uMap sB D.V D.u) ((jQ d.ψ d.N).comp c.θ)
      (ULift.{u} (Fin c.m)) = b₃ := hαpb.lift_snd _ _ _
  obtain ⟨U', φ', hφ', ψ', hψ', x', hpr, hcomap, hxφ, hxψ⟩ :=
    exists_transfer (D' := D) c θS (c.m + d.s) α (Φ ≫ gre) hV' hbd' y₃ hy₃
  let c' : PCF f DS p D :=
    { Q := ↥d.S
      mon := inferInstance
      tor := d.isToric
      θ := θS
      inj := gp_inj_of_mem c.θ c.inj d.S θS hθS
      m := c.m + d.s
      U := U'
      φ := φ'
      etale_φ := hφ'
      ψ := ψ'
      etale_ψ := hψ'
      pr_comp := hpr
      comap_eq := hcomap
      x := x'
      hx := hxφ }
  refine ⟨c', fun q hq => ?_⟩
  have hpt : c'.pt = PrimeSpectrum.comap
      (AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hSQ))
      (b₃ (IsLocalRing.closedPoint k)) := by
    show ((x' ≫ ψ') ≫ modSnd k (uMap sB D.V D.u) θS (c.m + d.s)) (IsLocalRing.closedPoint k) = _
    rw [hxψ, Category.assoc, hh2, ← Category.assoc, hy₃']
    rfl
  have hq' : AddMonoidAlgebra.of' k ↥d.S q ∉ (PrimeSpectrum.comap
      (AddMonoidAlgebra.mapDomainRingHom k (AddSubmonoid.inclusion hSQ))
        (b₃ (IsLocalRing.closedPoint k))).asIdeal := by
    have h0 : AddMonoidAlgebra.of' k ↥d.S q ∉ c'.pt.asIdeal := hq
    rwa [hpt] at h0
  obtain ⟨p', t, ht, hqe, hp'⟩ := exists_unit_decomp d.ψ d.N d.S hSQ k
    (b₃ (IsLocalRing.closedPoint k)) q hq'
  have hcpt : PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom k (jQ d.ψ d.N))
      (b₃ (IsLocalRing.closedPoint k)) = c.pt :=
    congrArg (fun m => m (IsLocalRing.closedPoint k)) hb₃
  have hp'mem : p' ∈ faceOfPoint k c.Q c.pt := by
    show AddMonoidAlgebra.of' k c.Q p' ∉ c.pt.asIdeal
    rwa [← hcpt]
  obtain ⟨n, hn, hmem⟩ := d.face (q : Vq c.Q) q.2 p' t ht hqe (hF p' hp'mem)
  obtain ⟨z, hz⟩ := exists_z_of_nsmul_mem c.θ d.S θS hθS q n hmem
  exact ⟨n, hn, z, hz⟩

end Step3Main

section Initial

variable [IsAlgClosed k]

set_option maxHeartbeats 2000000 in
private theorem exists_initial_pcf {f : S ⟶ B} {DS : S.IdealSheafData} (hS : IsLogSmoothOver sB DB f DS)
    (p : Spec (.of k) ⟶ S) :
    ∃ (D : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))), Nonempty (PCF f DS p D) := by
  classical
  obtain ⟨c₀⟩ := hS.nonempty_toroidalChartOverBase (p (IsLocalRing.closedPoint k))
  haveI := c₀.etale_φ
  obtain ⟨x₀, hx₀⟩ := exists_lift_aux c₀.φ p c₀.mem_range
  haveI : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hmem : f.base (p (IsLocalRing.closedPoint k)) ∈ c₀.V := c₀.isBaseChart.mem
  obtain ⟨Va, hVaff, hbVa, hVasub⟩ := exists_isAffineOpen_mem_and_subset
    (X := B) (x := f.base (p (IsLocalRing.closedPoint k))) (U := c₀.V) hmem
  have hle : Va ≤ c₀.V := fun y hy => hVasub hy
  let U' : c₀.U.Opens := (c₀.φ ≫ f) ⁻¹ᵁ Va
  have hxU' : x₀ (IsLocalRing.closedPoint k) ∈ U' := by
    show f.base (c₀.φ.base (x₀ (IsLocalRing.closedPoint k))) ∈ Va
    have : c₀.φ.base (x₀ (IsLocalRing.closedPoint k)) = p (IsLocalRing.closedPoint k) :=
      congrArg (fun m => m (IsLocalRing.closedPoint k)) hx₀
    rw [this]; exact hbVa
  have hw : p (IsLocalRing.closedPoint k) ∈ Set.range (U'.ι ≫ c₀.φ).base :=
    ⟨⟨x₀ (IsLocalRing.closedPoint k), hxU'⟩, congrArg (fun m => m (IsLocalRing.closedPoint k)) hx₀⟩
  have hrange : Set.range (U'.ι ≫ c₀.φ ≫ f).base ⊆ (Va : Set B) := by
    rintro _ ⟨y, rfl⟩
    exact y.2
  obtain ⟨hbase, hψ⟩ := c₀.exists_etale_comp_of_le Va hle U'.ι hw hrange
  obtain ⟨ψ, hψe, hpr, hcomap, -, -⟩ := hψ
  have hrx : Set.range x₀ ⊆ Set.range U'.ι := by
    rintro _ ⟨z, rfl⟩
    have : z = IsLocalRing.closedPoint k := Subsingleton.elim (α := Spec (.of k)) _ _
    subst this
    rw [Scheme.Opens.range_ι]; exact hxU'
  let x₁ : Spec (.of k) ⟶ U'.toScheme := IsOpenImmersion.lift U'.ι x₀ hrx
  have hx₁ : x₁ ≫ U'.ι = x₀ := IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨Va, hVaff, c₀.r, fun i => B.presheaf.map (homOfLE hle).op (c₀.u i), hbase⟩,
    ⟨{ Q := c₀.Q
       mon := inferInstance
       tor := inferInstance
       θ := c₀.θ
       inj := c₀.injective_gp
       m := c₀.m
       U := U'.toScheme
       φ := U'.ι ≫ c₀.φ
       etale_φ := inferInstance
       ψ := ψ
       etale_ψ := hψe
       pr_comp := ?_
       comap_eq := hcomap
       x := x₁
       hx := ?_ }⟩⟩
  · have := hpr
    simp only [modFst, Category.assoc] at this ⊢
    exact this
  · rw [← Category.assoc, hx₁, hx₀]

private theorem PCF.range_subset {f : S ⟶ B} {DS : S.IdealSheafData} {p : Spec (.of k) ⟶ S}
    {D : BD sB DB (f.base (p (IsLocalRing.closedPoint k)))} (c : PCF f DS p D) :
    Set.range (c.φ ≫ f).base ⊆ (D.V : Set B) := by
  rintro _ ⟨y, rfl⟩
  show (c.φ ≫ f) y ∈ (D.V : Set B)
  rw [← c.pr_comp]
  exact (modFst k (uMap sB D.V D.u) c.θ c.m (c.ψ y)).2

end Initial

end Transfer

end GoodChart

/-- **Equivariant charts whose face at the point is rationally a base face.** Let the finite
diagonalizable group `H = Spec k[N]` act on the log smooth `B`-scheme `(S, D_S, f)` and let `w` be
a `k`-point of `S` fixed by `H`. Then there is a toroidal chart `c = (V, u, Q, θ, m, ξ, ψ₀)` of
`(S, D_S, f)` at `w` with `V` and the source `S̃` of `ξ` affine, an `H`-action on `S̃` for which
`ξ` is equivariant, and an `H`-fixed `k`-point `w̃` of `S̃` over `w`, such that every element of
the face of the image of `ψ₀(w̃)` in `𝔸_Q` has a positive multiple in `θᵍᵖ(ℤ^r)` and every `u_i`
vanishes at `f(w)`. -/
@[mmp "lem_tzn1_qt_good_chart"]
public theorem IsLogSmoothOver.exists_equivariant_toroidalChartOverBase {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] {B S : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B} {DS : S.IdealSheafData}
    (hS : IsLogSmoothOver sB DB f DS)
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB))
    (hw : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (f ≫ sB)) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) :
    ∃ (c : ToroidalChartOverBase sB DB f DS (w.left (IsLocalRing.closedPoint k))),
      IsAffineOpen c.V ∧ IsAffine c.U ∧
      ∃ (_ : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (Over.mk (c.φ ≫ f ≫ sB)))
        (_ : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) c.φ))
        (w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (c.φ ≫ f ≫ sB)),
        -- `w̃` is fixed by `H`
        lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
            (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w') ≫
            ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
              (X := Over.mk (c.φ ≫ f ≫ sB)) =
          toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w' ∧
        -- `ξ(w̃) = w`
        w' ≫ Over.homMk (U := Over.mk (c.φ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) c.φ = w ∧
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
        -- the image `a₀ ∈ 𝔸_Q` of `ψ₀(w̃)`
        let a₀ : Spec (.of (AddMonoidAlgebra k c.Q)) :=
          (w'.left ≫ c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫
            pullback.snd a b) (IsLocalRing.closedPoint k)
        -- every element of the face `F_{a₀}` has a positive multiple in `θᵍᵖ(ℤ^r)`
        (∀ q ∈ faceOfPoint k c.Q a₀, ∃ n : ℕ, 0 < n ∧
          ∃ z : Algebra.GrothendieckAddGroup (ULift.{u} (Fin c.r) →₀ ℕ),
            Algebra.GrothendieckAddGroup.lift
                ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ) z =
              n • Algebra.GrothendieckAddGroup.of q) ∧
        -- `u_i(f(w)) = 0` for every `i`
        ∀ i : Fin c.r, f (w.left (IsLocalRing.closedPoint k)) ∉ B.basicOpen (c.u i) := by
  classical
  let p : Spec (.of k) ⟶ S := w.left
  have hp : p ≫ f ≫ sB = 𝟙 (Spec (.of k)) := Over.w w
  obtain ⟨D₀, ⟨c₀⟩⟩ := GoodChart.exists_initial_pcf hS p
  obtain ⟨c₁, hF₁⟩ := GoodChart.exists_faceUnits c₀
  obtain ⟨D₂, c₂, hV₂⟩ := GoodChart.exists_dropUnits hp c₁ hF₁
  obtain ⟨c₃, hF₃⟩ := GoodChart.exists_faceUnits c₂
  obtain ⟨c₄, hface⟩ := GoodChart.exists_step3 c₃ hF₃ hV₂
  haveI := c₄.etale_φ
  letI : AddCommMonoid c₄.Q := c₄.mon
  haveI : IsToricAddMonoid c₄.Q := c₄.tor
  let c : ToroidalChartOverBase sB DB f DS (w.left (IsLocalRing.closedPoint k)) :=
    { V := D₂.V
      r := D₂.r
      u := D₂.u
      isBaseChart := D₂.base
      Q := c₄.Q
      θ := c₄.θ
      injective_gp := c₄.inj
      not_isAddUnit := fun i => c₄.not_isAddUnit_of_not_mem i.down (hV₂ i.down)
      m := c₄.m
      U := c₄.U
      φ := c₄.φ
      etale_φ := c₄.etale_φ
      mem_range := ⟨c₄.x (IsLocalRing.closedPoint k),
        congrArg (fun m => m (IsLocalRing.closedPoint k)) c₄.hx⟩
      range_subset := c₄.range_subset
      ψ := c₄.ψ
      etale_ψ := c₄.etale_ψ
      pr_comp_ψ := c₄.pr_comp
      comap_eq := c₄.comap_eq }
  obtain ⟨V', hV', hV'aff, S', hS', ξ, hξ, mY, hmY, w', hfix, hw'w, hbase, hrange1, hrange2,
    hlet⟩ := ToroidalChartOverBase.exists_equivariant_etale_neighborhood w hw c c₄.x c₄.hx
  obtain ⟨ψ, hψ, hfst, hcomap, hsnd, -⟩ := hlet
  let c₅ : ToroidalChartOverBase sB DB f DS (w.left (IsLocalRing.closedPoint k)) :=
    { V := V'
      r := c.r
      u := fun i ↦ B.presheaf.map (homOfLE hV').op (c.u i)
      isBaseChart := hbase
      Q := c.Q
      addCommMonoid := c.addCommMonoid
      isToricAddMonoid := c.isToricAddMonoid
      θ := c.θ
      injective_gp := c.injective_gp
      not_isAddUnit := c.not_isAddUnit
      m := c.m
      U := S'
      φ := ξ
      etale_φ := hξ
      mem_range := hrange1
      range_subset := hrange2
      ψ := ψ
      etale_ψ := hψ
      pr_comp_ψ := hfst
      comap_eq := hcomap }
  refine ⟨c₅, hV'aff, hS', mY, hmY, w', hfix, hw'w, ?_, ?_⟩
  · intro q hq
    refine hface q ?_
    have e := congrArg (fun m => m (IsLocalRing.closedPoint k)) hsnd
    exact Eq.mp (congrArg (fun a => q ∈ faceOfPoint k c₄.Q a) e) hq
  · intro i hmem
    have h5 : f.base (p (IsLocalRing.closedPoint k)) ∈
        B.basicOpen (B.presheaf.map (homOfLE hV').op (D₂.u i)) := hmem
    rw [Scheme.basicOpen_res] at h5
    exact hV₂ i (TopologicalSpace.Opens.mem_inf.1 h5).2

end MMP
