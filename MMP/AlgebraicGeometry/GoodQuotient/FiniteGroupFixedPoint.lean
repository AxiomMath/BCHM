module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleAction
public import MMP.AlgebraicGeometry.Toroidal.Action.ToroidalAction
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
public import MMP.AlgebraicGeometry.GoodQuotient.Defs
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.FixedPoint
public import MMP.AlgebraicGeometry.Toroidal.Slice.StronglyEquivariantChart
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.RelativeSpecInvariants
public import MMP.AlgebraicGeometry.GoodQuotient.Categorical
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCharacterAction
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.GradedEquivariant
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCoordinateRing
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelFibreProductEquivariant
public import MMP.AlgebraicGeometry.DiagonalizableAction.FiniteGroupCharacterGrading
public import MMP.AlgebraicGeometry.GoodQuotient.StableSubschemeImage
public import MMP.AlgebraicGeometry.GoodQuotient.LunaFundamentalFinite
public import MMP.AlgebraicGeometry.Toroidal.Slice.InvariantBasicOpen
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux
import all MMP.AlgebraicGeometry.Toric.BoundaryValuations
import all MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.DescendedCentreNonzero
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.FixedPoint
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.UnitCocycle
import all MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.Shrink
import all MMP.AlgebraicGeometry.Toroidal.Slice.StronglyEquivariantChart
import all MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCoordinateRing
import all MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelFibreProductEquivariant
import all MMP.AlgebraicGeometry.Toroidal.SharpChart.FaceGroupSplittingAux
import all MMP.AlgebraicGeometry.Toroidal.LogSmooth.AffineFiniteType
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivationsEtale
import all MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCharacterAction

/-!
# Quotients by a finite group at a toroidal fixed point

Let `H` be a finite diagonalizable group (a finite subgroup of a torus) acting on a log smooth
`B`-scheme `(S, D_S, f)` with `S` affine, let `q : S → S/H = Spec 𝒪(S)^H` be the quotient map and
`f̄ : S/H → B` a morphism with `f = f̄ ∘ q`. If `w ∈ S` is a closed point fixed by `H` at which the
action is toroidal (`IsToroidalActionAt`), then `(S/H, q(D_S)_red, f̄)` has a toroidal chart
(`ToroidalChartOverBase`) at `q(w)`.

The proof takes an `H`-equivariant chart `ψ : S̃ → M_P = V ×_{𝔸^r} 𝔸_P × 𝔸^m` at an `H`-fixed
point over `w`, in which `H` acts on `χ^p` through a character `χ(p)` with `χ ∘ θ = 0`. The
quotient of the model is `M_{P₀}` for the toric monoid `P₀ = χ⁻¹(0)`, its boundary is the image of
that of `M_P`, and Luna's fundamental lemma for finite groups makes the induced maps of quotients
`S̃/H → S/H` and `S̃/H → M_{P₀}` étale at the image of the fixed point.

## Main results

* `IsGoodQuotient.nonempty_toroidalChartOverBase_map`: the quotient of a log smooth `B`-scheme by
  a finite diagonalizable group has a toroidal chart at the image of a fixed point at which the
  action is toroidal.

## Implementation notes

* The finite group `H ⊆ T` is the diagonalizable group scheme `Spec k[N]` of a finite abelian
  group `N = X(H)`, acting through a `CategoryTheory.ModObj` structure on `S` viewed over `Spec k`
  by `f ≫ sB`; "acting on the log smooth `B`-scheme" is `IsLogAction`. The base field is any
  algebraically closed field of characteristic zero, for instance `k = ℂ`.
* The quotient `q : S → S/H` is any good quotient `q : S → Y` (`IsGoodQuotient`). For `S` affine
  this is `Spec 𝒪(S)^H` up to unique isomorphism, since good quotients are categorical quotients.
* The closed point `w` is a `k`-point of `S`, with underlying point `w(∗)`; it is fixed by `H`
  when the orbit map `H → S, h ↦ h · w` is the constant map at `w`.
* The image `q(D_S)` with its reduced structure is the radical of the pushforward ideal sheaf
  `Scheme.IdealSheafData.map`, whose support is `q(D_S)` because `D_S` is `H`-stable.
* That `(B, D_B)` is an SNC base is not assumed: the charts of `(S, D_S, f)` supply the base
  charts.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section ChartNoSNC

open CategoryTheory.Limits

attribute [local instance] Hom.group

set_option maxHeartbeats 2000000 in
/-- The equivariant chart at a toroidal fixed point, without the SNC hypothesis on the base. -/
private theorem exists_equivariant_chart_noSNC {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] {B S : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B} {DS : S.IdealSheafData}
    (hS : IsLogSmoothOver sB DB f DS) [IsAffine S]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) sB f DS)
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB))
    (hw : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (f ≫ sB)) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w)
    (htor : IsToroidalActionAt ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (f ≫ sB) DS w) :
    ∃ (S' : Scheme.{u}) (_ : IsAffine S') (ξ : S' ⟶ S) (_ : Etale ξ)
      (_ : ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (Over.mk (ξ ≫ f ≫ sB)))
      (_ : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ))
      (w' : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (ξ ≫ f ≫ sB)),
      lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
          (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w') ≫
          ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
            (X := Over.mk (ξ ≫ f ≫ sB)) =
        toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w' ∧
      w' ≫ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ = w ∧
      ∃ (V : B.Opens) (r : ℕ) (u : Fin r → Γ(B, V)),
        IsBaseChart sB DB (f.base (w.left (IsLocalRing.closedPoint k))) V u ∧ IsAffineOpen V ∧
      ∃ (P : Type u) (_ : AddCommMonoid P) (_ : IsToricAddMonoid P)
        (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ P),
        Function.Injective (Algebra.GrothendieckAddGroup.lift
          ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ)) ∧
        (∀ i : ULift.{u} (Fin r), ¬ IsAddUnit (θ (Finsupp.single i 1))) ∧
      ∃ (χ : P →+ N), χ.comp θ = 0 ∧
      ∃ m : ℕ,
        -- the morphism `u : V ⟶ 𝔸^r`
        let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
          V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶
                Γ(V.toScheme, ⊤))
        -- the morphism `𝔸_P ⟶ 𝔸^r` induced by `θ`
        let b : Spec (.of (AddMonoidAlgebra k P)) ⟶
            Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
          Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
        -- the projection `ϖ : M_P ⟶ 𝔸_P`
        let prP : 𝔸(ULift.{u} (Fin m); pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k P)) :=
          (𝔸(ULift.{u} (Fin m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b
        ∃ ψ : S' ⟶ 𝔸(ULift.{u} (Fin m); pullback a b),
          ψ ≫ (𝔸(ULift.{u} (Fin m); pullback a b) ↘ pullback a b) ≫ pullback.fst a b ≫ V.ι =
            ξ ≫ f ∧
          (∀ p : P, ψ.appTop (prP.appTop
              ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k P))).inv (AddMonoidAlgebra.of' k P p))) ∈
            homogeneousSections (χ p) (Over.mk (ξ ≫ f ≫ sB)) ⊤) ∧
          (∀ j : ULift.{u} (Fin m), ψ.appTop (AffineSpace.coord (pullback a b) j) ∈
            homogeneousSections (0 : N) (Over.mk (ξ ≫ f ≫ sB)) ⊤) ∧
          ∃ U : S'.Opens, w'.left (IsLocalRing.closedPoint k) ∈ U ∧ Etale (U.ι ≫ ψ) ∧
            (DS.comap ξ).comap U.ι = (((monoidToricBoundary k P).comap prP).comap ψ).comap U.ι := by
  classical
  haveI : Finite (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) := finite_kpoints
  obtain ⟨c₀⟩ := hS.nonempty_equivariantChartNeighborhood w hw
  have key1 := EquivariantChartNeighborhood.exists_unit_cocycle_monomial hS hact htor c₀
  obtain ⟨X₁, hX₁, haff₁, hint₁, -, -, -, inst₁, hmod₁, -, w₁, hw₁1, hw₁2, hw₁3, ε, hρε, hcoc,
    hε1, hεθ, hεF⟩ := key1
  haveI := haff₁
  let c₁ := restrictChart c₀ X₁ hX₁ inst₁ hmod₁ w₁ hw₁1 hw₁2
  haveI : IsCommMonObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) :=
    isCommMonObj_spec_asOver_spec
  have hcomm : ∀ g h : 𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)), g * h = h * g := by
    intro g h
    letI : CommGroup (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) := Hom.commGroup
    exact mul_comm g h
  have key2 := EquivariantChartNeighborhood.exists_semiInvariant_correction hS htor c₁ ε hρε
    (fun g h x => by rw [hcomm h g]; exact hcoc g h x) hε1 hεθ hεF
  obtain ⟨X₂, hX₂, haff₂, hint₂, -, -, -, inst₂, hmod₂, -, w₂, hw₂1, hw₂2, hw₂3, χ, υ, hχθ, hυθ,
    hυρ, hυw, hυR⟩ := key2
  haveI := haff₂
  let c₂ := restrictChart c₁ X₂ hX₂ inst₂ hmod₂ w₂ hw₂1 hw₂2
  let χQ : c₂.Q →+ N := χ.comp Algebra.GrothendieckAddGroup.of
  let υQ : Multiplicative c₂.Q →* Γ(c₂.U, ⊤) :=
    (Units.coeHom Γ(c₂.U, ⊤)).comp
      (υ.comp (AddMonoidHom.toMultiplicative (Algebra.GrothendieckAddGroup.of (M := c₂.Q))))
  have hmap := EquivariantChartNeighborhood.exists_equivariant_map_model c₂ χQ υQ
  have hυ1 : ∀ i : ULift.{u} (Fin c₂.r),
      υQ (Multiplicative.ofAdd (c₂.θ (Finsupp.single i 1))) = 1 := fun i =>
    (congrArg Units.val (hυθ i)).trans Units.val_one
  have hυ2 : ∀ q : c₂.Q, c₂.w'.left.appTop (υQ (Multiplicative.ofAdd q)) = 1 := fun q =>
    hυw (Multiplicative.ofAdd (Algebra.GrothendieckAddGroup.of q))
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5, hψ6⟩ := hmap hυ1 hυ2 (by
    intro h q
    exact rho_mul_aux _ X₂.ι.appTop.hom _
      (fun y => rho_comp_res (Over.homMk (U := Over.mk ((X₂.ι ≫ c₁.φ) ≫ f ≫ sB))
        (V := Over.mk (c₁.φ ≫ f ≫ sB)) X₂.ι (Category.assoc _ _ _).symm) h y) _ _ (hρε h q) _ _ (hυρ h _))
  haveI : Nonempty (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) := ⟨1⟩
  have hG : (Nat.card (𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) : k) ≠ 0 :=
    Nat.cast_ne_zero.2 Nat.card_pos.ne'
  obtain ⟨R, _, _, _, hR⟩ := IsLocalRing.exists_isHenselization_residueField
    (c₂.U.presheaf.stalk (c₂.w'.left (IsLocalRing.closedPoint k)))
  have hpt : c₂.ψ.base (c₂.w'.left (IsLocalRing.closedPoint k)) =
      c₁.ψ.base (c₁.w'.left (IsLocalRing.closedPoint k)) :=
    congrArg c₁.ψ.base (congrArg (fun m => m.left (IsLocalRing.closedPoint k)) hw₂1)
  have hét := EquivariantChartNeighborhood.exists_mem_etale_of_monomial_eq_mul htor hG c₂ R
  let hA : Algebra (X₂.toScheme.presheaf.stalk (w₂.left (IsLocalRing.closedPoint k))) R :=
    ‹Algebra (c₂.U.presheaf.stalk (c₂.w'.left (IsLocalRing.closedPoint k))) R›
  have hH : IsLocalRing.IsHenselization
      (X₂.toScheme.presheaf.stalk (w₂.left (IsLocalRing.closedPoint k)))
      (IsLocalRing.ResidueField
        (X₂.toScheme.presheaf.stalk (w₂.left (IsLocalRing.closedPoint k)))) R :=
    hR
  have hx := @hυR R _ _ hA hH
  obtain ⟨U, hUp, hUet⟩ := hét (fun q => υQ (Multiplicative.ofAdd q)) ψ hυ2 (fun q hq => by
    exact hx (Algebra.GrothendieckAddGroup.of q)
      (AddSubgroup.subset_closure ⟨q, by rw [← hpt]; exact hq, rfl⟩)) hψ1 hψ2 hψ3
  have hbd := ToroidalChartOverBase.comap_eq_of_appTop_monomial_eq_unit_mul
    c₂.toToroidalChartOverBase (fun q => υ (Multiplicative.ofAdd
      (Algebra.GrothendieckAddGroup.of q))) ψ hψ2 U hUet
  refine ⟨c₂.U, c₂.isAffine_U, c₂.φ, c₂.etale_φ, c₂.modObj, c₂.isModHom, c₂.w', c₂.isFixed,
    c₂.w'_comp, c₂.V, c₂.r, c₂.u, c₂.isBaseChart, c₂.isAffineOpen_V, c₂.Q, c₂.addCommMonoid,
    c₂.isToricAddMonoid, c₂.θ, c₂.injective_gp, c₂.not_isAddUnit, χQ, ?_, c₂.m, ?_⟩
  · refine Finsupp.addHom_ext fun i n => ?_
    have h1 : χQ (c₂.θ (Finsupp.single i 1)) = 0 := hχθ i
    have h2 : (Finsupp.single i n : ULift.{u} (Fin c₂.r) →₀ ℕ) = n • Finsupp.single i 1 := by
      simp [Finsupp.smul_single]
    simp only [AddMonoidHom.comp_apply, h2, map_nsmul, h1, smul_zero, AddMonoidHom.zero_apply]
  · intro a b prP
    exact ⟨ψ, hψ1, hψ4, hψ5, U, hUp, hUet, hbd⟩

end ChartNoSNC

section KerMonoid

open Helpers_lem_tzn1_or_face_splitting

variable {P : Type*} [AddCommMonoid P] {N : Type*} [AddCommGroup N]

private theorem exists_finset_closure_mker (χ : P →+ N) [IsAddFG P] [Finite N] :
    ∃ G : Finset P, (∀ x ∈ G, x ∈ AddMonoidHom.mker χ) ∧
      ∀ y ∈ AddMonoidHom.mker χ, y ∈ AddSubmonoid.closure (G : Set P) := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : IsAddFG P).out
  have hs' : ∀ x : P, x ∈ AddSubmonoid.closure (s : Set P) := by
    intro x
    have : x ∈ AddSubsemigroup.closure (s : Set P) := by rw [hs]; trivial
    induction this using AddSubsemigroup.closure_induction with
    | mem x hx => exact AddSubmonoid.subset_closure hx
    | add x y _ _ hx hy => exact add_mem hx hy
  set n := Nat.card N with hn
  haveI : Fintype N := Fintype.ofFinite N
  haveI : Nonempty N := ⟨0⟩
  have hnpos : 0 < n := Nat.card_pos
  have hnN : ∀ x : N, n • x = 0 := fun x => by
    rw [hn, Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
  let T : Finset P := Finset.univ.image
    fun r : s → Fin n => ∑ i : s, (r i : ℕ) • (i : P)
  let G : Finset P := (s.image fun i => n • i) ∪ T.filter fun t => χ t = 0
  refine ⟨G, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      show χ (n • i) = 0
      rw [map_nsmul]; exact hnN _
    · exact (Finset.mem_filter.1 h).2
  · intro y hy
    obtain ⟨f, hf⟩ := (AddSubmonoid.mem_closure_finset).1 (hs' y)
    have hdec : y = ∑ i ∈ s, (f i / n) • (n • i) + ∑ i : s, (f i % n) • (i : P) := by
      rw [← hf.2, ← Finset.sum_coe_sort s (fun i => f i • i),
        ← Finset.sum_coe_sort s (fun i => (f i / n) • (n • i)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ← add_smul, Nat.div_add_mod']
    have hT : ∑ i : s, (f i % n) • (i : P) ∈ T := by
      refine Finset.mem_image.2 ⟨fun i => ⟨f i % n, Nat.mod_lt _ hnpos⟩, Finset.mem_univ _, ?_⟩
      rfl
    have hχT : χ (∑ i : s, (f i % n) • (i : P)) = 0 := by
      have h1 : χ y = 0 := hy
      rw [hdec, map_add] at h1
      have h2 : χ (∑ i ∈ s, (f i / n) • (n • i)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_nsmul, map_nsmul, hnN, smul_zero]
      rw [h2, zero_add] at h1
      exact h1
    rw [hdec]
    refine add_mem (sum_mem fun i hi => nsmul_mem (AddSubmonoid.subset_closure ?_) _)
      (AddSubmonoid.subset_closure ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hT, hχT⟩))

private theorem isAddFG_mker (χ : P →+ N) [IsAddFG P] [Finite N] :
    IsAddFG (AddMonoidHom.mker χ) := by
  classical
  obtain ⟨G, hG1, hG2⟩ := exists_finset_closure_mker χ
  let S : Finset (AddMonoidHom.mker χ) :=
    insert 0 (G.attach.image fun x => ⟨x.1, hG1 x.1 x.2⟩)
  refine ⟨S, eq_top_iff.2 fun x _ => ?_⟩
  have key : ∀ y ∈ AddSubmonoid.closure (G : Set P), ∃ h : y ∈ AddMonoidHom.mker χ,
      (⟨y, h⟩ : AddMonoidHom.mker χ) ∈ AddSubsemigroup.closure (S : Set (AddMonoidHom.mker χ)) := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      refine ⟨hG1 y hy, AddSubsemigroup.subset_closure ?_⟩
      refine Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨y, hy⟩,
        Finset.mem_attach _ _, rfl⟩))
    | zero =>
      exact ⟨(AddMonoidHom.mker χ).zero_mem,
        AddSubsemigroup.subset_closure (Finset.mem_coe.2 (Finset.mem_insert_self _ _))⟩
    | add y z _ _ hy hz =>
      obtain ⟨h1, h1'⟩ := hy
      obtain ⟨h2, h2'⟩ := hz
      exact ⟨(AddMonoidHom.mker χ).add_mem h1 h2, add_mem h1' h2'⟩
  obtain ⟨h, hh⟩ := key x.1 (hG2 x.1 x.2)
  exact hh

/-- The kernel of a character of a toric monoid with values in a finite group is toric. -/
private theorem isToricAddMonoid_mker (χ : P →+ N) [IsToricAddMonoid P] [Finite N] :
    IsToricAddMonoid (AddMonoidHom.mker χ) := by
  classical
  haveI : IsAddFG (AddMonoidHom.mker χ) := isAddFG_mker χ
  haveI : HasUniqueDiv (AddMonoidHom.mker χ) := ⟨fun n hn a b h => Subtype.ext
    (HasUniqueDiv.nsmul_right_injective hn (congrArg Subtype.val h))⟩
  haveI : IsCancelAdd (AddMonoidHom.mker χ) := inferInstance
  haveI : IsAffineAddMonoid (AddMonoidHom.mker χ) := IsAffineAddMonoid.mk
  let F : Algebra.GrothendieckAddGroup (AddMonoidHom.mker χ) →+ Algebra.GrothendieckAddGroup P :=
    Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P)).comp (AddMonoidHom.mker χ).subtype)
  have hF : Function.Injective F := lift_injective' _
    (Algebra.GrothendieckAddGroup.of_injective.comp Subtype.val_injective)
  have hFof : ∀ a : AddMonoidHom.mker χ, F (Algebra.GrothendieckAddGroup.of a) =
      Algebra.GrothendieckAddGroup.of (a : P) := fun a => lift_of' _ a
  let χ' : Algebra.GrothendieckAddGroup P →+ N := Algebra.GrothendieckAddGroup.lift χ
  have hχ' : ∀ p : P, χ' (Algebra.GrothendieckAddGroup.of p) = χ p := fun p => lift_of' _ p
  refine ⟨fun {n} x hn hx => ?_⟩
  obtain ⟨s, hs⟩ := hx
  obtain ⟨a, b, rfl⟩ := exists_of_sub x
  have h1 : n • (Algebra.GrothendieckAddGroup.of (a : P) -
      Algebra.GrothendieckAddGroup.of (b : P)) ∈
      Set.range (Algebra.GrothendieckAddGroup.of (M := P)) := by
    refine ⟨(s : P), ?_⟩
    have := congrArg F hs
    rw [hFof, map_nsmul, map_sub, hFof, hFof] at this
    exact this
  obtain ⟨p, hp⟩ := IsToricAddMonoid.mem_range_of_nsmul_mem_range _ hn h1
  have hpm : p ∈ AddMonoidHom.mker χ := by
    show χ p = 0
    rw [← hχ', hp, map_sub, hχ', hχ']
    have ha : χ (a : P) = 0 := a.2
    have hb : χ (b : P) = 0 := b.2
    rw [ha, hb, sub_zero]
  refine ⟨⟨p, hpm⟩, hF ?_⟩
  rw [hFof, hp, map_sub, hFof, hFof]

/-- The corestriction of `θ` to the kernel of `χ`. -/
private def thetaKer {M : Type*} [AddCommMonoid M] (χ : P →+ N) (θ : M →+ P)
    (h : χ.comp θ = 0) : M →+ AddMonoidHom.mker χ :=
  θ.codRestrict (AddMonoidHom.mker χ) fun x => by
    have := DFunLike.congr_fun h x
    exact this

private theorem thetaKer_val {M : Type*} [AddCommMonoid M] (χ : P →+ N) (θ : M →+ P)
    (h : χ.comp θ = 0) (x : M) : (thetaKer χ θ h x : P) = θ x := rfl

private theorem injective_gp_thetaKer {M : Type*} [AddCommMonoid M] [IsCancelAdd P] (χ : P →+ N)
    (θ : M →+ P) (h : χ.comp θ = 0)
    (hinj : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ))) :
    Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := AddMonoidHom.mker χ)).comp (thetaKer χ θ h))) := by
  let F : Algebra.GrothendieckAddGroup (AddMonoidHom.mker χ) →+ Algebra.GrothendieckAddGroup P :=
    Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := P)).comp (AddMonoidHom.mker χ).subtype)
  have hFof : ∀ a : AddMonoidHom.mker χ, F (Algebra.GrothendieckAddGroup.of a) =
      Algebra.GrothendieckAddGroup.of (a : P) := fun a => lift_of' _ a
  have heq : F.comp (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := AddMonoidHom.mker χ)).comp (thetaKer χ θ h))) =
      Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := P)).comp θ) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    ext m
    simp only [Algebra.GrothendieckAddGroup.lift_symm_apply, AddMonoidHom.comp_apply]
    rw [lift_of', AddMonoidHom.comp_apply, hFof, lift_of', AddMonoidHom.comp_apply]
    rfl
  have : Function.Injective (F ∘ (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := AddMonoidHom.mker χ)).comp (thetaKer χ θ h)))) := by
    have := hinj
    rw [← heq] at this
    exact this
  exact this.of_comp

end KerMonoid

section Model

open CategoryTheory.Limits TensorProduct

variable (k : Type u) [Field k] {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) {V : B.Opens} {r : ℕ}
  (u : Fin r → Γ(B, V))

/-- The morphism `u : V ⟶ 𝔸^r`. -/
private noncomputable abbrev aV : V.toScheme ⟶
    Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
      CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))

/-- The morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`. -/
private noncomputable abbrev bQ {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) : Spec (.of (AddMonoidAlgebra k Q)) ⟶
    Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))

variable {Q₁ Q₂ : Type u} [AddCommMonoid Q₁] [AddCommMonoid Q₂]

/-- The map `𝔸_{Q₁} ⟶ 𝔸_{Q₂}` induced by `ι : Q₂ → Q₁`. -/
private noncomputable abbrev jSpec (ι : Q₂ →+ Q₁) :
    Spec (.of (AddMonoidAlgebra k Q₁)) ⟶ Spec (.of (AddMonoidAlgebra k Q₂)) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι))

private theorem bQ_comp (ι : Q₂ →+ Q₁) (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) :
    bQ k (r := r) (ι.comp θ₂) = jSpec k ι ≫ bQ k (r := r) θ₂ := by
  simp only [bQ, jSpec, ← Spec.map_comp]
  congr 1
  rw [AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

/-- The map of fibre products induced by `ι`. -/
private noncomputable def pbMap (ι : Q₂ →+ Q₁) (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) :
    pullback (aV k sB u) (bQ k (r := r) (ι.comp θ₂)) ⟶ pullback (aV k sB u) (bQ k (r := r) θ₂) :=
  pullback.map _ _ _ _ (𝟙 _) (jSpec k ι) (𝟙 _) (by simp) (by simp [bQ_comp])

/-- The model `M_Q = 𝔸^m ×  (V ×_{𝔸^r} 𝔸_Q)`. -/
private noncomputable abbrev Mdl {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) : Scheme.{u} :=
  𝔸(ULift.{u} (Fin m); pullback (aV k sB u) (bQ k (r := r) θ))

/-- The projection `pr_V : M_Q ⟶ V`. -/
private noncomputable abbrev prVm {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) : Mdl k sB u θ m ⟶ V.toScheme :=
  (𝔸(ULift.{u} (Fin m); pullback (aV k sB u) (bQ k (r := r) θ)) ↘ _) ≫
    pullback.fst (aV k sB u) (bQ k (r := r) θ)

/-- The projection `ϖ : M_Q ⟶ 𝔸_Q`. -/
private noncomputable abbrev prQm {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) :
    Mdl k sB u θ m ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
  (𝔸(ULift.{u} (Fin m); pullback (aV k sB u) (bQ k (r := r) θ)) ↘ _) ≫
    pullback.snd (aV k sB u) (bQ k (r := r) θ)

/-- The map of models `M_{Q₁} ⟶ M_{Q₂}` induced by `ι`. -/
private noncomputable def kappa (ι : Q₂ →+ Q₁) (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) (m : ℕ) :
    Mdl k sB u (ι.comp θ₂) m ⟶ Mdl k sB u θ₂ m :=
  AffineSpace.map _ (pbMap k sB u ι θ₂)

private theorem kappa_fst (ι : Q₂ →+ Q₁) (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) (m : ℕ) :
    kappa k sB u ι θ₂ m ≫ prVm k sB u θ₂ m = prVm k sB u (ι.comp θ₂) m := by
  rw [prVm, ← Category.assoc, kappa, AffineSpace.map_over, Category.assoc]
  simp [pbMap, prVm]

private theorem kappa_snd (ι : Q₂ →+ Q₁) (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) (m : ℕ) :
    kappa k sB u ι θ₂ m ≫ prQm k sB u θ₂ m = prQm k sB u (ι.comp θ₂) m ≫ jSpec k ι := by
  rw [prQm, ← Category.assoc, kappa, AffineSpace.map_over, Category.assoc]
  simp [pbMap, prQm]

/-- The monomial `ϖ^* χ^q` of the model. -/
private noncomputable abbrev monoM {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) (q : Q) : Γ(Mdl k sB u θ m, ⊤) :=
  (prQm k sB u θ m).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
    (AddMonoidAlgebra.of' k Q q))

private theorem kappa_prV (ι : Q₂ →+ Q₁) (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) (m : ℕ)
    (f : Γ(V.toScheme, ⊤)) :
    (kappa k sB u ι θ₂ m).appTop ((prVm k sB u θ₂ m).appTop f) =
      (prVm k sB u (ι.comp θ₂) m).appTop f := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, kappa_fst]

private theorem kappa_mono (ι : Q₂ →+ Q₁) (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) (m : ℕ)
    (q : Q₂) :
    (kappa k sB u ι θ₂ m).appTop (monoM k sB u θ₂ m q) = monoM k sB u (ι.comp θ₂) m (ι q) := by
  unfold monoM
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, kappa_snd, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]
  congr 1
  have h3 := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k ι)))
    (AddMonoidAlgebra.of' k Q₂ q)
  have h4 : (Scheme.Hom.appTop (jSpec k ι)) ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q₂))).inv
      (AddMonoidAlgebra.of' k Q₂ q)) =
      (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q₁))).inv
        (AddMonoidAlgebra.mapDomainRingHom k ι (AddMonoidAlgebra.of' k Q₂ q)) := h3.symm
  rw [h4]
  congr 1
  simp [AddMonoidAlgebra.of'_apply]

private theorem kappa_coord (ι : Q₂ →+ Q₁) (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) (m : ℕ)
    (j : ULift.{u} (Fin m)) :
    (kappa k sB u ι θ₂ m).appTop (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ₂)) j) =
      AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) (ι.comp θ₂))) j :=
  AffineSpace.map_appTop_coord _ j

/-- Flatness of `Γ(V)` over `k[ℕ^r]` from smoothness of `u`. -/
private theorem flat_of_smooth_toSpecΓ {R : Type u} [CommRing R] {V : Scheme.{u}} [IsAffine V]
    (φ : R →+* Γ(V, ⊤))
    (hs : Smooth (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ))) : φ.Flat := by
  haveI : Flat (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) := inferInstance
  haveI : IsIso V.toSpecΓ := inferInstance
  haveI : Flat (Spec.map (CommRingCat.ofHom φ)) := by
    have e : Spec.map (CommRingCat.ofHom φ) =
        inv V.toSpecΓ ≫ (V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) := by simp
    rw [e]; infer_instance
  rw [HasRingHomProperty.Spec_iff (P := @Flat)] at this
  exact this

private theorem map_tensor_injective {R T K₀ K : Type*} [CommRing R] [CommRing T] [CommRing K₀]
    [CommRing K] [Algebra R T] [Algebra R K₀] [Algebra R K] [Module.Flat R T]
    (j : K₀ →ₐ[R] K) (hj : Function.Injective j) :
    Function.Injective (Algebra.TensorProduct.map (AlgHom.id R T) j) := by
  have h : ⇑(Algebra.TensorProduct.map (AlgHom.id R T) j) =
      ⇑(LinearMap.lTensor T j.toLinearMap) := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp [hx, hy]
  rw [h]
  exact Module.Flat.lTensor_preserves_injective_linearMap _ hj

/-- The affine model is generated by the functions of `V`, the monomials and the coordinates. -/
private theorem model_gens_top (hV : IsAffineOpen V) {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) :
    IsAffine (Mdl k sB u θ m) ∧
    Subring.closure (Set.range (prVm k sB u θ m).appTop ∪ Set.range (monoM k sB u θ m) ∪
      Set.range (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ)))) = ⊤ := by
  obtain ⟨hAff, -, hgen⟩ :=
    IsAffineOpen.coordinateRing_affineSpace_pullback sB hV (fun i : ULift.{u} (Fin r) => u i.down)
      θ (ULift.{u} (Fin m))
  refine ⟨hAff, ?_⟩
  refine eq_top_iff.2 (le_of_eq_of_le hgen.symm (Subring.closure_le.2 ?_))
  rintro x (((⟨c, rfl⟩ | ⟨f, rfl⟩) | ⟨q, rfl⟩) | ⟨l, rfl⟩)
  · refine Subring.subset_closure (Or.inl (Or.inl ⟨((Scheme.ΓSpecIso (.of k)).inv ≫
      (V.ι ≫ sB).appTop).hom c, ?_⟩))
    have e : (prVm k sB u θ m ≫ V.ι ≫ sB).appTop =
        (V.ι ≫ sB).appTop ≫ (prVm k sB u θ m).appTop := Scheme.Hom.comp_appTop _ _
    symm
    show (((Scheme.ΓSpecIso (.of k)).inv ≫ (prVm k sB u θ m ≫ V.ι ≫ sB).appTop).hom c) = _
    rw [e]
    rfl
  · exact Subring.subset_closure (Or.inl (Or.inl ⟨f, rfl⟩))
  · exact Subring.subset_closure (Or.inl (Or.inr ⟨q, rfl⟩))
  · exact Subring.subset_closure (Or.inr ⟨l, rfl⟩)

set_option maxHeartbeats 4000000 in
/-- The map of models induced by an injection `ι : Q₂ → Q₁` is injective on functions. -/
private theorem kappa_appTop_injective (hV : IsAffineOpen V) (hsm : Smooth (aV k sB u))
    (ι : Q₂ →+ Q₁) (hι : Function.Injective ι)
    (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) (m : ℕ) :
    Function.Injective (kappa k sB u ι θ₂ m).appTop := by
  classical
  haveI : IsAffine V.toScheme := hV
  let φ : AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ) →+* Γ(V.toScheme, ⊤) :=
    MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
      fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)
  letI inst1 : Algebra (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) Γ(V.toScheme, ⊤) :=
    φ.toAlgebra
  letI inst2 : Algebra (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) (AddMonoidAlgebra k Q₁) :=
    (AddMonoidAlgebra.mapDomainRingHom k (ι.comp θ₂)).toAlgebra
  letI inst3 : Algebra (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) (AddMonoidAlgebra k Q₂) :=
    (AddMonoidAlgebra.mapDomainRingHom k θ₂).toAlgebra
  haveI hflat : Module.Flat (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) Γ(V.toScheme, ⊤) :=
    RingHom.flat_algebraMap_iff.1 (flat_of_smooth_toSpecΓ φ hsm)
  obtain ⟨-, ⟨eM₁, hpr₁, hmono₁, hcoord₁⟩, -⟩ :=
    IsAffineOpen.coordinateRing_affineSpace_pullback sB hV (fun i : ULift.{u} (Fin r) => u i.down)
      (ι.comp θ₂) (ULift.{u} (Fin m))
  obtain ⟨-, ⟨eM₂, hpr₂, hmono₂, hcoord₂⟩, -⟩ :=
    IsAffineOpen.coordinateRing_affineSpace_pullback sB hV (fun i : ULift.{u} (Fin r) => u i.down)
      θ₂ (ULift.{u} (Fin m))
  let jA : AddMonoidAlgebra k Q₂ →ₐ[AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)]
      AddMonoidAlgebra k Q₁ :=
    { AddMonoidAlgebra.mapDomainRingHom k ι with
      commutes' := fun x => by
        show AddMonoidAlgebra.mapDomainRingHom k ι (AddMonoidAlgebra.mapDomainRingHom k θ₂ x) =
          AddMonoidAlgebra.mapDomainRingHom k (ι.comp θ₂) x
        rw [AddMonoidAlgebra.mapDomainRingHom_comp]
        rfl }
  have hjA : Function.Injective jA := fun x y h =>
    AddMonoidAlgebra.mapDomain_injective hι h
  let Φ := Algebra.TensorProduct.map
    (AlgHom.id (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) Γ(V.toScheme, ⊤)) jA
  have hΦ : Function.Injective Φ := map_tensor_injective jA hjA
  obtain ⟨-, hgen₂⟩ := model_gens_top k sB u hV θ₂ m
  have hpr₁' : ∀ f, eM₁ ((prVm k sB u (ι.comp θ₂) m).appTop f) = MvPolynomial.C (f ⊗ₜ 1) := hpr₁
  have hpr₂' : ∀ f, eM₂ ((prVm k sB u θ₂ m).appTop f) = MvPolynomial.C (f ⊗ₜ 1) := hpr₂
  have hmono₁' : ∀ q, eM₁ (monoM k sB u (ι.comp θ₂) m q) =
      MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.of' k Q₁ q) := hmono₁
  have hmono₂' : ∀ q, eM₂ (monoM k sB u θ₂ m q) =
      MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.of' k Q₂ q) := hmono₂
  have hcoord₁' : ∀ l, eM₁ (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) (ι.comp θ₂))) l)
      = MvPolynomial.X l := hcoord₁
  have hcoord₂' : ∀ l, eM₂ (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ₂)) l)
      = MvPolynomial.X l := hcoord₂
  let Φr : Γ(V.toScheme, ⊤) ⊗[AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)] AddMonoidAlgebra k Q₂
      →+* Γ(V.toScheme, ⊤) ⊗[AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)]
        AddMonoidAlgebra k Q₁ := Φ.toRingHom
  have hΦr : Function.Injective Φr := hΦ
  have key : (eM₁.toRingHom).comp (kappa k sB u ι θ₂ m).appTop.hom =
      (MvPolynomial.map Φr).comp eM₂.toRingHom := by
    refine RingHom.eq_of_eqOn_set_dense hgen₂ ?_
    rintro x ((⟨f, rfl⟩ | ⟨q, rfl⟩) | ⟨l, rfl⟩)
    · show eM₁ ((kappa k sB u ι θ₂ m).appTop ((prVm k sB u θ₂ m).appTop f)) =
        MvPolynomial.map Φr (eM₂ ((prVm k sB u θ₂ m).appTop f))
      rw [kappa_prV, hpr₁', hpr₂', MvPolynomial.map_C]
      simp [Φr, Φ]
    · show eM₁ ((kappa k sB u ι θ₂ m).appTop (monoM k sB u θ₂ m q)) =
        MvPolynomial.map Φr (eM₂ (monoM k sB u θ₂ m q))
      rw [kappa_mono, hmono₁', hmono₂', MvPolynomial.map_C]
      simp [Φr, Φ, jA, AddMonoidAlgebra.of'_apply]
    · show eM₁ ((kappa k sB u ι θ₂ m).appTop
          (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ₂)) l)) =
        MvPolynomial.map Φr (eM₂ (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ₂)) l))
      rw [kappa_coord, hcoord₁', hcoord₂', MvPolynomial.map_X]
  intro x y hxy
  apply eM₂.injective
  apply MvPolynomial.map_injective Φr hΦr
  have h1 : eM₁ ((kappa k sB u ι θ₂ m).appTop x) = MvPolynomial.map Φr (eM₂ x) :=
    DFunLike.congr_fun key x
  have h2 : eM₁ ((kappa k sB u ι θ₂ m).appTop y) = MvPolynomial.map Φr (eM₂ y) :=
    DFunLike.congr_fun key y
  exact h1.symm.trans ((congrArg eM₁ hxy).trans h2)

private theorem monoM_add {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) (q q' : Q) :
    monoM k sB u θ m (q + q') = monoM k sB u θ m q * monoM k sB u θ m q' := by
  unfold monoM
  have : AddMonoidAlgebra.of' k Q (q + q') = AddMonoidAlgebra.of' k Q q * AddMonoidAlgebra.of' k Q q' := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]
  rw [this, map_mul, map_mul]

private theorem monoM_zero {Q : Type u} [AddCommMonoid Q]
    (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) : monoM k sB u θ m 0 = 1 := by
  unfold monoM
  have : AddMonoidAlgebra.of' k Q 0 = 1 := rfl
  rw [this, map_one, map_one]

/-- The degree-zero part of the ring of functions of the model for `χ` is the image of the ring of
functions of the model for `ker χ`. -/
private theorem kappa_invariants [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N]
    [Finite N] (hV : IsAffineOpen V) (ι : Q₂ →+ Q₁) (χ : Q₁ →+ N)
    (hker : ∀ q, χ q = 0 ↔ q ∈ Set.range ι)
    (θ₂ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q₂) (m : ℕ) (g : Mdl k sB u (ι.comp θ₂) m ⟶ B)
    (hg : g = prVm k sB u (ι.comp θ₂) m ≫ V.ι)
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (g ≫ sB))]
    (hact : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := Over.mk (g ≫ sB))).left ≫ prVm k sB u (ι.comp θ₂) m =
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (Over.mk (g ≫ sB))).left ≫ prVm k sB u (ι.comp θ₂) m)
    (hχm : ∀ q : Q₁, monoM k sB u (ι.comp θ₂) m q ∈
      homogeneousSections (χ q) (Over.mk (g ≫ sB)) ⊤)
    (hz : ∀ j : ULift.{u} (Fin m),
      AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) (ι.comp θ₂))) j ∈
        homogeneousSections (0 : N) (Over.mk (g ≫ sB)) ⊤) :
    (∀ y, (kappa k sB u ι θ₂ m).appTop y ∈ homogeneousSections (0 : N) (Over.mk (g ≫ sB)) ⊤) ∧
    (∀ x ∈ homogeneousSections (0 : N) (Over.mk (g ≫ sB)) ⊤,
      ∃ y, (kappa k sB u ι θ₂ m).appTop y = x) := by
  classical
  haveI := SliceAux.hasRoots k N
  obtain ⟨inst𝒜, -⟩ := exists_gradedRing_homogeneousSections (M := N) (Over.mk (g ≫ sB))
  let 𝒜 : N → AddSubgroup Γ((Over.mk (g ≫ sB)).left, ⊤) :=
    fun χ => homogeneousSections χ (Over.mk (g ≫ sB)) ⊤
  haveI : GradedRing 𝒜 := inst𝒜
  have hpv : ∀ f, (prVm k sB u (ι.comp θ₂) m).appTop f ∈ 𝒜 0 := fun f =>
    mem_homogeneousSections_zero_of_comp_eq (X := Over.mk (g ≫ sB)) _ hact f
  have hmul0 : ∀ a ∈ 𝒜 0, ∀ b ∈ 𝒜 0, a * b ∈ 𝒜 0 := fun a ha b hb => by
    simpa using SetLike.mul_mem_graded ha hb
  have hone0 : (1 : Γ((Over.mk (g ≫ sB)).left, ⊤)) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
  let S0 : Subring Γ((Over.mk (g ≫ sB)).left, ⊤) :=
    { carrier := (𝒜 0 : Set _)
      mul_mem' := fun {a b} ha hb => hmul0 a ha b hb
      one_mem' := hone0
      add_mem' := fun {a b} ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      neg_mem' := fun {a} ha => neg_mem ha }
  obtain ⟨-, hgen₂⟩ := model_gens_top k sB u hV θ₂ m
  obtain ⟨-, hgen₁⟩ := model_gens_top k sB u hV (ι.comp θ₂) m
  refine ⟨fun y => ?_, fun x hx => ?_⟩
  · have hle : Subring.closure (Set.range (prVm k sB u θ₂ m).appTop ∪
        Set.range (monoM k sB u θ₂ m) ∪
        Set.range (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ₂)))) ≤
        S0.comap (kappa k sB u ι θ₂ m).appTop.hom := by
      rw [Subring.closure_le]
      rintro _ ((⟨f, rfl⟩ | ⟨q, rfl⟩) | ⟨j, rfl⟩)
      · show (kappa k sB u ι θ₂ m).appTop ((prVm k sB u θ₂ m).appTop f) ∈ 𝒜 0
        rw [kappa_prV]; exact hpv f
      · show (kappa k sB u ι θ₂ m).appTop (monoM k sB u θ₂ m q) ∈ 𝒜 0
        rw [kappa_mono]
        have := hχm (ι q)
        rwa [(hker (ι q)).2 ⟨q, rfl⟩] at this
      · show (kappa k sB u ι θ₂ m).appTop (AffineSpace.coord _ j) ∈ 𝒜 0
        rw [kappa_coord]; exact hz j
    rw [hgen₂] at hle
    exact hle (Subring.mem_top y)
  · let Z : Submonoid Γ(Mdl k sB u (ι.comp θ₂) m, ⊤) := Submonoid.closure
      (Set.range (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) (ι.comp θ₂)))))
    let Z₂ : Submonoid Γ(Mdl k sB u θ₂ m, ⊤) := Submonoid.closure
      (Set.range (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ₂))))
    have hZ : ∀ z ∈ Z, z ∈ 𝒜 0 ∧ ∃ z₀ ∈ Z₂, (kappa k sB u ι θ₂ m).appTop z₀ = z := by
      intro z hz
      induction hz using Submonoid.closure_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        exact ⟨hz j, AffineSpace.coord _ j, Submonoid.subset_closure ⟨j, rfl⟩, kappa_coord ..⟩
      | one => exact ⟨hone0, 1, one_mem _, map_one _⟩
      | mul a b _ _ ha hb =>
        obtain ⟨ha0, a₀, ha₀, hae⟩ := ha
        obtain ⟨hb0, b₀, hb₀, hbe⟩ := hb
        exact ⟨hmul0 _ ha0 _ hb0, a₀ * b₀, mul_mem ha₀ hb₀, by rw [map_mul, hae, hbe]⟩
    let Mon : Set Γ(Mdl k sB u (ι.comp θ₂) m, ⊤) := {y | ∃ (t : Γ(V.toScheme, ⊤)) (q : Q₁)
      (z : Γ(Mdl k sB u (ι.comp θ₂) m, ⊤)), z ∈ Z ∧
      y = (prVm k sB u (ι.comp θ₂) m).appTop t * monoM k sB u (ι.comp θ₂) m q * z}
    have hMonmul : ∀ a ∈ Mon, ∀ b ∈ Mon, a * b ∈ Mon := by
      rintro _ ⟨t, q, z, hz, rfl⟩ _ ⟨t', q', z', hz', rfl⟩
      refine ⟨t * t', q + q', z * z', mul_mem hz hz', ?_⟩
      rw [map_mul, monoM_add]
      ring
    let S' : Subring Γ(Mdl k sB u (ι.comp θ₂) m, ⊤) :=
      { carrier := (AddSubgroup.closure Mon : Set _)
        mul_mem' := by
          intro a b ha hb
          induction ha using AddSubgroup.closure_induction with
          | mem a ha =>
            induction hb using AddSubgroup.closure_induction with
            | mem b hb => exact AddSubgroup.subset_closure (hMonmul a ha b hb)
            | zero => simp
            | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
            | neg b _ hb => rw [mul_neg]; exact neg_mem hb
          | zero => simp
          | add a c _ _ ha hc => rw [add_mul]; exact add_mem ha hc
          | neg a _ ha => rw [neg_mul]; exact neg_mem ha
        one_mem' := AddSubgroup.subset_closure (show (1 : Γ(Mdl k sB u (ι.comp θ₂) m, ⊤)) ∈ Mon from
          ⟨1, 0, 1, one_mem _, by rw [map_one, monoM_zero]; simp⟩)
        add_mem' := fun {a b} ha hb => add_mem ha hb
        zero_mem' := zero_mem _
        neg_mem' := fun {a} ha => neg_mem ha }
    have hS' : ∀ y, y ∈ AddSubgroup.closure Mon := by
      intro y
      have hle : Subring.closure (Set.range (prVm k sB u (ι.comp θ₂) m).appTop ∪
          Set.range (monoM k sB u (ι.comp θ₂) m) ∪
          Set.range (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) (ι.comp θ₂))))) ≤
          S' := by
        rw [Subring.closure_le]
        have hmem : ∀ y ∈ Mon, y ∈ S' := fun y hy => AddSubgroup.subset_closure hy
        rintro _ ((⟨f, rfl⟩ | ⟨q, rfl⟩) | ⟨j, rfl⟩)
        · exact hmem _ ⟨f, 0, 1, one_mem _, by rw [monoM_zero]; simp⟩
        · exact hmem _ ⟨1, q, 1, one_mem _, by rw [map_one]; simp⟩
        · exact hmem _ ⟨1, 0, AffineSpace.coord _ j,
            Submonoid.subset_closure ⟨j, rfl⟩, by rw [map_one, monoM_zero]; simp⟩
      rw [hgen₁] at hle
      exact hle (Subring.mem_top y)
    have hproj : ∀ y, GradedRing.proj 𝒜 0 y ∈ (kappa k sB u ι θ₂ m).appTop.hom.range := by
      intro y
      have hy := hS' y
      induction hy using AddSubgroup.closure_induction with
      | mem y hy =>
        obtain ⟨t, q, z, hzZ, rfl⟩ := hy
        obtain ⟨hz0, z₀, hz₀, hz₀e⟩ := hZ z hzZ
        by_cases hq : χ q = 0
        · obtain ⟨q₂, rfl⟩ := (hker q).1 hq
          have hmq : monoM k sB u (ι.comp θ₂) m (ι q₂) ∈ 𝒜 0 := by
            have := hχm (ι q₂)
            rwa [hq] at this
          have hy0 := hmul0 _ (hmul0 _ (hpv t) _ hmq) _ hz0
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hy0]
          refine ⟨(prVm k sB u θ₂ m).appTop t * monoM k sB u θ₂ m q₂ * z₀, ?_⟩
          show (kappa k sB u ι θ₂ m).appTop _ = _
          rw [map_mul, map_mul, kappa_prV, kappa_mono, hz₀e]
        · have hy1 : (prVm k sB u (ι.comp θ₂) m).appTop t * monoM k sB u (ι.comp θ₂) m q * z ∈
              𝒜 (χ q) := by
            have := SetLike.mul_mem_graded (SetLike.mul_mem_graded (hpv t) (hχm q)) hz0
            simpa using this
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hy1 hq]
          exact zero_mem _
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | neg a _ ha => rw [map_neg]; exact neg_mem ha
    have := hproj x
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx] at this
    exact this

end Model

section Luna

private theorem ringEquiv_formallyEtale' {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    (e : A →+* B).FormallyEtale := by
  letI := (e : A →+* B).toAlgebra
  show (algebraMap A B).FormallyEtale
  rw [RingHom.formallyEtale_algebraMap]
  exact Algebra.FormallyEtale.of_equiv (R := A) (A := A) (B := B) { e with commutes' := fun _ => rfl }

/-- Étaleness at a prime transports along compatible ring isomorphisms. -/
private theorem isEtaleAt_transport {R₁ R₂ R₁' R₂' : Type*} [CommRing R₁] [CommRing R₂]
    [CommRing R₁'] [CommRing R₂'] (e₂ : R₂ ≃+* R₂') (e₁ : R₁ ≃+* R₁') [Algebra R₂ R₁]
    [Algebra R₂' R₁']
    (hcompat : ∀ r, e₁ (algebraMap R₂ R₁ r) = algebraMap R₂' R₁' (e₂ r))
    (P' : Ideal R₁') [P'.IsPrime] (h : Algebra.IsEtaleAt R₂' P') :
    letI : (P'.comap (e₁ : R₁ →+* R₁')).IsPrime := Ideal.comap_isPrime _ _
    Algebra.IsEtaleAt R₂ (P'.comap (e₁ : R₁ →+* R₁')) := by
  letI : (P'.comap (e₁ : R₁ →+* R₁')).IsPrime := Ideal.comap_isPrime _ _
  set P := P'.comap (e₁ : R₁ →+* R₁') with hP
  have hM : Submonoid.map e₁.toMonoidHom P.primeCompl = P'.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, hP, Ideal.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨e₁.symm x, by simpa using hx, by simp⟩
  let eL : Localization.AtPrime P ≃+* Localization.AtPrime P' :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime P) (Localization.AtPrime P') e₁ hM
  have heL : ∀ x, eL (algebraMap R₁ (Localization.AtPrime P) x) =
      algebraMap R₁' (Localization.AtPrime P') (e₁ x) :=
    fun x => IsLocalization.ringEquivOfRingEquiv_eq hM x
  have h' : (algebraMap R₂' (Localization.AtPrime P')).FormallyEtale :=
    RingHom.formallyEtale_algebraMap.2 h
  have key : algebraMap R₂ (Localization.AtPrime P) =
      (eL.symm : Localization.AtPrime P' →+* Localization.AtPrime P).comp
        ((algebraMap R₂' (Localization.AtPrime P')).comp (e₂ : R₂ →+* R₂')) := by
    ext r
    change algebraMap R₂ (Localization.AtPrime P) r =
      eL.symm (algebraMap R₂' (Localization.AtPrime P') (e₂ r))
    rw [eq_comm, RingEquiv.symm_apply_eq,
      IsScalarTower.algebraMap_apply R₂ R₁ (Localization.AtPrime P),
      heL, hcompat, IsScalarTower.algebraMap_apply R₂' R₁' (Localization.AtPrime P')]
  rw [Algebra.IsEtaleAt, ← RingHom.formallyEtale_algebraMap, key]
  exact ((ringEquiv_formallyEtale' e₂).comp h').comp (ringEquiv_formallyEtale' eL.symm)

private theorem exists_basicOpen_etale_of_isEtaleAt {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (F : X ⟶ Y) (hft : F.appTop.hom.FiniteType) [IsNoetherianRing Γ(Y, ⊤)]
    (P : Ideal Γ(X, ⊤)) [P.IsPrime]
    (hE : letI := F.appTop.hom.toAlgebra; Algebra.IsEtaleAt Γ(Y, ⊤) P) :
    ∃ g : Γ(X, ⊤), g ∉ P ∧ Etale ((X.basicOpen g).ι ≫ F) := by
  letI aXY : Algebra Γ(Y, ⊤) Γ(X, ⊤) := F.appTop.hom.toAlgebra
  haveI : Algebra.FiniteType Γ(Y, ⊤) Γ(X, ⊤) := RingHom.finiteType_algebraMap.1 hft
  haveI : Algebra.FinitePresentation Γ(Y, ⊤) Γ(X, ⊤) :=
    Algebra.FinitePresentation.of_finiteType.1 this
  haveI hE' : Algebra.IsEtaleAt Γ(Y, ⊤) P := hE
  obtain ⟨g, hg, het⟩ := Algebra.exists_etale_of_isEtaleAt (R := Γ(Y, ⊤)) P
  refine ⟨g, hg, ?_⟩
  haveI : IsAffine (X.basicOpen g) := (isAffineOpen_top X).basicOpen g
  let S := Γ((X.basicOpen g).toScheme, ⊤)
  haveI hloc : IsLocalization.Away g S := Γ_restrict_isLocalization X g
  letI aXS : Algebra Γ(X, ⊤) S := (X.basicOpen g).ι.appTop.hom.toAlgebra
  letI aYS : Algebra Γ(Y, ⊤) S := (F.appTop ≫ (X.basicOpen g).ι.appTop).hom.toAlgebra
  haveI : IsScalarTower Γ(Y, ⊤) Γ(X, ⊤) S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : Localization.Away g ≃ₐ[Γ(X, ⊤)] S := IsLocalization.algEquiv (Submonoid.powers g) _ _
  haveI : Algebra.Etale Γ(Y, ⊤) S :=
    Algebra.Etale.of_equiv (e.restrictScalars Γ(Y, ⊤))
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]
  rw [Scheme.Hom.comp_appTop]
  exact RingHom.etale_algebraMap.2 this

private theorem finiteType_fixedPoints' {k H M : Type*} [Field k] [Group H] [Finite H]
    [CommRing M] [Algebra k M] [Algebra.FiniteType k M] [MulSemiringAction H M]
    [SMulCommClass H k M] : Algebra.FiniteType k (FixedPoints.subalgebra k M H) := by
  haveI := Module.Finite.fixedPoints_subalgebra (R := k) (A := M) (G := H)
  exact ⟨fg_of_fg_of_fg k (FixedPoints.subalgebra k M H) M Algebra.FiniteType.out
    (Module.finite_def.1 inferInstance) Subtype.val_injective⟩

private theorem closedPoint_mem_basicOpen {k : Type u} [Field k] (s : Γ(Spec (.of k), ⊤))
    (h : (Scheme.ΓSpecIso (.of k)).hom s ≠ 0) :
    IsLocalRing.closedPoint k ∈ (Spec (.of k)).basicOpen s := by
  have e : s = (Scheme.ΓSpecIso (.of k)).inv ((Scheme.ΓSpecIso (.of k)).hom s) := by simp
  rw [e, basicOpen_eq_of_affine]
  show IsLocalRing.closedPoint k ∈ PrimeSpectrum.basicOpen ((Scheme.ΓSpecIso (.of k)).hom s)
  rw [PrimeSpectrum.mem_basicOpen]
  intro hmem
  apply h
  have : (Scheme.ΓSpecIso (.of k)).hom s ∈ IsLocalRing.maximalIdeal k := hmem
  rwa [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot] at this

private theorem mem_basicOpen_of_evalAt_ne_zero {k : Type u} [Field k]
    (X : Over (Spec (.of k))) (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) (a : Γ(X.left, ⊤))
    (h : SliceAux.evalAt X z a ≠ 0) : z.left (IsLocalRing.closedPoint k) ∈ X.left.basicOpen a := by
  have h1 : IsLocalRing.closedPoint k ∈ z.left ⁻¹ᵁ X.left.basicOpen a := by
    rw [Scheme.preimage_basicOpen_top]
    exact closedPoint_mem_basicOpen _ h
  exact h1

open SliceAux Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms in
open scoped MonObj Pointwise in
set_option maxHeartbeats 2000000 in
/-- **Étale quotient maps (Luna).** An equivariant morphism of affine finite-type `H`-schemes
which is étale near a fixed point induces a morphism of the good quotients which is étale on a
neighbourhood of the image of the fixed point. The quotients are given by their rings of
functions: `π.appTop` is injective with range the invariants. -/
private theorem luna_scheme {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    [IsAlgClosed k] [CharZero k] [Finite N]
    {X Y : Over (Spec (.of k))} [ModObj (Hs k N) X] [ModObj (Hs k N) Y] (φ : X ⟶ Y)
    [IsModHom (Hs k N) φ] [IsAffine X.left] [IsAffine Y.left]
    (hXf : letI := kAlg X; Algebra.FiniteType k Γ(X.left, ⊤))
    (hYf : letI := kAlg Y; Algebra.FiniteType k Γ(Y.left, ⊤))
    (z : 𝟙_ (Over (Spec (.of k))) ⟶ X) (hz : ∀ h : Pts k N, z ≫ sig X h = z)
    (U : X.left.Opens) (hzU : z.left (IsLocalRing.closedPoint k) ∈ U)
    (hU : Etale (U.ι ≫ φ.left))
    {QX QY : Scheme.{u}} [IsAffine QX] [IsAffine QY] (πX : X.left ⟶ QX) (πY : Y.left ⟶ QY)
    (F : QX ⟶ QY) (hF : πX ≫ F = φ.left ≫ πY)
    (hX : Function.Injective πX.appTop ∧
      Set.range πX.appTop = (homogeneousSections (0 : N) X ⊤ : Set Γ(X.left, ⊤)))
    (hY : Function.Injective πY.appTop ∧
      Set.range πY.appTop = (homogeneousSections (0 : N) Y ⊤ : Set Γ(Y.left, ⊤))) :
    ∃ g : Γ(QX, ⊤), πX (z.left (IsLocalRing.closedPoint k)) ∈ QX.basicOpen g ∧
      Etale ((QX.basicOpen g).ι ≫ F) := by
  classical
  haveI hroots := hasRoots k N
  haveI : Finite (Pts k N) := finite_pts
  letI kA := kAlg X
  letI kB := kAlg Y
  letI aBA : Algebra Γ(Y.left, ⊤) Γ(X.left, ⊤) := φ.left.appTop.hom.toAlgebra
  letI actA := actOf (N := N) X
  letI actB := actOf (N := N) Y
  haveI sA := smulCommClass_actOf (N := N) X
  haveI sB := smulCommClass_actOf (N := N) Y
  haveI hXf' : Algebra.FiniteType k Γ(X.left, ⊤) := hXf
  haveI hYf' : Algebra.FiniteType k Γ(Y.left, ⊤) := hYf
  haveI : IsScalarTower k Γ(Y.left, ⊤) Γ(X.left, ⊤) := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    show ((Scheme.ΓSpecIso (.of k)).inv ≫ X.hom.appTop).hom c =
      φ.left.appTop.hom (((Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appTop).hom c)
    have hw : φ.left ≫ Y.hom = X.hom := Over.w φ
    rw [← hw, Scheme.Hom.comp_appTop]
    rfl
  have hequiv : ∀ (h : Pts k N) (b : Γ(Y.left, ⊤)),
      algebraMap Γ(Y.left, ⊤) Γ(X.left, ⊤) (h • b) =
        h • algebraMap Γ(Y.left, ⊤) Γ(X.left, ⊤) b := by
    intro h b
    show φ.left.appTop.hom (rho Y h⁻¹ b) = rho X h⁻¹ (φ.left.appTop.hom b)
    exact (rho_hom φ h⁻¹ b).symm
  haveI hpr : (RingHom.ker (evalAt X z)).IsPrime := RingHom.ker_isPrime _
  let χ := evalAt X z
  have hχs : Function.Surjective χ := fun c => ⟨algebraMap k _ c, evalAt_algebraMap X z c⟩
  haveI hmax : (RingHom.ker χ).IsMaximal := RingHom.ker_isMaximal_of_surjective χ hχs
  have hχρ : ∀ (h : Pts k N) (a : Γ(X.left, ⊤)), χ (rho X h a) = χ a := by
    intro h a
    have := congrArg (fun f => f.left.appTop.hom a) (hz h)
    simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
      RingHom.comp_apply] at this
    show (Scheme.ΓSpecIso (.of k)).hom (z.left.appTop (rho X h a)) =
      (Scheme.ΓSpecIso (.of k)).hom (z.left.appTop a)
    exact congrArg _ this
  have hm : ∀ h : Pts k N, h • RingHom.ker χ = RingHom.ker χ := by
    intro h
    ext a
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    show χ (rho X (h⁻¹)⁻¹ a) = 0 ↔ χ a = 0
    rw [hχρ]
  haveI hEt' : Algebra.IsEtaleAt Γ(Y.left, ⊤) (RingHom.ker χ) := isEtaleAt_of_nhd φ z U hzU hU
  have hL := Algebra.isEtaleAt_fixedPoints_comap (k := k) (H := Pts k N) (A := Γ(X.left, ⊤))
    (B := Γ(Y.left, ⊤)) hequiv (RingHom.ker χ) hm
  letI hAlgQP : Algebra (FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N))
      (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N)) :=
    (RingHom.codRestrict
      ((algebraMap Γ(Y.left, ⊤) Γ(X.left, ⊤)).comp
        (FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N)).val.toRingHom)
      (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N)) fun b h => by
        simp [← hequiv, FixedPoints.mem_subalgebra.1 b.2 h]).toAlgebra
  have hmemA : ∀ y, πX.appTop y ∈ FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N) := fun y =>
    (mem_hom_zero_iff_fixed (N := N) X _).1 (by
      have : πX.appTop y ∈ Set.range πX.appTop := ⟨y, rfl⟩
      rw [hX.2] at this; exact this)
  have hmemB : ∀ y, πY.appTop y ∈ FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N) := fun y =>
    (mem_hom_zero_iff_fixed (N := N) Y _).1 (by
      have : πY.appTop y ∈ Set.range πY.appTop := ⟨y, rfl⟩
      rw [hY.2] at this; exact this)
  let ρA : Γ(QX, ⊤) →+* FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N) :=
    (πX.appTop.hom).codRestrict _ hmemA
  let ρB : Γ(QY, ⊤) →+* FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N) :=
    (πY.appTop.hom).codRestrict _ hmemB
  have hρA : Function.Bijective ρA := ⟨fun a b h => hX.1 (congrArg Subtype.val h), fun a => by
    obtain ⟨y, hy⟩ : (a : Γ(X.left, ⊤)) ∈ Set.range πX.appTop := by
      rw [hX.2]; exact (mem_hom_zero_iff_fixed (N := N) X _).2 a.2
    exact ⟨y, Subtype.ext hy⟩⟩
  have hρB : Function.Bijective ρB := ⟨fun a b h => hY.1 (congrArg Subtype.val h), fun a => by
    obtain ⟨y, hy⟩ : (a : Γ(Y.left, ⊤)) ∈ Set.range πY.appTop := by
      rw [hY.2]; exact (mem_hom_zero_iff_fixed (N := N) Y _).2 a.2
    exact ⟨y, Subtype.ext hy⟩⟩
  let eA := RingEquiv.ofBijective ρA hρA
  let eB := RingEquiv.ofBijective ρB hρB
  letI aQQ : Algebra Γ(QY, ⊤) Γ(QX, ⊤) := F.appTop.hom.toAlgebra
  have hcompat : ∀ r : Γ(QY, ⊤), eA (algebraMap Γ(QY, ⊤) Γ(QX, ⊤) r) =
      algebraMap (FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N))
        (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N)) (eB r) := by
    intro r
    apply Subtype.ext
    have h := congrArg (fun m : X.left ⟶ QY => m.appTop.hom r) hF
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h
  haveI hP'prime : (Ideal.comap (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N)).val
      (RingHom.ker χ)).IsPrime := Ideal.comap_isPrime _ _
  have hT := isEtaleAt_transport (R₂ := Γ(QY, ⊤)) (R₁ := Γ(QX, ⊤)) eB eA hcompat _ hL
  haveI : Algebra.FiniteType k (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N)) :=
    finiteType_fixedPoints'
  haveI hfB : Algebra.FiniteType k (FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N)) :=
    finiteType_fixedPoints'
  haveI : IsScalarTower k (FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N))
      (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N)) :=
    IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
      show algebraMap k Γ(X.left, ⊤) c = algebraMap Γ(Y.left, ⊤) Γ(X.left, ⊤)
        (algebraMap k Γ(Y.left, ⊤) c)
      exact IsScalarTower.algebraMap_apply k Γ(Y.left, ⊤) Γ(X.left, ⊤) c)
  haveI : Algebra.FiniteType (FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N))
      (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N)) :=
    Algebra.FiniteType.of_restrictScalars_finiteType k _ _
  haveI : IsNoetherianRing (FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N)) :=
    Algebra.FiniteType.isNoetherianRing k _
  haveI : IsNoetherianRing Γ(QY, ⊤) := isNoetherianRing_of_ringEquiv _ eB.symm
  have hft : F.appTop.hom.FiniteType := by
    have hkey : F.appTop.hom = (eA.symm : _ →+* _).comp
        ((algebraMap (FixedPoints.subalgebra k Γ(Y.left, ⊤) (Pts k N))
          (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N))).comp (eB : _ →+* _)) := by
      ext r
      change F.appTop.hom r = eA.symm (algebraMap _ _ (eB r))
      rw [eq_comm, RingEquiv.symm_apply_eq]
      exact (hcompat r).symm
    rw [hkey]
    exact (RingHom.FiniteType.of_surjective _ eA.symm.surjective).comp
      ((RingHom.finiteType_algebraMap.2 inferInstance).comp
        (RingHom.FiniteType.of_surjective _ eB.surjective))
  obtain ⟨g, hgP, hgE⟩ := exists_basicOpen_etale_of_isEtaleAt F hft _ hT
  refine ⟨g, ?_, hgE⟩
  have hne : evalAt X z (πX.appTop g) ≠ 0 := fun h0 => hgP h0
  have hmem := mem_basicOpen_of_evalAt_ne_zero X z _ hne
  have : z.left (IsLocalRing.closedPoint k) ∈ πX ⁻¹ᵁ QX.basicOpen g := by
    rw [Scheme.preimage_basicOpen_top]; exact hmem
  exact this

end Luna

section Quot

open CategoryTheory.Limits

/-- The invariance of the structure morphism of an `H`-scheme under the action. -/
private theorem smul_comp_hom {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X] :
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ X.hom =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ X.hom :=
  (Over.w (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
    (X := X))).trans
    (Over.w (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X)).symm

/-- A good quotient of an affine `H`-scheme is affine. -/
private theorem isAffine_of_isGoodQuotient {k : Type u} [Field k] [CharZero k] {N : Type u}
    [AddCommGroup N] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X] [IsAffine X.left]
    {Y : Scheme.{u}} {q : X.left ⟶ Y} (hq : IsGoodQuotient N q) : IsAffine Y := by
  obtain ⟨Y', p', π', hp', hπ', hπp, hW⟩ :=
    exists_isGoodQuotient_isAffineHom_comp_eq N X.hom (smul_comp_hom X)
  haveI : IsAffine Y' := by
    have h := (hW ⊤ (isAffineOpen_top _)).1
    rw [Scheme.Hom.preimage_top] at h
    haveI : IsAffine (⊤ : Y'.Opens).toScheme := h
    exact IsAffine.of_isIso (Scheme.topIso Y').inv
  obtain ⟨g, hg, -⟩ := hπ'.existsUnique_comp_eq q hq.2.1
  obtain ⟨g', hg', -⟩ := hq.existsUnique_comp_eq π' hπ'.2.1
  have h1 : g ≫ g' = 𝟙 Y' := by
    obtain ⟨c, -, hc⟩ := hπ'.existsUnique_comp_eq π' hπ'.2.1
    exact (hc _ (by show π' ≫ (g ≫ g') = π'; rw [← Category.assoc, hg, hg'])).trans
      (hc _ (by show π' ≫ 𝟙 Y' = π'; exact Category.comp_id _)).symm
  have h2 : g' ≫ g = 𝟙 Y := by
    obtain ⟨c, -, hc⟩ := hq.existsUnique_comp_eq q hq.2.1
    exact (hc _ (by show q ≫ (g' ≫ g) = q; rw [← Category.assoc, hg', hg])).trans
      (hc _ (by show q ≫ 𝟙 Y = q; exact Category.comp_id _)).symm
  haveI : IsIso g' := ⟨g, h2, h1⟩
  exact IsAffine.of_isIso g'

/-- An affine `H`-scheme has an affine good quotient. -/
private theorem exists_affine_goodQuotient {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X] [IsAffine X.left] :
    ∃ (Y' : Scheme.{u}) (_ : IsAffine Y') (π' : X.left ⟶ Y'), IsGoodQuotient N π' := by
  obtain ⟨Y', p', π', hp', hπ', hπp, hW⟩ :=
    exists_isGoodQuotient_isAffineHom_comp_eq N X.hom (smul_comp_hom X)
  refine ⟨Y', ?_, π', hπ'⟩
  have h := (hW ⊤ (isAffineOpen_top _)).1
  rw [Scheme.Hom.preimage_top] at h
  haveI : IsAffine (⊤ : Y'.Opens).toScheme := h
  exact IsAffine.of_isIso (Scheme.topIso Y').inv

/-- The global sections of an affine good quotient are the invariants. -/
private theorem goodQuotient_appTop {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} [IsAffine Y] {π : X.left ⟶ Y} (hπ : IsGoodQuotient N π) :
    Function.Injective π.appTop ∧
      Set.range π.appTop = (homogeneousSections (0 : N) X ⊤ : Set Γ(X.left, ⊤)) :=
  hπ.2.2 ⊤ (isAffineOpen_top Y)

end Quot

section ModHom

open CategoryTheory.Limits TensorProduct

set_option maxHeartbeats 4000000 in
/-- The chart map `ψ` is equivariant for the action on the model through `χ`. -/
private theorem isModHom_psi {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {B S S' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {f : S ⟶ B}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    {ξ : S' ⟶ S}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (ξ ≫ f ≫ sB))]
    [hmodξ : IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ)]
    (hsmul : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := Over.mk (f ≫ sB))).left ≫ f =
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (Over.mk (f ≫ sB))).left ≫ f)
    {V : B.Opens} (hV : IsAffineOpen V) {r : ℕ} (u : Fin r → Γ(B, V)) {Q : Type u}
    [AddCommMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ) (χ : Q →+ N)
    (g : Mdl k sB u θ m ⟶ B) (hg : g = prVm k sB u θ m ≫ V.ι)
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (g ≫ sB))]
    (hMact : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := Over.mk (g ≫ sB))).left ≫ prVm k sB u θ m =
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (Over.mk (g ≫ sB))).left ≫ prVm k sB u θ m)
    (hMχ : ∀ q : Q, monoM k sB u θ m q ∈ homogeneousSections (χ q) (Over.mk (g ≫ sB)) ⊤)
    (hMz : ∀ j : ULift.{u} (Fin m),
      AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ)) j ∈
        homogeneousSections (0 : N) (Over.mk (g ≫ sB)) ⊤)
    (ψ : S' ⟶ Mdl k sB u θ m) (hψV : ψ ≫ g = ξ ≫ f)
    (hψχ : ∀ q : Q, ψ.appTop (monoM k sB u θ m q) ∈
      homogeneousSections (χ q) (Over.mk (ξ ≫ f ≫ sB)) ⊤)
    (hψz : ∀ j : ULift.{u} (Fin m),
      ψ.appTop (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ)) j) ∈
        homogeneousSections (0 : N) (Over.mk (ξ ≫ f ≫ sB)) ⊤) :
    IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (g ≫ sB)) ψ
        (by show ψ ≫ g ≫ sB = ξ ≫ f ≫ sB; rw [← Category.assoc, hψV, Category.assoc])) := by
  obtain ⟨hAff, hgen⟩ := model_gens_top k sB u hV θ m
  haveI : IsAffine (Over.mk (g ≫ sB)).left := hAff
  set G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)) with hG
  refine isModHom_of_forall_mem_homogeneousSections (M := N) _
    (Set.range (prVm k sB u θ m).appTop ∪ Set.range (monoM k sB u θ m) ∪
      Set.range (AffineSpace.coord (pullback (aV k sB u) (bQ k (r := r) θ)))) ?_ ?_
  · rw [eq_top_iff]
    refine le_of_eq_of_le hgen.symm (Subring.closure_mono ?_)
    exact Set.subset_union_right
  · rintro s ((⟨f₀, rfl⟩ | ⟨q, rfl⟩) | ⟨j, rfl⟩)
    · refine ⟨0, mem_homogeneousSections_zero_of_comp_eq (X := Over.mk (g ≫ sB)) _ hMact f₀, ?_⟩
      show (ψ.appTop) ((prVm k sB u θ m).appTop f₀) ∈ _
      have e : ψ.appTop ((prVm k sB u θ m).appTop f₀) = (ψ ≫ prVm k sB u θ m).appTop f₀ := by
        rw [Scheme.Hom.comp_appTop]; rfl
      rw [e]
      refine mem_homogeneousSections_zero_of_comp_eq (X := Over.mk (ξ ≫ f ≫ sB)) _ ?_ f₀
      rw [← cancel_mono V.ι]
      have hψV' : ψ ≫ prVm k sB u θ m ≫ V.ι = ξ ≫ f := by rw [← hg]; exact hψV
      have h1 := hmodξ.smul_hom
      have h1l := congrArg (·.left) h1
      simp only [Over.comp_left] at h1l
      have h2 : (G ◁ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ).left ≫
          (snd G (Over.mk (f ≫ sB))).left = (snd G (Over.mk (ξ ≫ f ≫ sB))).left ≫ ξ := by
        rw [← Over.comp_left]
        have := whiskerLeft_snd G (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB))
          (V := Over.mk (f ≫ sB)) ξ)
        rw [this]; rfl
      simp only [Category.assoc] at hψV' ⊢
      rw [hψV']
      have h1l' : (ModObj.smul (M := G) (X := Over.mk (ξ ≫ f ≫ sB))).left ≫ ξ =
          (G ◁ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ).left ≫
            (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left := h1l
      have h2' := congrArg (· ≫ f) h2
      simp only [Category.assoc] at h2'
      calc (ModObj.smul (M := G) (X := Over.mk (ξ ≫ f ≫ sB))).left ≫ ξ ≫ f
          = ((ModObj.smul (M := G) (X := Over.mk (ξ ≫ f ≫ sB))).left ≫ ξ) ≫ f :=
            (Category.assoc _ _ _).symm
        _ = ((G ◁ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ).left ≫
              (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left) ≫ f :=
            congrArg (· ≫ f) h1l'
        _ = (G ◁ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ).left ≫
              (ModObj.smul (M := G) (X := Over.mk (f ≫ sB))).left ≫ f := Category.assoc _ _ _
        _ = (G ◁ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ).left ≫
              (snd G (Over.mk (f ≫ sB))).left ≫ f :=
            congrArg (fun t => (G ◁ Over.homMk (U := Over.mk (ξ ≫ f ≫ sB))
              (V := Over.mk (f ≫ sB)) ξ).left ≫ t) hsmul
        _ = (snd G (Over.mk (ξ ≫ f ≫ sB))).left ≫ ξ ≫ f := h2'
    · exact ⟨χ q, hMχ q, hψχ q⟩
    · exact ⟨0, hMz j, hψz j⟩

end ModHom

section Inv

/-- `𝒪(S)` is a finitely generated `k`-algebra, for an affine log smooth `S`, without any
hypothesis on the base. -/
private theorem finiteType_appTop_noLFT {k : Type u} [Field k] {B S : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : S ⟶ B} {DS : S.IdealSheafData}
    (hS : IsLogSmoothOver sB DB f DS) [IsAffine S] :
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ sB).appTop).hom.FiniteType := by
  have h := hS.finiteType_sections' ⟨⊤, isAffineOpen_top S⟩
  letI := Mori.sectionAlgebra (f ≫ sB) (⊤ : S.Opens)
  have h2 : (algebraMap k Γ(S, (⊤ : S.Opens))).FiniteType := RingHom.finiteType_algebraMap.2 h
  have e1 : (f ≫ sB).appLE ⊤ ⊤ (by simp) = (f ≫ sB).appTop := by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  have e2 : algebraMap k Γ(S, (⊤ : S.Opens)) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ sB).appTop).hom := by
    rw [← e1]
    rfl
  rw [← e2]
  exact h2

/-- Invariance of a morphism is preserved by precomposition with an equivariant morphism. -/
private theorem invariant_comp_of_isModHom {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {X Y : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Y] (φ : X ⟶ Y)
    [hφ : IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) φ]
    {W : Scheme.{u}} (h : Y.left ⟶ W)
    (hh : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := Y)).left ≫ h =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) Y).left ≫ h) :
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ φ.left ≫ h =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ φ.left ≫ h := by
  set G := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) with hG
  have h1l : (ModObj.smul (M := G) (X := X)).left ≫ φ.left =
      (G ◁ φ).left ≫ (ModObj.smul (M := G) (X := Y)).left :=
    congrArg (·.left) hφ.smul_hom
  have h2 : (G ◁ φ).left ≫ (snd G Y).left = (snd G X).left ≫ φ.left := by
    rw [← Over.comp_left, whiskerLeft_snd]; rfl
  calc (ModObj.smul (M := G) (X := X)).left ≫ φ.left ≫ h
      = ((ModObj.smul (M := G) (X := X)).left ≫ φ.left) ≫ h := (Category.assoc _ _ _).symm
    _ = ((G ◁ φ).left ≫ (ModObj.smul (M := G) (X := Y)).left) ≫ h := congrArg (· ≫ h) h1l
    _ = (G ◁ φ).left ≫ (ModObj.smul (M := G) (X := Y)).left ≫ h := Category.assoc _ _ _
    _ = (G ◁ φ).left ≫ (snd G Y).left ≫ h := congrArg (fun t => (G ◁ φ).left ≫ t) hh
    _ = ((G ◁ φ).left ≫ (snd G Y).left) ≫ h := (Category.assoc _ _ _).symm
    _ = ((snd G X).left ≫ φ.left) ≫ h := congrArg (· ≫ h) h2
    _ = (snd G X).left ≫ φ.left ≫ h := Category.assoc _ _ _

/-- A morphism to an affine scheme whose functions are invariant is invariant. -/
private theorem invariant_of_appTop_mem {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {W : Scheme.{u}} [IsAffine W] (h : X.left ⟶ W)
    (hh : ∀ y, h.appTop y ∈ homogeneousSections (0 : M) X ⊤) :
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
        (X := X)).left ≫ h =
      (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫ h := by
  apply ext_of_isAffine
  refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
  have hy := hh y
  rw [mem_homogeneousSections_top_iff] at hy
  have h1 : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M 0) = 1 := by
    have : AddMonoidAlgebra.of' k M 0 = 1 := by
      simp [AddMonoidAlgebra.of', AddMonoidAlgebra.one_def]
    rw [this, map_one]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact eq_of_eq_mul_one _ _ _ _ _ h1 hy

end Inv

section Boundary

private theorem fq_of'_nsmul {k : Type u} [Field k] {P : Type u} [AddCommMonoid P] (n : ℕ)
    (p : P) : AddMonoidAlgebra.of' k P (n • p) = AddMonoidAlgebra.of' k P p ^ n := by
  induction n with
  | zero =>
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

/-- The boundary of `𝔸_{ker χ}` pulls back to the boundary of `𝔸_P` under `𝔸_P → 𝔸_{ker χ}`,
for a character `χ` of a toric monoid `P` with values in a finite group. -/
private theorem fq_mem_support_boundary_map_iff {k : Type u} [Field k] {P : Type u}
    [AddCommMonoid P] [IsToricAddMonoid P] {N : Type u} [AddCommGroup N] [Finite N]
    (χ : P →+ N) [IsToricAddMonoid (AddMonoidHom.mker χ)]
    (y : Spec (.of (AddMonoidAlgebra k P))) :
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (AddMonoidHom.mker χ).subtype))).base y ∈
        ((monoidToricBoundary k (AddMonoidHom.mker χ)).support :
          Set (Spec (.of (AddMonoidAlgebra k (AddMonoidHom.mker χ))))) ↔
      y ∈ ((monoidToricBoundary k P).support : Set (Spec (.of (AddMonoidAlgebra k P)))) := by
  classical
  have hmem : ∀ q : AddMonoidHom.mker χ, AddMonoidAlgebra.of' k (AddMonoidHom.mker χ) q ∈
      ((Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (AddMonoidHom.mker χ).subtype))).base y).asIdeal ↔
      AddMonoidAlgebra.of' k P (q : P) ∈ y.asIdeal := by
    intro q
    show AddMonoidAlgebra.mapDomainRingHom k (AddMonoidHom.mker χ).subtype _ ∈ y.asIdeal ↔ _
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomain_single]
  obtain ⟨s₀, -, hs₀⟩ := IsToricAddMonoid.exists_finset_mem_support_iff k (AddMonoidHom.mker χ)
  obtain ⟨s, -, hs⟩ := IsToricAddMonoid.exists_finset_mem_support_iff k P
  constructor
  · intro h
    by_contra hy
    have := (hs₀ _).1 h
    rw [hmem] at this
    exact IsToricAddMonoid.of'_notMem_of_notMem_support k P y hy _ this
  · intro h
    by_contra hj
    have hy := (hs y).1 h
    have h0 := IsToricAddMonoid.of'_notMem_of_notMem_support k (AddMonoidHom.mker χ) _ hj
    haveI : Fintype N := Fintype.ofFinite N
    haveI : Nonempty N := ⟨0⟩
    have hnpos : Nat.card N ≠ 0 := Nat.card_pos.ne'
    have hnN : ∀ x : N, Nat.card N • x = 0 := fun x => by
      rw [Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
    set p0 : P := ∑ i ∈ s, i
    have hq : Nat.card N • p0 ∈ AddMonoidHom.mker χ := by
      show χ _ = 0
      rw [map_nsmul]; exact hnN _
    have := (hmem ⟨_, hq⟩).not.1 (h0 ⟨_, hq⟩)
    apply this
    show AddMonoidAlgebra.of' k P (Nat.card N • p0) ∈ y.asIdeal
    rw [fq_of'_nsmul]
    exact Ideal.pow_mem_of_mem _ hy _ (Nat.pos_of_ne_zero hnpos)

private theorem fq_mem_support_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (x : X) : x ∈ (I.comap f).support ↔ f x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

/-- Two reduced preimages under smooth morphisms with the same supports agree. -/
private theorem fq_comap_eq_of_support_iff {W Y₁ Y₂ : Scheme.{u}} (A : Y₁.IdealSheafData)
    (B : Y₂.IdealSheafData) (a : W ⟶ Y₁) (b : W ⟶ Y₂) [Smooth a] [Smooth b]
    (hA : IsReduced A.subscheme) (hB : IsReduced B.subscheme)
    (h : ∀ x : W, a x ∈ A.support ↔ b x ∈ B.support) : A.comap a = B.comap b := by
  have ra := Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq hA a
  have rb := Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq hB b
  rw [← ra, ← rb, ← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := B.comap b)]
  congr 1
  refine TopologicalSpace.Closeds.ext (Set.ext fun x => ?_)
  exact (fq_mem_support_comap A a x).trans ((h x).trans (fq_mem_support_comap B b x).symm)

/-- The radical of an ideal sheaf is reduced. -/
private theorem fq_isReduced_radical {Y : Scheme.{u}} (A : Y.IdealSheafData) :
    IsReduced A.radical.subscheme := by
  have h0 : IsReduced (Scheme.IdealSheafData.vanishingIdeal A.support).subscheme :=
    Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  rwa [Scheme.IdealSheafData.vanishingIdeal_support] at h0

private theorem fq_isReduced_boundary (k : Type u) [Field k] (Q : Type u) [AddCommMonoid Q] :
    IsReduced (monoidToricBoundary k Q).subscheme := by
  unfold monoidToricBoundary
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _

open SliceAux Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms in
open scoped MonObj Pointwise in
/-- Stable ideal sheaves are preserved by the automorphisms `σ_h`. -/
private theorem fq_comap_sig_eq {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    (X : Over (Spec (.of k))) [ModObj (Hs k N) X] (D : X.left.IdealSheafData)
    (hD : D.comap (ModObj.smul (M := Hs k N) (X := X)).left =
      D.comap (snd (Hs k N) X).left) (h : Pts k N) :
    D.comap (sig X h).left = D := by
  have h1 : (sig X h).left = (lift (toUnit X ≫ h) (𝟙 X)).left ≫
      (ModObj.smul (M := Hs k N) (X := X)).left := rfl
  have h2 : (lift (toUnit X ≫ h) (𝟙 X)).left ≫ (snd (Hs k N) X).left = 𝟙 X.left := by
    rw [← Over.comp_left]
    simp
  rw [h1, Scheme.IdealSheafData.comap_comp, hD, ← Scheme.IdealSheafData.comap_comp, h2,
    Scheme.IdealSheafData.comap_id]

open SliceAux Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms in
open scoped MonObj Pointwise in
/-- Points of an affine `H`-scheme with the same image in the good quotient are in the same
orbit. -/
private theorem fq_exists_sig_eq_of_eq {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {N : Type u} [AddCommGroup N] [Finite N]
    (X : Over (Spec (.of k))) [ModObj (Hs k N) X] [IsAffine X.left]
    {Q : Scheme.{u}} [IsAffine Q] (π : X.left ⟶ Q)
    (hπ : Function.Injective π.appTop ∧
      Set.range π.appTop = (homogeneousSections (0 : N) X ⊤ : Set Γ(X.left, ⊤)))
    (x x' : X.left) (hxx : π x = π x') : ∃ g : Pts k N, (sig X g).left x = x' := by
  classical
  haveI hroots := hasRoots k N
  haveI : Finite (Pts k N) := finite_pts
  letI kA := kAlg X
  letI actA := actOf (N := N) X
  haveI sA := smulCommClass_actOf (N := N) X
  set P : Ideal Γ(X.left, ⊤) := (X.left.toSpecΓ x).asIdeal with hP
  set P' : Ideal Γ(X.left, ⊤) := (X.left.toSpecΓ x').asIdeal with hP'
  haveI : P.IsPrime := (X.left.toSpecΓ x).isPrime
  haveI : P'.IsPrime := (X.left.toSpecΓ x').isPrime
  have hmemA : ∀ y, π.appTop y ∈ FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N) := fun y =>
    (mem_hom_zero_iff_fixed (N := N) X _).1 (by
      have : π.appTop y ∈ Set.range π.appTop := ⟨y, rfl⟩
      rw [hπ.2] at this; exact this)
  have hsurj : ∀ a : FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N),
      ∃ b : Γ(Q, ⊤), π.appTop b = (a : Γ(X.left, ⊤)) := fun a => by
    have : (a : Γ(X.left, ⊤)) ∈ Set.range π.appTop := by
      rw [hπ.2]; exact (mem_hom_zero_iff_fixed (N := N) X _).2 a.2
    exact this
  have hnat : ∀ z : X.left, (Q.toSpecΓ (π z)).asIdeal =
      (X.left.toSpecΓ z).asIdeal.comap π.appTop.hom := by
    intro z
    have := congrArg (fun m : X.left ⟶ Spec Γ(Q, ⊤) => (m z).asIdeal)
      (Scheme.toSpecΓ_naturality π)
    exact this
  have hunder : P.comap (algebraMap (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N))
      Γ(X.left, ⊤)) =
      P'.comap (algebraMap (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N)) Γ(X.left, ⊤)) := by
    have h1 : P.comap π.appTop.hom = P'.comap π.appTop.hom := by
      rw [← hnat, ← hnat, hxx]
    ext a
    obtain ⟨b, hb⟩ := hsurj a
    have e1 : a ∈ P.comap (algebraMap _ Γ(X.left, ⊤)) ↔ b ∈ P.comap π.appTop.hom := by
      show (a : Γ(X.left, ⊤)) ∈ P ↔ π.appTop b ∈ P
      rw [hb]
    have e2 : a ∈ P'.comap (algebraMap _ Γ(X.left, ⊤)) ↔ b ∈ P'.comap π.appTop.hom := by
      show (a : Γ(X.left, ⊤)) ∈ P' ↔ π.appTop b ∈ P'
      rw [hb]
    rw [e1, e2, h1]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
    (FixedPoints.subalgebra k Γ(X.left, ⊤) (Pts k N)) Γ(X.left, ⊤) (Pts k N) P P' hunder
  refine ⟨g, ?_⟩
  have hinj : Function.Injective X.left.toSpecΓ := (Scheme.Hom.isOpenEmbedding _).injective
  apply hinj
  apply PrimeSpectrum.ext
  have hn : ((X.left.toSpecΓ ((sig X g).left x)).asIdeal) =
      (X.left.toSpecΓ x).asIdeal.comap (rho X g) := by
    have := congrArg (fun m : X.left ⟶ Spec Γ(X.left, ⊤) => (m x).asIdeal)
      (Scheme.toSpecΓ_naturality (sig X g).left)
    exact this
  rw [hn]
  show Ideal.comap (rho X g) P = P'
  rw [hg]
  ext a
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  show rho X g a ∈ P ↔ rho X g⁻¹⁻¹ a ∈ P
  rw [inv_inv]

open SliceAux Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms in
open scoped MonObj Pointwise in
/-- A stable closed subset of an affine `H`-scheme is the full preimage of its image in the good
quotient. -/
private theorem fq_mem_support_of_mem_image {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {N : Type u} [AddCommGroup N] [Finite N]
    (X : Over (Spec (.of k))) [ModObj (Hs k N) X] [IsAffine X.left]
    {Q : Scheme.{u}} [IsAffine Q] (π : X.left ⟶ Q)
    (hπ : Function.Injective π.appTop ∧
      Set.range π.appTop = (homogeneousSections (0 : N) X ⊤ : Set Γ(X.left, ⊤)))
    (D : X.left.IdealSheafData)
    (hD : D.comap (ModObj.smul (M := Hs k N) (X := X)).left =
      D.comap (snd (Hs k N) X).left)
    (x : X.left) (hx : π x ∈ π '' (D.support : Set X.left)) : x ∈ D.support := by
  obtain ⟨x', hx', hxx⟩ := hx
  obtain ⟨g, hg⟩ := fq_exists_sig_eq_of_eq X π hπ x' x hxx
  have h1 : x' ∈ (D.comap (sig X g).left).support := by
    rw [fq_comap_sig_eq X D hD g]; exact hx'
  rw [fq_mem_support_comap, hg] at h1
  exact h1

end Boundary

set_option maxHeartbeats 8000000 in
/-- **Quotient by a finite group at a toroidal fixed point.** Let the finite diagonalizable group
`H = Spec k[N]` act on the log smooth `B`-scheme `(S, D_S, f)` with `S` affine, let `q : S ⟶ Y`
be a good quotient by `H` and `f̄ : Y ⟶ B` a morphism with `q ≫ f̄ = f`. If the `k`-point `w` of
`S` is fixed by `H` and the action is toroidal at `w`, then `(Y, q(D_S)_red, f̄)` has a toroidal
chart at `q(w)`. -/
@[mmp "lem_tzn1_qt_finite_quotient"]
public theorem IsGoodQuotient.nonempty_toroidalChartOverBase_map {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {N : Type u} [AddCommGroup N] [Finite N]
    {B S Y : Scheme.{u}} [IsAffine S] {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : S ⟶ B} {DS : S.IdealSheafData} (hS : IsLogSmoothOver sB DB f DS)
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) (Over.mk (f ≫ sB))]
    (hact : IsLogAction ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) sB f DS)
    {q : S ⟶ Y} (hq : IsGoodQuotient N (X := Over.mk (f ≫ sB)) q) {fbar : Y ⟶ B}
    (hfbar : q ≫ fbar = f)
    (w : 𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (f ≫ sB))
    (hw : lift (𝟙 ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))))
        (toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (f ≫ sB)) =
      toUnit ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) ≫ w)
    (htor : IsToroidalActionAt ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (f ≫ sB) DS w) :
    Nonempty (ToroidalChartOverBase sB DB fbar (DS.map q).radical
      (q.base (w.left (IsLocalRing.closedPoint k)))) := by
  classical
  obtain ⟨S', hS'aff, ξ, hξ, instX, hmodξ, w', hw'fix, hw'ξ, V, r, u, hbase, hVaff, P, instPm,
    hPtor, θ, hθinj, hθunit, χ, hχθ, m, hblock⟩ :=
    exists_equivariant_chart_noSNC hS hact w hw htor
  haveI : IsToricAddMonoid ↥(AddMonoidHom.mker χ) := isToricAddMonoid_mker χ
  obtain ⟨θ₀, rfl⟩ : ∃ θ₀ : (ULift.{u} (Fin r) →₀ ℕ) →+ ↥(AddMonoidHom.mker χ),
      θ = (AddMonoidHom.mker χ).subtype.comp θ₀ :=
    ⟨thetaKer χ θ hχθ, AddMonoidHom.ext fun _ => rfl⟩
  set θ := (AddMonoidHom.mker χ).subtype.comp θ₀ with hθdef
  obtain ⟨ψ, hψV, hψχ, hψz, U, hwU, hUet, hUbd⟩ := hblock
  obtain ⟨instM, hMact, hMχ, hMz⟩ := exists_modObj_toroidalModel_through sB hVaff
    (fun i : ULift.{u} (Fin r) => u i.down) θ (ULift.{u} (Fin m)) χ hχθ
  have hψχ' : ∀ q, ψ.appTop (monoM k sB u θ m q) ∈
      homogeneousSections (χ q) (Over.mk (ξ ≫ f ≫ sB)) ⊤ := hψχ
  have hψz' : ∀ j : ULift.{u} (Fin m),
      ψ.appTop (AffineSpace.coord (CategoryTheory.Limits.pullback (aV k sB u)
        (bQ k (r := r) θ)) j) ∈
        homogeneousSections (0 : N) (Over.mk (ξ ≫ f ≫ sB)) ⊤ := hψz
  haveI hψmod := isModHom_psi (g := (𝔸(ULift.{u} (Fin m);
      CategoryTheory.Limits.pullback (aV k sB u) (bQ k (r := r) θ)) ↘ _) ≫
      CategoryTheory.Limits.pullback.fst (aV k sB u) (bQ k (r := r) θ) ≫ V.ι)
    hact.smul_comp hVaff u θ m χ (Category.assoc _ _ _).symm hMact hMχ hMz ψ hψV hψχ' hψz'
  haveI hY₁aff : IsAffine (Over.mk (f ≫ sB)).left := inferInstanceAs (IsAffine S)
  have hY₁f : letI := SliceAux.kAlg (Over.mk (f ≫ sB))
      Algebra.FiniteType k Γ((Over.mk (f ≫ sB)).left, ⊤) := by
    letI := SliceAux.kAlg (Over.mk (f ≫ sB))
    exact RingHom.finiteType_algebraMap.1 (finiteType_appTop_noLFT hS)
  haveI hfsB : LocallyOfFiniteType (f ≫ sB) := SliceAux.lft_of_finiteType (Over.mk (f ≫ sB)) hY₁f
  haveI hXaff : IsAffine (Over.mk (ξ ≫ f ≫ sB)).left := inferInstanceAs (IsAffine S')
  haveI hXlft : LocallyOfFiniteType (ξ ≫ f ≫ sB) := inferInstance
  have hXf := SliceAux.finiteType_of_lft (Over.mk (ξ ≫ f ≫ sB)) hXlft
  obtain ⟨Y', hY'aff, π', hπ'⟩ := exists_affine_goodQuotient (N := N) (X := Over.mk (ξ ≫ f ≫ sB))
  have hYaff : IsAffine Y := isAffine_of_isGoodQuotient hq
  have hinv1 := invariant_comp_of_isModHom
    (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ rfl) q hq.2.1
  obtain ⟨φbar, hφbar, -⟩ := hπ'.existsUnique_comp_eq (ξ ≫ q) hinv1
  haveI hM₀aff : IsAffine (Mdl k sB u θ₀ m) := (model_gens_top k sB u hVaff θ₀ m).1
  have hker : ∀ q : P, χ q = 0 ↔ q ∈ Set.range (AddMonoidHom.mker χ).subtype := fun q =>
    ⟨fun h => ⟨⟨q, h⟩, rfl⟩, fun ⟨q₂, hq₂⟩ => hq₂ ▸ q₂.2⟩
  have hκinv := invariant_of_appTop_mem (X := Over.mk (((𝔸(ULift.{u} (Fin m);
      CategoryTheory.Limits.pullback (aV k sB u) (bQ k (r := r) θ)) ↘ _) ≫
      CategoryTheory.Limits.pullback.fst (aV k sB u) (bQ k (r := r) θ) ≫ V.ι) ≫ sB))
    (kappa k sB u (AddMonoidHom.mker χ).subtype θ₀ m)
    (kappa_invariants k sB u hVaff (AddMonoidHom.mker χ).subtype χ hker θ₀ m _
      (Category.assoc _ _ _).symm hMact hMχ hMz).1
  let g : Mdl k sB u θ m ⟶ B :=
    (𝔸(ULift.{u} (Fin m); CategoryTheory.Limits.pullback (aV k sB u) (bQ k (r := r) θ)) ↘ _) ≫
      CategoryTheory.Limits.pullback.fst (aV k sB u) (bQ k (r := r) θ) ≫ V.ι
  have hψw : ψ ≫ (Over.mk (g ≫ sB)).hom = (Over.mk (ξ ≫ f ≫ sB)).hom := by
    show ψ ≫ g ≫ sB = ξ ≫ f ≫ sB
    rw [← Category.assoc, hψV, Category.assoc]
  have hinv2 := invariant_comp_of_isModHom
    (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (g ≫ sB)) ψ hψw)
    (kappa k sB u (AddMonoidHom.mker χ).subtype θ₀ m) hκinv
  obtain ⟨ψbar, hψbar, -⟩ := hπ'.existsUnique_comp_eq
    (ψ ≫ kappa k sB u (AddMonoidHom.mker χ).subtype θ₀ m) hinv2
  haveI hVlft : LocallyOfFiniteType (V.ι ≫ sB) := locallyOfFiniteType_ι_comp sB V u hbase
  haveI hbfin : LocallyOfFiniteType (bQ k (r := r) θ) := by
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
  haveI hMlft : LocallyOfFiniteType (g ≫ sB) := by
    show LocallyOfFiniteType (((𝔸(ULift.{u} (Fin m);
      CategoryTheory.Limits.pullback (aV k sB u) (bQ k (r := r) θ)) ↘ _) ≫
      CategoryTheory.Limits.pullback.fst (aV k sB u) (bQ k (r := r) θ) ≫ V.ι) ≫ sB)
    simp only [Category.assoc]
    infer_instance
  haveI hMaff : IsAffine (Over.mk (g ≫ sB)).left := (model_gens_top k sB u hVaff θ m).1
  have hMf := SliceAux.finiteType_of_lft (Over.mk (g ≫ sB)) hMlft
  have hκi := kappa_invariants k sB u hVaff (AddMonoidHom.mker χ).subtype χ hker θ₀ m _
    (Category.assoc _ _ _).symm hMact hMχ hMz
  have hκtop : Function.Injective (kappa k sB u (AddMonoidHom.mker χ).subtype θ₀ m).appTop ∧
      Set.range (kappa k sB u (AddMonoidHom.mker χ).subtype θ₀ m).appTop =
        SetLike.coe (homogeneousSections (0 : N) (Over.mk (g ≫ sB)) ⊤) :=
    ⟨kappa_appTop_injective k sB u hVaff hbase.smooth (AddMonoidHom.mker χ).subtype
      Subtype.val_injective θ₀ m,
     Set.ext fun x => ⟨fun ⟨y, hy⟩ => by subst hy; exact hκi.1 y, fun hx => hκi.2 x hx⟩⟩
  have hfix := SliceAux.fixed_of_hz (Over.mk (ξ ≫ f ≫ sB)) w' hw'fix
  obtain ⟨g₁, hg₁mem, hg₁et⟩ := luna_scheme (N := N)
    (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ rfl) hXf hY₁f w' hfix ⊤
    trivial (by show Etale ((⊤ : S'.Opens).ι ≫ ξ); infer_instance)
    π' q φbar hφbar (goodQuotient_appTop hπ') (goodQuotient_appTop hq)
  obtain ⟨g₂, hg₂mem, hg₂et⟩ := luna_scheme (N := N)
    (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (g ≫ sB)) ψ hψw) hXf hMf w' hfix U hwU
    (by show Etale (U.ι ≫ ψ); exact hUet)
    π' (kappa k sB u (AddMonoidHom.mker χ).subtype θ₀ m) ψbar hψbar (goodQuotient_appTop hπ') hκtop
  have hfix' : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      w' ≫ lift (toUnit (Over.mk (ξ ≫ f ≫ sB)) ≫ h) (𝟙 (Over.mk (ξ ≫ f ≫ sB))) ≫
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
          (X := Over.mk (ξ ≫ f ≫ sB)) = w' := fun h => hfix h
  obtain ⟨g₀, hg₀, hg₀ne, hg₀U⟩ := exists_mem_homogeneousSections_zero_basicOpen_le
    (Over.mk (ξ ≫ f ≫ sB)) w' hfix' U hwU
  obtain ⟨g₃, hg₃⟩ : g₀ ∈ Set.range π'.appTop := by
    rw [(goodQuotient_appTop hπ').2]; exact hg₀
  have hpre : ∀ (c : Γ(Y', ⊤)) (s : S'),
      π' s ∈ Y'.basicOpen c ↔ s ∈ S'.basicOpen (π'.appTop c) := by
    intro c s
    rw [← Scheme.preimage_basicOpen_top]
    exact Iff.rfl
  have hw'cp : w'.left (IsLocalRing.closedPoint k) ∈ S'.basicOpen g₀ := by
    refine mem_basicOpen_of_evalAt_ne_zero (Over.mk (ξ ≫ f ≫ sB)) w' g₀ fun h0 => hg₀ne ?_
    have h1 : (Scheme.ΓSpecIso (.of k)).hom (w'.left.appTop g₀) = 0 := h0
    have h2 := congrArg (Scheme.ΓSpecIso (.of k)).inv h1
    rw [Iso.hom_inv_id_apply, map_zero] at h2
    exact h2
  let Ut : Y'.Opens := Y'.basicOpen g₁ ⊓ Y'.basicOpen g₂ ⊓ Y'.basicOpen g₃
  have hUt1 : Ut ≤ Y'.basicOpen g₁ := inf_le_left.trans inf_le_left
  have hUt2 : Ut ≤ Y'.basicOpen g₂ := inf_le_left.trans inf_le_right
  have hUt3 : Ut ≤ Y'.basicOpen g₃ := inf_le_right
  have hUtU : ∀ s : S', π' s ∈ Ut → s ∈ U := fun s hs => by
    have : s ∈ S'.basicOpen g₀ := by
      rw [← hg₃]
      exact (hpre g₃ s).1 (hUt3 hs)
    exact hg₀U this
  have hy₀ : π' (w'.left (IsLocalRing.closedPoint k)) ∈ Ut := by
    refine ⟨⟨hg₁mem, hg₂mem⟩, (hpre g₃ _).2 ?_⟩
    rw [hg₃]; exact hw'cp
  have hetφ : Etale (Ut.ι ≫ φbar) := by
    have e : Ut.ι = Y'.homOfLE hUt1 ≫ (Y'.basicOpen g₁).ι := (Y'.homOfLE_ι hUt1).symm
    rw [e, Category.assoc]; infer_instance
  have hetψ : Etale (Ut.ι ≫ ψbar) := by
    have e : Ut.ι = Y'.homOfLE hUt2 ≫ (Y'.basicOpen g₂).ι := (Y'.homOfLE_ι hUt2).symm
    rw [e, Category.assoc]; infer_instance
  haveI hsmA : Smooth (aV k sB u) := hbase.smooth
  haveI hsmQ : Smooth (prQm k sB u θ₀ m) := by
    unfold prQm; infer_instance
  have hsurj : Function.Surjective π' := surjective_of_isGoodQuotient hπ'
  have hinvf := invariant_comp_of_isModHom
    (Over.homMk (U := Over.mk (ξ ≫ f ≫ sB)) (V := Over.mk (f ≫ sB)) ξ rfl) f hact.smul_comp
  have hπφ : π' ≫ φbar ≫ fbar = ξ ≫ f :=
    calc π' ≫ φbar ≫ fbar = (π' ≫ φbar) ≫ fbar := (Category.assoc _ _ _).symm
      _ = (ξ ≫ q) ≫ fbar := by rw [hφbar]
      _ = ξ ≫ f := by rw [Category.assoc, hfbar]
  have hprV : ψbar ≫ prVm k sB u θ₀ m ≫ V.ι = φbar ≫ fbar := by
    refine (hπ'.existsUnique_comp_eq (ξ ≫ f) hinvf).unique ?_ hπφ
    calc π' ≫ ψbar ≫ prVm k sB u θ₀ m ≫ V.ι
        = (π' ≫ ψbar) ≫ prVm k sB u θ₀ m ≫ V.ι := (Category.assoc _ _ _).symm
      _ = (ψ ≫ kappa k sB u (AddMonoidHom.mker χ).subtype θ₀ m) ≫ prVm k sB u θ₀ m ≫ V.ι := by
          rw [hψbar]
      _ = ψ ≫ (kappa k sB u (AddMonoidHom.mker χ).subtype θ₀ m ≫ prVm k sB u θ₀ m) ≫ V.ι := by
          simp only [Category.assoc]
      _ = ψ ≫ prVm k sB u θ m ≫ V.ι := by rw [kappa_fst]
      _ = ξ ≫ f := hψV
  have hsupp : ∀ x : Ut.toScheme, (Ut.ι ≫ φbar) x ∈ (DS.map q).radical.support ↔
      ((Ut.ι ≫ ψbar) ≫ prQm k sB u θ₀ m) x ∈
        (monoidToricBoundary k ↥(AddMonoidHom.mker χ)).support := by
    intro x
    obtain ⟨s, hs⟩ := hsurj (Ut.ι x)
    have hsUt : π' s ∈ Ut := by rw [hs]; exact x.2
    have hsU : s ∈ U := hUtU s hsUt
    have hL : (Ut.ι ≫ φbar) x = q (ξ s) := by
      show φbar (Ut.ι x) = _
      rw [← hs]
      exact congrArg (fun t : S' ⟶ Y => t s) hφbar
    have e : π' ≫ ψbar ≫ prQm k sB u θ₀ m =
        ψ ≫ prQm k sB u θ m ≫ jSpec k (AddMonoidHom.mker χ).subtype := by
      rw [← Category.assoc π' ψbar, hψbar, Category.assoc, kappa_snd]
    have hR : ((Ut.ι ≫ ψbar) ≫ prQm k sB u θ₀ m) x =
        (jSpec k (AddMonoidHom.mker χ).subtype) (prQm k sB u θ m (ψ s)) := by
      show prQm k sB u θ₀ m (ψbar (Ut.ι x)) = _
      rw [← hs]
      exact congrArg (fun t : S' ⟶ _ => t s) e
    have hmid : ξ s ∈ DS.support ↔ prQm k sB u θ m (ψ s) ∈ (monoidToricBoundary k P).support := by
      let sU : U.toScheme := ⟨s, hsU⟩
      have hh := (congrArg (fun I : U.toScheme.IdealSheafData => sU ∈ I.support) hUbd).to_iff
      exact ((fq_mem_support_comap (DS.comap ξ) U.ι sU).trans
        (fq_mem_support_comap DS ξ (U.ι sU))).symm.trans (hh.trans
          ((fq_mem_support_comap _ U.ι sU).trans ((fq_mem_support_comap _ ψ (U.ι sU)).trans
            (fq_mem_support_comap _ _ (ψ (U.ι sU))))))
    rw [hL, hR]
    have hLiff : q (ξ s) ∈ (DS.map q).radical.support ↔ ξ s ∈ DS.support := by
      have himg := IsGoodQuotient.image_support_eq_support_map hq DS hact.comap_eq
      rw [Scheme.IdealSheafData.support_radical]
      constructor
      · intro h
        refine fq_mem_support_of_mem_image (Over.mk (f ≫ sB)) q (goodQuotient_appTop hq) DS
          hact.comap_eq _ ?_
        rw [himg]; exact h
      · intro h
        have : q (ξ s) ∈ q '' (DS.support : Set S) := ⟨ξ s, h, rfl⟩
        rw [himg] at this; exact this
    refine hLiff.trans (hmid.trans ?_)
    exact (fq_mem_support_boundary_map_iff χ (prQm k sB u θ m (ψ s))).symm
  have hinj₀ : Function.Injective (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := ↥(AddMonoidHom.mker χ))).comp θ₀)) := by
    have e : θ₀ = thetaKer χ ((AddMonoidHom.mker χ).subtype.comp θ₀) hχθ :=
      AddMonoidHom.ext fun _ => Subtype.ext rfl
    have := injective_gp_thetaKer χ ((AddMonoidHom.mker χ).subtype.comp θ₀) hχθ hθinj
    rw [← e] at this
    exact this
  have hbase' : IsBaseChart sB DB (fbar.base (q.base (w.left (IsLocalRing.closedPoint k)))) V u := by
    have e : fbar.base (q.base (w.left (IsLocalRing.closedPoint k))) =
        f.base (w.left (IsLocalRing.closedPoint k)) :=
      congrArg (fun t : S ⟶ B => t.base (w.left (IsLocalRing.closedPoint k))) hfbar
    rw [e]; exact hbase
  refine ⟨{ V := V, r := r, u := u, isBaseChart := hbase', Q := (AddMonoidHom.mker χ), θ := θ₀,
            injective_gp := hinj₀,
            not_isAddUnit := (fun i hu => hθunit i (hu.map (AddMonoidHom.mker χ).subtype)),
            m := m, U := Ut.toScheme, φ := Ut.ι ≫ φbar, etale_φ := hetφ, mem_range := ?_,
            range_subset := ?_, ψ := Ut.ι ≫ ψbar, etale_ψ := hetψ, pr_comp_ψ := ?_,
            comap_eq := ?_ }⟩
  · refine ⟨⟨π' (w'.left (IsLocalRing.closedPoint k)), hy₀⟩, ?_⟩
    show φbar (π' (w'.left (IsLocalRing.closedPoint k))) = q (w.left (IsLocalRing.closedPoint k))
    have h1 : φbar (π' (w'.left (IsLocalRing.closedPoint k))) =
        q (ξ (w'.left (IsLocalRing.closedPoint k))) :=
      congrArg (fun t : S' ⟶ Y => t (w'.left (IsLocalRing.closedPoint k))) hφbar
    have h2 : ξ (w'.left (IsLocalRing.closedPoint k)) = w.left (IsLocalRing.closedPoint k) :=
      congrArg (fun t => t.left (IsLocalRing.closedPoint k)) hw'ξ
    rw [h1, h2]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨s, hs⟩ := hsurj (Ut.ι x)
    have h1 : fbar (φbar (π' s)) = f (ξ s) := congrArg (fun t : S' ⟶ B => t s) hπφ
    have h2 : f (ξ s) = V.ι (prVm k sB u θ m (ψ s)) :=
      (congrArg (fun t : S' ⟶ B => t s) hψV).symm
    show fbar (φbar (Ut.ι x)) ∈ (V : Set B)
    rw [← hs, h1, h2]
    exact (prVm k sB u θ m (ψ s)).2
  · have : (Ut.ι ≫ ψbar) ≫ prVm k sB u θ₀ m ≫ V.ι = (Ut.ι ≫ φbar) ≫ fbar :=
      calc (Ut.ι ≫ ψbar) ≫ prVm k sB u θ₀ m ≫ V.ι
          = Ut.ι ≫ (ψbar ≫ prVm k sB u θ₀ m ≫ V.ι) := Category.assoc _ _ _
        _ = Ut.ι ≫ (φbar ≫ fbar) := by rw [hprV]
        _ = (Ut.ι ≫ φbar) ≫ fbar := (Category.assoc _ _ _).symm
    exact this
  · rw [← Scheme.IdealSheafData.comap_comp]
    exact fq_comap_eq_of_support_iff _ _ _ _ (fq_isReduced_radical _)
      (fq_isReduced_boundary k _) hsupp

end MMP
