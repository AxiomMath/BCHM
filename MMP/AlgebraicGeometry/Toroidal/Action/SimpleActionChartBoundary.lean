module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.SimpleActionChartEtale
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# The boundary of the equivariant map of a simple action

Consider a toroidal chart (`ToroidalChartOverBase`) of `(S, D_S, f)` with data
`(V, u, Q, θ, m, ξ : S̃ → S, ψ₀)`, so that `ξ⁻¹(D_S) = ψ₀⁻¹(∂M)` with `∂M = V ×_{𝔸^r} (∂𝔸_Q × 𝔸^m)`
the boundary of the model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Let `ψ : S̃ → M` be another morphism whose
pullbacks of the monomials differ from those of `ψ₀` by units: `ψ^* χ^q = υ_q · ψ₀^* χ^q` with
`υ_q ∈ 𝒪(S̃)ˣ`. This is the case for the morphism `ψ` built from the semi-invariant monomials
`g_q = υ(q) ψ₀^* χ^q` in `ToroidalChartOverBase.exists_homogeneous_modelMorphism_etale`.

Then on every open `U ⊆ S̃` on which `ψ` is étale, `ξ⁻¹(D_S) ∩ U = ψ⁻¹(∂M) ∩ U` as closed
subschemes of `U`. Indeed, if `q₀` is the sum of a finite set of generators of `Q`, then
`∂𝔸_Q = V(χ^{q₀})` as sets, so `ψ⁻¹(∂M) = V(ψ^* χ^{q₀}) = V(ψ₀^* χ^{q₀}) = ψ₀⁻¹(∂M)` as sets;
on `U` both are preimages of the reduced `∂M` (reduced since `u` is smooth) under étale morphisms,
hence reduced, and reduced closed subschemes with the same support are equal.

## Main results

* `ToroidalChartOverBase.comap_eq_of_etale_of_appTop_eq_unit_mul`: a morphism to the model whose
  monomial pullbacks are unit multiples of those of the chart morphism cuts out the boundary of the
  chart on every open on which it is étale.

## Implementation notes

* Abramovich–Temkin state the existence of an open neighbourhood `U` of a given point of `S̃` on
  which `ψ` is étale and the boundary identity holds. Such a `U` is provided by
  `ToroidalChartOverBase.exists_homogeneous_modelMorphism_etale`; the boundary identity holds on
  every open on which `ψ` is étale, which is what is stated here.
* Of the data of `ToroidalChartOverBase.exists_homogeneous_modelMorphism_etale`, only the relation
  `ψ^* χ^q = υ_q · ψ₀^* χ^q` with units `υ_q` is used, for an arbitrary family `υ : Q → 𝒪(S̃)ˣ`;
  there `υ_q = υ(q)`.
* As in `ToroidalChartOverBase`, closed subschemes are recorded by their ideal sheaves and
  `ξ⁻¹(D_S) ∩ U` is the preimage under the open immersion `U.ι`. Both sides are reduced, so the
  equality of ideal sheaves is the equality as reduced closed subschemes of `U`.
* Abramovich–Temkin work over `ℂ`; here `k` is any field.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- The toric boundary is the zero locus of the monomial of the sum of a finite generating set. -/
private lemma exists_mem_support_boundary_iff (k : Type u) [Field k] (Q : Type u)
    [AddCommMonoid Q] [IsToricAddMonoid Q] :
    ∃ q₀ : Q, ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal := by
  classical
  obtain ⟨s, hs⟩ : ∃ s : Finset Q, AddSubmonoid.closure (s : Set Q) = ⊤ := by
    obtain ⟨s, hs⟩ := IsAddFG.out (M := Q)
    have key : ∀ x, x ∈ AddSubsemigroup.closure (s : Set Q) →
        x ∈ AddSubmonoid.closure (s : Set Q) := by
      intro x hx
      induction hx using AddSubsemigroup.closure_induction with
      | mem x hx => exact AddSubmonoid.subset_closure hx
      | add x y _ _ hx hy => exact add_mem hx hy
    exact ⟨s, eq_top_iff.2 fun x _ => key x (by rw [hs]; trivial)⟩
  refine ⟨∑ i ∈ s, i, fun y => ?_⟩
  have hg : AddSubmonoid.closure (Set.range (Subtype.val : s → Q)) = ⊤ := by
    rw [Subtype.range_coe]; exact hs
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k
    (Subtype.val : s → Q) hg
  rw [← Finset.sum_coe_sort s (fun i => i)]
  set T := Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
    (Algebra.GrothendieckAddGroup.of (M := Q))))).base with hT
  have hsupp : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      closure Tᶜ := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hopen : IsClosed Tᶜ := by
    rw [hrange]
    exact (PrimeSpectrum.basicOpen _).isOpen.isClosed_compl
  rw [hsupp, hopen.closure_eq, Set.mem_compl_iff, hrange]
  exact not_not

/-- A point lies over the toric boundary iff it is not in the basic open set of the pullback of the
monomial `χ^{q₀}`. -/
private lemma mem_support_boundary_iff {k : Type u} [Field k] {Q : Type u} [AddCommMonoid Q]
    {q₀ : Q}
    (hq₀ : ∀ y : Spec (.of (AddMonoidAlgebra k Q)),
      y ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
        AddMonoidAlgebra.of' k Q q₀ ∈ y.asIdeal)
    {X : Scheme.{u}} (g : X ⟶ Spec (.of (AddMonoidAlgebra k Q))) (x : X) :
    g.base x ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
      x ∉ X.basicOpen (g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q₀))) := by
  have h := Scheme.preimage_basicOpen_top g ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
    (AddMonoidAlgebra.of' k Q q₀))
  rw [basicOpen_eq_of_affine] at h
  rw [← h]
  refine (hq₀ (g.base x)).trans ?_
  exact not_not.symm

/-- Two smooth morphisms to `𝔸_Q` with the same preimage of the support of the toric boundary
pull back the toric boundary to the same ideal sheaf: both preimages are reduced. -/
private lemma comap_monoidToricBoundary_eq_of_forall_mem_support_iff {k : Type u} [Field k]
    {Q : Type u} [AddCommMonoid Q] {X : Scheme.{u}}
    (g g₀ : X ⟶ Spec (.of (AddMonoidAlgebra k Q))) [Smooth g] [Smooth g₀]
    (h : ∀ x : X, g.base x ∈
        ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) ↔
      g₀.base x ∈ ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q))))) :
    (monoidToricBoundary k Q).comap g = (monoidToricBoundary k Q).comap g₀ := by
  set Z : TopologicalSpace.Closeds (Spec (.of (AddMonoidAlgebra k Q))) :=
    ⟨closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ, isClosed_closure⟩ with hZ
  have hsupp : ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q)))) =
      Z := by
    unfold monoidToricBoundary
    rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have e : ∀ (g : X ⟶ Spec (.of (AddMonoidAlgebra k Q))) [Smooth g],
      (monoidToricBoundary k Q).comap g = Scheme.IdealSheafData.vanishingIdeal
        ⟨g.base ⁻¹' (Z : Set _), Z.isClosed.preimage g.continuous⟩ := fun g _ =>
    Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth g Z _ rfl
  rw [e g, e g₀]
  congr 2
  ext x
  have := h x
  rw [hsupp] at this
  exact this

/-- **The boundary of the equivariant map of a simple action.** Let `c` be a toroidal chart with
étale `ξ : S̃ ⟶ S` and `ψ₀ : S̃ ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`, and let `ψ : S̃ ⟶ M` satisfy
`ψ^* χ^q = υ_q · ψ₀^* χ^q` for units `υ_q` of `𝒪(S̃)`. Then on every open `U ⊆ S̃` on which `ψ`
is étale, `ξ⁻¹(D_S) ∩ U = ψ⁻¹(V ×_{𝔸^r} (∂𝔸_Q × 𝔸^m)) ∩ U`. -/
@[mmp "lem_tzn1_qt_simple_chart_boundary"]
public theorem ToroidalChartOverBase.comap_eq_of_etale_of_appTop_eq_unit_mul
    {k : Type u} [Field k] {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : S ⟶ B} {DS : S.IdealSheafData} {s : S} (c : ToroidalChartOverBase sB DB f DS s) :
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
    -- the projection `ϖ : V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b
    ∀ (ψ : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b)) (υ : c.Q → (Γ(c.U, ⊤))ˣ),
      -- `ψ^* χ^q = υ_q · ψ₀^* χ^q`
      (∀ q : c.Q, ψ.appTop (prQ.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q))) =
        (υ q : Γ(c.U, ⊤)) * c.ψ.appTop (prQ.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)))) →
      ∀ U : c.U.Opens, Etale (U.ι ≫ ψ) →
        -- `ξ⁻¹(D_S) ∩ U = ψ⁻¹(V ×_{𝔸^r} (∂𝔸_Q × 𝔸^m)) ∩ U`
        (DS.comap c.φ).comap U.ι =
          (((monoidToricBoundary k c.Q).comap prQ).comap ψ).comap U.ι := by
  intro a b prQ ψ υ hψ U hU
  have ha : Smooth a := c.isBaseChart.smooth
  haveI : Smooth prQ := by
    show Smooth ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b)
    infer_instance
  haveI : Etale c.ψ := c.etale_ψ
  haveI : Etale (U.ι ≫ c.ψ) := inferInstance
  haveI : Smooth (U.ι ≫ ψ ≫ prQ) := by
    rw [← Category.assoc]
    haveI := hU
    infer_instance
  haveI : Smooth (U.ι ≫ c.ψ ≫ prQ) := by
    rw [← Category.assoc]
    infer_instance
  have e1 : (DS.comap c.φ).comap U.ι =
      (monoidToricBoundary k c.Q).comap (U.ι ≫ c.ψ ≫ prQ) := by
    rw [c.comap_eq, Scheme.IdealSheafData.comap_comp _ U.ι (c.ψ ≫ prQ),
      Scheme.IdealSheafData.comap_comp _ c.ψ prQ]
  have e2 : (((monoidToricBoundary k c.Q).comap prQ).comap ψ).comap U.ι =
      (monoidToricBoundary k c.Q).comap (U.ι ≫ ψ ≫ prQ) := by
    rw [Scheme.IdealSheafData.comap_comp _ U.ι (ψ ≫ prQ),
      Scheme.IdealSheafData.comap_comp _ ψ prQ]
  rw [e1, e2]
  obtain ⟨q₀, hq₀⟩ := exists_mem_support_boundary_iff k c.Q
  refine comap_monoidToricBoundary_eq_of_forall_mem_support_iff _ _ fun x => ?_
  rw [mem_support_boundary_iff hq₀, mem_support_boundary_iff hq₀]
  have hcomp : ∀ (h : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b)),
      (U.ι ≫ h ≫ prQ).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q₀)) =
      U.ι.appTop (h.appTop (prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q₀)))) := fun h => rfl
  rw [hcomp, hcomp, hψ q₀, map_mul, Scheme.basicOpen_mul,
    Scheme.basicOpen_of_isUnit _ ((υ q₀).isUnit.map U.ι.appTop.hom)]
  rw [top_inf_eq]

end MMP
