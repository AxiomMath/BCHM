module
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# Local models of toroidal charts are log smooth

Fix a scheme `B` with a divisor `D_B`, a base chart `(V, u)` of `(B, D_B)` with `u = (u_1, …, u_r)`
(`IsBaseChart`), a toric monoid `Q` with a homomorphism `θ : ℕ^r → Q` whose group completion is
injective and which sends no basis vector to a unit, and `m ≥ 0`. Let `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`,
with boundary `∂M = V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m` and projection `pr_V : M → V ⊆ B`. Then `(M, ∂M)` is a
log smooth `B`-scheme (`IsLogSmoothOver`): at every point of `M`, the data `(V, u, Q, θ, m)`, with
both étale maps `φ` and `ψ` equal to the identity of `M`, form a toroidal chart
(`ToroidalChartOverBase`).

## Main results

* `IsBaseChart.isLogSmoothOver_toroidalModel`: `(M, ∂M, pr_V)` is a log smooth `B`-scheme.

## Implementation notes

* `M` is written exactly as in `ToroidalChartOverBase`: it is the relative affine space
  `𝔸(ULift (Fin m); V ×_{𝔸^r} 𝔸_Q)`, `pr_V` is its structure morphism followed by the first
  projection of the fibre product and the inclusion `V.ι`, and `∂M` is the scheme-theoretic
  preimage of `∂𝔸_Q` (`monoidToricBoundary`) under the projection `M → 𝔸_Q`.
* No hypothesis that `(B, D_B)` is an SNC base is needed. Being a base chart at a point `b` depends
  on `b` only through `b ∈ V`, so a base chart at a single point suffices.
* The boundary `∂M` is reduced: `∂𝔸_Q` is the vanishing ideal of a closed set, and its preimage
  under the smooth projection `M → 𝔸_Q` is again a vanishing ideal.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

private lemma isReduced_comap_vanishingIdeal {X Y : Scheme.{u}} (h : X ⟶ Y) [Smooth h]
    (T : TopologicalSpace.Closeds Y) :
    IsReduced ((Scheme.IdealSheafData.vanishingIdeal T).comap h).subscheme := by
  let T' : TopologicalSpace.Closeds X := ⟨h.base ⁻¹' (T : Set Y), T.isClosed.preimage h.continuous⟩
  rw [Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h T T' rfl]
  exact Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal T'

private lemma comp_ι_apply_mem {B X Y : Scheme.{u}} (V : B.Opens) (a : X ⟶ Y)
    (g : Y ⟶ V.toScheme) (x : X) : (a ≫ g ≫ V.ι) x ∈ V := by
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact (g (a x)).2

/-- The model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m` of a toroidal chart, with boundary
`V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m` and the projection `pr_V : M → V ⊆ B`, is a log smooth `B`-scheme. -/
@[mmp "lem_tzn1_model_log_smooth"]
public theorem IsBaseChart.isLogSmoothOver_toroidalModel {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {b : B} {V : B.Opens} {r : ℕ}
    {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u)
    (Q : Type u) [AddCommMonoid Q] [IsToricAddMonoid Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q)
    (hθ : Function.Injective
      (Algebra.GrothendieckAddGroup.lift ((Algebra.GrothendieckAddGroup.of (M := Q)).comp θ)))
    (hθ' : ∀ i : ULift.{u} (Fin r), ¬ IsAddUnit (θ (Finsupp.single i 1))) (m : ℕ) :
    IsLogSmoothOver sB DB
      ((𝔸(ULift.{u} (Fin m); pullback
        (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
        pullback.fst
          (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))) ≫ V.ι)
      ((monoidToricBoundary k Q).comap
        ((𝔸(ULift.{u} (Fin m); _) ↘ _) ≫ pullback.snd
          (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))) := by
  haveI := hV.smooth
  refine ⟨?_, fun y => ⟨?_⟩⟩
  · haveI : Smooth ((𝔸(ULift.{u} (Fin m); pullback
        (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
        pullback.snd
          (V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
              fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
              CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤)))
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) := inferInstance
    exact isReduced_comap_vanishingIdeal _ _
  · refine ⟨V, r, u, ⟨?_, hV.smooth, hV.comap_monoidToricBoundary⟩, Q, θ, hθ, hθ', m, _,
      𝟙 _, inferInstance, ⟨y, rfl⟩, ?_, 𝟙 _, inferInstance, ?_, ?_⟩
    · exact comp_ι_apply_mem V _ _ y
    · rintro _ ⟨z, rfl⟩
      exact comp_ι_apply_mem V _ _ z
    · simp
    · rfl

end MMP
