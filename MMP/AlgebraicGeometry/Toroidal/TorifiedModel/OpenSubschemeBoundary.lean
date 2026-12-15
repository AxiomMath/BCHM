module
public import MMP.AlgebraicGeometry.Toroidal.BaseChart
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# The boundary of an open subscheme of a smooth model

Let `(V, u_1, …, u_r)` be a base chart (`IsBaseChart`), `G` a commutative monoid with a
homomorphism `θ_G : ℕ^r → G`, `c ≥ 0`, and `Y = V ×_{𝔸^r} 𝔸_G × 𝔸^c`, the fibre product being
formed with `u : V → 𝔸^r` and the morphism `𝔸_G → 𝔸^r` induced by `θ_G`, with projection
`ϖ : Y → 𝔸_G`. Let `ι : O → Y` be an open immersion and `D ⊆ O` a reduced closed subscheme. If
the scheme-theoretic preimage `ι⁻¹(ϖ⁻¹(∂𝔸_G))` of the (reduced) toric boundary has the same
underlying set as `D`, then it equals `D` as a closed subscheme of `O`.

The reason is that `ϖ` is smooth, being a base change of the smooth morphism `u` followed by the
projection of an affine space, so `ϖ⁻¹(∂𝔸_G)` is smooth over the reduced scheme `∂𝔸_G` and hence
reduced; so is its open subscheme `ι⁻¹(ϖ⁻¹(∂𝔸_G))`, and two reduced closed subschemes with the
same support coincide.

## Main results

* `IsBaseChart.comap_comap_monoidToricBoundary_eq_of_support_eq`: the equality
  `ι⁻¹(ϖ⁻¹(∂𝔸_G)) = D` of ideal sheaves on `O`, given the equality of supports.

## Implementation notes

* The model `Y = V ×_{𝔸^r} 𝔸_G × 𝔸^c` is `𝔸(ULift (Fin c); V ×_{𝔸^r} 𝔸_G)`, and `𝔸^r` is
  `Spec k[ULift (Fin r) →₀ ℕ]`, as in `IsBaseChart`.
* Closed subschemes are recorded by their ideal sheaves; the toric boundary is
  `monoidToricBoundary`, scheme-theoretic preimages are `Scheme.IdealSheafData.comap`, a closed
  subscheme `D` is reduced when `D.radical = D`, and its underlying set is
  `Scheme.IdealSheafData.support`.
* Abramovich–Temkin take `G` to be a toric monoid. The argument uses only that `∂𝔸_G` is
  reduced, which holds for every commutative monoid, so no hypothesis on `G` is imposed.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- **The boundary of an open subscheme of a smooth model.** Let `(V, u)` be a base chart,
`θ_G : ℕ^r → G` a monoid homomorphism, `Y = V ×_{𝔸^r} 𝔸_G × 𝔸^c` with projection
`ϖ : Y ⟶ 𝔸_G`, `ι : O ⟶ Y` an open immersion and `D` a reduced closed subscheme of `O`. If the
scheme-theoretic preimage `ι⁻¹(ϖ⁻¹(∂𝔸_G))` has the same support as `D`, then the two are equal
as closed subschemes of `O`. -/
@[mmp "lem_tzn1_qt_model_torific_reduced_boundary"]
public theorem IsBaseChart.comap_comap_monoidToricBoundary_eq_of_support_eq
    {k : Type u} [Field k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {b : B} {V : B.Opens} {r : ℕ} {u : Fin r → Γ(B, V)} (hV : IsBaseChart sB DB b V u)
    (G : Type u) [AddCommMonoid G] (θG : (ULift.{u} (Fin r) →₀ ℕ) →+ G) (c : ℕ) :
    -- the morphism `u : V ⟶ 𝔸^r`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
          CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `𝔸_G ⟶ 𝔸^r` induced by `θ_G`
    let cG : Spec (.of (AddMonoidAlgebra k G)) ⟶
        Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θG))
    -- the projection `ϖ : Y = V ×_{𝔸^r} 𝔸_G × 𝔸^c ⟶ 𝔸_G`
    let prG : 𝔸(ULift.{u} (Fin c); pullback a cG) ⟶ Spec (.of (AddMonoidAlgebra k G)) :=
      (𝔸(ULift.{u} (Fin c); pullback a cG) ↘ pullback a cG) ≫ pullback.snd a cG
    ∀ {O : Scheme.{u}} (ι : O ⟶ 𝔸(ULift.{u} (Fin c); pullback a cG)) [IsOpenImmersion ι]
      (D : O.IdealSheafData), D.radical = D →
      (((monoidToricBoundary k G).comap prG).comap ι).support = D.support →
      ((monoidToricBoundary k G).comap prG).comap ι = D := by
  intro a cG prG O ι _ D hD hs
  haveI : Smooth a := hV.smooth
  haveI : Smooth prG := by
    haveI : Finite (ULift.{u} (Fin c)) := inferInstance
    exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  haveI : Smooth (ι ≫ prG) := MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
  obtain ⟨T, hT⟩ : ∃ T : TopologicalSpace.Closeds (Spec (.of (AddMonoidAlgebra k G))),
      monoidToricBoundary k G = Scheme.IdealSheafData.vanishingIdeal T := ⟨_, rfl⟩
  rw [hT] at hs ⊢
  let T' : TopologicalSpace.Closeds O :=
    ⟨(ι ≫ prG).base ⁻¹' (T : Set _), T.isClosed.preimage (ι ≫ prG).continuous⟩
  have h1 : ((Scheme.IdealSheafData.vanishingIdeal T).comap prG).comap ι =
      Scheme.IdealSheafData.vanishingIdeal T' := by
    rw [← Scheme.IdealSheafData.comap_comp]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth
      (ι ≫ prG) T T' rfl
  have h2 : (Scheme.IdealSheafData.vanishingIdeal T').support = T' :=
    TopologicalSpace.Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal T')
  rw [h1] at hs ⊢
  rw [h2] at hs
  have h3 : D = Scheme.IdealSheafData.vanishingIdeal D.support := by
    rw [Scheme.IdealSheafData.vanishingIdeal_support, hD]
  rw [h3, ← hs]

end MMP
