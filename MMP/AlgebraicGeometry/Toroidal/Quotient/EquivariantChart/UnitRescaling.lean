module
public import MMP.AlgebraicGeometry.Toric.TorusPrincipalOpen
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart

/-!
# Rescaling the monomials of a toroidal chart map by units

Let `k` be a commutative ring, `f : W → B` a morphism of schemes and `D_W` a closed subscheme
of `W`, and let `(V, u, Q, θ, m, ξ, ψ₀)` be a toroidal chart of `(W, D_W, f)`
(`ToroidalChartOverBase`), with source `S̃` and model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Let
`υ : Q → 𝒪(S̃)ˣ` be any map and `ψ : S̃ → M` a morphism whose monomials differ from those of `ψ₀`
by these units: `ψ^* χ^q = υ(q) ψ₀^* χ^q` for all `q ∈ Q`. If `ψ` is étale on an open `U ⊆ S̃`,
then `ξ⁻¹(D_W) ∩ U = ψ⁻¹(V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m) ∩ U` as closed subschemes of `U`.

As sets this holds because `∂𝔸_Q = V(χ^{q₀})` for `q₀` the sum of a finite set of generators
of `Q`, and `ψ^* χ^{q₀} = υ(q₀) ψ₀^* χ^{q₀}` with `υ(q₀)` a unit. Both sides are reduced on `U`:
`V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m` is reduced, being smooth over the reduced `∂𝔸_Q`, and its preimages
under the étale maps `ψ|_U` and `ψ₀` are reduced. The boundary condition of the chart identifies
the preimage under `ψ₀` with `ξ⁻¹(D_W)`.

## Main results

* `ToroidalChartOverBase.comap_eq_of_appTop_monomial_eq_unit_mul`: the boundary identity
  of a toroidal chart survives a change of the chart map that multiplies the monomials by units,
  on any open where the new map is étale.

## Implementation notes

* Abramovich and Karu state this result for an equivariant chart neighbourhood
  (`EquivariantChartNeighborhood`). The group action plays no role in it, so it is stated for
  the underlying toroidal chart. For an equivariant chart neighbourhood `c` it applies to
  `c.toToroidalChartOverBase`, where `S̃` is `c.U`, `ξ` is `c.φ` and `ψ₀` is `c.ψ`.
* The model, the projection `ϖ : M → 𝔸_Q` and the boundary `ϖ⁻¹(∂𝔸_Q)` are written exactly as in
  `ToroidalChartOverBase`. The monomial `χ^q` on `M` is the pullback along `ϖ` of
  `AddMonoidAlgebra.of' k Q q`, viewed as a global section of `Spec k[Q]`.
* "`ψ` is étale on `U`" is `Etale (U.ι ≫ ψ)`. The intersections with `U` are scheme-theoretic
  preimages under `U.ι`. Both sides are reduced, so the equality of ideal sheaves is the
  equality as reduced closed subschemes of `U`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- For a finitely generated monoid `Q`, the preimage of the toric boundary under a smooth morphism
`g` is the reduced closed subscheme where the monomial `χ^{q₀}` vanishes, `q₀` the sum of
generators of `Q`. -/
private theorem exists_comap_monoidToricBoundary_eq {k : Type u} [CommRing k] {Q : Type u}
    [AddCommMonoid Q] [AddMonoid.FG Q] :
    ∃ q₀ : Q, ∀ {Y : Scheme.{u}}
      (g : Y ⟶ Spec (.of (AddMonoidAlgebra k Q))) [Smooth g],
      (monoidToricBoundary k Q).comap g =
        Scheme.IdealSheafData.vanishingIdeal
          ⟨((Y.basicOpen (g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q q₀))) : Set Y))ᶜ,
            (Y.basicOpen (g.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
            (AddMonoidAlgebra.of' k Q q₀)))).isOpen.isClosed_compl⟩ := by
  classical
  obtain ⟨S, hS, hfin⟩ :=
    (AddSubmonoid.fg_iff _).1 (AddMonoid.fg_def.1 (inferInstance : AddMonoid.FG Q))
  haveI : Fintype S := hfin.fintype
  let g : S → Q := fun i => (i : Q)
  have hg : AddSubmonoid.closure (Set.range g) = ⊤ := by
    rw [show Set.range g = S by ext x; simp [g]]
    exact hS
  obtain ⟨-, hrange⟩ := isOpenImmersion_and_range_eq_basicOpen_of_closure_range_eq_top k g hg
  refine ⟨∑ i, g i, fun {Y} h _ => ?_⟩
  let R := Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base
  have hRopen : IsOpen R := by
    have h1 := (PrimeSpectrum.basicOpen (AddMonoidAlgebra.of' k Q (∑ i, g i))).isOpen
    rw [← hrange] at h1
    exact h1
  have eP : monoidToricBoundary k Q =
      Scheme.IdealSheafData.vanishingIdeal ⟨Rᶜ, hRopen.isClosed_compl⟩ := by
    unfold monoidToricBoundary
    congr 1
    exact TopologicalSpace.Closeds.ext hRopen.isClosed_compl.closure_eq
  have hpre : ((Y.basicOpen (h.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q (∑ i, g i)))) : Set Y)) = h.base ⁻¹' R := by
    have this := Scheme.preimage_basicOpen h ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q (∑ i, g i)))
    rw [basicOpen_eq_of_affine] at this
    change ((Y.basicOpen (h.app ⊤ _) : Y.Opens) : Set Y) = _
    rw [← this]
    exact congrArg (h.base ⁻¹' ·) hrange.symm
  rw [eP, Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth h _
    ⟨h.base ⁻¹' Rᶜ, hRopen.isClosed_compl.preimage h.continuous⟩ rfl]
  congr 1
  refine TopologicalSpace.Closeds.ext ?_
  simp only [TopologicalSpace.Closeds.coe_mk, hpre, Set.preimage_compl]

/-- **The corrected chart map has the same boundary.** Let `c` be a toroidal chart with source
`S̃`, étale maps `ξ = c.φ`, `ψ₀ = c.ψ` and model `M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. Let `υ : Q → 𝒪(S̃)ˣ`
be any map, `ψ : S̃ ⟶ M` a morphism with `ψ^* χ^q = υ(q) ψ₀^* χ^q` for all `q ∈ Q`, and `U ⊆ S̃`
an open on which `ψ` is étale. Then `ξ⁻¹(D_W) ∩ U = ψ⁻¹(V ×_{𝔸^r} ∂𝔸_Q × 𝔸^m) ∩ U`. -/
@[mmp "lem_tzn1_qt_equivariant_chart_boundary"]
public theorem ToroidalChartOverBase.comap_eq_of_appTop_monomial_eq_unit_mul {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) :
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
    -- the projection `ϖ : M ⟶ 𝔸_Q`
    let prQ : 𝔸(ULift.{u} (Fin c.m); pullback a b) ⟶ Spec (.of (AddMonoidAlgebra k c.Q)) :=
      (𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b
    -- the monomial `χ^q` on `M`
    let χ : c.Q → Γ(𝔸(ULift.{u} (Fin c.m); pullback a b), ⊤) := fun q ↦
      prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv
        (AddMonoidAlgebra.of' k c.Q q))
    ∀ (υ : c.Q → Γ(c.U, ⊤)ˣ) (ψ : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b)),
      (∀ q : c.Q, ψ.appTop (χ q) = (υ q : Γ(c.U, ⊤)) * c.ψ.appTop (χ q)) →
      ∀ U : c.U.Opens, Etale (U.ι ≫ ψ) →
        (DW.comap c.φ).comap U.ι =
          (((monoidToricBoundary k c.Q).comap prQ).comap ψ).comap U.ι := by
  intro a b prQ χ υ ψ hψχ U hU
  haveI : Smooth a := c.isBaseChart.smooth
  haveI : Smooth prQ := by
    show Smooth ((𝔸(ULift.{u} (Fin c.m); pullback a b) ↘ pullback a b) ≫ pullback.snd a b)
    infer_instance
  obtain ⟨q₀, hq₀⟩ := exists_comap_monoidToricBoundary_eq (k := k) (Q := c.Q)
  haveI := c.etale_ψ
  haveI : Etale (U.ι ≫ c.ψ) := inferInstance
  haveI : Smooth (U.ι ≫ ψ ≫ prQ) := by
    rw [← Category.assoc]
    infer_instance
  haveI : Smooth (U.ι ≫ c.ψ ≫ prQ) := by
    rw [← Category.assoc]
    infer_instance
  have e : ∀ φ' : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b),
      (((monoidToricBoundary k c.Q).comap prQ).comap φ').comap U.ι =
        (monoidToricBoundary k c.Q).comap (U.ι ≫ φ' ≫ prQ) := by
    intro φ'
    rw [Scheme.IdealSheafData.comap_comp _ U.ι (φ' ≫ prQ),
      Scheme.IdealSheafData.comap_comp _ φ' prQ]
  have hbo : ∀ φ' : c.U ⟶ 𝔸(ULift.{u} (Fin c.m); pullback a b),
      U.toScheme.basicOpen ((U.ι ≫ φ' ≫ prQ).appTop ((Scheme.ΓSpecIso
        (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q₀))) =
        U.ι ⁻¹ᵁ c.U.basicOpen (φ'.appTop (χ q₀)) := by
    intro φ'
    rw [Scheme.preimage_basicOpen]
    rfl
  have hbo' : c.U.basicOpen (ψ.appTop (χ q₀)) = c.U.basicOpen (c.ψ.appTop (χ q₀)) := by
    rw [hψχ q₀, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ (υ q₀).isUnit, top_inf_eq]
  rw [c.comap_eq]
  refine (e c.ψ).trans (Eq.trans ?_ (e ψ).symm)
  rw [hq₀ (U.ι ≫ c.ψ ≫ prQ), hq₀ (U.ι ≫ ψ ≫ prQ), hbo, hbo, hbo']

end MMP
