module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.ToroidalChart
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.LogDerivationMonomialMultiple

/-!
# Monomials are nonzerodivisors on a toroidal chart

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of `(W, D_W, f)`, with
étale maps `φ : U ⟶ W` and `ψ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`. For `q ∈ Q` write `χ^q` also for
its pullback to `U` along `ψ` and the projection `M → 𝔸_Q`. Then for every open `U₁ ⊆ U` the
restriction of `χ^q` to `U₁` is a nonzerodivisor of the ring `𝒪(U₁)`.

The scheme `U` is normal and `U ∖ φ⁻¹(D_W)` is dense in `U`, and `χ^q` is a unit on
`U ∖ φ⁻¹(D_W)`, since `ψ` maps it into `V ×_{𝔸^r} T_Q × 𝔸^m`. Hence the germ of `χ^q` at every
point `x ∈ U₁` is a nonzero element of the domain `𝒪_{U,x}`, and a section `a ∈ 𝒪(U₁)` with
`a χ^q = 0` has all germs zero, so `a = 0`.

## Main results

* `ToroidalChartOverBase.monomial_mem_nonZeroDivisors`: the restriction of `χ^q` to any open
  `U₁ ⊆ U` lies in `nonZeroDivisors Γ(U, U₁)`.

## Implementation notes

* The monomial `χ^q` is the pullback of the global section `χ^q` of `Spec k[Q]` along
  `U ⟶ M ⟶ 𝔸_Q`, written as in `ToroidalChartOverBase.monomial_dvd_derivation_monomial`; its
  restriction to `U₁` is `Scheme.Hom.appLE` from `⊤` to `U₁`.
* The statement is made for every toroidal chart over any field `k`; that `(W, D_W, f)` is log
  smooth is not assumed, since the chart alone makes `U` log smooth (it is étale over the log
  smooth model `M`, with boundary `ψ⁻¹(∂M) = φ⁻¹(D_W)`). The source works over `ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- On a normal scheme, the restriction of a global section with nonzero germs everywhere to any
open is a nonzerodivisor. -/
private lemma restrict_mem_nonZeroDivisors {X : Scheme.{u}} [IsNormal X] (g : Γ(X, ⊤))
    (hg : ∀ z : X, X.presheaf.germ ⊤ z trivial g ≠ 0) (U₁ : X.Opens) :
    X.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op g ∈ nonZeroDivisors Γ(X, U₁) := by
  have main : ∀ a : Γ(X, U₁), X.presheaf.map (homOfLE (le_top : U₁ ≤ ⊤)).op g * a = 0 → a = 0 := by
    intro a ha
    refine TopCat.Presheaf.section_ext X.sheaf U₁ a 0 fun z hz => ?_
    have h' := congrArg (X.presheaf.germ U₁ z hz) ha
    rw [map_mul, map_zero, germ_res_top U₁ z hz] at h'
    have hD : IsDomain (X.presheaf.stalk z) := IsNormal.stalk_isDomain z
    rw [map_zero]
    exact (mul_eq_zero.1 h').resolve_left (hg z)
  exact mem_nonZeroDivisors_iff.2 ⟨main, fun a ha => main a (by rwa [mul_comm])⟩

open TopologicalSpace in
/-- On a normal scheme `X` with a smooth map `π` to `𝔸_Q` for which the complement of
`π⁻¹(∂𝔸_Q)` is dense, the pulled-back monomial `χ^q` has nonzero germs everywhere. -/
private lemma germ_pullback_monomial_ne_zero {k : Type u} [Field k] {Q : Type u}
    [AddCommMonoid Q] [IsToricAddMonoid Q] {X : Scheme.{u}}
    (π : X ⟶ Spec (.of (AddMonoidAlgebra k Q))) [Smooth π] [IsNormal X]
    (hdense : Dense (((monoidToricBoundary k Q).comap π).support : Set X)ᶜ) (q : Q) (z : X) :
    X.presheaf.germ ⊤ z trivial (π.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
      (AddMonoidAlgebra.of' k Q q))) ≠ 0 := by
  haveI : IsLocallyNoetherian (Spec (.of (AddMonoidAlgebra k Q))) := by
    obtain ⟨-, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
    infer_instance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let S0 : Closeds (Spec (.of (AddMonoidAlgebra k Q))) :=
    ⟨closure (Set.range (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k
      (Algebra.GrothendieckAddGroup.of (M := Q))))).base)ᶜ, isClosed_closure⟩
  have hbd : monoidToricBoundary k Q = Scheme.IdealSheafData.vanishingIdeal S0 := rfl
  let T : Closeds X := ⟨π.base ⁻¹' (S0 : Set _), S0.isClosed.preimage π.continuous⟩
  have hJ : (monoidToricBoundary k Q).comap π = Scheme.IdealSheafData.vanishingIdeal T := by
    rw [hbd]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth π S0 T rfl
  rw [hJ] at hdense
  have hT : Dense (T : Set X)ᶜ := by
    rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hdense
  have hu : ∀ x : X, x ∉ T → IsUnit (X.presheaf.germ ⊤ x trivial (π.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)))) := by
    intro x hx
    have hy : π x ∉ (monoidToricBoundary k Q).support := by
      intro h
      apply hx
      have : π x ∈ ((monoidToricBoundary k Q).support : Set _) := h
      rw [hbd, Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
      exact this
    have hunit := isUnit_germ_monomial (k := k) q (π x) hy
    have h := ConcreteCategory.congr_hom (π.germ_stalkMap ⊤ x trivial) ((Scheme.ΓSpecIso
      (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    have hu2 := hunit.map (ConcreteCategory.hom (π.stalkMap x))
    rwa [h] at hu2
  choose V hV hxV hdom hint using exists_isAffineOpen_isDomain (X := X)
  obtain ⟨y, hyV, hyT⟩ := hT.inter_open_nonempty (V z : Set X) (V z).isOpen ⟨z, hxV z⟩
  intro h0
  haveI := hdom z
  have h1 : X.presheaf.germ (V z) z (hxV z) (X.presheaf.map (homOfLE (le_top : V z ≤ ⊤)).op
      (π.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv
        (AddMonoidAlgebra.of' k Q q)))) = 0 := by
    rwa [germ_res_top]
  have h2 := germ_injective_of_isDomain (hV z) ⟨z, hxV z⟩ (h1.trans (map_zero _).symm)
  have h3 := germ_res_top (V z) y hyV (π.appTop ((Scheme.ΓSpecIso
    (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q)))
  rw [h2, map_zero] at h3
  exact (hu _ hyT).ne_zero h3.symm

/-- **Monomials are nonzerodivisors on a chart.** Let `c` be a toroidal chart with étale map
`ψ : U ⟶ M = V ×_{𝔸^r} 𝔸_Q × 𝔸^m`, let `U₁ ⊆ U` be open and `q ∈ Q`. Then the monomial `χ^q`,
pulled back to `U` along `ψ` and `M → 𝔸_Q` and restricted to `U₁`, is a nonzerodivisor of
`Γ(U, U₁)`. -/
@[mmp "lem_tzn1_log_derivations_chart_nonzerodivisor"]
public theorem ToroidalChartOverBase.monomial_mem_nonZeroDivisors {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens)
    (q : c.Q) :
    (c.ψ ≫ (𝔸(ULift.{u} (Fin c.m); _) ↘ _) ≫ pullback.snd
        (c.V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (c.V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin c.r) ↦ c.V.topIso.inv (c.u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin c.r) →₀ ℕ)) ⟶
              Γ(c.V.toScheme, ⊤)))
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k c.θ)))).appLE ⊤ U₁
        le_top
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k c.Q))).inv (AddMonoidAlgebra.of' k c.Q q)) ∈
      nonZeroDivisors Γ(c.U, U₁) := by
  haveI := c.etale_ψ
  haveI := c.isBaseChart.smooth
  have hM := IsBaseChart.isLogSmoothOver_toroidalModel c.isBaseChart c.Q c.θ c.injective_gp
    c.not_isAddUnit c.m
  have hLS := hM.comp_of_smooth c.ψ
  haveI : IsNormal c.U := hLS.isNormal
  have hd := hLS.dense_compl_support
  rw [Scheme.IdealSheafData.support_radical, ← Scheme.IdealSheafData.comap_comp] at hd
  simp only [Category.assoc] at hd
  have key := germ_pullback_monomial_ne_zero _ hd q
  exact restrict_mem_nonZeroDivisors _ key U₁

end MMP
