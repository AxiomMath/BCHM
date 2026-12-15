module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.RelativeDimensionRank
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrder
import all MMP.AlgebraicGeometry.Toroidal.Chart.Rank

/-!
# Coefficient ideals restricted to a maximal contact

Let `(B, D_B)` be an SNC base (`IsSNCBase`) and let `(W, D_W, f)` be a log smooth `B`-scheme
(`IsLogSmoothOver`) all of whose toroidal charts have relative logarithmic dimension at most `n`.
Let `(ℐ, a)` be a marked ideal on `W`, let `𝒳` be the ideal of its homogenization `ℋ(ℐ, a)`
(`MarkedIdeal.homogenization`) and let `𝒞 = 𝒞(𝒳, a)` be the coefficient ideal of `(𝒳, a)`
(`MarkedIdeal.coefficientIdeal`). If `H` is a maximal contact for `(ℐ, a)`
(`MarkedIdeal.IsMaximalContact`), then `H`, with the boundary `(D_W ∩ H)_red` and the structure
morphism `f|_H`, is a log smooth `B`-scheme all of whose toroidal charts have relative logarithmic
dimension at most `n - 1`, and the marked ideal `(𝒞 𝒪_H, a!)` on `H` has `a! ≥ 1`.

## Main results

* `MarkedIdeal.IsMaximalContact.logOrderReductionClass_coefficientIdeal_comap`: for a maximal
  contact `H` of `(ℐ, a)`, the `B`-scheme `(H, (D_W ∩ H)_red, f|_H)` is log smooth over the SNC
  base `(B, D_B)`, its toroidal charts have relative logarithmic dimension at most `n - 1`, and the
  marked ideal `(𝒞 𝒪_H, a!)` has `a! ≥ 1`.

## Implementation notes

* In [ATW20] the triple `(W, ℐ, a)` is assumed to lie in the class `𝒞_n^max` of
  `IsLogOrderReductionFunctor`, whereas
  `MarkedIdeal.IsMaximalContact.logOrderReductionClass_coefficientIdeal_comap` assumes only that
  `(B, D_B)` is an SNC base, that `(W, D_W, f)` is log smooth over it and that its toroidal charts
  have relative logarithmic dimension at most `n`: neither maximal order nor `a ≥ 1` is needed.
* The conclusion is the defining conjunction of the class `𝒞_{n-1}` of
  `IsLogOrderReductionFunctor` (the case `maxOrder = false`), evaluated at the `B`-scheme
  `(H, (D_W ∩ H)_red, f|_H)` with `f|_H = H.subschemeι ≫ f` and
  `(D_W ∩ H)_red = (D_W.comap H.subschemeι).radical`, as in
  `IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase`, and the marked ideal
  `⟨𝒞.I.comap H.subschemeι, a!⟩`.
* Over a base field `k` of characteristic zero,
  `ToroidalChartOverBase.relativeLogDimension_eq_finrank_logDerivations` expresses the relative
  logarithmic dimension of a toroidal chart at a point through the logarithmic derivations at that
  point, so all toroidal charts of `H` at a point have the same relative logarithmic dimension.
  Hence every toroidal chart of `H` has relative logarithmic dimension at most `n - 1` once one
  chart of `H` built from a chart of `W` does. Accordingly `k` is assumed to have characteristic
  zero, whereas [ATW20] works over `k = ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*][ATW20], arXiv:2003.03659
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- The number of functions of a base chart is at most the rank of the group completion. -/
private theorem chart_r_le_finrank {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) :
    c.r ≤ Module.finrank ℤ (Algebra.GrothendieckAddGroup c.Q) := by
  obtain ⟨hfin, hfree⟩ := free_finite_grothendieck c.Q
  haveI := hfin
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (Algebra.GrothendieckAddGroup.lift
      ((Algebra.GrothendieckAddGroup.of (M := c.Q)).comp c.θ)).toIntLinearMap) c.injective_gp
  rw [finrank_grothendieck_finsupp_nat] at h
  simpa using h

namespace MarkedIdeal

/-- Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)` all of whose toroidal
charts have relative logarithmic dimension `≤ n`, let `𝔞 = (ℐ, a)` be a marked ideal on `W` and let
`𝒞` be the coefficient ideal `coefficientIdeal` of the homogenization `homogenization` of `𝔞`. If
`H` is a maximal contact for `𝔞`, then `H`, with boundary `(D_W ∩ H)_red` and structure morphism
`f|_H = H.subschemeι ≫ f`, is a log smooth `B`-scheme all of whose toroidal charts have relative
logarithmic dimension `≤ n - 1`, and the marked ideal `(𝒞 𝒪_H, a!)` on `H` has `a! ≥ 1`. -/
@[mmp "lem_tzn1_al_coefficient_class"]
public theorem IsMaximalContact.logOrderReductionClass_coefficientIdeal_comap {k : Type u}
    [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W} {H : W.IdealSheafData} {n : ℤ}
    (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    (hH : 𝔞.IsMaximalContact sB DB f DW H) :
    let 𝔠 : MarkedIdeal H.subscheme :=
      ⟨(coefficientIdeal f DW (homogenization f DW 𝔞)).I.comap H.subschemeι, 𝔞.m.factorial⟩
    IsSNCBase sB DB ∧ IsLogSmoothOver sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical ∧
      (∀ (h : H.subscheme)
        (c : ToroidalChartOverBase sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical h),
        (c.relativeLogDimension : ℤ) ≤ n - 1) ∧
      1 ≤ 𝔠.m ∧
      (false = true → 𝔠.HasMaximalLogOrder (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical) := by
  intro 𝔠
  have hsub : IsSubmanifoldOverBase sB DB f DW H 1 := hH.1
  have hW' := hW.subscheme_of_isSubmanifoldOverBase hsub
  refine ⟨hB, hW', ?_, Nat.factorial_pos _, nofun⟩
  intro h c
  have hmem : H.subschemeι.base h ∈ H.support := by
    have h0 : H.subschemeι h ∈ Set.range H.subschemeι := ⟨h, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at h0
    exact h0
  unfold IsSubmanifoldOverBase at hsub
  obtain ⟨U, hw, s, hrel, hid⟩ := hsub _ hmem
  unfold IsRelativeParameters at hrel
  obtain ⟨cW, x, hx, hn, hgerm⟩ := hrel
  obtain ⟨Ux, hxU, hcomap⟩ := exists_open_comap_eq cW.φ U H s hid
    (fun i => cW.ψ.appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩)) x _ hx hw
    (fun i => (hgerm i).1)
  have hH' : H.comap (Ux.ι ≫ cW.φ) = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range
      fun i : Fin 1 ↦ (Ux.ι ≫ cW.ψ).appTop (AffineSpace.coord _ ⟨Fin.castLE hn i⟩))) := hcomap
  obtain ⟨φH, ψH, h1, h2, h3, hE, hmem', hrange, hEψ, hpr, hcomap'⟩ :=
    ToroidalChartOverBase.exists_chart_subscheme H h cW x hx Ux hxU hn hH'
  haveI := hE
  haveI := hEψ
  let c₀ : ToroidalChartOverBase sB DB (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical h :=
    @ToroidalChartOverBase.mk _ _ _ _ sB DB (H.subschemeι ≫ f)
      (DW.comap H.subschemeι).radical h cW.V cW.r cW.u cW.isBaseChart cW.Q _ _ cW.θ
      cW.injective_gp cW.not_isAddUnit (cW.m - 1) _ φH hE hmem' hrange ψH hEψ hpr hcomap'
  have e : c.relativeLogDimension = c₀.relativeLogDimension := by
    obtain ⟨A, hA, hhA, -⟩ := exists_isAffineOpen_mem_and_subset (X := H.subscheme)
      (U := ⊤) (x := h) trivial
    exact (c.relativeLogDimension_eq_finrank_logDerivations hW' ⟨A, hA⟩ hhA).trans
      (c₀.relativeLogDimension_eq_finrank_logDerivations hW' ⟨A, hA⟩ hhA).symm
  have hd := hdim _ cW
  have hr := chart_r_le_finrank cW
  have h0 : c₀.relativeLogDimension =
      (cW.m - 1) + Module.finrank ℤ (Algebra.GrothendieckAddGroup cW.Q) - cW.r := rfl
  have h0' : cW.relativeLogDimension =
      cW.m + Module.finrank ℤ (Algebra.GrothendieckAddGroup cW.Q) - cW.r := rfl
  rw [e, h0]
  rw [h0'] at hd
  omega

end MarkedIdeal

end MMP

end
