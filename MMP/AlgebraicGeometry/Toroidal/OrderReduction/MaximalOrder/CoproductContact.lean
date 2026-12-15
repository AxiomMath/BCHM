module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalOrder.CoproductCover
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.RelativeLogDimension
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.EtalePullbackClass
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformSubmanifold

/-!
# The coproduct of a maximal contact datum is a maximal contact

Let `k` be a field of characteristic zero, `B` a `k`-scheme, `(W, D_W, f)` a log smooth `B`-scheme,
`(ℐ, a)` a marked ideal on `W`, with `ℐ` an ideal sheaf and `a` a natural number, and
`𝔡 = (U_α, H_α)_α` a maximal contact datum of `(ℐ, a)` (`MarkedIdeal.MaximalContactDatum`). Let
`p : W̃ = ∐_α U_α → W` be the morphism restricting to the inclusion `U_α ⊆ W` on every summand,
`p^*ℐ` the pullback of `ℐ` along `p`, `D_{W̃} = p⁻¹(D_W)_red`, and `H̃ ⊆ W̃` the closed subscheme
cut out by the kernel of the closed immersion `∐_α (H_α ↪ U_α) : ∐_α H_α → W̃`. Then `H̃` is a
maximal contact (`MarkedIdeal.IsMaximalContact`) for `(p^*ℐ, a)` on `(W̃, D_{W̃}, f ∘ p)`.

For an integer `n`, let `𝒞_n` be the class of triples `(W, ℐ, a)` with `(W, D_W, f)` log smooth
over an snc base `(B, D_B)`, every toroidal chart of `W` of relative logarithmic dimension at most
`n`, and `a ≥ 1`; let `𝒞_n^max ⊆ 𝒞_n` consist of those with `(ℐ, a)` of maximal logarithmic order
(`MarkedIdeal.HasMaximalLogOrder`). Let `𝒳` be the ideal of the homogenization `ℋ(p^*ℐ, a)`
(`MarkedIdeal.homogenization`), `𝒞(𝒳, a)` its coefficient ideal (`MarkedIdeal.coefficientIdeal`),
and `𝒞̃ = 𝒞(𝒳, a) 𝒪_{H̃}` the restriction of `𝒞(𝒳, a)` to `H̃`, where `H̃` carries the boundary
`(D_{W̃} ∩ H̃)_red` and the structure morphism `(f ∘ p)|_{H̃}`. If `(W, ℐ, a)` lies in `𝒞_n^max`,
then `(W̃, p^*ℐ, a)` lies in `𝒞_n^max` and `(H̃, 𝒞̃, a!)` lies in `𝒞_{n-1}`, where `a!` is the
factorial of `a`.

## Main results

* `MarkedIdeal.MaximalContactDatum.coproduct_contact`: `H̃` is a maximal contact for `(p^*ℐ, a)`,
  and if `(W, ℐ, a) ∈ 𝒞_n^max` then `(W̃, p^*ℐ, a) ∈ 𝒞_n^max` and `(H̃, 𝒞̃, a!) ∈ 𝒞_{n-1}`.

## Implementation notes

* `W̃` is `∐ fun α ↦ (𝔡.U α).toScheme`, `p` is `Limits.Sigma.desc fun α ↦ (𝔡.U α).ι`, the
  boundary of `W̃` is `(D_W.comap p).radical`, the ideal of `H̃` is
  `(Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker`, and the marked ideal on `H̃` is
  `⟨(coefficientIdeal (p ≫ f) D_{W̃} (homogenization (p ≫ f) D_{W̃} ⟨ℐ.comap p, a⟩)).I
  .comap H̃.subschemeι, a!⟩`.
* Membership in `𝒞_n^max` and in `𝒞_{n-1}` is stated as the explicit conjunction of the conditions
  defining these classes: an snc base, log smoothness, the bound on the relative logarithmic
  dimension of toroidal charts, `a ≥ 1`, and, for `𝒞_n^max`, maximal logarithmic order.
* Abramovich–Temkin–Włodarczyk [arXiv:1709.03185, §2.9] assume `a ≥ 1`; the maximal contact
  property of `H̃` holds without it, since it is inherited summand by summand from the maximal
  contacts `H_α`, so the statement does not assume `a ≥ 1`. Membership `(W, ℐ, a) ∈ 𝒞_n^max`
  includes `a ≥ 1`.
* [arXiv:1709.03185] works over `k = ℂ`; here `k` is any field of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.3
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- An inclusion of ideal sheaves can be checked after restriction to the members of a family of
open immersions whose images cover the scheme. -/
private theorem idealSheafData_le_of_comap_le {X : Scheme.{u}} {ι : Type*} {Y : ι → Scheme.{u}}
    (g : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (g i)] (hg : ⨆ i, (g i).opensRange = ⊤)
    {I J : X.IdealSheafData} (h : ∀ i, I.comap (g i) ≤ J.comap (g i)) : I ≤ J := by
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (ι := Σ i, (Y i).affineOpens)
    (fun V ↦ ⟨g V.1 ''ᵁ V.2.1, V.2.2.image_of_isOpenImmersion _⟩) ?_ ?_
  · refine eq_top_iff.2 fun x _ ↦ ?_
    have hx : x ∈ ⨆ i, (g i).opensRange := by rw [hg]; trivial
    obtain ⟨i, y, rfl⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨i, ⟨V, hV⟩⟩, ⟨y, hyV, rfl⟩⟩
  · rintro ⟨i, V⟩
    have hle := Scheme.IdealSheafData.le_def.1 (h i) V
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion] at hle
    exact (Ideal.comap_le_comap_iff_of_surjective _
      ((g i).appIso V).commRingCatIsoToRingEquiv.symm.surjective _ _).1 hle

namespace MarkedIdeal

namespace MaximalContactDatum

/-- **The coproduct of a maximal contact datum is a maximal contact.** For a maximal contact
datum `𝔡 = (U_α, H_α)` of a marked ideal `(ℐ, a)` on a log smooth `B`-scheme `(W, D_W, f)`, with
`p : W̃ = ∐ U_α ⟶ W`, boundary `D_{W̃} = p⁻¹(D_W)_red` and `H̃ = ∐ H_α ⊆ W̃`: `H̃` is a maximal
contact for `(p^*ℐ, a)` on `(W̃, D_{W̃}, p ≫ f)`; and if `(W, ℐ, a) ∈ 𝒞_n^max`, then
`(W̃, p^*ℐ, a) ∈ 𝒞_n^max` and `(H̃, 𝒞(ℋ(p^*ℐ, a)) 𝒪_{H̃}, a!) ∈ 𝒞_{n-1}`, with `H̃` carrying the
boundary `(D_{W̃} ∩ H̃)_red` and the structure morphism `H̃ ↪ W̃ ⟶ B`. -/
@[mmp "lem_tzn1_al_maximal_order_value_coproduct_contact"]
public theorem coproduct_contact {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {𝔞 : MarkedIdeal W} (hW : IsLogSmoothOver sB DB f DW)
    (𝔡 : MaximalContactDatum sB DB f DW 𝔞) :
    -- `H̃` is a maximal contact for `(p^*ℐ, a)` on `(W̃, p⁻¹(D_W)_red, p ≫ f)`
    IsMaximalContact sB DB
      ((Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
      (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
        (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical
      ⟨𝔞.I.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
        (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W), 𝔞.m⟩
      (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker ∧
    ∀ n : ℤ,
      -- `(W, ℐ, a) ∈ 𝒞_n^max`
      (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB f DW ∧
        (∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n) ∧
        1 ≤ 𝔞.m ∧ (true = true → 𝔞.HasMaximalLogOrder f DW)) →
      -- `(W̃, p^*ℐ, a) ∈ 𝒞_n^max`
      (IsSNCBase sB DB ∧
        IsLogSmoothOver sB DB
          ((Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
          (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
            (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical ∧
        (∀ (w : ((∐ fun α ↦ (𝔡.U α).toScheme : Scheme.{u})))
          (c : ToroidalChartOverBase sB DB
            ((Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
            (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
              (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical w),
          (c.relativeLogDimension : ℤ) ≤ n) ∧
        1 ≤ (⟨𝔞.I.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
          (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W), 𝔞.m⟩ : MarkedIdeal _).m ∧
        (true = true →
          HasMaximalLogOrder
            ((Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
            (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
              (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical
            ⟨𝔞.I.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
              (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W), 𝔞.m⟩)) ∧
      -- `(H̃, 𝒞̃, a!) ∈ 𝒞_{n-1}`
      (IsSNCBase sB DB ∧
        IsLogSmoothOver sB DB
          ((Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.subschemeι ≫
            (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
          ((DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
              (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical.comap
            (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.subschemeι).radical ∧
        (∀ (h : (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.subscheme)
          (c : ToroidalChartOverBase sB DB
            ((Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.subschemeι ≫
              (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
            ((DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
                (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical.comap
              (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.subschemeι).radical h),
          (c.relativeLogDimension : ℤ) ≤ n - 1) ∧
        1 ≤ (⟨(coefficientIdeal
            ((Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
            (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
              (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical
            (homogenization
              ((Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
              (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
                (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical
              ⟨𝔞.I.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
                (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W), 𝔞.m⟩)).I.comap
            (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.subschemeι,
          𝔞.m.factorial⟩ : MarkedIdeal _).m ∧
        (false = true →
          HasMaximalLogOrder
            ((Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.subschemeι ≫
              (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
            ((DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
                (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical.comap
              (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.subschemeι).radical
            ⟨(coefficientIdeal
              ((Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
              (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
                (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical
              (homogenization
                ((Limits.Sigma.desc fun α ↦ (𝔡.U α).ι : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W) ≫ f)
                (DW.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
                  (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W)).radical
                ⟨𝔞.I.comap (Limits.Sigma.desc fun α ↦ (𝔡.U α).ι :
                  (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W), 𝔞.m⟩)).I.comap
              (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker.subschemeι,
            𝔞.m.factorial⟩)) := by
  obtain ⟨-, hcov, hιp, hEt, -, -, hres⟩ := coproduct_cover hW 𝔡
  set p : (∐ fun α ↦ (𝔡.U α).toScheme) ⟶ W := Limits.Sigma.desc fun α ↦ (𝔡.U α).ι with hp
  haveI := hEt
  have hιpf : ∀ α, Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α ≫ p ≫ f = (𝔡.U α).ι ≫ f :=
    fun α ↦ by rw [← Category.assoc, hιp]
  have h1 : IsMaximalContact sB DB (p ≫ f) (DW.comap p).radical ⟨𝔞.I.comap p, 𝔞.m⟩
      (Limits.Sigma.map fun α ↦ (𝔡.H α).subschemeι).ker := by
    refine ⟨?_, ?_⟩
    · intro w hw
      have hw' : w ∈ ⨆ α, (Limits.Sigma.ι (fun α ↦ (𝔡.U α).toScheme) α).opensRange := by
        rw [hcov]; trivial
      obtain ⟨α, y, rfl⟩ := TopologicalSpace.Opens.mem_iSup.1 hw'
      have hY := (𝔡.isMaximalContact α).1
      rw [← hιpf α] at hY
      exact StrictTransformAux.exists_data_of_openImmersion _ _ _ (hres α).2 _ _ (hres α).1 hY y hw
    · show _ ≤ logDerivativeIdeal (p ≫ f) (DW.comap p).radical (𝔞.m - 1) (𝔞.I.comap p)
      rw [IsLogSmoothOver.logDerivativeIdeal_comap_of_smooth hW p]
      refine idealSheafData_le_of_comap_le _ hcov fun α ↦ ?_
      rw [(hres α).1, ← Scheme.IdealSheafData.comap_comp, hιp,
        ← IsLogSmoothOver.logDerivativeIdeal_comap_of_smooth hW,
        Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
          hW.isReduced]
      exact (𝔡.isMaximalContact α).2
  refine ⟨h1, fun n hC ↦ ?_⟩
  have h2 := logOrderReductionClass_comap_of_etale n true hC p
  exact ⟨h2, IsMaximalContact.logOrderReductionClass_coefficientIdeal_comap h2.1 h2.2.1
    h2.2.2.1 h1⟩

end MaximalContactDatum

end MarkedIdeal

end MMP

end
