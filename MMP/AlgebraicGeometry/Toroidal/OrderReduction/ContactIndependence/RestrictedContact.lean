module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.GluingNeighbourhood
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.MaximalContact.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.EtalePullbackClass
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdealTestPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.SmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdealTestPullback

/-!
# Coefficient ideals restricted to the preimage of a maximal contact

Let `k` be a field of characteristic zero, `n` an integer, `(B, D_B)` an SNC base over `k`, and
`(Y, D_Y, f)` a log smooth `B`-scheme all of whose toroidal charts have relative logarithmic
dimension `≤ n`; let `(ℐ, a)` be a marked ideal on `Y`, `𝒳` the ideal of its homogenization
`ℋ(ℐ, a)` and `𝒞 = 𝒞(𝒳, a)` the coefficient ideal of `(𝒳, a)`. Let `H₁` be a maximal contact for
`(ℐ, a)`, `H₂` a closed subscheme of `Y`, `W̄` a scheme and `ψ, χ : W̄ ⟶ Y` étale morphisms with
`f ψ = f χ`, `ψ⁻¹(D_Y) = χ⁻¹(D_Y)`, `ψ^*𝒳 = χ^*𝒳` and `ψ⁻¹(H₁) = χ⁻¹(H₂)`. Let `H̄ = ψ⁻¹(H₁)`
with the restrictions `ψ_H : H̄ ⟶ H₁` and `χ_H : H̄ ⟶ H₂`. Then `H̄` is a `B`-submanifold of
codimension one of `(W̄, ψ⁻¹(D_Y)_red, f ψ)`; `ψ_H` and `χ_H` are étale test morphisms from the
same log smooth `B`-scheme `H̄` to `H₁` and `H₂`; the pullbacks `ψ_H^*(𝒞 𝒪_{H₁})` and
`χ_H^*(𝒞 𝒪_{H₂})` coincide; `H̄` is log smooth over `(B, D_B)`, all of its toroidal charts have
relative logarithmic dimension `≤ n - 1`; and the factorial `a!` of `a` satisfies `a! ≥ 1`.

## Main results

* `MarkedIdeal.IsMaximalContact.logOrderReductionClass_comap_subschemeMap_of_etale`: `H̄` is a
  `B`-submanifold, `ψ_H` and `χ_H` are étale test morphisms, and the pullbacks of `𝒞` to `H̄`
  along them coincide.

## Implementation notes

* `H̄` is the closed subscheme of `W̄` cut out by the pullback ideal sheaf `ψ⁻¹(H₁)`, and `ψ_H`,
  `χ_H` are the induced morphisms of closed subschemes; for `χ_H` the containment of `H₂` in
  the pushforward of `ψ⁻¹(H₁)` along `χ` comes from `ψ⁻¹(H₁) = χ⁻¹(H₂)`.
* With `ι_{H̄} : H̄ ⟶ W̄` the closed immersion, the structure of `H̄` is `f_{H̄} = ι_{H̄} ≫ ψ ≫ f`
  and `D_{H̄} = (ι_{H̄}⁻¹(ψ⁻¹(D_Y)_red))_red`, which is the structure
  `IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase` gives on `H̄` as a submanifold of `W̄`.
  Both test morphisms are stated from this one structure.
* The SNC base, log smoothness, dimension bound `≤ n - 1` and `a! ≥ 1` are stated as the
  defining conjunction of the class of marked ideals in `IsLogOrderReductionFunctor` with
  `maxOrder = false`, at the marked ideal `(ψ_H^*(𝒞 𝒪_{H₁}), a!)` on `H̄`.

## References

* J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846
* D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

/-- The reduced preimage of the reduction of an ideal sheaf is the reduced preimage of the ideal
sheaf itself. -/
private theorem radical_comap_radical {X Y : Scheme.{u}} (J : Y.IdealSheafData) (g : X ⟶ Y) :
    (J.radical.comap g).radical = (J.comap g).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := J.radical.comap g),
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := J.comap g),
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
  congr 2

/-- The induced morphism `g⁻¹(H) ⟶ H` of closed subschemes along an étale `g` is étale, being a
base change of `g`. -/
private theorem etale_subschemeMap {X Y : Scheme.{u}} (H : Y.IdealSheafData) (g : X ⟶ Y)
    [Etale g] (I : X.IdealSheafData) (hI : I = H.comap g) (h : H ≤ I.map g) :
    Etale (Scheme.IdealSheafData.subschemeMap I H g h) := by
  subst hI
  rw [← Scheme.IdealSheafData.comapIso_hom_snd]
  infer_instance

/-- **Coefficient ideals restricted to the preimage of a maximal contact.** Let `k` be a field of
characteristic zero, `n` an integer, `(B, D_B)` an SNC base over `k`, `(Y, D_Y, f)` a log smooth
`B`-scheme whose toroidal charts have relative logarithmic dimension `≤ n`, `𝔞 = (ℐ, a)` a marked
ideal with maximal contact `H₁`, `H₂` an ideal sheaf on `Y`, `W̄` a scheme and `ψ, χ : W̄ ⟶ Y`
étale morphisms with `f ψ = f χ`, `ψ⁻¹(D_Y) = χ⁻¹(D_Y)`, `ψ^*𝒳 = χ^*𝒳` for the ideal `𝒳` of
`ℋ(ℐ, a)`, and `ψ⁻¹(H₁) = χ⁻¹(H₂)`. Let `H̄ = ψ⁻¹(H₁)` with the restrictions `ψ_H : H̄ ⟶ H₁` and
`χ_H : H̄ ⟶ H₂`, and `𝒞 = 𝒞(𝒳, a)` the coefficient ideal of `(𝒳, a)`. Then `H̄` is a
`B`-submanifold of codimension one of `(W̄, ψ⁻¹(D_Y)_red, f ψ)`, `ψ_H` and `χ_H` are étale test
morphisms from `(H̄, (ψ⁻¹(D_Y)_red ∩ H̄)_red, (f ψ)|_{H̄})`, `ψ_H^*(𝒞 𝒪_{H₁}) = χ_H^*(𝒞 𝒪_{H₂})`,
`H̄` is log smooth over `(B, D_B)` with toroidal charts of relative logarithmic dimension
`≤ n - 1`, and the factorial `a!` of `a` satisfies `a! ≥ 1`. -/
@[mmp "lem_tzn1_al_contact_independence_restricted_contact"]
public theorem IsMaximalContact.logOrderReductionClass_comap_subschemeMap_of_etale {k : Type u}
    [Field k] [CharZero k] {n : ℤ} {B Y W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : Y ⟶ B} {DY : Y.IdealSheafData} {𝔞 : MarkedIdeal Y}
    (hB : IsSNCBase sB DB) (hY : IsLogSmoothOver sB DB f DY)
    (hdim : ∀ (y : Y) (c : ToroidalChartOverBase sB DB f DY y), (c.relativeLogDimension : ℤ) ≤ n)
    {H₁ H₂ : Y.IdealSheafData} (hH₁ : 𝔞.IsMaximalContact sB DB f DY H₁)
    {ψ χ : W ⟶ Y} [Etale ψ] [Etale χ] (hf : ψ ≫ f = χ ≫ f)
    (hD : DY.comap ψ = DY.comap χ)
    (hX : (homogenization f DY 𝔞).I.comap ψ = (homogenization f DY 𝔞).I.comap χ)
    (hH : H₁.comap ψ = H₂.comap χ) :
    let ψH : (H₁.comap ψ).subscheme ⟶ H₁.subscheme :=
      Scheme.IdealSheafData.subschemeMap (H₁.comap ψ) H₁ ψ (H₁.le_map_comap ψ)
    let χH : (H₁.comap ψ).subscheme ⟶ H₂.subscheme :=
      Scheme.IdealSheafData.subschemeMap (H₁.comap ψ) H₂ χ (by rw [hH]; exact H₂.le_map_comap χ)
    let fH : (H₁.comap ψ).subscheme ⟶ B := (H₁.comap ψ).subschemeι ≫ ψ ≫ f
    let DH : (H₁.comap ψ).subscheme.IdealSheafData :=
      ((DY.comap ψ).radical.comap (H₁.comap ψ).subschemeι).radical
    let 𝒞 : Y.IdealSheafData := (coefficientIdeal f DY (homogenization f DY 𝔞)).I
    let 𝔠 : MarkedIdeal (H₁.comap ψ).subscheme :=
      ⟨(𝒞.comap H₁.subschemeι).comap ψH, 𝔞.m.factorial⟩
    IsSubmanifoldOverBase sB DB (ψ ≫ f) (DY.comap ψ).radical (H₁.comap ψ) 1 ∧
      Etale ψH ∧ Etale χH ∧
      IsTestMorphism sB DB (H₁.subschemeι ≫ f) (DY.comap H₁.subschemeι).radical sB DB fH DH ψH ∧
      IsTestMorphism sB DB (H₂.subschemeι ≫ f) (DY.comap H₂.subschemeι).radical sB DB fH DH χH ∧
      (𝒞.comap H₁.subschemeι).comap ψH = (𝒞.comap H₂.subschemeι).comap χH ∧
      (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB fH DH ∧
        (∀ (h : (H₁.comap ψ).subscheme) (c : ToroidalChartOverBase sB DB fH DH h),
          (c.relativeLogDimension : ℤ) ≤ n - 1) ∧
        1 ≤ 𝔠.m ∧ (false = true → 𝔠.HasMaximalLogOrder fH DH)) := by
  intro ψH χH fH DH 𝒞 𝔠
  have hψι : ψH ≫ H₁.subschemeι = (H₁.comap ψ).subschemeι ≫ ψ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hχι : χH ≫ H₂.subschemeι = (H₁.comap ψ).subschemeι ≫ χ :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  haveI hψH : Etale ψH := etale_subschemeMap H₁ ψ _ rfl _
  haveI hχH : Etale χH := etale_subschemeMap H₂ χ _ hH _
  have efψ : ψH ≫ H₁.subschemeι ≫ f = fH := by
    show _ = (H₁.comap ψ).subschemeι ≫ ψ ≫ f
    rw [← Category.assoc, hψι, Category.assoc]
  have efχ : χH ≫ H₂.subschemeι ≫ f = fH := by
    show _ = (H₁.comap ψ).subschemeι ≫ ψ ≫ f
    rw [← Category.assoc, hχι, Category.assoc, hf]
  have eDψ : ((DY.comap H₁.subschemeι).radical.comap ψH).radical = DH := by
    show _ = ((DY.comap ψ).radical.comap (H₁.comap ψ).subschemeι).radical
    rw [radical_comap_radical, ← Scheme.IdealSheafData.comap_comp, hψι,
      Scheme.IdealSheafData.comap_comp, radical_comap_radical]
  have eDχ : ((DY.comap H₂.subschemeι).radical.comap χH).radical = DH := by
    show _ = ((DY.comap ψ).radical.comap (H₁.comap ψ).subschemeι).radical
    rw [radical_comap_radical, ← Scheme.IdealSheafData.comap_comp, hχι,
      Scheme.IdealSheafData.comap_comp, radical_comap_radical, hD]
  have hcψ := FunctorialCoefficientAux.coefficientIdeal_comap_of_derivatives f (ψ ≫ f) DY
    (DY.comap ψ).radical ψ (fun I i ↦ hY.logDerivativeIdeal_comap_of_smooth ψ I i)
    (homogenization f DY 𝔞)
  have hcχ := FunctorialCoefficientAux.coefficientIdeal_comap_of_derivatives f (χ ≫ f) DY
    (DY.comap χ).radical χ (fun I i ↦ hY.logDerivativeIdeal_comap_of_smooth χ I i)
    (homogenization f DY 𝔞)
  rw [hf, hD, hX] at hcψ
  have hc : 𝒞.comap ψ = 𝒞.comap χ := congrArg (·.I) (hcψ.symm.trans hcχ)
  have tψ := IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := H₁.subschemeι ≫ f)
    (DW := (DY.comap H₁.subschemeι).radical) ψH
  have tχ := IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := H₂.subschemeι ≫ f)
    (DW := (DY.comap H₂.subschemeι).radical) χH
  rw [efψ, eDψ] at tψ
  rw [efχ, eDχ] at tχ
  have hcl := logOrderReductionClass_comap_of_etale (n - 1) false
    (hH₁.logOrderReductionClass_coefficientIdeal_comap hB hY hdim) ψH
  rw [efψ, eDψ] at hcl
  refine ⟨IsSubmanifoldOverBase.comap_of_smooth hH₁.1 ψ, hψH, hχH, tψ, tχ, ?_, hcl⟩
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hψι, hχι,
    Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hc]

end MarkedIdeal

end MMP

end
