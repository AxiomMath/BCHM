module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TestMorphism
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContactTestPullback
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizationTestPullback
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdealTestPullback
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizationTestPullback
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdealTestPullback

/-!
# Restricted coefficient ideals along étale morphisms

Let `B` be a scheme over a field `k` of characteristic zero, with a divisor `D_B`, and let
`(Y₀, D₀, f₀)` be a log smooth scheme over `(B, D_B)`. Let `(ℐ, a)` be a marked ideal on `Y₀` and
`H` a maximal contact for `(ℐ, a)` (`MarkedIdeal.IsMaximalContact`), with closed immersion
`i_H : H ⟶ Y₀`, structure morphism `f₀|_H = f₀ ∘ i_H` and boundary `D_H = (D₀ ∩ H)_red`. Let `𝒳` be
the ideal of the homogenization `ℋ(ℐ, a)` and `𝒞 = 𝒞(𝒳, a)` its coefficient ideal. For an ideal
sheaf `𝒥` on `Y₀`, write `𝒥 𝒪_H` for its restriction along `i_H`.

For an étale `q : Y ⟶ Y₀`, give `Y` the structure morphism `f₀ ∘ q` and boundary
`D_Y = q⁻¹(D₀)_red`, and let `q^*ℐ` be the pullback of `ℐ` to `Y`. Put `H_Y = q⁻¹(H)`, with closed
immersion `i_{H_Y} : H_Y ⟶ Y`, structure morphism `(f₀ ∘ q)|_{H_Y} = f₀ ∘ q ∘ i_{H_Y}` and boundary
`D_{H_Y} = (D_Y ∩ H_Y)_red`, and write `𝒥 𝒪_{H_Y}` for the restriction of an ideal sheaf `𝒥` on `Y`
along `i_{H_Y}`. Let `q_H : H_Y ⟶ H` be the restriction of `q`, write `q_H^*` for the pullback of
ideal sheaves along `q_H`, and let `𝒞_Y = 𝒞(𝒳_Y, a)`, where `𝒳_Y` is the ideal of `ℋ(q^*ℐ, a)`
formed on `Y`. Then

* `H_Y` is a maximal contact for `(q^*ℐ, a)`;
* `q_H` is étale, surjective if `q` is, `f₀|_H ∘ q_H = (f₀ ∘ q)|_{H_Y}` and
  `q_H⁻¹(D_H)_red = D_{H_Y}`, so `q_H` is a test morphism from `(H_Y, D_{H_Y}, (f₀ ∘ q)|_{H_Y})` to
  `(H, D_H, f₀|_H)`;
* `𝒞_Y 𝒪_{H_Y} = q_H^*(𝒞 𝒪_H)`.

The closed subscheme `H_Y` is the fibre product `Y ×_{Y₀} H`, and `q_H` is the base change of `q`
along `i_H`; thus `i_H ∘ q_H = q ∘ i_{H_Y}`.

## Main results

* `MarkedIdeal.IsMaximalContact.coefficientIdeal_comap_subschemeMap_of_etale`: `H_Y` is a maximal
  contact for `(q^*ℐ, a)`, `q_H` is an étale test morphism, surjective if `q` is, and
  `𝒞_Y 𝒪_{H_Y} = q_H^*(𝒞 𝒪_H)`.

## Implementation notes

* `H_Y` is the ideal sheaf `H.comap q` and `q_H` is
  `AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap (H.comap q) H q _`. The restriction
  `𝒥 𝒪_H` of an ideal sheaf is `𝒥.comap H.subschemeι`, and the structure morphism of a closed
  subscheme is `H.subschemeι ≫ f₀`.
* The boundary that a morphism `g : W ⟶ V` induces on `W` from a boundary `D` on `V` is the
  reduced preimage `(D.comap g).radical`.
* The marking `a` is an arbitrary natural number and `k` is an arbitrary field of characteristic
  zero: an étale morphism is a smooth test morphism, and maximal contacts, homogenizations and
  coefficient ideals pull back along smooth morphisms over any field of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.2–5.3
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

/-- **Restricted coefficient ideals along étale morphisms.** Let `B` be a scheme over a field `k`
of characteristic zero with a divisor `DB`, let `(Y₀, D₀, f₀)` be a log smooth scheme over
`(B, DB)`, `H` a maximal contact for the marked ideal `𝔞 = (ℐ, a)` and `q : Y ⟶ Y₀` étale. Give `Y`
the structure `(D_Y, q ≫ f₀)` with `D_Y = q⁻¹(D₀)_red`, write `q^*ℐ = ℐ.comap q`, let
`H_Y = q⁻¹(H)` and `q_H : H_Y ⟶ H` the restriction of `q`, with pullback of ideal sheaves
`q_H^*𝒥 = 𝒥.comap q_H`, give `H` and `H_Y` the boundaries `D_H = (D₀ ∩ H)_red` and
`D_{H_Y} = (D_Y ∩ H_Y)_red` and the restricted structure morphisms `f₀|_H = H.subschemeι ≫ f₀` and
`(q ≫ f₀)|_{H_Y}`, and write `𝒥 𝒪_H = 𝒥.comap H.subschemeι` for the restriction of an ideal sheaf.
Let `𝒞 = 𝒞(𝒳, a)` and `𝒞_Y = 𝒞(𝒳_Y, a)` be the coefficient ideals, where `𝒳` and `𝒳_Y` are the
ideals of the homogenizations `ℋ(ℐ, a)` and `ℋ(q^*ℐ, a)` (formed on `Y`). Then `H_Y` is a maximal
contact for `(q^*ℐ, a)`; `q_H` is étale, surjective if `q` is, compatible with the structure
morphisms and boundaries, and a test morphism from `(H_Y, D_{H_Y}, (q ≫ f₀)|_{H_Y})` to
`(H, D_H, f₀|_H)`; and `𝒞_Y 𝒪_{H_Y} = q_H^*(𝒞 𝒪_H)`. -/
@[mmp "lem_tzn1_al_maximal_order_value_coefficient_pullback"]
public theorem IsMaximalContact.coefficientIdeal_comap_subschemeMap_of_etale {k : Type u}
    [Field k] [CharZero k] {B Y₀ Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f₀ : Y₀ ⟶ B} {D₀ : Y₀.IdealSheafData} {𝔞 : MarkedIdeal Y₀} {H : Y₀.IdealSheafData}
    (hY₀ : IsLogSmoothOver sB DB f₀ D₀) (hH : 𝔞.IsMaximalContact sB DB f₀ D₀ H)
    (q : Y ⟶ Y₀) [Etale q] :
    let DY : Y.IdealSheafData := (D₀.comap q).radical
    let qH : (H.comap q).subscheme ⟶ H.subscheme :=
      Scheme.IdealSheafData.subschemeMap (H.comap q) H q (H.le_map_comap q)
    let DH : H.subscheme.IdealSheafData := (D₀.comap H.subschemeι).radical
    let DHY : (H.comap q).subscheme.IdealSheafData := (DY.comap (H.comap q).subschemeι).radical
    let 𝒞 : Y₀.IdealSheafData := (coefficientIdeal f₀ D₀ (homogenization f₀ D₀ 𝔞)).I
    let 𝒞Y : Y.IdealSheafData :=
      (coefficientIdeal (q ≫ f₀) DY (homogenization (q ≫ f₀) DY ⟨𝔞.I.comap q, 𝔞.m⟩)).I
    IsMaximalContact sB DB (q ≫ f₀) DY ⟨𝔞.I.comap q, 𝔞.m⟩ (H.comap q) ∧
      Etale qH ∧ (Surjective q → Surjective qH) ∧
      qH ≫ H.subschemeι ≫ f₀ = (H.comap q).subschemeι ≫ q ≫ f₀ ∧
      (DH.comap qH).radical = DHY ∧
      IsTestMorphism sB DB (H.subschemeι ≫ f₀) DH sB DB ((H.comap q).subschemeι ≫ q ≫ f₀) DHY
        qH ∧
      𝒞Y.comap (H.comap q).subschemeι = (𝒞.comap H.subschemeι).comap qH := by
  intro DY qH DH DHY 𝒞 𝒞Y
  have hι : qH ≫ H.subschemeι = (H.comap q).subschemeι ≫ q :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  haveI hqH : Etale qH := by
    show Etale (Scheme.IdealSheafData.subschemeMap _ _ _ _)
    rw [← Scheme.IdealSheafData.comapIso_hom_snd]
    infer_instance
  have hsurj : Surjective q → Surjective qH := fun _ ↦ by
    show Surjective (Scheme.IdealSheafData.subschemeMap _ _ _ _)
    rw [← Scheme.IdealSheafData.comapIso_hom_snd]
    infer_instance
  have ef : qH ≫ H.subschemeι ≫ f₀ = (H.comap q).subschemeι ≫ q ≫ f₀ := by
    rw [← Category.assoc, hι, Category.assoc]
  have eD : (DH.comap qH).radical = DHY := by
    show ((D₀.comap H.subschemeι).radical.comap qH).radical =
      ((D₀.comap q).radical.comap (H.comap q).subschemeι).radical
    rw [radical_comap_radical, ← Scheme.IdealSheafData.comap_comp, hι,
      Scheme.IdealSheafData.comap_comp, radical_comap_radical]
  have t := IsTestMorphism.of_smooth (sB := sB) (DB := DB) (f := H.subschemeι ≫ f₀) (DW := DH) qH
  rw [ef, eD] at t
  have hd : ∀ (I : Y₀.IdealSheafData) (i : ℕ),
      logDerivativeIdeal (q ≫ f₀) DY i (I.comap q) = (logDerivativeIdeal f₀ D₀ i I).comap q :=
    fun I i ↦ hY₀.logDerivativeIdeal_comap_of_smooth q I i
  have hX := HomogPullbackAux.homogenization_comap_of_logDerivativeIdeal_comap
    (f' := q ≫ f₀) (DW' := DY) (g := q) (fun a I ↦ hd I a) 𝔞
  have hc := FunctorialCoefficientAux.coefficientIdeal_comap_of_derivatives f₀ (q ≫ f₀) D₀ DY q
    hd (homogenization f₀ D₀ 𝔞)
  have hC : 𝒞Y = 𝒞.comap q := by
    show (coefficientIdeal (q ≫ f₀) DY (homogenization (q ≫ f₀) DY ⟨𝔞.I.comap q, 𝔞.m⟩)).I = _
    rw [hX]
    exact congrArg (·.I) hc
  refine ⟨⟨IsSubmanifoldOverBase.comap_of_smooth hH.1 q, ?_⟩, hqH, hsurj, ef, eD, t, ?_⟩
  · show H.comap q ≤ logDerivativeIdeal (q ≫ f₀) DY (𝔞.m - 1) (𝔞.I.comap q)
    rw [hd 𝔞.I (𝔞.m - 1)]
    exact (Scheme.IdealSheafData.map_gc q).monotone_l hH.2
  · rw [hC, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hι]

end MarkedIdeal

end MMP

end
