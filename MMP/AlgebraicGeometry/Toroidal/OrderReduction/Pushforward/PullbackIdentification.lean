module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforward
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransform
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforwardStrictTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOfEqualSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.TorifiedModel.DirectSumReductionAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedAdaptedChartAux

/-!
# The strict transform in the blow-up along a pushforward

Let `B` be a scheme over a field `k` of characteristic zero with divisor `D_B`, `(Y, D_Y, f_Y)` a
log smooth `B`-scheme, `H_Y ⊆ Y` a `B`-submanifold, `(K_Y, d)` a pushforward to `Y`
(`IsCentrePushforward`) of a pair `(K_{H_Y}, d)` formed by an ideal sheaf `K_{H_Y}` on `H_Y` and an
integer `d ≥ 1`, `σ_Y : Y' → Y` the cobordant blow-up along the fractional ideal `K_Y^{1/d}` with
exceptional coordinate `s_Y` (`IsCobordantBlowup`) and `H'_Y ⊆ Y'` the strict transform of `H_Y`
(`cobordantStrictTransform`). Let `f_Z : Z → B` be a `B`-scheme with boundary `D_Z`, `φ : H_Y → Z`
an isomorphism of log smooth `B`-schemes, `L` an ideal sheaf on `Z` with
`φ^* J_e(L, d) = J_e(K_{H_Y}, d)` for all `e ∈ ℤ`, where `J_e(K, d)` is the ideal of sections of
weight `e` of `K^{1/d}` (`weightedSectionIdeal`), and `σ_Z : Z' → Z` the cobordant blow-up along
`L^{1/d}` with exceptional coordinate `s_Z`. Then there is a unique `φ' : H'_Y → Z'` with
`σ_Z ∘ φ' = φ ∘ σ_Y|_{H'_Y}` and `φ'^* s_Z = s_Y|_{H'_Y}`; it is an isomorphism of log smooth
`B`-schemes, and `s_Y|_{H'_Y}` is a non-zero-divisor on every open subset of `H'_Y`.

## Main results

* `IsCentrePushforward.existsUnique_isIso_cobordantStrictTransform`: existence and uniqueness of
  `φ'`, the fact that it is an isomorphism of log smooth `B`-schemes, and the regularity of
  `s_Y|_{H'_Y}`.

## Implementation notes

* The restriction `σ_Y|_{H'_Y} : H'_Y → H_Y` is an argument `σH` together with its defining
  equation `σH ≫ H_Y.subschemeι = H'_Y.subschemeι ≫ σ_Y`; since `H_Y.subschemeι` is a
  monomorphism this determines `σH`, and such a `σH` always exists.
* An isomorphism of log smooth `B`-schemes `φ : H_Y → Z` is an isomorphism of schemes compatible
  with the structure morphisms (`φ ≫ f_Z = H_Y.subschemeι ≫ f_Y`) and with the boundaries
  (`φ^* D_Z = (D_Y ∩ H_Y)_red`). For `φ'` the boundary of `H'_Y` is its boundary
  `(D_{Y'} ∩ H'_Y)_red` as a submanifold of `Y'`, with `D_{Y'} = (σ_Y^{-1}(D_Y) ∪ V(s_Y))_red`,
  and the boundary of `Z'` is `(σ_Z^{-1}(D_Z) ∪ V(s_Z))_red`.
* [ATW_relative], §4, proves the existence and uniqueness of `φ'` assuming further that `H_Y` has
  codimension `1`, that `(K_{H_Y}, d)` and `(L, d)` are centres and that `Z` is log smooth; none
  of these is assumed here, and the codimension of `H_Y` is arbitrary.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative], §4
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The radical of an ideal sheaf commutes with the preimage along an isomorphism. -/
private theorem comap_radical_of_isIso {X Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (I : Y.IdealSheafData) : I.radical.comap e = (I.comap e).radical := by
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.radical_ideal,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.comap_radical]

/-- **The strict transform in the blow-up along a pushforward.** Let `(K_Y, d)` be a pushforward
to the log smooth `B`-scheme `Y` of `(K_{H_Y}, d)` from a `B`-submanifold `H_Y`, `σ_Y : Y' ⟶ Y`
the cobordant blow-up along `K_Y^{1/d}` with exceptional coordinate `s_Y`, `H'_Y` the strict
transform of `H_Y` and `σH : H'_Y ⟶ H_Y` the restriction of `σ_Y`. Let `φ : H_Y ⟶ Z` be an
isomorphism of log smooth `B`-schemes, `L` an ideal sheaf on `Z` with
`φ^* J_e(L, d) = J_e(K_{H_Y}, d)` for all `e`, and `σ_Z : Z' ⟶ Z` the cobordant blow-up along
`L^{1/d}` with exceptional coordinate `s_Z`. Then there is a unique `φ' : H'_Y ⟶ Z'` with
`φ' ≫ σ_Z = σH ≫ φ` and `φ'^* s_Z = s_Y|_{H'_Y}`; every such `φ'` is an isomorphism compatible
with the structure morphisms to `B` and with the boundaries `(σ_Z⁻¹(D_Z) ∪ V(s_Z))_red` of `Z'`
and `(D_{Y'} ∩ H'_Y)_red` of `H'_Y`; and the restriction of `s_Y|_{H'_Y}` to every open subset of
`H'_Y` is a non-zero-divisor. -/
@[mmp "lem_tzn1_al_pushforward_pullback_identification"]
public theorem IsCentrePushforward.existsUnique_isIso_cobordantStrictTransform {k : Type u}
    [Field k] [CharZero k] {B Y Y' Z Z' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {fY : Y ⟶ B} {DY : Y.IdealSheafData} {HY : Y.IdealSheafData} {l : ℕ}
    {KHY : HY.subscheme.IdealSheafData} {KY : Y.IdealSheafData} {d : ℕ}
    (hY : IsLogSmoothOver sB DB fY DY) (hHY : IsSubmanifoldOverBase sB DB fY DY HY l)
    (hK : IsCentrePushforward sB DB fY DY HY KHY KY d)
    {σY : Y' ⟶ Y} {sY : Γ(Y', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σY ≫ fY ≫ sB))]
    (hσY : IsCobordantBlowup (fY ≫ sB) KY d σY sY)
    (σH : (cobordantStrictTransform σY sY HY).subscheme ⟶ HY.subscheme)
    (hσH : σH ≫ HY.subschemeι = (cobordantStrictTransform σY sY HY).subschemeι ≫ σY)
    {fZ : Z ⟶ B} {DZ : Z.IdealSheafData} (φ : HY.subscheme ⟶ Z) [IsIso φ]
    (hφf : φ ≫ fZ = HY.subschemeι ≫ fY) (hφD : DZ.comap φ = (DY.comap HY.subschemeι).radical)
    {L : Z.IdealSheafData}
    (hL : ∀ e : ℤ, (weightedSectionIdeal L d e).comap φ = weightedSectionIdeal KHY d e)
    {σZ : Z' ⟶ Z} {sZ : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σZ ≫ fZ ≫ sB))]
    (hσZ : IsCobordantBlowup (fZ ≫ sB) L d σZ sZ) :
    (∃! φ' : (cobordantStrictTransform σY sY HY).subscheme ⟶ Z',
        φ' ≫ σZ = σH ≫ φ ∧
          φ'.appTop sZ = (cobordantStrictTransform σY sY HY).subschemeι.appTop sY) ∧
      (∀ φ' : (cobordantStrictTransform σY sY HY).subscheme ⟶ Z', φ' ≫ σZ = σH ≫ φ →
        φ'.appTop sZ = (cobordantStrictTransform σY sY HY).subschemeι.appTop sY →
        IsIso φ' ∧
          φ' ≫ σZ ≫ fZ = (cobordantStrictTransform σY sY HY).subschemeι ≫ σY ≫ fY ∧
          (DZ.comap σZ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sZ})).radical.comap φ' =
            ((DY.comap σY ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sY})).radical.comap
              (cobordantStrictTransform σY sY HY).subschemeι).radical) ∧
      ∀ O : (cobordantStrictTransform σY sY HY).subscheme.Opens,
        ((cobordantStrictTransform σY sY HY).subschemeι.appTop sY |_ O) ∈
          nonZeroDivisors Γ((cobordantStrictTransform σY sY HY).subscheme, O) := by
  have hHJ : IsAdmissibleFor KY d HY 1 := by simpa using hK.le_weightedSectionIdeal_one
  obtain ⟨σH₀, hσH₀, inst, -, hbl⟩ := IsCentrePushforward.isCobordantBlowup_strictTransform hY hHY hK hσY
  have hσHeq : σH₀ = σH := by
    rw [← cancel_mono HY.subschemeι, hσH₀, hσH]
  subst hσHeq
  obtain ⟨σH₁, hσH₁, -, -, -, hbd⟩ :=
    hHY.exists_isCobordantBlowup_cobordantStrictTransform hY hK.isToroidalCentre hσY hHJ
  have hσH₁eq : σH₁ = σH₀ := by
    rw [← cancel_mono HY.subschemeι, hσH₁, hσH]
  subst hσH₁eq
  obtain ⟨hex, hiso⟩ := IsCobordantBlowup.existsUnique_iso_of_weightedSectionIdeal_eq φ
    hK.isToroidalCentre.pos hL hbl hσZ
  refine ⟨hex, fun φ' h1 h2 => ?_, fun O => ?_⟩
  · haveI := hiso φ' h1 h2
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [← Category.assoc, h1, Category.assoc, hφf, ← Category.assoc, hσH, Category.assoc]
    · rw [comap_radical_of_isIso,
        Helpers_lem_tzn1_qt_model_torific_reduction.comap_inf_of_isIso,
        ← Scheme.IdealSheafData.comap_comp, h1, Scheme.IdealSheafData.comap_comp, hφD,
        Helpers_lem_tzn1_cb_restricted_adapted_chart.comap_ofIdealTop_span_image',
        Set.image_singleton, h2, ← hbd]
  · exact hbl.appLE_mem_nonZeroDivisors (𝟙 _) O

end MMP

end
