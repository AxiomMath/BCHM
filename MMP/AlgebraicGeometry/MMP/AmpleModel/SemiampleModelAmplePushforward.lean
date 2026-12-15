module
public import MMP.AlgebraicGeometry.MMP.AmpleModel.AmpleModelOfSemiampleModel

/-!
# A semiample model with ample push-forward is the ample model

Let `π : X ⟶ U` be a morphism of normal projective varieties over a field `k`, `D` an
`ℝ`-divisor on `X` and `f : X ⤏ Y` a semiample model of `D` over `U`. If the push-forward
`f_* D` is ample over `U`, then `f`, together with `f_* D`, is an ample model of `D` over `U`.

## Main results

* `BCHM.RationalMap.IsSemiampleModel.isAmpleModel_transformDivisor`: a semiample model `f` of
  `D` over `U` with `f_* D` ample over `U` is, together with `f_* D`, an ample model of `D`.

## Implementation notes

All schemes are varieties over `k` through their structure morphisms `s_X`, `s_Y`, `s_U` to
`Spec k`, and `π`, `π_Y` are morphisms over `k`: `π ≫ s_U = s_X` and `π_Y ≫ s_U = s_Y`. The
push-forward `f_* D` is `Mori.RationalMap.transformDivisor f D`, and its ampleness over `U` is
`Flips.IsRelativelyAmple π_Y (f_* D)`. That `D` is `ℝ`-Cartier is not a separate hypothesis: it
is implied by the pull-back of `D` to a common resolution that is part of
`BCHM.RationalMap.IsSemiampleModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.6.6(4)][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

private theorem rLE_refl' {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] (π : X ⟶ U) (D : RDivisor X) : RDivisor.RLinearlyEquivalentOver π D D :=
  ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

private theorem rationalMap_compHom_id' {X Y : Scheme.{u}} (f : X.RationalMap Y) :
    f.compHom (𝟙 Y) = f := by
  obtain ⟨g, rfl⟩ := Quotient.exists_rep f
  exact congrArg Scheme.PartialMap.toRationalMap (Scheme.PartialMap.compHom_id g)

/-- A divisor on a normal locally Noetherian scheme is its own pull-back along the identity. -/
private theorem divisor_isPullback_id' {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    (D : Divisor X)
    (hD : ∀ C : irreducibleComponents X, (𝟙 X) (componentGenericPoint X C) ∉ D.supp) :
    D.IsPullback (𝟙 X) hD D := by
  intro U φ hφ E hE
  have hηU : componentGenericPoint X E.component ∈ U := E.map_componentGenericPoint_mem (𝟙 X) hE
  have hW : componentGenericPoint X E.component ∈ E.component.1 :=
    (isGenericPoint_componentGenericPoint X E.component).mem
  let a := Units.map (RationalFunctions.component X E.component).toMonoidHom φ
  have ha : (stalkToRationalFunctions X hW).hom a = (φ : RationalFunctions X) E.component := by
    simp [stalkToRationalFunctions, a, RationalFunctions.component]
  rw [pullbackComponent_eq hD hφ hηU hW a ha, hφ E hE, PrimeDivisor.ord_eq_ordUnit]
  congr 1
  ext
  simp [a]
  rfl

/-- **A semiample model with ample push-forward is the ample model.** Let `π : X ⟶ U` be a
morphism of normal projective varieties over `k` and `f : X ⤏ Y` a semiample model of the
`ℝ`-divisor `D` over `U`, with `π_Y : Y ⟶ U`. If `f_* D` is ample over `U`, then `(f, f_* D)` is
an ample model of `D` over `U`. -/
@[mmp "lem_bcv_ample_iv_a"]
public theorem IsSemiampleModel.isAmpleModel_transformDivisor {k : Type u} [Field k]
    {X Y U : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] [IsNormal U]
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) (hπY : πY ≫ sU = sY)
    {f : X.RationalMap Y} {D : RDivisor X}
    (hf : IsSemiampleModel sX sY π πY f D)
    (hA : IsRelativelyAmple πY (Mori.RationalMap.transformDivisor f D)) :
    IsAmpleModel sX sY π πY f D (Mori.RationalMap.transformDivisor f D) := by
  classical
  have hYnv := hf.isNormalVariety
  haveI : IsIntegral Y := hYnv.1.toIsIntegral
  have hXn : IsNormalVariety k sX := ⟨inferInstance, inferInstance⟩
  have hUn : IsNormalVariety k sU := ⟨inferInstance, inferInstance⟩
  have hπYp : IsGrothendieckProjective πY :=
    hf.isNonPositive.isBirationalContractionOver.isGrothendieckProjective_target
  have hcontr : IsContraction k sY sY (𝟙 Y) := by
    refine ⟨hYnv.1, hYnv.1, Category.id_comp _, inferInstance, fun V => ?_⟩
    infer_instance
  obtain ⟨m, r, L, -, -, hL, hAe⟩ := id hA
  have hcart : IsCartierCombination (Mori.RationalMap.transformDivisor f D) :=
    ⟨m, r, L, fun j => (hL j).1, hAe⟩
  have hpb : IsRCartierPullback (𝟙 Y) (Mori.RationalMap.transformDivisor f D)
      (Mori.RationalMap.transformDivisor f D) := by
    obtain ⟨m, r, L, hLc, hDe⟩ := hcart
    exact ⟨m, r, L, L, hLc, hDe, fun j => ⟨fun Z =>
      map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 Y) (L j) Z,
      divisor_isPullback_id' (L j) _⟩, hDe⟩
  have := IsSemiampleModel.isAmpleModel_compHom (f := f) (h := 𝟙 Y) (H := _) (G := _)
    hXn hX hUn hU hπ hf hcontr hπYp (Category.id_comp _) hA hpb
    (rLE_refl' πY _)
  rwa [rationalMap_compHom_id'] at this

end MMP.BCHM.RationalMap
