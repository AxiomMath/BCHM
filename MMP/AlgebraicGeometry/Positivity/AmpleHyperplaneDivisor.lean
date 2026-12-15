module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.LinearSeries
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.ProjectiveSpace.HyperplaneBundleAmple
public import MMP.AlgebraicGeometry.ProjectiveSpace.ProjComparison

/-!
# A projective variety has an ample hyperplane divisor

Let `X` be a smooth projective variety over a field `k`. Then there are a closed immersion
`ι : X ⟶ ℙᴺ_k` over `k` and a Cartier divisor `H` on `X`, ample over `Spec k`, with
`𝒪_X(H) ≅ ι^* 𝒪_{ℙᴺ}(1)`.

## Main results

* `Flips.exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne`: the
  closed immersion and the ample hyperplane divisor.

## Implementation notes

In [BCHM] the base field is `ℂ`; here `k` is an arbitrary field. The projective space `ℙᴺ_k` is
`Intersection.ProjSpace k (ULift (Fin (N + 1)))` and its Serre line bundle `𝒪(1)` is
`Intersection.ProjSpace.twistOne`, as in `Intersection.IsVeryAmple`; the closed immersion is
required to commute with the structure morphisms to `Spec k`. Projectivity of `X` is
`IsGrothendieckProjective` of its structure morphism. The instances `IsLocallyNoetherian X`,
`IsNormal X` and `CompactSpace X` follow from smoothness and finite type over a field; they are
assumed because `Flips.IsRelativelyAmpleCartier` is stated under them.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori MMP.Intersection

/-- **A projective variety has an ample hyperplane divisor.** On a smooth projective variety `X`
over a field `k` there are a closed immersion `ι : X ⟶ ℙᴺ_k` over `k` and a Cartier divisor `H`,
ample over `Spec k`, with `𝒪_X(H) ≅ ι^* 𝒪_{ℙᴺ}(1)`. -/
@[mmp "lem_nak_hyperplane_divisor"]
public theorem exists_isRelativelyAmpleCartier_divisorialSheaf_iso_pullback_twistOne
    {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (hX : MMP.IsGrothendieckProjective sX) :
    ∃ (N : ℕ) (ι : X ⟶ ProjSpace k (ULift.{u} (Fin (N + 1)))) (H : Divisor X),
      IsClosedImmersion ι ∧ ι ≫ ProjSpace.toSpec k _ = sX ∧
      IsRelativelyAmpleCartier sX H ∧
      Nonempty (H.divisorialSheaf ≅ (Scheme.Modules.pullback ι).obj (ProjSpace.twistOne k _)) := by
  obtain ⟨N, i', hi', hcomp⟩ := isProjectiveMorphism_of_isProjective_of_isAffine sX hX
  let e := ProjSpace.isoProjectiveSpaceOver k N
  have hamp0 := MMP.Positivity.isAmple_pullback_projectiveSpaceTwistingSheaf N i'
  let L0 := (Scheme.Modules.pullback i').obj
    (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf N (Spec (.of k)))
  haveI hinv0 : Stacks.Ample.IsInvertibleModule X L0 := inferInstance
  obtain ⟨hcart, -, -, -, hdict, -⟩ := Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX
  obtain ⟨B, ⟨eB⟩⟩ := hdict L0 hinv0
  have hBc : B.IsCartier := hcart B
  haveI := hBc.isInvertibleModule_divisorialSheaf
  have hampB : Stacks.Ample.IsAmple X B.divisorialSheaf :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _ eB).2 hamp0
  have hrel := ((Stacks.AmpleRelativeFiniteType.tfae_six sX B.divisorialSheaf).out 1 2).1 hampB
  have hι : (i' ≫ e.inv) ≫ e.hom = i' := by simp
  let isoL : (Scheme.Modules.pullback (i' ≫ e.inv)).obj (ProjSpace.twistOne k _) ≅ L0 :=
    ((Scheme.Modules.pullback (i' ≫ e.inv)).mapIso (ProjSpace.twistOneIsoPullback k N)).symm ≪≫
      (Scheme.Modules.pullbackComp (i' ≫ e.inv) e.hom).app _ ≪≫
      (Scheme.Modules.pullbackCongr hι).app _
  refine ⟨N, i' ≫ e.inv, B, inferInstance, ?_, ⟨hBc, hrel.2⟩, ⟨eB ≪≫ isoL.symm⟩⟩
  rw [Category.assoc, ← ProjSpace.isoProjectiveSpaceOver_hom_over, Iso.inv_hom_id_assoc, hcomp]

end MMP.Flips

end
