module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.AmpleModel
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalEffectiveFixed
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Dimension.LocallyOfFiniteType
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
public import MMP.AlgebraicGeometry.MMP.ExceptionalCodimensionCartier

/-!
# Ample models of a pull-back plus an exceptional divisor

Let `π : X ⟶ U` be a morphism from a normal variety `X`, `f : X' ⟶ X` a projective birational
morphism from a normal variety `X'`, `D` an `ℝ`-Cartier divisor on `X` and `E ≥ 0` an `ℝ`-Cartier
divisor on `X'` with every component exceptional over `X`. Let `g : X ⤏ Z` be a rational map to a
normal variety `Z` over `U` and `H` an `ℝ`-divisor on `Z`. If `(g, H)` is an ample model of `D`
over `U`, then `(g ∘ f, H)` is an ample model of `f^* D + E` over `U`, where `X'` lies over `U` via
`π ∘ f`.

## Main results

* `IsAmpleModel.pullback_add_exceptional`: if `(g, H)` is an ample model of `D` over `U`, then
  `(g ∘ f, H)` is an ample model of `f^* D + E` over `U`.

## Implementation notes

The pull-back `f^* D` is an `ℝ`-divisor `fD` on `X'` with `IsRCartierPullback f D fD`, and a
component `P` of `E` is exceptional over `X` in the sense of `IsExceptionalPrimeDivisor`. The
composite `g ∘ f` is the composite of rational maps `f.toRationalMap.comp g`, defined when `X'` is
integral, `X` is nonempty and `f` is dominant. Accordingly `IsAmpleModel.pullback_add_exceptional`
takes the instances `[IsIntegral X']`, `[Nonempty X]` and `[IsDominant f]` as hypotheses, although
the integrality of `X'`, the nonemptiness of `X` and the dominance of `f` follow from `X'` being a
normal variety and `f` being birational.

The scheme `U` and the morphism `π` are arbitrary, whereas [BCHM], §3.6 takes `U` to be a normal
projective variety and `π` projective. The definition `IsAmpleModel` makes sense for an arbitrary
`π`, and `IsAmpleModel.pullback_add_exceptional` assumes nothing of `π`: for a projective
birational morphism `p' : W ⟶ X'` from a normal variety, the composite `p' ≫ f : W ⟶ X` is
projective, because `X`, being a variety, is quasi-compact and quasi-separated.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], §3.6
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Divisors

/-- **The components of the pull-back of an exceptional divisor are exceptional.** Let
`f : X' ⟶ X` and `p' : W ⟶ X'` be proper birational morphisms of normal varieties and `PE` the
pull-back of an `ℝ`-Cartier divisor `E` on `X'` whose components are exceptional over `X`. Then
every component of `PE` is exceptional over `X` for `p' ≫ f`. -/
private theorem isExceptionalPrimeDivisor_comp_of_coeff_ne_zero {k : Type u} [Field k]
    {X X' W : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian X'] [IsNormal X']
    [IsLocallyNoetherian W] [IsNormal W]
    (hX : IsNormalVariety k sX) {f : X' ⟶ X} [IsProper f] (hX' : IsNormalVariety k (f ≫ sX))
    (hfb : IsBirationalMorphism f) {p' : W ⟶ X'} [IsProper p']
    (hW : IsNormalVariety k (p' ≫ f ≫ sX)) (hb : IsBirationalMorphism p')
    (hpb : IsBirationalMorphism (p' ≫ f)) {E : RDivisor X'} {PE : RDivisor W}
    (hPE : IsRCartierPullback p' E PE)
    (hEexc : ∀ P ∈ E.support, IsExceptionalPrimeDivisor sX f P)
    {P' : Mori.PrimeDivisor W} (hP' : PE.coeff P' ≠ 0) :
    IsExceptionalPrimeDivisor sX (p' ≫ f) P' := by
  classical
  by_contra hne
  have hXi : IsIntegral X := hX.1.toIsIntegral
  have hX'i : IsIntegral X' := hX'.1.toIsIntegral
  have hWi : IsIntegral W := hW.1.toIsIntegral
  have hlft : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  have hsep : IsSeparated sX := hX.1.toIsSeparated
  have hsep' : IsSeparated (f ≫ sX) := hX'.1.toIsSeparated
  have hqc : QuasiCompact sX := hX.1.toQuasiCompact
  have hcX : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have : IsDominant f := hfb.isDominant
  have : IsDominant p' := hb.isDominant
  have hW' : IsNormalVariety k ((p' ≫ f) ≫ sX) := by rwa [Category.assoc]
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_natCast_of_locallyOfFiniteType sX
  obtain ⟨Q, hQ, -⟩ :=
    exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn (p' ≫ f) hW' hpb hne
  have hfx : f (p' P'.genericPoint) = Q.genericPoint := hQ
  have hbij := hfb.functionFieldMap_bijective
  obtain ⟨Q', hQ', hiso, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hX' hfb Q
  haveI := Q.isDiscreteValuationRing_localRing
  haveI : ValuationRing (X.presheaf.stalk (f Q'.genericPoint)) := by rw [hQ']; infer_instance
  haveI : ValuationRing (X.presheaf.stalk (f (p' P'.genericPoint))) := by
    rw [hfx]; infer_instance
  haveI : IsIso (f.stalkMap (p' P'.genericPoint)) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hbij _
  have heq : Q'.genericPoint = p' P'.genericPoint :=
    MMP.Positivity.eq_of_isIso_stalkMap f hbij (x₁ := Q'.genericPoint)
      (x₂ := p' P'.genericPoint) (hfx.trans hQ'.symm)
  haveI : IsSeparated (X' ↘ ⊤_ Scheme) := by
    rw [show (X' ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hsome : Mori.RationalMap.transformPrimeDivisor (X := W) p'.toRationalMap P' = some Q' :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p' P' Q').2 heq.symm
  have hcoeff := IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hX' hW hb hPE hsome
  have hmem : Q' ∈ E.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hP' (hcoeff.trans h0)
  exact Helpers_lem_voc_sections_non_positive.false_of_isExceptionalPrimeDivisor sX hQ'
    (hEexc Q' hmem)

private theorem rLE_congr {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rw [e]; exact hAB⟩

end Divisors

/-- **Ample models of a pull-back plus an exceptional divisor.** Let `g : X ⤏ Z`, together with
`H`, be an ample model of `D` over `U`, where `X` is a normal variety. Let `f : X' ⟶ X` be a
projective birational morphism from a normal variety, `fD = f^* D`, and `E ≥ 0` an `ℝ`-Cartier
divisor on `X'` all of whose components are exceptional over `X`. Then `g ∘ f`, together with `H`,
is an ample model of `f^* D + E` over `U` (for `π ∘ f`). -/
@[mmp "lem_bsl_ample_model_pullback"]
public theorem IsAmpleModel.pullback_add_exceptional {k : Type u} [Field k] {X X' Z U : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian X'] [IsNormal X']
    [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z] [IsIntegral X'] [Nonempty X]
    {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} {π : X ⟶ U} {πZ : Z ⟶ U}
    {g : X.RationalMap Z} {D : RDivisor X} {H : RDivisor Z}
    (hg : IsAmpleModel sX sZ π πZ g D H) (hX : IsNormalVariety k sX)
    {f : X' ⟶ X} [IsDominant f] (hX' : IsNormalVariety k (f ≫ sX))
    (hfp : IsGrothendieckProjective f) (hfb : IsBirationalMorphism f)
    {fD : RDivisor X'} (hfD : IsRCartierPullback f D fD)
    {E : RDivisor X'} (hE : 0 ≤ E) (hEc : IsCartierCombination E)
    (hEexc : ∀ P ∈ E.support, IsExceptionalPrimeDivisor sX f P) :
    IsAmpleModel (f ≫ sX) sZ (f ≫ π) πZ (f.toRationalMap.comp g) (fD + E) H := by
  classical
  have hXi : IsIntegral X := hX.1.toIsIntegral
  have hqc : QuasiCompact sX := hX.1.toQuasiCompact
  have hcX : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hqsX : QuasiSeparatedSpace X := by
    haveI := hX.1.toIsSeparated
    haveI : QuasiSeparated sX := inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated sX
  haveI : IsProper f := IsProjective.isProper hfp
  refine ⟨?_, hg.isNormalVariety, hg.isGrothendieckProjective, hg.isOver.toRationalMap_comp f,
    hg.isOver_spec.toRationalMap_comp f, hg.isRelativelyAmple, ?_⟩
  · have hfDc : IsCartierCombination fD := by
      obtain ⟨m, r, L, L', hLc, -, hpb, rfl⟩ := hfD
      exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hLc j), rfl⟩
    exact Helpers_lem_bsl_snc_terminal.isCartierCombination_add hfDc hEc
  · intro W p' q hW hp'proj hb hex
    have hWi : IsIntegral W := hW.1.toIsIntegral
    haveI : IsDominant p' := hb.isDominant
    haveI : IsProper p' := IsProjective.isProper hp'proj
    have hW' : IsNormalVariety k ((p' ≫ f) ≫ sX) := by rwa [Category.assoc]
    have hpproj : IsGrothendieckProjective (p' ≫ f) := MMP.isProjective_comp hp'proj hfp
    have hpb : IsBirationalMorphism (p' ≫ f) :=
      MMP.Mori.isBirationalMorphism_comp_of_isBirational f p'
        (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hfb)
        (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hb)
    have hres := hb.exists_isInverse_compHom_comp hfb hpb hex
    obtain ⟨hcontr, hrest⟩ := hg.forall_resolution W (p' ≫ f) q hW' hpproj hpb hres
    refine ⟨by simpa only [Category.assoc] using hcontr, ?_⟩
    intro _ _ _ pD' qH hpD' hqH
    obtain ⟨pD, hpD, -⟩ := existsUnique_isRCartierPullback (p' ≫ f) hg.isCartierCombination
    obtain ⟨PE, hPE, -⟩ := existsUnique_isRCartierPullback p' hEc
    have hpDf : IsRCartierPullback p' fD pD := (IsRCartierPullback.comp_iff hfD).1 hpD
    have hsum : IsRCartierPullback p' (fD + E) (pD + PE) := by
      have := IsRCartierPullback.smul_add_smul hpDf hPE 1 1
      simpa only [one_smul] using this
    have hpD'eq : pD' = pD + PE := IsRCartierPullback.eq p' hpD' hsum
    have hPE0 : 0 ≤ PE :=
      (MMP.Fourfold.isEffective_of_isRCartierPullback p' hPE.isRCartier hE).2 PE hPE
    have hPEexc : ∀ P ∈ PE.support, IsExceptionalPrimeDivisor sX (p' ≫ f) P := fun P hP =>
      isExceptionalPrimeDivisor_comp_of_coeff_ne_zero hX hX' hfb hW hb hpb hPE hEexc
        (Finsupp.mem_support_iff.1 hP)
    obtain ⟨EW, hEW0, hEWlin, hEWmin⟩ := hrest pD qH hpD hqH
    simp only [Category.assoc] at hEWlin hEWmin
    refine ⟨EW + PE, add_nonneg hEW0 hPE0, ?_, ?_⟩
    · rw [hpD'eq]
      exact rLE_congr hEWlin (by abel)
    · intro C hC
      rw [hpD'eq] at hC
      have hle : PE ≤ C :=
        RDivisor.le_of_mem_realLinearSystemOver hX hW' hpb π hpD hPE0 hPEexc
          (by simpa only [Category.assoc] using hC)
      have hC' : C - PE ∈ RDivisor.realLinearSystemOver (p' ≫ f ≫ π) pD :=
        ⟨sub_nonneg.2 hle, rLE_congr hC.2 (by abel)⟩
      calc EW + PE ≤ (C - PE) + PE := add_le_add_left (hEWmin (C - PE) hC') PE
        _ = C := sub_add_cancel C PE

end MMP.BCHM.RationalMap
