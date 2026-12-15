module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.Step
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallBirationalMap
public import MMP.AlgebraicGeometry.Morphisms.Birational.IsoInCodimOneSmall
public import MMP.AlgebraicGeometry.MMP.Contraction.ProperBirationalContraction
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionsIsoInCodimOne

/-!
# A step of the minimal model program is a birational contraction

Let `π : X ⟶ U` be a morphism of varieties over `k`, let `K` be a divisor and `Δ` an
`ℝ`-divisor on `X`, and let `φ : X ⤏ Y` be a step of the minimal model program for `K + Δ` over
`U`, given by the contraction `f : X ⟶ Z` of an extremal ray, a morphism `πZ : Z ⟶ U` with
`f ≫ πZ = π`, and a morphism `fY : Y ⟶ Z`. Then `φ` is a birational contraction over `U` with
respect to `π` and `fY ≫ πZ`: it is a birational map over `U`, a morphism in codimension one, and
no prime divisor of `Y` is `φ⁻¹`-exceptional.

For a divisorial step, `φ` is the proper birational morphism `f` (up to the isomorphism `fY`) onto
the normal variety `Z`, so every prime divisor of `Z` is a strict transform. For a flip, `f` and
`fY` are small, and `φ` is an isomorphism in codimension one.

## Main results

* `IsMMPStep.isBirationalContractionOver`: a step of the minimal model program for `K + Δ` over
  `U` is a birational contraction over `U` with respect to `π` and `fY ≫ πZ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1 and Definition 3.10.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

variable {k : Type u} [Field k] {X U Z Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  {sU : U ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

private lemma isSeparated_of_isVariety {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : AlgebraicGeometry.IsVariety k sX) : X.IsSeparated := by
  haveI : IsSeparated sX := hX.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  exact ⟨this⟩

private theorem compHom_comp_eq' {X Y Z T : Scheme.{u}} (h : X.RationalMap Y) (a : Y ⟶ Z)
    (p : Z ⟶ T) : (h.compHom a).compHom p = h.compHom (a ≫ p) := by
  obtain ⟨f, rfl⟩ := h.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

private theorem compHom_toRationalMap' {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    f.toRationalMap.compHom g = (f ≫ g).toRationalMap := by
  rw [Scheme.Hom.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

private theorem compHom_inv_cancel {X Y Z : Scheme.{u}} (φ : X.RationalMap Y) (e : Y ⟶ Z)
    [IsIso e] : (φ.compHom e).compHom (inv e) = φ := by
  induction φ using Quotient.inductionOn with
  | _ g =>
    change ((g.compHom e).compHom (inv e)).toRationalMap = g.toRationalMap
    have : (g.compHom e).compHom (inv e) = g := by
      cases g
      simp [Scheme.PartialMap.compHom]
    rw [this]

/-- Let `π : X ⟶ U` be a morphism of varieties over `k`, let `K` be a divisor and `Δ` an
`ℝ`-divisor on `X`, and let `φ : X ⤏ Y` be a step of the minimal model program for `K + Δ` over
`U`, given by the contraction `f : X ⟶ Z` of an extremal ray, a morphism `πZ : Z ⟶ U` with
`f ≫ πZ = π`, and a morphism `fY : Y ⟶ Z`. Then `φ` is a birational contraction over `U` with
respect to `π` and `fY ≫ πZ`. -/
@[mmp "lem_bcv_scaling_step_birational_contraction"]
public theorem IsMMPStep.isBirationalContractionOver {π : X ⟶ U} {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U}
    {fY : Y ⟶ Z} {φ : X.RationalMap Y}
    (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) :
    RationalMap.IsBirationalContractionOver π (fY ≫ πZ) φ := by
  have hc := h.isContractionOfExtremalRay
  have hπ : IsGrothendieckProjective π := hc.isGrothendieckProjective_source
  have hπZ : IsGrothendieckProjective πZ := hc.isGrothendieckProjective_target
  have hU := h.isProjectiveVariety_base
  haveI : CompactSpace U := by
    haveI := hU
    haveI : QuasiCompact sU := inferInstance
    exact QuasiCompact.compactSpace_of_compactSpace sU
  haveI : QuasiSeparatedSpace U := by
    haveI := hU
    haveI : IsSeparated sU := inferInstance
    exact quasiSeparatedSpace_of_quasiSeparated sU
  have hπY : IsGrothendieckProjective (fY ≫ πZ) := h.isGrothendieckProjective.comp hπZ
  rcases h.divisorial_or_flip with ⟨_, hiso, hmod⟩ | hflip
  · haveI := hiso
    have hφ : φ = (f ≫ inv fY).toRationalMap := by
      have h2 : φ.compHom fY = f.toRationalMap := hmod.2
      rw [← compHom_inv_cancel φ fY, h2, compHom_toRationalMap']
    have hp : Mori.IsBirationalMorphism (f ≫ inv fY) := by
      unfold Mori.IsBirationalMorphism
      rw [← hφ]
      exact hmod.1
    have hfs : (f ≫ inv fY) ≫ sY = sX := by
      rw [Category.assoc, ← h.comp_eq, IsIso.inv_hom_id_assoc, hc.isContraction.comp_eq]
    haveI : IsProper (f ≫ inv fY) := by
      haveI := hc.isContraction.isProper
      infer_instance
    have hπ' : (f ≫ inv fY) ≫ (fY ≫ πZ) = π := by
      rw [Category.assoc, IsIso.inv_hom_id_assoc, hc.comp_eq]
    rw [hφ]
    exact RationalMap.isBirationalContractionOver_toRationalMap
      (hfs ▸ hc.isContraction.isVariety_source) h.isNormalVariety hfs hp hπ hπY hπ'
  · obtain ⟨V, Vp, hV, hVp, ι, hι, -⟩ := MMP.Flips.IsModificationOf.exists_iso_of_isSmall
      hflip.isFlip.isSmall_source hflip.isFlip.isSmall hflip.isFlip.isModificationOf
    have hover : MMP.Flips.RationalMap.IsOver π (fY ≫ πZ) φ := by
      change φ.compHom (fY ≫ πZ) = π.toRationalMap
      rw [← compHom_comp_eq', show φ.compHom fY = f.toRationalMap from
        hflip.isFlip.isModificationOf.2, compHom_toRationalMap', hc.comp_eq]
    haveI : X.IsSeparated := isSeparated_of_isVariety hc.isContraction.isVariety_source
    haveI : Y.IsSeparated := isSeparated_of_isVariety h.isNormalVariety.1
    exact (RationalMap.isSmallBirationalMapOver_of_iso_compl hπ hπY hover hV hVp ι hι).1

end MMP.BCHM
