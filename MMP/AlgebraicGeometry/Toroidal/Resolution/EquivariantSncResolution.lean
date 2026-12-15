module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdeal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.VarietyAndNormal
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.BirationalOfVariety
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.LiftDominant
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.ProjectiveOfVariety
public import MMP.AlgebraicGeometry.Morphisms.ProjectivePermanence
public import MMP.AlgebraicGeometry.Toroidal.SmoothOffBoundary
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Birational
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.ChartwiseToric
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Equivariant
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Projective
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Smooth
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.PreimageComponents
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.SmoothToroidalChart
public import MMP.AlgebraicGeometry.Morphisms.Birational.LiftGroupAction
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Exists
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupSmooth
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChart
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupSnc
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdealInvariant
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdealOffBoundary
import all MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.ChartwiseToric
import all MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupSmooth
import all MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChart
import all MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupSnc

/-!
# Equivariant toroidal resolution with snc boundary

Let `(B, D_B)` be an snc pair (`IsSNCPair`), `Z` a projective variety and `f : Z → B` a morphism
which is toroidal with respect to `(D_Z, D_B)` (`IsToroidal`). Let a group `G` act on `Z` by
automorphisms `γ_Z` of the `k`-scheme `Z` with `γ_Z(Supp D_Z) = Supp D_Z`. Then there are a smooth
projective variety `X`, a projective birational morphism `r : X → Z` which is an isomorphism over
`Z ∖ Supp D_Z`, and an action `γ ↦ γ_X` of `G` on `X` by automorphisms of the `k`-scheme `X` with
`r ∘ γ_X = γ_Z ∘ r`, such that `r⁻¹(Supp D_Z)_red` (`Mori.preimageDivisor`) is an snc divisor and
`f ∘ r` is toroidal with respect to `(r⁻¹(Supp D_Z)_red, D_B)`.

The morphism `r` is the composite of a functorial resolution `Π : Y → Z`, which is chartwise
toric over `(f, D_Z, D_B)`, with the normalized blow-up of `Y` along the ideal that separates the
components of `Π⁻¹(Supp D_Z)`; functoriality of both steps makes the action lift.

## Main results

* `IsToroidal.exists_equivariant_snc_resolution`: the equivariant toroidal resolution.

## Implementation notes

* Abramovich–Karu and Kollár work over `ℂ`; the statement is made over an algebraically closed
  field `k` of characteristic zero.
* `Z` is a `k`-scheme through `f ≫ s_B`, and `X` through `r ≫ f ≫ s_B`. A projective variety is a
  variety whose structure morphism is projective (`IsGrothendieckProjective`); a smooth variety
  is Mathlib's `AlgebraicGeometry.IsSmoothVariety`.
* The action of `G` on `Z` is a group homomorphism `act : G →* Aut Z` whose values are morphisms
  over `Spec k`; the action on `X` is a homomorphism `G →* Aut X` with the same property.
  Invariance of `Supp D_Z` is stated as `γ_Z⁻¹(Supp D_Z) = Supp D_Z`, which for a homeomorphism
  is equivalent to `γ_Z(Supp D_Z) = Supp D_Z`.
* "`r` restricts to an isomorphism `r⁻¹(Z ∖ Supp D_Z) → Z ∖ Supp D_Z`" is the isomorphism
  `r ∣_ (Z ∖ Supp D_Z)` of Mathlib's `morphismRestrict`.
* The usual standing assumptions on a toroidal morphism — `Z` normal, `D_Z` reduced and
  `f⁻¹(Supp D_B) ⊆ Supp D_Z` — are not hypotheses: only `Supp D_Z` enters the charts of
  `ToroidalChart`, which already make `Z` étale locally toric.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [J. Kollár, *Lectures on resolution of singularities*, Thm. 3.36]
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP

open MMP.Mori CategoryTheory.Limits

/-- The divisorial part of a preimage only depends on the preimage set. -/
private theorem preimageDivisor_congr {X B B' : Scheme.{u}} (f : X ⟶ B) (g : X ⟶ B')
    (Z : TopologicalSpace.Closeds B) (Z' : TopologicalSpace.Closeds B')
    (h : f.base ⁻¹' (Z : Set B) = g.base ⁻¹' (Z' : Set B')) :
    preimageDivisor f Z = preimageDivisor g Z' := by
  unfold preimageDivisor
  simp only [h]

/-- For a smooth variety `Y` whose boundary `D` has smooth toroidal charts at closed points, and an
action of `G` on `Y` over `k` preserving `Supp D`, there is a projective birational `r : X ⟶ Y`
from a smooth variety, an isomorphism over `Y ∖ Supp D`, with a compatible action of `G` on `X`,
such that `r⁻¹(Supp D)_red` is an snc divisor with support `r⁻¹(Supp D)` and `r ≫ f` is toroidal
with respect to it. -/
private theorem exists_snc_blowup_equivariant {k : Type u} [Field k] [IsAlgClosed k]
    {Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    {d : ℕ} [AlgebraicGeometry.IsVariety k (f ≫ sB)] [SmoothOfRelativeDimension d (f ≫ sB)]
    (hD : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      PointedCone.IsSmooth C.σ)
    {G : Type v} [Group G] (γ : G →* Aut Y)
    (hγ : ∀ g, (γ g).asIso.hom ≫ f ≫ sB = f ≫ sB)
    (hDγ : ∀ g, (γ g).asIso.hom.base ⁻¹' (D.supp : Set Y) = D.supp) :
    ∃ (X : Scheme.{u}) (r : X ⟶ Y) (Φ : G →* Aut X),
      AlgebraicGeometry.IsVariety k (r ≫ f ≫ sB) ∧ Smooth (r ≫ f ≫ sB) ∧
      IsGrothendieckProjective r ∧ IsBirationalMorphism r ∧ IsIso (r ∣_ D.supp.compl) ∧
      (∀ g, (Φ g).asIso.hom ≫ r = r ≫ (γ g).asIso.hom) ∧
      MMP.Flips.IsSNCDivisor (r ≫ f ≫ sB) (preimageDivisor r D.supp) ∧
      ((preimageDivisor r D.supp).supp : Set X) = r.base ⁻¹' (D.supp : Set Y) ∧
      IsToroidal sB DB (r ≫ f) (preimageDivisor r D.supp) := by
  classical
  haveI hY : AlgebraicGeometry.IsVariety k (f ≫ sB) := inferInstance
  haveI : Smooth (f ≫ sB) := SmoothOfRelativeDimension.smooth d (f ≫ sB)
  haveI : LocallyOfFiniteType (f ≫ sB) := hY.toLocallyOfFiniteType
  haveI : IsIntegral Y := IsVariety.toIsIntegral (k := k) (f ≫ sB)
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  haveI : IsNormal Y := isNormal_of_smooth_over_field (f ≫ sB)
  have hJ0 : DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d ≠ ⊥ :=
    normalCrossingIdeal_ne_bot_k
  have hI := finite_irreducibleComponents_blowUp_aux
    (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d)
  obtain ⟨hXvar, hXnormal⟩ := isVariety_normalizedBlowUp_and_isNormal (f ≫ sB) _ hJ0 hI
  obtain ⟨-, hsmX⟩ := isVariety_normalizedBlowUp_normalCrossingIdeal_and_smooth hD hI
  have hcw := isChartwiseToric_normalizedBlowUp_k hD hI
  obtain ⟨hsnc, hsupp⟩ := isSNCDivisor_preimageDivisor_normalizedBlowUp_normalCrossingIdeal hD hI
  have hproj := isGrothendieckProjective_normalizedBlowUp_of_isVariety (f ≫ sB) _ hJ0 hI
  have hbir := isBirationalMorphism_normalizedBlowUp_of_isVariety (f ≫ sB) _ hJ0 hI
  have hiso := isIso_normalizedBlowUp_restrict_compl_support
    (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI
  set J := DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d with hJdef
  set r := normalizedBlowUp J hI with hr
  have hle : D.supp.compl ≤ J.support.compl := by
    have h1 := DivisorWithCoeffs.normalCrossingIdeal_comap_compl_supp (f ≫ sB) d D
    intro x hx hxJ
    have h2 : (⟨x, hx⟩ : D.supp.compl) ∈ (J.comap (Scheme.Opens.ι D.supp.compl)).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hxJ
    rw [h1, Scheme.IdealSheafData.support_top] at h2
    exact h2
  have hisoD : IsIso (r ∣_ D.supp.compl) :=
    MMP.Mori.isBiregular_iff_le_biregularLocus.2 (hle.trans (MMP.Mori.le_biregularLocus hiso))
  have hJγ : ∀ g, J.comap (γ g).asIso.hom = J := fun g =>
    DivisorWithCoeffs.comap_normalCrossingIdeal_eq_self (f ≫ sB) D d (γ g).asIso (hγ g) (hDγ g)
  have key : ∀ g, ∃ lift : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp J) hI ⟶ Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp J) hI, lift ≫ r = r ≫ (γ g).asIso.hom := by
    intro g
    have E : ∀ (J' : Y.IdealSheafData) (hJ' : J' = J.comap (γ g).asIso.hom)
        (h' : ∀ U : (blowUp J').Opens, IsCompact (U : Set (blowUp J')) →
          (irreducibleComponents U).Finite),
        ∃ gI : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J') h' ⟶
          Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hI,
          gI ≫ normalizedBlowUp J hI = normalizedBlowUp J' h' ≫ (γ g).asIso.hom := by
      intro J' hJ' h'
      subst hJ'
      exact (existsUnique_lift_normalizedBlowUp_comap (f ≫ sB) (f ≫ sB) (γ g).asIso.hom J hJ0
        hI h').exists
    exact E J (hJγ g).symm hI
  choose lift hlift using key
  letI : (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hI).Over
      (Spec (.of k)) := ⟨r ≫ f ≫ sB⟩
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp J) hI) :=
    hXvar.toIsIntegral
  haveI : IsSeparated ((Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp J) hI) ↘ Spec (.of k)) := IsVariety.toIsSeparated (k := k) (f := r ≫ f ≫ sB)
  haveI hov : ∀ g, (lift g).IsOver (Spec (.of k)) := by
    intro g
    refine ⟨?_⟩
    change lift g ≫ r ≫ f ≫ sB = r ≫ f ≫ sB
    rw [← Category.assoc, hlift g, Category.assoc, hγ g]
  have hUne := (Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top J hJ0).1
  obtain ⟨Φ, hΦ⟩ := MMP.Scheme.exists_monoidHom_aut_of_isIso_morphismRestrict
    (S := Spec (.of k)) r J.support.compl hUne γ lift hlift
  haveI := hXnormal
  refine ⟨_, r, Φ, hXvar, hsmX, hproj, hbir, hisoD, fun g => by rw [hΦ g]; exact hlift g, hsnc,
    hsupp, ?_⟩
  intro x hx
  obtain ⟨C, -⟩ := hcw.exists_toroidalChart_isSmooth hXvar hx
  exact ⟨C⟩

/-- **Equivariant toroidal resolution with snc boundary.** Let `(B, D_B)` be an snc pair over an
algebraically closed field `k` of characteristic zero, `Z` a projective variety over `k` (through
`f ≫ s_B`) and `f : Z ⟶ B` toroidal with respect to `(D_Z, D_B)`. Let `G` act on `Z` through
`act : G →* Aut Z` by automorphisms of the `k`-scheme `Z` preserving `Supp D_Z`. Then there are a
smooth projective variety `X`, a projective birational morphism `r : X ⟶ Z` which is an
isomorphism over `Z ∖ Supp D_Z`, and an action `Φ : G →* Aut X` by automorphisms of the
`k`-scheme `X` with `Φ g ≫ r = r ≫ act g`, such that `r⁻¹(Supp D_Z)_red` is an snc divisor and
`r ≫ f` is toroidal with respect to `(r⁻¹(Supp D_Z)_red, D_B)`. -/
@[mmp "thm_tsr_toroidal_resolution"]
public theorem IsToroidal.exists_equivariant_snc_resolution {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {Z B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B}
    {f : Z ⟶ B} {DZ : Divisor Z} (hB : IsSNCPair sB DB)
    (hZ : AlgebraicGeometry.IsVariety k (f ≫ sB)) (hZproj : IsGrothendieckProjective (f ≫ sB))
    (hf : IsToroidal sB DB f DZ) {G : Type v} [Group G] (act : G →* Aut Z)
    (hact : ∀ g, (act g).asIso.hom ≫ f ≫ sB = f ≫ sB)
    (hDZ : ∀ g, (act g).asIso.hom.base ⁻¹' (DZ.supp : Set Z) = DZ.supp) :
    ∃ (X : Scheme.{u}) (r : X ⟶ Z) (Φ : G →* Aut X),
      IsSmoothVariety k (r ≫ f ≫ sB) ∧ IsGrothendieckProjective (r ≫ f ≫ sB) ∧
      IsGrothendieckProjective r ∧ IsBirationalMorphism r ∧ IsIso (r ∣_ DZ.supp.compl) ∧
      (∀ g, (Φ g).asIso.hom ≫ r = r ≫ (act g).asIso.hom ∧
        (Φ g).asIso.hom ≫ r ≫ f ≫ sB = r ≫ f ≫ sB) ∧
      MMP.Flips.IsSNCDivisor (r ≫ f ≫ sB) (preimageDivisor r DZ.supp) ∧
      IsToroidal sB DB (r ≫ f) (preimageDivisor r DZ.supp) := by
  classical
  obtain ⟨BR⟩ := MMP.Resolution.nonempty_resolutionFunctor k
  haveI := hZ
  haveI : LocallyOfFiniteType (f ≫ sB) := hZ.toLocallyOfFiniteType
  haveI : IsIntegral Z := IsVariety.toIsIntegral (k := k) (f ≫ sB)
  have hDU : MMP.Resolution.IsDisjointUnionOfVarieties (f ≫ sB) :=
    MMP.Resolution.isDisjointUnionOfVarieties_of_isVariety' _ hZ
  have hne : ((DZ.supp : Set Z)ᶜ).Nonempty := ⟨genericPoint Z, fun hmem => by
    obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact genericPoint_notMem_support_primeDivisor_k E hE⟩
  have hsm : (smoothLocus (f ≫ sB) : Set Z).Nonempty :=
    hne.mono hf.compl_supp_subset_smoothLocus
  have hPchart := BR.isChartwiseToric_toBase sB DB f DZ hDU hf
  have hYsv := BR.isSmoothVariety_toBase_comp (f ≫ sB) hDU hsm
  have hPproj := BR.isGrothendieckProjective_toBase (f ≫ sB) hDU
  have hPbir := BR.isBirationalMorphism_toBase (f ≫ sB) hDU hsm
  have hPiso := BR.isIso_toBase_restrict_smoothLocus (f ≫ sB) hDU
  obtain ⟨Φ1, hΦ1⟩ := BR.exists_monoidHom_aut_toBase_comm (f ≫ sB) hDU hsm act hact
  generalize hPdef : (BR.toFun (f ≫ sB) hDU).toBase = P at *
  haveI : IsSmoothVariety k (P ≫ f ≫ sB) := hYsv
  haveI hYvar : AlgebraicGeometry.IsVariety k (P ≫ f ≫ sB) := inferInstance
  haveI hYsmooth : Smooth (P ≫ f ≫ sB) := inferInstance
  haveI : IsIntegral (BR.toFun (f ≫ sB) hDU).target := hYvar.toIsIntegral
  haveI : IrreducibleSpace (BR.toFun (f ≫ sB) hDU).target := inferInstance
  obtain ⟨d, hd⟩ := MMP.Resolution.exists_smoothOfRelativeDimension_of_smooth_of_irreducible
    (P ≫ f ≫ sB)
  haveI := hd
  haveI : LocallyOfFiniteType (P ≫ f ≫ sB) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (BR.toFun (f ≫ sB) hDU).target :=
    LocallyOfFiniteType.isLocallyNoetherian (P ≫ f ≫ sB)
  haveI : IsNormal (BR.toFun (f ≫ sB) hDU).target := isNormal_of_smooth_over_field (P ≫ f ≫ sB)
  have hsuppP := supp_preimageDivisor_of_isChartwiseToric P hYvar hPchart
  have hDinv : ∀ g, (Φ1 g).asIso.hom.base ⁻¹' ((preimageDivisor P DZ.supp).supp : Set _) =
      (preimageDivisor P DZ.supp).supp := by
    intro g
    rw [hsuppP]
    ext x
    have e1 : P ((Φ1 g).asIso.hom x) = (act g).asIso.hom (P x) := by
      rw [← Scheme.Hom.comp_apply, (hΦ1 g).1, Scheme.Hom.comp_apply]
    have e2 := Set.ext_iff.mp (hDZ g) (P x)
    simp only [Set.mem_preimage] at e2 ⊢
    rw [e1]
    exact e2
  have hD : ∀ y ∈ closedPoints (BR.toFun (f ≫ sB) hDU).target,
      ∃ C : ToroidalChart sB DB (P ≫ f) (preimageDivisor P DZ.supp) y,
        letI := C.addCommGroup
        PointedCone.IsSmooth C.σ := fun y hy =>
    hPchart.exists_toroidalChart_isSmooth hYvar hy
  haveI : AlgebraicGeometry.IsVariety k ((P ≫ f) ≫ sB) := hYvar
  haveI : SmoothOfRelativeDimension d ((P ≫ f) ≫ sB) := hd
  obtain ⟨X, r1, Φ, hXv, hXs, hr1proj, hr1bir, hr1iso, hΦcomm, hsnc, hsupp, htor⟩ :=
    exists_snc_blowup_equivariant (sB := sB) (DB := DB) (f := P ≫ f)
      (D := preimageDivisor P DZ.supp) (d := d) hD Φ1 (fun g => (hΦ1 g).2) hDinv
  have hpre : (r1 ≫ P).base ⁻¹' (DZ.supp : Set Z) =
      r1.base ⁻¹' ((preimageDivisor P DZ.supp).supp : Set _) := by
    rw [hsuppP]; rfl
  have hdiv : preimageDivisor (r1 ≫ P) DZ.supp =
      preimageDivisor r1 (preimageDivisor P DZ.supp).supp :=
    preimageDivisor_congr _ _ _ _ hpre
  haveI : IsIntegral X := hXv.toIsIntegral
  have hlePiso : DZ.supp.compl ≤ smoothLocus (f ≫ sB) :=
    fun x hx => hf.compl_supp_subset_smoothLocus hx
  haveI hPiso' : IsIso (P ∣_ DZ.supp.compl) :=
    MMP.Mori.isBiregular_iff_le_biregularLocus.2 (hlePiso.trans (MMP.Mori.le_biregularLocus hPiso))
  have hopen : P ⁻¹ᵁ DZ.supp.compl = (preimageDivisor P DZ.supp).supp.compl := by
    apply TopologicalSpace.Opens.ext
    ext x
    have := Set.ext_iff.mp hsuppP x
    show P x ∉ (DZ.supp : Set Z) ↔ x ∉ ((preimageDivisor P DZ.supp).supp : Set _)
    rw [this]; rfl
  haveI : IsIso (r1 ∣_ P ⁻¹ᵁ DZ.supp.compl) := by rw [hopen]; exact hr1iso
  haveI hriso : IsIso ((r1 ≫ P) ∣_ DZ.supp.compl) := by
    rw [morphismRestrict_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ ‹IsIso (r1 ∣_ P ⁻¹ᵁ DZ.supp.compl)› hPiso'
  haveI : IrreducibleSpace X := inferInstance
  haveI : IrreducibleSpace Z := inferInstance
  have hU : ((DZ.supp.compl : Z.Opens) : Set Z).Nonempty := hne
  have hU1 : (((r1 ≫ P) ⁻¹ᵁ DZ.supp.compl : X.Opens) : Set X).Nonempty := by
    obtain ⟨x, hx⟩ := hU
    exact ⟨((inv ((r1 ≫ P) ∣_ DZ.supp.compl)) ⟨x, hx⟩).1,
      ((inv ((r1 ≫ P) ∣_ DZ.supp.compl)) ⟨x, hx⟩).2⟩
  have hbir : IsBirationalMorphism (r1 ≫ P) :=
    MMP.Flips.isBirationalMorphism_of_isIso_resLE (r1 ≫ P) _ _ hU1 hU le_rfl
      (by rwa [Scheme.Hom.resLE_eq_morphismRestrict])
  haveI : QuasiCompact (f ≫ sB) := hZ.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : IsSeparated (f ≫ sB) := hZ.toIsSeparated
  haveI : QuasiSeparated (f ≫ sB) := IsSeparated.instQuasiSeparated (f ≫ sB)
  haveI : QuasiSeparatedSpace Z := quasiSeparatedSpace_of_quasiSeparated (f ≫ sB)
  have hrproj : IsGrothendieckProjective (r1 ≫ P) := IsProjective.comp hr1proj hPproj
  refine ⟨X, r1 ≫ P, Φ, ?_, IsProjective.comp hrproj hZproj, hrproj, hbir, hriso, fun g => ?_,
    ?_, ?_⟩
  · haveI : AlgebraicGeometry.IsVariety k ((r1 ≫ P) ≫ f ≫ sB) := hXv
    haveI : Smooth ((r1 ≫ P) ≫ f ≫ sB) := hXs
    exact IsSmoothVariety.mk
  · have h1 : (Φ g).asIso.hom ≫ r1 ≫ P = (r1 ≫ P) ≫ (act g).asIso.hom := by
      rw [← Category.assoc, hΦcomm g, Category.assoc, (hΦ1 g).1, ← Category.assoc]
    refine ⟨h1, ?_⟩
    rw [← Category.assoc, h1, Category.assoc, hact g]
  · rw [hdiv]; exact hsnc
  · rw [hdiv]; exact htor

end MMP
