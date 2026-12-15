module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.AlgebraicGeometry.Toric.LogForm
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormOrder
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormOrder
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.BlowupDiscrepancy
public import MMP.AlgebraicGeometry.Resolution.EtaleBaseChange
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Birational
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.NormalVariety
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Projective
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.BoundarySnc
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.LogFormTorusDivisors
public import MMP.AlgebraicGeometry.Morphisms.Etale.PrimeDivisorImage
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormPullbackNeZero
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.BoundaryPrimeDivisors
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.LogFormBoundaryDivisors
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.SmoothSubdivision
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.TorusIso
public import MMP.AlgebraicGeometry.Singularities.Snc.EtalePullback
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfFormIsCanonical
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormDivisor
public import MMP.AlgebraicGeometry.Toric.Canonical.CanonicalDivisor
public import MMP.AlgebraicGeometry.Toric.Dimension
public import MMP.AlgebraicGeometry.Toric.IsVariety
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.Analysis.Convex.Fan.SmoothProjectiveRefinement
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveEmbeddingProductBase
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms

/-!
# Étale neighbourhoods of toric pairs are log canonical

Let `N` be a lattice with dual lattice `M`, `σ ⊆ N_ℝ` a strictly convex rational polyhedral
cone with affine toric variety `X_σ`, and `m₁, …, mₙ` a basis of `M`, with logarithmic form
`θ = dχ^{m₁}/χ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}/χ^{mₙ}`. Let `c : W → X_σ` be an étale morphism from a normal
variety `W`. Then `ord_E(f^*c^*θ) ≥ -1` for every divisor `(Y, f, E)` over `W`.

The form `τ = c^*θ` satisfies `ord_{Γ'}(τ) ∈ {0, -1}` along every prime divisor `Γ'` of `W`, so
with `B_W = -div(τ)` the number `ord_E(f^*τ)` is the discrepancy `a(E, W, B_W)`. For
non-exceptional `E` it is `-coeff(B_W) ≥ -1`; for exceptional `E` one passes to the base change
`W' = X_{σ,A} ×_{X_σ} W` along a smooth toric resolution `X_{σ,A} → X_σ`, on which the crepant
boundary is a reduced snc divisor, and the snc discrepancy formula gives `discrep(W, B_W) ≥ -1`.

## Main results

* `PointedCone.IsRationalPolyhedral.neg_one_le_ordPullback_logForm_of_etale`: for an étale
  morphism `c : W ⟶ X_σ` from a normal variety and a divisor `(Y, f, E)` over `W`,
  `-1 ≤ ord_E(f^* c^* θ)`.

## Implementation notes

The statement is over `ℂ`, the lattices `M` and `N` lying in `Type`. The real numbers are
replaced by a linearly ordered field `𝕜`, and the lattice is encoded by a perfect pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `N` free of finite rank.

The function field `K` of `X_σ` carries the `ℂ`-algebra structure of the structure morphism
`X_σ → Spec ℂ`, the spectrum of `ℂ → ℂ[P_σ]`, and its identification with `ℂ(M)` is a ring
homomorphism `φ : ℂ[M] → K` restricting on `ℂ[P_σ]` to the canonical map; `θ = logForm ℂ K b` is
formed through `φ` and regarded as a rational `1`-canonical form. The variety `W` has structure
morphism `c ≫ s_{X_σ}`, and the divisors over `W` are `Mori.DivisorOver ℂ (c ≫ s_{X_σ})`;
`ord_E(f^*c^*θ)` is `Mori.DivisorOver.ordPullback` of the pull-back
`Mori.pullbackRationalPluriForms` of `θ` along `c`, which is defined since `c` is dominant
(`isDominant_and_topologicalKrullDim_eq_of_etale`).

Integrality of `X_σ` and finite type of its structure morphism hold for every rational polyhedral
cone (`isVariety_affineToricVariety`) and are taken as instance arguments; integrality of `W` is
part of its being a normal variety and is likewise an instance argument.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §11.4
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.31
-/

open TensorProduct AlgebraicGeometry CategoryTheory

namespace MMP

section EtaleToricLc

open Limits MMP.Mori

section Abstract

variable {W : Scheme.{0}} {sW : W ⟶ Spec (.of ℂ)} [IsIntegral W] [IsLocallyNoetherian W]
  [IsNormal W] [LocallyOfFiniteType sW] [CompactSpace W]

/-- For a nonzero rational `1`-canonical form `τ` on a normal variety, with canonical divisor
`K = div(τ)` and `B = -K`, the discrepancy of every divisor `D` over `W` is `ord_D(f^*τ)`. -/
private theorem isDiscrepancy_ordPullback_of_form (hW : IsNormalVariety ℂ sW) {n : ℕ}
    (hn : topologicalKrullDim W = n) {τ : RationalPluriForms sW n 1} (hτ : τ ≠ 0)
    (D : DivisorOver ℂ sW) :
    IsDiscrepancy sW n (divisorOfForm τ) (-(Divisor.toQDivisor (divisorOfForm τ))) D
      (D.ordPullback τ) := by
  refine ⟨hW, isCanonicalDivisor_divisorOfForm hn hτ, 1, Nat.one_pos, ?_, ⊤, trivial, τ,
    ⟨hτ, ?_⟩, ?_⟩
  · rw [add_neg_cancel, smul_zero]
    have : (0 : QDivisor W) = Divisor.toQDivisor (0 : Divisor W) := by simp
    rw [this, QDivisor.isCartierDivisor_toQDivisor]
    exact Divisor.isCartier_zero
  · intro Γ _
    simp [coeff_divisorOfForm]
  · simp

private theorem isPair_of_form (hW : IsNormalVariety ℂ sW) {n : ℕ}
    (hn : topologicalKrullDim W = n) {τ : RationalPluriForms sW n 1} (hτ : τ ≠ 0) :
    IsPair sW (-(Divisor.toQDivisor (divisorOfForm τ))) := by
  refine ⟨hW, n, divisorOfForm τ, isCanonicalDivisor_divisorOfForm hn hτ, 1, one_ne_zero, ?_⟩
  rw [add_neg_cancel, smul_zero]
  have : (0 : QDivisor W) = Divisor.toQDivisor (0 : Divisor W) := by simp
  rw [this, QDivisor.isCartierDivisor_toQDivisor]
  exact Divisor.isCartier_zero

/-- On a scheme of dimension `≤ 1` no divisor over `X` is exceptional. -/
private theorem not_isExceptional_of_le_one {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {n : ℕ} (hdim : topologicalKrullDim X = n) (hn : n ≤ 1)
    (D : DivisorOver k sX) : ¬ D.IsExceptional := by
  intro h
  have hdef : RationalMap.DefinedAt (X := D.Y) D.f.toRationalMap D.E.genericPoint := by
    rw [RationalMap.DefinedAt, RationalMap.dom_toRationalMap_hom]
    trivial
  have h2 := (RationalMap.isExceptional_iff.mp h) hdef
  have hmem : D.f D.E.genericPoint ∈
      (RationalMap.transform (X := D.Y) D.f.toRationalMap D.E.idealSheaf.support : Set X) := by
    refine RationalMap.image_subset_transform D.f.toPartialMap rfl _ ?_
    rw [MMP.Positivity.image_toPartialMap_hom]
    refine ⟨_, ?_, rfl⟩
    change D.E.genericPoint ∈ D.E.support
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hc := (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp h2) _ hmem
  have hle : (Order.coheight (D.f D.E.genericPoint) : WithBot ℕ∞) ≤ n := by
    rw [← hdim, ← MMP.Flips.codimension_closureSingleton]
    exact Order.coheight_le_krullDim _
  have : ((2 : ℕ∞) : WithBot ℕ∞) ≤ (1 : ℕ) := (WithBot.coe_le_coe.mpr hc).trans
    (hle.trans (by exact_mod_cast hn))
  exact absurd this (by decide)

/-- A non-exceptional divisor over `W` has `ord_D(f^*τ) ≥ -1` if all prime divisors of `W` have
`ord_Γ(τ) ≥ -1`. -/
private theorem neg_one_le_ordPullback_of_not_isExceptional
    (hW : IsNormalVariety ℂ sW) {n : ℕ} (hn : topologicalKrullDim W = n)
    {τ : RationalPluriForms sW n 1} (hτ : τ ≠ 0)
    (hcoeff : ∀ Γ : MMP.Mori.PrimeDivisor W, -1 ≤ Γ.ordForm τ)
    {D : DivisorOver ℂ sW} (hD : ¬ D.IsExceptional) : -1 ≤ D.ordPullback τ := by
  have hL := isDiscrepancy_ordPullback_of_form hW hn hτ D
  have hc : ∀ P : MMP.Mori.PrimeDivisor W,
      DivisorWithCoeffs.coeff (-(Divisor.toQDivisor (divisorOfForm τ))) P ≤ 1 := by
    intro P
    have h1 : (-1 : ℚ) ≤ (P.ordForm τ : ℤ) := by exact_mod_cast hcoeff P
    rw [DivisorWithCoeffs.coeff_neg, Divisor.coeff_toQDivisor, coeff_divisorOfForm]
    linarith
  exact_mod_cast neg_one_le_of_not_isExceptional hc hD hL

open scoped Classical in
/-- **Log canonicity from a log resolution.** If `μ : W' ⟶ W` is a proper birational morphism
from a smooth variety such that the form `μ^*τ` has order `-1` along the components of an snc
divisor `S` and `0` along every other prime divisor, then `ord_D(f^*τ) ≥ -1` for every divisor
`D` over `W`. -/
private theorem neg_one_le_ordPullback_of_resolution
    (hW : IsNormalVariety ℂ sW) {n : ℕ} (hn : topologicalKrullDim W = n) (hn2 : 2 ≤ n)
    {τ : RationalPluriForms sW n 1} (hτ : τ ≠ 0)
    (hcoeff : ∀ Γ : MMP.Mori.PrimeDivisor W, -1 ≤ Γ.ordForm τ)
    {W' : Scheme.{0}} [IsIntegral W'] [IsLocallyNoetherian W'] [IsNormal W']
    (μ : W' ⟶ W) [IsProper μ] [IsDominant μ]
    (hY : IsNormalVariety ℂ (μ ≫ sW)) (hf : IsBirationalMorphism μ)
    (hsm : IsSmoothScheme (μ ≫ sW)) (S : Finset (MMP.Mori.PrimeDivisor W'))
    (hsnc : DivisorWithCoeffs.IsSNC (μ ≫ sW) (∑ F ∈ S, Finsupp.single F (1 : ℤ)))
    (hS : ∀ F : MMP.Mori.PrimeDivisor W', F.ordForm (pullbackRationalPluriForms sW μ τ) =
      if F ∈ S then -1 else 0)
    (D : DivisorOver ℂ sW) : -1 ≤ D.ordPullback τ := by
  classical
  have : MMP.Mori.IsVariety ℂ sW := hW.1
  have : IsIntegral W' := hY.1.toIsIntegral
  have : LocallyOfFiniteType (μ ≫ sW) := hY.1.toLocallyOfFiniteType
  have : MMP.Mori.IsVariety ℂ (μ ≫ sW) := hY.1
  have : CompactSpace W' := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sW)
  have hK := isCanonicalDivisor_divisorOfForm hn hτ
  have hP := isPair_of_form hW hn hτ
  have hdimY : topologicalKrullDim W' = n := by
    rw [← MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sW (μ ≫ sW) hf]
    exact hn
  obtain ⟨KY, hKY⟩ := exists_isCanonicalDivisor_of_isSmoothScheme (μ ≫ sW) hsm hdimY
  let ΔY : QDivisor W' := ∑ F ∈ S, Finsupp.single F (1 : ℚ)
  have hΔYc : ∀ F, DivisorWithCoeffs.coeff ΔY F = if F ∈ S then 1 else 0 := by
    intro F
    simp [ΔY, DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hcrep : IsCrepantBoundary sW n (divisorOfForm τ) (-(Divisor.toQDivisor (divisorOfForm τ)))
      μ hY hf ΔY := by
    intro F
    have h := isDiscrepancy_ordPullback_of_form hW hn hτ (⟨W', μ, hY, hf, F⟩ : DivisorOver ℂ sW)
    have h2 : (⟨W', μ, hY, hf, F⟩ : DivisorOver ℂ sW).ordPullback τ =
        F.ordForm (pullbackRationalPluriForms sW μ τ) := rfl
    rw [h2, hS F] at h
    rw [hΔYc F]
    by_cases hF : F ∈ S <;> simpa [hF] using h
  have hΔYle : ∀ F, DivisorWithCoeffs.coeff ΔY F ≤ 1 := fun F => by
    rw [hΔYc F]; split_ifs <;> norm_num
  have hΔsupp : ΔY.support ⊆ S := by
    intro F hF
    by_contra hFS
    rw [Finsupp.mem_support_iff] at hF
    exact hF (by simpa [ΔY, Finsupp.finset_sum_apply, Finsupp.single_apply, hFS])
  have hmin := IsCrepantBoundary.discrep_eq_min hP hK hKY hcrep
  have hdisc : (-1 : EReal) ≤ discrep sW n (divisorOfForm τ)
      (-(Divisor.toQDivisor (divisorOfForm τ))) := by
    rw [hmin]
    refine le_min ?_ ?_
    · rw [discrep_eq_of_isSNC (μ ≫ sW) hY hsm hn2 hKY S hΔsupp hsnc (fun E _ => hΔYle E)]
      refine le_min (le_min ?_ ?_) ?_
      · refine le_iInf₂ fun E hE => le_iInf₂ fun F hF => le_iInf fun _ => le_iInf fun _ => ?_
        rw [hΔYc E, hΔYc F, if_pos hE, if_pos hF]
        norm_num
      · refine le_iInf₂ fun E hE => ?_
        rw [hΔYc E, if_pos hE]
        norm_num
      · rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by simp,
          show (1 : EReal) = ((1 : ℝ) : EReal) by simp]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
    · refine le_sInf ?_
      rintro _ ⟨E, a, -, ha, rfl⟩
      have h := isDiscrepancy_ordPullback_of_form hW hn hτ (⟨W', μ, hY, hf, E⟩ : DivisorOver ℂ sW)
      have h2 : (⟨W', μ, hY, hf, E⟩ : DivisorOver ℂ sW).ordPullback τ =
          E.ordForm (pullbackRationalPluriForms sW μ τ) := rfl
      rw [h2, hS E] at h
      have h3 := MMP.Threefold.Mori.ModelIndependence.isDiscrepancy_eq_of_center_eq
        (D := (⟨W', μ, hY, hf, E⟩ : DivisorOver ℂ sW)) (D' := ⟨W', μ, hY, hf, E⟩) rfl rfl ha h
      rw [h3]
      by_cases hE : E ∈ S <;> simp [hE]
  have hL := isDiscrepancy_ordPullback_of_form hW hn hτ D
  by_cases hD : D.IsExceptional
  · have h1 := hdisc.trans (discrep_le hD hL)
    rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by simp] at h1
    have h2 := EReal.coe_le_coe_iff.mp h1
    exact_mod_cast h2
  · exact neg_one_le_ordPullback_of_not_isExceptional hW hn hτ hcoeff hD

end Abstract

section FormsComp

variable {k : Type} [Field k] [CharZero k] {X Y Z : Scheme.{0}} [IsIntegral X]
  [IsIntegral Y] [IsIntegral Z] {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]

/-- Pull-back of rational forms along a composite. -/
private theorem pullbackRationalPluriForms_comp (f : Y ⟶ X) (g : Z ⟶ Y) [IsDominant f]
    [IsDominant g] [LocallyOfFiniteType (f ≫ sX)] [LocallyOfFiniteType (g ≫ f ≫ sX)] {d : ℕ}
    (hX : topologicalKrullDim X = d) (hY : topologicalKrullDim Y = d)
    (hZ : topologicalKrullDim Z = d) {m : ℤ} (τ : RationalPluriForms sX d m) :
    pullbackRationalPluriForms (f ≫ sX) g (pullbackRationalPluriForms sX f τ) =
      (pullbackRationalPluriForms sX (g ≫ f) τ : RationalPluriForms (g ≫ f ≫ sX) d m) := by
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldAlgebra (g ≫ f ≫ sX)
  let := functionFieldMapAlgebra f
  let := functionFieldMapAlgebra g
  let := functionFieldMapAlgebra (g ≫ f)
  have := isScalarTower_functionFieldMap sX f
  have := isScalarTower_functionFieldMap (f ≫ sX) g
  have : IsScalarTower k X.functionField Z.functionField :=
    isScalarTower_functionFieldMap sX (g ≫ f)
  have : IsScalarTower X.functionField Y.functionField Z.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply g f a).symm
  obtain ⟨ω0, hω0⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq sX f hX hY
  obtain ⟨ω1, hω1⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq (f ≫ sX) g hY hZ
  have hω' : IsPullbackGenerator Z.functionField
      (topFormsMap k X.functionField Y.functionField d ω0) :=
    MMP.Threefold.Mori.Helpers.IsPullbackGenerator.of_span hω1 hω0.2.1 hω0.2.2
  exact MMP.Threefold.Mori.Helpers.pullbackForms_comp hω0 hω' τ

/-- Orders of pulled-back forms along a composite. -/
private theorem ordForm_pullbackRationalPluriForms_comp [IsLocallyNoetherian Z] (f : Y ⟶ X)
    (g : Z ⟶ Y) [IsDominant f] [IsDominant g] [LocallyOfFiniteType (f ≫ sX)]
    [LocallyOfFiniteType (g ≫ f ≫ sX)] {d : ℕ} (hX : topologicalKrullDim X = d)
    (hY : topologicalKrullDim Y = d) (hZ : topologicalKrullDim Z = d) {m : ℤ}
    (τ : RationalPluriForms sX d m) (E : MMP.Mori.PrimeDivisor Z) :
    E.ordForm (pullbackRationalPluriForms (f ≫ sX) g (pullbackRationalPluriForms sX f τ)) =
      E.ordForm (pullbackRationalPluriForms sX (g ≫ f) τ) := by
  rw [pullbackRationalPluriForms_comp f g hX hY hZ τ]
  rfl

omit [LocallyOfFiniteType sX] in
/-- The order of a pulled-back form only depends on the morphism. -/
private theorem ordForm_pullbackRationalPluriForms_congr [IsLocallyNoetherian Z]
    {g₁ g₂ : Z ⟶ X} (h : g₁ = g₂) [IsDominant g₁] [IsDominant g₂] (E : MMP.Mori.PrimeDivisor Z)
    {d : ℕ} {m : ℤ} (τ : RationalPluriForms sX d m) :
    E.ordForm (pullbackRationalPluriForms sX g₁ τ) =
      E.ordForm (pullbackRationalPluriForms sX g₂ τ) := by
  subst h
  rfl

end FormsComp

section Resolution

open scoped Classical in
/-- A smooth projective log resolution `π : Y ⟶ X` of a normal variety `X` with a rational form
`θ`: a projective birational morphism from a smooth normal variety, an isomorphism over a dense
open, such that `π^*θ` has order `-1` along the components of a snc divisor `boundary` and order
`0` along every other prime divisor. -/
private structure LogResolution {X : Scheme.{0}} [IsIntegral X] (sX : X ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType sX] {n : ℕ} (θ : RationalPluriForms sX n 1) where
  Y : Scheme.{0}
  [isIntegral : IsIntegral Y]
  [isLocallyNoetherian : IsLocallyNoetherian Y]
  [isNormal : IsNormal Y]
  π : Y ⟶ X
  [isDominant : IsDominant π]
  isProjective : IsProjectiveMorphism π
  isBirational : IsBirationalMorphism π
  U : X.Opens
  dense : Dense (U : Set X)
  isIso : IsIso (π ∣_ U)
  isNormalVariety : IsNormalVariety ℂ (π ≫ sX)
  smooth : Smooth (π ≫ sX)
  boundary : Finset (MMP.Mori.PrimeDivisor Y)
  isSNC : DivisorWithCoeffs.IsSNC (π ≫ sX) (∑ D ∈ boundary, Finsupp.single D (1 : ℤ))
  ordForm : ∀ E : MMP.Mori.PrimeDivisor Y,
    E.ordForm (pullbackRationalPluriForms sX π θ) = if E ∈ boundary then -1 else 0

attribute [local instance] LogResolution.isIntegral LogResolution.isLocallyNoetherian
  LogResolution.isNormal LogResolution.isDominant

private theorem mem_support_sum_single {X : Scheme.{0}} (T : Finset (MMP.Mori.PrimeDivisor X))
    (E : MMP.Mori.PrimeDivisor X) :
    E ∈ (∑ D ∈ T, Finsupp.single D (1 : ℤ)).support ↔ E ∈ T := by
  classical
  simp [Finsupp.mem_support_iff, Finsupp.finset_sum_apply, Finsupp.single_apply]

open scoped Classical in
/-- **Étale pull-back of a log resolution.** Let `X` be a normal variety with a nonzero rational
`1`-canonical form `θ` of order `≥ -1` along every prime divisor, admitting a log resolution `R`
in the sense of `LogResolution`. Then for every étale morphism `c : W ⟶ X` from a normal variety
and every divisor `(Y, f, E)` over `W`, `ord_E(f^*c^*θ) ≥ -1`. -/
private theorem neg_one_le_ordPullback_of_etale
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sX] (hX : IsNormalVariety ℂ sX)
    {n : ℕ} (hnX : topologicalKrullDim X = n) {θ : RationalPluriForms sX n 1} (hθ : θ ≠ 0)
    (hθord : ∀ Γ : MMP.Mori.PrimeDivisor X, -1 ≤ Γ.ordForm θ)
    (R : LogResolution sX θ)
    {W : Scheme.{0}} [IsIntegral W] (c : W ⟶ X) [Etale c] [IsDominant c]
    (hW : IsNormalVariety ℂ (c ≫ sX)) (D : DivisorOver ℂ (c ≫ sX)) :
    -1 ≤ D.ordPullback (pullbackRationalPluriForms sX c θ) := by
  have hXvar : MMP.Mori.IsVariety ℂ sX := hX.1
  have hWvar : MMP.Mori.IsVariety ℂ (c ≫ sX) := hW.1
  haveI : IsNormal W := hW.2
  haveI : LocallyOfFiniteType (c ≫ sX) := hWvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (c ≫ sX)
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (c ≫ sX)
  have hnW : topologicalKrullDim W = n :=
    ((MMP.isDominant_and_topologicalKrullDim_eq_of_etale sX c).2).trans hnX
  have hτ : pullbackRationalPluriForms sX c θ ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_etale sX c hnX hθ
  have hcoeff : ∀ Γ' : MMP.Mori.PrimeDivisor W,
      -1 ≤ Γ'.ordForm (pullbackRationalPluriForms sX c θ) := by
    intro Γ'
    obtain ⟨Γ, hΓ⟩ := MMP.Etale.exists_primeDivisor_genericPoint_eq c Γ'
    rw [MMP.Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale sX c hnX θ hΓ.symm]
    exact hθord Γ
  by_cases hD : D.IsExceptional
  swap
  · exact neg_one_le_ordPullback_of_not_isExceptional hW hnW hτ hcoeff hD
  have hn2 : 2 ≤ n := by
    by_contra h
    exact not_isExceptional_of_le_one hnW (by omega) D hD
  haveI : Smooth (R.π ≫ sX) := R.smooth
  haveI : MMP.Mori.IsVariety ℂ (R.π ≫ sX) := R.isNormalVariety.1
  haveI : IsNormal R.Y := R.isNormal
  obtain ⟨hv, hsm, hproj, -, hbir, -⟩ := MMP.Fourfold.isVariety_pullback_snd_of_etale
    (k := ℂ) (s₀ := sX) (sₑ := c ≫ sX) (sW := R.π ≫ sX) c rfl R.π rfl R.isProjective R.U
    R.dense R.isIso
  have hcond : pullback.fst R.π c ≫ R.π = pullback.snd R.π c ≫ c := pullback.condition
  haveI : Etale (pullback.fst R.π c) := inferInstance
  haveI : IsIntegral (pullback R.π c) := hv.toIsIntegral
  haveI : IsNormal (pullback R.π c) := isNormal_of_etale (pullback.fst R.π c)
  haveI : LocallyOfFiniteType (pullback.snd R.π c ≫ c ≫ sX) := hv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (pullback R.π c) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd R.π c ≫ c ≫ sX)
  haveI : IsProper (pullback.snd R.π c) :=
    isProper_of_isProjectiveMorphism (pullback.snd R.π c) hproj
  haveI : IsDominant (pullback.snd R.π c) := IsBirationalMorphism.isDominant hbir
  haveI : IsDominant (pullback.fst R.π c) :=
    (MMP.isDominant_and_topologicalKrullDim_eq_of_etale (R.π ≫ sX) (pullback.fst R.π c)).1
  have hnY : topologicalKrullDim R.Y = n := by
    rw [← MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (R.π ≫ sX)
      R.isBirational]
    exact hnX
  have hnW' : topologicalKrullDim ↑(pullback R.π c : Scheme.{0}) = n :=
    ((MMP.isDominant_and_topologicalKrullDim_eq_of_etale (R.π ≫ sX) (pullback.fst R.π c)).2).trans
      hnY
  have key : ∀ F : MMP.Mori.PrimeDivisor (pullback R.π c),
      ∃ F' : MMP.Mori.PrimeDivisor R.Y,
        F'.genericPoint = pullback.fst R.π c F.genericPoint ∧
        F.ordForm (pullbackRationalPluriForms (c ≫ sX) (pullback.snd R.π c)
          (pullbackRationalPluriForms sX c θ)) =
          F'.ordForm (pullbackRationalPluriForms sX R.π θ) := by
    intro F
    obtain ⟨F', hF'⟩ := MMP.Etale.exists_primeDivisor_genericPoint_eq (pullback.fst R.π c) F
    refine ⟨F', hF', ?_⟩
    rw [ordForm_pullbackRationalPluriForms_comp c (pullback.snd R.π c) hnX hnW hnW' θ F,
      ordForm_pullbackRationalPluriForms_congr (g₂ := pullback.fst R.π c ≫ R.π) hcond.symm F θ,
      ← ordForm_pullbackRationalPluriForms_comp R.π (pullback.fst R.π c) hnX hnY hnW' θ F]
    exact MMP.Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale (R.π ≫ sX)
      (pullback.fst R.π c) hnY _ hF'.symm
  haveI : MMP.Mori.IsVariety ℂ (pullback.snd R.π c ≫ c ≫ sX) := hv
  haveI : CompactSpace ↑(pullback R.π c : Scheme.{0}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd R.π c ≫ c ≫ sX)
  haveI : Smooth (pullback.snd R.π c ≫ c ≫ sX) := hsm
  set σ := pullbackRationalPluriForms (c ≫ sX) (pullback.snd R.π c)
    (pullbackRationalPluriForms sX c θ) with hσ
  let S : Finset (MMP.Mori.PrimeDivisor (pullback R.π c)) := (divisorOfForm σ).support
  have hmem : ∀ F, F ∈ S ↔ F.ordForm σ ≠ 0 := by
    intro F
    rw [show S = (divisorOfForm σ).support from rfl, Finsupp.mem_support_iff]
    exact Iff.of_eq (congrArg (· ≠ 0) (coeff_divisorOfForm σ F))
  have hordσ : ∀ F, F.ordForm σ = if F ∈ S then -1 else 0 := by
    intro F
    obtain ⟨F', hF', he⟩ := key F
    have hv' : F.ordForm σ = if F' ∈ R.boundary then -1 else 0 := he.trans (R.ordForm F')
    by_cases hF : F' ∈ R.boundary
    · rw [if_pos hF] at hv'
      rw [if_pos ((hmem F).2 (by omega))]
      exact hv'
    · rw [if_neg hF] at hv'
      rw [if_neg (fun h => ((hmem F).1 h) hv')]
      exact hv'
  have hsnc : DivisorWithCoeffs.IsSNC (pullback.snd R.π c ≫ c ≫ sX)
      (∑ F ∈ S, Finsupp.single F (1 : ℤ)) := by
    have h := MMP.Mori.DivisorWithCoeffs.IsSNC.of_etale (sZ := R.π ≫ sX) (pullback.fst R.π c)
      R.isSNC (F := ∑ F ∈ S, Finsupp.single F (1 : ℤ)) ?_
    · have e : pullback.fst R.π c ≫ R.π ≫ sX = pullback.snd R.π c ≫ c ≫ sX := by
        rw [← Category.assoc, hcond, Category.assoc]
      rwa [e] at h
    · intro E hE
      rw [mem_support_sum_single] at hE
      obtain ⟨F', hF', he⟩ := key E
      refine ⟨F', ?_, hF'.symm⟩
      rw [mem_support_sum_single]
      by_contra hF
      have hn0 := (hmem E).1 hE
      rw [he, R.ordForm F', if_neg hF] at hn0
      exact hn0 rfl
  exact neg_one_le_ordPullback_of_resolution (sW := c ≫ sX) hW hnW hn2 hτ hcoeff
    (pullback.snd R.π c) ⟨hv, inferInstance⟩ hbir
    ((MMP.Mori.isSmoothScheme_iff _).mpr hsm) S hsnc hordσ D

private theorem finite_irreducibleComponents_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) : (irreducibleComponents U).Finite := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU
  haveI : IsNoetherian U.toScheme := {}
  haveI : TopologicalSpace.NoetherianSpace U := inferInstance
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

private theorem finite_irreducibleComponents_blowUp_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) :
    ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite := by
  haveI : IsLocallyNoetherian (blowUp I) :=
    LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  intro U hU
  exact finite_irreducibleComponents_aux U hU

/-- The ideal sheaf of a nonempty monomial ideal is nonzero. -/
private theorem ofIdealTop_monomialIdeal_ne_bot_aux {k : Type} [Field k] {M : Type}
    [AddCommGroup M] (P : AddSubmonoid M) {A : Set M} (hA : A.Nonempty) (hAP : A ⊆ P) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (MMP.supportedSubalgebra k P))).inv.hom (MMP.monomialIdeal k P A)) ≠ ⊥ := by
  intro h
  obtain ⟨a, ha⟩ := hA
  have h1 := congrArg (fun J : (Spec (CommRingCat.of (MMP.supportedSubalgebra k P))).IdealSheafData =>
    J.ideal ⟨⊤, isAffineOpen_top _⟩) h
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal] at h1
  rw [show (homOfLE (le_top (a := (⊤ : (Spec (CommRingCat.of (MMP.supportedSubalgebra k P))).Opens)))) =
    𝟙 _ from rfl, CategoryTheory.op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
    Ideal.map_id] at h1
  have h2 : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (MMP.supportedSubalgebra k P))).inv.hom
      (MMP.monomialIdeal k P A) = ⊥ := h1.trans (congrFun Scheme.IdealSheafData.ideal_bot _)
  have hinj : Function.Injective
      (Scheme.ΓSpecIso (CommRingCat.of (MMP.supportedSubalgebra k P))).inv.hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  have h3 := (Ideal.map_eq_bot_iff_of_injective hinj).1 h2
  have hmem : (⟨AddMonoidAlgebra.of' k M a, by
      classical
      rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
      refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
      rw [Finset.coe_singleton, Set.singleton_subset_iff]
      exact hAP ha⟩ : MMP.supportedSubalgebra k P) ∈ MMP.monomialIdeal k P A :=
    Ideal.subset_span ⟨a, ha, rfl⟩
  rw [h3] at hmem
  have h4 : AddMonoidAlgebra.of' k M a = 0 := congrArg Subtype.val ((Ideal.mem_bot).1 hmem)
  rw [AddMonoidAlgebra.of'_apply] at h4
  simp at h4

/-- An affine morphism locally of finite type is quasi-projective: the structure sheaf is
relatively ample. -/
private lemma isQuasiProjective_of_isAffineHom {X S : Scheme.{0}} (f : X ⟶ S) [IsAffineHom f]
    [LocallyOfFiniteType f] : IsQuasiProjective f := by
  refine ⟨⟨inferInstance, inferInstance⟩, Stacks.Ample.unitModule X,
    Stacks.Ample.isInvertibleModule_unit X, ?_⟩
  refine (Stacks.AmpleBridge.isRelativelyAmple_iff_isRelativelyAmple f
    (Stacks.Ample.unitModule X)).mp ?_
  refine (Stacks.RelativeAmple.isRelativelyAmple_unitModule_iff f).mpr ?_
  intro V hV
  have : IsAffine (f ⁻¹ᵁ V).toScheme := hV.preimage f
  infer_instance

/-- The extension of function fields of a dominant morphism of integral schemes is compatible
with the pull-back of global sections. -/
private theorem germ_appTop_eq_functionFieldMap {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) [IsDominant f] (a : Γ(X, ⊤)) :
    (Y.presheaf.germ ⊤ (genericPoint Y) (TopologicalSpace.Opens.mem_top _)).hom (f.appTop a) =
      functionFieldMap f ((X.presheaf.germ ⊤ (genericPoint X)
        (TopologicalSpace.Opens.mem_top _)).hom a) := by
  have key : X.germToFunctionField ⊤ ≫ (X.presheaf.stalkCongr
      (Inseparable.of_eq (map_genericPoint_of_isDominant f).symm)).hom ≫
      f.stalkMap (genericPoint Y) = f.appTop ≫ Y.presheaf.germ ⊤ (genericPoint Y)
        (TopologicalSpace.Opens.mem_top _) := by
    rw [Scheme.germToFunctionField, TopCat.Presheaf.stalkCongr_hom]
    erw [TopCat.Presheaf.germ_stalkSpecializes_assoc]
    rw [Scheme.Hom.germ_stalkMap]
    rfl
  exact congr($(key.symm).hom a)

/-- The map induced on top forms by an algebra map is `KaehlerDifferential.mapExteriorPower`. -/
private theorem topFormsMap_eq_mapExteriorPower' {k A B : Type} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (d : ℕ)
    (x : ⋀[A]^d Ω[A⁄k]) :
    Mori.topFormsMap k A B d x = KaehlerDifferential.mapExteriorPower k A B d x := by
  have hx : x ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A d (M := Ω[A⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [KaehlerDifferential.mapExteriorPower_ιMulti, Mori.topFormsMap_ιMulti]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]

/-- The logarithmic form is compatible with extension of the field `K` to `K'`. -/
private theorem topFormsMap_logForm {k : Type} [CommRing k] {M : Type*} [AddCommGroup M]
    {K K' : Type} [CommRing K] [CommRing K'] [iK : Algebra k K] [iK' : Algebra k K']
    [iKK : Algebra K K'] [iT : IsScalarTower k K K'] [iM : Algebra (AddMonoidAlgebra k M) K]
    [iM' : Algebra (AddMonoidAlgebra k M) K']
    (hc : ∀ z : AddMonoidAlgebra k M,
      algebraMap K K' (algebraMap (AddMonoidAlgebra k M) K z) =
        algebraMap (AddMonoidAlgebra k M) K' z)
    {n : ℕ} (m : Fin n → M) :
    Mori.topFormsMap k K K' n (logForm k K m) = logForm k K' m := by
  unfold logForm
  rw [Mori.topFormsMap_ιMulti]
  congr 1
  funext i
  rw [map_smul, KaehlerDifferential.map_D, hc, ← algebraMap_smul K', hc]

/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
private theorem toPluriForms_ne_zero_aux {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {ω : RationalTopForms sX n} (hω : ω ≠ 0) :
    ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- **A smooth log resolution of an affine toric variety.** The normalized blow-up of `X_σ` along
a monomial ideal `I_A` with `A` given by the smooth projective refinement theorem is a log
resolution of `(X_σ, θ)`. -/
private theorem exists_logResolution
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) :
        affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ))]
    (φ : AddMonoidAlgebra ℂ M →+*
      (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField)
    (hφ : ∀ a : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      φ (a : AddMonoidAlgebra ℂ M) =
        (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
          (genericPoint (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) trivial
          ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M) :
    letI sX : affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ) :=
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    Nonempty (LogResolution sX (Mori.RationalTopForms.toPluriForms sX
      (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b))) := by
  classical
  set sX : affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) with hsX
  letI := Mori.functionFieldAlgebra sX
  letI := φ.toAlgebra
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  have hvar : MMP.Mori.IsVariety ℂ sX := MMP.isVariety_affineToricVariety p hσ
  haveI : IsNormal (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety ℂ p hσ hσs
  haveI : IsLocallyNoetherian (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : IsAffineHom sX := inferInstance
  have hQP : Mori.IsQuasiProjectiveVariety ℂ sX :=
    ⟨isQuasiProjective_of_isAffineHom sX⟩
  obtain ⟨A, hA, hAσ, hsmooth, -⟩ :=
    PointedCone.IsRationalPolyhedral.exists_linearitySubdivision_isSmooth (ι := Fin 0) p hσ hσs
      (fun e => e.elim0)
  set P := toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) with hP
  let ℐ : (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).IdealSheafData :=
    Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom (monomialIdeal ℂ P (A : Set M)))
  have hℐ : ℐ = Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso
      (CommRingCat.of (supportedSubalgebra ℂ P))).inv.hom (monomialIdeal ℂ P (A : Set M))) := rfl
  have hℐ0 : ℐ ≠ ⊥ := ofIdealTop_monomialIdeal_ne_bot_aux P (by exact_mod_cast hA) hAσ
  have hI := finite_irreducibleComponents_blowUp_aux ℐ
  have hXV := isNormalVariety_normalizedBlowUp sX hvar ℐ hℐ0 hI
  have hsm := PointedCone.IsRationalPolyhedral.smooth_normalizedBlowUp p hσ hσs A hA hAσ hsmooth
    ℐ hℐ hI
  have hbir := isBirationalMorphism_normalizedBlowUp sX hvar ℐ hℐ0 hI
  have hproj := isProjectiveMorphism_of_isGrothendieckProjective_of_isQuasiProjectiveVariety ℂ sX
    hQP (normalizedBlowUp ℐ hI) (isGrothendieckProjective_normalizedBlowUp sX hvar ℐ hℐ0 hI)
  haveI : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI) :=
    hXV.1.toIsIntegral
  haveI : IsNormal (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI) :=
    hXV.2
  haveI : Mori.IsVariety ℂ (normalizedBlowUp ℐ hI ≫ sX) := hXV.1
  haveI : LocallyOfFiniteType (normalizedBlowUp ℐ hI ≫ sX) := hXV.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI) :=
    LocallyOfFiniteType.isLocallyNoetherian (normalizedBlowUp ℐ hI ≫ sX)
  haveI : IsDominant (normalizedBlowUp ℐ hI) := hbir.isDominant
  obtain ⟨m₀, hm₀, hm⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v :=
    fun ρ v hρ _ h => hm ρ hρ v h
  have hrange := (PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
    (k := ℂ) p hσ hσs hm₀ hray).2
  let U : (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).Opens :=
    ⟨Set.range (Spec.map (CommRingCat.ofHom (supportedSubalgebra ℂ P).val.toRingHom)).base, by
      rw [hrange]
      exact (PrimeSpectrum.basicOpen _).isOpen⟩
  haveI hiso : IsIso (normalizedBlowUp ℐ hI ∣_ U) :=
    PointedCone.IsRationalPolyhedral.isIso_normalizedBlowUp_restrict_torus p hσ hσs A hAσ hA ℐ
      hℐ hI U rfl
  have hUne : (U : Set (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).Nonempty := by
    haveI : Nonempty (PrimeSpectrum (AddMonoidAlgebra ℂ M)) := inferInstance
    obtain ⟨q⟩ := this
    exact ⟨_, ⟨q, rfl⟩⟩
  have hfin := PointedCone.IsRationalPolyhedral.finite_setOf_primeDivisor_disjoint_normalizedBlowUp
    (k := ℂ) p hσ hσs (A := (A : Set M)) A.finite_toSet (by simpa using hA) hAσ hI
  let 𝒟 := hfin.toFinset
  have hD𝒟 : ∀ D, D ∈ 𝒟 ↔ Disjoint D.support ((normalizedBlowUp ℐ hI).base ⁻¹' Set.range
      (Spec.map (CommRingCat.ofHom (supportedSubalgebra ℂ P).val.toRingHom)).base) := by
    intro D
    simp [𝒟]
    exact Iff.rfl
  have hsnc := PointedCone.IsRationalPolyhedral.isSNC_sum_primeDivisor_normalizedBlowUp p hσ hσs
    A hA hAσ hsmooth hI 𝒟 hD𝒟
  have hnN : Module.finrank ℤ N = n := by
    have e := LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)
    have h1 : Module.finrank ℤ M = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have h2 := Module.finrank_linearMap ℤ ℤ N ℤ
    simp at h2
    rw [← h1, e.finrank_eq, h2]
  have hnX : topologicalKrullDim (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) = n := by
    rw [PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety ℂ p hσ hσs, hnN]
  have hnX' : topologicalKrullDim
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI) = n := by
    rw [← MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX
      (normalizedBlowUp ℐ hI ≫ sX) hbir]
    exact hnX
  let φ' : AddMonoidAlgebra ℂ M →+*
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField :=
    (functionFieldMap (normalizedBlowUp ℐ hI)).comp φ
  have hφ' : ∀ a : supportedSubalgebra ℂ P,
      φ' (a : AddMonoidAlgebra ℂ M) =
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).presheaf.germ ⊤
          (genericPoint
            (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI)) trivial
          ((normalizedBlowUp ℐ hI).appTop
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ P))).inv a)) := by
    intro a
    have h1 : φ' (a : AddMonoidAlgebra ℂ M) =
        functionFieldMap (normalizedBlowUp ℐ hI) (φ (a : AddMonoidAlgebra ℂ M)) := rfl
    rw [h1, hφ a]
    exact (germ_appTop_eq_functionFieldMap (normalizedBlowUp ℐ hI) _).symm
  have hθK : (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b :
      Mori.RationalTopForms sX n) ≠ 0 := by
    obtain ⟨D, hD, -⟩ :=
      PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor (k := ℂ) p hσ hσs
    exact (PointedCone.IsRationalPolyhedral.hasDivisor_logForm p hσ hσs (fun f => hφ f) b D hD).1
  have hord : ∀ E : Mori.PrimeDivisor
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI),
      E.ordForm (pullbackRationalPluriForms sX (normalizedBlowUp ℐ hI)
        (Mori.RationalTopForms.toPluriForms sX
          (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b))) =
        if E ∈ 𝒟 then -1 else 0 := by
    intro E
    letI := Mori.functionFieldAlgebra (normalizedBlowUp ℐ hI ≫ sX)
    letI iM' : Algebra (AddMonoidAlgebra ℂ M)
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField :=
      φ'.toAlgebra
    letI := Mori.functionFieldMapAlgebra (normalizedBlowUp ℐ hI)
    haveI := Mori.isScalarTower_functionFieldMap sX (normalizedBlowUp ℐ hI)
    have hmap := topFormsMap_logForm (k := ℂ)
      (K := (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField)
      (K' := (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField)
      (iM := φ.toAlgebra) (iM' := iM') (fun z => rfl) ⇑b
    have hne : (logForm ℂ
        (Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI).functionField
        ⇑b : Mori.RationalTopForms (normalizedBlowUp ℐ hI ≫ sX) n) ≠ 0 := by
      have hbij : Function.Bijective (algebraMap
          (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField
          (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
            (blowUp ℐ) hI).functionField) := hbir.functionFieldMap_bijective
      have hinj := (MMP.FourfoldProofs.FractionalLogComplexProof.mapExteriorPower_bijective ℂ _ _
        hbij n).1
      intro h0
      apply hθK
      apply hinj
      rw [← topFormsMap_eq_mapExteriorPower', hmap, map_zero]
      exact h0
    rw [MMP.ProgramBaseChange.pullbackRationalPluriForms_toPluriForms_eq sX
      (normalizedBlowUp ℐ hI) hnX hnX' _ _ hmap.symm hne]
    by_cases hE : E ∈ 𝒟
    · rw [if_pos hE]
      exact PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm_normalizedBlowUp_of_disjoint
        p hσ hσs A hAσ hA ℐ hℐ hI φ' hφ' b E ((hD𝒟 E).1 hE)
    · rw [if_neg hE]
      exact PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm_normalizedBlowUp
        p hσ hσs A hAσ hA ℐ hℐ hI φ' hφ' b E (fun hd => hE ((hD𝒟 E).2 hd))
  exact ⟨{ Y := Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp ℐ) hI
           π := normalizedBlowUp ℐ hI
           isProjective := hproj
           isBirational := hbir
           U := U
           dense := U.isOpen.dense hUne
           isIso := hiso
           isNormalVariety := hXV
           smooth := hsm
           boundary := 𝒟
           isSNC := hsnc
           ordForm := hord }⟩

end Resolution

end EtaleToricLc

/-- Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a salient rational polyhedral cone, `b` a basis of `M`, and
`θ_b = logForm ℂ K b` the logarithmic form in the function field `K` of `X_σ`, formed through the
ring homomorphism `φ : ℂ[M] → K`. For an étale morphism `c : W ⟶ X_σ` from a normal variety `W`,
and every divisor `(Y, f, E)` over `W`, `ord_E(f^* c^* θ_b) ≥ -1`. -/
@[mmp "lem_tsr_sing_etale_toric_lc"]
public theorem PointedCone.IsRationalPolyhedral.neg_one_le_ordPullback_logForm_of_etale
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) :
        affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ))]
    (φ : AddMonoidAlgebra ℂ M →+*
      (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField)
    (hφ : ∀ a : supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      φ (a : AddMonoidAlgebra ℂ M) =
        (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
          (genericPoint (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) trivial
          ((Scheme.ΓSpecIso (.of (supportedSubalgebra ℂ
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M)
    {W : Scheme.{0}} [IsIntegral W] (c : W ⟶ affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    [Etale c]
    (hW : Mori.IsNormalVariety ℂ (c ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))))
    (D : Mori.DivisorOver ℂ (c ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))) :
    letI sX : affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ) :=
      Spec.map (CommRingCat.ofHom
        (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
    letI := Mori.functionFieldAlgebra sX
    letI := φ.toAlgebra
    haveI := (isDominant_and_topologicalKrullDim_eq_of_etale sX c).1
    (-1 : ℤ) ≤ D.ordPullback (Mori.pullbackRationalPluriForms sX c
      (Mori.RationalTopForms.toPluriForms sX
        (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b))) := by
  classical
  let sX : affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of ℂ) :=
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (supportedSubalgebra ℂ (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
  letI := Mori.functionFieldAlgebra sX
  letI := φ.toAlgebra
  haveI hdom : IsDominant c := (isDominant_and_topologicalKrullDim_eq_of_etale sX c).1
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  have hvar : Mori.IsVariety ℂ sX := isVariety_affineToricVariety p hσ
  haveI : IsNormal (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    isNormal_affineToricVariety ℂ p hσ hσs
  haveI : IsLocallyNoetherian (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :=
    LocallyOfFiniteType.isLocallyNoetherian sX
  have hX : Mori.IsNormalVariety ℂ sX := ⟨hvar, inferInstance⟩
  have hnN : Module.finrank ℤ N = n := by
    have e := LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)
    have h1 : Module.finrank ℤ M = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have h2 := Module.finrank_linearMap ℤ ℤ N ℤ
    simp at h2
    rw [← h1, e.finrank_eq, h2]
  have hnX : topologicalKrullDim (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) = n := by
    rw [topologicalKrullDim_affineToricVariety ℂ p hσ hσs, hnN]
  have hθK : (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b :
      Mori.RationalTopForms sX n) ≠ 0 := by
    obtain ⟨D, hD, -⟩ := isCanonicalDivisor_neg_sum_toricDivisor (k := ℂ) p hσ hσs
    exact (hasDivisor_logForm p hσ hσs (fun f => hφ f) b D hD).1
  have hθ := toPluriForms_ne_zero_aux hθK
  have hθord : ∀ Γ : Mori.PrimeDivisor (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      -1 ≤ Γ.ordForm (Mori.RationalTopForms.toPluriForms sX
        (logForm ℂ (affineToricVariety ℂ 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)) := by
    intro Γ
    rw [ordForm_toPluriForms_logForm p hσ hσs φ hφ b Γ]
    split_ifs <;> norm_num
  obtain ⟨R⟩ := exists_logResolution p hσ hσs φ hφ b
  exact neg_one_le_ordPullback_of_etale hX hnX hθ hθord R c hW D

end MMP
