module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.GeneralCase
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Curable
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Composite
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialSaturationPullback
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialLeMonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.SaturationMinimal
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp
public import MMP.AlgebraicGeometry.Toroidal.Monomialization.SncBase
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.BlocksPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Replace
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.ReducedPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.PullbackChartBaseChange
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.SliceValuesSpread
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.MarkedIdealRestriction
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.OrderReductionClass
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.SurjectiveProjection
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderBaseChange
public import MMP.AlgebraicGeometry.Toroidal.Saturation.LogCleanPullback
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Projective
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModificationComp
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.TransformPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.PullbackCleanPart
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Labelling
public import MMP.AlgebraicGeometry.Toroidal.Saturation.CleanPartIsClean
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunExists
public import MMP.AlgebraicGeometry.Singularities.DltFloorComponentsNormal
import all MMP.AlgebraicGeometry.Toroidal.Monomialization.SncBase
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebraFiniteType
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunExists
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.NumbersDecrease
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.OrderReduction
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Branches.MonomialBranches
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLift

/-!
# Existence of order reduction after base modification

Let `k` be an algebraically closed field of characteristic zero, let `n ≥ 0`, let `𝒞_n` be the
class of triples `(W, ℐ, a)` with `W` log smooth over an SNC base `(B, D_B)` over `k`, all of whose
toroidal charts have relative logarithmic dimension at most `n`, and `(ℐ, a)` a marked ideal on `W`
with `a ≥ 1`, and let `𝒞_n^max ⊆ 𝒞_n` be the subclass of triples with `(ℐ, a)` of maximal order.
Let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor k n true`) which
is curable on `𝒞_n^max` (`IsCurableLogOrderReductionFunctor k n true`). The order reduction functor
`𝓖(𝓜')` on `𝒞_n` built from `𝓜'` (`generalConstruction`, an order reduction functor by
`IsLogOrderReductionFunctor.generalConstruction`) is curable on `𝒞_n`
(`IsCurableLogOrderReductionFunctor k n false`): for every triple `(W, ℐ, a)` in `𝒞_n` with `W`
quasi-projective over `k` there is a base modification `(B'', D'') ⟶ (B, D_B)` after which every
normalized base change of the triple lies in `𝒞_n` and has a value under `𝓖(𝓜')` other than
failure.

## Main results

* `IsCurableLogOrderReductionFunctor.generalConstruction`: if `n ≥ 0` and `𝓜'` is a curable order
  reduction functor on `𝒞_n^max`, then `𝓖(𝓜')` is curable on `𝒞_n`.

## Implementation notes

The base field `k` is any algebraically closed field of characteristic zero, as in
`IsLogOrderReductionFunctor.generalConstruction`; Abramovich, Temkin and Włodarczyk treat the case
`k = ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A base change along a composite base modification `β₂ ≫ β₁` factors through every base change
along `β₁`: if `(W₁, D_{W₁}, f₁)` with `g₁ : W₁ ⟶ W` is the base change of `(W, D_W, f)` along `β₁`
and `(W₂, D_{W₂}, f₂)` with `g : W₂ ⟶ W` its base change along `β₂ ≫ β₁`, then there is
`g' : W₂ ⟶ W₁` with `g' ≫ g₁ = g` exhibiting `W₂` as the base change of `W₁` along `β₂`. -/
private theorem IsNormalizedBaseChange.exists_factor {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W B₁ W₁ B₂ W₂ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB₁ : B₁ ⟶ Spec (.of k)} {sB₂ : B₂ ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {D₁ : Mori.Divisor B₁} {D₂ : Mori.Divisor B₂} {f : W ⟶ B} {DW : W.IdealSheafData}
    {β₁ : B₁ ⟶ B} {β₂ : B₂ ⟶ B₁} {g₁ : W₁ ⟶ W} {f₁ : W₁ ⟶ B₁} {DW₁ : W₁.IdealSheafData}
    {g : W₂ ⟶ W} {f₂ : W₂ ⟶ B₂} {DW₂ : W₂.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hβ₁ : IsBaseModification sB sB₁ DB D₁ β₁)
    (hβ₂ : IsBaseModification sB₁ sB₂ D₁ D₂ β₂)
    (hbc₁ : IsNormalizedBaseChange f DW β₁ D₁ g₁ f₁ DW₁)
    (hbc : IsNormalizedBaseChange f DW (β₂ ≫ β₁) D₂ g f₂ DW₂) :
    ∃ g' : W₂ ⟶ W₁, IsNormalizedBaseChange f₁ DW₁ β₂ D₂ g' f₂ DW₂ ∧ g' ≫ g₁ = g := by
  have hW₁ : IsLogSmoothOver sB₁ D₁ f₁ DW₁ := hbc₁.isLogSmoothOver hW hβ₁
  obtain ⟨W₃, g₃, f₃, DW₃, hbc₃⟩ :=
    MonomializationAux.exists_isNormalizedBaseChange hW₁ hβ₂
  have hcomp := IsNormalizedBaseChange.comp hbc₁ hbc₃ hW hβ₁ hβ₂
  obtain ⟨_, e2, hg2, hf2, hD2⟩ := hbc
  obtain ⟨_, e3, hg3, hf3, -⟩ := hcomp
  let e : W₂ ≅ W₃ := e2 ≪≫ e3.symm
  have heg : e.hom ≫ g₃ ≫ g₁ = g := by
    rw [← hg2, ← hg3]; simp [e]
  have hef : e.hom ≫ f₃ = f₂ := by
    rw [← hf2, ← hf3]; simp [e]
  obtain ⟨hqc, e0, h1, h2, -⟩ := hbc₃
  have hcomm : g₃ ≫ f₁ = f₃ ≫ β₂ := by
    rw [← h1, ← h2]; simp only [Category.assoc, Limits.pullback.condition]
  refine ⟨e.hom ≫ g₃, ⟨hqc, e ≪≫ e0, by simpa using h1, by simpa [← hef] using h2, ?_⟩, by
    simpa [Category.assoc] using heg⟩
  rw [hD2]
  congr 1
  refine TopologicalSpace.Closeds.ext ?_
  ext x
  have hsupp : (DW₁.support : Set W₁) = g₁ ⁻¹' (DW.support : Set W) ∪
      f₁ ⁻¹' (D₁.supp : Set B₁) := by
    obtain ⟨_, _, _, _, hD1⟩ := hbc₁
    rw [hD1, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have hpt : f₁.base (g₃.base (e.hom.base x)) = β₂.base (f₂.base x) := by
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply, ← hef, Scheme.Hom.comp_apply]
  have hgx : g.base x = g₁.base (g₃.base (e.hom.base x)) := by
    rw [← heg]; rfl
  rw [TopologicalSpace.Closeds.coe_sup, TopologicalSpace.Closeds.coe_sup]
  show (g.base x ∈ (DW.support : Set W) ∨ f₂.base x ∈ (D₂.supp : Set B₂)) ↔
    ((e.hom ≫ g₃).base x ∈ (DW₁.support : Set W₁) ∨ f₂.base x ∈ (D₂.supp : Set B₂))
  rw [hsupp]
  show (g.base x ∈ (DW.support : Set W) ∨ f₂.base x ∈ (D₂.supp : Set B₂)) ↔
    ((g₁.base (g₃.base (e.hom.base x)) ∈ (DW.support : Set W) ∨
      f₁.base (g₃.base (e.hom.base x)) ∈ (D₁.supp : Set B₁)) ∨ f₂.base x ∈ (D₂.supp : Set B₂))
  rw [hpt, hgx]
  constructor
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (hβ₂.preimage_supp_subset h)
    · exact Or.inr h

/-- On a quasi-compact locally noetherian scheme every increasing sequence of ideal sheaves is
eventually constant. -/
private theorem idealSheafData_exists_eq_of_monotone {X : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] (I : ℕ → X.IdealSheafData) (hI : Monotone I) :
    ∃ N, ∀ m, N ≤ m → I m = I N := by
  obtain ⟨s, hs, hU⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (X := X)
    (U := ⊤)).1 (by simpa using isCompact_univ)
  have hst : ∀ V : X.affineOpens, ∃ n, ∀ m, n ≤ m → (I n).ideal V = (I m).ideal V := by
    intro V
    haveI : IsNoetherianRing Γ(X, V) := IsLocallyNoetherian.component_noetherian V
    exact (monotone_stabilizes_iff_noetherian (R := Γ(X, V)) (M := Γ(X, V))).2 inferInstance
      ⟨fun n => (I n).ideal V, fun a b hab => Scheme.IdealSheafData.ideal_mono (hI hab) V⟩
  choose n hn using hst
  refine ⟨hs.toFinset.sup n, fun m hm => ?_⟩
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun V : s => V.1) ?_ fun V => ?_
  · rw [hU]; exact (iSup_subtype' (p := fun V => V ∈ s) (f := fun V _ => (V : X.Opens))).symm
  · have hle : n V.1 ≤ hs.toFinset.sup n := Finset.le_sup (hs.mem_toFinset.2 V.2)
    rw [← hn V.1 m (hle.trans hm), ← hn V.1 _ hle]

/-- Every ideal sheaf lies in its derivative ideal of order `0`. -/
private theorem le_logDerivativeIdeal_zero {W B : Scheme.{u}} (f : W ⟶ B)
    (DW I : W.IdealSheafData) : I ≤ logDerivativeIdeal f DW 0 I := by
  refine le_sInf fun J hJ => ?_
  have h : I.comap (⊤ : W.Opens).ι ≤ J.comap (⊤ : W.Opens).ι :=
    Scheme.IdealSheafData.le_def.2 fun V g hg => hJ ⊤ [] le_rfl (fun _ h => by cases h) V g hg
  have key : ∀ K : W.IdealSheafData, (K.comap (⊤ : W.Opens).ι).comap W.topIso.inv = K := by
    intro K
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.topIso_hom, Iso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  rw [← key I, ← key J]
  exact Scheme.IdealSheafData.comap_mono _ h

/-- The derivative ideals `𝒟^{(≤ a)}(ℐ)` increase with `a`. -/
private theorem logDerivativeIdeal_mono_order {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (I : W.IdealSheafData) {b c : ℕ} (h : b ≤ c) :
    logDerivativeIdeal f DW b I ≤ logDerivativeIdeal f DW c I := by
  unfold logDerivativeIdeal
  exact sInf_le_sInf fun J hJ W₀ l hl hδ V g hg ↦ hJ W₀ l (hl.trans h) hδ V g hg

/-- **Making an ideal log clean.** On a quasi-compact log smooth `B`-scheme the chain
`𝒟^{(≤ a)}(ℐ)` stabilizes, so `𝒟^∞(ℐ)` is `𝒟`-saturated; after a base modification monomializing
it, the extension of `ℐ` to every base change is logarithmically clean. -/
private theorem exists_isBaseModification_isLogClean {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} [CompactSpace W] (hB : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW) (I : W.IdealSheafData) :
    ∃ (B₁ : Scheme.{u}) (sB₁ : B₁ ⟶ Spec (.of k)) (D₁ : Mori.Divisor B₁) (β₁ : B₁ ⟶ B),
      IsBaseModification sB sB₁ DB D₁ β₁ ∧
      ∀ (W₁ : Scheme.{u}) (g₁ : W₁ ⟶ W) (f₁ : W₁ ⟶ B₁) (DW₁ : W₁.IdealSheafData),
        IsNormalizedBaseChange f DW β₁ D₁ g₁ f₁ DW₁ → IsLogClean sB₁ f₁ DW₁ (I.comap g₁) := by
  haveI : IsLocallyNoetherian W := ⟨fun V => (hW.noetherian_and_finitePresentation V).1⟩
  obtain ⟨N, hN⟩ := idealSheafData_exists_eq_of_monotone (fun a => logDerivativeIdeal f DW a I)
    (fun _ _ h => logDerivativeIdeal_mono_order f DW I h)
  have hsat : logDifferentialSaturation f DW I = logDerivativeIdeal f DW N I := by
    refine le_antisymm (iSup_le fun a => ?_) (le_iSup (fun a => logDerivativeIdeal f DW a I) N)
    rcases le_total a N with h | h
    · exact logDerivativeIdeal_mono_order f DW I h
    · exact (hN a h).le
  have hK : IsLogDSaturated f DW (logDerivativeIdeal f DW N I) := by
    show logDerivativeIdeal f DW 1 (logDerivativeIdeal f DW N I) = logDerivativeIdeal f DW N I
    rw [hW.logDerivativeIdeal_logDerivativeIdeal I N 1]
    exact hN (N + 1) (Nat.le_succ N)
  obtain ⟨B₁, sB₁, D₁, β₁, hβ₁, hmono⟩ :=
    hW.exists_isBaseModification_isMonomialIdeal_comap hB hK
  refine ⟨B₁, sB₁, D₁, β₁, hβ₁, fun W₁ g₁ f₁ DW₁ hbc => ?_⟩
  have hW₁ : IsLogSmoothOver sB₁ D₁ f₁ DW₁ := hbc.isLogSmoothOver hW hβ₁
  have hD : logDifferentialSaturation f₁ DW₁ (I.comap g₁) =
      (logDerivativeIdeal f DW N I).comap g₁ := by
    rw [(IsTestMorphism.of_isNormalizedBaseChange hβ₁ hbc).logDifferentialSaturation_comap hW I,
      hsat]
  refine (logDifferentialSaturation_le_monomialSaturation sB₁ f₁ DW₁ (I.comap g₁)).antisymm ?_
  rw [hD]
  refine hW₁.monomialSaturation_le (hmono W₁ g₁ f₁ DW₁ hbc) ?_
  exact Scheme.IdealSheafData.comap_mono _ ((le_logDerivativeIdeal_zero f DW I).trans
    (logDerivativeIdeal_mono_order f DW I (Nat.zero_le N)))

/-- A cobordant blow-up `σ : W' ⟶ W` along `K^{1/d}` is quasi-compact as soon as the rings
`A(K^{1/d})(U)` of the Rees algebra over the affine opens `U` of `W` are noetherian: `σ⁻¹(U)` is
an open subscheme of the noetherian scheme `Spec A(K^{1/d})(U)`. -/
private theorem IsCobordantBlowup.quasiCompact {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (h : IsCobordantBlowup p K d σ s)
    (hA : ∀ U : W.affineOpens, IsNoetherianRing
      (Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]))) :
    QuasiCompact σ := by
  refine quasiCompact_iff_forall_isAffineOpen.2 fun U hU => ?_
  obtain ⟨j, hj, -⟩ := h.exists_chart ⟨U, hU⟩
  haveI := hA ⟨U, hU⟩
  haveI : IsLocallyNoetherian (σ ⁻¹ᵁ U).toScheme := isLocallyNoetherian_of_isOpenImmersion j
  haveI : CompactSpace (σ ⁻¹ᵁ U).toScheme := (quasiCompact_iff_compactSpace j).1 inferInstance
  exact isCompact_iff_compactSpace.2 this

/-- Over an SNC base, the Rees algebra `A(K^{1/d})(U)` of a toroidal centre on a log smooth scheme
is noetherian over every affine open `U`. -/
private theorem IsToroidalCentre.isNoetherianRing_adjoin_weightedReesAlgebra {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ} (hB : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW) (hK : IsToroidalCentre sB DB f DW K d)
    (U : W.affineOpens) : IsNoetherianRing
      (Algebra.adjoin Γ(W, U) (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹])) := by
  obtain ⟨A, hA, -, -, hN⟩ := hK.exists_fg_subalgebra_eq_weightedReesAlgebra hB hW U
  have hset : (weightedReesAlgebra K d U : Set Γ(W, U)[T;T⁻¹]) = (A : Set Γ(W, U)[T;T⁻¹]) := by
    rw [← hA]; rfl
  rw [hset, Algebra.adjoin_eq]
  exact hN

/-- **Stages are quasi-compact.** Over an SNC base, the last stage of a cobordant sequence on a
quasi-compact log smooth scheme is quasi-compact (and log smooth). -/
private theorem CobordantSequence.compactSpace {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hB : IsSNCBase sB DB) [CompactSpace W] {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) :
    CompactSpace X ∧ IsLogSmoothOver sB DB fX DX := by
  induction S with
  | nil hW => exact ⟨inferInstance, hW⟩
  | snoc S K d hK _ _ σ s act' hσ _ _ hX' _ ih =>
    obtain ⟨hc, hX⟩ := ih
    obtain ⟨inst, -, hcb⟩ := hσ
    haveI : QuasiCompact σ :=
      hcb.quasiCompact (hK.isNoetherianRing_adjoin_weightedReesAlgebra hB hX)
    exact ⟨QuasiCompact.compactSpace_of_compactSpace σ, hX'⟩

/-- The preimage of a reduced closed subscheme under a smooth morphism is reduced. -/
private theorem radical_comap_eq_comap_of_smooth {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] (g : X ⟶ Y) [Smooth g] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (Limits.pullback g I.subschemeι) :=
    isReduced_of_smooth (Limits.pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- **Restricting a slice chart.** The restriction of a slice chart `ρ : G × S → W` to
`G × V` for an affine open `V ⊆ S` is a slice chart with affine slice `V`, whose image contains
`ρ(z)` for every point `z` of `G × S` lying over `V`. -/
private theorem SliceChart.exists_restrict {k : Type u} [Field k] {B W : Scheme.{u}}
    {G : Over (Spec (.of k))} [MonObj G] {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} [ModObj G (Over.mk (f ≫ sB))] {DW : W.IdealSheafData}
    (ρ : SliceChart G sB DB f DW) (V : ρ.S.Opens) (hV : IsAffineOpen V) :
    ∃ ρ' : SliceChart G sB DB f DW, IsAffine ρ'.S ∧
      ∀ z : (G ⊗ Over.mk (ρ.fS ≫ sB)).left, (snd G (Over.mk (ρ.fS ≫ sB))).left z ∈ V →
        ρ.ρ.left z ∈ Set.range ρ'.ρ.left := by
  let ι : Over.mk ((V.ι ≫ ρ.fS) ≫ sB) ⟶ Over.mk (ρ.fS ≫ sB) := Over.homMk V.ι
  have hpb := Helpers_lem_tzn1_qt_normalized_blowup_action.isPullback_whiskerLeft_left_aux G ι
  haveI : Etale (G ◁ ι).left :=
    MorphismProperty.of_isPullback (P := @Etale) hpb.flip (inferInstanceAs (Etale V.ι))
  haveI := ρ.isLogSmoothOver.isReduced
  have hlog : IsLogSmoothOver sB DB (V.ι ≫ ρ.fS) (ρ.DS.comap V.ι) := by
    have := ρ.isLogSmoothOver.comp_of_smooth V.ι
    rwa [radical_comap_eq_comap_of_smooth] at this
  have hsnd : (G ◁ ι).left ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left =
      (snd G (Over.mk ((V.ι ≫ ρ.fS) ≫ sB))).left ≫ V.ι := hpb.w
  have htr : (α_ G G (Over.mk ((V.ι ≫ ρ.fS) ≫ sB))).inv ≫
      MonObj.mul ▷ Over.mk ((V.ι ≫ ρ.fS) ≫ sB) ≫ G ◁ ι =
      G ◁ (G ◁ ι) ≫ (α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫ MonObj.mul ▷ Over.mk (ρ.fS ≫ sB) := by
    rw [← whisker_exchange, ← associator_inv_naturality_right_assoc]
  refine ⟨⟨V.toScheme, V.ι ≫ ρ.fS, ρ.DS.comap V.ι, hlog, G ◁ ι ≫ ρ.ρ, ?_, ?_, ?_, ?_⟩, hV, ?_⟩
  · show Etale ((G ◁ ι).left ≫ ρ.ρ.left)
    infer_instance
  · calc _ = ((α_ G G (Over.mk ((V.ι ≫ ρ.fS) ≫ sB))).inv ≫
          MonObj.mul ▷ Over.mk ((V.ι ≫ ρ.fS) ≫ sB) ≫ G ◁ ι) ≫ ρ.ρ := by
          simp only [Category.assoc]
      _ = G ◁ (G ◁ ι) ≫ ((α_ G G (Over.mk (ρ.fS ≫ sB))).inv ≫
          MonObj.mul ▷ Over.mk (ρ.fS ≫ sB) ≫ ρ.ρ) := by
          rw [htr]; simp only [Category.assoc]
      _ = G ◁ (G ◁ ι) ≫ (G ◁ ρ.ρ ≫ ModObj.smul (M := G) (X := Over.mk (f ≫ sB))) := by
          rw [ρ.smul_comp]
      _ = _ := by simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  · show ((G ◁ ι).left ≫ ρ.ρ.left) ≫ f = _
    calc ((G ◁ ι).left ≫ ρ.ρ.left) ≫ f = (G ◁ ι).left ≫ (ρ.ρ.left ≫ f) := Category.assoc _ _ _
      _ = (G ◁ ι).left ≫ ((snd G (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS) := by rw [ρ.comp_eq]
      _ = ((G ◁ ι).left ≫ (snd G (Over.mk (ρ.fS ≫ sB))).left) ≫ ρ.fS :=
          (Category.assoc _ _ _).symm
      _ = _ := by rw [hsnd]; exact Category.assoc _ _ _
  · show DW.comap ((G ◁ ι).left ≫ ρ.ρ.left) = _
    rw [Scheme.IdealSheafData.comap_comp, ρ.comap_eq, ← Scheme.IdealSheafData.comap_comp, hsnd,
      Scheme.IdealSheafData.comap_comp]
  · intro z hz
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback hpb z ⟨_, hz⟩ rfl
    exact ⟨y, show ρ.ρ.left ((G ◁ ι).left y) = _ by rw [hy]⟩

/-- The image of an étale morphism of schemes is open. -/
private theorem isOpen_range_of_etale {X Y : Scheme.{u}} (g : X ⟶ Y) [Etale g] :
    IsOpen (Set.range g) :=
  haveI : Smooth g := inferInstance
  haveI : Flat g := inferInstance
  haveI : LocallyOfFinitePresentation g := inferInstance
  haveI : UniversallyOpen g := UniversallyOpen.of_flat g
  g.isOpenMap.isOpen_range

/-- **Affine slices.** If `W` is quasi-compact and `(W, G)` has a surjective slice chart, it has
a surjective slice chart whose slice is affine: restrict the chart to finitely many affine opens
of its slice whose images cover `W`, and glue them along the disjoint union of these opens. -/
private theorem SliceChart.exists_surjective_isAffine {k : Type u} [Field k] {B W : Scheme.{u}}
    {G : Over (Spec (.of k))} [MonObj G] {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} [ModObj G (Over.mk (f ≫ sB))] {DW : W.IdealSheafData} [CompactSpace W]
    (ρ : SliceChart G sB DB f DW) (hρ : Surjective ρ.ρ.left) :
    ∃ σ : SliceChart G sB DB f DW, IsAffine σ.S ∧ Surjective σ.ρ.left := by
  classical
  have hloc : ∀ w : W, ∃ ρ' : SliceChart G sB DB f DW, IsAffine ρ'.S ∧
      w ∈ Set.range ρ'.ρ.left := by
    intro w
    obtain ⟨z, hz⟩ := (surjective_iff ρ.ρ.left).1 hρ w
    obtain ⟨V, hV, hzV, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := (snd G (Over.mk (ρ.fS ≫ sB))).left z) (U := ⊤) trivial
    obtain ⟨ρ', hA, hr⟩ := ρ.exists_restrict V hV
    exact ⟨ρ', hA, hz ▸ hr z hzV⟩
  choose ρw hAw hw using hloc
  obtain ⟨t, ht⟩ := (isCompact_univ (X := W)).elim_finite_subcover
    (fun w => Set.range (ρw w).ρ.left) (fun w => isOpen_range_of_etale (ρw w).ρ.left)
    (fun w _ => Set.mem_iUnion.2 ⟨w, hw w⟩)
  have hcover : ∀ w : W, ∃ β : t, w ∈ Set.range (ρw β.1).ρ.left.base := by
    intro w
    obtain ⟨x, hx, hwx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ w))
    exact ⟨⟨x, hx⟩, hwx⟩
  obtain ⟨σ, ι, ⟨hcol⟩, -, -, -, hs⟩ :=
    (SliceChart.exists_comp_and_exists_sigma (k := k) sB DB).2 f DW G (fun β : t => ρw β.1) hcover
  haveI : ∀ β : t, IsAffine (ρw β.1).S := fun β => hAw β.1
  have e := (Limits.colimit.isColimit
    (Discrete.functor fun β : t => (ρw β.1).S)).coconePointUniqueUpToIso hcol
  haveI : IsAffine (Limits.colimit.cocone (Discrete.functor fun β : t => (ρw β.1).S)).pt :=
    (inferInstance : IsAffine (∐ fun β : t => (ρw β.1).S))
  exact ⟨σ, IsAffine.of_isIso e.inv, hs⟩

/-- **Quasi-projective slices.** Over an SNC base, the last stage `(X, T_m)` of a cobordant
sequence on a quasi-compact log smooth scheme has a surjective slice chart whose slice is
quasi-projective (indeed affine) over the base field. -/
private theorem CobordantSequence.exists_sliceChart_surjective_isQuasiProjective {k : Type u}
    [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) [CompactSpace W] {m : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) :
    ∃ c : @SliceChart k _ B X
        (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
        _ sB DB fX act DX,
      Surjective c.ρ.left ∧ IsQuasiProjective (c.fS ≫ sB) := by
  haveI := (S.compactSpace hB).1
  obtain ⟨c, hc⟩ := S.exists_sliceChart_surjective
  letI := act
  obtain ⟨σ, hA, hs⟩ := c.exists_surjective_isAffine hc
  haveI := ReesFt.locallyOfFiniteType_of_logSmooth sB σ.isLogSmoothOver
  exact ⟨σ, hs, Mori.isQuasiProjective_of_isAffine _⟩


section ExAux

/-- The identity of an SNC base is a base modification. -/
private theorem ex_isBaseModification_id {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCBase sB DB) :
    IsBaseModification sB sB DB DB (𝟙 B) where
  isSNCBase := hB
  isSNCBase_source := hB
  comp_eq := Category.id_comp _
  isGrothendieckProjective := AlgebraicGeometry.isProjective_id B
  isBirationalMorphism := Mori.isBirationalMorphism_of_isIso _
  preimage_supp_subset := fun _ hx => hx
  isOpen_image_compl_supp := by
    rw [Scheme.Hom.id_base]
    exact (Set.image_id _).symm ▸ DB.supp.isClosed.isOpen_compl
  isBiregular := by
    show IsIso _
    infer_instance

/-- The base change of a quasi-compact log smooth scheme is quasi-compact. -/
private theorem ex_compactSpace {k : Type u} [Field k] {B W B₂ W₂ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {sB₂ : B₂ ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {D₂ : Mori.Divisor B₂} {β : B₂ ⟶ B} {f : W ⟶ B} {DW : W.IdealSheafData} {g : W₂ ⟶ W}
    {f₂ : W₂ ⟶ B₂} {DW₂ : W₂.IdealSheafData} [CompactSpace W]
    (hβ : IsBaseModification sB sB₂ DB D₂ β) (hW : IsLogSmoothOver sB DB f DW)
    (hbc : IsNormalizedBaseChange f DW β D₂ g f₂ DW₂) : CompactSpace W₂ := by
  haveI : IsLocallyNoetherian W := ⟨fun V => (hW.noetherian_and_finitePresentation V).1⟩
  haveI : QuasiCompact g := (hbc.isGrothendieckProjective hβ hW).quasiCompact
  exact QuasiCompact.compactSpace_of_compactSpace g

/-- On a quasi-compact locally noetherian scheme the logarithmic order of a clean ideal is
bounded. -/
private theorem ex_iSup_logOrder_ne_top {X B : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData} [CompactSpace X] [IsLocallyNoetherian X] {J : X.IdealSheafData}
    (hJ : IsClean fX DX J) : (⨆ w : X, logOrder fX DX J w) ≠ ⊤ := by
  obtain ⟨N, hN⟩ := idealSheafData_exists_eq_of_monotone (fun a => logDerivativeIdeal fX DX a J)
    (fun _ _ h => logDerivativeIdeal_mono_order fX DX J h)
  have hsat : logDifferentialSaturation fX DX J = logDerivativeIdeal fX DX N J := by
    refine le_antisymm (iSup_le fun a => ?_) (le_iSup (fun a => logDerivativeIdeal fX DX a J) N)
    rcases le_total a N with h | h
    · exact logDerivativeIdeal_mono_order fX DX J h
    · exact (hN a h).le
  have htop : logDerivativeIdeal fX DX N J = ⊤ := hsat.symm.trans hJ
  have hle : ∀ w, logOrder fX DX J w ≤ N := by
    intro w
    by_contra hlt
    have hmem : w ∈ {w : X | ((N + 1 : ℕ) : ℕ∞) ≤ logOrder fX DX J w} := by
      have h1 : (N : ℕ∞) + 1 ≤ logOrder fX DX J w := Order.add_one_le_of_lt (not_le.mp hlt)
      show ((N + 1 : ℕ) : ℕ∞) ≤ logOrder fX DX J w
      exact_mod_cast h1
    rw [setOf_le_logOrder_eq_support fX DX J (Nat.le_add_left 1 N), Nat.add_sub_cancel, htop,
      Scheme.IdealSheafData.support_top] at hmem
    simp at hmem
  exact ne_top_of_le_ne_top (ENat.coe_ne_top N) (iSup_le hle)

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℤ}
  {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}

/-- The invariants of a stage of Step 2: it is admissible and its running transform is
balanced. -/
private theorem ex_gs [IsAlgClosed k] [CharZero k]
    (hM' : IsLogOrderReductionFunctor k n true M') (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {K : ℕ} {σ : ℕ → GSSigma sB DB f DW} (hS : RStage n M' hW 𝔞 K σ) :
    StepsAdm (σ K).2.2.2.2.2.2.1.1 𝔞.I 𝔞.m ∧
      IsBalanced sB DB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I := by
  obtain ⟨hS0, hS0', hst⟩ := hS
  exact gs_key hM' hW ha hclean σ
    (fun {_ _ _ _ _ _} S₁ l₁ b {_ _ _ _ _ _} τ lτ σ' =>
      ∃ φ, ReCat S₁ l₁ b τ lτ σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2 φ)
    (fun {_ _ _ _ _ _} S l K d μ σ' => GSBlow S l K d μ σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2)
    (fun {_ _ _ _ _ _} _ _ _ {_ _ _ _ _ _} _ _ _ h => h)
    (fun {_ _ _ _ _ _} _ _ _ _ _ _ h => h) hS0 hS0' K
    (fun i hi => (hst i hi).2)

/-- **The number `b_0` is finite** on a quasi-compact log smooth scheme over an SNC base with a
log clean ideal. -/
private theorem ex_reNum_ne_top [IsAlgClosed k] [CharZero k]
    (hM' : IsLogOrderReductionFunctor k n true M') (hB : IsSNCBase sB DB) [CompactSpace W]
    (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {K : ℕ} {σ : ℕ → GSSigma sB DB f DW} (hS : RStage n M' hW 𝔞 K σ) :
    reNum 𝔞 (σ K) ≠ ⊤ := by
  have hKA := ex_gs hM' hW ha hclean hS
  haveI := (CobordantSequence.compactSpace hB (σ K).2.2.2.2.2.2.1.1).1
  have hX := gs_isLogSmoothOver (σ K).2.2.2.2.2.2.1.1
  haveI : IsLocallyNoetherian (σ K).2.1 := ⟨fun V => (hX.noetherian_and_finitePresentation V).1⟩
  exact ex_iSup_logOrder_ne_top hKA.2.isClean_cleanPart

/-- Transport of a property of a stage along an equation of stages. -/
private theorem ex_tr {x y : GSSigma sB DB f DW} (P : GSSigma sB DB f DW → Prop) (h : x = y)
    (hx : P x) : P y :=
  h ▸ hx

/-- Transport of a reduced pullback of a stage along an equation of the stage. -/
private theorem ex_rp_transport {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)}
    {DB' : Mori.Divisor B'} {fY : Y ⟶ B'} {DY : Y.IdealSheafData} {g : Y ⟶ W}
    (x : GSSigma sB DB f DW)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {t : Fin i → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW i X fX DX act t} {l : Fin i → Label}
    {hl : S.IsLabelling l} (hx : x = ⟨i, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩)
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (GSTor k m).X (Over.mk (fZ ≫ sB'))} {tZ : Fin m → Γ(Z, ⊤)}
    {T : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ tZ} {lT : Fin m → Label}
    (h : Z ⟶ x.2.1)
    (H : CobordantSequence.IsReducedPullback g x.2.2.2.2.2.2.1.1 x.2.2.2.2.2.2.1.2 T lT h) :
    ∃ h' : Z ⟶ X, CobordantSequence.IsReducedPullback g S l T lT h' := by
  subst hx
  exact ⟨h, H⟩

/-- **Pulling a stage back along a base change.** A stage `σ K = (S, l)` of Step 2 on `W` after
`K` blocks pulls back along a base change `g : W₂ ⟶ W` to a stage of Step 2 on `W₂` whose sequence
is the reduced pullback `S''` of `S` of `exists_isReducedPullback_of_isNormalizedBaseChange`: same
length and labels, its last stage the base change of the last stage of `S`, with an equivariant
projection. -/
private theorem ex_pullback_stage [IsAlgClosed k] [CharZero k] (hn : 0 ≤ n)
    (hM' : IsLogOrderReductionFunctor k n true M') (hB : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {K : ℕ} {σ : ℕ → GSSigma sB DB f DW} (hS : RStage n M' hW 𝔞 K σ)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {t : Fin i → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW i X fX DX act t} {l : Fin i → Label}
    {hl : S.IsLabelling l} (hσK : σ K = ⟨i, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩)
    {B₂ W₂ : Scheme.{u}} {sB₂ : B₂ ⟶ Spec (.of k)} {D₂ : Mori.Divisor B₂} {β : B₂ ⟶ B}
    {g : W₂ ⟶ W} {f₂ : W₂ ⟶ B₂} {DW₂ : W₂.IdealSheafData}
    (hβ : IsBaseModification sB sB₂ DB D₂ β) (hbc : IsNormalizedBaseChange f DW β D₂ g f₂ DW₂)
    (hW₂ : IsLogSmoothOver sB₂ D₂ f₂ DW₂)
    (hdim₂ : ∀ (w : W₂) (c : ToroidalChartOverBase sB₂ D₂ f₂ DW₂ w),
      (c.relativeLogDimension : ℤ) ≤ n) :
    ∃ (K₂ : ℕ) (σ₂ : ℕ → GSSigma sB₂ D₂ f₂ DW₂) (X'' : Scheme.{u}) (gX : X'' ⟶ X)
      (fX'' : X'' ⟶ B₂) (DX'' : X''.IdealSheafData)
      (act'' : ModObj (GSTor k i).X (Over.mk (fX'' ≫ sB₂)))
      (S'' : CobordantSequence sB₂ D₂ f₂ DW₂ i X'' fX'' DX'' act'' (fun j ↦ gX.appTop (t j)))
      (hl'' : S''.IsLabelling l),
      RStage n M' hW₂ ⟨𝔞.I.comap g, 𝔞.m⟩ K₂ σ₂ ∧
      σ₂ K₂ = ⟨i, X'', fX'', DX'', act'', fun j ↦ gX.appTop (t j), ⟨(S'', l), hl''⟩⟩ ∧
      CobordantSequence.IsReducedPullback g S l S'' l gX ∧
      IsNormalizedBaseChange fX DX β D₂ gX fX'' DX'' ∧
      ∃ γ : Over.mk (fX'' ≫ sB₂) ⟶ Over.mk (fX ≫ sB),
        γ.left = gX ∧ act''.smul ≫ γ = ((GSTor k i).X ◁ γ) ≫ act.smul := by
  have hg : IsTestMorphism sB DB f DW sB₂ D₂ f₂ DW₂ g := .of_isNormalizedBaseChange hβ hbc
  obtain ⟨N', σY, h, hStY, hrpY⟩ := hg.exists_isReducedPullback_generalConstruction_stage hn hM'
    hB hW hdim ha hclean hW₂ hdim₂ K σ hS
  obtain ⟨h, hrpY⟩ := ex_rp_transport (σ K) hσK h hrpY
  obtain ⟨X'', gX, fX'', DX'', act'', S'', hrp, hbcX, hγ⟩ :=
    hl.exists_isReducedPullback_of_isNormalizedBaseChange hβ hbc
  have hl'' := hrp.isLabelling hl
  obtain ⟨ψ, hψ, -⟩ := CobordantSequence.IsReducedPullback.exists_equalThrough
    (re_leq_refl S l) hrpY hrp
  have hupd := generalConstruction_stage_update_of_equalThrough (n := n) (M' := M') hW₂
    ⟨𝔞.I.comap g, 𝔞.m⟩ N' σY
    ⟨i, X'', fX'', DX'', act'', fun j ↦ gX.appTop (t j), ⟨(S'', l), hl''⟩⟩ ψ hψ hStY
  exact ⟨N', _, X'', gX, fX'', DX'', act'', S'', hl'', hupd, Function.update_self _ _ _, hrp,
    hbcX, hγ⟩

/-- **Numbers along base changes.** If `S''` with last morphism `gX` is the reduced pullback of
an admissible stage `S` along a base change `g`, its last stage being the base change of the last
stage of `S`, then the running transform, its clean part and the number `b` pull back along
`gX`. -/
private theorem ex_number_comap [IsAlgClosed k] [CharZero k] (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MMP.MarkedIdeal W} {B₂ W₂ : Scheme.{u}} {sB₂ : B₂ ⟶ Spec (.of k)} {D₂ : Mori.Divisor B₂}
    {β : B₂ ⟶ B} {g : W₂ ⟶ W} {f₂ : W₂ ⟶ B₂} {DW₂ : W₂.IdealSheafData}
    (hβ : IsBaseModification sB sB₂ DB D₂ β) (hbc : IsNormalizedBaseChange f DW β D₂ g f₂ DW₂)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {t : Fin i → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW i X fX DX act t} {l : Fin i → Label}
    (hl : S.IsLabelling l) (hA : StepsAdm S 𝔞.I 𝔞.m)
    (hbal : IsBalanced sB DB fX DX (𝔞.transform S).I)
    {X'' : Scheme.{u}} {gX : X'' ⟶ X} {fX'' : X'' ⟶ B₂} {DX'' : X''.IdealSheafData}
    {act'' : ModObj (GSTor k i).X (Over.mk (fX'' ≫ sB₂))} {t'' : Fin i → Γ(X'', ⊤)}
    {S'' : CobordantSequence sB₂ D₂ f₂ DW₂ i X'' fX'' DX'' act'' t''}
    (hrp : CobordantSequence.IsReducedPullback g S l S'' l gX)
    (hbcX : IsNormalizedBaseChange fX DX β D₂ gX fX'' DX'')
    (hbal'' : IsBalanced sB₂ D₂ fX'' DX''
      (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ S'').I) :
    cleanPart sB₂ fX'' DX'' (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ S'').I =
        (cleanPart sB fX DX (𝔞.transform S).I).comap gX ∧
      (⨆ y : X'', logOrder fX'' DX'' (cleanPart sB₂ fX'' DX''
        (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ S'').I) y) =
      ⨆ x : X, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) x := by
  have hg : IsTestMorphism sB DB f DW sB₂ D₂ f₂ DW₂ g := .of_isNormalizedBaseChange hβ hbc
  have hadm : 𝔞.IsAdmissible S := ⟨_, isAdmissible_of_stepsAdm S hA⟩
  have htr := congrArg (fun 𝔟 => 𝔟.I)
    (MarkedIdeal.IsAdmissible.transform_comap_of_isReducedPullback hadm hrp)
  have hX : IsLogSmoothOver sB DB fX DX := gs_isLogSmoothOver S
  rw [htr] at hbal'' ⊢
  dsimp only at hbal'' ⊢
  have hcl : cleanPart sB₂ fX'' DX'' ((𝔞.transform S).I.comap gX) =
      (cleanPart sB fX DX (𝔞.transform S).I).comap gX :=
    hrp.cleanPart_comap hW hg hl (gs_stable S hA) hbal hbal''
  refine ⟨hcl, ?_⟩
  have hsurj : Function.Surjective gX.base := (hbcX.surjective hβ hX).surj
  have hpt := fun y : X'' =>
    (congrArg (fun I => logOrder fX'' DX'' I y) hcl).trans (hbcX.logOrder_comap hX hβ _ y)
  exact (iSup_congr hpt).trans
    (hsurj.iSup_comp (fun x => logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) x))

/-- **Curing one block.** Let `S` be a cobordant sequence on a quasi-compact log smooth `W` over an
SNC base, ending at `X` with the action of `T_i`, and `(J, b)` a `T_i`-stable marked ideal of
maximal order on `X`. Then there is a base modification `β` such that the equivariant value of `M'`
at `(J 𝒪_{X''}, b)` is a sequence on every base change `X''` of `X` along `β` which is the last
stage of a cobordant sequence `S''` (with an equivariant projection to `X`). -/
private theorem ex_cure [IsAlgClosed k] [CharZero k]
    (hM' : IsLogOrderReductionFunctor k n true M')
    (hcur : IsCurableLogOrderReductionFunctor k n true M') (hB : IsSNCBase sB DB)
    [CompactSpace W]
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {t : Fin i → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW i X fX DX act t) (J : X.IdealSheafData) (b : ℕ)
    (hJmax : MMP.MarkedIdeal.HasMaximalLogOrder fX DX ⟨J, b⟩) (hb : 1 ≤ b)
    (hJst : J.comap act.smul.left = J.comap (snd _ (Over.mk (fX ≫ sB))).left) :
    ∃ (B₂ : Scheme.{u}) (sB₂ : B₂ ⟶ Spec (.of k)) (D₂ : Mori.Divisor B₂) (β : B₂ ⟶ B),
      IsBaseModification sB sB₂ DB D₂ β ∧
      ∀ {W₂ : Scheme.{u}} {f₂ : W₂ ⟶ B₂} {DW₂ : W₂.IdealSheafData}
        {X'' : Scheme.{u}} {gX : X'' ⟶ X} {fX'' : X'' ⟶ B₂} {DX'' : X''.IdealSheafData}
        {act'' : ModObj (GSTor k i).X (Over.mk (fX'' ≫ sB₂))} {t'' : Fin i → Γ(X'', ⊤)}
        (S'' : CobordantSequence sB₂ D₂ f₂ DW₂ i X'' fX'' DX'' act'' t''),
        (∀ (w : W₂) (c : ToroidalChartOverBase sB₂ D₂ f₂ DW₂ w),
          (c.relativeLogDimension : ℤ) ≤ n) →
        IsNormalizedBaseChange fX DX β D₂ gX fX'' DX'' →
        (∃ γ : Over.mk (fX'' ≫ sB₂) ⟶ Over.mk (fX ≫ sB),
          γ.left = gX ∧ act''.smul ≫ γ = ((GSTor k i).X ◁ γ) ≫ act.smul) →
        MMP.MarkedIdeal.HasMaximalLogOrder fX'' DX'' ⟨J.comap gX, b⟩ →
        (J.comap gX).comap act''.smul.left =
          (J.comap gX).comap (snd _ (Over.mk (fX'' ≫ sB₂))).left →
        @equivariantValue k _ n true M' B₂ X'' sB₂ D₂ fX'' DX'' (GSTor k i).X _ act''
          ⟨J.comap gX, b⟩ ≠ none := by
  letI : GrpObj (GSTor k i).X := torusGrp k i
  haveI : Smooth (GSTor k i).X.hom := smooth_torusMon k i
  letI := act
  obtain ⟨ρ, hρ, hqp⟩ := S.exists_sliceChart_surjective_isQuasiProjective hB
  have hcl := S.mem_maxOrderClass_of_sliceChart hB hdim hJmax hb hJst ρ
  obtain ⟨B₂, sB₂, D₂, β, hβ, hall⟩ := hcur sB DB ρ.fS ρ.DS _
    ⟨hcl.1, hcl.2.1, hcl.2.2.1, hcl.2.2.2.1, fun _ => hcl.2.2.2.2⟩ hqp
  refine ⟨B₂, sB₂, D₂, β, hβ, ?_⟩
  intro W₂ f₂ DW₂ X'' gX fX'' DX'' act'' t'' S'' hdim₂ hbcX hγ hmax'' hst''
  letI := act''
  have hB₂ : IsSNCBase sB₂ D₂ := hβ.isSNCBase_source
  obtain ⟨S₂, g₁, fS₂, DS₂, hS₂⟩ :=
    MonomializationAux.exists_isNormalizedBaseChange ρ.isLogSmoothOver hβ
  have hv := (hall S₂ g₁ fS₂ DS₂ hS₂).2
  obtain ⟨γ₁, hlogS, ρP, hetP, hsmulP, hcompP, hDP, -, -, hsurjP, hideal, -⟩ :=
    SliceChart.exists_comap_of_isNormalizedBaseChange hβ ⟨torusGrp k i, rfl⟩ hbcX
      (gs_isLogAction S'') hγ ρ hS₂
  have hv₀ : M' sB₂ D₂ fS₂ DS₂
      ⟨((J.comap gX).comap ρP.left).comap
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (fS₂ ≫ sB₂) ⟶ (GSTor k i).X ⊗ _).left, b⟩ ≠ none := by
    rw [hideal J]
    exact hv
  exact (S''.sliceValue_ne_none_of_sliceChart_surjective hM' hB₂ hdim₂ hmax'' hb hst''
    ⟨S₂, fS₂, DS₂, hlogS, ρP, hetP, hsmulP, hcompP, hDP⟩ (hsurjP hρ) hv₀).2

/-- **The pulled-back stage and its invariants.** The stage of `ex_pullback_stage` together with
its admissibility, balancedness, clean part, number and labels. -/
private theorem ex_pb_facts [IsAlgClosed k] [CharZero k] (hn : 0 ≤ n)
    (hM' : IsLogOrderReductionFunctor k n true M') (hB : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {K : ℕ} {σ : ℕ → GSSigma sB DB f DW} (hS : RStage n M' hW 𝔞 K σ)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {t : Fin i → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW i X fX DX act t} {l : Fin i → Label}
    {hl : S.IsLabelling l} (hσK : σ K = ⟨i, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩)
    (hA : StepsAdm S 𝔞.I 𝔞.m) (hbal : IsBalanced sB DB fX DX (𝔞.transform S).I) {b : ℕ}
    (hbS : (⨆ w : X, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) w) = b)
    (hLS : ReLInv b (⟨i, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩ : GSSigma sB DB f DW))
    {B₂ W₂ : Scheme.{u}} {sB₂ : B₂ ⟶ Spec (.of k)} {D₂ : Mori.Divisor B₂} {β : B₂ ⟶ B}
    {g : W₂ ⟶ W} {f₂ : W₂ ⟶ B₂} {DW₂ : W₂.IdealSheafData}
    (hβ : IsBaseModification sB sB₂ DB D₂ β) (hbc : IsNormalizedBaseChange f DW β D₂ g f₂ DW₂)
    (hW₂ : IsLogSmoothOver sB₂ D₂ f₂ DW₂)
    (hdim₂ : ∀ (w : W₂) (c : ToroidalChartOverBase sB₂ D₂ f₂ DW₂ w),
      (c.relativeLogDimension : ℤ) ≤ n)
    (hclean₂ : IsLogClean sB₂ f₂ DW₂ (𝔞.I.comap g)) :
    ∃ (K₂ : ℕ) (σ₂ : ℕ → GSSigma sB₂ D₂ f₂ DW₂) (X'' : Scheme.{u}) (gX : X'' ⟶ X)
      (fX'' : X'' ⟶ B₂) (DX'' : X''.IdealSheafData)
      (act'' : ModObj (GSTor k i).X (Over.mk (fX'' ≫ sB₂)))
      (S'' : CobordantSequence sB₂ D₂ f₂ DW₂ i X'' fX'' DX'' act'' (fun j ↦ gX.appTop (t j)))
      (hl'' : S''.IsLabelling l),
      RStage n M' hW₂ ⟨𝔞.I.comap g, 𝔞.m⟩ K₂ σ₂ ∧
      σ₂ K₂ = ⟨i, X'', fX'', DX'', act'', fun j ↦ gX.appTop (t j), ⟨(S'', l), hl''⟩⟩ ∧
      reNum ⟨𝔞.I.comap g, 𝔞.m⟩ (σ₂ K₂) = b ∧ ReLInv b (σ₂ K₂) ∧
      StepsAdm (σ₂ K₂).2.2.2.2.2.2.1.1 (𝔞.I.comap g) 𝔞.m ∧
      IsBalanced sB₂ D₂ (σ₂ K₂).2.2.1 (σ₂ K₂).2.2.2.1
        (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ (σ₂ K₂).2.2.2.2.2.2.1.1).I ∧
      StepsAdm S'' (𝔞.I.comap g) 𝔞.m ∧
      IsBalanced sB₂ D₂ fX'' DX'' (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ S'').I ∧
      cleanPart sB₂ fX'' DX'' (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ S'').I =
        (cleanPart sB fX DX (𝔞.transform S).I).comap gX ∧
      (⨆ y : X'', logOrder fX'' DX''
        (cleanPart sB₂ fX'' DX'' (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ S'').I) y) = b ∧
      IsNormalizedBaseChange fX DX β D₂ gX fX'' DX'' ∧
      ∃ γ : Over.mk (fX'' ≫ sB₂) ⟶ Over.mk (fX ≫ sB),
        γ.left = gX ∧ act''.smul ≫ γ = ((GSTor k i).X ◁ γ) ≫ act.smul := by
  have key := ex_pullback_stage hn hM' hB hW hdim ha hclean hS hσK hβ hbc hW₂ hdim₂
  obtain ⟨K₂, σ₂, X'', gX, fX'', DX'', act'', S'', hl'', key⟩ := key
  obtain ⟨hS₂, hσ₂, hrp, hbcX, hγ⟩ := key
  have hgs := ex_gs (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) hM' hW₂ ha hclean₂ hS₂
  obtain ⟨hA₂, hbal₂⟩ := hgs
  have hA₂' : StepsAdm S'' (𝔞.I.comap g) 𝔞.m :=
    ex_tr (fun x => StepsAdm x.2.2.2.2.2.2.1.1 (𝔞.I.comap g) 𝔞.m) hσ₂ hA₂
  have hbal₂' : IsBalanced sB₂ D₂ fX'' DX''
      (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ S'').I :=
    ex_tr (fun x => IsBalanced sB₂ D₂ x.2.2.1 x.2.2.2.1
      (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ x.2.2.2.2.2.2.1.1).I) hσ₂ hbal₂
  have hnc := ex_number_comap (𝔞 := 𝔞) hW hβ hbc hl hA hbal hrp hbcX hbal₂'
  obtain ⟨hcl, hnum⟩ := hnc
  have hnum' := hnum.trans hbS
  have hb₂ : reNum ⟨𝔞.I.comap g, 𝔞.m⟩ (σ₂ K₂) = b :=
    ex_tr (fun x => reNum ⟨𝔞.I.comap g, 𝔞.m⟩ x = b) hσ₂.symm hnum'
  have hL₂ : ReLInv b (σ₂ K₂) := ex_tr (fun x => ReLInv b x) hσ₂.symm hLS
  exact ⟨K₂, σ₂, X'', gX, fX'', DX'', act'', S'', hl'', hS₂, hσ₂, hb₂, hL₂, hA₂, hbal₂, hA₂',
    hbal₂', hcl, hnum', hbcX, hγ⟩

end ExAux

section ExClaim

variable {k : Type u} [Field k] {n : ℤ}
  {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}

/-- The conclusion of the induction for `(W, ℐ, a)`: a base modification after which `𝓖(M')` is a
sequence on every base change. -/
private abbrev ExGoal (k : Type u) [Field k] (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (𝔞 : MarkedIdeal W) : Prop :=
  ∃ (B₂ : Scheme.{u}) (sB₂ : B₂ ⟶ Spec (.of k)) (D₂ : Mori.Divisor B₂) (β : B₂ ⟶ B),
    IsBaseModification sB sB₂ DB D₂ β ∧
    ∀ (W₂ : Scheme.{u}) (g : W₂ ⟶ W) (f₂ : W₂ ⟶ B₂) (DW₂ : W₂.IdealSheafData),
      IsNormalizedBaseChange f DW β D₂ g f₂ DW₂ →
      generalConstruction k n M' sB₂ D₂ f₂ DW₂ ⟨𝔞.I.comap g, 𝔞.m⟩ ≠ none

/-- The statement proved by induction on the number `b`. -/
private abbrev ExClaim (k : Type u) [Field k] (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    (b : ℕ) : Prop :=
  ∀ {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} [CompactSpace W] (_ : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW)
    (_ : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (_ : 1 ≤ 𝔞.m) (_ : IsLogClean sB f DW 𝔞.I)
    {K : ℕ} {σ : ℕ → GSSigma sB DB f DW}, RStage n M' hW 𝔞 K σ → reNum 𝔞 (σ K) = b →
    ReLInv b (σ K) → ExGoal k n M' sB DB f DW 𝔞

/-- The case `b < a` of the induction: Step 3 can be carried out at the pulled-back stage on every
base change along the identity. -/
private theorem ex_case_lt [IsAlgClosed k] [CharZero k] (hn : 0 ≤ n)
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {K : ℕ} {σ : ℕ → GSSigma sB DB f DW} (hS : RStage n M' hW 𝔞 K σ)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {t : Fin i → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW i X fX DX act t} {l : Fin i → Label}
    {hl : S.IsLabelling l} (hσK : σ K = ⟨i, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩)
    (hA : StepsAdm S 𝔞.I 𝔞.m) (hbal : IsBalanced sB DB fX DX (𝔞.transform S).I) {b : ℕ}
    (hbS : (⨆ w : X, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) w) = b)
    (hLS : ReLInv b (⟨i, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩ : GSSigma sB DB f DW))
    (hlt : b < 𝔞.m) : ExGoal k n M' sB DB f DW 𝔞 := by
  have hβ := ex_isBaseModification_id hB
  refine ⟨B, sB, DB, 𝟙 B, hβ, fun W₂ g f₂ DW₂ hbc => ?_⟩
  have hcls := hbc.orderReductionClass (n := n) (maxOrder := false) (𝔞 := 𝔞) hβ hW hdim ha
    (fun h => absurd h Bool.false_ne_true)
  obtain ⟨hB₂, hW₂, hdim₂, -, -⟩ := hcls
  have hg : IsTestMorphism sB DB f DW sB DB f₂ DW₂ g := .of_isNormalizedBaseChange hβ hbc
  have hclean₂ := hg.isLogClean_comap hW hclean
  have key := ex_pb_facts (𝔞 := 𝔞) hn hM' hB hW hdim ha hclean hS hσK hA hbal hbS hLS hβ hbc
    hW₂ hdim₂ hclean₂
  obtain ⟨K₂, σ₂, X'', gX, fX'', DX'', act'', S'', hl'', key⟩ := key
  obtain ⟨hS₂, -, hb₂, hL₂, hA₂, hbal₂, -⟩ := key
  have hfin := re_final (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) ha (σ₂ K₂) hA₂ hbal₂
    (fun i => by simpa using hL₂ i 0 (Nat.zero_le _) [])
  obtain ⟨ρ, hρ, hρ'⟩ := hfin
  exact re_gc (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) hB₂ hW₂ hdim₂ ha hclean₂
    ⟨hS₂, hbal₂, ⟨b, hb₂, hlt⟩, hρ, hρ'⟩

/-- The case `b ≥ a` of the induction: cure the block at the stage by a base modification, append
it on a base change, and conclude by the induction hypothesis at the smaller number of the next
stage. -/
private theorem ex_case_ge [IsAlgClosed k] [CharZero k] (hn : 0 ≤ n)
    (hM' : IsLogOrderReductionFunctor k n true M')
    (hcur : IsCurableLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} [CompactSpace W] (hB : IsSNCBase sB DB)
    (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {K : ℕ} {σ : ℕ → GSSigma sB DB f DW} (hS : RStage n M' hW 𝔞 K σ)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {t : Fin i → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW i X fX DX act t} {l : Fin i → Label}
    {hl : S.IsLabelling l} (hσK : σ K = ⟨i, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩)
    (hA : StepsAdm S 𝔞.I 𝔞.m) (hbal : IsBalanced sB DB fX DX (𝔞.transform S).I) {b : ℕ}
    (hbS : (⨆ w : X, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) w) = b)
    (hLS : ReLInv b (⟨i, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩ : GSSigma sB DB f DW))
    (hab : 𝔞.m ≤ b) (IH : ∀ m < b, ExClaim k n M' m) : ExGoal k n M' sB DB f DW 𝔞 := by
  have hb1 : 1 ≤ b := ha.trans hab
  letI : GrpObj (GSTor k i).X := torusGrp k i
  haveI : Smooth (GSTor k i).X.hom := smooth_torusMon k i
  letI := act
  have hJst := comap_smul_cleanPart_eq_comap_snd (gs_isLogSmoothOver S) (GSTor k i).X
    (gs_isLogAction S) hbal (gs_stable S hA)
  have hJmax : MMP.MarkedIdeal.HasMaximalLogOrder fX DX
      ⟨cleanPart sB fX DX (𝔞.transform S).I, b⟩ := fun w =>
    hbS ▸ le_iSup (fun w => logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) w) w
  have hcu := ex_cure hM' hcur hB hdim S _ b hJmax hb1 hJst
  obtain ⟨B₂, sB₂, D₂, β, hβ, hcure⟩ := hcu
  obtain ⟨W₂, g, f₂, DW₂, hbc⟩ := MonomializationAux.exists_isNormalizedBaseChange hW hβ
  have hcls := hbc.orderReductionClass (n := n) (maxOrder := false) (𝔞 := 𝔞) hβ hW hdim ha
    (fun h => absurd h Bool.false_ne_true)
  obtain ⟨hB₂, hW₂, hdim₂, -, -⟩ := hcls
  have hg : IsTestMorphism sB DB f DW sB₂ D₂ f₂ DW₂ g := .of_isNormalizedBaseChange hβ hbc
  have hclean₂ := hg.isLogClean_comap hW hclean
  haveI : CompactSpace W₂ := ex_compactSpace hβ hW hbc
  have key := ex_pb_facts (𝔞 := 𝔞) hn hM' hB hW hdim ha hclean hS hσK hA hbal hbS hLS hβ hbc
    hW₂ hdim₂ hclean₂
  obtain ⟨K₂, σ₂, X'', gX, fX'', DX'', act'', S'', hl'', key⟩ := key
  obtain ⟨hS₂, hσ₂, hb₂, hL₂, hA₂, hbal₂, hA₂', hbal₂', hcl, hnum, hbcX, hγ⟩ := key
  letI := act''
  have hst₂ := comap_smul_cleanPart_eq_comap_snd (gs_isLogSmoothOver S'') (GSTor k i).X
    (gs_isLogAction S'') hbal₂' (gs_stable S'' hA₂')
  rw [hcl] at hst₂
  have hmax₂ : MMP.MarkedIdeal.HasMaximalLogOrder fX'' DX''
      ⟨(cleanPart sB fX DX (𝔞.transform S).I).comap gX, b⟩ := fun y => by
    have hy := le_iSup (fun y => logOrder fX'' DX''
      (cleanPart sB₂ fX'' DX'' (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ S'').I) y) y
    rw [hnum, hcl] at hy
    exact hy
  have hev := hcure S'' hdim₂ hbcX hγ hmax₂ hst₂
  rw [← hcl] at hev
  have hev₂ := ex_tr (fun x : GSSigma sB₂ D₂ f₂ DW₂ => @equivariantValue k _ n true M' B₂ x.2.1
    sB₂ D₂ x.2.2.1 x.2.2.2.1 (GSTor k x.1).X _ x.2.2.2.2.1
    ⟨cleanPart sB₂ x.2.2.1 x.2.2.2.1
      (MMP.MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ x.2.2.2.2.2.2.1.1).I, b⟩ ≠ none)
    hσ₂.symm hev
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp hev₂
  have hblk := re_block (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) hM' ha (σ₂ K₂) hA₂ hbal₂ hab hL₂ τ hτ
  obtain ⟨σ1, ⟨φ, hφ⟩, hL1⟩ := hblk
  obtain ⟨σ', e0, eK, eK1⟩ : ∃ σ' : ℕ → GSSigma sB₂ D₂ f₂ DW₂,
      σ' 0 = σ₂ 0 ∧ (∀ i ≤ K₂, σ' i = σ₂ i) ∧ σ' (K₂ + 1) = σ1 :=
    ⟨Function.update σ₂ (K₂ + 1) σ1, Function.update_of_ne (by omega) _ _,
      fun i hi => Function.update_of_ne (by omega) _ _, Function.update_self _ _ _⟩
  have hS' : RStage n M' hW₂ ⟨𝔞.I.comap g, 𝔞.m⟩ (K₂ + 1) σ' :=
    re_stage_succ hS₂ e0 eK eK1 hbal₂ hb₂ hab hτ hφ
  obtain ⟨hS'0, hS'0', hst'⟩ := id hS'
  have hbK' : reNum ⟨𝔞.I.comap g, 𝔞.m⟩ (σ' K₂) = b := by rw [eK K₂ le_rfl]; exact hb₂
  have hnd := nd_key (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) hM' hW₂ ha hclean₂ σ'
    (fun {_ _ _ _ _ _} S₁ l₁ b {_ _ _ _ _ _} τ lτ σ'' =>
      ∃ φ, ReCat S₁ l₁ b τ lτ σ''.2.2.2.2.2.2.1.1 σ''.2.2.2.2.2.2.1.2 φ)
    (fun {_ _ _ _ _ _} S l K d μ σ'' =>
      GSBlow S l K d μ σ''.2.2.2.2.2.2.1.1 σ''.2.2.2.2.2.2.1.2)
    (fun {_ _ _ _ _ _} _ _ _ {_ _ _ _ _ _} _ _ _ h => h)
    (fun {_ _ _ _ _ _} _ _ _ _ _ _ h => h) hS'0 hS'0' K₂
    (fun i hi => ⟨(hst' i hi).1, (hst' i hi).2⟩) b hbK'
  obtain ⟨-, b', hb', hb'le⟩ := hnd
  have hL1' : ReLInv b' σ1 := fun i c hc ν => hL1 i c (by omega) ν
  have hIH := IH b' (by omega) hB₂ hW₂ hdim₂ (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) ha hclean₂ hS' hb'
    (eK1 ▸ hL1')
  obtain ⟨B₃, sB₃, D₃, β', hβ', hall⟩ := hIH
  refine ⟨B₃, sB₃, D₃, β' ≫ β, hβ.comp hβ', fun W₃ g₃ f₃ DW₃ hbc₃ => ?_⟩
  obtain ⟨g', hbc', hg'⟩ := IsNormalizedBaseChange.exists_factor hW hβ hβ' hbc hbc₃
  have h3 := hall W₃ g' f₃ DW₃ hbc'
  rw [← hg', Scheme.IdealSheafData.comap_comp]
  exact h3

/-- **The induction on the number.** On a quasi-compact log smooth `W` over an SNC base with a log
clean ideal, a stage of Step 2 with number `b` (and labels larger than every `(c, ν)`, `c ≤ b`)
gives a base modification after which the general construction is a sequence on every base
change. -/
private theorem ex_claim [IsAlgClosed k] [CharZero k] (hn : 0 ≤ n)
    (hM' : IsLogOrderReductionFunctor k n true M')
    (hcur : IsCurableLogOrderReductionFunctor k n true M') (b : ℕ) : ExClaim k n M' b := by
  induction b using Nat.strong_induction_on with
  | _ b IH =>
  intro B W sB DB f DW _ hB hW hdim 𝔞 ha hclean K σ hS hb hL
  have hgs := ex_gs (𝔞 := 𝔞) hM' hW ha hclean hS
  obtain ⟨hA, hbal⟩ := hgs
  rcases hσK : σ K with ⟨i, X, fX, DX, act, t, ⟨⟨S, l⟩, hl⟩⟩
  have hA' : StepsAdm S 𝔞.I 𝔞.m :=
    ex_tr (fun x => StepsAdm x.2.2.2.2.2.2.1.1 𝔞.I 𝔞.m) hσK hA
  have hbal' : IsBalanced sB DB fX DX (𝔞.transform S).I :=
    ex_tr (fun x => IsBalanced sB DB x.2.2.1 x.2.2.2.1 (𝔞.transform x.2.2.2.2.2.2.1.1).I) hσK hbal
  have hbS : (⨆ w : X, logOrder fX DX (cleanPart sB fX DX (𝔞.transform S).I) w) = b :=
    ex_tr (fun x => reNum 𝔞 x = b) hσK hb
  have hLS : ReLInv b (⟨i, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩ : GSSigma sB DB f DW) :=
    ex_tr (fun x => ReLInv b x) hσK hL
  by_cases hlt : b < 𝔞.m
  · exact ex_case_lt (𝔞 := 𝔞) hn hM' hB hW hdim ha hclean hS hσK hA' hbal' hbS hLS hlt
  · exact ex_case_ge (𝔞 := 𝔞) hn hM' hcur hB hW hdim ha hclean hS hσK hA' hbal' hbS hLS
      (not_lt.mp hlt) IH

end ExClaim

/-- **Existence of order reduction after base modification.** If `n ≥ 0` and `M'` is a curable
order reduction functor on the class `𝒞_n^max` of triples of maximal order, then the general
construction `𝓖(M')`, an order reduction functor on `𝒞_n`, is curable on `𝒞_n`. -/
@[mmp "thm_tzn1_al_existence"]
public theorem IsCurableLogOrderReductionFunctor.generalConstruction {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M')
    (hcur : IsCurableLogOrderReductionFunctor k n true M') :
    IsCurableLogOrderReductionFunctor k n false (MMP.generalConstruction k n M') := by
  intro B W sB DB f DW 𝔞 hC hqp
  obtain ⟨hB, hW, hdim, ha, -⟩ := hC
  haveI : QuasiCompact (f ≫ sB) := hqp.1.2
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  obtain ⟨B₁, sB₁, D₁, β₁, hβ₁, hclean₁⟩ := exists_isBaseModification_isLogClean hB hW 𝔞.I
  obtain ⟨W₁, g₁, f₁, DW₁, hbc₁⟩ := MonomializationAux.exists_isNormalizedBaseChange hW hβ₁
  have hcls := hbc₁.orderReductionClass (n := n) (maxOrder := false) (𝔞 := 𝔞) hβ₁ hW hdim ha
    (fun h => absurd h Bool.false_ne_true)
  obtain ⟨hB₁, hW₁, hdim₁, -, -⟩ := hcls
  haveI : CompactSpace W₁ := ex_compactSpace hβ₁ hW hbc₁
  have hcl₁ := hclean₁ W₁ g₁ f₁ DW₁ hbc₁
  have h0 := re_stage0 (sB := sB₁) (DB := D₁) hW₁ (𝔞 := ⟨𝔞.I.comap g₁, 𝔞.m⟩) ha
  obtain ⟨σ0, h0, h0', hL0⟩ := h0
  have hS0 : RStage n M' hW₁ ⟨𝔞.I.comap g₁, 𝔞.m⟩ 0 (fun _ => σ0) :=
    ⟨h0, h0', fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hfin := ex_reNum_ne_top (𝔞 := ⟨𝔞.I.comap g₁, 𝔞.m⟩) hM' hB₁ hW₁ ha hcl₁ hS0
  obtain ⟨b₀, hb₀⟩ := ENat.ne_top_iff_exists.mp hfin
  have hcl := ex_claim hn hM' hcur b₀ hB₁ hW₁ hdim₁ (𝔞 := ⟨𝔞.I.comap g₁, 𝔞.m⟩) ha hcl₁ hS0
    hb₀.symm (fun i c _ ν => hL0 i c ν)
  obtain ⟨B₂, sB₂, D₂, β', hβ', hall⟩ := hcl
  refine ⟨B₂, sB₂, D₂, β' ≫ β₁, hβ₁.comp hβ', fun W'' g f'' DW'' hbc => ⟨?_, ?_⟩⟩
  · exact hbc.orderReductionClass (n := n) (maxOrder := false) (𝔞 := 𝔞) (hβ₁.comp hβ') hW hdim
      ha (fun h => absurd h Bool.false_ne_true)
  · obtain ⟨g', hbc', hg'⟩ := IsNormalizedBaseChange.exists_factor hW hβ₁ hβ' hbc₁ hbc
    have h3 := hall W'' g' f'' DW'' hbc'
    rw [← hg', Scheme.IdealSheafData.comap_comp]
    exact h3

end MMP

end
