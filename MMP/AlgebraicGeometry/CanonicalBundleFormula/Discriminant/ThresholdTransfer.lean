module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.SmoothBaseChangeResolution
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Locality
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.CrepantInvariance
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverShrink
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.WitnessShrink
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationGenericallyFinite
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.FiniteBaseChangeSubLc
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.CrepantInvariance
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriModelExists
import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep

/-!
# The threshold sets of the induced fibration and of the smooth base change agree

Let `f : X ⟶ Y` be a dominant morphism from a normal variety over a field `k` of characteristic
zero, `Ω ≠ 0` a rational top form on `X` and `B` an `ℝ`-divisor on `X`. Let `μ : X̃ ⟶ X` be a
birational morphism from a smooth variety with `p = μ ≫ f` a contraction, `T° ⊆ Y_sm` an open
over which `p` is smooth, and `B̃` the crepant pull-back, `div(μ^*Ω) + B̃ = μ^*(div Ω + B)`. Let
`α : Y' ⟶ Y` be a proper, dominant, generically finite morphism of `k`-varieties from a normal
variety, `U' ⊆ α⁻¹(T°) ∩ Y'_sm` a nonempty open, `W'' = X̃ ×_Y U'` with projections
`pr : W'' ⟶ X̃` and `g'' : W'' ⟶ U'`, and `B''` the crepant pull-back
`div(pr^*μ^*Ω) + B'' = pr^*(div(μ^*Ω) + B̃)`. Let `f' : (X', B') → Y'`, with `ν_X : X' ⟶ X`, be the
fibration induced by `α`, so that `div(ν_X^*Ω) + B' = ν_X^*(div Ω + B)`.

For every prime divisor `P` of `U'`, with closure `P'` in `Y'`, the set `S_{P'}(f', B')` of reals
`t` defining the threshold `Flips.lcThresholdOver` of `(X', B')` over `P'` (with
`K_{X'} = div(ν_X^*Ω)`) equals the set `S_P(g'', B'')` defining the threshold of `(W'', B'')` over
`P = P' ∩ U'` (with `K_{W''} = div(pr^*μ^*Ω)`).

## Main results

* `Flips.IsInducedFibration.lcThresholdSet_eq_pullbackSnd`: `S_{P'}(f', B') = S_P(g'', B'')`.

## Implementation notes

* `W''` is `pullback (μ ≫ f) (U'.ι ≫ α)`, with `pr = pullback.fst` and `g'' = pullback.snd`, and
  `k`-structure `pr ≫ μ ≫ s_X`. The instances on `W''` needed to speak of its divisors and
  threshold sets (integrality, local Noetherianity, normality, quasi-compactness, finite type over
  `k`) and the dominance of `pr` are hypotheses; they hold by
  `Flips.IsContraction.exists_isSmoothScheme_pullback_isRCartierPullback`.
* The prime divisor `P'` of `Y'` with `η_{P'} ∈ U'` is given through its trace `P` on `U'`, as
  `P' = OpenWeilRestriction.primeDivisorMap U'.ι P`; every such `P'` arises from exactly one `P`.
* The boundaries `B̃` and `B''` are `ℝ`-divisors characterised by the `ℝ`-Cartier pull-back
  relations (`Flips.IsRCartierPullback`), matching the relation for `B'` in
  `Flips.IsInducedFibration`. The klt-trivial structure of `f` plays no role: only the
  normal-variety structure of `X`, the form `Ω` and these crepant relations are used.
* Both sets are stated explicitly, as the sets of reals whose supremum defines
  `Flips.lcThresholdOver`. [Ambro2004] and [FujinoMori2000] work over `ℂ`; here `k` is any field
  of characteristic zero.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori TensorProduct

section Aux

/-- The data of a witness `U` for `t` in the set `S_P(F, K, B)` defining the log canonical
threshold over `P`. -/
private def thrWit {k : Type u} [Field k] {A Y : Scheme.{u}} (s : A ⟶ Spec (.of k))
    [IsIntegral A] [IsLocallyNoetherian A] [IsNormal A] [CompactSpace A] [LocallyOfFiniteType s]
    [IsLocallyNoetherian Y] [IsNormal Y] (F : A ⟶ Y) (n : ℕ) (K : Divisor A) (B : RDivisor A)
    (P : Mori.PrimeDivisor Y) (U : Y.Opens) (t : ℝ) : Prop :=
  ∃ (_ : P.genericPoint ∈ U) (_ : Nonempty (F ⁻¹ᵁ U))
    (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
    (hB : ∀ Z : irreducibleComponents (F ⁻¹ᵁ U),
      (F ∣_ U) (componentGenericPoint (F ⁻¹ᵁ U) Z) ∉
        DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
    (P₁ : Divisor (F ⁻¹ᵁ U)),
      Divisor.IsPullback (F ∣_ U) (DivisorWithCoeffs.restrictOpen U
        (Finsupp.single P 1 : Divisor Y)) hB P₁ ∧
        IsSubLcOver s F U n K (B.restrictOpen (F ⁻¹ᵁ U) + t • Divisor.toRDivisor P₁)

/-- The set `S_P(F, K, B)` of reals `t` defining the threshold over `P`. -/
private def thrSet {k : Type u} [Field k] {A Y : Scheme.{u}} (s : A ⟶ Spec (.of k))
    [IsIntegral A] [IsLocallyNoetherian A] [IsNormal A] [CompactSpace A] [LocallyOfFiniteType s]
    [IsLocallyNoetherian Y] [IsNormal Y] (F : A ⟶ Y) (n : ℕ) (K : Divisor A) (B : RDivisor A)
    (P : Mori.PrimeDivisor Y) : Set ℝ :=
  {t | ∃ U : Y.Opens, thrWit s F n K B P U t}

/-- `ι ∣_ U` is an isomorphism when `U` lies in the image of the open immersion `ι`. -/
private theorem isIso_ι_restrict {Y' : Scheme.{u}} (U' U : Y'.Opens) (hU : U ≤ U') :
    IsIso (U'.ι ∣_ U) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨fun x => ?_⟩⟩
  have hx : x.1 ∈ Set.range U'.ι := by
    rw [Scheme.Opens.range_ι]; exact hU x.2
  obtain ⟨y, hy⟩ := hx
  refine ⟨⟨y, show U'.ι y ∈ U by rw [hy]; exact x.2⟩, ?_⟩
  apply Subtype.ext
  exact (morphismRestrict_base_coe U'.ι U _).trans hy

/-- Opens of a Noetherian compact scheme are compact. -/
private theorem compactSpace_opens_aux {Z : Scheme.{u}} [IsLocallyNoetherian Z] [CompactSpace Z]
    (V : Z.Opens) : CompactSpace V := by
  haveI : IsNoetherian Z := {}
  exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

/-- The prime divisor map of an identity is the identity. -/
private theorem pdm_id {Z : Scheme.{u}} (E : Mori.PrimeDivisor Z) :
    OpenWeilRestriction.primeDivisorMap (𝟙 Z) E = E := by
  refine PrimeDivisor.genericPoint_injective ?_
  rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
  rfl

/-- The restriction of `P|_{U'}` to `ι⁻¹ U` is the pull-back of the restriction of `ι_* P` to `U`
along `ι ∣_ U`. -/
private theorem restrictOpen_single_eq_comapDomain {Y' : Scheme.{u}} (U' U : Y'.Opens)
    (P : Mori.PrimeDivisor U'.toScheme) :
    DivisorWithCoeffs.restrictOpen (U'.ι ⁻¹ᵁ U) (Finsupp.single P 1 : Divisor U'.toScheme) =
      (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (U'.ι ∣_ U))
        (DivisorWithCoeffs.restrictOpen U
          (Finsupp.single (OpenWeilRestriction.primeDivisorMap U'.ι P) 1 : Divisor Y'))
        (OpenWeilRestriction.primeDivisorMap_injective (U'.ι ∣_ U)).injOn : Divisor _) := by
  refine Finsupp.ext fun E => ?_
  change (Finsupp.single P 1 : Divisor U'.toScheme)
      (OpenWeilRestriction.primeDivisorMap (U'.ι ⁻¹ᵁ U).ι E) =
    (Finsupp.single (OpenWeilRestriction.primeDivisorMap U'.ι P) 1 : Divisor Y')
      (OpenWeilRestriction.primeDivisorMap U.ι
        (OpenWeilRestriction.primeDivisorMap (U'.ι ∣_ U) E))
  rw [← pdm_comp, pdm_congr (morphismRestrict_ι U'.ι U) E, pdm_comp]
  classical
  simp only [Finsupp.single_apply,
    (OpenWeilRestriction.primeDivisorMap_injective U'.ι).eq_iff]

/-- If `C₀ = q^*C` then `P₁ = (φ ≫ q)^*C` iff `P₁ = φ^*C₀`. -/
private theorem isPullback_comp_iff_of_isPullback {A Z₀ Z : Scheme.{u}} [IsIntegral A]
    [IsIntegral Z₀] [IsLocallyNoetherian A]
    [IsNormal A] [CompactSpace A] [IsLocallyNoetherian Z₀] [IsNormal Z₀] [IsLocallyNoetherian Z]
    [IsNormal Z] (φ : A ⟶ Z₀) [IsDominant φ] (q : Z₀ ⟶ Z) {C : Divisor Z} (hC : C.IsCartier)
    {C₀ : Divisor Z₀}
    {hq : ∀ W : irreducibleComponents Z₀, q (componentGenericPoint Z₀ W) ∉ C.supp}
    (hpq : C.IsPullback q hq C₀)
    {hB : ∀ W : irreducibleComponents A, (φ ≫ q) (componentGenericPoint A W) ∉ C.supp}
    {hB₀ : ∀ W : irreducibleComponents A, φ (componentGenericPoint A W) ∉ C₀.supp}
    (P₁ : Divisor A) :
    C.IsPullback (φ ≫ q) hB P₁ ↔ C₀.IsPullback φ hB₀ P₁ := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant φ (hpq.isCartier hC)
    have h2 := Divisor.IsPullback.comp hC hpq hQ hB
    obtain rfl := Divisor.IsPullback.eq hC h h2
    exact hQ
  · intro h
    exact Divisor.IsPullback.comp hC hpq h hB

/-- Cartier-ness is invariant under pull-back along an isomorphism. -/
private theorem isCartier_comapDomain_iff {Z₀ Z : Scheme.{u}} [IsIntegral Z₀] [IsIntegral Z]
    [IsLocallyNoetherian Z₀] [IsNormal Z₀] [IsLocallyNoetherian Z] [IsNormal Z] (q : Z₀ ⟶ Z)
    [IsIso q] {C : Divisor Z} :
    Divisor.IsCartier (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap q) C
      (OpenWeilRestriction.primeDivisorMap_injective q).injOn : Divisor Z₀) ↔ C.IsCartier := by
  constructor
  · intro h
    haveI : IsOpenImmersion (inv q) := inferInstance
    haveI : IsDominant (inv q) := inferInstance
    have h2 := isCartier_comapDomain (inv q) h
    convert h2 using 1
    refine Finsupp.ext fun E => ?_
    change C E = C (OpenWeilRestriction.primeDivisorMap q
      (OpenWeilRestriction.primeDivisorMap (inv q) E))
    rw [← pdm_comp, pdm_congr (IsIso.inv_hom_id q) E, pdm_id]
  · intro h
    haveI : IsDominant q := inferInstance
    exact isCartier_comapDomain q h

variable {k : Type u} [Field k] {A Y' : Scheme.{u}} (s : A ⟶ Spec (.of k)) [IsIntegral A]
  [IsLocallyNoetherian A] [IsNormal A] [CompactSpace A] [LocallyOfFiniteType s] [IsIntegral Y']
  [IsLocallyNoetherian Y'] [IsNormal Y'] (U' : Y'.Opens) [Nonempty U'] [CompactSpace U']
  (h : A ⟶ U'.toScheme) [IsDominant h] (n : ℕ) (K : Divisor A) (B : RDivisor A)
  (P : Mori.PrimeDivisor U'.toScheme)

/-- The witnesses over an open `U ≤ U'` of `Y'` for `ι_* P` and `h ≫ ι`, and over `ι⁻¹U` for `P`
and `h`, correspond. -/
private theorem thrWit_iff (U : Y'.Opens) (hU : U ≤ U') (t : ℝ) :
    thrWit s (h ≫ U'.ι) n K B (OpenWeilRestriction.primeDivisorMap U'.ι P) U t ↔
      thrWit s h n K B P (U'.ι ⁻¹ᵁ U) t := by
  classical
  haveI hι : IsDominant U'.ι :=
    Opens.isDominant_ι (U'.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  haveI : IsDominant (h ≫ U'.ι) := inferInstance
  unfold thrWit
  have hgp : (OpenWeilRestriction.primeDivisorMap U'.ι P).genericPoint = U'.ι P.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap U'.ι P
  by_cases hη : P.genericPoint ∈ U'.ι ⁻¹ᵁ U
  swap
  · constructor
    · rintro ⟨h1, -⟩
      have h1' : U'.ι P.genericPoint ∈ U := by rw [← hgp]; exact h1
      exact absurd h1' hη
    · rintro ⟨h1, -⟩
      exact absurd h1 hη
  have hηU : (OpenWeilRestriction.primeDivisorMap U'.ι P).genericPoint ∈ U := by
    rw [hgp]; exact hη
  haveI : Nonempty U := ⟨⟨_, hηU⟩⟩
  haveI : Nonempty (U'.ι ⁻¹ᵁ U) := ⟨⟨P.genericPoint, hη⟩⟩
  haveI hq : IsIso (U'.ι ∣_ U) := isIso_ι_restrict U' U hU
  haveI : IsDominant (U'.ι ∣_ U) := inferInstance
  haveI : CompactSpace (U'.ι ⁻¹ᵁ U) := compactSpace_opens_aux _
  have hCeq := restrictOpen_single_eq_comapDomain U' U P
  have hCart : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen (U'.ι ⁻¹ᵁ U)
      (Finsupp.single P 1 : Divisor U'.toScheme)) ↔
      Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U
        (Finsupp.single (OpenWeilRestriction.primeDivisorMap U'.ι P) 1 : Divisor Y')) := by
    rw [hCeq]; exact isCartier_comapDomain_iff (U'.ι ∣_ U)
  have e : (h ≫ U'.ι) ∣_ U = (h ∣_ U'.ι ⁻¹ᵁ U) ≫ (U'.ι ∣_ U) := morphismRestrict_comp h U'.ι U
  constructor
  · rintro ⟨-, hne, hC, hB, P₁, hpb, hs⟩
    have hC₀ := hCart.mpr hC
    have hpq : Divisor.IsPullback (U'.ι ∣_ U) (DivisorWithCoeffs.restrictOpen U
        (Finsupp.single (OpenWeilRestriction.primeDivisorMap U'.ι P) 1 : Divisor Y'))
        (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp _ _)
        (DivisorWithCoeffs.restrictOpen (U'.ι ⁻¹ᵁ U) (Finsupp.single P 1 : Divisor U'.toScheme)) := by
      rw [hCeq]; exact isPullback_comapDomain _ hC
    haveI : Nonempty (h ⁻¹ᵁ (U'.ι ⁻¹ᵁ U)) := hne
    haveI : IsDominant (h ∣_ U'.ι ⁻¹ᵁ U) := isDominant_morphismRestrict h _
    haveI : CompactSpace (h ⁻¹ᵁ (U'.ι ⁻¹ᵁ U)) := compactSpace_opens_aux _
    haveI hdc : IsDominant ((h ∣_ U'.ι ⁻¹ᵁ U) ≫ (U'.ι ∣_ U)) := inferInstance
    refine ⟨hη, hne, hC₀, fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z,
      P₁, ?_, hs⟩
    have hpb' := Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom e
      (hB' := fun W => map_componentGenericPoint_notMem_supp_of_isDominant
        ((h ∣_ U'.ι ⁻¹ᵁ U) ≫ (U'.ι ∣_ U)) _ W) hpb
    exact (isPullback_comp_iff_of_isPullback (h ∣_ U'.ι ⁻¹ᵁ U) (U'.ι ∣_ U) hC hpq P₁).mp hpb'
  · rintro ⟨-, hne, hC₀, hB, P₁, hpb, hs⟩
    have hC := hCart.mp hC₀
    have hpq : Divisor.IsPullback (U'.ι ∣_ U) (DivisorWithCoeffs.restrictOpen U
        (Finsupp.single (OpenWeilRestriction.primeDivisorMap U'.ι P) 1 : Divisor Y'))
        (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp _ _)
        (DivisorWithCoeffs.restrictOpen (U'.ι ⁻¹ᵁ U) (Finsupp.single P 1 : Divisor U'.toScheme)) := by
      rw [hCeq]; exact isPullback_comapDomain _ hC
    haveI : CompactSpace (h ⁻¹ᵁ (U'.ι ⁻¹ᵁ U)) := compactSpace_opens_aux _
    haveI : Nonempty ((h ≫ U'.ι) ⁻¹ᵁ U) := hne
    haveI : IsDominant ((h ≫ U'.ι) ∣_ U) := isDominant_morphismRestrict (h ≫ U'.ι) _
    haveI : Nonempty (h ⁻¹ᵁ (U'.ι ⁻¹ᵁ U)) := hne
    haveI : IsDominant (h ∣_ U'.ι ⁻¹ᵁ U) := isDominant_morphismRestrict h _
    refine ⟨hηU, hne, hC, fun Z => map_componentGenericPoint_notMem_supp_of_isDominant _ _ Z,
      P₁, ?_, hs⟩
    have hpb' := (isPullback_comp_iff_of_isPullback (h ∣_ U'.ι ⁻¹ᵁ U) (U'.ι ∣_ U) hC hpq
      (hB := fun W => map_componentGenericPoint_notMem_supp_of_isDominant _ _ W) P₁).mpr hpb
    exact Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom e.symm
      (hB' := fun W => map_componentGenericPoint_notMem_supp_of_isDominant
        ((h ≫ U'.ι) ∣_ U) _ W) hpb'

/-- **The threshold set over a prime divisor of an open `U' ⊆ Y'` is the same computed over `Y'`
or over `U'`.** -/
private theorem thrSet_openBase [PerfectField k] :
    thrSet s (h ≫ U'.ι) n K B (OpenWeilRestriction.primeDivisorMap U'.ι P) =
      thrSet s h n K B P := by
  classical
  haveI hι : IsDominant U'.ι :=
    Opens.isDominant_ι (U'.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  haveI : IsDominant (h ≫ U'.ι) := inferInstance
  have hgp : (OpenWeilRestriction.primeDivisorMap U'.ι P).genericPoint = U'.ι P.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap U'.ι P
  ext t
  simp only [thrSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨U, hη0, hne, hC, hB, P₁, hpb, hs⟩
    have hmem : U'.ι P.genericPoint ∈ U' := by
      have : U'.ι P.genericPoint ∈ Set.range U'.ι := ⟨_, rfl⟩
      rwa [Scheme.Opens.range_ι] at this
    have hη : (OpenWeilRestriction.primeDivisorMap U'.ι P).genericPoint ∈ U ⊓ U' := by
      rw [hgp]; exact ⟨by rw [← hgp]; exact hη0, hmem⟩
    obtain ⟨hne', hC', hB', P₂, hpb', hs'⟩ := IsSubLcOver.exists_isPullback_of_le s (h ≫ U'.ι) n
      K B (OpenWeilRestriction.primeDivisorMap U'.ι P) t (inf_le_left : U ⊓ U' ≤ U) hη hC hB P₁
      hpb hs
    exact ⟨U'.ι ⁻¹ᵁ (U ⊓ U'),
      (thrWit_iff s U' h n K B P (U ⊓ U') inf_le_right t).mp ⟨hη, hne', hC', hB', P₂, hpb', hs'⟩⟩
  · rintro ⟨U₀, hU₀⟩
    have hle : U'.ι ''ᵁ U₀ ≤ U' := by
      rintro _ ⟨y, -, rfl⟩
      exact y.2
    have heq : U'.ι ⁻¹ᵁ (U'.ι ''ᵁ U₀) = U₀ := Scheme.Hom.preimage_image_eq _ _
    refine ⟨U'.ι ''ᵁ U₀, (thrWit_iff s U' h n K B P (U'.ι ''ᵁ U₀) hle t).mpr ?_⟩
    rw [heq]; exact hU₀

/-- The threshold set only depends on the structure morphism, the morphism to the base and the
canonical divisor. -/
private theorem thrSet_congr {A Y : Scheme.{u}} [IsIntegral A] [IsLocallyNoetherian A]
    [IsNormal A] [CompactSpace A] [IsLocallyNoetherian Y] [IsNormal Y] {s s' : A ⟶ Spec (.of k)}
    [LocallyOfFiniteType s] [LocallyOfFiniteType s'] (hs : s = s') {F F' : A ⟶ Y} (hF : F = F')
    (n : ℕ) {K K' : Divisor A} (hK : K = K') (B : RDivisor A) (P : Mori.PrimeDivisor Y) :
    thrSet s F n K B P = thrSet s' F' n K' B P := by
  subst hs hF hK
  rfl

section Facts

open TensorProduct

/-- The source map of an induced fibration is proper, `f'` is dominant, and
`a ⊗ c ↦ ν_X^* a · f'^* c` is an isomorphism `k(X) ⊗_{k(Y)} k(Y') ≃ k(X')`; this does not use
that `f` is a contraction. -/
private theorem IsInducedFibration.facts {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y Y' : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [IsIntegral Y']
    [IsLocallyNoetherian Y'] [IsNormal Y'] {f : X ⟶ Y} {α : Y' ⟶ Y} [IsDominant f] [IsProper α]
    [IsDominant α] [PerfectField Y.functionField]
    {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X} {φ : (RationalFunctions X)ˣ}
    {D : QDivisor Y} {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)]
    {f' : X' ⟶ Y'} {B' : RDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor Y'}
    (h : IsInducedFibration sX f α n Ω B φ D νX f' B' φ' D')
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField) :
    IsProper νX ∧ ∃ _ : IsDominant f',
      letI := functionFieldMapAlgebra f
      letI := functionFieldMapAlgebra α
      ∃ e : X.functionField ⊗[Y.functionField] Y'.functionField ≃+* X'.functionField,
        ∀ (a : X.functionField) (c : Y'.functionField),
          e (a ⊗ₜ c) = functionFieldMap νX a * functionFieldMap f' c := by
  classical
  have hprop : IsProper νX := by
    unfold IsInducedFibration at h
    obtain ⟨hZ, e, hν, -⟩ := h
    haveI := hZ
    subst hν
    exact isProper_comp_aux (sX := sX) e
  refine ⟨hprop, ?_⟩
  unfold IsInducedFibration at h
  obtain ⟨hZ, e, hν, hf', -⟩ := h
  haveI := hZ
  refine main_aux hα _ e hν hf' ?_
  intro t ht
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  refine subset_closure ?_
  rw [Scheme.Pullback.range_map]
  exact ⟨⟨pullback.fst f α t, by simp⟩, ⟨IsLocalRing.closedPoint _,
    Scheme.fromSpecStalk_closedPoint.trans ht.symm⟩⟩

end Facts

end Aux

section Lift

/-- Two points of `X ×_S Z` over the same points of `X` and `Z` coincide when the tensor product
of the residue fields is a field. -/
private theorem eq_of_fst_snd_of_isField {X Z S : Scheme.{u}} (f : X ⟶ S) (g : Z ⟶ S)
    {w w' : ↥(pullback f g)} (hfield : IsField (Scheme.Pullback.Triplet.ofPoint w).tensor)
    (h₁ : pullback.fst f g w' = pullback.fst f g w)
    (h₂ : pullback.snd f g w' = pullback.snd f g w) : w' = w := by
  have : Subsingleton ↥(Spec (Scheme.Pullback.carrierEquiv w).fst.tensor) := by
    letI := hfield.toField
    exact inferInstanceAs (Subsingleton (PrimeSpectrum (Scheme.Pullback.Triplet.ofPoint w).tensor))
  refine Scheme.Pullback.carrierEquiv.injective
    (Scheme.Pullback.carrierEquiv_eq_iff.mpr ?_)
  exact ⟨Scheme.Pullback.Triplet.ext h₁ h₂, Subsingleton.elim _ _⟩

/-- A point of an integral scheme whose stalk surjects onto the function field is the generic
point. -/
private theorem eq_genericPoint_of_surjective_algebraMap {V : Scheme.{u}} [IsIntegral V] (x : V)
    (h : Function.Surjective (algebraMap (V.presheaf.stalk x) V.functionField)) :
    x = genericPoint V := by
  have hinj : Function.Injective (algebraMap (V.presheaf.stalk x) V.functionField) :=
    IsFractionRing.injective _ _
  let e : V.presheaf.stalk x ≃+* V.functionField := RingEquiv.ofBijective _ ⟨hinj, h⟩
  have hR : IsField (V.presheaf.stalk x) := MulEquiv.isField (Field.toIsField _) e.toMulEquiv
  letI := hR.toField
  have hmem : genericPoint V ∈ Set.range (V.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]; exact genericPoint_specializes x
  obtain ⟨q, hq⟩ := hmem
  have hs : Subsingleton (PrimeSpectrum (V.presheaf.stalk x)) := inferInstance
  have : q = IsLocalRing.closedPoint (V.presheaf.stalk x) := hs.elim _ _
  rw [this, Scheme.fromSpecStalk_closedPoint] at hq
  exact hq

private theorem range_functionFieldMap_le_range_algebraMap {V T : Scheme.{u}} [IsIntegral V]
    [IsIntegral T] (h : V ⟶ T) [IsDominant h] (y : V) (e : h y = genericPoint T)
    (a : T.functionField) :
    functionFieldMap h a ∈ (algebraMap (V.presheaf.stalk y) V.functionField).range := by
  haveI : IsReduced T := inferInstance
  have hf : IsField (T.presheaf.stalk (h y)) :=
    isField_stalk_of_closure_mem_irreducibleComponents T _
      (by rw [e, (genericPoint_spec T).def, irreducibleComponents_eq_singleton]; rfl)
  have hs : Function.Surjective (algebraMap (T.presheaf.stalk (h y)) T.functionField) :=
    IsFractionRing.surjective_iff_isField.mpr hf
  obtain ⟨a₀, rfl⟩ := hs a
  rw [functionFieldMap_algebraMap_stalk h y a₀]
  exact ⟨_, rfl⟩

/-- A point of `X'` over the generic points of `X` and `Y'` is generic as soon as the images of
`k(X)` and `k(Y')` generate `k(X')`. -/
private theorem eq_genericPoint_of_span {X X' Y' : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    [IsIntegral Y'] (νX : X' ⟶ X) [IsDominant νX] (f' : X' ⟶ Y') [IsDominant f']
    (hspan : ∀ S : Subring X'.functionField, (∀ a, functionFieldMap νX a ∈ S) →
      (∀ c, functionFieldMap f' c ∈ S) → S = ⊤)
    (x' : X') (h1 : νX x' = genericPoint X) (h2 : f' x' = genericPoint Y') :
    x' = genericPoint X' := by
  refine eq_genericPoint_of_surjective_algebraMap x' ?_
  have := hspan (algebraMap (X'.presheaf.stalk x') X'.functionField).range
    (range_functionFieldMap_le_range_algebraMap νX x' h1)
    (range_functionFieldMap_le_range_algebraMap f' x' h2)
  intro y
  have hy : y ∈ (algebraMap (X'.presheaf.stalk x') X'.functionField).range := by
    rw [this]; trivial
  exact hy

private theorem isField_tensor_ofPoint {X Y Y' : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral Y'] {f : X ⟶ Y} {α : Y' ⟶ Y} [IsDominant f] [IsDominant α]
    (hfield : letI := functionFieldMapAlgebra f
      letI := functionFieldMapAlgebra α
      IsField (X.functionField ⊗[Y.functionField] Y'.functionField))
    (q : ↥(pullback f α)) (h1 : pullback.fst f α q = genericPoint X)
    (h2 : pullback.snd f α q = genericPoint Y') :
    IsField (Scheme.Pullback.Triplet.ofPoint q).tensor := by
  letI := functionFieldMapAlgebra f
  letI := functionFieldMapAlgebra α
  let T := Scheme.Pullback.Triplet.ofPoint q
  have hx : T.x = genericPoint X := h1
  have hy : T.y = genericPoint Y' := h2
  have hs : T.s = genericPoint Y := by
    show f (pullback.fst f α q) = _
    rw [h1]; exact apply_genericPoint_eq_genericPoint f
  obtain ⟨θ, -, -⟩ : ∃ θ : X.functionField ⊗[Y.functionField] Y'.functionField ≃+* T.tensor,
      (∀ a : X.functionField, θ (a ⊗ₜ 1) = T.tensorInl ((genIso X T.x hx).hom a)) ∧
      (∀ c : Y'.functionField, θ (1 ⊗ₜ c) = T.tensorInr ((genIso Y' T.y hy).hom c)) :=
    exists_tensor_equiv_pushout (F := Y.functionField)
    (E := X.functionField) (E' := Y'.functionField)
    ((Scheme.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)
    ((Scheme.residueFieldCongr T.hy).inv ≫ α.residueFieldMap T.y) (genIso Y T.s hs)
    (genIso X T.x hx) (genIso Y' T.y hy) (genIso_square f T.x hx T.s hs T.hx)
    (genIso_square α T.y hy T.s hs T.hy)
  exact MulEquiv.isField hfield θ.symm.toMulEquiv

/-- **Universal property of the induced fibration.** A normal integral scheme `W` with
dominant morphisms to `X` and `Y'` agreeing over `Y` lifts to a dominant morphism to `X'`. -/
private theorem lift_aux {X Y Y' X' W : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [IsIntegral Y'] [IsIntegral X'] [IsIntegral W] [IsNormal W] {f : X ⟶ Y} {α : Y' ⟶ Y}
    [IsDominant f] [IsDominant α] [PerfectField Y.functionField]
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField)
    (Z : (pullback f α).IdealSheafData) [IsIntegral Z.subscheme]
    (e : X' ≅ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).normalization)
    {νX : X' ⟶ X} [IsDominant νX] {f' : X' ⟶ Y'}
    (hν : νX = e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫
      Z.subschemeι ≫ pullback.fst f α)
    (hf' : f' = e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization ≫
      Z.subschemeι ≫ pullback.snd f α)
    (hrange : ∀ t : ↥(pullback f α), pullback.snd f α t = genericPoint Y' →
      t ∈ Set.range Z.subschemeι)
    (pr : W ⟶ X) (g : W ⟶ Y') (hcomm : pr ≫ f = g ≫ α) [IsDominant pr] [IsDominant g] :
    ∃ r : W ⟶ X', r ≫ νX = pr ∧ r ≫ f' = g ∧ IsDominant r := by
  classical
  obtain ⟨hdf', ε, hε⟩ := main_aux hα Z e hν hf' hrange
  haveI := hdf'
  haveI : IsIntegral (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).normalization :=
    isIntegral_of_isOpenImmersion e.inv
  let ψ : W ⟶ pullback f α := pullback.lift pr g hcomm
  have hξ1 : pullback.fst f α (ψ (genericPoint W)) = genericPoint X := by
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]; exact apply_genericPoint_eq_genericPoint pr
  have hξ2 : pullback.snd f α (ψ (genericPoint W)) = genericPoint Y' := by
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]; exact apply_genericPoint_eq_genericPoint g
  have hrangeψ : Set.range ψ ⊆ ((Z.support : TopologicalSpace.Closeds _) : Set _) := by
    rintro _ ⟨w, rfl⟩
    have hq : ψ (genericPoint W) ∈ ((Z.support : TopologicalSpace.Closeds _) : Set _) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact hrange _ hξ2
    have h3 : ψ (genericPoint W) ⤳ ψ w := (genericPoint_specializes w).map ψ.continuous
    exact h3.mem_closed Z.support.isClosed hq
  have hfac : ∃ ψ' : W ⟶ Z.subscheme, ψ' ≫ Z.subschemeι = ψ := by
    refine ⟨IsClosedImmersion.lift Z.subschemeι ψ ?_, IsClosedImmersion.lift_fac _ _ _⟩
    rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot ψ,
      ← Scheme.nilradical_eq_bot (X := W), ← Scheme.IdealSheafData.vanishingIdeal_top,
      Scheme.IdealSheafData.map_vanishingIdeal]
    refine Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp ?_
    intro y hy
    refine closure_minimal ?_ Z.support.isClosed hy
    rintro _ ⟨z, -, rfl⟩
    exact hrangeψ ⟨z, rfl⟩
  obtain ⟨ψ', hψ'⟩ := hfac
  letI : Field (Z.subscheme.presheaf.stalk (genericPoint Z.subscheme)) :=
    inferInstanceAs (Field Z.subscheme.functionField)
  have hn := genericPoint_eq_of_isOpenImmersion e.hom
  obtain ⟨hπ, -⟩ := normalization_generic
    (K := Z.subscheme.presheaf.stalk (genericPoint Z.subscheme))
    (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)) (genericPoint Z.subscheme)
    ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩ (e.hom (genericPoint X')) hn
  set π := (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization with hπdef
  have hfield : letI := functionFieldMapAlgebra f
      letI := functionFieldMapAlgebra α
      IsField (X.functionField ⊗[Y.functionField] Y'.functionField) := by
    letI := functionFieldMapAlgebra f
    letI := functionFieldMapAlgebra α
    exact MulEquiv.isField (Field.toIsField _) ε.toMulEquiv
  have hν' : νX = (e.hom ≫ π ≫ Z.subschemeι) ≫ pullback.fst f α := by
    rw [hν]; simp only [Category.assoc]
  have hf'' : f' = (e.hom ≫ π ≫ Z.subschemeι) ≫ pullback.snd f α := by
    rw [hf']; simp only [Category.assoc]
  have hu1 : pullback.fst f α ((e.hom ≫ π ≫ Z.subschemeι) (genericPoint X')) = genericPoint X := by
    rw [← Scheme.Hom.comp_apply, ← hν']; exact apply_genericPoint_eq_genericPoint νX
  have hu2 : pullback.snd f α ((e.hom ≫ π ≫ Z.subschemeι) (genericPoint X')) =
      genericPoint Y' := by
    rw [← Scheme.Hom.comp_apply, ← hf'']; exact apply_genericPoint_eq_genericPoint f'
  have hU : ψ (genericPoint W) = (e.hom ≫ π ≫ Z.subschemeι) (genericPoint X') :=
    eq_of_fst_snd_of_isField f α (isField_tensor_ofPoint hfield _ hu1 hu2)
      (hξ1.trans hu1.symm) (hξ2.trans hu2.symm)
  have hψξ : ψ' (genericPoint W) = genericPoint Z.subscheme := by
    refine Z.subschemeι.isClosedEmbedding.injective ?_
    rw [← Scheme.Hom.comp_apply, hψ', hU]
    simp only [Scheme.Hom.comp_apply]
    rw [hπ]
  obtain ⟨r0, hr0, -⟩ := existsUnique_lift_integralNormalization' Z.subscheme ψ' (fun t ht => by
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at ht; subst ht; exact hψξ)
  have hru : (r0 ≫ e.inv) ≫ (e.hom ≫ π ≫ Z.subschemeι) = ψ := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hr0, hψ']
  have hr1 : (r0 ≫ e.inv) ≫ νX = pr := by
    rw [hν', ← Category.assoc, hru]; exact pullback.lift_fst _ _ _
  have hr2 : (r0 ≫ e.inv) ≫ f' = g := by
    rw [hf'', ← Category.assoc, hru]; exact pullback.lift_snd _ _ _
  refine ⟨r0 ≫ e.inv, hr1, hr2, ?_⟩
  have hspan : ∀ S : Subring X'.functionField, (∀ a, functionFieldMap νX a ∈ S) →
      (∀ c, functionFieldMap f' c ∈ S) → S = ⊤ := by
    intro S h1 h2
    letI := functionFieldMapAlgebra f
    letI := functionFieldMapAlgebra α
    have : ∀ t : X.functionField ⊗[Y.functionField] Y'.functionField, ε t ∈ S := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact S.zero_mem
      | tmul a c => rw [hε]; exact S.mul_mem (h1 a) (h2 c)
      | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
    refine eq_top_iff.mpr fun y _ => ?_
    simpa using this (ε.symm y)
  refine isDominant_of_apply_generic _ ?_
  refine eq_genericPoint_of_span νX f' hspan _ ?_ ?_
  · rw [← Scheme.Hom.comp_apply, hr1]; exact apply_genericPoint_eq_genericPoint pr
  · rw [← Scheme.Hom.comp_apply, hr2]; exact apply_genericPoint_eq_genericPoint g

/-- A normal integral scheme with dominant morphisms to `X` and `Y'` commuting over `Y` lifts to
the source `X'` of the fibration induced by `α`. -/
private theorem IsInducedFibration.exists_lift {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {Y Y' : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y'] {f : X ⟶ Y}
    {α : Y' ⟶ Y} [IsDominant f] [IsDominant α] [PerfectField Y.functionField]
    {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X} {φ : (RationalFunctions X)ˣ}
    {D : QDivisor Y} {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)]
    {f' : X' ⟶ Y'} {B' : RDivisor X'} {φ' : (RationalFunctions X')ˣ} {D' : QDivisor Y'}
    (h : IsInducedFibration sX f α n Ω B φ D νX f' B' φ' D')
    (hα : letI := functionFieldMapAlgebra α
      Module.Finite Y.functionField Y'.functionField)
    {W : Scheme.{u}} [IsIntegral W] [IsNormal W] (pr : W ⟶ X) (g : W ⟶ Y')
    (hcomm : pr ≫ f = g ≫ α) [IsDominant pr] [IsDominant g] :
    ∃ r : W ⟶ X', r ≫ νX = pr ∧ r ≫ f' = g ∧ IsDominant r := by
  classical
  unfold IsInducedFibration at h
  obtain ⟨hZ, e, hν, hf', -⟩ := h
  haveI := hZ
  refine lift_aux hα _ e hν hf' ?_ pr g hcomm
  intro t ht
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  refine subset_closure ?_
  rw [Scheme.Pullback.range_map]
  exact ⟨⟨pullback.fst f α t, by simp⟩, ⟨IsLocalRing.closedPoint _,
    Scheme.fromSpecStalk_closedPoint.trans ht.symm⟩⟩

/-- A dominant proper morphism of integral schemes inducing a bijection of function fields is
birational. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective_aux {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] (g : Y ⟶ Z) [LocallyOfFiniteType g] [IsProper g]
    [IsDominant g] (hbij : Function.Bijective (functionFieldMap g)) :
    MMP.Mori.IsBirationalMorphism g := by
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Z) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : IsIso (g.stalkMap (genericPoint Y)) := by
    haveI : ValuationRing (Z.presheaf.stalk (g (genericPoint Y))) := by
      rw [map_genericPoint_of_isDominant]
      infer_instance
    exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  have hb : IsBirational g := by
    refine isBirational_of_bijOn_of_isIso_stalkMap g ?_ fun x hx => ?_
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      exact Set.bijOn_singleton.mpr (map_genericPoint_of_isDominant g)
    · rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact inferInstance
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

end Lift

/-- **The threshold sets of the induced fibration and of the smooth base change agree.** Let
`f : X ⟶ Y` be a dominant morphism from a normal variety, `μ : X̃ ⟶ X` a birational morphism from
a smooth variety with `p = μ ≫ f` a contraction smooth over an open `T° ⊆ Y_sm`, `B̃` the crepant
pull-back of `B` along `μ`, `α : Y' ⟶ Y` proper, dominant and generically finite, and
`U' ⊆ α⁻¹(T°) ∩ Y'_sm` a nonempty open. Let `W'' = X̃ ×_Y U'`, `B''` the crepant pull-back of `B̃`
along `pr : W'' ⟶ X̃`, and `f' : (X', B') → Y'` with `ν_X` the fibration induced by `α`. For every
prime divisor `P` of `U'`, the set `S_{P'}(f', B')` over its closure `P'` in `Y'`, computed with
`K_{X'} = div(ν_X^*Ω)`, equals the set `S_P(g'', B'')` of `g'' : W'' ⟶ U'`, computed with
`K_{W''} = div(pr^*μ^*Ω)`. -/
@[mmp "lem_cbf_discriminant_bad_locus_threshold_transfer"]
public theorem IsInducedFibration.lcThresholdSet_eq_pullbackSnd {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] {f : X ⟶ Y} [IsDominant f]
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {μ : V ⟶ X} [IsDominant μ] [LocallyOfFiniteType (μ ≫ sX)] (hμ : IsBirationalMorphism μ)
    (hp : IsContraction k sY (μ ≫ sX) (μ ≫ f)) (hsm : IsSmoothScheme (μ ≫ sX))
    {T₀ : Y.Opens} (hT₀ : T₀ ≤ Mori.smoothLocus sY)
    (hpT : ∀ x : V, (μ ≫ f) x ∈ T₀ → x ∈ Mori.smoothLocus (μ ≫ f))
    {n : ℕ} (hn : topologicalKrullDim X = n) {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0)
    {B : RDivisor X} {BV : RDivisor V}
    (hBV : IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + BV))
    {Y' : Scheme.{u}} {sY' : Y' ⟶ Spec (.of k)} [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] (hY' : Mori.IsVariety k sY') {α : Y' ⟶ Y} [IsProper α] [IsDominant α]
    (hαs : α ≫ sY = sY')
    (hα : letI := functionFieldMapAlgebra α; Module.Finite Y.functionField Y'.functionField)
    {U' : Y'.Opens} [Nonempty U'] [CompactSpace U']
    (hU' : U' ≤ α ⁻¹ᵁ T₀ ⊓ Mori.smoothLocus sY')
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {νX : X' ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {f' : X' ⟶ Y'}
    {B' : RDivisor X'} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {φ' : (RationalFunctions X')ˣ} {D' : QDivisor Y'}
    (hf' : IsInducedFibration sX f α n Ω B φ D νX f' B' φ' D')
    [IsIntegral (pullback (μ ≫ f) (U'.ι ≫ α))]
    [IsLocallyNoetherian (pullback (μ ≫ f) (U'.ι ≫ α))]
    [IsNormal (pullback (μ ≫ f) (U'.ι ≫ α))]
    [CompactSpace (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})]
    [IsDominant (pullback.fst (μ ≫ f) (U'.ι ≫ α))]
    [LocallyOfFiniteType (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX)]
    {B'' : RDivisor (pullback (μ ≫ f) (U'.ι ≫ α))}
    (hB'' : IsRCartierPullback (pullback.fst (μ ≫ f) (U'.ι ≫ α))
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + BV)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (μ ≫ sX)
        (pullback.fst (μ ≫ f) (U'.ι ≫ α)) (pullbackRationalPluriForms sX μ Ω))) + B''))
    (P : Mori.PrimeDivisor U') :
    {t : ℝ | ∃ (U : Y'.Opens) (_ : (OpenWeilRestriction.primeDivisorMap U'.ι P).genericPoint ∈ U)
      (_ : Nonempty (f' ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U
        (Finsupp.single (OpenWeilRestriction.primeDivisorMap U'.ι P) 1 : Divisor Y')))
      (hB : ∀ Z : irreducibleComponents (f' ⁻¹ᵁ U),
        (f' ∣_ U) (componentGenericPoint (f' ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen U
            (Finsupp.single (OpenWeilRestriction.primeDivisorMap U'.ι P) 1 : Divisor Y')))
      (P₁ : Divisor (f' ⁻¹ᵁ U)),
        Divisor.IsPullback (f' ∣_ U) (DivisorWithCoeffs.restrictOpen U
          (Finsupp.single (OpenWeilRestriction.primeDivisorMap U'.ι P) 1 : Divisor Y')) hB P₁ ∧
          IsSubLcOver (νX ≫ sX) f' U n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
            (B'.restrictOpen (f' ⁻¹ᵁ U) + t • Divisor.toRDivisor P₁)} =
    {t : ℝ | ∃ (U : U'.toScheme.Opens) (_ : P.genericPoint ∈ U)
      (_ : Nonempty (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U
        (Finsupp.single P 1 : Divisor U'.toScheme)))
      (hB : ∀ Z : irreducibleComponents (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U),
        (pullback.snd (μ ≫ f) (U'.ι ≫ α) ∣_ U)
            (componentGenericPoint (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen U
            (Finsupp.single P 1 : Divisor U'.toScheme)))
      (P₁ : Divisor (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U)),
        Divisor.IsPullback (pullback.snd (μ ≫ f) (U'.ι ≫ α) ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor U'.toScheme)) hB P₁ ∧
          IsSubLcOver (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX)
            (pullback.snd (μ ≫ f) (U'.ι ≫ α)) U n
            (divisorOfForm (pullbackRationalPluriForms (μ ≫ sX)
              (pullback.fst (μ ≫ f) (U'.ι ≫ α)) (pullbackRationalPluriForms sX μ Ω)))
            (B''.restrictOpen (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U) +
              t • Divisor.toRDivisor P₁)} := by
  classical
  haveI : PerfectField k := inferInstance
  haveI hUd : IsDominant U'.ι :=
    Opens.isDominant_ι (U'.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  obtain ⟨hWv, -, -, -, hprd, hgd, -, -, hgpr, -, hWe, -⟩ :=
    IsContraction.exists_isSmoothScheme_pullback_isRCartierPullback hμ hp hsm hT₀ hpT hn hΩ BV hY'
      hαs hα hU'
  have hfs : f ≫ sY = sX := by
    haveI : IsSeparated sY := hp.isVariety_target.toIsSeparated
    refine ext_of_isDominant μ ?_
    rw [← Category.assoc]
    exact hp.comp_eq
  haveI : PerfectField Y.functionField := by
    letI := functionFieldAlgebra sY
    haveI : CharZero Y.functionField :=
      charZero_of_injective_algebraMap (algebraMap k Y.functionField).injective
    infer_instance
  obtain ⟨hνprop, hdomf', ε, hε⟩ := IsInducedFibration.facts hf' hα
  haveI : IsSeparated (νX ≫ sX) := by
    haveI := hX.1.toIsSeparated
    infer_instance
  have hv' : Mori.IsVariety k (νX ≫ sX) :=
    (Mori.isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance,
      (quasiCompact_iff_compactSpace _).mpr inferInstance⟩
  have hX' : IsNormalVariety k (νX ≫ sX) := ⟨hv', inferInstance⟩
  have hfin : letI := functionFieldMapAlgebra νX
      Module.Finite X.functionField X'.functionField := by
    letI := functionFieldMapAlgebra f
    letI := functionFieldMapAlgebra α
    letI := functionFieldMapAlgebra νX
    haveI := hα
    let ε' : (X.functionField ⊗[Y.functionField] Y'.functionField) ≃ₐ[X.functionField]
        X'.functionField :=
      AlgEquiv.ofRingEquiv (f := ε) (fun a => by
        have := hε a 1
        rw [map_one, mul_one] at this
        exact this)
    exact Module.Finite.equiv ε'.toLinearEquiv
  have hn' : topologicalKrullDim X' = n :=
    (IsSubLcOverGenericPoint.topologicalKrullDim_eq_of_finite_functionField' (sW := sX) νX
      hfin).trans hn
  have hΩ' := IsSubLcOverGenericPoint.pullbackRationalPluriForms_ne_zero_of_dim_eq' νX hn hn' hΩ
  have hK' := IsSubLcOverGenericPoint.isCanonicalDivisor_divisorOfForm' hX' hn' hΩ'
  have hP'U : (OpenWeilRestriction.primeDivisorMap U'.ι P).genericPoint ∈ U' := by
    have h1 : (OpenWeilRestriction.primeDivisorMap U'.ι P).genericPoint =
        U'.ι P.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap U'.ι P
    have h2 : U'.ι P.genericPoint ∈ Set.range U'.ι := ⟨_, rfl⟩
    rw [h1]
    rwa [Scheme.Opens.range_ι] at h2
  haveI hne' : Nonempty (f' ⁻¹ᵁ U') := by
    obtain ⟨x, hx⟩ := f'.denseRange.exists_mem_open U'.isOpen (Set.nonempty_coe_sort.mp ‹_›)
    exact ⟨⟨x, hx⟩⟩
  haveI : IsNoetherian X' := {}
  haveI hcX₁ : CompactSpace (f' ⁻¹ᵁ U') :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hset1 : thrSet (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) B'
      (OpenWeilRestriction.primeDivisorMap U'.ι P) =
      thrSet ((f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) ((f' ⁻¹ᵁ U').ι ≫ f') n
        ((divisorOfForm (pullbackRationalPluriForms sX νX Ω)).restrictOpen (f' ⁻¹ᵁ U'))
        (B'.restrictOpen (f' ⁻¹ᵁ U')) (OpenWeilRestriction.primeDivisorMap U'.ι P) :=
    lcThresholdOver_set_restrict (νX ≫ sX) f' n _ B' _ hX' hK' U' hP'U
  have key : ∃ r₁ : pullback (μ ≫ f) (U'.ι ≫ α) ⟶ (f' ⁻¹ᵁ U'),
      r₁ ≫ (f' ⁻¹ᵁ U').ι ≫ νX = pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ∧
      r₁ ≫ (f' ⁻¹ᵁ U').ι ≫ f' = pullback.snd (μ ≫ f) (U'.ι ≫ α) ≫ U'.ι ∧
      IsProper r₁ ∧ IsBirationalMorphism r₁ := by
    haveI : IsDominant (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ) := inferInstance
    haveI : IsDominant (pullback.snd (μ ≫ f) (U'.ι ≫ α) ≫ U'.ι) := inferInstance
    haveI := hdomf'
    have hcomm : (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ) ≫ f =
        (pullback.snd (μ ≫ f) (U'.ι ≫ α) ≫ U'.ι) ≫ α := by
      simpa only [Category.assoc] using pullback.condition (f := μ ≫ f) (g := U'.ι ≫ α)
    obtain ⟨r, hrX, hrY, hrd⟩ := IsInducedFibration.exists_lift hf' hα _ _ hcomm
    haveI := hrd
    have hfs' : f' ≫ sY' = νX ≫ sX := by
      refine ext_of_isDominant r ?_
      rw [← Category.assoc, hrY, ← Category.assoc, hrX]
      calc (pullback.snd (μ ≫ f) (U'.ι ≫ α) ≫ U'.ι) ≫ sY'
          = ((pullback.snd (μ ≫ f) (U'.ι ≫ α) ≫ U'.ι) ≫ α) ≫ sY := by
            rw [Category.assoc _ α sY, hαs]
        _ = ((pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ) ≫ f) ≫ sY := by rw [hcomm]
        _ = (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ) ≫ sX := by rw [Category.assoc _ f sY, hfs]
    have hlift : Set.range r ⊆ Set.range (f' ⁻¹ᵁ U').ι := by
      rintro _ ⟨w, rfl⟩
      rw [Scheme.Opens.range_ι]
      show f' (r w) ∈ U'
      have h1 : f' (r w) = U'.ι (pullback.snd (μ ≫ f) (U'.ι ≫ α) w) := by
        rw [← Scheme.Hom.comp_apply, hrY]; rfl
      rw [h1]
      have h2 : U'.ι (pullback.snd (μ ≫ f) (U'.ι ≫ α) w) ∈ Set.range U'.ι := ⟨_, rfl⟩
      rwa [Scheme.Opens.range_ι] at h2
    let r₁ : pullback (μ ≫ f) (U'.ι ≫ α) ⟶ (f' ⁻¹ᵁ U') :=
      IsOpenImmersion.lift (f' ⁻¹ᵁ U').ι r hlift
    have hr₁ : r₁ ≫ (f' ⁻¹ᵁ U').ι = r := IsOpenImmersion.lift_fac _ _ _
    refine ⟨r₁, ?_, ?_, ?_⟩
    · rw [← Category.assoc, hr₁, hrX]
    · rw [← Category.assoc, hr₁, hrY]
    have hr₁g : r₁ ≫ (f' ∣_ U') = pullback.snd (μ ≫ f) (U'.ι ≫ α) := by
      refine (cancel_mono U'.ι).mp ?_
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hr₁, hrY]
    haveI hsep : IsSeparated (f' ∣_ U') := by
      haveI : IsSeparated ((f' ∣_ U') ≫ U'.ι ≫ sY') := by
        rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hfs']; infer_instance
      exact IsSeparated.of_comp (f' ∣_ U') (U'.ι ≫ sY')
    haveI : IsProper (r₁ ≫ (f' ∣_ U')) := by rw [hr₁g]; exact hgpr
    haveI hr₁p : IsProper r₁ := IsProper.of_comp r₁ (f' ∣_ U')
    refine ⟨hr₁p, ?_⟩
    haveI : IsDominant (f' ⁻¹ᵁ U').ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
    haveI hr₁d : IsDominant r₁ := by
      refine isDominant_of_apply_generic _ ?_
      refine (f' ⁻¹ᵁ U').ι.isOpenEmbedding.injective ?_
      rw [genericPoint_eq_of_isOpenImmersion (f' ⁻¹ᵁ U').ι, ← Scheme.Hom.comp_apply, hr₁]
      exact apply_genericPoint_eq_genericPoint r
    have hbij : Function.Bijective (functionFieldMap r₁) := by
      letI := functionFieldMapAlgebra f
      letI := functionFieldMapAlgebra α
      obtain ⟨eW, heW⟩ := hWe
      have h1 : ∀ t, functionFieldMap r (ε t) = eW t := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero, map_zero]
        | tmul a c =>
          rw [hε, heW, map_mul,
            ← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply r νX,
            ← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply r f',
            Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hrX,
            Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hrY]
        | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      have hbr : Function.Bijective (functionFieldMap r) := by
        have : (functionFieldMap r : _ → _) = eW ∘ ε.symm := by
          funext y
          obtain ⟨t, rfl⟩ := ε.surjective y
          simp only [Function.comp_apply, RingEquiv.symm_apply_apply]
          exact h1 t
        rw [this]
        exact eW.bijective.comp ε.symm.bijective
      have hιb : Function.Bijective (functionFieldMap (f' ⁻¹ᵁ U').ι) :=
        MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion (f' ⁻¹ᵁ U').ι ⊤
          ⟨genericPoint (f' ⁻¹ᵁ U').toScheme, trivial⟩
      have hcomp : ∀ a, functionFieldMap r a =
          functionFieldMap r₁ (functionFieldMap (f' ⁻¹ᵁ U').ι a) := by
        intro a
        rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply r₁ (f' ⁻¹ᵁ U').ι]
        exact Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hr₁.symm a
      refine ⟨(functionFieldMap r₁).injective, fun y => ?_⟩
      obtain ⟨a, ha⟩ := hbr.2 y
      exact ⟨functionFieldMap (f' ⁻¹ᵁ U').ι a, by rw [← hcomp]; exact ha⟩
    exact isBirationalMorphism_of_functionFieldMap_bijective_aux r₁ hbij
  obtain ⟨r₁, hr₁X, hr₁Y, hr₁p, hr₁b⟩ := key
  haveI : IsDominant (f' ⁻¹ᵁ U').ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsDominant r₁ := hr₁b.isDominant
  have hX₁ : IsNormalVariety k ((f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) := hX'.restrictOpen _
  have hs₁ : r₁ ≫ (f' ⁻¹ᵁ U').ι ≫ νX ≫ sX =
      pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX := by
    have := congrArg (· ≫ sX) hr₁X
    simpa only [Category.assoc] using this
  have hX₂ : IsNormalVariety k (r₁ ≫ (f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) := by
    rw [hs₁]; exact ⟨hWv, inferInstance⟩
  have hnU : topologicalKrullDim (f' ⁻¹ᵁ U') = n :=
    (Helpers_lem_bcv_model_dlt_lc.topologicalKrullDim_opens_eq hX' (f' ⁻¹ᵁ U')).trans hn'
  have hΩ₁ := IsSubLcOverGenericPoint.pullbackRationalPluriForms_ne_zero_of_dim_eq'
    (f' ⁻¹ᵁ U').ι hn' hnU hΩ'
  have hK₁ := IsSubLcOverGenericPoint.isCanonicalDivisor_divisorOfForm' hX₁ hnU hΩ₁
  have hdivK : (divisorOfForm (pullbackRationalPluriForms sX νX Ω)).restrictOpen (f' ⁻¹ᵁ U') =
      divisorOfForm (pullbackRationalPluriForms (νX ≫ sX) (f' ⁻¹ᵁ U').ι
        (pullbackRationalPluriForms sX νX Ω)) :=
    (Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι (f' ⁻¹ᵁ U') hn' _).symm
  have hKeq : divisorOfForm (pullbackRationalPluriForms ((f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) r₁
      (pullbackRationalPluriForms (νX ≫ sX) (f' ⁻¹ᵁ U').ι
        (pullbackRationalPluriForms sX νX Ω))) =
      divisorOfForm (pullbackRationalPluriForms (μ ≫ sX) (pullback.fst (μ ≫ f) (U'.ι ≫ α))
        (pullbackRationalPluriForms sX μ Ω)) := by
    haveI := hX₁.1
    haveI := hX₂.1
    haveI := hX.1
    haveI := hp.isVariety_source
    haveI : LocallyOfFiniteType ((pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ) ≫ sX) :=
      (inferInstance : LocallyOfFiniteType (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX))
    have hdW : topologicalKrullDim (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}) = n := by
      have := MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism
        ((f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) (r₁ ≫ (f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) hr₁b
      rw [← this]; exact hnU
    have hdV : topologicalKrullDim V = n :=
      (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (μ ≫ sX) hμ).symm.trans
        hn
    haveI : IsDominant ((f' ⁻¹ᵁ U').ι ≫ νX) := inferInstance
    haveI : IsDominant (r₁ ≫ (f' ⁻¹ᵁ U').ι ≫ νX) := inferInstance
    haveI : IsDominant (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ) := inferInstance
    ext E
    rw [coeff_divisorOfForm, coeff_divisorOfForm]
    have e1 := IsSubLcOverGenericPoint.pullbackRationalPluriForms_comp' νX (f' ⁻¹ᵁ U').ι hn hn'
      hnU Ω
    have e2 : pullbackRationalPluriForms ((f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) r₁
        (pullbackRationalPluriForms sX ((f' ⁻¹ᵁ U').ι ≫ νX) Ω) =
        pullbackRationalPluriForms sX (r₁ ≫ (f' ⁻¹ᵁ U').ι ≫ νX) Ω :=
      IsSubLcOverGenericPoint.pullbackRationalPluriForms_comp' ((f' ⁻¹ᵁ U').ι ≫ νX) r₁ hn hnU hdW Ω
    have e3 := IsSubLcOverGenericPoint.pullbackRationalPluriForms_comp' μ
      (pullback.fst (μ ≫ f) (U'.ι ≫ α)) hn hdV hdW Ω
    rw [e1, e2, e3]
    exact IsSubLcOverGenericPoint.ordForm_pullback_congr' hr₁X Ω E
  have hRC : IsRCartierPullback νX (Divisor.toRDivisor (divisorOfForm Ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + B') := by
    unfold IsInducedFibration at hf'
    obtain ⟨-, -, -, -, h, -⟩ := hf'
    exact h
  have hB₂ : IsRCartierPullback r₁
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (νX ≫ sX) (f' ⁻¹ᵁ U').ι
        (pullbackRationalPluriForms sX νX Ω))) + B'.restrictOpen (f' ⁻¹ᵁ U'))
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms
        ((f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) r₁ (pullbackRationalPluriForms (νX ≫ sX) (f' ⁻¹ᵁ U').ι
          (pullbackRationalPluriForms sX νX Ω)))) + B'') := by
    haveI : CompactSpace (f' ⁻¹ᵁ U') := hcX₁
    have hcomp := IsRCartierPullback.comp hBV hB''
    have hrestr := isRCartierPullback_restrictOpen' (f' ⁻¹ᵁ U')
      (isCartierCombination_of_isRCartierPullback'' hRC).2
    have hc1 := IsRCartierPullback.comp hRC hrestr
    rw [restrictOpen_toRDivisor_add, hdivK] at hc1
    rw [hKeq]
    refine (IsRCartierPullback.comp_iff hc1).mp ?_
    rw [hr₁X]
    exact hcomp
  have hset2 : thrSet (r₁ ≫ (f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) (r₁ ≫ (f' ⁻¹ᵁ U').ι ≫ f') n
      (divisorOfForm (pullbackRationalPluriForms ((f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) r₁
        (pullbackRationalPluriForms (νX ≫ sX) (f' ⁻¹ᵁ U').ι
          (pullbackRationalPluriForms sX νX Ω)))) B'' (OpenWeilRestriction.primeDivisorMap U'.ι P) =
      thrSet ((f' ⁻¹ᵁ U').ι ≫ νX ≫ sX) ((f' ⁻¹ᵁ U').ι ≫ f') n
        (divisorOfForm (pullbackRationalPluriForms (νX ≫ sX) (f' ⁻¹ᵁ U').ι
          (pullbackRationalPluriForms sX νX Ω))) (B'.restrictOpen (f' ⁻¹ᵁ U'))
        (OpenWeilRestriction.primeDivisorMap U'.ι P) :=
    lcThresholdSet_comp_eq_of_isRCartierPullback hX₁ ((f' ⁻¹ᵁ U').ι ≫ f') r₁ hr₁b hX₂
    (pullbackRationalPluriForms (νX ≫ sX) (f' ⁻¹ᵁ U').ι (pullbackRationalPluriForms sX νX Ω)) hΩ₁
    hK₁ (B'.restrictOpen (f' ⁻¹ᵁ U')) B'' hB₂ (OpenWeilRestriction.primeDivisorMap U'.ι P)
  have hfinal : thrSet (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) B'
      (OpenWeilRestriction.primeDivisorMap U'.ι P) =
      thrSet (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX) (pullback.snd (μ ≫ f) (U'.ι ≫ α)) n
        (divisorOfForm (pullbackRationalPluriForms (μ ≫ sX) (pullback.fst (μ ≫ f) (U'.ι ≫ α))
          (pullbackRationalPluriForms sX μ Ω))) B'' P := by
    rw [hset1, hdivK, ← hset2]
    exact (thrSet_congr hs₁ hr₁Y n hKeq B'' _).trans (thrSet_openBase _ U' _ n _ B'' P)
  exact hfinal

end MMP.Flips
