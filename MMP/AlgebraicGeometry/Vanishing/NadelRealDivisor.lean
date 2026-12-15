module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.Canonical.Basic
public import MMP.AlgebraicGeometry.Singularities.AdjointIdeal.AsymptoticExtension
public import MMP.AlgebraicGeometry.Singularities.AdjointIdeal.Operations
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.WellDefined
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.RationalPerturbation
public import MMP.AlgebraicGeometry.Positivity.RationalRelativeAmpleAffine
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts

/-!
# Nadel vanishing for real divisors

Let `X` be a smooth projective variety over `ℂ`, `D` an effective `ℝ`-divisor and `M` an integral
divisor on `X` such that `M - D` is ample. Then `Hⁱ(X, 𝒥(X, D) ⊗ 𝒪_X(K_X + M)) = 0` for every
`i > 0`.

## Main results

* `IsMultiplierIdealOn.isZero_rightDerived_pushforward_divisorialSheaf`: Nadel vanishing for the
  multiplier ideal of an effective `ℝ`-divisor.

## Implementation notes

* `X` is a variety over `ℂ` with structure morphism `sX : X ⟶ Spec ℂ`; it is smooth
  (`Mori.IsSmoothScheme sX`) and projective (`AlgebraicGeometry.IsProjectiveMorphism sX`). The
  instances `IsLocallyNoetherian X`, `IsNormal X` and `CompactSpace X` are separate instance
  arguments of `isZero_rightDerived_pushforward_divisorialSheaf`, although they follow from
  smoothness and projectivity.
* `D` is an `ℝ`-Cartier divisor with Weil `ℝ`-divisor `wD`, effective coefficientwise. Ampleness of
  `M - D` is `Flips.IsRelativelyAmple` along `sX`, the positive real combinations of ample Cartier
  divisors.
* The multiplier ideal `𝒥(X, D)` is a family `J : X.Opens → Set X.functionField` with
  `IsMultiplierIdealOn sX D μ J` for a log resolution `μ : Y ⟶ X` of `D`, and a divisor `G` on `Y`
  with `J = multiplierIdealSections μ G`, that is `J = μ_*𝒪_Y(G)` inside `K(X)`; for instance
  `G = K_{Y/X} - ⌊μ^*D⌋`. For a canonical divisor `K` of `X`, the projection formula identifies
  `𝒥(X, D) ⊗ 𝒪_X(K + M)` with `μ_*𝒪_Y(G + μ^*(K + M))`, so `Hⁱ(X, 𝒥(X, D) ⊗ 𝒪_X(K + M))` is the
  `i`-th right derived functor of the global sections functor applied to `μ_*𝒪_Y(G + μ^*(K + M))`.
  `isZero_rightDerived_pushforward_divisorialSheaf` states that the `i`-th right derived functor of
  the global sections functor applied to `μ_*𝒪_Y(G + μ^*(K + M))` is zero for every `i > 0`, every
  log resolution `μ` of `D` and every divisor `G` on `Y` with `J = multiplierIdealSections μ G`.

## References

* R. Lazarsfeld, *Positivity in Algebraic Geometry II*, Theorem 9.4.8.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Intersection

open MMP.Mori (Divisor RDivisor)

section Helpers

open TopologicalSpace Opposite MMP.Mori

/-! ### Ampleness over an affine base -/

/-- An ample Cartier divisor on `X` is ample relative to `g : X ⟶ Z'` for affine `Z'`. -/
private theorem nadel_isRelativelyAmple_of_isAmple_of_isAffine {X Z' : Scheme.{0}}
    [CompactSpace X] [IsLocallyNoetherian X] [IsNormal X] (g : X ⟶ Z') [IsAffine Z']
    {A : Divisor X} (hA : A.IsCartier)
    (hamp : haveI := hA.isInvertibleModule_divisorialSheaf;
      Stacks.Ample.IsAmple X A.divisorialSheaf) :
    A.IsRelativelyAmple g hA := by
  haveI := hA.isInvertibleModule_divisorialSheaf
  intro z
  refine ⟨⊤, isAffineOpen_top Z', trivial, ?_⟩
  haveI : IsIso (g ⁻¹ᵁ ⊤).ι := by
    rw [Scheme.Hom.preimage_top]
    exact (Scheme.topIso X).isIso_hom
  exact Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom (g ⁻¹ᵁ ⊤).ι
    A.divisorialSheaf hamp

/-! ### The zero boundary -/

/-- A closed set not containing the generic point contains no stratum of the zero divisor. -/
private theorem nadel_containsNoStratum_zero {X : Scheme.{0}} [IsIntegral X] {T : Set X}
    (hT : genericPoint X ∉ T) : MMP.Fourfold.ContainsNoStratum (0 : Divisor X) T := by
  rintro S ⟨J, hJ, hmax⟩ hST
  have hJ0 : J = ∅ := Finset.subset_empty.mp (by simpa using hJ)
  subst hJ0
  have hSu : S = Set.univ :=
    Set.eq_univ_of_univ_subset (hmax.2 ⟨IrreducibleSpace.isIrreducible_univ X, by simp⟩
      (Set.subset_univ _))
  exact hT (hST (hSu ▸ Set.mem_univ _))

/-- The zero divisor of a smooth scheme is reduced snc. -/
private theorem nadel_isReducedSNC_zero {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [LocallyOfFinitePresentation sX] (hsm : IsSmoothScheme sX) :
    MMP.Fourfold.IsReducedSNC sX (0 : Divisor X) :=
  ⟨fun _ => Or.inl rfl, DivisorWithCoeffs.isSNC_zero_of_isSmoothScheme sX hsm⟩

/-- The generic point of `X` lies outside the support of every divisor. -/
private theorem nadel_genericPoint_notMem_supp {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {R : Type*}
    [Zero R] (C : DivisorWithCoeffs R X) : genericPoint X ∉ C.supp := by
  intro h
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  exact MMP.Threefold.Mori.CanonUniq.genericPoint_notMem_support E hE

/-- The identity of `Spec ℂ` is a normal variety over `ℂ`. -/
private theorem nadel_isNormalVariety_id_spec :
    MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (.of ℂ))) := by
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed _
  refine ⟨?_, inferInstance⟩
  exact
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }

/-! ### Twisting a push-forward by a Cartier divisor -/

namespace NadelTransfer

section Twist

variable {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]

/-- The preimage of a nonempty open under a dominant morphism is nonempty. -/
private theorem preimage_eq_bot_iff (μ : Y ⟶ X) [IsDominant μ] (U : X.Opens) :
    μ ⁻¹ᵁ U = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h => by_contra fun hU => ?_, fun h => by simp [h]⟩
  obtain ⟨x, hx⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty U).1 hU
  obtain ⟨_, hx', ⟨x', rfl⟩⟩ := μ.denseRange.inter_open_nonempty U U.isOpen ⟨x, hx⟩
  have hmem : x' ∈ μ ⁻¹ᵁ U := hx'
  rw [h] at hmem
  exact hmem

/-- **The projection formula on sections.** If `φ` is a local equation of the Cartier divisor
`M` on `V` and `μ^*M` its pull-back, then over an open `U ⊆ V` a rational function `g` is a
section of `μ_*𝒪_Y(G + μ^*M)` exactly when `φ g` is a section of `μ_*𝒪_Y(G)`. -/
private theorem mem_multiplierIdealSections_add_iff {μ : Y ⟶ X} [IsDominant μ] {M : Divisor X}
    {hM : ∀ Z : irreducibleComponents Y, μ (componentGenericPoint Y Z) ∉ M.supp}
    {Mμ : Divisor Y} (h : M.IsPullback μ hM Mμ) {V : X.Opens} {φ : (RationalFunctions X)ˣ}
    (hφ : M.IsLocalEquation V φ) (Z : irreducibleComponents X) (G : Divisor Y) {U : X.Opens}
    (hUV : U ≤ V) (g : X.functionField) :
    g ∈ MMP.Intersection.multiplierIdealSections μ (G + Mμ) U ↔
      MMP.Threefold.Mori.Helpers.evalFF Z (φ : RationalFunctions X) * g ∈
        MMP.Intersection.multiplierIdealSections μ G U := by
  set c := MMP.Threefold.Mori.Helpers.evalFF Z (φ : RationalFunctions X) with hc
  have hc0 : c ≠ 0 := (φ.isUnit.map _).ne_zero
  have hval : ∀ P : MMP.Mori.PrimeDivisor Y, (P.support ∩ μ ⁻¹ᵁ U).Nonempty →
      P.valuationOver μ c = WithZero.exp (-Mμ.coeff P) := by
    intro P hP
    have hU : μ P.genericPoint ∈ V :=
      hUV (MMP.Intersection.genericPoint_mem_of_support_inter_nonempty P hP)
    rw [MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF h hφ P hU Z,
      PrimeDivisor.valuationOver_apply,
      P.divisorialValuation_eq_exp_neg_ord ((map_ne_zero _).mpr hc0)]
  constructor
  · rintro ⟨h0, hg⟩
    refine ⟨fun hU => by rw [h0 hU, mul_zero], fun P hP => ?_⟩
    rw [map_mul, hval P hP]
    have := hg P hP
    rw [DivisorWithCoeffs.coeff_add] at this
    calc WithZero.exp (-Mμ.coeff P) * P.valuationOver μ g ≤
          WithZero.exp (-Mμ.coeff P) * WithZero.exp (G.coeff P + Mμ.coeff P) := by gcongr
      _ = WithZero.exp (G.coeff P) := by rw [← WithZero.exp_add]; congr 1; ring
  · rintro ⟨h0, hg⟩
    refine ⟨fun hU => (mul_eq_zero.mp (h0 hU)).resolve_left hc0, fun P hP => ?_⟩
    have := hg P hP
    rw [map_mul, hval P hP] at this
    rw [DivisorWithCoeffs.coeff_add]
    calc P.valuationOver μ g = WithZero.exp (Mμ.coeff P) *
          (WithZero.exp (-Mμ.coeff P) * P.valuationOver μ g) := by
          rw [← mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, one_mul]
      _ ≤ WithZero.exp (Mμ.coeff P) * WithZero.exp (G.coeff P) := by gcongr
      _ = WithZero.exp (G.coeff P + Mμ.coeff P) := by rw [← WithZero.exp_add, add_comm]

/-- Sections of `μ_*𝒪_Y(G)` restrict to smaller nonempty opens. -/
private theorem multiplierIdealSections_mono (μ : Y ⟶ X) [IsDominant μ] (G : Divisor Y)
    {U W : X.Opens} (hWU : W ≤ U) (hW : W ≠ ⊥) {g : X.functionField}
    (hg : g ∈ MMP.Intersection.multiplierIdealSections μ G U) :
    g ∈ MMP.Intersection.multiplierIdealSections μ G W :=
  ⟨fun h => absurd ((preimage_eq_bot_iff μ W).1 h) hW,
    fun P hP => hg.2 P (hP.mono (Set.inter_subset_inter_right _ fun _ hy => hWU hy))⟩

/-- Membership in `μ_*𝒪_Y(G)(U)` is local on `U`: it suffices on a neighbourhood `W x ⊆ U` of
every point `x ∈ U`. -/
private theorem mem_multiplierIdealSections_of_local (μ : Y ⟶ X) [IsDominant μ] (G : Divisor Y)
    {U : X.Opens} (W : X → X.Opens) (hW : ∀ x ∈ U, x ∈ W x ∧ W x ≤ U) {g : X.functionField}
    (h0 : U = ⊥ → g = 0)
    (hg : ∀ x ∈ U, g ∈ MMP.Intersection.multiplierIdealSections μ G (W x)) :
    g ∈ MMP.Intersection.multiplierIdealSections μ G U := by
  refine ⟨fun h => h0 ((preimage_eq_bot_iff μ U).1 h), fun P hP => ?_⟩
  have hx := MMP.Intersection.genericPoint_mem_of_support_inter_nonempty P hP
  refine (hg _ hx).2 P (MMP.Intersection.support_inter_nonempty_of_genericPoint_mem P ?_)
  exact (hW _ hx).1

/-- **Twisting is determined by the untwisted push-forward.** If `μ_*𝒪_Y(G)` and
`μ'_*𝒪_{Y'}(G')` have the same sections, so do `μ_*𝒪_Y(G + μ^*M)` and
`μ'_*𝒪_{Y'}(G' + μ'^*M)`, for a Cartier divisor `M` of `X`. -/
private theorem multiplierIdealSections_add_pullback_congr {Y' : Scheme.{0}} [IsIntegral Y']
    [IsLocallyNoetherian Y'] [IsNormal Y'] {μ : Y ⟶ X} {μ' : Y' ⟶ X} [IsDominant μ]
    [IsDominant μ'] {M : Divisor X} (hMc : M.IsCartier)
    {hM : ∀ Z : irreducibleComponents Y, μ (componentGenericPoint Y Z) ∉ M.supp}
    {hM' : ∀ Z : irreducibleComponents Y', μ' (componentGenericPoint Y' Z) ∉ M.supp}
    {Mμ : Divisor Y} {Mμ' : Divisor Y'} (h : M.IsPullback μ hM Mμ)
    (h' : M.IsPullback μ' hM' Mμ') {G : Divisor Y} {G' : Divisor Y'}
    (hG : MMP.Intersection.multiplierIdealSections μ G =
      MMP.Intersection.multiplierIdealSections μ' G') :
    MMP.Intersection.multiplierIdealSections μ (G + Mμ) =
      MMP.Intersection.multiplierIdealSections μ' (G' + Mμ') := by
  choose V hxV φ hφ using hMc
  let Z : irreducibleComponents X := pointComponent (genericPoint X)
  have key : ∀ {Y₁ : Scheme.{0}} [IsIntegral Y₁] [IsLocallyNoetherian Y₁] [IsNormal Y₁]
      (μ₁ : Y₁ ⟶ X) [IsDominant μ₁]
      {hM₁ : ∀ Z : irreducibleComponents Y₁, μ₁ (componentGenericPoint Y₁ Z) ∉ M.supp}
      {M₁ : Divisor Y₁} (h₁ : M.IsPullback μ₁ hM₁ M₁) (G₁ : Divisor Y₁) (U : X.Opens)
      (g : X.functionField),
      g ∈ MMP.Intersection.multiplierIdealSections μ₁ (G₁ + M₁) U ↔
        (U = ⊥ → g = 0) ∧ ∀ x ∈ U,
          MMP.Threefold.Mori.Helpers.evalFF Z (φ x : RationalFunctions X) * g ∈
            MMP.Intersection.multiplierIdealSections μ₁ G₁ (U ⊓ V x) := by
    intro Y₁ _ _ _ μ₁ _ hM₁ M₁ h₁ G₁ U g
    have hne : ∀ x ∈ U, U ⊓ V x ≠ ⊥ := fun x hx hb => by
      have : x ∈ U ⊓ V x := ⟨hx, hxV x⟩
      rw [hb] at this; exact this
    constructor
    · intro hg
      refine ⟨fun hU => hg.1 ((preimage_eq_bot_iff μ₁ U).2 hU), fun x hx => ?_⟩
      exact (mem_multiplierIdealSections_add_iff h₁ (hφ x) Z G₁ inf_le_right g).1
        (multiplierIdealSections_mono μ₁ _ inf_le_left (hne x hx) hg)
    · rintro ⟨h0, hg⟩
      refine mem_multiplierIdealSections_of_local μ₁ _ (fun x => U ⊓ V x)
        (fun x hx => ⟨⟨hx, hxV x⟩, inf_le_left⟩) h0 fun x hx => ?_
      exact (mem_multiplierIdealSections_add_iff h₁ (hφ x) Z G₁ inf_le_right g).2 (hg x hx)
  funext U
  ext g
  rw [key μ h G U g, key μ' h' G' U g, hG]

end Twist

/-! ### Push-forwards of divisorial sheaves as subsheaves of `K(X)` -/

section PushforwardIso

variable {X : Scheme.{0}} [IsIntegral X]

/-- On an irreducible scheme every irreducible component is the whole space. -/
private theorem eq_univ_of_irreducibleComponents' {Y : Scheme.{0}} [IrreducibleSpace Y]
    (Z : irreducibleComponents Y) : Z.1 = Set.univ :=
  Set.eq_univ_of_univ_subset (Z.2.2 (IrreducibleSpace.isIrreducible_univ Y) (Set.subset_univ _))

/-- The rational function of a section of `𝒦_Y` over `W`, read at a component meeting `W`. -/
private noncomputable def evFF {Y : Scheme.{0}} [IsIntegral Y] {W : Y.Opens}
    (φ : ToType ((rationalFunctionsPresheaf Y).obj (op W)))
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W}) : Y.functionField :=
  (Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial)).hom (φ Z)

private theorem index_eq {Y : Scheme.{0}} [IrreducibleSpace Y] {W : Y.Opens}
    (Z Z' : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W}) : Z = Z' :=
  Subtype.ext (Subtype.ext ((eq_univ_of_irreducibleComponents' _).trans
    (eq_univ_of_irreducibleComponents' _).symm))

private theorem componentGenericPoint_eq_genericPoint' {Y : Scheme.{0}} [IsIntegral Y]
    (Z : irreducibleComponents Y) : componentGenericPoint Y Z = genericPoint Y := by
  have h1 := isGenericPoint_componentGenericPoint Y Z
  rw [eq_univ_of_irreducibleComponents' Z] at h1
  exact h1.eq (genericPoint_spec Y)

private theorem stalkSpecializes_genericPoint_injective {Y : Scheme.{0}} [IsIntegral Y]
    (Z : irreducibleComponents Y) :
    Function.Injective (Y.presheaf.stalkSpecializes
      ((genericPoint_spec Y).specializes trivial :
        genericPoint Y ⤳ componentGenericPoint Y Z)).hom := by
  intro a b h
  have hsp : componentGenericPoint Y Z ⤳ genericPoint Y :=
    (Inseparable.of_eq (componentGenericPoint_eq_genericPoint' Z)).specializes
  have := congrArg (Y.presheaf.stalkSpecializes hsp).hom h
  rw [TopCat.Presheaf.stalkSpecializes_comp_apply, TopCat.Presheaf.stalkSpecializes_comp_apply,
    TopCat.Presheaf.stalkSpecializes_refl] at this
  exact this

/-- The section of `𝒦_Y` over `W` with a given rational function. -/
private noncomputable def ofFF {Y : Scheme.{0}} [IsIntegral Y] (W : Y.Opens)
    (g : Y.functionField) : ToType ((rationalFunctionsPresheaf Y).obj (op W)) :=
  fun Z => (Y.presheaf.stalkSpecializes
    (Inseparable.of_eq (componentGenericPoint_eq_genericPoint' Z.1)).specializes).hom g

private theorem evFF_ofFF {Y : Scheme.{0}} [IsIntegral Y] (W : Y.Opens) (g : Y.functionField)
    (Z) : evFF (ofFF W g) Z = g := by
  rw [evFF, ofFF, TopCat.Presheaf.stalkSpecializes_comp_apply,
    TopCat.Presheaf.stalkSpecializes_refl]
  rfl

private theorem ofFF_evFF {Y : Scheme.{0}} [IsIntegral Y] {W : Y.Opens}
    (φ : ToType ((rationalFunctionsPresheaf Y).obj (op W)))
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W}) :
    ofFF W (evFF φ Z) = φ := by
  funext Z'
  obtain rfl := index_eq Z Z'
  apply stalkSpecializes_genericPoint_injective Z.1
  change evFF (ofFF W (evFF φ Z)) Z = evFF φ Z
  rw [evFF_ofFF]

/-- `OrdGE` in terms of the divisorial valuation of the rational function. -/
private theorem ordGE_iff_divisorialValuation_le {Y : Scheme.{0}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (E : MMP.Mori.PrimeDivisor Y) (n : ℤ)
    (s : Y.presheaf.stalk (componentGenericPoint Y E.component)) :
    E.OrdGE n s ↔ E.divisorialValuation
      ((Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial)).hom s) ≤
        WithZero.exp (-n) := by
  have hv : E.valuation s = (E.divisorialValuation
      ((Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial)).hom s))⁻¹ := by
    rw [MMP.Threefold.Mori.Helpers.valuation_eq_ordFrac,
      MMP.Mori.PrimeDivisor.divisorialValuation_eq_inv_ordHom, inv_inv]
    rfl
  rw [MMP.Mori.PrimeDivisor.OrdGE, hv]
  set x := (Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial)).hom s
  have h0 : s = 0 ↔ x = 0 :=
    ⟨fun h => by simp [x, h], fun h => (injective_iff_map_eq_zero' _).1
      (stalkSpecializes_genericPoint_injective E.component) s |>.1 h⟩
  rw [h0]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  · have hvx : E.divisorialValuation x ≠ 0 := (map_ne_zero _).2 hx
    simp only [hx, false_or]
    rw [← WithZero.exp_log hvx, ← WithZero.exp_neg, WithZero.exp_le_exp, WithZero.exp_le_exp]
    omega

/-- A section of `𝒦_Y` over `μ⁻¹U` is a section of `𝒪_Y(G)` exactly when its rational function
lies in `μ_*𝒪_Y(G)(U)`. -/
private theorem mem_divisorialSubmodule_iff_mem_multiplierIdealSections {Y : Scheme.{0}}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (μ : Y ⟶ X) [IsDominant μ]
    (G : Divisor Y) (U : X.Opens) (σ : ToType ((rationalFunctionsPresheaf Y).obj (op (μ ⁻¹ᵁ U))))
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ μ ⁻¹ᵁ U})
    (g : X.functionField) (hg : functionFieldMap μ g = evFF σ Z) :
    σ ∈ G.divisorialSubmodule (μ ⁻¹ᵁ U) ↔
      g ∈ MMP.Intersection.multiplierIdealSections μ G U := by
  have hne : μ ⁻¹ᵁ U ≠ ⊥ := by
    intro h
    obtain ⟨Z₁, hZ₁⟩ := Z
    rw [h] at hZ₁
    exact hZ₁
  rw [Divisor.mem_divisorialSubmodule]
  constructor
  · intro h
    refine ⟨fun h' => absurd h' hne, fun P hP => ?_⟩
    have := (ordGE_iff_divisorialValuation_le P _ _).1 (h P hP)
    rw [neg_neg] at this
    rw [PrimeDivisor.valuationOver_apply, hg]
    obtain rfl : (⟨P.component, P.componentGenericPoint_mem_of_nonempty hP⟩ :
      {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ μ ⁻¹ᵁ U}) = Z := index_eq _ _
    exact this
  · rintro ⟨-, h⟩ P hP
    rw [ordGE_iff_divisorialValuation_le, neg_neg]
    have := h P hP
    rw [PrimeDivisor.valuationOver_apply, hg] at this
    obtain rfl : (⟨P.component, P.componentGenericPoint_mem_of_nonempty hP⟩ :
      {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ μ ⁻¹ᵁ U}) = Z := index_eq _ _
    exact this

private theorem germ_stalkCongr_hom_apply' {X : TopCat.{0}} (F : X.Presheaf CommRingCat.{0})
    {U : Opens X} {x y : X} (h : Inseparable x y) (hx : x ∈ U) (hy : y ∈ U) (a : F.obj (op U)) :
    (F.stalkCongr h).hom (F.germ U x hx a) = F.germ U y hy a := by
  simp only [TopCat.Presheaf.stalkCongr_hom]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

private theorem functionFieldMap_germ' {Y Z : Scheme.{0}} [IsIntegral Y] [IsIntegral Z]
    (g : Z ⟶ Y) [IsDominant g] (U : Y.Opens) (hY : genericPoint Y ∈ U)
    (hZ : genericPoint Z ∈ g ⁻¹ᵁ U) (a : Γ(Y, U)) :
    functionFieldMap g (Y.presheaf.germ U (genericPoint Y) hY a) =
      Z.presheaf.germ (g ⁻¹ᵁ U) (genericPoint Z) hZ (g.app U a) := by
  rw [functionFieldMap, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [← Scheme.Hom.germ_stalkMap_apply g U _ hZ]
  congr 1
  exact germ_stalkCongr_hom_apply' _ _ _ _ _

/-- The index of the unique component of an integral scheme, in an open containing the generic
point. -/
private noncomputable def topIndex (Y : Scheme.{0}) [IsIntegral Y] {W : Y.Opens}
    (h : genericPoint Y ∈ W) : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W} :=
  ⟨⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩, by
    rw [componentGenericPoint_eq_genericPoint']; exact h⟩

private theorem genericPoint_mem_of_index {Y : Scheme.{0}} [IsIntegral Y] {W : Y.Opens}
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W}) :
    genericPoint Y ∈ W := by
  have := Z.2; rwa [componentGenericPoint_eq_genericPoint'] at this

/-- The rational function of `r • σ`. -/
private theorem evFF_smul {Y : Scheme.{0}} [IsIntegral Y] {W : Y.Opens} (r : Γ(Y, W))
    (φ : ToType ((rationalFunctionsPresheaf Y).obj (op W)))
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W}) :
    evFF (r • φ) Z = Y.presheaf.germ W (genericPoint Y) (genericPoint_mem_of_index Z) r *
      evFF φ Z := by
  rw [evFF, rationalFunctions_smul_apply, map_mul]
  congr 1
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

private theorem evFF_add {Y : Scheme.{0}} [IsIntegral Y] {W : Y.Opens}
    (φ ψ : ToType ((rationalFunctionsPresheaf Y).obj (op W)))
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W}) :
    evFF (φ + ψ) Z = evFF φ Z + evFF ψ Z :=
  map_add _ _ _

private theorem evFF_map {Y : Scheme.{0}} [IsIntegral Y] {W W' : Y.Opensᵒᵖ} (j : W ⟶ W')
    (φ : ToType ((rationalFunctionsPresheaf Y).obj W))
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ W'.unop}) :
    evFF (W := W'.unop) ((rationalFunctionsPresheaf Y).map j φ) Z =
      evFF (W := W.unop) φ ⟨Z.1, j.unop.le Z.2⟩ := rfl

variable {Y Y' : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
  [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']

/-- The section of `𝒦_{Y'}` over `μ'⁻¹U` with the same rational function (through
`K(Y) ≅ K(X) ≅ K(Y')`) as a section of `𝒦_Y` over `μ⁻¹U`. -/
private noncomputable def transferFF (μ : Y ⟶ X) (μ' : Y' ⟶ X) [IsDominant μ] [IsDominant μ']
    (e : X.functionField ≃+* Y.functionField) (U : X.Opens)
    (σ : ToType ((rationalFunctionsPresheaf Y).obj (op (μ ⁻¹ᵁ U)))) :
    ToType ((rationalFunctionsPresheaf Y').obj (op (μ' ⁻¹ᵁ U))) :=
  fun Z' => ofFF (μ' ⁻¹ᵁ U) (functionFieldMap μ' (e.symm (evFF σ (topIndex Y (by
    have h := genericPoint_mem_of_index Z'
    change μ' (genericPoint Y') ∈ U at h
    rw [map_genericPoint_of_isDominant] at h
    change μ (genericPoint Y) ∈ U
    rw [map_genericPoint_of_isDominant]; exact h))))) Z'

private theorem evFF_transferFF (μ : Y ⟶ X) (μ' : Y' ⟶ X) [IsDominant μ] [IsDominant μ']
    (e : X.functionField ≃+* Y.functionField) (U : X.Opens)
    (σ : ToType ((rationalFunctionsPresheaf Y).obj (op (μ ⁻¹ᵁ U))))
    (Z' : {Z : irreducibleComponents Y' // componentGenericPoint Y' Z ∈ μ' ⁻¹ᵁ U})
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ μ ⁻¹ᵁ U}) :
    evFF (transferFF μ μ' e U σ) Z' = functionFieldMap μ' (e.symm (evFF σ Z)) := by
  rw [show transferFF μ μ' e U σ = ofFF (μ' ⁻¹ᵁ U) (functionFieldMap μ' (e.symm (evFF σ Z))) by
    funext Z''
    simp only [transferFF]
    rw [index_eq (topIndex Y _) Z]]
  exact evFF_ofFF _ _ _

private theorem eq_of_evFF_eq {W : Y.Opens}
    {φ ψ : ToType ((rationalFunctionsPresheaf Y).obj (op W))}
    (h : ∀ Z, evFF φ Z = evFF ψ Z) : φ = ψ := by
  funext Z
  rw [← ofFF_evFF φ Z, ← ofFF_evFF ψ Z, h Z]

private theorem genericPoint_mem_preimage_of_index (μ : Y ⟶ X) [IsDominant μ] {U : X.Opens}
    (Z : {Z : irreducibleComponents Y // componentGenericPoint Y Z ∈ μ ⁻¹ᵁ U}) :
    genericPoint X ∈ U := by
  have h := genericPoint_mem_of_index Z
  change μ (genericPoint Y) ∈ U at h
  rwa [map_genericPoint_of_isDominant] at h

private theorem genericPoint_mem_preimage (μ : Y ⟶ X) [IsDominant μ] {U : X.Opens}
    (h : genericPoint X ∈ U) : genericPoint Y ∈ μ ⁻¹ᵁ U := by
  change μ (genericPoint Y) ∈ U
  rwa [map_genericPoint_of_isDominant]

private theorem transferFF_mem (μ : Y ⟶ X) (μ' : Y' ⟶ X) [IsDominant μ]
    [IsDominant μ'] (e : X.functionField ≃+* Y.functionField)
    (he : ∀ g, e g = functionFieldMap μ g) (G : Divisor Y) (G' : Divisor Y')
    (h : ∀ U, MMP.Intersection.multiplierIdealSections μ G U ⊆
      MMP.Intersection.multiplierIdealSections μ' G' U) (U : X.Opens)
    (σ : G.divisorialSubmodule (μ ⁻¹ᵁ U)) :
    transferFF μ μ' e U σ.1 ∈ G'.divisorialSubmodule (μ' ⁻¹ᵁ U) := by
  by_cases hU : genericPoint X ∈ U
  · let Z := topIndex Y (genericPoint_mem_preimage μ hU)
    let Z' := topIndex Y' (genericPoint_mem_preimage μ' hU)
    rw [mem_divisorialSubmodule_iff_mem_multiplierIdealSections μ' G' U _ Z'
      (e.symm (evFF σ.1 Z)) (evFF_transferFF μ μ' e U σ.1 Z' Z).symm]
    refine h U ((mem_divisorialSubmodule_iff_mem_multiplierIdealSections μ G U _ Z
      (e.symm (evFF σ.1 Z)) ?_).1 σ.2)
    rw [← he, RingEquiv.apply_symm_apply]
  · intro E hE
    exact absurd (genericPoint_mem_preimage_of_index μ'
      ⟨E.component, E.componentGenericPoint_mem_of_nonempty hE⟩) hU

/-- The components over `U` of `pushforwardHomOfLE`. -/
private noncomputable def pushforwardHomOfLEApp (μ : Y ⟶ X) (μ' : Y' ⟶ X) [IsDominant μ]
    [IsDominant μ'] (e : X.functionField ≃+* Y.functionField)
    (he : ∀ g, e g = functionFieldMap μ g) (G : Divisor Y) (G' : Divisor Y')
    (h : ∀ U, MMP.Intersection.multiplierIdealSections μ G U ⊆
      MMP.Intersection.multiplierIdealSections μ' G' U) (U : X.Opensᵒᵖ) :
    ((Scheme.Modules.pushforward μ).obj G.divisorialSheaf).val.obj U ⟶
      ((Scheme.Modules.pushforward μ').obj G'.divisorialSheaf).val.obj U :=
  ConcreteCategory.ofHom
    { toFun := fun σ => ⟨transferFF μ μ' e U.unop σ.1, transferFF_mem μ μ' e he G G' h U.unop σ⟩
      map_add' := fun a b => Subtype.ext (eq_of_evFF_eq fun Z' => by
        let Z := topIndex Y (genericPoint_mem_preimage μ (genericPoint_mem_preimage_of_index μ' Z'))
        change evFF (transferFF μ μ' e U.unop (a.1 + b.1)) Z' =
          evFF (transferFF μ μ' e U.unop a.1 + transferFF μ μ' e U.unop b.1) Z'
        rw [evFF_add, evFF_transferFF μ μ' e _ _ Z' Z, evFF_transferFF μ μ' e _ _ Z' Z,
          evFF_transferFF μ μ' e _ _ Z' Z, evFF_add, map_add, map_add])
      map_smul' := fun r a => Subtype.ext (eq_of_evFF_eq fun Z' => by
        have hX := genericPoint_mem_preimage_of_index μ' Z'
        let Z := topIndex Y (genericPoint_mem_preimage μ hX)
        change evFF (transferFF μ μ' e U.unop (μ.app U.unop r •
            (show ToType ((rationalFunctionsPresheaf Y).obj (op (μ ⁻¹ᵁ U.unop))) from a.1))) Z' =
          evFF (μ'.app U.unop r • transferFF μ μ' e U.unop a.1) Z'
        rw [evFF_smul, evFF_transferFF μ μ' e _ _ Z' Z, evFF_transferFF μ μ' e _ _ Z' Z,
          evFF_smul,
          ← functionFieldMap_germ' μ U.unop hX (genericPoint_mem_preimage μ hX)
            (show Γ(X, U.unop) from r),
          ← functionFieldMap_germ' μ' U.unop hX (genericPoint_mem_preimage μ' hX)
            (show Γ(X, U.unop) from r),
          ← he, map_mul e.symm, RingEquiv.symm_apply_apply, map_mul]) }

/-- The morphism `μ_*𝒪_Y(G) ⟶ μ'_*𝒪_{Y'}(G')` which is the identity on rational functions, when
the sections of the first are among those of the second. -/
private noncomputable def pushforwardHomOfLE (μ : Y ⟶ X) (μ' : Y' ⟶ X) [IsDominant μ]
    [IsDominant μ'] (e : X.functionField ≃+* Y.functionField)
    (he : ∀ g, e g = functionFieldMap μ g) (G : Divisor Y) (G' : Divisor Y')
    (h : ∀ U, MMP.Intersection.multiplierIdealSections μ G U ⊆
      MMP.Intersection.multiplierIdealSections μ' G' U) :
    (Scheme.Modules.pushforward μ).obj G.divisorialSheaf ⟶
      (Scheme.Modules.pushforward μ').obj G'.divisorialSheaf :=
  ⟨{ app U := pushforwardHomOfLEApp μ μ' e he G G' h U
     naturality := fun {U V} i => by
      ext a
      refine Subtype.ext (eq_of_evFF_eq fun Z' => ?_)
      have hX := genericPoint_mem_preimage_of_index μ' Z'
      change evFF (transferFF μ μ' e V.unop
          ((rationalFunctionsPresheaf Y).map ((Opens.map μ.base).op.map i) a.1)) Z' =
        evFF ((rationalFunctionsPresheaf Y').map ((Opens.map μ'.base).op.map i)
          (transferFF μ μ' e U.unop a.1)) Z'
      rw [evFF_map, evFF_transferFF μ μ' e _ _ Z' (topIndex Y (genericPoint_mem_preimage μ hX)),
        evFF_transferFF μ μ' e _ _ _ (topIndex Y (genericPoint_mem_preimage μ (i.unop.le hX))),
        evFF_map]
      rfl }⟩

private theorem transferFF_transferFF (μ : Y ⟶ X) (μ' : Y' ⟶ X) [IsDominant μ] [IsDominant μ']
    (e : X.functionField ≃+* Y.functionField) (he : ∀ g, e g = functionFieldMap μ g)
    (e' : X.functionField ≃+* Y'.functionField) (he' : ∀ g, e' g = functionFieldMap μ' g)
    (U : X.Opens) (σ : ToType ((rationalFunctionsPresheaf Y).obj (op (μ ⁻¹ᵁ U)))) :
    transferFF μ' μ e' U (transferFF μ μ' e U σ) = σ := by
  refine eq_of_evFF_eq fun Z => ?_
  have hX := genericPoint_mem_preimage_of_index μ Z
  let Z' := topIndex Y' (genericPoint_mem_preimage μ' hX)
  rw [evFF_transferFF μ' μ e' U _ Z Z', evFF_transferFF μ μ' e U σ Z' Z, ← he',
    RingEquiv.symm_apply_apply, ← he, RingEquiv.apply_symm_apply]

/-- **Push-forwards of divisorial sheaves are determined by their sections.** If `μ_*𝒪_Y(G)` and
`μ'_*𝒪_{Y'}(G')` have the same sections in `K(X)` over every open, for birational `μ`, `μ'`, then
they are isomorphic `𝒪_X`-modules. -/
private theorem nonempty_iso_pushforward_of_multiplierIdealSections_eq (μ : Y ⟶ X)
    (μ' : Y' ⟶ X) [IsDominant μ] [IsDominant μ'] (hμ : Function.Bijective (functionFieldMap μ))
    (hμ' : Function.Bijective (functionFieldMap μ')) (G : Divisor Y) (G' : Divisor Y')
    (h : MMP.Intersection.multiplierIdealSections μ G =
      MMP.Intersection.multiplierIdealSections μ' G') :
    Nonempty ((Scheme.Modules.pushforward μ).obj G.divisorialSheaf ≅
      (Scheme.Modules.pushforward μ').obj G'.divisorialSheaf) := by
  let e := RingEquiv.ofBijective (functionFieldMap μ) hμ
  let e' := RingEquiv.ofBijective (functionFieldMap μ') hμ'
  have he : ∀ g, e g = functionFieldMap μ g := fun _ => rfl
  have he' : ∀ g, e' g = functionFieldMap μ' g := fun _ => rfl
  refine ⟨{ hom := pushforwardHomOfLE μ μ' e he G G' (fun U => h ▸ subset_rfl)
            inv := pushforwardHomOfLE μ' μ e' he' G' G (fun U => h ▸ subset_rfl)
            hom_inv_id := ?_
            inv_hom_id := ?_ }⟩
  · refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext a
    exact Subtype.ext (transferFF_transferFF μ μ' e he e' he' U a.1)
  · refine Scheme.Modules.hom_ext _ _ fun U => ?_
    ext a
    exact Subtype.ext (transferFF_transferFF μ' μ e' he' e he U a.1)

end PushforwardIso

end NadelTransfer

/-! ### Perturbing a relatively ample `ℝ`-divisor -/

/-- If every integral divisor is Cartier, every `ℝ`-divisor is a real combination of Cartier
divisors. -/
public theorem isCartierCombination_of_forall_isCartier {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] (hCart : ∀ E : Divisor X, E.IsCartier) (E : RDivisor X) :
    MMP.Flips.IsCartierCombination E := by
  classical
  let e := E.support.equivFin
  refine ⟨E.support.card, fun j => E (e.symm j),
    fun j => Finsupp.single (e.symm j : MMP.Mori.PrimeDivisor X) (1 : ℤ), fun j => hCart _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : E.support => E p • MMP.Mori.DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : MMP.Mori.PrimeDivisor X) (1 : ℤ))),
    Finset.sum_coe_sort E.support (fun p => E p • MMP.Mori.DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single E]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [MMP.Mori.DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

/-- The coefficient at `Q` of `∑_{P ∈ S} t P • (-P)` is `-t Q`, if `t` vanishes off `S`. -/
public theorem sum_smul_neg_single_apply {X : Scheme.{0}} (S : Finset (MMP.Mori.PrimeDivisor X))
    (t : MMP.Mori.PrimeDivisor X → ℝ) (ht : ∀ P ∉ S, t P = 0) (Q : MMP.Mori.PrimeDivisor X) :
    (∑ P : S, t P.1 • (-(Finsupp.single P.1 (1 : ℝ)) : RDivisor X)) Q = -t Q := by
  classical
  rw [Finsupp.finset_sum_apply]
  by_cases hQ : Q ∈ S
  · rw [Finset.sum_eq_single ⟨Q, hQ⟩]
    · simp
    · intro b _ hb
      have : b.1 ≠ Q := fun h => hb (Subtype.ext h)
      simp [Finsupp.single_apply, this]
    · simp
  · rw [ht Q hQ, neg_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : b.1 ≠ Q := fun h => hQ (h ▸ b.2)
    simp [Finsupp.single_apply, this]

/-- If `M - wD` perturbed by a small multiple of the components of `wD` is relatively ample, then
so is `M - D'` for a `ℚ`-divisor `D'` supported on the components of `wD`. -/
public theorem isRelativelyAmple_sub_of_isRelativelyAmple_add_sum_smul {X Z : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {g : X ⟶ Z} {M : Divisor X}
    {wD : RDivisor X} {D' : MMP.Mori.QDivisor X} (hD'0 : ∀ P, wD.coeff P = 0 → D'.coeff P = 0)
    (hamp : MMP.Flips.IsRelativelyAmple g (Divisor.toRDivisor M - wD +
      ∑ P : wD.support, (((D'.coeff P.1 : ℚ) : ℝ) - wD.coeff P.1) •
        (-(Finsupp.single P.1 (1 : ℝ)) : RDivisor X))) :
    MMP.Flips.IsRelativelyAmple g
      (MMP.Mori.QDivisor.toRDivisor (Divisor.toQDivisor M - D')) := by
  classical
  have ht : ∀ P ∉ wD.support, ((D'.coeff P : ℚ) : ℝ) - wD.coeff P = 0 := fun P hP => by
    have hw0 : wD.coeff P = 0 := Finsupp.notMem_support_iff.1 hP
    simp [hw0, hD'0 P hw0]
  convert hamp using 1
  refine Finsupp.ext fun Q => ?_
  have hL : (MMP.Mori.QDivisor.toRDivisor (Divisor.toQDivisor M - D')) Q =
      ((((M.coeff Q : ℤ) : ℚ) - D'.coeff Q : ℚ) : ℝ) := by
    have h := MMP.Mori.QDivisor.coeff_toRDivisor (Divisor.toQDivisor M - D') Q
    rwa [MMP.Mori.DivisorWithCoeffs.coeff_sub, Divisor.coeff_toQDivisor] at h
  have hM : (Divisor.toRDivisor M) Q = ((M.coeff Q : ℤ) : ℝ) := Divisor.coeff_toRDivisor M Q
  rw [Finsupp.add_apply, sum_smul_neg_single_apply wD.support
    (fun P => ((D'.coeff P : ℚ) : ℝ) - wD.coeff P) ht Q, Finsupp.sub_apply, hL, hM,
    show wD Q = wD.coeff Q from rfl]
  push_cast
  ring

end Helpers

/-- **Nadel vanishing for real divisors.** Let `X` be a smooth projective variety over `ℂ`
(structure morphism `sX`), `D` an `ℝ`-divisor on `X` with effective Weil `ℝ`-divisor `wD`, and
`M` an integral divisor with `M - D` ample. Let `J = 𝒥(X, D)` be computed on a log resolution
`μ : Y ⟶ X` of `D`, with `J = μ_*𝒪_Y(G)`, let `K` be a canonical divisor of `X` and `(K + M)_Y`
the pull-back of `K + M` to `Y`. Then `Hⁱ(X, μ_*𝒪_Y(G + (K + M)_Y)) = 0` for every `i > 0`; this
sheaf is `𝒥(X, D) ⊗ 𝒪_X(K + M)`. -/
@[mmp "lem_ami_nadel_divisor"]
public theorem IsMultiplierIdealOn.isZero_rightDerived_pushforward_divisorialSheaf
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [MMP.Mori.IsVariety ℂ sX] (hXs : MMP.Mori.IsSmoothScheme sX)
    (hXp : IsProjectiveMorphism sX)
    {D : RCartierDivisor X} {wD : RDivisor X} (hw : IsWeilRDivisorOf D wD)
    (hD : WeilRDivisor.IsEffective wD) {M : Divisor X}
    (hMD : MMP.Flips.IsRelativelyAmple sX (Divisor.toRDivisor M - wD))
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {Y : Scheme.{0}} {μ : Y ⟶ X} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsDominant μ] {J : X.Opens → Set X.functionField} (hJ : IsMultiplierIdealOn sX D μ J)
    {G : Divisor Y} (hG : J = multiplierIdealSections μ G)
    (hKMμ : ∀ C : irreducibleComponents Y, μ (MMP.Mori.componentGenericPoint Y C) ∉ (K + M).supp)
    {KMμ : Divisor Y} (hKM : (K + M).IsPullback μ hKMμ KMμ) {i : ℕ} (hi : 0 < i) :
    IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).obj
      ((Scheme.Modules.pushforward μ).obj (G + KMμ).divisorialSheaf)) := by
  classical
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := inferInstance
  haveI : IsProper sX := isProper_of_isProjectiveMorphism sX hXp
  haveI : LocallyOfFiniteType sX := hXv.toLocallyOfFiniteType
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hBn := nadel_isNormalVariety_id_spec
  have hCart : ∀ E : Divisor X, E.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hXs
  obtain ⟨δ, hδ, hδamp⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX
    (𝟙 (Spec (.of ℂ))) hXn hBn sX (Category.comp_id _) hMD
    (fun P : wD.support => (-(Finsupp.single P.1 (1 : ℝ)) : RDivisor X))
    fun _ => isCartierCombination_of_forall_isCartier hCart _
  obtain ⟨D', hD'0, hD'bd, -, hD'adj⟩ :=
    exists_qDivisor_perturbation_isMultiplierIdeal sX hXs hw hD hδ
  have hD'nn : ∀ P, 0 ≤ D'.coeff P := fun P => by exact_mod_cast (hD P).trans (hD'bd P).1
  have hamp := hδamp (fun P => ((D'.coeff P.1 : ℚ) : ℝ) - wD.coeff P.1) fun P => by
    have := hD'bd P.1
    exact abs_sub_lt_iff.2 ⟨by linarith [this.2], by linarith [this.1]⟩
  have hND : (Divisor.toQDivisor M - D').HasRelativelyAmpleMultiple sX := by
    obtain ⟨m, hm, L, hLeq, hLc, hLa⟩ := MMP.Mori.QDivisor.isAmple_of_isRelativelyAmple
      (isRelativelyAmple_sub_of_isRelativelyAmple_add_sum_smul hD'0 hamp)
    exact ⟨m, hm, L, hLc, hLeq, nadel_isRelativelyAmple_of_isAmple_of_isAffine sX hLc hLa⟩
  obtain ⟨Y₀, μ₀, J₀, hJ₀⟩ := (MMP.Fourfold.isReducedAdjointIdealOn_operations sX).1 0 D' hXn hXs
    (nadel_isReducedSNC_zero hXs) hD'nn
    (nadel_containsNoStratum_zero (nadel_genericPoint_notMem_supp _))
  obtain ⟨-, -, -, -, -, hlog₀, i1, i2, i3, i4, hY₀, hμ₀, hDp, Γ, E, F, hΓ, hE, hF, hJ₀eq⟩ :=
    id hJ₀
  haveI := i1
  haveI := i2
  haveI := i3
  haveI := i4
  haveI : IsProper μ₀ := hlog₀.isProper
  haveI : CompactSpace Y₀ := QuasiCompact.compactSpace_of_compactSpace μ₀
  have hJmi : IsMultiplierIdeal sX D J := ⟨Y, μ, hJ⟩
  have hJJ₀ : J = J₀ := (existsUnique_isMultiplierIdeal sX hXs D).unique hJmi
    (hD'adj Y₀ μ₀ J₀ hJ₀)
  have hMc : (K + M).IsCartier := hCart _
  have hMμ₀ := MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant μ₀ (K + M)
  obtain ⟨Mμ₀, hpb₀⟩ := hMc.exists_isPullback hMμ₀
  have hvan := (MMP.Fourfold.isReducedAdjointIdealOn_restriction_vanishing sX sX hXp 0 D' μ₀ J₀
    hJ₀ _ hJ₀eq).1 M (hCart M) hND n K hK (K + M) hMc
    (by rw [add_zero]) hMμ₀ Mμ₀ hpb₀ i hi
  have hsec := NadelTransfer.multiplierIdealSections_add_pullback_congr hMc hKM hpb₀
    (hG.symm.trans (hJJ₀.trans hJ₀eq))
  obtain ⟨e⟩ := NadelTransfer.nonempty_iso_pushforward_of_multiplierIdealSections_eq μ μ₀
    hJ.1.2.1.functionFieldMap_bijective hμ₀.functionFieldMap_bijective _ _ hsec
  exact IsZero.of_iso hvan
    (((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived i).mapIso e)

end MMP.Intersection

end
