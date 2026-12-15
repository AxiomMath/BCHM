module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Compactification.DivisorClosure
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.MMP.MinimalModel.QFactorialSmallCrepantModel
public import MMP.AlgebraicGeometry.Morphisms.Birational.SmallOntoQFactorialIso
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExists

/-!
# `ℚ`-factorial klt compactifications

Let `n` be a natural number such that log terminal models exist in dimension `n`, that is,
`BCHM.ExistenceOfLogTerminalModels n` holds. Let `U` be a normal quasi-projective complex variety,
`π : X ⟶ U` a projective morphism from a `ℚ`-factorial variety `X` of dimension `n`, and `(X, Δ)` a
klt pair. Then `π` extends to a projective morphism `π̄ : X̄ ⟶ Ū` of normal projective varieties:
`ι : U ⟶ Ū` and `j : X ⟶ X̄` are open immersions with `π̄ ∘ j = ι ∘ π` and `j(X) = π̄⁻¹(ι(U))`, the
variety `X̄` is `ℚ`-factorial, and `(X̄, Δ̄)` is klt, where `Δ̄` is the closure of `Δ` in `X̄`.

The proof starts from a klt compactification `X₁ ⟶ Ū` of `π`, takes a `ℚ`-factorial model
`y : Ỹ ⟶ X₁` which is small and crepant over the klt open set, and observes that `y` is an
isomorphism over `j₁(X) ≅ X` because `X` is already `ℚ`-factorial.

## Main results

* `BCHM.exists_qFactorial_kltCompactification`: the `ℚ`-factorial klt compactification of a
  projective morphism from a `ℚ`-factorial klt pair, assuming the existence of log terminal
  models in dimension `n`.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, as in
`BCHM.ExistenceOfLogTerminalModels`. All morphisms are morphisms over `ℂ`: `π ≫ sU = sX`,
`ι ≫ sŪ = sU` and `π̄ ≫ sŪ = sX̄`; then `j ≫ sX̄ = sX` follows from `j ≫ π̄ = π ≫ ι`.

The pair `(X, Δ)` being klt is `Flips.IsKawamataLogTerminal sX n K Δ` for a canonical divisor `K`
of `X`. That predicate contains that `X` is a normal variety, that `Δ` is a boundary (so `(X, Δ)`
is a log pair, `BCHM.IsLogPair`), that `K + Δ` is `ℝ`-Cartier, and, through `K` being a canonical
divisor for dimension `n`, that `dim X = n`. On `X̄` the klt condition is asked for some canonical
divisor `K̄` of `X̄`. The scheme-theoretic properties under which these predicates are stated
(integral, locally Noetherian, normal, quasi-compact, locally of finite type) are hypotheses on `X`
and part of the conclusion for `X̄`; they are implied by `X` and `X̄` being normal varieties,
quasi-projective resp. projective.

The condition `j(X) = π̄⁻¹(ι(U))` is the equality of open subsets
`j.opensRange = π̄ ⁻¹ᵁ ι.opensRange`, and the closure `Δ̄` is
`Mori.DivisorWithCoeffs.closure j Δ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §2.4
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips MMP.Fourfold

section Aux

/-- An isomorphism is projective. -/
private theorem isProjective_of_isIso'' {Y Z : Scheme.{0}} (e : Y ⟶ Z) [IsIso e] :
    IsGrothendieckProjective e := by
  obtain ⟨E, h1, h2, h3, i, hi, hie⟩ := AlgebraicGeometry.isProjective_id Z
  haveI := hi
  exact ⟨E, h1, h2, h3, e ≫ i, inferInstance, by rw [Category.assoc, hie, Category.comp_id]⟩

private theorem toRationalMap_ofIso'' {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).toRationalMap = f.toRationalMap := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨⊤, dense_univ, le_rfl, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, Scheme.PartialIso.ofIso, Iso.trans_hom, asIso_hom,
    Iso.symm_hom, Category.assoc, Scheme.toIso_inv_ι, Category.comp_id]
  rfl

private theorem symm_ofIso'' {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.PartialIso.ofIso (asIso f)).symm = Scheme.PartialIso.ofIso (asIso (inv f)) := by
  refine Scheme.PartialIso.ext _ _ rfl rfl ?_
  ext1
  simp [Scheme.PartialIso.ofIso, Scheme.PartialIso.symm]

private theorem isInverse_of_isIso'' {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] :
    MMP.Mori.RationalMap.IsInverse f.toRationalMap (inv f).toRationalMap := by
  refine ⟨Scheme.PartialIso.ofIso (asIso f), toRationalMap_ofIso'' f, ?_⟩
  rw [symm_ofIso'']
  exact toRationalMap_ofIso'' (inv f)

private theorem isSeparated_terminal_of'' {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) : IsSeparated (X ↘ ⊤_ Scheme) := by
  haveI := hX.1.toIsSeparated
  rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- The pull-back of a divisor along the identity is the divisor itself. -/
private theorem isPullback_id'' {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] (M : Divisor X)
    (hB : ∀ Z : irreducibleComponents X, (𝟙 X : X ⟶ X) (componentGenericPoint X Z) ∉ M.supp) :
    M.IsPullback (𝟙 X) hB M := by
  intro U φ hφ E hE
  have hmem := E.map_componentGenericPoint_mem (𝟙 X) hE
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hmem (hB E.component)
    (isGenericPoint_componentGenericPoint X E.component).mem
  rw [pullbackComponent_eq hB hφ hmem (isGenericPoint_componentGenericPoint X E.component).mem a
    ha]
  rw [hφ E hE, PrimeDivisor.ord_eq_ordUnit]
  congr 1
  ext
  change (φ : RationalFunctions X) E.component = _
  rw [← ha]
  unfold stalkToRationalFunctions
  simp [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

/-- An `ℝ`-divisor pulled back along the identity. -/
private theorem isRCartierPullback_id'' {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier)
    {D : RDivisor X} (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    IsRCartierPullback (𝟙 X) D D :=
  ⟨m, r, L, L, hL, hD, fun j => ⟨fun Z =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 X) (L j) Z,
    isPullback_id'' (L j) _⟩, hD⟩

/-- **Klt along a proper birational morphism under which `K + Δ` is a pull-back.** -/
private theorem isKawamataLogTerminal_transformDivisor_of_isRCartierPullback'
    {Y Z U' : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    {π : Y ⟶ U'} {πZ : Z ⟶ U'} (hπ : IsGrothendieckProjective π)
    (hπZ : IsGrothendieckProjective πZ)
    (q : Y ⟶ Z) (hqs : q ≫ sZ = sY) (hqp : IsGrothendieckProjective q)
    (hqb : IsBirationalMorphism q) (hqπ : q ≫ πZ = π) {n : ℕ} {K : Divisor Y} {Δ : RDivisor Y}
    (hΔ : IsKawamataLogTerminal sY n K Δ) (hZ : IsNormalVariety ℂ sZ) {D' : RDivisor Z}
    (hpb : IsRCartierPullback q D' (Divisor.toRDivisor K + Δ)) :
    IsKawamataLogTerminal sZ n (Mori.RationalMap.transformDivisor q.toRationalMap K)
      (Mori.RationalMap.transformDivisor q.toRationalMap Δ) := by
  classical
  have hY : IsNormalVariety ℂ sY := hΔ.1.isNormalVariety
  have hYq : IsNormalVariety ℂ (q ≫ sZ) := hqs ▸ hY
  haveI : IsProper q := hqp.isProper
  haveI : IsProper πZ := hπZ.isProper
  haveI : IsDominant q := hqb.isDominant
  haveI := isSeparated_terminal_of'' hZ
  have hover : MMP.Flips.RationalMap.IsOver π πZ q.toRationalMap := by
    rw [MMP.Flips.RationalMap.IsOver, ← hqπ, Scheme.Hom.toRationalMap,
      ← Scheme.RationalMap.compHom_toRationalMap]
    rfl
  have hcodim := RationalMap.isMorphismInCodimOne_of_isOver hY π πZ q.toRationalMap hover
  have hnotinv : ∀ F, ¬ RationalMap.IsInverseExceptional q.toRationalMap F := by
    intro F hF
    obtain ⟨E, hE, -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hZ hYq hqb F
    exact hF E ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q E F).2 hE)
  have hpush : Mori.RationalMap.transformDivisor q.toRationalMap
      (Divisor.toRDivisor K + Δ) = D' :=
    transformDivisor_of_isRCartierPullback hZ hYq hqb hpb
  obtain ⟨m, r, L, L', hL, hD', hpbj, hG⟩ := hpb
  have hL' : ∀ j, (L' j).IsCartier := fun j => (hpbj j).choose_spec.isCartier (hL j)
  have hid : IsRCartierPullback (𝟙 Y) (Divisor.toRDivisor K + Δ) (Divisor.toRDivisor K + Δ) :=
    isRCartierPullback_id'' hL' hG
  have hcr : IsCommonResolution sY sZ q.toRationalMap (𝟙 Y) q :=
    { isNormalVariety := by rw [Category.id_comp]; exact hY
      isGrothendieckProjective_fst := AlgebraicGeometry.isProjective_id Y
      isBirationalMorphism_fst := isBirationalMorphism_of_isIso _
      isGrothendieckProjective_snd := hqp
      isBirationalMorphism_snd := hqb
      comp_eq_comp := by rw [Category.id_comp]; exact hqs
      exists_isInverse_compHom := by
        refine ⟨Scheme.Hom.toRationalMap (𝟙 Y), ?_, ?_⟩
        · simpa using isInverse_of_isIso'' (𝟙 Y)
        · rw [Scheme.Hom.toRationalMap, Scheme.Hom.toRationalMap,
            ← Scheme.RationalMap.compHom_toRationalMap]
          simp }
  have hnp : MMP.BCHM.RationalMap.IsNonPositive sY sZ π πZ q.toRationalMap
      (Divisor.toRDivisor K + Δ) := by
    refine ⟨⟨hπ, hπZ, hqb, hover, hcodim, hnotinv⟩, Y, 𝟙 Y, q, hcr, inferInstance, inferInstance,
      Divisor.toRDivisor K + Δ, Divisor.toRDivisor K + Δ, hid, ?_, by simp, ?_⟩
    · rw [hpush]
      exact ⟨m, r, L, L', hL, hD', hpbj, hG⟩
    · intro P hP
      simp at hP
  exact MMP.BCHM.RationalMap.IsNonPositive.isKawamataLogTerminal_transformDivisor hnp hΔ hZ

/-- **Klt transports along an isomorphism.** -/
private theorem isKawamataLogTerminal_of_isIso' {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ]
    (e : X ⟶ Z) [IsIso e] (hes : e ≫ sZ = sX) (hZ : IsNormalVariety ℂ sZ) {n : ℕ}
    {K : Divisor X} {Δ : RDivisor X} (hΔ : IsKawamataLogTerminal sX n K Δ) :
    IsKawamataLogTerminal sZ n (Mori.RationalMap.transformDivisor e.toRationalMap K)
      (Mori.RationalMap.transformDivisor e.toRationalMap Δ) := by
  have hc : IsCartierCombination (Divisor.toRDivisor K + Δ) := hΔ.2.2.1
  haveI : IsDominant e := inferInstance
  haveI : IsDominant (inv e) := inferInstance
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback (inv e) hc
  have hGc : IsCartierCombination G :=
    Helpers_lem_bcv_scaling_step_resolution.isCartierCombination_of_isRCartierPullback hG
  obtain ⟨G', hG', -⟩ := existsUnique_isRCartierPullback e hGc
  have h1 := IsRCartierPullback.comp hG hG'
  rw [IsIso.hom_inv_id] at h1
  obtain ⟨m, r, L, hL, hKΔ⟩ := hc
  have hKΔ' : Divisor.toRDivisor K + Δ = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hKΔ
  have h2 := isRCartierPullback_id'' hL hKΔ'
  obtain rfl := IsRCartierPullback.eq (𝟙 X) h1 h2
  exact isKawamataLogTerminal_transformDivisor_of_isRCartierPullback' (π := e) (πZ := 𝟙 Z)
    (isProjective_of_isIso'' e) (AlgebraicGeometry.isProjective_id Z) e hes
    (isProjective_of_isIso'' e) (isBirationalMorphism_of_isIso e) (Category.comp_id e) hΔ hZ hG'

private theorem mapPrimeDivisors_apply_eq_zero'' {X Y : Scheme.{0}} {R : Type*}
    [AddCommMonoid R]
    {φ : Mori.PrimeDivisor X → Option (Mori.PrimeDivisor Y)} {Q : Mori.PrimeDivisor Y}
    (h : ∀ E, φ E ≠ some Q) (D : DivisorWithCoeffs R X) :
    (DivisorWithCoeffs.mapPrimeDivisors φ D) Q = 0 := by
  classical
  simp only [DivisorWithCoeffs.mapPrimeDivisors, Finsupp.liftAddHom_apply, Finsupp.sum,
    Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun E _ => ?_
  rcases hφ : φ E with _ | Q'
  · simp
  · have hne : Q' ≠ Q := fun hQ => h E (hφ.trans (congrArg some hQ))
    simp [Finsupp.single_apply, hne]

/-- The coefficient of the closure of a divisor along the closure of a prime divisor. -/
private theorem coeff_closure_of_genericPoint_eq' {X Y : Scheme.{0}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (j : X ⟶ Y) [IsOpenImmersion j] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) {P' : Mori.PrimeDivisor X} {P : Mori.PrimeDivisor Y}
    (h : j P'.genericPoint = P.genericPoint) : (DivisorWithCoeffs.closure j D) P = D P' := by
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j P' P).2 h)
    (fun E' hE' => ?_) D
  have h' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j E' P).1 hE'
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (j.isOpenEmbedding.injective (h'.trans h.symm))

/-- The closure of a divisor has coefficient zero along a prime divisor missing the image. -/
private theorem coeff_closure_eq_zero' {X Y : Scheme.{0}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] (j : X ⟶ Y) [IsOpenImmersion j] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) {P : Mori.PrimeDivisor Y}
    (h : ∀ P' : Mori.PrimeDivisor X, j P'.genericPoint ≠ P.genericPoint) :
    (DivisorWithCoeffs.closure j D) P = 0 :=
  mapPrimeDivisors_apply_eq_zero'' (fun E hE => h E
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff j E P).1 hE)) D

/-- Derive the standard instances from a normal variety. -/
local macro "var_inst " hX:ident sX:term:max : tactic =>
  `(tactic| (
    haveI := ($hX).1.toIsIntegral
    haveI := ($hX).2
    haveI := ($hX).1.toLocallyOfFiniteType
    haveI := ($hX).1.toQuasiCompact
    haveI := LocallyOfFiniteType.isLocallyNoetherian $sX
    haveI := QuasiCompact.compactSpace_of_compactSpace $sX
    haveI := ($hX).1.toIsSeparated
    haveI := isSeparated_terminal_of'' $hX))

/-- A prime divisor lying over a prime divisor is a strict transform. -/
private theorem coeff_birationalInverseTransform_of_map_eq'' {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X}
    (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) :
    (birationalInverseTransform f hf D) Q = D P := by
  var_inst hX sX
  haveI := hZ.1.toIsIntegral
  haveI := hZ.1.toIsSeparated
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hZ
  have h1 := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hZ.1 hf h
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq h1 (fun Q' hQ' => ?_) D
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hQ').symm.trans
      (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf h1))

/-- A prime divisor not lying over a prime divisor has no coefficient in a strict transform. -/
private theorem coeff_birationalInverseTransform_of_forall_ne'' {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X}
    (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor Z}
    (h : ∀ P : Mori.PrimeDivisor X, f Q.genericPoint ≠ P.genericPoint)
    {R : Type*} [AddCommMonoid R] (D : DivisorWithCoeffs R X) :
    (birationalInverseTransform f hf D) Q = 0 := by
  var_inst hX sX
  haveI := hZ.1.toIsIntegral
  haveI := hZ.1.toIsSeparated
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := isSeparated_terminal_of'' hZ
  refine mapPrimeDivisors_apply_eq_zero'' (fun P hP => h P ?_) D
  exact map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP

/-- **The strict transform of the closure of a divisor is its closure.** -/
private theorem birationalInverseTransform_closure_eq
    {X Y X0 : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {s0 : X0 ⟶ Spec (.of ℂ)} [IsReduced X]
    (hYv : IsNormalVariety ℂ sY) (hX0v : IsNormalVariety ℂ s0)
    (y : Y ⟶ X0) (hys : y ≫ s0 = sY) [IsProper y] (hyb : IsBirationalMorphism y)
    (j0 : X ⟶ X0) [IsOpenImmersion j0] (j : X ⟶ Y) [IsOpenImmersion j] (hjw : j ≫ y = j0)
    (hrange : ∀ t : Y, y t ∈ Set.range j0 → t ∈ Set.range j) (Δ : RDivisor X) :
    birationalInverseTransform y hyb (DivisorWithCoeffs.closure j0 Δ) =
      DivisorWithCoeffs.closure j Δ := by
  classical
  var_inst hYv sY
  var_inst hX0v s0
  have hYX0 : IsNormalVariety ℂ (y ≫ s0) := by rw [hys]; exact hYv
  refine Finsupp.ext fun P => ?_
  by_cases hA : ∃ P' : Mori.PrimeDivisor X, j P'.genericPoint = P.genericPoint
  · obtain ⟨P', hP'⟩ := hA
    change (birationalInverseTransform y hyb (DivisorWithCoeffs.closure j0 Δ)) P =
      (DivisorWithCoeffs.closure j Δ) P
    rw [coeff_closure_of_genericPoint_eq' j Δ hP']
    set R := OpenWeilRestriction.primeDivisorMap j0 P' with hR
    have hRη : R.genericPoint = j0 P'.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap j0 P'
    have hyR : y P.genericPoint = R.genericPoint := by
      rw [← hP', hRη, ← hjw, Scheme.Hom.comp_apply]
    rw [coeff_birationalInverseTransform_of_map_eq'' hX0v hYX0 hyb hyR,
      coeff_closure_of_genericPoint_eq' j0 Δ hRη.symm]
  · push Not at hA
    change (birationalInverseTransform y hyb (DivisorWithCoeffs.closure j0 Δ)) P =
      (DivisorWithCoeffs.closure j Δ) P
    rw [coeff_closure_eq_zero' j Δ hA]
    by_cases hB : ∃ R : Mori.PrimeDivisor X0, y P.genericPoint = R.genericPoint
    · obtain ⟨R, hR⟩ := hB
      rw [coeff_birationalInverseTransform_of_map_eq'' hX0v hYX0 hyb hR]
      refine coeff_closure_eq_zero' j0 Δ fun P'' hP'' => ?_
      have hmem : y P.genericPoint ∈ Set.range j0 := ⟨P''.genericPoint, by rw [hP'', hR]⟩
      obtain ⟨P', hP'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff j P).2
        (hrange _ hmem)
      exact hA P' (by
        rw [← hP']; exact (OpenWeilRestriction.genericPoint_primeDivisorMap j P').symm)
    · push Not at hB
      exact coeff_birationalInverseTransform_of_forall_ne'' hX0v hYX0 hyb hB _

/-- The restriction to `j₀(X)` of the closure of a divisor is its push-forward along the
isomorphism `X ⟶ j₀(X)`. -/
private theorem restrictOpen_closure_eq_transformDivisor' {X X0 : Scheme.{0}} [IsReduced X]
    [IsSeparated (X0 ↘ ⊤_ Scheme)] (j0 : X ⟶ X0)
    [IsOpenImmersion j0] (U0 : X0.Opens) [IsSeparated (U0.toScheme ↘ ⊤_ Scheme)]
    (e : X ⟶ U0.toScheme) [IsIso e] (he : e ≫ U0.ι = j0) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) :
    DivisorWithCoeffs.restrictOpen U0 (DivisorWithCoeffs.closure j0 D) =
      Mori.RationalMap.transformDivisor e.toRationalMap D := by
  refine Finsupp.ext fun P' => ?_
  change (DivisorWithCoeffs.restrictOpen U0 (DivisorWithCoeffs.closure j0 D)).coeff P' =
    (DivisorWithCoeffs.closure e D) P'
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  set Q := OpenWeilRestriction.primeDivisorMap (inv e) P' with hQ
  have hQη : Q.genericPoint = (inv e) P'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap (inv e) P'
  have heQ : e Q.genericPoint = P'.genericPoint := by
    rw [hQη, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  have hPη : (OpenWeilRestriction.primeDivisorMap U0.ι P').genericPoint = U0.ι P'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap U0.ι P'
  rw [coeff_closure_of_genericPoint_eq' e D heQ]
  exact coeff_closure_of_genericPoint_eq' j0 D (P' := Q)
    (P := OpenWeilRestriction.primeDivisorMap U0.ι P')
    (Eq.trans (by rw [← he, Scheme.Hom.comp_apply, heQ]) hPη.symm)

/-- A klt pair for one canonical divisor is klt for any other canonical divisor. -/
private theorem isKawamataLogTerminal_of_isCanonicalDivisor' {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : IsNormalVariety ℂ sX) {n : ℕ} {K K' : Divisor X}
    {D : RDivisor X} (hK : K.IsCanonicalDivisor sX n) (hK' : K'.IsCanonicalDivisor sX n)
    (h : IsKawamataLogTerminal sX n K D) : IsKawamataLogTerminal sX n K' D := by
  obtain ⟨ω', hω0', hω'⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK'
  have e' : divisorOfForm ω' = K' := DivisorWithCoeffs.ext' hω'
  have hlin := MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hX hK (m := 1) hω0'
  rw [e', one_smul] at hlin
  obtain ⟨χ, hχ⟩ := hlin
  obtain ⟨m, r, L, hLc, hsum⟩ := h.2.2.1
  have hsum' : Divisor.toRDivisor K + D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hsum
  have hK'eq : K' = K + principalDivisor χ := by rw [← hχ]; abel
  have hc : IsCartierCombination (Divisor.toRDivisor K' + D) := by
    refine ⟨m + 1, Fin.cons 1 r, Fin.cons (principalDivisor χ) L, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using Divisor.isCartier_principalDivisor χ
      · simpa using hLc i
    · have : Divisor.toRDivisor K' + D = ∑ j : Fin (m + 1),
          (Fin.cons (1 : ℝ) r : Fin (m + 1) → ℝ) j •
            Divisor.toRDivisor ((Fin.cons (principalDivisor χ) L : Fin (m + 1) → Divisor X) j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, one_smul]
        rw [← hsum', hK'eq, map_add]
        abel
      simpa only [toRDivisor_eq_mapCoeffs] using this
  exact ⟨h.1, hK', hc, fun F hF b hb => h.2.2.2 F hF b
    (Helpers_lem_bcv_non_klt_centres_strata.isLogDiscrepancy_of_canonical_aux hK h.2.2.1 hb)⟩

section QFactorial

variable {V X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] (f : V ⟶ X) [IsOpenImmersion f]

/-- The restriction of a Cartier divisor along a dominant open immersion is Cartier. -/
private theorem isCartier_comapDomain'' [IsDominant f] {D : Divisor X} (h : D.IsCartier) :
    Divisor.IsCartier (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap f) D
      (OpenWeilRestriction.primeDivisorMap_injective f).injOn) := by
  intro x
  obtain ⟨W, hxW, φ, hφ⟩ := h (f x)
  obtain ⟨g, hg, hφg⟩ := MMP.Positivity.exists_ord_eq_of_units φ
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap f)).2 hg)
  refine ⟨f ⁻¹ᵁ W, hxW, φ', fun E hE => ?_⟩
  have hP : ((OpenWeilRestriction.primeDivisorMap f E).support ∩ W).Nonempty := by
    rw [← MMP.Mori.PrimeDivisor.genericPoint_mem_iff]
    exact (congrArg (· ∈ W) (OpenWeilRestriction.genericPoint_primeDivisorMap f E)).mpr
      ((E.genericPoint_mem_iff _).2 hE)
  change D (OpenWeilRestriction.primeDivisorMap f E) = _
  rw [show D (OpenWeilRestriction.primeDivisorMap f E) = D.coeff _ from rfl, hφ _ hP, hφg, hφ',
    MMP.Positivity.ord_functionFieldMap_of_isIso f E _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- `ℚ`-factoriality passes to a normal variety open-immersed in a `ℚ`-factorial one. -/
private theorem isQFactorial_comp_of_isOpenImmersion'' {sX : X ⟶ Spec (.of ℂ)}
    (hV : IsNormalVariety ℂ (f ≫ sX)) (h : MMP.Fourfold.IsQFactorial sX) :
    MMP.Fourfold.IsQFactorial (f ≫ sX) := by
  haveI : IsDominant f := MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion f
  refine ⟨hV, fun D => ?_⟩
  obtain ⟨m, hm, hmD⟩ := h.2 (Finsupp.mapDomain (OpenWeilRestriction.primeDivisorMap f) D)
  refine ⟨m, hm, ?_⟩
  have := isCartier_comapDomain'' f hmD
  rwa [Finsupp.comapDomain_smul _ _ (OpenWeilRestriction.primeDivisorMap_injective f).injOn,
    Finsupp.comapDomain_mapDomain _ (OpenWeilRestriction.primeDivisorMap_injective f)] at this

end QFactorial

end Aux

/-- Derive the standard instances from a normal variety. -/
local macro "var_inst " hX:ident sX:term:max : tactic =>
  `(tactic| (
    haveI := ($hX).1.toIsIntegral
    haveI := ($hX).2
    haveI := ($hX).1.toLocallyOfFiniteType
    haveI := ($hX).1.toQuasiCompact
    haveI := LocallyOfFiniteType.isLocallyNoetherian $sX
    haveI := QuasiCompact.compactSpace_of_compactSpace $sX
    haveI := ($hX).1.toIsSeparated
    haveI := isSeparated_terminal_of'' $hX))

/-- **`ℚ`-factorial klt compactification.** Suppose that log terminal models exist in dimension
`n`, that is, `ExistenceOfLogTerminalModels n` holds. Let `U` be a normal quasi-projective complex
variety, `π : X ⟶ U` a projective morphism over `ℂ` from a `ℚ`-factorial variety `X`, and `(X, Δ)`
klt with respect to a canonical divisor `K` of `X` of dimension `n`. Then there are an open
immersion `ι : U ⟶ Ū` over `ℂ` into a normal projective variety `Ū`, a `ℚ`-factorial normal
projective variety `X̄` with a projective morphism `π̄ : X̄ ⟶ Ū` over `ℂ`, and an open immersion
`j : X ⟶ X̄` with `j ≫ π̄ = π ≫ ι` and `j(X) = π̄⁻¹(ι(U))`, such that `(X̄, Δ̄)` is klt for some
canonical divisor of `X̄`, where `Δ̄ = DivisorWithCoeffs.closure j Δ` is the closure of `Δ` in
`X̄`. -/
@[mmp "thm_bqp_klt_compactification_qfactorial"]
public theorem exists_qFactorial_kltCompactification {n : ℕ}
    (hC : ExistenceOfLogTerminalModels n)
    {U : Scheme.{0}} (sU : U ⟶ Spec (.of ℂ)) [IsNormal U]
    (hU : Mori.IsQuasiProjectiveVariety ℂ sU)
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (sX : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType sX] (hXQ : IsQFactorial sX)
    (π : X ⟶ U) (hπ : IsGrothendieckProjective π) (hπs : π ≫ sU = sX)
    (K : Divisor X) (Δ : RDivisor X) (hK : IsKawamataLogTerminal sX n K Δ) :
    ∃ (Ubar : Scheme.{0}) (sUbar : Ubar ⟶ Spec (.of ℂ)) (ι : U ⟶ Ubar) (_ : IsOpenImmersion ι),
      Mori.IsNormalVariety ℂ sUbar ∧ Mori.IsProjectiveVariety ℂ sUbar ∧ ι ≫ sUbar = sU ∧
      ∃ (Xbar : Scheme.{0}) (_ : IsIntegral Xbar) (_ : IsLocallyNoetherian Xbar)
        (_ : IsNormal Xbar) (_ : CompactSpace Xbar) (sXbar : Xbar ⟶ Spec (.of ℂ))
        (_ : LocallyOfFiniteType sXbar) (πbar : Xbar ⟶ Ubar) (j : X ⟶ Xbar)
        (_ : IsOpenImmersion j),
        Mori.IsProjectiveVariety ℂ sXbar ∧ IsQFactorial sXbar ∧
        IsGrothendieckProjective πbar ∧ πbar ≫ sUbar = sXbar ∧
        j ≫ πbar = π ≫ ι ∧ j.opensRange = πbar ⁻¹ᵁ ι.opensRange ∧
        ∃ Kbar : Divisor Xbar,
          IsKawamataLogTerminal sXbar n Kbar (DivisorWithCoeffs.closure j Δ) := by
  classical
  have hXn : IsNormalVariety ℂ sX := hK.1.isNormalVariety
  obtain ⟨Ubar, sUbar, ι, hιo, hUbN, hUbP, hιs, X1, hX1I, hX1LN, hX1N, hX1C, s1, hX1LF, π1, j1,
    hj1, hX1v, hX1P, hπ1, hπ1s, hj1π, hrange1, K1, hK1⟩ :=
    hC.exists_kltCompactification sU hU sX π hπ hπs K Δ hK
  haveI := hιo
  haveI := hj1
  haveI := hX1I
  haveI := hX1LN
  haveI := hX1N
  haveI := hX1C
  haveI := hX1LF
  var_inst hX1v s1
  let V : X1.Opens := j1.opensRange
  haveI hne : Nonempty V := ⟨⟨j1 (Classical.arbitrary X), ⟨_, rfl⟩⟩⟩
  let e : X ⟶ V.toScheme := j1.isoOpensRange.hom
  haveI : IsIso e := inferInstance
  have he : e ≫ V.ι = j1 := Scheme.Hom.isoOpensRange_hom_ι j1
  have hVv : IsNormalVariety ℂ (V.ι ≫ s1) := hX1v.restrictOpen V
  var_inst hVv (V.ι ≫ s1)
  have hes : e ≫ V.ι ≫ s1 = sX := by
    rw [← Category.assoc, he, ← hπ1s, ← Category.assoc, hj1π, Category.assoc, hιs, hπs]
  have hkltV := isKawamataLogTerminal_of_isIso' e hes hVv hK
  have hK1V : Divisor.IsCanonicalDivisor (V.ι ≫ s1) n (K1.restrictOpen V) :=
    Divisor.IsCanonicalDivisor.restrictOpen hX1v hK1.2.1 V
  set Δ1 : RDivisor X1 := DivisorWithCoeffs.closure j1 Δ with hΔ1
  have hΔ1V : DivisorWithCoeffs.restrictOpen V Δ1 =
      Mori.RationalMap.transformDivisor e.toRationalMap Δ :=
    restrictOpen_closure_eq_transformDivisor' j1 V e he Δ
  have hkltV' : IsKawamataLogTerminal (V.ι ≫ s1) n (K1.restrictOpen V)
      (Δ1.restrictOpen V) := by
    rw [hΔ1V]
    exact isKawamataLogTerminal_of_isCanonicalDivisor' hVv hkltV.2.1 hK1V hkltV
  have hΔV : ∀ P : Mori.PrimeDivisor X1, Δ1.coeff P ≠ 0 → P.genericPoint ∈ V := by
    intro P hP
    by_contra hn
    apply hP
    refine coeff_closure_eq_zero' j1 Δ fun P' hP' => hn ?_
    rw [← hP']
    exact ⟨P'.genericPoint, rfl⟩
  obtain ⟨Y, hYI, hYLN, hYN, hYC, sY, hYLF, y, hys, hYp, hYQ, hyp, hyb, KY, Γ, hKYy, hkltY,
    hnefY, hΓ, hmaps, hpbY⟩ :=
    ExistenceOfLogTerminalModels.exists_isQFactorial_crepant_model hC s1 hX1P V K1 hK1.2.1 Δ1
      hΔV hkltV'
  haveI := hYI
  haveI := hYLN
  haveI := hYN
  haveI := hYC
  haveI := hYLF
  have hYv : IsNormalVariety ℂ sY := hkltY.1.isNormalVariety
  haveI : IsProper y := hyp.isProper
  haveI : IsDominant y := hyb.isDominant
  have hysurj : Function.Surjective y := by
    have h1 : Set.range y = Set.univ :=
      (y.isClosedMap.isClosed_range.closure_eq).symm.trans
        (DenseRange.closure_range (IsDominant.denseRange (f := y)))
    exact Set.range_eq_univ.mp h1
  haveI hneW : Nonempty (y ⁻¹ᵁ V) := by
    obtain ⟨u⟩ := hne
    obtain ⟨t, ht⟩ := hysurj u.1
    exact ⟨⟨t, by change y t ∈ V; rw [ht]; exact u.2⟩⟩
  have hWv : IsNormalVariety ℂ ((y ⁻¹ᵁ V).ι ≫ sY) := hYv.restrictOpen (y ⁻¹ᵁ V)
  var_inst hWv ((y ⁻¹ᵁ V).ι ≫ sY)
  have hyV : IsNormalVariety ℂ ((y ∣_ V) ≫ V.ι ≫ s1) := by
    have : (y ∣_ V) ≫ V.ι ≫ s1 = (y ⁻¹ᵁ V).ι ≫ sY := by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hys]
    rw [this]
    exact hWv
  have hQV : IsQFactorial (V.ι ≫ s1) := by
    have h1 : inv e ≫ sX = V.ι ≫ s1 := by
      rw [← hes, IsIso.inv_hom_id_assoc]
    have h2 := isQFactorial_comp_of_isOpenImmersion'' (inv e) (sX := sX) (by rw [h1]; exact hVv)
      hXQ
    rwa [h1] at h2
  have hzp : IsGrothendieckProjective (y ∣_ V) :=
    IsProjective.of_isPullback (isPullback_morphismRestrict y V) hyp
  have hzb : IsBirationalMorphism (y ∣_ V) := isBirationalMorphism_morphismRestrict hyb V
  have hP : ∀ P : Mori.PrimeDivisor (y ⁻¹ᵁ V).toScheme,
      ∃ Q : Mori.PrimeDivisor V.toScheme, Q.genericPoint = (y ∣_ V) P.genericPoint := by
    intro P
    set Q' := OpenWeilRestriction.primeDivisorMap (y ⁻¹ᵁ V).ι P with hQ'
    have hQ'η : Q'.genericPoint = (y ⁻¹ᵁ V).ι P.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap _ P
    have hmem : y Q'.genericPoint ∈ V := by
      rw [hQ'η]
      exact (P.genericPoint).2
    obtain ⟨R, hR⟩ := hmaps Q' hmem
    have hmem' : y Q'.genericPoint ∈ Set.range V.ι := by
      rw [Scheme.Opens.range_ι]; exact hmem
    obtain ⟨R', hR'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff V.ι R).2
      ((congrArg (· ∈ Set.range V.ι) hR).mpr hmem')
    refine ⟨R', V.ι.isOpenEmbedding.injective ?_⟩
    have h1 : V.ι R'.genericPoint = R.genericPoint := by
      rw [← hR']; exact (OpenWeilRestriction.genericPoint_primeDivisorMap V.ι R').symm
    have h2 : V.ι ((y ∣_ V) P.genericPoint) = y ((y ⁻¹ᵁ V).ι P.genericPoint) := by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rw [h1, h2, ← hQ'η]
    exact hR
  have hiso : IsIso (y ∣_ V) :=
    IsQFactorial.isIso_of_isBirationalMorphism hQV hyV hzp hzb hP
  haveI := hiso
  let W : Y.Opens := y ⁻¹ᵁ V
  let j : X ⟶ Y := e ≫ inv (y ∣_ V) ≫ W.ι
  haveI hjo : IsOpenImmersion j := inferInstance
  have hWw : W.ι ≫ y = (y ∣_ V) ≫ V.ι := (morphismRestrict_ι y V).symm
  have hjw : j ≫ y = j1 := by
    calc j ≫ y = e ≫ inv (y ∣_ V) ≫ (W.ι ≫ y) := by simp only [j, Category.assoc]
      _ = e ≫ V.ι := by rw [hWw, IsIso.inv_hom_id_assoc]
      _ = j1 := he
  have hrj : ∀ t : Y, y t ∈ Set.range j1 → t ∈ Set.range j := by
    rintro t ⟨x, hx⟩
    have htW : t ∈ (W : Set Y) := by
      change y t ∈ (V : Set X1)
      rw [← hx]
      exact ⟨x, rfl⟩
    obtain ⟨t', rfl⟩ : t ∈ Set.range W.ι := by rwa [Scheme.Opens.range_ι]
    refine ⟨x, ?_⟩
    have h1 : V.ι ((y ∣_ V) t') = V.ι (e x) := by
      rw [← Scheme.Hom.comp_apply, ← hWw, Scheme.Hom.comp_apply, ← hx, ← he,
        Scheme.Hom.comp_apply]
    have h2 : (y ∣_ V) t' = e x := V.ι.isOpenEmbedding.injective h1
    have h3 : (inv (y ∣_ V)) ((y ∣_ V) t') = t' := by
      rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
      rfl
    change W.ι (inv (y ∣_ V) (e x)) = _
    rw [← h2, h3]
  have hrange' : j.opensRange = (y ≫ π1) ⁻¹ᵁ ι.opensRange := by
    ext t
    have h1 : t ∈ j.opensRange ↔ y t ∈ Set.range j1 :=
      ⟨fun ⟨x, hx⟩ => ⟨x, by rw [← hjw, Scheme.Hom.comp_apply, hx]⟩, hrj t⟩
    have h2 : y t ∈ j1.opensRange ↔ y t ∈ (π1 ⁻¹ᵁ ι.opensRange) := by rw [hrange1]
    exact h1.trans h2
  have hjπ : j ≫ y ≫ π1 = π ≫ ι := by rw [← Category.assoc, hjw, hj1π]
  var_inst hUbN sUbar
  have hπbar : IsGrothendieckProjective (y ≫ π1) := MMP.isProjective_comp hyp hπ1
  have hπbs : (y ≫ π1) ≫ sUbar = sY := by rw [Category.assoc, hπ1s, hys]
  have hΓeq : Γ = DivisorWithCoeffs.closure j Δ := by
    rw [hΓ]
    exact birationalInverseTransform_closure_eq hYv hX1v y hys hyb j1 j hjw hrj Δ
  rw [hΓeq] at hkltY
  exact ⟨Ubar, sUbar, ι, hιo, hUbN, hUbP, hιs, Y, hYI, hYLN, hYN, hYC, sY, hYLF,
    y ≫ π1, j, hjo, hYp, hYQ, hπbar, hπbs, hjπ, hrange', KY, hkltY⟩

end MMP.BCHM
