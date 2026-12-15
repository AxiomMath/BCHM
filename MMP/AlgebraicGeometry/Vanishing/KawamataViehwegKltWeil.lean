module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Cohomology.ProperCoherentSections
public import MMP.AlgebraicGeometry.Vanishing.KawamataViehwegRoundUp
public import MMP.AlgebraicGeometry.Vanishing.KawamataViehwegBirational
public import MMP.AlgebraicGeometry.Positivity.Big.LimsupBigMultiple
public import MMP.AlgebraicGeometry.Positivity.Big.BigLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackFractional
public import MMP.AlgebraicGeometry.Singularities.KltRoundUpPushforward
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Positivity.BigPullbackBirational
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleLogResolution
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Divisor.PushforwardDivisorialSheafIso
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionAlgebraAux
public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Kawamata–Viehweg vanishing for Weil divisors on klt varieties

Let `X` be a normal projective variety over `ℂ` with canonical divisor `K`, and `(X, Θ)` a klt
pair, with `Θ` a `ℚ`-divisor and `K + Θ` `ℚ`-Cartier. Let `P` be a nef and big `ℚ`-Cartier
`ℚ`-divisor and `N` a Weil divisor with `N ∼_ℚ K + Θ + P`. Then `H^i(X, 𝒪_X(N)) = 0` for every
`i > 0`.

## Main results

* `subsingleton_cohomologyOverField_divisorialSheaf_of_isKawamataLogTerminal`: for a klt pair
  `(X, Θ)` on a normal projective variety `X` over `ℂ` with canonical divisor `K` such that `K + Θ`
  is `ℚ`-Cartier, a nef and big `ℚ`-Cartier `ℚ`-divisor `P` and a Weil divisor `N` with
  `N ∼_ℚ K + Θ + P`, `H^i(X, 𝒪_X(N)) = 0` for every `i > 0`.

## Implementation notes

Varieties over `ℂ` are schemes in universe `0`, with structure morphism `sX : X ⟶ Spec ℂ`. The klt
condition is `Flips.IsKawamataLogTerminal sX n K Θ`, where `n` is the dimension of `X` and `K` is a
canonical divisor; it includes that `X` is a normal variety, `Θ` is effective and `K + Θ` is
`ℝ`-Cartier. The `ℚ`-divisors `Θ` and `P` are `Mori.QDivisor`s, viewed as `ℝ`-divisors through
`Mori.QDivisor.toRDivisor`; `ℚ`-Cartier is `Mori.QDivisor.IsQCartier`. Nefness is
`Flips.IsRelativelyNef` over `Spec ℂ` and bigness is `Mori.RDivisor.IsBigOver` along `sX`. The
relation `N ∼_ℚ K + Θ + P` is `Mori.RDivisor.QLinearlyEquivalent`; since canonical divisors are
linearly equivalent, the choice of `K` does not matter. For an `𝒪_X`-module `ℱ`, `H^i(X, ℱ)` is
the `i`-th sheaf cohomology of `ℱ`, a `ℂ`-vector space through `sX`, and `𝒪_X(N)` is the
divisorial sheaf `Mori.Divisor.divisorialSheaf N`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Theorem 2.70
-/

open CategoryTheory AlgebraicGeometry
open scoped Stacks.SmallDerivedModel

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- A pull-back of a rational combination of Cartier divisors is a `ℚ`-divisor. -/
private theorem exists_qdivisor_isRCartierPullback
    {X W : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (g : W ⟶ X) [IsDominant g] {n : ℕ} (r : Fin n → ℚ) (L : Fin n → Divisor X)
    (hL : ∀ j, (L j).IsCartier) :
    ∃ Dq : QDivisor W, IsRCartierPullback g (∑ j, (r j : ℝ) • Divisor.toRDivisor (L j))
      (QDivisor.toRDivisor Dq) := by
  have hex : ∀ j, ∃ (hB : ∀ Z : irreducibleComponents W,
      g (componentGenericPoint W Z) ∉ (L j).supp) (L' : Divisor W), (L j).IsPullback g hB L' :=
    fun j => by
      have hB := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant g (L j)
      obtain ⟨L', h⟩ := (hL j).exists_isPullback hB
      exact ⟨hB, L', h⟩
  choose hB L' hpb using hex
  refine ⟨∑ j, r j • Divisor.toQDivisor (L' j), ⟨n, fun j => (r j : ℝ), L, L', hL, rfl,
    fun j => ⟨hB j, hpb j⟩, ?_⟩⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine DivisorWithCoeffs.ext' fun F => ?_
  rw [QDivisor.coeff_toRDivisor]
  have h1 := Divisor.coeff_toQDivisor (L' j) F
  have h2 := Divisor.coeff_toRDivisor (L' j) F
  rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h1 h2
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.smul_apply, smul_eq_mul, h1, h2]
  push_cast
  rfl

/-- The degree of a principal divisor along a proper curve is zero. -/
private theorem degreeOn_principalDivisor_eq_zero {k : Type} [Field k] {X : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)}
    [QuasiCompact sX] (C : ProperCurve sX) (φ : (RationalFunctions X)ˣ)
    (h : (principalDivisor φ).IsCartier) :
    (principalDivisor φ).degreeOn k sX C.ι C.dim_le h = 0 := by
  have := h.isInvertibleModule_divisorialSheaf
  have := (Divisor.isCartier_zero (X := X)).isInvertibleModule_divisorialSheaf
  have h1 : (principalDivisor φ).degreeOn k sX C.ι C.dim_le h =
      (0 : Divisor X).degreeOn k sX C.ι C.dim_le Divisor.isCartier_zero :=
    degreeOn_eq_of_iso k sX C.ι C.dim_le
      (Divisor.linearlyEquivalent_principalDivisor_zero φ).divisorialSheafIso
  rw [h1, Divisor.degreeOn_zero' k sX C.ι C.dim_le]

/-- Relative nefness is invariant under `ℚ`-linear equivalence. -/
private theorem isRelativelyNef_of_qLinearlyEquivalent {k : Type} [Field k] {X Y : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)}
    [QuasiCompact sX] {f : X ⟶ Y} {D D' : RDivisor X}
    (h : IsRelativelyNef k sX f D) (hD : D'.QLinearlyEquivalent D) :
    IsRelativelyNef k sX f D' := by
  obtain ⟨m, r, L, hL, hDeq, hnn⟩ := h
  obtain ⟨n, q, φ, hq⟩ := hD
  have hpc : ∀ i, (principalDivisor (φ i)).IsCartier := fun i =>
    Divisor.isCartier_principalDivisor (φ i)
  refine ⟨m + n, Fin.append r (fun i => (q i : ℝ)), Fin.append L (fun i => principalDivisor (φ i)),
    ?_, ?_, ?_⟩
  · intro j
    refine Fin.addCases (fun j => ?_) (fun i => ?_) j
    · simpa using hL j
    · simpa using hpc i
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← hDeq, ← hq]
    abel
  · intro C hC x hx
    obtain ⟨hL', d, hsum, hd, hxeq⟩ := hx
    have hzero : ∀ i, d (Fin.natAdd m i) = 0 := fun i => by
      have h1 := hd (Fin.natAdd m i)
      simp only [Fin.append_right] at h1
      rw [isCartierIntersectionNumber_iff_eq_degreeOn] at h1
      rw [h1]
      exact degreeOn_principalDivisor_eq_zero C (φ i) _
    refine hnn C hC x ⟨hL, fun j => d (Fin.castAdd n j), hDeq, fun j => ?_, ?_⟩
    · have := hd (Fin.castAdd n j)
      simpa using this
    · rw [hxeq, Fin.sum_univ_add]
      simp only [Fin.append_left, hzero, Int.cast_zero, mul_zero, Finset.sum_const_zero,
        add_zero]

/-- A `ℝ`-divisor `ℚ`-linearly equivalent to a `ℚ`-Cartier `ℚ`-divisor has a pull-back which is a
`ℚ`-divisor. -/
private theorem exists_qdivisor_isRCartierPullback_of_qLinearlyEquivalent
    {X W : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (g : W ⟶ X) [IsDominant g] {P : QDivisor X} (hP : P.IsQCartier) {D : RDivisor X}
    (hD : D.QLinearlyEquivalent (QDivisor.toRDivisor P)) :
    ∃ Dq : QDivisor W, IsRCartierPullback g D (QDivisor.toRDivisor Dq) := by
  obtain ⟨m, hm, hmP⟩ := hP.exists_pos
  obtain ⟨n, q, φ, hq⟩ := hD
  set C := hmP.toDivisor with hCdef
  have hCc : C.IsCartier := hmP.isCartier_toDivisor
  have hCP : Divisor.toQDivisor C = ((m : ℕ) : ℤ) • P := hmP.toQDivisor_toDivisor
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hPC : QDivisor.toRDivisor P = ((m : ℝ)⁻¹) • Divisor.toRDivisor C := by
    have h1 := congrArg QDivisor.toRDivisor hCP
    rw [QDivisor.toRDivisor_toQDivisor, map_zsmul] at h1
    rw [h1, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hmR, one_smul]
  obtain ⟨Dq, hDq⟩ := exists_qdivisor_isRCartierPullback g
    (Fin.cons ((m : ℚ)⁻¹) q : Fin (n + 1) → ℚ) (Fin.cons C (fun i => principalDivisor (φ i)))
    (by
      intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hCc
      · simpa using Divisor.isCartier_principalDivisor (φ i))
  refine ⟨Dq, ?_⟩
  convert hDq using 1
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  push_cast
  rw [← hPC, ← hq]
  abel

/-- A closed integral curve `i : C ⟶ Z` of a proper `ℂ`-scheme is, up to isomorphism over `Z`, the
proper curve `{x}⁻` of the image `x` of its generic point. -/
private theorem exists_properCurve_iso' {Z : Scheme.{0}} (sZ : Z ⟶ Spec (.of ℂ)) [IsProper sZ]
    {C : Scheme.{0}} (i : C ⟶ Z) [IsClosedImmersion i] [IsIntegral C]
    (hC : topologicalKrullDim C = 1) :
    ∃ (C' : ProperCurve sZ) (e : C ≅ C'.scheme), e.hom ≫ C'.ι = i := by
  set x := i (genericPoint C)
  have hcl : closure (Set.range i) = closure ({x} : Set Z) := by
    have h1 : Set.range i = i '' closure ({genericPoint C} : Set C) := by
      rw [(genericPoint_spec C).def, Set.image_univ]
    rw [h1, ← Set.image_singleton]
    exact (closure_image_closure i.continuous)
  have hker : i.ker = (curveSubschemeAtι x).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
    congr 1
    exact TopologicalSpace.Closeds.ext (by
      rw [TopologicalSpace.Closeds.coe_closure, TopologicalSpace.Closeds.coe_closure, hcl])
  haveI := IsClosedImmersion.isIso_lift (curveSubschemeAtι x) i hker.symm
  set e := IsClosedImmersion.lift (curveSubschemeAtι x) i hker.symm.le
  have he : e ≫ curveSubschemeAtι x = i := IsClosedImmersion.lift_fac _ _ _
  have hdim : topologicalKrullDim (curveSubschemeAt x) = 1 := by
    rw [← hC]
    exact ((Scheme.homeoOfIso (asIso e)).isHomeomorph.topologicalKrullDim_eq).symm
  exact ⟨⟨x, isProperCurve_of_isProper sZ hdim⟩, asIso e, he⟩

/-- Intersection numbers are unchanged by an isomorphism of curves over `Z`. -/
private theorem intersectionNumber_eq_of_iso_comp'' {Z : Scheme.{0}} [IsLocallyNoetherian Z]
    [IsNormal Z] (sZ : Z ⟶ Spec (.of ℂ)) [QuasiCompact sZ] {C C' : Scheme.{0}} (i : C ⟶ Z)
    (i' : C' ⟶ Z) [IsProper (i ≫ sZ)] [IsProper (i' ≫ sZ)] (hdim : topologicalKrullDim C ≤ 1)
    (hdim' : topologicalKrullDim C' ≤ 1) (e : C ≅ C') (he : e.hom ≫ i' = i) (D : QDivisor Z)
    (hD : D.IsQCartier) :
    D.intersectionNumber ℂ sZ i hdim hD = D.intersectionNumber ℂ sZ i' hdim' hD := by
  have := QuasiCompact.compactSpace_of_compactSpace sZ
  unfold QDivisor.intersectionNumber Divisor.degreeOn
  have := (QDivisor.isCartierDivisor_cartierIndex_smul hD).isCartier_toDivisor
    |>.isInvertibleModule_divisorialSheaf
  rw [MMP.Threefold.Resolution.degreeOn_eq_of_iso_comp ℂ sZ i i' hdim hdim' e he]

/-- A `ℚ`-divisor on a variety on which all `ℚ`-divisors are `ℚ`-Cartier which is nef as an
`ℝ`-divisor is nef. -/
private theorem isNef_of_isRelativelyNef_toRDivisor {W : Scheme.{0}} [IsLocallyNoetherian W]
    [IsNormal W] {sW : W ⟶ Spec (.of ℂ)} [IsProper sW] (hQ : ∀ D : QDivisor W, D.IsQCartier)
    {D : QDivisor W} (h : IsRelativelyNef ℂ sW sW (QDivisor.toRDivisor D)) :
    D.IsNef ℂ sW := by
  refine ⟨hQ D, fun C i _ _ _ hC => ?_⟩
  obtain ⟨C', e, he⟩ := exists_properCurve_iso' sW i hC
  rw [intersectionNumber_eq_of_iso_comp'' sW i C'.ι hC.le C'.dim_le e he D (hQ D)]
  obtain ⟨m, hm, hmD⟩ := (hQ D).exists_pos
  set E := hmD.toDivisor with hEdef
  have hEc : E.IsCartier := hmD.isCartier_toDivisor
  have hEq' : Divisor.toQDivisor E = ((m : ℕ) : ℤ) • D := hmD.toQDivisor_toDivisor
  have hEq : Divisor.toQDivisor E = (m : ℚ) • D := by
    rw [hEq', ← Int.cast_smul_eq_zsmul ℚ]; simp
  rw [QDivisor.intersectionNumber_eq_of_smul ℂ sW C'.ι C'.dim_le D (hQ D) hm E hEc hEq]
  have hnef := ((MMP.Flips.isRelativelyNef_iff_hasIntersectionNumber sW).1 h).2
  have hcontr : C'.IsContractedBy sW := fun x _ => Subsingleton.elim _ _
  have hmR : (m : ℝ) ≠ 0 := by positivity
  have hDE : QDivisor.toRDivisor D = ((m : ℝ)⁻¹) • Divisor.toRDivisor E := by
    have h1 := congrArg QDivisor.toRDivisor hEq
    rw [QDivisor.toRDivisor_toQDivisor] at h1
    have hcoef : ∀ F, (QDivisor.toRDivisor ((m : ℚ) • D)) F = (m : ℝ) * (QDivisor.toRDivisor D) F :=
      fun F => by
      have h3 := QDivisor.coeff_toRDivisor ((m : ℚ) • D) F
      have h2 := QDivisor.coeff_toRDivisor D F
      rw [DivisorWithCoeffs.coeff_apply] at h3 h2
      rw [h3, h2]
      simp [DivisorWithCoeffs.coeff_apply]
    rw [h1]
    refine Finsupp.ext fun F => ?_
    rw [Finsupp.smul_apply, hcoef F, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hmR, one_mul]
  have hx : MMP.Flips.HasIntersectionNumber sW (QDivisor.toRDivisor D) C'
      ((m : ℝ)⁻¹ * (E.degreeOn ℂ sW C'.ι C'.dim_le hEc : ℤ)) := by
    refine ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => E,
      ⟨fun _ => hEc, fun _ => E.degreeOn ℂ sW C'.ι C'.dim_le hEc, ?_, fun _ => ?_, ?_⟩⟩
    · simpa using hDE
    · exact (MMP.Flips.isCartierIntersectionNumber_iff_eq_degreeOn C' E hEc _).2 rfl
    · simp
  have := hnef C' hcontr _ hx
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) ≤ ((E.degreeOn ℂ sW C'.ι C'.dim_le hEc : ℤ) : ℝ) := by
    by_contra hneg
    rw [not_le] at hneg
    have : (m : ℝ)⁻¹ * ((E.degreeOn ℂ sW C'.ι C'.dim_le hEc : ℤ) : ℝ) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  have h3 : (0 : ℚ) ≤ ((E.degreeOn ℂ sW C'.ι C'.dim_le hEc : ℤ) : ℚ) := by exact_mod_cast h2
  exact div_nonneg h3 hmQ.le

/-- An exceptional prime divisor of a proper birational morphism is exceptional over the target. -/
private theorem isExceptionalPrimeDivisor_of_isExceptional
    {X W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} (hXn : IsNormalVariety ℂ sX)
    {g : W ⟶ X} [IsProper g] (hWn : IsNormalVariety ℂ (g ≫ sX))
    (hgb : IsBirationalMorphism g) {F : Mori.PrimeDivisor W}
    (hex : RationalMap.IsExceptional g.toRationalMap F) :
    IsExceptionalPrimeDivisor sX g F := by
  haveI := hXn.1.toIsIntegral
  haveI := hWn.1.toIsIntegral
  haveI := hXn.2
  haveI := hWn.2
  haveI := hXn.1.toLocallyOfFiniteType
  haveI : IsSeparated sX := hXn.1.toIsSeparated
  haveI : IsSeparated (X ↘ Limits.terminal Scheme) := by
    rw [show (X ↘ Limits.terminal Scheme) = sX ≫ (Spec (.of ℂ) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : LocallyOfFiniteType (g ≫ sX) := hWn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hXn hWn
    hgb F]
  have h2 := (MMP.Positivity.isExceptional_toRationalMap_iff (f := g) F).1 hex
  exact (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp h2) (g F.genericPoint)
    (subset_closure ⟨F.genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support F, rfl⟩)

/-- A prime divisor lying over a prime divisor is a strict transform. -/
private theorem coeff_birationalInverseTransform_of_map_eq' {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X}
    (hZ : IsNormalVariety ℂ (f ≫ sX)) [IsProper f] (hf : IsBirationalMorphism f)
    {Q : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (h : f Q.genericPoint = P.genericPoint) {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R X) :
    (birationalInverseTransform f hf D) Q = D P := by
  haveI := hX.1.toIsIntegral
  haveI := hX.1.toIsSeparated
  haveI := hZ.1.toIsIntegral
  haveI := hZ.1.toIsSeparated
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := hX.isSeparated.1
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := hZ.isSeparated.1
  have h1 := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hZ.1 hf h
  refine MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq h1 (fun Q' hQ' => ?_) D
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hQ').symm.trans
      (map_genericPoint_eq_of_transformPrimeDivisor_inverse hf h1))

/-- The components of the strict transform of `Θ` and the exceptional prime divisors are
components of the divisor `G` of a log resolution. -/
private theorem mem_support_of_isExceptional_or_mem_support_inverseTransformDivisor
    {X W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} (hXn : IsNormalVariety ℂ sX)
    {g : W ⟶ X} [IsProper g] (hWn : IsNormalVariety ℂ (g ≫ sX))
    (hgb : IsBirationalMorphism g) {Θ : RDivisor X} {G : Divisor W}
    (hGiff : ∀ P, G.coeff P = 1 ↔
      (birationalInverseTransform g hgb
        (Divisor.toRDivisor (MMP.Intersection.reducedDivisor Θ))).coeff P ≠ 0 ∨
        IsExceptionalPrimeDivisor sX g P)
    {F : Mori.PrimeDivisor W}
    (h : RationalMap.IsExceptional g.toRationalMap F ∨
      F ∈ (inverseTransformDivisor g Θ).support) :
    F ∈ G.support := by
  haveI := hXn.1.toIsIntegral
  haveI := hWn.1.toIsIntegral
  haveI := hXn.2
  haveI := hWn.2
  haveI := hXn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : LocallyOfFiniteType (g ≫ sX) := hWn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  have key : G.coeff F = 1 := by
    refine (hGiff F).2 ?_
    by_cases hex : IsExceptionalPrimeDivisor sX g F
    · exact Or.inr hex
    left
    rcases h with h | h
    · exact absurd (isExceptionalPrimeDivisor_of_isExceptional hXn hWn hgb h) hex
    obtain ⟨E, hEF, -, -⟩ :=
      Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
        hXn g hWn hgb F hex
    have hV : E.genericPoint ∈ biregularLocus g :=
      MMP.Spreading.mem_biregularLocus_of_coheight_le_one_of_isNormal g hgb
        E.coheight_genericPoint.le
    have hinv : inverseTransformPrimeDivisor g E = some F :=
      (MMP.ProgramBaseChange.inverseTransformPrimeDivisor_eq_some_iff' g E F).2 ⟨hV, hEF⟩
    have h2 : (inverseTransformDivisor g Θ) F = Θ E :=
      MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hinv (fun E' hE' =>
        AlgebraicGeometry.PrimeDivisor.genericPoint_injective
          (((MMP.ProgramBaseChange.inverseTransformPrimeDivisor_eq_some_iff' g E' F).1
            hE').2.symm.trans hEF)) Θ
    rw [Finsupp.mem_support_iff, h2] at h
    rw [DivisorWithCoeffs.coeff_apply,
      coeff_birationalInverseTransform_of_map_eq' hXn hWn hgb hEF]
    have h3 := MMP.Intersection.coeff_reducedDivisorOf Θ.support E
    have h4 : E ∈ Θ.support := Finsupp.mem_support_iff.2 h
    rw [if_pos h4] at h3
    change ((MMP.Intersection.reducedDivisor Θ).coeff E : ℝ) ≠ 0
    change ((MMP.Intersection.reducedDivisorOf Θ.support).coeff E : ℝ) ≠ 0
    rw [h3]
    norm_num
  rw [Finsupp.mem_support_iff]
  rw [DivisorWithCoeffs.coeff_apply] at key
  rw [key]
  exact one_ne_zero

/-- On an integral scheme, the restriction of the germ at the generic point of a section over `O`
to `𝒦_X(O)` is the image of the section. -/
private theorem rho_germ' {X : Scheme.{0}} [IsIntegral X] (O : X.Opens) (h : genericPoint X ∈ O)
    (s : Γ(X, O)) :
    restrictFunctionField X O (X.presheaf.germ O (genericPoint X) h s) =
      algebraMap Γ(X, O) _ s := by
  funext Z
  have hZ : componentGenericPoint X Z.1 ∈ O := Z.2
  have := Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    O s h Z.1 hZ
  change ((rationalFunctionsEquivFunctionField X).symm _ ) Z.1 = X.presheaf.germ O _ hZ s
  exact this

/-- The map of function fields of a dominant morphism is computed on germs at the generic point. -/
private theorem functionFieldMap_germ' {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (g : X ⟶ Y) [IsDominant g] (U : Y.Opens) (hU : genericPoint Y ∈ U)
    (hU' : genericPoint X ∈ g ⁻¹ᵁ U) (s : Γ(Y, U)) :
    functionFieldMap g (Y.presheaf.germ U (genericPoint Y) hU s) =
      X.presheaf.germ (g ⁻¹ᵁ U) (genericPoint X) hU' (g.app U s) := by
  have hg : g (genericPoint X) ∈ U := hU'
  rw [functionFieldMap, CommRingCat.comp_apply, TopCat.Presheaf.stalkCongr_hom]
  erw [TopCat.Presheaf.germ_stalkSpecializes_apply Y.presheaf hU _]
  erw [Scheme.Hom.germ_stalkMap_apply]

/-- `g_* 𝒪_W(M) ≅ 𝒪_X(N)` for a dominant morphism inducing an isomorphism of function fields,
once the sections agree. -/
private theorem nonempty_iso_pushforward_divisorialSheaf_of_forall_mem_iff
    {X W : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] (g : W ⟶ X) [IsDominant g]
    (hbij : Function.Bijective (functionFieldMap g)) (N : Divisor X) (M : Divisor W)
    (h : ∀ (U : X.Opens) (φ : X.functionField),
      restrictFunctionField X U φ ∈ N.divisorialSubmodule U ↔
        restrictFunctionField W (g ⁻¹ᵁ U) (functionFieldMap g φ) ∈
          M.divisorialSubmodule (g ⁻¹ᵁ U)) :
    Nonempty ((Scheme.Modules.pushforward g).obj M.divisorialSheaf ≅ N.divisorialSheaf) := by
  have hC : ∀ (V : X.Opens) (r : Γ(X, V)), ∃ c : X.functionField,
      restrictFunctionField X ((𝟙 X) ⁻¹ᵁ V) c =
        algebraMap Γ(X, (𝟙 X) ⁻¹ᵁ V) _ ((𝟙 X : X ⟶ X).app V r) ∧
      restrictFunctionField W (g ⁻¹ᵁ V)
        (RingEquiv.ofBijective _ hbij c) = algebraMap Γ(W, g ⁻¹ᵁ V) _ (g.app V r) := by
    intro V r
    by_cases hV : genericPoint X ∈ V
    · have hW : genericPoint W ∈ g ⁻¹ᵁ V := by
        change g (genericPoint W) ∈ V
        rwa [MMP.Positivity.map_genericPoint_eq_of_isDominant g]
      refine ⟨X.presheaf.germ V (genericPoint X) hV r, rho_germ' V hV r, ?_⟩
      change restrictFunctionField W (g ⁻¹ᵁ V)
        (functionFieldMap g (X.presheaf.germ V (genericPoint X) hV r)) = _
      rw [functionFieldMap_germ' g V hV hW r]
      exact rho_germ' _ hW _
    · have h1 : genericPoint W ∉ g ⁻¹ᵁ V := fun h => hV (by
        change g (genericPoint W) ∈ V at h
        rwa [MMP.Positivity.map_genericPoint_eq_of_isDominant g] at h)
      haveI := Helpers_lem_voc_section_algebra_non_positive.subsingleton_rationalFunctionsPresheaf_obj
        _ h1
      haveI := Helpers_lem_voc_section_algebra_non_positive.subsingleton_rationalFunctionsPresheaf_obj
        ((𝟙 X) ⁻¹ᵁ V) hV
      exact ⟨0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  obtain ⟨e⟩ := nonempty_iso_pushforward_divisorialSheaf
    (X := X) (Y := W) (S := X) (𝟙 X) g
    (MMP.Positivity.map_genericPoint_eq_of_isDominant g).symm N M
    (RingEquiv.ofBijective _ hbij) hC (fun V c => h V c)
  exact ⟨e.symm ≪≫ (Scheme.Modules.pushforwardId X).app _⟩

/-- Vanishing of the hypercohomology of `ℱ[0]` over `k` is vanishing of the sheaf cohomology. -/
private theorem subsingleton_derivedCohomologyOverField_iff_isZero' {k : Type} [Field k]
    {X : Scheme.{0}} (s : X ⟶ Spec (.of k)) (M : X.Modules) (m : ℕ) :
    Subsingleton (Stacks.Duality.derivedCohomologyOverField s
      ((DerivedCategory.singleFunctor X.Modules 0).obj M) (m : ℤ)) ↔
      Limits.IsZero ((Hfunctor X.ringCatSheaf ⊤ m).obj M) := by
  rw [← (Stacks.Duality.cohomologyOverFieldIsoDerivedCohomologyOverField k s M
      m).toLinearEquiv.toEquiv.subsingleton_congr,
    (cohomologyOverFieldAddEquivHgroup k s M m).toEquiv.subsingleton_congr]
  exact ⟨fun _ => AddCommGrpCat.isZero_of_subsingleton _, AddCommGrpCat.subsingleton_of_isZero⟩

/-- If `g_* M ≅ F` and the higher direct images of `M` along `g` vanish, then vanishing of
`H^i(W, M)` implies vanishing of `H^i(X, F)`. -/
private theorem subsingleton_cohomologyOverField_of_isZero_rightDerived
    {X W : Scheme.{0}} (sX : X ⟶ Spec (.of ℂ)) (g : W ⟶ X) (M : W.Modules) (F : X.Modules)
    (e : (Scheme.Modules.pushforward g).obj M ≅ F)
    (hR : ∀ q : ℕ, 0 < q → Limits.IsZero (((Scheme.Modules.pushforward g).rightDerived q).obj M))
    (i : ℕ)
    (hW : Subsingleton (Stacks.Duality.derivedCohomologyOverField (g ≫ sX)
      ((DerivedCategory.singleFunctor W.Modules 0).obj M) (i : ℤ))) :
    Subsingleton (cohomologyOverField ℂ sX F i) := by
  have hT := (subsingleton_derivedCohomologyOverField_iff_isZero' (g ≫ sX) M i).1 hW
  have h2 : Limits.IsZero ((Hfunctor X.ringCatSheaf ⊤ i).obj F) :=
    (hT.of_iso
      (Stacks.LeraySections.schemeCohomologyIsoOfVanishingHigherDirectImages g hR i).symm).of_iso
      ((Hfunctor X.ringCatSheaf ⊤ i).mapIso e.symm)
  rw [(cohomologyOverFieldAddEquivHgroup ℂ sX F i).toEquiv.subsingleton_congr]
  exact AddCommGrpCat.subsingleton_of_isZero h2

/-- A `ℚ`-divisor has an integral multiple. -/
private theorem exists_pos_smul_mem_range_toQDivisor' {Y : Scheme.{0}} (B : QDivisor Y) :
    ∃ m : ℕ, 0 < m ∧ ∃ B' : Divisor Y, Divisor.toQDivisor B' = ((m : ℤ) • B) := by
  refine ⟨∏ E ∈ B.support, (B E).den, Finset.prod_pos fun E _ => (B E).den_pos, ?_⟩
  refine (QDivisor.mem_range_toQDivisor_iff (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B)).mpr
    fun E => ?_
  by_cases hE : E ∈ B.support
  · obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun E => (B E).den) hE
    refine ⟨t * (B E).num, ?_⟩
    change (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B) E = _
    rw [Finsupp.smul_apply, ht, zsmul_eq_mul]
    push_cast
    rw [mul_comm ((B E).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
  · refine ⟨0, ?_⟩
    change (((∏ E ∈ B.support, (B E).den : ℕ) : ℤ) • B) E = _
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hE, smul_zero, Int.cast_zero]

/-- The degree identity on a smooth variety: if `A = M + B` as `ℚ`-divisors then
`deg_C 𝒪(A) = (M · C) + ∑ B_E deg_C 𝒪(E)`. -/
private theorem degreeOn_eq_intersectionNumber_add_sum {W : Scheme.{0}}
    {sW : W ⟶ Spec (.of ℂ)} [IsLocallyNoetherian W] [IsNormal W] [QuasiCompact sW]
    (hsm : IsSmoothScheme sW) (A : Divisor W) (M B : QDivisor W)
    (hAMB : Divisor.toQDivisor A = M + B) (C : ProperCurve sW) :
    (A.degreeOn ℂ sW C.ι C.dim_le (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm A) :
        ℚ) =
      M.intersectionNumber ℂ sW C.ι C.dim_le (MMP.Fourfold.isQCartier_of_isSmoothScheme hsm M) +
        ∑ E ∈ B.support, B E * (Divisor.degreeOn ℂ sW C.ι C.dim_le
          (Finsupp.single E 1)
            (MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hsm E) : ℚ) := by
  obtain ⟨m, hm, B', hB'⟩ := exists_pos_smul_mem_range_toQDivisor' B
  have hD : Divisor.toQDivisor ((m : ℤ) • A - B') = (m : ℚ) • M := by
    rw [map_sub, map_zsmul, hB', hAMB, smul_add, add_sub_cancel_right,
      ← Int.cast_smul_eq_zsmul ℚ]
    simp
  have hB'E : ∀ E, (B' E : ℚ) = m * B E := fun E => by
    have := congrArg (fun D : QDivisor W => D.coeff E) hB'
    simp only [Divisor.coeff_toQDivisor] at this
    refine this.trans ?_
    change (((m : ℤ) • B) E) = _
    rw [Finsupp.smul_apply, zsmul_eq_mul]
    push_cast
    rfl
  have hDc := MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm ((m : ℤ) • A - B')
  rw [QDivisor.intersectionNumber_eq_of_smul ℂ sW C.ι C.dim_le M _ hm _ hDc hD]
  let φ : Divisor W →+ ℤ :=
    { toFun := fun D => D.degreeOn ℂ sW C.ι C.dim_le
        (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D)
      map_zero' := Divisor.degreeOn_zero' ℂ sW C.ι C.dim_le
      map_add' := fun D D' => Divisor.degreeOn_add ℂ sW C.ι C.dim_le D D' _ _ }
  have hφ : ∀ D, D.degreeOn ℂ sW C.ι C.dim_le
      (MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D) = φ D := fun _ => rfl
  have hsupp : B'.support ⊆ B.support := fun E hE => by
    rw [Finsupp.mem_support_iff] at hE ⊢
    intro h0
    have := hB'E E
    rw [h0, mul_zero] at this
    exact hE (by exact_mod_cast this)
  have hB'sum : φ B' = ∑ E ∈ B.support, B' E * φ (Finsupp.single E 1) := by
    conv_lhs => rw [← Finsupp.sum_single B',
      Finsupp.sum_of_support_subset B' hsupp _ (fun _ _ => Finsupp.single_zero _)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [← Finsupp.smul_single_one, map_zsmul, smul_eq_mul]
  simp only [hφ]
  rw [map_sub, map_zsmul, hB'sum, smul_eq_mul]
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  simp only [hB'E]
  have : ∑ E ∈ B.support, (m : ℚ) * B E * (φ (Finsupp.single E 1) : ℚ) =
      m * ∑ E ∈ B.support, B E * (φ (Finsupp.single E 1) : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  field_simp
  ring

/-- If the fractional part of a rational number vanishes, it equals its round-up. -/
private theorem ceil_sub_self_eq_zero_of_fract_eq_zero {c : ℚ} (h : Int.fract c = 0) :
    (⌈c⌉ : ℚ) - c = 0 := by
  have h1 : c = (⌊c⌋ : ℚ) := by unfold Int.fract at h; linarith
  have h2 : ⌈c⌉ = ⌊c⌋ := by
    conv_lhs => rw [h1]
    exact Int.ceil_intCast _
  rw [h2]
  linarith

/-- A projective variety carries an ample Cartier divisor. -/
private theorem exists_isCartier_isAmple' {k : Type} [Field k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsProjectiveVariety k sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] :
    ∃ H : Divisor X, ∃ hH : H.IsCartier, H.IsAmple hH := by
  have hX := (AlgebraicGeometry.isProjectiveVariety_iff k sX).1 ‹_›
  haveI : IsIntegral X := hX.1.toIsIntegral
  obtain ⟨-, L, hLinv, hLamp⟩ :=
    Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective sX hX.2.isHQuasiProjective
  have hL : Stacks.Ample.IsAmple X L :=
    Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine sX L hLamp
  obtain ⟨I, hI, -, -, n, hn, ⟨eX⟩⟩ :=
    MMP.Threefold.Resolution.exists_isEffectiveCartierDivisor_of_isAmple L hL isClosed_empty
      (Set.notMem_empty (genericPoint X))
  obtain ⟨H, -, hHc, ⟨eH⟩, -⟩ :=
    MMP.Threefold.Resolution.exists_divisor_of_isEffectiveCartierDivisor I hI
  haveI := hHc.isInvertibleModule_divisorialSheaf
  exact ⟨H, hHc, (Stacks.RelativeVeryAmple.isAmple_congr _ _ (eX ≪≫ eH.symm)).mp
    (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple L n hn hL)⟩

/-- **Kawamata–Viehweg vanishing for Weil divisors on klt varieties.** Let `X` be a normal
projective variety over `ℂ` of dimension `n` with canonical divisor `K`, `Θ` a `ℚ`-divisor with
`(X, Θ)` klt and `K + Θ` `ℚ`-Cartier, `P` a nef and big `ℚ`-Cartier `ℚ`-divisor, and `N` a divisor
with `N ∼_ℚ K + Θ + P`. Then `H^i(X, 𝒪_X(N)) = 0` for every `i > 0`. -/
@[mmp "lem_bnv_kv_klt"]
public theorem subsingleton_cohomologyOverField_divisorialSheaf_of_isKawamataLogTerminal
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : Mori.IsProjectiveVariety ℂ sX) {n : ℕ} {K : Divisor X} {Θ P : QDivisor X}
    (hklt : IsKawamataLogTerminal sX n K (QDivisor.toRDivisor Θ))
    (hKΘ : (Divisor.toQDivisor K + Θ).IsQCartier)
    (hP : P.IsQCartier) (hPnef : IsRelativelyNef ℂ sX sX (QDivisor.toRDivisor P))
    (hPbig : (QDivisor.toRDivisor P).IsBigOver sX) {N : Divisor X}
    (hN : (Divisor.toRDivisor N).QLinearlyEquivalent
      (Divisor.toRDivisor K + QDivisor.toRDivisor Θ + QDivisor.toRDivisor P))
    (i : ℕ) (hi : 0 < i) :
    Subsingleton (cohomologyOverField ℂ sX N.divisorialSheaf i) := by
  classical
  haveI hXproj : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hX
  haveI hXvar : AlgebraicGeometry.IsVariety ℂ sX := hXproj.toIsVariety
  haveI : IsProper sX := isProper_of_isProjectiveMorphism sX hXproj.isProjective
  have hXn : IsNormalVariety ℂ sX := ⟨hXvar, inferInstance⟩
  have hXqp : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  obtain ⟨W, g, hlog, hgproj, hLN, hNW, hCW, -, -⟩ :=
    exists_isLogResolution_isRelativelyAmpleCartier_neg hXn hXqp (QDivisor.toRDivisor Θ)
  haveI := hLN
  haveI := hNW
  haveI := hCW
  obtain ⟨hlogvar, hWv, hsm, hgprop, hgb, G, hG01, hGiff, hGsnc⟩ := hlog
  haveI : AlgebraicGeometry.IsVariety ℂ (g ≫ sX) := hWv
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : IsProper g := hgprop
  haveI : IsDominant g := hgb.isDominant
  have hWn : IsNormalVariety ℂ (g ≫ sX) := ⟨hWv, hNW⟩
  obtain ⟨H, hHc, hHamp⟩ := exists_isCartier_isAmple' sX
  haveI := hHc.isInvertibleModule_divisorialSheaf
  have hgp : IsProjectiveMorphism g := isProjectiveMorphism_of_isQuasiProjective g H.divisorialSheaf
    hHamp (isQuasiProjective_of_isProjective hgproj)
  have hWp : IsProjectiveMorphism (g ≫ sX) := hgp.comp hXproj.isProjective
  haveI hWproj : AlgebraicGeometry.IsProjectiveVariety ℂ (g ≫ sX) := ⟨hWp⟩
  haveI : Smooth (g ≫ sX) := (isSmoothScheme_iff _).mp hsm
  haveI : IsSmoothVariety ℂ (g ≫ sX) := ⟨⟩
  haveI : LocallyOfFiniteType (g ≫ sX) := hWv.toLocallyOfFiniteType
  have hQW : ∀ D : QDivisor W, D.IsQCartier := MMP.Fourfold.isQCartier_of_isSmoothScheme hsm
  have hP'P : (Divisor.toRDivisor N - Divisor.toRDivisor K -
      QDivisor.toRDivisor Θ).QLinearlyEquivalent (QDivisor.toRDivisor P) := by
    obtain ⟨k, q, φ, h⟩ := hN
    exact ⟨k, q, φ, by rw [← h]; abel⟩
  have hP'nef := isRelativelyNef_of_qLinearlyEquivalent hPnef hP'P
  have hP'big : (Divisor.toRDivisor N - Divisor.toRDivisor K -
      QDivisor.toRDivisor Θ).IsBigOver sX :=
    RDivisor.IsBigOver.of_rLinearlyEquivalent hPbig (by
      obtain ⟨k, q, φ, h⟩ := hP'P
      exact ⟨k, fun i => (q i : ℝ), φ, h⟩)
  obtain ⟨Dq, hDq⟩ := exists_qdivisor_isRCartierPullback_of_qLinearlyEquivalent g hP hP'P
  have hDqnef' := IsRCartierPullback.isRelativelyNef_of_isRelativelyNef (k := ℂ)
    (U := Spec (.of ℂ)) (sY := g ≫ sX) (sZ := sX) (πY := g ≫ sX) (πZ := sX) (h := g) rfl rfl
    hDq hP'nef
  have hDqbig : (QDivisor.toRDivisor Dq).IsBigOver (g ≫ sX) :=
    RDivisor.IsBigOver.comp_of_isRCartierPullback (U := Spec (.of ℂ)) (sX := sX) (π := sX)
      hgproj hgb hP'big hDq
  have hDqnef : Dq.IsNef ℂ (g ≫ sX) := isNef_of_isRelativelyNef_toRDivisor hQW hDqnef'
  have hDqbigQ : Dq.IsBig ℂ (g ≫ sX) := QDivisor.isBig_of_isBigOver hDqbig
  set L : Divisor W := DivisorWithCoeffs.roundDown Dq with hLdef
  set Δ : QDivisor W := DivisorWithCoeffs.fract Dq with hΔdef
  have hLΔ : Divisor.toQDivisor L + Δ = Dq := by
    refine DivisorWithCoeffs.ext' fun F => ?_
    rw [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor, hLdef,
      DivisorWithCoeffs.coeff_roundDown, hΔdef, DivisorWithCoeffs.coeff_fract]
    exact Int.floor_add_fract _
  have hGsnc' : DivisorWithCoeffs.IsSNC (g ≫ sX) G := hGsnc.isSNC hWv hsm
  have hfract : ∀ F, Int.fract (Dq.coeff F) ≠ 0 → F ∈ G.support := by
    intro F hF
    have hFR : Int.fract ((QDivisor.toRDivisor Dq).coeff F) ≠ 0 := by
      rw [QDivisor.coeff_toRDivisor, ← Rat.cast_fract]
      exact_mod_cast hF
    exact mem_support_of_isExceptional_or_mem_support_inverseTransformDivisor hXn hWn hgb hGiff
      (IsRCartierPullback.isExceptional_or_mem_support_inverseTransformDivisor hXn hWn hgb hDq
        hFR)
  have hΔsnc : Δ.IsSNC (g ≫ sX) := by
    refine hGsnc'.of_support_subset fun F hF => hfract F ?_
    rw [Finsupp.mem_support_iff] at hF
    have h1 := DivisorWithCoeffs.coeff_fract Dq F
    rw [DivisorWithCoeffs.coeff_apply] at h1
    rw [← h1]
    exact hF
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXn hklt.2.1
  obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' hω
  obtain ⟨hKWc, hpush⟩ :=
    isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback hXn hω0 hklt.2.1 g hWn hgb
  have hi' : (0 : ℤ) < i := by exact_mod_cast hi
  have hvan :=
    MMP.Mori.subsingleton_derivedCohomologyOverField_divisorialSheaf_canonical_add_roundUp
      (g ≫ sX) hsm hKWc L Δ hΔsnc (hLΔ ▸ hDqnef) (hLΔ ▸ hDqbigQ) i hi'
  rw [hLΔ] at hvan
  set KW := divisorOfForm (pullbackRationalPluriForms sX g ω) with hKWdef
  set A : Divisor W := DivisorWithCoeffs.roundUp Dq with hAdef
  set B : QDivisor W := Divisor.toQDivisor A - Dq with hBdef
  have hBE : ∀ E, B E = (⌈Dq.coeff E⌉ : ℚ) - Dq.coeff E := fun E => by
    change B.coeff E = _
    rw [hBdef, DivisorWithCoeffs.coeff_sub, Divisor.coeff_toQDivisor, hAdef,
      DivisorWithCoeffs.coeff_roundUp]
  have hB0 : ∀ E, 0 ≤ B E := fun E => by
    rw [hBE]; linarith [Int.le_ceil (Dq.coeff E)]
  have hB1 : ∀ E, B E < 1 := fun E => by
    rw [hBE]; linarith [Int.ceil_lt_add_one (Dq.coeff E)]
  have hBsnc : B.IsSNC (g ≫ sX) := by
    refine hΔsnc.of_support_subset fun E hE => ?_
    rw [Finsupp.mem_support_iff] at hE ⊢
    intro h0
    apply hE
    rw [hBE]
    have h1 := DivisorWithCoeffs.coeff_fract Dq E
    have hf : Int.fract (Dq.coeff E) = 0 := by rw [← h1]; exact h0
    exact ceil_sub_self_eq_zero_of_fract_eq_zero hf
  have hDqrel : Dq.IsRelativelyNef (g ≫ sX) g :=
    MMP.Fourfold.QDivisor.isRelativelyNef_of_intersectionNumber_nonneg (g ≫ sX) hDqnef.1
      (fun C _ => hDqnef.2 C.scheme C.ι C.dim_eq)
  have hR : ∀ q : ℕ, 0 < q → Limits.IsZero
      (((Scheme.Modules.pushforward g).rightDerived q).obj (KW + A).divisorialSheaf) :=
    fun q hq => MMP.Mori.isZero_rightDerived_pushforward_canonical_add_of_isBirationalMorphism
      sX (g ≫ sX) hsm g rfl hgb A Dq hDqrel B hBsnc hB0 hB1
      (fun C _ => degreeOn_eq_intersectionNumber_add_sum hsm A Dq B (by rw [hBdef]; abel) C)
      KW hKWc hq
  have hru : DivisorWithCoeffs.roundUp (QDivisor.toRDivisor Dq) = A := by
    refine DivisorWithCoeffs.ext' fun F => ?_
    rw [DivisorWithCoeffs.coeff_roundUp, hAdef, DivisorWithCoeffs.coeff_roundUp,
      QDivisor.coeff_toRDivisor, Rat.ceil_cast]
  have hdesc := nonempty_iso_pushforward_divisorialSheaf_of_forall_mem_iff g
    hgb.functionFieldMap_bijective N (KW + A) (fun U φ => by
      have := IsKawamataLogTerminal.mem_divisorialSubmodule_iff_mem_canonical_add_roundUp hklt g
        hWn hgb hKWc hpush hDq U φ
      rwa [hru] at this)
  obtain ⟨e⟩ := hdesc
  exact subsingleton_cohomologyOverField_of_isZero_rightDerived sX g _ _ e hR i hvan

end MMP.BCHM
