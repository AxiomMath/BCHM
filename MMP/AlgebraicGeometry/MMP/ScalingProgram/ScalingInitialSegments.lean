module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceComposite
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.MMPWithScaling
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepPreservesDlt
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.ScaledAdjointNef
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.ScaledLogDiscrepancyMonotone
public import MMP.AlgebraicGeometry.Singularities.Dlt.DltLogCanonical
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LcBoundaryLowering
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NonPositiveOfLogDiscrepancy
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionComp
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp

/-!
# Initial segments of a minimal model program with scaling

Let `U` be a normal projective variety, `π : X ⟶ U` projective with `X` `ℚ`-factorial, `(X, Δ)` a
dlt pair and `C ≥ 0` an `ℝ`-divisor with `(X, Δ + C)` log canonical and `K_X + Δ + C` nef over
`U`. Let `(Xᵢ, φᵢ, λᵢ)` be a minimal model program for `K_X + Δ` over `U` with scaling of `C`, and
let `N ≥ 1` be such that the steps `φ₀, …, φ_{N-1}` are defined. Then

* every `(Xᵢ, Δᵢ)`, `i ≤ N`, is a `ℚ`-factorial dlt pair;
* `K_{Xᵢ} + Δᵢ + λᵢ Cᵢ` is nef over `U` for `i < N`, and `1 ≥ λ₀ ≥ ⋯ ≥ λ_{N-1} ≥ 0`;
* the models, divisors and steps form a finite sequence of steps of the minimal model program for
  `K_X + Δ` over `U`, whose composite `ψ : X ⤏ X_N` is a weak log canonical model of
  `K_X + Δ + λ_{N-1} C` over `U`.

By induction, `(Xᵢ, Δᵢ)` is dlt, so log canonical, and the data of the `i`-th step of the minimal
model program with scaling form a step of the minimal model program for `K_{Xᵢ} + Δᵢ`; the step
preserves dlt pairs, and `K_{Xᵢ₊₁} + Δᵢ₊₁ + λᵢ Cᵢ₊₁` is nef over `U`, so `λᵢ₊₁ ≤ λᵢ`. For
`t = λ_{N-1}` log discrepancies of `(Xᵢ, Δᵢ + t Cᵢ)` do not decrease along the steps, and `ψ` is a
birational contraction over `U` with `ψ_* (Δ + t C) = Δ_N + t C_N`, so `ψ` is
`(K_X + Δ + t C)`-non-positive.

## Main results

* `BCHM.MMPWithScaling.exists_mmpSequence_isWeakLogCanonicalModel`: the initial segment of length
  `N` of a minimal model program with scaling from a dlt pair.

## Implementation notes

The models are indexed from `0`, as in `BCHM.MMPWithScaling` and `BCHM.MMPSequence`: `X₀ = X`,
`Xᵢ₊₁ = P.Y i`, the steps `φ₀, …, φ_{N-1}` are defined when `N ≤ P.n`, and the `λ_N` and
`ψ_{1,N+1}` of [BCHM] are `P.threshold (N - 1)` and `S.composite 0 N`.

The finite sequence of steps is an `S : BCHM.MMPSequence` whose models, morphisms, canonical
divisors, boundaries, rays, contractions and steps are those of the minimal model program with
scaling `P`; these data have types depending on the models, so their agreement is stated with
`HEq` once `S.Y = P.Y`.

The base field is `ℂ`, as in [BCHM].

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

section Aux

open MMP.Flips

universe u

/-- Relative nefness of `A + t B` for all `t` in a set `S` passes to the infimum of `S`, when `A`
and `B` are `ℝ`-Cartier. -/
private theorem isRelativelyNef_add_smul_of_isGLB {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    {g : X ⟶ Y} {A B : RDivisor X} (hA : IsCartierCombination A) (hB : IsCartierCombination B)
    {S : Set ℝ} {l : ℝ} (hl : IsGLB S l)
    (hS : ∀ t ∈ S, IsRelativelyNef k sX g (A + t • B)) :
    IsRelativelyNef k sX g (A + l • B) := by
  obtain ⟨m, r, L, hL, hAe⟩ := hA
  obtain ⟨m', s, M, hM, hBe⟩ := hB
  have hAe' : A = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hAe
  have hBe' : B = ∑ j, s j • Divisor.toRDivisor (M j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hBe
  have hLM : ∀ j, (Fin.append L M j).IsCartier := fun j =>
    Fin.addCases (motive := fun j => (Fin.append L M j).IsCartier)
      (fun i => by simpa using hL i) (fun i => by simpa using hM i) j
  have hlin : ∀ (C : ProperCurve sX) (xA xB : ℝ), IsRIntersectionNumber k sX A r L C xA →
      IsRIntersectionNumber k sX B s M C xB → ∀ t : ℝ,
      IsRIntersectionNumber k sX (A + t • B) (Fin.append r (t • s)) (Fin.append L M) C
        (xA + t * xB) := by
    intro C xA xB hxA hxB t
    have := (IsRIntersectionNumber.eq_and_linear k sX C).2 A B r L s M xA xB 1 t hxA hxB
    simpa only [one_smul, one_mul] using this
  refine ⟨m + m', Fin.append r (l • s), Fin.append L M, hLM, ?_, fun C hC x hx => ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul, mul_smul,
      ← Finset.smul_sum]
    rw [← hAe', ← hBe']
  · obtain ⟨xA, hxA⟩ : ∃ xA, IsRIntersectionNumber k sX A r L C xA :=
      ⟨_, isRIntersectionNumber_sum_mul_degreeOn A r L hL hAe' C⟩
    obtain ⟨xB, hxB⟩ : ∃ xB, IsRIntersectionNumber k sX B s M C xB :=
      ⟨_, isRIntersectionNumber_sum_mul_degreeOn B s M hM hBe' C⟩
    rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ hx (hlin C xA xB hxA hxB l)]
    have hpos : ∀ t ∈ S, 0 ≤ xA + t * xB := by
      intro t ht
      obtain ⟨m₁, r₁, L₁, hL₁, hD₁, hn₁⟩ := hS t ht
      have e₁ := isRIntersectionNumber_sum_mul_degreeOn (k := k) _ r₁ L₁ hL₁ hD₁ C
      rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ _ _ _ _ _ _ (hlin C xA xB hxA hxB t)
        e₁]
      exact hn₁ C hC _ e₁
    by_contra hneg
    rw [not_le] at hneg
    rcases le_or_gt xB 0 with hB0 | hB0
    · obtain ⟨t, ht⟩ := hl.nonempty
      have := hl.1 ht
      have := hpos t ht
      nlinarith
    · obtain ⟨t, ht, -, htl⟩ := hl.exists_between (b := l + (-(xA + l * xB)) / xB)
        (by have : 0 < (-(xA + l * xB)) / xB := div_pos (by linarith) hB0
            linarith)
      have := hpos t ht
      have h2 : (-(xA + l * xB)) / xB * xB = -(xA + l * xB) := div_mul_cancel₀ _ hB0.ne'
      nlinarith

end Aux

section Chain

open MMP.Flips

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

/-- Adding a real combination of principal divisors preserves relative nefness. -/
private theorem isRelativelyNef_add_sum_principal {W V : Scheme.{0}}
    {sW : W ⟶ Spec (.of ℂ)} [QuasiCompact sW] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] {p : W ⟶ V} {M : RDivisor W} (hM : IsRelativelyNef ℂ sW p M) {m : ℕ}
    (c : Fin m → ℝ) (ψ : Fin m → (RationalFunctions W)ˣ) :
    IsRelativelyNef ℂ sW p (M + ∑ i, c i • Divisor.toRDivisor (principalDivisor (ψ i))) := by
  have hcart : ∀ i, (principalDivisor (ψ i)).IsCartier := fun i =>
    Divisor.isCartier_principalDivisor (ψ i)
  have hNc : IsCartierCombination (∑ i, (-c i) • Divisor.toRDivisor (principalDivisor (ψ i))) :=
    ⟨m, fun i => -c i, fun i => principalDivisor (ψ i), hcart, by
      simp_rw [← toRDivisor_eq_mapCoeffs]⟩
  have key := isRelativelyNef_sub_of_eq_zero hM hNc (fun C _ m' r L x hx => by
    have h1 := isRIntersectionNumber_sum_degreeOn ℂ sW C (fun i => -c i)
      (fun i => principalDivisor (ψ i)) hcart
    rw [(IsRIntersectionNumber.eq_and_linear ℂ sW C).1 _ _ _ _ _ _ _ hx h1]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := Divisor.degreeOn_eq_zero_of_linearlyEquivalent sW C.ι C.dim_le (hcart i)
      (Divisor.linearlyEquivalent_principalDivisor_zero (ψ i))
    simp [this])
  convert key using 1
  simp [neg_smul, Finset.sum_neg_distrib]

/-- The push-forward of a canonical divisor along a step of a minimal model program is canonical.
-/
private theorem isCanonicalDivisor_transformDivisor_step
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (hφ : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hQ : MMP.Fourfold.IsQFactorial sY) {KY : Divisor Y} (hKY : KY.IsCanonicalDivisor sY n)
    {K' : Divisor X} (hK' : K'.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (RationalMap.transformDivisor φ K') := by
  have hc := hφ.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := hφ.isNormalVariety
  have hbc := hφ.isBirationalContractionOver
  obtain ⟨W, p, q, hpq, -, -, hWl, hWnorm, hWc, -⟩ :=
    hφ.exists_isCommonResolution (hQ.isCartierCombination _)
  haveI := hWl
  haveI := hWnorm
  haveI := hWc
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsIntegral Y := hYn.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYn.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hdimW : topologicalKrullDim W = n := by
    rw [← hK'.topologicalKrullDim_eq]
    haveI := hWp.1
    haveI := hXn.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdimW
  obtain ⟨KW, hKW, hpKW⟩ :=
    MMP.Fourfold.Oai4C1.Main.exists_isCanonicalDivisor_transformDivisor_eq hXn hWp
      hpq.isBirationalMorphism_fst hK' hK₀
  have hKW' : KW.IsCanonicalDivisor (q ≫ sY) n := by rwa [hss]
  have hq := MMP.Fourfold.Oai4C1.Main.isCanonicalDivisor_transformDivisor hYn hWq
    hpq.isBirationalMorphism_snd hKY hKW'
  have h1 := hpq.transformDivisor_snd_eq hXn hYn hbc (Divisor.toRDivisor KW)
  rw [transformDivisor_toRDivisor_aux, transformDivisor_toRDivisor_aux, hpKW,
    transformDivisor_toRDivisor_aux] at h1
  have h2 : RationalMap.transformDivisor (X := W) q.toRationalMap KW =
      RationalMap.transformDivisor φ K' :=
    Divisor.toRDivisor_injective h1
  rw [← h2]
  exact hq

open scoped WithZero in
/-- A divisor of the function field, transported along a `ℂ`-linear identification of function
fields, is a divisor of the function field. -/
private theorem isDivisorOfFunctionField_comap_iso {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral X] [IsIntegral Y]
    (θ : Y.functionField →+* X.functionField) (hθb : Function.Bijective θ)
    (hlin : letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra sY
      ∀ c : ℂ, θ (algebraMap ℂ Y.functionField c) = algebraMap ℂ X.functionField c)
    {v : Valuation X.functionField ℤᵐ⁰} (hv : IsDivisorOfFunctionField ℂ sX v) :
    IsDivisorOfFunctionField ℂ sY (v.comap θ) := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra sY
  obtain ⟨Y', sY', hY', E, hrest⟩ := hv
  haveI : IsIntegral Y' := hY'.1.toIsIntegral
  haveI : IsNormal Y' := hY'.2
  haveI : LocallyOfFiniteType sY' := hY'.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y' := LocallyOfFiniteType.isLocallyNoetherian sY'
  letI := functionFieldAlgebra sY'
  obtain ⟨e, hve⟩ := hrest
  let eθ : Y.functionField ≃ₐ[ℂ] X.functionField :=
    { RingEquiv.ofBijective θ hθb with commutes' := hlin }
  refine ⟨Y', sY', hY', E, eθ.trans e, ?_⟩
  rw [hve]
  ext g
  rfl

/-- **The function fields along a step of a minimal model program.** For a step `φ : X ⤏ Y` with
`Y` `ℚ`-factorial, push-forward preserves canonical divisors and `φ` is induced by a `ℂ`-linear
identification `θ : ℂ(Y) ≅ ℂ(X)` of function fields. -/
private theorem step_prelude
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hQ : MMP.Fourfold.IsQFactorial sY) :
    (∀ K' : Divisor X, K'.IsCanonicalDivisor sX n →
      Divisor.IsCanonicalDivisor sY n (RationalMap.transformDivisor φ K')) ∧
    ∃ θ : Y.functionField →+* X.functionField, Function.Bijective θ ∧
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) = φ.fromFunctionField ∧
      (letI := functionFieldAlgebra sX; letI := functionFieldAlgebra sY;
        ∀ c : ℂ, θ (algebraMap ℂ Y.functionField c) = algebraMap ℂ X.functionField c) := by
  classical
  have hc := h.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hZn : IsNormalVariety ℂ sZ := hc.isNormalVariety_target
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := hXn.1
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := hYn.1
  have hZv : AlgebraicGeometry.IsVariety ℂ sZ := hZn.1
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : IsNormal Z := hZn.2
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : IsProper f := hc.isContraction.isProper
  haveI : IsProper fY := h.isGrothendieckProjective.isProper
  have hfs : f ≫ sZ = sX := hc.isContraction.comp_eq
  have hfYs : fY ≫ sZ = sY := h.comp_eq
  have hbc := h.isBirationalContractionOver
  have hπs : π ≫ sU = sX := hc.comp_eq_source
  have hπYs : (fY ≫ πZ) ≫ sU = sY := by
    rw [Category.assoc, hc.comp_eq_target, hfYs]
  have hmod : MMP.Flips.IsModificationOf f fY φ := by
    rcases h.divisorial_or_flip with ⟨-, -, hmod⟩ | hfl
    · exact hmod
    · exact hfl.isFlip.isModificationOf
  have hK : K.IsCanonicalDivisor sX n := h.isLogCanonical.2.1
  haveI : IsSeparated sX := hXv.toIsSeparated
  haveI : IsSeparated sY := hYv.toIsSeparated
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : IsSeparated sU := h.isProjectiveVariety_base.toIsSeparated
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  have hover : φ.compHom sY = sX.toRationalMap := by
    calc φ.compHom sY = φ.compHom ((fY ≫ πZ) ≫ sU) := by rw [hπYs]
      _ = (φ.compHom (fY ≫ πZ)).compHom sU :=
        (Helpers_lem_bsl_nef_not_contracted.compHom_comp_eq φ (fY ≫ πZ) sU).symm
      _ = π.toRationalMap.compHom sU := by rw [hbc.isOver]
      _ = (π ≫ sU).toRationalMap := by
        rw [← Scheme.RationalMap.compHom_toRationalMap]
        rfl
      _ = sX.toRationalMap := by rw [hπs]
  obtain ⟨θ, hθb, hθ, -⟩ :=
    MMP.Flips.IsModificationOf.exists_ringHom_functionField hXn hYn hZv hfs hfYs hmod
  have hlin : letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra sY
      ∀ c : ℂ, θ (algebraMap ℂ Y.functionField c) = algebraMap ℂ X.functionField c :=
    MMP.Flips.RationalMap.map_algebraMap_of_compHom_eq hover θ hθ
  have hdimX : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hdimY : topologicalKrullDim Y = n := by
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra sY
    let e : Y.functionField ≃ₐ[ℂ] X.functionField :=
      { RingEquiv.ofBijective θ hθb with commutes' := hlin }
    rw [MMP.Mori.topologicalKrullDim_eq_trdeg_functionField sY, ← hdimX,
      MMP.Mori.topologicalKrullDim_eq_trdeg_functionField sX, e.trdeg_eq]
  obtain ⟨KY, hKY⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hYn hdimY
  exact ⟨fun K' hK' => isCanonicalDivisor_transformDivisor_step h hQ hKY hK', θ, hθb, hθ, hlin⟩

open scoped WithZero in
/-- **A step of a minimal model program with scaling.** Along a step `φ : X ⤏ Y` of the minimal
model program for `K + Δ` with `(K + Δ + μ C) · R = 0`, for `0 ≤ t ≤ μ`, `φ_* K` is canonical and
log discrepancies of `(X, Δ + t C)` do not decrease: for every divisor `v` of `k(X)` with log
discrepancy `b` there is a log discrepancy `b' ≥ b` of `(Y, φ_* Δ + t φ_* C)` along `v ∘ θ`. -/
private theorem step_lemma
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
    {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hΔ : IsDivisoriallyLogTerminal sX Δ) (hQ : MMP.Fourfold.IsQFactorial sY)
    {C : RDivisor X} {μ : ℝ} (hμ : 0 ≤ μ)
    (hG : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor K + Δ + μ • C = ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ R,
          ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree sX π (L j).divisorialSheaf u) = 0)
    {t : ℝ} (ht₀ : 0 ≤ t) (htμ : t ≤ μ) :
    ∃ θ : Y.functionField →+* X.functionField, Function.Bijective θ ∧
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) = φ.fromFunctionField ∧
      ∀ (v : Valuation X.functionField ℤᵐ⁰) (b : ℝ), IsLogDiscrepancy sX n K (Δ + t • C) v b →
        ∃ b', b ≤ b' ∧ IsLogDiscrepancy sY n (RationalMap.transformDivisor φ K)
          (RationalMap.transformDivisor φ Δ + t • RationalMap.transformDivisor φ C)
          (v.comap θ) b' := by
  classical
  obtain ⟨hKc', θ, hθb, hθ, hlin⟩ := step_prelude h hQ
  have hKc := hKc' K h.isLogCanonical.2.1
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  refine ⟨θ, hθb, hθ, fun v b hb => ?_⟩
  obtain ⟨a, ⟨-, -, ⟨hdiv, -⟩, -⟩, -⟩ := id hb
  have hdivY := isDivisorOfFunctionField_comap_iso θ hθb hlin hdiv
  have hcen := MMP.Flips.IsDivisorOfFunctionField.hasNonemptyCenter
    (haveI := h.isNormalVariety_and_isProjectiveVariety.2; inferInstance) hdivY
  obtain ⟨-, D, hD⟩ := id hcen
  obtain ⟨b₁, hb₁⟩ :=
    Helpers_lem_bcv_lc_combination_non_klt_centres.exists_isLogDiscrepancy_of_canonical hYn hKc
      (hQ.isCartierCombination _) D
  rw [hD] at hb₁
  exact ⟨b₁, h.le_of_isLogDiscrepancy_add_smul hΔ hμ hG ht₀ htμ θ hθ hb hb₁, hb₁⟩

section Composite

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- Each step of a sequence is a dominant rational map. -/
private theorem phi_isDominant (S : MMPSequence sX sU π d K Δ) {m : ℕ} (hm : m < S.N) :
    (S.φ m).IsDominant := by
  have hb : Mori.RationalMap.IsBirational (S.φ m) := by
    rcases (S.isMMPStep m hm).divisorial_or_flip with ⟨-, -, h⟩ | h
    · exact h.1
    · exact h.isFlip.isModificationOf.1
  obtain ⟨e, he⟩ := hb
  rw [← he]
  haveI : IsDominant e.toPartialMap.hom := by
    change IsDominant (e.iso.hom ≫ e.target.ι)
    haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
    infer_instance
  exact inferInstanceAs (e.toPartialMap.toRationalMap.IsDominant)

/-- The composite of a sequence of steps starts with the first step. -/
private theorem composite_succ (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i < j)
    (hj : j ≤ S.N) :
    haveI := phi_isDominant S (lt_of_lt_of_le hij hj)
    S.composite i j hij.le hj = (S.φ i).comp (S.composite (i + 1) j hij hj) := by
  unfold MMPSequence.composite
  rw [Nat.decreasingInduction_succ_left]

private theorem composite_self (S : MMPSequence sX sU π d K Δ) {j : ℕ} (hj : j ≤ S.N) :
    S.composite j j le_rfl hj = Scheme.RationalMap.id _ := by
  unfold MMPSequence.composite
  rw [Nat.decreasingInduction_self]

/-- The composite of a single step is the step. -/
private theorem composite_one (S : MMPSequence sX sU π d K Δ) {i : ℕ} (hj : i + 1 ≤ S.N) :
    S.composite i (i + 1) (Nat.le_succ i) hj = S.φ i := by
  haveI := phi_isDominant S (lt_of_lt_of_le (Nat.lt_succ_self i) hj)
  rw [composite_succ S (Nat.lt_succ_self i) hj, composite_self S hj]
  exact Scheme.RationalMap.comp_id (S.φ i)

/-- Each step of a sequence is a birational contraction over `U`. -/
private theorem step_isBirationalContractionOver (S : MMPSequence sX sU π d K Δ) {i : ℕ}
    (hi : i < S.N) :
    RationalMap.IsBirationalContractionOver (modelMap π S.πY i) (S.πY i) (S.φ i) := by
  have := (S.isMMPStep i hi).isBirationalContractionOver
  rwa [S.fY_comp_eq i hi] at this

/-- The composite `ψᵢ,j` of the steps `φᵢ, …, φ_{j-1}`, `i < j`, is a birational contraction
over `U`. -/
private theorem composite_isBirationalContractionOver (S : MMPSequence sX sU π d K Δ) :
    ∀ (m i j : ℕ) (hi : i + m + 1 = j) (hj : j ≤ S.N),
      RationalMap.IsBirationalContractionOver (modelMap π S.πY i) (modelMap π S.πY j)
        (S.composite i j (by omega) hj)
  | 0, i, j, hi, hj => by
    subst hi
    have hi' : i < S.N := by omega
    show RationalMap.IsBirationalContractionOver (modelMap π S.πY i) (S.πY i)
      (S.composite i (i + 1) (Nat.le_succ i) hj)
    rw [composite_one S hj]
    have := (S.isMMPStep i hi').isBirationalContractionOver
    rw [S.fY_comp_eq i hi'] at this
    exact this
  | m + 1, i, j, hi, hj => by
    have hi' : i < S.N := by omega
    haveI := phi_isDominant S hi'
    rw [composite_succ S (by omega : i < j) hj]
    haveI : IsSeparated sU := S.isProjectiveVariety_base.toIsSeparated
    haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
    have h1 := (S.isMMPStep i hi').isBirationalContractionOver
    rw [S.fY_comp_eq i hi'] at h1
    exact RationalMap.IsBirationalContractionOver.comp h1
      (composite_isBirationalContractionOver S m (i + 1) j (by omega) hj)
      (S.isNormalVariety i hi'.le)

/-- The push-forward along the composite `ψᵢ,j` of a family of divisors compatible with the
steps is the `j`-th divisor of the family. -/
private theorem composite_transformDivisor (S : MMPSequence sX sU π d K Δ) {R : Type}
    [AddCommMonoid R] (B : ∀ k, DivisorWithCoeffs R (modelSeq X S.Y k))
    (hB : ∀ k, k < S.N → B (k + 1) = Mori.RationalMap.transformDivisor (S.φ k) (B k)) :
    ∀ (m i j : ℕ) (hi : i + m + 1 = j) (hj : j ≤ S.N),
      Mori.RationalMap.transformDivisor (S.composite i j (by omega) hj) (B i) = B j
  | 0, i, j, hi, hj => by
    subst hi
    have hi' : i < S.N := by omega
    show Mori.RationalMap.transformDivisor (S.composite i (i + 1) (Nat.le_succ i) hj) (B i) =
      B (i + 1)
    rw [composite_one S hj]
    exact (hB i hi').symm
  | m + 1, i, j, hi, hj => by
    have hi' : i < S.N := by omega
    haveI := phi_isDominant S hi'
    haveI : Scheme.RationalMap.IsDominant
        (show (modelSeq X S.Y i).RationalMap (modelSeq X S.Y (i + 1)) from S.φ i) :=
      phi_isDominant S hi'
    rw [composite_succ S (by omega : i < j) hj]
    have h1 := step_isBirationalContractionOver S hi'
    have key := RationalMap.IsBirationalContractionOver.transformDivisor_comp
      (S.isNormalVariety i hi'.le) (S.isNormalVariety (i + 1) (by omega))
      (S.isNormalVariety j (by omega)) h1
      (composite_isBirationalContractionOver S m (i + 1) j (by omega) hj) (B i)
    have ih := composite_transformDivisor S B hB m (i + 1) j (by omega) hj
    exact key.trans ((congrArg (Mori.RationalMap.transformDivisor
      (S.composite (i + 1) j (by omega) hj)) (hB i hi')).symm.trans ih)

/-- Push-forward along the composite `ψᵢ,j` preserves canonical divisors. -/
private theorem composite_isCanonicalDivisor (S : MMPSequence sX sU π d K Δ) :
    ∀ (m i j : ℕ) (hi : i + m + 1 = j) (hj : j ≤ S.N) (K' : Divisor (modelSeq X S.Y i)),
      Divisor.IsCanonicalDivisor (modelStr sX S.sY i) d K' →
      Divisor.IsCanonicalDivisor (modelStr sX S.sY j) d
        (Mori.RationalMap.transformDivisor (S.composite i j (by omega) hj) K')
  | 0, i, j, hi, hj, K', hK' => by
    subst hi
    have hi' : i < S.N := by omega
    haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
    show Divisor.IsCanonicalDivisor (S.sY i) d
      (Mori.RationalMap.transformDivisor (S.composite i (i + 1) (Nat.le_succ i) hj) K')
    rw [composite_one S hj]
    exact (step_prelude (S.isMMPStep i hi') (S.isQFactorial (i + 1) hj)).1 K' hK'
  | m + 1, i, j, hi, hj, K', hK' => by
    have hi' : i < S.N := by omega
    haveI := phi_isDominant S hi'
    haveI : Scheme.RationalMap.IsDominant
        (show (modelSeq X S.Y i).RationalMap (modelSeq X S.Y (i + 1)) from S.φ i) :=
      phi_isDominant S hi'
    haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
    have hK1 := (step_prelude (S.isMMPStep i hi') (S.isQFactorial (i + 1) (by omega))).1 K' hK'
    have ih := composite_isCanonicalDivisor S m (i + 1) j (by omega) hj _ hK1
    have key := RationalMap.IsBirationalContractionOver.transformDivisor_comp
      (S.isNormalVariety i hi'.le) (S.isNormalVariety (i + 1) (by omega))
      (S.isNormalVariety j (by omega)) (step_isBirationalContractionOver S hi')
      (composite_isBirationalContractionOver S m (i + 1) j (by omega) hj) K'
    rw [composite_succ S (by omega : i < j) hj]
    exact key ▸ ih

/-- The ring homomorphisms inducing a composite are composites of those inducing the first step
and the rest. -/
private theorem composite_theta_succ (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i < j)
    (hj : j ≤ S.N) (θi : (S.Y i).functionField →+* (modelSeq X S.Y i).functionField)
    (hθi : Spec.map (CommRingCat.ofHom θi) ≫ (S.Y i).fromSpecStalk (genericPoint (S.Y i)) =
      (S.φ i).fromFunctionField)
    (Θ' : (modelSeq X S.Y j).functionField →+* (S.Y i).functionField)
    (hΘ' : Spec.map (CommRingCat.ofHom Θ') ≫
      (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
      (S.composite (i + 1) j hij hj).fromFunctionField) :
    Spec.map (CommRingCat.ofHom (θi.comp Θ')) ≫
      (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
      (S.composite i j hij.le hj).fromFunctionField := by
  haveI := phi_isDominant S (lt_of_lt_of_le hij hj)
  have h1 := Scheme.RationalMap.fromFunctionField_comp (S.φ i)
    (S.composite (i + 1) j hij hj) _ hθi
  rw [composite_succ S hij hj, h1, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact congrArg (fun m => Spec.map (CommRingCat.ofHom θi) ≫ m) hΘ'

end Composite

section Discrepancy

open scoped WithZero

variable {X' : Scheme.{0}} {sX' : X' ⟶ Spec (.of ℂ)} [IsIntegral X'] [IsLocallyNoetherian X']
  [IsNormal X'] [CompactSpace X'] [LocallyOfFiniteType sX']

/-- The discrepancy of a divisor over `X` does not depend on the canonical divisor chosen. -/
private theorem isDiscrepancy_eq_of_canonical {n : ℕ} {K K' : Divisor X'}
    {D : RDivisor X'} {F : Valuation X'.functionField ℤᵐ⁰} {a a' : ℝ}
    (h : IsDiscrepancy sX' n K D F a) (h' : IsDiscrepancy sX' n K' D F a') : a = a' := by
  obtain ⟨-, -, -, E₁, ω₁, m₁, r₁, L₁, hE₁, -, hw₁⟩ := h
  obtain ⟨-, -, -, E₂, ω₂, m₂, r₂, L₂, hE₂, -, hw₂⟩ := h'
  exact hw₁.eq hw₂ (hE₁.trans hE₂.symm)

/-- The log discrepancy of a divisor over `X` does not depend on the canonical divisor chosen. -/
private theorem isLogDiscrepancy_eq_of_canonical {n : ℕ} {K K' : Divisor X'}
    {D : RDivisor X'} {F : Valuation X'.functionField ℤᵐ⁰} {b b' : ℝ}
    (h : IsLogDiscrepancy sX' n K D F b) (h' : IsLogDiscrepancy sX' n K' D F b') : b = b' := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨a', ha', rfl⟩ := h'
  rw [isDiscrepancy_eq_of_canonical ha ha']

/-- A log discrepancy computed with some canonical divisor is the log discrepancy computed with
any canonical divisor `K'` for which `K' + D` is `ℝ`-Cartier. -/
private theorem isLogDiscrepancy_of_canonical {n : ℕ} {K K' : Divisor X'}
    {D : RDivisor X'} {F : Valuation X'.functionField ℤᵐ⁰} {b : ℝ}
    (hX : IsNormalVariety ℂ sX') (h : IsLogDiscrepancy sX' n K D F b)
    (hK' : K'.IsCanonicalDivisor sX' n) (hK'D : IsCartierCombination (Divisor.toRDivisor K' + D)) :
    IsLogDiscrepancy sX' n K' D F b := by
  obtain ⟨a, ⟨-, -, ⟨-, E, hE⟩, -⟩, -⟩ := id h
  obtain ⟨b', hb'⟩ :=
    Helpers_lem_bcv_lc_combination_non_klt_centres.exists_isLogDiscrepancy_of_canonical
      hX hK' hK'D E
  rw [hE] at hb'
  rw [isLogDiscrepancy_eq_of_canonical h hb']
  exact hb'

end Discrepancy

section ChainClaim

open scoped WithZero

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- One step of the chain: log discrepancies of `(Xᵢ, Δᵢ + t Cᵢ)` do not decrease along `φᵢ`. -/
private theorem chain_step (S : MMPSequence sX sU π d K Δ) {C : RDivisor X}
    {CY : ∀ i, RDivisor (S.Y i)}
    (hCY : ∀ i, i < S.N → CY i = Mori.RationalMap.transformDivisor (S.φ i) (divisorSeq C CY i))
    {μ : ℕ → ℝ} {t : ℝ} (ht₀ : 0 ≤ t) (hμ₀ : ∀ i, i < S.N → 0 ≤ μ i)
    (hμt : ∀ i, i < S.N → t ≤ μ i)
    (hG : ∀ i, i < S.N → ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor (modelSeq X S.Y i))
      (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor (divisorSeq K S.KY i) + divisorSeq Δ S.ΔY i + μ i • divisorSeq C CY i =
        ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ S.R i, ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree (modelStr sX S.sY i) (modelMap π S.πY i)
              (L j).divisorialSheaf u) = 0)
    (hdlt : ∀ i, i < S.N →
      IsDivisoriallyLogTerminal (modelStr sX S.sY i) (divisorSeq Δ S.ΔY i))
    {i : ℕ} (hi : i < S.N) :
    ∃ θ : (S.Y i).functionField →+* (modelSeq X S.Y i).functionField,
      Spec.map (CommRingCat.ofHom θ) ≫ (S.Y i).fromSpecStalk (genericPoint (S.Y i)) =
        (S.φ i).fromFunctionField ∧
      ∀ (v : Valuation (modelSeq X S.Y i).functionField ℤᵐ⁰) (b : ℝ),
        (∃ K' : Divisor (modelSeq X S.Y i), IsLogDiscrepancy (modelStr sX S.sY i) d K'
          (divisorSeq Δ S.ΔY i + t • divisorSeq C CY i) v b) →
        ∃ b' : ℝ, b ≤ b' ∧ ∃ K'' : Divisor (modelSeq X S.Y (i + 1)),
          IsLogDiscrepancy (modelStr sX S.sY (i + 1)) d K''
            (divisorSeq Δ S.ΔY (i + 1) + t • divisorSeq C CY (i + 1)) (v.comap θ) b' := by
  haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
  have hstep := S.isMMPStep i hi
  have hK : Divisor.IsCanonicalDivisor (modelStr sX S.sY i) d (divisorSeq K S.KY i) :=
    hstep.isLogCanonical.2.1
  obtain ⟨θ, -, hθ, hmain⟩ := step_lemma hstep (hdlt i hi) (S.isQFactorial (i + 1) hi)
    (hμ₀ i hi) (hG i hi) ht₀ (hμt i hi)
  refine ⟨θ, hθ, fun v b ⟨K', hK'b⟩ => ?_⟩
  have hb := isLogDiscrepancy_of_canonical (S.isNormalVariety i hi.le) hK'b hK
    ((S.isQFactorial i hi.le).isCartierCombination _)
  obtain ⟨b', hbb', hb'⟩ := hmain v b hb
  have e1 : Mori.RationalMap.transformDivisor (S.φ i) (divisorSeq Δ S.ΔY i) =
      divisorSeq Δ S.ΔY (i + 1) := (S.ΔY_eq i hi).symm
  have e2 : Mori.RationalMap.transformDivisor (S.φ i) (divisorSeq C CY i) =
      divisorSeq C CY (i + 1) := (hCY i hi).symm
  rw [e1, e2] at hb'
  exact ⟨b', hbb', _, hb'⟩

/-- **Log discrepancies of the scaled pair along a finite sequence of steps.** If `(Xᵢ, Δᵢ)` are
dlt and `0 ≤ t ≤ μᵢ` with `(Kᵢ + Δᵢ + μᵢ Cᵢ) · Rᵢ = 0`, then along the composite `ψᵢ,j` the log
discrepancies of `(Xᵢ, Δᵢ + t Cᵢ)` do not decrease. -/
private theorem chain_claim (S : MMPSequence sX sU π d K Δ) {C : RDivisor X}
    {CY : ∀ i, RDivisor (S.Y i)}
    (hCY : ∀ i, i < S.N → CY i = Mori.RationalMap.transformDivisor (S.φ i) (divisorSeq C CY i))
    {μ : ℕ → ℝ} {t : ℝ} (ht₀ : 0 ≤ t) (hμ₀ : ∀ i, i < S.N → 0 ≤ μ i)
    (hμt : ∀ i, i < S.N → t ≤ μ i)
    (hG : ∀ i, i < S.N → ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor (modelSeq X S.Y i))
      (hL : ∀ j, (L j).IsCartier),
      Divisor.toRDivisor (divisorSeq K S.KY i) + divisorSeq Δ S.ΔY i + μ i • divisorSeq C CY i =
        ∑ j, r j • Divisor.toRDivisor (L j) ∧
        ∀ u ∈ S.R i, ∑ j, r j * (haveI := (hL j).isInvertibleModule_divisorialSheaf
            RelativeNumericalCurveClasses.degree (modelStr sX S.sY i) (modelMap π S.πY i)
              (L j).divisorialSheaf u) = 0)
    (hdlt : ∀ i, i < S.N →
      IsDivisoriallyLogTerminal (modelStr sX S.sY i) (divisorSeq Δ S.ΔY i)) :
    ∀ (m i j : ℕ) (hi : i + m + 1 = j) (hj : j ≤ S.N),
    ∃ Θ : (modelSeq X S.Y j).functionField →+* (modelSeq X S.Y i).functionField,
      Spec.map (CommRingCat.ofHom Θ) ≫
        (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
        (S.composite i j (by omega) hj).fromFunctionField ∧
      ∀ (v : Valuation (modelSeq X S.Y i).functionField ℤᵐ⁰) (b : ℝ),
        (∃ K' : Divisor (modelSeq X S.Y i), IsLogDiscrepancy (modelStr sX S.sY i) d K'
          (divisorSeq Δ S.ΔY i + t • divisorSeq C CY i) v b) →
        ∃ b' : ℝ, b ≤ b' ∧ ∃ K'' : Divisor (modelSeq X S.Y j),
          IsLogDiscrepancy (modelStr sX S.sY j) d K''
            (divisorSeq Δ S.ΔY j + t • divisorSeq C CY j) (v.comap Θ) b'
  | 0, i, j, hi, hj => by
    subst hi
    obtain ⟨θ, hθ, hmain⟩ := chain_step S hCY ht₀ hμ₀ hμt hG hdlt (i := i) (by omega)
    refine ⟨θ, ?_, hmain⟩
    show _ = (S.composite i (i + 1) (Nat.le_succ i) hj).fromFunctionField
    rw [composite_one S hj]
    exact hθ
  | m + 1, i, j, hi, hj => by
    obtain ⟨θ, hθ, hmain⟩ := chain_step S hCY ht₀ hμ₀ hμt hG hdlt (i := i) (by omega)
    obtain ⟨Θ', hΘ', hrest⟩ := chain_claim S hCY ht₀ hμ₀ hμt hG hdlt m (i + 1) j (by omega) hj
    refine ⟨θ.comp Θ', composite_theta_succ S (by omega) hj θ hθ Θ' hΘ', fun v b hvb => ?_⟩
    obtain ⟨b₁, hbb₁, K₁, hK₁⟩ := hmain v b hvb
    obtain ⟨b', hb₁b', K'', hK''⟩ := hrest (v.comap θ) b₁ ⟨K₁, hK₁⟩
    refine ⟨b', hbb₁.trans hb₁b', K'', ?_⟩
    exact hK''

end ChainClaim

end Chain

section Steps

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ C : RDivisor X}

/-- The data of the `i`-th step of a minimal model program with scaling form a step of the minimal
model program for `Kᵢ + Δᵢ`, if `(Xᵢ, Δᵢ)` is dlt. -/
private theorem MMPWithScaling.isMMPStep_aux (hU' : Mori.IsProjectiveVariety ℂ sU)
    (P : MMPWithScaling sX sU π d K Δ C) {i : ℕ} (hi : (i : ℕ∞) < P.n)
    (hdlt : IsDivisoriallyLogTerminal (modelStr sX P.sY i) (divisorSeq Δ P.ΔY i)) :
    IsMMPStep (modelStr sX P.sY i) sU (P.sZ i) (P.sY i) (modelMap π P.πY i) d
      (divisorSeq K P.KY i) (divisorSeq Δ P.ΔY i) (P.R i) (P.f i) (P.πZ i) (P.fp i) (P.φ i) := by
  have hin : ((i + 1 : ℕ) : ℕ∞) ≤ P.n := Order.add_one_le_of_lt hi
  have hile : (i : ℕ∞) ≤ P.n := hi.le
  have hXp : Mori.IsProjectiveVariety ℂ (modelStr sX P.sY i) :=
    Mori.IsProjectiveVariety.of_isProjective hU' (P.isGrothendieckProjective i hile)
      (P.comp_eq i hile)
  have hYp : Mori.IsProjectiveVariety ℂ (P.sY i) :=
    Mori.IsProjectiveVariety.of_isProjective hU' (P.isGrothendieckProjective (i + 1) hin)
      (P.comp_eq (i + 1) hin)
  have hK : Divisor.IsCanonicalDivisor (modelStr sX P.sY i) d (divisorSeq K P.KY i) := by
    cases i with
    | zero => exact P.isLogCanonical.2.1
    | succ j => exact P.isCanonicalDivisor j hile
  have hQ := P.isQFactorial i hile
  have hc := P.isContractionOfExtremalRay i hi
  refine ⟨hXp, hU', hdlt.isLogCanonical hK (hQ.isCartierCombination _), hQ, P.isNegative i hi, hc,
    ⟨((Mori.isProjectiveVariety_iff ..).1 hYp).1, inferInstance⟩, ?_, ?_, P.divisorial_or_flip i hi⟩
  · show P.fp i ≫ P.sZ i = P.sY i
    rw [← hc.comp_eq_target, ← Category.assoc, P.fp_comp_eq i hi]
    exact P.comp_eq (i + 1) hin
  · rcases P.divisorial_or_flip i hi with ⟨-, h, -⟩ | h
    · haveI := h
      exact Stacks.FiniteMorphismProjective.isProjective_of_isFinite (P.fp i)
    · exact h.isGrothendieckProjective

/-- Every model `Xᵢ`, `i ≤ n`, of a minimal model program with scaling from a dlt pair carries a
dlt pair. -/
private theorem MMPWithScaling.isDivisoriallyLogTerminal_aux (hU' : Mori.IsProjectiveVariety ℂ sU)
    (hΔ : IsDivisoriallyLogTerminal sX Δ) (P : MMPWithScaling sX sU π d K Δ C) :
    ∀ i : ℕ, (i : ℕ∞) ≤ P.n →
      IsDivisoriallyLogTerminal (modelStr sX P.sY i) (divisorSeq Δ P.ΔY i)
  | 0, _ => hΔ
  | i + 1, hi => by
    have hi' : (i : ℕ∞) < P.n := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self i) hi
    haveI : LocallyOfFiniteType (P.sY i) := P.locallyOfFiniteType (i + 1)
    have h := (P.isMMPStep_aux hU' hi'
      (MMPWithScaling.isDivisoriallyLogTerminal_aux hU' hΔ P i hi'.le)
      ).isDivisoriallyLogTerminal_transformDivisor
      (MMPWithScaling.isDivisoriallyLogTerminal_aux hU' hΔ P i hi'.le)
    rw [← P.ΔY_eq i hi'] at h
    exact h

/-- The threshold `λᵢ` is nonnegative. -/
private theorem MMPWithScaling.threshold_nonneg (P : MMPWithScaling sX sU π d K Δ C) {i : ℕ}
    (hi : (i : ℕ∞) < P.n) : 0 ≤ P.threshold i :=
  (P.isGLB_threshold i hi).2 fun _ ht => ht.1

/-- `Kᵢ + Δᵢ + λᵢ Cᵢ` is nef over `U`. -/
private theorem MMPWithScaling.isRelativelyNef_threshold (P : MMPWithScaling sX sU π d K Δ C)
    {i : ℕ} (hi : (i : ℕ∞) < P.n) :
    MMP.Flips.IsRelativelyNef ℂ (modelStr sX P.sY i) (modelMap π P.πY i)
      (Divisor.toRDivisor (divisorSeq K P.KY i) + divisorSeq Δ P.ΔY i +
        P.threshold i • divisorSeq C P.CY i) := by
  have hQ := P.isQFactorial i hi.le
  exact isRelativelyNef_add_smul_of_isGLB (hQ.isCartierCombination _) (hQ.isCartierCombination _)
    (P.isGLB_threshold i hi) fun t ht => ht.2

/-- After the step `i`, `K_{i+1} + Δ_{i+1} + λᵢ C_{i+1}` is nef over `U`. -/
private theorem MMPWithScaling.isRelativelyNef_threshold_succ
    (hU' : Mori.IsProjectiveVariety ℂ sU) (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (P : MMPWithScaling sX sU π d K Δ C) {i : ℕ} (hi : (i : ℕ∞) < P.n) :
    MMP.Flips.IsRelativelyNef ℂ (modelStr sX P.sY (i + 1)) (modelMap π P.πY (i + 1))
      (Divisor.toRDivisor (divisorSeq K P.KY (i + 1)) + divisorSeq Δ P.ΔY (i + 1) +
        P.threshold i • divisorSeq C P.CY (i + 1)) := by
  have hin : ((i + 1 : ℕ) : ℕ∞) ≤ P.n := Order.add_one_le_of_lt hi
  have hdlt := MMPWithScaling.isDivisoriallyLogTerminal_aux hU' hΔ P i hi.le
  have h := (P.isMMPStep_aux hU' hi hdlt).isCartierCombination_and_isRelativelyNef_add_smul hdlt
    (P.isRelativelyNef_threshold hi) (P.intersection_eq_zero i hi) (P.isCanonicalDivisor i hin)
  have h2 := h.2
  rw [P.fp_comp_eq i hi] at h2
  have e1 : Mori.RationalMap.transformDivisor (P.φ i) (divisorSeq Δ P.ΔY i) =
      divisorSeq Δ P.ΔY (i + 1) := (P.ΔY_eq i hi).symm
  have e2 : Mori.RationalMap.transformDivisor (P.φ i) (divisorSeq C P.CY i) =
      divisorSeq C P.CY (i + 1) := (P.CY_eq i hi).symm
  rw [e1, e2] at h2
  exact h2

/-- The thresholds decrease along the steps. -/
private theorem MMPWithScaling.threshold_succ_le
    (hU' : Mori.IsProjectiveVariety ℂ sU) (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (P : MMPWithScaling sX sU π d K Δ C) {i : ℕ} (hi : ((i + 1 : ℕ) : ℕ∞) < P.n) :
    P.threshold (i + 1) ≤ P.threshold i := by
  have hi' : (i : ℕ∞) < P.n := lt_of_le_of_lt (by exact_mod_cast Nat.le_succ i) hi
  exact (P.isGLB_threshold (i + 1) hi).1
    ⟨P.threshold_nonneg hi', P.isRelativelyNef_threshold_succ hU' hΔ hi'⟩

/-- The thresholds are antitone. -/
private theorem MMPWithScaling.threshold_le_threshold
    (hU' : Mori.IsProjectiveVariety ℂ sU) (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (P : MMPWithScaling sX sU π d K Δ C) {i j : ℕ} (hij : i ≤ j) (hj : (j : ℕ∞) < P.n) :
    P.threshold j ≤ P.threshold i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (P.threshold_succ_le hU' hΔ hj).trans
      (ih (lt_of_le_of_lt (by exact_mod_cast Nat.le_succ j) hj))

/-- The first threshold is at most `1`. -/
private theorem MMPWithScaling.threshold_zero_le_one (P : MMPWithScaling sX sU π d K Δ C)
    (h0 : ((0 : ℕ) : ℕ∞) < P.n) : P.threshold 0 ≤ 1 := by
  refine (P.isGLB_threshold 0 h0).1 ⟨zero_le_one, ?_⟩
  rw [one_smul]
  exact P.isRelativelyNef

/-- The models `Xᵢ`, `i ≤ n`, are projective varieties. -/
private theorem MMPWithScaling.isProjectiveVariety_aux (hU' : Mori.IsProjectiveVariety ℂ sU)
    (P : MMPWithScaling sX sU π d K Δ C) {i : ℕ} (hi : (i : ℕ∞) ≤ P.n) :
    Mori.IsProjectiveVariety ℂ (modelStr sX P.sY i) :=
  Mori.IsProjectiveVariety.of_isProjective hU' (P.isGrothendieckProjective i hi) (P.comp_eq i hi)

/-- The models `Xᵢ`, `i ≤ n`, are normal varieties. -/
private theorem MMPWithScaling.isNormalVariety_aux (hU' : Mori.IsProjectiveVariety ℂ sU)
    (P : MMPWithScaling sX sU π d K Δ C) {i : ℕ} (hi : (i : ℕ∞) ≤ P.n) :
    IsNormalVariety ℂ (modelStr sX P.sY i) :=
  ⟨((Mori.isProjectiveVariety_iff ..).1 (P.isProjectiveVariety_aux hU' hi)).1, inferInstance⟩

/-- The first `N` steps of a minimal model program with scaling form a finite sequence of steps of
the minimal model program for `K + Δ`. -/
private noncomputable def MMPWithScaling.toMMPSequence (hU : IsNormalVariety ℂ sU)
    (hU' : Mori.IsProjectiveVariety ℂ sU) (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (P : MMPWithScaling sX sU π d K Δ C) {N : ℕ} (hN : (N : ℕ∞) ≤ P.n) :
    MMPSequence sX sU π d K Δ where
  N := N
  Y := P.Y
  sY := P.sY
  isIntegral := P.isIntegral
  compactSpace := P.compactSpace
  isLocallyNoetherian := P.isLocallyNoetherian
  isNormal := P.isNormal
  locallyOfFiniteType := P.locallyOfFiniteType
  πY := P.πY
  KY := P.KY
  ΔY := P.ΔY
  R := P.R
  Z := P.Z
  sZ := P.sZ
  πZ := P.πZ
  f := P.f
  fY := P.fp
  φ := P.φ
  isNormalVariety_base := hU
  isProjectiveVariety_base := hU'
  isLogCanonical :=
    hΔ.isLogCanonical P.isLogCanonical.2.1
      ((P.isQFactorial 0 (by simp)).isCartierCombination _)
  isNormalVariety := fun i hi => P.isNormalVariety_aux hU' (le_trans (by exact_mod_cast hi) hN)
  isProjectiveVariety := fun i hi =>
    P.isProjectiveVariety_aux hU' (le_trans (by exact_mod_cast hi) hN)
  isQFactorial := fun i hi => P.isQFactorial i (le_trans (by exact_mod_cast hi) hN)
  comp_eq := fun i hi => P.comp_eq i (le_trans (by exact_mod_cast hi) hN)
  isMMPStep := fun i hi =>
    P.isMMPStep_aux hU' (lt_of_lt_of_le (by exact_mod_cast hi) hN)
      (MMPWithScaling.isDivisoriallyLogTerminal_aux hU' hΔ P i
        (le_trans (by exact_mod_cast hi.le) hN))
  fY_comp_eq := fun i hi => P.fp_comp_eq i (lt_of_lt_of_le (by exact_mod_cast hi) hN)
  ΔY_eq := fun i hi => P.ΔY_eq i (lt_of_lt_of_le (by exact_mod_cast hi) hN)

/-- The composite of the first `N` steps is a weak log canonical model of `K + Δ + λ_{N-1} C`. -/
private theorem MMPWithScaling.isWeakLogCanonicalModel_aux (hU : IsNormalVariety ℂ sU)
    (hU' : Mori.IsProjectiveVariety ℂ sU) (hΔ : IsDivisoriallyLogTerminal sX Δ)
    (P : MMPWithScaling sX sU π d K Δ C) {N : ℕ} (hN₀ : 1 ≤ N) (hN : (N : ℕ∞) ≤ P.n) :
    RationalMap.IsWeakLogCanonicalModel sX (modelStr sX P.sY N) π (modelMap π P.πY N) d K
      (Δ + P.threshold (N - 1) • C)
      ((P.toMMPSequence hU hU' hΔ hN).composite 0 N (Nat.zero_le _) le_rfl) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hlt : ∀ i, i < M + 1 → (i : ℕ∞) < P.n := fun i hi =>
    lt_of_lt_of_le (by exact_mod_cast hi) hN
  have ht₀ : 0 ≤ P.threshold M := P.threshold_nonneg (hlt M (by omega))
  have ht₁ : P.threshold M ≤ 1 :=
    (P.threshold_le_threshold hU' hΔ (Nat.zero_le M) (hlt M (by omega))).trans
      (P.threshold_zero_le_one (hlt 0 (by omega)))
  have hμt : ∀ i, i < M + 1 → P.threshold M ≤ P.threshold i := fun i hi =>
    P.threshold_le_threshold hU' hΔ (by omega) (hlt M (by omega))
  -- log canonicity of `(X, Δ + t C)`
  have hΔ0 : 0 ≤ Δ := DivisorWithCoeffs.isEffective_iff_nonneg.1 P.isEffective_boundary
  have hC0 : 0 ≤ C := DivisorWithCoeffs.isEffective_iff_nonneg.1 P.isEffective_scaling
  have hlc : MMP.Flips.IsLogCanonical sX d K (Δ + P.threshold M • C) :=
    P.isLogCanonical.of_le (add_nonneg hΔ0 (smul_nonneg ht₀ hC0))
      (add_le_add le_rfl (smul_le_of_le_one_left hC0 ht₁))
      ((P.isQFactorial 0 (by simp)).isCartierCombination _)
  -- the sequence of steps
  have hΔdlt : ∀ i, i < M + 1 →
      IsDivisoriallyLogTerminal (modelStr sX P.sY i) (divisorSeq Δ P.ΔY i) := fun i hi =>
    MMPWithScaling.isDivisoriallyLogTerminal_aux hU' hΔ P i (hlt i hi).le
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : X.RationalMap (modelSeq X P.Y (M + 1)),
      ψ = (P.toMMPSequence hU hU' hΔ hN).composite 0 (M + 1) (Nat.zero_le _) le_rfl :=
    ⟨_, rfl⟩
  suffices h : RationalMap.IsWeakLogCanonicalModel sX (modelStr sX P.sY (M + 1)) π
      (modelMap π P.πY (M + 1)) d K (Δ + P.threshold M • C) ψ by
    rw [hψdef] at h
    exact h
  obtain ⟨Θ, hΘ, hvals⟩ : ∃ Θ : (modelSeq X P.Y (M + 1)).functionField →+* X.functionField,
      Spec.map (CommRingCat.ofHom Θ) ≫
        (modelSeq X P.Y (M + 1)).fromSpecStalk (genericPoint (modelSeq X P.Y (M + 1))) =
        ψ.fromFunctionField ∧
      ∀ (v : Valuation X.functionField (WithZero (Multiplicative ℤ))) (b : ℝ),
        (∃ K' : Divisor X, MMP.Flips.IsLogDiscrepancy sX d K' (Δ + P.threshold M • C) v b) →
        ∃ b' : ℝ, b ≤ b' ∧ ∃ K'' : Divisor (modelSeq X P.Y (M + 1)),
          MMP.Flips.IsLogDiscrepancy (modelStr sX P.sY (M + 1)) d K''
            (divisorSeq Δ P.ΔY (M + 1) + P.threshold M • divisorSeq C P.CY (M + 1))
            (v.comap Θ) b' := by
    rw [hψdef]
    exact chain_claim (P.toMMPSequence hU hU' hΔ hN) (C := C) (CY := P.CY)
      (fun i hi => P.CY_eq i (hlt i hi)) (μ := P.threshold) ht₀
      (fun i hi => P.threshold_nonneg (hlt i hi)) hμt
      (fun i hi => P.intersection_eq_zero i (hlt i hi)) hΔdlt M 0 (M + 1) (by omega) le_rfl
  have hψΔ : Mori.RationalMap.transformDivisor ψ Δ = divisorSeq Δ P.ΔY (M + 1) := by
    rw [hψdef]
    exact composite_transformDivisor (P.toMMPSequence hU hU' hΔ hN)
      (fun k => divisorSeq Δ P.ΔY k) (fun k hk => P.ΔY_eq k (hlt k hk)) M 0 (M + 1) (by omega)
      le_rfl
  have hψC : Mori.RationalMap.transformDivisor ψ C = divisorSeq C P.CY (M + 1) := by
    rw [hψdef]
    exact composite_transformDivisor (P.toMMPSequence hU hU' hΔ hN)
      (fun k => divisorSeq C P.CY k) (fun k hk => P.CY_eq k (hlt k hk)) M 0 (M + 1) (by omega)
      le_rfl
  have hKψ : Divisor.IsCanonicalDivisor (modelStr sX P.sY (M + 1)) d
      (Mori.RationalMap.transformDivisor ψ K) := by
    rw [hψdef]
    exact composite_isCanonicalDivisor (P.toMMPSequence hU hU' hΔ hN) M 0 (M + 1) (by omega)
      le_rfl K P.isLogCanonical.2.1
  have hψ : RationalMap.IsBirationalContractionOver π (modelMap π P.πY (M + 1)) ψ := by
    rw [hψdef]
    exact composite_isBirationalContractionOver (P.toMMPSequence hU hU' hΔ hN) M 0 (M + 1)
      (by omega) le_rfl
  have hXp : Mori.IsProjectiveVariety ℂ sX := P.isProjectiveVariety_aux hU' (i := 0) (by simp)
  have hYp : Mori.IsProjectiveVariety ℂ (modelStr sX P.sY (M + 1)) :=
    P.isProjectiveVariety_aux hU' hN
  have hYn : IsNormalVariety ℂ (modelStr sX P.sY (M + 1)) := P.isNormalVariety_aux hU' hN
  -- nefness of the push-forward
  have hnefN := P.isRelativelyNef_threshold_succ hU' hΔ (i := M) (hlt M (by omega))
  have hKN : Divisor.IsCanonicalDivisor (modelStr sX P.sY (M + 1)) d (divisorSeq K P.KY (M + 1)) :=
    P.isCanonicalDivisor M hN
  obtain ⟨ψ0, hψ0⟩ :=
    MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor _ hYn hKN hKψ
  have hsm : ∀ (a : ℝ) (D' : RDivisor X), Mori.RationalMap.transformDivisor ψ (a • D') =
      a • Mori.RationalMap.transformDivisor ψ D' := fun a D' =>
    (Mori.RationalMap.transformDivisorₗ ℝ ψ).map_smul a D'
  have hnef : MMP.Flips.IsRelativelyNef ℂ (modelStr sX P.sY (M + 1)) (modelMap π P.πY (M + 1))
      (Mori.RationalMap.transformDivisor ψ
        (Divisor.toRDivisor K + (Δ + P.threshold M • C))) := by
    have hK' : Mori.RationalMap.transformDivisor ψ K =
        divisorSeq K P.KY (M + 1) - Mori.principalDivisor ψ0 := by
      rw [← hψ0, sub_sub_cancel]
    have e : Mori.RationalMap.transformDivisor ψ
        (Divisor.toRDivisor K + (Δ + P.threshold M • C)) =
        (Divisor.toRDivisor (divisorSeq K P.KY (M + 1)) + divisorSeq Δ P.ΔY (M + 1) +
          P.threshold M • divisorSeq C P.CY (M + 1)) +
        ∑ i : Fin 1, (fun _ => (-1 : ℝ)) i •
          Divisor.toRDivisor (Mori.principalDivisor ((fun _ => ψ0) i)) := by
      rw [map_add, map_add, hsm, hψΔ, hψC, transformDivisor_toRDivisor_aux, hK', map_sub]
      simp only [Finset.univ_unique, Finset.sum_singleton, neg_smul, one_smul]
      abel
    rw [e]
    exact isRelativelyNef_add_sum_principal hnefN _ _
  haveI : QuasiCompact (modelStr sX P.sY (M + 1)) := hYp.toIsVariety.toQuasiCompact
  haveI := hXp
  haveI := hYp
  haveI := hU'
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hYq : Mori.IsQuasiProjectiveVariety ℂ (modelStr sX P.sY (M + 1)) :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ _
  haveI hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  have hNP := (RationalMap.isNonPositive_iff_forall_isExceptional_isLogDiscrepancy_le sU hXq hYq
    (P.comp_eq 0 (by simp)) (P.comp_eq (M + 1) hN) hψ P.isLogCanonical.2.1
    ⟨hlc.1.1, fun P => (hlc.1.2 P).1, d, K, hlc.2.1, hlc.2.2.1⟩ hnef Θ hΘ).2 (by
      intro F _ a b ha hb
      obtain ⟨b', hab', K'', hK''⟩ := hvals F.divisorialValuation a ⟨K, ha⟩
      have e : Mori.RationalMap.transformDivisor ψ (Δ + P.threshold M • C) =
          divisorSeq Δ P.ΔY (M + 1) + P.threshold M • divisorSeq C P.CY (M + 1) := by
        rw [map_add, hsm, hψΔ, hψC]
      rw [e] at hb
      rw [isLogDiscrepancy_eq_of_canonical hb hK'']
      exact hab')
  exact ⟨hlc, hYq, hNP, hnef⟩

end Steps

/-- **Initial segments of a minimal model program with scaling.** Let `U` be a normal projective
variety over `ℂ`, `(X, Δ)` a dlt pair and `P` a minimal model program for `K + Δ` over `U` with
scaling of `C`, and let `1 ≤ N ≤ P.n`. Then every `(Xᵢ, Δᵢ)`, `i ≤ N`, is a `ℚ`-factorial dlt pair,
`Kᵢ + Δᵢ + λᵢ Cᵢ` is nef over `U` for `i < N`, `1 ≥ λ₀ ≥ ⋯ ≥ λ_{N-1} ≥ 0`, and the first `N` steps
of `P` form a finite sequence `S` of steps of the minimal model program for `K + Δ` over `U` whose
composite `ψ : X ⤏ X_N` is a weak log canonical model of `K + Δ + λ_{N-1} C` over `U`. -/
@[mmp "lem_bsl_scaling_weak_models"]
public theorem MMPWithScaling.exists_mmpSequence_isWeakLogCanonicalModel
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ C : RDivisor X}
    (hU : IsNormalVariety ℂ sU) (hU' : Mori.IsProjectiveVariety ℂ sU)
    (hΔ : IsDivisoriallyLogTerminal sX Δ) (P : MMPWithScaling sX sU π d K Δ C)
    {N : ℕ} (hN₀ : 1 ≤ N) (hN : (N : ℕ∞) ≤ P.n) :
    (∀ i ≤ N, IsQFactorial (modelStr sX P.sY i) ∧
      IsDivisoriallyLogTerminal (modelStr sX P.sY i) (divisorSeq Δ P.ΔY i)) ∧
    (∀ i < N, MMP.Flips.IsRelativelyNef ℂ (modelStr sX P.sY i) (modelMap π P.πY i)
      (Divisor.toRDivisor (divisorSeq K P.KY i) + divisorSeq Δ P.ΔY i +
        P.threshold i • divisorSeq C P.CY i)) ∧
    P.threshold 0 ≤ 1 ∧ (∀ i j, i ≤ j → j < N → P.threshold j ≤ P.threshold i) ∧
    0 ≤ P.threshold (N - 1) ∧
    ∃ S : MMPSequence sX sU π d K Δ, S.N = N ∧ S.Y = P.Y ∧ S.sY ≍ P.sY ∧ S.πY ≍ P.πY ∧
      S.KY ≍ P.KY ∧ S.ΔY ≍ P.ΔY ∧ S.R ≍ P.R ∧ S.Z = P.Z ∧ S.sZ ≍ P.sZ ∧ S.πZ ≍ P.πZ ∧
      S.f ≍ P.f ∧ S.fY ≍ P.fp ∧ S.φ ≍ P.φ ∧
      MMP.BCHM.RationalMap.IsWeakLogCanonicalModel sX (modelStr sX S.sY S.N) π
        (modelMap π S.πY S.N) d K (Δ + P.threshold (N - 1) • C)
        (S.composite 0 S.N (Nat.zero_le _) le_rfl) := by
  have hnN : ∀ i, i ≤ N → (i : ℕ∞) ≤ P.n := fun i hi => le_trans (by exact_mod_cast hi) hN
  have hlt : ∀ i, i < N → (i : ℕ∞) < P.n := fun i hi => lt_of_lt_of_le (by exact_mod_cast hi) hN
  refine ⟨fun i hi => ⟨P.isQFactorial i (hnN i hi),
      MMPWithScaling.isDivisoriallyLogTerminal_aux hU' hΔ P i (hnN i hi)⟩,
    fun i hi => P.isRelativelyNef_threshold (hlt i hi), ?_, ?_,
    P.threshold_nonneg (hlt (N - 1) (by omega)), ?_⟩
  · exact P.threshold_zero_le_one (hlt 0 (by omega))
  · exact fun i j hij hj => P.threshold_le_threshold hU' hΔ hij (hlt j hj)
  · exact ⟨P.toMMPSequence hU hU' hΔ hN, rfl, rfl, .rfl, .rfl, .rfl, .rfl, .rfl, rfl, .rfl, .rfl,
      .rfl, .rfl, .rfl, P.isWeakLogCanonicalModel_aux hU hU' hΔ hN₀ hN⟩

end MMP.BCHM
