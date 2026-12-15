module
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepSequenceComposite
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NegativeOfLogDiscrepancy
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionComp
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreTransport
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreExistsProper
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepDiscrepancyMonotone
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepDiscrepancyStrict
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardValuation
import MMP.AlgebraicGeometry.Morphisms.Birational.FromFunctionFieldComp
import MMP.AlgebraicGeometry.Singularities.FunctionFieldIdentification

/-!
# The composite of a minimal model program ending with a nef adjoint divisor is negative

Let `X₀ = X ⤏ X₁ ⤏ ⋯ ⤏ X_N` be a finite sequence of steps `φᵢ : Xᵢ ⤏ Xᵢ₊₁` of a
`(K_X + Δ)`-minimal model program over `U`, with boundaries `Δ₀ = Δ`, `Δᵢ₊₁ = φᵢ_* Δᵢ`, and
suppose that `K_{X_N} + Δ_N` is nef over `U`. Then the composite
`ψ = φ_{N-1} ∘ ⋯ ∘ φ₀ : X ⤏ X_N` is `(K_X + Δ)`-negative.

Indeed `ψ` is a birational contraction over `U` with `ψ_* Δ = Δ_N`, and `K_{X_N} + Δ_N` is
`ℝ`-Cartier since `X_N` is `ℚ`-factorial. A `ψ`-exceptional prime divisor `P` of `X` is
contracted by some step `φₖ`, whose log discrepancy at `ord_P` then strictly increases, while it
does not decrease along the other steps; so `a(ord_P, X, Δ) < a(ord_P, X_N, Δ_N)`, and the
negativity of `ψ` follows from
`BCHM.RationalMap.IsBirationalContractionOver.isNegative_iff_forall_isLogDiscrepancy_lt`.

## Main results

* `BCHM.MMPSequence.isNegative_composite`: the composite `ψ : X ⤏ X_N` of a finite sequence of
  steps of a `(K_X + Δ)`-minimal model program over `U` with `K_{X_N} + Δ_N` nef over `U` is
  `(K_X + Δ)`-negative.

## Implementation notes

The models are indexed from `0`, as in `BCHM.MMPSequence`, so the last model is the model
with index `N` and the composite `ψ` is `S.composite 0 S.N (Nat.zero_le _) le_rfl`. The adjoint
divisor `K_{X_N} + Δ_N` of the last model is written as the push-forward `ψ_*(K_X + Δ)`: as
`ψ` is a birational contraction, `ψ_* K_X` is the divisor on `X_N` of the rational top form
defining `K_X`, hence a canonical divisor of `X_N`, and `ψ_* Δ = Δ_N`. Nefness over `U` is
`Flips.IsRelativelyNef` for the structure morphism `modelMap π S.πY S.N`.

The base field is `ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.BCHM

open MMP.Mori MMP.Fourfold

section AuxStep

open MMP.Flips

section Step

variable {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
  {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
  {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
  {φ : X.RationalMap Y}

/-- The function fields of the source and target of a step are identified through the step: there
is a ring isomorphism `θ : k(Y) → k(X)` inducing `φ` at the generic points. -/
private theorem exists_theta_aux (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (hQ : IsQFactorial sY) :
    ∃ θ : Y.functionField →+* X.functionField, Function.Bijective θ ∧
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
        φ.fromFunctionField := by
  obtain ⟨W, p, q, hpq, -, -, hWl, hWnorm, hWc, -⟩ :=
    h.exists_isCommonResolution (hQ.isCartierCombination _)
  haveI := hWl
  haveI := hWnorm
  haveI := hWc
  have hWv : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  obtain ⟨hh, hinv, hq⟩ := hpq.exists_isInverse_compHom
  exact exists_bijective_ringHom_of_specMap_eq φ.fromFunctionField p q
    hpq.isBirationalMorphism_fst.functionFieldMap_bijective
    hpq.isBirationalMorphism_snd.functionFieldMap_bijective
    (Helpers_lem_voc_sections_non_positive.specMap_functionFieldMap_fromFunctionField_of_isInverse'
      φ p q hh hinv hq)

/-- A step is a map over `ℂ`: at the generic point, `φ` followed by `s_Y` is `s_X`. -/
private theorem step_over_aux (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ) :
    φ.fromFunctionField ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX := by
  have hc := h.isContractionOfExtremalRay
  have hbc := h.isBirationalContractionOver
  have hπs : π ≫ sU = sX := hc.comp_eq_source
  have hπYs : (fY ≫ πZ) ≫ sU = sY := by
    rw [Category.assoc, hc.comp_eq_target, h.comp_eq]
  have hUp := h.isProjectiveVariety_base
  haveI : IsSeparated sU := inferInstance
  haveI : U.IsSeparated := ⟨by rw [← Limits.terminal.comp_from sU]; infer_instance⟩
  have hover : φ.compHom sY = sX.toRationalMap := by
    rw [← hπYs, ← Scheme.RationalMap.compHom_compHom, hbc.isOver,
      ← Scheme.Hom.toRationalMap_comp, hπs]
  have h1 := congrArg Scheme.RationalMap.fromFunctionField hover
  rw [MMP.Flips.RationalMap.fromFunctionField_compHom,
    Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom'] at h1
  exact h1

end Step

section Comp

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- Each step of a sequence is a dominant rational map. -/
private theorem phi_isDominant_aux (S : MMPSequence sX sU π d K Δ) {m : ℕ} (hm : m < S.N) :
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
private theorem composite_succ_aux (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i < j)
    (hj : j ≤ S.N) :
    haveI := phi_isDominant_aux S (lt_of_lt_of_le hij hj)
    S.composite i j hij.le hj = (S.φ i).comp (S.composite (i+1) j hij hj) := by
  unfold MMPSequence.composite
  rw [Nat.decreasingInduction_succ_left]

private theorem composite_self_aux (S : MMPSequence sX sU π d K Δ) {j : ℕ} (hj : j ≤ S.N) :
    S.composite j j le_rfl hj = Scheme.RationalMap.id _ := by
  unfold MMPSequence.composite
  rw [Nat.decreasingInduction_self]

/-- The ring homomorphisms inducing a composite are composites of those inducing the first step
and the rest. -/
private theorem composite_theta_succ_aux (S : MMPSequence sX sU π d K Δ) {i j : ℕ} (hij : i < j)
    (hj : j ≤ S.N) (θi : (S.Y i).functionField →+* (modelSeq X S.Y i).functionField)
    (hθi : Spec.map (CommRingCat.ofHom θi) ≫ (S.Y i).fromSpecStalk (genericPoint (S.Y i)) =
      (S.φ i).fromFunctionField)
    (Θ' : (modelSeq X S.Y j).functionField →+* (S.Y i).functionField)
    (hΘ' : Spec.map (CommRingCat.ofHom Θ') ≫
      (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
      (S.composite (i+1) j hij hj).fromFunctionField) :
    Spec.map (CommRingCat.ofHom (θi.comp Θ')) ≫
      (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
      (S.composite i j hij.le hj).fromFunctionField := by
  haveI := phi_isDominant_aux S (lt_of_lt_of_le hij hj)
  have h1 := Scheme.RationalMap.fromFunctionField_comp (S.φ i) (S.composite (i+1) j hij hj) _ hθi
  rw [composite_succ_aux S hij hj, h1, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact congrArg (fun m => Spec.map (CommRingCat.ofHom θi) ≫ m) hΘ'

end Comp

section Strict

/-- If `θ` induces `φ` at the generic points and `ψ` is inverse to `φ`, then
`Spec k(X) ⟶ Spec k(Y) ⟶ X` along `θ` and `ψ` is the canonical map. -/
private theorem specMap_comp_fromFunctionField_of_isInverse_aux {X M : Scheme.{0}}
    [IsIntegral X] [IsIntegral M] {φ : X.RationalMap M} {ψ : M.RationalMap X}
    (hinv : Mori.RationalMap.IsInverse φ ψ) (θ : M.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ M.fromSpecStalk (genericPoint M) =
      φ.fromFunctionField) :
    Spec.map (CommRingCat.ofHom θ) ≫ ψ.fromFunctionField = X.fromSpecStalk (genericPoint X) := by
  obtain ⟨e, he1, he2⟩ := hinv
  have hx : genericPoint X ∈ e.source :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense e.dense_source
  have hy : genericPoint M ∈ e.target :=
    Helpers_lem_voc_sections_non_positive.genericPoint_mem_of_dense e.dense_target
  have hφ : φ.fromFunctionField = e.source.fromSpecStalkOfMem (genericPoint X) hx ≫
      e.iso.hom ≫ e.target.ι := by
    rw [← he1, Scheme.RationalMap.fromFunctionField_toRationalMap,
      Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' _ hx]
    rfl
  have hψ : ψ.fromFunctionField = e.target.fromSpecStalkOfMem (genericPoint M) hy ≫
      e.iso.inv ≫ e.source.ι := by
    rw [← he2, Scheme.RationalMap.fromFunctionField_toRationalMap,
      Helpers_lem_voc_sections_non_positive.partialMap_fromFunctionField_eq' _ hy]
    rfl
  have c1 : Spec.map (CommRingCat.ofHom θ) ≫ e.target.fromSpecStalkOfMem (genericPoint M) hy =
      e.source.fromSpecStalkOfMem (genericPoint X) hx ≫ e.iso.hom := by
    rw [← cancel_mono e.target.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, hθ, hφ,
      Category.assoc]
  rw [hψ, ← Category.assoc, c1, Category.assoc, Iso.hom_inv_id_assoc,
    Scheme.Opens.fromSpecStalkOfMem_ι]

/-- If an inverse `ψ : Y ⤏ X` of `φ` restricts to an isomorphism `O ≅ O'`, and the generic point
of a prime divisor `P` of `X` lies in `O'`, then `φ_* P` is a prime divisor. -/
private theorem transformPrimeDivisor_ne_none_aux {X Y : Scheme.{0}} [IsIntegral X]
    [IsIntegral Y] [Y.IsSeparated] {φ : X.RationalMap Y} {ψ : Y.RationalMap X}
    (hψ : Mori.RationalMap.IsInverse φ ψ) {O : Y.Opens} {O' : X.Opens}
    (ι : O.toScheme ≅ O'.toScheme) {g : Y.PartialMap X} (hg : g.toRationalMap = ψ)
    (hOg : O ≤ g.domain) (hιg : Y.homOfLE hOg ≫ g.hom = ι.hom ≫ O'.ι) (hO : (O : Set Y).Nonempty)
    (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ O') :
    ∃ F : Mori.PrimeDivisor Y, Mori.RationalMap.transformPrimeDivisor φ P = some F := by
  obtain ⟨e₂, he₂, he₂'⟩ := hψ.symm
  have hOd : Dense (O : Set Y) := O.isOpen.dense hO
  have hO'd : Dense (O' : Set X) := O'.isOpen.dense ⟨_, hP⟩
  let e' : Y.PartialIso X := ⟨O, hOd, O', hO'd, ι⟩
  have he' : e'.toRationalMap = ψ := by
    rw [← hg, Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨O, hOd, le_rfl, hOg, ?_⟩
    have h0 : Y.homOfLE (le_refl O) = 𝟙 _ := by
      rw [← cancel_mono O.ι]
      simp
    change Y.homOfLE (le_refl O) ≫ ι.hom ≫ O'.ι = Y.homOfLE hOg ≫ g.hom
    rw [hιg, h0, Category.id_comp]
  have hφ' : e'.symm.toRationalMap = φ :=
    (MMP.Positivity.PartialIso.symm_toRationalMap_eq (he'.trans he₂.symm)).trans he₂'
  let p : O'.toScheme := ⟨P.genericPoint, hP⟩
  have hco : Order.coheight (O.ι (ι.symm.hom p)) = 1 := by
    rw [Topology.IsOpenEmbedding.coheight_eq _ O.ι.isOpenEmbedding,
      Topology.IsOpenEmbedding.coheight_eq _ ι.symm.hom.isOpenEmbedding,
      ← Topology.IsOpenEmbedding.coheight_eq _ O'.ι.isOpenEmbedding]
    exact P.coheight_genericPoint
  let F : Mori.PrimeDivisor Y := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hco
  have hFg : F.genericPoint = O.ι (ι.symm.hom p) :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hco
  refine ⟨F, MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq (E := F)
    e'.symm.toPartialMap hφ' hP ?_⟩
  exact hFg

section StrictStep

variable {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
  {π : X ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
  {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U} {fY : Y ⟶ Z}
  {φ : X.RationalMap Y}

/-- For a step `φ : X ⤏ Y` of a `(K + Δ)`-minimal model program and a prime divisor `P` of `X`
which is contracted by `φ`, one has `a_ℓ(ord_P, X, Δ) < a_ℓ(ord_P, Y, φ_* Δ)`. -/
private theorem strict_of_contracted_aux (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    (θ : Y.functionField →+* X.functionField) (hθb : Function.Bijective θ)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      φ.fromFunctionField)
    (P : Mori.PrimeDivisor X) (hP : Mori.RationalMap.transformPrimeDivisor φ P = none)
    {KY : Divisor Y} {a b : ℝ}
    (ha : IsLogDiscrepancy sX n K Δ P.divisorialValuation a)
    (hb : IsLogDiscrepancy sY n KY (Mori.RationalMap.transformDivisor φ Δ)
      (P.divisorialValuation.comap θ) b) : a < b := by
  classical
  have hc := h.isContractionOfExtremalRay
  have hXn : IsNormalVariety ℂ sX := hc.isNormalVariety_source
  have hYn : IsNormalVariety ℂ sY := h.isNormalVariety
  haveI : X.IsSeparated := hXn.isSeparated
  haveI : Y.IsSeparated := hYn.isSeparated
  haveI : IsSeparated sX := hXn.1.toIsSeparated
  obtain ⟨E, hE⟩ : ∃ E : ProperDivisorOver ℂ sY,
      E.valuation = P.divisorialValuation.comap θ := by
    obtain ⟨a', ⟨-, -, ⟨-, E, hE⟩, -⟩, -⟩ := id hb
    exact ⟨E, hE⟩
  have hbir := h.isBirationalContractionOver.isBirational
  obtain ⟨ψ, hψ⟩ := hbir.exists_isInverse
  have hspec := specMap_comp_fromFunctionField_of_isInverse_aux hψ θ hθ
  refine IsMMPStep.lt_of_isLogDiscrepancy_of_not_isIsoNear h hψ θ hθ E hE
    E.isGenericPoint_center ?_ ha hb
  rintro ⟨O, O', hyO', ι, g, hg, hOg, hgO⟩
  have hyO : E.f E.E.genericPoint ∈ O := hyO' (Set.mem_singleton _)
  let θ' : X.functionField →+* Y.functionField := (RingEquiv.ofBijective θ hθb).symm.toRingHom
  have hθθ' : ∀ t, θ (θ' t) = t := fun t => (RingEquiv.ofBijective θ hθb).apply_symm_apply t
  have hθ'θ : θ'.comp θ = RingHom.id _ :=
    RingHom.ext fun t => (RingEquiv.ofBijective θ hθb).symm_apply_apply t
  have hθ'spec : Spec.map (CommRingCat.ofHom θ') ≫ X.fromSpecStalk (genericPoint X) =
      ψ.fromFunctionField := by
    rw [← hspec, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ'θ,
      CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
  let E' : ProperDivisorOver ℂ sX :=
    ⟨Mori.DivisorOver.ofPrimeDivisor ℂ hXn P, (inferInstance : IsProper (𝟙 X))⟩
  have hE'val : E'.valuation = P.divisorialValuation := Valuation.ext fun t => by
    change P.divisorialValuation (functionFieldMap (𝟙 X) t) = _
    rw [Mori.functionFieldMap_id_apply]
  have hDE : E'.valuation = E.valuation.comap θ' := by
    rw [hE'val, hE]
    refine Valuation.ext fun t => ?_
    simp only [Valuation.comap_apply, RingHom.coe_comp, Function.comp_apply]
    rw [hθθ']
  have hcen := ProperDivisorOver.isGenericPoint_center_of_restrict_eq_iso θ' hθ'spec ι
    ⟨g, hg, hOg, hgO⟩ E E' hDE E.isGenericPoint_center hyO
  have hηP : IsGenericPoint P.genericPoint (E'.center : Set X) := by
    rw [IsGenericPoint, ProperDivisorOver.coe_center]
    change closure {P.genericPoint} = (𝟙 X) '' (P.support : Set X)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure P]
    simp
  have hηO' : P.genericPoint ∈ O' := by
    have := hcen.eq hηP
    rw [← this]
    exact (ι.hom ⟨E.f E.E.genericPoint, hyO⟩).2
  obtain ⟨F, hF⟩ := transformPrimeDivisor_ne_none_aux hψ ι hg hOg hgO ⟨_, hyO⟩ P hηO'
  rw [hP] at hF
  exact absurd hF (by simp)

end StrictStep

end Strict

section Seq

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- The log discrepancy of a valuation on the model `Xᵢ` of a sequence, for the divisor `Δᵢ`. -/
private abbrev LD (S : MMPSequence sX sU π d K Δ) (i : ℕ) (K' : Divisor (modelSeq X S.Y i))
    (v : Valuation (modelSeq X S.Y i).functionField ℤᵐ⁰) (b : ℝ) : Prop :=
  MMP.Flips.IsLogDiscrepancy (modelStr sX S.sY i) d K' (divisorSeq Δ S.ΔY i) v b

/-- Every structure morphism `πᵢ : Xᵢ ⟶ U`, `i ≤ N`, is projective. -/
private theorem isGrothendieckProjective_modelMap_aux (S : MMPSequence sX sU π d K Δ) {j : ℕ}
    (hj : j ≤ S.N) : IsGrothendieckProjective (modelMap π S.πY j) := by
  have hU := S.isProjectiveVariety_base
  have hXj := S.isProjectiveVariety j hj
  haveI := hU.toIsVariety
  have hμ : modelMap π S.πY j ≫ sU = modelStr sX S.sY j := S.comp_eq j hj
  exact (IsProjectiveMorphism.of_comp (modelMap π S.πY j) sU (hμ ▸ hXj.isProjective)).isProjective

/-- The identity of a model is a birational contraction. -/
private theorem isBirationalContractionOver_id_aux (S : MMPSequence sX sU π d K Δ) {j : ℕ}
    (hj : j ≤ S.N) :
    RationalMap.IsBirationalContractionOver (modelMap π S.πY j) (modelMap π S.πY j)
      (Scheme.RationalMap.id (modelSeq X S.Y j)) := by
  have hproj := isGrothendieckProjective_modelMap_aux S hj
  have hn := S.isNormalVariety j hj
  exact RationalMap.isBirationalContractionOver_toRationalMap hn.1 hn (f := 𝟙 _)
    (Category.id_comp _) (isBirationalMorphism_of_isIso _) hproj hproj (Category.id_comp _)

/-- A composite of steps of a sequence is a birational contraction over `U`. -/
private theorem isBirationalContractionOver_composite_aux (S : MMPSequence sX sU π d K Δ) :
    ∀ (m i j : ℕ) (hm : i + m = j) (hj : j ≤ S.N),
      RationalMap.IsBirationalContractionOver (modelMap π S.πY i) (modelMap π S.πY j)
        (S.composite i j (by omega) hj)
  | 0, i, j, hm, hj => by
    obtain rfl : i = j := by omega
    rw [composite_self_aux S hj]
    exact isBirationalContractionOver_id_aux S hj
  | m + 1, i, j, hm, hj => by
    have hij : i < j := by omega
    have hiN : i < S.N := lt_of_lt_of_le hij hj
    haveI := phi_isDominant_aux S hiN
    rw [composite_succ_aux S hij hj]
    have hstep := S.isMMPStep i hiN
    have hϕ : RationalMap.IsBirationalContractionOver (modelMap π S.πY i)
        (modelMap π S.πY (i + 1)) (S.φ i) := by
      have := hstep.isBirationalContractionOver
      rw [S.fY_comp_eq i hiN] at this
      exact this
    have hφ := isBirationalContractionOver_composite_aux S m (i + 1) j (by omega) hj
    haveI : Nonempty (modelSeq X S.Y (i + 1)) := inferInstance
    haveI : U.IsSeparated := ⟨by
      haveI := S.isProjectiveVariety_base.toIsVariety
      haveI : IsSeparated sU := inferInstance
      rw [← Limits.terminal.comp_from sU]; infer_instance⟩
    exact RationalMap.IsBirationalContractionOver.comp hϕ hφ (S.isNormalVariety i (by omega))

/-- The transform of a prime divisor along the identity is itself. -/
private theorem transformPrimeDivisor_id_aux {Z : Scheme.{0}} [IsReduced Z]
    [IsSeparated (Z ↘ Limits.terminal Scheme)] (G : Mori.PrimeDivisor Z) :
    Mori.RationalMap.transformPrimeDivisor (Scheme.RationalMap.id Z) G = some G :=
  (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff (𝟙 Z) G G).mpr rfl

/-- The transform along the identity is the identity. -/
private theorem transformDivisor_id_aux {Z : Scheme.{0}} [IsReduced Z]
    [IsSeparated (Z ↘ Limits.terminal Scheme)] {R : Type*} [AddCommMonoid R]
    (D : DivisorWithCoeffs R Z) :
    Mori.RationalMap.transformDivisor (Scheme.RationalMap.id Z) D = D := by
  have hφ : Mori.RationalMap.transformPrimeDivisor (X := Z) (Scheme.RationalMap.id Z) = some :=
    funext transformPrimeDivisor_id_aux
  change DivisorWithCoeffs.mapPrimeDivisors _ D = D
  rw [hφ]
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' hD hD' => rw [map_add, hD, hD']
  | single G r => rw [DivisorWithCoeffs.mapPrimeDivisors_single]; rfl

/-- The transform of a divisor along a composite of steps is the transform of its transform
along the first step. -/
private theorem transformDivisor_composite_succ_aux (S : MMPSequence sX sU π d K Δ) {i j : ℕ}
    (hij : i < j) (hj : j ≤ S.N) {R : Type*} [AddCommMonoid R]
    (B : DivisorWithCoeffs R (modelSeq X S.Y i)) :
    Mori.RationalMap.transformDivisor (S.composite i j hij.le hj) B =
      Mori.RationalMap.transformDivisor (S.composite (i + 1) j hij hj)
        (Mori.RationalMap.transformDivisor (S.φ i) B) := by
  have hiN : i < S.N := lt_of_lt_of_le hij hj
  haveI hdom : (S.φ i).IsDominant := phi_isDominant_aux S hiN
  have hϕ : RationalMap.IsBirationalContractionOver (modelMap π S.πY i)
      (modelMap π S.πY (i + 1)) (S.φ i) := by
    have := (S.isMMPStep i hiN).isBirationalContractionOver
    rw [S.fY_comp_eq i hiN] at this
    exact this
  have hφ := isBirationalContractionOver_composite_aux S (j - (i + 1)) (i + 1) j (by omega) hj
  have key := RationalMap.IsBirationalContractionOver.transformDivisor_comp (φ := S.φ i)
    (sX := modelStr sX S.sY i) (sY := S.sY i) (sZ := modelStr sX S.sY j)
    (S.isNormalVariety i hiN.le) (S.isNormalVariety (i + 1) (by omega)) (S.isNormalVariety j hj)
    hϕ hφ B
  rw [composite_succ_aux S hij hj]
  exact key

/-- If a prime divisor is not transformed by a composite of steps, then at the first step it is
either not transformed, or its transform is not transformed by the rest. -/
private theorem transformPrimeDivisor_composite_succ_aux (S : MMPSequence sX sU π d K Δ) {i j : ℕ}
    (hij : i < j) (hj : j ≤ S.N) (P : Mori.PrimeDivisor (modelSeq X S.Y i))
    (hP : Mori.RationalMap.transformPrimeDivisor (S.composite i j hij.le hj) P = none)
    {Q : Mori.PrimeDivisor (modelSeq X S.Y (i + 1))}
    (hQ : Mori.RationalMap.transformPrimeDivisor (S.φ i) P = some Q) :
    Mori.RationalMap.transformPrimeDivisor (S.composite (i + 1) j hij hj) Q = none := by
  have h1 := transformDivisor_composite_succ_aux S hij hj (Finsupp.single P (1 : ℕ))
  rw [Mori.RationalMap.transformDivisor_single_of_eq_none hP 1,
    Mori.RationalMap.transformDivisor_single_of_eq_some hQ 1] at h1
  cases hQ' : Mori.RationalMap.transformPrimeDivisor (S.composite (i + 1) j hij hj) Q with
  | none => rfl
  | some Q' =>
    have h2 : Mori.RationalMap.transformDivisor (S.composite (i + 1) j hij hj)
        (Finsupp.single Q (1 : ℕ)) = Finsupp.single Q' 1 :=
      Mori.RationalMap.transformDivisor_single_of_eq_some hQ' 1
    exact absurd (h1.trans h2) (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))

/-- The transform of the divisors `Δᵢ` along a composite of steps is `Δⱼ`. -/
private theorem transformDivisor_composite_Δ_aux (S : MMPSequence sX sU π d K Δ) :
    ∀ (m i j : ℕ) (hm : i + m = j) (hj : j ≤ S.N),
      Mori.RationalMap.transformDivisor (S.composite i j (by omega) hj) (divisorSeq Δ S.ΔY i) =
        divisorSeq Δ S.ΔY j
  | 0, i, j, hm, hj => by
    obtain rfl : i = j := by omega
    rw [composite_self_aux S hj]
    haveI := (S.isNormalVariety i hj).isSeparated
    exact transformDivisor_id_aux _
  | m + 1, i, j, hm, hj => by
    have hij : i < j := by omega
    have hiN : i < S.N := lt_of_lt_of_le hij hj
    rw [transformDivisor_composite_succ_aux S hij hj]
    have h1 : Mori.RationalMap.transformDivisor (S.φ i) (divisorSeq Δ S.ΔY i) =
        divisorSeq Δ S.ΔY (i + 1) := (S.ΔY_eq i hiN).symm
    rw [h1]
    exact transformDivisor_composite_Δ_aux S m (i + 1) j (by omega) hj

/-- A divisor of the function field of `Xᵢ` which has a log discrepancy, transported to the next
model `Xᵢ₊₁ ≠ X_N`, has a log discrepancy there. -/
private theorem exists_ld_succ_aux (S : MMPSequence sX sU π d K Δ) {i : ℕ} (hi1 : i + 1 < S.N)
    [LocallyOfFiniteType (S.sY i)] (θi : (S.Y i).functionField →+* (modelSeq X S.Y i).functionField)
    (hθb : Function.Bijective θi)
    (hov : Spec.map (CommRingCat.ofHom θi) ≫ (S.Y i).fromSpecStalk (genericPoint (S.Y i)) ≫
      S.sY i = (modelSeq X S.Y i).fromSpecStalk (genericPoint (modelSeq X S.Y i)) ≫
        modelStr sX S.sY i)
    {K' : Divisor (modelSeq X S.Y i)} {v : Valuation (modelSeq X S.Y i).functionField ℤᵐ⁰}
    {b : ℝ} (hb : LD S i K' v b) :
    ∃ b₁, MMP.Flips.IsLogDiscrepancy (S.sY i) d (S.KY i) (S.ΔY i) (v.comap θi) b₁ := by
  obtain ⟨a, ⟨-, -, ⟨hdiv, -⟩, -⟩, -⟩ := hb
  have hdiv₁ := hdiv.comap_of_bijective (sY := S.sY i) hθb hov
  haveI hproj : Mori.IsProjectiveVariety ℂ (S.sY i) := S.isProjectiveVariety (i + 1) hi1.le
  obtain ⟨-, D, hD⟩ := IsDivisorOfFunctionField.hasNonemptyCenter
    (inferInstance : Mori.IsProperVariety ℂ (S.sY i)) hdiv₁
  have hstep := S.isMMPStep (i + 1) hi1
  have hK : Divisor.IsCanonicalDivisor (modelStr sX S.sY (i + 1)) d (divisorSeq K S.KY (i + 1)) :=
    hstep.isLogCanonical.2.1
  have hcc := (S.isQFactorial (i + 1) hi1.le).isCartierCombination
    (Divisor.toRDivisor (divisorSeq K S.KY (i + 1)) + divisorSeq Δ S.ΔY (i + 1))
  obtain ⟨b₁, hb₁⟩ :=
    MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
      (S.isNormalVariety (i + 1) hi1.le) hK hcc D
  exact ⟨b₁, by rwa [← hD]⟩

/-- Along the steps `i, …, j - 1` of a sequence, the log discrepancy of a divisor does not
decrease, and that of a prime divisor contracted by the composite strictly increases. Here
`Θ : k(Xⱼ) → k(Xᵢ)` is the identification of function fields through the composite. -/
private theorem chain_main_aux (S : MMPSequence sX sU π d K Δ)
    (θ : ∀ k, k < S.N → (S.Y k).functionField →+* (modelSeq X S.Y k).functionField)
    (hθb : ∀ k (hk : k < S.N), Function.Bijective (θ k hk))
    (hθ : ∀ k (hk : k < S.N), Spec.map (CommRingCat.ofHom (θ k hk)) ≫
      (S.Y k).fromSpecStalk (genericPoint (S.Y k)) = (S.φ k).fromFunctionField)
    (hov : ∀ k (hk : k < S.N), Spec.map (CommRingCat.ofHom (θ k hk)) ≫
      (S.Y k).fromSpecStalk (genericPoint (S.Y k)) ≫ S.sY k =
      (modelSeq X S.Y k).fromSpecStalk (genericPoint (modelSeq X S.Y k)) ≫ modelStr sX S.sY k)
    {j : ℕ} (hj : j ≤ S.N) :
    ∀ (m i : ℕ) (hi : i + m = j)
      (Θ : (modelSeq X S.Y j).functionField →+* (modelSeq X S.Y i).functionField)
      (hΘ : Spec.map (CommRingCat.ofHom Θ) ≫
        (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
        (S.composite i j (by omega) hj).fromFunctionField),
      (∀ (K' : Divisor (modelSeq X S.Y i)) (K'' : Divisor (modelSeq X S.Y j))
        (v : Valuation (modelSeq X S.Y i).functionField ℤᵐ⁰) (b b' : ℝ),
        LD S i K' v b → LD S j K'' (v.comap Θ) b' → b ≤ b') ∧
      (∀ (P : Mori.PrimeDivisor (modelSeq X S.Y i)),
        Mori.RationalMap.transformPrimeDivisor (S.composite i j (by omega) hj) P = none →
        ∀ (K' : Divisor (modelSeq X S.Y i)) (K'' : Divisor (modelSeq X S.Y j)) (b b' : ℝ),
        LD S i K' P.divisorialValuation b →
        LD S j K'' (P.divisorialValuation.comap Θ) b' → b < b')
  | 0, i, hi, Θ, hΘ => by
    obtain rfl : i = j := by omega
    have hΘid : Θ = RingHom.id _ := by
      refine Scheme.specMap_comp_fromSpecStalk_inj.mp ?_
      rw [hΘ, composite_self_aux S hj, Scheme.RationalMap.fromFunctionField_id,
        CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    subst hΘid
    refine ⟨fun K' K'' v b b' hb hb' => ?_, fun P hP => ?_⟩
    · rw [Valuation.comap_id] at hb'
      exact (hb.eq hb').le
    · haveI := (S.isNormalVariety i hj).isSeparated
      rw [composite_self_aux S hj, transformPrimeDivisor_id_aux] at hP
      exact absurd hP (by simp)
  | m + 1, i, hi, Θ, hΘ => by
    have hij : i < j := by omega
    have hiN : i < S.N := lt_of_lt_of_le hij hj
    haveI hdom : (S.φ i).IsDominant := phi_isDominant_aux S hiN
    haveI : LocallyOfFiniteType (S.sY i) := S.locallyOfFiniteType (i + 1)
    have hstep := S.isMMPStep i hiN
    have hθbi := hθb i hiN
    have hθi := hθ i hiN
    have hovi := hov i hiN
    let e := RingEquiv.ofBijective (θ i hiN) hθbi
    let Θ' : (modelSeq X S.Y j).functionField →+* (S.Y i).functionField :=
      e.symm.toRingHom.comp Θ
    have hΘeq : (θ i hiN).comp Θ' = Θ := RingHom.ext fun t => e.apply_symm_apply _
    have hΘ' : Spec.map (CommRingCat.ofHom Θ') ≫
        (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
        (S.composite (i + 1) j hij hj).fromFunctionField := by
      have h1 := Scheme.RationalMap.fromFunctionField_comp (S.φ i)
        (S.composite (i + 1) j hij hj) _ hθi
      rw [composite_succ_aux S hij hj, h1, ← hΘeq, CommRingCat.ofHom_comp, Spec.map_comp,
        Category.assoc] at hΘ
      haveI : IsIso (CommRingCat.ofHom (θ i hiN)) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hθbi
      exact (cancel_epi (Spec.map (CommRingCat.ofHom (θ i hiN)))).mp hΘ
    have ih := chain_main_aux S θ hθb hθ hov hj m (i + 1) (by omega) Θ' hΘ'
    have hΔ : Mori.RationalMap.transformDivisor (S.φ i) (divisorSeq Δ S.ΔY i) = S.ΔY i :=
      (S.ΔY_eq i hiN).symm
    have hKi : Divisor.IsCanonicalDivisor (modelStr sX S.sY i) d (divisorSeq K S.KY i) :=
      hstep.isLogCanonical.2.1
    have hcci := (S.isQFactorial i hiN.le).isCartierCombination
      (Divisor.toRDivisor (divisorSeq K S.KY i) + divisorSeq Δ S.ΔY i)
    have hconv : ∀ (K' : Divisor (modelSeq X S.Y i))
        (v : Valuation (modelSeq X S.Y i).functionField ℤᵐ⁰) (b : ℝ),
        LD S i K' v b → LD S i (divisorSeq K S.KY i) v b := fun _ _ _ hb =>
      IsLogDiscrepancy.of_isCanonicalDivisor hKi hcci hb
    have hcomapΘ : ∀ v : Valuation (modelSeq X S.Y i).functionField ℤᵐ⁰,
        v.comap Θ = (v.comap (θ i hiN)).comap Θ' := fun v => by
      rw [← Valuation.comap_comp v Θ' (θ i hiN), hΘeq]
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · subst hm0
      obtain rfl : j = i + 1 := by omega
      have hΘ'id : Θ' = RingHom.id (modelSeq X S.Y (i + 1)).functionField := by
        refine (Scheme.specMap_comp_fromSpecStalk_inj
          (R := (modelSeq X S.Y (i + 1)).functionField)).mp (hΘ'.trans ?_)
        rw [composite_self_aux S hj, Scheme.RationalMap.fromFunctionField_id,
          CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
      have hcomap : ∀ v : Valuation (modelSeq X S.Y i).functionField ℤᵐ⁰,
          v.comap Θ = v.comap (θ i hiN) := fun v => by
        refine Valuation.ext fun t => ?_
        rw [← hΘeq]
        exact congrArg v (congrArg (θ i hiN) (RingHom.congr_fun hΘ'id t))
      refine ⟨fun K' K'' v b b' hb hb' => ?_, fun P hP K' K'' b b' hb hb' => ?_⟩
      · rw [hcomap] at hb'
        have hb'' : MMP.Flips.IsLogDiscrepancy (S.sY i) d K'' (Mori.RationalMap.transformDivisor
            (S.φ i) (divisorSeq Δ S.ΔY i)) (v.comap (θ i hiN)) b' := by
          rwa [hΔ]
        exact hstep.le_of_isLogDiscrepancy (θ i hiN) hθi (hconv K' v b hb) hb''
      · rw [hcomap] at hb'
        cases hφP : Mori.RationalMap.transformPrimeDivisor (S.φ i) P with
        | none =>
          have hb'' : MMP.Flips.IsLogDiscrepancy (S.sY i) d K'' (Mori.RationalMap.transformDivisor
              (S.φ i) (divisorSeq Δ S.ΔY i)) (P.divisorialValuation.comap (θ i hiN)) b' := by
            rwa [hΔ]
          exact strict_of_contracted_aux hstep (θ i hiN) hθbi hθi P hφP (hconv K' _ b hb) hb''
        | some Q =>
          have h1 := transformPrimeDivisor_composite_succ_aux S hij hj P hP hφP
          haveI := (S.isNormalVariety (i + 1) hj).isSeparated
          have h2 : Mori.RationalMap.transformPrimeDivisor
              (Scheme.RationalMap.id (modelSeq X S.Y (i + 1))) Q = some Q :=
            transformPrimeDivisor_id_aux (Z := modelSeq X S.Y (i + 1)) Q
          rw [composite_self_aux S hj] at h1
          exact absurd (h1.symm.trans h2) (by simp)
    · have hi1 : i + 1 < S.N := by omega
      refine ⟨fun K' K'' v b b' hb hb' => ?_, fun P hP K' K'' b b' hb hb' => ?_⟩
      · obtain ⟨b₁, hb₁⟩ := exists_ld_succ_aux S hi1 (θ i hiN) hθbi hovi hb
        have hb₁' : MMP.Flips.IsLogDiscrepancy (S.sY i) d (S.KY i)
            (Mori.RationalMap.transformDivisor (S.φ i) (divisorSeq Δ S.ΔY i))
            (v.comap (θ i hiN)) b₁ := by
          rwa [hΔ]
        have h1 := hstep.le_of_isLogDiscrepancy (θ i hiN) hθi (hconv K' v b hb) hb₁'
        rw [hcomapΘ] at hb'
        exact h1.trans (ih.1 (S.KY i) K'' (v.comap (θ i hiN)) b₁ b' hb₁ hb')
      · obtain ⟨b₁, hb₁⟩ := exists_ld_succ_aux S hi1 (θ i hiN) hθbi hovi hb
        have hb₁' : MMP.Flips.IsLogDiscrepancy (S.sY i) d (S.KY i)
            (Mori.RationalMap.transformDivisor (S.φ i) (divisorSeq Δ S.ΔY i))
            (P.divisorialValuation.comap (θ i hiN)) b₁ := by
          rwa [hΔ]
        rw [hcomapΘ] at hb'
        cases hφP : Mori.RationalMap.transformPrimeDivisor (S.φ i) P with
        | none =>
          have h1 := strict_of_contracted_aux hstep (θ i hiN) hθbi hθi P hφP (hconv K' _ b hb) hb₁'
          exact h1.trans_le (ih.1 (S.KY i) K'' _ b₁ b' hb₁ hb')
        | some Q =>
          have hQ := transformPrimeDivisor_composite_succ_aux S hij hj P hP hφP
          haveI : (S.Y i).IsSeparated := hstep.isNormalVariety.isSeparated
          have hval := Mori.RationalMap.IsBirational.divisorialValuation_comap_eq
            hstep.isBirationalContractionOver.isBirational (θ i hiN) hθi hφP
          have h1 := hstep.le_of_isLogDiscrepancy (θ i hiN) hθi (hconv K' _ b hb) hb₁'
          rw [hval] at hb₁ hb'
          exact h1.trans_lt (ih.2 Q hQ (S.KY i) K'' b₁ b' hb₁ hb')

/-- The identifications of function fields along a composite of steps, built from those of the
steps. -/
private theorem exists_theta_composite_aux (S : MMPSequence sX sU π d K Δ)
    (θ : ∀ k, k < S.N → (S.Y k).functionField →+* (modelSeq X S.Y k).functionField)
    (hθ : ∀ k (hk : k < S.N), Spec.map (CommRingCat.ofHom (θ k hk)) ≫
      (S.Y k).fromSpecStalk (genericPoint (S.Y k)) = (S.φ k).fromFunctionField)
    {j : ℕ} (hj : j ≤ S.N) :
    ∀ (m i : ℕ) (hi : i + m = j),
      ∃ Θ : (modelSeq X S.Y j).functionField →+* (modelSeq X S.Y i).functionField,
        Spec.map (CommRingCat.ofHom Θ) ≫
          (modelSeq X S.Y j).fromSpecStalk (genericPoint (modelSeq X S.Y j)) =
          (S.composite i j (by omega) hj).fromFunctionField
  | 0, i, hi => by
    obtain rfl : i = j := by omega
    refine ⟨RingHom.id _, ?_⟩
    rw [composite_self_aux S hj, Scheme.RationalMap.fromFunctionField_id, CommRingCat.ofHom_id,
      Spec.map_id, Category.id_comp]
  | m + 1, i, hi => by
    have hij : i < j := by omega
    have hiN : i < S.N := lt_of_lt_of_le hij hj
    obtain ⟨Θ', hΘ'⟩ := exists_theta_composite_aux S θ hθ hj m (i + 1) (by omega)
    exact ⟨(θ i hiN).comp Θ', composite_theta_succ_aux S hij hj (θ i hiN) (hθ i hiN) Θ' hΘ'⟩

end Seq

section Exceptional

/-- A prime divisor with a transform is not exceptional. -/
private theorem not_isExceptional_of_transformPrimeDivisor_eq_some {X' Y' : Scheme.{0}}
    {φ : X'.RationalMap Y'} {P : Mori.PrimeDivisor X'} {E : Mori.PrimeDivisor Y'}
    (h : Mori.RationalMap.transformPrimeDivisor φ P = some E) :
    ¬ Mori.RationalMap.IsExceptional φ P := by
  rw [Mori.RationalMap.isExceptional_iff]
  intro H
  obtain ⟨hdef, -⟩ := Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h
  have h2 := H hdef
  have hsupp := Mori.RationalMap.support_transformPrimeDivisor h
  have h3 : closedsCodimension (Mori.RationalMap.transform φ P.idealSheaf.support) = 1 := by
    have : Mori.RationalMap.transform φ P.idealSheaf.support =
        ⟨_, (TopologicalSpace.IrreducibleCloseds.closureSingleton E.genericPoint).isClosed⟩ := by
      ext1
      rw [← hsupp, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      rfl
    rw [this, closedsCodimension_coe]
    exact E.codimension_closure_genericPoint
  rw [h3] at h2
  norm_num at h2

/-- An exceptional prime divisor has no transform. -/
private theorem transformPrimeDivisor_eq_none_of_isExceptional_aux {X' Y' : Scheme.{0}}
    {φ : X'.RationalMap Y'} {P : Mori.PrimeDivisor X'}
    (h : Mori.RationalMap.IsExceptional φ P) :
    Mori.RationalMap.transformPrimeDivisor φ P = none := by
  cases hP : Mori.RationalMap.transformPrimeDivisor φ P with
  | none => rfl
  | some E => exact absurd h (not_isExceptional_of_transformPrimeDivisor_eq_some hP)

end Exceptional

end AuxStep

variable {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
  {sU : U ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
  [LocallyOfFiniteType sX] {π : X ⟶ U} {d : ℕ} {K : Divisor X} {Δ : RDivisor X}

/-- Let `S` be a finite sequence of steps of a `(K + Δ)`-minimal model program over `U`, with
last model `X_N` and composite `ψ : X ⤏ X_N` of its steps, such that
`K_{X_N} + Δ_N = ψ_*(K + Δ)` is nef over `U`. Then `ψ` is `(K + Δ)`-negative. -/
@[mmp "lem_bsl_composite_negative"]
public theorem MMPSequence.isNegative_composite (S : MMPSequence sX sU π d K Δ)
    (hnef : MMP.Flips.IsRelativelyNef ℂ (modelStr sX S.sY S.N) (modelMap π S.πY S.N)
      (Mori.RationalMap.transformDivisor (S.composite 0 S.N (Nat.zero_le _) le_rfl)
        (Divisor.toRDivisor K + Δ))) :
    RationalMap.IsNegative sX (modelStr sX S.sY S.N) π (modelMap π S.πY S.N)
      (S.composite 0 S.N (Nat.zero_le _) le_rfl) (Divisor.toRDivisor K + Δ) := by
  classical
  have hθex : ∀ k (hk : k < S.N),
      ∃ θ : (S.Y k).functionField →+* (modelSeq X S.Y k).functionField, Function.Bijective θ ∧
        Spec.map (CommRingCat.ofHom θ) ≫ (S.Y k).fromSpecStalk (genericPoint (S.Y k)) =
          (S.φ k).fromFunctionField := by
    intro k hk
    haveI : LocallyOfFiniteType (S.sY k) := S.locallyOfFiniteType (k + 1)
    exact exists_theta_aux (S.isMMPStep k hk) (S.isQFactorial (k + 1) hk)
  choose θ hθb hθ using hθex
  have hov : ∀ k (hk : k < S.N), Spec.map (CommRingCat.ofHom (θ k hk)) ≫
      (S.Y k).fromSpecStalk (genericPoint (S.Y k)) ≫ S.sY k =
      (modelSeq X S.Y k).fromSpecStalk (genericPoint (modelSeq X S.Y k)) ≫
        modelStr sX S.sY k := by
    intro k hk
    haveI : LocallyOfFiniteType (S.sY k) := S.locallyOfFiniteType (k + 1)
    rw [← Category.assoc, hθ k hk]
    exact step_over_aux (S.isMMPStep k hk)
  obtain ⟨Θ, hΘ⟩ := exists_theta_composite_aux S θ hθ le_rfl S.N 0 (by omega)
  have hbc := isBirationalContractionOver_composite_aux S S.N 0 S.N (by omega) le_rfl
  have hK : K.IsCanonicalDivisor sX d := S.isLogCanonical.2.1
  have hbd := S.isLogCanonical.1.isBoundary
  have hKΔ : MMP.Flips.IsCartierCombination (Divisor.toRDivisor K + Δ) :=
    (S.isQFactorial 0 (Nat.zero_le _)).isCartierCombination _
  have hlogpair : IsLogPair sX Δ :=
    ⟨S.isNormalVariety 0 (Nat.zero_le _),
      DivisorWithCoeffs.isEffective_iff_nonneg.2 (fun P => (hbd P).1), d, K, hK, hKΔ⟩
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    (S.isProjectiveVariety 0 (Nat.zero_le _)).isQuasiProjectiveVariety
  have hYq : Mori.IsQuasiProjectiveVariety ℂ (modelStr sX S.sY S.N) :=
    (S.isProjectiveVariety S.N le_rfl).isQuasiProjectiveVariety
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    S.isProjectiveVariety_base.isQuasiProjectiveVariety
  refine (RationalMap.IsBirationalContractionOver.isNegative_iff_forall_isLogDiscrepancy_lt
    hXq (S.isNormalVariety S.N le_rfl) hYq hUq (S.comp_eq 0 (Nat.zero_le _))
    (S.comp_eq S.N le_rfl) hbc hK hlogpair hKΔ hnef Θ hΘ).2 ?_
  intro F hF b b' hb hb'
  have hnone := transformPrimeDivisor_eq_none_of_isExceptional_aux hF
  have hΔN := transformDivisor_composite_Δ_aux S S.N 0 S.N (by omega) le_rfl
  have hb'' : LD S S.N (Mori.RationalMap.transformDivisor
      (S.composite 0 S.N (Nat.zero_le _) le_rfl) K) (F.divisorialValuation.comap Θ) b' := by
    change MMP.Flips.IsLogDiscrepancy (modelStr sX S.sY S.N) d _ (divisorSeq Δ S.ΔY S.N) _ _
    rw [← hΔN]
    exact hb'
  exact (chain_main_aux S θ hθb hθ hov le_rfl S.N 0 (by omega) Θ hΘ).2 F hnone K _ b b' hb hb''

end MMP.BCHM
