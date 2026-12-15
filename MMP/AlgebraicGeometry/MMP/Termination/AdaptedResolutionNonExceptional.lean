module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Termination.AdaptedResolution
public import MMP.AlgebraicGeometry.MMP.Termination.RestrictionSetting
public import MMP.AlgebraicGeometry.Singularities.Pair.TerminalPair
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentEffective
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformLocalRing
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfFormIsCanonical
public import MMP.AlgebraicGeometry.Divisor.Canonical.CrepantPullback
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints
public import MMP.AlgebraicGeometry.Geometrically.AlgClosedBaseChange.TopForms
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Non-exceptional divisors on an adapted resolution of a terminal restriction

Let `(π, π_Y, Δ, φ)` be a restriction setting over `U`, with `S = ⌊Δ⌋`, `T = φ_* S` normal and
`Θ = (Δ - S)|_S`, such that `(S, Θ)` is terminal, and let `(W, p, q, Θ_R, Ψ_R, σ, ρ, ρ_T)` be an
adapted resolution, with `R = p⁻¹_* S`, `f = p|_R : R ⟶ S` and `g = q|_R : R ⟶ T`. Then every
prime divisor `Q` of `R` with `g_* Q ≠ 0` has `f_* Q ≠ 0`.

Indeed, if `f_* Q = 0`, then `(R, f, Q)` is an exceptional divisor over `S`; since
`K_R + Θ_R = f^*(K_S + Θ)`, its log discrepancy over `(S, Θ)` is `1 - coeff_Q Θ_R`, which is `> 1`
as `(S, Θ)` is terminal, so `coeff_Q Θ_R < 0`. On the other hand `Q` is the only prime divisor
of `R` over `g_* Q`, so `coeff_Q Ψ_R = coeff_{g_* Q} (g_* Ψ_R) ≥ 0`, the different
`g_* Ψ_R = Diff_T(φ_* Δ - T)` being effective. This contradicts `Ψ_R ≤ Θ_R`.

## Main results

* `BCHM.IsAdaptedResolution.transformPrimeDivisor_ne_none_of_transformPrimeDivisor_ne_none`:
  a prime divisor of `R` which is not `g`-exceptional is not `f`-exceptional.

## Implementation notes

For the proper birational morphisms `f` and `g`, a prime divisor `Q` of `R` is exceptional
exactly when its push-forward vanishes, that is, when its image has codimension at least two.
The push-forward `f_* Q` of a prime divisor is
`Mori.RationalMap.transformPrimeDivisor f.toRationalMap Q`, and `f_* Q = 0` is the value `none`.

The dimension of `X` is written `n + 1`, as in `BCHM.IsAdaptedResolution`. The restriction
`Θ = (Δ - S)|_S` is given as a divisor satisfying `Mori.RDivisor.IsRestriction`, which determines
it; the condition `⌊Δ⌋ = S` is a field of the adapted resolution. The prime divisors `S`, `T` and
`R` carry their reduced closed subscheme structures, and the instances on `S` needed to speak of
the pair `(S, Θ)` are instance arguments.

[BCHM] works over `ℂ`; the statement is given over any field of characteristic zero.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.Mori

/-- A closed immersion from a normal integral scheme into a normal variety is a normal variety. -/
private theorem isNormalVariety_comp_of_isClosedImmersion' {k : Type u} [Field k]
    {X S : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {j : S ⟶ X}
    [IsClosedImmersion j] [IsIntegral S] [IsNormal S] : IsNormalVariety k (j ≫ sX) := by
  haveI := hX.1.toIsSeparated
  haveI := hX.1.toLocallyOfFiniteType
  haveI := hX.1.toQuasiCompact
  exact ⟨(isVariety_iff k (j ≫ sX)).mpr ⟨inferInstance, inferInstance, inferInstance,
    inferInstance⟩, inferInstance⟩

/-- A closed immersion whose image is a prime divisor sends the generic point to that of the
divisor. -/
private theorem map_genericPoint_eq_of_range' {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral S] (j : S ⟶ X) (P : PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) : j (genericPoint S) = P.genericPoint := by
  have hξ : P.genericPoint ∈ Set.range j.base := by
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs⟩ := hξ
  have h1 : j (genericPoint S) ⤳ P.genericPoint := by
    rw [← hs]
    exact j.base.hom.map_specializes ((genericPoint_spec S).specializes (Set.mem_univ s))
  have h2 : j (genericPoint S) ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at h2
  exact (h1.antisymm h2).eq

/-- For the `k`-structure of the stalk of the function field, `algebraMap` at the generic point
is the identity. -/
private theorem algebraMap_generic_apply'' {S : Scheme.{u}} [IsIntegral S]
    (b : S.presheaf.stalk (genericPoint S)) :
    (@algebraMap (S.presheaf.stalk (genericPoint S)) S.functionField _ _
      (stalkFunctionFieldAlgebra (X := S) (genericPoint S))) b = b := by
  change (S.presheaf.stalkSpecializes _).hom b = b
  simp

/-- Pulling back along `f` the image of a stalk element at `x` in `k(X)` agrees with first
specializing it to `f y` and then applying `f^♯` at `y`. -/
private theorem functionFieldMap_algebraMap_stalkSpecializes''' {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : Y ⟶ X) [IsDominant f] {x : X} {y : Y}
    (hsp : f y ⤳ x) (r : X.presheaf.stalk x) :
    functionFieldMap f (algebraMap _ X.functionField r) =
      algebraMap _ Y.functionField
        ((f.stalkMap y).hom ((X.presheaf.stalkSpecializes hsp).hom r)) := by
  rw [← functionFieldMap_algebraMap_stalk, algebraMap_stalkSpecializes]

/-- The extension of function fields `g^*` of a dominant morphism `g : T ⟶ S`, applied to the
image of a stalk element under `j_S`, is the stalk map of `g ≫ j_S` at the generic point of `T`
applied to its specialization. -/
private theorem functionFieldMap_stalkMap_comp'' {X S T : Scheme.{u}} [IsIntegral S]
    [IsIntegral T] (g : T ⟶ S) [IsDominant g] (jS : S ⟶ X)
    (hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S))
    (a : X.presheaf.stalk (jS (genericPoint S))) :
    functionFieldMap g ((jS.stalkMap (genericPoint S)).hom a) =
      ((g ≫ jS).stalkMap (genericPoint T)).hom ((X.presheaf.stalkSpecializes hs).hom a) := by
  have hx : g (genericPoint T) ⤳ genericPoint S := by rw [map_genericPoint_of_isDominant g]
  have h1 := functionFieldMap_algebraMap_stalkSpecializes''' g hx
    ((jS.stalkMap (genericPoint S)).hom a)
  rw [algebraMap_generic_apply'', algebraMap_generic_apply''] at h1
  have h2 := Scheme.Hom.stalkSpecializes_stalkMap jS (g (genericPoint T)) (genericPoint S) hx
  rw [h1, Scheme.Hom.stalkMap_comp]
  have h3 := congrArg (fun m => m.hom a) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  change _ = (g.stalkMap (genericPoint T)).hom ((jS.stalkMap (g (genericPoint T))).hom _)
  rw [← h3]
  rfl

/-- Stalk maps at a point along equal morphisms agree on specializations. -/
private theorem stalkMap_stalkSpecializes_congr'' {T X : Scheme.{u}} {m m' : T ⟶ X} (hm : m = m')
    (t : T) {z : X} (h1 : m t ⤳ z) (h2 : m' t ⤳ z) (a : X.presheaf.stalk z) :
    (m.stalkMap t).hom ((X.presheaf.stalkSpecializes h1).hom a) =
      (m'.stalkMap t).hom ((X.presheaf.stalkSpecializes h2).hom a) := by
  subst hm; rfl

/-- **The strict transform has the same function field.** Let `f : Y ⟶ X` be a birational
morphism of normal varieties, `P` a prime divisor of `X` with strict transform `Q`, and
`g : T ⟶ S` a dominant morphism of integral schemes lying over `f`, where `S` and `T` embed by
closed immersions with generic points mapping to those of `P` and `Q`. Then `g^* : k(S) → k(T)`
is bijective. -/
private theorem functionFieldMap_bijective_of_strictTransform' {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : PrimeDivisor X} {Q : PrimeDivisor Y}
    (hQ : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) = Finsupp.single Q 1)
    {jS : S ⟶ X} [IsClosedImmersion jS] [IsIntegral S]
    (hjS : jS (genericPoint S) = P.genericPoint)
    {jT : T ⟶ Y} [IsClosedImmersion jT] [IsIntegral T]
    (hjT : jT (genericPoint T) = Q.genericPoint)
    {g : T ⟶ S} [IsDominant g] (hg : g ≫ jS = jT ≫ f) :
    Function.Bijective (functionFieldMap g) := by
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal X := hX.2
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : IsDominant f := hf.isDominant
  obtain ⟨-, hiso⟩ :=
    Flips.map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hX f hY hf hQ
  have hgη : g (genericPoint T) = genericPoint S := map_genericPoint_of_isDominant g
  have hfy : f (jT (genericPoint T)) = jS (genericPoint S) := by
    have := congrArg (fun m => m (genericPoint T)) hg
    simpa [hgη] using this.symm
  have hsp : f (jT (genericPoint T)) ⤳ jS (genericPoint S) := hfy ▸ specializes_rfl
  haveI : IsIso (f.stalkMap (jT (genericPoint T))) := by rw [hjT]; exact hiso
  haveI : IsIso (X.presheaf.stalkSpecializes hsp) :=
    MMP.Positivity.isIso_stalkSpecializes_of_eq hfy hsp
  let φ : X.presheaf.stalk (jS (genericPoint S)) ⟶ Y.presheaf.stalk (jT (genericPoint T)) :=
    X.presheaf.stalkSpecializes hsp ≫ f.stalkMap (jT (genericPoint T))
  haveI : IsIso φ := inferInstance
  have hKs : ∀ a : X.presheaf.stalk (jS (genericPoint S)),
      functionFieldMap g ((jS.stalkMap (genericPoint S)).hom a) =
        (jT.stalkMap (genericPoint T)).hom (φ.hom a) := by
    intro a
    have hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S) := by
      have : (g ≫ jS) (genericPoint T) = jS (genericPoint S) := by simp [hgη]
      exact this ▸ specializes_rfl
    rw [functionFieldMap_stalkMap_comp'' g jS hs a,
      stalkMap_stalkSpecializes_congr'' hg _ hs hsp a, Scheme.Hom.stalkMap_comp]
    rfl
  refine ⟨(functionFieldMap g).injective, fun b => ?_⟩
  obtain ⟨y, hy⟩ := jT.stalkMap_surjective (genericPoint T) b
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso φ).2 y
  exact ⟨(jS.stalkMap (genericPoint S)).hom a, by rw [hKs, ha, hy]⟩

/-- A dominant morphism of integral schemes, locally of finite type, inducing a bijection of
function fields is a birational morphism. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective' {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f]
    (hb : Function.Bijective (functionFieldMap f)) : IsBirationalMorphism f := by
  have hη : f (genericPoint X) = genericPoint Y := map_genericPoint_of_isDominant f
  haveI : ValuationRing (Y.presheaf.stalk (f (genericPoint X))) := by
    rw [hη]; exact inferInstanceAs (ValuationRing Y.functionField)
  haveI : IsIso (f.stalkMap (genericPoint X)) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing f hb _
  have hbir : IsBirational f := by
    refine isBirational_of_bijOn_of_isIso_stalkMap f ?_ fun x hx => ?_
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      exact Set.bijOn_singleton.mpr hη
    · rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst hx
      infer_instance
  haveI : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ :=
    exists_dense_opens_isIso_resLE_of_isBirational f hbir (Or.inl ⟨inferInstance, inferInstance⟩)
  exact Flips.isBirationalMorphism_of_isIso_resLE f U V hU.nonempty hV.nonempty hUV hiso

/-- The coefficient of a divisor with a restriction along the divisor `P` vanishes. -/
private theorem coeff_eq_zero_of_isRestriction' {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
private theorem toPluriForms_ne_zero'' {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {ω : RationalTopForms sX n} (hω : ω ≠ 0) :
    ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''

/-- The dimension of a prime divisor `S` of an `(n + 1)`-dimensional normal variety is `n`. -/
private theorem topologicalKrullDim_eq_of_genericPoint_eq' {k : Type u} [Field k] [PerfectField k]
    {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral S]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (j : S ⟶ X) [IsClosedImmersion j]
    (P : PrimeDivisor X) (hP : j (genericPoint S) = P.genericPoint) {n : ℕ}
    (hX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞)) : topologicalKrullDim S = n := by
  have h1 := MMP.Fourfold.trdeg_add_one_of_eq_genericPoint (sY := sX) (j := j) P hP
  have h2 := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hX
  letI := functionFieldAlgebra (j ≫ sX)
  have h3 : (Algebra.trdeg k S.functionField).toNat = n := by omega
  have hlt : Algebra.trdeg k S.functionField < Cardinal.aleph0 := by
    haveI := essFiniteType_functionField (sX := j ≫ sX)
    exact trdeg_lt_aleph0 (K := k) (L := S.functionField)
  have h4 := toENat_trdeg_functionField (sX := j ≫ sX)
  rw [← h4]
  have : Cardinal.toENat (Algebra.trdeg k S.functionField) = n := by
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hlt, h3]
    exact Cardinal.toENat_nat n
  rw [this]
  rfl

/-- A dominant morphism of varieties inducing a bijection of function fields preserves the
dimension. -/
private theorem topologicalKrullDim_eq_of_functionFieldMap_bijective' {k : Type u} [Field k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (sX : X ⟶ Spec (.of k))
    [LocallyOfFiniteType sX] (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    (hb : Function.Bijective (functionFieldMap f)) :
    topologicalKrullDim Y = topologicalKrullDim X := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (f ≫ sX)
  rw [← toENat_trdeg_functionField (sX := f ≫ sX), ← toENat_trdeg_functionField (sX := sX),
    trdeg_functionField_eq_of_bijective sX f hb]

/-- **The divisor of a pulled-back top form.** Let `μ : W ⟶ Z` be a dominant morphism of normal
integral schemes of dimension `n` over a perfect field, inducing a bijection of function fields.
For a nonzero rational top form `σ` on `Z`, the divisor of the pull-back of `σ` as a `1`-canonical
form is the divisor of the image of `σ` under the map of top forms induced by `μ^*`. -/
private theorem divisorOfForm_pullback_eq_formDivisor' {k : Type u} [Field k] [PerfectField k]
    {Z W : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (sZ : Z ⟶ Spec (.of k)) [LocallyOfFiniteType sZ]
    (μ : W ⟶ Z) [IsDominant μ] [LocallyOfFiniteType (μ ≫ sZ)] (sW : W ⟶ Spec (.of k))
    [LocallyOfFiniteType sW] (hsW : μ ≫ sZ = sW) {n : ℕ}
    (hZ : topologicalKrullDim Z = n) (hW : topologicalKrullDim W = n)
    (σ : RationalTopForms sZ n) (hσ : σ ≠ 0)
    (hb : Function.Bijective (functionFieldMap μ)) :
    letI := functionFieldAlgebra sZ
    letI := functionFieldAlgebra sW
    letI := functionFieldMapAlgebra μ
    haveI : IsScalarTower k Z.functionField W.functionField := by
      subst hsW; exact isScalarTower_functionFieldMap sZ μ
    divisorOfForm (pullbackRationalPluriForms sZ μ (σ.toPluriForms sZ)) =
      formDivisor sW (topFormsMap k Z.functionField W.functionField n σ) := by
  subst hsW
  letI := functionFieldAlgebra sZ
  letI := functionFieldAlgebra (μ ≫ sZ)
  letI := functionFieldMapAlgebra μ
  haveI := isScalarTower_functionFieldMap sZ μ
  have hne : topFormsMap k Z.functionField W.functionField n σ ≠ 0 := fun h =>
    hσ (MMP.Mori.topFormsMap_injective_of_bijective
      (K := Z.functionField) (L := W.functionField) hb n (h.trans (map_zero _).symm))
  have := MMP.ProgramBaseChange.pullbackRationalPluriForms_toPluriForms_eq sZ μ hZ hW σ
    (topFormsMap k Z.functionField W.functionField n σ) rfl hne
  change divisorOfForm _ = divisorOfForm _
  rw [this]

open MMP.Flips in
/-- **A negative coefficient along an exceptional divisor of a terminal pair.** Let `f : R ⟶ S`
be a proper birational morphism of normal varieties, `(S, Θ)` a terminal pair with
`K_S = div_S(ρ)`, and `Θ_R` the `ℝ`-divisor with `K_R + Θ_R = f^*(K_S + Θ)`. Then `Θ_R` has
negative coefficient along every prime divisor of `R` exceptional over `S`. -/
private theorem coeff_neg_of_isExceptionalPrimeDivisor {k : Type u} [Field k] [PerfectField k]
    {S R : Scheme.{u}} {sS : S ⟶ Spec (.of k)} [IsIntegral S] [IsLocallyNoetherian S]
    [IsNormal S] [CompactSpace S] [LocallyOfFiniteType sS]
    [IsIntegral R] [IsLocallyNoetherian R] [IsNormal R] [CompactSpace R]
    (f : R ⟶ S) [IsProper f] [LocallyOfFiniteType (f ≫ sS)] (hR : IsNormalVariety k (f ≫ sS))
    (hf : IsBirationalMorphism f)
    {Θ : RDivisor S} (hterm : MMP.BCHM.IsTerminalPair sS Θ)
    {n : ℕ} (hn : topologicalKrullDim S = n) {ρ : RationalTopForms sS n} (hρ : ρ ≠ 0)
    {Θ_R : RDivisor R}
    (hCart : haveI : IsDominant f := hf.isDominant
      IsRCartierPullback f (Divisor.toRDivisor (divisorOfForm (ρ.toPluriForms sS)) + Θ)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sS f (ρ.toPluriForms sS))) +
          Θ_R))
    (Q : PrimeDivisor R) (hQ : IsExceptionalPrimeDivisor sS f Q) :
    Θ_R.coeff Q < 0 := by
  haveI : IsDominant f := hf.isDominant
  have hS : IsNormalVariety k sS := hterm.isNormalVariety
  have hω0 : ρ.toPluriForms sS ≠ 0 := toPluriForms_ne_zero'' hρ
  have hK : (divisorOfForm (ρ.toPluriForms sS)).IsCanonicalDivisor sS n :=
    isCanonicalDivisor_divisorOfForm hn hω0
  have hKC := Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hCart
  have hKY := (Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
    hS hω0 hK f hR hf).1
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sS) hn) hω0
  let ER : ProperDivisorOver k (f ≫ sS) :=
    ⟨DivisorOver.ofPrimeDivisor k hR Q, (inferInstance : IsProper (𝟙 R))⟩
  have hER : ER.valuation = Q.divisorialValuation := Valuation.ext fun φ => by
    change Q.divisorialValuation (functionFieldMap (𝟙 R) φ) = _
    rw [functionFieldMap_id_apply]
  have h1 := isDiscrepancy_divisorialValuation hR _ hσ0 hKY hKC.2 Q
  rw [← hER] at h1
  have h2 := (isDiscrepancy_comap_functionFieldMap_iff hS hω0 hK hKC.1 f hR hf hCart hKY ER _).mpr
    h1
  have h3 : IsLogDiscrepancy sS n (divisorOfForm (ρ.toPluriForms sS)) Θ
      (ER.valuation.comap (functionFieldMap f)) (1 + -Θ_R.coeff Q) := ⟨_, h2, rfl⟩
  obtain ⟨hY', hf', hp', hexc⟩ := hQ
  have hval : (ProperDivisorOver.mk ⟨R, f, hY', hf', Q⟩ hp' : ProperDivisorOver k sS).valuation =
      ER.valuation.comap (functionFieldMap f) := by
    rw [hER]
    rfl
  have := hterm.one_lt_logDiscrepancy n _ _ hexc _ (hval ▸ h3)
  linarith

/-- **The restriction of a proper birational morphism to a strict transform.** Let `f : Y ⟶ X`
be a proper birational morphism of normal varieties, `P` a prime divisor of `X` with strict
transform `Q = f⁻¹_* P`, and `g : T ⟶ S` a dominant morphism between the reduced prime divisors
`T = Q`, `S = P` lying over `f`. Then `g` is a proper birational morphism of normal varieties. -/
private theorem restrict_strictTransform_props {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : PrimeDivisor X} {Q : PrimeDivisor Y}
    (hQ : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) P = some Q)
    {jS : S ⟶ X} [IsClosedImmersion jS] [IsIntegral S] [IsNormal S]
    (hjS : Set.range jS.base = (P.support : Set X))
    {jT : T ⟶ Y} [IsClosedImmersion jT] [IsIntegral T] [IsNormal T]
    (hjT : Set.range jT.base = (Q.support : Set Y))
    {g : T ⟶ S} [IsDominant g] (hg : g ≫ jS = jT ≫ f) :
    IsNormalVariety k (jS ≫ sX) ∧ IsNormalVariety k (g ≫ jS ≫ sX) ∧ IsProper g ∧
      IsBirationalMorphism g ∧ Function.Bijective (functionFieldMap g) := by
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  have hS : IsNormalVariety k (jS ≫ sX) := isNormalVariety_comp_of_isClosedImmersion' hX
  have hcomp : g ≫ jS ≫ sX = jT ≫ f ≫ sX := by
    rw [← Category.assoc, hg, Category.assoc]
  have hT : IsNormalVariety k (g ≫ jS ≫ sX) := by
    rw [hcomp]; exact isNormalVariety_comp_of_isClosedImmersion' hY
  haveI : IsProper g := by
    haveI : IsProper (g ≫ jS) := by rw [hg]; infer_instance
    exact IsProper.of_comp g jS
  have hP' : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) =
      Finsupp.single Q 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hQ 1
  have hηS : jS (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range' jS P hjS
  have hηT : jT (genericPoint T) = Q.genericPoint := map_genericPoint_eq_of_range' jT Q hjT
  have hbijg : Function.Bijective (functionFieldMap g) :=
    functionFieldMap_bijective_of_strictTransform' hX hY hf hP' hηS hηT hg
  haveI : LocallyOfFiniteType (g ≫ jS ≫ sX) := hT.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType g := locallyOfFiniteType_of_comp g (jS ≫ sX)
  exact ⟨hS, hT, inferInstance, isBirationalMorphism_of_functionFieldMap_bijective' g hbijg,
    hbijg⟩

/-- The coefficient of the birational transform of a divisor along the transform of a prime
divisor `Q` under a proper birational morphism of normal varieties is the coefficient along `Q`. -/
private theorem coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some {k : Type u} [Field k]
    {T R : Scheme.{u}} [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian R] [IsNormal R]
    {sT : T ⟶ Spec (.of k)} (hT : IsNormalVariety k sT) {g : R ⟶ T}
    [IsProper g] (hR : IsNormalVariety k (g ≫ sT)) (hg : IsBirationalMorphism g)
    {Q : PrimeDivisor R} {QT : PrimeDivisor T}
    (h : RationalMap.transformPrimeDivisor g.toRationalMap Q = some QT) (D : RDivisor R) :
    (RationalMap.transformDivisor g.toRationalMap D).coeff QT = D.coeff Q := by
  obtain ⟨E, -, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hT hR hg QT
  have hEQ : E = Q := by
    have h1 := htr (R := ℝ) (Finsupp.single Q 1)
    rw [RationalMap.transformDivisor_single_of_eq_some h] at h1
    by_contra hne
    simp [Finsupp.single_apply, hne] at h1
  subst hEQ
  exact htr D

end MMP.Mori

namespace MMP.BCHM.IsAdaptedResolution

open MMP.Mori

/-- **Divisors not contracted to `T` are not contracted to `S`.** Let `(π, π_Y, Δ, φ)` be a
restriction setting over `U` with `X` of dimension `n + 1`, `T = φ_* S` normal for `S = ⌊Δ⌋`,
and `Θ = (Δ - S)|_S` such that `(S, Θ)` is terminal. Let `(W, p, q, Θ_R, Ψ_R, σ, ρ, ρ_T)` be an
adapted resolution with `R = p⁻¹_* S`, `f = p|_R` and `g = q|_R`. If a prime divisor `Q` of `R`
has `g_* Q ≠ 0`, then `f_* Q ≠ 0`. -/
@[mmp "lem_bsl_terminal_negative_nonexceptional"]
public theorem transformPrimeDivisor_ne_none_of_transformPrimeDivisor_ne_none
    {k : Type u} [Field k] [CharZero k] {X Y U W : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [Y.IsSeparated]
    {π : X ⟶ U} {πY : Y ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {φ : X.RationalMap Y}
    (h : IsRestrictionSetting sX sY sU π πY (n + 1) K Δ φ)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Y}
    {hST : Mori.RationalMap.transformPrimeDivisor φ S = some T}
    [IsLocallyNoetherian S.idealSheaf.subscheme]
    [IsNormal S.idealSheaf.subscheme] [CompactSpace S.idealSheaf.subscheme]
    [IsNormal T.idealSheaf.subscheme]
    {Θ : RDivisor S.idealSheaf.subscheme}
    (hΘ : RDivisor.IsRestriction S.idealSheaf.subschemeι S (Δ - Finsupp.single S 1) Θ)
    (hterm : IsTerminalPair (S.idealSheaf.subschemeι ≫ sX) Θ)
    {p : W ⟶ X} {q : W ⟶ Y} {R : Mori.PrimeDivisor W}
    {f : R.idealSheaf.subscheme ⟶ S.idealSheaf.subscheme}
    {g : R.idealSheaf.subscheme ⟶ T.idealSheaf.subscheme}
    {Θ_R Ψ_R : RDivisor R.idealSheaf.subscheme} {σ : RationalTopForms sX (n + 1)}
    {ρ : RationalTopForms (S.idealSheaf.subschemeι ≫ sX) n}
    {ρ_T : RationalTopForms (T.idealSheaf.subschemeι ≫ sY) n}
    (hA : IsAdaptedResolution sX sY n Δ φ hST p q R f g Θ_R Ψ_R σ ρ ρ_T)
    (Q : Mori.PrimeDivisor R.idealSheaf.subscheme)
    (hQ : Mori.RationalMap.transformPrimeDivisor g.toRationalMap Q ≠ none) :
    Mori.RationalMap.transformPrimeDivisor f.toRationalMap Q ≠ none := by
  classical
  intro hfn
  have hX : IsNormalVariety k sX := h.isLogSmooth.isLogPair.isNormalVariety
  have hYv : IsNormalVariety k sY :=
    ⟨h.isWeakLogCanonicalModel.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  have hCR := hA.isCommonResolution
  have hW : IsNormalVariety k (p ≫ sX) := hCR.isNormalVariety
  haveI : IsProper p := hCR.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hCR.isGrothendieckProjective_snd.isProper
  have hWq : IsNormalVariety k (q ≫ sY) := by rw [hCR.comp_eq_comp]; exact hW
  haveI : IsDominant f := hA.isDominant_fst
  haveI : IsDominant g := hA.isDominant_snd
  haveI : LocallyOfFiniteType (p ≫ sX) := hW.1.toLocallyOfFiniteType
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsNormal W := hW.2
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
  haveI : CompactSpace W := by
    haveI := hW.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sY)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsLocallyNoetherian R.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (R.idealSheaf.subschemeι ≫ p ≫ sX)
  haveI : CompactSpace R.idealSheaf.subscheme :=
    R.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsNormal R.idealSheaf.subscheme :=
    haveI := hA.smooth_subscheme
    isNormal_of_smooth_over_field (R.idealSheaf.subschemeι ≫ p ≫ sX)
  have hjS : Set.range S.idealSheaf.subschemeι.base = (S.support : Set X) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hjT : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Y) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hjRW : Set.range R.idealSheaf.subschemeι.base = (R.support : Set W) :=
    Scheme.IdealSheafData.range_subschemeι _
  obtain ⟨hSv, hRf, hpf, hbf, hbijf⟩ := restrict_strictTransform_props hX hW
    hCR.isBirationalMorphism_fst hA.transformPrimeDivisor_inverse_fst hjS hjRW hA.comp_fst
  obtain ⟨hTv, hRg, hpg, hbg, hbijg⟩ := restrict_strictTransform_props hYv hWq
    hCR.isBirationalMorphism_snd hA.transformPrimeDivisor_inverse_snd hjT hjRW hA.comp_snd
  -- dimensions
  haveI : IsDominant p := hCR.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hCR.isBirationalMorphism_snd.isDominant
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  have hn1 : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    have := hA.topologicalKrullDim_eq
    push_cast
    exact this
  have hdimW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective' sX p
      hCR.isBirationalMorphism_fst.functionFieldMap_bijective).trans hn1
  have hdimY : topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective' sY q
      hCR.isBirationalMorphism_snd.functionFieldMap_bijective).symm.trans hdimW
  -- the different on `T` is effective
  have hbd := h.isWeakLogCanonicalModel.isLogCanonical.1.isBoundary
  have hΔ0 : 0 ≤ Δ := DivisorWithCoeffs.isEffective_iff_nonneg.mp fun P => (hbd P).1
  have hΔS : Δ.coeff S = 1 := by
    have h1 := congrArg (fun D : Divisor X => D.coeff S) hA.roundDown_eq
    simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_apply,
      Finsupp.single_eq_same] at h1
    have h2 := (Int.floor_eq_iff.mp h1)
    have h3 := (hbd S).2
    have h4 : (1 : ℝ) ≤ Δ.coeff S := by
      have h5 := h2.1
      simp only [Int.cast_one] at h5
      exact h5
    exact le_antisymm h3 h4
  have hφ := h.isWeakLogCanonicalModel.isNonPositive.isBirationalContractionOver
  have hcT : (Mori.RationalMap.transformDivisor φ Δ).coeff T = 1 := by
    rw [hφ.coeff_transformDivisor hX.1 hYv hST Δ, hΔS]
  have hB0 : 0 ≤ Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1 := by
    refine Finsupp.le_def.mpr fun P => ?_
    by_cases hP : P = T
    · subst hP
      have h1 : (Mori.RationalMap.transformDivisor φ Δ) P = 1 := hcT
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, h1]
      simp
    · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hP, sub_zero]
      exact Finsupp.le_def.mp (Mori.RationalMap.transformDivisor_nonneg φ hΔ0) P
  have hB : (Mori.RationalMap.transformDivisor φ Δ - Finsupp.single T 1).coeff T = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hcT]
    simp [DivisorWithCoeffs.coeff_apply]
  have hnn := RDivisor.IsFormIndependentDifferent.nonneg hYv hjT hdimY hB0 hB
    hA.isFormIndependentDifferent
  obtain ⟨QT, hQT⟩ := Option.ne_none_iff_exists'.mp hQ
  have hΨ : 0 ≤ Ψ_R.coeff Q := by
    rw [← coeff_transformDivisor_eq_of_transformPrimeDivisor_eq_some hTv hRg hbg hQT Ψ_R]
    exact Finsupp.le_def.mp hnn QT
  -- `Q` is exceptional over `S`
  have hQexc : MMP.Flips.IsExceptionalPrimeDivisor (S.idealSheaf.subschemeι ≫ sX) f Q := by
    by_contra hnex
    haveI : IsSeparated (S.idealSheaf.subscheme ↘ ⊤_ Scheme) := by
      haveI := hSv.1.toIsSeparated
      rw [show (S.idealSheaf.subscheme ↘ ⊤_ Scheme) =
        (S.idealSheaf.subschemeι ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
        Limits.terminal.hom_ext _ _]
      infer_instance
    obtain ⟨P, hηP, -, -⟩ :=
      Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
        hSv f hRf hbf Q hnex
    have := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f Q P).mpr hηP
    rw [hfn] at this
    cases this
  -- `Θ = f_* Θ_R`
  have hDcart : MMP.Flips.IsCartierCombination (Δ - Finsupp.single S 1) := by
    obtain ⟨m, r, L, L', hLc, -, hD, -, -⟩ := hΘ
    exact ⟨m, r, L, hLc, by rw [hD]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  have hΘeq : Θ = Mori.RationalMap.transformDivisor f.toRationalMap Θ_R :=
    (RDivisor.existsUnique_isRestriction S.idealSheaf.subschemeι S hjS _ hDcart
      (coeff_eq_zero_of_isRestriction' hΘ)).unique hΘ hA.isRestriction
  -- the crepant pull-back relation
  have hηS : S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme) = S.genericPoint :=
    map_genericPoint_eq_of_range' _ S hjS
  have hdimS : topologicalKrullDim S.idealSheaf.subscheme = n :=
    topologicalKrullDim_eq_of_genericPoint_eq' (sX := sX) S.idealSheaf.subschemeι S hηS hn1
  haveI : LocallyOfFiniteType (f ≫ S.idealSheaf.subschemeι ≫ sX) := hRf.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (R.idealSheaf.subschemeι ≫ p ≫ sX) := inferInstance
  have hdimR : topologicalKrullDim R.idealSheaf.subscheme = n :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective' (S.idealSheaf.subschemeι ≫ sX) f
      hbijf).trans hdimS
  have hsR : f ≫ S.idealSheaf.subschemeι ≫ sX = R.idealSheaf.subschemeι ≫ p ≫ sX := by
    rw [← Category.assoc, hA.comp_fst, Category.assoc]
  have hdiv := divisorOfForm_pullback_eq_formDivisor' (S.idealSheaf.subschemeι ≫ sX) f
    (R.idealSheaf.subschemeι ≫ p ≫ sX) hsR hdimS hdimR ρ hA.ne_zero_fst hbijf
  have hCart0 := hA.isRCartierPullback_fst
  have hCart : MMP.Flips.IsRCartierPullback f
      (Divisor.toRDivisor (divisorOfForm (ρ.toPluriForms (S.idealSheaf.subschemeι ≫ sX))) + Θ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms
        (S.idealSheaf.subschemeι ≫ sX) f (ρ.toPluriForms (S.idealSheaf.subschemeι ≫ sX)))) +
        Θ_R) := by
    rw [hΘeq, hdiv]
    exact hCart0
  have hneg := coeff_neg_of_isExceptionalPrimeDivisor f hRf hbf hterm hdimS hA.ne_zero_fst hCart Q
    hQexc
  have hle : Ψ_R.coeff Q ≤ Θ_R.coeff Q := Finsupp.le_def.mp hA.le Q
  linarith

end MMP.BCHM.IsAdaptedResolution
