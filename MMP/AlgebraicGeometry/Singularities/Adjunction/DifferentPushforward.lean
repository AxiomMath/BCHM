module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentChoiceFree
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidueExists

/-!
# The different of a birational model pushes forward to the different

Let `X` be a normal variety over a field `k` of characteristic zero, `S` a normal prime divisor
of `X`, `B` an `ℝ`-divisor on `X` with `coeff_S B = 0` and `K_X + S + B` `ℝ`-Cartier. Let
`f : Y ⟶ X` be a proper birational morphism from a normal variety such that the strict transform
`T = f⁻¹_* S` is normal, `g = f|_T : T ⟶ S`, and `Γ` the crepant boundary of `S + B` along `f`,
so that `K_Y + Γ = f^*(K_X + S + B)` and `coeff_T Γ = 1`. Then
`g_* Diff_T(Γ - T) = Diff_S(B)`.

## Main results

* `RDivisor.IsFormIndependentDifferent.transformDivisor_of_isCrepantBoundaryWith`: if
  `Ψ = Diff_T(Γ - T)`, then `g_* Ψ = Diff_S(B)`.

## Implementation notes

The different is the predicate `RDivisor.IsFormIndependentDifferent`, so the equality
`g_* Diff_T(Γ - T) = Diff_S(B)` is stated as: every `Ψ` with `Ψ = Diff_T(Γ - T)` has
`g_* Ψ = Diff_S(B)`. The push-forward `g_*` is the birational transform
`RationalMap.transformDivisor` of `g`.

The prime divisors `S` and `T` are closed immersions `j_S : S ⟶ X`, `j_T : T ⟶ Y` with images the
prime divisors `P` of `X` and `Q` of `Y`, where `Q` is the strict transform of `P`
(`RationalMap.transformPrimeDivisor` of the inverse of `f`). The morphism `g` is any morphism
with `g ≫ j_S = j_T ≫ f`; it is unique since `j_S` is a monomorphism.

The canonical divisor `K_X` is `div_X(σ₀)` for a nonzero rational top form `σ₀` on `X`, and `Γ`
is the crepant boundary of `S + B` computed with `σ₀` (`Flips.IsCrepantBoundaryWith`); this
predicate records that `div_X(σ₀) + S + B` is `ℝ`-Cartier and that `X` has dimension `n + 1`, so
these hypotheses of [BCHM] are not separate arguments. [BCHM] works over `ℂ`; the statement is
made over a field of characteristic zero, where the different does not depend on the forms used
to compute it.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Definition–Lemma on adjunction, (4)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Aux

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

/-- A morphism of integral schemes between closed subschemes, lying over `f` and sending generic
point to generic point under the embeddings, is dominant. -/
private theorem isDominant_of_comp_eq_of_genericPoint {X Y S T : Scheme.{u}} [IsIntegral S]
    [IsIntegral T] {f : Y ⟶ X} {jS : S ⟶ X} [IsClosedImmersion jS] {jT : T ⟶ Y} {g : T ⟶ S}
    (hg : g ≫ jS = jT ≫ f) (h : f (jT (genericPoint T)) = jS (genericPoint S)) :
    IsDominant g := by
  have hgη : g (genericPoint T) = genericPoint S := by
    apply jS.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply, h]
  rw [isDominant_iff]
  intro y
  have hy : y ∈ closure ({genericPoint S} : Set S) := by
    rw [(genericPoint_spec S).def]; trivial
  have hmem : genericPoint S ∈ Set.range (g : T → S) := ⟨genericPoint T, hgη⟩
  exact closure_mono (Set.singleton_subset_iff.mpr hmem) hy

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
    rw [functionFieldMap_stalkMap_genericPoint g jS hs a,
      Scheme.Hom.stalkMap_stalkSpecializes_congr hg _ hs hsp a, Scheme.Hom.stalkMap_comp]
    rfl
  refine ⟨(functionFieldMap g).injective, fun b => ?_⟩
  obtain ⟨y, hy⟩ := jT.stalkMap_surjective (genericPoint T) b
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso φ).2 y
  exact ⟨(jS.stalkMap (genericPoint S)).hom a, by rw [hKs, ha, hy]⟩

/-- **The divisor of a pulled-back top form.** Let `μ : W ⟶ Z` be a dominant morphism of normal
integral schemes of dimension `n` over a perfect field, inducing a bijection of function fields.
For a nonzero rational top form `σ` on `Z`, the divisor of the pull-back of `σ` as a `1`-canonical
form is the divisor of the image of `σ` under the map of top forms induced by `μ^*`. -/
private theorem divisorOfForm_pullback_eq_formDivisor' {k : Type u} [Field k] [PerfectField k]
    {Z W : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (sZ : Z ⟶ Spec (.of k)) [LocallyOfFiniteType sZ]
    (μ : W ⟶ Z) [IsDominant μ] [LocallyOfFiniteType (μ ≫ sZ)] {n : ℕ}
    (hZ : topologicalKrullDim Z = n) (hW : topologicalKrullDim W = n)
    (hb : Function.Bijective (functionFieldMap μ)) (σ : RationalTopForms sZ n) (hσ : σ ≠ 0) :
    letI := functionFieldAlgebra sZ
    letI := functionFieldAlgebra (μ ≫ sZ)
    letI := functionFieldMapAlgebra μ
    haveI : IsScalarTower k Z.functionField W.functionField := isScalarTower_functionFieldMap sZ μ
    divisorOfForm (pullbackRationalPluriForms sZ μ (σ.toPluriForms sZ)) =
      formDivisor (μ ≫ sZ) (topFormsMap k Z.functionField W.functionField n σ) := by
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

end Aux

/-- **The different of a birational model pushes forward to the different.** Let `X` be a normal
variety of dimension `n + 1` over a field of characteristic zero, `j_S : S ⟶ X` the inclusion of a
normal prime divisor `P`, `B` an `ℝ`-divisor on `X` with `coeff_P B = 0`, and `f : Y ⟶ X` a
proper birational morphism from a normal variety such that the strict transform `Q = f⁻¹_* P` is
the image of the inclusion `j_T : T ⟶ Y` of a normal scheme, with `g : T ⟶ S` satisfying
`g ≫ j_S = j_T ≫ f`. Let `Γ` be the crepant boundary of `S + B` along `f`, computed with a
rational top form `σ₀`, so `K_Y + Γ = f^*(K_X + S + B)`. If `Ψ = Diff_T(Γ - T)`, then
`g_* Ψ = Diff_S(B)`. -/
@[mmp "lem_bpr_adjunction_pushforward"]
public theorem RDivisor.IsFormIndependentDifferent.transformDivisor_of_isCrepantBoundaryWith
    {k : Type u} [Field k] [CharZero k] {X Y S T : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    [IsIntegral T] [IsLocallyNoetherian T] [CompactSpace T] [IsNormal T]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    {jS : S ⟶ X} [IsClosedImmersion jS] {P : PrimeDivisor X}
    (hjS : Set.range jS.base = (P.support : Set X)) {B : RDivisor X} (hB : B.coeff P = 0)
    {f : Y ⟶ X} [IsDominant f] [IsProper f] [LocallyOfFiniteType (f ≫ sX)]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {jT : T ⟶ Y} [IsClosedImmersion jT] {Q : PrimeDivisor Y}
    (hjT : Set.range jT.base = (Q.support : Set Y))
    (hQ : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) P = some Q)
    {g : T ⟶ S} (hg : g ≫ jS = jT ≫ f)
    {n : ℕ} {σ₀ : RationalTopForms sX (n + 1)} {Γ : RDivisor Y}
    (hΓ : MMP.Flips.IsCrepantBoundaryWith sX f σ₀ (Finsupp.single P 1 + B) Γ)
    {Ψ : RDivisor T}
    (hΨ : RDivisor.IsFormIndependentDifferent (f ≫ sX) jT Q n (Γ - Finsupp.single Q 1) Ψ) :
    RDivisor.IsFormIndependentDifferent sX jS P n B
      (RationalMap.transformDivisor g.toRationalMap Ψ) := by
  classical
  haveI : PerfectField k := inferInstance
  have hdimX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) := hΓ.1
  have hσ₀ : σ₀ ≠ 0 := hΓ.2.1
  have hP' : Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) =
      Finsupp.single Q 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hQ 1
  obtain ⟨heq, -⟩ :=
    Flips.map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
      hX f hY hf hP'
  have hηS : jS (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range' jS P hjS
  have hηT : jT (genericPoint T) = Q.genericPoint := map_genericPoint_eq_of_range' jT Q hjT
  haveI : IsDominant g :=
    isDominant_of_comp_eq_of_genericPoint hg (by rw [hηT, heq, hηS])
  have hbij : Function.Bijective (functionFieldMap g) :=
    functionFieldMap_bijective_of_strictTransform' hX hY hf hP' hηS hηT hg
  have hdimY : topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_of_functionFieldMap_bijective sX f
      hf.functionFieldMap_bijective).trans hdimX
  obtain ⟨σ, ρ, hσ, hρ, hres⟩ := exists_isTopFormResidue sX jS P hηS (n := n)
    (by exact_mod_cast hdimX)
  have hΓσ : MMP.Flips.IsCrepantBoundaryWith sX f σ (Finsupp.single P 1 + B) Γ :=
    (Flips.isCrepantBoundaryWith_iff_of_ne_zero hX hY hf hσ₀ hσ).1 hΓ
  obtain ⟨m, r, L, L', hLc, hD, hpb, hG⟩ := hΓσ.2.2
  choose hBL hpbL using hpb
  have hcX : Flips.IsCartierCombination
      (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + B) := by
    rw [add_assoc]
    exact ⟨m, r, L, hLc, hD⟩
  have hcY : Flips.IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) +
        Γ) := ⟨m, r, L', fun i => (hpbL i).isCartier (hLc i), hG⟩
  have hbr1 := divisorOfForm_pullback_eq_formDivisor' sX f hdimX hdimY
    hf.functionFieldMap_bijective σ hσ
  have hΨ' :
      letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra (f ≫ sX)
      letI := functionFieldMapAlgebra f
      haveI := isScalarTower_functionFieldMap sX f
      letI := functionFieldAlgebra (jS ≫ sX)
      letI := functionFieldAlgebra (jT ≫ f ≫ sX)
      letI := functionFieldMapAlgebra g
      haveI : IsScalarTower k S.functionField T.functionField := by
        have h := isScalarTower_functionFieldMap (jS ≫ sX) g
        rwa [← Category.assoc, hg, Category.assoc] at h
      RDivisor.IsDifferent (f ≫ sX) jT Q
        (topFormsMap k X.functionField Y.functionField (n + 1) σ)
        (topFormsMap k S.functionField T.functionField n ρ) (Γ - Finsupp.single Q 1) Ψ := by
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra (f ≫ sX)
    letI := functionFieldMapAlgebra f
    haveI := isScalarTower_functionFieldMap sX f
    letI := functionFieldAlgebra (jS ≫ sX)
    letI := functionFieldAlgebra (jT ≫ f ≫ sX)
    letI := functionFieldMapAlgebra g
    haveI : IsScalarTower k S.functionField T.functionField := by
      have h := isScalarTower_functionFieldMap (jS ≫ sX) g
      rwa [← Category.assoc, hg, Category.assoc] at h
    have hσT : topFormsMap k X.functionField Y.functionField (n + 1) σ ≠ 0 := fun h =>
      hσ (MMP.Mori.topFormsMap_injective_of_bijective
        (K := X.functionField) (L := Y.functionField) hf.functionFieldMap_bijective (n + 1)
        (h.trans (map_zero _).symm))
    have hρT : topFormsMap k S.functionField T.functionField n ρ ≠ 0 := fun h =>
      hρ (MMP.Mori.topFormsMap_injective_of_bijective
        (K := S.functionField) (L := T.functionField) hbij n (h.trans (map_zero _).symm))
    have hresT := IsTopFormResidue.pullback_strictTransform hX hY hf hP' hηS hηT hg hres
    refine hΨ.2 _ _ hσT hρT hresT ?_
    have e : Divisor.toRDivisor (formDivisor (f ≫ sX)
        (topFormsMap k X.functionField Y.functionField (n + 1) σ)) + Finsupp.single Q 1 +
        (Γ - Finsupp.single Q 1) =
        Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f
          (σ.toPluriForms sX))) + Γ := by
      rw [← hbr1]; abel
    rwa [e]
  have hdiff := RDivisor.IsDifferent.transformDivisor_of_isCrepantBoundaryWith hX hjS hY hf hjT
    hQ hg hΓσ hΨ'
  exact (RDivisor.isDifferent_iff_isFormIndependentDifferent hX hjS hdimX hσ hρ hres hB hcX
    _).1 hdiff

end MMP.Mori

end
