module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.FunctionFieldFinite
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
public import MMP.AlgebraicGeometry.Morphisms.Birational.StalkValuationSubring

/-!
# Centres on a semistable root model of divisors dominating the base

Let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model of `f : X ⟶ Y`, with induced
fibration `f_T : X_T ⟶ T`, so that `ν : V ⟶ X_T` is dominant and `f_T ν = h`. Let
`(Y_E, g_E, E)` be a divisor over `X_T` with `f_T g_E(E)` dense in `T`, let `q' : Y' ⟶ Y_E` be the
normalization of `Y_E` in the finite extension `k(V)` of `k(Y_E) = k(X_T)` given by `ν^*`, and let
`E' ⊆ Y'` be a prime divisor with `q'(E') = E`. Then inside `k(V) = k(Y')` there is a point
`z ∈ V` over the generic point `η_T` of `T` whose local ring is dominated by the discrete
valuation ring `𝒪_{Y',E'}`: `𝒪_{V,z} ⊆ 𝒪_{Y',E'}` and `𝔪_{Y',E'} ∩ 𝒪_{V,z} = 𝔪_{V,z}`.

Since `q'(η_{E'}) = η_E` and `f_T g_E(η_E) = η_T`, every non-zero `a ∈ k(T)` pulls back to a unit
of `𝒪_{Y',E'}`; so the valuation ring `𝒪_{Y',E'} ∩ k(V)` of `k(V)` contains `h^* k(T)` and
dominates `𝒪_{T,η_T} = k(T)`. As `h` is proper and dominant, the valuative criterion gives the
centre `z` of this valuation ring on `V`, and `h(z) = η_T`.

## Main results

* `Flips.IsSemistableRootModel.exists_apply_eq_genericPoint_and_dominated`: the point `z ∈ V`
  with `h(z) = η_T` whose local ring is dominated by `𝒪_{Y',E'}`.

## Implementation notes

* The identification `k(V) = k(Y')` is an arbitrary ring homomorphism
  `k(V) → k(Y')` (an `Algebra` instance), compatible with `ν^*` and `q'^* g_E^*`:
  `q'^* (g_E^* c) = ν^* c` for `c ∈ k(X_T)`. The normalization of `Y_E` in `k(V)`, with its
  isomorphism of function fields, is one such `q'`; the statement is made for any dominant
  `q' : Y' ⟶ Y_E` from a normal locally Noetherian integral scheme, since the argument uses
  nothing else about the normalization.
* `𝒪_{V,z} ⊆ 𝒪_{Y',E'}` says that the image in `k(Y')` of every element of the stalk of `V` at
  `z` lies in the image of the local ring of `Y'` along `E'`. The equality
  `𝔪_{Y',E'} ∩ 𝒪_{V,z} = 𝔪_{V,z}` says that an element of `𝒪_{V,z}` lies in `𝔪_{V,z}` exactly
  when its image in `𝒪_{Y',E'}` lies in `𝔪_{Y',E'}`.
* `f_T g_E(E)` dense in `T` is expressed as `f_T g_E(η_E) = η_T`. Properness of `g_E` is not
  used, so `(Y_E, g_E, E)` is a `Mori.DivisorOver` of `X_T`.
* The dominance of `ν`, which holds for every semistable root model of a contraction
  (`Flips.IsSemistableRootModel.exists_isDominant_and_finite_functionField`), is an instance
  argument, as in the other results about semistable root models. Finiteness of `k(V)` over
  `k(X_T)` is not needed for the statement.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2, proof of Lemma ex(4)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

open scoped WithZero

/-- The extension of function fields along a dominant morphism `g : Y' ⟶ T`, applied to any
element of `k(T)`, lies in the image of the stalk of `Y'` at any point over the generic point. -/
private theorem centre_exists_stalk_eq {T Y' : Scheme.{u}} [IsIntegral T] [IsIntegral Y']
    (g : Y' ⟶ T) [IsDominant g] (y : Y') (hy : g y = genericPoint T) (a : T.functionField) :
    ∃ r : Y'.presheaf.stalk y,
      algebraMap (Y'.presheaf.stalk y) Y'.functionField r = functionFieldMap g a := by
  have key : ∀ x : T, x = genericPoint T → ∀ c : T.functionField,
      ∃ b : T.presheaf.stalk x, algebraMap (T.presheaf.stalk x) T.functionField b = c := by
    rintro x rfl c
    refine ⟨c, ?_⟩
    change (T.presheaf.stalkSpecializes _).hom c = c
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨b, hb⟩ := key _ hy a
  exact ⟨(g.stalkMap y).hom b, by rw [← MMP.Mori.functionFieldMap_algebraMap_stalk g y b, hb]⟩

/-- The extension of function fields of a dominant morphism `p : V ⟶ X` of `k`-schemes sends
a constant of `k(X)` to the same constant of `k(V)`. -/
private theorem centre_algebraMap_eq {k : Type u} [Field k] {X V : Scheme.{u}}
    [IsIntegral X] [IsIntegral V] (sX : X ⟶ Spec (.of k)) (p : V ⟶ X) [IsDominant p] (x : k) :
    (letI := functionFieldAlgebra (p ≫ sX); algebraMap k V.functionField x) =
      functionFieldMap p (letI := functionFieldAlgebra sX; algebraMap k X.functionField x) := by
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (p ≫ sX)
  letI := functionFieldMapAlgebra p
  haveI := isScalarTower_functionFieldMap sX p
  exact IsScalarTower.algebraMap_apply k X.functionField V.functionField x

/-- **Centres on the model of divisors dominating the base.** Let
`(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` be a semistable root model with induced fibration
`f_T : X_T ⟶ T` and `ν` dominant, `(Y_E, g_E, E)` a divisor over `X_T` with `f_T g_E(η_E) = η_T`,
`q' : Y' ⟶ Y_E` a dominant morphism from a normal integral scheme with `k(V) → k(Y')` compatible
with `ν^*` and `q'^* g_E^*` (e.g. the normalization of `Y_E` in `k(V)`), and `E' ⊆ Y'` a prime
divisor with `q'(E') = E`. Then there is `z ∈ V` with `h(z) = η_T`, `𝒪_{V,z} ⊆ 𝒪_{Y',E'}` and
`𝔪_{Y',E'} ∩ 𝒪_{V,z} = 𝔪_{V,z}`. -/
@[mmp "lem_msp_eigen_rank_one_centre"]
public theorem IsSemistableRootModel.exists_apply_eq_genericPoint_and_dominated
    {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} [IsIntegral V] {gV : rootsOfUnity b k → (V ≅ V)}
    {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    [IsDominant ν]
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν)
    (E : DivisorOver k (νX ≫ sX)) (hE : fT (E.f E.E.genericPoint) = genericPoint T)
    {Y' : Scheme.{u}} [IsIntegral Y'] [IsLocallyNoetherian Y'] [IsNormal Y']
    (q' : Y' ⟶ E.Y) [IsDominant q'] [Algebra V.functionField Y'.functionField]
    (hq' : ∀ c : XT.functionField,
      haveI := E.isIntegral
      haveI := E.isDominant
      functionFieldMap q' (functionFieldMap E.f c) =
        algebraMap V.functionField Y'.functionField (functionFieldMap ν c))
    (E' : MMP.Mori.PrimeDivisor Y') (hE' : q' '' E'.support = E.E.support) :
    ∃ z : V, h z = genericPoint T ∧
      (∀ a : V.presheaf.stalk z,
        algebraMap V.functionField Y'.functionField (algebraMap _ V.functionField a) ∈
          Set.range (algebraMap E'.localRing Y'.functionField)) ∧
      ∀ (a : V.presheaf.stalk z) (r : E'.localRing),
        algebraMap E'.localRing Y'.functionField r =
            algebraMap V.functionField Y'.functionField (algebraMap _ V.functionField a) →
          (r ∈ IsLocalRing.maximalIdeal E'.localRing ↔
            a ∈ IsLocalRing.maximalIdeal (V.presheaf.stalk z)) := by
  classical
  haveI := E.isIntegral
  haveI := E.isDominant
  haveI hVvar : AlgebraicGeometry.IsVariety k (h ≫ sT) := hM.isNormalVariety_V.1
  haveI hTvar : AlgebraicGeometry.IsVariety k sT := hM.isProjectiveVariety_T.toIsVariety
  haveI hfT : IsDominant fT := by
    refine ⟨?_⟩
    have h1 : genericPoint T ∈ Set.range fT := ⟨E.f E.E.genericPoint, hE⟩
    rw [DenseRange, dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec T).def]
    exact closure_mono (Set.singleton_subset_iff.2 h1)
  haveI : IsDominant h := by rw [← hM.ν_comp_fT]; infer_instance
  haveI : IsProper h := by
    haveI := hM.isProjectiveVariety_V
    haveI := hM.isProjectiveVariety_T
    have : IsProper (h ≫ sT) :=
      isProper_of_isProjectiveMorphism _ IsProjectiveVariety.isProjective
    exact IsProper.of_comp h sT
  have hη' : q' E'.genericPoint = E.E.genericPoint := by
    have hs1 : (E'.support : Set Y') = closure {E'.genericPoint} :=
      AlgebraicGeometry.PrimeDivisor.support_eq_closure E'
    have hs2 : (E.E.support : Set E.Y) = closure {E.E.genericPoint} :=
      AlgebraicGeometry.PrimeDivisor.support_eq_closure E.E
    have h1 : q' E'.genericPoint ∈ (E.E.support : Set E.Y) := by
      rw [← hE']
      exact ⟨_, by rw [hs1]; exact subset_closure rfl, rfl⟩
    have h2 : E.E.genericPoint ∈ q' '' (E'.support : Set Y') := by
      rw [hE', hs2]; exact subset_closure rfl
    obtain ⟨y, hy, hy2⟩ := h2
    rw [hs1] at hy
    have h3 : q' E'.genericPoint ⤳ q' y :=
      (specializes_iff_mem_closure.2 hy).map q'.continuous
    rw [hy2] at h3
    rw [hs2] at h1
    exact ((specializes_iff_mem_closure.2 h1).antisymm h3).eq.symm
  haveI : IsDominant (q' ≫ E.f ≫ fT) := inferInstance
  have hg : (q' ≫ E.f ≫ fT) E'.genericPoint = genericPoint T := by
    change fT (E.f (q' E'.genericPoint)) = _
    rw [hη']; exact hE
  let ι : V.functionField →+* Y'.functionField := algebraMap V.functionField Y'.functionField
  let w : Valuation V.functionField ℤᵐ⁰ := E'.divisorialValuation.comap ι
  have hw_apply : ∀ x, w x = E'.divisorialValuation (ι x) := fun _ => rfl
  have hA : ∀ a : T.functionField, w (functionFieldMap h a) ≤ 1 := by
    intro a
    have h1 := hq' (functionFieldMap fT a)
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply E.f fT a,
      ← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply q' (E.f ≫ fT) a,
      ← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply ν fT a,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_congr hM.ν_comp_fT] at h1
    obtain ⟨r, hr⟩ := centre_exists_stalk_eq (q' ≫ E.f ≫ fT) E'.genericPoint hg a
    rw [hw_apply]
    change E'.divisorialValuation (algebraMap V.functionField Y'.functionField _) ≤ 1
    rw [← h1, ← hr]
    exact (E'.divisorialValuation_le_one_iff _).2 ⟨r, rfl⟩
  have hk : ∀ c : k, (letI := functionFieldAlgebra (h ≫ sT); algebraMap k V.functionField c) ∈
      w.valuationSubring := by
    intro c
    rw [Valuation.mem_valuationSubring_iff, centre_algebraMap_eq sT h c]
    exact hA _
  have hequiv := Valuation.isEquiv_valuation_valuationSubring w
  have hw0 : h (genericPoint V) ⤳ genericPoint T := by
    rw [map_genericPoint_of_isDominant h]
  have hle : ∀ x : V.functionField, w x ≤ 1 ↔ w.valuationSubring.valuation x ≤ 1 := fun x => by
    rw [ValuationSubring.valuation_le_one_iff, Valuation.mem_valuationSubring_iff]
  have h1 : ∀ a : T.presheaf.stalk (genericPoint T),
      w.valuationSubring.valuation
        ((T.presheaf.stalkSpecializes hw0 ≫ h.stalkMap (genericPoint V)).hom a) ≤ 1 := by
    intro a
    rw [← MMP.Mori.functionFieldMap_algebraMap_of_specializes h hw0 a, ← hle]
    exact hA _
  have h2 : ∀ a ∈ IsLocalRing.maximalIdeal (T.presheaf.stalk (genericPoint T)),
      w.valuationSubring.valuation
        ((T.presheaf.stalkSpecializes hw0 ≫ h.stalkMap (genericPoint V)).hom a) < 1 := by
    intro a ha
    have ha0 : a = 0 := by
      by_contra hne
      exact ((IsLocalRing.mem_maximalIdeal _).1 ha)
        ((isUnit_iff_ne_zero (G₀ := T.functionField)).2 hne)
    subst ha0
    simp
  obtain ⟨z, hz, hz1, hz2, -⟩ := (MMP.existsUnique_center_of_isProper hVvar hTvar h rfl).1
    w.valuationSubring hk (genericPoint T) hw0 h1 h2
  refine ⟨z, hz, fun a => ?_, fun a r hr => ?_⟩
  · have := (hle _).2 (hz1 a)
    exact (E'.divisorialValuation_le_one_iff _).1 this
  · have hrv : E'.divisorialValuation (algebraMap E'.localRing Y'.functionField r) =
        w (algebraMap _ V.functionField a) := by rw [hr]; rfl
    constructor
    · intro hrm
      have hlt : w (algebraMap _ V.functionField a) < 1 := by
        rw [← hrv]; exact (E'.divisorialValuation_algebraMap_lt_one_iff r).2 hrm
      by_contra ha
      have hu : IsUnit a := by
        by_contra hn
        exact ha ((IsLocalRing.mem_maximalIdeal _).2 hn)
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb1 : w (algebraMap _ V.functionField b) ≤ 1 := (hle _).2 (hz1 b)
      have hprod : w (algebraMap _ V.functionField a) * w (algebraMap _ V.functionField b) = 1 := by
        rw [← map_mul, ← map_mul, hb, map_one, map_one]
      have := mul_le_mul' (le_refl (w (algebraMap _ V.functionField a))) hb1
      rw [hprod, mul_one] at this
      exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)
    · intro ham
      have hlt : w (algebraMap _ V.functionField a) < 1 := by
        have := hz2 a ham
        rwa [← hequiv.lt_one_iff_lt_one] at this
      rw [← hrv] at hlt
      exact (E'.divisorialValuation_algebraMap_lt_one_iff r).1 hlt

end MMP.Flips

end
