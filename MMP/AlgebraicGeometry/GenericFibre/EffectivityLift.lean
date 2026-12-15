module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.FiberSpace.HorizontalPrimeDivisor
public import MMP.AlgebraicGeometry.GenericFibre.Coefficients
public import MMP.AlgebraicGeometry.GenericFibre.FunctionField
public import MMP.AlgebraicGeometry.GenericFibre.Integral
public import MMP.AlgebraicGeometry.GenericFibre.PrimeDivisors
public import MMP.AlgebraicGeometry.GenericFibre.Principal
public import MMP.AlgebraicGeometry.FiberSpace.VerticalAbsorption

/-!
# Effectivity on the generic fibre lifts to effectivity up to `∼_{ℝ,U}`

Let `π : X ⟶ U` be a dominant projective morphism from a normal integral scheme `X` to a
quasi-projective variety `U`, let `η` be the generic point of `U` and `j : X_η ⟶ X` the generic
fibre. Let `D` be an `ℝ`-divisor on `X`. If the restriction `j^♮ D` is `ℝ`-linearly equivalent on
`X_η` to an effective `ℝ`-divisor `B'`, that is `j^♮ D - B' = ∑ᵢ sᵢ div(χᵢ)` for real numbers
`sᵢ` and rational functions `χᵢ`, then `D` is `ℝ`-linearly equivalent over `U` to an effective
`ℝ`-divisor `B` on `X`.

The divisor `B` is obtained by taking the closure `B₁` of `B'` in `X`; the difference
`D - B₁ - ∑ᵢ sᵢ div(χᵢ)` then restricts to zero on the generic fibre, so it is supported on
vertical prime divisors, and its negative part is absorbed by a Cartier divisor pulled back from
an ample invertible sheaf on `U`.

## Main results

* `RDivisor.exists_nonneg_rLinearlyEquivalentOver_of_restrictAlong_fiber`: if `j^♮ D` is
  `ℝ`-linearly equivalent on `X_η` to an effective `ℝ`-divisor, then `D` is `ℝ`-linearly
  equivalent over `U` to an effective `ℝ`-divisor on `X`.

## Implementation notes

[BCHM] works over `ℂ`; here the base field is an arbitrary field `k`, since nothing specific to
`ℂ` is used. The variety hypothesis on `X` is replaced by `X` being a locally Noetherian,
quasi-compact, normal integral scheme: `X` is of finite type and separated over `k` anyway, since
`π` is projective and `U` is a variety.

The generic fibre is `π.fiber (genericPoint U)` with projection `π.fiberι (genericPoint U)`. The
facts that it is an irreducible, Noetherian, normal scheme and that `j` is dominant, which the
restriction `j^♮` and the principal divisors of `X_η` require in order to be defined, are taken as
instance hypotheses; each of them holds when `X` and `U` are varieties as in [BCHM]. They are
stated in the elementary forms (`NoetherianSpace`, `IrreducibleSpace`, `IsLocallyNoetherian`,
`CompactSpace`) required by `Mori.DivisorWithCoeffs.restrictAlong` and `Mori.principalDivisor`,
rather than as `IsIntegral` and `IsNoetherian`, so that no instance has to be derived on the
fibre.

[BCHM] takes `χᵢ` in the function field of `X`; here they are rational functions of the
generic fibre `X_η`. The two fields are identified through `j`, so this is the same hypothesis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.2.1][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- For a dominant morphism `π : X ⟶ U` of integral schemes, the map of function fields induced by
the inclusion `π.fiberι (genericPoint U)` of the generic fibre is surjective. -/
private theorem surjective_functionFieldMap_fiberι {X U : Scheme.{u}} [IsIntegral X]
    [IsIntegral U] (π : X ⟶ U) [IsDominant π]
    [IsIntegral (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))] :
    Function.Surjective (functionFieldMap (π.fiberι (genericPoint U))) := by
  obtain ⟨h1, hiso⟩ := MMP.Scheme.Hom.fiberι_genericPoint_eq_and_isIso_stalkMap π
  intro y
  have hid : ∀ a : (π.fiber (genericPoint U)).presheaf.stalk
          (genericPoint (π.fiber (genericPoint U))),
      @algebraMap ((π.fiber (genericPoint U)).presheaf.stalk
          (genericPoint (π.fiber (genericPoint U))))
        (π.fiber (genericPoint U)).functionField _ _
        (stalkFunctionFieldAlgebra (π.fiber (genericPoint U)) _) a = a := fun a => by
    show ((π.fiber (genericPoint U)).presheaf.stalkSpecializes _).hom a = a
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  have hbij : Function.Bijective
      ((π.fiberι (genericPoint U)).stalkMap (genericPoint (π.fiber (genericPoint U)))).hom :=
    ConcreteCategory.bijective_of_isIso _
  obtain ⟨b, hb⟩ := hbij.2 y
  refine ⟨algebraMap _ _ b, ?_⟩
  rw [MMP.Mori.functionFieldMap_algebraMap_stalk, hb]
  exact hid y

/-- **BCHM, Lemma 3.2.1.** Let `π : X ⟶ U` be a dominant projective morphism from a normal
integral scheme to a quasi-projective variety, with generic fibre `j : X_η ⟶ X`, and let `D` be
an `ℝ`-divisor on `X`. If `j^♮ D - B' = ∑ᵢ sᵢ div(χᵢ)` for an effective `ℝ`-divisor `B'` on `X_η`,
real numbers `sᵢ` and rational functions `χᵢ` of `X_η`, then `D ∼_{ℝ,U} B` for some effective
`ℝ`-divisor `B` on `X`. -/
@[mmp "lem_bpr_ridiculous"]
public theorem exists_nonneg_rLinearlyEquivalentOver_of_restrictAlong_fiber
    {k : Type u} [Field k] {X U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] (sU : U ⟶ Spec (.of k)) [IsQuasiProjectiveVariety k sU]
    (π : X ⟶ U) (hπ : IsGrothendieckProjective π) [IsDominant π]
    [TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U))]
    [IrreducibleSpace (π.fiber (genericPoint U))]
    [IsLocallyNoetherian (π.fiber (genericPoint U))] [CompactSpace (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    (D : RDivisor X) (B' : RDivisor (π.fiber (genericPoint U))) (hB' : 0 ≤ B')
    {n : ℕ} (s : Fin n → ℝ) (χ : Fin n → (RationalFunctions (π.fiber (genericPoint U)))ˣ)
    (h : DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) D - B' =
      ∑ i, s i • Divisor.toRDivisor (principalDivisor (χ i))) :
    ∃ B : RDivisor X, 0 ≤ B ∧ RLinearlyEquivalentOver π D B := by
  classical
  obtain ⟨hvar, -⟩ := (isQuasiProjectiveVariety_iff k sU).1 inferInstance
  haveI : IsIntegral U := hvar.toIsIntegral
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    MMP.Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : AlgebraicGeometry.IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  haveI : AlgebraicGeometry.IsNoetherian (π.fiber (genericPoint U)) :=
    AlgebraicGeometry.IsNoetherian.mk
  obtain ⟨e, he⟩ := MMP.Mori.PrimeDivisor.exists_equiv_isHorizontal_fiber_genericPoint π
  have hsurj := surjective_functionFieldMap_fiberι π
  let ψ : RationalFunctions X →+* RationalFunctions (π.fiber (genericPoint U)) :=
    (rationalFunctionsEquivFunctionField (π.fiber (genericPoint U))).symm.toRingHom.comp
      ((functionFieldMap (π.fiberι (genericPoint U))).comp
        (rationalFunctionsEquivFunctionField X).toRingHom)
  have hψ : Function.Bijective ψ := by
    constructor
    · intro x y hxy
      have h1 := (rationalFunctionsEquivFunctionField (π.fiber (genericPoint U))).symm.injective hxy
      exact (rationalFunctionsEquivFunctionField X).injective
        ((functionFieldMap (π.fiberι (genericPoint U))).injective h1)
    · intro y
      obtain ⟨x, hx⟩ := hsurj (rationalFunctionsEquivFunctionField _ y)
      refine ⟨(rationalFunctionsEquivFunctionField X).symm x, ?_⟩
      simp [ψ, hx]
  let eψ := RingEquiv.ofBijective ψ hψ
  let χ' : Fin n → (RationalFunctions X)ˣ := fun i => (Units.mapEquiv eψ.toMulEquiv).symm (χ i)
  have hχ' : ∀ i, Units.map ψ.toMonoidHom (χ' i) = χ i := fun i =>
    (Units.mapEquiv eψ.toMulEquiv).apply_symm_apply (χ i)
  let f : MMP.Mori.PrimeDivisor (π.fiber (genericPoint U)) → MMP.Mori.PrimeDivisor X :=
    fun P' => (e P').1
  have hf : Function.Injective f := fun a b hab => e.injective (Subtype.ext hab)
  let B₁ : RDivisor X := Finsupp.mapDomain f B'
  have hB₁ : ∀ P', B₁ (f P') = B' P' := fun P' =>
    Finsupp.mapDomain_apply' Set.univ B' (Set.subset_univ _) hf.injOn (Set.mem_univ P')
  have hB₁0 : 0 ≤ B₁ := by
    intro P
    by_cases hP : P ∈ Set.range f
    · obtain ⟨P', rfl⟩ := hP
      rw [hB₁ P']
      exact hB' P'
    · rw [show B₁ P = 0 from Finsupp.mapDomain_notin_range _ _ hP]
      exact le_rfl
  let G : RDivisor X :=
    D - B₁ - ∑ i, s i • Divisor.toRDivisor (principalDivisor (χ' i))
  have hGcoeff : ∀ P', G (f P') = 0 := by
    intro P'
    have h1 := congrArg (fun T : RDivisor (π.fiber (genericPoint U)) => T P') h
    have hD : (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) D) P' = D (f P') :=
      DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq _ D (he P')
    have hprin : ∀ i, (principalDivisor (χ i)).coeff P' = (principalDivisor (χ' i)).coeff (f P') := by
      intro i
      have h2 := restrictAlong_fiberι_principalDivisor π (χ' i)
      have h3 : Units.map
          ((rationalFunctionsEquivFunctionField (π.fiber (genericPoint U))).symm.toRingHom.comp
            ((functionFieldMap (π.fiberι (genericPoint U))).comp
              (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom (χ' i) = χ i :=
        hχ' i
      rw [h3] at h2
      rw [← h2]
      exact DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq (R := ℤ) _ _ (he P')
    simp only [G, Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
    rw [hD, ← hB₁ P'] at h1
    have hprin' : ∀ i, (Divisor.toRDivisor (principalDivisor (χ i))) P' =
        (Divisor.toRDivisor (principalDivisor (χ' i))) (f P') := fun i => by
      have := hprin i
      exact congrArg (fun z : ℤ => (z : ℝ)) this
    simp only [hprin'] at h1
    exact sub_eq_zero.2 h1
  have hG : ∀ P : MMP.Mori.PrimeDivisor X, G.coeff P < 0 → ¬ P.IsHorizontal π := by
    intro P hP hh
    have h0 := hGcoeff (e.symm ⟨P, hh⟩)
    have hfP : f (e.symm ⟨P, hh⟩) = P := by simp [f]
    rw [hfP] at h0
    exact absurd h0 hP.ne
  obtain ⟨L, hLc, hLe, ⟨𝒩, h𝒩, hiso⟩, c, hc, hGc⟩ :=
    MMP.Mori.RDivisor.exists_isCartier_pullback_nonneg_add_smul (sU := sU) inferInstance π G hG
  refine ⟨B₁ + (G + c • Divisor.toRDivisor L), add_nonneg hB₁0 hGc,
    n, 1, s, χ', fun _ => -c, fun _ => L, fun _ => ⟨hLc, 𝒩, h𝒩, hiso⟩, ?_⟩
  simp only [G, Finset.univ_unique, Finset.sum_singleton, neg_smul]
  abel

end MMP.Mori.RDivisor
