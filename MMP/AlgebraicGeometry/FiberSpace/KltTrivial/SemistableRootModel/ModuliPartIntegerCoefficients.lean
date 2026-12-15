module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Discriminant
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Adjunction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DominatesTotalSpace
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.ExtremalComponent
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.HorizontalBoundary
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Adjunction
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.ExtremalComponent
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.BoundaryLeDiscriminant
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Adjunction

/-!
# The moduli part on a semistable root model has integer coefficients

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective complex varieties, with form
`Ω` and normalized data `(b, φ, D)`, and let `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` be a semistable
root model of `f` (`IsSemistableRootModel`), with induced fibration `f_T : (X_T, B_{X_T}) → T`.
Then every coefficient of the moduli part `M_T` of `f_T`, computed with
`K_{X_T} = div_{X_T}(ν_X^* Ω)` and `K_T = div_T(ω_T)`, is an integer.

Following [Ambro2004], for a prime divisor `P` of `T` there is a prime divisor `Q` of `V` over `P`
with `coeff_Q(h^* P) = 1` and `coeff_Q(B_V) = coeff_P(B_T)`. Comparing the coefficients of `Q` in
the adjunction formula `K_{V/T} + B_V + div_V(ψ_V) = h^*(B_T + M_T)` gives
`coeff_P(M_T) = coeff_Q(K_{V/T}) + ord_Q(ψ_V)`, an integer since `K_{V/T}` is an integral divisor.

## Main results

* `IsSemistableRootModel.exists_int_moduliPart_eq`: for every prime divisor `P` of `T`,
  `coeff_P(M_T)` is an integer.

## Implementation notes

* The moduli part `moduliPart` is a function on the prime divisors of `T` with real values;
  "every coefficient is an integer" is `∀ P, ∃ m : ℤ, coeff_P(M_T) = m`.
* The boundary `B` of the klt-trivial fibration is a `ℚ`-divisor, regarded as an `ℝ`-divisor
  through `QDivisor.toRDivisor` in the model.
* As in [Ambro2004], the base field is `ℂ` and the schemes live in `Scheme.{0}`. The existence of
  the prime divisor `Q` rests on the log canonicity of toroidal pairs, which is available over `ℂ`.
* The instance arguments `[CompactSpace T] [LocallyOfFiniteType sT]`, needed to state `M_T`, hold
  for every semistable root model, `T` being projective over `ℂ`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

universe u

/-- Over a weakly semistable morphism, the order along a prime divisor `Γ` over `P` of the
pull-back of a nonzero rational function is its order along `P`. -/
private theorem ord_functionFieldMap_eq_of_mem_primesOver {k : Type u} [Field k]
    {W T : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {g : W ⟶ T}
    [IsDominant g] (hh : IsWeaklySemistableWithReducedFibres sT DT g) (P : Mori.PrimeDivisor T)
    {Γ : Mori.PrimeDivisor W} (hΓ : Γ ∈ PrimeDivisor.primesOver g P)
    {u : T.functionField} (hu : u ≠ 0) :
    W.ord (functionFieldMap g u) Γ.genericPoint = T.ord u P.genericPoint := by
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = Classical.epsilon
      fun u : T.functionField => T.ord u P.genericPoint = 1 := ⟨_, rfl⟩
  have hε : T.ord ε P.genericPoint = 1 := hεdef ▸ ExtremalAux.ord_epsilon_eq_one P
  have hW1 : W.ord (functionFieldMap g ε) Γ.genericPoint = 1 :=
    hεdef ▸ ExtremalAux.ord_functionFieldMap_epsilon_eq_one hh P hΓ
  have hε0 : ε ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at hε
  have hΓt : g Γ.genericPoint = P.genericPoint :=
    MMP.IsWeaklySemistableWithReducedFibres.map_genericPoint_eq_of_mem_primesOver hΓ
  obtain ⟨c, hc⟩ : ∃ c, c = T.ord u P.genericPoint := ⟨_, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u', u' = u * ε ^ (1 - c) := ⟨_, rfl⟩
  have hu'0 : u' ≠ 0 := hu' ▸ mul_ne_zero hu (zpow_ne_zero _ hε0)
  have hu'1 : T.ord u' P.genericPoint = 1 := by
    rw [hu', Scheme.ord_mul hu (zpow_ne_zero _ hε0), MMP.Mori.ord_zpow _ hε0, hε, ← hc]
    ring
  have h1 := ExtremalAux.ord_functionFieldMap_eq_of_ord_eq_one g P Γ hΓt hu'1 hε
  have hu_eq : u = u' * ε ^ (c - 1) := by
    rw [hu', mul_assoc, ← zpow_add₀ hε0]
    simp
  have hf0 : functionFieldMap g ε ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap g).injective).mpr hε0
  have hf'0 : functionFieldMap g u' ≠ 0 :=
    (map_ne_zero_iff _ (functionFieldMap g).injective).mpr hu'0
  rw [← hc, hu_eq, map_mul, map_zpow₀, Scheme.ord_mul hf'0 (zpow_ne_zero _ hf0),
    MMP.Mori.ord_zpow _ hf0, h1, hW1]
  ring

/-- Over a weakly semistable morphism to a scheme on which every divisor is Cartier, the
coefficient along a prime divisor `Q` over `P` of the pull-back of a `ℚ`-Cartier `ℚ`-divisor `E` is
the coefficient of `E` along `P`. -/
private theorem coeff_qPullback_eq_of_mem_primesOver {k : Type u} [Field k]
    {W T : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] {sT : T ⟶ Spec (.of k)} {ST : Divisor T}
    {g : W ⟶ T} [IsDominant g] (hh : IsWeaklySemistableWithReducedFibres sT ST g)
    (hc : ∀ D : Divisor T, D.IsCartier) (E : QDivisor T) (hEq : E.IsQCartier)
    (hEs : ∀ Z : irreducibleComponents W, g (componentGenericPoint W Z) ∉ E.supp)
    (P : Mori.PrimeDivisor T) {Q : Mori.PrimeDivisor W} (hQ : Q ∈ PrimeDivisor.primesOver g P) :
    (E.pullback (f := g) hEq hEs).coeff Q = E.coeff P := by
  obtain ⟨m, hm, K, hK⟩ := ExtremalAux.exists_nsmul_eq_toQDivisor E
  obtain ⟨K', hK', hpb⟩ := QDivisor.isPullback_pullback (f := g) hEq hEs m hm K hK (hc K)
  have hQt : g Q.genericPoint = P.genericPoint :=
    MMP.IsWeaklySemistableWithReducedFibres.map_genericPoint_eq_of_mem_primesOver hQ
  obtain ⟨U, hU, ψ, hψ⟩ := hc K (g Q.genericPoint)
  have h1 := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' g hpb hψ Q hU
  have hψP : T.ord (rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T))
      P.genericPoint = K.coeff P := by
    have := hψ P ⟨P.genericPoint,
      MMP.IsWeaklySemistableWithReducedFibres.genericPoint_mem_support_aux P, hQt ▸ hU⟩
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
      at this
    exact this.symm
  have hne : rationalFunctionsEquivFunctionField T (ψ : RationalFunctions T) ≠ 0 :=
    (ψ.isUnit.map _).ne_zero
  rw [ord_functionFieldMap_eq_of_mem_primesOver hh P hQ hne, hψP] at h1
  have e1 : (K.coeff P : ℚ) = m * E.coeff P := by
    have := congrArg (fun D : QDivisor T => D.coeff P) hK
    simpa [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul] using this
  have e2 : (K'.coeff Q : ℚ) = m * (E.pullback (f := g) hEq hEs).coeff Q := by
    have := congrArg (fun D : QDivisor W => D.coeff Q) hK'
    simpa [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul] using this
  have h2 : (K'.coeff Q : ℚ) = K.coeff P := by exact_mod_cast h1
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  apply mul_left_cancel₀ hm'
  rw [← e1, ← e2, h2]

set_option maxHeartbeats 2000000 in
/-- **The moduli part on a semistable root model has integer coefficients.** Let
`f : (X, B) → Y` be a klt-trivial fibration of normal projective complex varieties, with form `Ω`
and normalized data `(b, φ, D)`. For a semistable root model `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` of
`f` with induced fibration `f_T : (X_T, B_{X_T}) → T` and data `(φ_T, D_T)`, every coefficient of
the moduli part `M_T = D_T - div_T(ω_T) - B_T` is an integer. -/
@[mmp "lem_msp_moduli_integer_coefficients"]
public theorem IsSemistableRootModel.exists_int_moduliPart_eq
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sT] {nT : ℕ} {ωT : RationalPluriForms sT nT 1}
    {α : T ⟶ Y} {SigmaT : Divisor T} {V : Scheme.{0}} {gV : rootsOfUnity b ℂ → (V ≅ V)}
    {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h ρ
      νX fT BXT φT DT ν)
    (P : Mori.PrimeDivisor T) :
    ∃ m : ℤ, moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT
      DT (divisorOfForm ωT) P = m := by
  classical
  haveI := hX
  haveI := hY
  haveI := hM.isProjectiveVariety_T
  haveI := hM.isProjectiveVariety_V
  have hb : 0 < b := hK.2.2.2.2.2.2.1
  have hf := hK.1.isIso_app
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : ℂ[X])).map
      (algebraMap ℂ X.functionField)
    simpa using this
  have hVvar : AlgebraicGeometry.IsVariety ℂ (h ≫ sT) := hM.isNormalVariety_V.1
  haveI : IsIntegral V := hVvar.toIsIntegral
  haveI : LocallyOfFiniteType (h ≫ sT) := hVvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sT)
  haveI : IsNormal V := hM.isNormalVariety_V.2
  haveI : QuasiCompact (h ≫ sT) := hVvar.toQuasiCompact
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (h ≫ sT)
  have hfield : IsField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    IsNormalizedData.isField_adjoinRoot hφ hb hsplit
  haveI : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp hfield⟩
  haveI hIntXt : IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization := inferInstance
  have hsurj := IsSemistableRootModel.surjective_comp_fromNormalization hX hY hf hφ hb hsplit hM
  set π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization with hπ
  haveI : IsDominant (ρ ≫ π) := inferInstance
  have hfinπ := isFinite_surjective_isNormal_normalization_adjoinRoot sX
    (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))
  haveI : IsFinite π := hfinπ.1
  haveI : IsDominant π := hb_isDominant_of_comp_right ρ π
  have hρη : ρ (genericPoint V) = genericPoint _ := by
    apply hb_eq_genericPoint_of_isIntegralHom π
    rw [← Scheme.Hom.comp_apply]
    exact apply_genericPoint_eq_genericPoint (ρ ≫ π)
  haveI : IsDominant ρ := isDominant_of_apply_generic ρ hρη
  have hh := hM.isWeaklySemistableWithReducedFibres
  haveI := hh.surjective
  haveI : IsDominant h := inferInstance
  have hsXeq : f ≫ sY = sX := hK.1.comp_eq
  have hstr : (ρ ≫ π) ≫ sX = h ≫ sT := by
    have h1 : (ρ ≫ π ≫ f) ≫ sY = (h ≫ α) ≫ sY := by rw [hM.ρ_comp]
    rw [Category.assoc, Category.assoc, hsXeq, Category.assoc, hM.α_comp_sY] at h1
    rw [Category.assoc]; exact h1
  haveI : LocallyOfFiniteType ((ρ ≫ π) ≫ sX) := by rw [hstr]; infer_instance
  have hB := hK.2.2.2.2.2.1
  obtain ⟨Q, hQ, hQeq⟩ := (hM.isGreatest_coeff_crepantBoundary_discriminant hX hY hK hφ hB P).1
  beta_reduce at hQeq
  have hc : ∀ D : Divisor T, D.IsCartier := pbb_isCartier_of_isSmoothScheme hM.isSmoothScheme_T
  have hωT : (divisorOfForm ωT).IsCartier := hc _
  set E : QDivisor T := DT - Divisor.toQDivisor (divisorOfForm ωT) with hEdef
  have hE : ∀ P' : Mori.PrimeDivisor T, ((E.coeff P' : ℚ) : ℝ) =
      discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P' +
        moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
          (divisorOfForm ωT) P' := fun P' => by
    have h1 : moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT
        DT (divisorOfForm ωT) P' =
        (QDivisor.toRDivisor DT) P' - (Divisor.toRDivisor (divisorOfForm ωT)) P' -
          discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
            BXT P' := rfl
    have e1 : (QDivisor.toRDivisor DT) P' = ((DT.coeff P' : ℚ) : ℝ) := rfl
    have e2 : (Divisor.toRDivisor (divisorOfForm ωT)) P' =
      (((divisorOfForm ωT).coeff P' : ℤ) : ℝ) := rfl
    have e3 : E.coeff P' = DT.coeff P' - (((divisorOfForm ωT).coeff P' : ℤ) : ℚ) := by
      rw [hEdef, DivisorWithCoeffs.coeff_sub, Divisor.coeff_toQDivisor]
    rw [h1, e1, e2, e3]
    push_cast
    ring
  have hEq : E.IsQCartier := isQCartier_of_forall_isCartier hc E
  have hEs : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp :=
    fun Z => notMem_supp_qDivisor h E Z
  have hadj := hM.relativeCanonicalDivisor_add_crepantBoundary_add_principalDivisor_eq_pullback
    hK hωT E hE hEq hEs
  have hco := congrArg (fun D : QDivisor V => D.coeff Q) hadj
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at hco
  rw [coeff_qPullback_eq_of_mem_primesOver hh hc E hEq hEs P hQ] at hco
  refine ⟨(relativeCanonicalDivisor sX Ω ωT hωT (ρ ≫ π) h).coeff Q +
    (principalDivisor (rootFunction b φ ρ)).coeff Q, ?_⟩
  have h5 := hE P
  have h6 : (((relativeCanonicalDivisor sX Ω ωT hωT (ρ ≫ π) h).coeff Q : ℤ) : ℝ) +
      ((crepantBoundary sX Ω B hB (ρ ≫ π)).coeff Q : ℝ) +
      (((principalDivisor (rootFunction b φ ρ)).coeff Q : ℤ) : ℝ) = (E.coeff P : ℝ) := by
    exact_mod_cast hco
  push_cast
  linarith

end MMP.Flips
