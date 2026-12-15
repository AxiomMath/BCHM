module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.ModuliPartIntegerCoefficients
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.KltTrivialQDivisor
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.EigensheafRankOne

/-!
# The moduli part on a semistable root model is Cartier

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective complex varieties, with
normalized data `(b, φ, D)`, and let `(T, ω_T, α, Σ_T, V, h, ρ, ν)` be a semistable root model of
`f` (`Flips.IsSemistableRootModel`), with induced fibration `f_T : (X_T, B_{X_T}) → T`. The moduli
part `M_T = D_T - K_T - B_T` of `f_T`, taken with respect to `K_T = div_T(ω_T)`, is a Cartier
divisor on `T`: its coefficients are integers, so it is a Weil divisor, and every Weil divisor on
the smooth variety `T` is Cartier.

## Main results

* `Flips.IsSemistableRootModel.exists_isCartier_moduliPart_eq`: for a semistable root model,
  there is a Cartier divisor on `T` whose coefficients are those of `M_T`.

## Implementation notes

The moduli part `Flips.moduliPart` is a formal sum over the prime divisors of `T`, given by its
coefficient function with values in `ℝ`. That `M_T` is a Cartier divisor is stated as the existence
of an integral divisor `M` on `T` (with finite support) which is Cartier and whose coefficient at
every prime divisor `P` equals that of `M_T`.

Following [Ambro2004], the base field is `ℂ`, and all schemes live in `Scheme.{0}`. The klt-trivial
fibration has a `ℚ`-boundary `B`, and the model carries the `ℝ`-divisor `QDivisor.toRDivisor B`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- **The moduli part on a semistable root model is Cartier.** Let `f : (X, B) → Y` be a
klt-trivial fibration of normal projective complex varieties, with normalized data `(b, φ, D)`.
For a semistable root model `(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` of `f`, with induced fibration
`f_T : (X_T, B_{X_T}) → T`, the moduli part `M_T` of `f_T` with respect to `K_T = div_T(ω_T)` is a
Cartier divisor on `T`. -/
@[mmp "lem_msp_moduli_integral"]
public theorem IsSemistableRootModel.exists_isCartier_moduliPart_eq
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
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
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV
      h ρ νX fT BXT φT DT ν) :
    ∃ M : Divisor T, M.IsCartier ∧ ∀ P : Mori.PrimeDivisor T,
      moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
        (divisorOfForm ωT) P = M P := by
  classical
  haveI := hM.isProjectiveVariety_T
  haveI : IsProper sT :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_T.isProjective).isProper
  haveI : Surjective α := hM.surjective_α
  haveI : IsSeparated sY := hK.1.isVariety_target.toIsSeparated
  haveI : IsProper (α ≫ sY) := by
    rw [hM.α_comp_sY]
    infer_instance
  haveI : IsProper α := IsProper.of_comp α sY
  haveI : IsDominant α := inferInstance
  obtain ⟨hcontr, hXv, hYv, hΩ0, hKcan, hB, hb0, hDq, ⟨hD0, hpb⟩, hC1, hC2⟩ := id hK
  obtain ⟨hZi, eN, hνXd, hfTd, hRC, hφTd, hDαd, hpbα⟩ := id hM.isInducedFibration
  have hYT : IsNormalVariety ℂ sT := ⟨inferInstance, inferInstance⟩
  have hsXeq : f ≫ sY = sX := hcontr.comp_eq
  have hcontrT : IsContraction ℂ sT (νX ≫ sX) fT := by
    have h0 := hM.isInducedFibration.isContraction hcontr hYT.1
    have hcomm : νX ≫ f = fT ≫ α := by
      rw [hνXd, hfTd]
      simp only [Category.assoc, pullback.condition]
    have hfTs : fT ≫ sT = νX ≫ sX := by
      rw [← hM.α_comp_sY, ← hsXeq, ← Category.assoc, ← hcomm, Category.assoc]
    rwa [hfTs] at h0
  haveI : IsProper fT := hcontrT.isProper
  haveI : Surjective fT := Scheme.Hom.surjective_of_isIso_app fT hcontrT.isIso_app
  haveI : IsDominant fT := inferInstance
  have hRC' : IsRCartierPullback νX
      (QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + B))
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + BXT) := by
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using hRC
  obtain ⟨B', hB'⟩ := exists_qDivisor_toRDivisor_eq νX hB hRC'
  subst hB'
  have hKlt : IsKltTrivialFibration (νX ≫ sX) sT fT n (pullbackRationalPluriForms sX νX Ω) B'
      b φT DT :=
    IsKltTrivialFibration.of_isInducedFibration hK hYT hM.α_comp_sY hM.finite_functionField
      hM.isInducedFibration
  obtain ⟨D', hD'⟩ := hKlt.exists_qDivisor_discriminant_eq
  choose m hm using fun P => IsSemistableRootModel.exists_int_moduliPart_eq hK hφ hX hY hM P
  have hfin : (Function.support m).Finite := by
    refine (Set.Finite.subset ((DT.support.finite_toSet.union
      (divisorOfForm ωT).support.finite_toSet).union D'.support.finite_toSet) ?_)
    intro P hP
    by_contra hcon
    simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, not_or, not_not] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    apply hP
    have e : moduliPart (νX ≫ sX) fT n
        (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) (QDivisor.toRDivisor B') DT
        (divisorOfForm ωT) P = 0 := by
      have e1 : (QDivisor.toRDivisor DT) P = 0 := by
        change ((DT P : ℚ) : ℝ) = 0
        rw [h1]; simp
      have e2 : (Divisor.toRDivisor (divisorOfForm ωT)) P = 0 := by
        change (((divisorOfForm ωT) P : ℤ) : ℝ) = 0
        rw [h2]; simp
      have e3 := hD' P
      have e4 : (D'.coeff P : ℚ) = 0 := h3
      show (QDivisor.toRDivisor DT) P - (Divisor.toRDivisor (divisorOfForm ωT)) P -
        discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
          (QDivisor.toRDivisor B') P = 0
      rw [e1, e2, e3, e4]; simp
    have := hm P
    rw [e] at this
    exact_mod_cast this.symm
  refine ⟨Finsupp.ofSupportFinite m hfin,
    MMP.Fourfold.isCartier_of_isSmoothScheme hM.isSmoothScheme_T _, fun P => ?_⟩
  rw [hm P]
  simp [Finsupp.ofSupportFinite_coe]

end MMP.Flips
