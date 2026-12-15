module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackAvoidsComponents
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical

/-!
# Discrepancies of an induced fibration along divisors dominating the base

Let `f : (X, B) → Y` be a klt-trivial fibration over a field `k` with form `Ω`
(`K_X = div_X(Ω)`) and data `(b, φ, D)`, so that `K_X + B + (1/b) div_X(φ) = f^*D`, and let
`f_T : (X_T, B_{X_T}) → T` be the fibration induced by a morphism `α : T → Y`, with
`ν_X : X_T → X`. For a divisor `(Y_E, g_E, E)` over `X_T` whose image `f_T g_E(E)` is dense in
`T`, the discrepancy of `E` with respect to `(X_T, B_{X_T})`, computed with the form
`ω = ν_X^* Ω` and any presentation of `div_{X_T}(ω) + B_{X_T}` as an `ℝ`-combination of
Cartier divisors, is
`a(ord_E, X_T, B_{X_T}) = coeff_E div_{Y_E}(g_E^* ν_X^* Ω) + (1/b) ord_E(ν_X^* φ)`.

Indeed `div_{X_T}(ω) + B_{X_T} = ν_X^*(K_X + B) = f_T^* α^* D - (1/b) div_{X_T}(ν_X^* φ)`, and
the pull-back to `Y_E` of the `ℚ`-Cartier divisor `f_T^* α^* D` has coefficient `0` along `E`,
since `g_E(E)` dominates `T`.

## Main results

* `Flips.IsKltTrivialFibration.eq_of_isDiscrepancyWith_of_isInducedFibration`: the discrepancy of a
  divisor `E` over `X_T` dominating `T` is
  `coeff_E div_{Y_E}(g_E^* ν_X^* Ω) + (1/b) ord_E(ν_X^* φ)`.

## Implementation notes

* The statement only uses that `f_T : (X_T, B_{X_T}) → T`, with `ν_X`, is the fibration induced by
  `α` (`Flips.IsInducedFibration`); for a semistable root model (`Flips.IsSemistableRootModel`)
  this is its field `isInducedFibration`, so the result applies to every semistable root model.
* "`f_T g_E(E)` is dense in `T`" is stated as `f_T(g_E(η_E)) = η_T` for the generic point `η_E` of
  `E`, as in `Flips.IsKltTrivialFibration`; the two are equivalent since `f_T ∘ g_E` is continuous
  and `T` is integral.
* The discrepancy computed with `ω` and a presentation `∑ r_j L_j` is the relation
  `Flips.IsDiscrepancyWith`; the result says that every value it allows, for every presentation, is
  given by the formula. The order `ord_E(ν_X^* φ)` is Mathlib's `AlgebraicGeometry.Scheme.ord` of
  `g_E^* ν_X^* φ` at the generic point of `E`, and `coeff_E div_{Y_E}(g_E^* ω)` is
  `Mori.DivisorOver.ordPullback`.
* [Ambro2004] works over `ℂ`; here `k` is any field.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- A `ℚ`-Cartier `ℚ`-divisor with a `ℚ`-pull-back has the corresponding `ℝ`-Cartier pull-back. -/
private theorem isRCartierPullback_of_qIsPullback_aux {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) [IsDominant f] {D : QDivisor X} (hD : D.IsQCartier)
    {hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ D.supp}
    {D' : QDivisor Y} (h : D.IsPullback f hB D') :
    IsRCartierPullback f (QDivisor.toRDivisor D) (QDivisor.toRDivisor D') := by
  have hm := QDivisor.cartierIndex_pos hD
  obtain ⟨D₀, hD₀, hD₀c⟩ := QDivisor.isCartierDivisor_cartierIndex_smul hD
  obtain ⟨D₁, hD₁, hp⟩ := h _ hm D₀ hD₀ hD₀c
  have := isRCartierPullback_of_zsmul_eq f hm hD₀c hD₀.symm ⟨_, hp⟩
  convert this using 1
  ext E
  have h1 := congrArg (fun G : QDivisor Y => G.coeff E) hD₁
  simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
    Int.cast_natCast] at h1
  simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
    smul_eq_mul]
  have hm' : ((D.cartierIndex hD : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h' : ((D'.coeff E : ℚ) : ℝ) * (D.cartierIndex hD : ℕ) = (D₁.coeff E : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) h1
    push_cast at this
    linarith
  field_simp
  linarith

/-- The pull-back of the principal divisor of a rational function is a pull-back of it. -/
private theorem isRCartierPullback_principal_aux {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (π : Y ⟶ X) [IsDominant π]
    (φ : (RationalFunctions X)ˣ) :
    IsRCartierPullback π (Divisor.toRDivisor (principalDivisor φ))
      (Divisor.toRDivisor (principalDivisor (Units.map
        ((rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
          ((functionFieldMap π).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ))) := by
  have hp := Divisor.isPullback_principalDivisor_functionFieldMap π φ
  exact ⟨1, fun _ => 1, fun _ => principalDivisor φ,
    fun _ => principalDivisor (Units.map
        ((rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
          ((functionFieldMap π).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ),
    fun _ => Divisor.isCartier_principalDivisor φ, by simp, fun _ => ⟨_, hp⟩, by simp⟩

/-- The coefficient along a prime divisor of the principal divisor of the pull-back of a rational
function is the order of its pull-back to the function field. -/
private theorem coeff_principal_aux {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (π : Y ⟶ X) [IsDominant π]
    (φ : (RationalFunctions X)ˣ) (P : MMP.Mori.PrimeDivisor Y) :
    (DivisorWithCoeffs.coeff (MMP.Mori.principalDivisor (Units.map
        ((rationalFunctionsEquivFunctionField Y).symm.toRingHom.comp
          ((functionFieldMap π).comp
            (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom φ)) P : ℤ) =
      Y.ord (functionFieldMap π (rationalFunctionsEquivFunctionField X φ)) P.genericPoint := by
  rw [MMP.Mori.coeff_principalDivisor,
    Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' P]
  congr 1
  change (rationalFunctionsEquivFunctionField Y)
      ((rationalFunctionsEquivFunctionField Y).symm
        (functionFieldMap π (rationalFunctionsEquivFunctionField X φ))) = _
  rw [(rationalFunctionsEquivFunctionField Y).apply_symm_apply]

/-- The generic point of an integral scheme lies outside the support of every divisor. -/
private theorem genericPoint_notMem_supp_aux {T : Scheme.{u}} [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] {R : Type*} [Zero R]
    (D : DivisorWithCoeffs R T) : genericPoint T ∉ D.supp := by
  intro h
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  exact MMP.Threefold.Mori.CanonUniq.genericPoint_notMem_support E hE

/-- **Discrepancies of an induced fibration along divisors dominating the base.** Let
`f : (X, B) → Y` be a klt-trivial fibration with form `Ω` and data `(b, φ, D)`, and let
`f_T : (X_T, B_{X_T}) → T`, with `ν_X : X_T → X`, be the fibration induced by `α : T → Y`. For
a divisor `(Y_E, g_E, E)` over `X_T` with `f_T(g_E(η_E)) = η_T` (that is, `f_T g_E(E)` is dense
in `T`), every discrepancy `a = a(ord_E, X_T, B_{X_T})` computed with `ω = ν_X^* Ω` and a
presentation of `div_{X_T}(ω) + B_{X_T}` equals
`coeff_E div_{Y_E}(g_E^* ν_X^* Ω) + (1/b) ord_E(ν_X^* φ)`. -/
@[mmp "lem_msp_eigen_rank_one_discrepancy"]
public theorem IsKltTrivialFibration.eq_of_isDiscrepancyWith_of_isInducedFibration
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] {α : T ⟶ Y}
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T}
    (hI : IsInducedFibration sX f α n Ω (QDivisor.toRDivisor B) φ D νX fT BXT φT DT)
    (E : ProperDivisorOver k (νX ≫ sX)) (hE : fT (E.f E.E.genericPoint) = genericPoint T)
    {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor XT) (a : ℝ)
    (ha : IsDiscrepancyWith (νX ≫ sX) n BXT (pullbackRationalPluriForms sX νX Ω) r L E a) :
    haveI := E.isIntegral
    haveI := E.isLocallyNoetherian
    haveI := E.isDominant
    a = (E.toDivisorOver.ordPullback (pullbackRationalPluriForms sX νX Ω) : ℝ) +
      (b : ℝ)⁻¹ * (E.Y.ord (functionFieldMap E.f
        (functionFieldMap νX (rationalFunctionsEquivFunctionField X φ))) E.E.genericPoint : ℝ) := by
  haveI := E.isIntegral
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI := E.isNormal
  haveI := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  obtain ⟨-, -, -, -, -, -, -, hDq, ⟨hD, hDpb⟩, -, -⟩ := hK
  obtain ⟨hZ, e, hνX, hfT, hRC, -, hD', hDTpb⟩ := hI
  obtain ⟨-, -, -, hLc, hsum, L', hpb, hadef⟩ := ha
  have hcomm : νX ≫ f = fT ≫ α := by
    rw [hνX, hfT]
    simp only [Category.assoc, pullback.condition]
  haveI : IsDominant fT := by
    refine ⟨?_⟩
    have hη : genericPoint T ∈ Set.range fT := ⟨E.f E.E.genericPoint, hE⟩
    intro x
    exact closure_mono (Set.singleton_subset_iff.mpr hη)
      (specializes_iff_mem_closure.mp ((genericPoint_spec T).specializes (Set.mem_univ x)))
  haveI hαd : IsDominant α := by
    have h : IsDominant (fT ≫ α) := hcomm ▸ inferInstance
    refine ⟨?_⟩
    exact h.denseRange.mono (Set.range_comp_subset_range _ _)
  have hG₁ : IsRCartierPullback E.f
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) + BXT)
      (∑ j, r j • Divisor.toRDivisor (L' j)) :=
    ⟨m, r, L, L', hLc, hsum, hpb, rfl⟩
  have hpG₁ := (IsRCartierPullback.comp_iff hRC).mpr hG₁
  have hGf := isRCartierPullback_of_qIsPullback_aux f hDq hDpb
  have hDα := isRCartierPullback_of_qIsPullback_aux α hDq hDTpb
  have hCC : IsCartierCombination (QDivisor.toRDivisor DT) := by
    obtain ⟨m', r', L₀, L₀', hLc₀, -, hpb₀, hGeq⟩ := hDα
    exact ⟨m', r', L₀', fun j => Divisor.IsPullback.isCartier (hpb₀ j).2 (hLc₀ j), hGeq⟩
  obtain ⟨Gq, hGq, -⟩ := existsUnique_isRCartierPullback (E.f ≫ fT) hCC
  have hqα := (IsRCartierPullback.comp_iff hDα).mpr hGq
  have hpf : (E.f ≫ fT) ≫ α = (E.f ≫ νX) ≫ f := by
    rw [Category.assoc, Category.assoc, hcomm]
  rw [hpf] at hqα
  have hpGf := (IsRCartierPullback.comp_iff hGf).mp hqα
  have hprinc := isRCartierPullback_principal_aux (E.f ≫ νX) φ
  have hcomb := IsRCartierPullback.smul_add_smul hpGf hprinc 1 (-(b : ℝ)⁻¹)
  have heq1 : (1 : ℝ) • QDivisor.toRDivisor (Divisor.toQDivisor (divisorOfForm Ω) + B +
        (b : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor φ)) +
      (-(b : ℝ)⁻¹) • Divisor.toRDivisor (principalDivisor φ) =
      Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B := by
    ext P
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor, Divisor.coeff_toQDivisor,
      smul_eq_mul]
    push_cast
    ring
  rw [heq1] at hcomb
  have hG1eq := IsRCartierPullback.eq (E.f ≫ νX) hpG₁ hcomb
  have hq0 : Gq.coeff E.E = 0 := by
    refine hGq.coeff_eq_zero_of_not_image_subset_supp E.E ?_
    intro hsub
    have hs : E.E.genericPoint ∈ E.E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    have hmem := hsub ⟨E.E.genericPoint, hs, rfl⟩
    have hmem' : genericPoint T ∈ (QDivisor.toRDivisor DT).supp := by
      have h0 : (E.f ≫ fT) E.E.genericPoint = genericPoint T := hE
      rwa [h0] at hmem
    exact genericPoint_notMem_supp_aux _ hmem'
  have hc := congrArg (fun G : RDivisor E.Y => G.coeff E.E) hG1eq
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul,
    coeff_sum_smul_toRDivisor, Divisor.coeff_toRDivisor, hq0] at hc
  have hord := coeff_principal_aux (E.f ≫ νX) φ E.E
  rw [Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply] at hord
  show a = _
  rw [hadef, hc, hord]
  ring

end MMP.Flips

end
