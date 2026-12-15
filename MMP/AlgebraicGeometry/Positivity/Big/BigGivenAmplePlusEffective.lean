module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Divisor.RestrictAlongDominant
public import MMP.AlgebraicGeometry.GenericFibre.Ample
public import MMP.AlgebraicGeometry.GenericFibre.Coefficients
public import MMP.AlgebraicGeometry.GenericFibre.Dimension
public import MMP.AlgebraicGeometry.GenericFibre.FunctionField
public import MMP.AlgebraicGeometry.GenericFibre.Integral
public import MMP.AlgebraicGeometry.GenericFibre.Noetherian
public import MMP.AlgebraicGeometry.GenericFibre.Normal
public import MMP.AlgebraicGeometry.GenericFibre.PrimeDivisors
public import MMP.AlgebraicGeometry.GenericFibre.Principal
public import MMP.AlgebraicGeometry.GenericFibre.Projective
public import MMP.AlgebraicGeometry.GenericFibre.RoundDown
public import MMP.AlgebraicGeometry.GenericFibre.Sections
public import MMP.AlgebraicGeometry.Positivity.Big.KodairaLemmaField
public import MMP.AlgebraicGeometry.FiberSpace.VerticalAbsorption

/-!
# A divisor big over the base is a given ample divisor plus an effective one

Let `π : X ⟶ U` be a projective morphism from a normal variety `X` to a quasi-projective variety
`U` over a field `k`, let `D` be an `ℝ`-divisor on `X` which is big over `U`, and let `H` be a
`π`-ample Cartier divisor on `X`. Then there are a rational number `ε > 0` and an effective
`ℝ`-divisor `B` on `X` with `D ∼_{ℝ,U} εH + B`.

The generic fibre `X_η` of `π` is a normal projective integral scheme over the function field of
`U`. Kodaira's lemma `Mori.RDivisor.exists_principalDivisor_add_roundDown_sub_nsmul_nonneg`,
applied to `D|_{X_η}` and the ample divisor `H|_{X_η}`, gives a rational function `φ` on `X_η` and
integers `m, m₀ > 0` with `div φ + ⌊m D|_{X_η}⌋ - m₀ H|_{X_η} ≥ 0`. As `X` and `X_η` have the same
function field, `φ` is a rational function on `X`, and the `ℝ`-divisor
`G = D + m⁻¹ div φ - (m₀ / m) H` on `X` satisfies `G ∼_ℝ D - (m₀ / m) H` and has vertical negative
part. By `Mori.RDivisor.exists_isCartier_pullback_nonneg_add_smul`, the negative part of `G` is
absorbed by a multiple of a Cartier divisor pulled back from `U`.

## Main results

* `Mori.RDivisor.IsBigOver.exists_rLinearlyEquivalentOver_smul_add`: if `D` is big over `U` and `H`
  is `π`-ample, then `D ∼_{ℝ,U} εH + B` with `ε ∈ ℚ`, `ε > 0` and `B ≥ 0`.

## Implementation notes

[BCHM] works over `ℂ`. No property of `ℂ` is used, so the base field `k` of
`Mori.RDivisor.IsBigOver.exists_rLinearlyEquivalentOver_smul_add` is arbitrary, and `k = ℂ`
recovers [BCHM]. The variety `X` is an irreducible normal scheme, hence integral; `X` is of finite
type and separated over `k` because `π` is projective (projectivity and dominance of `π` are part
of `Mori.RDivisor.IsBigOver`), so the theorem takes no structure morphism `X ⟶ Spec k`. Local
Noetherianity and quasi-compactness of `X` follow from `X` being of finite type over `k`; the
theorem nevertheless takes `[IsLocallyNoetherian X]` and `[CompactSpace X]` as instance arguments,
as `Mori.RDivisor.RLinearlyEquivalentOver` requires both. `π`-ampleness of `H` is
`Flips.IsRelativelyAmpleCartier π H`, which includes that `H` is Cartier.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Definition 3.1.1(7)][BCHM]
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

/-- The inclusion of the generic fibre of a dominant morphism of integral schemes is dominant:
its image contains the generic point. -/
private theorem isDominant_fiberι' {V W : Scheme.{u}} (g : V ⟶ W) [IsIntegral V] [IsIntegral W]
    [IsDominant g] : IsDominant (g.fiberι (genericPoint W)) := by
  constructor
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  have hη : genericPoint V ∈ Set.range (g.fiberι (genericPoint W)) := by
    rw [Scheme.Hom.range_fiberι]; exact map_genericPoint_of_isDominant g
  exact closure_mono (Set.singleton_subset_iff.mpr hη)
    (specializes_iff_mem_closure.mp ((genericPoint_spec V).specializes trivial))

/-- The generic fibre of a dominant morphism `π : X ⟶ U` of integral schemes has the function field
of `X`: the map of function fields induced by the inclusion `π.fiberι (genericPoint U)` is
surjective. -/
private theorem surjective_functionFieldMap_fiberι' {X U : Scheme.{u}} [IsIntegral X]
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

/-- For a dominant morphism `π : X ⟶ U` of integral schemes with `X` normal and Noetherian, every
principal divisor of the generic fibre of `π` is the restriction of a principal divisor of `X`. -/
private theorem exists_principalDivisor_restrictAlong_fiberι_eq {X U : Scheme.{u}} [IsIntegral X]
    [AlgebraicGeometry.IsNoetherian X] [IsNormal X] [IsIntegral U] (π : X ⟶ U) [IsDominant π]
    [IsIntegral (π.fiber (genericPoint U))]
    [AlgebraicGeometry.IsNoetherian (π.fiber (genericPoint U))]
    [IsNormal (π.fiber (genericPoint U))] [IsDominant (π.fiberι (genericPoint U))]
    (φY : (RationalFunctions (π.fiber (genericPoint U)))ˣ) :
    ∃ φX : (RationalFunctions X)ˣ,
      (principalDivisor φX).restrictAlong (π.fiberι (genericPoint U)) = principalDivisor φY := by
  have hsurj := surjective_functionFieldMap_fiberι' π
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
  refine ⟨(Units.mapEquiv eψ.toMulEquiv).symm φY, ?_⟩
  have h2 := restrictAlong_fiberι_principalDivisor π ((Units.mapEquiv eψ.toMulEquiv).symm φY)
  have h3 : Units.map
      ((rationalFunctionsEquivFunctionField (π.fiber (genericPoint U))).symm.toRingHom.comp
        ((functionFieldMap (π.fiberι (genericPoint U))).comp
          (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom
        ((Units.mapEquiv eψ.toMulEquiv).symm φY) = φY :=
    (Units.mapEquiv eψ.toMulEquiv).apply_symm_apply φY
  rw [h3] at h2
  exact h2

/-- A natural number `a` with `a = t + b` in `WithBot ℕ∞` has `t` a natural number `d`. -/
private theorem exists_nat_of_natCast_eq_add {t : WithBot ℕ∞} {a b : ℕ}
    (h : (a : WithBot ℕ∞) = t + b) : ∃ d : ℕ, t = (d : WithBot ℕ∞) ∧ a = d + b := by
  induction t using WithBot.recBotCoe with
  | bot => simp at h
  | coe t =>
    induction t using ENat.recTopCoe with
    | top =>
      exfalso
      have : ((a : ℕ∞) : WithBot ℕ∞) = ((⊤ + b : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h
      rw [top_add] at this
      exact ENat.coe_ne_top a (WithBot.coe_injective this)
    | coe d =>
      refine ⟨d, rfl, ?_⟩
      have : ((a : ℕ∞) : WithBot ℕ∞) = (((d + b : ℕ) : ℕ∞) : WithBot ℕ∞) := by
        push_cast; exact_mod_cast h
      exact_mod_cast WithBot.coe_injective this

/-- If `r < n / mᵈ` in `ℝ≥0∞`, with `r > 0` real and `m ≠ 0`, then `r mᵈ < n`. -/
private theorem lt_of_ofReal_lt_natCast_div {r : ℝ} (hr : 0 < r) {n d m : ℕ} (hm : m ≠ 0)
    (h : ENNReal.ofReal r < (n : ENNReal) / (m : ENNReal) ^ d) : r * (m : ℝ) ^ d < (n : ℝ) := by
  have hm0 : ((m : ENNReal) ^ d) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hm)
  have hmt : ((m : ENNReal) ^ d) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have := (ENNReal.lt_div_iff_mul_lt (Or.inl hm0) (Or.inl hmt)).1 h
  have h2 : ENNReal.ofReal r * (m : ENNReal) ^ d = ENNReal.ofReal (r * (m : ℝ) ^ d) := by
    rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  rw [h2, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff'] at this
  exact this.1

/-- **Big over `U` implies a given ample plus effective over `U`.** Let `π : X ⟶ U` be a
projective morphism from a normal variety `X` to a quasi-projective variety `U` over a field `k`,
`D` an `ℝ`-divisor on `X` which is big over `U`, and `H` a `π`-ample Cartier divisor on `X`.
Then there are a rational `ε > 0` and an effective `ℝ`-divisor `B` with `D ∼_{ℝ,U} εH + B`. -/
@[mmp "lem_bpr_big_ample_plus_effective_given"]
public theorem IsBigOver.exists_rLinearlyEquivalentOver_smul_add {k : Type u} [Field k]
    {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IrreducibleSpace X]
    (sU : U ⟶ Spec (.of k)) [IsQuasiProjectiveVariety k sU] {π : X ⟶ U} {D : RDivisor X}
    (hD : D.IsBigOver π) {H : Divisor X} (hH : MMP.Flips.IsRelativelyAmpleCartier π H) :
    ∃ ε : ℚ, 0 < ε ∧ ∃ B : RDivisor X, 0 ≤ B ∧
      RLinearlyEquivalentOver π D ((ε : ℝ) • Divisor.toRDivisor H + B) := by
  classical
  obtain ⟨hvar, -⟩ := (isQuasiProjectiveVariety_iff k sU).1 inferInstance
  haveI : IsIntegral U := hvar.toIsIntegral
  obtain ⟨hproj, hdom, a, b, ha, hb, hlim⟩ := hD
  haveI := hdom
  haveI : IsReduced X := inferInstance
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  haveI : IsProper π := AlgebraicGeometry.IsProjective.isProper hproj
  haveI : QuasiCompact π := inferInstance
  haveI : LocallyOfFiniteType π := inferInstance
  haveI : IsIntegral (π.fiber (genericPoint U)) :=
    MMP.Scheme.Hom.isIntegral_fiber_genericPoint π
  haveI : IsNormal (π.fiber (genericPoint U)) := MMP.Scheme.Hom.isNormal_fiber_genericPoint π
  haveI : AlgebraicGeometry.IsNoetherian (π.fiber (genericPoint U)) :=
    MMP.Mori.isNoetherian_fiber π (genericPoint U)
  haveI : IsDominant (π.fiberι (genericPoint U)) := isDominant_fiberι' π
  haveI : IsLocallyNoetherian (π.fiber (genericPoint U)) := inferInstance
  haveI : CompactSpace (π.fiber (genericPoint U)) := inferInstance
  haveI : TopologicalSpace.NoetherianSpace (π.fiber (genericPoint U)) := inferInstance
  haveI : IrreducibleSpace (π.fiber (genericPoint U)) := inferInstance
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have hsYproj : IsGrothendieckProjective (π.fiberToSpecResidueField (genericPoint U)) :=
    MMP.Scheme.Hom.isGrothendieckProjective_fiberToSpecResidueField π hproj _
  haveI : IsProper (π.fiberToSpecResidueField (genericPoint U)) := hsYproj.isProper
  haveI : IsVariety (U.residueField (genericPoint U))
      (π.fiberToSpecResidueField (genericPoint U)) := IsVariety.mk
  haveI : IsProjectiveVariety (U.residueField (genericPoint U))
      (π.fiberToSpecResidueField (genericPoint U)) :=
    IsProjectiveVariety.mk ((isProjective_iff_isProjectiveMorphism_of_isAffine _).1 hsYproj)
  have hdimXY := topologicalKrullDim_eq_fiber_genericPoint_add (k := k) π sU
  rw [ha, hb] at hdimXY
  obtain ⟨d, hd, had⟩ := exists_nat_of_natCast_eq_add hdimXY
  have hab : a - b = d := by omega
  rw [hab] at hlim
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hlim
  have hr : 0 < r := ENNReal.ofReal_pos.1 hr1
  have hfreq := Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hr2
  set D' : RDivisor (π.fiber (genericPoint U)) :=
    DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) D with hD'
  have hrd : ∀ m : ℕ, DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U))
      (DivisorWithCoeffs.roundDown ((m : ℝ) • D)) =
      DivisorWithCoeffs.roundDown ((m : ℝ) • D') := fun m => by
    have := DivisorWithCoeffs.restrictAlong_roundDown_smul (R := ℝ)
      (π.fiberι (genericPoint U)) D (m : ℤ)
    simpa using this
  have hrank : ∀ m : ℕ, relativeGenericRank π
      (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).divisorialSheaf =
      Divisor.h0 (U.residueField (genericPoint U)) (π.fiberToSpecResidueField (genericPoint U))
        (DivisorWithCoeffs.roundDown ((m : ℝ) • D')) := fun m => by
    rw [Divisor.relativeGenericRank_divisorialSheaf_eq_h0_restrictAlong_fiberι π, hrd m]
  have hinf : {m : ℕ | 1 ≤ m ∧ r * (m : ℝ) ^ d < (Divisor.h0 (U.residueField (genericPoint U))
      (π.fiberToSpecResidueField (genericPoint U))
        (DivisorWithCoeffs.roundDown ((m : ℝ) • D')) : ℝ)}.Infinite := by
    have h1 := Nat.frequently_atTop_iff_infinite.1 hfreq
    refine (h1.diff (Set.finite_singleton 0)).mono ?_
    rintro m ⟨hm, hm0⟩
    have hm0' : m ≠ 0 := hm0
    refine ⟨Nat.pos_of_ne_zero hm0', ?_⟩
    rw [← hrank]
    exact lt_of_ofReal_lt_natCast_div hr hm0' hm
  obtain ⟨hH'c, hH'a⟩ := hH.exists_isAmple_restrictAlong_fiberι
  obtain ⟨m, m₀, hm1, hm₀1, φY, hφ⟩ :=
    exists_principalDivisor_add_roundDown_sub_nsmul_nonneg (k := U.residueField (genericPoint U))
      (π.fiberToSpecResidueField (genericPoint U)) hd D' hH'c hH'a hr hinf
  obtain ⟨φX, hφX⟩ := exists_principalDivisor_restrictAlong_fiberι_eq π φY
  obtain ⟨e, he⟩ := MMP.Mori.PrimeDivisor.exists_equiv_isHorizontal_fiber_genericPoint π
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hcoef : ∀ P : PrimeDivisor X, P.IsHorizontal π →
      (0 : ℤ) ≤ (principalDivisor φX).coeff P +
        (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).coeff P - m₀ * H.coeff P := by
    intro P hP
    obtain ⟨P', hP'⟩ := e.surjective ⟨P, hP⟩
    have hPe : (e P').1 = P := congrArg Subtype.val hP'
    have h : (0 : ℤ) ≤ (principalDivisor φY + DivisorWithCoeffs.roundDown ((m : ℝ) • D') -
        m₀ • DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) H).coeff P' := hφ P'
    rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul]
      at h
    have c1 : (principalDivisor φY).coeff P' = (principalDivisor φX).coeff P := by
      rw [← hφX, ← hPe]
      exact DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq (R := ℤ) _ _ (he P')
    have c2 : (DivisorWithCoeffs.roundDown ((m : ℝ) • D')).coeff P' =
        (DivisorWithCoeffs.roundDown ((m : ℝ) • D)).coeff P := by
      rw [← hrd m, ← hPe]
      exact DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq (R := ℤ) _ _ (he P')
    have c3 : (DivisorWithCoeffs.restrictAlong (π.fiberι (genericPoint U)) H).coeff P' =
        H.coeff P := by
      rw [← hPe]
      exact DivisorWithCoeffs.coeff_restrictAlong_of_genericPoint_eq (R := ℤ) _ _ (he P')
    rw [c1, c2, c3] at h
    simpa [nsmul_eq_mul] using h
  set G : RDivisor X := D + (m : ℝ)⁻¹ • Divisor.toRDivisor (principalDivisor φX) -
    ((m₀ : ℝ) / m) • Divisor.toRDivisor H with hGdef
  have hG : ∀ P : PrimeDivisor X, G.coeff P < 0 → ¬ P.IsHorizontal π := by
    intro P hP hh
    have h1 := hcoef P hh
    rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_smul, smul_eq_mul] at h1
    have h2 : (⌊(m : ℝ) * D.coeff P⌋ : ℝ) ≤ (m : ℝ) * D.coeff P := Int.floor_le _
    have h3 : (0 : ℝ) ≤ ((principalDivisor φX).coeff P : ℝ) + (⌊(m : ℝ) * D.coeff P⌋ : ℝ) -
        m₀ * (H.coeff P : ℝ) := by exact_mod_cast h1
    have h4 : G.coeff P = D.coeff P + (m : ℝ)⁻¹ * ((principalDivisor φX).coeff P : ℝ) -
        ((m₀ : ℝ) / m) * (H.coeff P : ℝ) := by
      have hT : ∀ T : Divisor X, (Divisor.toRDivisor T) P = ((T.coeff P : ℤ) : ℝ) := fun T => by
        first | rfl | simp
      show G P = _
      simp only [hGdef, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hT]
      rfl
    have h5 : 0 ≤ G.coeff P := by
      rw [h4]
      have : D.coeff P + (m : ℝ)⁻¹ * ((principalDivisor φX).coeff P : ℝ) -
          ((m₀ : ℝ) / m) * (H.coeff P : ℝ) =
          (m : ℝ)⁻¹ * ((m : ℝ) * D.coeff P + ((principalDivisor φX).coeff P : ℝ) -
            m₀ * (H.coeff P : ℝ)) := by
        field_simp
      rw [this]
      exact mul_nonneg (inv_nonneg.2 hmpos.le) (by linarith)
    exact absurd hP (not_lt.2 h5)
  obtain ⟨L, hLc, hLe, ⟨𝒩, h𝒩, hiso⟩, c, hc, hGc⟩ :=
    exists_isCartier_pullback_nonneg_add_smul (sU := sU) inferInstance π G hG
  refine ⟨(m₀ / m : ℚ), div_pos (by exact_mod_cast hm₀1) (by exact_mod_cast hm1),
    G + c • Divisor.toRDivisor L, hGc, 1, 1, fun _ => -(m : ℝ)⁻¹, fun _ => φX, fun _ => -c,
    fun _ => L, fun _ => ⟨hLc, 𝒩, h𝒩, hiso⟩, ?_⟩
  simp only [hGdef, Finset.univ_unique, Finset.sum_singleton, neg_smul]
  push_cast
  module

end MMP.Mori.RDivisor

end
