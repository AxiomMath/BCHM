module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Defs
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.Positivity.Big.BigOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionNonneg
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Divisor.Restriction.Cartier
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverSpec
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardRelativeLinearEquivalence
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierAvoidingPoint
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleMemberAvoiding
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCoefficient
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier

/-!
# The ample divisor of a plt datum restricts to a big divisor

Let `X` be a smooth projective complex variety of dimension `n + 1`, with structure morphism
`sX : X ⟶ Spec ℂ` and canonical divisor `K`, let `S` be a prime divisor, `B` an `ℝ`-divisor and
`A₀` a `ℚ`-divisor on `X`, and let `D : BCHM.NonvanishingPltDatum sX n K S B A₀` be a plt datum for
`(X, S, B, A₀)`. It carries an ample `ℚ`-divisor `D.A`, a `ℚ`-divisor `D.H` and a real number
`D.α`. Let `B'` be an `ℝ`-divisor supported on the components of `B` and `t` a real number with
`‖B' - B‖ < D.α t`, and let `ψ : X ⤏ Z` be a log terminal model of `K + S + D.A + B' + t D.H`. If
`T = ψ_* S` is a prime divisor of `Z`, normal with its reduced structure, then every restriction
`(ψ_* D.A)|_T` is big on `T`.

## Main results

* `BCHM.NonvanishingPltDatum.isBigOver_of_isRestriction_transformDivisor_A`: every restriction of
  `ψ_* D.A` to `T = ψ_* S` is big.

## Implementation notes

Varieties are complex varieties in universe `0`, with structure morphisms to `Spec ℂ`, and the log
terminal model is over `Spec ℂ`. The prime divisor `T` is given with the equation `ψ_* S = T` of
divisors, where `ψ_*` is `Mori.RationalMap.transformDivisor`, and carries its reduced closed
subscheme structure, cut out by the ideal sheaf of `T`, whose normality is an instance argument.
Bigness on `T` is `Mori.RDivisor.IsBigOver` for the structure morphism `T ⟶ Z ⟶ Spec ℂ`.

The restriction `(ψ_* D.A)|_T` is stated through the predicate `Mori.RDivisor.IsRestriction`: every
restriction `C` of `ψ_* D.A` to `T` is big. On the `ℚ`-factorial variety `Z` the restriction exists
and is unique. That `C` is a `ℚ`-divisor is not part of the statement.

The hypotheses on `(B', t)` are that `B'` is supported on the components of `B` and
`‖B' - B‖ < D.α t`; the bound `0 < t` follows from the latter, and no bound `t ≤ 1` is assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

section Aux

variable {Z S : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
  [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ Z)

/-- The generic point of `S` is mapped to the generic point of `P`. -/
private theorem map_componentGenericPoint_eq' (P : Mori.PrimeDivisor Z)
    (hP : Set.range j.base = (P.support : Set Z)) (W : irreducibleComponents S) :
    j (componentGenericPoint S W) = P.genericPoint := by
  have hZ : (W : Set S) = Set.univ := by
    have h : ∀ T ∈ irreducibleComponents S, T = Set.univ := by
      rw [irreducibleComponents_eq_singleton]; exact fun T hT => hT
    exact h _ W.2
  have hgen : IsGenericPoint (componentGenericPoint S W) (Set.univ : Set S) :=
    hZ ▸ isGenericPoint_componentGenericPoint S W
  have hξ : P.genericPoint ∈ Set.range j.base := by
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs⟩ := hξ
  have h1 : j (componentGenericPoint S W) ⤳ P.genericPoint := by
    rw [← hs]
    exact j.base.hom.map_specializes (hgen.specializes (Set.mem_univ s))
  have h2 : j (componentGenericPoint S W) ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at h2
  exact (h1.antisymm h2).eq

/-- A divisor with coefficient zero along `P` does not contain the image of the generic point of
`S` in its support. -/
private theorem notMem_supp_of_coeff_eq_zero' (P : Mori.PrimeDivisor Z)
    (hP : Set.range j.base = (P.support : Set Z)) (L : Divisor Z) (hL : L.coeff P = 0) :
    ∀ W : irreducibleComponents S, j (componentGenericPoint S W) ∉ L.supp := by
  intro W hW
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hW
  rw [map_componentGenericPoint_eq' j P hP W, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at hx
  obtain rfl := MMP.Positivity.PrimeDivisor.eq_of_genericPoint_specializes hx
  exact hE hL

private theorem principalDivisor_mul_zpow (φ t : (RationalFunctions Z)ˣ) (n : ℤ) :
    principalDivisor (φ * t ^ n) = principalDivisor φ + n • principalDivisor t := by
  ext D
  simp [Mori.PrimeDivisor.ord_zpow]

variable [CompactSpace S] [IsClosedImmersion j]

/-- A real combination of principal divisors with coefficient zero along `P` has a restriction
which is again a real combination of principal divisors, with the same coefficients. -/
private theorem exists_isRestriction_sum_principal (P : Mori.PrimeDivisor Z)
    (hP : Set.range j.base = (P.support : Set Z)) {m : ℕ} (r : Fin m → ℝ)
    (φ : Fin m → (RationalFunctions Z)ˣ)
    (h0 : (∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i))).coeff P = 0) :
    ∃ g : Fin m → (RationalFunctions S)ˣ,
      (∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i))).IsRestriction j P
        (∑ i, r i • Divisor.toRDivisor (principalDivisor (g i))) := by
  classical
  obtain ⟨t, ht⟩ := MMP.Positivity.PrimeDivisor.exists_ord_eq_one (X := Z) P
  set φ' : Fin m → (RationalFunctions Z)ˣ := fun i => φ i * t ^ (-(P.ord (φ i))) with hφ'
  have hφ'P : ∀ i, (principalDivisor (φ' i)).coeff P = 0 := fun i => by
    simp [hφ', principalDivisor_mul_zpow, ht]
  have hB : ∀ i, ∀ W : irreducibleComponents S,
      j (componentGenericPoint S W) ∉ (principalDivisor (φ' i)).supp := fun i =>
    notMem_supp_of_coeff_eq_zero' j P hP _ (hφ'P i)
  have hsum : ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) =
      ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ' i)) := by
    ext E
    have h1 : ∀ i, (Divisor.toRDivisor (principalDivisor (φ' i))) E =
        (Divisor.toRDivisor (principalDivisor (φ i))) E -
          (P.ord (φ i) : ℝ) * (E.ord t : ℝ) := fun i => by
      have : (Divisor.toRDivisor (principalDivisor (φ' i))) E = ((E.ord (φ i) : ℤ) : ℝ) +
          ((-(P.ord (φ i)) * E.ord t : ℤ) : ℝ) := by
        change (((principalDivisor (φ' i)).coeff E : ℤ) : ℝ) = _
        simp [hφ', principalDivisor_mul_zpow]
      rw [this]
      change _ = ((E.ord (φ i) : ℤ) : ℝ) - _
      push_cast
      ring
    have e : ∀ i, (Divisor.toRDivisor (principalDivisor (φ i))) P = ((P.ord (φ i) : ℤ) : ℝ) :=
      fun i => rfl
    have h2 : ∑ i, r i * ((P.ord (φ i) : ℤ) : ℝ) = 0 := by
      have := h0
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
        smul_eq_mul, e] at this
      exact this
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul, h1, mul_sub, Finset.sum_sub_distrib]
    have : ∑ i, r i * ((P.ord (φ i) : ℝ) * (E.ord t : ℝ)) = 0 := by
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul, h2, zero_mul]
    rw [this, sub_zero]
  refine ⟨fun i => pullbackRationalFunction j (φ' i) (hB i), ?_⟩
  rw [hsum]
  exact ⟨m, r, fun i => principalDivisor (φ' i),
    fun i => principalDivisor (pullbackRationalFunction j (φ' i) (hB i)),
    fun i => Divisor.isCartier_principalDivisor _, hφ'P, rfl,
    fun i => ⟨hB i, Divisor.isPullback_principalDivisor (f := j) (φ' i) (hB i)⟩, rfl⟩

/-- Restrictions of `c H + E + ∑ rᵢ div φᵢ`, with `H` Cartier, `E ≥ 0` and `ℚ`-factorial ambient
space, are `ℝ`-linearly equivalent to `c H|_S + E'` with `E' ≥ 0`. -/
private theorem exists_rLinearlyEquivalent_of_isRestriction
    {k : Type u} [Field k] {sZ : Z ⟶ Spec (.of k)} (hQ : Fourfold.IsQFactorial sZ)
    (P : Mori.PrimeDivisor Z) (hP : Set.range j.base = (P.support : Set Z))
    {H : Divisor Z} (hH : H.IsCartier) (hHP : H.coeff P = 0) (c : ℝ)
    {E : RDivisor Z} (hE : 0 ≤ E) (hEP : E.coeff P = 0)
    {m : ℕ} (r : Fin m → ℝ) (φ : Fin m → (RationalFunctions Z)ˣ)
    {D : RDivisor Z}
    (hD : D = c • Divisor.toRDivisor H + E +
      ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)))
    (hDP : D.coeff P = 0) {C : RDivisor S} (hC : D.IsRestriction j P C) :
    ∃ (hB : ∀ W : irreducibleComponents S, j (componentGenericPoint S W) ∉ H.supp)
      (L' : Divisor S), H.IsPullback j hB L' ∧
      ∃ E' : RDivisor S, 0 ≤ E' ∧ C.RLinearlyEquivalent (c • Divisor.toRDivisor L' + E') := by
  classical
  have hHB := notMem_supp_of_coeff_eq_zero' j P hP H hHP
  obtain ⟨L', hL'⟩ := hH.exists_isPullback hHB
  have hRH : (Divisor.toRDivisor H).IsRestriction j P (Divisor.toRDivisor L') :=
    ⟨1, fun _ => 1, fun _ => H, fun _ => L', fun _ => hH, fun _ => hHP, by simp,
      fun _ => ⟨hHB, hL'⟩, by simp⟩
  obtain ⟨E', hE'⟩ :=
    (RDivisor.existsUnique_isRestriction j P hP E (hQ.isCartierCombination E) hEP).exists
  have hE'0 : 0 ≤ E' := RDivisor.IsRestriction.nonneg hQ hP hE hE'
  have hD3 : (∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i))).coeff P = 0 := by
    have h := congrArg (fun G : RDivisor Z => G.coeff P) hD
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, hHP, hEP, hDP] at h
    simpa using h.symm
  obtain ⟨g, hg⟩ := exists_isRestriction_sum_principal j P hP r φ hD3
  have hres := (hRH.smul_add_smul hE' c 1).smul_add_smul hg 1 1
  have hDeq : (1 : ℝ) • (c • Divisor.toRDivisor H + (1 : ℝ) • E) +
      (1 : ℝ) • ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) = D := by
    rw [hD]; simp
  rw [hDeq] at hres
  have hC' := (RDivisor.existsUnique_isRestriction j P hP D (hQ.isCartierCombination D)
    hDP).unique hC hres
  refine ⟨hHB, L', hL', E', hE'0, m, r, g, ?_⟩
  rw [hC']
  simp only [one_smul]
  abel

end Aux

section Global

/-- On a smooth variety every `ℝ`-divisor is a real combination of Cartier divisors. -/
private theorem isCartierCombination_of_isSmoothVariety_aux' {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsSmoothVariety k sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] (D : RDivisor X) : Flips.IsCartierCombination D := by
  classical
  have hc := (Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1
  let e := D.support.equivFin
  refine ⟨D.support.card, fun j => D (e.symm j),
    fun j => Finsupp.single (e.symm j : Mori.PrimeDivisor X) (1 : ℤ), fun j => hc _, ?_⟩
  rw [Equiv.sum_comp e.symm (fun p : D.support => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single (p : Mori.PrimeDivisor X) (1 : ℤ))),
    Finset.sum_coe_sort D.support (fun p => D p • DivisorWithCoeffs.mapCoeffs
    (Int.cast : ℤ → ℝ) Int.cast_zero (Finsupp.single p (1 : ℤ)))]
  conv_lhs => rw [← Finsupp.sum_single D]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single, Finsupp.smul_single]

/-- A divisor whose support misses the generic point of `P` has coefficient `0` along `P`. -/
private theorem coeff_eq_zero_of_genericPoint_notMem_supp {Y : Scheme.{u}} {R : Type*} [Zero R]
    {D : DivisorWithCoeffs R Y} (P : Mori.PrimeDivisor Y) (h : P.genericPoint ∉ D.supp) :
    D.coeff P = 0 := by
  by_contra hne
  exact h (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, hne, by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl⟩)

/-- Let `ψ : X ⤏ Z` be a birational contraction from a smooth projective variety to a
quasi-projective variety and `A` an ample `ℝ`-divisor on `X`. Then there are an ample Cartier
divisor `H` on `Z` with coefficient zero along a given prime divisor `T`, a real `δ > 0` and an
effective `ℝ`-divisor `M` on `X` with coefficient zero along a given prime divisor `S`, such that
`ψ_* A ∼_ℝ δ H + ψ_* M`. -/
private theorem exists_decomposition
    {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (hXp : Mori.IsProjectiveVariety ℂ sX) (hZq : Mori.IsQuasiProjectiveVariety ℂ sZ)
    {ψ : X.RationalMap Z} (hψ : BCHM.RationalMap.IsBirationalContractionOver sX sZ ψ)
    {A : RDivisor X} (hA : IsRelativelyAmple sX A) (S : Mori.PrimeDivisor X)
    (T : Mori.PrimeDivisor Z) :
    ∃ (H : Divisor Z) (δ : ℝ) (M : RDivisor X), IsRelativelyAmpleCartier sZ H ∧
      H.coeff T = 0 ∧ 0 < δ ∧ 0 ≤ M ∧ M.coeff S = 0 ∧
      RDivisor.RLinearlyEquivalent (Mori.RationalMap.transformDivisor ψ A)
        (δ • Divisor.toRDivisor H + Mori.RationalMap.transformDivisor ψ M) := by
  classical
  haveI : IsIntegral X := hXp.toIsIntegral
  haveI : IsIntegral Z := hZq.toIsVariety.toIsIntegral
  have hX : IsNormalVariety ℂ sX := ⟨hXp.toIsVariety, inferInstance⟩
  have hZ : IsNormalVariety ℂ sZ := ⟨hZq.toIsVariety, inferInstance⟩
  obtain ⟨H, hHamp, hHξ⟩ := hZq.exists_isRelativelyAmpleCartier_notMem_supp T.genericPoint
  have hHT : H.coeff T = 0 := coeff_eq_zero_of_genericPoint_notMem_supp T hHξ
  haveI hU : MMP.Mori.IsQuasiProjectiveVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) := by
    rw [MMP.Mori.IsQuasiProjectiveVariety, isQuasiProjectiveVariety_iff]
    refine ⟨?_, isQuasiProjective_of_locallyQuasiFinite_of_isSeparated _⟩
    haveI : IsIntegral (Spec (CommRingCat.of ℂ)) := inferInstance
    haveI : IsSeparated (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    haveI : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    haveI : QuasiCompact (𝟙 (Spec (CommRingCat.of ℂ))) := inferInstance
    exact { }
  have hπs : sX ≫ 𝟙 (Spec (CommRingCat.of ℂ)) = sX := Category.comp_id _
  have hπZs : sZ ≫ 𝟙 (Spec (CommRingCat.of ℂ)) = sZ := Category.comp_id _
  obtain ⟨W, p, q, hpq, -, hLN, hN, hC, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg
      (𝟙 (Spec (CommRingCat.of ℂ))) hX hZ hψ.isGrothendieckProjective
      hψ.isGrothendieckProjective_target hπs hπZs hψ.isBirational hψ.isOver
  haveI := hLN
  haveI := hN
  haveI := hC
  have hWn := hpq.isNormalVariety
  have hW' : IsNormalVariety ℂ (q ≫ sZ) := by rw [hpq.comp_eq_comp]; exact hWn
  haveI : IsIntegral W := hWn.1.toIsIntegral
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsProper sX := hψ.isGrothendieckProjective.isProper
  have hHc : IsCartierCombination (Divisor.toRDivisor H) :=
    ⟨1, fun _ => 1, fun _ => H, fun _ => hHamp.1, by simp [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩
  obtain ⟨G, hG, -⟩ := existsUnique_isRCartierPullback q hHc
  have hqG : Mori.RationalMap.transformDivisor (X := W) q.toRationalMap G =
      Divisor.toRDivisor H :=
    MMP.Flips.transformDivisor_of_isRCartierPullback hZ hW' hpq.isBirationalMorphism_snd hG
  set H' : RDivisor X := Mori.RationalMap.transformDivisor (X := W) p.toRationalMap G with hH'
  have hψH : Mori.RationalMap.transformDivisor ψ H' = Divisor.toRDivisor H := by
    rw [← hqG, hpq.transformDivisor_snd_eq hX hZ hψ G]
  have hH'c := isCartierCombination_of_isSmoothVariety_aux' sX H'
  haveI : IsNormal (Spec (CommRingCat.of ℂ)) :=
    AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hZv : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
    ⟨{ toIsIntegral := inferInstance, toIsSeparated := inferInstance,
       toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance },
      inferInstance⟩
  obtain ⟨δ₀, hδ₀, hamp⟩ := MMP.Flips.exists_pos_isRelativelyAmple_add_sum_smul ℂ sX
    (𝟙 (Spec (CommRingCat.of ℂ))) hX hZv sX hπs hA (ι := Unit) (fun _ => H') (fun _ => hH'c)
  have h1 := hamp (fun _ => -(δ₀ / 2)) (fun _ => by
    rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  simp only [Finset.univ_unique, Finset.sum_singleton] at h1
  obtain ⟨M, hM, hMS⟩ :=
    MMP.Flips.IsRelativelyAmple.exists_mem_realLinearSystemOver_forall_not_subset_supp hX hU hπs h1
      (ι := Unit) (fun _ => ({S.genericPoint} : Set X)) (fun _ => Set.singleton_nonempty _)
  have hMS' : S.genericPoint ∉ M.supp := fun h => hMS () (Set.singleton_subset_iff.mpr h)
  have hlin := RDivisor.RLinearlyEquivalentOver.transformDivisor_of_isBirationalContractionOver
    (𝟙 (Spec (CommRingCat.of ℂ))) hX hZ hπs hπZs hψ hM.2
  obtain ⟨k, r, φ, hφ⟩ := (RDivisor.rLinearlyEquivalentOver_spec_iff sZ _ _).1 hlin
  have hlinψ : ∀ (D₁ D₂ : RDivisor X) (a b : ℝ),
      Mori.RationalMap.transformDivisor ψ (a • D₁ + b • D₂) =
        a • Mori.RationalMap.transformDivisor ψ D₁ + b • Mori.RationalMap.transformDivisor ψ D₂ := by
    intro D₁ D₂ a b
    have h := map_add (Mori.RationalMap.transformDivisorₗ ℝ ψ) (a • D₁) (b • D₂)
    rw [map_smul, map_smul] at h
    simpa using h
  have hA' : Mori.RationalMap.transformDivisor ψ (A + -(δ₀ / 2) • H') =
      Mori.RationalMap.transformDivisor ψ A - (δ₀ / 2) • Divisor.toRDivisor H := by
    have h := hlinψ A H' 1 (-(δ₀ / 2))
    rw [one_smul, one_smul, hψH] at h
    rw [h, neg_smul]
    abel
  rw [hA'] at hφ
  refine ⟨H, δ₀ / 2, M, hHamp, hHT, by positivity, hM.1,
    coeff_eq_zero_of_genericPoint_notMem_supp S hMS', k, fun i => - r i, φ, ?_⟩
  have hneg : ∑ i, (-r i) • Divisor.toRDivisor (principalDivisor (φ i)) =
      -∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) := by
    simp [neg_smul, Finset.sum_neg_distrib]
  rw [hneg, ← hφ]
  abel

/-- From `ψ_* (single S 1) = single T 1` one reads off `ψ_* S = T`. -/
private theorem transformPrimeDivisor_eq_some_of_single' {X Z : Scheme.{u}}
    {ψ : X.RationalMap Z} {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1) :
    Mori.RationalMap.transformPrimeDivisor ψ S = some T := by
  rcases h : Mori.RationalMap.transformPrimeDivisor ψ S with _ | T3
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_none h] at hT
    have := congrArg (fun F => F T) hT
    simp at this
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_some h] at hT
    have := Finsupp.single_left_injective (one_ne_zero (α := ℝ)) hT
    rw [this]

/-- A Cartier divisor with ample divisorial sheaf is ample over `Spec k`. -/
private theorem isRelativelyAmpleCartier_of_isAmple'' {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (sY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType sY] [QuasiCompact sY] {L : Divisor Y} (hL : L.IsCartier)
    (hA : L.IsAmple hL) : Flips.IsRelativelyAmpleCartier sY L := by
  have := hL.isInvertibleModule_divisorialSheaf
  have h := (Stacks.AmpleRelativeFiniteType.tfae_six sY L.divisorialSheaf).out 1 2
  exact ⟨hL, (h.1 hA).2⟩

end Global

/-- **The ample part restricts to a big divisor.** Let `D` be a plt datum for `(X, S, B, A₀)` on a
smooth projective complex variety `X` of dimension `n + 1` with canonical divisor `K`. If `B'` is
supported on the components of `B`, `‖B' - B‖ < D.α t`, `ψ : X ⤏ Z` is a log terminal model of
`K + S + D.A + B' + t D.H`, and `ψ_* S = T` is a prime divisor of `Z`, normal with its reduced
structure, then every restriction `C` of `ψ_* D.A` to `T` is big. -/
@[mmp "lem_bnv_plt_restriction_big"]
public theorem isBigOver_of_isRestriction_transformDivisor_A {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ)
    {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    [IsNormal T.idealSheaf.subscheme] {C : RDivisor T.idealSheaf.subscheme}
    (hC : haveI := LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
      RDivisor.IsRestriction T.idealSheaf.subschemeι T
        (Mori.RationalMap.transformDivisor ψ D.A.toRDivisor) C) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
    haveI := T.integral
    RDivisor.IsBigOver (T.idealSheaf.subschemeι ≫ sZ) C := by
  classical
  haveI hlnT : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
  haveI hintT : IsIntegral T.idealSheaf.subscheme := T.integral
  have hC0 : RDivisor.IsRestriction T.idealSheaf.subschemeι T
      (Mori.RationalMap.transformDivisor ψ D.A.toRDivisor) C := hC
  show RDivisor.IsBigOver (T.idealSheaf.subschemeι ≫ sZ) C
  have hZq := hψ.isQuasiProjectiveVariety_target
  haveI : IsIntegral Z := hZq.toIsVariety.toIsIntegral
  haveI : QuasiCompact sZ := hZq.toIsVariety.toQuasiCompact
  haveI : LocallyOfFiniteType sZ := hZq.toIsVariety.toLocallyOfFiniteType
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI hcT : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  have hψb : BCHM.RationalMap.IsBirationalContractionOver sX sZ ψ :=
    hψ.isNegative.isBirationalContractionOver
  have hQ := hψ.isQFactorial_target
  have hTS := transformPrimeDivisor_eq_some_of_single' hT
  obtain ⟨H, δ, M, hHamp, hHT, hδ, hM0, hMS, hlin⟩ :=
    exists_decomposition D.isProjectiveVariety hZq hψb D.isRelativelyAmple_A S T
  obtain ⟨m, r, φ, hφ⟩ := hlin
  have hD : Mori.RationalMap.transformDivisor ψ D.A.toRDivisor =
      δ • Divisor.toRDivisor H + Mori.RationalMap.transformDivisor ψ M +
        ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) := by
    rw [← hφ]; abel
  have hDP : (Mori.RationalMap.transformDivisor ψ D.A.toRDivisor).coeff T = 0 := by
    obtain ⟨m, r, L, L', -, hL0, hD, -, -⟩ := hC0
    rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hL0 i]
    simp
  have hXn : Mori.IsVariety ℂ sX := D.isProjectiveVariety.toIsVariety
  have hZn : IsNormalVariety ℂ sZ := ⟨hZq.toIsVariety, inferInstance⟩
  have hEP : (Mori.RationalMap.transformDivisor ψ M).coeff T = 0 := by
    rw [BCHM.RationalMap.IsBirationalContractionOver.coeff_transformDivisor hXn hZn hψb hTS M]
    exact hMS
  obtain ⟨hB, L', hL', E', hE', hrle⟩ := exists_rLinearlyEquivalent_of_isRestriction
    T.idealSheaf.subschemeι hQ T T.idealSheaf.range_subschemeι hHamp.1 hHT δ
    (Mori.RationalMap.transformDivisor_nonneg ψ hM0) hEP r φ hD hDP hC0
  obtain ⟨hHc, hHa⟩ := hHamp
  have hL'c : L'.IsCartier := hL'.isCartier hHc
  haveI := hHc.isInvertibleModule_divisorialSheaf
  haveI := hL'c.isInvertibleModule_divisorialSheaf
  have hHZ : Stacks.Ample.IsAmple Z H.divisorialSheaf :=
    Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hHa ⊤ (isAffineOpen_top _))
  have hLT : Stacks.Ample.IsAmple T.idealSheaf.subscheme L'.divisorialSheaf := by
    haveI : Stacks.Ample.IsInvertibleModule T.idealSheaf.subscheme
        ((Scheme.Modules.pullback T.idealSheaf.subschemeι).obj H.divisorialSheaf) :=
      Stacks.ProjectiveBundleQuotients.isInvertible_pullback_obj _ _
    refine (Stacks.RelativeVeryAmple.isAmple_congr _ _
      (hL'.divisorialSheafIso (hBc := hHc))).2 ?_
    exact (Stacks.AmpleBridge.isAmple_iff_isAmple _ _).2
      (Scheme.Modules.isAmple_pullback_of_isClosedImmersion _ _
        ((Stacks.AmpleBridge.isAmple_iff_isAmple _ _).1 hHZ))
  have hLrel : Flips.IsRelativelyAmpleCartier (T.idealSheaf.subschemeι ≫ sZ) L' :=
    isRelativelyAmpleCartier_of_isAmple'' _ hL'c hLT
  have hAmp : IsRelativelyAmple (T.idealSheaf.subschemeι ≫ sZ) (δ • Divisor.toRDivisor L') :=
    ⟨1, fun _ => δ, fun _ => L', le_rfl, fun _ => hδ, fun _ => hLrel, by simp⟩
  haveI : Nonempty T.idealSheaf.subscheme := inferInstance
  haveI : IsDominant (T.idealSheaf.subschemeι ≫ sZ) := by
    refine ⟨?_⟩
    have : Function.Surjective (T.idealSheaf.subschemeι ≫ sZ) := by
      intro x
      obtain ⟨t⟩ := ‹Nonempty T.idealSheaf.subscheme›
      exact ⟨t, Subsingleton.elim _ _⟩
    exact this.denseRange
  have hπ : IsGrothendieckProjective (T.idealSheaf.subschemeι ≫ sZ) :=
    IsProjective.comp (Stacks.FiniteMorphismProjective.isProjective_of_isFinite _)
      hψb.isGrothendieckProjective_target
  have hU : AlgebraicGeometry.IsVariety ℂ (𝟙 (Spec (CommRingCat.of ℂ))) :=
    { toIsIntegral := inferInstance, toIsSeparated := inferInstance,
      toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance }
  exact RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hU (T.idealSheaf.subschemeι ≫ sZ) hπ
    hAmp (B := E') hE'
    ((RDivisor.rLinearlyEquivalentOver_spec_iff (T.idealSheaf.subschemeι ≫ sZ) _ _).2 hrle)

end MMP.BCHM.NonvanishingPltDatum
