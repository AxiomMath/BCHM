module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.SupNorm
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.Program
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.DltBoundaryPrescribedComponents
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.MixedDltBoundary
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.GeneralAmpleSpanning
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LcBoundaryLowering
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LcModelNoExtractedDivisor

/-!
# Dlt boundaries numerically equivalent to the log canonical boundaries of `𝓛_{S+A₁}(V)`

Let `U` be a normal projective variety, `π : X ⟶ U` a projective morphism from a `ℚ`-factorial
normal variety `X`, `V` a finite dimensional affine subspace of the `ℝ`-divisors on `X`, `S` a sum
of finitely many distinct prime divisors of `X` and `T` a component of `S`, `(X, Δ_T)` a plt pair
with `⌊Δ_T⌋ = T`, and `A₁ ≥ 0` a `π`-ample `ℚ`-Cartier `ℚ`-divisor. Then every boundary `Δ'` of
`𝓛_{S+A₁}(V)` can be replaced, Lipschitz-continuously in `Δ'`, by a dlt boundary `Θ(Δ') ≡_U Δ'`
with `⌊Θ(Δ')⌋ = T`, whose part `Θ(Δ') - T` has a fixed finite support `Σ`, has coefficients bounded
below by a fixed `β₀ > 0` there, and dominates a fixed effective `π`-ample `ℚ`-divisor `A^♭`;
moreover the classes of the elements of `Σ` span `N¹(X/U)`.

The map is `Θ(S + A₁ + B') = (1 - ε)(S + B') + ε Δ_♮ + (1 - ε) A₀ + ∑_j s_j(Δ') A_j^♯`, where `Δ_♮`
is a dlt boundary with round-down `T` containing every relevant prime divisor, and `A₀, A_j^♯` are
general ample divisors whose classes span `N¹(X/U)`, with `A₀ + δ ∑_j A_j^♯` `ℚ`-linearly
equivalent to `A₁` over `U`.

## Main results

* `BCHM.exists_isDivisoriallyLogTerminal_isWeilNumericallyEquivalentOver`: the existence of `Σ`,
  `A^♭`, `β₀`, `C` and `Θ`.

## Implementation notes

The varieties are `k`-schemes in `Scheme.{0}` over an algebraically closed field `k` of
characteristic zero, with structure morphisms `s_X`, `s_U`, and `π` is a morphism over `k`,
`π ≫ s_U = s_X`; [BCHM] works over `ℂ`. The divisor `S` is `∑_{P ∈ S} P` for a finite set `S` of
prime divisors, and the prime divisor `T` is the divisor `Finsupp.single T 1`. [BCHM] assumes `A₁`
to be `ℚ`-Cartier; on the `ℚ`-factorial variety `X` every `ℚ`-divisor is `ℚ`-Cartier, so this is
not assumed.

The set `𝓛_{S+A₁}(V)` is `BCHM.logCanonicalBoundaries`, which refers to a canonical divisor `K` of
`X` of dimension `n`; these are arbitrary parameters (if `K` is not a canonical divisor of
dimension `n` the set is empty). The map `Θ` is a function on all `ℝ`-divisors, only its values on
`𝓛_{S+A₁}(V)` being constrained.

The support `Supp(Θ(Δ') - T) = ⋃_{P ∈ Σ} P` is recorded as the equality of the finite set of prime
divisors with nonzero coefficient in `Θ(Δ') - T` with `Σ`, as in `BCHM.IsPltDatum`. A real linear
combination of elements of `Σ` is an `ℝ`-divisor whose support is contained in `Σ`. The norm is the
sup norm `Mori.DivisorWithCoeffs.supNorm`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (proof of Theorem B from Theorem A)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Numerical

variable {k : Type} [Field k] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

private theorem exists_isRIntersectionNumber_aux {D : RDivisor X} (hD : IsCartierCombination D)
    (C : ProperCurve sX) : ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
      IsRIntersectionNumber k sX D r L C x :=
  MMP.Flips.exists_isRIntersectionNumber (k := k) hD C

private theorem isRIntersectionNumber_zero_aux (C : ProperCurve sX) :
    IsRIntersectionNumber k sX 0 (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Divisor X) C 0 :=
  ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩

private theorem isCartierCombination_add_smul_aux {D N : RDivisor X} (hD : IsCartierCombination D)
    (hN : IsCartierCombination N) (c : ℝ) : IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

private theorem eq_zero_of_isNumericallyTrivialOver_aux {f : X ⟶ Y} {N : RDivisor X}
    (hN : IsNumericallyTrivialOver k sX f N) {C : ProperCurve sX} (hC : C.IsContractedBy f)
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} {x : ℝ}
    (hx : IsRIntersectionNumber k sX N r L C x) : x = 0 :=
  hN.2.2 C hC m r L x 0 Fin.elim0 Fin.elim0 0 hx (isRIntersectionNumber_zero_aux C)

private theorem isNumericallyTrivialOver_add_smul_aux {f : X ⟶ Y} {T N : RDivisor X}
    (hT : IsNumericallyTrivialOver k sX f T) (hN : IsNumericallyTrivialOver k sX f N) (c : ℝ) :
    IsNumericallyTrivialOver k sX f (T + c • N) := by
  refine ⟨isCartierCombination_add_smul_aux hT.1 hN.1 c, ⟨0, Fin.elim0, Fin.elim0,
    fun j => j.elim0, by simp⟩, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => ?_⟩
  obtain ⟨_, rT, LT, xT, hxT⟩ := exists_isRIntersectionNumber_aux hT.1 C
  obtain ⟨_, rN, LN, xN, hxN⟩ := exists_isRIntersectionNumber_aux hN.1 C
  have hsum := (IsRIntersectionNumber.eq_and_linear k sX C).2 T N rT LT rN LN xT xN 1 c hxT hxN
  rw [one_smul] at hsum
  rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₁ L₁ _ _ x₁ _ h₁ hsum,
    (IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₂ L₂ _ _ x₂ _ h₂
      (isRIntersectionNumber_zero_aux C), eq_zero_of_isNumericallyTrivialOver_aux hT hC hxT,
    eq_zero_of_isNumericallyTrivialOver_aux hN hC hxN]
  ring

private theorem isNumericallyTrivialOver_smul_aux {f : X ⟶ Y} {N : RDivisor X}
    (hN : IsNumericallyTrivialOver k sX f N) (a : ℝ) :
    IsNumericallyTrivialOver k sX f (a • N) := by
  have := isNumericallyTrivialOver_add_smul_aux hN hN (a - 1)
  convert this using 1
  module

private theorem isNumericallyTrivialOver_zero_aux (f : X ⟶ Y) :
    IsNumericallyTrivialOver k sX f (0 : RDivisor X) :=
  ⟨⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩, ⟨0, Fin.elim0, Fin.elim0,
    fun j => j.elim0, by simp⟩, fun C _ m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h₁ h₂ => by
    rw [(IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₁ L₁ _ _ x₁ _ h₁
        (isRIntersectionNumber_zero_aux C),
      (IsRIntersectionNumber.eq_and_linear k sX C).1 _ r₂ L₂ _ _ x₂ _ h₂
        (isRIntersectionNumber_zero_aux C)]⟩

private theorem isNumericallyTrivialOver_sum_smul_aux {f : X ⟶ Y} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (N : ι → RDivisor X)
    (h : ∀ i ∈ s, IsNumericallyTrivialOver k sX f (N i)) :
    IsNumericallyTrivialOver k sX f (∑ i ∈ s, c i • N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isNumericallyTrivialOver_zero_aux f
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have := isNumericallyTrivialOver_add_smul_aux
      (isNumericallyTrivialOver_smul_aux (h a (Finset.mem_insert_self a s)) (c a))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) 1
    simpa using this

end Numerical

section Triple

open MMP.Resolution MMP.Intersection TopologicalSpace

/-- The birational transform of a divisor commutes with regarding it as an `ℝ`-divisor. -/
private theorem transformDivisor_toRDivisor_apply_aux {Y₀ Y : Scheme.{0}}
    (φ : Y₀.RationalMap Y) (D : Divisor Y₀) (P : Mori.PrimeDivisor Y) :
    (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D)) P =
      ((Mori.RationalMap.transformDivisor φ D P : ℤ) : ℝ) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp only [map_add, Finsupp.add_apply, h, h', Int.cast_add]
  | single Q r =>
    have e : Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := by
      simp [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom,
        DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single]
    rw [e]
    cases hQ : Mori.RationalMap.transformPrimeDivisor φ Q with
    | none =>
      rw [Mori.RationalMap.transformDivisor_single_of_eq_none hQ,
        Mori.RationalMap.transformDivisor_single_of_eq_none hQ]
      simp
    | some E =>
      rw [Mori.RationalMap.transformDivisor_single_of_eq_some hQ,
        Mori.RationalMap.transformDivisor_single_of_eq_some hQ]
      by_cases h : E = P
      · subst h; simp
      · simp [Finsupp.single_apply, h]

/-- A resolution which is snc along `Ex(f) ∪ f⁻¹(⋃_{Γ ∈ S} Γ)` is a log resolution of every
boundary `D` supported on the components `S`. -/
private theorem isLogResolution_of_isSNCClosedSubset_rdivisor_aux {k : Type} [Field k]
    [PerfectField k] {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [LocallyOfFiniteType sX] {n : ℕ} (hn : topologicalKrullDim X = n) {D : RDivisor X}
    (S : Finset (MMP.Mori.PrimeDivisor X)) (hDS : D.support ⊆ S)
    (hlv : MMP.Flips.IsLogVariety k sX D) {Y : Scheme.{0}} {f : Y ⟶ X}
    (hres : IsResolutionOfVariety sX f)
    (hsnc : IsSNCClosedSubset (f ≫ sX) ((Mori.exceptionalSet f : Set Y) ∪
      f ⁻¹' (S.sup fun E => (E.idealSheaf.support : Set X)))) :
    MMP.Flips.IsLogResolution sX D f := by
  classical
  have hf : IsBirationalMorphism f := hres.isBirationalMorphism
  have : IsSeparated sX := hres.isVariety.toIsSeparated
  have := AlgebraicGeometry.isSeparated_terminal_from_of_hom sX
  have := hres.isVariety_source
  have : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (k := k) (f := f ≫ sX)
  have := AlgebraicGeometry.isSeparated_terminal_from_of_hom (f ≫ sX)
  set T := MMP.Flips.birationalInverseTransform f hf D
  have hsub : ∀ P, T.coeff P ≠ 0 ∨ MMP.Flips.IsExceptionalPrimeDivisor sX f P →
      (P.support : Set Y) ⊆ (Mori.exceptionalSet f : Set Y) ∪
        f ⁻¹' (S.sup fun E => (E.idealSheaf.support : Set X)) := by
    rintro P (hP | ⟨hY, hf', hp, hEx⟩)
    · obtain ⟨Γ, hΓ, hPΓ⟩ :=
        MMP.Flips.exists_support_subset_preimage_of_coeff_birationalInverseTransform_ne_zero
          f hf hP
      exact hPΓ.trans fun y hy => Or.inr <|
        (Finset.le_sup (f := fun E : MMP.Mori.PrimeDivisor X => (E.idealSheaf.support : Set X))
          (hDS hΓ)) hy
    · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      refine closure_minimal (Set.singleton_subset_iff.mpr (Or.inl ?_)) hsnc.1
      rw [SetLike.mem_coe, mem_exceptionalSet]
      exact fun hV => not_isExceptional_of_mem_biregularLocus hn
        (MMP.Flips.ProperDivisorOver.mk ⟨Y, f, hY, hf', P⟩ hp) hV hEx
  have hSfin : {P | T.coeff P ≠ 0 ∨ MMP.Flips.IsExceptionalPrimeDivisor sX f P}.Finite :=
    (finite_setOf_support_subset hsnc).subset hsub
  have : Smooth (f ≫ sX) := MMP.Threefold.Resolution.smooth_of_isSmoothScheme hres.isSmoothScheme
  have hGsnc := isSNC_reducedDivisorOf_of_mem_componentsOf
    (exists_isRegularSystemOfParameters_of_smooth (f ≫ sX)) hsnc hSfin.toFinset
    fun P hP => support_mem_componentsOf hsnc P (hsub P (hSfin.mem_toFinset.mp hP))
  refine ⟨hlv, hres.isVariety_source, hres.isSmoothScheme, hres.isProjective.isProper, hf,
    reducedDivisorOf hSfin.toFinset, fun P => ?_, fun P => ?_, fun P => ?_, hGsnc.1,
    fun p _ => hGsnc.2 p⟩
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs with h
    · exact iff_of_true rfl (hSfin.mem_toFinset.mp h)
    · exact iff_of_false (by decide) (h ∘ hSfin.mem_toFinset.mpr)
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp

/-- If the reduced divisor on the components of the restriction `Δ|_U` is snc, the preimage of
`Supp Δ` in `U` is an snc closed subset of `U`. -/
private theorem isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf_aux {k : Type} [Field k]
    {X : Scheme.{0}} (sX : X ⟶ Spec (.of k)) (U : X.Opens) (Δ : RDivisor X)
    (h : (reducedDivisorOf (Δ.restrictOpen U).support).IsSNC (U.ι ≫ sX)) :
    IsSNCClosedSubset (U.ι ≫ sX)
      (U.ι ⁻¹' (Δ.support.sup fun E => (E.idealSheaf.support : Set X))) := by
  classical
  have hS := MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isSNCClosedSubset_of_isSNC _ h
  rw [MMP.Intersection.support_reducedDivisorOf] at hS
  convert hS using 1
  ext x
  simp only [Set.mem_preimage, Finset.sup_set_eq_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨E, hE, hxE⟩
    obtain ⟨F, rfl⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι E x hxE
    refine ⟨F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mp hxE⟩
    rwa [Finsupp.mem_support_iff] at hE ⊢
  · rintro ⟨F, hF, hxF⟩
    refine ⟨OpenWeilRestriction.primeDivisorMap U.ι F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mpr hxF⟩
    rwa [Finsupp.mem_support_iff] at hF ⊢

/-- **Triples with an isomorphism over the log smooth locus.** For a reduced divisor `G` on a
normal variety `X` over a field of characteristic zero there is a triple `(f, Σ, G)` such that `f`
is an isomorphism over every open set on which `(V, G|_V)` is log smooth. -/
private theorem exists_triple_aux {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {n : ℕ} (hn : topologicalKrullDim X = n)
    (hX : IsNormalVariety k sX) {G : Divisor X} (hG : MMP.Intersection.IsReducedEffective G) :
    ∃ t : LogResolutionTriple sX, t.G = G ∧ ∀ V : X.Opens,
      IsLogSmooth (V.ι ≫ sX) (DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor t.G)) →
        IsIso (t.f ∣_ V) := by
  classical
  have hbd : IsBoundary (Divisor.toRDivisor G) := fun P => by
    rcases hG P with h | h <;> simp [Divisor.coeff_toRDivisor, h]
  obtain ⟨Y, f, hres, -, hsnc, hiso⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hX
      (Divisor.toRDivisor G).support
  have hres' := isLogResolution_of_isSNCClosedSubset_rdivisor_aux hn
    (D := Divisor.toRDivisor G) (Divisor.toRDivisor G).support subset_rfl ⟨hX, hbd⟩ hres hsnc
  obtain ⟨-, -, -, -, hf, G', h01, hiff, hsnc'⟩ := id hres'
  let t : LogResolutionTriple sX :=
    { Y := Y, f := f, sigma := G', G := G, isReducedEffective_G := hG,
      isLogResolution := hres', isSNCDivisor_sigma := hsnc',
      coeff_sigma_eq_one_of_isExceptional := fun P hP => by
        rcases h01 P with h | h
        · exact absurd ((hiff P).2 (Or.inr hP)) (by rw [h]; norm_num)
        · exact h
      coeff_sigma_eq_one_of_birationalInverseTransform := fun hf' P hP => by
        have hP' : (birationalInverseTransform f hf' (Divisor.toRDivisor G)).coeff P ≠ 0 := by
          change (Mori.RationalMap.transformDivisor _ (Divisor.toRDivisor G)) P ≠ 0
          rw [transformDivisor_toRDivisor_apply_aux]
          exact_mod_cast hP
        rcases h01 P with h | h
        · exact absurd ((hiff P).2 (Or.inl hP')) (by rw [h]; norm_num)
        · exact h }
  refine ⟨t, rfl, fun V hV => ?_⟩
  have hsmU := hV.isSmoothScheme
  have hvarU : AlgebraicGeometry.IsVariety k (V.ι ≫ sX) := hV.isLogPair.isNormalVariety.1
  haveI : CompactSpace V := hvarU.toQuasiCompact.compactSpace_of_compactSpace
  have hsncU := MMP.Flips.IsSNCDivisor.isSNC hvarU hsmU hV.isSNCDivisor
  exact hiso V hsmU
    (isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf_aux sX V _ hsncU)

end Triple

section Family

/-- The coefficients of the `H_i` along any prime divisor add up to at most `1`. -/
private theorem sum_coeff_le_one_aux {k : Type} [Field k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [IsNormal X] (T : LogResolutionTriple sX)
    [IsLocallyNoetherian T.Y] [IsNormal T.Y] {ι : Type*} [Fintype ι] {H : ι → Divisor X}
    (hHc : ∀ i, (H i).IsCartier) {H' : ι → Divisor T.Y}
    (hpb : ∀ i, ∃ hB, (H i).IsPullback T.f hB (H' i))
    (hsnc : IsSNCDivisor (T.f ≫ sX) ((∑ i, H' i) + T.sigma)) (P : MMP.Mori.PrimeDivisor X) :
    ∑ i, (H i).coeff P ≤ 1 := by
  have hXv : IsNormalVariety k sX := T.isLogResolution.1.isNormalVariety
  have hYv : IsNormalVariety k (T.f ≫ sX) := ⟨T.isLogResolution.2.1, inferInstance⟩
  haveI : IsProper T.f := T.isLogResolution.2.2.2.1
  obtain ⟨hf, -⟩ := T.isLogResolution.2.2.2.2
  obtain ⟨E, heq, hiso, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{0, 0} hXv hYv hf P
  haveI := hiso
  have hcoeff : ∀ i, (H' i).coeff E = (H i).coeff P := fun i =>
    MMP.Positivity.coeff_eq_of_isPullback E P heq (hHc i) (hpb i).choose_spec
  have hred := hsnc.1 E
  have hσ := T.isSNCDivisor_sigma.1 E
  rw [DivisorWithCoeffs.coeff_add] at hred
  have hsum : ((∑ i, H' i)).coeff E = ∑ i, (H i).coeff P := by
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply] at hcoeff ⊢
    exact Finset.sum_congr rfl fun i _ => hcoeff i
  rw [hsum] at hred
  omega

/-- The basic properties of a general family of ample `ℚ`-divisors with respect to one triple:
`A_i = (1 / n_i) H_i` with `n_i ≥ 2` and `H_i` effective relatively ample Cartier divisors without
common components, reduced, and without components in `G`. -/
private theorem isGeneralAmpleFamily_facts {k : Type} [Field k] {X U : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {π : X ⟶ U} {τ : LogResolutionTriple sX} {ι : Type*} [Fintype ι] {A : ι → QDivisor X}
    (hA : IsGeneralAmpleFamily sX π (fun _ : Unit => τ) A) :
    ∃ (n : ι → ℕ) (H : ι → Divisor X), (∀ i, 2 ≤ n i) ∧
      (∀ i, IsRelativelyAmpleCartier π (H i)) ∧
      (∀ i, A i = ((n i : ℚ)⁻¹) • Divisor.toQDivisor (H i)) ∧
      (∀ i P, 0 ≤ (H i).coeff P) ∧ (∀ P, ∑ i, (H i).coeff P ≤ 1) ∧
      (∀ i P, (H i).coeff P ≠ 0 → τ.G.coeff P = 0) := by
  obtain ⟨n, H, hn, hHeff, hHample, hAeq, hj⟩ := hA
  obtain ⟨hHG, H', hpb, -, hsnc⟩ := hj ()
  haveI : IsLocallyNoetherian τ.Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
      τ.isLogResolution.2.2.1).1
  haveI : IsNormal τ.Y :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
      τ.isLogResolution.2.2.1).2
  have hHc : ∀ i, (H i).IsCartier := fun i => (hHample i).choose
  exact ⟨n, H, hn, hHample, hAeq, fun i P => hHeff i P,
    sum_coeff_le_one_aux τ hHc hpb hsnc, hHG⟩

end Family

section CoeffAnalysis

/-- Coefficientwise analysis of `(1 - ε) (D - T) + ε (Δ - T) + ∑ sᵢ Hᵢ / nᵢ`: the `Hᵢ` are reduced
without common components and outside the support of `Δ`, `D` is supported in the support of `Δ`
and `T` has coefficient `1` in both `D` and `Δ`. -/
private theorem coeff_analysis_aux {Q : Type*} [DecidableEq Q] (T : Q) {m : ℕ}
    (n : Fin m → ℕ) (hn : ∀ i, 2 ≤ n i) (h : Fin m → Q → ℤ) (h0 : ∀ i q, 0 ≤ h i q)
    (h1 : ∀ q, ∑ i, h i q ≤ 1) (Δn D : Q → ℝ) (hΔ0 : ∀ q, 0 ≤ Δn q) (hΔT : Δn T = 1)
    (hD0 : ∀ q, 0 ≤ D q) (hDT : D T = 1) (hDΔ : ∀ q, D q ≠ 0 → Δn q ≠ 0)
    (hhΔ : ∀ i q, h i q ≠ 0 → Δn q = 0) {d : ℝ} (hd : 0 < d)
    (hdΔ : ∀ q, Δn q ≠ 0 → d ≤ Δn q)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) {γ : ℝ} (hγ : 0 < γ) (s : Fin m → ℝ)
    (hs0 : ∀ i, γ ≤ s i) (M : ℝ) (hM : ∀ i, (n i : ℝ) ≤ M) (hMpos : 0 < M) :
    (∀ q, 0 ≤ (1 - ε) * (D q - if q = T then 1 else 0) + ε * (Δn q - if q = T then 1 else 0)) ∧
    (∀ q, ((Δn q ≠ 0 ∧ q ≠ T) ∨ ∃ i, h i q ≠ 0) →
      min (ε * d) (γ / M) ≤
        (1 - ε) * (D q - if q = T then 1 else 0) + ε * (Δn q - if q = T then 1 else 0) +
          ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ))) ∧
    (∀ q, ¬ ((Δn q ≠ 0 ∧ q ≠ T) ∨ ∃ i, h i q ≠ 0) →
      (1 - ε) * (D q - if q = T then 1 else 0) + ε * (Δn q - if q = T then 1 else 0) +
          ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) = 0) ∧
    (∀ i q, h i q ≠ 0 → min (ε * d) (γ / M) ≤ s i * ((n i : ℝ)⁻¹ * (h i q : ℝ))) ∧
    (∀ q, 0 ≤ ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ))) := by
  classical
  have hγs : ∀ i, 0 ≤ s i := fun i => (hγ.le).trans (hs0 i)
  have hnpos : ∀ i, (0 : ℝ) < n i := fun i => by
    have := hn i
    exact_mod_cast (by omega : 0 < n i)
  have hterm0 : ∀ i q, 0 ≤ s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) := fun i q =>
    mul_nonneg (hγs i) (mul_nonneg (inv_nonneg.mpr (hnpos i).le) (by exact_mod_cast h0 i q))
  have hsum0 : ∀ q, 0 ≤ ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) := fun q =>
    Finset.sum_nonneg fun i _ => hterm0 i q
  have ht1 : ∀ q, 0 ≤ D q - if q = T then 1 else 0 := fun q => by
    by_cases hq : q = T
    · subst hq; simp [hDT]
    · simp [hq, hD0 q]
  have ht2 : ∀ q, 0 ≤ Δn q - if q = T then 1 else 0 := fun q => by
    by_cases hq : q = T
    · subst hq; simp [hΔT]
    · simp [hq, hΔ0 q]
  have hε1' : 0 ≤ 1 - ε := by linarith
  have hone : ∀ i q, h i q ≠ 0 → h i q = 1 ∧ ∀ j, j ≠ i → h j q = 0 := by
    intro i q hi
    have hi1 : 1 ≤ h i q := by have := h0 i q; omega
    have hle : h i q + ∑ j ∈ Finset.univ.erase i, h j q ≤ 1 := by
      have e := Finset.add_sum_erase Finset.univ (fun j => h j q) (Finset.mem_univ i)
      have := h1 q
      omega
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, h j q := Finset.sum_nonneg fun j _ => h0 j q
    have hi_eq : h i q = 1 := by omega
    refine ⟨hi_eq, fun j hj => ?_⟩
    have hjle : h j q ≤ ∑ j ∈ Finset.univ.erase i, h j q :=
      Finset.single_le_sum (f := fun j => h j q) (fun j _ => h0 j q)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    have := h0 j q
    omega
  have hbeta_h : ∀ i q, h i q ≠ 0 → min (ε * d) (γ / M) ≤ s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) := by
    intro i q hi
    obtain ⟨hi1, -⟩ := hone i q hi
    rw [hi1]
    have h1 : γ / M ≤ s i * (n i : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul (hs0 i) (inv_anti₀ (hnpos i) (hM i)) (inv_nonneg.mpr hMpos.le) (hγs i)
    calc min (ε * d) (γ / M) ≤ γ / M := min_le_right _ _
      _ ≤ s i * (n i : ℝ)⁻¹ := h1
      _ = s i * ((n i : ℝ)⁻¹ * ((1 : ℤ) : ℝ)) := by simp
  refine ⟨fun q => ?_, fun q hq => ?_, fun q hq => ?_, hbeta_h, hsum0⟩
  · have := ht1 q
    have := ht2 q
    positivity
  · rcases hq with ⟨hΔq, hqT⟩ | ⟨i, hi⟩
    · have hz : ∀ i, h i q = 0 := fun i => by
        by_contra hne
        exact hΔq (hhΔ i q hne)
      have hD : D q ≥ 0 := hD0 q
      have : ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [hz i]
      rw [this, add_zero]
      have h2 : d ≤ Δn q := hdΔ q hΔq
      simp only [hqT, if_false, sub_zero]
      calc min (ε * d) (γ / M) ≤ ε * d := min_le_left _ _
        _ ≤ ε * Δn q := mul_le_mul_of_nonneg_left h2 hε0.le
        _ ≤ (1 - ε) * D q + ε * Δn q := by nlinarith [mul_nonneg hε1' hD]
    · have := hbeta_h i q hi
      have h3 := ht1 q
      have h4 := ht2 q
      have h5 : s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) ≤ ∑ j, s j * ((n j : ℝ)⁻¹ * (h j q : ℝ)) :=
        Finset.single_le_sum (f := fun j => s j * ((n j : ℝ)⁻¹ * (h j q : ℝ)))
          (fun j _ => hterm0 j q) (Finset.mem_univ i)
      have h6 : 0 ≤ (1 - ε) * (D q - if q = T then 1 else 0) := mul_nonneg hε1' h3
      have h7 : 0 ≤ ε * (Δn q - if q = T then 1 else 0) := mul_nonneg hε0.le h4
      linarith
  · push Not at hq
    obtain ⟨hq1, hq2⟩ := hq
    have hz : ∀ i, h i q = 0 := hq2
    have : ∑ i, s i * ((n i : ℝ)⁻¹ * (h i q : ℝ)) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [hz i]
    rw [this, add_zero]
    by_cases hqT : q = T
    · subst hqT
      simp [hDT, hΔT]
    · have hΔq : Δn q = 0 := by
        by_contra hne
        exact hqT (hq1 hne)
      have hDq : D q = 0 := by
        by_contra hne
        exact hDΔ q hne hΔq
      simp [hqT, hΔq, hDq]

end CoeffAnalysis

section LipschitzCore

/-- The coefficientwise Lipschitz estimate. -/
private theorem lipschitz_core_aux {Q : Type*} {m : ℕ} (a : Fin m → Q → ℝ)
    (ha0 : ∀ j q, 0 ≤ a j q) (ha1 : ∀ q, ∑ j, a j q ≤ 1 / 2) (x : Q → ℝ) (c : ℝ)
    (hx : ∀ q, |x q| ≤ c) (hc : 0 ≤ c) (Ps : Finset Q) (t : Q → Fin m → ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (q : Q) :
    |(1 - ε) * x q + ε * ∑ j, (∑ P ∈ Ps, x P * t P j) * a j q| ≤
      (1 + ∑ P ∈ Ps, ∑ j, |t P j|) * c := by
  set Tm : ℝ := ∑ P ∈ Ps, ∑ j, |t P j| with hTm
  have hTm0 : 0 ≤ Tm := Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hτ : ∀ j, |∑ P ∈ Ps, x P * t P j| ≤ c * Tm := by
    intro j
    calc |∑ P ∈ Ps, x P * t P j| ≤ ∑ P ∈ Ps, |x P * t P j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ P ∈ Ps, c * ∑ j', |t P j'| := by
        refine Finset.sum_le_sum fun P _ => ?_
        rw [abs_mul]
        have : |t P j| ≤ ∑ j', |t P j'| :=
          Finset.single_le_sum (f := fun j' => |t P j'|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)
        exact mul_le_mul (hx P) this (abs_nonneg _) hc
      _ = c * Tm := by rw [hTm, Finset.mul_sum]
  have h2 : |∑ j, (∑ P ∈ Ps, x P * t P j) * a j q| ≤ c * Tm * (1 / 2) := by
    calc |∑ j, (∑ P ∈ Ps, x P * t P j) * a j q|
        ≤ ∑ j, |(∑ P ∈ Ps, x P * t P j) * a j q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, c * Tm * a j q := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (ha0 j q)]
        exact mul_le_mul_of_nonneg_right (hτ j) (ha0 j q)
      _ = c * Tm * ∑ j, a j q := (Finset.mul_sum _ _ _).symm
      _ ≤ c * Tm * (1 / 2) := mul_le_mul_of_nonneg_left (ha1 q) (mul_nonneg hc hTm0)
  have h3 : |(1 - ε) * x q| ≤ (1 - ε) * c := by
    rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε)]
    exact mul_le_mul_of_nonneg_left (hx q) (by linarith)
  have h4 : |ε * ∑ j, (∑ P ∈ Ps, x P * t P j) * a j q| ≤ ε * (c * Tm * (1 / 2)) := by
    rw [abs_mul, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left h2 hε0.le
  calc |(1 - ε) * x q + ε * ∑ j, (∑ P ∈ Ps, x P * t P j) * a j q|
      ≤ |(1 - ε) * x q| + |ε * ∑ j, (∑ P ∈ Ps, x P * t P j) * a j q| := abs_add_le _ _
    _ ≤ (1 - ε) * c + ε * (c * Tm * (1 / 2)) := add_le_add h3 h4
    _ ≤ (1 + Tm) * c := by nlinarith [mul_nonneg hc hTm0]

end LipschitzCore

section ModuleIdentities

private theorem sub_identity_aux {M : Type*} [AddCommGroup M] [Module ℝ M] {r : ℕ} (ε δ : ℝ)
    (Δ' A₁ Δn a0 : M) (a : Fin r → M) (τ : Fin r → ℝ) :
    ((1 - ε) • (Δ' - A₁) + ε • Δn + ((1 - ε) • a0 + ∑ j, ((1 - ε) * δ + ε * τ j) • a j)) - Δ' =
      (1 - ε) • (a0 + δ • ∑ j, a j - A₁) + ε • (∑ j, τ j • a j - (Δ' - Δn)) := by
  simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  module

private theorem neg_smul_sub_aux {M : Type*} [AddCommGroup M] [Module ℝ M] (c : ℝ) (u v : M) :
    (-c) • (u - v) = c • v - c • u := by
  module

private theorem sum_smul_comm_aux {Q M : Type*} [AddCommGroup M] [Module ℝ M] {r : ℕ}
    (PP : Finset Q) (N : Q → ℝ) (t : Q → Fin r → ℝ) (a : Fin r → M) :
    ∑ j, (∑ P ∈ PP, N P * t P j) • a j = ∑ P ∈ PP, N P • ∑ j, t P j • a j := by
  simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

end ModuleIdentities

section Aux

private theorem abs_coeff_le_supNorm_aux {X : Scheme.{0}} (D : RDivisor X)
    (P : Mori.PrimeDivisor X) : |D.coeff P| ≤ DivisorWithCoeffs.supNorm D := by
  unfold DivisorWithCoeffs.supNorm
  by_cases hP : P ∈ D.support
  · have := Finset.le_sup (f := fun P => ‖D.coeff P‖₊) hP
    have h2 := NNReal.coe_le_coe.mpr this
    simpa [Real.norm_eq_abs] using h2
  · have h0 : D.coeff P = 0 := by
      rw [DivisorWithCoeffs.coeff_apply]
      exact Finsupp.notMem_support_iff.mp hP
    rw [h0, abs_zero]
    exact NNReal.coe_nonneg _

private theorem supNorm_le_of_forall_aux {X : Scheme.{0}} (D : RDivisor X) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ P, |D.coeff P| ≤ c) : DivisorWithCoeffs.supNorm D ≤ c := by
  unfold DivisorWithCoeffs.supNorm
  have h1 : (D.support.sup fun P => ‖D.coeff P‖₊) ≤ c.toNNReal := Finset.sup_le fun P _ => by
    rw [← NNReal.coe_le_coe]
    simpa [Real.coe_toNNReal c hc, Real.norm_eq_abs] using h P
  have h2 := NNReal.coe_le_coe.mpr h1
  simpa [Real.coe_toNNReal c hc] using h2

/-- The elements of a finite dimensional affine subspace of `ℝ`-divisors have supports in a
fixed finite set. -/
private theorem exists_finset_support_subset_aux {X : Scheme.{0}}
    (V : AffineSubspace ℝ (RDivisor X)) [FiniteDimensional ℝ V.direction] :
    ∃ W : Finset (Mori.PrimeDivisor X), ∀ B ∈ V, B.support ⊆ W := by
  classical
  by_cases hV : (V : Set (RDivisor X)).Nonempty
  · obtain ⟨p, hp⟩ := hV
    obtain ⟨S, hS⟩ := (Submodule.fg_iff_finiteDimensional V.direction).mpr inferInstance
    refine ⟨p.support ∪ S.biUnion fun D => D.support, fun B hB => ?_⟩
    have hmem : B - p ∈ V.direction := by
      have := AffineSubspace.vsub_mem_direction hB hp
      simpa using this
    have hle : V.direction ≤ Finsupp.supported ℝ ℝ
        (↑(S.biUnion fun D => D.support) : Set (Mori.PrimeDivisor X)) := by
      rw [← hS, Submodule.span_le]
      intro D hD
      rw [SetLike.mem_coe, Finsupp.mem_supported]
      intro P hP
      simp only [Finset.coe_biUnion, Set.mem_iUnion]
      exact ⟨D, hD, hP⟩
    have h2 := (Finsupp.mem_supported ℝ _).mp (hle hmem)
    intro P hP
    by_cases hPp : P ∈ p.support
    · exact Finset.mem_union_left _ hPp
    · refine Finset.mem_union_right _ ?_
      have hpP : p P = 0 := Finsupp.notMem_support_iff.mp hPp
      have hBP : (B - p) P ≠ 0 := by
        rw [Finsupp.sub_apply, hpP, sub_zero]
        exact Finsupp.mem_support_iff.mp hP
      exact h2 (Finsupp.mem_support_iff.mpr hBP)
  · refine ⟨∅, fun B hB => ?_⟩
    exact absurd ⟨B, hB⟩ hV

end Aux

/-- **Dlt boundaries numerically equivalent to the boundaries of `𝓛_{S+A₁}(V)`.** Let `U` be a
normal projective variety, `π : X ⟶ U` a projective morphism from a `ℚ`-factorial normal variety
`X`, `V` a finite dimensional affine subspace of the `ℝ`-divisors on `X`, `S` a finite set of prime
divisors and `T ∈ S`, `(X, Δ_T)` a plt pair with `⌊Δ_T⌋ = T`, and `A₁ ≥ 0` a `π`-ample `ℚ`-divisor.
Then there are a finite set `Σ` of prime divisors with `T ∉ Σ`, an effective `π`-ample `ℚ`-Cartier
`ℚ`-divisor `A^♭`, reals `β₀ > 0` and `C ≥ 0` and a map `Θ` such that the coefficients of `A^♭` at
its components are `≥ β₀`, every `ℝ`-divisor is numerically equivalent over `U` to a real linear
combination of elements of `Σ`, `‖Θ(Δ') - Θ(Δ'')‖ ≤ C ‖Δ' - Δ''‖` on `𝓛_{S+A₁}(V)`, and for every
`Δ' ∈ 𝓛_{S+A₁}(V)`: `Θ(Δ') ≡_U Δ'`, `(X, Θ(Δ'))` is dlt with `⌊Θ(Δ')⌋ = T`, the support of
`Θ(Δ') - T` is `Σ`, its coefficients at the elements of `Σ` are `≥ β₀`, and `A^♭ ≤ Θ(Δ') - T`. -/
@[mmp "lem_bsl_bad_plt_construction"]
public theorem exists_isDivisoriallyLogTerminal_isWeilNumericallyEquivalentOver
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X U : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsNormal U] (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    (hX : Fourfold.IsQFactorial sX)
    (n : ℕ) (K : Divisor X)
    (V : AffineSubspace ℝ (RDivisor X)) [FiniteDimensional ℝ V.direction]
    {S : Finset (Mori.PrimeDivisor X)} {T : Mori.PrimeDivisor X} (hTS : T ∈ S)
    {ΔT : RDivisor X} (hΔT : IsPurelyLogTerminal sX ΔT)
    (hΔTT : DivisorWithCoeffs.roundDown ΔT = Finsupp.single T 1)
    {A₁ : QDivisor X} (hA₁ : 0 ≤ A₁) (hA₁a : IsRelativelyAmple π A₁.toRDivisor) :
    ∃ (Ps : Finset (Mori.PrimeDivisor X)) (Aflat : QDivisor X) (β₀ C : ℝ)
      (Θ : RDivisor X → RDivisor X),
      T ∉ Ps ∧ 0 ≤ Aflat ∧ Aflat.IsQCartier ∧ IsRelativelyAmple π Aflat.toRDivisor ∧
      0 < β₀ ∧ 0 ≤ C ∧
      (∀ P ∈ Aflat.toRDivisor.support, β₀ ≤ Aflat.toRDivisor.coeff P) ∧
      (∀ D : RDivisor X, ∃ B : RDivisor X, B.support ⊆ Ps ∧
        IsWeilNumericallyEquivalentOver k sX π D B) ∧
      (∀ Δ' ∈ logCanonicalBoundaries sX n K
          (∑ P ∈ S, Finsupp.single P (1 : ℝ) + A₁.toRDivisor) (V : Set (RDivisor X)),
        ∀ Δ'' ∈ logCanonicalBoundaries sX n K
          (∑ P ∈ S, Finsupp.single P (1 : ℝ) + A₁.toRDivisor) (V : Set (RDivisor X)),
        DivisorWithCoeffs.supNorm (Θ Δ' - Θ Δ'') ≤ C * DivisorWithCoeffs.supNorm (Δ' - Δ'')) ∧
      ∀ Δ' ∈ logCanonicalBoundaries sX n K
          (∑ P ∈ S, Finsupp.single P (1 : ℝ) + A₁.toRDivisor) (V : Set (RDivisor X)),
        IsWeilNumericallyEquivalentOver k sX π (Θ Δ') Δ' ∧
        IsDivisoriallyLogTerminal sX (Θ Δ') ∧
        DivisorWithCoeffs.roundDown (Θ Δ') = Finsupp.single T 1 ∧
        (Θ Δ' - Finsupp.single T 1).support = Ps ∧
        (∀ P ∈ Ps, β₀ ≤ (Θ Δ' - Finsupp.single T 1).coeff P) ∧
        Aflat.toRDivisor ≤ Θ Δ' - Finsupp.single T 1 := by
  classical
  haveI : PerfectField k := inferInstance
  have hXn : Mori.IsNormalVariety k sX := hX.1
  obtain ⟨W, hW⟩ := exists_finset_support_subset_aux V
  obtain ⟨Δn, hΔn_dlt, hΔn_rd, hΔn_𝒱⟩ :=
    exists_isDivisoriallyLogTerminal_roundDown_eq_single hX hΔT hΔTT
      (𝒱 := (S ∪ A₁.toRDivisor.support ∪ W).erase T) (Finset.notMem_erase T _)
  have hΔb : IsBoundary Δn := hΔn_dlt.isBoundary
  have hΔb' : ∀ P, 0 ≤ Δn P ∧ Δn P ≤ 1 := fun P => hΔb P
  have hfl : ∀ P, ⌊Δn P⌋ = (Finsupp.single T (1 : ℤ) : Divisor X) P := fun P => by
    rw [← DivisorWithCoeffs.coeff_apply, ← DivisorWithCoeffs.coeff_roundDown, hΔn_rd]; rfl
  have hΔT1 : Δn T = 1 := by
    have h1 := hfl T
    rw [Finsupp.single_eq_same, Int.floor_eq_iff, Int.cast_one] at h1
    linarith [h1.1, (hΔb' T).2]
  have hTΔ : T ∈ Δn.support := by
    rw [Finsupp.mem_support_iff, hΔT1]; exact one_ne_zero
  have hcover : ∀ P, P ∈ S ∪ A₁.toRDivisor.support ∪ W → P ∈ Δn.support := by
    intro P hP
    by_cases hPT : P = T
    · rw [hPT]; exact hTΔ
    · exact hΔn_𝒱 P (Finset.mem_erase.mpr ⟨hPT, hP⟩)
  obtain ⟨n₀, hn₀⟩ := Helpers_lem_bcv_linear_ample.exists_nat_topologicalKrullDim_eq sX
  have hred : MMP.Intersection.IsReducedEffective (MMP.Intersection.reducedDivisor Δn) :=
    fun P => by
      unfold MMP.Intersection.reducedDivisor
      rw [MMP.Intersection.coeff_reducedDivisorOf]
      split_ifs <;> simp
  obtain ⟨τ, hτG, hτiso⟩ := exists_triple_aux hn₀ hXn hred
  obtain ⟨δ, hδ0, hδ1, r, A, hAfam, hlin, hspan⟩ :=
    exists_isGeneralAmpleFamily_spanning hU hπ hπU hX (J := Unit) (fun _ => τ) (A' := A₁) hA₁a
  obtain ⟨nn, H, hn2, hHamp, hAeq, hH0, hH1, hHG⟩ := isGeneralAmpleFamily_facts hAfam
  have hGcoeff : ∀ P, τ.G.coeff P = if P ∈ Δn.support then 1 else 0 := fun P => by
    rw [hτG]
    unfold MMP.Intersection.reducedDivisor
    rw [MMP.Intersection.coeff_reducedDivisorOf]
  have hHΔ : ∀ i P, H i P ≠ 0 → Δn P = 0 := fun i P hP => by
    have h1 := hHG i P hP
    rw [hGcoeff] at h1
    by_contra hne
    rw [if_pos (Finsupp.mem_support_iff.mpr hne)] at h1
    exact one_ne_zero h1
  have hAcoeff : ∀ i P, (A i).toRDivisor P = ((nn i : ℝ))⁻¹ * ((H i P : ℤ) : ℝ) := fun i P => by
    have h1 : (QDivisor.toRDivisor (A i)) P = (((A i).coeff P : ℚ) : ℝ) :=
      QDivisor.coeff_toRDivisor _ _
    rw [h1, hAeq i, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor]
    simp [DivisorWithCoeffs.coeff_apply]
  choose t ht using fun P : Mori.PrimeDivisor X => hspan (Finsupp.single P (1 : ℝ))
  set PP : Finset (Mori.PrimeDivisor X) := Δn.support with hPP
  set Tm : ℝ := ∑ P ∈ PP, ∑ j, |t P j| with hTm
  have hTm0 : 0 ≤ Tm := Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  set C : ℝ := 1 + Tm with hC
  have hC1 : 1 ≤ C := by linarith
  have hδR0 : (0 : ℝ) < δ := by exact_mod_cast hδ0
  have hδR1 : (δ : ℝ) ≤ 1 / 2 := by
    have h : (δ : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hδ1
    push_cast at h
    exact h
  obtain ⟨ε, hε0, hεle⟩ : ∃ ε : ℚ, (0 : ℝ) < ε ∧ (ε : ℝ) ≤ min (1 / 2) ((δ : ℝ) / (4 * C)) := by
    obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (div_pos hδR0 (by linarith : (0 : ℝ) < 4 * C)))
    exact ⟨q, hq0, hq1.le⟩
  have hε1 : (ε : ℝ) ≤ 1 / 2 := hεle.trans (min_le_left _ _)
  have hε2 : (ε : ℝ) * C ≤ (δ : ℝ) / 4 := by
    have := hεle.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ P, Δn P ≠ 0 → d ≤ Δn P := by
    obtain ⟨P0, hP0, hmin⟩ := Finset.exists_min_image Δn.support (fun P => Δn P) ⟨T, hTΔ⟩
    have hpos : 0 < Δn P0 :=
      lt_of_le_of_ne (hΔb' P0).1 (Ne.symm (Finsupp.mem_support_iff.mp hP0))
    exact ⟨Δn P0, hpos, fun P hP => hmin P (Finsupp.mem_support_iff.mpr hP)⟩
  set M : ℝ := ∑ i, (nn i : ℝ) with hM
  have hMpos : 0 < M := Finset.sum_pos (fun i _ => by
    have := hn2 i
    exact_mod_cast (by omega : 0 < nn i)) ⟨0, Finset.mem_univ _⟩
  have hnM : ∀ i, (nn i : ℝ) ≤ M := fun i =>
    Finset.single_le_sum (f := fun i => (nn i : ℝ)) (fun i _ => Nat.cast_nonneg _)
      (Finset.mem_univ i)
  set γ : ℝ := (δ : ℝ) / 4 with hγ
  have hγpos : 0 < γ := by positivity
  set β₀ : ℝ := min ((ε : ℝ) * d) (γ / M) with hβ₀
  have hβ₀pos : 0 < β₀ := lt_min (mul_pos hε0 hd0) (div_pos hγpos hMpos)
  set Aₒ : RDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℝ) + A₁.toRDivisor with hAₒ
  let τf : RDivisor X → Fin r → ℝ := fun Δ' j => ∑ P ∈ PP, (Δ' - Δn) P * t P j
  let sf : RDivisor X → Fin (r + 1) → ℝ := fun Δ' =>
    (Fin.cons (1 - (ε : ℝ)) (fun j : Fin r => (1 - (ε : ℝ)) * (δ : ℝ) + (ε : ℝ) * τf Δ' j) :
      Fin (r + 1) → ℝ)
  let Θ : RDivisor X → RDivisor X := fun Δ' =>
    (1 - (ε : ℝ)) • (Δ' - A₁.toRDivisor) + (ε : ℝ) • Δn + ∑ i, sf Δ' i • (A i).toRDivisor
  let Ps : Finset (Mori.PrimeDivisor X) :=
    Δn.support.erase T ∪ Finset.univ.biUnion fun i => (H i).support
  have hsf0 : ∀ Δ', sf Δ' 0 = 1 - (ε : ℝ) := fun _ => by simp [sf]
  have hsfs : ∀ Δ' (j : Fin r), sf Δ' j.succ = (1 - (ε : ℝ)) * (δ : ℝ) + (ε : ℝ) * τf Δ' j :=
    fun _ _ => by simp [sf]
  have hτb : ∀ Δ' : RDivisor X, (∀ P, 0 ≤ Δ' P ∧ Δ' P ≤ 1) → ∀ j, |τf Δ' j| ≤ C := by
    intro Δ' hΔ' j
    have h1 : ∀ P, |(Δ' - Δn) P| ≤ 1 := fun P => by
      rw [Finsupp.sub_apply, abs_le]
      constructor <;> linarith [(hΔ' P).1, (hΔ' P).2, (hΔb' P).1, (hΔb' P).2]
    calc |τf Δ' j| = |∑ P ∈ PP, (Δ' - Δn) P * t P j| := rfl
      _ ≤ ∑ P ∈ PP, |(Δ' - Δn) P * t P j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ P ∈ PP, ∑ j', |t P j'| := by
        refine Finset.sum_le_sum fun P _ => ?_
        rw [abs_mul]
        calc |(Δ' - Δn) P| * |t P j| ≤ 1 * |t P j| :=
              mul_le_mul_of_nonneg_right (h1 P) (abs_nonneg _)
          _ = |t P j| := one_mul _
          _ ≤ ∑ j', |t P j'| :=
              Finset.single_le_sum (f := fun j' => |t P j'|) (fun _ _ => abs_nonneg _)
                (Finset.mem_univ j)
      _ ≤ C := by rw [hC]; linarith
  have hsb : ∀ Δ' : RDivisor X, (∀ P, 0 ≤ Δ' P ∧ Δ' P ≤ 1) →
      ∀ i, γ ≤ sf Δ' i ∧ sf Δ' i ≤ 1 := by
    intro Δ' hΔ' i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hsf0]
      constructor <;> linarith
    · rw [hsfs]
      have h1 := abs_le.mp (hτb Δ' hΔ' j)
      have h2 : (ε : ℝ) * (-C) ≤ (ε : ℝ) * τf Δ' j :=
        mul_le_mul_of_nonneg_left (by linarith [h1.1]) hε0.le
      have h3 : (ε : ℝ) * τf Δ' j ≤ (ε : ℝ) * C :=
        mul_le_mul_of_nonneg_left h1.2 hε0.le
      have h4 : (δ : ℝ) / 2 ≤ (1 - (ε : ℝ)) * δ := by nlinarith
      constructor <;> nlinarith
  have hL : ∀ Δ' ∈ logCanonicalBoundaries sX n K Aₒ (V : Set (RDivisor X)),
      ∃ B' : RDivisor X, B' ∈ V ∧ (∀ P, 0 ≤ B' P) ∧ Δ' = Aₒ + B' ∧ IsLogCanonical sX n K Δ' := by
    rintro Δ' ⟨⟨B', ⟨hB'V, hB'e⟩, hB'eq⟩, -, hlc⟩
    refine ⟨B', hB'V, fun P => ?_, hB'eq.symm, hlc⟩
    exact (DivisorWithCoeffs.isEffective_iff_nonneg.mp hB'e) P
  have hSd : ∀ P, (∑ Q ∈ S, Finsupp.single Q (1 : ℝ)) P = if P ∈ S then 1 else 0 := fun P => by
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hA₁r0 : ∀ P, 0 ≤ A₁.toRDivisor P := fun P => by
    have h1 : (QDivisor.toRDivisor A₁) P = (((A₁).coeff P : ℚ) : ℝ) :=
      QDivisor.coeff_toRDivisor _ _
    rw [h1, DivisorWithCoeffs.coeff_apply]
    exact_mod_cast hA₁ P
  have hΔ'facts : ∀ Δ' ∈ logCanonicalBoundaries sX n K Aₒ (V : Set (RDivisor X)),
      (∀ P, 0 ≤ Δ' P ∧ Δ' P ≤ 1) ∧ (∀ P, Δ' P ≠ 0 → P ∈ Δn.support) ∧
      IsLogCanonical sX n K (Δ' - A₁.toRDivisor) ∧ (∀ P, 0 ≤ (Δ' - A₁.toRDivisor) P) ∧
      (Δ' - A₁.toRDivisor) T = 1 ∧ (∀ P, (Δ' - A₁.toRDivisor) P ≠ 0 → Δn P ≠ 0) := by
    intro Δ' hΔ'
    obtain ⟨B', hB'V, hB'0, hΔ'eq, hlc⟩ := hL Δ' hΔ'
    have hbd : ∀ P, 0 ≤ Δ' P ∧ Δ' P ≤ 1 := fun P => hlc.1.isBoundary P
    have hΔ'P : ∀ P, Δ' P = (if P ∈ S then 1 else 0) + A₁.toRDivisor P + B' P := fun P => by
      rw [hΔ'eq, hAₒ, Finsupp.add_apply, Finsupp.add_apply, hSd]
    have hDP : ∀ P, (Δ' - A₁.toRDivisor) P = (if P ∈ S then 1 else 0) + B' P := fun P => by
      rw [Finsupp.sub_apply, hΔ'P]; ring
    have hS0 : ∀ P, (0 : ℝ) ≤ if P ∈ S then 1 else 0 := fun P => by split_ifs <;> norm_num
    have hD0 : ∀ P, 0 ≤ (Δ' - A₁.toRDivisor) P := fun P => by
      rw [hDP]; exact add_nonneg (hS0 P) (hB'0 P)
    have hDT : (Δ' - A₁.toRDivisor) T = 1 := by
      have h1 := hbd T
      have h2 := hΔ'P T
      rw [if_pos hTS] at h2
      have h3 := hA₁r0 T
      have h4 := hB'0 T
      have h5 : B' T = 0 := by linarith
      rw [hDP, if_pos hTS, h5, add_zero]
    have hBsupp : ∀ P, B' P ≠ 0 → P ∈ Δn.support := fun P hP =>
      hcover P (Finset.mem_union_right _ (hW B' hB'V (Finsupp.mem_support_iff.mpr hP)))
    have hSsupp : ∀ P, P ∈ S → P ∈ Δn.support := fun P hP =>
      hcover P (Finset.mem_union_left _ (Finset.mem_union_left _ hP))
    have hDΔ : ∀ P, (Δ' - A₁.toRDivisor) P ≠ 0 → Δn P ≠ 0 := by
      intro P hP
      rw [← Finsupp.mem_support_iff]
      rw [hDP] at hP
      by_cases hPS : P ∈ S
      · exact hSsupp P hPS
      · rw [if_neg hPS, zero_add] at hP
        exact hBsupp P hP
    have hΔ'supp : ∀ P, Δ' P ≠ 0 → P ∈ Δn.support := by
      intro P hP
      rw [hΔ'P] at hP
      by_cases hPS : P ∈ S
      · exact hSsupp P hPS
      · by_cases hPA : A₁.toRDivisor P = 0
        · rw [if_neg hPS, hPA, zero_add, zero_add] at hP
          exact hBsupp P hP
        · exact hcover P (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finsupp.mem_support_iff.mpr hPA)))
    have hDlc : IsLogCanonical sX n K (Δ' - A₁.toRDivisor) :=
      IsLogCanonical.of_le hlc (fun P => hD0 P)
        (fun P => by
          change (Δ' - A₁.toRDivisor) P ≤ Δ' P
          rw [Finsupp.sub_apply]
          linarith [hA₁r0 P])
        (hX.isCartierCombination _)
    exact ⟨hbd, hΔ'supp, hDlc, hD0, hDT, hDΔ⟩
  set ST : RDivisor X := Finsupp.single T (1 : ℝ) with hST
  have hsingle : ∀ Q, ST Q = if Q = T then 1 else 0 := by
    intro Q
    by_cases h : Q = T
    · subst h; simp [hST]
    · have : T ≠ Q := Ne.symm h
      simp [hST, h, this]
  have hΘcoeff : ∀ (Δ' : RDivisor X) Q, (Θ Δ' - ST) Q =
      (1 - (ε : ℝ)) * ((Δ' - A₁.toRDivisor) Q - if Q = T then 1 else 0) +
      (ε : ℝ) * (Δn Q - if Q = T then 1 else 0) +
        ∑ i, sf Δ' i * ((nn i : ℝ)⁻¹ * (H i Q : ℝ)) := by
    intro Δ' Q
    have hs : (∑ i, sf Δ' i • (A i).toRDivisor) Q =
        ∑ i, sf Δ' i * ((nn i : ℝ)⁻¹ * (H i Q : ℝ)) := by
      simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, hAcoeff]
    simp only [Θ, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hs,
      hsingle]
    split_ifs <;> ring
  have hmemPs : ∀ q, q ∈ Ps ↔ ((Δn q ≠ 0 ∧ q ≠ T) ∨ ∃ i, H i q ≠ 0) := by
    intro q
    simp only [Ps, Finset.mem_union, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finsupp.mem_support_iff]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h
  have hcoef : ∀ Δ' ∈ logCanonicalBoundaries sX n K Aₒ (V : Set (RDivisor X)),
      (Θ Δ' - ST).support = Ps ∧
      (∀ P ∈ Ps, β₀ ≤ (Θ Δ' - ST) P) ∧
      (∀ Q, (sf Δ' 0) * ((nn 0 : ℝ)⁻¹ * (H 0 Q : ℝ)) ≤ (Θ Δ' - ST) Q) := by
    intro Δ' hΔ'
    obtain ⟨hbd, hΔ'supp, hDlc, hD0, hDT, hDΔ⟩ := hΔ'facts Δ' hΔ'
    obtain ⟨c1, c2, c3, c4, c5⟩ := coeff_analysis_aux T nn hn2 (fun i q => H i q)
      (fun i q => hH0 i q) hH1 (fun q => Δn q) (fun q => (Δ' - A₁.toRDivisor) q)
      (fun q => (hΔb' q).1) hΔT1 hD0 hDT hDΔ hHΔ hd0 hd hε0 hε1 hγpos (sf Δ')
      (fun i => (hsb Δ' hbd i).1) M hnM hMpos
    refine ⟨?_, ?_, ?_⟩
    · ext q
      rw [Finsupp.mem_support_iff]
      constructor
      · intro hq
        by_contra hnq
        exact hq (by rw [hΘcoeff]; exact c3 q (fun h => hnq ((hmemPs q).mpr h)))
      · intro hq
        have h1 : β₀ ≤ (Θ Δ' - ST) q := by
          rw [hΘcoeff]; exact c2 q ((hmemPs q).mp hq)
        exact ne_of_gt (lt_of_lt_of_le hβ₀pos h1)
    · intro P hP
      rw [hΘcoeff]
      exact c2 P ((hmemPs P).mp hP)
    · intro Q
      rw [hΘcoeff]
      have h1 : sf Δ' 0 * ((nn 0 : ℝ)⁻¹ * (H 0 Q : ℝ)) ≤
          ∑ i, sf Δ' i * ((nn i : ℝ)⁻¹ * (H i Q : ℝ)) :=
        Finset.single_le_sum (f := fun i => sf Δ' i * ((nn i : ℝ)⁻¹ * (H i Q : ℝ)))
          (fun i _ => mul_nonneg (hγpos.le.trans (hsb Δ' hbd i).1)
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (by exact_mod_cast hH0 i Q)))
          (Finset.mem_univ 0)
      have h2 := c1 Q
      linarith
  have hsmulQ : ∀ (q : ℚ) (D : QDivisor X), (q • D).toRDivisor = (q : ℝ) • D.toRDivisor := by
    intro q D
    ext P
    change (((q • D) P : ℚ) : ℝ) = (q : ℝ) * ((D P : ℚ) : ℝ)
    simp
  set Aflat : QDivisor X := (1 - ε) • A 0 with hAflat
  have hAflatP : ∀ P, Aflat.toRDivisor P = (1 - (ε : ℝ)) * ((nn 0 : ℝ)⁻¹ * (H 0 P : ℝ)) := by
    intro P
    rw [hAflat, hsmulQ, Finsupp.smul_apply, smul_eq_mul, hAcoeff]
    push_cast
    rfl
  have hAf0 : 0 ≤ Aflat := by
    intro P
    have h1 : (QDivisor.toRDivisor Aflat) P = (((Aflat).coeff P : ℚ) : ℝ) :=
      QDivisor.coeff_toRDivisor _ _
    have h2 : 0 ≤ Aflat.toRDivisor P := by
      rw [hAflatP]
      exact mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (by exact_mod_cast hH0 0 P))
    rw [h1, DivisorWithCoeffs.coeff_apply] at h2
    exact_mod_cast h2
  have hAfQ : Aflat.IsQCartier := Fourfold.isQCartier_of_isQFactorial sX hX _
  have hH0le : ∀ P, H 0 P ≠ 0 → H 0 P = 1 := by
    intro P hP
    have h1 : 0 ≤ H 0 P := hH0 0 P
    have h2 : H 0 P ≤ ∑ i, H i P :=
      Finset.single_le_sum (f := fun i => H i P) (fun i _ => hH0 i P) (Finset.mem_univ 0)
    have h3 := hH1 P
    have : 0 ≤ H 0 P := h1
    change H 0 P ≤ ∑ i, DivisorWithCoeffs.coeff (H i) P at h2
    omega
  have hAfamp : IsRelativelyAmple π Aflat.toRDivisor := by
    refine ⟨1, fun _ => (1 - (ε : ℝ)) * ((nn 0 : ℝ)⁻¹), fun _ => H 0, le_rfl, fun _ => ?_,
      fun _ => hHamp 0, ?_⟩
    · have : (0 : ℝ) < nn 0 := by
        have := hn2 0
        exact_mod_cast (by omega : 0 < nn 0)
      exact mul_pos (by linarith) (inv_pos.mpr this)
    · refine Finsupp.ext fun P => ?_
      have hHr : (Divisor.toRDivisor (H 0)) P = ((H 0 P : ℤ) : ℝ) := by
        have := Divisor.coeff_toRDivisor (H 0) P
        rwa [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at this
      rw [hAflatP]
      simp [Finsupp.finset_sum_apply, Finsupp.smul_apply, hHr, mul_assoc]
  have hAfcoef : ∀ P ∈ Aflat.toRDivisor.support, β₀ ≤ Aflat.toRDivisor.coeff P := by
    intro P hP
    rw [DivisorWithCoeffs.coeff_apply]
    have hne : H 0 P ≠ 0 := by
      intro h0
      rw [Finsupp.mem_support_iff, hAflatP, h0] at hP
      simp at hP
    have h1 : H 0 P = 1 := hH0le P hne
    rw [hAflatP, h1]
    have hn0 : (0 : ℝ) < nn 0 := by
      have := hn2 0
      exact_mod_cast (by omega : 0 < nn 0)
    have hinv : M⁻¹ ≤ (nn 0 : ℝ)⁻¹ := inv_anti₀ hn0 (hnM 0)
    calc β₀ ≤ γ / M := min_le_right _ _
      _ = γ * M⁻¹ := div_eq_mul_inv _ _
      _ ≤ (1 - (ε : ℝ)) * (nn 0 : ℝ)⁻¹ :=
          mul_le_mul (by linarith) hinv (inv_nonneg.mpr hMpos.le) (by linarith)
      _ = (1 - (ε : ℝ)) * ((nn 0 : ℝ)⁻¹ * ((1 : ℤ) : ℝ)) := by simp
  have hTPs : T ∉ Ps := by
    rw [hmemPs]
    rintro (⟨-, h⟩ | ⟨i, hi⟩)
    · exact h rfl
    · exact (one_ne_zero (hHΔ i T hi ▸ hΔT1.symm))
  have hC0 : 0 ≤ C := by linarith
  have hspan' : ∀ D : RDivisor X, ∃ B : RDivisor X, B.support ⊆ Ps ∧
      IsWeilNumericallyEquivalentOver k sX π D B := by
    intro D
    obtain ⟨tt, htt⟩ := hspan D
    refine ⟨∑ j, tt j • (A j.succ).toRDivisor, fun P hP => ?_, htt⟩
    by_contra hPs
    apply (Finsupp.mem_support_iff.mp hP)
    have hz : ∀ i, H i P = 0 := fun i => by
      by_contra hne
      exact hPs ((hmemPs P).mpr (Or.inr ⟨i, hne⟩))
    simp [Finsupp.finset_sum_apply, hAcoeff, hz]
  have ha0 : ∀ (j : Fin r) q, 0 ≤ (A j.succ).toRDivisor q := fun j q => by
    rw [hAcoeff]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (by exact_mod_cast hH0 j.succ q)
  have ha1 : ∀ q, ∑ j : Fin r, (A j.succ).toRDivisor q ≤ 1 / 2 := by
    intro q
    have h1 : ∀ j : Fin r, (A j.succ).toRDivisor q ≤ (1 / 2 : ℝ) * (H j.succ q : ℝ) := by
      intro j
      rw [hAcoeff]
      have hn2' : (2 : ℝ) ≤ nn j.succ := by exact_mod_cast hn2 j.succ
      have : ((nn j.succ : ℝ))⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hn2'
      exact mul_le_mul_of_nonneg_right this (by exact_mod_cast hH0 j.succ q)
    have h3 : ∑ j : Fin r, DivisorWithCoeffs.coeff (H j.succ) q ≤ 1 := by
      have := hH1 q
      rw [Fin.sum_univ_succ] at this
      linarith [hH0 0 q]
    have h3' : ∑ j : Fin r, H j.succ q ≤ 1 := h3
    have h2 : ∑ j : Fin r, ((H j.succ q : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h3'
    calc ∑ j : Fin r, (A j.succ).toRDivisor q ≤ ∑ j : Fin r, (1 / 2 : ℝ) * (H j.succ q : ℝ) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = (1 / 2 : ℝ) * ∑ j : Fin r, ((H j.succ q : ℤ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 1 / 2 := by linarith
  have hlip : ∀ Δ' ∈ logCanonicalBoundaries sX n K Aₒ (V : Set (RDivisor X)),
      ∀ Δ'' ∈ logCanonicalBoundaries sX n K Aₒ (V : Set (RDivisor X)),
      DivisorWithCoeffs.supNorm (Θ Δ' - Θ Δ'') ≤
        C * DivisorWithCoeffs.supNorm (Δ' - Δ'') := by
    intro Δ' _ Δ'' _
    have hc0 : 0 ≤ DivisorWithCoeffs.supNorm (Δ' - Δ'') :=
      (abs_nonneg _).trans (abs_coeff_le_supNorm_aux (Δ' - Δ'') T)
    refine supNorm_le_of_forall_aux _ (mul_nonneg hC0 hc0) fun Q => ?_
    have hτdiff : ∀ j, τf Δ' j - τf Δ'' j = ∑ P ∈ PP, (Δ' - Δ'') P * t P j := by
      intro j
      show ∑ P ∈ PP, (Δ' - Δn) P * t P j - ∑ P ∈ PP, (Δ'' - Δn) P * t P j = _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp only [Finsupp.sub_apply]
      ring
    have hS1 : ∑ i, sf Δ' i * (A i).toRDivisor Q - ∑ i, sf Δ'' i * (A i).toRDivisor Q =
        (ε : ℝ) * ∑ j : Fin r, (∑ P ∈ PP, (Δ' - Δ'') P * t P j) * (A j.succ).toRDivisor Q := by
      rw [← Finset.sum_sub_distrib, Fin.sum_univ_succ, hsf0, hsf0, sub_self, zero_add,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsfs, hsfs, ← hτdiff j]
      ring
    have hform : (Θ Δ' - Θ Δ'') Q = (1 - (ε : ℝ)) * (Δ' - Δ'') Q +
        (ε : ℝ) * ∑ j : Fin r, (∑ P ∈ PP, (Δ' - Δ'') P * t P j) * (A j.succ).toRDivisor Q := by
      rw [← hS1]
      simp only [Θ, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.finset_sum_apply]
      ring
    rw [DivisorWithCoeffs.coeff_apply, hform]
    have hx : ∀ q, |(Δ' - Δ'') q| ≤ DivisorWithCoeffs.supNorm (Δ' - Δ'') := fun q => by
      have := abs_coeff_le_supNorm_aux (Δ' - Δ'') q
      rwa [DivisorWithCoeffs.coeff_apply] at this
    exact lipschitz_core_aux (fun j q => (A j.succ).toRDivisor q) ha0 ha1
      (fun q => (Δ' - Δ'') q) _ hx hc0 PP t hε0 hε1 Q
  have hdlt : ∀ Δ' ∈ logCanonicalBoundaries sX n K Aₒ (V : Set (RDivisor X)),
      IsDivisoriallyLogTerminal sX (Θ Δ') ∧
        DivisorWithCoeffs.roundDown (Θ Δ') = Finsupp.single T 1 := by
    intro Δ' hΔ'
    obtain ⟨hbd, hΔ'supp, hDlc, hD0, hDT, hDΔ⟩ := hΔ'facts Δ' hΔ'
    exact IsDivisoriallyLogTerminal.one_sub_smul_add_smul_add_sum_smul hΔn_dlt hΔn_rd
      (J := Unit) (τ := fun _ => τ) () hτG hτiso hAfam hDlc
      (by rw [DivisorWithCoeffs.coeff_apply]; exact hDT)
      (fun P hP => Finsupp.mem_support_iff.mpr (hDΔ P (Finsupp.mem_support_iff.mp hP)))
      hε0 (by linarith) (fun i => hγpos.le.trans (hsb Δ' hbd i).1) (fun i => (hsb Δ' hbd i).2)
  have hnum : ∀ Δ' ∈ logCanonicalBoundaries sX n K Aₒ (V : Set (RDivisor X)),
      IsWeilNumericallyEquivalentOver k sX π (Θ Δ') Δ' := by
    intro Δ' hΔ'
    obtain ⟨hbd, hΔ'supp, -⟩ := hΔ'facts Δ' hΔ'
    have hX1 : IsNumericallyTrivialOver k sX π ((A 0).toRDivisor +
        (δ : ℝ) • ∑ j : Fin r, (A j.succ).toRDivisor - A₁.toRDivisor) := by
      obtain ⟨k₀, l, rr, φ, ss, L, hL, e⟩ := hlin
      have hR : RDivisor.RLinearlyEquivalentOver π (QDivisor.toRDivisor (A 0 + δ • ∑ j : Fin r, A j.succ))
          (QDivisor.toRDivisor A₁) :=
        ⟨k₀, l, fun i => (rr i : ℝ), φ, fun i => (ss i : ℝ), L, hL, e⟩
      have h := hR.isWeilNumericallyEquivalentOver (k := k) (sX := sX)
      rw [map_add, hsmulQ, map_sum] at h
      exact h
    have hNsupp : (Δ' - Δn).support ⊆ PP := fun P hP => by
      rw [Finsupp.mem_support_iff, Finsupp.sub_apply] at hP
      by_contra hPP
      have h1 : Δn P = 0 := by
        by_contra h
        exact hPP (Finsupp.mem_support_iff.mpr h)
      have h2 : Δ' P = 0 := by
        by_contra h
        exact hPP (hΔ'supp P h)
      exact hP (by rw [h1, h2]; ring)
    have hNsum : Δ' - Δn = ∑ P ∈ PP, (Δ' - Δn) P • (Finsupp.single P (1 : ℝ) : RDivisor X) := by
      conv_lhs => rw [← Finsupp.sum_single (Δ' - Δn)]
      rw [Finsupp.sum_of_support_subset _ hNsupp _ (by simp)]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have hT : ∑ j : Fin r, τf Δ' j • (A j.succ).toRDivisor =
        ∑ P ∈ PP, (Δ' - Δn) P • ∑ j : Fin r, t P j • (A j.succ).toRDivisor :=
      sum_smul_comm_aux PP (fun P => (Δ' - Δn) P) t (fun j => (A j.succ).toRDivisor)
    have hX2 : IsNumericallyTrivialOver k sX π
        (∑ j : Fin r, τf Δ' j • (A j.succ).toRDivisor - (Δ' - Δn)) := by
      have h := isNumericallyTrivialOver_sum_smul_aux (f := π) PP (fun P => -((Δ' - Δn) P))
        (fun P => (Finsupp.single P (1 : ℝ) : RDivisor X) - ∑ j : Fin r, t P j • (A j.succ).toRDivisor)
        (fun P _ => ht P)
      have heq : ∑ j : Fin r, τf Δ' j • (A j.succ).toRDivisor - (Δ' - Δn) =
          ∑ P ∈ PP, (-((Δ' - Δn) P)) •
            ((Finsupp.single P (1 : ℝ) : RDivisor X) - ∑ j : Fin r, t P j • (A j.succ).toRDivisor) := by
        have h2 : ∑ P ∈ PP, (-((Δ' - Δn) P)) •
            ((Finsupp.single P (1 : ℝ) : RDivisor X) -
              ∑ j : Fin r, t P j • (A j.succ).toRDivisor) =
            ∑ P ∈ PP, (Δ' - Δn) P • ∑ j : Fin r, t P j • (A j.succ).toRDivisor -
              ∑ P ∈ PP, (Δ' - Δn) P • (Finsupp.single P (1 : ℝ) : RDivisor X) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun P _ => ?_
          exact neg_smul_sub_aux _ _ _
        rw [h2, ← hNsum, ← hT]
      rw [heq]
      exact h
    have hid : Θ Δ' - Δ' = (1 - (ε : ℝ)) • ((A 0).toRDivisor +
        (δ : ℝ) • ∑ j : Fin r, (A j.succ).toRDivisor - A₁.toRDivisor) +
        (ε : ℝ) • (∑ j : Fin r, τf Δ' j • (A j.succ).toRDivisor - (Δ' - Δn)) := by
      simp only [Θ]
      rw [Fin.sum_univ_succ, hsf0]
      simp only [hsfs]
      exact sub_identity_aux (ε : ℝ) (δ : ℝ) Δ' A₁.toRDivisor Δn (A 0).toRDivisor
        (fun j : Fin r => (A j.succ).toRDivisor) (τf Δ')
    have := isNumericallyTrivialOver_add_smul_aux
      (isNumericallyTrivialOver_smul_aux hX1 (1 - (ε : ℝ))) hX2 (ε : ℝ)
    show IsNumericallyTrivialOver k sX π (Θ Δ' - Δ')
    rw [hid]
    exact this
  refine ⟨Ps, Aflat, β₀, C, Θ, hTPs, hAf0, hAfQ, hAfamp, hβ₀pos, hC0, hAfcoef, hspan', hlip, ?_⟩
  intro Δ' hΔ'
  obtain ⟨hdl, hrd⟩ := hdlt Δ' hΔ'
  obtain ⟨hs1, hs2, hs3⟩ := hcoef Δ' hΔ'
  refine ⟨hnum Δ' hΔ', hdl, hrd, hs1, fun P hP => ?_, ?_⟩
  · rw [DivisorWithCoeffs.coeff_apply]
    exact hs2 P hP
  · intro Q
    change Aflat.toRDivisor Q ≤ (Θ Δ' - ST) Q
    calc Aflat.toRDivisor Q = sf Δ' 0 * ((nn 0 : ℝ)⁻¹ * (H 0 Q : ℝ)) := by
          rw [hAflatP, hsf0]
      _ ≤ (Θ Δ' - ST) Q := hs3 Q

end MMP.BCHM
