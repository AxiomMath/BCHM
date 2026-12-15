module
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.GeneralAmpleMember
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.GeneralAmpleTransfer
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution

/-!
# Special finiteness for every effective relatively ample divisor

Let `n` be a natural number for which special finiteness `BCHM.SpecialFiniteness n` holds. Let
`π : X ⟶ U` be a projective morphism from an `n`-dimensional `ℚ`-factorial normal variety to a
normal projective variety, `V` a rational affine subspace of divisors on `X`, `(X, Δ₀)`
divisorially log terminal, `S` a finite set of prime divisors on `X` with `∑_{P ∈ S} P ≤ Δ₀`, `𝔈` a
finite set of prime divisors, and `A ≥ 0` a `π`-ample `ℚ`-Cartier `ℚ`-divisor on `X`. Then the
conclusion of `BCHM.SpecialFiniteness n` holds for `A` itself, not only for a general ample
`ℚ`-divisor: there are finitely many birational contractions `φᵢ : X ⤏ Yᵢ` over `U` such that for
every weak log canonical model `φ : X ⤏ Y` over `U` of `K_X + S + A + B`, with `Y` `ℚ`-factorial,
`B ∈ V` and `B ≥ 0`, whose exceptional prime divisors all lie in `𝔈` and which does not contract
every component of `S`, some `φ ∘ φᵢ⁻¹` restricts to an isomorphism from an open neighbourhood of
`Supp φᵢ_* S` onto an open neighbourhood of `Supp φ_* S`.

## Main results

* `BCHM.SpecialFiniteness.exists_isBirationalContractionOver_of_isRelativelyAmple`:
  `BCHM.SpecialFiniteness n` applies to every effective `π`-ample `ℚ`-Cartier `ℚ`-divisor.

## Implementation notes

The setting, and the form of the conclusion, are those of `BCHM.SpecialFiniteness`: varieties over
`ℂ` in `Scheme.{0}`, all of them over `ℂ` through `U`, the divisor `S` written `∑_{P ∈ S} P` for a
finite set `S` of prime divisors, and the restriction of `φ ∘ φᵢ⁻¹` to an isomorphism `Oᵢ ≅ O`
written as a factorisation of a representative of `φ` through `Oᵢ`. Log canonicity of
`(X, S + A + B)` is part of `BCHM.RationalMap.IsWeakLogCanonicalModel`. That `A` is `π`-ample is
`Flips.IsRelativelyAmple` applied to its image as an `ℝ`-divisor.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.SpecialFiniteness

open MMP.Mori MMP.Flips

section Aux

universe u

private theorem transformDivisor_mapCoeffs_aux {X' Y' : Scheme.{u}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, RationalMap.transformDivisor_single, RationalMap.transformDivisor_single]
    rcases RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

/-- The birational transform commutes with the passage from integral to real coefficients. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux _ φ D

open Classical in
private theorem coeff_sum_single_aux {Y : Scheme.{u}} (S : Finset (Mori.PrimeDivisor Y))
    (F : Mori.PrimeDivisor Y) :
    DivisorWithCoeffs.coeff (∑ E ∈ S, Finsupp.single E (1 : ℤ) : Divisor Y) F =
      if F ∈ S then 1 else 0 := by
  change (∑ E ∈ S, Finsupp.single E (1 : ℤ)) F = _
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Every finite set of prime divisors of a normal variety over a field of characteristic zero
consists of components of the reduced divisor `G` of a triple. -/
private theorem exists_triple {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : Mori.IsNormalVariety k sX) [IsLocallyNoetherian X]
    [IsNormal X] (F : Finset (Mori.PrimeDivisor X)) :
    ∃ T : BCHM.LogResolutionTriple sX, ∀ P ∈ F, T.G.coeff P ≠ 0 := by
  classical
  set G : Divisor X := ∑ E ∈ F, Finsupp.single E (1 : ℤ) with hG
  have hG01 : MMP.Intersection.IsReducedEffective G := fun P => by
    rw [hG, coeff_sum_single_aux]
    split_ifs <;> simp
  have hbd : IsBoundary (Divisor.toRDivisor G) := fun E => by
    have h := hG01 E
    rw [Divisor.coeff_toRDivisor]
    rcases h with h | h <;> rw [h] <;> simp
  obtain ⟨Y, f, hlr, -⟩ := exists_isLogResolution_isProjectiveMorphism sX hX
    (Divisor.toRDivisor G) hbd
  have hlr' := hlr
  obtain ⟨-, -, -, -, hf, G', -, hiff, hsnc⟩ := hlr
  refine ⟨⟨Y, f, G', G, hG01, hlr', hsnc, fun P hP => (hiff P).2 (Or.inr hP), ?_⟩, ?_⟩
  · intro hf' P hP
    refine (hiff P).2 (Or.inl ?_)
    change (RationalMap.transformDivisor _ (Divisor.toRDivisor G)).coeff P ≠ 0
    rw [transformDivisor_toRDivisor_aux, Divisor.coeff_toRDivisor]
    exact_mod_cast hP
  · intro P hP
    change G.coeff P ≠ 0
    rw [hG, coeff_sum_single_aux, if_pos hP]
    exact one_ne_zero

end Aux

/-- **Special finiteness applies to every effective ample divisor.** If `n : ℕ` is such that
`BCHM.SpecialFiniteness n` holds, `π : X ⟶ U` is a projective morphism from an `n`-dimensional
`ℚ`-factorial normal variety to a normal projective variety, `V` is a rational affine subspace,
`(X, Δ₀)` is divisorially log terminal, `S` is a finite set of prime divisors with
`∑_{P ∈ S} P ≤ Δ₀`, `𝔈` is a finite set of prime divisors and `A` is an effective `π`-ample
`ℚ`-Cartier `ℚ`-divisor, then there are finitely many birational contractions `φᵢ : X ⤏ Yᵢ` over
`U` onto normal varieties such that, whenever `φ : X ⤏ Y` is a weak log canonical model of
`K_X + S + A + B` over `U` with `Y` `ℚ`-factorial, `B ∈ V`, `B ≥ 0`, every `φ`-exceptional prime
divisor in `𝔈` and `φ_* P ≠ 0` for some `P ∈ S`, there are `i` and opens `Oᵢ ⊇ Supp φᵢ_* S` of `Yᵢ`
and `O ⊇ Supp φ_* S` of `Y` such that `φ ∘ φᵢ⁻¹` restricts to an isomorphism `Oᵢ ≅ O`. -/
@[mmp "lem_bsl_b_any_ample"]
public theorem exists_isBirationalContractionOver_of_isRelativelyAmple {n : ℕ}
    (hB : SpecialFiniteness n) {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)}
    (hUp : Mori.IsProjectiveVariety ℂ sU) (hUn : Mori.IsNormalVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hXq : Fourfold.IsQFactorial sX) (hXn : topologicalKrullDim X = n)
    {π : X ⟶ U} (hπ : IsGrothendieckProjective π) (hπU : π ≫ sU = sX)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {S : Finset (Mori.PrimeDivisor X)} {Δ₀ : RDivisor X} (hΔ₀ : IsDivisoriallyLogTerminal sX Δ₀)
    (hSΔ₀ : ∑ P ∈ S, Finsupp.single P (1 : ℝ) ≤ Δ₀) (𝔈 : Finset (Mori.PrimeDivisor X))
    {A : QDivisor X} (hA₀ : 0 ≤ A) (hAq : A.IsQCartier)
    (hAπ : IsRelativelyAmple π (QDivisor.toRDivisor A)) :
    ∃ (N : ℕ) (Y : Fin N → Scheme.{0}) (πY : ∀ i, Y i ⟶ U) (φ : ∀ i, X.RationalMap (Y i)),
      (∀ i, BCHM.RationalMap.IsBirationalContractionOver π (πY i) (φ i) ∧
        Mori.IsNormalVariety ℂ (πY i ≫ sU)) ∧
      ∀ (Y' : Scheme.{0}) (sY : Y' ⟶ Spec (.of ℂ)) [IsLocallyNoetherian Y'] [IsNormal Y']
        (πY' : Y' ⟶ U) (ψ : X.RationalMap Y') (K : Divisor X) (B : RDivisor X),
        πY' ≫ sU = sY → Fourfold.IsQFactorial sY → B ∈ V → 0 ≤ B →
        BCHM.RationalMap.IsWeakLogCanonicalModel sX sY π πY' n K
          (∑ P ∈ S, Finsupp.single P (1 : ℝ) + QDivisor.toRDivisor A + B) ψ →
        (∀ P : Mori.PrimeDivisor X,
          Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) = 0 → P ∈ 𝔈) →
        (∃ P ∈ S, Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) ≠ 0) →
        ∃ (i : Fin N) (Oi : (Y i).Opens) (O : Y'.Opens) (ι : Oi.toScheme ≅ O.toScheme),
          ((Mori.RationalMap.transformDivisor (φ i)
              (∑ P ∈ S, Finsupp.single P (1 : ℝ))).supp : Set (Y i)) ⊆ Oi ∧
          ((Mori.RationalMap.transformDivisor ψ
              (∑ P ∈ S, Finsupp.single P (1 : ℝ))).supp : Set Y') ⊆ O ∧
          ∃ (g : X.PartialMap (Y i)) (a : g.domain.toScheme ⟶ Oi.toScheme),
            g.toRationalMap = φ i ∧ a ≫ Oi.ι = g.hom ∧
            (Scheme.PartialMap.mk g.domain g.dense_domain (a ≫ ι.hom ≫ O.ι)).toRationalMap =
              ψ := by
  classical
  obtain ⟨p, D₀, D, hVeq⟩ := hV
  haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  haveI : IsNormal U := hUn.2
  haveI hXp : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hUp hπ hπU
  have hXn' : Mori.IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  obtain ⟨T, hT⟩ := exists_triple hXn'
    (S ∪ D₀.support ∪ Finset.univ.biUnion fun i => (D i).support)
  obtain ⟨C', hC'𝒜, hC'gen, hC'lin⟩ :=
    BCHM.ContainsGeneralAmple.exists_mem_isGeneralAmpleDivisor
      (hB U sU hUp hUn X sX hXq hXn π hπ hπU V ⟨p, D₀, D, hVeq⟩ S Δ₀ hΔ₀ hSΔ₀ 𝔈)
      hUp hπ hπU (fun _ : Unit => T) hAq hAπ
  obtain ⟨N, Y, πY, φ, hφ1, hφ2⟩ := hC'𝒜
  refine ⟨N, Y, πY, φ, hφ1, ?_⟩
  intro Y' sY _ _ πY' ψ K B hπY' hq hBV hB0 hwlc hexc hnc
  refine hφ2 Y' sY πY' ψ K B hπY' hq hBV hB0 ?_ hexc hnc
  set Θ : RDivisor X := ∑ P ∈ S, Finsupp.single P (1 : ℝ) + B with hΘ
  have hΘ0 : Θ.IsEffective := by
    refine DivisorWithCoeffs.isEffective_iff_nonneg.mpr (add_nonneg ?_ hB0)
    exact Finset.sum_nonneg fun P _ => Finsupp.single_nonneg.2 zero_le_one
  have hΘG : ∀ P : Mori.PrimeDivisor X, Θ.coeff P ≠ 0 → T.G.coeff P ≠ 0 := by
    intro P hP hGP
    apply hP
    have hPF : P ∉ S ∪ D₀.support ∪ Finset.univ.biUnion fun i => (D i).support :=
      fun h => hT P h hGP
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists, Finsupp.mem_support_iff, not_not] at hPF
    obtain ⟨⟨hPS, hP0⟩, hPD⟩ := hPF
    have hBP : B P = 0 := by
      have hBmem : B ∈ Set.range _ := hVeq ▸ hBV
      obtain ⟨t, rfl⟩ := hBmem
      simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply]
      have hc : ∀ E : QDivisor X, E P = 0 → (QDivisor.toRDivisor E) P = 0 := fun E h => by
        have h1 := QDivisor.coeff_toRDivisor E P
        rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply, h] at h1
        simpa using h1
      rw [hc D₀ hP0, zero_add]
      exact Finset.sum_eq_zero fun i _ => by rw [hc (D i) (hPD i), smul_zero]
    rw [DivisorWithCoeffs.coeff_apply, hΘ, Finsupp.add_apply, hBP, add_zero,
      Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun P' hP' => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hPS hP'
  have hrev : RDivisor.QLinearlyEquivalentOver π (QDivisor.toRDivisor A)
      (QDivisor.toRDivisor C') := by
    obtain ⟨k₀, l, r, φ', s, L, hL, e⟩ := hC'lin
    refine ⟨k₀, l, fun i => -(r i), φ', fun i => -(s i), L, hL, ?_⟩
    have key : QDivisor.toRDivisor A - QDivisor.toRDivisor C' =
        -(QDivisor.toRDivisor C' - QDivisor.toRDivisor A) := by abel
    rw [key, e]
    simp only [Rat.cast_neg, neg_smul, Finset.sum_neg_distrib, neg_add]
  have hA₀' : A.IsEffective := DivisorWithCoeffs.isEffective_iff_nonneg.mpr hA₀
  have e1 : ∑ P ∈ S, Finsupp.single P (1 : ℝ) + QDivisor.toRDivisor A + B =
      Θ + QDivisor.toRDivisor A := by rw [hΘ]; abel
  have e2 : ∑ P ∈ S, Finsupp.single P (1 : ℝ) + QDivisor.toRDivisor C' + B =
      Θ + QDivisor.toRDivisor C' := by rw [hΘ]; abel
  rw [e1] at hwlc
  rw [e2]
  exact (BCHM.IsGeneralAmpleDivisor.isLogCanonical_and_isWeakLogCanonicalModel hUp hπ hπU
    hC'gen hA₀' hAq hrev hΘ0 () hΘG hwlc.isLogCanonical).2 sY πY' ψ hwlc

end MMP.BCHM.SpecialFiniteness
