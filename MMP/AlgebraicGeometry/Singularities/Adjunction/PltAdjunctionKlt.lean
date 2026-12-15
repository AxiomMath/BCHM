module
public import MMP.AlgebraicGeometry.Singularities.Pair.PurelyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentPushforward
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentEffective
public import MMP.AlgebraicGeometry.Singularities.KltOneResolution
public import MMP.AlgebraicGeometry.Divisor.SmoothDivisorRestriction
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Adjunction from a plt pair gives a klt pair

Let `(X, Δ)` be a purely log terminal pair over a field of characteristic zero whose round-down
`⌊Δ⌋ = S` is a prime divisor, and suppose that `S` is normal. Let `Θ = Diff_S(Δ - S)` be the
different of `Δ - S` on `S`, so that `(K_X + Δ)|_S = K_S + Θ`. Then `(S, Θ)` is Kawamata log
terminal.

## Main results

* `IsPurelyLogTerminal.isKawamataLogTerminal_of_isFormIndependentDifferent`: the different of a plt
  pair on the normal component of its round-down is a klt boundary.

## Implementation notes

The divisor `S` is given by a closed immersion `j : S ⟶ X` whose image is the support of the
prime divisor `P` of `X`; the hypothesis `⌊Δ⌋ = S` reads `⌊Δ⌋ = 1 · P`, and `Δ - S` is
`Δ - 1 · P`. The different is `RDivisor.IsFormIndependentDifferent`, computed with forms of degree
`n + 1` on `X` and `n` on `S`, where `dim X = n + 1`. Kawamata log terminality
(`Flips.IsKawamataLogTerminal`) is stated with an explicit canonical divisor; the conclusion holds
for every canonical divisor `K_S` of `S`. The statement is made over any field of characteristic
zero, where log resolutions exist, and not only over `ℂ`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*, J. Amer. Math. Soc. 23 (2010), §3.3
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

section Aux

/-- A closed immersion whose image is a prime divisor sends the generic point to that of the
divisor. -/
private theorem map_genericPoint_eq_of_range {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral S] (j : S ⟶ X) (P : Mori.PrimeDivisor X)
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

/-- **A model adapted to a finite set of prime divisors.** A normal variety `X` over a field of
characteristic zero has a projective birational morphism `f : Y ⟶ X` from a smooth variety, a
prime divisor `Q` of `Y` which is the strict transform of a prime divisor `P` among the finitely
many `D`, and a finite set `s` of prime divisors of `Y` forming an snc divisor and containing
every prime divisor whose generic point lies in `Ex(f)` or over a member of `D`. -/
private theorem exists_adapted_model {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) (D : Finset (Mori.PrimeDivisor X))
    (P : Mori.PrimeDivisor X) (hPD : P ∈ D) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (Q : Mori.PrimeDivisor Y) (s : Finset (Mori.PrimeDivisor Y)),
      IsProper f ∧ IsNormalVariety k (f ≫ sX) ∧ IsBirationalMorphism f ∧
      IsSmoothScheme (f ≫ sX) ∧ f Q.genericPoint = P.genericPoint ∧
      Smooth (Q.idealSheaf.subschemeι ≫ f ≫ sX) ∧
      DivisorWithCoeffs.IsSNC (f ≫ sX) (∑ E ∈ s, Finsupp.single E (1 : ℤ)) ∧ Q ∈ s ∧
      (∀ E : Mori.PrimeDivisor Y, (E.genericPoint ∈ (exceptionalSet f : Set Y) ∨
        f E.genericPoint ∈ (D.sup fun E => (E.idealSheaf.support : Set X))) → E ∈ s) ∧
      IsPureCodimOne (exceptionalSet f) := by
  classical
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsNormal X := hX.2
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  obtain ⟨Y, f, hres, hpure, hsnc, -⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hX D
  haveI : MMP.Mori.IsVariety k (f ≫ sX) := hres.isVariety_source
  haveI : LocallyOfFiniteType (f ≫ sX) := hres.isVariety_source.toLocallyOfFiniteType
  haveI : IsProper f := hres.isProjective.isProper
  have hsr : IsSmoothResolution sX f :=
    ⟨inferInstance, hres.isBirationalMorphism, hres.isSmoothScheme⟩
  haveI : IsIntegral Y := hsr.isIntegral
  haveI : IsNormal Y := hsr.isNormal
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  have hWn : IsNormalVariety k (f ≫ sX) := (hsr.isNormalVariety hX).1
  have hb : IsBirationalMorphism f := hres.isBirationalMorphism
  have hsm : IsSmoothScheme (f ≫ sX) := hres.isSmoothScheme
  haveI : CompactSpace Y := haveI := hres.isVariety_source.toQuasiCompact
    QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  obtain ⟨E, hE, -, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hWn hb P
  set Z : TopologicalSpace.Closeds Y := ⟨_, hsnc.1⟩ with hZ
  have hPP : ∀ {W : Scheme.{u}} (R : Mori.PrimeDivisor W), R.genericPoint ∈ (R.support : Set W) :=
    fun R => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hEZ : E.genericPoint ∈ (Z : Set Y) := by
    right
    change f E.genericPoint ∈ (D.sup fun E => (E.idealSheaf.support : Set X))
    rw [hE]
    rw [Finset.sup_set_eq_biUnion]
    exact Set.mem_iUnion₂.mpr ⟨P, hPD, hPP P⟩
  obtain ⟨s, hs, hsncs⟩ : ∃ s : Finset (Mori.PrimeDivisor Y),
      (⋃ E ∈ s, (E.support : Set Y)) = (Z : Set Y) ∧
        DivisorWithCoeffs.IsSNC (f ≫ sX) (∑ E ∈ s, Finsupp.single E (1 : ℤ)) := by
    rcases MMP.ProgramBaseChange.isSNCSubset_of_isSNCClosedSubset hsm (S := Z) hsnc with
      hbot | h'
    · exfalso
      have h' := hEZ
      rw [hbot] at h'
      exact h'
    · exact h'
  have hkey : ∀ R : Mori.PrimeDivisor Y, R.genericPoint ∈ (Z : Set Y) → R ∈ s := by
    intro R hR
    rw [← hs] at hR
    obtain ⟨F, hFs, hF⟩ := Set.mem_iUnion₂.1 hR
    rw [← MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hF]
    exact hFs
  refine ⟨Y, f, E, s, inferInstance, hWn, hb, hsm, hE, ?_, hsncs, hkey E hEZ, ?_, hpure⟩
  · have hmem : E ∈ (∑ E ∈ s, Finsupp.single E (1 : ℤ) : Divisor Y).support := by
      rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply]
      simp [Finsupp.single_apply, hkey E hEZ]
    have h := MMP.Fourfold.smooth_iSup_idealSheaf_of_isSNC (f ≫ sX) hsncs {E}
      (Finset.singleton_subset_iff.2 hmem)
    rwa [show (⨆ F ∈ ({E} : Finset (Mori.PrimeDivisor Y)), F.idealSheaf) = E.idealSheaf by simp] at h
  · exact fun R hR => hkey R hR

/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
private theorem toPluriForms_ne_zero_aux {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {ω : RationalTopForms sX n} (hω : ω ≠ 0) :
    ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''

/-- The pull-back `div_Y(f^*ω)` of a nonzero rational form is a canonical divisor of `Y`. -/
private theorem isCanonicalDivisor_divisorOfForm_pullback' {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sX n)
    (f : Y ⟶ X) [IsProper f] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) :
    (divisorOfForm (pullbackRationalPluriForms sX f ω)).IsCanonicalDivisor (f ≫ sX) n := by
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hX.1
    haveI := hY.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hf).symm.trans
      hn
  have hσ0 := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective hd hω
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (f ≫ sX) hY hnY
  exact hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hY hK₀ hσ0)

/-- **The crepant coefficients of a plt pair along exceptional divisors are `< 1`.** -/
private theorem crepant_coeff_lt_one_of_exceptional {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {Δ : RDivisor X} (hΔ : IsPurelyLogTerminal sX Δ)
    {f : Y ⟶ X} [IsProper f] [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    {σ : RationalTopForms sX n} {Γ : RDivisor Y} (hΓ : MMP.Flips.IsCrepantBoundaryWith sX f σ Δ Γ)
    (E : Mori.PrimeDivisor Y) (hE : MMP.Flips.IsExceptionalPrimeDivisor sX f E) :
    Γ.coeff E < 1 := by
  have hX := hΔ.isNormalVariety
  obtain ⟨hn, hσ0, hpb⟩ := hΓ
  have hω0 : σ.toPluriForms sX ≠ 0 := toPluriForms_ne_zero_aux hσ0
  have hK : (divisorOfForm (σ.toPluriForms sX)).IsCanonicalDivisor sX n :=
    MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor hX hn hσ0
  have hKΔ : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm (σ.toPluriForms sX)) + Δ) := by
    obtain ⟨m', r', L, L', hLc, heq, -, -⟩ := hpb
    refine ⟨m', r', L, hLc, ?_⟩
    have heq' : Divisor.toRDivisor (divisorOfForm (σ.toPluriForms sX)) + Δ =
      ∑ j, r' j • Divisor.toRDivisor (L j) := heq
    rw [heq']
    simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]
  have hKY := isCanonicalDivisor_divisorOfForm_pullback' hX hω0 hK f hY hf
  have hσY := MMP.Fourfold.SNCWeight.SNCModel.pullbackRationalPluriForms_ne_zero' f
    hf.functionFieldMap_bijective
    (toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn) hω0
  have hKDY : MMP.Flips.IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) +
        Γ) := by
    obtain ⟨m', r', L, L', hLc, -, hpb', heq⟩ := hpb
    refine ⟨m', r', L', fun j => (hpb' j).2.isCartier (hLc j), ?_⟩
    rw [heq]
    simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]
  let ER : MMP.Flips.ProperDivisorOver k (f ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor k hY E, (inferInstance : IsProper (𝟙 Y))⟩
  have hER : ER.valuation = E.divisorialValuation := Valuation.ext fun φ => by
    change E.divisorialValuation (functionFieldMap (𝟙 Y) φ) = _
    rw [functionFieldMap_id_apply]
  have h1 := MMP.Flips.isDiscrepancy_divisorialValuation hY _ hσY hKY hKDY E
  rw [← hER] at h1
  have h2 := (MMP.Flips.isDiscrepancy_comap_functionFieldMap_iff hX hω0 hK hKΔ f hY hf hpb hKY ER
    _).mpr h1
  have h3 : MMP.Flips.IsLogDiscrepancy sX n (divisorOfForm (σ.toPluriForms sX)) Δ
      (ER.valuation.comap (functionFieldMap f)) (1 + -Γ.coeff E) := ⟨_, h2, rfl⟩
  obtain ⟨hY', hf', hp', hexc⟩ := hE
  have hv : (MMP.Flips.ProperDivisorOver.mk ⟨Y, f, hY', hf', E⟩ hp').valuation =
      ER.valuation.comap (functionFieldMap f) := by
    rw [hER]; rfl
  rw [← hv] at h3
  have h4 := hΔ.logDiscrepancy_pos n (divisorOfForm (σ.toPluriForms sX))
    (MMP.Flips.ProperDivisorOver.mk ⟨Y, f, hY', hf', E⟩ hp') hexc _ h3
  linarith

/-- A prime divisor exceptional over `X` has its generic point in `Ex(f)`. -/
private theorem genericPoint_mem_exceptionalSet' {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X} [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {E : Mori.PrimeDivisor Y}
    (h : MMP.Flips.IsExceptionalPrimeDivisor sX f E) :
    E.genericPoint ∈ (exceptionalSet f : Set Y) := by
  haveI := hY.2
  haveI := hY.1.toIsIntegral
  haveI := hX.1.toIsIntegral
  have h2 := (Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight
    hX hY hf E).mp h
  by_contra hmem
  have hV : f E.genericPoint ∈ biregularLocus f := by
    by_contra hV
    exact hmem (mem_exceptionalSet.mpr hV)
  rw [MMP.Positivity.coheight_map_of_mem_biregularLocus f hV, E.coheight_genericPoint] at h2
  exact absurd h2 (by decide)

/-- **The crepant coefficients of a plt pair.** Let `(X, Δ)` be a plt pair with `⌊Δ⌋ = P`, and
`Γ` the crepant boundary along a proper birational model `f : Y ⟶ X`. Every prime divisor `E` of
`Y` other than the strict transform `Q` of `P` has `coeff_E Γ < 1`, and if `coeff_E Γ ≠ 0` then
`E` is exceptional or lies over a component of `Δ`. -/
private theorem crepant_coeff_spec {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {Δ : RDivisor X} (hΔ : IsPurelyLogTerminal sX Δ)
    {P : Mori.PrimeDivisor X} (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single P 1)
    {f : Y ⟶ X} [IsProper f] [IsDominant f] [LocallyOfFiniteType (f ≫ sX)]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) {n : ℕ}
    {σ : RationalTopForms sX n} {Γ : RDivisor Y} (hΓ : MMP.Flips.IsCrepantBoundaryWith sX f σ Δ Γ)
    {Q : Mori.PrimeDivisor Y}
    (hQ : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hf) P = some Q)
    (E : Mori.PrimeDivisor Y) :
    (E ≠ Q → Γ.coeff E < 1) ∧
      (Γ.coeff E ≠ 0 → MMP.Flips.IsExceptionalPrimeDivisor sX f E ∨
        ∃ P' : Mori.PrimeDivisor X, Δ.coeff P' ≠ 0 ∧ f E.genericPoint = P'.genericPoint) := by
  classical
  have hX := hΔ.isNormalVariety
  have hn := hΓ.1
  by_cases hE : MMP.Flips.IsExceptionalPrimeDivisor sX f E
  · exact ⟨fun _ => crepant_coeff_lt_one_of_exceptional hΔ hY hf hΓ E hE, fun _ => Or.inl hE⟩
  · obtain ⟨P', hP', -⟩ := MMP.Flips.exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY
      hf hE
    have hE' := MMP.Flips.transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP'
    have hc := MMP.Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY
      hf hΓ hE'
    refine ⟨fun hEQ => ?_, fun hne => Or.inr ⟨P', ?_, hP'⟩⟩
    · rw [hc]
      have hPP : P' ≠ P := by
        rintro rfl
        exact hEQ (Option.some_injective _ (hE'.symm.trans hQ))
      have h0 := congrArg (fun D : Divisor X => D.coeff P') hS
      simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_single_of_ne hPP.symm]
        at h0
      have h1 : ⌊Δ.coeff P'⌋ = 0 := h0
      exact (Int.floor_eq_zero_iff.mp h1).2
    · rwa [hc] at hne

/-- In `Fin n` with `n ≤ 2`, two elements both different from a third are equal. -/
private lemma fin_eq_of_ne_of_ne {n : ℕ} (hn : n ≤ 2) {a b c : Fin n} (ha : a ≠ c)
    (hb : b ≠ c) : a = b := by
  rw [Ne, Fin.ext_iff] at ha hb
  ext
  omega

/-- If `F + ∑_{E ∈ S} E` is snc over any base, with `F ∉ S`, then along every prime divisor `Q`
of `F` the local intersection lengths of the `E ∈ S` sum to at most one. -/
private lemma sum_intersectionLength_le_one' {X Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (f : Y ⟶ X) (F : Mori.PrimeDivisor Y) (S : Finset (Mori.PrimeDivisor Y))
    (hF : F ∉ S)
    (hsnc : DivisorWithCoeffs.IsSNC f (Finsupp.single F (1 : ℤ) + ∑ E ∈ S, Finsupp.single E (1 : ℤ)))
    (Q : Mori.PrimeDivisor F.idealSheaf.subscheme) :
    (∀ E ∈ S, F.idealSheaf.subschemeι Q.genericPoint ∈ E.support →
      E.intersectionLength F.idealSheaf.subschemeι Q = 1) ∧
    ∑ E ∈ S, E.intersectionLength F.idealSheaf.subschemeι Q ≤ 1 ∧
    Order.coheight (F.idealSheaf.subschemeι Q.genericPoint) ≤ 2 := by
  classical
  set ι := F.idealSheaf.subschemeι
  set η := Q.genericPoint with hη
  set y := ι η
  set D : Divisor Y := Finsupp.single F (1 : ℤ) + ∑ E ∈ S, Finsupp.single E (1 : ℤ) with hD
  have hDapp : ∀ E, D E = (if E = F then 1 else 0) + (if E ∈ S then 1 else 0) := by
    intro E; simp [hD, Finsupp.finset_sum_apply, Finsupp.single_apply, eq_comm]
  have hFD : F ∈ D.support := by simp [hDapp, hF]
  have hSD : ∀ E ∈ S, E ∈ D.support := fun E hE => by
    simp [hDapp, hE, ne_of_mem_of_not_mem hE hF]
  have hyF : y ∈ F.support := by
    change y ∈ (F.idealSheaf.support : Set Y)
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨η, rfl⟩
  obtain ⟨n, z, j, hz, hj, hI⟩ := hsnc.2 y
  set φ := (ι.stalkMap η).hom
  have hφs : Function.Surjective φ := ι.stalkMap_surjective η
  have hstalk : ∀ E (h : E ∈ D.support ∧ y ∈ E.support),
      E.idealSheaf.stalkIdeal y = Ideal.span {z (j ⟨E, h⟩)} := by
    intro E h
    rw [Scheme.IdealSheafData.stalkIdeal_eq_stalk]
    exact hI ⟨E, h⟩
  have hker : RingHom.ker φ = Ideal.span {z (j ⟨F, hFD, hyF⟩)} :=
    (Scheme.IdealSheafData.ker_stalkMap_subschemeι F.idealSheaf η).trans
      (hstalk F ⟨hFD, hyF⟩)
  have hdimA : ringKrullDim (F.idealSheaf.subscheme.presheaf.stalk η) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, hη,
      AlgebraicGeometry.PrimeDivisor.coheight_genericPoint]; rfl
  have hmemB : ∀ i, z i ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk y) := fun i =>
    hz.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  have hn : n ≤ 2 := by
    have h1 := Ideal.height_le_ringKrullDim_quotient_add_one
      (p := IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (hmemB (j ⟨F, hFD, hyF⟩))
    rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hz.2, ← hker,
      ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφs), hdimA,
      one_add_one_eq_two] at h1
    exact_mod_cast h1
  have hjne : ∀ E (h : E ∈ D.support ∧ y ∈ E.support), E ≠ F →
      j ⟨E, h⟩ ≠ j ⟨F, hFD, hyF⟩ := fun _ _ hEF hjj => hEF (congrArg Subtype.val (hj hjj))
  have hlen : ∀ E ∈ S, y ∈ E.support → E.intersectionLength ι Q = 1 := by
    intro E hE hyE
    have hEF : E ≠ F := ne_of_mem_of_not_mem hE hF
    set i0 := j ⟨E, hSD E hE, hyE⟩
    set iF := j ⟨F, hFD, hyF⟩
    have hi : i0 ≠ iF := hjne E _ hEF
    have hmax : (E.idealSheaf.stalkIdeal (ι η)).map φ =
        IsLocalRing.maximalIdeal (F.idealSheaf.subscheme.presheaf.stalk η) := by
      rw [hstalk E ⟨hSD E hE, hyE⟩, Ideal.map_span, Set.image_singleton]
      apply le_antisymm
      · rw [Ideal.span_le, Set.singleton_subset_iff, ←
          IsLocalRing.map_maximalIdeal_of_surjective φ hφs]
        exact Ideal.mem_map_of_mem _ (hmemB i0)
      · rw [← IsLocalRing.map_maximalIdeal_of_surjective φ hφs, ← hz.1, Ideal.map_span,
          Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        by_cases hiF : i = iF
        · have : z i ∈ RingHom.ker φ := hker ▸ hiF ▸ Ideal.mem_span_singleton_self _
          rw [RingHom.mem_ker.mp this]
          exact Ideal.zero_mem _
        · rw [fin_eq_of_ne_of_ne hn hiF hi]
          exact Ideal.mem_span_singleton_self _
    have h1 : Module.length (F.idealSheaf.subscheme.presheaf.stalk η)
        ((F.idealSheaf.subscheme.presheaf.stalk η) ⧸
          (E.idealSheaf.stalkIdeal (ι η)).map φ) = 1 := by
      rw [Module.length_eq_one_iff, hmax, isSimpleModule_iff_isCoatom]
      exact (IsLocalRing.maximalIdeal.isMaximal _).out
    unfold Mori.PrimeDivisor.intersectionLength
    rw [h1]
    rfl
  have hzero : ∀ E ∈ S, y ∉ E.support → E.intersectionLength ι Q = 0 := fun E _ h =>
    Mori.PrimeDivisor.intersectionLength_eq_zero_of_notMem ι E h
  have hcard : (S.filter fun E => y ∈ E.support).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact congrArg Subtype.val (hj (fin_eq_of_ne_of_ne hn
      (hjne a ⟨hSD a ha.1, ha.2⟩ (ne_of_mem_of_not_mem ha.1 hF))
      (hjne b ⟨hSD b hb.1, hb.2⟩ (ne_of_mem_of_not_mem hb.1 hF))))
  have hcoh : Order.coheight y ≤ 2 := by
    have h : ((Order.coheight y : ℕ∞) : WithBot ℕ∞) = (n : WithBot ℕ∞) := by
      rw [← ringKrullDim_stalk_eq_coheight y, hz.2]
    have h' : Order.coheight y = n := by exact_mod_cast h
    rw [h']
    exact_mod_cast hn
  refine ⟨hlen, ?_, hcoh⟩
  calc ∑ E ∈ S, E.intersectionLength ι Q
      = ∑ E ∈ S.filter fun E => y ∈ E.support, E.intersectionLength ι Q := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun E hE => ?_
        split_ifs with h
        · rfl
        · exact hzero E hE h
    _ ≤ (S.filter fun E => y ∈ E.support).card • 1 :=
        Finset.sum_le_card_nsmul _ _ _ fun E hE => by
          rw [Finset.mem_filter] at hE; exact (hlen E hE.1 hE.2).le
    _ ≤ 1 := by simpa using hcard

/-- In a domain, a nonzero prime contained in a prime of height one is equal to it. -/
private lemma eq_of_le_of_height_eq_one' {A : Type*} [CommRing A] [IsDomain A] {I q : Ideal A}
    [I.IsPrime] [q.IsPrime] (hI : I ≠ ⊥) (hle : I ≤ q) (hq : q.height = 1) : I = q := by
  by_contra hne
  have : q.FiniteHeight := Ideal.finiteHeight_iff_lt.mpr (Or.inr (by rw [hq]; simp))
  have h1 := Ideal.height_strict_mono_of_isPrime_of_isPrime (lt_of_le_of_ne hle hne)
  rw [hq, ENat.lt_one_iff_eq_zero, Ideal.height_eq_zero_iff_eq_bot] at h1
  exact hI h1

/-- Let `J` be an ideal sheaf contained in the ideal of a prime divisor `P`, and `y ∈ P` a point
at which `J` is cut out by a member of a regular system of parameters. Then `P` and `J` have the
same ideal at `y`. -/
private lemma stalk_idealSheaf_eq_of_le' {X : Scheme.{u}} [IsLocallyNoetherian X]
    (P : Mori.PrimeDivisor X) {J : X.IdealSheafData} (hle : J ≤ P.idealSheaf) {y : X}
    (hy : y ∈ P.support) {m : ℕ} {w : Fin m → X.presheaf.stalk y}
    (hw : IsRegularSystemOfParameters w) (j0 : Fin m)
    (hst : AlgebraicGeometry.IdealSheafData.stalk J y = Ideal.span {w j0}) :
    AlgebraicGeometry.IdealSheafData.stalk P.idealSheaf y =
      AlgebraicGeometry.IdealSheafData.stalk J y := by
  obtain ⟨q, -, hPq, hq1⟩ := MMP.Intersection.exists_stalk_idealSheaf_eq_of_mem_support P hy
  have := isRegularLocalRing_of_isRegularSystemOfParameters hw
  have := IsRegularLocalRing.isDomain (X.presheaf.stalk y)
  have := MMP.Resolution.isPrime_span_singleton_of_isRegularSystemOfParameters hw j0
  rw [hPq, hst]
  refine (eq_of_le_of_height_eq_one' ?_ ?_ hq1).symm
  · rw [Ne, Ideal.span_singleton_eq_bot]
    exact MMP.Resolution.ne_zero_of_isRegularSystemOfParameters hw j0
  · rw [← hst, ← hPq]
    exact MMP.Resolution.stalk_le_stalk_of_le hle y

/-- **Restriction of an snc divisor to a component is snc**, over any field: let `Y` be a smooth
variety and `F` a prime divisor not in the finite set `D` of prime divisors, such that
`F + ∑_{E ∈ D} E` is snc. Then `(∑_{E ∈ D} E)|_F` is an snc divisor on `F`, all of whose
nonzero coefficients equal `1`. -/
private theorem isSNC_restrictPrimeDivisor_sum_single' {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sY] [Smooth sY]
    (F : Mori.PrimeDivisor Y) (D : Finset (Mori.PrimeDivisor Y)) (hF : F ∉ D)
    (hsnc : DivisorWithCoeffs.IsSNC sY
      (Finsupp.single F (1 : ℤ) + ∑ E ∈ D, Finsupp.single E (1 : ℤ))) :
    DivisorWithCoeffs.IsSNC (F.idealSheaf.subschemeι ≫ sY)
        (DivisorWithCoeffs.restrictPrimeDivisor (∑ E ∈ D, Finsupp.single E (1 : ℤ)) F) ∧
      ∀ P ∈ (DivisorWithCoeffs.restrictPrimeDivisor
          (∑ E ∈ D, Finsupp.single E (1 : ℤ)) F).support,
        DivisorWithCoeffs.coeff (DivisorWithCoeffs.restrictPrimeDivisor
          (∑ E ∈ D, Finsupp.single E (1 : ℤ)) F) P = 1 := by
  classical
  obtain ⟨_, _, _, _⟩ := (isVariety_iff k sY).mp ‹_›
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have : AlgebraicGeometry.IsNoetherian Y := {}
  set ι := F.idealSheaf.subschemeι
  set T : Divisor Y := ∑ E ∈ D, Finsupp.single E (1 : ℤ) with hT
  have hTapp : ∀ E, T E = if E ∈ D then 1 else 0 := by
    intro E
    simp [hT, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hTF : T.coeff F = 0 := by
    change T F = 0
    rw [hTapp, if_neg hF]
  have hTsupp : T.support ⊆ D := by
    intro E hE
    rw [Finsupp.mem_support_iff, hTapp] at hE
    by_contra h
    exact hE (if_neg h)
  have hcoeff : ∀ Q, (DivisorWithCoeffs.restrictPrimeDivisor T F).coeff Q =
      ∑ E ∈ D, (E.intersectionLength ι Q : ℤ) := by
    intro Q
    rw [DivisorWithCoeffs.coeff_restrictPrimeDivisor _ F hTF Q,
      Finsupp.sum_of_support_subset _ hTsupp _ (fun _ _ => smul_zero _)]
    refine Finset.sum_congr rfl fun E hE => ?_
    rw [hTapp, if_pos hE, nsmul_eq_mul, mul_one]
  have hexE : ∀ P ∈ (DivisorWithCoeffs.restrictPrimeDivisor T F).support,
      ∃ E ∈ D, ι P.genericPoint ∈ E.support := by
    intro P hP
    have hP' : (DivisorWithCoeffs.restrictPrimeDivisor T F).coeff P ≠ 0 :=
      Finsupp.mem_support_iff.mp hP
    rw [hcoeff] at hP'
    obtain ⟨E, hE, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hP'
    refine ⟨E, hE, ?_⟩
    by_contra h
    exact hne (by rw [Mori.PrimeDivisor.intersectionLength_eq_zero_of_notMem ι E h]; rfl)
  refine ⟨?_, fun P hP => ?_⟩
  swap
  · have hle : ∑ E ∈ D, E.intersectionLength ι P ≤ 1 :=
      (sum_intersectionLength_le_one' sY F D hF hsnc P).2.1
    have hP' : (DivisorWithCoeffs.restrictPrimeDivisor T F).coeff P ≠ 0 :=
      Finsupp.mem_support_iff.mp hP
    rw [hcoeff, ← Nat.cast_sum] at hP' ⊢
    have h0 : ∑ E ∈ D, E.intersectionLength ι P ≠ 0 := by exact_mod_cast hP'
    have h1 : ∑ E ∈ D, E.intersectionLength ι P = 1 := by omega
    rw [h1, Nat.cast_one]
  have hDapp : ∀ E, (Finsupp.single F (1 : ℤ) + T) E =
      (if E = F then 1 else 0) + (if E ∈ D then 1 else 0) := by
    intro E; rw [Finsupp.add_apply, hTapp, Finsupp.single_apply]; simp [eq_comm]
  have hFD : F ∈ (Finsupp.single F (1 : ℤ) + T).support := by
    rw [Finsupp.mem_support_iff, hDapp, if_pos rfl, if_neg hF]; exact one_ne_zero
  have hSD : ∀ E ∈ D, E ∈ (Finsupp.single F (1 : ℤ) + T).support := by
    intro E hE
    rw [Finsupp.mem_support_iff, hDapp, if_pos hE, if_neg (fun h : E = F => hF (h ▸ hE))]
    exact one_ne_zero
  let Efam : D → Y.IdealSheafData := fun E => E.1.idealSheaf
  have hZ : MMP.Resolution.HasSNCWith Efam F.idealSheaf := by
    intro x hx
    obtain ⟨n, z, j, hz, hj, hI⟩ := hsnc.2 x
    have hxF : x ∈ F.support := hx
    let c : {i // x ∈ (Efam i).support} → Fin n := fun i => j ⟨i.1.1, hSD i.1.1 i.1.2, i.2⟩
    refine ⟨n, z, c, {j ⟨F, hFD, hxF⟩}, hz, fun i => hI ⟨i.1.1, hSD i.1.1 i.1.2, i.2⟩,
      fun a b hab => ?_, ?_⟩
    · have := congrArg Subtype.val (hj hab)
      exact Subtype.ext (Subtype.ext this)
    · rw [hI ⟨F, hFD, hxF⟩]
      simp
  have hcomp : ∀ i, ∀ W ∈ MMP.Resolution.componentsOf (F.idealSheaf.support : Set Y),
      ¬ W ⊆ (Efam i).support := by
    intro i W hW hWE
    have hcl : (F.idealSheaf.support : Set Y) = closure {F.genericPoint} :=
      AlgebraicGeometry.PrimeDivisor.support_eq_closure F
    have hirr : IsIrreducible (F.idealSheaf.support : Set Y) := by
      rw [hcl]; exact isIrreducible_singleton.closure
    have hW' : Maximal (fun W' : Set Y => IsIrreducible W' ∧ W' ⊆ F.idealSheaf.support) W := hW
    have hWF : W = F.idealSheaf.support := (hW'.eq_of_ge ⟨hirr, le_rfl⟩ hW'.prop.2).symm
    have hmem : F.genericPoint ∈ i.1.support :=
      hWE (by rw [hWF, hcl]; exact subset_closure rfl)
    have hEF := i.1.eq_genericPoint_of_mem_support hmem F.coheight_genericPoint
    have : F = i.1 := AlgebraicGeometry.PrimeDivisor.genericPoint_injective hEF
    exact hF (this ▸ i.2)
  have hcoord := MMP.Resolution.exists_coordinates_comap_subschemeι_of_hasSNCWith hZ hcomp
  have : IsLocallyNoetherian F.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (ι ≫ sY)
  have hDc : ∀ i, ∀ y ∈ ((Efam i).comap ι).support, ∃ (m : ℕ)
      (w : Fin m → F.idealSheaf.subscheme.presheaf.stalk y) (j : Fin m),
        IsRegularSystemOfParameters w ∧
        AlgebraicGeometry.IdealSheafData.stalk ((Efam i).comap ι) y = Ideal.span {w j} := by
    intro i y hy
    obtain ⟨n, z, c, hz, hc, -⟩ := hcoord y
    exact ⟨n, z, c ⟨i, hy⟩, hz, hc ⟨i, hy⟩⟩
  have hmemc : ∀ (P : Mori.PrimeDivisor F.idealSheaf.subscheme) (i : D),
      ι P.genericPoint ∈ i.1.support → ∀ y ∈ P.support, y ∈ ((Efam i).comap ι).support := by
    intro P i hPi y hy
    have hsp : P.genericPoint ⤳ y := by
      rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact hy
    exact hsp.mem_closed ((Efam i).comap ι).support.isClosed
      ((MMP.Resolution.mem_support_comap_iff _ _ _).2 hPi)
  have hkey : ∀ (P : Mori.PrimeDivisor F.idealSheaf.subscheme) (i : D),
      ι P.genericPoint ∈ i.1.support → ∀ y ∈ P.support,
        AlgebraicGeometry.IdealSheafData.stalk P.idealSheaf y =
          AlgebraicGeometry.IdealSheafData.stalk ((Efam i).comap ι) y := by
    intro P i hPi y hy
    obtain ⟨m, w, j0, hw, hst⟩ := hDc i y (hmemc P i hPi y hy)
    refine stalk_idealSheaf_eq_of_le' P ?_ hy hw j0 hst
    rw [← MMP.Intersection.vanishingIdeal_support_idealSheaf P]
    exact Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp fun x hx => hmemc P i hPi x hx
  choose E hED hEP using hexE
  refine ⟨fun P hP => ?_, fun y => ?_⟩
  · refine MMP.Resolution.isSmoothScheme_subscheme_of_stalk_eq_span_parameter (ι ≫ sY)
      P.idealSheaf fun y hy => ?_
    rw [hkey P ⟨E P hP, hED P hP⟩ (hEP P hP) y hy]
    exact hDc _ y (hmemc P _ (hEP P hP) y hy)
  · obtain ⟨m, w, c', hw, hc', hinj⟩ := hcoord y
    refine ⟨m, w, fun P => c' ⟨⟨E P.1 P.2.1, hED _ _⟩, hmemc P.1 _ (hEP _ _) y P.2.2⟩, hw,
      fun P P' h => ?_, fun P => ?_⟩
    · refine Subtype.ext (MMP.Intersection.eq_of_stalk_idealSheaf_eq P.2.2 P'.2.2 ?_)
      rw [hkey P.1 ⟨E P.1 P.2.1, hED _ P.2.1⟩ (hEP P.1 P.2.1) y P.2.2,
        hkey P'.1 ⟨E P'.1 P'.2.1, hED _ P'.2.1⟩ (hEP P'.1 P'.2.1) y P'.2.2]
      exact congrArg (fun i => AlgebraicGeometry.IdealSheafData.stalk ((Efam i).comap ι) y)
        (congrArg Subtype.val (hinj h))
    · rw [hkey P.1 ⟨E P.1 P.2.1, hED _ P.2.1⟩ (hEP P.1 P.2.1) y P.2.2]
      exact hc' ⟨⟨E P.1 P.2.1, hED _ P.2.1⟩, hmemc P.1 _ (hEP P.1 P.2.1) y P.2.2⟩

/-- The `ℝ`-divisor of the integral divisor `E` is `E`. -/
private theorem toRDivisor_single' {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    (E : Mori.PrimeDivisor X) :
    Divisor.toRDivisor (Finsupp.single E (1 : ℤ)) = (Finsupp.single E (1 : ℝ) : RDivisor X) := by
  ext F
  rw [Divisor.coeff_toRDivisor]
  by_cases h : E = F
  · subst h
    simp [DivisorWithCoeffs.coeff_single_self]
  · simp [DivisorWithCoeffs.coeff_single_of_ne h]

/-- **Restriction of a combination of components to a smooth prime divisor.** Let `Y` be a smooth
variety, `Q` a prime divisor with smooth subscheme `T`, and `A` an `ℝ`-divisor supported on a
finite set `s` of prime divisors not containing `Q`. Then `A` has a restriction `Ψ` to `T`, and its
coefficient along a prime divisor `R` of `T` is `∑_{E ∈ s} (E · R) coeff_E A`. -/
private theorem exists_isRestriction_coeff {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsSmoothVariety k sY]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [IsIntegral Y]
    (Q : Mori.PrimeDivisor Y) [Smooth (Q.idealSheaf.subschemeι ≫ sY)]
    [IsLocallyNoetherian Q.idealSheaf.subscheme] [IsNormal Q.idealSheaf.subscheme]
    [IsIntegral Q.idealSheaf.subscheme] [CompactSpace Q.idealSheaf.subscheme]
    (A : RDivisor Y) (s : Finset (Mori.PrimeDivisor Y)) (hQs : Q ∉ s) (hA : A.support ⊆ s) :
    ∃ Ψ : RDivisor Q.idealSheaf.subscheme, A.IsRestriction Q.idealSheaf.subschemeι Q Ψ ∧
      ∀ R : Mori.PrimeDivisor Q.idealSheaf.subscheme, Ψ.coeff R =
        ∑ E ∈ s, (E.intersectionLength Q.idealSheaf.subschemeι R : ℝ) * A.coeff E := by
  classical
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  set ι := Q.idealSheaf.subschemeι
  have hP : Set.range ι.base = (Q.support : Set Y) := Q.idealSheaf.range_subschemeι
  have hsm : IsSmoothScheme sY := (isSmoothScheme_iff sY).mpr inferInstance
  have hsingle : ∀ E ∈ s, ∃ G : RDivisor Q.idealSheaf.subscheme,
      RDivisor.IsRestriction ι Q (Finsupp.single E (1 : ℝ) : RDivisor Y) G ∧
        ∀ R, G.coeff R = (E.intersectionLength ι R : ℝ) := by
    intro E hE
    have hEQ : E ≠ Q := fun h => hQs (h ▸ hE)
    set B : Divisor Y := Finsupp.single E 1 with hB
    have hBQ : B.coeff Q = 0 := by
      rw [hB, DivisorWithCoeffs.coeff_single_of_ne hEQ]
    obtain ⟨hBB, hpb⟩ := Divisor.isPullback_restrictPrimeDivisor k sY Q B hBQ
    have hc := MMP.Fourfold.isCartier_of_isSmoothScheme hsm B
    have hres := (Divisor.IsPullback.isRestriction_toRDivisor_iff hP hc hpb
      (Divisor.toRDivisor (B.restrictPrimeDivisor Q))).mpr rfl
    refine ⟨Divisor.toRDivisor (B.restrictPrimeDivisor Q), ?_, ?_⟩
    · rw [hB, toRDivisor_single'] at hres
      exact hres
    · intro R
      rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_restrictPrimeDivisor B Q hBQ R]
      simp [hB, Finsupp.sum_single_index]
      rfl
  have hkey : ∀ s' : Finset (Mori.PrimeDivisor Y), s' ⊆ s →
      ∃ Ψ : RDivisor Q.idealSheaf.subscheme,
        RDivisor.IsRestriction ι Q (∑ E ∈ s', A.coeff E • (Finsupp.single E (1 : ℝ) : RDivisor Y))
          Ψ ∧
        ∀ R, Ψ.coeff R = ∑ E ∈ s', (E.intersectionLength ι R : ℝ) * A.coeff E := by
    intro s'
    induction s' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨0, ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, by simp, fun i => i.elim0, by simp⟩, fun R => by simp⟩
    | insert E s' hE ih =>
      intro hsub
      obtain ⟨G, hG, hGc⟩ := hsingle E (hsub (Finset.mem_insert_self _ _))
      obtain ⟨Ψ', hΨ', hΨc⟩ := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      refine ⟨A.coeff E • G + (1 : ℝ) • Ψ', ?_, fun R => ?_⟩
      · have := RDivisor.IsRestriction.smul_add_smul hG hΨ' (A.coeff E) 1
        rw [Finset.sum_insert hE]
        simpa only [one_smul] using this
      · rw [Finset.sum_insert hE, one_smul]
        change (A.coeff E • G + Ψ').coeff R = _
        simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, hGc, hΨc, smul_eq_mul]
        ring
  obtain ⟨Ψ, hΨ, hΨc⟩ := hkey s subset_rfl
  have hAeq : A = ∑ E ∈ s, A.coeff E • (Finsupp.single E (1 : ℝ) : RDivisor Y) := by
    ext E'
    change A E' = (∑ E ∈ s, A.coeff E • (Finsupp.single E (1 : ℝ) : RDivisor Y)) E'
    rw [Finsupp.finset_sum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' s E' (fun x => DivisorWithCoeffs.coeff A x)]
    by_cases hE' : E' ∈ s
    · rw [if_pos hE']; rfl
    · have : A E' = 0 := Finsupp.notMem_support_iff.mp fun h => hE' (hA h)
      rw [if_neg hE']; exact this
  exact ⟨Ψ, hAeq ▸ hΨ, hΨc⟩

/-- A combination `∑ ℓ_i c_i` with natural `ℓ_i` of total at most one is zero or one of the `c_j`
with `ℓ_j ≠ 0`. -/
private theorem sum_nat_mul_eq_zero_or {ι : Type*} (s : Finset ι) (ℓ : ι → ℕ) (c : ι → ℝ)
    (hℓ : ∑ i ∈ s, ℓ i ≤ 1) :
    ∑ i ∈ s, (ℓ i : ℝ) * c i = 0 ∨ ∃ j ∈ s, ℓ j ≠ 0 ∧ ∑ i ∈ s, (ℓ i : ℝ) * c i = c j := by
  classical
  by_cases h : ∃ i ∈ s, ℓ i ≠ 0
  · obtain ⟨i, hi, hℓi⟩ := h
    have hother : ∀ j ∈ s, j ≠ i → ℓ j = 0 := by
      intro j hj hji
      have := Finset.add_le_sum (f := ℓ) (fun _ _ => Nat.zero_le _) hi hj (Ne.symm hji)
      omega
    have hfi1 : ℓ i = 1 := by
      have := Finset.single_le_sum (f := ℓ) (fun _ _ => Nat.zero_le _) hi
      omega
    refine Or.inr ⟨i, hi, hℓi, ?_⟩
    rw [Finset.sum_eq_single_of_mem i hi (fun j hj hji => by rw [hother j hj hji]; simp), hfi1]
    simp
  · push Not at h
    left
    exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

/-- The coefficients of the restriction of `∑_{E ∈ s} E` to a prime divisor `F ∉ s` are the sums
`∑_{E ∈ s} (E · Q)` of local intersection lengths. -/
private theorem coeff_restrictPrimeDivisor_sum_single' {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [CompactSpace Y] (s : Finset (Mori.PrimeDivisor Y)) {F : Mori.PrimeDivisor Y} (hF : F ∉ s)
    (Q : Mori.PrimeDivisor F.idealSheaf.subscheme) :
    (DivisorWithCoeffs.restrictPrimeDivisor (∑ E ∈ s, Finsupp.single E (1 : ℤ)) F).coeff Q =
      ∑ E ∈ s, (E.intersectionLength F.idealSheaf.subschemeι Q : ℤ) := by
  classical
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  have h0 : DivisorWithCoeffs.coeff (∑ E ∈ s, Finsupp.single E (1 : ℤ)) F = 0 := by
    rw [DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun E hE => ?_
    rw [Finsupp.single_apply, if_neg]
    exact fun h => hF (h ▸ hE)
  rw [DivisorWithCoeffs.coeff_restrictPrimeDivisor _ _ h0,
    ← Finsupp.sum_finset_sum_index (fun _ => smul_zero _) (fun _ _ _ => smul_add _ _ _)]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [Finsupp.sum_single_index]

open Classical in
/-- **A divisor on the strict transform cut out by a predicate.** Let `Y` be a smooth variety and
`s` a finite set of prime divisors forming an snc divisor, `Q ∈ s`. For every predicate `p` on the
prime divisors `R` of `T = Q` all of whose solutions lie on some other `E ∈ s`, there is a reduced
snc divisor `G` on `T` whose components are exactly the `R` with `p R`. -/
private theorem exists_isSNCDivisor_of_pred {k : Type u} [Field k] [PerfectField k]
    {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [AlgebraicGeometry.IsVariety k sY] [Smooth sY]
    (Q : Mori.PrimeDivisor Y) (s : Finset (Mori.PrimeDivisor Y)) (hQs : Q ∈ s)
    (hsnc : DivisorWithCoeffs.IsSNC sY (∑ E ∈ s, Finsupp.single E (1 : ℤ)))
    (p : Mori.PrimeDivisor Q.idealSheaf.subscheme → Prop)
    (hp : ∀ R, p R → ∃ E ∈ s.erase Q, Q.idealSheaf.subschemeι R.genericPoint ∈ E.support) :
    ∃ G : Divisor Q.idealSheaf.subscheme, (∀ R, G.coeff R = 1 ↔ p R) ∧
      MMP.Flips.IsSNCDivisor (Q.idealSheaf.subschemeι ≫ sY) G := by
  classical
  obtain ⟨_, _, _, _⟩ := (isVariety_iff k sY).mp ‹_›
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  have hQ' : Q ∉ s.erase Q := Finset.notMem_erase Q s
  have hsnc' : DivisorWithCoeffs.IsSNC sY
      (Finsupp.single Q (1 : ℤ) + ∑ E ∈ s.erase Q, Finsupp.single E (1 : ℤ)) := by
    rwa [Finset.add_sum_erase s (fun E => Finsupp.single E (1 : ℤ)) hQs]
  obtain ⟨hW, -⟩ := isSNC_restrictPrimeDivisor_sum_single' sY Q (s.erase Q) hQ' hsnc'
  set W := DivisorWithCoeffs.restrictPrimeDivisor
    (∑ E ∈ s.erase Q, Finsupp.single E (1 : ℤ)) Q with hWdef
  have hmem : ∀ R, p R → R ∈ W.support := by
    intro R hR
    obtain ⟨E, hE, hmemE⟩ := hp R hR
    rw [Finsupp.mem_support_iff]
    change W.coeff R ≠ 0
    rw [hWdef, coeff_restrictPrimeDivisor_sum_single' (s.erase Q) hQ' R]
    have h1 : E.intersectionLength Q.idealSheaf.subschemeι R = 1 :=
      (sum_intersectionLength_le_one' sY Q (s.erase Q) hQ' hsnc' R).1 E hE hmemE
    have : (0 : ℤ) < ∑ E ∈ s.erase Q, (E.intersectionLength Q.idealSheaf.subschemeι R : ℤ) :=
      Finset.sum_pos' (fun _ _ => by positivity) ⟨E, hE, by rw [h1]; norm_num⟩
    exact this.ne'
  have happ : ∀ R, (∑ R' ∈ W.support.filter p, Finsupp.single R' (1 : ℤ)) R =
        if R ∈ W.support.filter p then 1 else 0 := by
    intro R
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  refine ⟨∑ R ∈ W.support.filter p, Finsupp.single R (1 : ℤ), fun R => ?_, ?_⟩
  · change (∑ R' ∈ W.support.filter p, Finsupp.single R' (1 : ℤ)) R = 1 ↔ _
    rw [happ]
    constructor
    · intro h
      by_contra hpR
      rw [if_neg (fun hh => hpR (Finset.mem_filter.mp hh).2)] at h
      exact absurd h (by norm_num)
    · intro hpR
      rw [if_pos (Finset.mem_filter.mpr ⟨hmem R hpR, hpR⟩)]
  · have hsupp : (∑ R ∈ W.support.filter p, Finsupp.single R (1 : ℤ) : Divisor _).support ⊆
        W.support := by
      intro R hR
      rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply] at hR
      by_contra hRW
      apply hR
      refine Finset.sum_eq_zero fun R' hR' => ?_
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact hRW (Finset.mem_filter.mp hR').1
    have hG := hW.of_support_subset hsupp
    refine ⟨fun R => ?_, hG.1, fun x _ => hG.2 x⟩
    change (∑ R' ∈ W.support.filter p, Finsupp.single R' (1 : ℤ)) R = 0 ∨
      (∑ R' ∈ W.support.filter p, Finsupp.single R' (1 : ℤ)) R = 1
    rw [happ]
    by_cases h : R ∈ W.support.filter p
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)

/-- For the `k`-structure of the stalk of the function field, `algebraMap` at the generic point
is the identity. -/
private theorem algebraMap_generic_apply'' {S : Scheme.{u}} [IsIntegral S]
    (b : S.presheaf.stalk (genericPoint S)) :
    (@algebraMap (S.presheaf.stalk (genericPoint S)) S.functionField _ _
      (stalkFunctionFieldAlgebra (X := S) (genericPoint S))) b = b := by
  change (S.presheaf.stalkSpecializes _).hom b = b
  simp

/-- Pulling back along `f` the image of a stalk element at `x` in `k(X)` agrees with first
specializing it to `f y` and then applying `f^♯` at `y`. -/
private theorem functionFieldMap_algebraMap_stalkSpecializes''' {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsDominant f] {x : X} {y : Y}
    (hsp : f y ⤳ x) (r : X.presheaf.stalk x) :
    functionFieldMap f (algebraMap _ X.functionField r) =
      algebraMap _ Y.functionField
        ((f.stalkMap y).hom ((X.presheaf.stalkSpecializes hsp).hom r)) := by
  rw [← functionFieldMap_algebraMap_stalk, Mori.algebraMap_stalkSpecializes]

/-- The extension of function fields `g^*` of a dominant morphism `g : T ⟶ S`, applied to the
image of a stalk element under `j_S`, is the stalk map of `g ≫ j_S` at the generic point of `T`
applied to its specialization. -/
private theorem functionFieldMap_stalkMap_comp'' {X S T : Scheme.{u}} [IsIntegral S]
    [IsIntegral T] (g : T ⟶ S) [IsDominant g] (jS : S ⟶ X)
    (hs : (g ≫ jS) (genericPoint T) ⤳ jS (genericPoint S))
    (a : X.presheaf.stalk (jS (genericPoint S))) :
    functionFieldMap g ((jS.stalkMap (genericPoint S)).hom a) =
      ((g ≫ jS).stalkMap (genericPoint T)).hom ((X.presheaf.stalkSpecializes hs).hom a) := by
  have hx : g (genericPoint T) ⤳ genericPoint S := by rw [map_genericPoint_of_isDominant g]
  have h1 := functionFieldMap_algebraMap_stalkSpecializes''' g hx
    ((jS.stalkMap (genericPoint S)).hom a)
  rw [algebraMap_generic_apply'', algebraMap_generic_apply''] at h1
  have h2 := Scheme.Hom.stalkSpecializes_stalkMap jS (g (genericPoint T)) (genericPoint S) hx
  rw [h1, Scheme.Hom.stalkMap_comp]
  have h3 := congrArg (fun m => m.hom a) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  change _ = (g.stalkMap (genericPoint T)).hom ((jS.stalkMap (g (genericPoint T))).hom _)
  rw [← h3]
  rfl

/-- Stalk maps at a point along equal morphisms agree on specializations. -/
private theorem stalkMap_stalkSpecializes_congr'' {T X : Scheme.{u}} {m m' : T ⟶ X}
    (hm : m = m') (t : T) {z : X} (h1 : m t ⤳ z) (h2 : m' t ⤳ z) (a : X.presheaf.stalk z) :
    (m.stalkMap t).hom ((X.presheaf.stalkSpecializes h1).hom a) =
      (m'.stalkMap t).hom ((X.presheaf.stalkSpecializes h2).hom a) := by
  subst hm; rfl

/-- **The strict transform has the same function field.** Let `f : Y ⟶ X` be a birational
morphism of normal varieties, `P` a prime divisor of `X` with strict transform `Q`, and
`g : T ⟶ S` a dominant morphism of integral schemes lying over `f`, where `S` and `T` embed by
closed immersions with generic points mapping to those of `P` and `Q`. Then `g^* : k(S) → k(T)`
is bijective. -/
private theorem functionFieldMap_bijective_of_strictTransform {k : Type u} [Field k]
    {X Y S T : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hQ : MMP.Flips.birationalInverseTransform f hf (Finsupp.single P (1 : ℤ)) =
      Finsupp.single Q 1)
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
    MMP.Flips.map_genericPoint_eq_and_isIso_stalkMap_of_birationalInverseTransform_single_eq_single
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
    rw [functionFieldMap_stalkMap_comp'' g jS hs a,
      stalkMap_stalkSpecializes_congr'' hg _ hs hsp a, Scheme.Hom.stalkMap_comp]
    rfl
  refine ⟨(functionFieldMap g).injective, fun b => ?_⟩
  obtain ⟨y, hy⟩ := jT.stalkMap_surjective (genericPoint T) b
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso φ).2 y
  exact ⟨(jS.stalkMap (genericPoint S)).hom a, by rw [hKs, ha, hy]⟩

/-- A proper dominant morphism of integral schemes inducing a bijection of function fields is
birational. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (g : X ⟶ Y) [LocallyOfFiniteType g] [IsProper g] [IsDominant g]
    (hbij : Function.Bijective (functionFieldMap g)) : IsBirationalMorphism g := by
  haveI : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  have hsurj : Function.Surjective g := by
    have h1 : Set.range g = Set.univ :=
      (g.isClosedMap.isClosed_range.closure_eq).symm.trans
        (DenseRange.closure_range (IsDominant.denseRange (f := g)))
    exact Set.range_eq_univ.mp h1
  haveI : Surjective g := ⟨hsurj⟩
  haveI : IsIso (g.stalkMap (genericPoint X)) := by
    haveI : ValuationRing (Y.presheaf.stalk (g (genericPoint X))) := by
      rw [map_genericPoint_of_isDominant]
      infer_instance
    exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  have hb : IsBirational g := isBirational_of_isIso_stalkMap_genericPoint g
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- **The divisor of a pulled-back top form.** Let `μ : W ⟶ Z` be a dominant morphism of normal
integral schemes of dimension `n` over a perfect field, inducing a bijection of function fields.
For a nonzero rational top form `σ` on `Z`, the divisor of the pull-back of `σ` as a `1`-canonical
form is the divisor of the image of `σ` under the map of top forms induced by `μ^*`. -/
private theorem divisorOfForm_pullback_eq_formDivisor {k : Type u} [Field k] [PerfectField k]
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

/-- For a prime divisor `E` of `Y` that is not exceptional over `X`, the coefficient of the
inverse birational transform `f⁻¹_* D` along `E` is the coefficient of `D` along a fixed prime
divisor `P` of `X`, which `E` lies over. -/
private theorem exists_birationalInverseTransform_apply_eq {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f) [IsIntegral Y]
    {E : Mori.PrimeDivisor Y} (hE : ¬ MMP.Flips.IsExceptionalPrimeDivisor sX f E) :
    ∃ P : Mori.PrimeDivisor X, f E.genericPoint = P.genericPoint ∧
      ∀ D : RDivisor X, MMP.Flips.birationalInverseTransform f hf D E = D P := by
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
  have : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have : IsSeparated (Y ↘ ⊤_ Scheme) := by
    rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨P, hP, -⟩ := MMP.Flips.exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
  refine ⟨P, hP, fun D => ?_⟩
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    (MMP.Flips.transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hP)
    (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((MMP.Flips.map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hP)) D

/-- An irreducible component of a closed set of pure codimension one of a scheme is the support of
a prime divisor. -/
private theorem exists_primeDivisor_support_eq {Y : Scheme.{u}} {T : Set Y} (hTc : IsClosed T)
    (hpure : IsPureCodimOne (⟨T, hTc⟩ : TopologicalSpace.Closeds Y)) {W : Set Y}
    (hW : W ∈ MMP.Resolution.componentsOf T) :
    ∃ P : Mori.PrimeDivisor Y, (P.support : Set Y) = W := by
  let W' : TopologicalSpace.IrreducibleCloseds Y :=
    ⟨W, hW.1.1, MMP.Resolution.Aux.isClosed_of_mem_componentsOf hTc hW⟩
  have hmax : Maximal (fun V : TopologicalSpace.IrreducibleCloseds Y => (V : Set Y) ⊆ T) W' :=
    ⟨hW.1.2, fun V hV hle => hW.2 ⟨V.isIrreducible, hV⟩ hle⟩
  have h1 := hpure W' hmax
  rw [MMP.Flips.codimension_eq_coheight_genericPoint] at h1
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ h1, ?_⟩
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne]
  exact W'.isIrreducible.isGenericPoint_genericPoint_closure.trans W'.isClosed.closure_eq

/-- **Through each point of `Ex(f)` passes an `f`-exceptional prime divisor** contained in
`Ex(f)`, when `Ex(f)` has pure codimension one. -/
private theorem exists_exceptional_primeDivisor_through {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Y ⟶ X}
    [IsProper f] (hY : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (hpure : IsPureCodimOne (exceptionalSet f)) {y : Y} (hy : y ∈ (exceptionalSet f : Set Y)) :
    ∃ G : Mori.PrimeDivisor Y, y ∈ G.support ∧ G.genericPoint ∈ (exceptionalSet f : Set Y) ∧
      MMP.Flips.IsExceptionalPrimeDivisor sX f G := by
  haveI := hX.1
  haveI := hY.1
  haveI := hX.2
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (f ≫ sX)
  obtain ⟨W, hW, hyW⟩ := Set.mem_sUnion.1
    ((MMP.Resolution.Aux.finite_and_cover_componentsOf (exceptionalSet f).isClosed).2 hy)
  obtain ⟨G, hG⟩ := exists_primeDivisor_support_eq (exceptionalSet f).isClosed hpure hW
  have hGE : G.genericPoint ∈ (exceptionalSet f : Set Y) := by
    have := MMP.Flips.primeDivisor_genericPoint_mem_support G
    rw [hG] at this
    exact hW.1.2 this
  refine ⟨G, by rw [hG]; exact hyW, hGE, ?_⟩
  haveI : IsIntegral X := hX.1.toIsIntegral
  have h2 := two_le_closedsCodimension_compl_biregularLocus sX f hf
  have h3 := (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp h2) (f G.genericPoint)
    (mem_exceptionalSet.mp hGE)
  exact (Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight
    hX hY hf G).mpr h3

/-- A closed immersion onto a prime divisor raises the coheight by at least one. -/
private theorem coheight_add_one_le_coheight_map {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral X] (j : S ⟶ X) [IsClosedImmersion j] (P : Mori.PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) (s : S) :
    Order.coheight s + 1 ≤ Order.coheight (j s) := by
  let F : WithTop S → X := fun a => WithTop.recTopCoe (genericPoint X) (fun s => j s) a
  have hlt : ∀ t : S, j t < genericPoint X := by
    intro t
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      ((genericPoint_spec X).specializes (Set.mem_univ _))) ?_
    intro h'
    have h : j t = genericPoint X :=
      ((Scheme.le_iff_specializes.mp h').antisymm
        ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
    have hmem : j t ∈ (P.support : Set X) := by rw [← hP]; exact ⟨t, rfl⟩
    rw [h, AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at hmem
    have h2 : P.genericPoint = genericPoint X :=
      (hmem.antisymm ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
    have h3 := P.coheight_genericPoint
    rw [h2] at h3
    have h0 : Order.coheight (genericPoint X) = 0 :=
      Order.coheight_eq_zero.mpr fun y _ => (Scheme.le_iff_specializes).mpr
        ((genericPoint_spec X).specializes (Set.mem_univ y))
    rw [h0] at h3
    exact absurd h3 (by decide)
  have hmono : StrictMono F := by
    intro a b hab
    induction b using WithTop.recTopCoe with
    | top =>
      induction a using WithTop.recTopCoe with
      | top => exact absurd hab (lt_irrefl _)
      | coe s => exact hlt s
    | coe t =>
      induction a using WithTop.recTopCoe with
      | top => exact absurd hab (not_lt_of_ge le_top)
      | coe s =>
        have hst : s < t := WithTop.coe_lt_coe.mp hab
        exact lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
          ((Scheme.le_iff_specializes.mp hst.le).map j.base.hom.continuous))
          (fun h => hst.not_ge (Scheme.le_iff_specializes.mpr
            ((j.isClosedEmbedding.isInducing.specializes_iff).mp
              (Scheme.le_iff_specializes.mp h))))
  have := Order.coheight_le_coheight_apply_of_strictMono F hmono (s : WithTop S)
  rwa [Order.coheight_coe_withTop] at this

/-- A klt pair for one canonical divisor is klt for any other canonical divisor. -/
private theorem isKawamataLogTerminal_of_isCanonicalDivisor' {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : IsNormalVariety k sX) {n : ℕ} {K K' : Divisor X} {D : RDivisor X}
    (hK : K.IsCanonicalDivisor sX n) (hK' : K'.IsCanonicalDivisor sX n)
    (h : MMP.Flips.IsKawamataLogTerminal sX n K D) :
    MMP.Flips.IsKawamataLogTerminal sX n K' D := by
  obtain ⟨ω', hω0', hω'⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK'
  have e' : divisorOfForm ω' = K' := DivisorWithCoeffs.ext' hω'
  have hlin := MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hX hK (m := 1) hω0'
  rw [e', one_smul] at hlin
  obtain ⟨χ, hχ⟩ := hlin
  obtain ⟨m, r, L, hLc, hsum⟩ := h.2.2.1
  have hsum' : Divisor.toRDivisor K + D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using hsum
  have hK'eq : K' = K + principalDivisor χ := by rw [← hχ]; abel
  have hc : MMP.Flips.IsCartierCombination (Divisor.toRDivisor K' + D) := by
    refine ⟨m + 1, Fin.cons 1 r, Fin.cons (principalDivisor χ) L, fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using Divisor.isCartier_principalDivisor χ
      · simpa using hLc i
    · have : Divisor.toRDivisor K' + D = ∑ j : Fin (m + 1),
          (Fin.cons (1 : ℝ) r : Fin (m + 1) → ℝ) j •
            Divisor.toRDivisor ((Fin.cons (principalDivisor χ) L : Fin (m + 1) → Divisor X) j) := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, one_smul]
        rw [← hsum', hK'eq, map_add]
        abel
      simpa only [MMP.Flips.toRDivisor_eq_mapCoeffs] using this
  exact ⟨h.1, hK', hc, fun F hF b hb => h.2.2.2 F hF b (hb.of_isCanonicalDivisor hK h.2.2.1)⟩

/-- Transport of the divisor of a rational top form along an equality of structure morphisms. -/
private theorem formDivisor_congr_struct {k : Type u} [Field k] {T : Scheme.{u}} [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T] {s s' : T ⟶ Spec (.of k)}
    [LocallyOfFiniteType s] [LocallyOfFiniteType s'] (h : s = s') {n : ℕ}
    (ω : RationalTopForms s n) (ω' : RationalTopForms s' n) (hω : HEq ω ω') :
    formDivisor s ω = formDivisor s' ω' := by
  subst h
  rw [eq_of_heq hω]

/-- The pull-back of a top form along `g` does not depend on the structure morphism of the
source, if equal. -/
private theorem heq_topFormsMap {k : Type u} [Field k] {S T : Scheme.{u}} [IsIntegral S]
    [IsIntegral T] (sS : S ⟶ Spec (.of k)) (g : T ⟶ S) [IsDominant g]
    (s s' : T ⟶ Spec (.of k)) (hs : g ≫ sS = s) (hs' : g ≫ sS = s') {n : ℕ}
    (ρ : RationalTopForms sS n) :
    HEq
      (letI := functionFieldAlgebra sS
       letI := functionFieldAlgebra s
       letI := functionFieldMapAlgebra g
       haveI : IsScalarTower k S.functionField T.functionField := by
         have h := isScalarTower_functionFieldMap sS g
         rwa [hs] at h
       (topFormsMap k S.functionField T.functionField n ρ : RationalTopForms s n))
      (letI := functionFieldAlgebra sS
       letI := functionFieldAlgebra s'
       letI := functionFieldMapAlgebra g
       haveI : IsScalarTower k S.functionField T.functionField := by
         have h := isScalarTower_functionFieldMap sS g
         rwa [hs'] at h
       (topFormsMap k S.functionField T.functionField n ρ : RationalTopForms s' n)) := by
  subst hs
  subst hs'
  exact HEq.rfl

/-- A divisor with a restriction is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_of_isRestriction' {X S : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S]
    {j : S ⟶ X} {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S}
    (h : RDivisor.IsRestriction j P D G) : MMP.Flips.IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, -, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩

/-- A restriction is an `ℝ`-Cartier combination on the target. -/
private theorem isCartierCombination_of_isRestriction_target {X S : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S]
    {j : S ⟶ X} {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S}
    (h : RDivisor.IsRestriction j P D G) : MMP.Flips.IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, -, hpb, hG⟩ := h
  choose hB hpb' using hpb
  exact ⟨m, r, L', fun i => (hpb' i).isCartier (hL i), by
    rw [hG]; simp only [MMP.Flips.toRDivisor_eq_mapCoeffs]⟩

/-- The coefficient of a divisor with a restriction along the divisor `P` vanishes. -/
private theorem coeff_eq_zero_of_isRestriction'' {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {D : RDivisor X} {G : RDivisor S} (h : RDivisor.IsRestriction j P D G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, hLP, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
  simp

/-- A morphism from an integral scheme into `X` whose image lies in the image of a closed
immersion from an integral scheme factors through it. -/
private theorem exists_lift_of_range_subset' {S T X : Scheme.{u}} [IsIntegral S] [IsIntegral T]
    (j : S ⟶ X) [IsClosedImmersion j] (h : T ⟶ X) (hh : Set.range h ⊆ Set.range j) :
    ∃ g : T ⟶ S, g ≫ j = h := by
  refine ⟨IsClosedImmersion.lift j h ?_, IsClosedImmersion.lift_fac j h _⟩
  rw [Scheme.Hom.ker_eq_vanishingIdeal_closure_range,
    Scheme.Hom.ker_eq_vanishingIdeal_closure_range]
  refine Scheme.IdealSheafData.vanishingIdeal_antimono ?_
  rw [← SetLike.coe_subset_coe, TopologicalSpace.Closeds.coe_closure,
    TopologicalSpace.Closeds.coe_closure]
  exact closure_mono hh

/-- A crepant boundary exists as soon as `div_X(σ) + Δ` is `ℝ`-Cartier. -/
private theorem exists_isCrepantBoundaryWith' {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {n : ℕ}
    {σ : RationalTopForms sX n} (hn : topologicalKrullDim X = n) (hσ : σ ≠ 0) {Δ : RDivisor X}
    (hΔ : MMP.Flips.IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ) + Δ)) :
    ∃ ΔY : RDivisor Y, MMP.Flips.IsCrepantBoundaryWith sX f σ Δ ΔY := by
  classical
  obtain ⟨m, r, L, hL, hD⟩ := hΔ
  have hgen : ∀ i (Z : irreducibleComponents Y), f (componentGenericPoint Y Z) ∉ (L i).supp :=
    fun i Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f (L i) Z
  choose L' hL' using fun i => (hL i).exists_isPullback (f := f) (hgen i)
  refine ⟨∑ i, r i • Divisor.toRDivisor (L' i) -
    Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))),
    hn, hσ, ?_⟩
  rw [add_sub_cancel]
  exact ⟨m, r, L, L', hL, hD, fun i => ⟨hgen i, hL' i⟩, rfl⟩

/-- If the images of `j` and `ι` are the supports of prime divisors `P` and `Q` and `f` maps the
generic point of `Q` to that of `P`, then `ι ≫ f` factors through the image of `j`. -/
theorem range_comp_subset_range_of_map_genericPoint_eq {X Y S T : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    (j : S ⟶ X) (ι : T ⟶ Y) (f : Y ⟶ X) {P : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (hjS : Set.range j.base = (P.support : Set X)) (hjT : Set.range ι.base = (Q.support : Set Y))
    (hfQ : f Q.genericPoint = P.genericPoint) : Set.range (ι ≫ f) ⊆ Set.range j := by
  rintro _ ⟨t, rfl⟩
  have h1 : ι t ∈ (Q.support : Set Y) := by
    rw [← hjT]; exact ⟨t, rfl⟩
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure] at h1
  have h2 := h1.map f.base.hom.continuous
  rw [hfQ] at h2
  have h3 : f (ι t) ∈ (P.support : Set X) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact specializes_iff_mem_closure.1 h2
  rw [← hjS] at h3
  exact h3

/-- A lift `g : T ⟶ S` of `ι ≫ f` through a closed immersion `j : S ⟶ X` of integral schemes is
dominant as soon as the generic point of `T` goes to the generic point of `S`. -/
theorem isDominant_of_comp_eq_of_map_genericPoint_eq {X Y S T : Scheme.{u}} [IsIntegral S]
    [IsIntegral T] (j : S ⟶ X) [IsClosedImmersion j] (ι : T ⟶ Y) (f : Y ⟶ X) (g : T ⟶ S)
    (hg : g ≫ j = ι ≫ f) (h : f (ι (genericPoint T)) = j (genericPoint S)) : IsDominant g := by
  have hη : g (genericPoint T) = genericPoint S := by
    apply j.isClosedEmbedding.injective
    change (g ≫ j) _ = j _
    rw [hg]
    exact h
  refine ⟨?_⟩
  refine Dense.mono (Set.singleton_subset_iff.2 ⟨_, hη⟩) ?_
  exact dense_iff_closure_eq.2 (genericPoint_spec S)

/-- If a lift `g` of `ι ≫ f` through the prime divisor `j : S ⟶ X` has a point `t` of coheight at
least `2` with `ι t` of coheight at most `2`, then `ι t` lies in the exceptional set of `f`. -/
theorem mem_exceptionalSet_of_two_le_coheight {X Y S T : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral X] (f : Y ⟶ X) (j : S ⟶ X) [IsClosedImmersion j] (ι : T ⟶ Y)
    (g : T ⟶ S) (hg : g ≫ j = ι ≫ f) (P : Mori.PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) (t : T)
    (hg2 : 2 ≤ Order.coheight (g t)) (hι : Order.coheight (ι t) ≤ 2) :
    ι t ∈ (exceptionalSet f : Set Y) := by
  by_contra hy
  have hb : f (ι t) ∈ biregularLocus f := by
    by_contra hb; exact hy (mem_exceptionalSet.mpr hb)
  have h1 := MMP.Positivity.coheight_map_of_mem_biregularLocus f hb
  have h3 : f (ι t) = j (g t) := by
    have := congrArg (fun m : T ⟶ X => m t) hg
    simpa [Scheme.Hom.comp_apply] using this.symm
  have h4 := coheight_add_one_le_coheight_map j P hP (g t)
  rw [← h3, h1] at h4
  have h5 : (2 : ℕ∞) + 1 ≤ 2 :=
    calc (2 : ℕ∞) + 1 ≤ Order.coheight (g t) + 1 := by gcongr
      _ ≤ 2 := h4.trans hι
  exact absurd h5 (by decide)

/-- The coefficients of the transform `Θ = g_* Ψ` of a boundary `Ψ` with coefficients `< 1` under a
proper birational morphism `g` of normal varieties are `< 1`. -/
theorem coeff_lt_one_of_eq_transformDivisor {k : Type u} [Field k] {S T : Scheme.{u}}
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian S] [IsNormal S]
    {sS : S ⟶ Spec (.of k)} (hS : IsNormalVariety k sS) (g : T ⟶ S)
    (hT : IsNormalVariety k (g ≫ sS)) [IsProper g] (hg : IsBirationalMorphism g)
    {Θ : RDivisor S} {Ψ : RDivisor T} (hΘ : Θ = RationalMap.transformDivisor g.toRationalMap Ψ)
    (hΨ : ∀ R, Ψ.coeff R < 1) (R : Mori.PrimeDivisor S) : Θ.coeff R < 1 := by
  obtain ⟨E, -, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hS hT hg R
  rw [hΘ]
  change (RationalMap.transformDivisor g.toRationalMap Ψ) R < 1
  rw [htr]
  exact hΨ E

/-- For a prime divisor `R` that is not exceptional over `S`, the coefficient of the inverse
birational transform of `Θ = g_* Ψ` along `R` is the coefficient of `Ψ`. -/
theorem coeff_birationalInverseTransform_eq_of_not_isExceptionalPrimeDivisor {k : Type u}
    [Field k] {S T : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S]
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] {sS : S ⟶ Spec (.of k)}
    [LocallyOfFiniteType sS] (hS : IsNormalVariety k sS) {n : ℕ}
    (hn : topologicalKrullDim S = n) (g : T ⟶ S) [IsProper g] (hT : IsNormalVariety k (g ≫ sS))
    (hg : IsBirationalMorphism g) {Θ : RDivisor S} {Ψ : RDivisor T}
    (hΘ : Θ = RationalMap.transformDivisor g.toRationalMap Ψ) {R : Mori.PrimeDivisor T}
    (hR : ¬ MMP.Flips.IsExceptionalPrimeDivisor sS g R) :
    (MMP.Flips.birationalInverseTransform g hg Θ).coeff R = Ψ.coeff R := by
  obtain ⟨P1, hP1, hbt⟩ := exists_birationalInverseTransform_apply_eq hS hn g hT hg hR
  obtain ⟨P2, hP2, -, htr⟩ :=
    Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
      hS g hT hg R hR
  have : P1 = P2 := AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hP1.symm.trans hP2)
  subst this
  change (MMP.Flips.birationalInverseTransform g hg Θ) R = Ψ R
  rw [hbt, hΘ]
  exact htr Ψ

end Aux

/-- **Adjunction from a plt pair gives a klt pair.** Let `X` be a normal variety of dimension
`n + 1` over a field of characteristic zero, `(X, Δ)` a plt pair with `⌊Δ⌋ = S` a prime divisor,
where `j : S ⟶ X` is the inclusion of the normal prime divisor `P`, and let `Θ = Diff_S(Δ - S)`.
Then `(S, Θ)` is Kawamata log terminal, for every canonical divisor `K_S` of `S`. -/
@[mmp "lem_bpr_adjunction_klt"]
public theorem IsPurelyLogTerminal.isKawamataLogTerminal_of_isFormIndependentDifferent
    {k : Type u} [Field k] [CharZero k] {X S : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX]
    {j : S ⟶ X} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sX)]
    {P : Mori.PrimeDivisor X} (hP : Set.range j.base = (P.support : Set X))
    {n : ℕ} (hn : topologicalKrullDim X = (n + 1 : ℕ))
    {Δ : RDivisor X} (hΔ : IsPurelyLogTerminal sX Δ)
    (hS : DivisorWithCoeffs.roundDown Δ = Finsupp.single P 1)
    {Θ : RDivisor S}
    (hΘ : RDivisor.IsFormIndependentDifferent sX j P n (Δ - Finsupp.single P 1) Θ)
    {K_S : Divisor S} (hK_S : K_S.IsCanonicalDivisor (j ≫ sX) n) :
    MMP.Flips.IsKawamataLogTerminal (j ≫ sX) n K_S Θ := by
  classical
  haveI : PerfectField k := inferInstance
  have hX : IsNormalVariety k sX := hΔ.isNormalVariety
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : Mori.IsVariety k sX := hX.1
  have hdimS : topologicalKrullDim S = n := hK_S.topologicalKrullDim_eq
  have hSv : IsNormalVariety k (j ≫ sX) :=
    ⟨(isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
      inferInstance⟩
  haveI : Mori.IsVariety k (j ≫ sX) := hSv.1
  obtain ⟨⟨σ, ρ, hσ, hρ, hres, hcc⟩, hall⟩ := id hΘ
  have hdiff : RDivisor.IsDifferent sX j P σ ρ (Δ - Finsupp.single P 1) Θ :=
    hall σ ρ hσ hρ hres hcc
  have hΔ0 : ∀ E, 0 ≤ Δ.coeff E := fun E => (hΔ.isBoundary E).1
  have hΔ1 : ∀ E, Δ.coeff E ≤ 1 := fun E => (hΔ.isBoundary E).2
  have hΔP : Δ.coeff P = 1 := by
    have h0 := congrArg (fun D : Divisor X => D.coeff P) hS
    simp only [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_single_self] at h0
    have h1 : ⌊Δ.coeff P⌋ = 1 := h0
    exact le_antisymm (hΔ1 P) (by have := Int.floor_eq_iff.mp h1; exact_mod_cast this.1)
  have hBP : (Δ - Finsupp.single P 1 : RDivisor X).coeff P = 0 := by
    rw [DivisorWithCoeffs.coeff_sub, hΔP, DivisorWithCoeffs.coeff_single_self]
    norm_num
  have hB0 : 0 ≤ (Δ - Finsupp.single P 1 : RDivisor X) := by
    intro E
    change (0 : ℝ) ≤ (Δ - Finsupp.single P 1 : RDivisor X).coeff E
    by_cases hE : E = P
    · subst hE; rw [hBP]
    · rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_single_of_ne (Ne.symm hE)]
      simpa using hΔ0 E
  have hPD : P ∈ Δ.support := Finsupp.mem_support_iff.mpr (by
    change Δ.coeff P ≠ 0
    rw [hΔP]; exact one_ne_zero)
  obtain ⟨Y, f, Q, s, hfp, hY, hfb, hsm, hfQ, hQsm, hsnc, hQs, hkey, hpure⟩ :=
    exists_adapted_model hX Δ.support P hPD
  haveI : IsProper f := hfp
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsNormal Y := hY.2
  haveI : LocallyOfFiniteType (f ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  haveI : CompactSpace Y := haveI := hY.1.toQuasiCompact
    QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  haveI : IsDominant f := hfb.isDominant
  haveI : Smooth (f ≫ sX) := (isSmoothScheme_iff _).mp hsm
  haveI : AlgebraicGeometry.IsVariety k (f ≫ sX) := hY.1
  haveI : IsSmoothVariety k (f ≫ sX) := ⟨⟩
  haveI := Q.integral
  haveI : Smooth (Q.idealSheaf.subschemeι ≫ f ≫ sX) := hQsm
  haveI : LocallyOfFiniteType (Q.idealSheaf.subschemeι ≫ f ≫ sX) := inferInstance
  haveI : IsLocallyNoetherian Q.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Q.idealSheaf.subschemeι ≫ f ≫ sX)
  haveI : IsNormal Q.idealSheaf.subscheme := isNormal_of_isRegular _
    (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme
      ((MMP.Mori.isSmoothScheme_iff _).2 hQsm))
  haveI : CompactSpace Q.idealSheaf.subscheme :=
    Q.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  set ι := Q.idealSheaf.subschemeι with hιdef
  have hjS : Set.range j.base = (P.support : Set X) := hP
  have hjT : Set.range ι.base = (Q.support : Set Y) := Q.idealSheaf.range_subschemeι
  have hηS : j (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range j P hP
  have hηT : ι (genericPoint Q.idealSheaf.subscheme) = Q.genericPoint := rfl
  obtain ⟨g, hg⟩ := exists_lift_of_range_subset' j (ι ≫ f)
    (range_comp_subset_range_of_map_genericPoint_eq j ι f hjS hjT hfQ)
  haveI : IsDominant g :=
    isDominant_of_comp_eq_of_map_genericPoint_eq j ι f g hg
      (by rw [hηT]; exact hfQ.trans hηS.symm)
  have hQ : RationalMap.transformPrimeDivisor (RationalMap.IsBirational.inverse hfb) P = some Q :=
    MMP.Flips.transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hfb hfQ
  have hP' : MMP.Flips.birationalInverseTransform f hfb (Finsupp.single P (1 : ℤ)) =
      Finsupp.single Q 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hQ 1
  have hdimY : topologicalKrullDim Y = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (f ≫ sX) hfb).symm.trans
      hn
  have hbij : Function.Bijective (functionFieldMap g) :=
    functionFieldMap_bijective_of_strictTransform hX hY hfb hP' hηS hηT hg
  have e' : g ≫ j ≫ sX = ι ≫ f ≫ sX := by
    rw [← Category.assoc, hg, Category.assoc]
  haveI : LocallyOfFiniteType (g ≫ j ≫ sX) := by rw [e']; infer_instance
  haveI : LocallyOfFiniteType g :=
    LocallyOfFiniteType.of_comp (f := g) (g := j ≫ sX) inferInstance
  haveI : IsProper g := by
    haveI : IsProper (g ≫ j) := by rw [hg]; infer_instance
    exact IsProper.of_comp g j
  have hbirg : IsBirationalMorphism g := isBirationalMorphism_of_functionFieldMap_bijective g hbij
  have hTv : IsNormalVariety k (ι ≫ f ≫ sX) :=
    ⟨(isVariety_iff k _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩,
      inferInstance⟩
  have hTg : IsNormalVariety k (g ≫ j ≫ sX) := by rw [e']; exact hTv
  haveI : Mori.IsVariety k (g ≫ j ≫ sX) := hTg.1
  have hdimT : topologicalKrullDim Q.idealSheaf.subscheme = n := by
    have h := MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism (j ≫ sX)
      (g ≫ j ≫ sX) hbirg
    rw [← h, hdimS]
  have hcc' : MMP.Flips.IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ) + Δ) := by
    have : Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 +
        (Δ - Finsupp.single P 1) = Divisor.toRDivisor (formDivisor sX σ) + Δ := by abel
    rwa [this] at hcc
  obtain ⟨Γ, hΓ⟩ := exists_isCrepantBoundaryWith' f hn hσ hcc'
  have hΓQ : Γ.coeff Q = 1 := by
    rw [MMP.Flips.IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hY hfb
      hΓ hQ, hΔP]
  set A : RDivisor Y := Γ - Finsupp.single Q 1 with hAdef
  have hAQ : A.coeff Q = 0 := by
    rw [hAdef, DivisorWithCoeffs.coeff_sub, hΓQ, DivisorWithCoeffs.coeff_single_self]
    norm_num
  have hAcoef : ∀ E, E ≠ Q → A.coeff E = Γ.coeff E := fun E hE => by
    rw [hAdef, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_single_of_ne (Ne.symm hE)]
    simp
  have hspec := fun E => crepant_coeff_spec hΔ hS hY hfb hΓ hQ E
  have hAlt : ∀ E, A.coeff E < 1 := fun E => by
    by_cases hE : E = Q
    · subst hE; rw [hAQ]; norm_num
    · rw [hAcoef E hE]; exact (hspec E).1 hE
  have hAsupp : A.support ⊆ s.erase Q := by
    intro E hE
    have hne : A.coeff E ≠ 0 := Finsupp.mem_support_iff.mp hE
    have hEQ : E ≠ Q := fun h => hne (h ▸ hAQ)
    refine Finset.mem_erase.mpr ⟨hEQ, hkey E ?_⟩
    rw [hAcoef E hEQ] at hne
    rcases (hspec E).2 hne with hex | ⟨P', hP'c, hfη⟩
    · exact Or.inl (genericPoint_mem_exceptionalSet' hX hY hfb hex)
    · refine Or.inr ?_
      rw [hfη, Finset.sup_set_eq_biUnion]
      exact Set.mem_iUnion₂.mpr ⟨P', Finsupp.mem_support_iff.mpr hP'c,
        MMP.Flips.primeDivisor_genericPoint_mem_support P'⟩
  have hQ' : Q ∉ s.erase Q := Finset.notMem_erase Q s
  have hsnc' : DivisorWithCoeffs.IsSNC (f ≫ sX)
      (Finsupp.single Q (1 : ℤ) + ∑ E ∈ s.erase Q, Finsupp.single E (1 : ℤ)) := by
    rwa [Finset.add_sum_erase s (fun E => Finsupp.single E (1 : ℤ)) hQs]
  obtain ⟨Ψ, hΨres, hΨc⟩ := exists_isRestriction_coeff (sY := f ≫ sX) Q A (s.erase Q) hQ' hAsupp
  have hΨlt : ∀ R, Ψ.coeff R < 1 := by
    intro R
    rw [hΨc R]
    rcases sum_nat_mul_eq_zero_or (s.erase Q) (fun E => E.intersectionLength ι R)
      (fun E => A.coeff E)
      (sum_intersectionLength_le_one' (f ≫ sX) Q (s.erase Q) hQ' hsnc' R).2.1 with h | ⟨E, hE, -, h⟩
    · rw [h]; norm_num
    · rw [h]; exact hAlt E
  have hformT : ∃ K_T : Divisor Q.idealSheaf.subscheme,
      K_T.IsCanonicalDivisor (g ≫ j ≫ sX) n ∧
      RationalMap.transformDivisor g.toRationalMap K_T = formDivisor (j ≫ sX) ρ ∧
      RDivisor.IsRestriction ι Q (Divisor.toRDivisor (divisorOfForm
        (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) + Γ)
        (Ψ + Divisor.toRDivisor K_T) ∧
      RDivisor.IsFormIndependentDifferent (f ≫ sX) ι Q n A Ψ := by
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra (f ≫ sX)
    letI := functionFieldMapAlgebra f
    haveI := isScalarTower_functionFieldMap sX f
    letI := functionFieldAlgebra (j ≫ sX)
    letI := functionFieldAlgebra (ι ≫ f ≫ sX)
    letI := functionFieldMapAlgebra g
    haveI : IsScalarTower k S.functionField Q.idealSheaf.subscheme.functionField := by
      have h := isScalarTower_functionFieldMap (j ≫ sX) g
      rwa [← Category.assoc, hg, Category.assoc] at h
    have hσT : topFormsMap k X.functionField Y.functionField (n + 1) σ ≠ 0 := fun h =>
      hσ (MMP.Mori.topFormsMap_injective_of_bijective
        (K := X.functionField) (L := Y.functionField) hfb.functionFieldMap_bijective (n + 1)
        (h.trans (map_zero _).symm))
    have hρT : topFormsMap k S.functionField Q.idealSheaf.subscheme.functionField n ρ ≠ 0 :=
      fun h => hρ (MMP.Mori.topFormsMap_injective_of_bijective
        (K := S.functionField) (L := Q.idealSheaf.subscheme.functionField) hbij n
        (h.trans (map_zero _).symm))
    have hresY := IsTopFormResidue.pullback_strictTransform hX hY hfb hP' hηS hηT hg hres
    have hdimY' : topologicalKrullDim Y = (n : WithBot ℕ∞) + 1 := by rw [hdimY]; norm_cast
    have hΨdiff := (RDivisor.isDifferent_iff_isRestriction (f ≫ sX) hdimY' ι Q hjT hresY A Ψ).2
      hΨres
    have hcartY := isCartierCombination_of_isRestriction' hΨdiff
    have hFI := (RDivisor.isDifferent_iff_isFormIndependentDifferent hY hjT hdimY hσT hρT hresY
      hAQ hcartY Ψ).1 hΨdiff
    have hbr1 := divisorOfForm_pullback_eq_formDivisor sX f hn hdimY
      hfb.functionFieldMap_bijective σ hσ
    have hbr2 := divisorOfForm_pullback_eq_formDivisor (j ≫ sX) g hdimS hdimT hbij ρ hρ
    refine ⟨formDivisor (ι ≫ f ≫ sX)
      (topFormsMap k S.functionField Q.idealSheaf.subscheme.functionField n ρ), ?_, ?_, ?_, hFI⟩
    · rw [e']
      exact MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor hTv hdimT hρT
    · have hK : formDivisor (ι ≫ f ≫ sX)
          (topFormsMap k S.functionField Q.idealSheaf.subscheme.functionField n ρ) =
          divisorOfForm (pullbackRationalPluriForms (j ≫ sX) g (ρ.toPluriForms (j ≫ sX))) := by
        rw [hbr2]
        exact (formDivisor_congr_struct e' _ _
          (heq_topFormsMap (j ≫ sX) g (g ≫ j ≫ sX) (ι ≫ f ≫ sX) rfl e' ρ)).symm
      rw [hK]
      exact transformDivisor_divisorOfForm_pullbackRationalPluriForms hSv hdimS g hTg hbirg ρ
    · have e : Divisor.toRDivisor (divisorOfForm
          (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) + Γ =
          Divisor.toRDivisor (formDivisor (f ≫ sX)
            (topFormsMap k X.functionField Y.functionField (n + 1) σ)) +
            Finsupp.single Q 1 + A := by
        rw [hbr1, hAdef]; abel
      rw [e]
      exact hΨdiff
  obtain ⟨K_T, hKTcan, hKTpush, hKTres, hΨFI⟩ := hformT
  have hΓ' : MMP.Flips.IsCrepantBoundaryWith sX f σ
      (Finsupp.single P 1 + (Δ - Finsupp.single P 1)) Γ := by
    rwa [add_sub_cancel]
  have hΘ' := RDivisor.IsFormIndependentDifferent.transformDivisor_of_isCrepantBoundaryWith hX hjS
    hBP hY hfb hjT hQ hg hΓ' hΨFI
  obtain ⟨G₀, -, hu⟩ := RDivisor.existsUnique_isRestriction j P hjS _ hcc
    (coeff_eq_zero_of_isRestriction'' hdiff)
  have h2 : RDivisor.IsDifferent sX j P σ ρ (Δ - Finsupp.single P 1)
      (RationalMap.transformDivisor g.toRationalMap Ψ) := hΘ'.2 σ ρ hσ hρ hres hcc
  have hΘeq : Θ = RationalMap.transformDivisor g.toRationalMap Ψ :=
    add_right_cancel ((hu _ hdiff).trans (hu _ h2).symm)
  have hΘnn : 0 ≤ Θ := RDivisor.IsFormIndependentDifferent.nonneg hX hjS hn hB0 hBP hΘ
  have hlog : MMP.Flips.IsLogVariety k (j ≫ sX) Θ :=
    ⟨hSv, fun E => ⟨hΘnn E,
      (coeff_lt_one_of_eq_transformDivisor hSv g hTg hbirg hΘeq hΨlt E).le⟩⟩
  have hK₀ : (formDivisor (j ≫ sX) ρ).IsCanonicalDivisor (j ≫ sX) n :=
    MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor hSv hdimS hρ
  have hKΘ : MMP.Flips.IsCartierCombination (Divisor.toRDivisor (formDivisor (j ≫ sX) ρ) + Θ) := by
    have := isCartierCombination_of_isRestriction_target hdiff
    rwa [add_comm] at this
  have hGpull : MMP.Flips.IsRCartierPullback f
      (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 + (Δ - Finsupp.single P 1))
      (Divisor.toRDivisor (divisorOfForm
        (pullbackRationalPluriForms sX f (σ.toPluriForms sX))) + Γ) := by
    have : Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P 1 +
        (Δ - Finsupp.single P 1) = Divisor.toRDivisor (formDivisor sX σ) + Δ := by abel
    rw [this]; exact hΓ.2.2
  have hpull := MMP.Flips.IsRCartierPullback.isRCartierPullback_of_isRestriction hX hY hfb hQ hjS
    hjT hg.symm hGpull hdiff hKTres
  rw [add_comm Θ, add_comm Ψ] at hpull
  have hQnexc : ¬ MMP.Flips.IsExceptionalPrimeDivisor sX f Q := by
    intro h
    have h2 := (Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight
      hX hY hfb Q).mp h
    rw [hfQ, P.coheight_genericPoint] at h2
    exact absurd h2 (by decide)
  have hexc_in : ∀ R : Mori.PrimeDivisor Q.idealSheaf.subscheme,
      MMP.Flips.IsExceptionalPrimeDivisor (j ≫ sX) g R →
      ∃ E ∈ s.erase Q, ι R.genericPoint ∈ E.support := by
    intro R hR
    have hco := (Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight
      hSv hTg hbirg R).mp hR
    have hy : ι R.genericPoint ∈ (exceptionalSet f : Set Y) :=
      mem_exceptionalSet_of_two_le_coheight f j ι g hg P hP R.genericPoint hco
        (sum_intersectionLength_le_one' (f ≫ sX) Q (s.erase Q) hQ' hsnc' R).2.2
    obtain ⟨G, hyG, hGE, hGexc⟩ := exists_exceptional_primeDivisor_through hX hY hfb hpure hy
    have hGQ : G ≠ Q := fun h => hQnexc (h ▸ hGexc)
    exact ⟨G, Finset.mem_erase.mpr ⟨hGQ, hkey G (Or.inl hGE)⟩, hyG⟩
  have hp : ∀ R : Mori.PrimeDivisor Q.idealSheaf.subscheme,
      ((MMP.Flips.birationalInverseTransform g hbirg Θ).coeff R ≠ 0 ∨
        MMP.Flips.IsExceptionalPrimeDivisor (j ≫ sX) g R) →
      ∃ E ∈ s.erase Q, ι R.genericPoint ∈ E.support := by
    intro R hR
    by_cases hex : MMP.Flips.IsExceptionalPrimeDivisor (j ≫ sX) g R
    · exact hexc_in R hex
    · have hne : Ψ.coeff R ≠ 0 := by
        rcases hR with h | h
        · rwa [coeff_birationalInverseTransform_eq_of_not_isExceptionalPrimeDivisor hSv hdimS g
            hTg hbirg hΘeq hex] at h
        · exact absurd h hex
      rw [hΨc R] at hne
      obtain ⟨E, hE, hEne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      refine ⟨E, hE, ?_⟩
      by_contra hmem
      apply hEne
      rw [Mori.PrimeDivisor.intersectionLength_eq_zero_of_notMem ι E hmem]
      simp
  obtain ⟨G, hGc, hGsnc⟩ := exists_isSNCDivisor_of_pred (sY := f ≫ sX) Q s hQs hsnc _ hp
  have hsmg : IsSmoothScheme (g ≫ j ≫ sX) := by
    rw [e']
    exact (isSmoothScheme_iff _).mpr hQsm
  have hlogres : MMP.Flips.IsLogResolution (j ≫ sX) Θ g := by
    unfold MMP.Flips.IsLogResolution
    refine ⟨hlog, hTg.1, hsmg, inferInstance, hbirg, G, hGsnc.1, hGc, ?_⟩
    rw [e']
    exact hGsnc
  have hklt0 := MMP.Flips.IsLogResolution.isKawamataLogTerminal_of_forall_coeff_lt_one hlogres hK₀
    hKΘ hKTcan hKTpush hpull hΨlt
  exact isKawamataLogTerminal_of_isCanonicalDivisor' hSv hK₀ hK_S hklt0

end MMP.BCHM

end
