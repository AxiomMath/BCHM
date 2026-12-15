module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Fourfold.FiniteGeneration
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.CanonicalRingAffineBase
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.FixedPartRationalHull
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.StableBasePrimePersistence

/-!
# Existence of log terminal models implies birational finite generation

Let `d ≥ 1` and assume `ExistenceOfLogTerminalModels d`, the existence of log terminal models for
klt pairs of dimension `d`. Then `Fourfold.BirationalFiniteGenerationProperty d` holds: for every
normal `ℚ`-factorial complex `d`-fold `S`, projective and birational over a normal affine variety
`T`, and every effective real klt boundary `Θ` on `S`,

* if `Θ` is rational, the algebra `⊕_{m ≥ 0} H⁰(S, ⌊m(K_S + Θ)⌋)` is a finitely generated
  `Γ(T, 𝒪_T)`-algebra;
* the divisorial stable base primes of `K_S + Θ` over `T` persist for all nearby effective klt
  boundaries supported on the support of `Θ`;
* along the smallest rational affine hull of `Θ` there are a neighbourhood of `Θ` and an integer
  `r > 0` controlling the nonemptiness and the fixed components of the systems `|k(K_S + Φ)|`.

## Main results

* `ExistenceOfLogTerminalModels.birationalFiniteGenerationProperty`: for `d ≥ 1`,
  `ExistenceOfLogTerminalModels d` implies `Fourfold.BirationalFiniteGenerationProperty d`.

## Implementation notes

The property `Fourfold.BirationalFiniteGenerationProperty d` contains the condition `1 ≤ d`; the
hypothesis `1 ≤ d` supplies that conjunct. Both `ExistenceOfLogTerminalModels` and
`Fourfold.BirationalFiniteGenerationProperty` are stated for complex varieties in `Scheme.{0}`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [C. Hacon, J. McKernan, *Existence of minimal models for varieties of log general type II*][HM2]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori

/-- On a `ℚ`-factorial complex variety, a real klt pair with effective boundary is klt in the
sense of *Flips and abundance*, for any canonical divisor. -/
private theorem isKawamataLogTerminal_of_isRealKltPair {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hQ : MMP.Fourfold.IsQFactorial sX) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n)
    {B : RDivisor X} (hB0 : ∀ P, 0 ≤ B.coeff P) (h : MMP.Fourfold.IsRealKltPair sX B) :
    MMP.Flips.IsKawamataLogTerminal sX n K B := by
  obtain ⟨hX, hlt, -, hpos⟩ := h
  refine ⟨⟨hX, fun P => ⟨hB0 P, (hlt P).le⟩⟩, hK, hQ.isCartierCombination _, fun F _ b hb => ?_⟩
  obtain ⟨a, ⟨-, -, -, E, ω, m, r, L, -, hωK, -, -, hω0, hLc, hsum, L', hpb, ha⟩, rfl⟩ := hb
  subst hωK
  refine hpos n E.toDivisorOver (1 + a) ⟨hX, E.isProper, ω, hω0, ⟨_, hK, fun Γ => ?_⟩, m, r, L, L',
    hLc, fun Γ => ?_, hpb, by rw [ha]; ring⟩
  · exact coeff_divisorOfForm ω Γ
  · have := congrArg (fun D : RDivisor X => D.coeff Γ) hsum
    rw [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_divisorOfForm,
      MMP.Flips.coeff_sum_smul_toRDivisor] at this
    exact this

/-- For `1 ≤ d`, `ExistenceOfLogTerminalModels d` implies
`Fourfold.BirationalFiniteGenerationProperty d`. -/
@[mmp "thm_bqp_f_to_mmp"]
public theorem ExistenceOfLogTerminalModels.birationalFiniteGenerationProperty {d : ℕ}
    (hd : 1 ≤ d) (hC : ExistenceOfLogTerminalModels d) :
    MMP.Fourfold.BirationalFiniteGenerationProperty d := by
  refine ⟨hd, ?_⟩
  intro S _ _ _ _ sS T sT f hQ hdim hT hAff hfs hproj hbir Θ hΘ0 hΘ K hK KR
  haveI : LocallyOfFiniteType sS := hQ.1.1.toLocallyOfFiniteType
  have hproj' : IsGrothendieckProjective f := hproj.isProjective
  have hklt : ∀ B : RDivisor S, (∀ P, 0 ≤ B.coeff P) → MMP.Fourfold.IsRealKltPair sS B →
      MMP.Flips.IsKawamataLogTerminal sS d K B := fun B h0 h =>
    isKawamataLogTerminal_of_isRealKltPair hQ hK h0 h
  refine ⟨?_, ?_, ?_⟩
  · intro Θq hΘq
    subst hΘq
    exact ExistenceOfLogTerminalModels.exists_finset_canonicalRing_eq_closure hd hC hT hQ hfs
      hproj' hbir hK (hklt _ hΘ0 hΘ)
  · obtain ⟨ε, hε, h⟩ :=
      ExistenceOfLogTerminalModels.exists_pos_forall_isInRelativeDivisorialStableBase
        hd hC sT hT sS hQ f hproj' hbir hfs K Θ (hklt Θ hΘ0 hΘ)
    exact ⟨ε, hε, fun Θ' hs _ _ hc G hG => h Θ' hs hc G hG⟩
  · obtain ⟨ε, hε, r, hr, h⟩ :=
      ExistenceOfLogTerminalModels.exists_fixedPart_subset_stableBase hC hd
        hQ hT hfs hproj' hbir (hklt Θ hΘ0 hΘ)
    refine ⟨ε, hε, r, hr, fun Φ hΦ h0 hΦklt hclose k hk D hD hDk => ?_⟩
    have hDk' : ((k : ℝ) / r) • (Divisor.toRDivisor K + Φ) = Divisor.toRDivisor D := by
      ext P
      have := hDk P
      have hKR : KR.coeff P = ((K.coeff P : ℤ) : ℝ) := rfl
      rw [hKR] at this
      simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
        Divisor.coeff_toRDivisor, smul_eq_mul]
      rw [← this]
    obtain ⟨h1, h2⟩ := h Φ hΦ (hklt Φ h0 hΦklt) hclose k hk D hD hDk'
    exact ⟨(Submodule.ne_bot_iff _).1 h1, h2⟩

end MMP.BCHM
