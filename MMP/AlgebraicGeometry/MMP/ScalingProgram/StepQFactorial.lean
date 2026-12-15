module
public import MMP.AlgebraicGeometry.MMP.Contraction.DivisorialContractionTargetQFactorial
public import MMP.AlgebraicGeometry.MMP.Flip.FlipQFactorial
public import MMP.AlgebraicGeometry.MMP.ScalingProgram.StepTargetNormalProjective

/-!
# `ℚ`-factoriality of the target of a step of the minimal model program

If a rational map `φ` from `X` to `Y` satisfies `IsMMPStep`, so that it is a step of the minimal
model program for `K + Δ` over `U` with contraction `f : X ⟶ Z` and morphism `fY : Y ⟶ Z`, and
`(X, Δ₀)` is Kawamata log terminal for some `ℝ`-divisor `Δ₀`, then `Y` is `ℚ`-factorial.

The variety `Z` is projective, being projective over the projective variety `U`. If the step is
divisorial, `fY` is an isomorphism and `Z` is `ℚ`-factorial as the target of a divisorial
contraction; if the step is a flip, `Y` is `ℚ`-factorial as the flipped variety.

## Main results

* `IsMMPStep.isQFactorial_target`: the target `Y` of a step of the minimal model program for
  `K + Δ` is `ℚ`-factorial, provided `(X, Δ₀)` is klt for some `Δ₀`.

## Implementation notes

The base field is `ℂ`. The klt pair `(X, Δ₀)` is taken with the same canonical divisor `K` (of
dimension `n`) as the step.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.10
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori

section QFactorial

variable {V X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] (f : V ⟶ X) [IsOpenImmersion f]

/-- The restriction of a Cartier divisor along a dominant open immersion is Cartier. -/
private theorem isCartier_comapDomain' [IsDominant f] {D : Divisor X} (h : D.IsCartier) :
    Divisor.IsCartier (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap f) D
      (OpenWeilRestriction.primeDivisorMap_injective f).injOn) := by
  intro x
  obtain ⟨W, hxW, φ, hφ⟩ := h (f x)
  obtain ⟨g, hg, hφg⟩ := MMP.Positivity.exists_ord_eq_of_units φ
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap f)).2 hg)
  refine ⟨f ⁻¹ᵁ W, hxW, φ', fun E hE => ?_⟩
  have hP : ((OpenWeilRestriction.primeDivisorMap f E).support ∩ W).Nonempty := by
    rw [← MMP.Mori.PrimeDivisor.genericPoint_mem_iff]
    exact (congrArg (· ∈ W) (OpenWeilRestriction.genericPoint_primeDivisorMap f E)).mpr
      ((E.genericPoint_mem_iff _).2 hE)
  change D (OpenWeilRestriction.primeDivisorMap f E) = _
  rw [show D (OpenWeilRestriction.primeDivisorMap f E) = D.coeff _ from rfl, hφ _ hP, hφg, hφ',
    MMP.Positivity.ord_functionFieldMap_of_isIso f E _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- `ℚ`-factoriality passes to a normal variety open-immersed in a `ℚ`-factorial one. -/
private theorem isQFactorial_comp_of_isOpenImmersion' {sX : X ⟶ Spec (.of ℂ)}
    (hV : IsNormalVariety ℂ (f ≫ sX)) (h : MMP.Fourfold.IsQFactorial sX) :
    MMP.Fourfold.IsQFactorial (f ≫ sX) := by
  haveI : IsDominant f := MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion f
  refine ⟨hV, fun D => ?_⟩
  obtain ⟨m, hm, hmD⟩ := h.2 (Finsupp.mapDomain (OpenWeilRestriction.primeDivisorMap f) D)
  refine ⟨m, hm, ?_⟩
  have := isCartier_comapDomain' f hmD
  rwa [Finsupp.comapDomain_smul _ _ (OpenWeilRestriction.primeDivisorMap_injective f).injOn,
    Finsupp.comapDomain_mapDomain _ (OpenWeilRestriction.primeDivisorMap_injective f)] at this

end QFactorial

/-- If a rational map `φ` from `X` to `Y` satisfies `IsMMPStep`, so that it is a step of the
minimal model program for `K + Δ` over `U` over `ℂ` with canonical divisor `K` of dimension `n`,
and `(X, Δ₀)` is Kawamata log terminal for some `ℝ`-divisor `Δ₀`, then `Y` is `ℚ`-factorial. -/
@[mmp "lem_bcv_scaling_step_q_factorial"]
public theorem IsMMPStep.isQFactorial_target {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] {π : X ⟶ U} {n : ℕ} {K : Divisor X}
    {Δ : RDivisor X} {R : Set (RelativeNumericalCurveClasses sX π)} {f : X ⟶ Z} {πZ : Z ⟶ U}
    {fY : Y ⟶ Z} {φ : X.RationalMap Y} (h : IsMMPStep sX sU sZ sY π n K Δ R f πZ fY φ)
    {Δ₀ : RDivisor X} (hΔ₀ : MMP.Flips.IsKawamataLogTerminal sX n K Δ₀) :
    MMP.Fourfold.IsQFactorial sY := by
  classical
  obtain ⟨hZn, hZp⟩ := h.isNormalVariety_and_isProjectiveVariety_target
  rcases h.divisorial_or_flip with ⟨hdiv, hiso, -⟩ | hflip
  · haveI : IsIntegral Z := hZn.1.toIsIntegral
    haveI : LocallyOfFiniteType sZ := hZn.1.toLocallyOfFiniteType
    haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
    haveI : IsNormal Z := hZn.2
    have hQ : MMP.Fourfold.IsQFactorial sZ := hdiv.isQFactorial_target hZp hΔ₀
    haveI : IsIntegral Y := h.isNormalVariety.1.toIsIntegral
    haveI : IsOpenImmersion fY := inferInstance
    exact h.comp_eq ▸ isQFactorial_comp_of_isOpenImmersion' fY
      (h.comp_eq.symm ▸ h.isNormalVariety) hQ
  · exact hflip.isQFactorial h.isProjectiveVariety_source hZp hΔ₀

end MMP.BCHM
