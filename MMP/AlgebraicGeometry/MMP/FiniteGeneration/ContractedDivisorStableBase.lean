module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.MMP.Fourfold.StableBase
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient

/-!
# Divisors contracted by a birational contraction and the relative stable base locus

Let `T` be a scheme, `f : S ⟶ T` and `f_Y : Y ⟶ T` morphisms from normal varieties, `μ : S ⤏ Y` a
birational contraction over `T` and `(W, p, q)` a common resolution of `μ` with `f ∘ p = f_Y ∘ q`.
Let `D` be an `ℝ`-Cartier divisor on `S` whose push-forward `μ_* D` is `ℝ`-Cartier, and put
`E = p^* D - q^*(μ_* D)`. If the strict transform `G'` on `W` of a prime divisor `G` of `S` has
positive coefficient in `E`, then `G` lies in the relative divisorial stable base locus of `D` for
`f`.

## Main results

* `RationalMap.IsBirationalContractionOver.isInRelativeDivisorialStableBase`: the prime divisor
  `G` belongs to the relative divisorial stable base locus of `D` for `f`.

## Implementation notes

The strict transform `G'` of `G` is a prime divisor of `W` with `p_* G' = G`, that is
`transformPrimeDivisor p.toRationalMap G' = some G`. The pull-backs `p^* D` and `q^*(μ_* D)` are
`ℝ`-divisors `pD`, `qD` on `W` with `IsRCartierPullback p D pD` and
`IsRCartierPullback q (μ_* D) qD`, which contain `ℝ`-Cartier presentations of `D` and of `μ_* D`.

If `Y` is `ℚ`-factorial, then `μ_* D` is `ℝ`-Cartier for every `ℝ`-Cartier divisor `D` on `S`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips MMP.Fourfold

/-- A prime divisor of `W` is determined by its image under a proper birational morphism of
normal varieties, when that image is a prime divisor. -/
private theorem eq_of_transformPrimeDivisor_eq_some
    {k : Type u} [Field k] {X W : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian W] [IsNormal W]
    (hX : Mori.IsNormalVariety k sX) {f : W ⟶ X} [IsProper f]
    (hW : Mori.IsNormalVariety k (f ≫ sX)) (hf : Mori.IsBirationalMorphism f)
    {P : Mori.PrimeDivisor X} {G₁ G₂ : Mori.PrimeDivisor W}
    (h₁ : Mori.RationalMap.transformPrimeDivisor (X := W) f.toRationalMap G₁ = some P)
    (h₂ : Mori.RationalMap.transformPrimeDivisor (X := W) f.toRationalMap G₂ = some P) :
    G₁ = G₂ := by
  obtain ⟨E, -, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hX hW hf P
  have key : ∀ G, Mori.RationalMap.transformPrimeDivisor (X := W) f.toRationalMap G = some P →
      G = E := by
    intro G hG
    have h := htr (R := ℝ) (Finsupp.single G 1)
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some hG] at h
    by_contra hne
    simp [Finsupp.single_apply, DivisorWithCoeffs.coeff, hne] at h
  exact (key _ h₁).trans (key _ h₂).symm

/-- The coefficient of `φ_* D` along `P` is the coefficient of `D` along the unique prime divisor
`P₀` with `φ_* P₀ = P`. -/
private theorem coeff_transformDivisor_of_unique {A B : Scheme.{u}} (φ : A.RationalMap B)
    {P₀ : Mori.PrimeDivisor A} {P : Mori.PrimeDivisor B}
    (h₀ : Mori.RationalMap.transformPrimeDivisor φ P₀ = some P)
    (hu : ∀ P₁, Mori.RationalMap.transformPrimeDivisor φ P₁ = some P → P₁ = P₀)
    (D : RDivisor A) :
    (Mori.RationalMap.transformDivisor φ D).coeff P = D.coeff P₀ := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' =>
    rw [map_add, DivisorWithCoeffs.coeff_add, h, h', DivisorWithCoeffs.coeff_add]
  | single P₁ r =>
    rw [Mori.RationalMap.transformDivisor_single]
    rcases hP₁ : Mori.RationalMap.transformPrimeDivisor φ P₁ with _ | F
    · have hne : P₁ ≠ P₀ := fun h => by rw [h, h₀] at hP₁; cases hP₁
      simp [DivisorWithCoeffs.coeff, Finsupp.single_apply, hne.symm]
    · by_cases hF : F = P
      · subst hF
        obtain rfl := hu P₁ hP₁
        simp [DivisorWithCoeffs.coeff]
      · have hne : P₁ ≠ P₀ := fun h => by
          rw [h, h₀] at hP₁
          exact hF (Option.some.inj hP₁).symm
        simp [DivisorWithCoeffs.coeff, Finsupp.single_apply, hne.symm, Ne.symm hF]

/-- At the strict transform `P'` on `W` of a prime divisor `P` of `Y`, the divisors `p^* D` and
`q^*(μ_* D)` have the same coefficient, when `μ` extracts no divisor. -/
private theorem coeff_sub_eq_zero_of_transformPrimeDivisor_eq_some
    {k : Type u} [Field k] {S Y T W : Scheme.{u}}
    {sS : S ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsLocallyNoetherian S] [IsNormal S]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian W] [IsNormal W]
    (hS : Mori.IsNormalVariety k sS) (hY : Mori.IsNormalVariety k sY)
    {f : S ⟶ T} {fY : Y ⟶ T} {μ : S.RationalMap Y}
    (hμ : IsBirationalContractionOver f fY μ)
    {p : W ⟶ S} {q : W ⟶ Y} (hpq : IsCommonResolution sS sY μ p q)
    {D : RDivisor S} {pD qD : RDivisor W}
    (hpD : IsRCartierPullback p D pD)
    (hqD : IsRCartierPullback q (Mori.RationalMap.transformDivisor μ D) qD)
    {P' : Mori.PrimeDivisor W} {P : Mori.PrimeDivisor Y}
    (hP' : Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap P' = some P) :
    (pD - qD).coeff P' = 0 := by
  classical
  have hWp : Mori.IsNormalVariety k (p ≫ sS) := hpq.isNormalVariety
  have hWq : Mori.IsNormalVariety k (q ≫ sY) := hpq.comp_eq_comp ▸ hWp
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  have hp := hpq.isBirationalMorphism_fst
  have hq := hpq.isBirationalMorphism_snd
  haveI : IsSeparated (S ↘ ⊤_ Scheme) := by
    have := hS.1
    rw [show (S ↘ ⊤_ Scheme) = sS ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hsnd := fun B : RDivisor W =>
    MMP.Mori.IsCommonResolution.transformDivisor_snd_eq hS hY hμ hpq B
  have S1 : ∀ (G : Mori.PrimeDivisor W) (P₁ : Mori.PrimeDivisor S),
      Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P₁ →
      Mori.RationalMap.transformPrimeDivisor μ P₁ = some P →
      Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap G = some P := by
    intro G P₁ h1 h2
    have h := hsnd (Finsupp.single G (1 : ℝ))
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some h1,
      Mori.RationalMap.transformDivisor_single_of_eq_some h2] at h
    rcases hq' : Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap G with _ | F
    · rw [Mori.RationalMap.transformDivisor_single_of_eq_none hq'] at h
      exfalso
      have := congrArg (fun d : RDivisor Y => d P) h
      simp at this
    · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hq'] at h
      have : F = P := Finsupp.single_left_injective one_ne_zero h
      rw [this]
  have S2 : ∀ G : Mori.PrimeDivisor W,
      Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap G = some P →
      ∃ P₀, Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P₀ ∧
        Mori.RationalMap.transformPrimeDivisor μ P₀ = some P := by
    intro G hG
    have h := hsnd (Finsupp.single G (1 : ℝ))
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some hG] at h
    rcases hp' : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G with _ | P₀
    · rw [Mori.RationalMap.transformDivisor_single_of_eq_none hp', map_zero] at h
      exfalso
      have := congrArg (fun d : RDivisor Y => d P) h
      simp at this
    · refine ⟨P₀, rfl, ?_⟩
      rw [Mori.RationalMap.transformDivisor_single_of_eq_some hp'] at h
      rcases hm : Mori.RationalMap.transformPrimeDivisor μ P₀ with _ | F
      · rw [Mori.RationalMap.transformDivisor_single_of_eq_none hm] at h
        exfalso
        have := congrArg (fun d : RDivisor Y => d P) h
        simp at this
      · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hm] at h
        have : F = P := (Finsupp.single_left_injective one_ne_zero h).symm
        rw [this]
  obtain ⟨P₀, hp0, hμ0⟩ := S2 P' hP'
  have huniq : ∀ P₁, Mori.RationalMap.transformPrimeDivisor μ P₁ = some P → P₁ = P₀ := by
    intro P₁ h1
    obtain ⟨E₁, hE₁, -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hS hWp hp P₁
    have hE₁p : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap E₁ = some P₁ :=
      (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p E₁ P₁).2 hE₁
    have := eq_of_transformPrimeDivisor_eq_some hY hWq hq (S1 E₁ P₁ hE₁p h1) hP'
    subst this
    rw [hp0] at hE₁p
    exact (Option.some.inj hE₁p).symm
  have hc1 : pD.coeff P' = D.coeff P₀ :=
    IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hS hWp hp hpD hp0
  have hc2 : qD.coeff P' = (Mori.RationalMap.transformDivisor μ D).coeff P :=
    IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hY hWq hq hqD hP'
  rw [DivisorWithCoeffs.coeff_sub, hc1, hc2, coeff_transformDivisor_of_unique μ hμ0 huniq,
    sub_self]

/-- Let `μ : S ⤏ Y` be a birational contraction over `T` (for `f : S ⟶ T`, `f_Y : Y ⟶ T`) of
normal varieties, and `(W, p, q)` a common resolution of `μ` with `f ∘ p = f_Y ∘ q`. If `pD` and
`qD` are pull-backs of `D` and `μ_* D` to `W`, and the strict transform `G'` of a prime divisor
`G` of `S` has positive coefficient in `pD - qD`, then `G` belongs to the relative divisorial
stable base locus of `D` for `f`. -/
@[mmp "lem_bqp_exceptional_stable_base"]
public theorem IsBirationalContractionOver.isInRelativeDivisorialStableBase
    {k : Type u} [Field k] {S Y T W : Scheme.{u}}
    {sS : S ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian W] [IsNormal W]
    (hS : Mori.IsNormalVariety k sS) (hY : Mori.IsNormalVariety k sY)
    {f : S ⟶ T} {fY : Y ⟶ T} {μ : S.RationalMap Y}
    (hμ : IsBirationalContractionOver f fY μ)
    {p : W ⟶ S} {q : W ⟶ Y} (hpq : IsCommonResolution sS sY μ p q) (hfpq : p ≫ f = q ≫ fY)
    {D : RDivisor S} {pD qD : RDivisor W}
    (hpD : IsRCartierPullback p D pD)
    (hqD : IsRCartierPullback q (Mori.RationalMap.transformDivisor μ D) qD)
    {G : Mori.PrimeDivisor S} {G' : Mori.PrimeDivisor W}
    (hG' : Mori.RationalMap.transformPrimeDivisor p.toRationalMap G' = some G)
    (hpos : 0 < (pD - qD).coeff G') :
    IsInRelativeDivisorialStableBase f D G := by
  classical
  have hWp : Mori.IsNormalVariety k (p ≫ sS) := hpq.isNormalVariety
  have hWq : Mori.IsNormalVariety k (q ≫ sY) := hpq.comp_eq_comp ▸ hWp
  haveI : IsIntegral S := hS.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  have hp := hpq.isBirationalMorphism_fst
  have hq := hpq.isBirationalMorphism_snd
  haveI := hp.isDominant
  haveI := hq.isDominant
  haveI : CompactSpace Y := by
    have := hY.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace sY
  haveI : CompactSpace W := by
    have := hWp.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sS)
  haveI : IsSeparated (S ↘ ⊤_ Scheme) := by
    have := hS.1
    rw [show (S ↘ ⊤_ Scheme) = sS ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hpt : ∀ t : W, f (p t) = fY (q t) := fun t => by
    rw [← Scheme.Hom.comp_apply, hfpq, Scheme.Hom.comp_apply]
  have hG'gen : p G'.genericPoint = G.genericPoint :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G' G).1 hG'
  obtain ⟨E₀, hE₀gen, hiso₀, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hS hWp hp G
  have hE₀ : E₀ = G' := eq_of_transformPrimeDivisor_eq_some hS hWp hp
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p E₀ G).2 hE₀gen) hG'
  haveI hiso : IsIso (p.stalkMap G'.genericPoint) := hE₀ ▸ hiso₀
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) := by
    have := hY.1
    rw [show (Y ↘ ⊤_ Scheme) = sY ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  set E : RDivisor W := pD - qD with hEdef
  have hpull : pD = qD + E := by rw [hEdef]; abel
  intro U hU s a g hLeff
  choose ψ _ hψeq using fun j => exists_pullbackRationalFunction_eq hq
    (pullbackRationalFunction p (g j)
      (Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant p _))
  have hGL := isRCartierPullback_add_sum_principal p hpD a g
  have hGL' := isRCartierPullback_add_sum_principal q hqD a ψ
  have hrel : pD + ∑ j, a j • Divisor.toRDivisor (MMP.Mori.principalDivisor
        (pullbackRationalFunction p (g j)
          (Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant p _))) =
      (qD + ∑ j, a j • Divisor.toRDivisor (MMP.Mori.principalDivisor
        (pullbackRationalFunction q (ψ j)
          (Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant q _)))) + E := by
    rw [hpull]
    simp_rw [hψeq]
    abel
  have hLeff' : ∀ P : MMP.Mori.PrimeDivisor S, (P.support ∩ (f ⁻¹ᵁ U : Set S)).Nonempty →
      0 ≤ (D + ∑ j, a j • Divisor.toRDivisor (MMP.Mori.principalDivisor (g j))).coeff P :=
    hLeff
  have hmeetP : ∀ P' : MMP.Mori.PrimeDivisor W, ∀ P : MMP.Mori.PrimeDivisor Y,
      q P'.genericPoint = P.genericPoint → (P.support ∩ (fY ⁻¹ᵁ U : Set Y)).Nonempty →
      (P'.support ∩ (p ⁻¹ᵁ (f ⁻¹ᵁ U) : Set W)).Nonempty := by
    intro P' P hgen hP
    refine (P'.genericPoint_mem_iff _).mp ?_
    change f (p P'.genericPoint) ∈ U
    rw [hpt, hgen]
    exact (P.genericPoint_mem_iff (fY ⁻¹ᵁ U)).mpr hP
  have hL'eff : ∀ P : MMP.Mori.PrimeDivisor Y, (P.support ∩ (fY ⁻¹ᵁ U : Set Y)).Nonempty →
      0 ≤ (Mori.RationalMap.transformDivisor μ D +
        ∑ j, a j • Divisor.toRDivisor (MMP.Mori.principalDivisor (ψ j))).coeff P := by
    intro P hP
    obtain ⟨P', hP'gen, hiso', -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hY hWq hq P
    have hE0 : E.coeff P' = 0 :=
      coeff_sub_eq_zero_of_transformPrimeDivisor_eq_some hS hY hμ hpq hpD hqD
        ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q P' P).2 hP'gen)
    have h1 := coeff_nonneg_of_isRCartierPullback_of_isEffectiveOn p hGL hLeff' P'
      (hmeetP P' P hP'gen hP)
    rw [hrel, DivisorWithCoeffs.coeff_add, hE0, add_zero,
      coeff_eq_of_isRCartierPullback P' P hP'gen hGL'] at h1
    exact h1
  have hmeetG : (G'.support ∩ (q ⁻¹ᵁ (fY ⁻¹ᵁ U) : Set W)).Nonempty := by
    refine (G'.genericPoint_mem_iff _).mp ?_
    change fY (q G'.genericPoint) ∈ U
    rw [← hpt, hG'gen]
    exact hU
  have h2 := coeff_nonneg_of_isRCartierPullback_of_isEffectiveOn q hGL' hL'eff G' hmeetG
  have h3 := coeff_eq_of_isRCartierPullback G' G hG'gen hGL
  change 0 < (D + ∑ j, a j • Divisor.toRDivisor (MMP.Mori.principalDivisor (g j))).coeff G
  rw [← h3, hrel, DivisorWithCoeffs.coeff_add]
  exact lt_of_lt_of_le hpos (le_add_of_nonneg_left h2)

end MMP.BCHM.RationalMap
