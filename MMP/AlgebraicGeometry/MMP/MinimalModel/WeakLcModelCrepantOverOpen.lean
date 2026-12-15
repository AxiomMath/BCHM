module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModelContractsPositiveDiscrepancy
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Morphisms.Birational.TwoOutOfThree

/-!
# A weak log canonical model is small and crepant over an open set

Let `X̄` be a normal quasi-projective variety, `X ⊆ X̄` an open subset and `g : Ȳ ⟶ X̄` a
projective birational morphism from a normal variety, with `Ȳ_X = g⁻¹(X)`. Let `(X, Δ)` be a log
pair and `(Ȳ, Γ)` a log canonical pair with `g_* K_Ȳ = K_X̄`, such that
`(K_Ȳ + Γ)|_{Ȳ_X} = g^*(K_X + Δ) + F` for an `ℝ`-divisor `F ≥ 0` on `Ȳ_X` whose support is the
union of the prime divisors of `Ȳ_X` exceptional over `X`. If `φ : Ȳ ⤏ Ỹ` is a weak log canonical
model of `K_Ȳ + Γ` over `X̄`, with structure morphism `ỹ : Ỹ ⟶ X̄`, and `t : Ỹ_X ⟶ X` is the
restriction of `ỹ` over `X`, then `t` contracts no divisor — the image of every prime divisor of
`Ỹ_X` is a prime divisor of `X` — and `t` is crepant:
`(K_Ỹ + Γ̃)|_{Ỹ_X} = t^*(K_X + Δ)`, where `K_Ỹ = φ_* K_Ȳ` and `Γ̃ = φ_* Γ`.

## Main results

* `IsWeakLogCanonicalModel.image_primeDivisor_and_isRCartierPullback_restrictOpen`: the restriction
  `t : Ỹ_X ⟶ X` contracts no divisor and `(K_Ỹ + Γ̃)|_{Ỹ_X} = t^*(K_X + Δ)`.

## Implementation notes

The varieties are over a field `k` of characteristic zero, as the negativity lemma
`Flips.isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor` requires, whereas
[BCHM] works over `ℂ`.

The open subset `X` is `X : X̄.Opens`, a `k`-variety through `X.ι ≫ s_X̄`; `Ȳ_X` and `Ỹ_X` are the
preimages `g ⁻¹ᵁ X` and `ỹ ⁻¹ᵁ X`, and the restrictions of `g` and `ỹ` over `X` are `g ∣_ X` and
`ỹ ∣_ X`. The restriction of a divisor to an open subscheme is
`Mori.DivisorWithCoeffs.restrictOpen`, and `K_X = K_X̄|_X`.

The pull-back `g^*(K_X + Δ)` is a divisor `G` with `Flips.IsRCartierPullback (g ∣_ X) (K_X + Δ) G`,
which includes that `K_X + Δ` is `ℝ`-Cartier. The conclusion that `(K_Ỹ + Γ̃)|_{Ỹ_X}` is the
pull-back `t^*(K_X + Δ)` is stated with `Flips.IsRCartierPullback`. The divisor `K_Ỹ + Γ̃` is the
birational transform `φ_* (K_Ȳ + Γ)`, the divisor of `BCHM.RationalMap.IsWeakLogCanonicalModel`. A
prime divisor of `Ȳ_X` is exceptional over `X` in the sense of `Flips.IsExceptionalPrimeDivisor`,
and the condition on the support of `F` is stated coefficientwise. That the image `t(Q)` of a prime
divisor `Q` of `Ỹ_X` is a prime divisor of `X` is the equality of the image `t(Q)` with the support
of a prime divisor of `X`.

That `(Ȳ, Γ)` is log canonical, with canonical divisor `K_Ȳ`, and that `Ȳ` is a normal variety
are part of `BCHM.RationalMap.IsWeakLogCanonicalModel`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §2.4
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

/-- The push-forward of divisors commutes with the change of coefficients `ℤ → ℝ`. -/
private theorem transformDivisor_toRDivisor_aux {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := fun Z Q => by
      rw [Divisor.toRDivisor]
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero Divisor.toRDivisor).symm
    · exact (h1 Y' Q).symm

end Aux

/-- **A weak log canonical model is small and crepant over an open set.** Let `X̄` be a normal
quasi-projective variety, `X ⊆ X̄` open, `g : Ȳ ⟶ X̄` a projective birational morphism, `(X, Δ)`
a log pair and `(Ȳ, Γ)` a log canonical pair with `g_* K_Ȳ = K_X̄`, such that
`(K_Ȳ + Γ)|_{g⁻¹(X)} = g^*(K_X + Δ) + F` with `F ≥ 0` supported exactly on the prime divisors of
`g⁻¹(X)` exceptional over `X`. If `φ : Ȳ ⤏ Ỹ` is a weak log canonical model of `K_Ȳ + Γ` over
`X̄` with structure morphism `ỹ`, and `t = ỹ ∣_ X`, then `t(Q)` is a prime divisor of `X` for
every prime divisor `Q` of `ỹ⁻¹(X)`, and `(φ_* (K_Ȳ + Γ))|_{ỹ⁻¹(X)} = t^*(K_X + Δ)`. -/
@[mmp "lem_bqp_crepant_over_open"]
public theorem IsWeakLogCanonicalModel.image_primeDivisor_and_isRCartierPullback_restrictOpen
    {k : Type u} [Field k] [CharZero k] {Xbar Ybar Yt : Scheme.{u}}
    {sXbar : Xbar ⟶ Spec (.of k)} {sYbar : Ybar ⟶ Spec (.of k)} {sYt : Yt ⟶ Spec (.of k)}
    [IsLocallyNoetherian Xbar] [IsNormal Xbar]
    [IsIntegral Ybar] [IsLocallyNoetherian Ybar] [IsNormal Ybar] [CompactSpace Ybar]
    [LocallyOfFiniteType sYbar] [IsLocallyNoetherian Yt] [IsNormal Yt]
    (hXbar : Mori.IsQuasiProjectiveVariety k sXbar) (X : Xbar.Opens)
    {g : Ybar ⟶ Xbar} (hg : IsGrothendieckProjective g) (hgb : IsBirationalMorphism g)
    (hgs : g ≫ sXbar = sYbar)
    {n : ℕ} {KXbar : Divisor Xbar} {KYbar : Divisor Ybar}
    (hK : RationalMap.transformDivisor g.toRationalMap KYbar = KXbar)
    {Δ : RDivisor X.toScheme} (hΔ : IsLogPair (X.ι ≫ sXbar) Δ)
    {Γ : RDivisor Ybar} {G F : RDivisor (g ⁻¹ᵁ X).toScheme}
    (hG : IsRCartierPullback (g ∣_ X)
      (Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen X KXbar) + Δ) G)
    (hF : DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ X) (Divisor.toRDivisor KYbar + Γ) = G + F)
    (hF0 : 0 ≤ F)
    (hFsupp : ∀ P : Mori.PrimeDivisor (g ⁻¹ᵁ X).toScheme,
      F.coeff P ≠ 0 ↔ IsExceptionalPrimeDivisor (X.ι ≫ sXbar) (g ∣_ X) P)
    {yt : Yt ⟶ Xbar} (hyts : yt ≫ sXbar = sYt) {φ : Ybar.RationalMap Yt}
    (hφ : IsWeakLogCanonicalModel sYbar sYt g yt n KYbar Γ φ) :
    (∀ Q : Mori.PrimeDivisor (yt ⁻¹ᵁ X).toScheme,
      ∃ P : Mori.PrimeDivisor X.toScheme, (yt ∣_ X) '' Q.support = P.support) ∧
    IsRCartierPullback (yt ∣_ X)
      (Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen X KXbar) + Δ)
      (DivisorWithCoeffs.restrictOpen (yt ⁻¹ᵁ X)
        (RationalMap.transformDivisor φ (Divisor.toRDivisor KYbar + Γ))) := by
  classical
  have hXv : IsNormalVariety k sXbar :=
    ⟨((isQuasiProjectiveVariety_iff k sXbar).1 hXbar).1, inferInstance⟩
  have hYv : IsNormalVariety k sYbar := hφ.isLogCanonical.1.isNormalVariety
  have hYtq := (isQuasiProjectiveVariety_iff k sYt).1 hφ.isQuasiProjectiveVariety_target
  have hYtv : IsNormalVariety k sYt := ⟨hYtq.1, inferInstance⟩
  haveI : IsIntegral Xbar := hXv.1.toIsIntegral
  haveI : IsIntegral Yt := hYtv.1.toIsIntegral
  haveI : QuasiCompact sYt := hYtv.1.toQuasiCompact
  haveI : IsProper g := hg.isProper
  haveI : IsSeparated (Ybar ↘ Limits.terminal Scheme) := by
    haveI := hYv.1.toIsSeparated
    rw [show (Ybar ↘ Limits.terminal Scheme) = sYbar ≫ (Spec (.of k) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (Yt ↘ Limits.terminal Scheme) := by
    haveI := hYtv.1.toIsSeparated
    rw [show (Yt ↘ Limits.terminal Scheme) = sYt ≫ (Spec (.of k) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : Xbar.IsSeparated := by
    haveI := hXv.1.toIsSeparated
    refine ⟨?_⟩
    rw [show (Limits.terminal.from Xbar) = sXbar ≫ (Limits.terminal.from (Spec (.of k))) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨hbc, W, p, q, hres, hWlN, hWN, pD, qD', hpD, hqD', hE0, hEexc⟩ := hφ.isNonPositive
  haveI := hWlN
  haveI := hWN
  haveI : IsProper yt := hbc.isGrothendieckProjective_target.isProper
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsIntegral W := hres.isNormalVariety.1.toIsIntegral
  have hcomm : p ≫ g = q ≫ yt := hres.comp_eq_comp_of_isOver hbc.isOver
  have hqs : q ≫ sYt = p ≫ sYbar := hres.comp_eq_comp
  have hytb : IsBirationalMorphism yt := by
    refine hres.isBirationalMorphism_snd.of_comp ?_
    rw [← hcomm]
    exact isBirationalMorphism_comp hres.isBirationalMorphism_fst hgb
  haveI : IsDominant yt := hytb.isDominant
  have hgY : IsNormalVariety k (g ≫ sXbar) := by rw [hgs]; exact hYv
  have hKconv : DivisorWithCoeffs.restrictOpen X
      (Mori.RationalMap.transformDivisor g.toRationalMap (Divisor.toRDivisor KYbar)) =
      Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen X KXbar) := by
    rw [transformDivisor_toRDivisor_aux, hK, DivisorWithCoeffs.restrictOpen_toRDivisor]
  have hG' : IsRCartierPullback (g ∣_ X)
      (DivisorWithCoeffs.restrictOpen X
        (Mori.RationalMap.transformDivisor g.toRationalMap (Divisor.toRDivisor KYbar)) + Δ) G := by
    rw [hKconv]; exact hG
  have hcpt : ∀ w : W, g (p w) = yt (q w) := fun w => by
    change (p ≫ g) w = (q ≫ yt) w
    rw [hcomm]
  have keyA : ∀ Q : Mori.PrimeDivisor (yt ⁻¹ᵁ X).toScheme,
      ∃ P : Mori.PrimeDivisor X.toScheme, (yt ∣_ X) Q.genericPoint = P.genericPoint ∧
        (DivisorWithCoeffs.restrictOpen (yt ⁻¹ᵁ X)
          (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor KYbar + Γ))).coeff Q =
        (Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen X KXbar) + Δ).coeff P := by
    intro Q
    haveI : Nonempty (yt ⁻¹ᵁ X) := ⟨Q.genericPoint⟩
    set Q' : Mori.PrimeDivisor Yt := OpenWeilRestriction.primeDivisorMap (yt ⁻¹ᵁ X).ι Q with hQ'
    have hQ'gen : Q'.genericPoint = (yt ⁻¹ᵁ X).ι Q.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap _ Q
    have hQ'X : yt Q'.genericPoint ∈ X := by
      rw [hQ'gen]; exact Q.genericPoint.2
    haveI : Nonempty X := ⟨⟨yt Q'.genericPoint, hQ'X⟩⟩
    have hUv : IsNormalVariety k (X.ι ≫ sXbar) := hXv.restrictOpen X
    obtain ⟨P', hφP'⟩ : ∃ P' : Mori.PrimeDivisor Ybar,
        Mori.RationalMap.transformPrimeDivisor φ P' = some Q' := by
      by_contra h
      exact hbc.not_isInverseExceptional Q' (fun P' hP' => h ⟨P', hP'⟩)
    obtain ⟨E, hEP, hEiso, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0}
        hYv hres.isNormalVariety hres.isBirationalMorphism_fst P'
    have hsome : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap E = some P' :=
      (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p E P').mpr hEP
    have h1 := Mori.IsCommonResolution.transformDivisor_snd_eq hYv hYtv hbc hres
      (Finsupp.single E (1 : ℝ))
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some hsome,
      Mori.RationalMap.transformDivisor_single_of_eq_some hφP'] at h1
    have hqE : q E.genericPoint = Q'.genericPoint := by
      rcases hq : Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap E with _ | Q''
      · rw [Mori.RationalMap.transformDivisor_single_of_eq_none hq] at h1
        exact absurd h1.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
      · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hq] at h1
        have : Q'' = Q' := Finsupp.single_left_injective one_ne_zero h1
        rw [this] at hq
        exact (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff q E Q').mp hq
    have hgP' : g P'.genericPoint = yt Q'.genericPoint := by
      rw [← hEP, ← hqE]; exact hcpt E.genericPoint
    have hmem : P'.genericPoint ∈ g ⁻¹ᵁ X := by
      change g P'.genericPoint ∈ X
      rw [hgP']; exact hQ'X
    haveI : Nonempty (g ⁻¹ᵁ X) := ⟨⟨P'.genericPoint, hmem⟩⟩
    have hVv' : IsNormalVariety k ((g ∣_ X) ≫ X.ι ≫ sXbar) := by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hgs]
      exact hYv.restrictOpen (g ⁻¹ᵁ X)
    have hPU : (P'.support ∩ ((g ⁻¹ᵁ X : Ybar.Opens) : Set Ybar)).Nonempty :=
      (P'.genericPoint_mem_iff (g ⁻¹ᵁ X)).mp hmem
    have hnotexc : ¬ IsExceptionalPrimeDivisor sXbar g P' := fun hexc => by
      have := IsWeakLogCanonicalModel.transformPrimeDivisor_eq_none_of_isExceptional hXbar X hgs
        hg hgb hΔ hG' hF0 hFsupp hF hφ hPU hexc
      rw [hφP'] at this
      exact absurd this (by simp)
    obtain ⟨R, hgR, -, -⟩ :=
      Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
        hXv g hgY hgb P' hnotexc
    have hRX : R.genericPoint ∈ X := by rw [← hgR]; exact hmem
    obtain ⟨P, hPR⟩ := MMP.Threefold.Resolution.exists_primeDivisorMap_eq X R hRX
    have hPgen : X.ι P.genericPoint = R.genericPoint := by
      rw [← hPR]; exact (OpenWeilRestriction.genericPoint_primeDivisorMap X.ι P).symm
    have hmr : ∀ z : (yt ⁻¹ᵁ X).toScheme, X.ι ((yt ∣_ X) z) = yt ((yt ⁻¹ᵁ X).ι z) := fun z => by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    have hgmr : ∀ z : (g ⁻¹ᵁ X).toScheme, X.ι ((g ∣_ X) z) = g ((g ⁻¹ᵁ X).ι z) := fun z => by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    have htQ : (yt ∣_ X) Q.genericPoint = P.genericPoint := by
      apply X.ι.isOpenEmbedding.injective
      rw [hmr, hPgen, ← hQ'gen, ← hgP']
      exact hgR
    refine ⟨P, htQ, ?_⟩
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    change (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor KYbar + Γ)).coeff Q' = _
    have hφq : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor KYbar + Γ) =
        Mori.RationalMap.transformDivisor (X := W) q.toRationalMap pD := by
      rw [Mori.IsCommonResolution.transformDivisor_snd_eq hYv hYtv hbc hres pD,
        transformDivisor_of_isRCartierPullback hYv hres.isNormalVariety
          hres.isBirationalMorphism_fst hpD]
    have hqW : IsNormalVariety k (q ≫ sYt) := by rw [hqs]; exact hres.isNormalVariety
    have hnotexcE : ¬ IsExceptionalPrimeDivisor sYt q E := by
      rw [Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hYtv hqW
        hres.isBirationalMorphism_snd E, hqE, Q'.coheight_genericPoint]
      norm_num
    obtain ⟨P1, hP1, -, htr⟩ :=
      Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
        hYtv q hqW hres.isBirationalMorphism_snd E hnotexcE
    have hP1Q : P1 = Q' :=
      AlgebraicGeometry.PrimeDivisor.genericPoint_injective (hP1.symm.trans hqE)
    have hc1 : (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor KYbar + Γ)).coeff Q' =
        pD.coeff E := by
      rw [hφq, ← hP1Q]; exact htr pD
    haveI := hEiso
    have hc2 : pD.coeff E = (Divisor.toRDivisor KYbar + Γ).coeff P' :=
      MMP.Fourfold.coeff_eq_of_isRCartierPullback E P' hEP hpD
    obtain ⟨PX, hPX⟩ := MMP.Threefold.Resolution.exists_primeDivisorMap_eq (g ⁻¹ᵁ X) P' hmem
    have hPXgen : (g ⁻¹ᵁ X).ι PX.genericPoint = P'.genericPoint := by
      rw [← hPX]; exact (OpenWeilRestriction.genericPoint_primeDivisorMap _ PX).symm
    have hc3 : (Divisor.toRDivisor KYbar + Γ).coeff P' = (G + F).coeff PX := by
      rw [← hF, DivisorWithCoeffs.coeff_restrictOpen, hPX]
    have hgXPX : (g ∣_ X) PX.genericPoint = P.genericPoint := by
      apply X.ι.isOpenEmbedding.injective
      rw [hgmr, hPXgen, hPgen]
      exact hgR
    have hFPX : F.coeff PX = 0 := by
      by_contra hne
      have hexc := (hFsupp PX).mp hne
      have h2 := (Helpers_lem_bqp_exceptional_contracted.isExceptionalPrimeDivisor_iff_two_le_coheight hUv hVv' 
        (isBirationalMorphism_morphismRestrict hgb X) PX).mp hexc
      rw [hgXPX, P.coheight_genericPoint] at h2
      norm_num at h2
    haveI : IsDominant (g ∣_ X) := (isBirationalMorphism_morphismRestrict hgb X).isDominant
    have hbijgX := (isBirationalMorphism_morphismRestrict hgb X).functionFieldMap_bijective
    haveI : IsIso ((g ∣_ X).stalkMap PX.genericPoint) := by
      haveI := P.isDiscreteValuationRing_localRing
      haveI : ValuationRing (X.toScheme.presheaf.stalk ((g ∣_ X) PX.genericPoint)) := by
        rw [hgXPX]; infer_instance
      exact MMP.Positivity.isIso_stalkMap_of_valuationRing (g ∣_ X) hbijgX _
    have hc4 : G.coeff PX = (Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen X KXbar) + Δ).coeff P :=
      MMP.Fourfold.coeff_eq_of_isRCartierPullback PX P hgXPX hG
    have hadd : (G + F).coeff PX = G.coeff PX + F.coeff PX := by
      simp [DivisorWithCoeffs.coeff_apply]
    rw [hc1, hc2, hc3, hadd, hFPX, hc4, add_zero]
  by_cases hXne : Nonempty X
  swap
  · have hXe : IsEmpty X := not_nonempty_iff.mp hXne
    have hPe : IsEmpty (Mori.PrimeDivisor X.toScheme) := ⟨fun P => hXe.false P.genericPoint⟩
    have hQe : IsEmpty (Mori.PrimeDivisor (yt ⁻¹ᵁ X).toScheme) :=
      ⟨fun Q => hXe.false ⟨yt Q.genericPoint.1, Q.genericPoint.2⟩⟩
    refine ⟨fun Q => (hQe.false Q).elim, ?_⟩
    refine ⟨0, fun _ => 0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, ?_,
      fun j => j.elim0, ?_⟩
    · ext P; exact (hPe.false P).elim
    · ext Q; exact (hQe.false Q).elim
  · obtain ⟨x0⟩ := hXne
    have hsurj : Function.Surjective yt := by
      have h1 : Set.range yt = Set.univ :=
        (yt.isClosedMap.isClosed_range.closure_eq).symm.trans
          (DenseRange.closure_range (IsDominant.denseRange (f := yt)))
      exact Set.range_eq_univ.mp h1
    obtain ⟨z0, hz0⟩ := hsurj x0.1
    haveI : Nonempty X := ⟨x0⟩
    haveI : Nonempty (yt ⁻¹ᵁ X) := ⟨⟨z0, by change yt z0 ∈ X; rw [hz0]; exact x0.2⟩⟩
    have hytbX : IsBirationalMorphism (yt ∣_ X) := isBirationalMorphism_morphismRestrict hytb X
    haveI : IsDominant (yt ∣_ X) := hytbX.isDominant
    have hZv : IsNormalVariety k ((yt ⁻¹ᵁ X).ι ≫ sYt) := hYtv.restrictOpen (yt ⁻¹ᵁ X)
    haveI : QuasiCompact ((yt ⁻¹ᵁ X).ι ≫ sYt) := hZv.1.toQuasiCompact
    haveI : CompactSpace (yt ⁻¹ᵁ X) :=
      QuasiCompact.compactSpace_of_compactSpace ((yt ⁻¹ᵁ X).ι ≫ sYt)
    refine ⟨fun Q => ?_, ?_⟩
    · obtain ⟨P, hgen, -⟩ := keyA Q
      refine ⟨P, ?_⟩
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        ← (yt ∣_ X).isClosedMap.closure_image_eq_of_continuous (yt ∣_ X).continuous,
        Set.image_singleton, hgen]
    · obtain ⟨hLcc, -⟩ := Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hG
      obtain ⟨T, hT, -⟩ := existsUnique_isRCartierPullback (yt ∣_ X) hLcc
      have hTeq : DivisorWithCoeffs.restrictOpen (yt ⁻¹ᵁ X)
          (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor KYbar + Γ)) = T := by
        ext Q
        obtain ⟨P, hgen, hcoef⟩ := keyA Q
        have hbij := hytbX.functionFieldMap_bijective
        haveI : IsIso ((yt ∣_ X).stalkMap Q.genericPoint) := by
          haveI := P.isDiscreteValuationRing_localRing
          haveI : ValuationRing (X.toScheme.presheaf.stalk ((yt ∣_ X) Q.genericPoint)) := by
            rw [hgen]; infer_instance
          exact MMP.Positivity.isIso_stalkMap_of_valuationRing (yt ∣_ X) hbij _
        have hTQ : T.coeff Q =
            (Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen X KXbar) + Δ).coeff P :=
          MMP.Fourfold.coeff_eq_of_isRCartierPullback Q P hgen hT
        exact hcoef.trans hTQ.symm
      rw [hTeq]; exact hT

end MMP.BCHM.RationalMap
