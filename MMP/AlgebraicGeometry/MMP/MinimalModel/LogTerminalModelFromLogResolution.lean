module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.Birational.StrictTransform
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackCoefficient
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalSetComponents
public import MMP.AlgebraicGeometry.Morphisms.Birational.MorphismInCodimOne
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardComp
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.MMP.Contraction.ProjectiveBirationalContraction
public import MMP.AlgebraicGeometry.Divisor.Negativity.NegativityLemma
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefWeakModelStep
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NefModelEquivalence
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompResolution
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback
public import MMP.AlgebraicGeometry.Morphisms.Birational.IsOverComp
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform

/-!
# Log terminal models from a log resolution

Let `π : X ⟶ U` be a projective morphism of normal quasi-projective varieties, `(X, Δ)` a klt
pair with `Δ ≥ 0` and `f : Z ⟶ X` a projective log resolution of `(X, Δ)`. Write the log
pull-back as `K_Z + Φ₀ = f^*(K_X + Δ) + E` with `Φ₀, E ≥ 0` without common components,
`f_* Φ₀ = Δ` and every component of `E` exceptional over `X`, and let `F ≥ 0` be a divisor with
`Supp F = Ex(f)`. If `η > 0` and `φ : Z ⤏ W` is a log terminal model of `K_Z + Φ₀ + η F` over
`U`, then `ψ = φ ∘ f⁻¹ : X ⤏ W` is a log terminal model of `K_X + Δ` over `U`.

## Main results

* `BCHM.RationalMap.IsLogTerminalModel.of_isLogResolution`: `φ ∘ f⁻¹` is a log terminal model
  of `K_X + Δ` over `U`.

## Implementation notes

The varieties are over `ℂ`, as in [BCHM], with structure morphisms `sX`, `sW`, `sU`; the
structure morphism of `Z` is `f ≫ sX`, and `π ∘ f` is `f ≫ π`. The base `U` is quasi-projective,
with `π ≫ sU = sX` and `πW ≫ sU = sW`.

The birational map `ψ = φ ∘ f⁻¹` is characterised by `ψ ∘ f = φ`, i.e.
`f.toRationalMap.comp ψ = φ` for Mathlib's `AlgebraicGeometry.Scheme.RationalMap.comp`; since
`f` is birational this determines `ψ`. The composite needs `f` dominant, which holds for the
proper birational `f` and is recorded as the instance `IsDominant f`. Likewise the instances on
`Z` (integral, normal, noetherian, quasi-compact, of finite type) are consequences of `f` being a
log resolution, recorded so that the notions on `Z` can be stated.

The pull-back `f^*(K_X + Δ)` is an `ℝ`-divisor `fKΔ` with
`Flips.IsRCartierPullback f (K_X + Δ) fKΔ`, the push-forward `f_*` is
`Mori.RationalMap.transformDivisor` along `f`, and `Ex(f)` is `Flips.exceptionalSet`. [BCHM]
also assumes that `(Z, Φ₀ + η F)` is lc; this is part of `φ` being a log terminal model of
`K_Z + Φ₀ + η F` (`BCHM.RationalMap.IsLogTerminalModel.isLogCanonical`), so it is not a separate
hypothesis. The normality of `U` is not used.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.6.11
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.RationalMap.IsLogTerminalModel

open MMP.Mori MMP.Flips

section Aux

/-- A variety over `ℂ` is separated over the terminal scheme. -/
private theorem isSeparated_terminal_of_isVariety {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}
    (h : Mori.IsVariety ℂ s) : IsSeparated (Z ↘ ⊤_ Scheme) := by
  have := h
  rw [show (Z ↘ ⊤_ Scheme) = s ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
    Limits.terminal.hom_ext _ _]
  infer_instance

/-- A normal variety over `ℂ` is separated over the terminal scheme. -/
private theorem isSeparated_terminal {Z : Scheme.{0}} {s : Z ⟶ Spec (.of ℂ)}
    (h : IsNormalVariety ℂ s) : IsSeparated (Z ↘ ⊤_ Scheme) :=
  isSeparated_terminal_of_isVariety h.1

/-- A prime divisor is `φ`-exceptional iff the image of its generic point has coheight at least
two. -/
private theorem isExceptional_iff_coheight_aux {X Y : Scheme.{0}} [IrreducibleSpace X]
    [IsReduced X] [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : X.RationalMap Y} (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X) (hP : P.genericPoint ∈ g'.domain) :
    Mori.RationalMap.IsExceptional φ P ↔ 2 ≤ Order.coheight (g'.hom ⟨P.genericPoint, hP⟩) := by
  have hdef : Mori.RationalMap.DefinedAt φ P.genericPoint :=
    Scheme.RationalMap.mem_domain.mpr ⟨g', hP, hg'⟩
  rw [Mori.RationalMap.isExceptional_iff]
  have hc := MMP.Flips.coe_transform_eq_closure_singleton g' hg' P hP
  constructor
  · intro H
    exact (MMP.Flips.le_closedsCodimension_iff_le_coheight.mp (H hdef)) _
      (by rw [hc]; exact subset_closure rfl)
  · intro H _
    refine MMP.Flips.le_closedsCodimension_iff_le_coheight.mpr fun x hx => ?_
    rw [hc] at hx
    exact H.trans (Order.coheight_anti (specializes_iff_mem_closure.mpr hx))

/-- A prime divisor of `V` over a prime divisor `P` of `X` for a composite `r ≫ f` of proper
birational morphisms of normal varieties lies over a prime divisor of the intermediate `Z`. -/
private theorem exists_strictTransform_comp {X Z V : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} [IsProper f] (hZ : IsNormalVariety ℂ (f ≫ sX))
    (hf : IsBirationalMorphism f) {r : V ⟶ Z} [IsProper r]
    (hV : IsNormalVariety ℂ (r ≫ f ≫ sX)) (hr : IsBirationalMorphism r)
    {G : Mori.PrimeDivisor V} {P : Mori.PrimeDivisor X}
    (hG : Mori.RationalMap.transformPrimeDivisor (X := V) (r ≫ f).toRationalMap G = some P) :
    ∃ GZ : Mori.PrimeDivisor Z,
      Mori.RationalMap.transformPrimeDivisor (X := V) r.toRationalMap G = some GZ ∧
      Mori.RationalMap.transformPrimeDivisor (X := Z) f.toRationalMap GZ = some P := by
  have : IsIntegral X := hX.1.toIsIntegral
  have : IsIntegral Z := hZ.1.toIsIntegral
  have : IsIntegral V := hV.1.toIsIntegral
  have : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal hX
  have : IsSeparated (Z ↘ ⊤_ Scheme) := isSeparated_terminal hZ
  obtain ⟨GZ, hGZ, -⟩ := existsUnique_transformPrimeDivisor_eq_some hX hZ.1 hf P
  obtain ⟨G', hG', -⟩ := existsUnique_transformPrimeDivisor_eq_some hZ hV.1 hr GZ
  have hrG' := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff r G' GZ).1 hG'
  have hfGZ := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f GZ P).1 hGZ
  have hV' : IsNormalVariety ℂ ((r ≫ f) ≫ sX) := by rw [Category.assoc]; exact hV
  have hrf : IsBirationalMorphism (r ≫ f) := isBirationalMorphism_comp hr hf
  obtain ⟨G0, -, huniq⟩ := existsUnique_transformPrimeDivisor_eq_some hX hV'.1 hrf P
  have h1 : Mori.RationalMap.transformPrimeDivisor (X := V) (r ≫ f).toRationalMap G' = some P :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff (r ≫ f) G' P).2
      (by rw [Scheme.Hom.comp_apply, hrG', hfGZ])
  have hGG' : G = G' := (huniq G hG).trans (huniq G' h1).symm
  subst hGG'
  exact ⟨GZ, hG', hGZ⟩

/-- **The negativity lemma, in the form used on a common resolution.** Let `g : V ⟶ X` be a proper
birational morphism of normal varieties, `s : V ⟶ W` a proper morphism over a base `U`, `D` an
`ℝ`-Cartier divisor on `X` and `M` an `ℝ`-Cartier divisor on `W` nef over `U`. If `gD = g^*D` and
`qD = s^*M` have `gD - qD` with nonnegative coefficients along the prime divisors not exceptional
over `X`, then `gD - qD` is effective. -/
private theorem isEffective_sub_of_isRelativelyNef {X V W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sW : W ⟶ Spec (.of ℂ)} [IsLocallyNoetherian W] [IsNormal W]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian V] [IsNormal V]
    [IsSeparated sW] [LocallyOfFiniteType sW] [QuasiCompact sW]
    (hX : IsNormalVariety ℂ sX) {g : V ⟶ X} [IsProper g] (hV : IsNormalVariety ℂ (g ≫ sX))
    (hgb : IsBirationalMorphism g) {s : V ⟶ W} [IsProper s] (hs : s ≫ sW = g ≫ sX)
    {πX : X ⟶ U} {πW : W ⟶ U} (hcomm : g ≫ πX = s ≫ πW)
    {D : RDivisor X} (hD : IsCartierCombination D) {gD : RDivisor V}
    (hgD : IsRCartierPullback g D gD) {M : RDivisor W} (hM : IsRelativelyNef ℂ sW πW M)
    {qD : RDivisor V} (hqD : IsRCartierPullback s M qD)
    (hBG : ∀ G : Mori.PrimeDivisor V, ¬ IsExceptionalPrimeDivisor sX g G →
      0 ≤ (gD - qD).coeff G) :
    (gD - qD).IsEffective := by
  have : IsIntegral V := hV.1.toIsIntegral
  have : LocallyOfFiniteType (g ≫ sX) := hV.1.toLocallyOfFiniteType
  have : QuasiCompact (g ≫ sX) := hV.1.toQuasiCompact
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (g ≫ sX)
  have : QuasiCompact (s ≫ sW) := by rw [hs]; infer_instance
  have hV' : IsNormalVariety ℂ (s ≫ sW) := by rw [hs]; exact hV
  have hMnef : IsRelativelyNef ℂ (s ≫ sW) g qD :=
    MMP.Fourfold.isRelativelyNef_of_isRCartierPullback πX πW g s hcomm hM hqD
  have hqcc := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hqD).2
  have hgcc := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hgD).2
  have hBcc := Helpers_lem_bqp_exceptional_contracted.isCartierCombination_sub' hgcc hqcc
  refine isEffective_of_isNumericallyEquivalentOver_pullback ℂ sX (s ≫ sW) hX hV' g hs.symm hgb
    hD hgD hqcc hMnef hBcc hBG ?_
  rw [show qD + (gD - qD) = gD by abel]
  exact ⟨hgcc, hgcc, fun C _ _ r₁ L₁ x₁ _ r₂ L₂ x₂ e₁ e₂ =>
    (IsRIntersectionNumber.eq_and_linear ℂ (s ≫ sW) C).1 gD r₁ L₁ r₂ L₂ x₁ x₂ e₁ e₂⟩

/-- Pulling back `f^*D + Ex` along `r` gives `(r ≫ f)^*D + e'` with `e'` the pullback of `Ex`,
effective when `Ex` is. -/
private theorem exists_isRCartierPullback_comp_add {X Z V : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {f : Z ⟶ X} [IsProper f] (hfb : IsBirationalMorphism f)
    {r : V ⟶ Z} [IsProper r] (hrb : IsBirationalMorphism r)
    {D : RDivisor X} {fD Ex DZ : RDivisor Z} {pD : RDivisor V}
    (hfD : IsRCartierPullback f D fD) (hEx : 0 ≤ Ex) (hDZ : DZ = fD + Ex)
    (hpD : IsRCartierPullback r DZ pD) :
    ∃ gD e' : RDivisor V, IsRCartierPullback (r ≫ f) D gD ∧ IsRCartierPullback r Ex e' ∧
      0 ≤ e' ∧ pD = gD + e' := by
  classical
  have : IsDominant r := hrb.isDominant
  have : IsDominant f := hfb.isDominant
  have : IsDominant (r ≫ f) := (isBirationalMorphism_comp hrb hfb).isDominant
  have hfDcc := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hfD).2
  have hDZcc := (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback'
    hpD).1
  have hExcc : IsCartierCombination Ex := by
    have : Ex = DZ - fD := by rw [hDZ]; abel
    rw [this]
    exact Helpers_lem_bqp_exceptional_contracted.isCartierCombination_sub' hDZcc hfDcc
  obtain ⟨gD, hgD', -⟩ := existsUnique_isRCartierPullback r hfDcc
  obtain ⟨e', he', -⟩ := existsUnique_isRCartierPullback r hExcc
  refine ⟨gD, e', (IsRCartierPullback.comp_iff hfD).2 hgD', he',
    (MMP.Fourfold.isEffective_of_isRCartierPullback r he'.isRCartier hEx).2 e' he', ?_⟩
  have h1 := IsRCartierPullback.smul_add_smul hgD' he' 1 1
  simp only [one_smul] at h1
  rw [hDZ] at hpD
  exact IsRCartierPullback.eq r hpD h1

/-- Outside the exceptional divisors, `gD - qD` has nonnegative coefficients when `pD - qD` is
effective and `pD = gD + e'` with `e'` the pullback of a divisor `Ex` vanishing on the
non-exceptional components. -/
private theorem coeff_sub_nonneg_of_not_isExceptional {X Z V : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [IsLocallyNoetherian X] [IsNormal X] (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} [IsProper f]
    (hZ : IsNormalVariety ℂ (f ≫ sX)) (hfb : IsBirationalMorphism f) {r : V ⟶ Z} [IsProper r]
    (hV : IsNormalVariety ℂ (r ≫ f ≫ sX)) (hrb : IsBirationalMorphism r)
    {Ex : RDivisor Z} {pD qD gD e' : RDivisor V}
    (hdiff : ∀ G : Mori.PrimeDivisor V,
      (pD - qD).coeff G = (gD - qD).coeff G + e'.coeff G)
    (hcoeffe : ∀ (G : Mori.PrimeDivisor V) (Gz : Mori.PrimeDivisor Z),
      Mori.RationalMap.transformPrimeDivisor (X := V) r.toRationalMap G = some Gz →
        e'.coeff G = Ex.coeff Gz)
    (hGzP : ∀ (Gz : Mori.PrimeDivisor Z) (P : Mori.PrimeDivisor X),
      Mori.RationalMap.transformPrimeDivisor (X := Z) f.toRationalMap Gz = some P →
        Ex.coeff Gz = 0)
    (hE0 : 0 ≤ pD - qD) :
    ∀ G : Mori.PrimeDivisor V, ¬ IsExceptionalPrimeDivisor sX (r ≫ f) G →
      0 ≤ (gD - qD).coeff G := by
  intro G hG
  have : IsIntegral X := hX.1.toIsIntegral
  have : IsIntegral Z := hZ.1.toIsIntegral
  have : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal hX
  have : IsDominant r := hrb.isDominant
  have : IsDominant f := hfb.isDominant
  have : IsDominant (r ≫ f) := (isBirationalMorphism_comp hrb hfb).isDominant
  have hV' : IsNormalVariety ℂ ((r ≫ f) ≫ sX) := by rw [Category.assoc]; exact hV
  obtain ⟨P, hGP, -, -⟩ :=
    Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
      hX (r ≫ f) hV' (isBirationalMorphism_comp hrb hfb) G hG
  have hsome := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff (r ≫ f) G P).2 hGP
  obtain ⟨Gz, hrG, hfGz⟩ := exists_strictTransform_comp hX hZ hfb hV hrb hsome
  have h1 := hdiff G
  rw [hcoeffe G Gz hrG, hGzP Gz P hfGz] at h1
  have h2 : 0 ≤ (pD - qD).coeff G := hE0 G
  linarith

/-- The coefficient comparison of `gD - qD` and `pD - qD` in `resolution_step`. -/
private theorem resolution_step_coeff {X Z V W : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sW : W ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsLocallyNoetherian W] [IsNormal W]
    {f : Z ⟶ X} [IsProper f] (hZ : IsNormalVariety ℂ (f ≫ sX))
    {r : V ⟶ Z} [IsProper r] (hV : IsNormalVariety ℂ (r ≫ f ≫ sX))
    (hrb : IsBirationalMorphism r) {s : V ⟶ W} {Ex : RDivisor Z} {pD qD gD e' : RDivisor V}
    (hEx : 0 ≤ Ex)
    (hExiff : ∀ G : Mori.PrimeDivisor Z, Ex.coeff G ≠ 0 ↔ IsExceptionalPrimeDivisor sX f G)
    (he'0 : 0 ≤ e') (hN : 0 ≤ gD - qD)
    (hdiff : ∀ G : Mori.PrimeDivisor V,
      (pD - qD).coeff G = (gD - qD).coeff G + e'.coeff G)
    (hcoeffe : ∀ (G : Mori.PrimeDivisor V) (Gz : Mori.PrimeDivisor Z),
      Mori.RationalMap.transformPrimeDivisor (X := V) r.toRationalMap G = some Gz →
        e'.coeff G = Ex.coeff Gz)
    (hGzP : ∀ (Gz : Mori.PrimeDivisor Z) (P : Mori.PrimeDivisor X),
      Mori.RationalMap.transformPrimeDivisor (X := Z) f.toRationalMap Gz = some P →
        Ex.coeff Gz = 0)
    (hEexc : ∀ G : Mori.PrimeDivisor V, (pD - qD).coeff G ≠ 0 →
      IsExceptionalPrimeDivisor sW s G) :
    (∀ G : Mori.PrimeDivisor V, (gD - qD).coeff G ≠ 0 → IsExceptionalPrimeDivisor sW s G) ∧
      (∀ (G : Mori.PrimeDivisor V) (Gz : Mori.PrimeDivisor Z) (P : Mori.PrimeDivisor X),
        Mori.RationalMap.transformPrimeDivisor (X := V) r.toRationalMap G = some Gz →
        Mori.RationalMap.transformPrimeDivisor (X := Z) f.toRationalMap Gz = some P →
        (gD - qD).coeff G = (pD - qD).coeff G) ∧
      (∀ Gz : Mori.PrimeDivisor Z, IsExceptionalPrimeDivisor sX f Gz →
        ∃ G : Mori.PrimeDivisor V,
          Mori.RationalMap.transformPrimeDivisor (X := V) r.toRationalMap G = some Gz ∧
          IsExceptionalPrimeDivisor sW s G) := by
  have : IsDominant r := hrb.isDominant
  have : IsSeparated (Z ↘ ⊤_ Scheme) := isSeparated_terminal hZ
  refine ⟨?_, ?_, ?_⟩
  · intro G hG
    refine hEexc G ?_
    rw [hdiff G]
    have h3 : 0 ≤ (gD - qD).coeff G := hN G
    have h4 : 0 ≤ e'.coeff G := by
      have h := he'0 G
      simp only [Finsupp.coe_zero, Pi.zero_apply] at h
      exact h
    have h5 : 0 < (gD - qD).coeff G := lt_of_le_of_ne h3 (Ne.symm hG)
    intro h0
    linarith
  · intro G Gz P hrG hfGz
    have h1 := hdiff G
    rw [hcoeffe G Gz hrG, hGzP Gz P hfGz] at h1
    linarith
  · intro Gz hGz
    obtain ⟨G, hG, -⟩ := existsUnique_transformPrimeDivisor_eq_some hZ hV.1 hrb Gz
    refine ⟨G, hG, hEexc G ?_⟩
    have h1 := hdiff G
    rw [hcoeffe G Gz hG] at h1
    have h2 : 0 ≤ (gD - qD).coeff G := hN G
    have hpos : 0 < Ex.coeff Gz :=
      lt_of_le_of_ne (hEx Gz) (Ne.symm ((hExiff Gz).2 hGz))
    intro h0
    linarith

/-- **The comparison on a common resolution.** Let `f : Z ⟶ X` be a proper birational morphism of
normal varieties, `fD = f^*D` and `DZ = fD + Ex` with `Ex ≥ 0` supported exactly on the prime
divisors exceptional over `X`. Let `(V, r, s)` be a resolution of `φ : Z ⤏ W`, `pD = r^*DZ` and
`qD = s^*M` with `pD - qD ≥ 0` supported on `s`-exceptional prime divisors, and `M` nef over a base
`U` below `W` and `X`. Then `gD = (r ≫ f)^*D` satisfies `gD - qD ≥ 0`, with support among the
`s`-exceptional prime divisors, and agrees with `pD - qD` at every prime divisor lying over a prime
divisor of `X`; moreover every `f`-exceptional prime divisor has a strict transform on `V` which is
`s`-exceptional. -/
private theorem resolution_step {X Z V W U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sW : W ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsLocallyNoetherian W] [IsNormal W]
    [IsSeparated sW] [LocallyOfFiniteType sW] [QuasiCompact sW]
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} [IsProper f] (hZ : IsNormalVariety ℂ (f ≫ sX))
    (hfb : IsBirationalMorphism f) {r : V ⟶ Z} [IsProper r]
    (hV : IsNormalVariety ℂ (r ≫ f ≫ sX)) (hrb : IsBirationalMorphism r)
    {s : V ⟶ W} [IsProper s] (hs : s ≫ sW = r ≫ f ≫ sX)
    {π : X ⟶ U} {πW : W ⟶ U} (hcomm : (r ≫ f) ≫ π = s ≫ πW)
    {D : RDivisor X} (hD : IsCartierCombination D) {fD Ex DZ : RDivisor Z}
    (hfD : IsRCartierPullback f D fD) (hEx : 0 ≤ Ex)
    (hExiff : ∀ G : Mori.PrimeDivisor Z, Ex.coeff G ≠ 0 ↔ IsExceptionalPrimeDivisor sX f G)
    (hDZ : DZ = fD + Ex)
    {M : RDivisor W} (hM : IsRelativelyNef ℂ sW πW M) {pD qD : RDivisor V}
    (hpD : IsRCartierPullback r DZ pD) (hqD : IsRCartierPullback s M qD)
    (hE0 : 0 ≤ pD - qD)
    (hEexc : ∀ G : Mori.PrimeDivisor V, (pD - qD).coeff G ≠ 0 → IsExceptionalPrimeDivisor sW s G) :
    ∃ gD : RDivisor V, IsRCartierPullback (r ≫ f) D gD ∧ 0 ≤ gD - qD ∧
      (∀ G : Mori.PrimeDivisor V, (gD - qD).coeff G ≠ 0 → IsExceptionalPrimeDivisor sW s G) ∧
      (∀ (G : Mori.PrimeDivisor V) (Gz : Mori.PrimeDivisor Z) (P : Mori.PrimeDivisor X),
        Mori.RationalMap.transformPrimeDivisor (X := V) r.toRationalMap G = some Gz →
        Mori.RationalMap.transformPrimeDivisor (X := Z) f.toRationalMap Gz = some P →
        (gD - qD).coeff G = (pD - qD).coeff G) ∧
      (∀ Gz : Mori.PrimeDivisor Z, IsExceptionalPrimeDivisor sX f Gz →
        ∃ G : Mori.PrimeDivisor V,
          Mori.RationalMap.transformPrimeDivisor (X := V) r.toRationalMap G = some Gz ∧
          IsExceptionalPrimeDivisor sW s G) := by
  classical
  have : IsDominant r := hrb.isDominant
  have : IsDominant f := hfb.isDominant
  have : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal hX
  have hrf : IsBirationalMorphism (r ≫ f) := isBirationalMorphism_comp hrb hfb
  have : IsDominant (r ≫ f) := hrf.isDominant
  have hV' : IsNormalVariety ℂ ((r ≫ f) ≫ sX) := by rw [Category.assoc]; exact hV
  obtain ⟨gD, e', hgD, he', he'0, hpe⟩ :=
    exists_isRCartierPullback_comp_add hfb hrb hfD hEx hDZ hpD
  have hdiff : ∀ G : Mori.PrimeDivisor V,
      (pD - qD).coeff G = (gD - qD).coeff G + e'.coeff G := by
    intro G
    rw [hpe]
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply, Finsupp.add_apply]
    ring
  have hcoeffe : ∀ (G : Mori.PrimeDivisor V) (Gz : Mori.PrimeDivisor Z),
      Mori.RationalMap.transformPrimeDivisor (X := V) r.toRationalMap G = some Gz →
        e'.coeff G = Ex.coeff Gz := fun G Gz h =>
    IsRCartierPullback.coeff_of_transformPrimeDivisor_eq_some hZ hV hrb he' h
  have hGzP : ∀ (Gz : Mori.PrimeDivisor Z) (P : Mori.PrimeDivisor X),
      Mori.RationalMap.transformPrimeDivisor (X := Z) f.toRationalMap Gz = some P →
        Ex.coeff Gz = 0 := by
    intro Gz P h
    by_contra hne
    have hexc := (hExiff Gz).1 hne
    have := Helpers_lem_bqp_exceptional_contracted.transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor'
      sX hX f hexc
    rw [h] at this
    exact absurd this (by simp)
  have hN : (gD - qD).IsEffective :=
    isEffective_sub_of_isRelativelyNef hX hV' hrf (by rw [hs]; rfl) hcomm hD hgD hM hqD
      (coeff_sub_nonneg_of_not_isExceptional hX hZ hfb hV hrb hdiff hcoeffe hGzP hE0)
  exact ⟨gD, hgD, fun G => hN G,
    resolution_step_coeff hZ hV hrb hEx hExiff he'0 (fun G => hN G) hdiff hcoeffe hGzP hEexc⟩

/-- If `ψ : X ⤏ W` is defined at the generic point of a prime divisor `P` of `X`, and a prime
divisor `G` of `Z` lies over `P` for a dominant morphism `f : Z ⟶ X`, then `f.comp ψ` is defined at
the generic point of `G`, with representatives taking the same value there. -/
private theorem exists_partialMaps_comp {X Z W : Scheme.{0}} [IsIntegral Z] [IsIntegral X]
    [Nonempty W] {f : Z ⟶ X} [IsDominant f] {ψ : X.RationalMap W}
    {G : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (hGP : f G.genericPoint = P.genericPoint) (hP : Mori.RationalMap.DefinedAt ψ P.genericPoint) :
    ∃ (g' : X.PartialMap W) (g'' : Z.PartialMap W) (hP' : P.genericPoint ∈ g'.domain)
      (hG' : G.genericPoint ∈ g''.domain),
      g'.toRationalMap = ψ ∧ g''.toRationalMap = f.toRationalMap.comp ψ ∧
      g''.hom ⟨G.genericPoint, hG'⟩ = g'.hom ⟨P.genericPoint, hP'⟩ := by
  obtain ⟨g', hP', hg'⟩ := Mori.RationalMap.definedAt_iff.mp hP
  have : IsDominant f.toPartialMap.hom := by
    change IsDominant (Z.topIso.hom ≫ f)
    infer_instance
  have hx : G.genericPoint ∈ f.toPartialMap.domain := trivial
  have hy : f.toPartialMap.hom ⟨G.genericPoint, hx⟩ ∈ g'.domain := by
    have : f.toPartialMap.hom ⟨G.genericPoint, hx⟩ = f G.genericPoint := rfl
    rw [this, hGP]
    exact hP'
  obtain ⟨hd, hh⟩ := Scheme.PartialMap.exists_comp_hom_apply
    f.toPartialMap g' G.genericPoint hx hy
  refine ⟨g', f.toPartialMap.comp g', hP', hd, hg', ?_, ?_⟩
  · rw [← hg']
    exact (Scheme.RationalMap.toRationalMap_comp f.toPartialMap g').symm
  · rw [hh]
    have e : f.toPartialMap.hom ⟨G.genericPoint, hx⟩ = P.genericPoint :=
      (show f.toPartialMap.hom ⟨G.genericPoint, hx⟩ = f G.genericPoint from rfl).trans hGP
    exact congrArg g'.hom (Subtype.ext e)

/-- **The transform of a prime divisor through `f.comp ψ`.** If `f : Z ⟶ X` is dominant, `G` lies
over `P`, and `ψ` is defined at the generic point of `P`, then `P` and `G` have the same transform
under `ψ` and `f.comp ψ`, and `P` is `ψ`-exceptional exactly when `G` is `f.comp ψ`-exceptional. -/
private theorem transformPrimeDivisor_comp_eq {X Z W : Scheme.{0}} [IsIntegral Z] [IsIntegral X]
    [Nonempty W] [IsSeparated (W ↘ ⊤_ Scheme)] {f : Z ⟶ X} [IsDominant f] {ψ : X.RationalMap W}
    {G : Mori.PrimeDivisor Z} {P : Mori.PrimeDivisor X}
    (hGP : f G.genericPoint = P.genericPoint) (hP : Mori.RationalMap.DefinedAt ψ P.genericPoint) :
    Mori.RationalMap.transformPrimeDivisor (X := Z) (f.toRationalMap.comp ψ) G =
      Mori.RationalMap.transformPrimeDivisor ψ P ∧
    (Mori.RationalMap.IsExceptional (f.toRationalMap.comp ψ) G ↔
      Mori.RationalMap.IsExceptional ψ P) := by
  obtain ⟨g', g'', hP', hG', hg', hg'', hval⟩ := exists_partialMaps_comp hGP hP
  refine ⟨?_, ?_⟩
  · rcases h : Mori.RationalMap.transformPrimeDivisor ψ P with _ | E
    · rcases h' : Mori.RationalMap.transformPrimeDivisor (X := Z) (f.toRationalMap.comp ψ) G
        with _ | E'
      · rfl
      · exfalso
        have h1 := genericPoint_eq_of_transformPrimeDivisor_eq_some h' g'' hg'' hG'
        have h2 := transformPrimeDivisor_eq_some_of_genericPoint_eq g' hg' hP'
          (E := E') (by rw [h1, hval])
        rw [h] at h2
        exact absurd h2 (by simp)
    · have h1 := genericPoint_eq_of_transformPrimeDivisor_eq_some h g' hg' hP'
      exact transformPrimeDivisor_eq_some_of_genericPoint_eq g'' hg'' hG' (by rw [hval, h1])
  · have e1 := isExceptional_iff_coheight_aux g' hg' P hP'
    have e2 := isExceptional_iff_coheight_aux g'' hg'' G hG'
    rw [e1, e2, hval]

/-- A common resolution `(V, r, s)` of `f.comp ψ` is a common resolution `(V, r ≫ f, s)` of `ψ`. -/
private theorem isCommonResolution_comp {X Z W V : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sW : W ⟶ Spec (.of ℂ)} [IsIntegral X] [IsIntegral Z] [IsIntegral V] [CompactSpace X]
    [IsLocallyNoetherian X] {f : Z ⟶ X} [IsDominant f] (hfb : IsBirationalMorphism f)
    (hfp : IsGrothendieckProjective f) {r : V ⟶ Z} {s : V ⟶ W} {φ : Z.RationalMap W}
    (hres : IsCommonResolution (f ≫ sX) sW φ r s) {ψ : X.RationalMap W}
    (hψ : f.toRationalMap.comp ψ = φ) : IsCommonResolution sX sW ψ (r ≫ f) s := by
  have : IsDominant r := hres.isBirationalMorphism_fst.isDominant
  have : IsDominant s := hres.isBirationalMorphism_snd.isDominant
  have hrf : IsBirationalMorphism (r ≫ f) :=
    isBirationalMorphism_comp hres.isBirationalMorphism_fst hfb
  refine ⟨by rw [Category.assoc]; exact hres.isNormalVariety,
    MMP.isProjective_comp hres.isGrothendieckProjective_fst hfp, hrf,
    hres.isGrothendieckProjective_snd, hres.isBirationalMorphism_snd,
    by rw [Category.assoc]; exact hres.comp_eq_comp, ?_⟩
  refine hres.isBirationalMorphism_fst.exists_isInverse_compHom_comp hfb hrf ?_
  obtain ⟨h, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  exact ⟨h, hinv, hcomp.trans hψ.symm⟩

/-- The push-forward of a divisor all of whose components are exceptional is zero. -/
private theorem transformDivisor_eq_zero_of_exceptional {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} (hX : IsNormalVariety ℂ sX) [IsReduced Z] {f : Z ⟶ X}
    {D : RDivisor Z} (hD : ∀ G : Mori.PrimeDivisor Z, D.coeff G ≠ 0 →
      IsExceptionalPrimeDivisor sX f G) :
    Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap D = 0 := by
  classical
  conv_lhs => rw [← Finsupp.sum_single D]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun G hG => ?_
  refine Mori.RationalMap.transformDivisor_single_of_eq_none ?_ _
  refine Helpers_lem_bqp_exceptional_contracted.transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor'
    sX hX f (hD G ?_)
  simpa [DivisorWithCoeffs.coeff_apply] using hG

/-- The target of a common resolution is birational to the source. -/
private theorem isBirational_of_isCommonResolution {X W V : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sW : W ⟶ Spec (.of ℂ)} [IsIntegral X] [IsIntegral W]
    [IsIntegral V] {ψ : X.RationalMap W} {p : V ⟶ X} {q : V ⟶ W}
    (hres : IsCommonResolution sX sW ψ p q) : Mori.RationalMap.IsBirational ψ := by
  obtain ⟨h, hinv, hcomp⟩ := hres.exists_isInverse_compHom
  rw [← hcomp]
  exact hinv.isBirational_compHom hres.isBirationalMorphism_snd

/-- A coefficient of `E + η • F` with `E, F ≥ 0`, `η > 0` is nonzero iff a property `p` holds, when
`p` follows from `E.coeff G ≠ 0` and is equivalent to `F.coeff G ≠ 0`. -/
private theorem coeff_add_smul_ne_zero_iff {Z : Scheme.{0}} {E F : RDivisor Z} (hE : 0 ≤ E)
    (hF : 0 ≤ F) {η : ℝ} (hη : 0 < η) {G : Mori.PrimeDivisor Z} {p : Prop}
    (hEp : E.coeff G ≠ 0 → p) (hFp : F.coeff G ≠ 0 ↔ p) : (E + η • F).coeff G ≠ 0 ↔ p := by
  have hc : (E + η • F).coeff G = E.coeff G + η * F.coeff G := by
    simp [DivisorWithCoeffs.coeff_apply]
  rw [hc]
  constructor
  · intro h
    by_cases hEG : E.coeff G = 0
    · exact hFp.1 fun hF0 => h (by simp [hEG, hF0])
    · exact hEp hEG
  · intro h
    have h1 : 0 < F.coeff G := lt_of_le_of_ne (hF G) (Ne.symm (hFp.2 h))
    have h2 : 0 ≤ E.coeff G := hE G
    have := mul_pos hη h1
    intro h0
    linarith

/-- A prime divisor of `Z` which is the strict transform of an `s`-exceptional prime divisor of a
common resolution has transform `none`. -/
private theorem transformPrimeDivisor_eq_none_of_exists_exceptional {Z W V U : Scheme.{0}}
    {sZ : Z ⟶ Spec (.of ℂ)} {sW : W ⟶ Spec (.of ℂ)}
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    (hZ : IsNormalVariety ℂ sZ) (hW : IsNormalVariety ℂ sW) {π : Z ⟶ U} {πW : W ⟶ U}
    {φ : Z.RationalMap W} (hcontr : IsBirationalContractionOver π πW φ) {r : V ⟶ Z} {s : V ⟶ W}
    (hres : IsCommonResolution sZ sW φ r s) {Gz : Mori.PrimeDivisor Z}
    (hstep : ∃ G : Mori.PrimeDivisor V,
      Mori.RationalMap.transformPrimeDivisor (X := V) r.toRationalMap G = some Gz ∧
        IsExceptionalPrimeDivisor sW s G) :
    Mori.RationalMap.transformPrimeDivisor φ Gz = none := by
  obtain ⟨G, hrG, hsG⟩ := hstep
  have hs0 :=
    Helpers_lem_bqp_exceptional_contracted.transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor'
      sW hW s hsG
  have h := Mori.IsCommonResolution.transformDivisor_snd_eq hZ hW hcontr hres
    (Finsupp.single G (1 : ℝ))
  rw [Mori.RationalMap.transformDivisor_single_of_eq_none hs0,
    Mori.RationalMap.transformDivisor_single_of_eq_some hrG] at h
  rcases hφG : Mori.RationalMap.transformPrimeDivisor φ Gz with _ | Q
  · rfl
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_some hφG] at h
    exact absurd h.symm (Finsupp.single_ne_zero.mpr one_ne_zero)

/-- If `ψ : X ⤏ W` has a common resolution `(V, r ≫ f, s)` and `f.comp ψ` has no inverse
exceptional divisors and sends the `f`-exceptional divisors to `none`, then `ψ` is a birational
contraction over `U`. -/
private theorem isBirationalContractionOver_of_comp {X Z W U V : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sW : W ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    [LocallyOfFiniteType sW] [QuasiCompact sW] [IsSeparated sW] [IsIntegral V]
    [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (W ↘ ⊤_ Scheme)]
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} [IsProper f] [IsDominant f]
    (hZ : IsNormalVariety ℂ (f ≫ sX)) (hfb : IsBirationalMorphism f)
    {π : X ⟶ U} {πW : W ⟶ U} [IsProper πW] (hπ : IsGrothendieckProjective π)
    (hπW : IsGrothendieckProjective πW) {ψ : X.RationalMap W}
    (hψover : Flips.RationalMap.IsOver π πW ψ) {r : V ⟶ Z} {s : V ⟶ W}
    (hresψ : IsCommonResolution sX sW ψ (r ≫ f) s)
    (hinv : ∀ Q : Mori.PrimeDivisor W,
      ¬ Flips.RationalMap.IsInverseExceptional (f.toRationalMap.comp ψ) Q)
    (hnone : ∀ Gz : Mori.PrimeDivisor Z, IsExceptionalPrimeDivisor sX f Gz →
      Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp ψ) Gz = none)
    (hdef : ∀ P : Mori.PrimeDivisor X, Mori.RationalMap.DefinedAt ψ P.genericPoint) :
    IsBirationalContractionOver π πW ψ := by
  refine ⟨hπ, hπW, isBirational_of_isCommonResolution hresψ, hψover,
    isMorphismInCodimOne_of_isOver_of_isGrothendieckProjective hX hπW hψover, ?_⟩
  intro Q hQ
  obtain ⟨Gz, hGz⟩ : ∃ Gz, Mori.RationalMap.transformPrimeDivisor
      (f.toRationalMap.comp ψ) Gz = some Q := by
    by_contra hne
    exact hinv Q fun Gz h => hne ⟨Gz, h⟩
  have hne : ¬ IsExceptionalPrimeDivisor sX f Gz := fun h => by
    rw [hnone Gz h] at hGz
    simp at hGz
  obtain ⟨P, hGP, -, -⟩ :=
    Helpers_lem_bqp_exceptional_contracted.exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
      hX f hZ hfb Gz hne
  have := (transformPrimeDivisor_comp_eq hGP (hdef P)).1
  exact hQ P (by rw [← this]; exact hGz)

end Aux

/-- **Log terminal models from a log resolution** ([BCHM], Lemma 3.6.11). Let `π : X ⟶ U` be a
projective morphism of normal quasi-projective varieties over `ℂ`, `(X, Δ)` a klt pair with `Δ ≥ 0`
and canonical divisor `K`, and `f : Z ⟶ X` a projective log resolution of `(X, Δ)`. Let `Φ₀, E ≥ 0`
be `ℝ`-divisors on `Z` without common components such that `K_Z + Φ₀ = f^*(K + Δ) + E`,
`f_* Φ₀ = Δ` and every component of `E` is exceptional over `X`, and `F ≥ 0` an `ℝ`-divisor with
`Supp F = Ex(f)`. If `η > 0` and `φ : Z ⤏ W` is a log terminal model of `K_Z + Φ₀ + η F` over `U`,
then the birational map `ψ : X ⤏ W` with `ψ ∘ f = φ` is a log terminal model of `K + Δ` over `U`.
-/
@[mmp "lem_bcv_high_ii"]
public theorem of_isLogResolution
    {X Z W U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sW : W ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian W] [IsNormal W]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hUq : Mori.IsQuasiProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πW : W ⟶ U} (hπ : IsGrothendieckProjective π) (hπs : π ≫ sU = sX)
    (hπWs : πW ≫ sU = sW)
    {n : ℕ} {K : Divisor X} {Δ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Δ)
    (hΔ : 0 ≤ Δ)
    {f : Z ⟶ X} [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [LocallyOfFiniteType (f ≫ sX)] [IsDominant f]
    (hf : Flips.IsLogResolution sX Δ f) (hfp : IsGrothendieckProjective f)
    {KZ : Divisor Z} {Φ₀ E fKΔ : RDivisor Z} (hΦ₀ : 0 ≤ Φ₀) (hE : 0 ≤ E)
    (hΦ₀E : ∀ G : Mori.PrimeDivisor Z, Φ₀.coeff G = 0 ∨ E.coeff G = 0)
    (hfKΔ : IsRCartierPullback f (Divisor.toRDivisor K + Δ) fKΔ)
    (hKZ : Divisor.toRDivisor KZ + Φ₀ = fKΔ + E)
    (hfΦ₀ : Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap Φ₀ = Δ)
    (hEex : ∀ G : Mori.PrimeDivisor Z, E.coeff G ≠ 0 → IsExceptionalPrimeDivisor sX f G)
    {F : RDivisor Z} (hF : 0 ≤ F) (hFsupp : (F.supp : Set Z) = Flips.exceptionalSet f)
    {η : ℝ} (hη : 0 < η) {φ : Z.RationalMap W}
    (hφ : IsLogTerminalModel (f ≫ sX) sW (f ≫ π) πW n KZ (Φ₀ + η • F) φ)
    {ψ : X.RationalMap W} (hψ : f.toRationalMap.comp ψ = φ) :
    IsLogTerminalModel sX sW π πW n K Δ ψ := by
  classical
  subst hψ
  have hX : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  have hZ : IsNormalVariety ℂ (f ≫ sX) := hφ.isLogCanonical.1.isNormalVariety
  have hW : IsNormalVariety ℂ sW :=
    ⟨((isQuasiProjectiveVariety_iff ℂ sW).1 hφ.isQuasiProjectiveVariety_target).1, inferInstance⟩
  have hUv : Mori.IsVariety ℂ sU := ((isQuasiProjectiveVariety_iff ℂ sU).1 hUq).1
  have : IsIntegral W := hW.1.toIsIntegral
  have : LocallyOfFiniteType sW := hW.1.toLocallyOfFiniteType
  have : QuasiCompact sW := hW.1.toQuasiCompact
  have : IsSeparated sW := hW.1.toIsSeparated
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace sW
  have : QuasiCompact sU := hUv.toQuasiCompact
  have : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  have : U.IsSeparated := ⟨isSeparated_terminal_of_isVariety hUv⟩
  have : IsSeparated (W ↘ ⊤_ Scheme) := isSeparated_terminal hW
  have : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_terminal hX
  have : IsSeparated (Z ↘ ⊤_ Scheme) := isSeparated_terminal hZ
  have : IsProper f := hfp.isProper
  obtain ⟨hfb, -⟩ := hf.2.2.2.2
  have hneg := hφ.isNegative
  have hcontr := hneg.isBirationalContractionOver
  have : IsProper πW := hcontr.isGrothendieckProjective_target.isProper
  have hψover : Flips.RationalMap.IsOver π πW ψ :=
    hcontr.isOver.of_toRationalMap_comp hfb
  have hdef : ∀ P : Mori.PrimeDivisor X, Mori.RationalMap.DefinedAt ψ P.genericPoint := fun P =>
    MMP.Flips.RationalMap.mem_domain_of_coheight_le_one π πW ψ hψover
      P.coheight_genericPoint.le
  obtain ⟨V, r, s, hres, hVloc, hVn, pD, qD, hpD, hqD, hE0, hEexc, hlast⟩ :=
    hneg.exists_commonResolution
  have := hVloc
  have := hVn
  have hV : IsNormalVariety ℂ (r ≫ f ≫ sX) := hres.isNormalVariety
  have : IsIntegral V := hV.1.toIsIntegral
  have : QuasiCompact (r ≫ f ≫ sX) := hV.1.toQuasiCompact
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (r ≫ f ≫ sX)
  have : IsProper r := hres.isGrothendieckProjective_fst.isProper
  have : IsProper s := hres.isGrothendieckProjective_snd.isProper
  have hrb : IsBirationalMorphism r := hres.isBirationalMorphism_fst
  have hcomm : (r ≫ f) ≫ π = s ≫ πW := by
    rw [Category.assoc]
    exact hres.comp_eq_comp_of_isOver hcontr.isOver
  have hFcoeff : ∀ G : Mori.PrimeDivisor Z, F.coeff G ≠ 0 ↔ IsExceptionalPrimeDivisor sX f G :=
    BCHM.coeff_ne_zero_iff_isExceptionalPrimeDivisor_of_supp_eq hX hZ hfb hFsupp
  have hEx : 0 ≤ E + η • F := add_nonneg hE (smul_nonneg hη.le hF)
  have hExiff : ∀ G : Mori.PrimeDivisor Z,
      (E + η • F).coeff G ≠ 0 ↔ IsExceptionalPrimeDivisor sX f G := fun G =>
    coeff_add_smul_ne_zero_iff hE hF hη (hEex G) (hFcoeff G)
  have hDZ : Divisor.toRDivisor KZ + (Φ₀ + η • F) = fKΔ + (E + η • F) := by
    rw [← add_assoc, hKZ, add_assoc]
  have hM : IsRelativelyNef ℂ sW πW (Mori.RationalMap.transformDivisor
      (f.toRationalMap.comp ψ) (Divisor.toRDivisor KZ + (Φ₀ + η • F))) := hφ.isRelativelyNef
  obtain ⟨gD, hgD, hgD0, hgDexc, hgDeq, hstep1⟩ :=
    resolution_step (sW := sW) (π := π) (πW := πW) hX hZ hfb hV hrb hres.comp_eq_comp hcomm
      hklt.2.2.1 hfKΔ hEx hExiff hDZ hM hpD hqD hE0 hEexc
  have hstep1' : ∀ Gz : Mori.PrimeDivisor Z, IsExceptionalPrimeDivisor sX f Gz →
      Mori.RationalMap.transformPrimeDivisor (f.toRationalMap.comp ψ) Gz = none := fun Gz hGz =>
    transformPrimeDivisor_eq_none_of_exists_exceptional hZ hW hcontr hres (hstep1 Gz hGz)
  have hresψ := isCommonResolution_comp hfb hfp hres rfl
  have hψcontr : IsBirationalContractionOver π πW ψ :=
    isBirationalContractionOver_of_comp hX hZ hfb hπ hcontr.isGrothendieckProjective_target
      hψover hresψ hcontr.not_isInverseExceptional hstep1' hdef
  have hfcontr : IsBirationalContractionOver (f ≫ π) π f.toRationalMap :=
    isBirationalContractionOver_comp_toRationalMap hZ.1 hX rfl hfp hfb hπ
  have hcomp : ∀ B : RDivisor Z, Mori.RationalMap.transformDivisor (X := Z)
      (f.toRationalMap.comp ψ) B = Mori.RationalMap.transformDivisor (X := X) ψ
        (Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap B) := fun B =>
    IsBirationalContractionOver.transformDivisor_comp hZ hX hW hfcontr hψcontr B
  have hfpush : Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap fKΔ =
      Divisor.toRDivisor K + Δ := transformDivisor_of_isRCartierPullback hX hZ hfb hfKΔ
  have hfEx : Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap (E + η • F) = 0 :=
    transformDivisor_eq_zero_of_exceptional hX fun G hG => (hExiff G).1 hG
  have hfF : Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap F = 0 :=
    transformDivisor_eq_zero_of_exceptional hX fun G hG => (hFcoeff G).1 hG
  have hψK : Mori.RationalMap.transformDivisor (X := X) ψ (Divisor.toRDivisor K + Δ) =
      Mori.RationalMap.transformDivisor (f.toRationalMap.comp ψ)
        (Divisor.toRDivisor KZ + (Φ₀ + η • F)) := by
    rw [hcomp, hDZ, map_add (Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap), hfpush,
      hfEx, add_zero]
  have hψΔ : Mori.RationalMap.transformDivisor (X := X) ψ Δ =
      Mori.RationalMap.transformDivisor (f.toRationalMap.comp ψ) (Φ₀ + η • F) := by
    have hsm : Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap (η • F) =
        η • Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap F :=
      (Mori.RationalMap.transformDivisorₗ ℝ f.toRationalMap).map_smul η F
    rw [hcomp, map_add (Mori.RationalMap.transformDivisor (X := Z) f.toRationalMap), hfΦ₀, hsm,
      hfF, smul_zero, add_zero]
  refine ⟨(isLogCanonical_iff_logDiscrepancy sX n K Δ).2
      ⟨hklt.1, hklt.2.1, hklt.2.2.1, fun F hF b hb => (hklt.2.2.2 F hF b hb).le⟩,
    hφ.isQuasiProjectiveVariety_target, hφ.isQFactorial_target, ?_, ?_, ?_⟩
  · refine ⟨hψcontr, V, r ≫ f, s, hresψ, hVloc, hVn, gD, qD, hgD, ?_, hgD0, hgDexc, ?_⟩
    · rw [hψK]
      exact hqD
    · intro G P hGP hexc
      obtain ⟨Gz, hrG, hfGz⟩ := exists_strictTransform_comp hX hZ hfb hV hrb hGP
      have hGzP := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f Gz P).1 hfGz
      have hq := transformPrimeDivisor_comp_eq hGzP (hdef P)
      rw [hgDeq G Gz P hrG hfGz]
      exact hlast G Gz hrG (hq.2.2 hexc)
  · rw [hψΔ]
    exact hφ.isDivisoriallyLogTerminal
  · rw [hψK]
    exact hφ.isRelativelyNef

end MMP.BCHM.RationalMap.IsLogTerminalModel
