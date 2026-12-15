module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverGenericPoint
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Attained
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.WitnessShrink
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Positivity.RestrictOpenBase
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear

/-!
# Shifting the boundary by a pull-back shifts the discriminant

Let `f : X ⟶ Y` be a proper surjective morphism of normal varieties over a field `k` of
characteristic zero, `K_X = div_X(Ω)` for a nonzero rational top form `Ω`, and `B` an
`ℝ`-divisor on `X` such that `(X, B)` is sub-lc over the generic point of `Y`. If `N` is an
`ℝ`-Cartier `ℝ`-divisor on `Y` with pull-back `f^*N`, then the discriminant of
`f : (X, B + f^*N) → Y` is `B_Y + N`, where `B_Y` is the discriminant of `f : (X, B) → Y`.
Coefficientwise: for every prime divisor `P` of `Y`, if `λ_P` is the threshold of `(X, B)` over
`P`, then the threshold of `(X, B + f^*N)` over `P` is `λ_P - coeff_P(N)`.

## Main results

* `Flips.IsSubLcOverGenericPoint.discriminant_add_of_isRCartierPullback`: the discriminant of
  `f : (X, B + f^*N) → Y` is `B_Y + N`.

## Implementation notes

* The pull-back `f^*N` is any `ℝ`-divisor `N'` on `X` with `Flips.IsRCartierPullback f N N'`; it
  is unique since `f` is dominant. Such an `N'` exists only when `N` is a real combination of
  Cartier divisors, so the hypothesis that `N` is `ℝ`-Cartier is contained in it.
* The discriminant is a function on the prime divisors of `Y`, and `N` is added to it through its
  coefficient function `⇑N`, so the sum is coefficientwise.
* [FujinoMori2000] works over `ℂ`; here `k` is any field of characteristic zero. The normality of
  `X` and the `ℝ`-Cartier condition on `K_X + B` are part of `Flips.IsSubLcOverGenericPoint`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.Flips.IsSubLcOverGenericPoint

open MMP.Mori

/-- The restriction of an `ℝ`-divisor to an open missing its support is zero. -/
private theorem restrictOpen_eq_zero_of_le_compl {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] (M : RDivisor Y) {V : Y.Opens} (hV : V ≤ M.supp.compl) :
    DivisorWithCoeffs.restrictOpen V M = 0 := by
  ext E
  change (DivisorWithCoeffs.restrictOpen V M).coeff E = 0
  rw [DivisorWithCoeffs.coeff_restrictOpen]
  by_contra hne
  have hmem := DivisorWithCoeffs.support_subset_supp hne
    (MMP.Flips.primeDivisor_genericPoint_mem_support (OpenWeilRestriction.primeDivisorMap V.ι E))
  exact hV E.genericPoint.2 (by
    convert hmem using 1; exact (OpenWeilRestriction.genericPoint_primeDivisorMap V.ι E).symm)

open Classical in
/-- The coefficients of a multiple of the restriction of a prime divisor to an open. -/
private theorem coeff_smul_toRDivisor_restrictOpen_single {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] (c : ℝ) (P : Mori.PrimeDivisor Y) (V : Y.Opens)
    (Q : Mori.PrimeDivisor V.toScheme) :
    (c • Divisor.toRDivisor
        (DivisorWithCoeffs.restrictOpen V (Finsupp.single P 1 : Divisor Y))).coeff Q =
      if OpenWeilRestriction.primeDivisorMap V.ι Q = P then c else 0 := by
  classical
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply,
    Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_apply,
    Finsupp.single_apply]
  by_cases h : OpenWeilRestriction.primeDivisorMap V.ι Q = P
  · rw [if_pos h, if_pos h.symm]; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

/-- Near the generic point of a prime divisor `P`, an `ℝ`-divisor `N` is `coeff_P(N) P`. -/
private theorem exists_open_restrictOpen_eq_smul {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] (N : RDivisor Y) (P : Mori.PrimeDivisor Y) :
    ∃ W : Y.Opens, P.genericPoint ∈ W ∧ ∀ V ≤ W,
      DivisorWithCoeffs.restrictOpen V N = N.coeff P •
        Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen V (Finsupp.single P 1 : Divisor Y)) := by
  classical
  set M : RDivisor Y := N - Finsupp.single P (N.coeff P) with hM
  have hMP : M.coeff P = 0 := by
    simp [hM, DivisorWithCoeffs.coeff_apply]
  refine ⟨M.supp.compl, ?_, fun V hV => ?_⟩
  · intro hmem
    obtain ⟨E, hE, hPE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    have := MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support E P hPE
    subst this
    exact hE hMP
  · have h0 := restrictOpen_eq_zero_of_le_compl M hV
    ext Q
    have h1 := congrArg (fun G : RDivisor V.toScheme => G.coeff Q) h0
    simp only [DivisorWithCoeffs.coeff_restrictOpen] at h1
    change (DivisorWithCoeffs.restrictOpen V N).coeff Q =
      (N.coeff P • Divisor.toRDivisor
        (DivisorWithCoeffs.restrictOpen V (Finsupp.single P 1 : Divisor Y))).coeff Q
    rw [DivisorWithCoeffs.coeff_restrictOpen, coeff_smul_toRDivisor_restrictOpen_single]
    by_cases hQ : OpenWeilRestriction.primeDivisorMap V.ι Q = P
    · rw [if_pos hQ, hQ]
    · rw [if_neg hQ]
      have h2 : M.coeff (OpenWeilRestriction.primeDivisorMap V.ι Q) = 0 := h1
      simp only [hM, DivisorWithCoeffs.coeff_apply, Finsupp.coe_sub, Pi.sub_apply,
        Finsupp.single_apply, if_neg (Ne.symm hQ)] at h2
      simpa [DivisorWithCoeffs.coeff_apply] using h2

/-- The pull-back of an `ℝ`-Cartier divisor along `p` restricts to the pull-back along the
restriction of `p` over an open subset. -/
private theorem isRCartierPullback_morphismRestrict' {W X : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace W] [CompactSpace X] {p : W ⟶ X} [IsDominant p] (S : X.Opens) [Nonempty S]
    [CompactSpace S] [Nonempty (p ⁻¹ᵁ S)] [CompactSpace (p ⁻¹ᵁ S)] {D : RDivisor X}
    {G : RDivisor W} (hG : IsRCartierPullback p D G) :
    IsRCartierPullback (p ∣_ S) (DivisorWithCoeffs.restrictOpen S D)
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G) := by
  haveI : IsDominant S.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty S
  haveI : IsDominant (p ⁻¹ᵁ S).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (p ⁻¹ᵁ S)
  haveI : IsDominant (p ∣_ S) := IsDominant.morphismRestrict p S
  obtain ⟨hDcc, hGcc⟩ :=
    Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hG
  have hres := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen S hDcc
  have hresW :=
    Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen (p ⁻¹ᵁ S) hGcc
  obtain ⟨Gp, hGp, -⟩ := existsUnique_isRCartierPullback (p ∣_ S)
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hres).2
  have h1 : IsRCartierPullback ((p ∣_ S) ≫ S.ι) D Gp :=
    (IsRCartierPullback.comp_iff hres).mpr hGp
  have h2 : IsRCartierPullback ((p ⁻¹ᵁ S).ι ≫ p) D
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G) :=
    (IsRCartierPullback.comp_iff hG).mpr hresW
  rw [morphismRestrict_ι] at h1
  rwa [IsRCartierPullback.eq _ h1 h2] at hGp

/-- Uniqueness of the pull-back over an open of the base. -/
private theorem restrict_pullback_eq {W X : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace W] [CompactSpace X] {p : W ⟶ X} [IsDominant p] {D : RDivisor X}
    {G : RDivisor W} (hG : IsRCartierPullback p D G) (S : X.Opens) [Nonempty S]
    [Nonempty (p ⁻¹ᵁ S)] {D₀ : RDivisor S.toScheme} {G₀ : RDivisor (p ⁻¹ᵁ S).toScheme}
    (hD : DivisorWithCoeffs.restrictOpen S D = D₀) (h₀ : IsRCartierPullback (p ∣_ S) D₀ G₀) :
    DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G = G₀ := by
  haveI : AlgebraicGeometry.IsNoetherian W := {}
  haveI : AlgebraicGeometry.IsNoetherian X := {}
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : CompactSpace (p ⁻¹ᵁ S) := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : IsDominant (p ∣_ S) := IsDominant.morphismRestrict p S
  have h1 := isRCartierPullback_morphismRestrict' S hG
  rw [hD] at h1
  exact IsRCartierPullback.eq _ h1 h₀

/-- If `N|_U = c • P|_U` with `P|_U` Cartier, then the pull-back of `N` restricted over `U` is
`c` times the pull-back of `P|_U`. -/
private theorem restrict_pullback_eq_smul {W X : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace W] [CompactSpace X] {p : W ⟶ X} [IsDominant p] {D : RDivisor X}
    {G : RDivisor W} (hG : IsRCartierPullback p D G) (S : X.Opens) [Nonempty S]
    [Nonempty (p ⁻¹ᵁ S)] (c : ℝ) (P : Mori.PrimeDivisor X)
    (hD : DivisorWithCoeffs.restrictOpen S D = c •
      Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen S (Finsupp.single P 1 : Divisor X)))
    (hC : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen S (Finsupp.single P 1 : Divisor X)))
    (hB : ∀ Z : irreducibleComponents (p ⁻¹ᵁ S), (p ∣_ S) (componentGenericPoint (p ⁻¹ᵁ S) Z) ∉
      DivisorWithCoeffs.supp (DivisorWithCoeffs.restrictOpen S (Finsupp.single P 1 : Divisor X)))
    (P'' : Divisor (p ⁻¹ᵁ S))
    (hpb : Divisor.IsPullback (p ∣_ S)
      (DivisorWithCoeffs.restrictOpen S (Finsupp.single P 1 : Divisor X)) hB P'') :
    DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G = c • Divisor.toRDivisor P'' := by
  have h2 : IsRCartierPullback (p ∣_ S)
      (c • Divisor.toRDivisor
        (DivisorWithCoeffs.restrictOpen S (Finsupp.single P 1 : Divisor X)))
      (c • Divisor.toRDivisor P'') :=
    ⟨1, fun _ => c, fun _ => _, fun _ => P'', fun _ => hC, by simp,
      fun _ => ⟨hB, hpb⟩, by simp⟩
  exact restrict_pullback_eq hG S hD h2

/-- The sum of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_add' {Z : Scheme.{u}} [IsLocallyNoetherian Z] [IsNormal Z]
    {D D' : RDivisor Z} (h : IsCartierCombination D) (h' : IsCartierCombination D') :
    IsCartierCombination (D + D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add]

/-- Restriction to an open is additive. -/
private theorem restrictOpen_add' {Z : Scheme.{u}} (V : Z.Opens) (D D' : RDivisor Z) :
    DivisorWithCoeffs.restrictOpen V (D + D') =
      DivisorWithCoeffs.restrictOpen V D + DivisorWithCoeffs.restrictOpen V D' := by
  ext P
  simp [DivisorWithCoeffs.coeff_apply]
  rfl

/-- The target of a surjective morphism from a compact space is compact. -/
private theorem compactSpace_of_surjective {X Y : Scheme.{u}} [CompactSpace X] (f : X ⟶ Y)
    [Surjective f] : CompactSpace Y :=
  ⟨by
    have := (isCompact_univ (X := X)).image f.base.hom.continuous
    rwa [Set.image_univ_of_surjective (Surjective.surj (f := f))] at this⟩

/-- The prime divisor of the source of an open immersion is functorial. -/
private theorem pdm_comp' {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C) [IsOpenImmersion g]
    [IsOpenImmersion h] (W : Mori.PrimeDivisor A) :
    OpenWeilRestriction.primeDivisorMap (g ≫ h) W =
      OpenWeilRestriction.primeDivisorMap h (OpenWeilRestriction.primeDivisorMap g W) := by
  refine PrimeDivisor.genericPoint_injective ?_
  rw [OpenWeilRestriction.genericPoint_primeDivisorMap,
    OpenWeilRestriction.genericPoint_primeDivisorMap,
    OpenWeilRestriction.genericPoint_primeDivisorMap]
  rfl

/-- The prime divisor map only depends on the morphism. -/
private theorem pdm_congr' {A B : Scheme.{u}} {g g' : A ⟶ B} [IsOpenImmersion g]
    [IsOpenImmersion g'] (h : g = g') (W : Mori.PrimeDivisor A) :
    OpenWeilRestriction.primeDivisorMap g W = OpenWeilRestriction.primeDivisorMap g' W := by
  subst h
  rfl

/-- Restricting an `ℝ`-divisor to a smaller open is restricting along the inclusion. -/
private theorem restrictOpen_eq_comapDomain {Y : Scheme.{u}} (D : RDivisor Y) {A B : Y.Opens}
    (h : A ≤ B) :
    DivisorWithCoeffs.restrictOpen A D =
      Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (Y.homOfLE h))
        (DivisorWithCoeffs.restrictOpen B D)
        (OpenWeilRestriction.primeDivisorMap_injective (Y.homOfLE h)).injOn := by
  refine Finsupp.ext fun W' => ?_
  change D (OpenWeilRestriction.primeDivisorMap A.ι W') =
    D (OpenWeilRestriction.primeDivisorMap B.ι
      (OpenWeilRestriction.primeDivisorMap (Y.homOfLE h) W'))
  rw [← pdm_comp']
  exact congrArg D (pdm_congr' (by rw [Scheme.homOfLE_ι]) W')

/-- Adding the pull-back of an `ℝ`-divisor of the base preserves sub-log-canonicity over the
generic point. -/
private theorem isSubLcOverGenericPoint_add {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) [Surjective f] {n : ℕ}
    {K : Divisor X} {B : RDivisor X} (hB : IsSubLcOverGenericPoint sX f n K B) {N : RDivisor Y}
    {N' : RDivisor X} (hN' : IsRCartierPullback f N N') :
    IsSubLcOverGenericPoint sX f n K (B + N') := by
  classical
  haveI : IsDominant f := inferInstance
  haveI : CompactSpace Y := compactSpace_of_surjective f
  obtain ⟨hKB, U₁, hne₁, hsub⟩ := hB
  refine ⟨?_, ?_⟩
  · rw [← add_assoc]
    exact isCartierCombination_add' hKB
      (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hN').2
  · set W : Y.Opens := N.supp.compl with hW
    have hηW : genericPoint Y ∈ W := by
      intro hmem
      obtain ⟨E, hE, hηE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, ← specializes_iff_mem_closure]
        at hηE
      have h2 : genericPoint Y ⤳ E.genericPoint :=
        (genericPoint_spec Y).specializes (Set.mem_univ _)
      have h3 : E.genericPoint = genericPoint Y := (hηE.antisymm h2).eq
      have h4 := E.coheight_genericPoint
      rw [h3, Order.coheight_eq_zero.mpr] at h4
      · exact absurd h4 (by decide)
      · intro b hb
        exact Scheme.le_iff_specializes.2 ((genericPoint_spec Y).specializes (Set.mem_univ _))
    obtain x₀ := Classical.choice hne₁
    have hηU₁ : genericPoint Y ∈ U₁ :=
      ((genericPoint_spec Y).specializes (Set.mem_univ (f x₀.1))).mem_open U₁.isOpen x₀.2
    have hηU : genericPoint Y ∈ U₁ ⊓ W := ⟨hηU₁, hηW⟩
    obtain ⟨x, hx⟩ := (Surjective.surj (f := f)) (genericPoint Y)
    haveI hneU : Nonempty (f ⁻¹ᵁ (U₁ ⊓ W)) := ⟨⟨x, by
      show f x ∈ U₁ ⊓ W
      rw [hx]; exact hηU⟩⟩
    haveI : Nonempty (U₁ ⊓ W : Y.Opens) := ⟨⟨_, hηU⟩⟩
    refine ⟨U₁ ⊓ W, hneU, ?_⟩
    have hrest := IsSubLcOver.restrict_of_le (f := f) (inf_le_left : U₁ ⊓ W ≤ U₁) hsub
    have h₀ : IsRCartierPullback (f ∣_ (U₁ ⊓ W)) (0 : RDivisor (U₁ ⊓ W).toScheme) 0 :=
      ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun j => j.elim0, by simp⟩
    have hN0 := restrict_pullback_eq hN' (U₁ ⊓ W)
      (restrictOpen_eq_zero_of_le_compl N (inf_le_right : U₁ ⊓ W ≤ W)) h₀
    rw [restrictOpen_add', hN0, add_zero,
      restrictOpen_eq_comapDomain B (f.preimage_mono (inf_le_left : U₁ ⊓ W ≤ U₁))]
    exact hrest

/-- **Shifting the boundary by a pull-back shifts the discriminant.** Let `f : X ⟶ Y` be a proper
surjective morphism from a normal variety `X` over a field of characteristic zero to an integral,
locally Noetherian, normal scheme `Y`, `Ω ≠ 0` a rational top form on `X` with `K_X = div_X(Ω)`,
and `B` an `ℝ`-divisor on `X` such that `(X, B)` is sub-lc over the generic point of `Y`. If `N'`
is the pull-back `f^*N` of an `ℝ`-divisor `N` on `Y`, then the discriminant of
`f : (X, B + N') → Y` is the discriminant of `f : (X, B) → Y` plus `N`. -/
@[mmp "lem_cbf_discriminant_shift"]
public theorem discriminant_add_of_isRCartierPullback {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) [IsProper f] [Surjective f]
    {n : ℕ} (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (B : RDivisor X)
    (hB : IsSubLcOverGenericPoint sX f n (divisorOfForm Ω) B) {N : RDivisor Y}
    {N' : RDivisor X} (hN' : IsRCartierPullback f N N') :
    discriminant sX f n (divisorOfForm Ω) (B + N') =
      discriminant sX f n (divisorOfForm Ω) B + ⇑N := by
  classical
  haveI : IsDominant f := inferInstance
  haveI : CompactSpace Y := compactSpace_of_surjective f
  have hB' := isSubLcOverGenericPoint_add f hB hN'
  funext P
  have key : ∀ t : ℝ, t ≤ lcThresholdOver sX f n (divisorOfForm Ω) (B + N') P ↔
      t + N.coeff P ≤ lcThresholdOver sX f n (divisorOfForm Ω) B P := by
    intro t
    rw [← mem_lcThresholdSet_iff_le f Ω hΩ (B + N') hB' P t,
      ← mem_lcThresholdSet_iff_le f Ω hΩ B hB P (t + N.coeff P)]
    obtain ⟨W, hηW, hW⟩ := exists_open_restrictOpen_eq_smul N P
    constructor
    · rintro ⟨U, hηU, hne, hC, hBU, P', hpb, hs⟩
      have hηUW : P.genericPoint ∈ U ⊓ W := ⟨hηU, hηW⟩
      obtain ⟨hne', hC', hB'', P'', hpb'', hs''⟩ :=
        IsSubLcOver.exists_isPullback_of_le sX f n (divisorOfForm Ω) (B + N') P t
          (inf_le_left : U ⊓ W ≤ U) hηUW hC hBU P' hpb hs
      haveI := hne'
      haveI : Nonempty (U ⊓ W : Y.Opens) := ⟨⟨_, hηUW⟩⟩
      have hN'' := restrict_pullback_eq_smul hN' (U ⊓ W) (N.coeff P) P
        (hW _ inf_le_right) hC' hB'' P'' hpb''
      refine ⟨U ⊓ W, hηUW, hne', hC', hB'', P'', hpb'', ?_⟩
      rw [restrictOpen_add', hN'', add_assoc, ← add_smul, add_comm (N.coeff P) t] at hs''
      exact hs''
    · rintro ⟨U, hηU, hne, hC, hBU, P', hpb, hs⟩
      have hηUW : P.genericPoint ∈ U ⊓ W := ⟨hηU, hηW⟩
      obtain ⟨hne', hC', hB'', P'', hpb'', hs''⟩ :=
        IsSubLcOver.exists_isPullback_of_le sX f n (divisorOfForm Ω) B P (t + N.coeff P)
          (inf_le_left : U ⊓ W ≤ U) hηUW hC hBU P' hpb hs
      haveI := hne'
      haveI : Nonempty (U ⊓ W : Y.Opens) := ⟨⟨_, hηUW⟩⟩
      have hN'' := restrict_pullback_eq_smul hN' (U ⊓ W) (N.coeff P) P
        (hW _ inf_le_right) hC' hB'' P'' hpb''
      refine ⟨U ⊓ W, hηUW, hne', hC', hB'', P'', hpb'', ?_⟩
      rw [restrictOpen_add', hN'', add_assoc, ← add_smul]
      rwa [add_comm t (N.coeff P)] at hs''
  have hcoeff : N.coeff P = N P := DivisorWithCoeffs.coeff_apply N P
  have hle : lcThresholdOver sX f n (divisorOfForm Ω) (B + N') P =
      lcThresholdOver sX f n (divisorOfForm Ω) B P - N.coeff P := by
    apply le_antisymm
    · have := (key _).mp le_rfl
      linarith
    · have := (key (lcThresholdOver sX f n (divisorOfForm Ω) B P - N.coeff P)).mpr (by linarith)
      exact this
  simp only [discriminant, Pi.add_apply]
  rw [hle, hcoeff]
  ring

end MMP.Flips.IsSubLcOverGenericPoint
