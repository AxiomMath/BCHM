module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Fourfold.AffineBaseRegularGeneration
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Divisor.DominantCartierPullbackSheaf

/-!
# A pulled-back ample divisor minus a small anti-ample divisor is ample

Let `π : X ⟶ U` and `f : Y ⟶ X` be projective morphisms of normal varieties with `f` dominant,
`A` a `π`-ample `ℝ`-Cartier divisor on `X`, and `F` a `ℚ`-divisor on `Y` such that `eF` is a
Cartier divisor with `-eF` `f`-ample for some integer `e ≥ 1`. Then `f^*A - εF` is
`(f ≫ π)`-ample for some real `ε > 0`.

Writing `A = ∑ a_j A_j` with `a_j > 0` and `π`-ample Cartier divisors `A_j`, there is an integer
`c > 0` with every `c f^*A_j - F` a `(f ≫ π)`-ample `ℚ`-Cartier divisor, and with `ε = ∑ a_j / c`
one has `f^*A - εF = ∑ (a_j / c) (c f^*A_j - F)`.

## Main results

* `IsRCartierPullback.exists_isRelativelyAmple_sub_smul`: `f^*A - εF` is `(f ≫ π)`-ample for
  some `ε > 0`.

## Implementation notes

[BCHM] works over `ℂ`; the statement is made over an algebraically closed field `k` of
characteristic zero. The varieties are schemes with structure morphisms `sU`, `sX`, `sY` to
`Spec k` satisfying `π ≫ sU = sX` and `f ≫ sX = sY`; normality of `U` is not needed and is not
assumed. Projectivity is `IsGrothendieckProjective`. Ampleness of `A` is `IsRelativelyAmple π A`.
The hypothesis on `F` is a natural number `e ≥ 1` and a divisor `D` on `Y` with `D = e • F` as
`ℚ`-divisors and `IsRelativelyAmpleCartier f (-D)` (which includes that `-D`, hence `D`, is
Cartier). The pull-back `f^*A` is an `ℝ`-divisor `G` with `IsRCartierPullback f A G`; it is unique
since `f` is dominant.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori Filter

section Helpers

variable {X Y : Scheme.{0}}

/-- On an integral scheme, the divisorial sheaf of a Cartier divisor is the sheaf of a Cartier
divisor in the sense of local equations. -/
private theorem exists_sheaf_iso_divisorialSheaf [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {D : Divisor X} (hD : D.IsCartier) :
    ∃ C : X.CartierDivisor,
      Nonempty (D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  exact MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf

variable [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- Isomorphisms `𝒪_X(W₁) ≅ 𝒪_X(C₁)` and `𝒪_X(W₂) ≅ 𝒪_X(C₂)` give
`𝒪_X(W₁ + W₂) ≅ 𝒪_X(C₁ + C₂)`. -/
private theorem nonempty_divisorialSheaf_add_iso {W₁ W₂ : Divisor X} (h₁ : W₁.IsCartier)
    (h₂ : W₂.IsCartier) {C₁ C₂ : X.CartierDivisor}
    (e₁ : W₁.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₁)
    (e₂ : W₂.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₂) :
    Nonempty ((W₁ + W₂).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (C₁ + C₂)) :=
  ⟨(h₁.divisorialSheafTensorIso h₂).symm ≪≫ MonoidalCategory.tensorIso e₁ e₂ ≪≫
    MMP.CartierDivisorSheaf.sheafMulIso C₁ C₂⟩

/-- An isomorphism `𝒪_X(W) ≅ 𝒪_X(C)` gives `𝒪_X(nW) ≅ 𝒪_X(nC)` for every `n ≥ 1`. -/
private theorem nonempty_divisorialSheaf_nsmul_iso {W : Divisor X} (hW : W.IsCartier)
    {C : X.CartierDivisor} (e : W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C)
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((n • W).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (n • C)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [one_nsmul, one_nsmul]
    exact ⟨e⟩
  | succ n hn ih =>
    obtain ⟨ie⟩ := ih
    rw [succ_nsmul, succ_nsmul]
    exact nonempty_divisorialSheaf_add_iso (hW.nsmul n) hW ie e

/-- If `𝒪_X(W) ≅ 𝒪_X(E)` and `𝒪_X(E)` is `f`-ample, the Cartier divisor `W` is `f`-ample. -/
private theorem isRelativelyAmpleCartier_of_iso {Z : Scheme.{0}} {f : X ⟶ Z} [QuasiCompact f]
    {D : Divisor X} (hD : D.IsCartier) {E : X.CartierDivisor}
    (e : D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E)
    (h : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E)) :
    IsRelativelyAmpleCartier f D := by
  have := hD.isInvertibleModule_divisorialSheaf
  refine MMP.Flips.isRelativelyAmpleCartier_of_isRelativelyAmple hD fun y => ?_
  obtain ⟨V, hV, hyV, hamp⟩ := h y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso
      e.symm)).mp hamp⟩

/-- If `𝒪_X(D) ≅ 𝒪_X(E)` and `D` is `f`-ample, then `𝒪_X(E)` is `f`-ample. -/
private theorem isRelativelyAmple_sheaf_of_iso {Z : Scheme.{0}} {f : X ⟶ Z} {D : Divisor X}
    (hD : IsRelativelyAmpleCartier f D) {E : X.CartierDivisor}
    (e : D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E) :
    MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E) := by
  have h := IsRelativelyAmpleCartier.isRelativelyAmple hD
  have := hD.1.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, hamp⟩ := h y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso e)).mp
      hamp⟩

end Helpers

/-- If `𝒪_Z(H)` is `f`-ample, `𝒪_Y(A)` is `g`-ample and `𝒪_Z(B) ≅ f^*𝒪_Y(A)`, then `𝒪_Z(H + cB)`
is `(f ≫ g)`-ample for all large integers `c`. -/
private theorem isRelativelyAmple_add_zsmul_of_cartier {Z Y S : Scheme.{0}} [IsNoetherian S]
    {f : Z ⟶ Y} {g : Y ⟶ S} (hf : IsProjective f) (hg : IsProjective g)
    {H : Z.CartierDivisor} (hH : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf H))
    {A : Y.CartierDivisor} (hA : MMP.Mori.IsRelativelyAmple g (MMP.CartierDivisor.sheaf A))
    {B : Z.CartierDivisor}
    (hB : Nonempty (MMP.CartierDivisor.sheaf B ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A))) :
    ∀ᶠ c : ℤ in atTop,
      MMP.Mori.IsRelativelyAmple (f ≫ g) (MMP.CartierDivisor.sheaf (H + c • B)) := by
  have hfqc : QuasiCompact f := by haveI := hf.isProper; infer_instance
  have hgqc : QuasiCompact g := by haveI := hg.isProper; infer_instance
  have hL : Stacks.RelativeAmple.IsRelativelyAmple f (MMP.CartierDivisor.sheaf H) :=
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover f _
      hfqc).mpr hH
  have hM : Stacks.RelativeAmple.IsRelativelyAmple g (MMP.CartierDivisor.sheaf A) :=
    (Stacks.RelativeAmpleLocalOnBase.isRelativelyAmple_iff_exists_affine_isAmple_cover g _
      hgqc).mpr hA
  obtain ⟨n, hn⟩ := Stacks.AmplePullbackDatum.exists_threshold_isRelativelyAmple_comp f g _ _ hL hM
  refine eventually_atTop.mpr ⟨n, fun c hc => ?_⟩
  lift c to ℕ using (Int.natCast_nonneg n).trans hc
  have hc' : n ≤ c := by exact_mod_cast hc
  obtain ⟨eB⟩ := hB
  obtain ⟨eC⟩ := MMP.Fourfold.nonempty_lineBundle_int_smul_iso B (c : ℤ)
  have e : Stacks.AmplePullbackPart1.tensorPullbackPowModule f (MMP.CartierDivisor.sheaf H)
      (MMP.CartierDivisor.sheaf A) c ≅ MMP.CartierDivisor.sheaf (H + (c : ℤ) • B) :=
    Stacks.RelativeVeryAmple.tensorModulesMapIso Z (Iso.refl _)
        (Stacks.RelativeVeryAmple.pullbackTensorPowModuleIso f _ c ≪≫
          Stacks.RelativeVeryAmple.tensorPowModuleIsoOfIso Z _ _ eB.symm c ≪≫ eC.symm) ≪≫
      MMP.CartierDivisorSheaf.sheafMulIso H ((c : ℤ) • B)
  exact MMP.Mori.IsRelativelyAmple.of_stacks _ _
    ((Stacks.RelativeVeryAmple.isRelativelyAmple_congr _ _ _ e).mp (hn c hc'))

/-- Let `S` be Noetherian, `f : Z ⟶ Y` and `g : Y ⟶ S` projective morphisms of normal integral
Noetherian schemes, `H` an `f`-ample Cartier divisor on `Z`, `L` a `g`-ample Cartier divisor on
`Y` and `M` a Cartier divisor on `Z` with `𝒪_Z(M) ≅ f^*𝒪_Y(L)`. Then `H + nM` is
`(f ≫ g)`-ample for all large natural numbers `n`. -/
private theorem eventually_isRelativelyAmpleCartier_add_nsmul_of_iso_pullback
    {Z Y S : Scheme.{0}} [IsNoetherian S]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {f : Z ⟶ Y} {g : Y ⟶ S} (hf : IsProjective f) (hg : IsProjective g)
    {H : Divisor Z} (hH : IsRelativelyAmpleCartier f H)
    {L : Divisor Y} (hL : IsRelativelyAmpleCartier g L)
    {M : Divisor Z} (hM : M.IsCartier)
    (e : M.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj L.divisorialSheaf) :
    ∀ᶠ n : ℕ in atTop, IsRelativelyAmpleCartier (f ≫ g) (H + n • M) := by
  have hfqc : QuasiCompact f := by haveI := hf.isProper; infer_instance
  have hgqc : QuasiCompact g := by haveI := hg.isProper; infer_instance
  have hHc := hH.1
  have hLc := hL.1
  obtain ⟨Hc, ⟨eH⟩⟩ := exists_sheaf_iso_divisorialSheaf hHc
  obtain ⟨Lc, ⟨eL⟩⟩ := exists_sheaf_iso_divisorialSheaf hLc
  obtain ⟨Bc, ⟨eM⟩⟩ := exists_sheaf_iso_divisorialSheaf hM
  have hHamp := isRelativelyAmple_sheaf_of_iso hH eH
  have hLamp := isRelativelyAmple_sheaf_of_iso hL eL
  have eB : MMP.CartierDivisor.sheaf Bc ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf Lc) :=
    eM.symm ≪≫ e ≪≫ (Scheme.Modules.pullback f).mapIso eL
  have ev := isRelativelyAmple_add_zsmul_of_cartier hf hg hHamp hLamp ⟨eB⟩
  have ev' : ∀ᶠ ν : ℕ in atTop,
      MMP.Mori.IsRelativelyAmple (f ≫ g) (MMP.CartierDivisor.sheaf (Hc + (ν : ℤ) • Bc)) :=
    tendsto_natCast_atTop_atTop.eventually ev
  filter_upwards [ev', eventually_ge_atTop 1] with ν hν hν1
  have hνc : (ν • M).IsCartier := hM.nsmul ν
  obtain ⟨ie⟩ := nonempty_divisorialSheaf_add_iso hHc hνc eH
    (nonempty_divisorialSheaf_nsmul_iso hM eM ν hν1).some
  rw [natCast_zsmul] at hν
  haveI : QuasiCompact (f ≫ g) := inferInstance
  exact isRelativelyAmpleCartier_of_iso (hHc.add hνc) ie hν

/-- **A pulled-back ample divisor minus a small anti-ample divisor is ample.** Let `π : X ⟶ U`
and `f : Y ⟶ X` be projective morphisms of normal varieties over an algebraically closed field
`k` of characteristic zero, with `f` dominant, `A` a `π`-ample `ℝ`-Cartier divisor on `X` and `G`
its pull-back `f^*A`, and `F` a `ℚ`-divisor on `Y` such that `D = eF` is a Cartier divisor with
`-D` `f`-ample, for an integer `e ≥ 1`. Then `G - εF` is `(f ≫ π)`-ample for some `ε > 0`. -/
@[mmp "lem_bpr_pullback_ample_minus_exceptional"]
public theorem IsRCartierPullback.exists_isRelativelyAmple_sub_smul
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X Y U : Scheme.{0}}
    (sU : U ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [Mori.IsVariety k sU] [Mori.IsVariety k sX] [Mori.IsVariety k sY]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {π : X ⟶ U} {f : Y ⟶ X} (hπs : π ≫ sU = sX) (hfs : f ≫ sX = sY)
    (hπ : IsGrothendieckProjective π) (hf : IsGrothendieckProjective f) [IsDominant f]
    {A : RDivisor X} (hA : IsRelativelyAmple π A) {G : RDivisor Y}
    (hG : IsRCartierPullback f A G) {F : QDivisor Y} {e : ℕ} (he : 1 ≤ e) {D : Divisor Y}
    (hD : Divisor.toQDivisor D = e • F) (hDf : IsRelativelyAmpleCartier f (-D)) :
    ∃ ε : ℝ, 0 < ε ∧ IsRelativelyAmple (f ≫ π) (G - ε • QDivisor.toRDivisor F) := by
  haveI : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral sY
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral sX
  haveI : IsNoetherian U := by
    have : QuasiCompact sU := inferInstance
    have : LocallyOfFiniteType sU := inferInstance
    have h1 : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian sU
    have h2 : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
    exact ⟨⟩
  obtain ⟨m, r, L, hm, hr, hLamp, rfl⟩ := hA
  have hLc : ∀ j, (L j).IsCartier := fun j => (hLamp j).1
  let M : Fin m → Divisor Y := fun j => (L j).pullback (hLc j)
    (map_componentGenericPoint_notMem_supp_of_isDominant f (L j))
  have hG' : IsRCartierPullback f (∑ j, r j • Divisor.toRDivisor (L j))
      (∑ j, r j • Divisor.toRDivisor (M j)) :=
    ⟨m, r, L, M, hLc, rfl, fun j => ⟨_, Divisor.isPullback_pullback (hLc j) _⟩, rfl⟩
  have hGM := IsRCartierPullback.eq f hG hG'
  have hMiso : ∀ j, (M j).IsCartier ∧ Nonempty ((M j).divisorialSheaf ≅
      (Scheme.Modules.pullback f).obj (L j).divisorialSheaf) := fun j =>
    Divisor.IsCartier.isCartier_pullback_and_nonempty_divisorialSheaf_pullback_iso f (hLc j)
  have hev : ∀ᶠ n : ℕ in atTop, ∀ j, IsRelativelyAmpleCartier (f ≫ π) (-D + n • M j) :=
    eventually_all.2 fun j =>
      eventually_isRelativelyAmpleCartier_add_nsmul_of_iso_pullback hf hπ hDf (hLamp j)
        (hMiso j).1 (hMiso j).2.some
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hn : 0 < max N 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc0 : 0 < e * max N 1 := Nat.mul_pos he hn
  have hcN : N ≤ e * max N 1 :=
    (le_max_left N 1).trans (Nat.le_mul_of_pos_left _ he)
  have hcR : (0 : ℝ) < ((e * max N 1 : ℕ) : ℝ) := by exact_mod_cast hc0
  have hnR : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hsum : 0 < ∑ j, r j :=
    Finset.sum_pos (fun j _ => hr j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  refine ⟨(∑ j, r j) / ((max N 1 : ℕ) : ℝ), div_pos hsum hnR, ?_⟩
  refine ⟨m, fun j => r j / ((e * max N 1 : ℕ) : ℝ), fun j => -D + (e * max N 1) • M j, hm,
    fun j => div_pos (hr j) hcR, fun j => hN _ hcN j, ?_⟩
  have hDR : Divisor.toRDivisor D = (e : ℝ) • QDivisor.toRDivisor F := by
    rw [← QDivisor.toRDivisor_toQDivisor D, hD, map_nsmul, Nat.cast_smul_eq_nsmul]
  rw [hGM]
  simp only [map_add, map_neg, map_nsmul, smul_add, Finset.sum_add_distrib, smul_smul, hDR]
  have h1 : ∀ x, (r x / ((e * max N 1 : ℕ) : ℝ)) • (e * max N 1) • Divisor.toRDivisor (M x) =
      r x • Divisor.toRDivisor (M x) := by
    intro x
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
  simp only [h1, smul_neg, Finset.sum_neg_distrib, ← Finset.sum_smul, smul_smul, sub_eq_add_neg]
  rw [add_comm]
  congr 3
  rw [← Finset.sum_mul, ← Finset.sum_div]
  push_cast
  have hn' : (0 : ℝ) < max (N : ℝ) 1 := lt_max_of_lt_right one_pos
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  field_simp

end MMP.Flips
