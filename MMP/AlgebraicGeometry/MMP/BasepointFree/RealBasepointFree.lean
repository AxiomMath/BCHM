module
public import MMP.AlgebraicGeometry.MMP.BasepointFree.RelativeBasepointFree
public import MMP.AlgebraicGeometry.Singularities.RationalKltPerturbationAmple
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.AlgebraicGeometry.MMP.Termination.FlipSequenceStabilizedTail
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration

/-!
# The basepoint-free theorem for klt pairs with real boundaries

Let `π : X ⟶ U` be a morphism of complex projective varieties with `X` normal, `(X, Δ)` a
Kawamata log terminal pair with an `ℝ`-boundary `Δ`, and `D` a `π`-nef Cartier divisor such that
the `ℝ`-Cartier divisor `D - (K_X + Δ)` is `π`-ample. Then `bD` is `π`-free for all `b ≫ 0`: the
natural map `π^* π_* 𝒪_X(bD) → 𝒪_X(bD)` is surjective.

## Main results

* `Flips.IsKawamataLogTerminal.exists_forall_ge_isRelativelyFreeDivisor`: for a klt pair
  `(X, Δ)` and a `π`-nef Cartier divisor `D` with `D - (K + Δ)` `π`-ample, `bD` is `π`-free for
  all sufficiently large `b`.

## Implementation notes

The varieties are over `ℂ`, in universe `0`. A morphism of projective varieties is
`Mori.IsProjectiveSetting ℂ sX sU π`; the base `U` is not assumed normal. The Cartier divisor `D`
is a Weil divisor with `D.IsCartier`, `π`-nefness is `Flips.IsRelativelyNef` of the associated
`ℝ`-divisor, and `π`-freeness of `bD` is `Fourfold.IsRelativelyFreeDivisor π (b • D)`. The
canonical divisor `K` of dimension `n` is an explicit datum of the klt pair.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Theorem 3.24
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13.5, 2.15
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Helpers

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

private theorem isRelativelyAmple_add {f : X ⟶ Y} {A A' : RDivisor X}
    (hA : IsRelativelyAmple f A) (hA' : IsRelativelyAmple f A') :
    IsRelativelyAmple f (A + A') := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  obtain ⟨m', r', L', -, hr', hL', rfl⟩ := hA'
  refine ⟨m + m', Fin.append r r', Fin.append L L', by omega, fun j => ?_, fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hr j
    · simpa using hr' j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]; simp

private theorem isRelativelyAmple_smul {f : X ⟶ Y} {A : RDivisor X}
    (hA : IsRelativelyAmple f A) {c : ℝ} (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  exact ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, by
    rw [Finset.smul_sum]; simp [smul_smul]⟩

private theorem isRelativelyAmple_toRDivisor {f : X ⟶ Y} {H : Divisor X}
    (hH : IsRelativelyAmpleCartier f H) :
    IsRelativelyAmple f (Divisor.toRDivisor H) :=
  ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩

/-- A real twist between two integral twists of a relatively ample Cartier divisor. -/
private theorem isRelativelyAmple_add_smul_of_lt {f : X ⟶ Y} {L G : Divisor X} {a a' : ℤ}
    (h : IsRelativelyAmpleCartier f (L + a • G)) (h' : IsRelativelyAmpleCartier f (L + a' • G))
    {s : ℝ} (hs : (a : ℝ) < s) (hs' : s < a') :
    IsRelativelyAmple f (Divisor.toRDivisor L + s • Divisor.toRDivisor G) := by
  have hθ : (0 : ℝ) < a' - a := by linarith
  set θ : ℝ := (s - a) / (a' - a) with hθdef
  have hθ0 : 0 < θ := div_pos (by linarith) hθ
  have hθ1 : 0 < 1 - θ := by
    rw [hθdef, sub_pos, div_lt_one hθ]; linarith
  have key : Divisor.toRDivisor L + s • Divisor.toRDivisor G =
      (1 - θ) • Divisor.toRDivisor (L + a • G) + θ • Divisor.toRDivisor (L + a' • G) := by
    simp only [map_add, map_zsmul, Int.cast_smul_eq_zsmul ℝ]
    have : s = (1 - θ) * a + θ * a' := by
      rw [hθdef]; field_simp; ring
    rw [this]
    module
  rw [key]
  exact isRelativelyAmple_add (isRelativelyAmple_smul (isRelativelyAmple_toRDivisor h) hθ1)
    (isRelativelyAmple_smul (isRelativelyAmple_toRDivisor h') hθ0)

/-- A real twist of a positive combination of relatively ample Cartier divisors. -/
private theorem isRelativelyAmple_sum_add_smul {f : X ⟶ Y} {G : Divisor X} {m : ℕ} (hm : 1 ≤ m)
    (r : Fin m → ℝ) (hr : ∀ j, 0 < r j) (L : Fin m → Divisor X) {a a' : ℤ}
    (h : ∀ j, IsRelativelyAmpleCartier f (L j + a • G))
    (h' : ∀ j, IsRelativelyAmpleCartier f (L j + a' • G))
    {ν : ℝ} (hν : (a : ℝ) * ∑ j, r j < ν) (hν' : ν < a' * ∑ j, r j) :
    IsRelativelyAmple f (∑ j, r j • Divisor.toRDivisor (L j) + ν • Divisor.toRDivisor G) := by
  have hR : 0 < ∑ j, r j :=
    Finset.sum_pos (fun j _ => hr j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have key : ∑ j, r j • Divisor.toRDivisor (L j) + ν • Divisor.toRDivisor G =
      ∑ j, r j • (Divisor.toRDivisor (L j) + (ν / ∑ j, r j) • Divisor.toRDivisor G) := by
    simp only [smul_add, Finset.sum_add_distrib, smul_smul]
    congr 1
    rw [← Finset.sum_smul]
    congr 1
    rw [← Finset.sum_mul]; field_simp
  rw [key]
  refine Finset.sum_induction_nonempty _ (fun A => IsRelativelyAmple f A)
    (fun A B hA hB => isRelativelyAmple_add hA hB) ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun j _ =>
    isRelativelyAmple_smul (isRelativelyAmple_add_smul_of_lt (h j) (h' j) ?_ ?_) (hr j)
  · rw [lt_div_iff₀ hR]; exact hν
  · rw [div_lt_iff₀ hR]; exact hν'

end Helpers

section Comparison

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- On an integral Noetherian scheme every Cartier divisor has a Weil divisor. -/
private theorem exists_isWeilDivisorOfCartier (A : X.CartierDivisor) :
    ∃ w : Divisor X, MMP.Intersection.IsWeilDivisorOfCartier A w := by
  letI : IsNoetherian X := ⟨⟩
  have h0 : ∀ s ∈ MMP.Intersection.cartierSupport A, Order.coheight s = 0 → False := by
    intro s hs h0
    have : Ring.KrullDimLE 0 (X.presheaf.stalk s) := krullDimLE_of_coheight_le (by simp [h0])
    have : IsArtinianRing (X.presheaf.stalk s) := isArtinianRing_iff_krullDimLE_zero.mpr this
    exact MMP.Intersection.notMem_cartierSupport_of_isArtinianRing A s hs
  have hfin := finite_setOf_genericPoint_mem
    (MMP.Intersection.isClosed_cartierSupport A) h0
  refine ⟨Finsupp.ofSupportFinite (fun P => MMP.Intersection.primeDivisorOrder P A)
    (hfin.subset fun P hP => ?_), fun P => ?_⟩
  · by_contra h
    refine hP ((MMP.Intersection.isOrderAlong_primeDivisorOrder A P).eq_zero_of_not_subset
      fun h' => h ?_)
    show (MMP.Intersection.primeDivisorSubvariety P).genericPoint ∈
      MMP.Intersection.cartierSupport A
    exact MMP.Intersection.genericPoint_mem_cartierSupport_iff.mpr h'
  · rw [DivisorWithCoeffs.coeff_apply, Finsupp.ofSupportFinite_coe]
    exact MMP.Intersection.isOrderAlong_primeDivisorOrder A P

/-- Every Cartier divisor has a Cartier Weil divisor with the same sheaf. -/
private theorem exists_divisor_iso_sheaf (A : X.CartierDivisor) :
    ∃ w : Divisor X, w.IsCartier ∧
      Nonempty (w.divisorialSheaf ≅ MMP.CartierDivisor.sheaf A) := by
  obtain ⟨w, hw⟩ := exists_isWeilDivisorOfCartier A
  obtain ⟨e⟩ := hw.nonempty_sheaf_iso_divisorialSheaf
  exact ⟨w, hw.isCartier, ⟨e.symm⟩⟩

/-- Every Cartier Weil divisor has a Cartier divisor with the same sheaf. -/
private theorem exists_sheaf_iso_divisorialSheaf {D : Divisor X} (hD : D.IsCartier) :
    ∃ C : X.CartierDivisor,
      Nonempty (D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  exact MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf

/-- The comparison of sheaves is additive. -/
private theorem nonempty_divisorialSheaf_add_iso {W₁ W₂ : Divisor X} (h₁ : W₁.IsCartier)
    (h₂ : W₂.IsCartier) {C₁ C₂ : X.CartierDivisor}
    (e₁ : W₁.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₁)
    (e₂ : W₂.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₂) :
    Nonempty ((W₁ + W₂).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (C₁ + C₂)) :=
  ⟨(h₁.divisorialSheafTensorIso h₂).symm ≪≫ MonoidalCategory.tensorIso e₁ e₂ ≪≫
    MMP.CartierDivisorSheaf.sheafMulIso C₁ C₂⟩

/-- The comparison of sheaves is compatible with positive multiples. -/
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

/-- Pulling back the sheaf of a Cartier divisor commutes with positive multiples. -/
private theorem nonempty_divisorialSheaf_nsmul_iso_pullback {Y : Scheme.{0}} (f : X ⟶ Y)
    {G : Divisor X} (hG : G.IsCartier) {M : Y.CartierDivisor}
    (e : G.divisorialSheaf ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf M))
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((n • G).divisorialSheaf ≅
      (Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf (n • M))) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [one_nsmul, one_nsmul]
    exact ⟨e⟩
  | succ n hn ih =>
    obtain ⟨ie⟩ := ih
    rw [succ_nsmul, succ_nsmul]
    exact ⟨((hG.nsmul n).divisorialSheafTensorIso hG).symm ≪≫ MonoidalCategory.tensorIso ie e ≪≫
      (Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso f _ _).symm ≪≫
      (Scheme.Modules.pullback f).mapIso
        (MMP.CartierDivisorSheaf.sheafMulIso (n • M) M)⟩

/-- A projective variety carries a Cartier divisor whose sheaf is ample. -/
private theorem exists_isAmple_cartierSheaf {k : Type} [Field k] {Y : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} (hY : MMP.Mori.IsProjectiveVariety k sY) :
    ∃ M : Y.CartierDivisor,
      Stacks.Ample.IsAmple Y (MMP.CartierDivisor.sheaf M) := by
  haveI : IsIntegral Y := hY.toIsIntegral
  obtain ⟨H, hH, hHa⟩ := MMP.ProgramBaseChange.exists_isAmple_of_isProjectiveVariety hY
  obtain ⟨M, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf H
  exact ⟨M, (Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mp
    ((Stacks.AmpleBridge.isAmple_iff_isAmple Y H).mpr hHa)⟩

end Comparison

section Twist

variable {X U : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- A `π`-ample Cartier divisor twisted by a large multiple of a pull-back of an ample divisor is
ample. -/
private theorem eventually_isRelativelyAmpleCartier_add_nsmul
    {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} {π : X ⟶ U} [QuasiCompact sX]
    (hX : MMP.Mori.IsProjectiveVariety ℂ sX) (hU : MMP.Mori.IsProjectiveVariety ℂ sU)
    (hcomp : π ≫ sU = sX)
    {M : U.CartierDivisor} (hM : Stacks.Ample.IsAmple U (MMP.CartierDivisor.sheaf M))
    {B : X.CartierDivisor} {G : Divisor X} (hG : G.IsCartier)
    (eG : G.divisorialSheaf ≅ MMP.CartierDivisor.sheaf B)
    (eB : MMP.CartierDivisor.sheaf B ≅
      (Scheme.Modules.pullback π).obj (MMP.CartierDivisor.sheaf M))
    {L : Divisor X} (hL : IsRelativelyAmpleCartier π L) :
    ∀ᶠ ν : ℕ in Filter.atTop, IsRelativelyAmpleCartier sX (L + ν • G) := by
  have hLc := hL.1
  haveI := hLc.isInvertibleModule_divisorialSheaf
  obtain ⟨Lc, ⟨eL⟩⟩ := exists_sheaf_iso_divisorialSheaf hLc
  have hLrel : MMP.Mori.IsRelativelyAmple π (MMP.CartierDivisor.sheaf Lc) := by
    intro s
    obtain ⟨V, hV, hsV, hampV⟩ := hL.isRelativelyAmple s
    exact ⟨V, hV, hsV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
      ((RingedSpaceModuleAdjunction.modulePullback
        (π ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso eL)).1 hampV⟩
  have ev := MMP.Foundations.isAmple_add_zsmul_pullback ℂ hX hU hcomp hM hLrel ⟨eB⟩
  have ev' : ∀ᶠ ν : ℕ in Filter.atTop,
      Stacks.Ample.IsAmple X (MMP.CartierDivisor.sheaf (Lc + (ν : ℤ) • B)) :=
    tendsto_natCast_atTop_atTop.eventually ev
  filter_upwards [ev', Filter.eventually_ge_atTop 1] with ν hν hν1
  have hνc : (ν • G).IsCartier := hG.nsmul ν
  have hWc : (L + ν • G).IsCartier := hLc.add hνc
  haveI := hWc.isInvertibleModule_divisorialSheaf
  obtain ⟨e⟩ := nonempty_divisorialSheaf_add_iso hLc hνc eL
    (nonempty_divisorialSheaf_nsmul_iso hG eG ν hν1).some
  rw [natCast_zsmul] at hν
  exact MMP.Flips.isRelativelyAmpleCartier_of_isRelativelyAmple hWc
    (MMP.Threefold.Resolution.isRelativelyAmple_of_isAmple_divisorialSheaf sX hWc
      ((Stacks.RelativeVeryAmple.isAmple_congr _ _ e).mpr hν))

end Twist

section Nef

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
  [IsNormal X] [CompactSpace X]

/-- An ample invertible sheaf has nonnegative degree along every proper curve mapping to `T`. -/
private theorem degreeOn_nonneg_of_isAmple {C T : Scheme.{0}}
    (sT : T ⟶ Spec (.of k)) [IsSeparated sT] [LocallyOfFiniteType sT] (φ : C ⟶ T)
    [AlgebraicGeometry.IsCurve k (φ ≫ sT)] [IsProper (φ ≫ sT)] (L : T.Modules)
    [SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.2 L] (hL : Stacks.Ample.IsAmple T L) :
    0 ≤ degreeOn k sT φ (IsCurve.topologicalKrullDim_eq_one (f := φ ≫ sT)).le L := by
  by_cases hpt : ∃ x : T, Set.range φ = {x}
  · rw [degreeOn_eq_zero_of_range_eq_singleton sT φ L hpt]
  · rw [degreeOn_eq_degreeOver_mul sT φ L hpt]
    have : IsProper φ := IsProper.of_comp φ sT
    have : IsProper (φ.imageι ≫ sT) := isProper_imageι_comp φ sT
    have : AlgebraicGeometry.IsCurve k (φ.imageι ≫ sT) := isCurve_imageι_comp sT φ hpt
    have h1 := isAmple_pullback_of_isFinite φ.imageι L
      ((Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple T L).mpr hL)
    have := MMP.Mori.isInvertible_pullback_obj φ.imageι L
    exact mul_nonneg (by positivity) (invertibleCurveDegree_pos_of_isAmple_of_isCurve k
      (φ.imageι ≫ sT) (topologicalKrullDim_image_le_one sT φ) _ h1).le

/-- A Cartier divisor `G` with `𝒪_X(G) ≅ f^*L`, `L` ample, is nef. -/
private theorem isNef_toQDivisor_of_iso_pullback {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
    {sY : Y ⟶ Spec (.of k)} [IsSeparated sY] [LocallyOfFiniteType sY] {f : X ⟶ Y}
    (hf : f ≫ sY = sX) (L : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L]
    (hL : Stacks.Ample.IsAmple Y L) {G : Divisor X} (hGc : G.IsCartier)
    (e : G.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj L) :
    (Divisor.toQDivisor G).IsNef k sX := by
  have hq := QDivisor.isQCartier_toQDivisor hGc
  refine ⟨hq, fun C i _ _ _ hC => ?_⟩
  have := hGc.isInvertibleModule_divisorialSheaf
  have := MMP.Mori.isInvertible_pullback_obj f L
  rw [QDivisor.intersectionNumber_toQDivisor k sX i hC.le G hGc hq]
  have hc : (i ≫ f) ≫ sY = i ≫ sX := by rw [Category.assoc, hf]
  have : IsProper ((i ≫ f) ≫ sY) := hc ▸ inferInstance
  have : AlgebraicGeometry.IsCurve k ((i ≫ f) ≫ sY) := by
    rw [hc]
    exact { topologicalKrullDim_eq_one := hC }
  have h1 : G.degreeOn k sX i hC.le hGc = degreeOn k sY (i ≫ f)
      (IsCurve.topologicalKrullDim_eq_one (f := (i ≫ f) ≫ sY)).le L := by
    rw [← degreeOn_pullback_eq_degreeOn_comp sX sY f i hf]
    exact degreeOn_eq_of_iso k sX i hC.le e
  rw [h1]
  exact_mod_cast degreeOn_nonneg_of_isAmple sY (i ≫ f) L hL

/-- A nonnegative rational multiple of a nef `ℚ`-divisor is nef. -/
private theorem isNef_smul {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] {D : QDivisor X}
    (hD : D.IsNef k sX) {q : ℚ} (hq : 0 ≤ q) : (q • D).IsNef k sX := by
  obtain ⟨hDq, h⟩ := hD
  have hqD : (q • D).IsQCartier := MMP.Flips.QDivisor.IsQCartier.qsmul hDq q
  refine ⟨hqD, fun C i _ _ _ hC => ?_⟩
  rw [MMP.Fourfold.intersectionNumber_smul sX i hC.le D hDq q hqD]
  exact mul_nonneg hq (h C i hC)

/-- A `ℚ`-divisor with a relatively ample multiple over `Spec ℂ` is ample. -/
private theorem isAmple_of_hasRelativelyAmpleMultiple {W : Scheme.{0}} [IsIntegral W]
    [CompactSpace W] [IsLocallyNoetherian W] [IsNormal W] {sW : W ⟶ Spec (.of ℂ)}
    {A : QDivisor W} (h : A.HasRelativelyAmpleMultiple sW) : A.IsAmple := by
  obtain ⟨m, hm, L, hL, hLA, hamp⟩ := h
  refine ⟨m, hm, L, ?_, hL, ?_⟩
  · rw [hLA, ← Int.cast_smul_eq_zsmul ℚ]
    simp
  · haveI := hL.isInvertibleModule_divisorialSheaf
    obtain ⟨V, -, hyV, hA⟩ := hamp (IsLocalRing.closedPoint _)
    have hV : V = ⊤ := TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun z => by
      rw [Subsingleton.elim z (IsLocalRing.closedPoint _)]; exact hyV)
    subst hV
    have : IsIso (sW ⁻¹ᵁ (⊤ : (Spec (.of ℂ)).Opens)).ι := inferInstanceAs (IsIso W.topIso.hom)
    exact Stacks.RelativeAmpleAffineBase.isAmple_of_isAmple_modulePullback _ _ hA

/-- A Cartier divisor that is `f`-nef as a real divisor is `f`-nef as a `ℚ`-divisor. -/
private theorem isRelativelyNef_toQDivisor_of_isRelativelyNef {sX : X ⟶ Spec (.of k)}
    [QuasiCompact sX] {f : X ⟶ Y} {H : Divisor X}
    (hH : H.IsCartier) (h : MMP.Flips.IsRelativelyNef k sX f (Divisor.toRDivisor H)) :
    (Divisor.toQDivisor H).IsRelativelyNef sX f := by
  obtain ⟨m, r, L, hL, hDeq, hnn⟩ := h
  have hq := QDivisor.isQCartier_toQDivisor hH
  refine MMP.Fourfold.QDivisor.isRelativelyNef_of_intersectionNumber_nonneg sX hq fun C hC => ?_
  choose d hd using fun j => MMP.Flips.exists_isCartierIntersectionNumber C (L j) (hL j)
  obtain ⟨d', hd'⟩ := MMP.Flips.exists_isCartierIntersectionNumber C H hH
  have hx := hnn C hC _ ⟨hL, d, hDeq, hd, rfl⟩
  have hy : MMP.Flips.IsRIntersectionNumber k sX (Divisor.toRDivisor H)
      (fun _ : Fin 1 => (1 : ℝ)) (fun _ => H) C (∑ _j : Fin 1, (1 : ℝ) * d') :=
    ⟨fun _ => hH, fun _ => d', by simp, fun _ => hd', rfl⟩
  have heq := (MMP.Flips.IsRIntersectionNumber.eq_and_linear k sX C).1 _ r L _ _ _ _
    ⟨hL, d, hDeq, hd, rfl⟩ hy
  rw [heq] at hx
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at hx
  rw [QDivisor.intersectionNumber_toQDivisor k sX C.ι C.dim_le H hH hq,
    ← MMP.Flips.IsCartierIntersectionNumber.eq_degreeOn hd']
  exact_mod_cast hx

/-- Twisting by a Cartier divisor `G` with `𝒪_X(G) ≅ f^*L` preserves `f`-nefness: `G` has degree
zero on every curve contracted by `f`. -/
private theorem isRelativelyNef_toQDivisor_add_of_iso_pullback {sX : X ⟶ Spec (.of k)}
    [QuasiCompact sX] {sY : Y ⟶ Spec (.of k)} [IsSeparated sY] [LocallyOfFiniteType sY]
    {f : X ⟶ Y} (hf : f ≫ sY = sX) (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] {G : Divisor X}
    (hGc : G.IsCartier) (e : G.divisorialSheaf ≅ (Scheme.Modules.pullback f).obj L)
    {D : Divisor X} (hDc : D.IsCartier) (hD : (Divisor.toQDivisor D).IsRelativelyNef sX f) :
    (Divisor.toQDivisor (D + G)).IsRelativelyNef sX f := by
  have hq := QDivisor.isQCartier_toQDivisor (hDc.add hGc)
  refine MMP.Fourfold.QDivisor.isRelativelyNef_of_intersectionNumber_nonneg sX hq fun C hC => ?_
  have := hGc.isInvertibleModule_divisorialSheaf
  have := MMP.Mori.isInvertible_pullback_obj f L
  have h1 := MMP.Fourfold.QDivisor.IsRelativelyNef.intersectionNumber_nonneg sX hD
    (QDivisor.isQCartier_toQDivisor hDc) C hC
  rw [QDivisor.intersectionNumber_toQDivisor k sX C.ι C.dim_le D hDc] at h1
  have h2 : G.degreeOn k sX C.ι C.dim_le hGc = 0 := by
    rw [Divisor.degreeOn, degreeOn_eq_of_iso k sX C.ι C.dim_le e]
    exact C.degree_pullback_eq_zero_of_isContractedBy f hf hC L
  rwa [QDivisor.intersectionNumber_toQDivisor k sX C.ι C.dim_le _ (hDc.add hGc),
    Divisor.degreeOn_add k sX C.ι C.dim_le _ _ hDc hGc, h2, add_zero]

/-- **A globally generated twist by a divisor locally principal over the base is relatively
free.** If `|M + L|` is basepoint free and `L` has a local equation over a neighbourhood of every
point of `Z`, then `f^* f_* 𝒪_X(M) → 𝒪_X(M)` is surjective. -/
private theorem isRelativelyFreeDivisor_of_isBasepointFree_add {Z : Scheme.{0}} (f : X ⟶ Z)
    {M L : Divisor X} (hM : (M + L).IsBasepointFree)
    (hL : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ ∃ ψ : (RationalFunctions X)ˣ,
      L.IsLocalEquation (f ⁻¹ᵁ U) ψ) :
    MMP.Fourfold.IsRelativelyFreeDivisor f M := by
  refine MMP.Fourfold.isRelativelyFreeDivisor_of_forall_exists f fun x => ?_
  have hx : x ∉ ((M + L).baseLocus : Set X) := by
    rw [hM]
    exact fun h => h
  rw [Divisor.mem_baseLocus_iff] at hx
  push Not at hx
  obtain ⟨σ, hσ, hxσ⟩ := hx
  obtain ⟨U, hxU, χ, hχ⟩ := hL (f x)
  set φ := (Divisor.isUnit_sectionToRationalFunctions hσ).unit
  have hcoeff : ∀ P : MMP.Mori.PrimeDivisor X, (P.support ∩ f ⁻¹ᵁ U).Nonempty →
      M.coeff P + P.ord (φ * χ) = ((M + L).zeroDivisor σ hσ).coeff P := by
    intro P hP
    rw [Divisor.zeroDivisor_eq, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add,
      coeff_principalDivisor, PrimeDivisor.ord_mul, hχ P hP]
    ring
  refine ⟨U, hxU, φ * χ, fun P hP => ?_, fun P hxP => ?_⟩
  · rw [hcoeff P hP]
    exact Divisor.zeroDivisor_nonneg _ σ hσ P
  · rw [hcoeff P ⟨x, hxP, hxU⟩]
    by_contra hne
    exact hxσ (DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, hne, hxP⟩)

end Nef

/-- **Basepoint-free theorem, real klt boundaries.** Let `π : X ⟶ U` be a morphism of complex
projective varieties with `X` normal, `(X, Δ)` a klt pair with canonical divisor `K`, and `D` a
`π`-nef Cartier divisor such that `D - (K + Δ)` is `π`-ample. Then there is `b₀` such that `bD`
is `π`-free for every `b ≥ b₀`. -/
@[mmp "thm_bfd_real_basepoint_free"]
public theorem IsKawamataLogTerminal.exists_forall_ge_isRelativelyFreeDivisor
    {X U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] {π : X ⟶ U}
    (hπ : IsProjectiveSetting ℂ sX sU π) {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    (hΔ : IsKawamataLogTerminal sX n K Δ) {D : Divisor X} (hDc : D.IsCartier)
    (hD : IsRelativelyNef ℂ sX π (Divisor.toRDivisor D))
    (hA : IsRelativelyAmple π (Divisor.toRDivisor D - (Divisor.toRDivisor K + Δ))) :
    ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → MMP.Fourfold.IsRelativelyFreeDivisor π ((b : ℤ) • D) := by
  classical
  haveI := hπ.isAlgClosed
  haveI := hπ.charZero
  have hXp : MMP.Mori.IsProjectiveVariety ℂ sX := hπ.isProjectiveVariety_source
  have hUp : MMP.Mori.IsProjectiveVariety ℂ sU := hπ.isProjectiveVariety_target
  have hcomp : π ≫ sU = sX := hπ.comp_eq
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hXp.toIsVariety
  haveI : AlgebraicGeometry.IsVariety ℂ sU := hUp.toIsVariety
  haveI : IsProper sX := isProper_of_isProjectiveMorphism sX hXp.isProjective
  obtain ⟨hlv, hK, hKB, hpos⟩ := id hΔ
  have hXn : MMP.Mori.IsNormalVariety ℂ sX := hlv.isNormalVariety
  obtain ⟨m, r, L, hm, hr, hL, hHeq⟩ := hA
  obtain ⟨M₀, hM₀⟩ := exists_isAmple_cartierSheaf hUp
  obtain ⟨B₁, ⟨eB₁⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf
    ((Scheme.Modules.pullback π).obj (MMP.CartierDivisor.sheaf M₀))
  obtain ⟨G₁, hG₁c, ⟨eG₁⟩⟩ := exists_divisor_iso_sheaf B₁
  have hev : ∀ᶠ ν : ℕ in Filter.atTop, ∀ j, IsRelativelyAmpleCartier sX (L j + ν • G₁) :=
    Filter.eventually_all.2 fun j => eventually_isRelativelyAmpleCartier_add_nsmul hXp hUp hcomp
      hM₀ hG₁c eG₁ eB₁.symm (hL j)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  set R : ℝ := ∑ j, r j
  have hR : 0 < R := Finset.sum_pos (fun j _ => hr j) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set a : ℕ := max N 1
  set a' : ℕ := a + ⌈2 / R⌉₊ + 1 with ha'def
  set ν : ℕ := ⌈(a : ℝ) * R⌉₊ + 1 with hνdef
  have haN : N ≤ a := le_max_left _ _
  have ha'N : N ≤ a' := by omega
  have hν1 : 1 ≤ ν := by omega
  have hν₁ : (a : ℝ) * R < ν := by
    have := Nat.le_ceil ((a : ℝ) * R)
    rw [hνdef]; push_cast; linarith
  have hν₂ : (ν : ℝ) < a' * R := by
    have h1 : (⌈(a : ℝ) * R⌉₊ : ℝ) < a * R + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 ≤ (⌈2 / R⌉₊ : ℝ) * R := by
      have := Nat.le_ceil (2 / R)
      calc (2 : ℝ) = 2 / R * R := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right this hR.le
    rw [hνdef, ha'def]; push_cast
    nlinarith
  have hH₀ : IsRelativelyAmple sX
      (∑ j, r j • Divisor.toRDivisor (L j) + (ν : ℝ) • Divisor.toRDivisor G₁) := by
    refine isRelativelyAmple_sum_add_smul hm r hr L (a := (a : ℤ)) (a' := (a' : ℤ)) ?_ ?_ ?_ ?_
    · intro j; rw [natCast_zsmul]; exact hN a haN j
    · intro j; rw [natCast_zsmul]; exact hN a' ha'N j
    · exact_mod_cast hν₁
    · exact_mod_cast hν₂
  set G : Divisor X := ν • G₁ with hGdef
  have hGc : G.IsCartier := hG₁c.nsmul ν
  have hGR : Divisor.toRDivisor G = (ν : ℝ) • Divisor.toRDivisor G₁ := by
    rw [hGdef, map_nsmul, Nat.cast_smul_eq_nsmul ℝ]
  haveI : IsNormal (Spec (.of ℂ)) := AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed ℂ
  have hpt : MMP.Mori.IsNormalVariety ℂ (𝟙 (Spec (.of ℂ))) :=
    ⟨{ toIsIntegral := inferInstance, toIsSeparated := inferInstance,
        toLocallyOfFiniteType := inferInstance, toQuasiCompact := inferInstance },
      inferInstance⟩
  have hH₀' : IsRelativelyAmple sX (Divisor.toRDivisor D - (Divisor.toRDivisor K + Δ) +
      Divisor.toRDivisor G) := by
    rw [hHeq, hGR]; exact hH₀
  obtain ⟨B', hB'0, -, hKB', hklt, hamp⟩ :=
    exists_isKawamataLogTerminal_toRDivisor_isRelativelyAmple_add_sub sX (𝟙 (Spec (.of ℂ))) hpt
      sX (Category.comp_id sX) n K hΔ hH₀'
  set Mq : QDivisor X := Divisor.toQDivisor (D + G) - Divisor.toQDivisor K - B' with hMq
  have hMqR : QDivisor.toRDivisor Mq = Divisor.toRDivisor D - (Divisor.toRDivisor K + Δ) +
      Divisor.toRDivisor G + Δ - QDivisor.toRDivisor B' := by
    rw [hMq, map_sub, map_sub, QDivisor.toRDivisor_toQDivisor, QDivisor.toRDivisor_toQDivisor,
      map_add]
    abel
  have hMqc : Mq.IsQCartier := by
    have h1 := QDivisor.isQCartier_toQDivisor (hDc.add hGc)
    have h2 : Mq = Divisor.toQDivisor (D + G) + (-1 : ℚ) • (Divisor.toQDivisor K + B') := by
      rw [hMq]; module
    rw [h2]
    exact MMP.Mori.QDivisor.IsQCartier.add h1 (MMP.Flips.QDivisor.IsQCartier.qsmul hKB' (-1))
  have hMA : Mq.IsAmple := by
    have h := MMP.IndexTailFromSequence.hasRelativelyAmpleMultiple_of_isRelativelyAmple
      (sX := sX) (sY := 𝟙 (Spec (.of ℂ))) hXn hpt (f := sX) (Category.comp_id sX) hMqc
      (by rw [hMqR]; exact hamp)
    exact isAmple_of_hasRelativelyAmpleMultiple h
  have hbd : IsBoundary (QDivisor.toRDivisor B') := hklt.1.isBoundary
  have hkltM : IsKltPair sX n K B' :=
    (MMP.Fourfold.isKawamataLogTerminal_iff_isKltPair sX n K B' hXn hK hbd hKB').1 hklt
  have hB'nn : 0 ≤ B' := DivisorWithCoeffs.isEffective_iff_nonneg.mp hB'0
  have hH : Stacks.Ample.IsAmple U (MMP.CartierDivisor.sheaf (ν • M₀)) :=
    (MMP.Resolution.Bridges.isAmple_lineBundle_iff_nsmul M₀ ν hν1).1 hM₀
  obtain ⟨eG⟩ := nonempty_divisorialSheaf_nsmul_iso_pullback π hG₁c (eG₁ ≪≫ eB₁.symm) ν hν1
  set L₀ := MMP.CartierDivisor.sheaf (ν • M₀)
  have hDQ : (Divisor.toQDivisor D).IsRelativelyNef sX π :=
    isRelativelyNef_toQDivisor_of_isRelativelyNef hDc hD
  have hDG : (Divisor.toQDivisor (D + G)).IsRelativelyNef sX π :=
    isRelativelyNef_toQDivisor_add_of_iso_pullback hcomp L₀ hGc eG hDc hDQ
  have hA₁ : ((1 : ℚ) • Divisor.toQDivisor (D + G) - Divisor.toQDivisor K - B').IsAmple := by
    rw [one_smul]; exact hMA
  obtain ⟨m₀, hm₀⟩ := exists_forall_ge_isNef_add_nsmul_pullback hπ hkltM hB'nn (ν • M₀) hH hGc
    ⟨eG⟩ (hDc.add hGc) hDG one_pos hA₁
  set D₂ := D + G + m₀ • G with hD₂
  have hD₂c : D₂.IsCartier := (hDc.add hGc).add (hGc.nsmul m₀)
  have hN := isNef_smul (isNef_toQDivisor_of_iso_pullback hcomp L₀ hH hGc eG)
    (q := (1 : ℚ) * m₀) (by positivity)
  have hA₂ : ((1 : ℚ) • Divisor.toQDivisor D₂ - Divisor.toQDivisor K - B').IsAmple := by
    have hBeq : (1 : ℚ) • Divisor.toQDivisor D₂ - Divisor.toQDivisor K - B' =
        ((1 : ℚ) • Divisor.toQDivisor (D + G) - Divisor.toQDivisor K - B') +
          ∑ _i ∈ ({()} : Finset Unit), ((1 : ℚ) * m₀) • Divisor.toQDivisor G := by
      rw [Finset.sum_singleton, hD₂, map_add (Divisor.toQDivisor) (D + G), map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℚ]
      module
    rw [hBeq]
    exact QDivisor.isAmple_of_numericallyEquivalent_add_sum_of_isNef sX {()} _ hA₁
      (fun _ _ => hN) (QDivisor.NumericallyEquivalent.refl
      ((QDivisor.isNef_and_isBig_of_isAmple sX hA₁).1.isQCartier.add (by simpa using hN.1)))
  obtain ⟨hA₂n, hA₂b⟩ := QDivisor.isNef_and_isBig_of_isAmple sX hA₂
  have hdatum : IsBasepointFreeDatum sX n K B' D₂ 1 :=
    { isProperVariety := (MMP.Mori.isProperVariety_iff ℂ sX).mpr ⟨inferInstance,
        (IsProjectiveMorphism.isProjective
          (AlgebraicGeometry.IsProjectiveVariety.isProjective (k := ℂ) (f := sX))).isProper⟩
      isKltPair := hkltM
      isEffective := hB'0
      isCartier := hD₂c
      isNef := (QDivisor.isNef_toQDivisor_iff D₂ hD₂c).mp (hm₀ m₀ le_rfl)
      pos := one_pos
      isQCartier_sub := hA₂n.1
      isNef_sub := hA₂n
      isBig_sub := hA₂b }
  obtain ⟨b₀, hb₀⟩ := hdatum.exists_isBasepointFree_nsmul
  refine ⟨b₀, fun b hb => ?_⟩
  have heq : b • D₂ = (b : ℤ) • D + ((b : ℤ) * (1 + m₀)) • G := by
    simp only [hD₂, ← natCast_zsmul]
    module
  refine isRelativelyFreeDivisor_of_isBasepointFree_add π (heq ▸ hb₀ b hb) fun y => ?_
  obtain ⟨U', hyU, χ, hχ⟩ :=
    MMP.Fourfold.exists_isLocalEquation_preimage_of_iso_pullback π L₀ eG y
  refine ⟨U', hyU, χ ^ ((b : ℤ) * (1 + m₀)), fun P hP => ?_⟩
  rw [DivisorWithCoeffs.coeff_smul, hχ P hP, PrimeDivisor.ord_zpow]

end MMP.Flips
