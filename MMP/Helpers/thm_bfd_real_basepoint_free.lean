module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.BasepointFree.RelativeBasepointFree
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.AlgebraicGeometry.MMP.Termination.FlipSequenceStabilizedTail
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration

/-!
Helpers of card `thm_bfd_real_basepoint_free`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `thm_bfd_real_basepoint_free` is a card.
-/

@[expose] public section

namespace Helpers_thm_bfd_real_basepoint_free

open CategoryTheory AlgebraicGeometry
open MMP.Mori

section Helpers

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]






end Helpers

section Comparison

variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- On an integral Noetherian scheme every Cartier divisor has a Weil divisor. -/
theorem exists_isWeilDivisorOfCartier (A : X.CartierDivisor) :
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
theorem exists_divisor_iso_sheaf (A : X.CartierDivisor) :
    ∃ w : Divisor X, w.IsCartier ∧
      Nonempty (w.divisorialSheaf ≅ MMP.CartierDivisor.sheaf A) := by
  obtain ⟨w, hw⟩ := exists_isWeilDivisorOfCartier A
  obtain ⟨e⟩ := hw.nonempty_sheaf_iso_divisorialSheaf
  exact ⟨w, hw.isCartier, ⟨e.symm⟩⟩

/-- Every Cartier Weil divisor has a Cartier divisor with the same sheaf. -/
theorem exists_sheaf_iso_divisorialSheaf {D : Divisor X} (hD : D.IsCartier) :
    ∃ C : X.CartierDivisor,
      Nonempty (D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  exact MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf

/-- The comparison of sheaves is additive. -/
theorem nonempty_divisorialSheaf_add_iso {W₁ W₂ : Divisor X} (h₁ : W₁.IsCartier)
    (h₂ : W₂.IsCartier) {C₁ C₂ : X.CartierDivisor}
    (e₁ : W₁.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₁)
    (e₂ : W₂.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₂) :
    Nonempty ((W₁ + W₂).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (C₁ + C₂)) :=
  ⟨(h₁.divisorialSheafTensorIso h₂).symm ≪≫ MonoidalCategory.tensorIso e₁ e₂ ≪≫
    MMP.CartierDivisorSheaf.sheafMulIso C₁ C₂⟩

/-- The comparison of sheaves is compatible with positive multiples. -/
theorem nonempty_divisorialSheaf_nsmul_iso {W : Divisor X} (hW : W.IsCartier)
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
theorem nonempty_divisorialSheaf_nsmul_iso_pullback {Y : Scheme.{0}} (f : X ⟶ Y)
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
theorem exists_isAmple_cartierSheaf {k : Type} [Field k] {Y : Scheme.{0}}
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


end Twist

section Nef

variable {k : Type} [Field k] {X Y : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- An ample invertible sheaf has nonnegative degree along every proper curve mapping to `T`. -/
theorem degreeOn_nonneg_of_isAmple {C T : Scheme.{0}}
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
theorem isNef_toQDivisor_of_iso_pullback {sX : X ⟶ Spec (.of k)} [QuasiCompact sX]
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
theorem isNef_smul {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] {D : QDivisor X}
    (hD : D.IsNef k sX) {q : ℚ} (hq : 0 ≤ q) : (q • D).IsNef k sX := by
  obtain ⟨hDq, h⟩ := hD
  have hqD : (q • D).IsQCartier := MMP.Flips.QDivisor.IsQCartier.qsmul hDq q
  refine ⟨hqD, fun C i _ _ _ hC => ?_⟩
  rw [MMP.Fourfold.intersectionNumber_smul sX i hC.le D hDq q hqD]
  exact mul_nonneg hq (h C i hC)

/-- A `ℚ`-divisor with a relatively ample multiple over `Spec ℂ` is ample. -/
theorem isAmple_of_hasRelativelyAmpleMultiple {W : Scheme.{0}} [IsIntegral W]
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
theorem isRelativelyNef_toQDivisor_of_isRelativelyNef {sX : X ⟶ Spec (.of k)}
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
theorem isRelativelyNef_toQDivisor_add_of_iso_pullback {sX : X ⟶ Spec (.of k)}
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
theorem isRelativelyFreeDivisor_of_isBasepointFree_add {Z : Scheme.{0}} (f : X ⟶ Z)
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

end Helpers_thm_bfd_real_basepoint_free
