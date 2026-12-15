module
public import MMP.AlgebraicGeometry.MMP.Flip.FlipOfPair
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Divisor.RCartierWeilQCartier
public import MMP.AlgebraicGeometry.MMP.Contraction.PicardNumberOneDescent
public import MMP.AlgebraicGeometry.Divisor.Birational.SmallContractionTransport

/-!
# `ℚ`-factoriality of flips

Let `(X, Δ)` be an lc log pair over `ℂ`, let `f : X ⟶ Z` be a flipping contraction of `(X, Δ)`
with `X` and `Z` projective, and let `f⁺ : X⁺ ⟶ Z` together with a birational map `g : X ⇢ X⁺`
be a flip of `f`. If `(X, Δ₀)` is Kawamata log terminal for some `ℝ`-divisor `Δ₀`, then `X⁺` is
`ℚ`-factorial.

## Main results

* `BCHM.IsFlipOfPair.isQFactorial`: if `f⁺ : X⁺ ⟶ Z` with `g : X ⇢ X⁺` is a flip of a
  flipping contraction `f : X ⟶ Z` of projective varieties, and `(X, Δ₀)` is Kawamata log
  terminal, then `X⁺` is `ℚ`-factorial.

## Implementation notes

The flip predicate `BCHM.IsFlipOfPair` is stated relative to a Weil divisor `K` on `X`
representing the canonical class and to the dimension `n` of `X`. Kawamata log terminality of
`(X, Δ₀)` is taken with respect to the same `K` and `n`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.9.3 (3)
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

private lemma nonempty_compl_of_two_le_aux {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    {V : Closeds T} (h : 2 ≤ closedsCodimension V) : ((V.compl : Opens T) : Set T).Nonempty := by
  by_contra hne
  have hall : ∀ x, x ∈ (V : Set T) := fun x ↦ by
    by_contra hx
    exact hne ⟨x, hx⟩
  have h2 := le_closedsCodimension_iff.mp h
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩ (fun x _ ↦ hall x)
  have hmax : IsMax (⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩ :
      IrreducibleCloseds T) :=
    fun _ _ _ _ ↦ trivial
  rw [codimension_eq_coheight, Order.coheight_eq_zero.mpr hmax] at h2
  exact absurd h2 (by norm_num)

/-- A modification of one small contraction into another has a push-forward on divisors which is
surjective: every divisor of `X⁺` is `g_*C`, for the push-forward `C = (g⁻¹)_*` of itself. -/
private theorem exists_transformDivisor_eq_aux {k : Type u} [Field k] {X Xp Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sXp : Xp ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {f : X ⟶ Z} {fp : Xp ⟶ Z} {g : X.RationalMap Xp}
    (hf : IsSmall k sZ sX f) (hfp : IsSmall k sZ sXp fp) (hg : IsModificationOf f fp g)
    (D : DivisorWithCoeffs ℝ Xp) :
    ∃ C : DivisorWithCoeffs ℝ X, RationalMap.transformDivisor g C = D := by
  haveI : IsIntegral X := hf.isVariety_source.toIsIntegral
  haveI : IsIntegral Xp := hfp.isVariety_source.toIsIntegral
  haveI : IsSeparated sX := hf.isVariety_source.toIsSeparated
  haveI : IsSeparated sXp := hfp.isVariety_source.toIsSeparated
  haveI : X.IsSeparated := ⟨by
    rw [show Limits.terminal.from X = sX ≫ Limits.terminal.from (Spec (.of k)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  haveI : Xp.IsSeparated := ⟨by
    rw [show Limits.terminal.from Xp = sXp ≫ Limits.terminal.from (Spec (.of k)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  obtain ⟨V, Vp, h2V, h2Vp, ι, ⟨p, hp, hV, hpe⟩, -⟩ :=
    IsModificationOf.exists_iso_of_isSmall hf hfp hg
  obtain ⟨ginv, e, he, hψe⟩ := hg.1.exists_isInverse
  have hVd : Dense ((V.compl : Opens X) : Set X) :=
    V.compl.2.dense (nonempty_compl_of_two_le_aux h2V)
  have hVpd : Dense ((Vp.compl : Opens Xp) : Set Xp) :=
    Vp.compl.2.dense (nonempty_compl_of_two_le_aux h2Vp)
  let e' : X.PartialIso Xp := ⟨V.compl, hVd, Vp.compl, hVpd, ι⟩
  have he' : e'.toRationalMap = g := by
    rw [← hp, Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨V.compl, hVd, le_rfl, hV, ?_⟩
    have h0 : X.homOfLE (le_refl V.compl) = 𝟙 _ := by
      rw [← cancel_mono (Scheme.Opens.ι V.compl)]
      simp
    change X.homOfLE (le_refl V.compl) ≫ ι.hom ≫ Scheme.Opens.ι Vp.compl = X.homOfLE hV ≫ p.hom
    rw [hpe, h0, Category.id_comp]
  have hψ' : e'.symm.toRationalMap = ginv := by
    rw [← hψe]
    exact MMP.Positivity.PartialIso.symm_toRationalMap_eq (he'.trans he.symm)
  have hinv' : RationalMap.IsInverse ginv g :=
    RationalMap.IsInverse.symm (⟨e, he, hψe⟩ : RationalMap.IsInverse g ginv)
  have hO : 2 ≤ closedsCodimension (TopologicalSpace.Opens.compl Vp.compl) := by
    rwa [TopologicalSpace.Closeds.compl_compl]
  refine ⟨ginv.transformDivisor D, ?_⟩
  refine RationalMap.IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso hinv' hO
    ι.symm ⟨e'.symm.toPartialMap, hψ', le_rfl, ?_⟩ D
  change Xp.homOfLE (le_refl Vp.compl) ≫ ι.symm.hom ≫ Scheme.Opens.ι V.compl =
    ι.symm.hom ≫ Scheme.Opens.ι V.compl
  have h0 : Xp.homOfLE (le_refl Vp.compl) = 𝟙 _ := by
    rw [← cancel_mono (Scheme.Opens.ι Vp.compl)]
    simp
  rw [h0, Category.id_comp]

section Numerical

variable {k : Type u} [Field k] {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {f : X ⟶ Z}

private theorem rank_eq_one_aux
    (hρ : MMP.Flips.relativePicardNumber sX f = 1) :
    Module.rank ℝ (RelativeNumericalDivisorClasses sX f) = 1 := by
  have h : (Module.rank ℝ (RelativeNumericalDivisorClasses sX f)).toENat = 1 := hρ
  have hlt : Module.rank ℝ (RelativeNumericalDivisorClasses sX f) < Cardinal.aleph0 := by
    by_contra hge
    rw [not_lt] at hge
    have := Cardinal.toENat_eq_top.mpr hge
    rw [h] at this
    exact ENat.one_ne_top this
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
  rw [hn] at h ⊢
  simp at h
  simp [h]

private theorem exists_isContractedBy_aux
    (hρ : MMP.Flips.relativePicardNumber sX f = 1) : ∃ C : ProperCurve sX, C.IsContractedBy f := by
  by_contra h
  push Not at h
  have hr := rank_eq_one_aux hρ
  have htop : relativeNumericallyTrivialDivisors sX f = ⊤ := by
    rw [eq_top_iff]
    intro D _
    rw [mem_relativeNumericallyTrivialDivisors]
    intro C hC
    exact absurd hC (h C)
  have : Subsingleton (RelativeNumericalDivisorClasses sX f) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  rw [rank_subsingleton'] at hr
  exact zero_ne_one hr

private theorem exists_eq_mul_aux
    (hρ : MMP.Flips.relativePicardNumber sX f = 1) {δ : KCartierDivisor ℝ X} {C₀ : ProperCurve sX}
    (hC₀ : C₀.IsContractedBy f) (hδ : (C₀.cycle ℝ).intersectionNumber δ ≠ 0)
    (M : KCartierDivisor ℝ X) :
    ∃ c : ℝ, ∀ C : ProperCurve sX, C.IsContractedBy f →
      (C.cycle ℝ).intersectionNumber M = c * (C.cycle ℝ).intersectionNumber δ := by
  have hr := rank_eq_one_aux hρ
  have hfin : Module.finrank ℝ (RelativeNumericalDivisorClasses sX f) = 1 := by
    rw [Module.finrank, hr]; simp
  have hv : (Submodule.Quotient.mk δ : RelativeNumericalDivisorClasses sX f) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, mem_relativeNumericallyTrivialDivisors] at h
    exact hδ (h C₀ hC₀)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).mp hfin (Submodule.Quotient.mk M)
  refine ⟨c, fun C hC => ?_⟩
  have h1 : M - c • δ ∈ relativeNumericallyTrivialDivisors sX f := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul,
      hc, sub_self]
  rw [mem_relativeNumericallyTrivialDivisors] at h1
  have h := h1 C hC
  simp only [OneCycle.intersectionNumber, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at h ⊢
  linarith

variable [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]

/-- A presentation `D = ∑ rⱼ Lⱼ` computes `D · C = ∑ rⱼ deg_C 𝒪_X(Lⱼ)`. -/
private theorem isRIntersectionNumber_sum_aux (C : ProperCurve sX) {D : RDivisor X} {m : ℕ}
    (r : Fin m → ℝ) (L : Fin m → Divisor X) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    IsRIntersectionNumber k sX D r L C
      (∑ j, r j * ((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℝ)) := by
  choose d hd using fun j => exists_isCartierIntersectionNumber C (L j) (hL j)
  refine ⟨hL, d, hD, hd, Finset.sum_congr rfl fun j _ => ?_⟩
  rw [(hd j).eq_degreeOn]

private theorem exists_cartierDivisor_iso_aux [CompactSpace X] [IsIntegral X] (D : Divisor X)
    (hD : D.IsCartier) :
    ∃ E : X.CartierDivisor, ∀ C : ProperCurve sX,
      (C.cycle ℝ).intersectionNumber (KCartierDivisor.ofCartier ℝ E) =
        (D.degreeOn k sX C.ι C.dim_le hD : ℝ) := by
  haveI := hD.isInvertibleModule_divisorialSheaf
  obtain ⟨E, ⟨e⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf D.divisorialSheaf
  refine ⟨E, fun C => ?_⟩
  rw [OneCycle.intersectionNumber_ofCartier, OneCycle.cartierDegree, OneCycle.degree_cycle]
  exact_mod_cast (degreeOn_eq_of_iso k sX C.ι C.dim_le e).symm

private theorem isRelativelyAmple_of_isRelativelyAmpleCartier_aux [CompactSpace X]
    {Z : Scheme.{u}} {f : X ⟶ Z} {W : Divisor X}
    (hW : IsRelativelyAmpleCartier f W) : W.IsRelativelyAmple f hW.1 := by
  obtain ⟨hWc, hamp⟩ := hW
  have := hWc.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hamp V hV⟩

/-- **`ρ(X/Z) = 1`.** If `-Q` is `f`-ample and `ρ(X/Z) = 1`, every `ℝ`-Cartier divisor `C` is a
multiple of `Q`, up to a numerically `f`-trivial divisor. -/
private theorem exists_isNumericallyTrivialOver_add_smul [CompactSpace X] [IsIntegral X]
    (hρ : MMP.Flips.relativePicardNumber sX f = 1) {Q : RDivisor X}
    (hQ : IsRelativelyAntiAmple f Q) {C : RDivisor X} (hC : IsCartierCombination C) :
    ∃ c : ℝ, IsNumericallyTrivialOver k sX f (C + c • Q) := by
  classical
  obtain ⟨m, r, A, hm, hr, hA, hQA⟩ := hQ
  obtain ⟨m₁, s, M, hM, hCM⟩ := hC
  have hCM' : C = ∑ i, s i • Divisor.toRDivisor (M i) := by
    rw [hCM]; simp only [toRDivisor_eq_mapCoeffs]
  have hAc : ∀ j, (A j).IsCartier := fun j => (hA j).1
  choose E hE using fun i => exists_cartierDivisor_iso_aux (sX := sX) (M i) (hM i)
  choose F hF using fun j => exists_cartierDivisor_iso_aux (sX := sX) (A j) (hAc j)
  set δC : KCartierDivisor ℝ X := ∑ i, s i • KCartierDivisor.ofCartier ℝ (E i) with hδCdef
  set δA : KCartierDivisor ℝ X := ∑ j, r j • KCartierDivisor.ofCartier ℝ (F j) with hδAdef
  have hδC : ∀ C' : ProperCurve sX, (C'.cycle ℝ).intersectionNumber δC =
      ∑ i, s i * ((M i).degreeOn k sX C'.ι C'.dim_le (hM i) : ℝ) := fun C' => by
    simp only [hδCdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hE i C'
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hδA : ∀ C' : ProperCurve sX, (C'.cycle ℝ).intersectionNumber δA =
      ∑ j, r j * ((A j).degreeOn k sX C'.ι C'.dim_le (hAc j) : ℝ) := fun C' => by
    simp only [hδAdef, OneCycle.intersectionNumber, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := hF j C'
    simp only [OneCycle.intersectionNumber] at h
    rw [h]
  have hApos : ∀ C' : ProperCurve sX, C'.IsContractedBy f →
      0 < ∑ j, r j * ((A j).degreeOn k sX C'.ι C'.dim_le (hAc j) : ℝ) := fun C' hC' => by
    obtain ⟨j₀⟩ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine Finset.sum_pos (fun j _ => mul_pos (hr j) ?_) ⟨j₀, Finset.mem_univ _⟩
    haveI := (hAc j).isInvertibleModule_divisorialSheaf
    have := MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy f
      (A j).divisorialSheaf (isRelativelyAmple_of_isRelativelyAmpleCartier_aux (hA j)) C' hC'
    exact_mod_cast this
  obtain ⟨C₀, hC₀⟩ := exists_isContractedBy_aux hρ
  obtain ⟨c₀, hc₀⟩ := exists_eq_mul_aux hρ hC₀ (δ := δA)
    (by rw [hδA]; exact (hApos C₀ hC₀).ne') δC
  refine ⟨c₀, ?_⟩
  set W : RDivisor X := ∑ j, r j • Divisor.toRDivisor (A j) with hW
  have hQW : Q = -W := by rw [← hQA, neg_neg]
  have hN : C + c₀ • Q = (1 : ℝ) • C + (-c₀) • W := by
    rw [hQW]; simp
  rw [hN]
  have hx : ∀ C' : ProperCurve sX, IsRIntersectionNumber k sX ((1 : ℝ) • C + (-c₀) • W)
      (Fin.append ((1 : ℝ) • s) ((-c₀) • r)) (Fin.append M A) C'
      (1 * ∑ i, s i * ((M i).degreeOn k sX C'.ι C'.dim_le (hM i) : ℝ) +
        (-c₀) * ∑ j, r j * ((A j).degreeOn k sX C'.ι C'.dim_le (hAc j) : ℝ)) := fun C' =>
    (IsRIntersectionNumber.eq_and_linear k sX C').2 C W s M r A _ _ 1 (-c₀)
      (isRIntersectionNumber_sum_aux C' s M hM hCM') (isRIntersectionNumber_sum_aux C' r A hAc rfl)
  have hcart : IsCartierCombination ((1 : ℝ) • C + (-c₀) • W) := by
    obtain ⟨hL, d, hD, -, -⟩ := hx C₀
    exact ⟨_, _, _, hL, by simp_rw [← toRDivisor_eq_mapCoeffs]; exact hD⟩
  refine ⟨hcart, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
    fun C' hC' m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h1 h2 => ?_⟩
  have h0 : IsRIntersectionNumber k sX (0 : RDivisor X) (Fin.elim0 : Fin 0 → ℝ) Fin.elim0
      C' 0 := ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  rw [(IsRIntersectionNumber.eq_and_linear k sX C').1 _ _ _ _ _ _ _ h1 (hx C'),
    (IsRIntersectionNumber.eq_and_linear k sX C').1 _ _ _ _ _ _ _ h2 h0, ← hδC, ← hδA,
    hc₀ C' hC']
  ring

end Numerical

section CartierCombination

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]

private theorem isCartierCombination_add_aux {D₁ D₂ : RDivisor X}
    (h₁ : IsCartierCombination D₁) (h₂ : IsCartierCombination D₂) :
    IsCartierCombination (D₁ + D₂) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h₁
  obtain ⟨m', r', L', hL', rfl⟩ := h₂
  refine ⟨m + m', Fin.append r r', Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem isCartierCombination_zero_aux : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, fun _ => 0, fun _ => 0, fun j => j.elim0, by simp⟩

private theorem isCartierCombination_smul_aux (c : ℝ) {D : RDivisor X}
    (h : IsCartierCombination D) : IsCartierCombination (c • D) := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  refine ⟨m, fun j => c * r j, L, hL, ?_⟩
  simp only [Finset.smul_sum, smul_smul]

private theorem isCartierCombination_sum_aux {ι : Type*} (s : Finset ι) (D : ι → RDivisor X)
    (h : ∀ i ∈ s, IsCartierCombination (D i)) : IsCartierCombination (∑ i ∈ s, D i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => isCartierCombination_add_aux ha hb)
    isCartierCombination_zero_aux h

private theorem isCartierCombination_toRDivisor_aux {L : Divisor X} (h : L.IsCartier) :
    IsCartierCombination (Divisor.toRDivisor L) :=
  ⟨1, fun _ => 1, fun _ => L, fun _ => h, by simp [toRDivisor_eq_mapCoeffs]⟩

end CartierCombination

/-- **The flipped variety is `ℚ`-factorial.** Let `f : X ⟶ Z` be a flipping contraction of the lc
log pair `(X, Δ)` over `ℂ`, with `X` and `Z` projective, and `(f⁺, g)` a flip of `f` with
`f⁺ : X⁺ ⟶ Z`. If `(X, Δ₀)` is Kawamata log terminal for some `ℝ`-divisor `Δ₀`, then `X⁺` is
`ℚ`-factorial. -/
@[mmp "lem_bcv_flip_iii"]
public theorem IsFlipOfPair.isQFactorial {X Z X' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sX' : X' ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian X'] [IsNormal X']
    [CompactSpace X'] {n : ℕ} {K : Divisor X} {Δ : RDivisor X} {f : X ⟶ Z} {fp : X' ⟶ Z}
    {g : X.RationalMap X'} (hg : IsFlipOfPair sX sZ sX' n K Δ f fp g)
    (hX : Mori.IsProjectiveVariety ℂ sX) (hZ : Mori.IsProjectiveVariety ℂ sZ) {Δ₀ : RDivisor X}
    (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) :
    MMP.Fourfold.IsQFactorial sX' := by
  classical
  have hfc := hg.isFlippingContraction
  have hfl := hg.isFlip
  have hf : IsSmall ℂ sZ sX f := hfc.isSmall
  have hfp : IsSmall ℂ sZ sX' fp := hfl.isSmall
  have hmod : IsModificationOf f fp g := hfl.isModificationOf
  have hZn := hfc.isNormalVariety_target
  haveI : IsIntegral X' := hfl.isNormalVariety_flip.1.toIsIntegral
  haveI : IsIntegral Z := hf.isVariety_target.toIsIntegral
  haveI : LocallyOfFiniteType sZ := hZn.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : IsNormal Z := hZn.2
  haveI : QuasiCompact sX := quasiCompact_of_compactSpace sX
  haveI : QuasiCompact sZ := hZn.1.toQuasiCompact
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  have hπ : IsProjectiveSetting ℂ sX sZ f :=
    ⟨inferInstance, inferInstance, hX, hZ, hf.comp_eq⟩
  have hbf : IsBirationalMorphism f := hf.surjective_and_isBirational.2
  haveI : IsDominant f := hbf.isDominant
  haveI : IsDominant fp :=
    (show IsBirationalMorphism fp from hfp.surjective_and_isBirational.2).isDominant
  refine ⟨hfl.isNormalVariety_flip, fun B => ?_⟩
  have hBc : IsCartierCombination (Divisor.toRDivisor B) := by
    obtain ⟨C, hC⟩ := exists_transformDivisor_eq_aux hf hfp hmod (Divisor.toRDivisor B)
    have hCc : IsCartierCombination C := hfc.isQFactorial.isCartierCombination C
    obtain ⟨c, hcN⟩ := exists_isNumericallyTrivialOver_add_smul hfc.relativePicardNumber_eq_one
      hfc.isRelativelyAntiAmple hCc
    obtain ⟨D, G, m, cs, ψ, hG, hNeq⟩ :=
      IsNumericallyTrivialOver.exists_isRCartierPullback_add_sum_smul_principalDivisor hπ hZn
        hf.toIsContraction hfc.relativePicardNumber_eq_one hfc.isLogCanonical hΔ₀
        hfc.isRelativelyAntiAmple hcN
    have hχ : ∀ i, ∃ (χ : (RationalFunctions Z)ˣ) (h : ∀ W : irreducibleComponents X,
        f (componentGenericPoint X W) ∉ (principalDivisor χ).supp),
        pullbackRationalFunction f χ h = ψ i := fun i =>
      MMP.Fourfold.exists_pullbackRationalFunction_eq hbf (ψ i)
    choose χ hχf hχψ using hχ
    have hχp : ∀ i, ∀ W : irreducibleComponents X',
        fp (componentGenericPoint X' W) ∉ (principalDivisor (χ i)).supp := fun i =>
      MMP.Threefold.Resolution.map_componentGenericPoint_notMem_supp_of_isDominant' fp
        (principalDivisor (χ i))
    obtain ⟨m', r', L, L₁, hLc, hD, hpb, hGeq⟩ := hG
    choose hB₁ hpb₁ using hpb
    choose L₂ hL₂ using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant fp (hLc j)
    have hG' : IsRCartierPullback fp D (∑ j, r' j • Divisor.toRDivisor (L₂ j)) :=
      ⟨m', r', L, L₂, hLc, hD, fun j => ⟨_, hL₂ j⟩, rfl⟩
    have hG : IsRCartierPullback f D G := ⟨m', r', L, L₁, hLc, hD, fun j => ⟨hB₁ j, hpb₁ j⟩, hGeq⟩
    have hT := IsModificationOf.transformDivisor_add_sum_smul_principalDivisor hf hfp hmod hG hG'
      Finset.univ cs χ ψ (fun i => pullbackRationalFunction fp (χ i) (hχp i))
      (fun i => ⟨hχf i, hχψ i⟩) (fun i => ⟨hχp i, rfl⟩)
    rw [← hNeq] at hT
    have hsm : RationalMap.transformDivisor g (c • (Divisor.toRDivisor K + Δ)) =
        c • RationalMap.transformDivisor g (Divisor.toRDivisor K + Δ) :=
      (RationalMap.transformDivisorₗ ℝ g).map_smul c _
    rw [map_add, hC, hsm] at hT
    have hBeq : Divisor.toRDivisor B =
        (∑ j, r' j • Divisor.toRDivisor (L₂ j)) +
          ∑ i, cs i • Divisor.toRDivisor (principalDivisor (pullbackRationalFunction fp (χ i)
            (hχp i))) +
          (-c) • RationalMap.transformDivisor g (Divisor.toRDivisor K + Δ) := by
      rw [neg_smul, ← sub_eq_add_neg, eq_sub_iff_add_eq, hT]
    rw [hBeq]
    refine isCartierCombination_add_aux (isCartierCombination_add_aux ?_ ?_)
      (isCartierCombination_smul_aux _ hfl.isCartierCombination_transform)
    · exact isCartierCombination_sum_aux _ _ fun j _ => isCartierCombination_smul_aux _
        (isCartierCombination_toRDivisor_aux ((hL₂ j).isCartier (hLc j)))
    · exact isCartierCombination_sum_aux _ _ fun i _ => isCartierCombination_smul_aux _
        (isCartierCombination_toRDivisor_aux (Divisor.isCartier_principalDivisor _))
  obtain ⟨m, hm, hmB⟩ := hBc.exists_pos_nsmul_isCartier
  exact ⟨m, hm, by rwa [natCast_zsmul]⟩

end MMP.BCHM
