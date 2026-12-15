module
public import MMP.AlgebraicGeometry.Intersection.CurveLiftProperSurjection
public import MMP.AlgebraicGeometry.Divisor.Birational.NumericallyTrivialPullbacks
public import MMP.AlgebraicGeometry.Singularities.LogResolution.AntiAmpleCommonResolution

/-!
# Push-forward of a numerically trivial divisor along a birational contraction

Let $\pi \colon X \to U$ and $\pi_Y \colon Y \to U$ be projective morphisms of normal
quasi-projective complex varieties and $\varphi \colon X \dashrightarrow Y$ a birational
contraction over $U$. If $N$ is an $\mathbb{R}$-Cartier divisor on $X$ with $N \equiv_U 0$ and the
push-forward $\varphi_* N$ is $\mathbb{R}$-Cartier, then $\varphi_* N \equiv_U 0$.

On a common resolution $(W, p, q)$ of $\varphi$ one has $p^* N = q^* \varphi_* N$. A curve
$C \subseteq Y$ contracted over $U$ lifts to a curve $C' \subseteq W$ with $q(C') = C$; by the
projection formula $q^* \varphi_* N \cdot C' = d (\varphi_* N \cdot C)$ with $d \geq 1$, while
$p^* N \cdot C' = 0$ because $p(C')$ is contracted over $U$ and $N \equiv_U 0$. Hence
$\varphi_* N \cdot C = 0$.

## Main results

* `IsBirationalContractionOver.isWeilNumericallyEquivalentOver_transformDivisor`: $N \equiv_U 0$
  and $\varphi_* N$ $\mathbb{R}$-Cartier imply $\varphi_* N \equiv_U 0$.

## Implementation notes

The push-forward $\varphi_* N$ is the birational transform `Mori.RationalMap.transformDivisor`,
and $\equiv_U 0$ is `Flips.IsWeilNumericallyEquivalentOver` against `0`, which contains the
$\mathbb{R}$-Cartier condition on $N$. The varieties are schemes over
$\operatorname{Spec} \mathbb{C}$ through their structure morphisms, and the two projective
morphisms to $U$ commute with these. Normality of $U$ is not needed and is not assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- A Cartier divisor with a pull-back has a Cartier pull-back. -/
private theorem isCartier_of_isPullback {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsNormal S]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace S] [CompactSpace X] [IsIntegral S]
    {g : S ⟶ X} {B : Divisor X} (hBc : B.IsCartier)
    {hB : ∀ Z : irreducibleComponents S, g (componentGenericPoint S Z) ∉ B.supp}
    {B' : Divisor S} (h : B.IsPullback g hB B') : B'.IsCartier := by
  rw [← h.pullback_eq hBc]
  exact hBc.isCartier_pullback g hB

/-- The intersection number of an invertible sheaf with a projective curve is its degree
along the curve. -/
private theorem lineBundleCurveIntersection_eq_degreeOn' {k : Type u} [Field k] {S : Scheme.{u}}
    {sS : S ⟶ Spec (.of k)} [QuasiCompact sS] (L : S.Modules)
    [hL : Stacks.Ample.IsInvertibleModule S L] (C : ProperCurve sS)
    (hC : IsProjectiveMorphism (C.ι ≫ sS)) :
    MMP.Resolution.lineBundleCurveIntersection L C = MMP.Mori.degreeOn k sS C.ι C.dim_le L := by
  have : SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L := hL
  have hcurve : AlgebraicGeometry.IsCurve k (C.ι ≫ sS) :=
    { toIsIntegral := inferInstance
      toIsSeparated := inferInstance
      toLocallyOfFiniteType := inferInstance
      toQuasiCompact := inferInstance
      topologicalKrullDim_eq_one := C.dim_eq }
  have : AlgebraicGeometry.IsProjectiveVariety k (C.ι ≫ sS) :=
    { toIsVariety := hcurve.toIsVariety
      isProjective := hC }
  have : Stacks.Ample.IsInvertibleModule C.scheme
      ((Scheme.Modules.pullback C.ι).obj L) :=
    MMP.Mori.isInvertible_pullback_obj C.ι _
  unfold MMP.Resolution.lineBundleCurveIntersection
  rw [MMP.Resolution.degree_eq_invertibleCurveDegree (C.ι ≫ sS) _ C.dim_le,
    ← MMP.Mori.degreeOn_eq_invertibleCurveDegree]

/-- **Degree of a pulled-back Cartier divisor on a curve.** Let `g : S ⟶ X` be a morphism of normal
varieties, `B` a Cartier divisor on `X` with pull-back `B'`, and `C ⊆ S` a projective curve. If `C`
is contracted by `g` then `(B' · C) = 0`; otherwise `(B' · C) = r (B · Γ)` for the projective curve
`Γ = g(C)`, where `r > 0` is the residue field degree, independent of `B`. -/
private theorem degreeOn_pullback' {k : Type u} [Field k] {S X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (sS : S ⟶ Spec (.of k)) (g : S ⟶ X) (hs : g ≫ sX = sS)
    [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sS]
    [IsNormal S] [IsNormal X] [IsLocallyNoetherian S] [IsLocallyNoetherian X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S]
    (B : Divisor X) (hBc : B.IsCartier)
    (hB : ∀ Z : irreducibleComponents S, g (componentGenericPoint S Z) ∉ B.supp)
    (B' : Divisor S) (hB' : B.IsPullback g hB B') (hB'c : B'.IsCartier)
    (C : ProperCurve sS) (hC : IsProjectiveMorphism (C.ι ≫ sS)) :
    (C.IsContractedBy g → B'.degreeOn k sS C.ι C.dim_le hB'c = 0) ∧
    (¬ C.IsContractedBy g → Stacks.HProjective.IsQuasiProjective sX →
      ∃ Γ : ProperCurve sX, Γ.point = g C.point ∧
        closure ({Γ.point} : Set X) = g '' closure ({C.point} : Set S) ∧
        IsProjectiveMorphism (Γ.ι ≫ sX) ∧ 0 < residueFieldDegree g C.point ∧
        B'.degreeOn k sS C.ι C.dim_le hB'c =
          (residueFieldDegree g C.point : ℤ) * B.degreeOn k sX Γ.ι Γ.dim_le hBc) := by
  subst hs
  have : QuasiCompact sX := AlgebraicGeometry.IsVariety.toQuasiCompact
  have : QuasiCompact (g ≫ sX) := AlgebraicGeometry.IsVariety.toQuasiCompact
  have : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have : LocallyOfFiniteType (g ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  have hinv := hBc.isInvertibleModule_divisorialSheaf
  have hinv' := hB'c.isInvertibleModule_divisorialSheaf
  have e := hB'.divisorialSheafIso (hBc := hBc)
  have hdeg : B'.degreeOn k (g ≫ sX) C.ι C.dim_le hB'c =
      MMP.Resolution.lineBundleCurveIntersection
        ((Scheme.Modules.pullback g).obj B.divisorialSheaf) C := by
    have : Stacks.Ample.IsInvertibleModule S ((Scheme.Modules.pullback g).obj B.divisorialSheaf) :=
      MMP.Mori.isInvertible_pullback_obj g _
    rw [lineBundleCurveIntersection_eq_degreeOn' _ C hC]
    unfold Divisor.degreeOn
    exact MMP.Mori.degreeOn_eq_of_iso k (g ≫ sX) C.ι C.dim_le e
  obtain ⟨h1, h2⟩ := MMP.Resolution.lineBundleCurveIntersection_pullback (sX' := g ≫ sX) g rfl
    B.divisorialSheaf C hC
  refine ⟨fun hc => hdeg.trans (h1 hc), fun hnc hqp => ?_⟩
  obtain ⟨hΓ, hcl, hΓp, hfin, hval⟩ := h2 hnc hqp
  have hpos : 0 < residueFieldDegree g C.point := by
    unfold residueFieldDegree
    letI := (g.residueFieldMap C.point).hom.toAlgebra
    haveI := hfin
    exact Module.finrank_pos
  refine ⟨⟨g C.point, hΓ⟩, rfl, hcl, hΓp, hpos, ?_⟩
  rw [hdeg, hval,
    lineBundleCurveIntersection_eq_degreeOn' _ (⟨g C.point, hΓ⟩ : ProperCurve sX) hΓp]
  rfl

/-- A presentation of an `ℝ`-Cartier divisor by Cartier divisors has an intersection number with
every proper curve. -/
private theorem isRIntersectionNumber_of_presentation {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (D : RDivisor X) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X)
    (hL : ∀ j, (L j).IsCartier) (hD : D = ∑ j, r j • Divisor.toRDivisor (L j))
    (C : ProperCurve sX) :
    IsRIntersectionNumber k sX D r L C
      (∑ j, r j * (((L j).degreeOn k sX C.ι C.dim_le (hL j) : ℤ) : ℝ)) :=
  ⟨hL, fun j => (L j).degreeOn k sX C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- **Intersection numbers of a pull-back with a curve.** Let `g : S ⟶ X` be a morphism of normal
varieties, `G` a pull-back of `D` and `C ⊆ S` a proper curve. If `C` is contracted by `g`, every
intersection number `G · C` vanishes. Otherwise, if `X` is quasi-projective, `G · C = e (D · Γ)`
for the curve `Γ = g(C)` and a positive natural number `e`. -/
private theorem isRIntersectionNumber_pullback {k : Type u} [Field k] {S X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sS : S ⟶ Spec (.of k)} (g : S ⟶ X) (hs : g ≫ sX = sS)
    [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sS] [IsNormal S]
    [IsNormal X] [IsLocallyNoetherian S] [IsLocallyNoetherian X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S] {D : RDivisor X} {G : RDivisor S}
    (h : IsRCartierPullback g D G) (C : ProperCurve sS) :
    (C.IsContractedBy g → ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor S) (x : ℝ),
      IsRIntersectionNumber k sS G r L C x → x = 0) ∧
    (¬ C.IsContractedBy g → Stacks.HProjective.IsQuasiProjective sX →
      ∃ Γ : ProperCurve sX, Γ.point = g C.point ∧
        closure ({Γ.point} : Set X) = g '' closure ({C.point} : Set S) ∧
        ∃ (e : ℕ), 0 < e ∧ ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x' : ℝ),
          IsRIntersectionNumber k sX D r L Γ x' ∧
          ∀ (m' : ℕ) (r' : Fin m' → ℝ) (L' : Fin m' → Divisor S) (x : ℝ),
            IsRIntersectionNumber k sS G r' L' C x → x = e * x') := by
  have : QuasiCompact sX := AlgebraicGeometry.IsVariety.toQuasiCompact
  have : QuasiCompact sS := AlgebraicGeometry.IsVariety.toQuasiCompact
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := h
  choose hB hpull using hpb
  have hL'c : ∀ j, (L' j).IsCartier := fun j => isCartier_of_isPullback (hL j) (hpull j)
  have hC : IsProjectiveMorphism (C.ι ≫ sS) :=
    MMP.isProjectiveMorphism_of_isProper_of_dim_le_one (C.ι ≫ sS) C.dim_le
  have hdp := fun j =>
    degreeOn_pullback' sX sS g hs (L j) (hL j) (hB j) (L' j) (hpull j) (hL'c j) C hC
  have hx₀ := isRIntersectionNumber_of_presentation (sX := sS) G r L' hL'c hG C
  refine ⟨fun hc m' r' L'' x hx => ?_, fun hnc hqp => ?_⟩
  · have := (IsRIntersectionNumber.eq_and_linear k sS C).1 G r L' r' L'' _ x hx₀ hx
    rw [← this]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hdp j).1 hc]
    simp
  · have hB0 : ∀ Z : irreducibleComponents S,
        g (componentGenericPoint S Z) ∉ (0 : Divisor X).supp := fun Z => by
      simp only [DivisorWithCoeffs.supp, Finsupp.support_zero, Finset.sup_empty]
      exact fun h => h
    have hp0 := Divisor.isPullback_pullback (f := g) (Divisor.isCartier_zero (X := X)) hB0
    obtain ⟨Γ, hΓpt, hΓcl, -, hpos, -⟩ :=
      (degreeOn_pullback' sX sS g hs 0 Divisor.isCartier_zero hB0 _ hp0
        (isCartier_of_isPullback Divisor.isCartier_zero hp0) C hC).2 hnc hqp
    have hdj : ∀ j, (L' j).degreeOn k sS C.ι C.dim_le (hL'c j) =
        (residueFieldDegree g C.point : ℤ) * (L j).degreeOn k sX Γ.ι Γ.dim_le (hL j) :=
      fun j => by
        obtain ⟨Γj, hpt, -, -, -, hd⟩ := (hdp j).2 hnc hqp
        obtain rfl : Γj = Γ := ProperCurve.ext (hpt.trans hΓpt.symm)
        exact hd
    refine ⟨Γ, hΓpt, hΓcl, residueFieldDegree g C.point, hpos, m, r, L, _,
      isRIntersectionNumber_of_presentation (sX := sX) D r L hL hD Γ,
      fun m' r' L'' x hx => ?_⟩
    have := (IsRIntersectionNumber.eq_and_linear k sS C).1 G r L' r' L'' _ x hx₀ hx
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdj j]
    push_cast
    ring

/-- A real Cartier combination pulls back along a dominant morphism of normal varieties. -/
private theorem exists_isRCartierPullback_of_isCartierCombination {S X : Scheme.{u}}
    [IsLocallyNoetherian S] [IsNormal S] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace S]
    [IsIntegral S] [IsIntegral X] (g : S ⟶ X) [IsDominant g] {D : RDivisor X}
    (hD : IsCartierCombination D) : ∃ G : RDivisor S, IsRCartierPullback g D G := by
  obtain ⟨m, r, L, hL, hDeq⟩ := hD
  choose L' hL' using fun j => (hL j).exists_isPullback
    (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant g (L j))
  exact ⟨∑ j, r j • Divisor.toRDivisor (L' j), m, r, L, L', hL,
    by simpa only [toRDivisor_eq_mapCoeffs] using hDeq, fun j => ⟨_, hL' j⟩, rfl⟩

/-- A pull-back of an `ℝ`-Cartier divisor is a real combination of Cartier divisors. -/
private theorem exists_presentation_of_isRCartierPullback {S X : Scheme.{u}}
    [IsLocallyNoetherian S] [IsNormal S] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S] {g : S ⟶ X} {D : RDivisor X} {G : RDivisor S}
    (h : IsRCartierPullback g D G) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor S), (∀ j, (L j).IsCartier) ∧
      G = ∑ j, r j • Divisor.toRDivisor (L j) := by
  obtain ⟨m, r, L, L', hL, -, hpb, hG⟩ := h
  choose hB hpull using hpb
  exact ⟨m, r, L', fun j => isCartier_of_isPullback (hL j) (hpull j), hG⟩

end Aux

/-- **Push-forward of a numerically trivial divisor.** Let `π : X ⟶ U` and `πY : Y ⟶ U` be
projective morphisms of normal quasi-projective complex varieties and `φ : X ⤏ Y` a birational
contraction over `U`. If `N` is an `ℝ`-Cartier divisor on `X` with `N ≡_U 0` such that `φ_* N`
is `ℝ`-Cartier, then `φ_* N ≡_U 0`. -/
@[mmp "lem_bcv_model_pushforward_numerically_trivial"]
public theorem IsBirationalContractionOver.isWeilNumericallyEquivalentOver_transformDivisor
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y]
    (hXq : Mori.IsQuasiProjectiveVariety ℂ sX) (hYq : Mori.IsQuasiProjectiveVariety ℂ sY)
    (hUq : Mori.IsQuasiProjectiveVariety ℂ sU)
    {π : X ⟶ U} {πY : Y ⟶ U} (hπs : π ≫ sU = sX) (hπYs : πY ≫ sU = sY)
    {φ : X.RationalMap Y} (hφ : IsBirationalContractionOver π πY φ)
    {N : RDivisor X} (hN : IsWeilNumericallyEquivalentOver ℂ sX π N 0)
    (hφN : IsCartierCombination (RationalMap.transformDivisor φ N)) :
    IsWeilNumericallyEquivalentOver ℂ sY πY (RationalMap.transformDivisor φ N) 0 := by
  classical
  have hXv : AlgebraicGeometry.IsVariety ℂ sX := ((isQuasiProjectiveVariety_iff ℂ sX).1 hXq).1
  have hYv : AlgebraicGeometry.IsVariety ℂ sY := ((isQuasiProjectiveVariety_iff ℂ sY).1 hYq).1
  have hUv : AlgebraicGeometry.IsVariety ℂ sU := ((isQuasiProjectiveVariety_iff ℂ sU).1 hUq).1
  have hX : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hY : IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety ℂ sU := hUq
  haveI : U.IsSeparated := by
    haveI := hUv.toIsSeparated
    constructor
    rw [← CategoryTheory.Limits.terminal.comp_from sU]
    infer_instance
  obtain ⟨W, p, q, hpq, -, hWln, hWn, hWc, F, -, -, -, -⟩ :=
    MMP.Mori.RationalMap.IsBirational.exists_isCommonResolution_isRelativelyAmpleCartier_neg sU
      hX hY hφ.isGrothendieckProjective hφ.isGrothendieckProjective_target hπs hπYs
      hφ.isBirational hφ.isOver
  haveI := hWln
  haveI := hWn
  haveI := hWc
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : Surjective q := ⟨fun y => by
    have h1 : Set.range q = Set.univ :=
      (q.isClosedMap.isClosed_range.closure_eq).symm.trans (q.denseRange.closure_range)
    have h2 : y ∈ Set.range q := by rw [h1]; exact Set.mem_univ y
    exact h2⟩
  haveI : AlgebraicGeometry.IsVariety ℂ sX := hXv
  haveI : AlgebraicGeometry.IsVariety ℂ sY := hYv
  haveI : AlgebraicGeometry.IsVariety ℂ (p ≫ sX) := hW.1
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hW' : IsNormalVariety ℂ (q ≫ sY) := by rw [hqY]; exact hW
  haveI : AlgebraicGeometry.IsVariety ℂ (q ≫ sY) := hW'.1
  haveI : QuasiCompact (q ≫ sY) := hW'.1.toQuasiCompact
  have hπpq : p ≫ π = q ≫ πY := hpq.comp_eq_comp_of_isOver hφ.isOver
  have hqpX : Stacks.HProjective.IsQuasiProjective sX := hXq.isQuasiProjective
  have hqpY : Stacks.HProjective.IsQuasiProjective sY := hYq.isQuasiProjective
  have hN' : IsNumericallyTrivialOver ℂ sX π N := by
    have h : IsNumericallyTrivialOver ℂ sX π (N - 0) := hN
    rwa [sub_zero] at h
  have h0 : ∀ {T : Scheme.{0}} {sT : T ⟶ Spec (.of ℂ)} [QuasiCompact sT] [IsLocallyNoetherian T]
      [IsNormal T] (C : ProperCurve sT), IsRIntersectionNumber ℂ sT (0 : RDivisor T)
        (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Divisor T) C 0 :=
    fun C => ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  obtain ⟨Np, hNp⟩ := exists_isRCartierPullback_of_isCartierCombination p hN'.1
  obtain ⟨Nq, hNq⟩ := exists_isRCartierPullback_of_isCartierCombination q hφN
  obtain rfl : Np = Nq :=
    IsBirationalContractionOver.isRCartierPullback_eq_of_numericallyTrivial hX hXq hY hφ hpq hN
      hNp hNq
  obtain ⟨mq, rq, Lq, hLq, eq⟩ := exists_presentation_of_isRCartierPullback hNq
  have hCC : IsCartierCombination (RationalMap.transformDivisor φ N - 0) := by
    rwa [sub_zero]
  refine ⟨hCC, ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩,
    fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h1 h2 => ?_⟩
  rw [(IsRIntersectionNumber.eq_and_linear ℂ sY C).1 0 r₂ L₂ Fin.elim0 Fin.elim0 x₂ 0 h2 (h0 C)]
  rw [sub_zero] at h1
  obtain ⟨C', hC'pt⟩ := ProperCurve.exists_lift_of_surjective (sW := q ≫ sY) q rfl C
  have hnc : ¬ C'.IsContractedBy q := by
    intro hc
    refine ProperCurve.not_isProperCurve_of_forall_eq q C' (y := q C'.point) (fun z => ?_) ?_
    · exact hc _ (C'.range_ι ▸ ⟨z, rfl⟩)
    · rw [hC'pt]; exact C.isProperCurve
  have hC'U : ∀ z ∈ closure ({C'.point} : Set W), π (p z) = π (p C'.point) := by
    intro z hz
    have h1 : π (p z) = πY (q z) := by
      rw [← Scheme.Hom.comp_apply, hπpq, Scheme.Hom.comp_apply]
    have h2 : π (p C'.point) = πY (q C'.point) := by
      rw [← Scheme.Hom.comp_apply, hπpq, Scheme.Hom.comp_apply]
    have hqz : q z ∈ closure ({C.point} : Set Y) := by
      have := image_closure_subset_closure_image q.continuous ⟨z, hz, rfl⟩
      simpa [Set.image_singleton, hC'pt] using this
    rw [h1, h2, hC'pt]
    exact hC _ hqz
  have hxG := isRIntersectionNumber_of_presentation (sX := q ≫ sY) Np rq Lq hLq eq C'
  obtain ⟨Γ, hΓpt, -, e, he, m, r, L, x', hx', hxe⟩ :=
    (isRIntersectionNumber_pullback q rfl hNq C').2 hnc hqpY
  have hΓC : Γ = C := ProperCurve.ext (hΓpt.trans hC'pt)
  rw [hΓC] at hx'
  have hx'x₁ : x' = x₁ := (IsRIntersectionNumber.eq_and_linear ℂ sY C).1 _ r L r₁ L₁ x' x₁ hx' h1
  have hG := hxe _ _ _ _ hxG
  rw [hx'x₁] at hG
  have hG0 : (∑ j, rq j * (((Lq j).degreeOn ℂ (q ≫ sY) C'.ι C'.dim_le (hLq j) : ℤ) : ℝ)) = 0 := by
    by_cases hcp : C'.IsContractedBy p
    · exact (isRIntersectionNumber_pullback p hqY.symm hNp C').1 hcp _ _ _ _ hxG
    · obtain ⟨Γ', hΓ'pt, hΓ'cl, e', he', m', r', L', x'', hx'', hxe'⟩ :=
        (isRIntersectionNumber_pullback p hqY.symm hNp C').2 hcp hqpX
      have hΓc : Γ'.IsContractedBy π := by
        intro y hy
        rw [hΓ'cl] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        rw [hΓ'pt]
        exact hC'U z hz
      have hx''0 : x'' = 0 := hN'.2.2 Γ' hΓc m' r' L' x'' 0 Fin.elim0 Fin.elim0 0 hx'' (h0 Γ')
      rw [hxe' _ _ _ _ hxG, hx''0, mul_zero]
  rw [hG0] at hG
  exact (mul_eq_zero.1 hG.symm).resolve_left (by exact_mod_cast he.ne')

end MMP.BCHM.RationalMap
