module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolution
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyDefs
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalOntoNormal
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Divisor.ExceptionalNullDivisor
public import MMP.AlgebraicGeometry.Resolution.OrderReduction.EmptyEntriesInert
public import MMP.AlgebraicGeometry.Curves.ProperCurveProjective
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleContractedCurve
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant

/-!
# Fibres of a common resolution away from the support of `p^*D₁ - q^*D₂`

Let `U` be a normal projective variety over a field `k`, `π_i : Y_i ⟶ U` (`i = 1, 2`)
projective morphisms of normal varieties, `χ : Y₁ ⤏ Y₂` a birational map over `U` and
`(W, p, q)` a common resolution of `χ` with `W` smooth. Let `D₁` be an `ℝ`-Cartier divisor on
`Y₁` and `D₂` an `ℝ`-Cartier divisor on `Y₂` which is ample over `U`. If a closed point `x` of
`Y₁` lies outside `p(Supp(p^*D₁ - q^*D₂))`, then `q(p⁻¹(x))` is a single point.

## Main results

* `Mori.IsCommonResolution.exists_image_preimage_singleton_eq_singleton`: `q(p⁻¹(x))` is a single
  point.

## Implementation notes

The pull-backs `p^*D₁` and `q^*D₂` are `ℝ`-divisors `pD₁`, `qD₂` on `W` with
`Flips.IsRCartierPullback p D₁ pD₁` and `Flips.IsRCartierPullback q D₂ qD₂`; the existence of such
a pull-back records that `D₁` is `ℝ`-Cartier, and the relative ampleness of `D₂`
(`Flips.IsRelativelyAmple π₂ D₂`) records that `D₂` is. The smoothness of `W` is that of its
structure morphism `p ≫ s₁`, where `s₁ : Y₁ ⟶ Spec k` is the structure morphism of `Y₁`. That `χ`
is birational follows from the common resolution (`χ = q ∘ p⁻¹` with `p`, `q` birational) and is
not a separate hypothesis; that it is a map over `U` is `Flips.RationalMap.IsOver π₁ π₂ χ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

section Aux

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- A Cartier divisor with a pull-back has a Cartier pull-back. -/
private theorem isCartier_of_isPullback {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsNormal S]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace S] [CompactSpace X] [IsIntegral S]
    {g : S ⟶ X}
    {B : Divisor X}
    (hBc : B.IsCartier)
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

/-- **Degree of a pulled-back Cartier divisor on a curve.** -/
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

/-- **Intersection numbers of a pull-back with a curve.** -/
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

end Aux

section Positivity

variable {k : Type u} [Field k] {Y U : Scheme.{u}} [CompactSpace Y] [IsLocallyNoetherian Y]
  [IsNormal Y] {sY : Y ⟶ Spec (.of k)} [QuasiCompact sY] (π : Y ⟶ U)

/-- An `f`-ample Cartier divisor is ample over an affine neighbourhood of every point. -/
private theorem isRelativelyAmple_of_isRelativelyAmpleCartier' {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier π W) : W.IsRelativelyAmple π hW.1 := by
  obtain ⟨hWc, hamp⟩ := hW
  have := hWc.isInvertibleModule_divisorialSheaf
  intro y
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ y)
  exact ⟨V, hV, hyV, hamp V hV⟩

/-- A relatively ample Cartier divisor has positive degree on every contracted curve. -/
private theorem degreeOn_pos_of_isRelativelyAmpleCartier' {W : Divisor Y}
    (hW : IsRelativelyAmpleCartier π W) (C : ProperCurve sY) (hC : C.IsContractedBy π) :
    (0 : ℝ) < (W.degreeOn k sY C.ι C.dim_le hW.1 : ℝ) := by
  haveI := hW.1.isInvertibleModule_divisorialSheaf
  exact_mod_cast MMP.Threefold.Resolution.degreeOn_pos_of_isRelativelyAmple_of_isContractedBy π
    W.divisorialSheaf (isRelativelyAmple_of_isRelativelyAmpleCartier' π hW) C hC

end Positivity

/-- A pull-back of a relatively ample `ℝ`-Cartier divisor `H` along `g` has positive intersection
number with every proper curve contracted by `g ≫ πX` but not by `g`. -/
private theorem isRIntersectionNumber_pullback_pos {k : Type u} [Field k] {S X T : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sS : S ⟶ Spec (.of k)} (g : S ⟶ X) (hs : g ≫ sX = sS)
    [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sS] [IsNormal S]
    [IsNormal X] [IsLocallyNoetherian S] [IsLocallyNoetherian X] [CompactSpace S]
    [CompactSpace X] [IsIntegral S] (πX : X ⟶ T) {H : RDivisor X} {G : RDivisor S}
    (hG : IsRCartierPullback g H G) (hH : IsRelativelyAmple πX H)
    (hq : Stacks.HProjective.IsQuasiProjective sX)
    (C : ProperCurve sS) (hC : C.IsContractedBy (g ≫ πX)) (hnc : ¬ C.IsContractedBy g)
    {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor S} {x : ℝ}
    (hx : IsRIntersectionNumber k sS G r L C x) : 0 < x := by
  have : QuasiCompact sX := AlgebraicGeometry.IsVariety.toQuasiCompact
  obtain ⟨Γ, hΓpt, hΓcl, e, he, m', r', L', x', hx', hxe⟩ :=
    (isRIntersectionNumber_pullback g hs hG C).2 hnc hq
  have hΓc : Γ.IsContractedBy πX := by
    intro y hy
    rw [hΓcl] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    rw [hΓpt]
    exact hC z hz
  obtain ⟨h, a, M, hh, ha, hM, hHeq⟩ := hH
  have hMc : ∀ i, (M i).IsCartier := fun i => (hM i).1
  have hx'' := isRIntersectionNumber_of_presentation (sX := sX) H a M hMc hHeq Γ
  have hx'eq : x' = ∑ j, a j * (((M j).degreeOn k sX Γ.ι Γ.dim_le (hMc j) : ℤ) : ℝ) :=
    (IsRIntersectionNumber.eq_and_linear k sX Γ).1 H r' L' a M x' _ hx' hx''
  have hpos : 0 < x' := by
    rw [hx'eq]
    refine Finset.sum_pos (fun i _ => mul_pos (ha i) ?_) ⟨⟨0, hh⟩, Finset.mem_univ _⟩
    exact degreeOn_pos_of_isRelativelyAmpleCartier' πX (hM i) Γ hΓc
  rw [hxe m r L x hx]
  exact mul_pos (by exact_mod_cast he) hpos

/-- A Noetherian, quasi-sober `T₁` space is discrete: each of its finitely many irreducible
components is the closure of a generic point, hence a single point. -/
private theorem discreteTopology_of_noetherianSpace_of_t1Space {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] [QuasiSober α] [T1Space α] : DiscreteTopology α := by
  haveI : Finite α := by
    have hfin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := α)
    have hC : ∀ C ∈ irreducibleComponents α, C.Finite := fun C hC => by
      obtain ⟨c, hc⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents C hC)
      rw [← isGenericPoint_def.mp hc, closure_singleton]
      exact Set.finite_singleton c
    have := hfin.sUnion hC
    rw [sUnion_irreducibleComponents] at this
    exact Set.finite_univ_iff.mp this
  infer_instance

end MMP.Flips

open MMP.Flips

namespace MMP.Mori.IsCommonResolution

/-- **Away from `p(Supp(p^*D₁ - q^*D₂))`, `q` contracts the fibres of `p`.** Let `U` be a normal
projective variety over `k`, `π_i : Y_i ⟶ U` (`i = 1, 2`) projective morphisms of normal
varieties, `χ : Y₁ ⤏ Y₂` a map over `U`, and `(W, p, q)` a common resolution of `χ` with `W`
smooth. Let `D₁` be an `ℝ`-Cartier divisor on `Y₁` with pull-back `pD₁ = p^*D₁`, and `D₂` an
`ℝ`-divisor on `Y₂` ample over `U` with pull-back `qD₂ = q^*D₂`. If the closed point `x ∈ Y₁`
does not lie in `p(Supp(p^*D₁ - q^*D₂))`, then `q(p⁻¹(x))` is a single point. -/
@[mmp "lem_bsl_morphism_near_divisor_fibre_point"]
public theorem exists_image_preimage_singleton_eq_singleton
    {k : Type u} [Field k] {U Y₁ Y₂ W : Scheme.{u}}
    [IsLocallyNoetherian Y₁] [IsNormal Y₁]
    [IsLocallyNoetherian Y₂] [IsNormal Y₂] [CompactSpace Y₂]
    [IsLocallyNoetherian W] [IsNormal W]
    {sU : U ⟶ Spec (.of k)} {s₁ : Y₁ ⟶ Spec (.of k)} {s₂ : Y₂ ⟶ Spec (.of k)}
    (hUn : IsNormalVariety k sU) (hUp : Mori.IsProjectiveVariety k sU)
    (hY₁ : IsNormalVariety k s₁) (hY₂ : IsNormalVariety k s₂)
    {π₁ : Y₁ ⟶ U} {π₂ : Y₂ ⟶ U} (hπ₁ : IsGrothendieckProjective π₁)
    (hπ₂ : IsGrothendieckProjective π₂) (hs₁ : π₁ ≫ sU = s₁) (hs₂ : π₂ ≫ sU = s₂)
    {χ : Y₁.RationalMap Y₂} (hχU : Flips.RationalMap.IsOver π₁ π₂ χ)
    {p : W ⟶ Y₁} {q : W ⟶ Y₂} (hW : IsCommonResolution s₁ s₂ χ p q)
    (hWs : IsSmoothScheme (p ≫ s₁))
    {D₁ : RDivisor Y₁} {D₂ : RDivisor Y₂} (hD₂ : Flips.IsRelativelyAmple π₂ D₂)
    {pD₁ qD₂ : RDivisor W} (hpD₁ : Flips.IsRCartierPullback p D₁ pD₁)
    (hqD₂ : Flips.IsRCartierPullback q D₂ qD₂)
    {x : Y₁} (hx : IsClosed ({x} : Set Y₁))
    (hxE : x ∉ p '' ((pD₁ - qD₂).supp : Set W)) :
    ∃ y : Y₂, q '' (p ⁻¹' {x}) = {y} := by
  classical
  haveI hY1v : AlgebraicGeometry.IsVariety k s₁ := hY₁.1
  haveI hY2v : AlgebraicGeometry.IsVariety k s₂ := hY₂.1
  have hWn : IsNormalVariety k (p ≫ s₁) := hW.isNormalVariety
  haveI hWv : AlgebraicGeometry.IsVariety k (p ≫ s₁) := hWn.1
  haveI hUv : AlgebraicGeometry.IsVariety k sU := hUn.1
  haveI : IsIntegral Y₁ := hY1v.toIsIntegral
  haveI : IsIntegral Y₂ := hY2v.toIsIntegral
  haveI : IsIntegral W := hWv.toIsIntegral
  have hY1p : Mori.IsProjectiveVariety k s₁ :=
    Mori.IsProjectiveVariety.of_isProjective hUp hπ₁ hs₁
  have hY2p : Mori.IsProjectiveVariety k s₂ :=
    Mori.IsProjectiveVariety.of_isProjective hUp hπ₂ hs₂
  have hWp : Mori.IsProjectiveVariety k (p ≫ s₁) :=
    Mori.IsProjectiveVariety.of_isProjective hY1p hW.isGrothendieckProjective_fst rfl
  haveI : IsProper (p ≫ s₁) := isProper_of_isProjectiveMorphism _ hWp.isProjective
  haveI : IsProper s₁ := isProper_of_isProjectiveMorphism _ hY1p.isProjective
  haveI : IsProper s₂ := isProper_of_isProjectiveMorphism _ hY2p.isProjective
  haveI : IsProper p := hW.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hW.isGrothendieckProjective_snd.isProper
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ s₁)
  haveI : CompactSpace Y₁ := QuasiCompact.compactSpace_of_compactSpace s₁
  haveI : QuasiCompact (p ≫ s₁) := hWv.toQuasiCompact
  haveI : U.IsSeparated := ⟨by
    rw [← Limits.terminal.comp_from sU]
    haveI := hUv.toIsSeparated
    infer_instance⟩
  have hqs : q ≫ s₂ = p ≫ s₁ := hW.comp_eq_comp
  have hpq : p ≫ π₁ = q ≫ π₂ := hW.comp_eq_comp_of_isOver hχU
  have hY2q : Stacks.HProjective.IsQuasiProjective s₂ :=
    (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k s₂).isQuasiProjective
  set E : RDivisor W := pD₁ - qD₂ with hE
  obtain ⟨n, e, Lg, hPmem, hEeq⟩ : ∃ (n : ℕ) (e : Fin n → ℝ) (Lg : Fin n → Divisor W),
      (∀ j, ∃ P : PrimeDivisor W, P ∈ E.support ∧ Lg j = Finsupp.single P (1 : ℤ)) ∧
        E = ∑ j, e j • Divisor.toRDivisor (Lg j) := by
    have h1 : ∀ P : PrimeDivisor W,
        Divisor.toRDivisor (Finsupp.single P (1 : ℤ) : Divisor W) = Finsupp.single P (1 : ℝ) := by
      intro P
      ext Q
      rw [Divisor.coeff_toRDivisor]
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply]
      split_ifs <;> simp
    let eqv := Finset.equivFin E.support
    refine ⟨E.support.card, fun j => E (eqv.symm j).1,
      fun j => Finsupp.single (eqv.symm j).1 (1 : ℤ),
      fun j => ⟨(eqv.symm j).1, (eqv.symm j).2, rfl⟩, ?_⟩
    simp only [h1]
    rw [Equiv.sum_comp eqv.symm
      (fun a : E.support => E a • Finsupp.single (a : PrimeDivisor W) (1 : ℝ)),
      Finset.sum_coe_sort E.support (fun a => E a • Finsupp.single a (1 : ℝ))]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact (Finsupp.sum_single E).symm
  have hLc : ∀ j, (Lg j).IsCartier := fun j =>
    MMP.Fourfold.isCartier_of_isSmoothScheme hWs _
  have hsupp : ∀ j, ∀ z : W, z ∈ (Lg j).supp → z ∈ E.supp := by
    intro j z hz
    obtain ⟨P, hP, hLj⟩ := hPmem j
    rw [hLj] at hz
    obtain ⟨E', hE', hzE'⟩ := DivisorWithCoeffs.mem_supp_iff.mp hz
    have : E' = P := by
      by_contra h
      apply hE'
      simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, h]
    subst this
    exact DivisorWithCoeffs.mem_supp_iff.mpr ⟨E', Finsupp.mem_support_iff.mp hP, hzE'⟩
  have hLeff : ∀ j, 0 ≤ Lg j := by
    intro j
    obtain ⟨P, -, hLj⟩ := hPmem j
    rw [hLj]
    exact Finsupp.single_nonneg.mpr zero_le_one
  have key : ∀ C : ProperCurve (p ≫ s₁), C.IsContractedBy p → p C.point = x →
      C.IsContractedBy q := by
    intro C hCp hCx
    by_contra hnc
    have hCπ : C.IsContractedBy (q ≫ π₂) := by
      rw [← hpq]
      intro z hz
      simp only [Scheme.Hom.comp_apply]
      rw [hCp z hz]
    have hpD₁' := hpD₁
    obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := hpD₁'
    choose hB hpull using hpb
    have hL'c : ∀ j, (L' j).IsCartier := fun j => isCartier_of_isPullback (hL j) (hpull j)
    have hx₁ := isRIntersectionNumber_of_presentation (sX := p ≫ s₁) pD₁ r L' hL'c hG C
    have hx₁0 := (isRIntersectionNumber_pullback p rfl hpD₁ C).1 hCp m r L' _ hx₁
    haveI : IsIntegral C.scheme :=
      StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _
        isIrreducible_singleton.closure
    obtain ⟨c₀, -⟩ : C.point ∈ Set.range C.ι := C.range_ι ▸ subset_closure rfl
    have hdeg0 : ∀ j, (Lg j).degreeOn k (p ≫ s₁) C.ι C.dim_le (hLc j) = 0 := by
      intro j
      have hnot : ∀ c : C.scheme, C.ι c ∉ (Lg j).supp := by
        intro c hc
        have hcl : C.ι c ∈ closure ({C.point} : Set W) := C.range_ι ▸ ⟨c, rfl⟩
        apply hxE
        refine ⟨C.ι c, hsupp j _ hc, ?_⟩
        rw [hCp _ hcl, hCx]
      exact ((MMP.Threefold.Mori.degreeOn_nonneg_and_eq_zero_iff (p ≫ s₁) C.ι C.dim_le _ (hLc j)
        (hLeff j) ⟨c₀, hnot c₀⟩).2).mpr hnot
    have hx₂ := isRIntersectionNumber_of_presentation (sX := p ≫ s₁) E e Lg hLc hEeq C
    have hx₂0 : ∑ j, e j * (((Lg j).degreeOn k (p ≫ s₁) C.ι C.dim_le (hLc j) : ℤ) : ℝ) = 0 := by
      simp [hdeg0]
    have hlin := (IsRIntersectionNumber.eq_and_linear k (p ≫ s₁) C).2 pD₁ E r L' e _ _ _ 1 (-1)
      hx₁ hx₂
    have hqeq : (1 : ℝ) • pD₁ + (-1 : ℝ) • E = qD₂ := by
      rw [hE]; module
    rw [hqeq] at hlin
    have hpos := isRIntersectionNumber_pullback_pos q hqs π₂ hqD₂ hD₂ hY2q C hCπ hnc hlin
    rw [hx₁0, hx₂0] at hpos
    simp at hpos
  haveI : IsNoetherian W := {}
  haveI : IsNoetherian Y₂ := {}
  have hF : IsClosed (p ⁻¹' {x}) := hx.preimage p.continuous
  have hclosed : ∀ w : W, p w = x → IsClosed ({q w} : Set Y₂) := by
    intro w hw
    by_contra hnc
    obtain ⟨p', hp'w, hp'⟩ := (isClosed_closure (s := ({w} : Set W))).exists_closed_singleton
      ⟨w, subset_closure rfl⟩
    have hqp' : IsClosed ({q p'} : Set Y₂) := by
      have := q.isClosedMap _ hp'
      rwa [Set.image_singleton] at this
    have hZ : IsClosed (q ⁻¹' {q p'}) := hqp'.preimage q.continuous
    have hwZ : w ∉ q ⁻¹' {q p'} := fun h => hnc (by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at h
      rw [h]
      exact hqp')
    have hwp' : w ⤳ p' := specializes_iff_mem_closure.mpr hp'w
    obtain ⟨y, hwy, hyp', hyZ, hy⟩ := MMP.Fourfold.exists_isProperCurve_of_specializes
      (p ≫ s₁) hwp' hp' hZ (Set.mem_singleton _) hwZ
    let C : ProperCurve (p ≫ s₁) := ⟨y, hy⟩
    have hclw : closure ({w} : Set W) ⊆ p ⁻¹' {x} :=
      closure_minimal (Set.singleton_subset_iff.mpr hw) hF
    have hyF : y ∈ p ⁻¹' {x} := hclw (specializes_iff_mem_closure.mp hwy)
    have hclF : closure ({y} : Set W) ⊆ p ⁻¹' {x} :=
      closure_minimal (Set.singleton_subset_iff.mpr hyF) hF
    have hCp : C.IsContractedBy p := fun z hz => (hclF hz).trans hyF.symm
    have hCq := key C hCp hyF p'
      (specializes_iff_mem_closure.mp hyp')
    exact hyZ (Set.mem_singleton_iff.mpr (hCq.symm))
  have hconn := (MMP.Flips.isContraction_and_isConnected_of_isBirationalMorphism
    (hX := hY₁) (hY := hWv) (t := p) rfl hW.isBirationalMorphism_fst).2 x
  have hSconn : _root_.IsConnected (q '' (p ⁻¹' {x})) :=
    hconn.image q q.continuous.continuousOn
  have hSclosed : IsClosed (q '' (p ⁻¹' {x})) := q.isClosedMap _ hF
  set S : Set Y₂ := q '' (p ⁻¹' {x}) with hS
  haveI : TopologicalSpace.NoetherianSpace S := inferInstance
  haveI : QuasiSober S := hSclosed.isClosedEmbedding_subtypeVal.quasiSober
  haveI : T1Space S := by
    refine ⟨fun s => ?_⟩
    obtain ⟨s, w, hw, rfl⟩ := s
    have : ({⟨q w, w, hw, rfl⟩} : Set S) = Subtype.val ⁻¹' {q w} := by
      ext t
      simp [Subtype.ext_iff]
    rw [this]
    exact (hclosed w hw).preimage continuous_subtype_val
  haveI : DiscreteTopology S := discreteTopology_of_noetherianSpace_of_t1Space
  haveI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hSconn.isPreconnected
  haveI : Subsingleton S := PreconnectedSpace.trivial_of_discrete
  obtain ⟨y, hy⟩ := hSconn.nonempty
  exact ⟨y, Set.Subsingleton.eq_singleton_of_mem (Set.subsingleton_coe S |>.mp inferInstance) hy⟩

end MMP.Mori.IsCommonResolution
