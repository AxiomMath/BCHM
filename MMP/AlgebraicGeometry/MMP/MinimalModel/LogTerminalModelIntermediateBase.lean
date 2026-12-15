module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmple
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.ConeDecompositionNearAdjoint
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.NefTestConeDecomposition
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPullback
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardNumericallyTrivial
public import MMP.AlgebraicGeometry.Divisor.Birational.NumericallyTrivialPullbacks
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Positivity.BigPushforwardContraction
public import MMP.AlgebraicGeometry.Positivity.Big.AmplePlusEffectiveBigOver
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Singularities.KltNonPositiveContraction
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice

/-!
# Log terminal models over an intermediate base near a pull-back of an ample divisor

Let `π : X ⟶ U` be a dominant morphism of normal projective complex varieties, `V` a rational
affine subspace of the `ℝ`-divisors on `X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor,
`𝓛_A(V) = {Δ = A + B : B ∈ V, B ≥ 0, (X, Δ) log canonical}` (`BCHM.logCanonicalBoundaries`), and
`Δ₀ ∈ 𝓛_A(V)` with `(X, Δ₀)` klt. Let `f : X ⟶ Z` be a dominant morphism to a normal projective
variety `Z` over `U` (`π_Z ∘ f = π`), and `H` an `ℝ`-Cartier divisor on `Z`, ample over `U`, with
`K_X + Δ₀ ∼_{ℝ,U} f^* H`. For a rational map `φ : X ⤏ Y` to a normal variety `Y` with a morphism
`g : Y ⟶ Z`, there is `ε > 0` such that for every `Δ ∈ 𝓛_A(V)` with `‖Δ - Δ₀‖ < ε`, if `φ` is a log
terminal model of `K_X + Δ` over `Z` (for `f` and `g`), then it is a log terminal model of
`K_X + Δ` over `U` (for `π` and `π_Z ∘ g`).

## Main results

* `Flips.IsKawamataLogTerminal.exists_pos_isLogTerminalModel_comp_of_isLogTerminalModel`:
  for `Δ` near `Δ₀` in `𝓛_A(V)`, a log terminal model of `K_X + Δ` over `Z` is one over `U`.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`, with structure morphisms `sX`, `sU`, `sZ`, `sY`; the
morphisms `π_Z` and `g` are morphisms over `ℂ`, which makes `f` and `π` morphisms over `ℂ` as well.
The pull-back `f^* H` is an explicit `ℝ`-divisor `G` on `X` with `Flips.IsRCartierPullback f H G`;
ampleness of `H` over `U` is `Flips.IsRelativelyAmple`, which includes a presentation of `H` as a
real combination of Cartier divisors. All pairs and log terminal models are taken with respect to
one canonical divisor `K` of `X` of dimension `n` (part of `Flips.IsKawamataLogTerminal`).

The norm on the finite-dimensional space `A + V` is the maximum of the absolute values of the
coefficients; all norms on it are equivalent, so this changes only the value of `ε`.

Corollary 3.11.3 of [BCHM] also assumes that `g` is projective and that `φ` is a birational map
over `Z`. Both are part of `φ` being a log terminal model over `Z` (`BCHM.RationalMap.IsNegative`
contains a birational contraction over `Z`), as is the fact that `Y` is a variety, so they are not
separate hypotheses here.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Corollary 3.11.3
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori MMP.BCHM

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

/-- Small coordinates in a finite-dimensional space of finitely supported functions. -/
private theorem exists_small_coords {ι : Type*} (W : Submodule ℝ (ι →₀ ℝ))
    [FiniteDimensional ℝ W] :
    ∃ (m : ℕ) (b : Fin m → (ι →₀ ℝ)), (∀ k, b k ∈ W) ∧
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ W, (∀ i, |w i| < ε) →
        ∃ σ : Fin m → ℝ, (∀ k, |σ k| < δ) ∧ w = ∑ k, σ k • b k := by
  classical
  let bs := Module.finBasis ℝ W
  let S : Finset ι := Finset.univ.biUnion fun k => (bs k : ι →₀ ℝ).support
  let R : W →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun w s => (w : ι →₀ ℝ) s.1
      map_add' := fun a b => by ext s; simp
      map_smul' := fun c a => by ext s; simp }
  have hsupp : ∀ w : W, ∀ i, i ∉ S → (w : ι →₀ ℝ) i = 0 := by
    intro w i hi
    have h := congrArg (fun v : W => ((v : W) : ι →₀ ℝ) i) (bs.sum_repr w).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finsupp.coe_finset_sum, Finset.sum_apply,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : (bs k : ι →₀ ℝ) i = 0 := by
      by_contra hne
      exact hi (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finsupp.mem_support_iff.2 hne⟩)
    rw [this, mul_zero]
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    apply Subtype.ext
    ext i
    by_cases hi : i ∈ S
    · exact congrFun hw ⟨i, hi⟩
    · simpa using hsupp w i hi
  let e := LinearEquiv.ofInjective R hinj
  let T : LinearMap.range R →ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) :=
    (bs.equivFun : W →ₗ[ℝ] _) ∘ₗ (e.symm : LinearMap.range R →ₗ[ℝ] W)
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  refine ⟨Module.finrank ℝ W, fun k => (bs k : ι →₀ ℝ), fun k => (bs k).2, fun δ hδ => ?_⟩
  obtain ⟨ε, hε, hεδ⟩ := Metric.continuousAt_iff.1 (hT.continuousAt (x := 0)) δ hδ
  refine ⟨ε, hε, fun w hw hlt => ?_⟩
  let w' : W := ⟨w, hw⟩
  have hmem : R w' ∈ LinearMap.range R := ⟨w', rfl⟩
  have hnorm : dist (⟨R w', hmem⟩ : LinearMap.range R) 0 < ε := by
    rw [dist_zero_right]
    change ‖R w'‖ < ε
    rw [pi_norm_lt_iff hε]
    intro s
    rw [Real.norm_eq_abs]
    exact hlt s.1
  have h1 := hεδ hnorm
  have he : e w' = ⟨R w', hmem⟩ := rfl
  have hTw : T ⟨R w', hmem⟩ = bs.equivFun w' := by
    show bs.equivFun (e.symm ⟨R w', hmem⟩) = _
    rw [← he, LinearEquiv.symm_apply_apply]
  rw [map_zero, hTw, dist_zero_right] at h1
  refine ⟨fun k => bs.repr w' k, fun k => ?_, ?_⟩
  · calc |bs.repr w' k| = ‖bs.equivFun w' k‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖bs.equivFun w'‖ := norm_le_pi_norm _ k
      _ < δ := h1
  · have h2 := congrArg Subtype.val (bs.sum_repr w')
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    exact h2.symm

/-- Finitely many curves contracted by `πY` test nefness near an adjoint divisor `K + A + B` with
`A` big, and a finite family of `ℝ`-Cartier perturbations. -/
private theorem exists_curves_nef_test
    {Y U : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [LocallyOfFiniteType sY] [IsNormal U]
    (hY : Mori.IsProjectiveVariety ℂ sY) (hU : Mori.IsProjectiveVariety ℂ sU)
    (πY : Y ⟶ U) (hπ : πY ≫ sU = sY) {n : ℕ} {KY : Divisor Y} {A B : RDivisor Y}
    (hklt : IsKawamataLogTerminal sY n KY (A + B)) (hA : 0 ≤ A) (hAbig : A.IsBigOver πY)
    (hB : 0 ≤ B) {m : ℕ} (e : Fin m → RDivisor Y) (he : ∀ i, IsCartierCombination (e i)) :
    ∃ (ι : Type) (_ : Finite ι) (C : ι → ProperCurve sY) (_ : ∀ j, (C j).IsContractedBy πY)
      (δ : ℝ), 0 < δ ∧ ∀ σ : Fin m → ℝ, (∀ i, |σ i| < δ) →
        (IsRelativelyNef ℂ sY πY (Divisor.toRDivisor KY + (A + B) + ∑ i, σ i • e i) ↔
          ∀ j (p : ℕ) (s : Fin p → ℝ) (N : Fin p → Divisor Y) (x : ℝ),
            IsRIntersectionNumber ℂ sY (Divisor.toRDivisor KY + (A + B) + ∑ i, σ i • e i)
              s N (C j) x → 0 ≤ x) := by
  classical
  haveI hYv : AlgebraicGeometry.IsVariety ℂ sY := hY.toIsVariety
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hU.toIsVariety
  haveI : QuasiCompact sY := quasiCompact_of_compactSpace sY
  haveI : IsProper πY := by
    have : IsProper (πY ≫ sU) := by
      rw [hπ]
      exact isProper_of_isProjectiveMorphism _ hY.isProjective
    exact IsProper.of_comp πY sU
  have hlc : IsLogCanonical sY n KY (A + B) :=
    ⟨hklt.1, hklt.2.1, hklt.2.2.1, fun F hF a ha => by
      have := hklt.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
      linarith⟩
  have hZ : ∀ Z : Set Y, MMP.BCHM.IsNonKltCentre sY (A + B) Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver πY A : Set Y) := by
    intro Z hZ
    exfalso
    obtain ⟨-, F, n', K', b, -, hb, hb0⟩ := hZ
    have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
      hklt.2.1 hklt.2.2.1 hb
    exact absurd (hklt.2.2.2 F.valuation
      (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
      (not_lt.2 hb0)
  obtain ⟨A', B', hA'e, hA'q, hA'amp, hB'0, hklt', hrle⟩ :=
    IsLogCanonical.exists_isKawamataLogTerminal_add_rLinearlyEquivalentOver hY hU hπ hlc hA
      hAbig hB hZ hklt
  have hA'0 : 0 ≤ QDivisor.toRDivisor A' := by
    have h0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hA'e
    intro P
    have h1 : (0 : ℝ) ≤ ((A' P : ℚ) : ℝ) := by exact_mod_cast h0 P
    exact h1
  have hlc' : IsLogCanonical sY n KY (QDivisor.toRDivisor A' + B') :=
    ⟨hklt'.1, hklt'.2.1, hklt'.2.2.1, fun F hF a ha => by
      have := hklt'.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
      linarith⟩
  have hrle' : RDivisor.RLinearlyEquivalentOver πY (Divisor.toRDivisor KY + (A + B))
      (Divisor.toRDivisor KY + (QDivisor.toRDivisor A' + B')) := by
    have h : (Divisor.toRDivisor KY + (QDivisor.toRDivisor A' + B')) -
        (Divisor.toRDivisor KY + (A + B)) ∈ MMP.Mori.RDivisor.rLinearlyTrivialOver πY := hrle
    have := (MMP.Mori.RDivisor.rLinearlyTrivialOver πY).neg_mem h
    rwa [neg_sub] at this
  have hL : IsWeilNumericallyEquivalentOver ℂ sY πY (Divisor.toRDivisor KY + (A + B))
      (Divisor.toRDivisor KY + (QDivisor.toRDivisor A' + B')) :=
    hrle'.isWeilNumericallyEquivalentOver
  obtain ⟨Ξ₁, hΞ₁, ι, hfin, C, hC, -, hcone, δ, hδ, hpert⟩ :=
    IsLogCanonical.exists_relativeClosedConeOfCurves_eq_add_hull_and_isRelativelyAmple hY hU πY
      hπ hlc' hA'0 hA'amp hB'0 hklt' hL e he
  refine ⟨ι, hfin, C, hC, δ, hδ, fun σ hσ => ?_⟩
  obtain ⟨H, hH, hHeq⟩ := hpert σ hσ
  obtain ⟨p, ρ, M, hM, hD⟩ := id hΞ₁
  have hD' : Divisor.toRDivisor KY + Ξ₁ = ∑ i, ρ i • Divisor.toRDivisor (M i) := hD
  exact isRelativelyNef_iff_of_relativeClosedConeOfCurves_eq_add_hull (k := ℂ) hYv hUv πY hπ ρ M
    hM hD' C hC (hcone p ρ M hM hD') hH hHeq

section Numbers

variable {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsLocallyNoetherian X] [IsNormal X]
  [QuasiCompact sX]

/-- `ℝ`-Cartier divisors form a real vector space. -/
private theorem isCartierCombination_add_smul' {D N : RDivisor X}
    (hD : IsCartierCombination D) (hN : IsCartierCombination N) (c : ℝ) :
    IsCartierCombination (D + c • N) := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  obtain ⟨m', r', L', hL', rfl⟩ := hN
  refine ⟨m + m', Fin.append r (c • r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Finset.smul_sum]
    simp [smul_smul]

private theorem isCartierCombination_zero' : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

open Classical in
/-- A chosen value of the intersection number `D · C` (junk if `D` has none). -/
private noncomputable def num (C : ProperCurve sX) (D : RDivisor X) : ℝ :=
  if h : ∃ x : ℝ, ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsRIntersectionNumber ℂ sX D r L C x then h.choose else 0

/-- An `ℝ`-Cartier divisor has an intersection number with a proper curve, realised by some
presentation, and every presentation computes the same number. -/
private theorem num_spec {D : RDivisor X} (hD : IsCartierCombination D) (C : ProperCurve sX) :
    (∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsRIntersectionNumber ℂ sX D r L C (num C D)) ∧
    ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X) (x : ℝ),
      IsRIntersectionNumber ℂ sX D r L C x → x = num C D := by
  classical
  have hex : ∃ x : ℝ, ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsRIntersectionNumber ℂ sX D r L C x := by
    obtain ⟨m, r, L, hL, hDeq⟩ := hD
    choose d hd using fun j => exists_isCartierIntersectionNumber (k := ℂ) C (L j) (hL j)
    exact ⟨_, m, r, L, hL, d, hDeq, hd, rfl⟩
  have hnum : num C D = hex.choose := by
    unfold num; rw [dif_pos hex]
  have hspec := hex.choose_spec
  refine ⟨?_, fun m r L x hx => ?_⟩
  · rw [hnum]; exact hspec
  · obtain ⟨m', r', L', h'⟩ := hspec
    rw [hnum]
    exact (IsRIntersectionNumber.eq_and_linear ℂ sX C).1 D r L r' L' x _ hx h'

/-- The intersection number is linear. -/
private theorem num_add_smul {D N : RDivisor X} (hD : IsCartierCombination D)
    (hN : IsCartierCombination N) (C : ProperCurve sX) (c : ℝ) :
    num C (D + c • N) = num C D + c * num C N := by
  obtain ⟨m, r, L, hL⟩ := (num_spec hD C).1
  obtain ⟨m', r', L', hL'⟩ := (num_spec hN C).1
  have hlin := (IsRIntersectionNumber.eq_and_linear ℂ sX C).2 D N r L r' L' _ _ 1 c hL hL'
  rw [one_smul] at hlin
  rw [← (num_spec (isCartierCombination_add_smul' hD hN c) C).2 _ _ _ _ hlin, one_mul]

/-- The intersection number of a sum. -/
private theorem num_add_sum_smul {ι : Type*} (s : Finset ι) {D : RDivisor X}
    (hD : IsCartierCombination D) (d : ι → RDivisor X) (hd : ∀ i, IsCartierCombination (d i))
    (σ : ι → ℝ) (C : ProperCurve sX) :
    IsCartierCombination (D + ∑ i ∈ s, σ i • d i) ∧
      num C (D + ∑ i ∈ s, σ i • d i) = num C D + ∑ i ∈ s, σ i * num C (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hD]
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have e : D + ∑ i ∈ insert a s, σ i • d i = (D + ∑ i ∈ s, σ i • d i) + σ a • d a := by
      rw [Finset.sum_insert ha]; abel
    rw [e, Finset.sum_insert ha]
    refine ⟨isCartierCombination_add_smul' ih1 (hd a) _, ?_⟩
    rw [num_add_smul ih1 (hd a) C, ih2]
    ring

end Numbers

/-- A positive lower bound for finitely many positive reals. -/
private theorem exists_pos_le_forall {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, c ≤ f j := by
  by_cases hne : Nonempty ι
  · obtain ⟨j₀, hj₀⟩ := Finite.exists_min f
    exact ⟨f j₀, hf j₀, hj₀⟩
  · exact ⟨1, one_pos, fun j => (hne ⟨j⟩).elim⟩

private theorem transformDivisor_mapCoeffs_aux' {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_aux' {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux' _ φ D

/-- `(φ.compHom f).compHom g = φ.compHom (f ≫ g)`. -/
private theorem compHom_compHom' {X Y Z T : Scheme.{0}} (φ : X.RationalMap Y) (f : Y ⟶ Z)
    (g : Z ⟶ T) : (φ.compHom f).compHom g = φ.compHom (f ≫ g) := by
  obtain ⟨φ', rfl⟩ := φ.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

/-- Let `π : X ⟶ U` be a dominant morphism of normal projective complex varieties, `K` a canonical
divisor of `X` of dimension `n`, `V` a rational affine subspace, `A` an effective `π`-ample
`ℚ`-Cartier `ℚ`-divisor and `Δ₀ ∈ 𝓛_A(V)` klt, where `𝓛_A(V)` is `BCHM.logCanonicalBoundaries`. Let
`f : X ⟶ Z` be a dominant morphism to a normal projective variety with `π_Z ∘ f = π`, and `H` an
`ℝ`-Cartier divisor on `Z`, ample over `U`, with `K + Δ₀ ∼_{ℝ,U} f^* H`. For `g : Y ⟶ Z` and
`φ : X ⤏ Y` there is `ε > 0` such that for every `Δ ∈ 𝓛_A(V)` whose coefficients differ from those
of `Δ₀` by less than `ε`, if `φ` is a log terminal model of `K + Δ` over `Z`, then it is a log
terminal model of `K + Δ` over `U` ([BCHM], Corollary 3.11.3). -/
@[mmp "thm_bcv_relative"]
public theorem IsKawamataLogTerminal.exists_pos_isLogTerminalModel_comp_of_isLogTerminalModel
    {X U Z Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    {sZ : Z ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {π : X ⟶ U} [IsDominant π] (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {A : QDivisor X} (hA : A.IsEffective) (hAq : A.IsQCartier)
    (hAπ : IsRelativelyAmple π A.toRDivisor)
    {Δ₀ : RDivisor X} (hΔ₀ : Δ₀ ∈ logCanonicalBoundaries sX n K A.toRDivisor V)
    (hΔ₀k : IsKawamataLogTerminal sX n K Δ₀)
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] (hZ : Mori.IsProjectiveVariety ℂ sZ)
    {πZ : Z ⟶ U} (hπZ : πZ ≫ sU = sZ) {f : X ⟶ Z} [IsDominant f] (hf : f ≫ πZ = π)
    {H : RDivisor Z} (hH : IsRelativelyAmple πZ H) {G : RDivisor X}
    (hG : IsRCartierPullback f H G)
    (hKG : (Divisor.toRDivisor K + Δ₀).RLinearlyEquivalentOver π G)
    [IsLocallyNoetherian Y] [IsNormal Y] {g : Y ⟶ Z} (hg : g ≫ sZ = sY)
    (φ : X.RationalMap Y) :
    ∃ ε > (0 : ℝ), ∀ Δ ∈ logCanonicalBoundaries sX n K A.toRDivisor V,
      (∀ P, |Δ.coeff P - Δ₀.coeff P| < ε) →
      RationalMap.IsLogTerminalModel sX sY f g n K Δ φ →
        RationalMap.IsLogTerminalModel sX sY π (g ≫ πZ) n K Δ φ := by
  classical
  by_cases hex : ∃ Δ₁ ∈ logCanonicalBoundaries sX n K A.toRDivisor V,
      RationalMap.IsLogTerminalModel sX sY f g n K Δ₁ φ
  swap
  · exact ⟨1, one_pos, fun Δ hΔ _ hl => (hex ⟨Δ, hΔ, hl⟩).elim⟩
  obtain ⟨Δ₁, hΔ₁L, hΔ₁⟩ := hex
  have hbc : RationalMap.IsBirationalContractionOver f g φ :=
    hΔ₁.isNegative.isBirationalContractionOver
  have hYq := hΔ₁.isQuasiProjectiveVariety_target
  have hYQ := hΔ₁.isQFactorial_target
  haveI hXv : AlgebraicGeometry.IsVariety ℂ sX := hX.toIsVariety
  haveI hUv : AlgebraicGeometry.IsVariety ℂ sU := hU.toIsVariety
  haveI hZv : AlgebraicGeometry.IsVariety ℂ sZ := hZ.toIsVariety
  haveI hYv : AlgebraicGeometry.IsVariety ℂ sY := hYq.toIsVariety
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : QuasiCompact sX := hXv.toQuasiCompact
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : U.IsSeparated := by
    haveI := hUv.toIsSeparated
    constructor
    rw [← CategoryTheory.Limits.terminal.comp_from sU]
    infer_instance
  haveI : Z.IsSeparated := by
    haveI := hZv.toIsSeparated
    constructor
    rw [← CategoryTheory.Limits.terminal.comp_from sZ]
    infer_instance
  have hZn : IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  have hXn : IsNormalVariety ℂ sX := ⟨hXv, inferInstance⟩
  have hYn : IsNormalVariety ℂ sY := ⟨hYv, inferInstance⟩
  have hUn : IsNormalVariety ℂ sU := ⟨hUv, inferInstance⟩
  have hfs : f ≫ sZ = sX := by rw [← hπ, ← hf, Category.assoc, hπZ]
  have hsZp : IsProjective sZ := (isProjective_iff_isProjectiveMorphism_of_isAffine sZ).2 hZ.isProjective
  have hπZp : IsGrothendieckProjective πZ := IsProjective.of_comp πZ sU (hπZ ▸ hsZp)
  have hgp : IsGrothendieckProjective g := hbc.isGrothendieckProjective_target
  have hfp : IsGrothendieckProjective f := hbc.isGrothendieckProjective
  have hπp : IsGrothendieckProjective π := hf ▸ MMP.isProjective_comp hfp hπZp
  have hπYp : IsGrothendieckProjective (g ≫ πZ) := MMP.isProjective_comp hgp hπZp
  have hYp : Mori.IsProjectiveVariety ℂ sY := IsProjectiveVariety.of_isProjective hZ hgp hg
  have hπYs : (g ≫ πZ) ≫ sU = sY := by rw [Category.assoc, hπZ, hg]
  have hover : Flips.RationalMap.IsOver π (g ≫ πZ) φ := by
    have h1 : φ.compHom g = f.toRationalMap := hbc.isOver
    show φ.compHom (g ≫ πZ) = π.toRationalMap
    rw [← compHom_compHom', h1, ← hf, ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.Hom.toPartialMap_compHom]
  have hbcU : RationalMap.IsBirationalContractionOver π (g ≫ πZ) φ :=
    ⟨hπp, hπYp, hbc.isBirational, hover, hbc.isMorphismInCodimOne, hbc.not_isInverseExceptional⟩
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  obtain ⟨W, p, q, hpq, hWl, hWn, -⟩ := hΔ₁.isNegative.exists_commonResolution
  haveI := hWl
  haveI := hWn
  have hW : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hW.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  have hqY : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hW' : IsNormalVariety ℂ (q ≫ sY) := by rw [hqY]; exact hW
  have hpqf : p ≫ f = q ≫ g := hpq.comp_eq_comp_of_isOver hbc.isOver
  haveI : IsDominant (q ≫ g) := by rw [← hpqf]; infer_instance
  haveI : IsDominant g := IsDominant.of_comp q g
  have hHc : IsCartierCombination H := by
    obtain ⟨M, a, H', -, -, hH', hAeq⟩ := hH
    exact ⟨M, a, H', fun i => (hH' i).1, hAeq⟩
  have hGc : IsCartierCombination G := by
    obtain ⟨m, r, L, L', hLc, -, hpb, rfl⟩ := hG
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hLc j), rfl⟩
  obtain ⟨G', hG'⟩ := (existsUnique_isRCartierPullback g hHc).exists
  obtain ⟨pG, hpG⟩ := (existsUnique_isRCartierPullback p hGc).exists
  have hpG' : IsRCartierPullback q G' pG := by
    have h1 : IsRCartierPullback (p ≫ f) H pG := (IsRCartierPullback.comp_iff hG).2 hpG
    rw [hpqf] at h1
    exact (IsRCartierPullback.comp_iff hG').1 h1
  have hGY : Mori.RationalMap.transformDivisor φ G = G' := by
    have h1 := BCHM.RationalMap.IsBirationalContractionOver.transformDivisor_of_isRCartierPullback
      hXn hYn hbc hpq hpG
    have h2 := MMP.Flips.transformDivisor_of_isRCartierPullback hYn hW' hpq.isBirationalMorphism_snd
      hpG'
    exact h1.symm.trans h2
  have hNt : IsNumericallyTrivialOver ℂ sX π (Divisor.toRDivisor K + Δ₀ - G) :=
    hKG.isWeilNumericallyEquivalentOver
  have hN0 : IsWeilNumericallyEquivalentOver ℂ sX π (Divisor.toRDivisor K + Δ₀ - G) 0 := by
    show IsNumericallyTrivialOver ℂ sX π (Divisor.toRDivisor K + Δ₀ - G - 0)
    rwa [sub_zero]
  have hKΔc : IsCartierCombination (Divisor.toRDivisor K + Δ₀) := hΔ₀k.2.2.1
  have hT0c : IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀)) :=
    hYQ.isCartierCombination _
  have hφN : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀ - G) =
      Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀) - G' := by
    rw [map_sub, hGY]
  have hφNc : IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀ - G)) :=
    hYQ.isCartierCombination _
  have hφN0 : IsWeilNumericallyEquivalentOver ℂ sY (g ≫ πZ)
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀ - G)) 0 :=
    BCHM.RationalMap.IsBirationalContractionOver.isWeilNumericallyEquivalentOver_transformDivisor
      hXq hYq hUq hπ hπYs hbcU hN0 hφNc
  obtain ⟨pD, hpD⟩ := (existsUnique_isRCartierPullback p hKΔc).exists
  obtain ⟨qT, hqT⟩ := (existsUnique_isRCartierPullback q hT0c).exists
  have hpN : IsRCartierPullback p (Divisor.toRDivisor K + Δ₀ - G) (pD - pG) := by
    have := IsRCartierPullback.smul_add_smul hpD hpG 1 (-1)
    simpa [sub_eq_add_neg] using this
  have hqN : IsRCartierPullback q
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀ - G)) (qT - pG) := by
    have := IsRCartierPullback.smul_add_smul hqT hpG' 1 (-1)
    rw [hφN]
    simpa [sub_eq_add_neg] using this
  have hpDqT : pD = qT := by
    have := BCHM.RationalMap.IsBirationalContractionOver.isRCartierPullback_eq_of_numericallyTrivial
      hXn hXq hYn hbcU hpq hN0 hpN hqN
    simpa using this
  have hnp : BCHM.RationalMap.IsNonPositive sX sY f g φ (Divisor.toRDivisor K + Δ₀) := by
    refine ⟨hbc, W, p, q, hpq, hWl, hWn, pD, qT, hpD, hqT, ?_, ?_⟩
    · rw [hpDqT, sub_self]
    · intro G₀ hG₀
      rw [hpDqT, sub_self] at hG₀
      exact absurd (by simp) hG₀
  have hkltY := BCHM.RationalMap.IsNonPositive.isKawamataLogTerminal_transformDivisor hnp hΔ₀k hYn
  have hnn : ∀ D : RDivisor X, 0 ≤ D → 0 ≤ Mori.RationalMap.transformDivisor φ D := by
    intro D hD Q
    obtain ⟨P, hPQ⟩ : ∃ P, Mori.RationalMap.transformPrimeDivisor φ P = some Q := by
      by_contra hne
      exact hbc.not_isInverseExceptional Q fun P hP => hne ⟨P, hP⟩
    have h := hbc.coeff_transformDivisor hXv hYn hPQ D
    rw [DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply] at h
    show (0 : ℝ) ≤ (Mori.RationalMap.transformDivisor φ D) Q
    rw [h]
    exact hD P
  obtain ⟨B₀, ⟨hB₀V, hB₀e⟩, hB₀eq⟩ := Set.mem_vadd_set.1 hΔ₀.1
  have hΔ₀eq : Δ₀ = A.toRDivisor + B₀ := by rw [← hB₀eq]; rfl
  have hB₀0 : 0 ≤ B₀ := DivisorWithCoeffs.isEffective_iff_nonneg.1 hB₀e
  have hA0 : 0 ≤ A.toRDivisor := by
    have h0 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hA
    intro P
    have h1 : (0 : ℝ) ≤ ((A P : ℚ) : ℝ) := by exact_mod_cast h0 P
    exact h1
  have hAbig : A.toRDivisor.IsBigOver π := by
    refine RDivisor.isBigOver_of_rLinearlyEquivalentOver_add hUv π hπp hAπ (le_refl (0 : RDivisor X))
      ?_
    show A.toRDivisor - (A.toRDivisor + 0) ∈ MMP.Mori.RDivisor.rLinearlyTrivialOver π
    rw [add_zero, sub_self]
    exact Submodule.zero_mem _
  have hAYbig : RDivisor.IsBigOver (g ≫ πZ)
      (Mori.RationalMap.transformDivisor φ A.toRDivisor) :=
    BCHM.RationalMap.IsBirationalContractionOver.isBigOver_transformDivisor hXn hYn hbcU hAbig
  have hT0 : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ K) +
        Mori.RationalMap.transformDivisor φ Δ₀ := by
    rw [map_add, transformDivisor_toRDivisor_aux']
  have hΓsplit : Mori.RationalMap.transformDivisor φ Δ₀ =
      Mori.RationalMap.transformDivisor φ A.toRDivisor +
        Mori.RationalMap.transformDivisor φ B₀ := by
    rw [hΔ₀eq, map_add]
  have hkltY' : IsKawamataLogTerminal sY n (Mori.RationalMap.transformDivisor φ K)
      (Mori.RationalMap.transformDivisor φ A.toRDivisor +
        Mori.RationalMap.transformDivisor φ B₀) := hΓsplit ▸ hkltY
  obtain ⟨pV, DV₀, DV, hVeq⟩ := hV
  let Wsub : Submodule ℝ (Mori.PrimeDivisor X →₀ ℝ) :=
    Submodule.span ℝ (Set.range fun i => QDivisor.toRDivisor (DV i))
  haveI : FiniteDimensional ℝ Wsub := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  obtain ⟨m, b, -, hsmall⟩ := exists_small_coords Wsub
  have hdiff : ∀ Δ ∈ logCanonicalBoundaries sX n K A.toRDivisor V, Δ - Δ₀ ∈ Wsub := by
    intro Δ hΔ
    obtain ⟨B, ⟨hBV, -⟩, hBeq⟩ := Set.mem_vadd_set.1 hΔ.1
    have hΔeq : Δ = A.toRDivisor + B := by rw [← hBeq]; rfl
    have e1 : Δ - Δ₀ = B - B₀ := by rw [hΔeq, hΔ₀eq]; abel
    rw [e1]
    rw [hVeq] at hBV hB₀V
    obtain ⟨t, rfl⟩ := hBV
    obtain ⟨t', rfl⟩ := hB₀V
    have e2 : QDivisor.toRDivisor DV₀ + ∑ i, t i • QDivisor.toRDivisor (DV i) -
        (QDivisor.toRDivisor DV₀ + ∑ i, t' i • QDivisor.toRDivisor (DV i)) =
        ∑ i, (t i - t' i) • QDivisor.toRDivisor (DV i) := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      simp only [sub_smul]
    rw [e2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let e : Fin m → RDivisor Y := fun k => Mori.RationalMap.transformDivisor φ (b k)
  have he : ∀ k, IsCartierCombination (e k) := fun k => hYQ.isCartierCombination _
  obtain ⟨ι, hfin, C, hC, δ, hδ, hiff⟩ := exists_curves_nef_test hYp hU (g ≫ πZ) hπYs hkltY'
    (hnn _ hA0) hAYbig (hnn _ hB₀0) e he
  haveI : Fintype ι := Fintype.ofFinite ι
  have hZqp : Stacks.HProjective.IsQuasiProjective sZ :=
    (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sZ).isQuasiProjective
  set KY : Divisor Y := Mori.RationalMap.transformDivisor φ K with hKYdef
  set AY : RDivisor Y := Mori.RationalMap.transformDivisor φ A.toRDivisor with hAYdef
  set BY : RDivisor Y := Mori.RationalMap.transformDivisor φ B₀ with hBYdef
  set L0 : RDivisor Y := Divisor.toRDivisor KY + (AY + BY) with hL0def
  set T0 : RDivisor Y := Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀)
    with hT0def
  have hL0T0 : L0 = T0 := by rw [hT0, hΓsplit]
  set φN : RDivisor Y :=
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀ - G) with hφNdef
  have hG'c : IsCartierCombination G' := by
    obtain ⟨m, r, L, L', hLc, -, hpb, rfl⟩ := hG'
    exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hLc j), rfl⟩
  have hφNt : IsNumericallyTrivialOver ℂ sY (g ≫ πZ) φN := by
    have h : IsNumericallyTrivialOver ℂ sY (g ≫ πZ) (φN - 0) := hφN0
    rwa [sub_zero] at h
  have hT0eq : T0 = φN + (1 : ℝ) • G' := by
    rw [hφN, one_smul]; abel
  have hxpos : ∀ j, ¬ (C j).IsContractedBy g → 0 < num (C j) T0 := by
    intro j hnc
    rw [hT0eq, num_add_smul hφNc hG'c (C j), one_mul]
    have h0 : num (C j) φN = 0 := by
      obtain ⟨m₁, r₁, L₁, h1⟩ := (num_spec hφNc (C j)).1
      exact hφNt.2.2 (C j) (hC j) m₁ r₁ L₁ _ 0 Fin.elim0 Fin.elim0 0 h1
        ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
    rw [h0, zero_add]
    obtain ⟨m₁, r₁, L₁, h1⟩ := (num_spec hG'c (C j)).1
    exact isRIntersectionNumber_pullback_pos g hg πZ hG' hH hZqp (C j) (hC j) hnc h1
  have hS : ∀ j, 0 ≤ ∑ k, |num (C j) (e k)| := fun j => Finset.sum_nonneg fun k _ => abs_nonneg _
  let cc : ι → ℝ := fun j =>
    if (C j).IsContractedBy g then 1 else num (C j) T0 / (∑ k, |num (C j) (e k)| + 1)
  have hccpos : ∀ j, 0 < cc j := by
    intro j
    by_cases hj : (C j).IsContractedBy g
    · simp only [cc, if_pos hj]; exact one_pos
    · simp only [cc, if_neg hj]; exact div_pos (hxpos j hj) (by linarith [hS j])
  obtain ⟨c0, hc0, hc0le⟩ := exists_pos_le_forall cc hccpos
  obtain ⟨ε, hε, hεprop⟩ := hsmall (min δ c0) (lt_min hδ hc0)
  refine ⟨ε, hε, fun Δ hΔ hlt hltm => ?_⟩
  obtain ⟨σ, hσ, hΔσ⟩ := hεprop (Δ - Δ₀) (hdiff Δ hΔ) (fun P => by
    simpa [DivisorWithCoeffs.coeff_apply] using hlt P)
  have hσδ : ∀ k, |σ k| < δ := fun k => lt_of_lt_of_le (hσ k) (min_le_left _ _)
  have hσc : ∀ k, |σ k| < c0 := fun k => lt_of_lt_of_le (hσ k) (min_le_right _ _)
  have hsm : ∀ (a : ℝ) (D : RDivisor X), Mori.RationalMap.transformDivisor φ (a • D) =
      a • Mori.RationalMap.transformDivisor φ D :=
    fun a D => (Mori.RationalMap.transformDivisorₗ ℝ φ).map_smul a D
  have hMeq : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ) =
      L0 + ∑ k, σ k • e k := by
    have h1 : Divisor.toRDivisor K + Δ = (Divisor.toRDivisor K + Δ₀) + (Δ - Δ₀) := by abel
    have h2 : Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ₀) = L0 :=
      hL0T0.symm
    rw [h1, map_add, h2, hΔσ, map_sum]
    simp only [hsm]
    rfl
  have hMc : IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) :=
    hYQ.isCartierCombination _
  have hLc : IsCartierCombination L0 := hL0T0 ▸ hT0c
  have hnefU : IsRelativelyNef ℂ sY (g ≫ πZ)
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) := by
    rw [hMeq]
    refine (hiff σ hσδ).2 fun j p s N x hx => ?_
    have hMc' : IsCartierCombination (L0 + ∑ k, σ k • e k) := hMeq ▸ hMc
    rw [(num_spec hMc' (C j)).2 p s N x hx]
    by_cases hj : (C j).IsContractedBy g
    · obtain ⟨m', r', L', hL', hMeq', hnef'⟩ := hltm.isRelativelyNef
      choose d hd using fun i => exists_isCartierIntersectionNumber (k := ℂ) (C j) (L' i) (hL' i)
      have hx0 : IsRIntersectionNumber ℂ sY
          (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) r' L' (C j)
          (∑ i, r' i * d i) := ⟨hL', d, hMeq', hd, rfl⟩
      have h1 := hnef' (C j) hj _ hx0
      rw [(num_spec hMc (C j)).2 _ _ _ _ hx0] at h1
      rw [← hMeq]
      exact h1
    · obtain ⟨-, hnum⟩ := num_add_sum_smul Finset.univ hLc e he σ (C j)
      rw [hnum]
      have hxj := hxpos j hj
      have hT0j : num (C j) L0 = num (C j) T0 := by rw [hL0T0]
      have hbound : |∑ k, σ k * num (C j) (e k)| ≤ c0 * ∑ k, |num (C j) (e k)| := by
        calc |∑ k, σ k * num (C j) (e k)| ≤ ∑ k, |σ k * num (C j) (e k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k, |σ k| * |num (C j) (e k)| := by simp only [abs_mul]
          _ ≤ ∑ k, c0 * |num (C j) (e k)| :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hσc k).le (abs_nonneg _)
          _ = c0 * ∑ k, |num (C j) (e k)| := by rw [Finset.mul_sum]
      have hc0j : c0 ≤ num (C j) T0 / (∑ k, |num (C j) (e k)| + 1) := by
        have := hc0le j
        simpa only [cc, if_neg hj] using this
      have h1 := mul_le_mul_of_nonneg_right hc0j (hS j)
      have h2 : num (C j) T0 / (∑ k, |num (C j) (e k)| + 1) * ∑ k, |num (C j) (e k)| <
          num (C j) T0 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith [hS j])]
        nlinarith [hS j]
      have := neg_abs_le (∑ k, σ k * num (C j) (e k))
      rw [hT0j]
      linarith
  exact ⟨hltm.isLogCanonical, hltm.isQuasiProjectiveVariety_target, hltm.isQFactorial_target,
    ⟨hbcU, hltm.isNegative.exists_commonResolution⟩, hltm.isDivisoriallyLogTerminal, hnefU⟩

end MMP.Flips
