module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalAffineSubspace
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContractionOver
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalenceOver
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.ContractedCurvesNefTrivial
public import MMP.AlgebraicGeometry.MMP.Contraction.ContractionDeterminedByCurves
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelLocalConeDecomposition
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.WeakModelBoundariesPolytope
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections
public import MMP.AlgebraicGeometry.MMP.Fourfold.TerminalChain.ComparisonLemmas

/-!
# Finitely many contractions of the weak log canonical models

Let `π : X ⟶ U` be a morphism of normal projective complex varieties, `V` a rational affine
subspace of the `ℝ`-divisors on `X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, and
suppose that `(X, Δ₀)` is klt for some `Δ₀`. Let `φ : X ⤏ Y` be a rational map to a normal
scheme `Y` with a morphism `π_Y : Y ⟶ U`. Then there are finitely many contractions
`fᵢ : Y ⟶ Zᵢ` over `U` onto normal varieties projective over `U` such that every contraction
`f : Y ⟶ Z` over `U` onto a normal variety projective over `U`, for which
`K_Y + φ_* Δ ∼_{ℝ,U} f^* D` for some `ℝ`-Cartier divisor `D` on `Z` and some
`Δ ∈ 𝓦_{φ,A,π}(V)`, is one of the `fᵢ` up to an isomorphism of the targets.

The set `𝓦_{φ,A,π}(V)` is a rational polytope, hence compact; near each of its points the cone
of curves of `Y` over `U` is spanned by a half-space and finitely many curves `C_j`, and the
contraction `f` contracts exactly the curves whose classes lie in the cone spanned by the `C_j`
that `f` contracts. So only finitely many sets of contracted curves occur, and a contraction of
`Y` is determined up to isomorphism by the curves it contracts.

## Main results

* `BCHM.exists_finite_contractions_weakLogCanonicalModelBoundaries`: the contractions of `Y` over
  `U` trivialising some `K_Y + φ_* Δ`, `Δ ∈ 𝓦_{φ,A,π}(V)`, are finitely many up to isomorphism.

## Implementation notes

The varieties are over `ℂ`, in `Scheme.{0}`, and log canonical divisors are taken with respect to
a fixed canonical divisor `K` of `X` of dimension `n`. The divisor `K_Y + φ_* Δ` is the birational
transform `φ_* (K + Δ)` (`Mori.RationalMap.transformDivisor`), as in
`BCHM.RationalMap.IsWeakLogCanonicalModel`. The pull-back `f^* D` of an `ℝ`-Cartier divisor is an
`ℝ`-divisor `G` on `Y` with `Flips.IsRCartierPullback f D G`; this relation contains that `D` is
`ℝ`-Cartier. A contraction onto a normal variety projective over `U` is a contraction
`Flips.IsContraction` together with the normality of the target, a projective morphism
`π_Z : Z ⟶ U` and `π_Z ∘ f = π_Y`. The finitely many contractions are indexed by `Fin m`.

Corollary 3.11.2 of [BCHM] assumes that `φ` is a birational contraction over `U` onto a normal
variety `Y` with `π_Y` projective. The theorem does not assume this: for every element of
`𝓦_{φ,A,π}(V)`, `φ` is a weak log canonical model, which implies that `φ` is a birational
contraction over `U`, that `Y` is normal and that `π_Y` is projective; and when `𝓦_{φ,A,π}(V)`
is empty the statement holds with no contraction at all.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Corollary 3.11.2
-/

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

/-- A non-positive birational contraction over a separated base `U` is a map over `ℂ`: the
structure morphism of the target is `π_Y ≫ s_U`. -/
private theorem comp_eq_of_isNonPositive {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsLocallyNoetherian Y] [IsNormal Y]
    [U.IsSeparated] {π : X ⟶ U} {πY : Y ⟶ U} (hπ : π ≫ sU = sX) {φ : X.RationalMap Y}
    {D : RDivisor X} (hYv : Mori.IsVariety ℂ sY)
    (h : RationalMap.IsNonPositive sX sY π πY φ D) : πY ≫ sU = sY := by
  haveI : IsIntegral Y := hYv.toIsIntegral
  have hbc := h.isBirationalContractionOver
  obtain ⟨W, p, q, hres, hWl, hWn, -⟩ := h.exists_commonResolution
  haveI := hWl
  haveI := hWn
  have hWv := hres.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  have hbase : p ≫ π = q ≫ πY := hres.comp_eq_comp_of_isOver hbc.isOver
  refine ext_of_isDominant q ?_
  rw [← Category.assoc, ← hbase, Category.assoc, hπ, hres.comp_eq_comp]

/-- A rational polyhedron in `ℝ^r` is closed, so a rational polytope is compact. -/
private theorem isCompact_of_isRationalPolytope {r : ℕ} {P : Set (Fin r → ℝ)}
    (h : MMP.IsRationalPolytope P) : IsCompact P := by
  obtain ⟨⟨E, I, rfl⟩, hb⟩ := h
  refine Metric.isCompact_of_isClosed_isBounded ?_ hb
  have h1 : IsClosed {x : Fin r → ℝ | ∀ f ∈ E, MMP.Fourfold.ratAffineForm f x = 0} := by
    have : {x : Fin r → ℝ | ∀ f ∈ E, MMP.Fourfold.ratAffineForm f x = 0} =
        ⋂ f ∈ E, {x | MMP.Fourfold.ratAffineForm f x = 0} := by ext; simp
    rw [this]
    exact isClosed_biInter fun f _ =>
      isClosed_eq (MMP.Fourfold.continuous_ratAffineForm f) continuous_const
  have h2 : IsClosed {x : Fin r → ℝ | ∀ f ∈ I, 0 ≤ MMP.Fourfold.ratAffineForm f x} := by
    have : {x : Fin r → ℝ | ∀ f ∈ I, 0 ≤ MMP.Fourfold.ratAffineForm f x} =
        ⋂ f ∈ I, {x | 0 ≤ MMP.Fourfold.ratAffineForm f x} := by ext; simp
    rw [this]
    exact isClosed_biInter fun f _ =>
      isClosed_le continuous_const (MMP.Fourfold.continuous_ratAffineForm f)
  exact h1.inter h2

/-- The target of a contraction `f : Y ⟶ Z` over a projective variety `U`, projective over `U`,
is a projective variety. -/
private theorem isProjectiveVariety_target_of_isContraction {Y Z U : Scheme.{0}}
    {sY : Y ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} {sU : U ⟶ Spec (.of ℂ)}
    (hU : Mori.IsProjectiveVariety ℂ sU) {πY : Y ⟶ U} (hπY : πY ≫ sU = sY) {f : Y ⟶ Z}
    {πZ : Z ⟶ U} (hf : IsContraction ℂ sZ sY f) (hπZ : IsGrothendieckProjective πZ)
    (hfπ : f ≫ πZ = πY) : Mori.IsProjectiveVariety ℂ sZ := by
  haveI : IsIntegral Z := hf.isVariety_target.toIsIntegral
  haveI : IsDominant f := ⟨(IsContraction.surjective hf).denseRange⟩
  have hsZ : sZ = πZ ≫ sU :=
    ext_of_isDominant f (by rw [hf.comp_eq, ← Category.assoc, hfπ, hπY])
  exact IsProjectiveVariety.of_isProjective hU hπZ hsZ.symm

/-- `0` is `ℝ`-Cartier. -/
private theorem isCartierCombination_zero_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

/-- `ℝ`-Cartier divisors form a real vector space. -/
private theorem isCartierCombination_add_smul_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {D N : RDivisor X}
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

/-- A presentation of an `ℝ`-Cartier divisor by Cartier divisors has an intersection number with
every proper curve. -/
private theorem isRIntersectionNumber_of_presentation {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    (D : RDivisor X) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X)
    (hL : ∀ j, (L j).IsCartier) (hD : D = ∑ j, r j • Divisor.toRDivisor (L j))
    (C : ProperCurve sX) :
    IsRIntersectionNumber ℂ sX D r L C
      (∑ j, r j * (((L j).degreeOn ℂ sX C.ι C.dim_le (hL j) : ℤ) : ℝ)) :=
  ⟨hL, fun j => (L j).degreeOn ℂ sX C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- If `M ≡_U f^* D` for a pull-back `f^* D` along a contraction `f` over `U`, then `M` is
numerically `f`-trivial: the pull-back has degree zero on the curves contracted by `f`, and these
are contracted over `U`. -/
private theorem isNumericallyTrivialOver_of_isWeilNumericallyEquivalentOver_pullback
    {Y Z U : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [QuasiCompact sY] [QuasiCompact sZ]
    [IsSeparated sZ] [LocallyOfFiniteType sZ]
    [IsLocallyNoetherian Z] [IsNormal Z] {f : Y ⟶ Z} (hf : f ≫ sZ = sY) {πZ : Z ⟶ U}
    {πY : Y ⟶ U} (hfπ : f ≫ πZ = πY) {D : RDivisor Z} {G M : RDivisor Y}
    (hG : IsRCartierPullback f D G) (hMG : IsWeilNumericallyEquivalentOver ℂ sY πY M G) :
    IsNumericallyTrivialOver ℂ sY f M := by
  obtain ⟨m, r, L, L', hL, hD, hpb, hGeq⟩ := hG
  choose hB hpull using hpb
  have hL'c : ∀ j, (L' j).IsCartier := fun j => (hpull j).isCartier (hL j)
  have hGc : IsCartierCombination G := ⟨m, r, L', hL'c, hGeq⟩
  obtain ⟨hMGc, -, hN⟩ := hMG
  have hMc : IsCartierCombination M := by
    have := isCartierCombination_add_smul_aux hMGc hGc 1
    rwa [one_smul, sub_add_cancel] at this
  refine ⟨hMc, isCartierCombination_zero_aux, fun C hC m₁ r₁ L₁ x₁ m₂ r₂ L₂ x₂ h1 h2 => ?_⟩
  have hCπ : C.IsContractedBy πY := fun x hx => by
    subst hfπ
    simp only [Scheme.Hom.comp_apply, hC x hx]
  have h0 : IsRIntersectionNumber ℂ sY (0 : RDivisor Y) (Fin.elim0 : Fin 0 → ℝ)
      (Fin.elim0 : Fin 0 → Divisor Y) C 0 :=
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  have hx₂ : x₂ = 0 := (IsRIntersectionNumber.eq_and_linear ℂ sY C).1 _ r₂ L₂ _ _ x₂ 0 h2 h0
  have hxG : IsRIntersectionNumber ℂ sY G r L' C 0 := by
    have := isRIntersectionNumber_of_presentation (sX := sY) G r L' hL'c hGeq C
    have h0' : (∑ j, r j * (((L' j).degreeOn ℂ sY C.ι C.dim_le (hL'c j) : ℤ) : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MMP.Fourfold.TerminalChainComparison.degreeOn_isPullback_eq_zero f hf (hL j) (hpull j) C hC]
      simp
    rwa [h0'] at this
  have h12 := (IsRIntersectionNumber.eq_and_linear ℂ sY C).2 _ _ _ _ _ _ _ _ 1 (-1) h1 hxG
  have e : (1 : ℝ) • M + (-1 : ℝ) • G = M - G := by module
  rw [e] at h12
  have := hN C hCπ _ _ _ _ _ _ _ _ h12 h0
  rw [hx₂]
  linarith

/-- A contraction `f' : Y ⟶ Z` over `U` contracts exactly the curves contracted by `π_Y` whose
class lies in the cone spanned by the classes of the `C j` it contracts, as soon as `NE̅(Y/U)` is
the sum of the half space of an `ℝ`-Cartier divisor `KΞ` and the cone spanned by the `C j`, and
`M ≡_U f'^* D` is nef over `U` with `M - KΞ` numerically equivalent to a `π_Y`-ample divisor. -/
private theorem isContractedBy_iff_mem_hull_of_isRCartierPullback
    {Y Z U : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [QuasiCompact sY] [IsLocallyNoetherian Z] [IsNormal Z]
    (hY : Mori.IsProjectiveVariety ℂ sY) (hU : Mori.IsProjectiveVariety ℂ sU)
    {πY : Y ⟶ U} (hπY : πY ≫ sU = sY) {KΞ M : RDivisor Y} (hKΞ : IsCartierCombination KΞ)
    {ι : Type} {C : ι → ProperCurve sY} (hC : ∀ j, (C j).IsContractedBy πY)
    (hcone : ∀ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor Y) (hL : ∀ i, (L i).IsCartier),
      KΞ = ∑ i, r i • Divisor.toRDivisor (L i) →
        (relativeClosedConeOfCurves sY πY : Set (RelativeNumericalCurveClasses sY πY)) =
          {z | z ∈ relativeClosedConeOfCurves sY πY ∧
            0 ≤ ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
              RelativeNumericalCurveClasses.degree sY πY (L i).divisorialSheaf z)} +
          (PointedCone.hull ℝ (Set.range fun j => (C j).relativeClass πY (hC j)) :
            Set (RelativeNumericalCurveClasses sY πY)))
    (hM : IsRelativelyNef ℂ sY πY M)
    (hMH : ∃ H : RDivisor Y, IsRelativelyAmple πY H ∧
      IsWeilNumericallyEquivalentOver ℂ sY πY (M - KΞ) H)
    {f : Y ⟶ Z} {πZ : Z ⟶ U} (hf : IsContraction ℂ sZ sY f) (hπZ : IsGrothendieckProjective πZ)
    (hfπ : f ≫ πZ = πY) {D : RDivisor Z} {G : RDivisor Y} (hG : IsRCartierPullback f D G)
    (hMG : IsWeilNumericallyEquivalentOver ℂ sY πY M G) (C' : ProperCurve sY) :
    C'.IsContractedBy f ↔ ∃ h : C'.IsContractedBy πY, C'.relativeClass πY h ∈
      PointedCone.hull ℝ
        ((fun j => (C j).relativeClass πY (hC j)) '' {j | (C j).IsContractedBy f}) := by
  haveI : IsIntegral Y := hf.isVariety_source.toIsIntegral
  haveI : IsIntegral Z := hf.isVariety_target.toIsIntegral
  haveI : IsDominant f := ⟨(IsContraction.surjective hf).denseRange⟩
  have hsZ : sZ = πZ ≫ sU :=
    ext_of_isDominant f (by rw [hf.comp_eq, ← Category.assoc, hfπ, hπY])
  subst hsZ
  haveI : IsSeparated (πZ ≫ sU) := hf.isVariety_target.toIsSeparated
  haveI : LocallyOfFiniteType (πZ ≫ sU) := hf.isVariety_target.toLocallyOfFiniteType
  haveI : QuasiCompact (πZ ≫ sU) := hf.isVariety_target.toQuasiCompact
  have hMf := isNumericallyTrivialOver_of_isWeilNumericallyEquivalentOver_pullback hf.comp_eq
    hfπ hG hMG
  obtain ⟨H, hH, hMH⟩ := hMH
  obtain ⟨m, r, L, hL, hpres⟩ := hKΞ
  have hcone' := hcone m r L hL hpres
  have hpres' : Divisor.toRDivisor (0 : Divisor Y) + KΞ = ∑ i, r i • Divisor.toRDivisor (L i) := by
    rw [map_zero, zero_add]; exact hpres
  have hMH' : IsWeilNumericallyEquivalentOver ℂ sY πY
      (M - (Divisor.toRDivisor (0 : Divisor Y) + KΞ)) H := by
    rwa [map_zero, zero_add]
  have key := fun (hCπ : C'.IsContractedBy πY) =>
    isContractedBy_iff_relativeClass_mem_hull hY hU hπY hL hpres' hC hcone' hM hH hMH' hf hπZ hfπ
      hMf C' hCπ
  constructor
  · intro hc
    have hCπ : C'.IsContractedBy πY := fun x hx => by
      subst hfπ
      simp only [Scheme.Hom.comp_apply, hc x hx]
    exact ⟨hCπ, (key hCπ).1 hc⟩
  · rintro ⟨hCπ, hmem⟩
    exact (key hCπ).2 hmem

end Aux

/-- **Finitely many contractions of the weak log canonical models** (BCHM, Corollary 3.11.2).
Let `π : X ⟶ U` be a morphism over `ℂ` of normal projective complex varieties, `K` a canonical
divisor of `X` of dimension `n`, `V` a rational affine subspace of the `ℝ`-divisors on `X`, `A`
an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, and suppose `(X, Δ₀)` is klt. For a rational map
`φ : X ⤏ Y` and `π_Y : Y ⟶ U`, there are finitely many contractions `fᵢ : Y ⟶ Zᵢ` over `U` onto
normal varieties projective over `U` such that, for every contraction `f : Y ⟶ Z` over `U` onto a
normal variety projective over `U`, every `ℝ`-Cartier divisor `D` on `Z` and every
`Δ ∈ 𝓦_{φ,A,π}(V)` with `K_Y + φ_* Δ ∼_{ℝ,U} f^* D`, there is an isomorphism `η : Zᵢ ≅ Z` with
`f = fᵢ ≫ η`. -/
@[mmp "thm_bcv_polytopal_contractions"]
public theorem exists_finite_contractions_weakLogCanonicalModelBoundaries
    {X Y U : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    {sU : U ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : Mori.IsProjectiveVariety ℂ sX)
    (hU : Mori.IsProjectiveVariety ℂ sU) [IsNormal U] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y] (πY : Y ⟶ U)
    {n : ℕ} {K : Divisor X} {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {A : QDivisor X} (hA : A.IsEffective) (hAq : A.IsQCartier)
    (hAa : IsRelativelyAmple π (QDivisor.toRDivisor A))
    {Δ₀ : RDivisor X} (hΔ₀ : IsKawamataLogTerminal sX n K Δ₀) (φ : X.RationalMap Y) :
    ∃ (m : ℕ) (Z : Fin m → Scheme.{0}) (sZ : ∀ i, Z i ⟶ Spec (.of ℂ)) (πZ : ∀ i, Z i ⟶ U)
      (f : ∀ i, Y ⟶ Z i),
      (∀ i, IsNormal (Z i) ∧ IsContraction ℂ (sZ i) sY (f i) ∧
        IsGrothendieckProjective (πZ i) ∧ f i ≫ πZ i = πY) ∧
      ∀ (Z' : Scheme.{0}) [IsLocallyNoetherian Z'] [IsNormal Z'] (sZ' : Z' ⟶ Spec (.of ℂ))
        (πZ' : Z' ⟶ U) (f' : Y ⟶ Z'), IsContraction ℂ sZ' sY f' →
        IsGrothendieckProjective πZ' → f' ≫ πZ' = πY →
        ∀ (D : RDivisor Z') (G : RDivisor Y), IsRCartierPullback f' D G →
        ∀ Δ ∈ weakLogCanonicalModelBoundaries sX sY n K π πY φ (QDivisor.toRDivisor A) V,
        RDivisor.RLinearlyEquivalentOver πY
          (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) G →
        ∃ (i : Fin m) (η : Z i ≅ Z'), f' = f i ≫ η.hom := by
  classical
  by_cases hne : ∃ Δ, Δ ∈ weakLogCanonicalModelBoundaries sX sY n K π πY φ
      (QDivisor.toRDivisor A) V
  swap
  · simp only [not_exists] at hne
    refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, ?_⟩
    intro Z' _ _ sZ' πZ' f' _ _ _ D G _ Δ hΔ _
    exact absurd hΔ (hne Δ)
  obtain ⟨Δw, hΔw⟩ := hne
  have hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI : U.IsSeparated := ⟨by
    rw [show (Limits.terminal.from U) = sU ≫ (Limits.terminal.from (Spec (.of ℂ))) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  have hYv : Mori.IsVariety ℂ sY := hΔw.2.isQuasiProjectiveVariety_target.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  have hφ := hΔw.2.isNonPositive.isBirationalContractionOver
  have hπY : πY ≫ sU = sY := comp_eq_of_isNonPositive hπ hYv hΔw.2.isNonPositive
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    Mori.IsProjectiveVariety.of_isProjective hU hφ.isGrothendieckProjective_target hπY
  obtain ⟨r, E, hEinj, hsupp, hP⟩ := isRationalPolytope_weakLogCanonicalModelBoundaries hX hYv hU
    hπ hπY hV hA hAq hAa hΔ₀ hφ
  set W := weakLogCanonicalModelBoundaries sX sY n K π πY φ (QDivisor.toRDivisor A) V with hW
  set c : RDivisor X → (Fin r → ℝ) := fun D i => D.coeff (E i) with hc
  have hcomp : IsCompact (c '' W) := isCompact_of_isRationalPolytope hP
  choose Ξ hΞ ι hfin C hC hcone ε hε hpert using fun x : W =>
    exists_relativeClosedConeOfCurves_eq_add_hull_of_mem_weakLogCanonicalModelBoundaries hX hU hπ
      hπY hφ hV hA hAq hAa hΔ₀ x.2
  haveI := hfin
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover (fun x : W => Metric.ball (c x.1) (ε x))
    (fun x => Metric.isOpen_ball) (by
      rintro y ⟨Δ, hΔ, rfl⟩
      exact Set.mem_iUnion.2 ⟨⟨Δ, hΔ⟩, Metric.mem_ball_self (hε ⟨Δ, hΔ⟩)⟩)
  let Good : (Σ l : t, Set (ι l.1)) → Prop := fun σ =>
    ∃ (Z : Scheme.{0}) (sZ : Z ⟶ Spec (.of ℂ)) (πZ : Z ⟶ U) (f : Y ⟶ Z),
      IsNormal Z ∧ IsContraction ℂ sZ sY f ∧ IsGrothendieckProjective πZ ∧ f ≫ πZ = πY ∧
      ∀ C' : ProperCurve sY, C'.IsContractedBy f ↔ ∃ h : C'.IsContractedBy πY,
        C'.relativeClass πY h ∈ PointedCone.hull ℝ
          ((fun j => (C σ.1.1 j).relativeClass πY (hC σ.1.1 j)) '' σ.2)
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {σ // Good σ}
  choose Z sZ πZ f hZ using fun i : Fin m => (e.symm i).2
  refine ⟨m, Z, sZ, πZ, f, fun i => ⟨(hZ i).1, (hZ i).2.1, (hZ i).2.2.1, (hZ i).2.2.2.1⟩, ?_⟩
  intro Z' _ _ sZ' πZ' f' hf' hπZ' hff D G hG Δ hΔ hlin
  obtain ⟨x, hxt, hdist⟩ : ∃ x : W, x ∈ t ∧ dist (c Δ) (c x.1) < ε x := by
    have := ht ⟨Δ, hΔ, rfl⟩
    simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using this
  have hclose : ∀ P, |Δ.coeff P - x.1.coeff P| < ε x := by
    intro P
    by_cases hP : P ∈ Set.range E
    · obtain ⟨i, rfl⟩ := hP
      have := (dist_pi_lt_iff (hε x)).1 hdist i
      simpa [Real.dist_eq, hc] using this
    · have h1 : Δ.coeff P = 0 := by
        by_contra h
        exact hP (hsupp Δ hΔ P h)
      have h2 : x.1.coeff P = 0 := by
        by_contra h
        exact hP (hsupp x.1 x.2 P h)
      rw [h1, h2, sub_zero, abs_zero]
      exact hε x
  obtain ⟨m', s', L', hL', heq', -⟩ := hΔ.2.isRelativelyNef
  have hcartΔ : IsCartierCombination
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) :=
    ⟨m', s', L', hL', heq'⟩
  obtain ⟨H, hH, hnum⟩ := hpert x Δ hΔ.1.1 hclose hcartΔ
  have hMG := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ)
    (sX := sY) hlin
  have hiff := isContractedBy_iff_mem_hull_of_isRCartierPullback hYp hU hπY (hΞ x) (hC x)
    (hcone x) hΔ.2.isRelativelyNef ⟨H, hH, hnum⟩ hf' hπZ' hff hG hMG
  have hgood : Good ⟨⟨x, hxt⟩, {j | (C x j).IsContractedBy f'}⟩ :=
    ⟨Z', sZ', πZ', f', inferInstance, hf', hπZ', hff, hiff⟩
  set i := e ⟨_, hgood⟩ with hi
  have hσ : (e.symm i).1 = ⟨⟨x, hxt⟩, {j | (C x j).IsContractedBy f'}⟩ :=
    congrArg Subtype.val (e.symm_apply_apply _)
  obtain ⟨hZn, hfc, hZp, hfπ, hcurves⟩ := hZ i
  rw [hσ] at hcurves
  have hZ₁ := isProjectiveVariety_target_of_isContraction hU hπY hfc hZp hfπ
  have hZ₂ := isProjectiveVariety_target_of_isContraction hU hπY hf' hπZ' hff
  obtain ⟨η, hη⟩ := IsContraction.exists_iso_comp_eq_of_isContractedBy_iff hYp hZ₁ hZ₂ hfc hf'
    (fun C' => (hcurves C').trans (hiff C').symm)
  exact ⟨i, η, hη.symm⟩

end MMP.BCHM
