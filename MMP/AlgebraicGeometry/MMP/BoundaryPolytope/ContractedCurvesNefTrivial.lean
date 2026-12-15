module
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.RelativeDivisorDegree
public import MMP.AlgebraicGeometry.MMP.ConeTheorem.SupportingDivisorStein
public import MMP.AlgebraicGeometry.Intersection.SelfIntersectionHilbertDegree

/-!
# Curves contracted by a contraction trivial for a relatively nef divisor

Let $\pi_Y \colon Y \to U$ be a morphism of projective varieties with $Y$ normal, let $K_Y$ be a
divisor and $\Xi_1$ an $\mathbb{R}$-divisor on $Y$ such that $K_Y + \Xi_1$ is $\mathbb{R}$-Cartier,
and let $C_j$ be curves contracted by $\pi_Y$ with
$\overline{NE}(Y/U) = \overline{NE}(Y/U)_{K_Y + \Xi_1 \ge 0} + \sum_j \mathbb{R}_{\ge 0} [C_j]$.
Let $M$ be an $\mathbb{R}$-Cartier divisor, nef over $U$, with $M - (K_Y + \Xi_1) \equiv_U H$ for a
$\pi_Y$-ample $\mathbb{R}$-Cartier divisor $H$, and let $f \colon Y \to Z$ be a contraction with a
projective morphism $\pi_Z \colon Z \to U$, $\pi_Z \circ f = \pi_Y$, such that $M \cdot C = 0$ for
every curve $C$ contracted by $f$. Then a curve $C$ contracted by $\pi_Y$ is contracted by $f$ if
and only if its class $[C] \in N_1(Y/U)$ lies in the convex cone spanned by the classes $[C_j]$ of
the curves $C_j$ contracted by $f$.

## Main results

* `isContractedBy_iff_relativeClass_mem_hull`: a curve contracted by $\pi_Y$ is contracted by $f$
  if and only if its class lies in the convex cone spanned by the classes $[C_j]$ of the curves
  $C_j$ contracted by $f$.

## Implementation notes

$Y$, $Z$ and $U$ are varieties over an algebraically closed field $k$ of characteristic zero, in
universe `0`, where the source works over $\mathbb{C}$. Neither $U$ nor $Z$ is assumed normal, and
$Z$ is a variety over $k$ through $\pi_Z$. The index $j$ of $C_j$ ranges over an arbitrary type.

$K_Y + \Xi_1$ is given as a combination $\sum_i r_i L_i$ of Cartier divisors $L_i$, and its pairing
with a class $z \in N_1(Y/U)$ is $\sum_i r_i (z \cdot \mathcal{O}_Y(L_i))$, independent of the
presentation. Numerical $f$-triviality of $M$, `IsNumericallyTrivialOver`, is the vanishing of
$M \cdot C$ for every curve $C$ contracted by $f$.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Theorem 3.11.1
-/

open CategoryTheory AlgebraicGeometry Pointwise

namespace MMP.BCHM

open MMP.Mori MMP.Flips
open RelativeNumericalCurveClasses (linearMap_ext divisorDegree presentationDegree
  presentationDegree_relativeClass divisorDegree_pos_of_isRelativelyAmpleCartier)

/-- For a presentation `D = ∑ⱼ rⱼ Lⱼ`, the number `∑ⱼ rⱼ deg_C 𝒪_Y(Lⱼ)` is a value of `D · C`. -/
private theorem isRIntersectionNumber_sum_degreeOn {k : Type} [Field k] {Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of k)) [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y]
    (D : RDivisor Y) {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Y) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sY) :
    IsRIntersectionNumber k sY D r L C (∑ j, r j * (L j).degreeOn k sY C.ι C.dim_le (hL j)) :=
  ⟨hL, fun j => (L j).degreeOn k sY C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- **Curves contracted by a contraction trivial for a relatively nef divisor.** Let `π_Y : Y ⟶ U`
be a morphism of projective varieties with `Y` normal, `K + Ξ₁ = ∑ᵢ rᵢ Lᵢ` an `ℝ`-Cartier divisor,
and `C j` curves contracted by `π_Y` with `NE̅(Y/U) = NE̅(Y/U)_{(K + Ξ₁) ≥ 0} + ∑ⱼ ℝ_{≥0} [C j]`.
Let `M` be `π_Y`-nef with `M - (K + Ξ₁) ≡_U H`, `H` a `π_Y`-ample `ℝ`-Cartier divisor, and
`f : Y ⟶ Z` a contraction with `π_Z : Z ⟶ U` projective, `f ≫ π_Z = π_Y`, such that `M` is
numerically `f`-trivial. Then a curve `C'` contracted by `π_Y` is contracted by `f` if and only if
`[C']` lies in the convex cone spanned by the classes `[C j]` of the curves `C j` contracted by
`f`. -/
@[mmp "lem_bcv_poly_contracted_curves"]
public theorem isContractedBy_iff_relativeClass_mem_hull
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {Y Z U : Scheme.{0}}
    {sY : Y ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [QuasiCompact sY]
    (hY : MMP.Mori.IsProjectiveVariety k sY) (hU : MMP.Mori.IsProjectiveVariety k sU)
    {πY : Y ⟶ U} (hπY : πY ≫ sU = sY)
    {K : Divisor Y} {Ξ₁ : RDivisor Y} {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor Y}
    (hL : ∀ i, (L i).IsCartier)
    (hKΞ : Divisor.toRDivisor K + Ξ₁ = ∑ i, r i • Divisor.toRDivisor (L i))
    {ι : Type*} {C : ι → ProperCurve sY} (hC : ∀ j, (C j).IsContractedBy πY)
    (hcone : (relativeClosedConeOfCurves sY πY : Set (RelativeNumericalCurveClasses sY πY)) =
      {z | z ∈ relativeClosedConeOfCurves sY πY ∧
        0 ≤ ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
          RelativeNumericalCurveClasses.degree sY πY (L i).divisorialSheaf z)} +
      (PointedCone.hull ℝ (Set.range fun j => (C j).relativeClass πY (hC j)) :
        Set (RelativeNumericalCurveClasses sY πY)))
    {M H : RDivisor Y} (hM : MMP.Flips.IsRelativelyNef k sY πY M)
    (hH : IsRelativelyAmple πY H)
    (hMH : IsWeilNumericallyEquivalentOver k sY πY (M - (Divisor.toRDivisor K + Ξ₁)) H)
    {f : Y ⟶ Z} {πZ : Z ⟶ U} (hf : IsContraction k (πZ ≫ sU) sY f) (hπZ : IsProjective πZ)
    (hfπ : f ≫ πZ = πY) (hMf : IsNumericallyTrivialOver k sY f M)
    (C' : ProperCurve sY) (hC' : C'.IsContractedBy πY) :
    C'.IsContractedBy f ↔ C'.relativeClass πY hC' ∈
      PointedCone.hull ℝ
        ((fun j => (C j).relativeClass πY (hC j)) '' {j | (C j).IsContractedBy f}) := by
  classical
  have hYv : AlgebraicGeometry.IsVariety k sY := hY.toIsVariety
  have hUv : AlgebraicGeometry.IsVariety k sU := hU.toIsVariety
  have hpt : AlgebraicGeometry.IsVariety k (𝟙 (Spec (.of k))) := IsVariety.mk
  have hπP : IsProjective πY := by
    have := (MMP.Foundations.projective_proper_operations_of_isVariety k).2.2.2.1
      sY sU (𝟙 _) hYv hUv hpt πY sU hπY (Category.comp_id _)
    refine this.2 ?_
    rw [hπY]
    exact hY.isProjective.isProjective
  haveI hZv : AlgebraicGeometry.IsVariety k (πZ ≫ sU) := hf.isVariety_target
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : IsSeparated (πZ ≫ sU) := hZv.toIsSeparated
  haveI : LocallyOfFiniteType (πZ ≫ sU) := hZv.toLocallyOfFiniteType
  have hZp : MMP.Mori.IsProjectiveVariety k (πZ ≫ sU) :=
    IsProjectiveVariety.of_isProjective hU hπZ rfl
  haveI : AlgebraicGeometry.IsProjectiveVariety k (πZ ≫ sU) := hZp
  obtain ⟨A, hA⟩ := IsProjectiveVariety.exists_isAmple_cartierDivisorSheaf (sX := πZ ≫ sU)
  haveI := hYv
  haveI := hUv
  obtain ⟨d, hd⟩ : ∃ d : RelativeNumericalCurveClasses sY πY →ₗ[ℝ] ℝ, ∀ (T : ProperCurve sY)
      (hT : T.IsContractedBy πY), d (T.relativeClass πY hT) =
        (T.degree k ((Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A)) : ℝ) :=
    ⟨RelativeNumericalCurveClasses.degree sY πY
      ((Scheme.Modules.pullback f).obj (MMP.CartierDivisor.sheaf A)),
      fun T hT => RelativeNumericalCurveClasses.degree_relativeClass _ T hT⟩
  have hdzero : ∀ (T : ProperCurve sY) (hT : T.IsContractedBy πY), T.IsContractedBy f →
      d (T.relativeClass πY hT) = 0 := fun T hT hTf => by
    rw [hd, ProperCurve.degree_pullback_eq_zero_of_isContractedBy f hf.comp_eq T hTf]
    simp
  have hdnonneg : ∀ (T : ProperCurve sY) (hT : T.IsContractedBy πY),
      0 ≤ d (T.relativeClass πY hT) := fun T hT => by
    rw [hd]; exact_mod_cast T.degree_pullback_nonneg hf.comp_eq A hA
  have hdone : ∀ (T : ProperCurve sY) (hT : T.IsContractedBy πY), ¬ T.IsContractedBy f →
      1 ≤ d (T.relativeClass πY hT) := fun T hT hTf => by
    rw [hd]; exact_mod_cast ProperCurve.one_le_degree_pullback_of_not_isContractedBy
      hf.comp_eq A hA hTf
  obtain ⟨m0, s0, M0, hM0, hMeq, hMnef⟩ := hM
  obtain ⟨n, a, A', hn, ha, hAm, hHeq⟩ := hH
  have hA'c : ∀ j, (A' j).IsCartier := fun j => (hAm j).1
  have h0 : ∀ T : ProperCurve sY, IsRIntersectionNumber k sY (0 : RDivisor Y)
      (Fin.elim0 : Fin 0 → ℝ) (Fin.elim0 : Fin 0 → Divisor Y) T 0 := fun T =>
    ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
  have hrel : ∀ (T : ProperCurve sY) (hT : T.IsContractedBy πY),
      presentationDegree sY πY s0 M0 hM0 (T.relativeClass πY hT) =
        presentationDegree sY πY r L hL (T.relativeClass πY hT) +
          presentationDegree sY πY a A' hA'c (T.relativeClass πY hT) := by
    intro T hT
    rw [presentationDegree_relativeClass, presentationDegree_relativeClass,
      presentationDegree_relativeClass]
    have h1 := isRIntersectionNumber_sum_degreeOn sY M s0 M0 hM0 hMeq T
    have h2 := isRIntersectionNumber_sum_degreeOn sY (Divisor.toRDivisor K + Ξ₁) r L hL hKΞ T
    have h3 := isRIntersectionNumber_sum_degreeOn sY H a A' hA'c hHeq T
    have h12 := (IsRIntersectionNumber.eq_and_linear k sY T).2 _ _ _ _ _ _ _ _ 1 (-1) h1 h2
    have h123 := (IsRIntersectionNumber.eq_and_linear k sY T).2 _ _ _ _ _ _ _ _ 1 (-1) h12 h3
    rw [show (1 : ℝ) • ((1 : ℝ) • M + (-1 : ℝ) • (Divisor.toRDivisor K + Ξ₁)) + (-1 : ℝ) • H =
        M - (Divisor.toRDivisor K + Ξ₁) - H by module] at h123
    obtain ⟨-, -, hN⟩ := hMH
    have := hN T hT _ _ _ _ _ _ _ _ h123 (h0 T)
    linarith
  have hμ : presentationDegree sY πY s0 M0 hM0 =
      presentationDegree sY πY r L hL + presentationDegree sY πY a A' hA'c :=
    linearMap_ext fun T hT => by
      rw [LinearMap.add_apply]; exact hrel T hT
  have hμnn : ∀ (T : ProperCurve sY) (hT : T.IsContractedBy πY),
      0 ≤ presentationDegree sY πY s0 M0 hM0 (T.relativeClass πY hT) := fun T hT => by
    rw [presentationDegree_relativeClass]
    exact hMnef T hT _ (isRIntersectionNumber_sum_degreeOn sY M s0 M0 hM0 hMeq T)
  have hηpos : ∀ z ∈ relativeClosedConeOfCurves sY πY, z ≠ 0 →
      0 < presentationDegree sY πY a A' hA'c z := by
    intro z hz hz0
    simp only [presentationDegree, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_pos (fun j _ => mul_pos (ha j)
      (divisorDegree_pos_of_isRelativelyAmpleCartier sY πY sU hπP hπY (hAm j) z hz hz0))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hκapp : ∀ z, presentationDegree sY πY r L hL z =
      ∑ i, r i * (haveI := (hL i).isInvertibleModule_divisorialSheaf
        RelativeNumericalCurveClasses.degree sY πY (L i).divisorialSheaf z) := by
    intro z
    simp [presentationDegree, divisorDegree]
  have hμC' : C'.IsContractedBy f →
      presentationDegree sY πY s0 M0 hM0 (C'.relativeClass πY hC') = 0 := by
    intro hcf
    obtain ⟨-, -, hN⟩ := hMf
    rw [presentationDegree_relativeClass]
    exact hN C' hcf _ _ _ _ _ _ _ _
      (isRIntersectionNumber_sum_degreeOn sY M s0 M0 hM0 hMeq C') (h0 C')
  constructor
  · intro hcf
    have hmem : C'.relativeClass πY hC' ∈ relativeClosedConeOfCurves sY πY := by
      rw [← SetLike.mem_coe, coe_relativeClosedConeOfCurves]
      exact subset_closure (relativeClass_mem_relativeConeOfCurves hC')
    rw [← SetLike.mem_coe, hcone] at hmem
    obtain ⟨z0, ⟨hz0c, hz0κ⟩, w, hw, hsum⟩ := Set.mem_add.mp hmem
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
    have hform : ∀ φ : RelativeNumericalCurveClasses sY πY →ₗ[ℝ] ℝ, φ w =
        ∑ j ∈ c.support, (c j : ℝ) * φ ((C j).relativeClass πY (hC j)) := by
      intro φ
      rw [← hc, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.map_smul_of_tower]
      rfl
    have hz0 : z0 = 0 := by
      by_contra hne
      have h1 := hηpos z0 hz0c hne
      have h2 : 0 ≤ presentationDegree sY πY r L hL z0 := by rw [hκapp]; exact hz0κ
      have h3 : 0 ≤ presentationDegree sY πY s0 M0 hM0 w := by
        rw [hform]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (c j).2 (hμnn _ _)
      have h4 := hμC' hcf
      rw [← hsum, map_add] at h4
      have h5 : presentationDegree sY πY s0 M0 hM0 z0 =
          presentationDegree sY πY r L hL z0 + presentationDegree sY πY a A' hA'c z0 := by
        rw [hμ]; rfl
      linarith
    have hcls : C'.relativeClass πY hC' = w := by rw [← hsum, hz0, zero_add]
    have hdw : d w = 0 := by rw [← hcls]; exact hdzero C' hC' hcf
    rw [hform] at hdw
    have hterm : ∀ j ∈ c.support, (c j : ℝ) * d ((C j).relativeClass πY (hC j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (c j).2 (hdnonneg _ _))).mp hdw
    rw [hcls, ← hc, Finsupp.sum]
    refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨j, ?_, rfl⟩)
    by_contra hnc
    have h1 := hdone (C j) (hC j) hnc
    have hcj : (0 : ℝ) < c j :=
      lt_of_le_of_ne (c j).2 fun h => (Finsupp.mem_support_iff.mp hj) (Subtype.ext h.symm)
    have := hterm j hj
    nlinarith
  · intro hmem
    by_contra hnc
    have h1 := hdone C' hC' hnc
    have key : ∀ x ∈ PointedCone.hull ℝ
        ((fun j => (C j).relativeClass πY (hC j)) '' {j | (C j).IsContractedBy f}),
        d x = 0 := fun x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, hj, rfl⟩ := hx
        exact hdzero _ _ hj
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [LinearMap.map_smul_of_tower, hx, smul_zero]
    have := key _ hmem
    linarith

end MMP.BCHM
