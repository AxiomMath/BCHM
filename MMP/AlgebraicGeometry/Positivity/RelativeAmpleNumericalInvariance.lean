module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Intersection.NumericalEquivalenceOver
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Intersection.ConeOfCurves.RelativeDivisorDegree
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleBasics
public import MMP.AlgebraicGeometry.Morphisms.HProjective

/-!
# Relative ampleness is a numerical property

Let `k` be an algebraically closed field of characteristic zero, `π : X ⟶ U` a morphism of
projective varieties over `k` with `X` normal, `A` an `ℝ`-Cartier divisor on `X` which is ample
over `U`, and `A'` an `ℝ`-divisor on `X` numerically equivalent to `A` over `U`, that is, `A' - A`
is `ℝ`-Cartier and has degree zero on every curve contracted by `π`. Then `A'` is ample over `U`.

Since `X` is projective, `π` is a projective morphism. By the relative Kleiman criterion
(`Mori.isRelativelyAmple_cartierSheaf_iff_forall_relativeClosedConeOfCurves_pos`), a Cartier
divisor on `X` is `π`-ample if and only if it has positive degree on every nonzero class of the
relative closed cone of curves of `π`, the closure of the cone spanned by the classes of curves
contracted by `π`. The degree of an `ℝ`-Cartier divisor on such a class is determined by its
degrees on curves contracted by `π`, and `A'` and `A` have the same degree on every such curve.

## Main results

* `Flips.IsRelativelyAmple.of_isWeilNumericallyEquivalentOver`: an `ℝ`-divisor numerically
  equivalent over `U` to a `π`-ample one is `π`-ample.

## Implementation notes

In [BCHM] the varieties are defined over `ℂ` and `A'` is assumed to be `ℝ`-Cartier. Here `X` and
`U` are `k`-schemes in `Scheme.{0}` with structure morphisms `sX : X ⟶ Spec k` and
`sU : U ⟶ Spec k`, and `π` is a morphism over `k`, that is, `π ≫ sU = sX`. The scheme `X` is
assumed normal, since `ℝ`-divisors and numerical equivalence over `U` are defined on normal
schemes. Ampleness over `U` is `Flips.IsRelativelyAmple`, which contains a presentation of `A` as a
positive real combination of `π`-ample Cartier divisors; numerical equivalence over `U` is
`Flips.IsWeilNumericallyEquivalentOver`, which records that `A' - A` is `ℝ`-Cartier. Hence `A'` is
automatically `ℝ`-Cartier and needs no separate hypothesis. Both `Flips.IsRelativelyAmple` and
`Flips.IsWeilNumericallyEquivalentOver` are stated under the instances `QuasiCompact sX` and
`CompactSpace X`, which follow from the projectivity of `X`.

The base `U` need not be normal: only the quasi-compactness of `sU` is used, to show that relative
ampleness is an open condition in finitely many `ℝ`-Cartier directions.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Flips

open MMP.Mori

namespace AmpleNumericalInvariance

open RelativeNumericalCurveClasses (linearMap_ext divisorDegree divisorDegree_relativeClass
  presentationDegree presentationDegree_relativeClass
  exists_cartierDivisor_intersectionNumber_eq_divisorDegree
  divisorDegree_pos_of_isRelativelyAmpleCartier)

section Presentation

variable {k : Type} [Field k] {X Y : Scheme.{0}} (sY : Y ⟶ Spec (.of k)) (f : Y ⟶ X)
  [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y]

/-- For a presentation `D = ∑ⱼ rⱼ Lⱼ`, the number `∑ⱼ rⱼ deg_C 𝒪_Y(Lⱼ)` is a value of `D · C`. -/
private theorem isRIntersectionNumber_sum_degreeOn (D : RDivisor Y) {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor Y) (hL : ∀ j, (L j).IsCartier)
    (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) (C : ProperCurve sY) :
    IsRIntersectionNumber k sY D r L C (∑ j, r j * (L j).degreeOn k sY C.ι C.dim_le (hL j)) :=
  ⟨hL, fun j => (L j).degreeOn k sY C.ι C.dim_le (hL j), hD,
    fun j => (isCartierIntersectionNumber_iff_eq_degreeOn C (L j) (hL j) _).2 rfl, rfl⟩

/-- Two presentations of the same `ℝ`-divisor give the same linear form on `N₁(Y/X)`. -/
private theorem presentationDegree_eq_of_eq {m m' : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (hL : ∀ j, (L j).IsCartier) (r' : Fin m' → ℝ) (L' : Fin m' → Divisor Y)
    (hL' : ∀ j, (L' j).IsCartier)
    (h : ∑ j, r j • Divisor.toRDivisor (L j) = ∑ j, r' j • Divisor.toRDivisor (L' j)) :
    presentationDegree sY f r L hL = presentationDegree sY f r' L' hL' := by
  refine linearMap_ext fun C hC => ?_
  rw [presentationDegree_relativeClass, presentationDegree_relativeClass]
  exact (IsRIntersectionNumber.eq_and_linear k sY C).1 _ r L r' L' _ _
    (isRIntersectionNumber_sum_degreeOn sY _ r L hL rfl C)
    (isRIntersectionNumber_sum_degreeOn sY _ r' L' hL' h C)

/-- The form of a concatenation of presentations is the sum of the forms. -/
private theorem presentationDegree_append {m m' : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor Y)
    (r' : Fin m' → ℝ) (L' : Fin m' → Divisor Y) (hA : ∀ j, (Fin.append L L' j).IsCartier)
    (hL : ∀ j, (L j).IsCartier) (hL' : ∀ j, (L' j).IsCartier) :
    presentationDegree sY f (Fin.append r r') (Fin.append L L') hA =
      presentationDegree sY f r L hL + presentationDegree sY f r' L' hL' := by
  simp [presentationDegree, Fin.sum_univ_add]

end Presentation

section Ample

variable {X Y : Scheme.{0}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- If `𝒪_Y(W) ≅ 𝒪_Y(E)` and `𝒪_Y(E)` is `f`-ample, the Cartier divisor `W` is `f`-ample. -/
private theorem isRelativelyAmpleCartier_of_iso {f : Y ⟶ X} [QuasiCompact f] {D : Divisor Y}
    (hD : D.IsCartier) {E : Y.CartierDivisor}
    (e : D.divisorialSheaf ≅ MMP.CartierDivisor.sheaf E)
    (h : MMP.Mori.IsRelativelyAmple f (MMP.CartierDivisor.sheaf E)) :
    IsRelativelyAmpleCartier f D := by
  have := hD.isInvertibleModule_divisorialSheaf
  refine isRelativelyAmpleCartier_of_isRelativelyAmple hD fun y => ?_
  obtain ⟨V, hV, hyV, hamp⟩ := h y
  exact ⟨V, hV, hyV, (Stacks.RelativeVeryAmple.isAmple_congr _ _
    ((RingedSpaceModuleAdjunction.modulePullback (f ⁻¹ᵁ V).ι.toLRSHom.toShHom).mapIso
      e.symm)).mp hamp⟩

/-- A sum of two `f`-ample `ℝ`-divisors is `f`-ample. -/
private theorem isRelativelyAmple_add {f : Y ⟶ X} {A A' : RDivisor Y}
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

/-- A positive multiple of an `f`-ample `ℝ`-divisor is `f`-ample. -/
private theorem isRelativelyAmple_smul {f : Y ⟶ X} {A : RDivisor Y}
    (hA : IsRelativelyAmple f A) {c : ℝ} (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  exact ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, by
    rw [Finset.smul_sum]; simp [smul_smul]⟩

/-- An `f`-ample Cartier divisor is `f`-ample as an `ℝ`-divisor. -/
private theorem isRelativelyAmple_toRDivisor {f : Y ⟶ X} {H : Divisor Y}
    (hH : IsRelativelyAmpleCartier f H) :
    IsRelativelyAmple f (Divisor.toRDivisor H) :=
  ⟨1, fun _ => 1, fun _ => H, le_rfl, fun _ => one_pos, fun _ => hH, by simp⟩

/-- Adding finitely many `f`-ample `ℝ`-divisors to an `f`-ample one keeps it `f`-ample. -/
private theorem isRelativelyAmple_add_sum {f : Y ⟶ X} {ι : Type*} (s : Finset ι)
    {A : RDivisor Y} {Z : ι → RDivisor Y} (hA : IsRelativelyAmple f A)
    (hZ : ∀ i ∈ s, IsRelativelyAmple f (Z i)) :
    IsRelativelyAmple f (A + ∑ i ∈ s, Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, add_left_comm]
    exact isRelativelyAmple_add (hZ j (Finset.mem_insert_self j s))
      (ih fun i hi => hZ i (Finset.mem_insert_of_mem hi))

/-- If `mH + F` and `mH - F` are `f`-ample Cartier divisors and `|u| < 2K`, then
`(2Km)H + uF = (K + u/2)(mH + F) + (K - u/2)(mH - F)` is `f`-ample. -/
private theorem isRelativelyAmple_smul_add_smul {f : Y ⟶ X} {H F : Divisor Y} {m : ℕ}
    (hp : IsRelativelyAmpleCartier f (m • H + F))
    (hn : IsRelativelyAmpleCartier f (m • H + -F)) {K u : ℝ} (hu : |u| < 2 * K) :
    IsRelativelyAmple f ((2 * K * m) • Divisor.toRDivisor H + u • Divisor.toRDivisor F) := by
  have h : (2 * K * m) • Divisor.toRDivisor H + u • Divisor.toRDivisor F =
      (K + u / 2) • Divisor.toRDivisor (m • H + F) +
        (K - u / 2) • Divisor.toRDivisor (m • H + -F) := by
    simp only [map_add, map_neg, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    module
  rw [h]
  exact isRelativelyAmple_add
    (isRelativelyAmple_smul (isRelativelyAmple_toRDivisor hp) (by linarith [neg_abs_le u]))
    (isRelativelyAmple_smul (isRelativelyAmple_toRDivisor hn) (by linarith [le_abs_self u]))

/-- Relative ampleness of `ℝ`-Cartier divisors is open in every finite set of `ℝ`-Cartier
directions, for a proper morphism to a quasi-compact base. -/
private theorem exists_pos_isRelativelyAmple_add_sum_smul {k : Type} [Field k]
    {sZ : X ⟶ Spec (.of k)} [QuasiCompact sZ] (g : Y ⟶ X) [IsProper g]
    {A : RDivisor Y} (hA : IsRelativelyAmple g A)
    {ι : Type*} [Fintype ι] (B : ι → RDivisor Y) (hB : ∀ i, IsCartierCombination (B i)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ι → ℝ, (∀ i, |t i| < δ) →
      IsRelativelyAmple g (A + ∑ i, t i • B i) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sZ
  obtain ⟨M, a, H, hM, ha, hH, rfl⟩ := hA
  choose n b F hFc hBeq using hB
  let i₀ : Fin M := ⟨0, hM⟩
  let Λ := Σ i, Fin (n i)
  have hev : ∀ᶠ m : ℕ in Filter.atTop, 0 < m ∧ ∀ l : Λ,
      IsRelativelyAmpleCartier g (m • H i₀ + F l.1 l.2) ∧
        IsRelativelyAmpleCartier g (m • H i₀ + -F l.1 l.2) :=
    (Filter.eventually_gt_atTop 0).and <| Filter.eventually_all.2 fun l =>
      (Internal.RelativeRealAmplePerturbation.eventually_isRelativelyAmpleCartier_nsmul_add g
        (hH i₀) (hFc l.1 l.2)).and
        (Internal.RelativeRealAmplePerturbation.eventually_isRelativelyAmpleCartier_nsmul_add g
          (hH i₀) (hFc l.1 l.2).neg)
  obtain ⟨m, hm0, hmF⟩ := hev.exists
  set C : ℝ := ∑ l : Λ, (|b l.1 l.2| + 1) with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun l _ => by positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  set δ : ℝ := a i₀ / (m * (C + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (ha i₀) (by positivity)
  refine ⟨δ, hδ0, fun t ht => ?_⟩
  set u : Λ → ℝ := fun l => t l.1 * b l.1 l.2
  set K : Λ → ℝ := fun l => δ * (|b l.1 l.2| + 1) / 2
  have hu : ∀ l, |u l| < 2 * K l := fun l => by
    simp only [u, K, abs_mul]
    nlinarith [ht l.1, abs_nonneg (b l.1 l.2), abs_nonneg (t l.1)]
  set c : ℝ := ∑ l, 2 * K l * m
  have hcδ : c = δ * m * C := by
    simp only [c, K, hC, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hca : c < a i₀ := by
    have h1 : δ * m * (C + 1) = a i₀ := by
      rw [hδ]; field_simp
    rw [hcδ]; nlinarith [mul_pos hδ0 hm]
  set a' : Fin M → ℝ := fun j => a j - if j = i₀ then c else 0
  have ha' : ∀ j, 0 < a' j := fun j => by
    simp only [a']; split_ifs with h
    · subst h; linarith
    · simpa using ha j
  let F' : Λ → RDivisor Y := fun l => Divisor.toRDivisor (F l.1 l.2)
  let H' : RDivisor Y := Divisor.toRDivisor (H i₀)
  have hBsum : ∑ i, t i • B i = ∑ l : Λ, u l • F' l := by
    simp only [hBeq, Finset.smul_sum, smul_smul, u, F', Λ]
    rw [Fintype.sum_sigma]
    rfl
  have hA' : ∑ j, a' j • Divisor.toRDivisor (H j) =
      ∑ j, a j • Divisor.toRDivisor (H j) - c • H' := by
    simp only [a', sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, H']
  have heq : ∑ j, a j • Divisor.toRDivisor (H j) + ∑ i, t i • B i =
      ∑ j, a' j • Divisor.toRDivisor (H j) + ∑ l : Λ, ((2 * K l * m) • H' + u l • F' l) := by
    rw [hA', hBsum, Finset.sum_add_distrib, ← Finset.sum_smul]
    abel
  rw [heq]
  exact isRelativelyAmple_add_sum _ ⟨M, a', H, hM, ha', hH, rfl⟩ fun l _ =>
    isRelativelyAmple_smul_add_smul (hmF l).1 (hmF l).2 (hu l)

end Ample

section Kleiman

variable {k : Type} [Field k] {X Y : Scheme.{0}} (sY : Y ⟶ Spec (.of k)) (f : Y ⟶ X)
  [QuasiCompact sY] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
  [IsAlgClosed k] [CharZero k] (sX : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sY]
  (hfp : IsProjective f) (hfs : f ≫ sX = sY)

include hfp hfs in
/-- The relative Kleiman criterion for a Cartier divisor of `Y`. -/
private theorem isRelativelyAmpleCartier_of_divisorDegree_pos {W : Divisor Y} (hW : W.IsCartier)
    (h : ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < divisorDegree sY f W hW z) :
    IsRelativelyAmpleCartier f W := by
  have : IsIntegral Y := (inferInstance : AlgebraicGeometry.IsVariety k sY).toIsIntegral
  have : IsProper f := hfp.isProper
  obtain ⟨E, ⟨e⟩, hE⟩ := exists_cartierDivisor_intersectionNumber_eq_divisorDegree sY f W hW
  refine isRelativelyAmpleCartier_of_iso hW e
    ((isRelativelyAmple_cartierSheaf_iff_forall_relativeClosedConeOfCurves_pos sX sY f
      hfp hfs E).mpr fun z hz hz0 => ?_)
  rw [hE]
  exact h z hz hz0

include hfp hfs in
/-- Every presentation of an `f`-ample `ℝ`-divisor is positive on `NE̅(Y/X) ∖ 0`. -/
private theorem presentationDegree_pos_of_isRelativelyAmple {A : RDivisor Y}
    (hA : IsRelativelyAmple f A) {m : ℕ} (a : Fin m → ℝ) (M : Fin m → Divisor Y)
    (hM : ∀ j, (M j).IsCartier) (hAeq : A = ∑ j, a j • Divisor.toRDivisor (M j)) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, z ≠ 0 → 0 < presentationDegree sY f a M hM z := by
  obtain ⟨n, r, L, hn, hr, hL, rfl⟩ := hA
  rw [presentationDegree_eq_of_eq sY f a M hM r L (fun j => (hL j).1) hAeq.symm]
  intro z hz hz0
  simp only [presentationDegree, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_pos (fun j _ => mul_pos (hr j)
    (divisorDegree_pos_of_isRelativelyAmpleCartier sY f sX hfp hfs (hL j) z hz hz0))
    Finset.univ_nonempty

include hfp hfs in
/-- Every presentation of an `f`-ample `ℝ`-divisor is nonnegative on `NE̅(Y/X)`. -/
private theorem presentationDegree_nonneg_of_isRelativelyAmple {A : RDivisor Y}
    (hA : IsRelativelyAmple f A) {m : ℕ} (a : Fin m → ℝ) (M : Fin m → Divisor Y)
    (hM : ∀ j, (M j).IsCartier) (hAeq : A = ∑ j, a j • Divisor.toRDivisor (M j)) :
    ∀ z ∈ relativeClosedConeOfCurves sY f, 0 ≤ presentationDegree sY f a M hM z := by
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · exact (presentationDegree_pos_of_isRelativelyAmple sY f sX hfp hfs hA a M hM hAeq z hz hz0).le

end Kleiman

section Arithmetic

/-- If `h ± (δ/2) m ≥ 0` then `|m| ≤ (2/δ) h`. -/
private theorem abs_le_of_nonneg_add_half_smul {δ h m : ℝ} (hδ : 0 < δ)
    (h₁ : 0 ≤ h + δ / 2 * m) (h₂ : 0 ≤ h + -(δ / 2) * m) : |m| ≤ 2 / δ * h := by
  have e : 2 / δ * (δ / 2) = 1 := by field_simp
  have hδ' : 0 ≤ 2 / δ := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hδ' h₁, mul_nonneg hδ' h₂]

/-- Every real number is an integer plus a remainder in `(0, 1]`. -/
private theorem exists_int_sub_mem_Ioc (x : ℝ) : ∃ c : ℤ, 0 < x - c ∧ x - c ≤ 1 :=
  ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
    by push_cast; linarith [Int.le_ceil x]⟩

/-- The rearrangement `N ∑ sᵢ vᵢ = (∑ cᵢ vᵢ - κ h) + κ (h + ∑ (tᵢ/κ) vᵢ)` when
`cᵢ = N sᵢ - tᵢ`. -/
private theorem sum_smul_eq_smul_add_smul {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] {s c t : ι → ℝ} (v : ι → V) (h : V) {N κ : ℝ} (hN : N ≠ 0) (hκ : κ ≠ 0)
    (hct : ∀ i, c i = N * s i - t i) :
    ∑ i, s i • v i =
      (1 / N) • (∑ i, c i • v i - κ • h) + (κ / N) • (h + ∑ i, (t i / κ) • v i) := by
  have hs : ∀ i, s i = 1 / N * c i + κ / N * (t i / κ) := fun i => by
    rw [hct]; field_simp; ring
  simp only [smul_sub, smul_add, Finset.smul_sum, smul_smul]
  rw [show 1 / N * κ = κ / N by ring]
  conv_lhs => simp only [hs, add_smul, Finset.sum_add_distrib]
  abel

/-- If `r h ≤ φ`, `|mᵢ| ≤ B h`, `0 < tᵢ ≤ 1` and `κ + p B < N r`, then `N φ - ∑ tᵢ mᵢ - κ h > 0`
for `h > 0`. -/
private theorem sub_sum_mul_sub_pos {p : ℕ} {N r κ B φ h : ℝ} {t m : Fin p → ℝ} (hN : 0 ≤ N)
    (hNr : κ + p * B < N * r) (hh : 0 < h) (hlow : r * h ≤ φ) (hm : ∀ i, |m i| ≤ B * h)
    (ht0 : ∀ i, 0 < t i) (ht1 : ∀ i, t i ≤ 1) : 0 < N * φ - ∑ i, t i * m i - κ * h := by
  have hb : ∑ i, t i * m i ≤ p * (B * h) := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      show t i * m i ≤ B * h by
        nlinarith [le_abs_self (m i), hm i, abs_nonneg (m i), ht0 i, ht1 i]
  nlinarith [mul_le_mul_of_nonneg_left hlow hN, mul_pos (sub_pos.2 hNr) hh]

end Arithmetic

section NumericalInvariance

variable {k : Type} [Field k] {X Y : Scheme.{0}} (sY : Y ⟶ Spec (.of k)) [QuasiCompact sY]
  [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]

/-- `M ↦ deg_C 𝒪_Y(M)` as an additive map on Cartier divisors. -/
private noncomputable def degreeHom (C : ProperCurve sY) :
    Divisor.cartierSubgroup (X := Y) →+ ℤ where
  toFun L := (L : Divisor Y).degreeOn k sY C.ι C.dim_le L.2
  map_zero' := Divisor.degreeOn_zero' k sY C.ι C.dim_le
  map_add' L₁ L₂ := Divisor.degreeOn_add k sY C.ι C.dim_le L₁.1 L₂.1 L₁.2 L₂.2

/-- The Cartier divisor `∑ cᵢ Mᵢ - κ H` as an element of the Cartier subgroup. -/
private noncomputable def cartierComb {p : ℕ} (c : Fin p → ℤ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) (κ : ℤ) (H : Divisor Y) (hH : H.IsCartier) :
    Divisor.cartierSubgroup (X := Y) :=
  ∑ i, c i • (⟨M i, hM i⟩ : Divisor.cartierSubgroup (X := Y)) - κ • ⟨H, hH⟩

omit [CompactSpace Y] in
private theorem coe_cartierComb {p : ℕ} (c : Fin p → ℤ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) (κ : ℤ) (H : Divisor Y) (hH : H.IsCartier) :
    (cartierComb c M hM κ H hH : Divisor Y) = ∑ i, c i • M i - κ • H := by
  simp [cartierComb]

variable (f : Y ⟶ X)

omit [CompactSpace Y] in
/-- The linear form of `∑ cᵢ Mᵢ - κ H` is `∑ cᵢ (· Mᵢ) - κ (· H)`. -/
private theorem divisorDegree_cartierComb {p : ℕ} (c : Fin p → ℤ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) (κ : ℤ) (H : Divisor Y) (hH : H.IsCartier) :
    divisorDegree sY f _ (cartierComb c M hM κ H hH).2 =
      ∑ i, (c i : ℝ) • divisorDegree sY f (M i) (hM i) - (κ : ℝ) • divisorDegree sY f H hH :=
  linearMap_ext fun C hC => by
    have e : (cartierComb c M hM κ H hH : Divisor Y).degreeOn k sY C.ι C.dim_le
        (cartierComb c M hM κ H hH).2 = degreeHom sY C (cartierComb c M hM κ H hH) := rfl
    refine (divisorDegree_relativeClass sY f _ (cartierComb c M hM κ H hH).2 C hC).trans ?_
    rw [e]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      divisorDegree_relativeClass, cartierComb, map_sub, map_sum, map_zsmul]
    push_cast
    rfl

variable [IsAlgClosed k] [CharZero k] (sX : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsVariety k sX] [AlgebraicGeometry.IsVariety k sY]
  (hfp : IsProjective f) (hfs : f ≫ sX = sY)

include hfp hfs in
/-- If `H + ∑ tᵢ Mᵢ` is `f`-ample whenever all `|tᵢ| < δ`, then on `NE̅(Y/X)` every `Mᵢ` is
bounded by `H`: `|(z · Mᵢ)| ≤ (2/δ) (z · H)`. -/
private theorem abs_divisorDegree_le_of_isRelativelyAmple_add {p : ℕ} {H : Divisor Y}
    (hH : H.IsCartier) {M : Fin p → Divisor Y} (hM : ∀ i, (M i).IsCartier) {δ : ℝ} (hδ : 0 < δ)
    (hpert : ∀ t : Fin p → ℝ, (∀ i, |t i| < δ) →
      IsRelativelyAmple f (Divisor.toRDivisor H + ∑ i, t i • Divisor.toRDivisor (M i)))
    (i : Fin p) : ∀ z ∈ relativeClosedConeOfCurves sY f,
      |divisorDegree sY f (M i) (hM i) z| ≤ 2 / δ * divisorDegree sY f H hH z := by
  have hside : ∀ σ : ℝ, |σ| < δ → ∀ z ∈ relativeClosedConeOfCurves sY f,
      0 ≤ divisorDegree sY f H hH z + σ * divisorDegree sY f (M i) (hM i) z := by
    intro σ hσ z hz
    have h := hpert (Pi.single i σ) fun j => by
      by_cases hj : j = i
      · subst hj; simpa using hσ
      · simpa [Pi.single_apply, hj] using hδ
    have := presentationDegree_nonneg_of_isRelativelyAmple sY f sX hfp hfs h ![1, σ] ![H, M i]
      (fun j => by fin_cases j; exacts [hH, hM i])
      (by simp [Fin.sum_univ_two, Pi.single_apply]) z hz
    simpa [presentationDegree, Fin.sum_univ_two] using this
  intro z hz
  exact abs_le_of_nonneg_add_half_smul hδ
    (hside _ (by rw [abs_of_pos (by positivity)]; linarith) z hz)
    (hside _ (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z hz)

include hfp hfs in
/-- An `ℝ`-divisor `D = ∑ᵢ sᵢ Mᵢ` whose form on `N₁(Y/X)` is that of an `f`-ample `ℝ`-divisor
`A = ∑ⱼ rⱼ Lⱼ` is `f`-ample. -/
private theorem isRelativelyAmple_of_presentationDegree_eq [QuasiCompact sX]
    {m : ℕ} (hm : 1 ≤ m) (r : Fin m → ℝ) (hr : ∀ j, 0 < r j) (L : Fin m → Divisor Y)
    (hL : ∀ j, IsRelativelyAmpleCartier f (L j)) {p : ℕ} (s : Fin p → ℝ) (M : Fin p → Divisor Y)
    (hM : ∀ i, (M i).IsCartier) {D : RDivisor Y} (hD : D = ∑ i, s i • Divisor.toRDivisor (M i))
    (hφ : presentationDegree sY f s M hM = presentationDegree sY f r L (fun j => (hL j).1)) :
    IsRelativelyAmple f D := by
  have : IsProper f := hfp.isProper
  set i₀ : Fin m := ⟨0, hm⟩
  set H := L i₀
  have hHa : IsRelativelyAmpleCartier f H := hL i₀
  have hlow : ∀ z ∈ relativeClosedConeOfCurves sY f,
      r i₀ * divisorDegree sY f H hHa.1 z ≤ presentationDegree sY f s M hM z := fun z hz => by
    rw [hφ]
    simp only [presentationDegree, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.single_le_sum (f := fun j => r j * divisorDegree sY f (L j) (hL j).1 z)
      (fun j _ => mul_nonneg (hr j).le ?_) (Finset.mem_univ i₀)
    rcases eq_or_ne z 0 with rfl | hz0
    · simp
    · exact (divisorDegree_pos_of_isRelativelyAmpleCartier sY f sX hfp hfs (hL j) z hz hz0).le
  obtain ⟨δ, hδ, hpert⟩ := exists_pos_isRelativelyAmple_add_sum_smul (sZ := sX) f
    (isRelativelyAmple_toRDivisor hHa) (fun i => Divisor.toRDivisor (M i))
    (fun i => ⟨1, fun _ => 1, fun _ => M i, fun _ => hM i, by simp; rfl⟩)
  obtain ⟨κ, hκ⟩ := exists_nat_gt (1 / δ)
  have hκpos : (0 : ℝ) < κ := lt_trans (by positivity) hκ
  have hκδ : 1 < κ * δ := by rwa [div_lt_iff₀ hδ] at hκ
  obtain ⟨N, hN⟩ := exists_nat_gt ((κ + p * (2 / δ)) / r i₀)
  have hNr : κ + p * (2 / δ) < N * r i₀ := by rwa [div_lt_iff₀ (hr i₀)] at hN
  have hNpos : (0 : ℝ) < N :=
    pos_of_mul_pos_left (lt_of_le_of_lt (by positivity) hNr) (hr i₀).le
  choose c ht0 ht1 using fun i => exists_int_sub_mem_Ioc ((N : ℝ) * s i)
  set G := cartierComb c M hM κ H hHa.1
  have hGa : IsRelativelyAmpleCartier f G :=
    isRelativelyAmpleCartier_of_divisorDegree_pos sY f sX hfp hfs G.2 fun z hz hz0 => by
      have hsum : ∑ i, (c i : ℝ) * divisorDegree sY f (M i) (hM i) z =
          N * presentationDegree sY f s M hM z -
          ∑ i, (N * s i - c i) * divisorDegree sY f (M i) (hM i) z := by
        simp [sub_mul, presentationDegree, Finset.mul_sum, mul_assoc]
      simp only [G, divisorDegree_cartierComb, LinearMap.sub_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, hsum, Int.cast_natCast]
      exact sub_sum_mul_sub_pos hNpos.le hNr
        (divisorDegree_pos_of_isRelativelyAmpleCartier sY f sX hfp hfs hHa z hz hz0) (hlow z hz)
        (fun i => abs_divisorDegree_le_of_isRelativelyAmple_add sY f sX hfp hfs hHa.1 hM hδ hpert
          i z hz)
        ht0 ht1
  have hA'a := hpert (fun i => (N * s i - c i) / κ) fun i => by
    rw [abs_of_pos (div_pos (ht0 i) hκpos), div_lt_iff₀ hκpos]
    linarith [ht1 i]
  have hGR : Divisor.toRDivisor (G : Divisor Y) =
      ∑ i, (c i : ℝ) • Divisor.toRDivisor (M i) - (κ : ℝ) • Divisor.toRDivisor H := by
    rw [coe_cartierComb, map_sub, map_sum, map_zsmul]
    simp only [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
  rw [hD, sum_smul_eq_smul_add_smul _ (Divisor.toRDivisor H) hNpos.ne' hκpos.ne'
    (c := fun i => (c i : ℝ)) (t := fun i => N * s i - c i) (fun i => by ring), ← hGR]
  exact isRelativelyAmple_add (isRelativelyAmple_smul (isRelativelyAmple_toRDivisor hGa)
    (by positivity)) (isRelativelyAmple_smul hA'a (by positivity))

end NumericalInvariance

section Projective

/-- A morphism from a projective variety to a variety over `k` is projective. -/
private theorem isProjective_of_comp_eq {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : MMP.Mori.IsProjectiveVariety k sX) (hY : AlgebraicGeometry.IsVariety k sY)
    {f : X ⟶ Y} (hf : f ≫ sY = sX) : IsProjective f := by
  have : IsSeparated sY := hY.toIsSeparated
  let γ : X ⟶ Limits.pullback sX sY := Limits.pullback.lift (𝟙 X) f (by simp [hf])
  have : IsClosedImmersion γ :=
    MorphismProperty.of_postcomp (W := @IsClosedImmersion) (W' := @IsSeparated) γ
      (Limits.pullback.fst sX sY) inferInstance
      (by simp only [γ, Limits.pullback.lift_fst]; infer_instance)
  have hγ : γ ≫ Limits.pullback.snd sX sY = f := Limits.pullback.lift_snd _ _ _
  rw [← hγ]
  exact ((MMP.isProjectiveMorphism_of_isClosedImmersion γ).comp
    (hX.isProjective.baseChange sY)).isProjective

end Projective

end AmpleNumericalInvariance

open AmpleNumericalInvariance
open RelativeNumericalCurveClasses (linearMap_ext presentationDegree
  presentationDegree_relativeClass)

/-- **Relative ampleness is numerical.** Let `π : X ⟶ U` be a morphism of projective varieties
over an algebraically closed field `k` of characteristic zero, with `X` normal, `A` an
`ℝ`-Cartier divisor on `X` ample over `U`, and `A'` an `ℝ`-divisor numerically equivalent to `A`
over `U`. Then `A'` is ample over `U`. -/
@[mmp "lem_bcv_ample_numerical_invariance"]
public theorem IsRelativelyAmple.of_isWeilNumericallyEquivalentOver
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {X U : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} [QuasiCompact sX]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX) {A A' : RDivisor X}
    (hA : IsRelativelyAmple π A) (h : IsWeilNumericallyEquivalentOver k sX π A' A) :
    IsRelativelyAmple π A' := by
  haveI hXv : AlgebraicGeometry.IsVariety k sX := hX.toIsVariety
  haveI hUv : AlgebraicGeometry.IsVariety k sU := hU.toIsVariety
  have hfp : IsProjective π := isProjective_of_comp_eq hX hUv hπ
  obtain ⟨m, r, L, hm, hr, hL, hAeq⟩ := hA
  obtain ⟨⟨p, s, M, hM, hP⟩, -, hnum⟩ := h
  replace hP : A' - A = ∑ i, s i • Divisor.toRDivisor (M i) := hP
  have hM' : ∀ j, (Fin.append M L j).IsCartier := fun j =>
    Fin.addCases (motive := fun j => (Fin.append M L j).IsCartier)
      (fun i => by simpa using hM i) (fun i => by simpa using (hL i).1) j
  refine isRelativelyAmple_of_presentationDegree_eq sX π sU hfp hπ hm r hr L hL (Fin.append s r)
    (Fin.append M L) hM' ?_ ?_
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← hP, ← hAeq]
    abel
  · refine linearMap_ext fun C hC => ?_
    rw [presentationDegree_append sX π s M r L hM' hM (fun j => (hL j).1), LinearMap.add_apply]
    have h0 : presentationDegree sX π s M hM (C.relativeClass π hC) = 0 := by
      rw [presentationDegree_relativeClass]
      exact hnum C hC p s M _ 0 Fin.elim0 Fin.elim0 0
        (isRIntersectionNumber_sum_degreeOn sX _ s M hM hP C)
        ⟨fun j => j.elim0, Fin.elim0, by simp, fun j => j.elim0, by simp⟩
    rw [h0, zero_add]

end MMP.Flips
