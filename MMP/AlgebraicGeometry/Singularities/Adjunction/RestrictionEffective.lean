module
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection
public import MMP.AlgebraicGeometry.Intersection.RCartierPresentation
public import MMP.Algebra.BigOperators.EquivFin

/-!
# Restrictions of effective divisors are effective

Let `X` be a Noetherian integral normal scheme, `P` a prime divisor of `X`, and `j : S ⟶ X` a
closed immersion of an integral normal scheme with image `P`. Let `D = ∑ d_G G` be an
`ℝ`-divisor with `d_G ≥ 0`, with coefficient zero along `P`, each of whose components `G` has a
Cartier multiple `m_G G`. Then `D = ∑ (d_G / m_G) (m_G G)` is `ℝ`-Cartier, its restriction
`D|_S` (`RDivisor.IsRestriction`) is effective, and `D|_S ≠ 0` as soon as some component `G` of
`D` meets `P`.

## Main results

* `RDivisor.isCartierCombination_and_isRestriction_nonneg`: `D` is `ℝ`-Cartier, every
  restriction `G` of `D` to `S` satisfies `0 ≤ G`, and `G ≠ 0` if some prime divisor `Q` with
  `0 < coeff_Q D` meets `P`.

## Implementation notes

In [BCHM], `X` is a normal complex variety and `S ⊆ X` a normal prime divisor. Here
`j : S ⟶ X` is a closed immersion with image the prime divisor `P`, and `X` is a Noetherian
integral normal scheme, as in `RDivisor.existsUnique_isRestriction`. The condition `G ≠ S` on
the components of `D` is the hypothesis `coeff_P D = 0`, and only the components of `D` (the
prime divisors with nonzero coefficient) are required to have a Cartier multiple. The conclusion
about `D|_S` is stated for every restriction `G` of `D`; by `RDivisor.existsUnique_isRestriction`
there is exactly one.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Aux

/-- A rational function which is, at a point `x`, the image of a unit of `𝒪_{X,x}` has order zero
along every prime divisor through `x`. -/
private theorem ord_eq_zero_of_isUnit_stalk' {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {x : X} {W : irreducibleComponents X} (hx : x ∈ W.1)
    (φ : (RationalFunctions X)ˣ) (a : (X.presheaf.stalk x)ˣ)
    (ha : (stalkToRationalFunctions X hx).hom a = (φ : RationalFunctions X) W)
    (E : PrimeDivisor X) (hE : x ∈ E.support) : E.ord φ = 0 := by
  have hspec : E.genericPoint ⤳ x := by
    rwa [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  obtain rfl : W = E.component :=
    eq_of_mem_irreducibleComponents hx (E.support_subset_component hE)
  rw [PrimeDivisor.ord_eq_ordUnit]
  refine PrimeDivisor.ordUnit_eq_zero_of_isUnit E
    ((a.isUnit).map (X.presheaf.stalkSpecializes hspec).hom) ?_
  rw [E.toComponent_stalkSpecializes hspec hx, ha]
  rfl

/-- If the pull-back `B'` of an effective Cartier divisor `B` along `j` has coefficient `0` along
every prime divisor through `y`, then `B` has coefficient `0` along every prime divisor through
`j y`. -/
private theorem coeff_eq_zero_of_isPullback_of_forall {X S : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ X)
    {B : Divisor X} (hBc : B.IsCartier) (hB0 : 0 ≤ B)
    {hB : ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ B.supp}
    {B' : Divisor S} (h : B.IsPullback j hB B') {y : S}
    (hy : ∀ F : PrimeDivisor S, y ∈ F.support → B'.coeff F = 0)
    (E : PrimeDivisor X) (hE : j y ∈ E.support) : B.coeff E = 0 := by
  have hyB' : y ∉ B'.supp := fun hmem => by
    obtain ⟨F, hF, hyF⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact hF (hy F hyF)
  obtain ⟨U, hxU, φ, hφ⟩ := hBc (j y)
  obtain ⟨a, ha⟩ := (h.isLocalEquation hφ).exists_unit_stalk (show y ∈ j ⁻¹ᵁ U from hxU) hyB'
    (mem_pointComponent y)
  obtain ⟨s, hs⟩ := exists_stalk_eq_of_forall_zero_le_ord (mem_pointComponent (j y)) φ
    fun E hE => by rw [← hφ E ⟨j y, hE, hxU⟩]; exact hB0 E
  set Z := pointComponent y
  set z := componentGenericPoint S Z
  have hzy : z ⤳ y := (isGenericPoint_componentGenericPoint S Z).specializes
    (mem_pointComponent y)
  have hgzy : j z ⤳ j y := j.base.hom.map_specializes hzy
  have hzU : j z ∈ U := hgzy.mem_open U.isOpen hxU
  have hWz : j z ∈ (pointComponent (j y)).1 :=
    MMP.Fourfold.mem_irreducibleComponent_of_irreducibleSpace _ _
  obtain ⟨a₀, ha₀⟩ := hφ.exists_unit_stalk hzU (hB Z) hWz
  have hs₀ : (X.presheaf.stalkSpecializes hgzy).hom s = a₀ := by
    apply stalkToRationalFunctions_injective hWz
    rw [ha₀]
    change (X.presheaf.stalkSpecializes hgzy ≫ X.presheaf.stalkSpecializes _).hom s = _
    rw [TopCat.Presheaf.stalkSpecializes_comp]
    exact hs
  have hsa : (j.stalkMap y).hom s = a := by
    apply stalkToRationalFunctions_injective (mem_pointComponent y)
    rw [ha]
    have e1 := congrArg Units.val ((pullbackLocalEquation_apply j hB hφ Z hzU).trans
      (pullbackComponent_eq hB hφ hzU hWz a₀ ha₀))
    change ((pullbackLocalEquation j hB hφ : (RationalFunctions S)ˣ) : RationalFunctions S) Z =
      (j.stalkMap z).hom a₀ at e1
    rw [e1, ← hs₀]
    change _ = (j.stalkMap z).hom ((X.presheaf.stalkSpecializes hgzy).hom s)
    rw [Scheme.Hom.stalkSpecializes_stalkMap_apply]
    rfl
  have hsu : IsUnit s := (isUnit_map_iff (j.stalkMap y).hom s).mp (hsa ▸ a.isUnit)
  exact (hφ E ⟨j y, hE, hxU⟩).trans
    (ord_eq_zero_of_isUnit_stalk' (mem_pointComponent (j y)) φ hsu.unit hs E hE)

/-- A divisor with coefficient zero along `P` does not contain the image of the generic point of
`S` in its support. -/
private theorem notMem_supp_of_coeff_eq_zero' {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsIntegral S] (j : S ⟶ X) (P : PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) (L : Divisor X) (hL : L.coeff P = 0) :
    ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ L.supp := by
  intro Z hZ
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hZ
  have hZ' : (Z : Set S) = Set.univ := by
    have h : ∀ T ∈ irreducibleComponents S, T = Set.univ := by
      rw [irreducibleComponents_eq_singleton]; exact fun T hT => hT
    exact h _ Z.2
  have hgen : IsGenericPoint (componentGenericPoint S Z) (Set.univ : Set S) :=
    hZ' ▸ isGenericPoint_componentGenericPoint S Z
  have hξ : P.genericPoint ∈ Set.range j.base := by
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs⟩ := hξ
  have h1 : j (componentGenericPoint S Z) ⤳ P.genericPoint := by
    rw [← hs]
    exact j.base.hom.map_specializes (hgen.specializes (Set.mem_univ s))
  have h2 : j (componentGenericPoint S Z) ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at h2
  have h3 : j (componentGenericPoint S Z) = P.genericPoint := (h1.antisymm h2).eq
  rw [h3, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at hx
  obtain rfl := MMP.Positivity.PrimeDivisor.eq_of_genericPoint_specializes hx
  exact hE hL

/-- The value of the `ℝ`-divisor of a divisor at a prime divisor is its integral coefficient. -/
private theorem toRDivisor_apply' {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y]
    (B : Divisor Y) (E : PrimeDivisor Y) : (Divisor.toRDivisor B) E = ((B.coeff E : ℤ) : ℝ) := by
  rw [← Divisor.coeff_toRDivisor]
  rfl

end Aux

/-- An `ℝ`-divisor is the combination of the `ℝ`-divisors of the multiples `L Q` of its components
`Q`, with coefficients `D Q / m Q`. -/
public theorem RDivisor.eq_sum_toRDivisor_of_coeff {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] (D : RDivisor X) (m : PrimeDivisor X → ℕ) (L : PrimeDivisor X → Divisor X)
    (hmR : ∀ Q, (m Q : ℝ) ≠ 0) (hLc : ∀ Q, (L Q).coeff Q = (m Q : ℤ))
    (hLR : ∀ Q R, Q ≠ R → (L Q).coeff R = 0) :
    D = ∑ Q ∈ D.support, (D Q / (m Q : ℝ)) • Divisor.toRDivisor (L Q) := by
  refine Finsupp.ext fun R => ?_
  rw [Finsupp.finset_sum_apply]
  by_cases hR : R ∈ D.support
  · rw [Finset.sum_eq_single R]
    · rw [Finsupp.smul_apply, toRDivisor_apply', hLc, smul_eq_mul]
      push_cast
      field_simp [hmR R]
    · intro Q _ hQR
      rw [Finsupp.smul_apply, toRDivisor_apply', hLR Q R hQR]
      simp
    · exact fun h => absurd hR h
  · rw [Finset.sum_eq_zero]
    · simpa using hR
    · intro Q hQ
      rw [Finsupp.smul_apply, toRDivisor_apply', hLR Q R (fun h => hR (h ▸ hQ))]
      simp

/-- A combination of Cartier divisors without `P` in their support, equal to `D`, gives the
restriction of `D` to `P` as the same combination of their pull-backs. -/
public theorem RDivisor.isRestriction_sum_toRDivisor {X S : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ X) (P : PrimeDivisor X)
    (D : RDivisor X) (T : Finset (PrimeDivisor X)) (r : PrimeDivisor X → ℝ)
    (L : PrimeDivisor X → Divisor X) (L' : PrimeDivisor X → Divisor S)
    (hc : ∀ Q ∈ T, (L Q).IsCartier) (hP : ∀ Q ∈ T, (L Q).coeff P = 0)
    (hD : D = ∑ Q ∈ T, r Q • Divisor.toRDivisor (L Q))
    (hgen : ∀ Q ∈ T, ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ (L Q).supp)
    (hL' : ∀ Q (hQ : Q ∈ T), (L Q).IsPullback j (hgen Q hQ) (L' Q)) :
    D.IsRestriction j P (∑ Q ∈ T, r Q • Divisor.toRDivisor (L' Q)) := by
  refine ⟨T.card, fun i => r (T.equivFin.symm i).1, fun i => L (T.equivFin.symm i).1,
    fun i => L' (T.equivFin.symm i).1, fun i => hc _ (T.equivFin.symm i).2,
    fun i => hP _ (T.equivFin.symm i).2, ?_,
    fun i => ⟨hgen _ (T.equivFin.symm i).2, hL' _ (T.equivFin.symm i).2⟩, ?_⟩
  · rw [T.sum_equivFin_symm fun Q => r Q • Divisor.toRDivisor (L Q)]
    exact hD
  · exact (T.sum_equivFin_symm fun Q => r Q • Divisor.toRDivisor (L' Q)).symm

/-- If `G = ∑ (d_Q / m_Q) j^* (L Q)` for pull-backs of Cartier multiples `L Q = m_Q Q` of the
components `Q` of an effective `D`, then `G` is effective, and nonzero if some component of `D`
meets the image of `j`. -/
public theorem RDivisor.nonneg_and_ne_zero_of_eq_sum_toRDivisor {X S : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral S]
    [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S] (j : S ⟶ X) [IsClosedImmersion j]
    (P : PrimeDivisor X) (hP : Set.range j.base = (P.support : Set X))
    (D : RDivisor X) (hD : 0 ≤ D) (m : PrimeDivisor X → ℕ) (hm : ∀ Q, 0 < m Q)
    (L : PrimeDivisor X → Divisor X) (hLc : ∀ Q, (L Q).coeff Q = (m Q : ℤ))
    (hLnn : ∀ Q E, 0 ≤ (L Q).coeff E) (hmc : ∀ Q ∈ D.support, (L Q).IsCartier)
    (hgen : ∀ Q ∈ D.support, ∀ Z : irreducibleComponents S,
      j (componentGenericPoint S Z) ∉ (L Q).supp)
    (L' : PrimeDivisor X → Divisor S)
    (hL' : ∀ Q (hQ : Q ∈ D.support), (L Q).IsPullback j (hgen Q hQ) (L' Q))
    {G : RDivisor S}
    (hG : G = ∑ Q ∈ D.support, (D Q / (m Q : ℝ)) • Divisor.toRDivisor (L' Q)) :
    0 ≤ G ∧ ((∃ Q : PrimeDivisor X, 0 < D.coeff Q ∧
      ((Q.support : Set X) ∩ (P.support : Set X)).Nonempty) → G ≠ 0) := by
  have hnn : ∀ Q ∈ D.support, ∀ F : PrimeDivisor S, 0 ≤ (L' Q).coeff F := fun Q hQ F =>
    MMP.Fourfold.coeff_nonneg_of_isPullback_of_isEffectiveOn (V := ⊤) (hmc Q hQ)
      (fun E _ => hLnn Q E) (hL' Q hQ) F ((F.genericPoint_mem_iff _).mp trivial)
  have hGF : ∀ F, G F = ∑ Q ∈ D.support, D Q / (m Q : ℝ) * ((L' Q).coeff F : ℝ) := fun F => by
    rw [hG, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finsupp.smul_apply, toRDivisor_apply', smul_eq_mul]
  have hterm : ∀ Q ∈ D.support, ∀ F, 0 ≤ D Q / (m Q : ℝ) * ((L' Q).coeff F : ℝ) :=
    fun Q hQ F => mul_nonneg (div_nonneg (hD Q) (by positivity)) (by exact_mod_cast hnn Q hQ F)
  refine ⟨fun F => ?_, ?_⟩
  · rw [Finsupp.zero_apply, hGF]
    exact Finset.sum_nonneg fun Q hQ => hterm Q hQ F
  · rintro ⟨Q₀, hQ₀, x, hxQ, hxP⟩ hG0
    have hQ₀T : Q₀ ∈ D.support := Finsupp.mem_support_iff.mpr hQ₀.ne'
    obtain ⟨y, rfl⟩ : x ∈ Set.range j.base := hP ▸ hxP
    have hzero : ∀ F : PrimeDivisor S, (L' Q₀).coeff F = 0 := fun F => by
      have h0 : G F = 0 := by rw [hG0]; rfl
      rw [hGF] at h0
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ => hterm Q hQ F).mp h0 Q₀ hQ₀T
      have := (mul_eq_zero.mp h1).resolve_left (div_pos hQ₀ (by exact_mod_cast hm Q₀)).ne'
      exact_mod_cast this
    have := coeff_eq_zero_of_isPullback_of_forall j (hmc Q₀ hQ₀T) (fun E => hLnn Q₀ E)
      (hL' Q₀ hQ₀T) (fun F _ => hzero F) Q₀ hxQ
    rw [hLc] at this
    exact (hm Q₀).ne' (by exact_mod_cast this)

/-- Let `X` be a Noetherian integral normal scheme, `P` a prime divisor of `X` and `j : S ⟶ X`
a closed immersion of an integral normal scheme with image `P`. Let `D ≥ 0` be an `ℝ`-divisor
with `coeff_P D = 0` each of whose components has a Cartier multiple. Then `D` is `ℝ`-Cartier,
every restriction `G = D|_S` of `D` to `S` is effective, and `G ≠ 0` if some component of `D`
meets `P`. -/
@[mmp "lem_bsl_restriction_effective"]
public theorem RDivisor.isCartierCombination_and_isRestriction_nonneg {X S : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsIntegral S]
    [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ X) [IsClosedImmersion j]
    (P : PrimeDivisor X) (hP : Set.range j.base = (P.support : Set X))
    (D : RDivisor X) (hD : 0 ≤ D) (hDP : D.coeff P = 0)
    (hcart : ∀ Q ∈ D.support, ∃ m : ℕ, 0 < m ∧
      Divisor.IsCartier ((m : ℤ) • (Finsupp.single Q 1 : Divisor X))) :
    Flips.IsCartierCombination D ∧
      ∀ G : RDivisor S, D.IsRestriction j P G →
        0 ≤ G ∧ ((∃ Q : PrimeDivisor X, 0 < D.coeff Q ∧
          ((Q.support : Set X) ∩ (P.support : Set X)).Nonempty) → G ≠ 0) := by
  classical
  haveI : CompactSpace S := j.isClosedEmbedding.compactSpace
  choose m hm hmc using fun Q : PrimeDivisor X => (by
    by_cases hQ : Q ∈ D.support
    · obtain ⟨m, hm, hc⟩ := hcart Q hQ
      exact ⟨m, hm, fun _ => hc⟩
    · exact ⟨1, one_pos, fun h => absurd h hQ⟩ :
      ∃ m : ℕ, 0 < m ∧ (Q ∈ D.support →
        Divisor.IsCartier ((m : ℤ) • (Finsupp.single Q 1 : Divisor X))))
  set L : PrimeDivisor X → Divisor X := fun Q => (m Q : ℤ) • (Finsupp.single Q 1 : Divisor X)
    with hL
  have hLc : ∀ Q, (L Q).coeff Q = (m Q : ℤ) := fun Q => by
    simp [hL, DivisorWithCoeffs.coeff_apply]
  have hLR : ∀ Q R, Q ≠ R → (L Q).coeff R = 0 := fun Q R h => by
    simp [hL, DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, h.symm]
  have hmR : ∀ Q, (m Q : ℝ) ≠ 0 := fun Q => by exact_mod_cast (hm Q).ne'
  have hLnn : ∀ Q E, 0 ≤ (L Q).coeff E := fun Q E => by
    by_cases hEQ : Q = E
    · subst hEQ; rw [hLc]; exact_mod_cast (hm Q).le
    · rw [hLR Q E hEQ]
  have hdecomp := RDivisor.eq_sum_toRDivisor_of_coeff D m L hmR hLc hLR
  have hTP : ∀ Q ∈ D.support, Q ≠ P := fun Q hQ hQP => by
    subst hQP
    exact (Finsupp.mem_support_iff.mp hQ) hDP
  have hLP : ∀ Q ∈ D.support, (L Q).coeff P = 0 := fun Q hQ => hLR Q P (hTP Q hQ)
  have hgen : ∀ Q ∈ D.support, ∀ Z : irreducibleComponents S,
      j (componentGenericPoint S Z) ∉ (L Q).supp :=
    fun Q hQ => notMem_supp_of_coeff_eq_zero' j P hP (L Q) (hLP Q hQ)
  have hex : ∀ Q (hQ : Q ∈ D.support), ∃ L' : Divisor S, (L Q).IsPullback j (hgen Q hQ) L' :=
    fun Q hQ => (hmc Q hQ).exists_isPullback (hgen Q hQ)
  choose! L' hL' using hex
  have hCart : Flips.IsCartierCombination D := by
    rw [hdecomp]
    exact Flips.isCartierCombination_sum_smul_toRDivisor D.support (fun Q => D Q / (m Q : ℝ)) L
      hmc
  refine ⟨hCart, fun G hG => ?_⟩
  have hGeq := (RDivisor.existsUnique_isRestriction j P hP D hCart hDP).unique hG
    (RDivisor.isRestriction_sum_toRDivisor j P D D.support (fun Q => D Q / (m Q : ℝ)) L L'
      hmc hLP hdecomp hgen hL')
  exact RDivisor.nonneg_and_ne_zero_of_eq_sum_toRDivisor j P hP D hD m hm L hLc hLnn hmc hgen L'
    hL' hGeq

end MMP.Mori
