module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimum
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus

/-!
# Coefficients of a divisor minus the pull-back of its vertical minimum

Let `h : V ⟶ T` be a surjective morphism of locally Noetherian integral schemes with `T` normal,
`G` a `ℚ`-divisor on `V` and $D_G$ = `verticalMinimum h G` its vertical minimum. Write
$\operatorname{mult}_Q$ for the coefficient at a prime divisor $Q$ and $h^*$ for the pull-back of
formal sums `Mori.formalSumPullback h`. For every prime divisor $P$ of `T` there is a prime divisor
$Q$ of `V` lying over $P$ (the closure of $h(Q)$ is $P$) with
$\operatorname{mult}_Q(G - h^* D_G) = 0$.

If some prime divisor over $P$ lies in the support of `G`, take $Q$ over $P$ at which the ratio
$\operatorname{mult}_Q(G) / \operatorname{mult}_Q(h^* P)$ attains its minimum; this works since
$\operatorname{mult}_Q(h^* P) \geq 1$. Otherwise $D_G$ has coefficient $0$ at $P$, and any $Q$ over
$P$ (which exists by Krull's principal ideal theorem applied to a uniformizer of
$\mathcal{O}_{T,P}$ at a point of the fibre over the generic point of $P$) is not in the support of
`G`.

## Main results

* `exists_coeff_sub_pullback_verticalMinimum_eq_zero`: over every prime divisor $P$ of `T` there
  is a prime divisor $Q$ of `V` lying over $P$ with $\operatorname{mult}_Q(G - h^* D_G) = 0$.

## Implementation notes

At a prime divisor $Q$ lying over $P$ the only prime divisor of `T` containing $h(Q)$ is $P$, so
the coefficient $\operatorname{mult}_Q(h^* D_G)$ of the pull-back of formal sums agrees with the
coefficient of the pull-back of the Cartier divisor $D_G$ when `T` is smooth.

[FujinoMori2000] assume `h` proper, `V` normal and `T` smooth. The statement needs only that `h` be
surjective and `T` normal: normality makes $\mathcal{O}_{T,P}$ a discrete valuation ring, and
surjectivity puts the generic point of $P$ in the image of `h`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Proposition 4.2
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

open scoped Classical in
private theorem coeff_verticalMinimum_of_not_exists {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] (h : V ⟶ T)
    [IsDominant h] (G : QDivisor V) (P : Mori.PrimeDivisor T)
    (hP : ¬ ∃ Q ∈ G.support, h Q.genericPoint = P.genericPoint) :
    (verticalMinimum h G).coeff P = 0 := by
  unfold verticalMinimum
  simp only [DivisorWithCoeffs.coeff_apply]
  rw [Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun P' hP' => ?_
  rw [Finsupp.single_apply, if_neg]
  rintro rfl
  exact hP (by simpa using hP')

open scoped Classical in
private theorem exists_coeff_verticalMinimum_eq_div {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] (h : V ⟶ T)
    [IsDominant h] (G : QDivisor V) (P : Mori.PrimeDivisor T)
    (hP : ∃ Q ∈ G.support, h Q.genericPoint = P.genericPoint) :
    ∃ Q : Mori.PrimeDivisor V, h Q.genericPoint = P.genericPoint ∧
    (verticalMinimum h G).coeff P =
      G.coeff Q / formalSumPullback (R := ℚ) h (Pi.single P 1) Q := by
  have key : ∀ (S : Finset ℚ) (hS : S.Nonempty) (p : ℚ → Prop), (∀ x ∈ S, p x) →
      p (S.min' hS) :=
    fun S hS p hp => hp _ (S.min'_mem hS)
  unfold verticalMinimum
  simp only [DivisorWithCoeffs.coeff_apply]
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single P, Finsupp.single_eq_same]
  · have hP' : P ∈ {P : Mori.PrimeDivisor T |
        ∃ Q ∈ G.support, h Q.genericPoint = P.genericPoint} := hP
    rw [dif_pos hP']
    refine key _ _ (fun x => ∃ Q : Mori.PrimeDivisor V, h Q.genericPoint = P.genericPoint ∧
      x = G.coeff Q / formalSumPullback (R := ℚ) h (Pi.single P 1) Q) ?_
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨Q, hQ, rfl⟩ := hx
    exact ⟨Q, hQ, rfl⟩
  · intro P' _ hne
    rw [Finsupp.single_apply, if_neg hne]
  · intro hn
    exact absurd (by simpa using hP) hn

private theorem formalSumPullback_apply_of_genericPoint_eq {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] (h : V ⟶ T)
    [IsDominant h] (F : Mori.PrimeDivisor T → ℚ) (P : Mori.PrimeDivisor T)
    (Q : Mori.PrimeDivisor V) (hQ : h Q.genericPoint = P.genericPoint) :
    formalSumPullback (R := ℚ) h F Q =
      V.ord (functionFieldMap h
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Q.genericPoint • F P := by
  have hc : Order.coheight (h Q.genericPoint) = 1 := hQ ▸ P.coheight_genericPoint
  have hP : AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc = P :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc).trans hQ)
  change (if hc : Order.coheight (h Q.genericPoint) = 1 then _ else _) = _
  rw [dif_pos hc]
  simp only []
  rw [hP]

private theorem epsilon_ord_eq_one {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T]
    [IsNormal T] (P : Mori.PrimeDivisor T) :
    T.ord (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1)
      P.genericPoint = 1 := by
  have := P.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  exact Classical.epsilon_spec (p := fun u : T.functionField => T.ord u P.genericPoint = 1)
    ⟨_, P.ord_algebraMap_of_irreducible hϖ⟩

private theorem isUnit_of_ord_eq_zero {R : Type*} [CommRing R] {x : R} (hx : Ring.ord R x = 0) :
    IsUnit x := by
  rw [Ring.ord, Module.length_eq_zero_iff] at hx
  have : Ideal.span {x} = ⊤ := by
    rw [← Ideal.Quotient.subsingleton_iff]
    exact hx
  rwa [Ideal.span_singleton_eq_top] at this

private theorem one_le_ord_functionFieldMap {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] (h : V ⟶ T)
    [IsDominant h] (P : Mori.PrimeDivisor T) (Q : Mori.PrimeDivisor V)
    (hQ : h Q.genericPoint = P.genericPoint) {u : T.functionField}
    (hu : T.ord u P.genericPoint = 1) :
    1 ≤ V.ord (functionFieldMap h u) Q.genericPoint := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [Scheme.ord_zero] at hu
  have hv : P.divisorialValuation u ≤ 1 := by
    rw [P.divisorialValuation_eq_exp_neg_ord hu0, hu, ← WithZero.exp_zero, WithZero.exp_le_exp]
    norm_num
  obtain ⟨a, ha⟩ := (P.divisorialValuation_le_one_iff u).1 hv
  have hsp : h Q.genericPoint ⤳ P.genericPoint := hQ ▸ specializes_rfl
  have hz : Order.coheight (h Q.genericPoint) = 1 := hQ ▸ P.coheight_genericPoint
  set a' : T.presheaf.stalk (h Q.genericPoint) := (T.presheaf.stalkSpecializes hsp).hom a
    with ha'
  have ha'u : algebraMap (T.presheaf.stalk (h Q.genericPoint)) T.functionField a' = u := by
    rw [ha', Scheme.algebraMap_stalkSpecializes]
    exact ha
  have ha'0 : a' ≠ 0 := by
    rintro h0
    rw [h0, map_zero] at ha'u
    exact hu0 ha'u.symm
  have hord := Scheme.ord_algebraMap_stalk hz ha'0
  have h1 : T.ord u (h Q.genericPoint) = 1 := by rw [hQ]; exact hu
  rw [ha'u, h1] at hord
  have hne : Ring.ord (T.presheaf.stalk (h Q.genericPoint)) a' ≠ 0 := by
    intro h0
    rw [h0] at hord
    simp at hord
  have hnu : ¬ IsUnit a' := fun hu' => hne (Ring.ord_of_isUnit hu')
  set b := ((h.stalkMap Q.genericPoint).hom a') with hb
  have hbu : ¬ IsUnit b := fun hu' =>
    hnu ((isUnit_map_iff (h.stalkMap Q.genericPoint).hom a').1 hu')
  have hfu : functionFieldMap h u =
      algebraMap (V.presheaf.stalk Q.genericPoint) V.functionField b := by
    rw [← ha'u]
    exact MMP.Mori.functionFieldMap_algebraMap_stalk h Q.genericPoint a'
  have hb0 : b ≠ 0 := by
    rintro h0
    rw [h0, map_zero] at hfu
    exact (map_ne_zero _ |>.2 hu0) hfu
  rw [hfu, Scheme.ord_algebraMap_stalk Q.coheight_genericPoint hb0]
  have : Ring.KrullDimLE 1 (V.presheaf.stalk Q.genericPoint) :=
    krullDimLE_of_coheight_le Q.coheight_genericPoint.le
  have htop : Ring.ord (V.presheaf.stalk Q.genericPoint) b ≠ ⊤ :=
    Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hb0)
  have h0 : Ring.ord (V.presheaf.stalk Q.genericPoint) b ≠ 0 := fun h0 =>
    hbu (isUnit_of_ord_eq_zero h0)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hn] at h0 ⊢
  have hn0 : n ≠ 0 := fun e => h0 (by simp [e])
  simp only [ENat.toNat_coe]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0

private theorem exists_primeDivisor_genericPoint_map_eq {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] (h : V ⟶ T)
    [IsDominant h] (x : V) (hx : Order.coheight (h x) = 1) :
    ∃ Q : Mori.PrimeDivisor V, h Q.genericPoint = h x := by
  set φ := (h.stalkMap x).hom with hφ
  have hinj : Function.Injective φ := by
    intro a b hab
    apply IsFractionRing.injective (T.presheaf.stalk (h x)) T.functionField
    apply (functionFieldMap h).injective
    rw [MMP.Mori.functionFieldMap_algebraMap_stalk, MMP.Mori.functionFieldMap_algebraMap_stalk]
    exact congrArg _ hab
  have hmax : IsLocalRing.maximalIdeal (T.presheaf.stalk (h x)) ≠ ⊥ := by
    intro hbot
    have h1 := Stacks.Chow.coheight_fromSpecStalk_eq_height (h x) (IsLocalRing.closedPoint _)
    rw [Scheme.fromSpecStalk_closedPoint, hx] at h1
    have h2 : (IsLocalRing.closedPoint (T.presheaf.stalk (h x))).asIdeal = ⊥ := hbot
    rw [h2, Ideal.height_bot] at h1
    exact absurd h1 one_ne_zero
  obtain ⟨π, hπm, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmax
  have hb0 : φ π ≠ 0 := fun e => hπ0 (hinj (by rw [e, map_zero]))
  have hbm : φ π ∈ IsLocalRing.maximalIdeal (V.presheaf.stalk x) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hπm ⊢
    exact fun hu => hπm ((isUnit_map_iff φ π).1 hu)
  obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le
    (I := Ideal.span {φ π}) (J := IsLocalRing.maximalIdeal (V.presheaf.stalk x))
    ((Ideal.span_singleton_le_iff_mem _).2 hbm)
  have hqp : q.IsPrime := hq.1.1
  have hbq : φ π ∈ q := hq.1.2 (Ideal.mem_span_singleton_self _)
  have hqh : q.height = 1 := by
    apply le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq)
    rw [Order.one_le_iff_pos, pos_iff_ne_zero]
    intro h0
    rw [Ideal.height_eq_zero_iff, IsDomain.minimalPrimes_eq_singleton_bot] at h0
    exact hb0 (by simpa [Set.mem_singleton_iff.1 h0] using hbq)
  have hyh : Order.coheight (V.fromSpecStalk x ⟨q, hqp⟩) = 1 :=
    (Stacks.Chow.coheight_fromSpecStalk_eq_height x ⟨q, hqp⟩).trans hqh
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hyh, ?_⟩
  have hgp := AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hyh
  have hnat := Scheme.SpecMap_stalkMap_fromSpecStalk h (x := x)
  have hhy : h (V.fromSpecStalk x ⟨q, hqp⟩) =
      T.fromSpecStalk (h x) (Spec.map (h.stalkMap x) ⟨q, hqp⟩) := by
    have := congr_arg (fun g => g.base ⟨q, hqp⟩) hnat
    exact this.symm
  have hKrull : Ring.KrullDimLE 1 (T.presheaf.stalk (h x)) := krullDimLE_of_coheight_le hx.le
  have hpm : Ideal.comap φ q = IsLocalRing.maximalIdeal (T.presheaf.stalk (h x)) := by
    have hpp : (Ideal.comap φ q).IsPrime := Ideal.comap_isPrime φ q
    have hne : Ideal.comap φ q ≠ ⊥ := by
      intro h0
      have : π ∈ Ideal.comap φ q := hbq
      rw [h0] at this
      exact hπ0 (by simpa using this)
    exact IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_isPrime_of_ne_bot _ hne)
  have hcl : (Spec.map (h.stalkMap x) ⟨q, hqp⟩ : Spec (T.presheaf.stalk (h x))) =
      IsLocalRing.closedPoint _ := by
    apply PrimeSpectrum.ext
    exact hpm
  exact (congrArg h hgp).trans (hhy.trans (by rw [hcl, Scheme.fromSpecStalk_closedPoint]))

/-- For a surjective morphism `h : V ⟶ T` with `T` normal, a `ℚ`-divisor `G` on `V` and a prime
divisor `P` of `T`, there is a prime divisor `Q` of `V` with `h Q.genericPoint = P.genericPoint`
at which `G` and the pull-back `formalSumPullback h` of `verticalMinimum h G` have equal
coefficients. -/
@[mmp "lem_cbf_vertical_minimum_zero"]
public theorem exists_coeff_sub_pullback_verticalMinimum_eq_zero {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] (h : V ⟶ T)
    [IsDominant h] [Surjective h] (G : QDivisor V) (P : Mori.PrimeDivisor T) :
    ∃ Q : Mori.PrimeDivisor V, h Q.genericPoint = P.genericPoint ∧
      G.coeff Q - formalSumPullback (R := ℚ) h (verticalMinimum h G).coeff Q = 0 := by
  classical
  by_cases hP : ∃ Q ∈ G.support, h Q.genericPoint = P.genericPoint
  · obtain ⟨Q, hQ, hD⟩ := exists_coeff_verticalMinimum_eq_div h G P hP
    have hn := one_le_ord_functionFieldMap h P Q hQ (epsilon_ord_eq_one P)
    refine ⟨Q, hQ, ?_⟩
    rw [formalSumPullback_apply_of_genericPoint_eq h (Pi.single P 1) P Q hQ] at hD
    rw [formalSumPullback_apply_of_genericPoint_eq h (verticalMinimum h G).coeff P Q hQ]
    set n := V.ord (functionFieldMap h
      (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
      Q.genericPoint with hn'
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [hD]
    simp only [Pi.single_eq_same, zsmul_eq_mul, mul_one]
    rw [mul_div_cancel₀ _ hn0, sub_self]
  · obtain ⟨x, hx⟩ := Surjective.surj (f := h) P.genericPoint
    obtain ⟨Q, hQ⟩ := exists_primeDivisor_genericPoint_map_eq h x
      (hx ▸ P.coheight_genericPoint)
    refine ⟨Q, hQ.trans hx, ?_⟩
    have hGQ : G.coeff Q = 0 := by
      by_contra hne
      exact hP ⟨Q, Finsupp.mem_support_iff.2 hne, hQ.trans hx⟩
    rw [hGQ, formalSumPullback_apply_of_genericPoint_eq h (verticalMinimum h G).coeff P Q
      (hQ.trans hx), coeff_verticalMinimum_of_not_exists h G P hP]
    simp

end MMP.Flips
