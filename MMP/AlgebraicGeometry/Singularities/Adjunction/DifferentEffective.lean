module
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoincare
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoleOrder
public import MMP.AlgebraicGeometry.Divisor.Restriction.Cartier
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Singularities.Adjunction.ResidueDifferentEffective
public import MMP.AlgebraicGeometry.Curves.PluricanonicalSectionsSeparatePoints

/-!
# The different of an effective boundary is effective

Let `X` be a normal variety over a field `k` of characteristic zero, `S` a normal prime divisor of
`X` with inclusion `j : S ⟶ X`, and `B ≥ 0` an `ℝ`-divisor on `X` with `coeff_S B = 0` such that
`K_X + S + B` is `ℝ`-Cartier. Then the different `Diff_S(B)`
(`RDivisor.IsFormIndependentDifferent`) is effective.

Writing `K_X + S + B` as a convex combination `∑ₖ rₖ (K_X + S + B⁽ᵏ⁾)` of `ℚ`-Cartier divisors
with `B⁽ᵏ⁾ ≥ 0` rational and `rₖ > 0`, linearity of restriction gives
`Diff_S(B) = ∑ₖ rₖ Diff_S(B⁽ᵏ⁾)`. Each `Diff_S(B⁽ᵏ⁾)` is effective, since the Cartier restriction
of `div_X(σ) + S + B⁽ᵏ⁾` to `S` dominates `div_S(Res_S σ)`.

## Main results

* `RDivisor.IsFormIndependentDifferent.nonneg`: if `B ≥ 0` and `Θ = Diff_S(B)`, then `Θ ≥ 0`.

## Implementation notes

The different is the predicate `RDivisor.IsFormIndependentDifferent` on `Θ`, so `Diff_S(B) ≥ 0` is
stated as `0 ≤ Θ` for every `Θ` with `Θ = Diff_S(B)`. The hypothesis of [BCHM] that `K_X + S + B`
be `ℝ`-Cartier is not assumed separately: `Θ = Diff_S(B)` includes a nonzero rational top form `σ`
with `div_X(σ) + S + B` `ℝ`-Cartier. The divisor `S` is given by a closed immersion `j : S ⟶ X`
whose image is the prime divisor `P`, and the dimension of `X` is written `n + 1`, so that the
forms of degree `n + 1` on `X` and `n` on `S` are top forms. [BCHM] works over `ℂ`, whereas
`RDivisor.IsFormIndependentDifferent.nonneg` allows any field `k` of characteristic zero.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Convexity

open Filter Topology

/-- The vertices of a box carry positive weights with barycentre any interior point. -/
private theorem exists_pos_weights_corner {m : ℕ} (a b t : Fin m → ℝ)
    (h : ∀ i, a i < t i ∧ t i < b i) :
    ∃ ρ : (Fin m → Bool) → ℝ, (∀ ε, 0 < ρ ε) ∧ ∑ ε, ρ ε = 1 ∧
      ∀ i, ∑ ε, ρ ε * (if ε i then b i else a i) = t i := by
  classical
  let w : Fin m → Bool → ℝ := fun i x =>
    if x then (t i - a i) / (b i - a i) else (b i - t i) / (b i - a i)
  have hw0 : ∀ i x, 0 < w i x := fun i x => by
    have h1 : 0 < b i - a i := by linarith [(h i).1, (h i).2]
    cases x
    · simpa [w] using div_pos (by linarith [(h i).2] : 0 < b i - t i) h1
    · simpa [w] using div_pos (by linarith [(h i).1] : 0 < t i - a i) h1
  have hw1 : ∀ i, w i true + w i false = 1 := fun i => by
    have h1 : b i - a i ≠ 0 := by linarith [(h i).1, (h i).2]
    simp only [w, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring
  refine ⟨fun ε => ∏ i, w i (ε i), fun ε => Finset.prod_pos fun i _ => hw0 i _, ?_, fun i => ?_⟩
  · have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool)) w
    rw [Fintype.piFinset_univ] at this
    simp only [Fintype.sum_bool, hw1, Finset.prod_const_one] at this
    simpa using this.symm
  · let g : Bool → ℝ := fun x => if x then b i else a i
    have := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
      (fun i' x => w i' x * (if i' = i then g x else 1))
    rw [Fintype.piFinset_univ] at this
    have e1 : ∀ ε : Fin m → Bool, ∏ i', w i' (ε i') * (if i' = i then g (ε i') else 1) =
        (∏ i', w i' (ε i')) * g (ε i) := fun ε => by
      rw [Finset.prod_mul_distrib]
      congr 1
      simp
    simp only [e1] at this
    have e2 : ∏ i', ∑ x : Bool, w i' x * (if i' = i then g x else 1) = t i := by
      rw [Finset.prod_eq_single i]
      · simp only [Fintype.sum_bool, g, w, if_true, Bool.false_eq_true, if_false]
        have h1 : b i - a i ≠ 0 := by linarith [(h i).1, (h i).2]
        field_simp
        ring
      · intro i' _ hi'
        simp [hi', Fintype.sum_bool, hw1]
      · simp
    rw [e2] at this
    simpa [g, mul_comm, Finset.sum_mul] using this.symm

end Convexity

section Decomposition

variable {X : Scheme.{u}}

open scoped Classical in
/-- The coefficients of `∑_{P ∈ s} f(P) P` for a finite set `s` of prime divisors. -/
private theorem coeff_sum_single_coe {R : Type*} [AddCommMonoid R]
    (s : Finset (PrimeDivisor X)) (f : s → R) (Γ : PrimeDivisor X) :
    (∑ i : s, Finsupp.single i.1 (f i) : DivisorWithCoeffs R X).coeff Γ =
      if h : Γ ∈ s then f ⟨Γ, h⟩ else 0 := by
  classical
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨Γ, h⟩ (fun i _ hi => by
      simp only [Finsupp.single_apply]
      exact if_neg fun h' => hi (Subtype.ext h')) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun i _ => by
      simp only [Finsupp.single_apply]
      exact if_neg fun (h' : i.1 = Γ) => h (h' ▸ i.2)

open scoped Classical in
/-- Casting the coefficients of `∑_{P ∈ s} f(P) P` from `ℚ` to `ℝ`. -/
private theorem toRDivisor_sum_single_coe (s : Finset (PrimeDivisor X)) (f : s → ℚ) :
    QDivisor.toRDivisor (∑ i : s, Finsupp.single i.1 (f i)) =
      ∑ i : s, Finsupp.single i.1 ((f i : ℚ) : ℝ) := by
  refine DivisorWithCoeffs.ext' fun Γ => ?_
  rw [QDivisor.coeff_toRDivisor, coeff_sum_single_coe, coeff_sum_single_coe]
  split_ifs <;> simp

/-- A sum `∑_{P ∈ s} f(P) P` with nonnegative rational coefficients is effective and supported
in `s`. -/
private theorem isEffective_support_sum_single (s : Finset (PrimeDivisor X)) (f : s → ℚ)
    (hf : ∀ i, 0 ≤ f i) :
    (∑ i : s, Finsupp.single i.1 (f i) : QDivisor X).IsEffective ∧
      (∑ i : s, Finsupp.single i.1 (f i) : QDivisor X).support ⊆ s := by
  classical
  refine ⟨fun Γ => ?_, fun Γ hΓ => ?_⟩
  · rw [coeff_sum_single_coe]
    split_ifs with h
    · exact hf _
    · exact le_rfl
  · by_contra h
    refine (Finsupp.mem_support_iff.mp hΓ) ?_
    rw [← DivisorWithCoeffs.coeff_apply, coeff_sum_single_coe, dif_neg h]

/-- The `ℚ`-divisor `P`, regarded as an `ℝ`-divisor, is `P`. -/
private theorem toRDivisor_single_one (P : PrimeDivisor X) :
    QDivisor.toRDivisor (Finsupp.single P (1 : ℚ)) = Finsupp.single P (1 : ℝ) := by
  classical
  refine DivisorWithCoeffs.ext' fun E => ?_
  rw [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply,
    Finsupp.single_apply, Finsupp.single_apply]
  split_ifs <;> simp

/-- **A real boundary is a convex combination of rational ones.** Let `B₀` be a `ℚ`-divisor and
`B ≥ 0` an `ℝ`-divisor such that `B₀ + B` is `ℝ`-Cartier. Then `B` is a convex combination, with
positive weights, of effective `ℚ`-divisors `B'ⱼ` supported in `Supp B` such that `B₀ + B'ⱼ` is
`ℚ`-Cartier. -/
private theorem exists_rat_convexCombination_of_isCartierCombination
    [IsLocallyNoetherian X] [IsNormal X] (B₀ : QDivisor X) (B : RDivisor X) (hB : 0 ≤ B)
    (hD : MMP.Flips.IsCartierCombination (QDivisor.toRDivisor B₀ + B)) :
    ∃ (κ : Type) (_ : Fintype κ) (B' : κ → QDivisor X) (r : κ → ℝ), (∀ j, 0 < r j) ∧
      ∑ j, r j = 1 ∧ B = ∑ j, r j • QDivisor.toRDivisor (B' j) ∧
      ∀ j, (B' j).IsEffective ∧ (B' j).support ⊆ B.support ∧ (B₀ + B' j).IsQCartier := by
  classical
  let b : B.support → ℝ := fun i => B.coeff i.1
  have hbsum : ∑ i : B.support, Finsupp.single i.1 (b i) = B := by
    rw [Finset.sum_coe_sort B.support (fun x => Finsupp.single x (B.coeff x))]
    exact Finsupp.sum_single B
  have hbsum' : ∑ i : B.support, b i • QDivisor.toRDivisor (Finsupp.single i.1 (1 : ℚ)) = B := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hbsum
    rw [toRDivisor_single_one, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hCb : MMP.Flips.IsCartierCombination (QDivisor.toRDivisor B₀ +
      ∑ i : B.support, b i • QDivisor.toRDivisor (Finsupp.single i.1 (1 : ℚ))) := by
    rwa [hbsum']
  obtain ⟨b₀, p, w, hiff, -⟩ := MMP.Flips.exists_rat_affineSubspace_isCartierCombination B₀
    (fun i : B.support => Finsupp.single i.1 (1 : ℚ)) ⟨b, hCb⟩
  let c : (Fin p → ℝ) → B.support → ℝ := fun t i => (b₀ i : ℝ) + ∑ j, t j * (w j i : ℝ)
  let cq : (Fin p → ℚ) → B.support → ℚ := fun q i => b₀ i + ∑ j, q j * w j i
  have hccast : ∀ q i, ((cq q i : ℚ) : ℝ) = c (fun j => (q j : ℝ)) i := fun q i => by
    simp [cq, c]
  have hcart : ∀ t : Fin p → ℝ, MMP.Flips.IsCartierCombination (QDivisor.toRDivisor B₀ +
      ∑ i : B.support, c t i • QDivisor.toRDivisor (Finsupp.single i.1 (1 : ℚ))) := fun t => by
    refine (hiff (c t)).2 ⟨t, funext fun i => ?_⟩
    simp [c, Finset.sum_apply]
  obtain ⟨tb, htb⟩ : ∃ tb : Fin p → ℝ, ∀ i, c tb i = b i := by
    obtain ⟨t, ht⟩ := (hiff b).1 hCb
    refine ⟨t, fun i => ?_⟩
    have := congrFun ht i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at this
    simp only [c]
    linarith
  have hb0 : ∀ i, 0 < b i := fun i =>
    lt_of_le_of_ne (by simpa [b, DivisorWithCoeffs.coeff_apply] using Finsupp.le_def.mp hB i.1)
      (Ne.symm (Finsupp.mem_support_iff.mp i.2))
  have hcc : ∀ i, Continuous fun t : Fin p → ℝ => c t i := fun i => by
    simp only [c]
    fun_prop
  have hU : {t : Fin p → ℝ | ∀ i, 0 < c t i} ∈ nhds tb :=
    Filter.eventually_all.2 fun i =>
      continuousAt_const.eventually_lt (hcc i).continuousAt (by rw [htb]; exact hb0 i)
  obtain ⟨a, bb, hab, hbox⟩ := MMP.Fourfold.exists_rat_box_subset hU
  obtain ⟨ρ, hρ0, hρ1, hρv⟩ :=
    exists_pos_weights_corner (fun i => (a i : ℝ)) (fun i => (bb i : ℝ)) tb hab
  let v : (Fin p → Bool) → Fin p → ℚ := fun ε i => if ε i then bb i else a i
  have hvR : ∀ ε i, ((v ε i : ℚ) : ℝ) = if ε i then (bb i : ℝ) else (a i : ℝ) := fun ε i => by
    simp only [v]
    split_ifs <;> rfl
  have hvpos : ∀ ε i, 0 < c (fun j => ((v ε j : ℚ) : ℝ)) i := fun ε i =>
    hbox _ (fun i' => by
      rw [hvR]
      have := hab i'
      split_ifs
      · exact ⟨by linarith [this.1, this.2], le_rfl⟩
      · exact ⟨le_rfl, by linarith [this.1, this.2]⟩) i
  have hcomb : ∀ i, ∑ ε, ρ ε * c (fun i' => ((v ε i' : ℚ) : ℝ)) i = b i := by
    intro i
    have h1 : ∀ ε, ρ ε * c (fun i' => ((v ε i' : ℚ) : ℝ)) i = ρ ε * (b₀ i : ℝ) +
        ∑ j', (ρ ε * ((v ε j' : ℚ) : ℝ)) * (w j' i : ℝ) := fun ε => by
      simp only [c]
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [h1, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hρ1, one_mul, Finset.sum_comm, ← htb i]
    simp only [c]
    congr 1
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [← Finset.sum_mul]
    simp_rw [hvR]
    rw [hρv j']
  refine ⟨Fin p → Bool, inferInstance,
    fun ε => ∑ i : B.support, Finsupp.single i.1 (cq (v ε) i), ρ, hρ0, hρ1, ?_, fun ε => ?_⟩
  · refine DivisorWithCoeffs.ext' fun Γ => ?_
    have h1 : ∀ ε, (ρ ε • QDivisor.toRDivisor
        (∑ i : B.support, Finsupp.single i.1 (cq (v ε) i))).coeff Γ =
        ρ ε * (if h : Γ ∈ B.support then c (fun i' => ((v ε i' : ℚ) : ℝ)) ⟨Γ, h⟩ else 0) := by
      intro ε
      rw [DivisorWithCoeffs.coeff_smul, toRDivisor_sum_single_coe, coeff_sum_single_coe]
      split_ifs with h
      · rw [smul_eq_mul, hccast]
      · simp
    have hsum : (∑ ε, ρ ε • QDivisor.toRDivisor
        (∑ i : B.support, Finsupp.single i.1 (cq (v ε) i))).coeff Γ =
        ∑ ε, (ρ ε • QDivisor.toRDivisor
          (∑ i : B.support, Finsupp.single i.1 (cq (v ε) i))).coeff Γ := by
      simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    rw [hsum]
    by_cases h : Γ ∈ B.support
    · simp only [h1, dif_pos h]
      rw [hcomb ⟨Γ, h⟩]
    · simp only [h1, dif_neg h, mul_zero, Finset.sum_const_zero]
      exact Finsupp.notMem_support_iff.mp h
  · beta_reduce
    obtain ⟨heff, hsupp⟩ := isEffective_support_sum_single B.support (cq (v ε)) fun i => by
      have : (0 : ℝ) < cq (v ε) i := by
        rw [hccast]; exact hvpos ε _
      exact_mod_cast this.le
    refine ⟨heff, hsupp, ?_⟩
    refine MMP.Flips.QDivisor.isQCartier_of_isCartierCombination ?_
    have hDR : QDivisor.toRDivisor (∑ i : B.support, Finsupp.single i.1 (cq (v ε) i)) =
        ∑ i : B.support,
          c (fun j => ((v ε j : ℚ) : ℝ)) i • QDivisor.toRDivisor (Finsupp.single i.1 (1 : ℚ)) := by
      rw [toRDivisor_sum_single_coe]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [toRDivisor_single_one, Finsupp.smul_single, smul_eq_mul, mul_one, hccast]
    rw [map_add, hDR]
    exact hcart _

end Decomposition

section Restriction

variable {X S : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S]
  [IsNormal S]

/-- The zero divisor is its own restriction. -/
private theorem isRestriction_zero {j : S ⟶ X} {P : PrimeDivisor X} :
    (0 : RDivisor X).IsRestriction j P 0 :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, by simp, fun i => i.elim0, by simp⟩

/-- Restriction is linear: finite real combinations of restrictions are restrictions. -/
private theorem isRestriction_sum_smul {j : S ⟶ X} {P : PrimeDivisor X} {ι : Type*}
    (s : Finset ι) (r : ι → ℝ) (D : ι → RDivisor X) (G : ι → RDivisor S)
    (h : ∀ i, (D i).IsRestriction j P (G i)) :
    (∑ i ∈ s, r i • D i).IsRestriction j P (∑ i ∈ s, r i • G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isRestriction_zero (j := j) (P := P))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := RDivisor.IsRestriction.smul_add_smul (h a) ih (r a) 1
    rw [one_smul, one_smul] at this
    exact this

/-- A closed immersion whose image is a prime divisor sends the generic point to that of the
divisor. -/
private theorem map_genericPoint_eq_of_range [IsIntegral S] (j : S ⟶ X) (P : PrimeDivisor X)
    (hP : Set.range j.base = (P.support : Set X)) : j (genericPoint S) = P.genericPoint := by
  have hξ : P.genericPoint ∈ Set.range j.base := by
    rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨s, hs⟩ := hξ
  have h1 : j (genericPoint S) ⤳ P.genericPoint := by
    rw [← hs]
    exact j.base.hom.map_specializes ((genericPoint_spec S).specializes (Set.mem_univ s))
  have h2 : j (genericPoint S) ∈ Set.range j.base := ⟨_, rfl⟩
  rw [hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at h2
  exact (h1.antisymm h2).eq

/-- A divisor with coefficient zero along `P` does not contain the image of the generic point of
`S` in its support. -/
private theorem notMem_supp_of_coeff_eq_zero' {R : Type*} [Zero R] [IsIntegral S] (j : S ⟶ X)
    (P : PrimeDivisor X) (hP : Set.range j.base = (P.support : Set X))
    (L : DivisorWithCoeffs R X) (hL : L.coeff P = 0) :
    ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ L.supp := by
  intro Z hZ
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp hZ
  have hZeq : componentGenericPoint S Z = genericPoint S := by
    refine (isGenericPoint_componentGenericPoint S Z).eq ?_
    have h : (Z : Set S) = Set.univ := by
      have h : ∀ T ∈ irreducibleComponents S, T = Set.univ := by
        rw [irreducibleComponents_eq_singleton]; exact fun T hT => hT
      exact h _ Z.2
    rw [h]
    exact genericPoint_spec S
  rw [hZeq, map_genericPoint_eq_of_range j P hP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    ← specializes_iff_mem_closure] at hx
  obtain rfl := MMP.Positivity.PrimeDivisor.eq_of_genericPoint_specializes hx
  exact hE hL

end Restriction

/-- A closed immersion from a normal integral scheme into a normal variety is a normal variety. -/
private theorem isNormalVariety_comp_of_isClosedImmersion {k : Type u} [Field k]
    {X S : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {j : S ⟶ X}
    [IsClosedImmersion j] [IsIntegral S] [IsNormal S] : IsNormalVariety k (j ≫ sX) := by
  haveI := hX.1.toIsSeparated
  haveI := hX.1.toLocallyOfFiniteType
  haveI := hX.1.toQuasiCompact
  exact ⟨(isVariety_iff k (j ≫ sX)).mpr ⟨inferInstance, inferInstance, inferInstance,
    inferInstance⟩, inferInstance⟩

/-- **Effectivity of the different of a `ℚ`-Cartier boundary.** Let `(σ, ρ)` be forms with
`ρ = Res_S σ`, and `B' ≥ 0` a `ℚ`-divisor with `coeff_P B' = 0` such that `div σ + P + B'` is
`ℚ`-Cartier. Then `div σ + P + B'` has a restriction `G` to `S` with `div ρ ≤ G`. -/
private theorem exists_isRestriction_le_of_isQCartier
    {k : Type u} [Field k] [CharZero k] {X S : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    {j : S ⟶ X} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sX)]
    {P : PrimeDivisor X} (hP : Set.range j.base = (P.support : Set X))
    {n : ℕ} (hn : topologicalKrullDim X = (n + 1 : ℕ))
    {σ : RationalTopForms sX (n + 1)} {ρ : RationalTopForms (j ≫ sX) n}
    (hres : IsTopFormResidue sX j σ ρ)
    {B' : QDivisor X} (hB' : B'.IsEffective) (hB'P : B'.coeff P = 0)
    (hQ : (Divisor.toQDivisor (formDivisor sX σ) + Finsupp.single P 1 + B').IsQCartier) :
    ∃ G : RDivisor S, (QDivisor.toRDivisor
        (Divisor.toQDivisor (formDivisor sX σ) + Finsupp.single P 1 + B')).IsRestriction j P G ∧
      ∀ Q : PrimeDivisor S, ((formDivisor (j ≫ sX) ρ).coeff Q : ℝ) ≤ G.coeff Q := by
  classical
  have hP' : j (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range j P hP
  have hdim : topologicalKrullDim X = n + 1 := by rw [hn]; push_cast; rfl
  have hcoeffP : (formDivisor sX σ).coeff P = -1 := hres.coeff_formDivisor_eq_neg_one hP'
  have hτ : P.ordForm (σ.toPluriForms sX) = -1 := by
    rwa [← coeff_topFormDivisor]
  have hτ0 : σ.toPluriForms sX ≠ 0 := fun h => by
    rw [h, PrimeDivisor.ordForm_zero] at hτ
    omega
  set DQ : QDivisor X := Divisor.toQDivisor (formDivisor sX σ) + Finsupp.single P 1 + B' with hDQ
  have hDQP : DQ.coeff P = 0 := by
    rw [hDQ, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor,
      hcoeffP, DivisorWithCoeffs.coeff_single_self, hB'P]
    norm_num
  have hgen := notMem_supp_of_coeff_eq_zero' j P hP DQ hDQP
  obtain ⟨m, hm, Dm, hDm, hDmc⟩ := hQ.exists_pos
  have hpb := QDivisor.isPullback_pullback (f := j) hQ hgen
  obtain ⟨Dm', hDm', hpull⟩ := hpb m hm Dm hDm hDmc
  set R₀ : QDivisor S := DQ.pullback hQ hgen with hR₀
  have hfin := MMP.Fourfold.coeff_nonneg_of_isPullback_divisorOfForm_isPoincareResidue_of_charZero
    sX hX hdim j (isNormalVariety_comp_of_isClosedImmersion hX) P hP B' hB' hB'P
    (σ.toPluriForms sX) hτ0 hτ (ρ.toPluriForms (j ≫ sX)) hres.isPoincareResidue hQ (R₀ - Divisor.toQDivisor (divisorOfForm (ρ.toPluriForms (j ≫ sX)))) hgen
    (by rw [add_sub_cancel]; exact hpb)
  have hres0 : (Divisor.toRDivisor Dm).IsRestriction j P (Divisor.toRDivisor Dm') :=
    (Divisor.IsPullback.isRestriction_toRDivisor_iff hP hDmc hpull _).2 rfl
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hDmE : ∀ E, ((Dm.coeff E : ℤ) : ℝ) = (m : ℝ) * (DQ.coeff E : ℝ) := fun E => by
    have := congrArg (fun G : QDivisor X => G.coeff E) hDm
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
      Int.cast_natCast] at this
    exact_mod_cast this
  have hDm'E : ∀ E, ((Dm'.coeff E : ℤ) : ℝ) = (m : ℝ) * (R₀.coeff E : ℝ) := fun E => by
    have := congrArg (fun G : QDivisor S => G.coeff E) hDm'
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
      Int.cast_natCast] at this
    exact_mod_cast this
  have eq1 : QDivisor.toRDivisor DQ = (1 / (m : ℝ)) • Divisor.toRDivisor Dm := by
    refine DivisorWithCoeffs.ext' fun E => ?_
    rw [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul, hDmE]
    field_simp
  have h1 := RDivisor.IsRestriction.smul_add_smul hres0
    (isRestriction_zero (j := j) (P := P)) (1 / (m : ℝ)) 0
  simp only [smul_zero, add_zero] at h1
  refine ⟨(1 / (m : ℝ)) • Divisor.toRDivisor Dm', by rwa [eq1], fun Q => ?_⟩
  have h3 := hfin Q
  rw [DivisorWithCoeffs.coeff_sub, Divisor.coeff_toQDivisor, sub_nonneg] at h3
  rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul, hDm'E]
  have h4 : (1 / (m : ℝ)) * ((m : ℝ) * (R₀.coeff Q : ℝ)) = (R₀.coeff Q : ℝ) := by
    field_simp
  rw [h4]
  exact_mod_cast h3

/-- **The different of an effective boundary is effective.** Let `X` be a normal variety of
dimension `n + 1` over a field of characteristic zero, `j : S ⟶ X` the inclusion of a normal
prime divisor `P`, and `B ≥ 0` an `ℝ`-divisor with `coeff_P B = 0`. If `Θ = Diff_S(B)`, then
`Θ ≥ 0`. -/
@[mmp "lem_bpr_different_effective"]
public theorem RDivisor.IsFormIndependentDifferent.nonneg {k : Type u} [Field k]
    [CharZero k] {X S : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [CompactSpace S] [IsNormal S]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX)
    {j : S ⟶ X} [IsClosedImmersion j] [LocallyOfFiniteType (j ≫ sX)]
    {P : PrimeDivisor X} (hP : Set.range j.base = (P.support : Set X))
    {n : ℕ} (hn : topologicalKrullDim X = (n + 1 : ℕ))
    {B : RDivisor X} (hB₀ : 0 ≤ B) (hB : B.coeff P = 0)
    {Θ : RDivisor S} (hΘ : RDivisor.IsFormIndependentDifferent sX j P n B Θ) :
    0 ≤ Θ := by
  classical
  obtain ⟨⟨σ, ρ, hσ0, hρ0, hres, hcart⟩, hall⟩ := hΘ
  have hD := hall σ ρ hσ0 hρ0 hres hcart
  have hP' : j (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range j P hP
  have hcoeffP : (formDivisor sX σ).coeff P = -1 := hres.coeff_formDivisor_eq_neg_one hP'
  have hB₀R : QDivisor.toRDivisor
      (Divisor.toQDivisor (formDivisor sX σ) + (Finsupp.single P (1 : ℚ) : QDivisor X)) =
      Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P (1 : ℝ) := by
    rw [map_add, QDivisor.toRDivisor_toQDivisor, toRDivisor_single_one]
  have hcart' : MMP.Flips.IsCartierCombination (QDivisor.toRDivisor
      (Divisor.toQDivisor (formDivisor sX σ) + (Finsupp.single P (1 : ℚ) : QDivisor X)) + B) := by
    rwa [hB₀R]
  obtain ⟨κ, _, B', r, hr0, hr1, hBsum, hprop⟩ :=
    exists_rat_convexCombination_of_isCartierCombination
      (Divisor.toQDivisor (formDivisor sX σ) + (Finsupp.single P (1 : ℚ) : QDivisor X)) B hB₀
      hcart'
  have key : ∀ ε, ∃ G : RDivisor S, (QDivisor.toRDivisor
      (Divisor.toQDivisor (formDivisor sX σ) + (Finsupp.single P (1 : ℚ) : QDivisor X) +
        B' ε)).IsRestriction j P G ∧
      ∀ Q : PrimeDivisor S, ((formDivisor (j ≫ sX) ρ).coeff Q : ℝ) ≤ G.coeff Q := fun ε => by
    obtain ⟨heff, hsupp, hqc⟩ := hprop ε
    have hB'P : (B' ε).coeff P = 0 := by
      by_contra h
      exact (Finsupp.mem_support_iff.mp (hsupp (Finsupp.mem_support_iff.mpr h))) hB
    exact exists_isRestriction_le_of_isQCartier hX hP hn hres heff hB'P hqc
  choose G hG hGle using key
  have htot : Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P (1 : ℝ) + B =
      ∑ ε, r ε • QDivisor.toRDivisor
        (Divisor.toQDivisor (formDivisor sX σ) + (Finsupp.single P (1 : ℚ) : QDivisor X) +
          B' ε) := by
    simp only [map_add, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hr1, one_smul, hB₀R]
    rw [← hBsum]
  have hsum := isRestriction_sum_smul (j := j) (P := P) Finset.univ r _ G hG
  rw [← htot] at hsum
  have hDP : (Divisor.toRDivisor (formDivisor sX σ) + Finsupp.single P (1 : ℝ) + B).coeff P = 0 := by
    rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      hcoeffP, DivisorWithCoeffs.coeff_single_self, hB]
    norm_num
  have heq := (RDivisor.existsUnique_isRestriction j P hP _ hcart hDP).unique hD hsum
  refine Finsupp.le_def.mpr fun Q => ?_
  have h1 := congrArg (fun G : RDivisor S => G.coeff Q) heq
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor] at h1
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
    smul_eq_mul] at h1
  have h2 : Θ Q = ∑ ε, r ε * ((G ε) Q - ((formDivisor (j ≫ sX) ρ) Q : ℝ)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hr1, one_mul]
    rw [← h1]
    ring
  rw [Finsupp.coe_zero, Pi.zero_apply, h2]
  refine Finset.sum_nonneg fun ε _ => mul_nonneg (hr0 ε).le ?_
  have := hGle ε Q
  simp only [DivisorWithCoeffs.coeff_apply] at this
  linarith

end MMP.Mori

end
