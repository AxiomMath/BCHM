module
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.QLinearEquivalenceOver
public import MMP.AlgebraicGeometry.Positivity.Ample.InvertibleCartierAvoidingPoints
public import MMP.AlgebraicGeometry.Positivity.Ample.CartierThroughClosedAvoidingPoints
public import MMP.AlgebraicGeometry.Singularities.Adjunction.CyclicQuotientDifferent

/-!
# A relative `ℚ`-linear system has a member avoiding finitely many points

Let `π : X ⟶ U` be a morphism from a normal integral scheme `X` to a normal quasi-projective
variety `U` over an infinite field `k`, let `ζ₀, …, ζ_{r-1}` be points of `X` (`r ≥ 1`), and let
`C⁰, …, C^{r-1} ≥ 0` be `ℚ`-divisors on `X` with `Cʲ ∼_{ℚ,U} C⁰` and `ζⱼ ∉ Supp Cʲ` for every `j`.
Then there is a `ℚ`-divisor `D ≥ 0` with `D ∼_{ℚ,U} C⁰` and `ζⱼ ∉ Supp D` for every `j`.

Clearing denominators, `m Cʲ = m C⁰ + div φⱼ + π^* Pⱼ - c π^* H_U` for an integer `m ≥ 1`, rational
functions `φⱼ`, an effective Cartier divisor `H_U` on `U` and effective Cartier divisors `Pⱼ` on
`U` whose supports miss the images of the `ζᵢ` and of the generic point of `X`. The `φⱼ` are then
sections of `𝒪_X(Λ)` for `Λ = m C⁰ + c π^* H_U`, and a general `k`-linear combination `φ` of them
does not vanish at any `ζᵢ` (a vector space over an infinite field is not a finite union of proper
subspaces). The divisor `D = (Λ + div φ) / m` has the required properties.

## Main results

* `Mori.QDivisor.exists_nonneg_qLinearlyEquivalentOver_forall_notMem_supp`: a `ℚ`-divisor
  `D ≥ 0` with `D ∼_{ℚ,U} C 0` whose support avoids each of the points `ζ j`.

## Implementation notes

[BCHM] works with a projective morphism of normal complex varieties. Here `k` is any infinite
field, which is what the choice of a general linear combination uses; the statement of [BCHM] is
the case `k = ℂ`. Projectivity of `π` is not used by the argument and is not assumed, and `X` is a
locally Noetherian, quasi-compact normal integral scheme, which is what its divisors and
`Mori.RDivisor.QLinearlyEquivalentOver` need. The points and divisors are indexed by `Fin r` with
`r ≠ 0`, and the divisor `C¹` of [BCHM] is `C 0`. A `ℚ`-divisor enters the relation `∼_{ℚ,U}`
through `Mori.QDivisor.toRDivisor`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.BprRat

open TopologicalSpace

/-! ### Rational functions of an integral scheme -/

section Integral

variable {X : Scheme.{u}} [IsIntegral X]

private theorem mem_component_of_isIntegral (x : X) (Z : irreducibleComponents X) : x ∈ Z.1 := by
  have h : Z.1 = Set.univ := by
    simpa [irreducibleComponents_eq_singleton] using Z.2
  rw [h]; trivial

private instance : Subsingleton (irreducibleComponents X) := by
  rw [irreducibleComponents_eq_singleton]; infer_instance

/-- The stalk at `x` mapped to the rational functions. -/
private noncomputable def stalkToRF (x : X) : X.presheaf.stalk x →+* RationalFunctions X :=
  Pi.ringHom fun Z => (stalkToRationalFunctions X (mem_component_of_isIntegral x Z)).hom

/-- Global sections mapped to the rational functions. -/
private noncomputable def secToRF : Γ(X, ⊤) →+* RationalFunctions X :=
  Pi.ringHom fun Z => (X.presheaf.germ ⊤ (componentGenericPoint X Z) (Opens.mem_top _)).hom

private theorem stalkToRF_germ (x : X) (s : Γ(X, ⊤)) :
    stalkToRF x (X.presheaf.germ ⊤ x (Opens.mem_top _) s) = secToRF s := by
  funext Z
  exact TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf (U := ⊤) (Opens.mem_top x)
    ((isGenericPoint_componentGenericPoint X Z).specializes (mem_component_of_isIntegral x Z)) s

private theorem stalkToRF_injective (x : X) [IsNormal X] : Function.Injective (stalkToRF x) := by
  intro a b h
  have := congrFun h (pointComponent x)
  exact stalkToRationalFunctions_injective (mem_pointComponent x) this

variable [IsLocallyNoetherian X] [IsNormal X]

/-- Algebraic Hartogs for the local ring at `y`. -/
private theorem exists_stalkToRF_eq (y : X) (h : (RationalFunctions X)ˣ)
    (hh : ∀ E : MMP.Mori.PrimeDivisor X, y ∈ E.support → 0 ≤ E.ord h) :
    ∃ r : X.presheaf.stalk y, stalkToRF y r = (h : RationalFunctions X) := by
  obtain ⟨r, hr⟩ := exists_stalk_eq_of_forall_zero_le_ord (mem_pointComponent y) h hh
  refine ⟨r, ?_⟩
  funext Z
  obtain rfl : Z = pointComponent y := Subsingleton.elim _ _
  exact hr

private theorem ord_eq_zero_of_isUnit (y : X) (h : (RationalFunctions X)ˣ)
    (r : X.presheaf.stalk y) (hr : stalkToRF y r = (h : RationalFunctions X)) (hu : IsUnit r)
    (E : MMP.Mori.PrimeDivisor X) (hE : y ∈ E.support) : E.ord h = 0 := by
  have hspec : E.genericPoint ⤳ y := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
    exact specializes_iff_mem_closure.mpr hE
  have hy : y ∈ E.component.1 := mem_component_of_isIntegral _ _
  rw [PrimeDivisor.ord_eq_ordUnit]
  refine E.ordUnit_eq_zero_of_isUnit (a := (X.presheaf.stalkSpecializes hspec).hom r)
    (hu.map (X.presheaf.stalkSpecializes hspec).hom) ?_
  rw [PrimeDivisor.toComponent_stalkSpecializes E hspec hy r]
  exact congrFun hr E.component

private theorem secToRF_component (E : MMP.Mori.PrimeDivisor X) (s : Γ(X, ⊤)) :
    E.toComponent.hom (X.presheaf.germ ⊤ E.genericPoint (Opens.mem_top _) s) =
      secToRF s E.component :=
  TopCat.Presheaf.germ_stalkSpecializes_apply X.presheaf (U := ⊤) (Opens.mem_top _)
    E.specializes_genericPoint s

/-- **A general `k`-combination of rational functions.** If the units `ψ i` are sections of
`𝒪_X(Λ)` generating it at `ζ i`, then a general `k`-linear combination of them is a section
of `𝒪_X(Λ)` generating it at every `ζ i`, for any infinite field `k` mapping to `Γ(X, ⊤)`. -/
private theorem exists_unit_general_combination {k : Type*} [Field k] [Infinite k]
    [CompactSpace X] (g0 : k →+* Γ(X, ⊤)) {r : ℕ} (i0 : Fin r) (ζ : Fin r → X) (Λ : Divisor X)
    (ψ : Fin r → (RationalFunctions X)ˣ)
    (h1 : ∀ i (E : MMP.Mori.PrimeDivisor X), 0 ≤ Λ.coeff E + E.ord (ψ i))
    (h2 : ∀ i (E : MMP.Mori.PrimeDivisor X), ζ i ∈ E.support → E.ord (ψ i) = - Λ.coeff E) :
    ∃ φ : (RationalFunctions X)ˣ, (∀ E : MMP.Mori.PrimeDivisor X, 0 ≤ Λ.coeff E + E.ord φ) ∧
      ∀ i (E : MMP.Mori.PrimeDivisor X), ζ i ∈ E.support → E.ord φ = - Λ.coeff E := by
  classical
  let T : (Fin r → k) → RationalFunctions X := fun a =>
    ∑ j, secToRF (g0 (a j)) * (ψ j : RationalFunctions X)
  have hT_add : ∀ a b, T (a + b) = T a + T b := by
    intro a b
    simp only [T, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have hT_smul : ∀ (c : k) a, T (c • a) = secToRF (g0 c) * T a := by
    intro c a
    simp only [T, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
  have hT_zero : T 0 = 0 := by simp [T]
  let p : Fin r → Submodule k (Fin r → k) := fun i =>
    { carrier := {a | ∃ t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (ζ i)),
        T a = ψ i * stalkToRF (ζ i) t}
      add_mem' := by
        rintro a b ⟨t, ht, hta⟩ ⟨t', ht', htb⟩
        exact ⟨t + t', add_mem ht ht', by rw [hT_add, hta, htb, map_add, mul_add]⟩
      zero_mem' := ⟨0, zero_mem _, by rw [hT_zero, map_zero, mul_zero]⟩
      smul_mem' := by
        rintro c a ⟨t, ht, hta⟩
        refine ⟨X.presheaf.germ ⊤ (ζ i) (Opens.mem_top _) (g0 c) * t,
          Ideal.mul_mem_left _ _ ht, ?_⟩
        rw [hT_smul, hta, map_mul, stalkToRF_germ]
        ring }
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i hi
    have hmem : (Pi.single i (1 : k) : Fin r → k) ∈ p i := by rw [hi]; trivial
    obtain ⟨t, ht, hte⟩ := hmem
    have hTe : T (Pi.single i (1 : k)) = ψ i := by
      simp only [T]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    rw [hTe] at hte
    have h1' : stalkToRF (ζ i) t = 1 := by
      have : (ψ i : RationalFunctions X) * 1 = ψ i * stalkToRF (ζ i) t := by
        rw [mul_one]; exact hte
      exact ((Units.mul_right_inj (ψ i)).mp this).symm
    have : t = 1 := stalkToRF_injective (ζ i) (by rw [h1', map_one])
    rw [this] at ht
    exact ((IsLocalRing.mem_maximalIdeal _).mp ht) isUnit_one
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  set g := T a with hg
  have hg0 : g ≠ 0 := by
    intro h0
    exact ha i0 ⟨0, zero_mem _, by rw [← hg, h0, map_zero, mul_zero]⟩
  have hgZ : ∀ Z, g Z ≠ 0 := by
    intro Z hZ
    apply hg0
    funext Z'
    obtain rfl : Z' = Z := Subsingleton.elim _ _
    exact hZ
  have hunit : IsUnit g := Pi.isUnit_iff.mpr fun Z => by
    letI := (RationalFunctions.isField_stalk X Z).toField
    exact isUnit_iff_ne_zero.mpr (hgZ Z)
  set u := hunit.unit with hu
  have hordA : ∀ E : MMP.Mori.PrimeDivisor X, E.OrdGE (-Λ.coeff E) (g E.component) := by
    intro E
    have hterm : ∀ j, E.OrdGE (-Λ.coeff E)
        ((secToRF (g0 (a j)) * (ψ j : RationalFunctions X)) E.component) := by
      intro j
      have hψj : E.OrdGE (-Λ.coeff E) ((ψ j : RationalFunctions X) E.component) := Or.inr (by
        rw [E.valuation_component]
        exact WithZero.exp_le_exp.mpr (by linarith [h1 j E]))
      have := hψj.toComponent_mul
        (X.presheaf.germ ⊤ E.genericPoint (Opens.mem_top _) (g0 (a j)))
      rw [secToRF_component] at this
      exact this
    have hsum : g E.component =
        ∑ j, (secToRF (g0 (a j)) * (ψ j : RationalFunctions X)) E.component := by
      rw [hg]
      simp only [T, Finset.sum_apply]
    rw [hsum]
    exact Finset.sum_induction _ (fun x => E.OrdGE (-Λ.coeff E) x)
      (fun _ _ hx hy => hx.add hy) (PrimeDivisor.OrdGE.zero _) (fun j _ => hterm j)
  have hordB : ∀ E : MMP.Mori.PrimeDivisor X,
      0 ≤ Λ.coeff E + E.ord (u : (RationalFunctions X)ˣ) := by
    intro E
    have h := hordA E
    have hne : g E.component ≠ 0 := hgZ _
    have h' := h.resolve_left hne
    rw [show g E.component = ((u : (RationalFunctions X)ˣ) : RationalFunctions X) E.component from
      by rw [hu]; rfl, E.valuation_component, WithZero.exp_le_exp] at h'
    linarith
  refine ⟨u, hordB, ?_⟩
  intro i E hE
  set h := u * (ψ i)⁻¹ with hh
  obtain ⟨r', hr'⟩ := exists_stalkToRF_eq (ζ i) h (fun E' hE' => by
    rw [hh, PrimeDivisor.ord_mul, PrimeDivisor.ord_inv, h2 i E' hE']
    linarith [hordB E'])
  have hnm : r' ∉ IsLocalRing.maximalIdeal (X.presheaf.stalk (ζ i)) := by
    intro hm
    apply ha i
    refine ⟨r', hm, ?_⟩
    rw [hr', hh, Units.val_mul]
    have hug : (u : RationalFunctions X) = T a := by rw [hu]; exact hunit.unit_spec
    rw [← hug, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hunit' : IsUnit r' := by
    by_contra hc
    exact hnm ((IsLocalRing.mem_maximalIdeal _).mpr hc)
  have := ord_eq_zero_of_isUnit (ζ i) h r' hr' hunit' E hE
  rw [hh, PrimeDivisor.ord_mul, PrimeDivisor.ord_inv, h2 i E hE] at this
  linarith

end Integral

/-! ### Pull-backs of Cartier divisors avoiding a set -/

section Good

variable {X U : Scheme.{u}} [IsLocallyNoetherian U] [IsNormal U]

private theorem mem_supp_add_aux {A B : Divisor U} {x : U} (h : x ∈ (A + B).supp) :
    x ∈ A.supp ∨ x ∈ B.supp := by
  obtain ⟨E, hE, hx⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  by_contra hcon
  rw [not_or] at hcon
  apply hE
  rw [DivisorWithCoeffs.coeff_add]
  have h1 : A.coeff E = 0 := by
    by_contra h1; exact hcon.1 (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, h1, hx⟩)
  have h2 : B.coeff E = 0 := by
    by_contra h2; exact hcon.2 (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, h2, hx⟩)
  rw [h1, h2, add_zero]

/-- Cartier divisors on `U` whose support misses `S`. -/
private def goodDivisors (S : Set U) : AddSubgroup (Divisor U) where
  carrier := {N | N.IsCartier ∧ ∀ x ∈ S, x ∉ N.supp}
  zero_mem' := ⟨Divisor.isCartier_zero, fun x _ hx => by
    rw [DivisorWithCoeffs.supp_zero] at hx; exact hx⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun x hx hxN =>
    (mem_supp_add_aux hxN).elim (ha.2 x hx) (hb.2 x hx)⟩
  neg_mem' := fun {a} ha => ⟨ha.1.neg, fun x hx hxN => by
    rw [DivisorWithCoeffs.supp_neg] at hxN; exact ha.2 x hx hxN⟩

end Good

section PB

variable {X U : Scheme.{u}} [IsLocallyNoetherian U] [IsNormal U]
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [CompactSpace U]
  (π : X ⟶ U) {S : Set U}
  (hS : ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) ∈ S)

include hS in
private theorem notMem_supp_componentGenericPoint (N : goodDivisors S) :
    ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) ∉ N.1.supp :=
  fun Z h => N.2.2 _ (hS Z) h

/-- The pull-back of a divisor of `goodDivisors S`. -/
private noncomputable def pb (N : goodDivisors S) : Divisor X :=
  Divisor.pullback (f := π) N.1 N.2.1 (notMem_supp_componentGenericPoint π hS N)

private theorem pb_isPullback (N : goodDivisors S) :
    N.1.IsPullback π (notMem_supp_componentGenericPoint π hS N) (pb π hS N) :=
  Divisor.isPullback_pullback N.2.1 _

private theorem pb_add (N N' : goodDivisors S) :
    pb π hS (N + N') = pb π hS N + pb π hS N' :=
  Divisor.IsPullback.pullback_eq (N + N').2.1
    (Divisor.IsPullback.add N.2.1 N'.2.1 (notMem_supp_componentGenericPoint π hS (N + N')) (pb_isPullback π hS N)
      (pb_isPullback π hS N'))

private theorem pb_zero : pb π hS (0 : goodDivisors S) = 0 :=
  Divisor.IsPullback.pullback_eq (0 : goodDivisors S).2.1
    (Divisor.isPullback_zero (notMem_supp_componentGenericPoint π hS (0 : goodDivisors S)))

/-- The pull-back as an additive homomorphism. -/
private noncomputable def pbHom : goodDivisors S →+ Divisor X where
  toFun := pb π hS
  map_zero' := pb_zero π hS
  map_add' := pb_add π hS

private theorem pb_isCartier (N : goodDivisors S) : (pb π hS N).IsCartier :=
  N.2.1.isCartier_pullback π _

private theorem pb_sheaf (N : goodDivisors S) :
    Nonempty ((pb π hS N).divisorialSheaf ≅
      (Scheme.Modules.pullback π).obj N.1.divisorialSheaf) :=
  Divisor.nonempty_divisorialSheaf_pullback_iso N.2.1 π _

private theorem pb_nonneg {N : goodDivisors S} (h0 : ∀ E, 0 ≤ N.1.coeff E)
    (E : PrimeDivisor X) : 0 ≤ (pb π hS N).coeff E := by
  obtain ⟨U', hU', φ, hφ⟩ := N.2.1 (π E.genericPoint)
  have hE : (E.support ∩ π ⁻¹ᵁ U').Nonempty := (E.genericPoint_mem_iff (π ⁻¹ᵁ U')).mp hU'
  rw [pb_isPullback π hS N U' φ hφ E hE]
  exact MMP.CyclicChartDifferent.ordUnit_pullbackComponent_nonneg π E h0 hU' hφ _ _

private theorem pb_notMem_supp (N : goodDivisors S) {x : X} (hx : π x ∈ S) :
    x ∉ (pb π hS N).supp := by
  intro hxG
  obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hxG
  let W : U.Opens := ⟨(N.1.supp : Set U)ᶜ, N.1.isClosed_supp.isOpen_compl⟩
  have hW : N.1.IsLocalEquation W 1 := by
    intro E' hE'
    rw [PrimeDivisor.ord_one]
    by_contra hne
    obtain ⟨y, hy, hyW⟩ := hE'
    exact hyW (DivisorWithCoeffs.support_subset_supp hne hy)
  have hEW : (E.support ∩ π ⁻¹ᵁ W).Nonempty := ⟨x, hxE, N.2.2 _ hx⟩
  apply hE
  rw [pb_isPullback π hS N W 1 hW E hEW]
  exact MMP.CyclicChartDifferent.ordUnit_pullbackComponent_one π E rfl hW _ _

end PB

/-! ### Clearing denominators in the relation `∼_{ℚ,U}` -/

section Rel

private theorem coeff_sum_aux {X : Scheme.{u}} {R : Type*} [AddCommMonoid R] {ι : Type*}
    (s : Finset ι) (F : ι → DivisorWithCoeffs R X) (E : PrimeDivisor X) :
    (∑ i ∈ s, F i).coeff E = ∑ i ∈ s, (F i).coeff E := by
  simp [DivisorWithCoeffs.coeff, Finsupp.finset_sum_apply]

private theorem exists_common_den {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∀ i, ∃ z : ℤ, (n : ℚ) * q i = z := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  have hd : (q i).den ∣ ∏ j, (q j).den := Finset.dvd_prod_of_mem (fun j => (q j).den)
    (Finset.mem_univ i)
  obtain ⟨t, ht⟩ := hd
  refine ⟨t * (q i).num, ?_⟩
  rw [ht]
  push_cast
  calc ((q i).den : ℚ) * t * q i = t * ((q i) * (q i).den) := by ring
    _ = t * (q i).num := by rw [Rat.mul_den_eq_num]

private theorem exists_common_den_finsupp {α : Type*} (F : α →₀ ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ a, ∃ z : ℤ, (d : ℚ) * F a = z := by
  classical
  refine ⟨∏ a ∈ F.support, (F a).den, Finset.prod_pos fun a _ => (F a).den_pos, fun a => ?_⟩
  by_cases ha : a ∈ F.support
  · obtain ⟨t, ht⟩ : (F a).den ∣ ∏ b ∈ F.support, (F b).den :=
      Finset.dvd_prod_of_mem (fun b => (F b).den) ha
    refine ⟨t * (F a).num, ?_⟩
    rw [ht]
    push_cast
    calc ((F a).den : ℚ) * t * F a = t * (F a * (F a).den) := by ring
      _ = t * (F a).num := by rw [Rat.mul_den_eq_num]
  · exact ⟨0, by simp [Finsupp.notMem_support_iff.mp ha]⟩

variable {X U : Scheme.{u}} [IsLocallyNoetherian U] [IsNormal U]
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [CompactSpace U]
  (π : X ⟶ U) {S : Set U}
  (hS : ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) ∈ S)

include hS in
private theorem exists_rel {k : Type u} [Field k] [Infinite k] {sU : U ⟶ Spec (.of k)}
    (hU : IsQuasiProjectiveVariety k sU) (hSfin : S.Finite) (D D' : QDivisor X)
    (h : RDivisor.QLinearlyEquivalentOver π (QDivisor.toRDivisor D) (QDivisor.toRDivisor D')) :
    ∃ (n : ℕ) (_ : 0 < n) (ψ : Additive (RationalFunctions X)ˣ) (N : goodDivisors S),
      ∀ E : PrimeDivisor X, (n : ℚ) * (D.coeff E - D'.coeff E) =
        ((principalDivisorHom ψ).coeff E : ℚ) + ((pb π hS N).coeff E : ℚ) := by
  classical
  obtain ⟨k₁, l, r, φ, s, L, hL, h⟩ := h
  have key : ∀ j, ∃ (N : goodDivisors S) (χ : (RationalFunctions X)ˣ),
      L j = principalDivisor χ + pb π hS N := by
    intro j
    obtain ⟨hc, 𝒩, hinv, ⟨e⟩⟩ := hL j
    haveI := hinv
    obtain ⟨N', hNc, ⟨eN⟩, hNS⟩ :=
      IsQuasiProjectiveVariety.exists_isCartier_divisorialSheaf_iso_notMem_supp hU 𝒩 hSfin
    let N : goodDivisors S := ⟨N', hNc, hNS⟩
    obtain ⟨ePB⟩ := pb_sheaf π hS N
    have e2 : (L j).divisorialSheaf ≅ (pb π hS N).divisorialSheaf :=
      e ≪≫ ((Scheme.Modules.pullback π).mapIso eN.symm) ≪≫ ePB.symm
    obtain ⟨χ, hχ⟩ := MMP.Flips.linearlyEquivalent_of_divisorialSheaf_iso e2
    exact ⟨N, χ, by rw [← hχ]; abel⟩
  choose N χ hχ using key
  have hcoef : ∀ E : PrimeDivisor X, D.coeff E - D'.coeff E =
      ∑ i, r i * (E.ord (φ i) : ℚ) + ∑ j, s j * ((L j).coeff E : ℚ) := by
    intro E
    have := congrArg (fun F : RDivisor X => F.coeff E) h
    simp only [DivisorWithCoeffs.coeff_sub, QDivisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_add, coeff_sum_aux, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, coeff_principalDivisor, smul_eq_mul] at this
    exact_mod_cast this
  obtain ⟨n, hn, hz⟩ := exists_common_den (Sum.elim r s)
  choose z hz using hz
  refine ⟨n, hn, ∑ i, z (Sum.inl i) • Additive.ofMul (φ i) +
    ∑ j, z (Sum.inr j) • Additive.ofMul (χ j), ∑ j, z (Sum.inr j) • N j, fun E => ?_⟩
  have hψ : (principalDivisorHom (∑ i, z (Sum.inl i) • Additive.ofMul (φ i) +
      ∑ j, z (Sum.inr j) • Additive.ofMul (χ j))).coeff E =
      ∑ i, z (Sum.inl i) * E.ord (φ i) + ∑ j, z (Sum.inr j) * E.ord (χ j) := by
    rw [map_add, map_sum, map_sum, DivisorWithCoeffs.coeff_add, coeff_sum_aux, coeff_sum_aux]
    simp only [map_zsmul, DivisorWithCoeffs.coeff_smul, principalDivisorHom_apply, toMul_ofMul,
      coeff_principalDivisor, smul_eq_mul]
  have hN : (pb π hS (∑ j, z (Sum.inr j) • N j)).coeff E =
      ∑ j, z (Sum.inr j) * (pb π hS (N j)).coeff E := by
    change (pbHom π hS (∑ j, z (Sum.inr j) • N j)).coeff E = _
    rw [map_sum, coeff_sum_aux]
    simp only [map_zsmul, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    rfl
  have hLj : ∀ j, (L j).coeff E = E.ord (χ j) + (pb π hS (N j)).coeff E := fun j => by
    rw [hχ j, DivisorWithCoeffs.coeff_add, coeff_principalDivisor]
  rw [hψ, hN, hcoef E, mul_add, Finset.mul_sum, Finset.mul_sum]
  push_cast
  have h1 : ∀ i, (n : ℚ) * (r i * (E.ord (φ i) : ℚ)) = z (Sum.inl i) * (E.ord (φ i) : ℚ) :=
    fun i => by
      have := hz (Sum.inl i)
      simp only [Sum.elim_inl] at this
      rw [← mul_assoc, this]
  have h2 : ∀ j, (n : ℚ) * (s j * ((L j).coeff E : ℚ)) =
      z (Sum.inr j) * (E.ord (χ j) : ℚ) + z (Sum.inr j) * ((pb π hS (N j)).coeff E : ℚ) :=
    fun j => by
      have := hz (Sum.inr j)
      simp only [Sum.elim_inr] at this
      rw [← mul_assoc, this, hLj j]
      push_cast
      ring
  simp_rw [h1, h2]
  rw [Finset.sum_add_distrib]
  ring

include hS in
/-- The relation `∼_{ℚ,U}` for `D = C + (c/m) π^* H + (1/m) div φ`. -/
private theorem qle_of_pb {m : ℕ} (hm : 0 < m) (φ : (RationalFunctions X)ˣ) (c : ℕ)
    (H : goodDivisors S) (D C : QDivisor X)
    (hD : ∀ E : PrimeDivisor X, D.coeff E = C.coeff E +
      ((c : ℚ) / m) * ((pb π hS H).coeff E : ℚ) + (1 / (m : ℚ)) * (E.ord φ : ℚ)) :
    RDivisor.QLinearlyEquivalentOver π (QDivisor.toRDivisor D) (QDivisor.toRDivisor C) := by
  refine ⟨1, 1, fun _ => 1 / (m : ℚ), fun _ => φ, fun _ => (c : ℚ) / m, fun _ => pb π hS H,
    fun _ => ⟨pb_isCartier π hS H, H.1.divisorialSheaf, H.2.1.isInvertibleModule_divisorialSheaf,
      pb_sheaf π hS H⟩, ?_⟩
  ext E
  have := hD E
  simp only [Finset.univ_unique, Finset.sum_singleton, DivisorWithCoeffs.coeff_sub,
    QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
    Divisor.coeff_toRDivisor, coeff_principalDivisor, smul_eq_mul]
  have h' : (D.coeff E : ℝ) = (C.coeff E : ℝ) + ((c : ℝ) / m) * ((pb π hS H).coeff E : ℝ) +
      (1 / (m : ℝ)) * (E.ord φ : ℝ) := by
    rw [this]
    push_cast
    ring
  push_cast
  rw [h']
  ring

end Rel

/-! ### The main argument -/

private theorem genericPoint_mem_support' {Y : Scheme.{u}} (Q : MMP.Mori.PrimeDivisor Y) :
    Q.genericPoint ∈ Q.support := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

private theorem main {k : Type u} [Field k] [Infinite k] {X U : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {sU : U ⟶ Spec (.of k)}
    (hU : IsQuasiProjectiveVariety k sU) [IsLocallyNoetherian U] [IsNormal U] (π : X ⟶ U)
    {r : ℕ} [NeZero r] (ζ : Fin r → X) (C : Fin r → QDivisor X) (hC : ∀ j, 0 ≤ C j)
    (hCrel : ∀ j, RDivisor.QLinearlyEquivalentOver π (QDivisor.toRDivisor (C j))
      (QDivisor.toRDivisor (C 0)))
    (hζ : ∀ j, ζ j ∉ (C j).supp) :
    ∃ D : QDivisor X, 0 ≤ D ∧
      RDivisor.QLinearlyEquivalentOver π (QDivisor.toRDivisor D) (QDivisor.toRDivisor (C 0)) ∧
      ∀ j, ζ j ∉ D.supp := by
  classical
  haveI : CompactSpace U :=
    @QuasiCompact.compactSpace_of_compactSpace _ _ sU hU.toIsVariety.toQuasiCompact _
  let S : Set U := Set.range (fun j => π (ζ j)) ∪
    Set.range (fun Z : irreducibleComponents X => π (componentGenericPoint X Z))
  have hSfin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hS : ∀ Z : irreducibleComponents X, π (componentGenericPoint X Z) ∈ S :=
    fun Z => Or.inr ⟨Z, rfl⟩
  have hSne : S.Nonempty := ⟨π (ζ 0), Or.inl ⟨0, rfl⟩⟩
  have hSζ : ∀ j, π (ζ j) ∈ S := fun j => Or.inl ⟨j, rfl⟩
  choose n hn ψ N hrel using fun j => exists_rel π hS hU hSfin (C j) (C 0) (hCrel j)
  obtain ⟨d0, hd0, hd0z⟩ := exists_common_den_finsupp (C 0)
  set M : ℕ := d0 * ∏ j, n j with hM
  have hMpos : 0 < M := Nat.mul_pos hd0 (Finset.prod_pos fun j _ => hn j)
  have hMQ : (0 : ℚ) < M := by exact_mod_cast hMpos
  have hMC0 : ∀ E : PrimeDivisor X, ∃ z : ℤ, (M : ℚ) * (C 0).coeff E = z := by
    intro E
    obtain ⟨z, hz⟩ := hd0z E
    refine ⟨(∏ j, n j : ℕ) * z, ?_⟩
    have h1 : (M : ℚ) * (C 0).coeff E = ((∏ j, n j : ℕ) : ℚ) * ((d0 : ℚ) * (C 0).coeff E) := by
      rw [hM]; push_cast; ring
    have hz' : (d0 : ℚ) * (C 0).coeff E = z := hz
    rw [h1, hz']
    push_cast
    ring
  obtain ⟨Λ0, hΛ0⟩ : ∃ Λ0 : Divisor X, ∀ E : PrimeDivisor X,
      ((Λ0.coeff E : ℤ) : ℚ) = (M : ℚ) * (C 0).coeff E := by
    obtain ⟨Λ0, hΛ0⟩ := (QDivisor.mem_range_toQDivisor_iff ((M : ℚ) • C 0)).2 (fun E => by
      obtain ⟨z, hz⟩ := hMC0 E
      exact ⟨z, by rw [DivisorWithCoeffs.coeff_smul]; simpa using hz⟩)
    refine ⟨Λ0, fun E => ?_⟩
    have := congrArg (fun F : QDivisor X => F.coeff E) hΛ0
    simpa [DivisorWithCoeffs.coeff_smul] using this
  let e : Fin r → ℕ := fun j => d0 * ∏ i ∈ Finset.univ.erase j, n i
  have he : ∀ j, e j * n j = M := by
    intro j
    simp only [e, hM]
    rw [mul_assoc, mul_comm (∏ i ∈ Finset.univ.erase j, n i) (n j),
      Finset.mul_prod_erase Finset.univ n (Finset.mem_univ j)]
  let Ψ : Fin r → Additive (RationalFunctions X)ˣ := fun j => e j • ψ j
  let N' : Fin r → goodDivisors S := fun j => e j • N j
  have hrel' : ∀ j (E : PrimeDivisor X), (M : ℚ) * ((C j).coeff E - (C 0).coeff E) =
      ((principalDivisorHom (Ψ j)).coeff E : ℚ) + ((pb π hS (N' j)).coeff E : ℚ) := by
    intro j E
    have h := hrel j E
    have hΨ : (principalDivisorHom (Ψ j)).coeff E =
        (e j : ℤ) * (principalDivisorHom (ψ j)).coeff E := by
      simp only [Ψ, map_nsmul, DivisorWithCoeffs.coeff_smul, nsmul_eq_mul]
    have hP : (pb π hS (N' j)).coeff E = (e j : ℤ) * (pb π hS (N j)).coeff E := by
      change (pbHom π hS (e j • N j)).coeff E = _
      rw [map_nsmul, DivisorWithCoeffs.coeff_smul, nsmul_eq_mul]
      rfl
    rw [hΨ, hP, ← he j]
    push_cast
    calc ((e j : ℚ) * n j) * ((C j).coeff E - (C 0).coeff E)
        = e j * ((n j : ℚ) * ((C j).coeff E - (C 0).coeff E)) := by ring
      _ = _ := by rw [h]; ring
  obtain ⟨c, hc⟩ : ∃ c : ℕ, ∀ (j : Fin r) (Q : PrimeDivisor U), |(N' j).1.coeff Q| ≤ (c : ℤ) := by
    refine ⟨∑ j, ∑ Q ∈ (N' j).1.support, ((N' j).1.coeff Q).natAbs, fun j Q => ?_⟩
    by_cases hQ : Q ∈ (N' j).1.support
    · have h1 : ((N' j).1.coeff Q).natAbs ≤ ∑ Q ∈ (N' j).1.support, ((N' j).1.coeff Q).natAbs :=
        Finset.single_le_sum (f := fun Q => ((N' j).1.coeff Q).natAbs)
          (fun _ _ => Nat.zero_le _) hQ
      have h2 : ∑ Q ∈ (N' j).1.support, ((N' j).1.coeff Q).natAbs ≤
          ∑ j, ∑ Q ∈ (N' j).1.support, ((N' j).1.coeff Q).natAbs :=
        Finset.single_le_sum
          (f := fun j => ∑ Q ∈ (N' j).1.support, ((N' j).1.coeff Q).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1.trans h2
    · have : (N' j).1.coeff Q = 0 := Finsupp.notMem_support_iff.mp hQ
      rw [this]; simp; positivity
  let T : Set U := ⋃ j, (((N' j).1.supp : TopologicalSpace.Closeds U) : Set U)
  have hTcl : IsClosed T := isClosed_iUnion_of_finite fun j => (N' j).1.isClosed_supp
  have hST : Disjoint S T := Set.disjoint_left.mpr fun x hx hxT => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxT
    exact (N' j).2.2 x hx hj
  obtain ⟨H, hHc, hHeff, hTH, hSH⟩ :=
    IsQuasiProjectiveVariety.exists_isCartier_isEffective_subset_supp hU hTcl hSfin hSne hST
  let Hg : goodDivisors S := ⟨H, hHc, fun x hx hxH => Set.disjoint_left.mp hSH hx hxH⟩
  have hH0 : ∀ Q : PrimeDivisor U, 0 ≤ H.coeff Q := fun Q => by
    have := Finsupp.le_def.1 (DivisorWithCoeffs.isEffective_iff_nonneg.1 hHeff) Q
    have h' : (0 : ℤ) ≤ H Q := by simpa using this
    exact h'
  let P : Fin r → goodDivisors S := fun j => c • Hg - N' j
  have hPcoe : ∀ j Q, (P j).1.coeff Q = (c : ℤ) * H.coeff Q - (N' j).1.coeff Q := by
    intro j Q
    simp [P, Hg, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul]
  have hPnn : ∀ j Q, 0 ≤ (P j).1.coeff Q := by
    intro j Q
    rw [hPcoe]
    have hcQ : (0 : ℤ) ≤ (c : ℤ) * H.coeff Q := mul_nonneg (Nat.cast_nonneg c) (hH0 Q)
    by_cases hN0 : (N' j).1.coeff Q = 0
    · rw [hN0]; simpa using hcQ
    · have hQs : Q.genericPoint ∈ (N' j).1.supp :=
        DivisorWithCoeffs.mem_supp_iff.mpr ⟨Q, hN0, genericPoint_mem_support' Q⟩
      obtain ⟨Q', hQ', hmem⟩ :=
        DivisorWithCoeffs.mem_supp_iff.mp (hTH (Set.mem_iUnion.mpr ⟨j, hQs⟩))
      have hQQ : Q' = Q := MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hmem
      rw [hQQ] at hQ'
      have h1 : 1 ≤ H.coeff Q := by have := hH0 Q; omega
      have h2 := hc j Q
      have h3 := le_abs_self ((N' j).1.coeff Q)
      nlinarith
  let Λ : Divisor X := Λ0 + c • pb π hS Hg
  have hΛcoe : ∀ E : PrimeDivisor X, ((Λ.coeff E : ℤ) : ℚ) =
      (M : ℚ) * (C 0).coeff E + (c : ℚ) * ((pb π hS Hg).coeff E : ℚ) := by
    intro E
    simp only [Λ, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, nsmul_eq_mul]
    push_cast
    rw [hΛ0 E]
  have hPb : ∀ j (E : PrimeDivisor X), (pb π hS (P j)).coeff E =
      (c : ℤ) * (pb π hS Hg).coeff E - (pb π hS (N' j)).coeff E := by
    intro j E
    change (pbHom π hS (c • Hg - N' j)).coeff E = _
    rw [map_sub, map_nsmul, DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul,
      nsmul_eq_mul]
    rfl
  have hkey : ∀ j (E : PrimeDivisor X),
      ((Λ.coeff E + (principalDivisorHom (Ψ j)).coeff E : ℤ) : ℚ) =
        (M : ℚ) * (C j).coeff E + ((pb π hS (P j)).coeff E : ℚ) := by
    intro j E
    have h := hrel' j E
    rw [hPb]
    push_cast
    rw [hΛcoe E]
    linear_combination (-1 : ℚ) * h
  have hPnn' : ∀ j (E : PrimeDivisor X), 0 ≤ (pb π hS (P j)).coeff E :=
    fun j E => pb_nonneg π hS (hPnn j) E
  have hC0 : ∀ j (E : PrimeDivisor X), (0 : ℚ) ≤ (C j).coeff E := fun j E => by
    have h' : (0 : ℚ) ≤ (C j) E := by simpa using Finsupp.le_def.1 (hC j) E
    exact h'
  have h1 : ∀ j (E : PrimeDivisor X), 0 ≤ Λ.coeff E + E.ord (Ψ j).toMul := by
    intro j E
    have h := hkey j E
    have hnn : (0 : ℚ) ≤ ((Λ.coeff E + (principalDivisorHom (Ψ j)).coeff E : ℤ) : ℚ) := by
      rw [h]
      exact add_nonneg (mul_nonneg hMQ.le (hC0 j E)) (by exact_mod_cast hPnn' j E)
    have : (0 : ℤ) ≤ Λ.coeff E + (principalDivisorHom (Ψ j)).coeff E := by exact_mod_cast hnn
    exact this
  have h2 : ∀ j (E : PrimeDivisor X), ζ j ∈ E.support → E.ord (Ψ j).toMul = -Λ.coeff E := by
    intro j E hE
    have hCj : (C j).coeff E = 0 := by
      by_contra hne
      exact hζ j (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, hne, hE⟩)
    have hPj : (pb π hS (P j)).coeff E = 0 := by
      by_contra hne
      exact pb_notMem_supp π hS (P j) (hSζ j) (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, hne, hE⟩)
    have h := hkey j E
    rw [hCj, hPj] at h
    have h' : Λ.coeff E + (principalDivisorHom (Ψ j)).coeff E = 0 := by
      have : ((Λ.coeff E + (principalDivisorHom (Ψ j)).coeff E : ℤ) : ℚ) = 0 := by
        rw [h]; simp
      exact_mod_cast this
    have : Λ.coeff E + E.ord (Ψ j).toMul = 0 := h'
    omega
  let g0 : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (π ≫ sU).appTop).hom
  obtain ⟨φ, hφ1, hφ2⟩ :=
    exists_unit_general_combination g0 (0 : Fin r) ζ Λ (fun j => (Ψ j).toMul) h1 h2
  set D : QDivisor X := (1 / (M : ℚ)) • Divisor.toQDivisor (Λ + principalDivisor φ) with hDdef
  have hD : ∀ E : PrimeDivisor X, D.coeff E = (1 / (M : ℚ)) * ((Λ.coeff E + E.ord φ : ℤ) : ℚ) := by
    intro E
    simp [hDdef, DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
      coeff_principalDivisor]
    ring
  refine ⟨D, ?_, ?_, ?_⟩
  · refine Finsupp.le_def.2 fun E => ?_
    have h0 : (0 : ℤ) ≤ Λ.coeff E + E.ord φ := hφ1 E
    have h0' : (0 : ℚ) ≤ ((Λ.coeff E + E.ord φ : ℤ) : ℚ) := by exact_mod_cast h0
    show (0 : ℚ) ≤ D.coeff E
    rw [hD E]
    positivity
  · refine qle_of_pb π hS hMpos φ c Hg D (C 0) (fun E => ?_)
    rw [hD E]
    push_cast
    rw [hΛcoe E]
    field_simp
  · intro j hj
    obtain ⟨E, hE, hjE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hj
    apply hE
    rw [hD E, hφ2 j E hjE]
    simp

end MMP.Mori.BprRat

namespace MMP.Mori.QDivisor

/-- **A relative `ℚ`-linear system has a member avoiding finitely many points.** Let
`π : X ⟶ U` be a morphism from a normal integral scheme `X` to a normal quasi-projective variety
`U` over an infinite field `k`, `ζ₀, …, ζ_{r-1}` points of `X` with `r ≥ 1`, and
`C⁰, …, C^{r-1} ≥ 0` `ℚ`-divisors on `X` with `Cʲ ∼_{ℚ,U} C⁰` and `ζⱼ ∉ Supp Cʲ` for all `j`.
Then some `ℚ`-divisor `D ≥ 0` has `D ∼_{ℚ,U} C⁰` and `ζⱼ ∉ Supp D` for all `j`. -/
@[mmp "lem_bpr_rational_members_avoiding_points"]
public theorem exists_nonneg_qLinearlyEquivalentOver_forall_notMem_supp {k : Type u} [Field k]
    [Infinite k] {X U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {sU : U ⟶ Spec (.of k)} (hU : IsQuasiProjectiveVariety k sU)
    [IsLocallyNoetherian U] [IsNormal U] (π : X ⟶ U) {r : ℕ} [NeZero r] (ζ : Fin r → X)
    (C : Fin r → QDivisor X) (hC : ∀ j, 0 ≤ C j)
    (hCrel : ∀ j, RDivisor.QLinearlyEquivalentOver π (QDivisor.toRDivisor (C j))
      (QDivisor.toRDivisor (C 0)))
    (hζ : ∀ j, ζ j ∉ (C j).supp) :
    ∃ D : QDivisor X, 0 ≤ D ∧
      RDivisor.QLinearlyEquivalentOver π (QDivisor.toRDivisor D) (QDivisor.toRDivisor (C 0)) ∧
      ∀ j, ζ j ∉ D.supp :=
  MMP.Mori.BprRat.main hU π ζ C hC hCrel hζ

end MMP.Mori.QDivisor
