module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriModel
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimum
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriSectionRing
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.SectionsAddExceptional
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimumEffective
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimumCoeffZero
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus
public import MMP.AlgebraicGeometry.Divisor.Canonical.OrdFormBijective

/-!
# Enlarging the vertical minimum on a Fujino–Mori model without changing its sections

Let `f : X ⟶ Y` be a dominant morphism of normal integral schemes over a field `k`, `Ω` a rational
pluri-form on `X` with `K_X = div_X(Ω)`, `Δ ≥ 0` a `ℚ`-divisor on `X`, `b` a natural number and `φ`
a nonzero rational function on `X`. Let `(C', σ, X', ν, f')` be a Fujino–Mori model of
`(f, Ω, Δ, b, φ)` (`IsFujinoMoriModel`), with `σ : C' ⟶ Y`, `ν : X' ⟶ X` and `f' : X' ⟶ C'`, where
`K_{X'} = div_{X'}(ν^*Ω)`, `Θ' = ν^*(K_X + Δ) - K_{X'}`, `φ' = ν^*φ` and
`G' = div_{X'}(φ') + b(K_{X'} + Θ')`. Let `D'' = D_{G'}` be the vertical minimum of `G'` along `f'`
(`verticalMinimum`), `Θ'⁻ ≥ 0` the negative part of `Θ'`, `G_Ξ = G' + bΘ'⁻`, `D_{G_Ξ}` the vertical
minimum of `G_Ξ` along `f'` and `N = (1/b)(D_{G_Ξ} - D'')`. Then `N ≥ 0`, and adding `bN` to `D''`
does not change the spaces of sections: `H⁰(C', 𝒪_{C'}(⌊i(D'' + bN)⌋)) = H⁰(C', 𝒪_{C'}(⌊iD''⌋))`
inside the function field `K(C')` for every integer `i ≥ 0`.

## Main results

* `IsFujinoMoriModel.divisorialSubmodule_verticalMinimum_add_negPart`: `N ≥ 0` and the spaces of
  sections of `⌊i(D'' + bN)⌋` and `⌊iD''⌋` on `C'` agree.

## Implementation notes

* The vertical minimum is `verticalMinimum f'`, the negative part of `Θ'` is Mathlib's `negPart`
  on the finitely supported functions `QDivisor X'`, and `N` is written out in full.
* The spaces `H⁰(C', 𝒪_{C'}(⌊L⌋))` are the global sections
  `Mori.Divisor.divisorialSubmodule ⌊L⌋ ⊤`, subspaces of `𝒦_{C'}(C') = K(C')`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Theorem 4.5 (ii)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace MMP.Flips

open MMP.Mori

section Aux

variable {V T : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
  [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] (h : V ⟶ T) [IsDominant h]

/-- The pull-back of a unit of the stalk at `h η_Q` has order zero along `Q`. -/
private theorem xi_ord_functionFieldMap_eq_zero_of_isUnit {Q : Mori.PrimeDivisor V} {y : T}
    (hQy : h Q.genericPoint = y) {a : T.presheaf.stalk y} (ha : IsUnit a) :
    V.ord (functionFieldMap h (algebraMap (T.presheaf.stalk y) T.functionField a))
      Q.genericPoint = 0 := by
  subst hQy
  rw [functionFieldMap_algebraMap_stalk]
  exact Q.ord_algebraMap_of_isUnit (ha.map _)

omit [IsNormal V] [IsNormal T] [IsLocallyNoetherian V] in
private theorem xi_ord_inv_eq {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (z : X) {g : X.functionField} (hg : g ≠ 0) : X.ord g⁻¹ z = - X.ord g z := by
  have := MMP.Mori.ord_zpow z hg (-1)
  rw [zpow_neg, zpow_one] at this
  rw [this]; ring

/-- A rational function of order zero along `P` is a unit of the stalk at `η_P`. -/
private theorem xi_exists_isUnit_of_ord_eq_zero (P : Mori.PrimeDivisor T) {g : T.functionField}
    (hg : g ≠ 0) (h0 : T.ord g P.genericPoint = 0) :
    ∃ a : T.presheaf.stalk P.genericPoint, IsUnit a ∧
      algebraMap (T.presheaf.stalk P.genericPoint) T.functionField a = g := by
  have key : ∀ x : T.functionField, x ≠ 0 → T.ord x P.genericPoint = 0 →
      ∃ a : T.presheaf.stalk P.genericPoint,
        algebraMap (T.presheaf.stalk P.genericPoint) T.functionField a = x := by
    intro x hx hx0
    have hv : P.divisorialValuation x ≤ 1 := by
      rw [P.divisorialValuation_eq_exp_neg_ord hx, hx0, neg_zero, WithZero.exp_zero]
    exact (P.divisorialValuation_le_one_iff x).mp hv
  obtain ⟨a, ha⟩ := key g hg h0
  obtain ⟨a', ha'⟩ := key g⁻¹ (inv_ne_zero hg) (by rw [xi_ord_inv_eq _ hg, h0, neg_zero])
  refine ⟨a, isUnit_iff_exists_inv.mpr ⟨a', ?_⟩, ha⟩
  apply IsFractionRing.injective (T.presheaf.stalk P.genericPoint) T.functionField
  rw [map_mul, ha, ha', mul_inv_cancel₀ hg, map_one]

/-- `ord_Q(h^* t) = ord_P(t) · ord_Q(h^* u)` for `Q` over `P` and `ord_P u = 1`. -/
private theorem xi_ord_functionFieldMap_eq_mul {Q : Mori.PrimeDivisor V} {P : Mori.PrimeDivisor T}
    (hQP : h Q.genericPoint = P.genericPoint) {t u : T.functionField} (ht : t ≠ 0)
    (hu : T.ord u P.genericPoint = 1) :
    V.ord (functionFieldMap h t) Q.genericPoint =
      T.ord t P.genericPoint * V.ord (functionFieldMap h u) Q.genericPoint := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Scheme.ord_zero] at hu
    exact absurd hu (by simp)
  set n := T.ord t P.genericPoint with hn
  have hun : u ^ (-n) ≠ 0 := zpow_ne_zero _ hu0
  have hg0 : t * u ^ (-n) ≠ 0 := mul_ne_zero ht hun
  have hgord : T.ord (t * u ^ (-n)) P.genericPoint = 0 := by
    rw [Scheme.ord_mul ht hun, MMP.Mori.ord_zpow _ hu0, hu]; ring
  obtain ⟨a, ha, hag⟩ := xi_exists_isUnit_of_ord_eq_zero P hg0 hgord
  have hz := xi_ord_functionFieldMap_eq_zero_of_isUnit h hQP ha
  rw [hag] at hz
  have hu1 : functionFieldMap h u ≠ 0 := (map_ne_zero _).mpr hu0
  have hun1 : functionFieldMap h u ^ (-n) ≠ 0 := zpow_ne_zero _ hu1
  have hg1 : functionFieldMap h (t * u ^ (-n)) ≠ 0 := (map_ne_zero _).mpr hg0
  have ht' : functionFieldMap h t =
      functionFieldMap h (t * u ^ (-n)) * functionFieldMap h u ^ n := by
    rw [map_mul, map_zpow₀, mul_assoc, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hu1), mul_one]
  rw [ht', Scheme.ord_mul hg1 (zpow_ne_zero _ hu1), hz, MMP.Mori.ord_zpow _ hu1, zero_add]

/-- The pull-back of a nonzero rational function of `T` has order zero along every `Q` over the
generic point of `T`. -/
private theorem xi_ord_functionFieldMap_eq_zero_of_horizontal {Q : Mori.PrimeDivisor V}
    (hQ : h Q.genericPoint = _root_.genericPoint T) {t : T.functionField} (ht : t ≠ 0) :
    V.ord (functionFieldMap h t) Q.genericPoint = 0 := by
  have key : ∀ y : T, y = _root_.genericPoint T → ∀ c : T.functionField, c ≠ 0 →
      ∃ a : T.presheaf.stalk y, IsUnit a ∧
        algebraMap (T.presheaf.stalk y) T.functionField a = c := by
    rintro y rfl c hc
    refine ⟨c, (isUnit_iff_ne_zero (G₀ := T.functionField)).mpr hc, ?_⟩
    change (T.presheaf.stalkSpecializes _).hom c = c
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨a, ha, hat⟩ := key _ hQ t ht
  have := xi_ord_functionFieldMap_eq_zero_of_isUnit h (Q := Q) rfl ha
  rwa [hat] at this

/-- A uniformizer along `P`. -/
private theorem xi_epsilon_ord_eq_one (P : Mori.PrimeDivisor T) :
    T.ord (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1)
      P.genericPoint = 1 := by
  have := P.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  exact Classical.epsilon_spec (p := fun u : T.functionField => T.ord u P.genericPoint = 1)
    ⟨_, P.ord_algebraMap_of_irreducible hϖ⟩

/-- The pull-back of a formal sum at a prime divisor `Q` lying over `P`. -/
private theorem xi_formalSumPullback_apply_of_eq (F : Mori.PrimeDivisor T → ℚ)
    (Q : Mori.PrimeDivisor V) (P : Mori.PrimeDivisor T)
    (hQP : h Q.genericPoint = P.genericPoint) :
    formalSumPullback (R := ℚ) h F Q =
      V.ord (functionFieldMap h
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Q.genericPoint • F P := by
  have hc : Order.coheight (h Q.genericPoint) = 1 := by
    rw [hQP]; exact P.coheight_genericPoint
  have hPP : AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hc = P :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hc).trans hQP)
  simp only [formalSumPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_pos hc]
  rw [hPP]

private theorem xi_isUnit_of_ord_eq_zero {R : Type*} [CommRing R] {x : R} (hx : Ring.ord R x = 0) :
    IsUnit x := by
  rw [Ring.ord, Module.length_eq_zero_iff] at hx
  have : Ideal.span {x} = ⊤ := by
    rw [← Ideal.Quotient.subsingleton_iff]
    exact hx
  rwa [Ideal.span_singleton_eq_top] at this

/-- The pull-back of a uniformizer along `P` has order at least `1` along every `Q` over `P`. -/
private theorem xi_one_le_ord_functionFieldMap (P : Mori.PrimeDivisor T) (Q : Mori.PrimeDivisor V)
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
    hbu (xi_isUnit_of_ord_eq_zero h0)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hn] at h0 ⊢
  have hn0 : n ≠ 0 := fun e => h0 (by simp [e])
  simp only [ENat.toNat_coe]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0

end Aux

/-- A dominant morphism of integral schemes maps the generic point of the source outside the
support of every `ℚ`-divisor. -/
private theorem xi_map_componentGenericPoint_notMem_qSupp {V W : Scheme.{u}} [IsIntegral V]
    (g : V ⟶ W) [IsDominant g]
    (D : QDivisor W) (C : irreducibleComponents V) : g (componentGenericPoint V C) ∉ D.supp := by
  intro hmem
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  have hZ : (C.1 : Set V) = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using C.2
  have hgen : IsGenericPoint (componentGenericPoint V C) Set.univ := by
    have := isGenericPoint_componentGenericPoint V C
    rwa [hZ] at this
  have hfgen : closure {g (componentGenericPoint V C)} = Set.univ := by
    have := (hgen.image g.continuous).def
    rwa [Set.image_univ, g.denseRange.closure_range] at this
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have hall : ∀ y : W, y ≤ E.genericPoint := fun y => by
    refine specializes_iff_mem_closure.mpr ?_
    have hcl : closure {g (componentGenericPoint V C)} ⊆ closure {E.genericPoint} :=
      closure_minimal (Set.singleton_subset_iff.mpr hE) isClosed_closure
    refine hcl ?_
    rw [hfgen]
    trivial
  have hmax : IsMax E.genericPoint := fun y _ => hall y
  have h0 := Order.coheight_eq_zero.mpr hmax
  rw [E.coheight_genericPoint] at h0
  exact one_ne_zero h0

/-- The pull-back of `D` multiplies by `m` when `D` is multiplied by `m`. -/
private theorem xi_isPullback_nsmul {X X' : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
    (μ : X' ⟶ X) {D : QDivisor X}
    (hD : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ D.supp)
    {L' : QDivisor X'} (hL' : D.IsPullback μ hD L') (m : ℕ)
    (hm : ∀ Z : irreducibleComponents X', μ (componentGenericPoint X' Z) ∉ (m • D).supp) :
    (m • D).IsPullback μ hm (m • L') := by
  intro n hn D₀ hD₀ hc
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have : D₀ = 0 := Divisor.toQDivisor_injective (by rw [hD₀]; simp)
    subst this
    exact ⟨0, by simp, Divisor.isPullback_zero _⟩
  · have h' : Divisor.toQDivisor D₀ = ((n * m : ℕ) : ℤ) • D := by
      rw [hD₀, ← natCast_zsmul D m, ← mul_smul]
      push_cast
      rfl
    obtain ⟨D', h1, h2⟩ := hL' (n * m) (Nat.mul_pos hn hm0) D₀ h' hc
    refine ⟨D', ?_, h2⟩
    rw [h1, ← natCast_zsmul L' m, ← mul_smul]
    push_cast
    rfl

/-- The coefficients of the negative part. -/
private theorem xi_negPart_coeff {X : Scheme.{u}} (B : QDivisor X) (Q : Mori.PrimeDivisor X) :
    (B⁻).coeff Q = max (-B.coeff Q) 0 := by
  rw [negPart_def]
  exact Finsupp.sup_apply (f := -B) (g := 0) (i := Q)

/-- The coefficient of `m • D` is `m` times that of `D`. -/
private theorem xi_coeff_nsmul_eq {Z : Scheme.{u}} (m : ℕ) (D : QDivisor Z)
    (P : Mori.PrimeDivisor Z) : (m • D).coeff P = m * D.coeff P := by
  simp [DivisorWithCoeffs.coeff_smul]

/-- Membership of a rational function in the global sections of `𝒪_X(⌊N⌋)`, coefficientwise. -/
private theorem xi_mem_roundDown_divisorialSubmodule_top_iff {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (N : QDivisor X)
    (x : (rationalFunctionsPresheaf X).obj (op ⊤)) :
    x ∈ (DivisorWithCoeffs.roundDown N).divisorialSubmodule ⊤ ↔
      (rationalFunctionsEquivFunctionField X (rationalFunctionsPresheafTopEquiv X x) = 0 ∨
        ∀ P : Mori.PrimeDivisor X,
          0 ≤ (X.ord (rationalFunctionsEquivFunctionField X
            (rationalFunctionsPresheafTopEquiv X x)) P.genericPoint : ℚ) + N.coeff P) := by
  set g := rationalFunctionsEquivFunctionField X (rationalFunctionsPresheafTopEquiv X x) with hg
  have key := Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff'
    (DivisorWithCoeffs.roundDown N) ⊤ g
  have hid : ∀ y, (rationalFunctionsPresheaf X).map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op y
      = y := fun y => by
    have : (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤) = 𝟙 _ := rfl
    rw [this, op_id, CategoryTheory.Functor.map_id]
    rfl
  simp only [hid] at key
  have hx : (rationalFunctionsPresheafTopEquiv X).symm
      ((rationalFunctionsEquivFunctionField X).symm g) = x := by
    rw [hg, RingEquiv.symm_apply_apply]
    exact (rationalFunctionsPresheafTopEquiv X).symm_apply_apply _
  rw [hx] at key
  have hne : ∀ E : Mori.PrimeDivisor X,
      (E.support ∩ ((⊤ : X.Opens) : Set X)).Nonempty := fun E => by
    have : E.genericPoint ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact ⟨_, this, trivial⟩
  rw [key]
  by_cases hg0 : g = 0
  · simp [hg0]
  · simp only [hg0, false_or]
    constructor
    · intro h P
      have := h P (hne P)
      rw [DivisorWithCoeffs.coeff_roundDown] at this
      rw [neg_le, Int.le_floor] at this
      push_cast at this
      linarith
    · intro h P _
      have := h P
      rw [DivisorWithCoeffs.coeff_roundDown, neg_le, Int.le_floor]
      push_cast
      linarith

/-- Let `(C', σ, X', ν, f')` be a Fujino–Mori model of `(f, Ω, Δ, b, φ)` with `Δ ≥ 0`, where
`K_{X'} = div_{X'}(ν^*Ω)`, `Θ' = ν^*(K_X + Δ) - K_{X'}`, `φ' = ν^*φ` and
`G' = div_{X'}(φ') + b(K_{X'} + Θ')`. Let `D'' = D_{G'}` be the vertical minimum of `G'` along
`f'`, `Θ'⁻` the negative part of `Θ'`, `G_Ξ = G' + bΘ'⁻` and `N = (1/b)(D_{G_Ξ} - D'')`. Then
`N ≥ 0` and `H⁰(C', ⌊i(D'' + bN)⌋) = H⁰(C', ⌊iD''⌋)` inside `K(C')` for every `i ≥ 0`. -/
@[mmp "thm_cbf_canonical_bundle_formula_xi"]
public theorem IsFujinoMoriModel.divisorialSubmodule_verticalMinimum_add_negPart
    {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {Δ : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ}
    {C' : Scheme.{u}} {sC : C' ⟶ Spec (.of k)} [IsIntegral C'] [IsLocallyNoetherian C']
    [IsNormal C'] {σ : C' ⟶ Y}
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {ν : X' ⟶ X} [IsDominant ν] [LocallyOfFiniteType (ν ≫ sX)] {f' : X' ⟶ C'} [IsDominant f']
    {Θ' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {G' : QDivisor X'}
    (hM : IsFujinoMoriModel sX sY f n Ω Δ b φ sC σ ν f' Θ' φ' G') (hΔ : 0 ≤ Δ) :
    0 ≤ (b : ℚ)⁻¹ • (verticalMinimum f' (G' + (b : ℚ) • Θ'⁻) - verticalMinimum f' G') ∧
      ∀ i : ℕ,
        Divisor.divisorialSubmodule (i • (verticalMinimum f' G' + (b : ℚ) • ((b : ℚ)⁻¹ •
          (verticalMinimum f' (G' + (b : ℚ) • Θ'⁻) - verticalMinimum f' G')))).roundDown ⊤ =
        (i • verticalMinimum f' G').roundDown.divisorialSubmodule ⊤ := by
  classical
  have hB := (IsFujinoMoriModel.bijOn_and_sectionRing_ringEquiv hM).1
  obtain ⟨hcon, hpX, hpY, hΩ, hK, hQC, hb, hpC, hsm, hσs, hσp, hσb, hpX', hνpr, hνb, hf',
    hcomm, ⟨hD, hpull⟩, hφ', hG', ha, hbb, hc, hd⟩ := hM
  haveI : IsProper ν := hνpr
  haveI : IsProper f' := hf'.isProper
  haveI : Surjective f' := ⟨Set.range_eq_univ.mp (by
    rw [← f'.isClosedMap.isClosed_range.closure_eq]
    exact (IsDominant.denseRange (f := f')).closure_eq)⟩
  have hXv : IsNormalVariety k sX := ⟨((Mori.isProjectiveVariety_iff k sX).1 hpX).1, inferInstance⟩
  have hX'v : IsNormalVariety k (ν ≫ sX) :=
    ⟨((Mori.isProjectiveVariety_iff k (ν ≫ sX)).1 hpX').1, inferInstance⟩
  have hbij : Function.Bijective (functionFieldMap ν) := hνb.functionFieldMap_bijective
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  set K' : QDivisor X' :=
    Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX ν Ω)) + Θ' with hK'
  set ψ' : X'.functionField :=
    rationalFunctionsEquivFunctionField X' (φ' : RationalFunctions X') with hψ'
  have hψ0 : ψ' ≠ 0 := (φ'.isUnit.map (rationalFunctionsEquivFunctionField X')).ne_zero
  have hG : ∀ Q : Mori.PrimeDivisor X', G'.coeff Q =
      X'.ord ψ' Q.genericPoint + ((b : ℚ) • K').coeff Q := fun Q => by
    rw [hG']
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor, coeff_principalDivisor]
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField' Q φ']
  set GΞ : QDivisor X' := G' + (b : ℚ) • Θ'⁻ with hGΞ
  set D1 : QDivisor C' := verticalMinimum f' GΞ with hD1
  set D0 : QDivisor C' := verticalMinimum f' G' with hD0
  have hneg0 : ∀ Q : Mori.PrimeDivisor X', 0 ≤ (Θ'⁻).coeff Q := fun Q => by
    rw [xi_negPart_coeff]; exact le_max_right _ _
  have hGΞcoeff : ∀ Q : Mori.PrimeDivisor X', GΞ.coeff Q = G'.coeff Q + (b : ℚ) * (Θ'⁻).coeff Q :=
    fun Q => by simp [hGΞ, DivisorWithCoeffs.coeff_smul]
  have hGΞge : ∀ Q : Mori.PrimeDivisor X', G'.coeff Q ≤ GΞ.coeff Q := fun Q => by
    rw [hGΞcoeff]
    have := mul_nonneg (Nat.cast_nonneg (α := ℚ) b) (hneg0 Q)
    linarith
  have hGΞhor : ∀ Q : Mori.PrimeDivisor X', f' Q.genericPoint = _root_.genericPoint C' →
      0 ≤ GΞ.coeff Q := fun Q hQ => (hbb Q hQ).1.trans (hGΞge Q)
  have hΞeff := coeff_sub_formalSumPullback_verticalMinimum_nonneg f' GΞ hGΞhor
  have h0eff := coeff_sub_formalSumPullback_verticalMinimum_nonneg f' G' (fun Q hQ => (hbb Q hQ).1)
  have hmono : ∀ P : Mori.PrimeDivisor C', D0.coeff P ≤ D1.coeff P := by
    intro P
    obtain ⟨Q, hQP, hz⟩ := exists_coeff_sub_pullback_verticalMinimum_eq_zero f' GΞ P
    have hfs1 := xi_formalSumPullback_apply_of_eq f' D1.coeff Q P hQP
    have hfs0 := xi_formalSumPullback_apply_of_eq f' D0.coeff Q P hQP
    have h0 : 0 ≤ G'.coeff Q - formalSumPullback (R := ℚ) f' D0.coeff Q := h0eff Q (ha Q)
    rw [hfs0, zsmul_eq_mul] at h0
    rw [hfs1, zsmul_eq_mul] at hz
    have hc1 := xi_one_le_ord_functionFieldMap f' P Q hQP (xi_epsilon_ord_eq_one P)
    have hc1' : (1 : ℚ) ≤ (X'.ord (functionFieldMap f'
        (Classical.epsilon fun u : C'.functionField => C'.ord u P.genericPoint = 1))
        Q.genericPoint : ℚ) := by exact_mod_cast hc1
    have hGle := hGΞge Q
    set c : ℚ := (X'.ord (functionFieldMap f'
        (Classical.epsilon fun u : C'.functionField => C'.ord u P.genericPoint = 1))
        Q.genericPoint : ℚ) with hc
    have hcpos : 0 < c := by linarith
    have : c * D0.coeff P ≤ c * D1.coeff P := by linarith
    exact le_of_mul_le_mul_left this hcpos
  have hN : 0 ≤ (b : ℚ)⁻¹ • (D1 - D0) := by
    rw [Finsupp.le_def]
    intro P
    have := hmono P
    have hbi : (0 : ℚ) ≤ (b : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_smul, Pi.smul_apply, Finsupp.coe_sub,
      Pi.sub_apply, smul_eq_mul]
    exact mul_nonneg hbi (sub_nonneg.mpr this)
  refine ⟨hN, fun i => ?_⟩
  have hsimp : D0 + (b : ℚ) • ((b : ℚ)⁻¹ • (D1 - D0)) = D1 := by
    rw [smul_smul, mul_inv_cancel₀ hb0, one_smul]; abel
  rw [hsimp]
  -- `Θ'⁻` is `ν`-exceptional
  have hgE : ∀ m : ℕ,
      RationalMap.transformDivisor (X := X') ν.toRationalMap (m • (Θ'⁻)) = 0 := by
    intro m
    refine Finsupp.ext fun P => ?_
    obtain ⟨Q, hQ, hiso, htr⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hXv hX'v hνb P
    rw [htr]
    have hLtr := MMP.Positivity.transformDivisor_of_isPullback hXv hX'v hνb hQC hD hpull
    have e1 : K'.coeff Q = (Divisor.toQDivisor (divisorOfForm Ω) + Δ).coeff P := by
      have := htr (R := ℚ) K'
      rw [hLtr] at this
      exact this.symm
    have e2 : (divisorOfForm (pullbackRationalPluriForms sX ν Ω)).coeff Q =
        (divisorOfForm Ω).coeff P := by
      rw [coeff_divisorOfForm, coeff_divisorOfForm]
      haveI := hiso
      exact MMP.Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_isIso
        ν hbij Q P hQ Ω
    have hΘ : 0 ≤ Θ'.coeff Q := by
      have h1 : Θ'.coeff Q = Δ.coeff P := by
        rw [hK'] at e1
        simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at e1
        rw [e2] at e1
        linarith
      rw [h1]
      have := Finsupp.le_def.1 hΔ P
      simpa [DivisorWithCoeffs.coeff_apply] using this
    have h2 : (Θ'⁻).coeff Q = 0 := by
      rw [xi_negPart_coeff]; exact max_eq_right (by linarith)
    change (m • Θ'⁻).coeff Q = 0
    rw [xi_coeff_nsmul_eq, h2, mul_zero]
  have hmQ : ∀ N : ℕ, (N • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).IsQCartier := by
    intro N
    obtain ⟨n₀, hn₀, D₀, hD₀, hc₀⟩ := hQC
    refine ⟨n₀, hn₀, (N : ℤ) • D₀, ?_, hc₀.zsmul _⟩
    rw [map_zsmul, hD₀, natCast_zsmul]
    exact smul_comm _ _ _
  have hmD : ∀ N : ℕ, ∀ Z : irreducibleComponents X',
      ν (componentGenericPoint X' Z) ∉
        (N • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).supp := fun N Z =>
    xi_map_componentGenericPoint_notMem_qSupp ν _ Z
  ext x
  rw [xi_mem_roundDown_divisorialSubmodule_top_iff, xi_mem_roundDown_divisorialSubmodule_top_iff]
  set g := rationalFunctionsEquivFunctionField C' (rationalFunctionsPresheafTopEquiv C' x)
    with hg
  by_cases hg0 : g = 0
  · simp [hg0]
  simp only [hg0, false_or]
  constructor
  · intro hP
    simp only [xi_coeff_nsmul_eq] at hP ⊢
    intro P0
    have hga : functionFieldMap f' g ≠ 0 := (map_ne_zero _).mpr hg0
    set s' : X'.functionField := ψ' ^ i * functionFieldMap f' g with hs'
    have hs'0 : s' ≠ 0 := mul_ne_zero (pow_ne_zero _ hψ0) hga
    obtain ⟨s, hs⟩ := hbij.2 s'
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact hs'0 (by rw [← hs, map_zero])
    have hT : ∀ Q : Mori.PrimeDivisor X',
        0 ≤ (X'.ord (functionFieldMap ν s) Q.genericPoint : ℚ) +
          ((i * b : ℕ) • K').coeff Q + ((i * b : ℕ) • Θ'⁻).coeff Q := by
      intro Q
      rw [hs, xi_coeff_nsmul_eq, xi_coeff_nsmul_eq]
      have hord : (X'.ord s' Q.genericPoint : ℚ) = i * X'.ord ψ' Q.genericPoint +
          X'.ord (functionFieldMap f' g) Q.genericPoint := by
        have hp := MMP.Mori.ord_zpow Q.genericPoint hψ0 (i : ℤ)
        rw [zpow_natCast] at hp
        rw [hs', Scheme.ord_mul (pow_ne_zero i hψ0) hga, hp]
        push_cast; ring
      have hGΞQ : GΞ.coeff Q = X'.ord ψ' Q.genericPoint + b * K'.coeff Q +
          b * (Θ'⁻).coeff Q := by
        rw [hGΞcoeff, hG]
        simp [DivisorWithCoeffs.coeff_smul]
      have key : 0 ≤ (X'.ord (functionFieldMap f' g) Q.genericPoint : ℚ) + i * GΞ.coeff Q := by
        rcases ha Q with hQ | ⟨P, hQP⟩
        · rw [xi_ord_functionFieldMap_eq_zero_of_horizontal f' hQ hg0]
          have := mul_nonneg (Nat.cast_nonneg (α := ℚ) i) (hGΞhor Q hQ)
          simpa using this
        · have hR := xi_ord_functionFieldMap_eq_mul f' hQP hg0 (xi_epsilon_ord_eq_one P)
          have hfs := xi_formalSumPullback_apply_of_eq f' D1.coeff Q P hQP
          have h1 : 0 ≤ GΞ.coeff Q - formalSumPullback (R := ℚ) f' D1.coeff Q :=
            hΞeff Q (ha Q)
          rw [hfs, zsmul_eq_mul] at h1
          have hc1 := xi_one_le_ord_functionFieldMap f' P Q hQP (xi_epsilon_ord_eq_one P)
          have hc1' : (1 : ℚ) ≤ (X'.ord (functionFieldMap f'
              (Classical.epsilon fun u : C'.functionField => C'.ord u P.genericPoint = 1))
              Q.genericPoint : ℚ) := by exact_mod_cast hc1
          set c : ℚ := (X'.ord (functionFieldMap f'
              (Classical.epsilon fun u : C'.functionField => C'.ord u P.genericPoint = 1))
              Q.genericPoint : ℚ) with hc
          have hPP := hP P
          rw [hR]
          push_cast
          nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ c) hPP,
            mul_nonneg (Nat.cast_nonneg (α := ℚ) i) h1]
      rw [hord]
      rw [hGΞQ] at key
      push_cast
      nlinarith [key]
    have hmL := xi_isPullback_nsmul ν hD hpull (i * b) (hmD (i * b))
    have hE : 0 ≤ ((i * b : ℕ) • Θ'⁻) := nsmul_nonneg (negPart_nonneg _) _
    have hiff := (ord_add_pullback_add_exceptional_nonneg_iff hXv ν hX'v hνb (hmQ (i * b))
      (hmD (i * b)) hmL hE (hgE _) hs0).1 hT
    have hsmem : s ∈ {s : X.functionField | s ≠ 0 ∧ ∀ Q : Mori.PrimeDivisor X,
        0 ≤ (X.ord s Q.genericPoint : ℚ) +
          i * ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff Q} := by
      refine ⟨hs0, fun P => ?_⟩
      have h1 := hiff P
      have e2 : ((i * b : ℕ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff P =
          i * ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff P := by
        simp only [DivisorWithCoeffs.coeff_smul, nsmul_eq_mul]
        push_cast; ring
      rw [e2] at h1
      exact h1
    obtain ⟨a', ⟨ha'0, ha'⟩, hga'⟩ := (hB i).surjOn ⟨s, hsmem, hs⟩
    have haa : a' = g :=
      (functionFieldMap f').injective (mul_left_cancel₀ (pow_ne_zero i hψ0) hga')
    rw [← haa]
    exact ha' P0
  · intro hP P
    have h1 := hP P
    simp only [xi_coeff_nsmul_eq] at h1 ⊢
    have := mul_le_mul_of_nonneg_left (hmono P) (Nat.cast_nonneg i : (0 : ℚ) ≤ i)
    linarith

end MMP.Flips
