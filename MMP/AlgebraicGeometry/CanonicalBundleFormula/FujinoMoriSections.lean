module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.HorizontalSections
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimum
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimumEffective
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimumCoeffZero
public import MMP.AlgebraicGeometry.MMP.Fourfold.FixedParts
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus

/-!
# Sections on the total space and on the base of a Fujino–Mori fibration

Let `h : V ⟶ T` be a contraction from a normal variety to a normal variety, `L` a `ℚ`-divisor on
`V` and `φ ≠ 0` a rational function on `V` whose powers span the horizontal sections:
`V(h, iL) = k(T) φ^i` for every integer `i ≥ 1` (`Flips.horizontalSections`). Put `G = div(φ) + L`,
let `D = D_G` be its vertical minimum (`Flips.verticalMinimum`) and `E` the negative part of
`G - h^*D`. Then for every `i ≥ 0` the map `a ↦ φ^i h^*a` is a bijection from
`{a ∈ k(T)^× : div_T(a) + iD ≥ 0}` onto `{s ∈ k(V)^× : div_V(s) + iL + iE ≥ 0}`.

Writing `G - h^*D = B₊ - E` with `B₊, E ≥ 0` without common components, one has
`div(φ^i h^*a) + iL + iE = h^*(div a + iD) + iB₊`; over every prime divisor `P` of `T` some prime
divisor `Q` of `V` over `P` has `coeff_Q(G - h^*D) = 0`, which detects the negative coefficients
of `div a + iD`, and `E` is vertical, so a section of `iL + iE` is a horizontal section of `iL`.

## Main results

* `Flips.bijOn_pow_mul_functionFieldMap_verticalMinimum`: the bijection `a ↦ φ^i h^*a`.

## Implementation notes

The condition `div(ψ) + M ≥ 0` for a nonzero rational function `ψ` and a `ℚ`-divisor `M` is
written coefficientwise, `0 ≤ ord_Q(ψ) + coeff_Q(M)` for every prime divisor `Q`, with Mathlib's
order of vanishing `AlgebraicGeometry.Scheme.ord` at the generic point of `Q`. The divisor
`G = div(φ) + L` is a `ℚ`-divisor `G` given with its coefficients `ord_Q(φ) + coeff_Q(L)`, and
`h^*a` is the image of `a` under the extension of function fields
`AlgebraicGeometry.functionFieldMap h`.

The pull-back `h^*D` is a `ℚ`-divisor `D'` with `Mori.QDivisor.IsPullback`, the pull-back of the
`ℚ`-Cartier `ℚ`-divisor `D`. Fujino and Mori take `T` smooth; smoothness is used only to know that
`D` is `ℚ`-Cartier, which is assumed instead, together with normality of `T`. The hypothesis that
`L` be `ℚ`-Cartier and the membership `φ ∈ V(h, L)`, the latter a consequence of
`V(h, L) = k(T) φ`, are not needed.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Theorem 4.5 (iii)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Aux

variable {V T : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
  [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] (h : V ⟶ T) [IsDominant h]

/-- The pull-back of a unit of the stalk at `h η_Q` has order zero along `Q`. -/
private theorem ord_functionFieldMap_eq_zero_of_isUnit {Q : Mori.PrimeDivisor V} {y : T}
    (hQy : h Q.genericPoint = y) {a : T.presheaf.stalk y} (ha : IsUnit a) :
    V.ord (functionFieldMap h (algebraMap (T.presheaf.stalk y) T.functionField a))
      Q.genericPoint = 0 := by
  subst hQy
  rw [functionFieldMap_algebraMap_stalk]
  exact Q.ord_algebraMap_of_isUnit (ha.map _)

private theorem ord_inv_eq {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (z : X) {g : X.functionField} (hg : g ≠ 0) : X.ord g⁻¹ z = - X.ord g z := by
  have := MMP.Mori.ord_zpow z hg (-1)
  rw [zpow_neg, zpow_one] at this
  rw [this]; ring

/-- A rational function of order zero along `P` is a unit of the stalk at `η_P`. -/
private theorem exists_isUnit_of_ord_eq_zero (P : Mori.PrimeDivisor T) {g : T.functionField}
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
  obtain ⟨a', ha'⟩ := key g⁻¹ (inv_ne_zero hg) (by rw [ord_inv_eq _ hg, h0, neg_zero])
  refine ⟨a, isUnit_iff_exists_inv.mpr ⟨a', ?_⟩, ha⟩
  apply IsFractionRing.injective (T.presheaf.stalk P.genericPoint) T.functionField
  rw [map_mul, ha, ha', mul_inv_cancel₀ hg, map_one]

/-- `ord_Q(h^* t) = ord_P(t) · ord_Q(h^* u)` for `Q` over `P` and `ord_P u = 1`. -/
private theorem ord_functionFieldMap_eq_mul {Q : Mori.PrimeDivisor V} {P : Mori.PrimeDivisor T}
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
  obtain ⟨a, ha, hag⟩ := exists_isUnit_of_ord_eq_zero P hg0 hgord
  have hz := ord_functionFieldMap_eq_zero_of_isUnit h hQP ha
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
private theorem ord_functionFieldMap_eq_zero_of_horizontal {Q : Mori.PrimeDivisor V}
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
  have := ord_functionFieldMap_eq_zero_of_isUnit h (Q := Q) rfl ha
  rwa [hat] at this

private theorem isUnit_of_ord_eq_zero' {R : Type*} [CommRing R] {x : R} (hx : Ring.ord R x = 0) :
    IsUnit x := by
  rw [Ring.ord, Module.length_eq_zero_iff] at hx
  have : Ideal.span {x} = ⊤ := by
    rw [← Ideal.Quotient.subsingleton_iff]
    exact hx
  rwa [Ideal.span_singleton_eq_top] at this

/-- The pull-back of a uniformizer along `P` has order at least `1` along every `Q` over `P`. -/
private theorem one_le_ord_functionFieldMap' (P : Mori.PrimeDivisor T) (Q : Mori.PrimeDivisor V)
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
    hbu (isUnit_of_ord_eq_zero' h0)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hn] at h0 ⊢
  have hn0 : n ≠ 0 := fun e => h0 (by simp [e])
  simp only [ENat.toNat_coe]
  exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0

/-- A uniformizer along `P`. -/
private theorem epsilon_ord_eq_one' (P : Mori.PrimeDivisor T) :
    T.ord (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1)
      P.genericPoint = 1 := by
  have := P.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  exact Classical.epsilon_spec (p := fun u : T.functionField => T.ord u P.genericPoint = 1)
    ⟨_, P.ord_algebraMap_of_irreducible hϖ⟩

/-- The pull-back of a formal sum at a prime divisor `Q` lying over `P`. -/
private theorem formalSumPullback_apply_of_eq' (F : Mori.PrimeDivisor T → ℚ)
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

private theorem formalSumPullback_apply_of_horizontal (F : Mori.PrimeDivisor T → ℚ)
    (Q : Mori.PrimeDivisor V) (hQ : h Q.genericPoint = _root_.genericPoint T) :
    formalSumPullback (R := ℚ) h F Q = 0 := by
  have hc : ¬ Order.coheight (h Q.genericPoint) = 1 := by
    rw [hQ]
    have : Order.coheight (_root_.genericPoint T) = 0 :=
      Order.coheight_eq_zero.mpr fun y _ =>
        (Scheme.le_iff_specializes).mpr (genericPoint_specializes y)
    rw [this]; exact zero_ne_one
  simp only [formalSumPullback, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dif_neg hc]

omit [IsNormal V] in
/-- The integral coefficient of `m • D` is `m` times that of `D`. -/
private theorem coeff_intCast_eq {X : Scheme.{u}} {m : ℕ} {C : Divisor X} {B : QDivisor X}
    (hC : Divisor.toQDivisor C = (m : ℤ) • B) (P : Mori.PrimeDivisor X) :
    (C.coeff P : ℚ) = m * B.coeff P := by
  have := congrArg (fun G : QDivisor X => G.coeff P) hC
  simpa [DivisorWithCoeffs.coeff_smul] using this

/-- **The coefficients of the pull-back `h^*D`** over the generic point of `T` or over a prime
divisor of `T` are those of the pull-back of formal sums. -/
private theorem coeff_pullback_eq {D : QDivisor T} (hDq : D.IsQCartier)
    (hDs : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ D.supp)
    {D' : QDivisor V} (hD' : D.IsPullback h hDs D') (Q : Mori.PrimeDivisor V)
    (hQ : h Q.genericPoint = _root_.genericPoint T ∨
      ∃ P : Mori.PrimeDivisor T, h Q.genericPoint = P.genericPoint) :
    D'.coeff Q = formalSumPullback (R := ℚ) h D.coeff Q := by
  obtain ⟨m, hm, C, hCq, hCc⟩ := hDq.exists_pos
  obtain ⟨C', hC'q, hCp⟩ := hD' m hm C hCq hCc
  obtain ⟨U, hU, ψ, hψ⟩ := hCc (h Q.genericPoint)
  have hcoef := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' h hCp hψ Q hU
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hC'Q := coeff_intCast_eq hC'q Q
  have ht : rationalFunctionsEquivFunctionField T ψ ≠ 0 :=
    (ψ.isUnit.map (rationalFunctionsEquivFunctionField T)).ne_zero
  rcases hQ with hQ | ⟨P, hQP⟩
  · rw [formalSumPullback_apply_of_horizontal h _ Q hQ]
    have h0 := ord_functionFieldMap_eq_zero_of_horizontal h hQ ht
    rw [← hcoef] at h0
    rw [h0] at hC'Q
    simp only [Int.cast_zero] at hC'Q
    exact (mul_eq_zero.mp hC'Q.symm).resolve_left hmq
  · have hCP := coeff_intCast_eq hCq P
    have hψP : C.coeff P = P.ord ψ := hψ P ((P.genericPoint_mem_iff U).mp (hQP ▸ hU))
    have hordP := Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField'
      P ψ
    have hR := ord_functionFieldMap_eq_mul h hQP ht (epsilon_ord_eq_one' P)
    rw [formalSumPullback_apply_of_eq' h _ Q P hQP, zsmul_eq_mul]
    rw [hcoef, hR, ← hordP, ← hψP] at hC'Q
    have : (m : ℚ) * D'.coeff Q = m * (D.coeff P * (V.ord (functionFieldMap h
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Q.genericPoint : ℚ)) := by
      rw [← hC'Q]
      push_cast
      rw [hCP]; ring
    have := mul_left_cancel₀ hmq this
    rw [this]; ring

/-- **The pull-back of an effective `ℚ`-Cartier combination is effective.** If
`div(a) + iD ≥ 0` for a `ℚ`-Cartier `ℚ`-divisor `D` with pull-back `D'`, then
`div(h^*a) + iD' ≥ 0`. -/
private theorem ord_add_nsmul_coeff_pullback_nonneg [CompactSpace V] [CompactSpace T]
    {D : QDivisor T} (hDq : D.IsQCartier)
    (hDs : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ D.supp)
    {D' : QDivisor V} (hD' : D.IsPullback h hDs D') (i : ℕ) {a : T.functionField} (ha : a ≠ 0)
    (hP : ∀ P : Mori.PrimeDivisor T, 0 ≤ (T.ord a P.genericPoint : ℚ) + i * D.coeff P)
    (Q : Mori.PrimeDivisor V) :
    0 ≤ (V.ord (functionFieldMap h a) Q.genericPoint : ℚ) + i * D'.coeff Q := by
  obtain ⟨m, hm, C, hCq, hCc⟩ := hDq.exists_pos
  obtain ⟨C', hC'q, hCp⟩ := hD' m hm C hCq hCc
  have ham : a ^ m ≠ 0 := pow_ne_zero _ ha
  let ψ : (RationalFunctions T)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField T).symm.toMonoidHom (Units.mk0 (a ^ m) ham)
  have hψ' : rationalFunctionsEquivFunctionField T ψ = a ^ m := by simp [ψ]
  have hψs : ∀ Z' : irreducibleComponents V,
      h (componentGenericPoint V Z') ∉ (principalDivisor ψ).supp := fun Z' =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant h _ Z'
  have hiCc : ((i : ℤ) • C).IsCartier := hCc.zsmul _
  have hpA := Divisor.IsPullback.add hiCc (Divisor.isCartier_principalDivisor ψ)
    (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant h (((i : ℤ) • C) +
      principalDivisor ψ))
    (hCp.zsmul hCc (i : ℤ)
      (MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant h _))
    (Divisor.isPullback_principalDivisor ψ hψs)
  have hordψ : ∀ P : Mori.PrimeDivisor T, (P.ord ψ : ℚ) = m * T.ord a P.genericPoint := fun P => by
    rw [Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField', hψ']
    have := MMP.Mori.ord_zpow P.genericPoint ha (m : ℤ)
    rw [zpow_natCast] at this
    rw [this]
    push_cast
    ring
  have h1 := MMP.Fourfold.coeff_nonneg_of_isPullback_of_isEffectiveOn (V := ⊤)
    (hiCc.add (Divisor.isCartier_principalDivisor ψ)) (fun P _ => by
      rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, coeff_principalDivisor]
      have h2 := hP P
      have h3 := coeff_intCast_eq hCq P
      have h4 := hordψ P
      have : (0 : ℚ) ≤ (m : ℚ) * ((T.ord a P.genericPoint : ℚ) + i * D.coeff P) :=
        mul_nonneg (by positivity) h2
      have : (0 : ℚ) ≤ (((i : ℤ) • C.coeff P + P.ord ψ : ℤ) : ℚ) := by
        simp only [smul_eq_mul]
        push_cast
        rw [h3, h4]
        linarith
      exact_mod_cast this)
    hpA Q ((Q.genericPoint_mem_iff _).mp trivial)
  have hc := Helpers_lem_voc_sections_non_positive.coeff_eq_ord_of_isPullback' h
    (Divisor.isPullback_principalDivisor ψ hψs)
    (Divisor.isLocalEquation_principalDivisor ψ ⊤) Q trivial
  rw [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, hc, hψ', map_pow] at h1
  have hs' : functionFieldMap h a ≠ 0 := (map_ne_zero _).mpr ha
  have e := MMP.Mori.ord_zpow Q.genericPoint hs' (m : ℤ)
  rw [zpow_natCast] at e
  rw [e] at h1
  have h3 := coeff_intCast_eq hC'q Q
  have h4 : (0 : ℚ) ≤ (m : ℚ) * ((V.ord (functionFieldMap h a) Q.genericPoint : ℚ) +
      i * D'.coeff Q) := by
    have h5 : (0 : ℚ) ≤ (((i : ℤ) • C'.coeff Q + (m : ℤ) *
        V.ord (functionFieldMap h a) Q.genericPoint : ℤ) : ℚ) := by exact_mod_cast h1
    simp only [smul_eq_mul] at h5
    push_cast at h5
    rw [h3] at h5
    linarith
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm)).mp h4

/-- A horizontal prime divisor lies over the generic point. -/
private theorem map_genericPoint_of_isHorizontal {Q : Mori.PrimeDivisor V}
    (hQ : Mori.PrimeDivisor.IsHorizontal h Q) : h Q.genericPoint = _root_.genericPoint T := by
  have hs : (Q.support : Set V) = closure {Q.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure Q
  have h1 : Dense (closure {h Q.genericPoint} : Set T) := by
    have hQ' : Dense (h '' (Q.support : Set V)) := hQ
    rw [hs] at hQ'
    exact hQ'.mono ((image_closure_subset_closure_image h.continuous).trans (by simp))
  have h2 : IsGenericPoint (h Q.genericPoint) (Set.univ : Set T) := by
    simpa [IsGenericPoint, dense_iff_closure_eq] using h1.closure_eq
  exact ((genericPoint_spec T).eq h2).symm

/-- A prime divisor over the generic point is horizontal. -/
private theorem isHorizontal_of_map_genericPoint {Q : Mori.PrimeDivisor V}
    (hQ : h Q.genericPoint = _root_.genericPoint T) : Mori.PrimeDivisor.IsHorizontal h Q := by
  show Dense (h '' (Q.support : Set V))
  refine Dense.mono (s₁ := {_root_.genericPoint T}) ?_ ?_
  · rintro _ rfl
    exact ⟨Q.genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support Q, hQ⟩
  · rw [dense_iff_closure_eq]
    exact (genericPoint_spec T).def

/-- Membership of a nonzero rational function in the horizontal sections, coefficientwise. -/
private theorem mem_horizontalSections_iff_aux {M : QDivisor V} {ψ : V.functionField} (hψ : ψ ≠ 0) :
    (letI := functionFieldMapAlgebra h; ψ ∈ horizontalSections h M) ↔
      ∀ Q : Mori.PrimeDivisor V, Mori.PrimeDivisor.IsHorizontal h Q →
        0 ≤ (V.ord ψ Q.genericPoint : ℚ) + M.coeff Q := by
  letI := functionFieldMapAlgebra h
  show (∀ Q : Mori.PrimeDivisor V, Mori.PrimeDivisor.IsHorizontal h Q →
      Q.divisorialValuation ψ ≤ WithZero.exp ⌊M.coeff Q⌋) ↔ _
  refine forall₂_congr fun Q _ => ?_
  rw [Q.divisorialValuation_eq_exp_neg_ord hψ, WithZero.exp_le_exp, Int.le_floor]
  push_cast
  constructor <;> intro h <;> linarith

end Aux

/-- The coefficients of the negative part. -/
private theorem negPart_coeff {X : Scheme.{u}} (B : QDivisor X) (Q : Mori.PrimeDivisor X) :
    (B⁻).coeff Q = max (-B.coeff Q) 0 := by
  rw [negPart_def]
  exact Finsupp.sup_apply (f := -B) (g := 0) (i := Q)

/-- The negative part has nonnegative coefficients. -/
private theorem negPart_coeff_nonneg {X : Scheme.{u}} (B : QDivisor X) (Q : Mori.PrimeDivisor X) :
    0 ≤ (B⁻).coeff Q := by
  rw [negPart_coeff]; exact le_max_right _ _

/-- `B + B⁻ ≥ 0`. -/
private theorem coeff_add_negPart_nonneg {X : Scheme.{u}} (B : QDivisor X)
    (Q : Mori.PrimeDivisor X) : 0 ≤ B.coeff Q + (B⁻).coeff Q := by
  rw [negPart_coeff]
  rcases le_total (-B.coeff Q) 0 with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- The negative part vanishes where the coefficient is nonnegative. -/
private theorem negPart_coeff_eq_zero {X : Scheme.{u}} (B : QDivisor X) (Q : Mori.PrimeDivisor X)
    (h : 0 ≤ B.coeff Q) : (B⁻).coeff Q = 0 := by
  rw [negPart_coeff]
  exact max_eq_right (by linarith)

/-- **Sections on the total space and on the base** (Fujino–Mori). For a contraction
`h : V ⟶ T` of normal varieties, a `ℚ`-divisor `L` on `V` and `φ ≠ 0` with
`V(h, iL) = k(T) φ^i` for all `i ≥ 1`, let `G = div(φ) + L`, `D = D_G` and `E` the negative part
of `G - h^*D`. Then for every `i ≥ 0`, `a ↦ φ^i h^*a` is a bijection from
`{a ≠ 0 : div_T(a) + iD ≥ 0}` onto `{s ≠ 0 : div_V(s) + iL + iE ≥ 0}`. -/
@[mmp "lem_cbf_fm_sections"]
public theorem bijOn_pow_mul_functionFieldMap_verticalMinimum {k : Type u} [Field k]
    {V T : Scheme.{u}} {sV : V ⟶ Spec (.of k)} {sT : T ⟶ Spec (.of k)}
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    (h : V ⟶ T) [IsDominant h] (hh : IsContraction k sT sV h)
    (L : QDivisor V) (φ : V.functionField) (hφ : φ ≠ 0)
    (hV : letI := functionFieldMapAlgebra h
      ∀ i : ℕ, 1 ≤ i → horizontalSections h (i • L) = Submodule.span T.functionField {φ ^ i})
    (G : QDivisor V) (hG : ∀ Q : Mori.PrimeDivisor V, G.coeff Q = V.ord φ Q.genericPoint + L.coeff Q)
    (hDq : (verticalMinimum h G).IsQCartier)
    (hDs : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ (verticalMinimum h G).supp)
    (D' : QDivisor V) (hD' : (verticalMinimum h G).IsPullback h hDs D') (i : ℕ) :
    Set.BijOn (fun a : T.functionField => φ ^ i * functionFieldMap h a)
      {a | a ≠ 0 ∧ ∀ P : Mori.PrimeDivisor T,
        0 ≤ (T.ord a P.genericPoint : ℚ) + i * (verticalMinimum h G).coeff P}
      {s | s ≠ 0 ∧ ∀ Q : Mori.PrimeDivisor V,
        0 ≤ (V.ord s Q.genericPoint : ℚ) + i * (L.coeff Q + ((G - D')⁻).coeff Q)} := by
  classical
  letI := functionFieldMapAlgebra h
  have hV' : ∀ i : ℕ, 1 ≤ i →
      horizontalSections h (i • L) = Submodule.span T.functionField {φ ^ i} := hV
  haveI := hh.isProper
  haveI : Surjective h := ⟨Set.range_eq_univ.mp (by
    rw [← h.isClosedMap.isClosed_range.closure_eq]
    exact (IsDominant.denseRange (f := h)).closure_eq)⟩
  haveI : CompactSpace V := by
    haveI := hh.isVariety_source.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace sV
  haveI : CompactSpace T := by
    haveI := hh.isVariety_target.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace sT
  have hφ1 : φ ∈ horizontalSections h ((1 : ℕ) • L) := by
    rw [hV' 1 le_rfl]
    exact Submodule.subset_span (by simp)
  rw [one_smul] at hφ1
  have hφhor := (mem_horizontalSections_iff_aux h hφ).mp hφ1
  have hGhor : ∀ Q : Mori.PrimeDivisor V, h Q.genericPoint = _root_.genericPoint T →
      0 ≤ G.coeff Q := fun Q hQ => by
    rw [hG Q]
    exact hφhor Q (isHorizontal_of_map_genericPoint h hQ)
  have hD'eq := coeff_pullback_eq h hDq hDs hD'
  have hEff : ∀ Q : Mori.PrimeDivisor V, (h Q.genericPoint = _root_.genericPoint T ∨
      ∃ P : Mori.PrimeDivisor T, h Q.genericPoint = P.genericPoint) →
      0 ≤ G.coeff Q - D'.coeff Q := fun Q hQ => by
    rw [hD'eq Q hQ]
    exact coeff_sub_formalSumPullback_verticalMinimum_nonneg h G hGhor Q hQ
  have hexpr : ∀ a : T.functionField, a ≠ 0 → ∀ Q : Mori.PrimeDivisor V,
      (V.ord (φ ^ i * functionFieldMap h a) Q.genericPoint : ℚ) +
        i * (L.coeff Q + ((G - D')⁻).coeff Q) =
      (V.ord (functionFieldMap h a) Q.genericPoint : ℚ) + i * D'.coeff Q +
        i * ((G.coeff Q - D'.coeff Q) + ((G - D')⁻).coeff Q) := by
    intro a ha Q
    have hfa : functionFieldMap h a ≠ 0 := (map_ne_zero _).mpr ha
    have hp := MMP.Mori.ord_zpow Q.genericPoint hφ (i : ℤ)
    rw [zpow_natCast] at hp
    rw [Scheme.ord_mul (pow_ne_zero i hφ) hfa, hp, hG Q]
    push_cast
    ring
  have key : ∀ a : T.functionField, a ≠ 0 →
      ((∀ P : Mori.PrimeDivisor T,
        0 ≤ (T.ord a P.genericPoint : ℚ) + i * (verticalMinimum h G).coeff P) ↔
      ∀ Q : Mori.PrimeDivisor V,
        0 ≤ (V.ord (φ ^ i * functionFieldMap h a) Q.genericPoint : ℚ) +
          i * (L.coeff Q + ((G - D')⁻).coeff Q)) := by
    intro a ha
    constructor
    · intro hP Q
      rw [hexpr a ha Q]
      have h1 := ord_add_nsmul_coeff_pullback_nonneg h hDq hDs hD' i ha hP Q
      have h2 := coeff_add_negPart_nonneg (G - D') Q
      have h3 : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
      have h4 := mul_nonneg h3 h2
      simp only [DivisorWithCoeffs.coeff_sub] at h4
      linarith
    · intro hQall
      by_contra hP
      push Not at hP
      obtain ⟨P, hP⟩ := hP
      obtain ⟨Q, hQP, hz⟩ := exists_coeff_sub_pullback_verticalMinimum_eq_zero h G P
      have hD'Q := hD'eq Q (Or.inr ⟨P, hQP⟩)
      have hGD : (G - D').coeff Q = 0 := by
        rw [DivisorWithCoeffs.coeff_sub, hD'Q]
        exact hz
      have hN : ((G - D')⁻).coeff Q = 0 := negPart_coeff_eq_zero _ Q (le_of_eq hGD.symm)
      have he := one_le_ord_functionFieldMap' h P Q hQP (epsilon_ord_eq_one' P)
      have hR := ord_functionFieldMap_eq_mul h hQP ha (epsilon_ord_eq_one' P)
      have hfs := formalSumPullback_apply_of_eq' h (verticalMinimum h G).coeff Q P hQP
      have hex := hQall Q
      rw [hexpr a ha Q, hR, hN] at hex
      have hGD' : G.coeff Q - D'.coeff Q = 0 := hGD
      rw [hGD'] at hex
      rw [hD'Q, hfs, zsmul_eq_mul] at hex
      push_cast at hex
      have he' : (1 : ℚ) ≤ (V.ord (functionFieldMap h
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Q.genericPoint : ℚ) := by exact_mod_cast he
      have hneg := mul_neg_of_pos_of_neg (by linarith : (0 : ℚ) < (V.ord (functionFieldMap h
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Q.genericPoint : ℚ)) hP
      nlinarith
  have hNhor : ∀ Q : Mori.PrimeDivisor V, Mori.PrimeDivisor.IsHorizontal h Q →
      ((G - D')⁻).coeff Q = 0 := fun Q hQ =>
    negPart_coeff_eq_zero _ Q (hEff Q (Or.inl (map_genericPoint_of_isHorizontal h hQ)))
  have hspan : ∀ j : ℕ, 1 ≤ j → ∀ ψ : V.functionField, ψ ∈ horizontalSections h (j • L) →
      ∃ c : T.functionField, ψ = φ ^ j * functionFieldMap h c := by
    intro j hj ψ hψ
    rw [hV' j hj, Submodule.mem_span_singleton] at hψ
    obtain ⟨c, rfl⟩ := hψ
    exact ⟨c, by rw [Algebra.smul_def, mul_comm]; rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro a ⟨ha, hP⟩
    exact ⟨mul_ne_zero (pow_ne_zero _ hφ) ((map_ne_zero _).mpr ha), (key a ha).mp hP⟩
  · rintro a - b - hab
    exact (functionFieldMap h).injective (mul_left_cancel₀ (pow_ne_zero i hφ) hab)
  · rintro s ⟨hs, hQ'⟩
    obtain ⟨a, hsa⟩ : ∃ a : T.functionField, φ ^ i * functionFieldMap h a = s := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · have hsφ : s * φ ∈ horizontalSections h ((1 : ℕ) • L) := by
          rw [mem_horizontalSections_iff_aux h (mul_ne_zero hs hφ)]
          intro Q hQ
          rw [Scheme.ord_mul hs hφ]
          have h1 := hQ' Q
          simp only [Nat.cast_zero, zero_mul, add_zero] at h1
          have h2 := hφhor Q hQ
          rw [one_smul]
          push_cast
          linarith
        obtain ⟨c, hc⟩ := hspan 1 le_rfl _ hsφ
        refine ⟨c, ?_⟩
        rw [pow_zero, one_mul]
        rw [pow_one] at hc
        exact (mul_right_cancel₀ hφ (hc.trans (mul_comm _ _))).symm
      · have hs' : s ∈ horizontalSections h (i • L) := by
          rw [mem_horizontalSections_iff_aux h hs]
          intro Q hQ
          have h1 := hQ' Q
          rw [hNhor Q hQ, add_zero] at h1
          have : ((i • L : QDivisor V)).coeff Q = i * L.coeff Q := by
            simp [DivisorWithCoeffs.coeff_smul]
          rw [this]
          exact h1
        obtain ⟨c, hc⟩ := hspan i hi s hs'
        exact ⟨c, hc.symm⟩
    have ha : a ≠ 0 := by
      rintro rfl
      apply hs
      rw [← hsa, map_zero, mul_zero]
    exact ⟨a, ⟨ha, (key a ha).mpr (hsa ▸ hQ')⟩, hsa⟩

end MMP.Flips
