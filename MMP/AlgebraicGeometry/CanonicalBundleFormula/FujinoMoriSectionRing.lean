module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriModel
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimum
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.SectionRing
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriSections
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.SectionsAddExceptional
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimumEffective
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders
public import MMP.AlgebraicGeometry.Divisor.OrderOverIsoLocus
public import MMP.AlgebraicGeometry.Divisor.Pullback

/-!
# The section rings of a Fujino–Mori model

Let `f : X → Y` be a dominant morphism of normal integral schemes over a field `k`, let `Ω` be a
rational pluri-form on `X`, `Δ` a `ℚ`-divisor on `X`, `b` a natural number and `φ` a nonzero
rational function on `X`. Let `(C', σ, X', ν, f')` be a Fujino–Mori model of `(f, Ω, Δ, b, φ)`
(`Flips.IsFujinoMoriModel`), with `Θ'`, `φ'` and `G' = div(φ') + b(K_{X'} + Θ')`, and let
`D'' = D_{G'}` be the vertical minimum of `G'` along `f'` (`Flips.verticalMinimum`).
Identifying `k(X')` with `k(X)` through `ν^*`, for every integer `i ≥ 0` the map
`a ↦ φ'^i f'^*a` is a bijection from `{a ∈ k(C')^× : div_{C'}(a) + iD'' ≥ 0}` onto
`{s ∈ k(X)^× : div_X(s) + ib(K_X + Δ) ≥ 0}`, and these maps, with `0 ↦ 0`, form an isomorphism
of graded `k`-algebras `R(C', D'') ≅ R(X, b(K_X + Δ))`.

## Main results

* `Flips.IsFujinoMoriModel.bijOn_and_sectionRing_ringEquiv`: the bijections `a ↦ φ'^i f'^*a` and
  the graded isomorphism of section rings they define.

## Implementation notes

* The condition `div(ψ) + M ≥ 0` for a nonzero rational function `ψ` and a `ℚ`-divisor `M` is
  written coefficientwise, `0 ≤ ord_Q(ψ) + coeff_Q(M)` for every prime divisor `Q`, with
  Mathlib's order of vanishing `AlgebraicGeometry.Scheme.ord` at the generic point of `Q`.
* The identification of `k(X')` with `k(X)` through `ν^*` is made explicit: the bijection lands
  in the image of `{s ∈ k(X)^× : div_X(s) + ib(K_X + Δ) ≥ 0}` under
  `AlgebraicGeometry.functionFieldMap ν`, and the isomorphism of section rings is described
  degreewise by `ν^*((e p)_m) = φ'^m f'^*(p_m)`, the coefficients of `R(C', D'')` and
  `R(X, b(K_X + Δ))` being read in the function fields through
  `Mori.rationalFunctionsPresheafTopEquiv` and `Mori.rationalFunctionsEquivFunctionField`.
* An isomorphism of graded `k`-algebras is a ring isomorphism `e` sending the constant `c ∈ k`
  (through `Mori.scalarsToGlobalSections`) to the constant `c`, and preserving homogeneity: `p` is
  homogeneous of degree `m` (its support is contained in `{m}`) if and only if `e p` is.
* The isomorphism is the restriction of the injective ring homomorphism
  `K(C')[t] → K(X)[t]`, `∑ p_m tᵐ ↦ ∑ ν^{*-1}(f'^* p_m) φᵐ tᵐ`, to the section rings; that it
  maps `R(C', D'')` onto `R(X, b(K_X + Δ))` is the bijection in each degree.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Theorem 4.5 (iii)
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
private theorem ord_functionFieldMap_eq_zero_of_isUnit' {Q : Mori.PrimeDivisor V} {y : T}
    (hQy : h Q.genericPoint = y) {a : T.presheaf.stalk y} (ha : IsUnit a) :
    V.ord (functionFieldMap h (algebraMap (T.presheaf.stalk y) T.functionField a))
      Q.genericPoint = 0 := by
  subst hQy
  rw [functionFieldMap_algebraMap_stalk]
  exact Q.ord_algebraMap_of_isUnit (ha.map _)

omit [IsNormal V] [IsNormal T] [IsLocallyNoetherian V] in
private theorem ord_inv_eq' {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (z : X) {g : X.functionField} (hg : g ≠ 0) : X.ord g⁻¹ z = - X.ord g z := by
  have := MMP.Mori.ord_zpow z hg (-1)
  rw [zpow_neg, zpow_one] at this
  rw [this]; ring

/-- A rational function of order zero along `P` is a unit of the stalk at `η_P`. -/
private theorem exists_isUnit_of_ord_eq_zero' (P : Mori.PrimeDivisor T) {g : T.functionField}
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
  obtain ⟨a', ha'⟩ := key g⁻¹ (inv_ne_zero hg) (by rw [ord_inv_eq' _ hg, h0, neg_zero])
  refine ⟨a, isUnit_iff_exists_inv.mpr ⟨a', ?_⟩, ha⟩
  apply IsFractionRing.injective (T.presheaf.stalk P.genericPoint) T.functionField
  rw [map_mul, ha, ha', mul_inv_cancel₀ hg, map_one]

/-- `ord_Q(h^* t) = ord_P(t) · ord_Q(h^* u)` for `Q` over `P` and `ord_P u = 1`. -/
private theorem ord_functionFieldMap_eq_mul' {Q : Mori.PrimeDivisor V} {P : Mori.PrimeDivisor T}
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
  obtain ⟨a, ha, hag⟩ := exists_isUnit_of_ord_eq_zero' P hg0 hgord
  have hz := ord_functionFieldMap_eq_zero_of_isUnit' h hQP ha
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
private theorem ord_functionFieldMap_eq_zero_of_horizontal' {Q : Mori.PrimeDivisor V}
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
  have := ord_functionFieldMap_eq_zero_of_isUnit' h (Q := Q) rfl ha
  rwa [hat] at this

/-- A uniformizer along `P`. -/
private theorem epsilon_ord_eq_one'' (P : Mori.PrimeDivisor T) :
    T.ord (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1)
      P.genericPoint = 1 := by
  have := P.isDiscreteValuationRing_localRing
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible P.localRing
  exact Classical.epsilon_spec (p := fun u : T.functionField => T.ord u P.genericPoint = 1)
    ⟨_, P.ord_algebraMap_of_irreducible hϖ⟩

/-- The pull-back of a formal sum at a prime divisor `Q` lying over `P`. -/
private theorem formalSumPullback_apply_of_eq'' (F : Mori.PrimeDivisor T → ℚ)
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

private theorem formalSumPullback_apply_of_horizontal' (F : Mori.PrimeDivisor T → ℚ)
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
private theorem coeff_intCast_eq' {X : Scheme.{u}} {m : ℕ} {C : Divisor X} {B : QDivisor X}
    (hC : Divisor.toQDivisor C = (m : ℤ) • B) (P : Mori.PrimeDivisor X) :
    (C.coeff P : ℚ) = m * B.coeff P := by
  have := congrArg (fun G : QDivisor X => G.coeff P) hC
  simpa [DivisorWithCoeffs.coeff_smul] using this

/-- **The coefficients of the pull-back `h^*D`** over the generic point of `T` or over a prime
divisor of `T` are those of the pull-back of formal sums. -/
private theorem coeff_pullback_eq' {D : QDivisor T} (hDq : D.IsQCartier)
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
  have hC'Q := coeff_intCast_eq' hC'q Q
  have ht : rationalFunctionsEquivFunctionField T ψ ≠ 0 :=
    (ψ.isUnit.map (rationalFunctionsEquivFunctionField T)).ne_zero
  rcases hQ with hQ | ⟨P, hQP⟩
  · rw [formalSumPullback_apply_of_horizontal' h _ Q hQ]
    have h0 := ord_functionFieldMap_eq_zero_of_horizontal' h hQ ht
    rw [← hcoef] at h0
    rw [h0] at hC'Q
    simp only [Int.cast_zero] at hC'Q
    exact (mul_eq_zero.mp hC'Q.symm).resolve_left hmq
  · have hCP := coeff_intCast_eq' hCq P
    have hψP : C.coeff P = P.ord ψ := hψ P ((P.genericPoint_mem_iff U).mp (hQP ▸ hU))
    have hordP := Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField'
      P ψ
    have hR := ord_functionFieldMap_eq_mul' h hQP ht (epsilon_ord_eq_one'' P)
    rw [formalSumPullback_apply_of_eq'' h _ Q P hQP, zsmul_eq_mul]
    rw [hcoef, hR, ← hordP, ← hψP] at hC'Q
    have : (m : ℚ) * D'.coeff Q = m * (D.coeff P * (V.ord (functionFieldMap h
        (Classical.epsilon fun u : T.functionField => T.ord u P.genericPoint = 1))
        Q.genericPoint : ℚ)) := by
      rw [← hC'Q]
      push_cast
      rw [hCP]; ring
    have := mul_left_cancel₀ hmq this
    rw [this]; ring

end Aux

/-- A dominant morphism of integral schemes maps the generic point of the source outside the
support of every `ℚ`-divisor. -/
private theorem map_componentGenericPoint_notMem_qSupp' {V W : Scheme.{u}} [IsIntegral V]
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
private theorem isPullback_nsmul_aux' {X X' : Scheme.{u}}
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

/-- The bijections `a ↦ φ'^i f'^*a` of a Fujino–Mori model. -/
private theorem bijOn_part {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {Δ : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ}
    {C' : Scheme.{u}} {sC : C' ⟶ Spec (.of k)} [IsIntegral C'] [IsLocallyNoetherian C']
    [IsNormal C'] {σ : C' ⟶ Y}
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {ν : X' ⟶ X} [IsDominant ν] [LocallyOfFiniteType (ν ≫ sX)] {f' : X' ⟶ C'} [IsDominant f']
    {Θ' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {G' : QDivisor X'}
    (hM : IsFujinoMoriModel sX sY f n Ω Δ b φ sC σ ν f' Θ' φ' G') (i : ℕ) :
    Set.BijOn
      (fun a : C'.functionField =>
        rationalFunctionsEquivFunctionField X' (φ' : RationalFunctions X') ^ i *
          functionFieldMap f' a)
      {a | a ≠ 0 ∧ ∀ P : Mori.PrimeDivisor C',
        0 ≤ (C'.ord a P.genericPoint : ℚ) + i * (verticalMinimum f' G').coeff P}
      (functionFieldMap ν '' {s | s ≠ 0 ∧ ∀ Q : Mori.PrimeDivisor X,
        0 ≤ (X.ord s Q.genericPoint : ℚ) +
          i * ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff Q}) := by
  classical
  obtain ⟨hcon, hpX, hpY, hΩ, hK, hQC, hb, hpC, hsm, hσs, hσp, hσb, hpX', hνpr, hνb, hf',
    hcomm, ⟨hD, hpull⟩, hφ', hG', ha, hbb, hc, hd⟩ := hM
  haveI : IsProper ν := hνpr
  have hXv : IsNormalVariety k sX := ⟨((Mori.isProjectiveVariety_iff k sX).1 hpX).1, inferInstance⟩
  have hX'v : IsNormalVariety k (ν ≫ sX) :=
    ⟨((Mori.isProjectiveVariety_iff k (ν ≫ sX)).1 hpX').1, inferInstance⟩
  have hbij : Function.Bijective (functionFieldMap ν) := hνb.functionFieldMap_bijective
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
  have hDq := MMP.Fourfold.isQCartier_of_isSmoothScheme hsm (verticalMinimum f' G')
  have hDs := fun Z => map_componentGenericPoint_notMem_qSupp' f' (verticalMinimum f' G') Z
  have hD' := QDivisor.isPullback_pullback hDq hDs
  set D' := (verticalMinimum f' G').pullback hDq hDs with hD'def
  have key := bijOn_pow_mul_functionFieldMap_verticalMinimum f' hf' ((b : ℚ) • K') ψ' hψ0 hc
    G' hG hDq hDs D' hD' i
  have hGhor : ∀ Q : Mori.PrimeDivisor X', f' Q.genericPoint = _root_.genericPoint C' →
      0 ≤ G'.coeff Q := fun Q hQ => (hbb Q hQ).1
  have hNeg : ∀ Q : Mori.PrimeDivisor X', ((G' - D')⁻).coeff Q = 0 := by
    intro Q
    have h1 : 0 ≤ G'.coeff Q - D'.coeff Q := by
      rw [coeff_pullback_eq' f' hDq hDs hD' Q (ha Q)]
      exact coeff_sub_formalSumPullback_verticalMinimum_nonneg f' G' hGhor Q (ha Q)
    have h2 : 0 ≤ (G' - D').coeff Q := by rwa [DivisorWithCoeffs.coeff_sub]
    have h3 : ((G' - D')⁻).coeff Q = max (-(G' - D').coeff Q) 0 := by
      rw [negPart_def]
      exact Finsupp.sup_apply (f := -(G' - D')) (g := 0) (i := Q)
    rw [h3]
    exact max_eq_right (by linarith)
  set N : ℕ := i * b with hN
  have hmQ : (N • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).IsQCartier := by
    obtain ⟨n₀, hn₀, D₀, hD₀, hc₀⟩ := hQC
    refine ⟨n₀, hn₀, (N : ℤ) • D₀, ?_, hc₀.zsmul _⟩
    rw [map_zsmul, hD₀, natCast_zsmul]
    exact smul_comm _ _ _
  have hmD : ∀ Z : irreducibleComponents X',
      ν (componentGenericPoint X' Z) ∉
        (N • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).supp := fun Z => by
    exact map_componentGenericPoint_notMem_qSupp' ν _ Z
  have hmL := isPullback_nsmul_aux' ν hD hpull N hmD
  have hiff : ∀ s : X.functionField, s ≠ 0 →
      ((∀ Q : Mori.PrimeDivisor X', 0 ≤ (X'.ord (functionFieldMap ν s) Q.genericPoint : ℚ) +
          i * ((b : ℚ) • K').coeff Q) ↔
        ∀ P : Mori.PrimeDivisor X, 0 ≤ (X.ord s P.genericPoint : ℚ) +
          i * ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff P) := by
    intro s hs
    have := ord_add_pullback_add_exceptional_nonneg_iff hXv ν hX'v hνb hmQ hmD hmL
      (E := 0) le_rfl (by rw [map_zero]) hs
    have e1 : ∀ Q : Mori.PrimeDivisor X', (N • K').coeff Q = i * ((b : ℚ) • K').coeff Q := by
      intro Q
      simp only [DivisorWithCoeffs.coeff_smul, nsmul_eq_mul, hN]
      push_cast; ring
    have e2 : ∀ P : Mori.PrimeDivisor X,
        (N • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff P =
          i * ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff P := by
      intro P
      simp only [DivisorWithCoeffs.coeff_smul, nsmul_eq_mul, hN]
      push_cast; ring
    simp only [DivisorWithCoeffs.coeff_zero, add_zero, e1, e2] at this
    exact this
  have hS : {s : X'.functionField | s ≠ 0 ∧ ∀ Q : Mori.PrimeDivisor X',
        0 ≤ (X'.ord s Q.genericPoint : ℚ) +
          i * (((b : ℚ) • K').coeff Q + ((G' - D')⁻).coeff Q)} =
      functionFieldMap ν '' {s | s ≠ 0 ∧ ∀ P : Mori.PrimeDivisor X,
        0 ≤ (X.ord s P.genericPoint : ℚ) +
          i * ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff P} := by
    ext s'
    obtain ⟨s, rfl⟩ := hbij.2 s'
    constructor
    · rintro ⟨hs0, hs⟩
      have hs0' : s ≠ 0 := by rintro rfl; exact hs0 (map_zero _)
      refine ⟨s, ⟨hs0', ?_⟩, rfl⟩
      rw [← hiff s hs0']
      intro Q
      have := hs Q
      rw [hNeg Q, add_zero] at this
      exact this
    · rintro ⟨s₁, ⟨hs1, hs1'⟩, h⟩
      have : s₁ = s := hbij.1 h
      subst this
      refine ⟨(map_ne_zero _).mpr hs1, fun Q => ?_⟩
      have := (hiff s₁ hs1).mpr hs1' Q
      rw [hNeg Q, add_zero]
      exact this
  rw [← hS]
  exact key

/-- A ring homomorphism `ι : R → S` and an element `u ∈ S` induce `p ↦ ∑ ι(p_m) u^m T^m`. -/
private theorem exists_twist {R S : Type*} [CommRing R] [CommRing S] (ι : R →+* S) (u : S) :
    ∃ Φ : Polynomial R →+* Polynomial S,
      ∀ (p : Polynomial R) (m : ℕ), (Φ p).coeff m = ι (p.coeff m) * u ^ m :=
  ⟨(Polynomial.compRingHom (Polynomial.C u * Polynomial.X)).comp (Polynomial.mapRingHom ι),
    fun p m => by
      show ((p.map ι).comp (Polynomial.C u * Polynomial.X)).coeff m = _
      rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map]⟩

/-- A ring homomorphism between polynomial rings which is injective, and carries a subalgebra onto
another, restricts to an isomorphism of these. -/
private theorem exists_ringEquiv_of_map {A₁ A₂ R S : Type*} [CommRing A₁] [CommRing A₂]
    [CommRing R] [CommRing S] [Algebra A₁ (Polynomial R)] [Algebra A₂ (Polynomial S)]
    (T₁ : Subalgebra A₁ (Polynomial R)) (T₂ : Subalgebra A₂ (Polynomial S))
    (Φ : Polynomial R →+* Polynomial S) (hinj : Function.Injective Φ)
    (h1 : ∀ p ∈ T₁, Φ p ∈ T₂) (h2 : ∀ q ∈ T₂, ∃ p ∈ T₁, Φ p = q) :
    ∃ e : T₁ ≃+* T₂, ∀ p : T₁, ((e p : T₂) : Polynomial S) = Φ p := by
  let g : T₁ →+* T₂ := (Φ.comp T₁.val.toRingHom).codRestrict T₂ (fun p => h1 p p.2)
  have hg : Function.Bijective g := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · apply Subtype.ext
      apply hinj
      exact congrArg Subtype.val hpq
    · obtain ⟨p, hp, hpq⟩ := h2 q q.2
      exact ⟨⟨p, hp⟩, Subtype.ext hpq⟩
  exact ⟨RingEquiv.ofBijective g hg, fun p => rfl⟩

/-- Membership of a rational function in the global sections of `𝒪_X(⌊N⌋)`, coefficientwise. -/
private theorem mem_roundDown_divisorialSubmodule_top_iff {X : Scheme.{u}} [IsIntegral X]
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

/-- The image of a global section of `𝒪_X` in `K(X)` is its germ at the generic point. -/
private theorem rationalFunctionsEquivFunctionField_algebraMap {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] (s : Γ(X, ⊤)) :
    rationalFunctionsEquivFunctionField X (rationalFunctionsPresheafTopEquiv X
      (algebraMap Γ(X, ⊤) ((rationalFunctionsPresheaf X).obj (op ⊤)) s)) =
      X.germToFunctionField ⊤ s := by
  apply (rationalFunctionsEquivFunctionField X).symm.injective
  rw [RingEquiv.symm_apply_apply]
  funext Z
  have := Helpers_lem_voc_sections_non_positive.germ_eq_rationalFunctionsEquivFunctionField_symm
    (X := X) ⊤ s (by simp) Z trivial
  exact this.symm

/-- The pull-backs of the constants `c ∈ k` along two compatible structure morphisms agree in the
function field. -/
private theorem functionFieldMap_scalar_eq {k : Type u} [Field k] {X' C' X : Scheme.{u}}
    [IsIntegral X'] [IsIntegral C'] [IsIntegral X] (sC : C' ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    (ν : X' ⟶ X) [IsDominant ν] (f' : X' ⟶ C') [IsDominant f'] (hcomm : f' ≫ sC = ν ≫ sX)
    (c : k) :
    functionFieldMap f' (C'.germToFunctionField ⊤ (scalarsToGlobalSections k sC c)) =
      functionFieldMap ν (X.germToFunctionField ⊤ (scalarsToGlobalSections k sX c)) := by
  haveI : Nonempty (f' ⁻¹ᵁ (⊤ : C'.Opens)) := ⟨⟨genericPoint X', by simp⟩⟩
  haveI : Nonempty (ν ⁻¹ᵁ (⊤ : X.Opens)) := ⟨⟨genericPoint X', by simp⟩⟩
  have h1 : functionFieldMap f' (C'.germToFunctionField ⊤ (scalarsToGlobalSections k sC c)) =
      X'.germToFunctionField ⊤ (f'.appTop (scalarsToGlobalSections k sC c)) :=
    functionFieldMap_germToFunctionField_app f' (V := ⊤) _
  have h2 : functionFieldMap ν (X.germToFunctionField ⊤ (scalarsToGlobalSections k sX c)) =
      X'.germToFunctionField ⊤ (ν.appTop (scalarsToGlobalSections k sX c)) :=
    functionFieldMap_germToFunctionField_app ν (V := ⊤) _
  rw [h1, h2]
  refine congrArg (ConcreteCategory.hom (X'.germToFunctionField ⊤)) ?_
  have hh : (f' ≫ sC).appTop = (ν ≫ sX).appTop := by rw [hcomm]
  simp only [Scheme.Hom.comp_appTop] at hh
  simp only [scalarsToGlobalSections, CommRingCat.hom_comp, RingHom.comp_apply]
  have := congrArg (fun g => g.hom ((Scheme.ΓSpecIso (.of k)).inv.hom c)) hh
  simpa using this

/-- The coefficient of `m • D` is `m` times that of `D`. -/
private theorem coeff_nsmul_eq {Z : Scheme.{u}} (m : ℕ) (D : QDivisor Z) (P : Mori.PrimeDivisor Z) :
    (m • D).coeff P = m * D.coeff P := by
  simp [DivisorWithCoeffs.coeff_smul]

set_option maxHeartbeats 1000000 in
/-- **The graded isomorphism of section rings** induced by the bijections `a ↦ ψ^i f'^*a`. -/
private theorem exists_ringEquiv_sectionRing {k : Type u} [Field k] {X' C' X : Scheme.{u}}
    [IsIntegral X'] [IsIntegral C'] [IsLocallyNoetherian C'] [IsNormal C']
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (sC : C' ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    (D'' : QDivisor C') (M : QDivisor X)
    (ν : X' ⟶ X) [IsDominant ν] (f' : X' ⟶ C') [IsDominant f'] (hcomm : f' ≫ sC = ν ≫ sX)
    (hbij : Function.Bijective (functionFieldMap ν)) (ψ' : X'.functionField) (hψ0 : ψ' ≠ 0)
    (hB : ∀ i : ℕ, Set.BijOn (fun a : C'.functionField => ψ' ^ i * functionFieldMap f' a)
      {a | a ≠ 0 ∧ ∀ P : Mori.PrimeDivisor C',
        0 ≤ (C'.ord a P.genericPoint : ℚ) + i * D''.coeff P}
      (functionFieldMap ν '' {s | s ≠ 0 ∧ ∀ Q : Mori.PrimeDivisor X,
        0 ≤ (X.ord s Q.genericPoint : ℚ) + i * M.coeff Q})) :
    ∃ e : D''.sectionRing ≃+* M.sectionRing,
      (∀ c : k, e (algebraMap _ _ (scalarsToGlobalSections k sC c)) =
        algebraMap _ _ (scalarsToGlobalSections k sX c)) ∧
      (∀ (p : D''.sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf C').obj (.op ⊤))).support ⊆ {m} ↔
          (e p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m})) ∧
      ∀ (p : D''.sectionRing) (m : ℕ),
        functionFieldMap ν (rationalFunctionsEquivFunctionField X
            (rationalFunctionsPresheafTopEquiv X
              ((e p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).coeff m))) =
          ψ' ^ m *
            functionFieldMap f' (rationalFunctionsEquivFunctionField C'
              (rationalFunctionsPresheafTopEquiv C'
                ((p : Polynomial ((rationalFunctionsPresheaf C').obj (.op ⊤))).coeff m))) := by
  classical
  obtain ⟨AC, hAC⟩ : ∃ AC : ((rationalFunctionsPresheaf C').obj (op ⊤)) ≃+* C'.functionField,
      ∀ x, AC x = rationalFunctionsEquivFunctionField C' (rationalFunctionsPresheafTopEquiv C' x) :=
    ⟨(rationalFunctionsPresheafTopEquiv C').trans (rationalFunctionsEquivFunctionField C'),
      fun _ => rfl⟩
  obtain ⟨AX, hAX⟩ : ∃ AX : ((rationalFunctionsPresheaf X).obj (op ⊤)) ≃+* X.functionField,
      ∀ x, AX x = rationalFunctionsEquivFunctionField X (rationalFunctionsPresheafTopEquiv X x) :=
    ⟨(rationalFunctionsPresheafTopEquiv X).trans (rationalFunctionsEquivFunctionField X),
      fun _ => rfl⟩
  obtain ⟨Nν, hNν⟩ : ∃ Nν : X.functionField ≃+* X'.functionField,
      ∀ y, Nν y = functionFieldMap ν y := ⟨RingEquiv.ofBijective _ hbij, fun _ => rfl⟩
  obtain ⟨ι, hι⟩ : ∃ ι : ((rationalFunctionsPresheaf C').obj (op ⊤)) →+*
      ((rationalFunctionsPresheaf X).obj (op ⊤)),
      ∀ x, ι x = AX.symm (Nν.symm (functionFieldMap f' (AC x))) :=
    ⟨AX.symm.toRingHom.comp (Nν.symm.toRingHom.comp
      ((functionFieldMap f').comp AC.toRingHom)), fun _ => rfl⟩
  set u : (rationalFunctionsPresheaf X).obj (op ⊤) := AX.symm (Nν.symm ψ') with hu
  obtain ⟨θ, hθ⟩ : ∃ θ : ((rationalFunctionsPresheaf X).obj (op ⊤)) →+* X'.functionField,
      ∀ x, θ x = functionFieldMap ν (AX x) :=
    ⟨(functionFieldMap ν).comp AX.toRingHom, fun _ => rfl⟩
  have hθι : ∀ x, θ (ι x) = functionFieldMap f' (AC x) := fun x => by
    rw [hθ, hι, RingEquiv.apply_symm_apply, ← hNν, RingEquiv.apply_symm_apply]
  have hθu : θ u = ψ' := by
    rw [hθ, hu, RingEquiv.apply_symm_apply, ← hNν, RingEquiv.apply_symm_apply]
  have hθinj : Function.Injective θ := fun x y hxy => by
    rw [hθ, hθ] at hxy
    exact AX.injective (hbij.1 hxy)
  obtain ⟨Φ, hΦ⟩ := exists_twist ι u
  have hθy : ∀ (m : ℕ) (x : (rationalFunctionsPresheaf C').obj (op ⊤)),
      θ (ι x * u ^ m) = ψ' ^ m * functionFieldMap f' (AC x) := fun m x => by
    rw [map_mul, map_pow, hθι, hθu]; ring
  have hθΦ : ∀ p m, θ ((Φ p).coeff m) = ψ' ^ m * functionFieldMap f' (AC (p.coeff m)) :=
    fun p m => by rw [hΦ, hθy]
  have hgi : ∀ m : ℕ, Function.Injective (fun a : C'.functionField =>
      ψ' ^ m * functionFieldMap f' a) := fun m a b h =>
    (functionFieldMap f').injective (mul_left_cancel₀ (pow_ne_zero m hψ0) h)
  have hK : ∀ (m : ℕ) (x : (rationalFunctionsPresheaf C').obj (op ⊤)),
      x ∈ (DivisorWithCoeffs.roundDown (m • D'')).divisorialSubmodule ⊤ ↔
        ι x * u ^ m ∈ (DivisorWithCoeffs.roundDown (m • M)).divisorialSubmodule ⊤ := by
    intro m x
    rw [mem_roundDown_divisorialSubmodule_top_iff, mem_roundDown_divisorialSubmodule_top_iff,
      ← hAC, ← hAX]
    have hAy : functionFieldMap ν (AX (ι x * u ^ m)) = ψ' ^ m * functionFieldMap f' (AC x) := by
      rw [← hθ, hθy]
    by_cases ha : AC x = 0
    · have h0 : AX (ι x * u ^ m) = 0 := by
        apply hbij.1
        rw [hAy, ha, map_zero, mul_zero, map_zero]
      simp [ha, h0]
    · have hy0 : AX (ι x * u ^ m) ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hAy
        exact mul_ne_zero (pow_ne_zero m hψ0) ((map_ne_zero _).mpr ha) hAy.symm
      simp only [ha, hy0, false_or]
      have hb := hB m
      constructor
      · intro h
        have hmem : AC x ∈ {a : C'.functionField | a ≠ 0 ∧ ∀ P : Mori.PrimeDivisor C',
            0 ≤ (C'.ord a P.genericPoint : ℚ) + m * D''.coeff P} :=
          ⟨ha, fun P => by have := h P; rwa [coeff_nsmul_eq] at this⟩
        obtain ⟨s, ⟨hs0, hs⟩, hseq⟩ := hb.mapsTo hmem
        have : s = AX (ι x * u ^ m) := hbij.1 (by rw [hseq, hAy])
        subst this
        intro P
        have := hs P
        rwa [← coeff_nsmul_eq] at this
      · intro h
        have hmem : functionFieldMap ν (AX (ι x * u ^ m)) ∈ functionFieldMap ν ''
            {s : X.functionField | s ≠ 0 ∧ ∀ Q : Mori.PrimeDivisor X,
              0 ≤ (X.ord s Q.genericPoint : ℚ) + m * M.coeff Q} :=
          ⟨AX (ι x * u ^ m), ⟨hy0, fun P => by have := h P; rwa [coeff_nsmul_eq] at this⟩, rfl⟩
        rw [hAy] at hmem
        obtain ⟨a', ⟨ha'0, ha'⟩, hga⟩ := hb.surjOn hmem
        have : a' = AC x := hgi m hga
        subst this
        intro P
        have := ha' P
        rwa [← coeff_nsmul_eq] at this
  have hS : ∀ (m : ℕ) (y : (rationalFunctionsPresheaf X).obj (op ⊤)),
      y ∈ (DivisorWithCoeffs.roundDown (m • M)).divisorialSubmodule ⊤ →
      ∃ x : (rationalFunctionsPresheaf C').obj (op ⊤), ι x * u ^ m = y ∧
        x ∈ (DivisorWithCoeffs.roundDown (m • D'')).divisorialSubmodule ⊤ := by
    intro m y hy
    by_cases hy0 : AX y = 0
    · have : y = 0 := AX.injective (by rw [hy0, map_zero])
      subst this
      exact ⟨0, by simp, Submodule.zero_mem _⟩
    · have hy' := (mem_roundDown_divisorialSubmodule_top_iff _ y).1 hy
      rw [← hAX] at hy'
      have hcond := hy'.resolve_left hy0
      have hmem : functionFieldMap ν (AX y) ∈ functionFieldMap ν ''
          {s : X.functionField | s ≠ 0 ∧ ∀ Q : Mori.PrimeDivisor X,
            0 ≤ (X.ord s Q.genericPoint : ℚ) + m * M.coeff Q} :=
        ⟨AX y, ⟨hy0, fun P => by have := hcond P; rwa [coeff_nsmul_eq] at this⟩, rfl⟩
      obtain ⟨a, ha, hga⟩ := (hB m).surjOn hmem
      have hxy : ι (AC.symm a) * u ^ m = y := by
        apply hθinj
        rw [hθy, RingEquiv.apply_symm_apply, hθ]
        exact hga
      exact ⟨AC.symm a, hxy, (hK m _).2 (by rw [hxy]; exact hy)⟩
  have hΦinj : Function.Injective Φ := by
    intro p q hpq
    ext m
    have := congrArg (fun r => θ (r.coeff m)) hpq
    simp only [hθΦ] at this
    exact AC.injective (hgi m this)
  have hcz : ∀ p j, (Φ p).coeff j ≠ 0 ↔ p.coeff j ≠ 0 := by
    intro p j
    constructor
    · intro h h0
      apply h
      apply hθinj
      rw [hθΦ, h0, map_zero, map_zero, mul_zero, map_zero]
    · intro h h0
      apply h
      have := congrArg θ h0
      rw [hθΦ, map_zero] at this
      rcases mul_eq_zero.mp this with h1 | h1
      · exact absurd h1 (pow_ne_zero j hψ0)
      · exact (map_eq_zero_iff AC AC.injective).1
          ((map_eq_zero_iff _ (functionFieldMap f').injective).1 h1)
  have hmem1 : ∀ p ∈ D''.sectionRing, Φ p ∈ M.sectionRing := by
    intro p hp m
    rw [hΦ]
    exact (hK m _).1 (hp m)
  have hmem2 : ∀ q ∈ M.sectionRing, ∃ p ∈ D''.sectionRing, Φ p = q := by
    intro q hq
    choose x hx1 hx2 using fun m => hS m (q.coeff m) (hq m)
    obtain ⟨p, hpc⟩ : ∃ p : Polynomial ((rationalFunctionsPresheaf C').obj (op ⊤)),
        ∀ m, p.coeff m = if m < q.natDegree + 1 then x m else 0 :=
      ⟨∑ m ∈ Finset.range (q.natDegree + 1), Polynomial.monomial m (x m), fun m => by
        simp [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]⟩
    refine ⟨p, ?_, ?_⟩
    · intro m
      rw [hpc]
      split_ifs
      · exact hx2 m
      · exact Submodule.zero_mem _
    · ext m
      rw [hΦ, hpc]
      split_ifs with h
      · exact hx1 m
      · rw [map_zero, zero_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  obtain ⟨e, he⟩ := exists_ringEquiv_of_map D''.sectionRing M.sectionRing Φ hΦinj hmem1 hmem2
  have hΦC : ∀ a, Φ (Polynomial.C a) = Polynomial.C (ι a) := by
    intro a
    ext m
    rw [hΦ, Polynomial.coeff_C, Polynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  refine ⟨e, ?_, ?_, ?_⟩
  · intro c
    apply Subtype.ext
    rw [he]
    simp only [Subalgebra.coe_algebraMap, Polynomial.algebraMap_apply]
    rw [hΦC]
    congr 1
    apply hθinj
    rw [hθι, hAC, hθ, hAX, rationalFunctionsEquivFunctionField_algebraMap,
      rationalFunctionsEquivFunctionField_algebraMap]
    exact functionFieldMap_scalar_eq sC sX ν f' hcomm c
  · intro p m
    rw [he]
    constructor
    · intro h j hj
      exact h (Polynomial.mem_support_iff.2 ((hcz p j).1 (Polynomial.mem_support_iff.1 hj)))
    · intro h j hj
      exact h (Polynomial.mem_support_iff.2 ((hcz p j).2 (Polynomial.mem_support_iff.1 hj)))
  · intro p m
    rw [he, ← hAX, ← hAC, ← hθ]
    exact hθΦ p m

/-- **The section rings of a Fujino–Mori model.** Let `(C', σ, X', ν, f')` be a Fujino–Mori
model of `(f, Ω, Δ, b, φ)`, with `Θ'`, `φ'` and `G'`, and `D'' = D_{G'}` the vertical minimum of
`G'` along `f'`. Then for every `i ≥ 0` the map `a ↦ φ'^i f'^*a` is a bijection from
`{a ∈ k(C')^× : div_{C'}(a) + iD'' ≥ 0}` onto the image under `ν^*` of
`{s ∈ k(X)^× : div_X(s) + ib(K_X + Δ) ≥ 0}`, and there is an isomorphism of graded `k`-algebras
`e : R(C', D'') ≅ R(X, b(K_X + Δ))` given in degree `m` by `ν^*((e p)_m) = φ'^m f'^*(p_m)`. -/
@[mmp "thm_cbf_canonical_bundle_formula_section_ring"]
public theorem IsFujinoMoriModel.bijOn_and_sectionRing_ringEquiv {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {Δ : QDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ}
    {C' : Scheme.{u}} {sC : C' ⟶ Spec (.of k)} [IsIntegral C'] [IsLocallyNoetherian C']
    [IsNormal C'] {σ : C' ⟶ Y}
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {ν : X' ⟶ X} [IsDominant ν] [LocallyOfFiniteType (ν ≫ sX)] {f' : X' ⟶ C'} [IsDominant f']
    {Θ' : QDivisor X'} {φ' : (RationalFunctions X')ˣ} {G' : QDivisor X'}
    (hM : IsFujinoMoriModel sX sY f n Ω Δ b φ sC σ ν f' Θ' φ' G') :
    -- the bijections `a ↦ φ'^i f'^*a`
    (∀ i : ℕ, Set.BijOn
      (fun a : C'.functionField =>
        rationalFunctionsEquivFunctionField X' (φ' : RationalFunctions X') ^ i *
          functionFieldMap f' a)
      {a | a ≠ 0 ∧ ∀ P : Mori.PrimeDivisor C',
        0 ≤ (C'.ord a P.genericPoint : ℚ) + i * (verticalMinimum f' G').coeff P}
      (functionFieldMap ν '' {s | s ≠ 0 ∧ ∀ Q : Mori.PrimeDivisor X,
        0 ≤ (X.ord s Q.genericPoint : ℚ) +
          i * ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff Q})) ∧
    -- the graded isomorphism `R(C', D'') ≅ R(X, b(K_X + Δ))` they form
    ∃ e : (verticalMinimum f' G').sectionRing ≃+*
        ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).sectionRing,
      (∀ c : k, e (algebraMap _ _ (scalarsToGlobalSections k sC c)) =
        algebraMap _ _ (scalarsToGlobalSections k sX c)) ∧
      (∀ (p : (verticalMinimum f' G').sectionRing) (m : ℕ),
        ((p : Polynomial ((rationalFunctionsPresheaf C').obj (.op ⊤))).support ⊆ {m} ↔
          (e p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m})) ∧
      ∀ (p : (verticalMinimum f' G').sectionRing) (m : ℕ),
        functionFieldMap ν (rationalFunctionsEquivFunctionField X
            (rationalFunctionsPresheafTopEquiv X
              ((e p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).coeff m))) =
          rationalFunctionsEquivFunctionField X' (φ' : RationalFunctions X') ^ m *
            functionFieldMap f' (rationalFunctionsEquivFunctionField C'
              (rationalFunctionsPresheafTopEquiv C'
                ((p : Polynomial ((rationalFunctionsPresheaf C').obj (.op ⊤))).coeff m))) := by
  have hB := bijOn_part hM
  refine ⟨hB, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hνb, hf', -⟩ := hM
  exact exists_ringEquiv_sectionRing sC sX (verticalMinimum f' G')
    ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) ν f' hf'.comp_eq
    hνb.functionFieldMap_bijective _
    (φ'.isUnit.map (rationalFunctionsEquivFunctionField X')).ne_zero hB

end MMP.Flips
