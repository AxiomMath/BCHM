module
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModelExists

/-!
# The moduli part is nef on a smooth model of the base

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective complex varieties, with
form `Ω` and data `(r, φ, D)`, such that `a_ℓ(F, X, B) > 0` for every divisor `F` of `ℂ(X)` with
nonempty centre on `X`. Then there are a smooth projective variety `W`, a projective birational
morphism `σ : W ⟶ Y` and an snc divisor `Σ_W` on `W` such that, for the fibration
`f_W : (X_W, B_W') → W` induced by `σ`, with discriminant `B_W` and moduli part `M_W` computed
with respect to any canonical divisor `K_W` of `W`:

* `M_W` is a nef `ℚ`-divisor;
* `Supp B_W ⊆ Σ_W`;
* every coefficient of `B_W` is `< 1`.

The model `W` is the base of a semistable root model of `f` for normalized data
`(b, φ', D')` with `D' = D - (1/r) div_Y(θ)`. For those data the moduli part `M'_W` is nef; for
the data `(r, φ, D)` the discriminant is the same, and `M_W - M'_W` is the sum of the principal
divisor `(1/r) div_W(σ^* θ)` and the difference of two canonical divisors, which is principal.
Principal divisors have degree zero on every curve, so `M_W` is nef as well.

## Main results

* `Flips.IsKltTrivialFibration.exists_isNef_moduliPart`: the moduli part of a globally klt
  klt-trivial fibration becomes nef on a smooth projective birational model of the base.

## Implementation notes

* The condition `a_ℓ(F, X, B) > 0` quantifies over every valuation `F` of `ℂ(X)` and every value
  `b` with `Flips.IsLogDiscrepancy` for `F`; that relation already contains the requirement that
  `F` be a divisor with nonempty centre on `X`.
* The fibration induced by `σ` is determined up to isomorphism, so the conclusion is stated for
  every `f_W : (X_W, B_W') → W`, with `ν_X : X_W ⟶ X` and data `(φ_W, D_W)`, satisfying
  `Flips.IsInducedFibration`. The structure morphism of `X_W` is `ν_X ≫ s_X`, its canonical divisor
  is `div_{X_W}(ν_X^* Ω)`, and the boundaries `B`, `B_W'` are `ℚ`-divisors, regarded as
  `ℝ`-divisors.
* The moduli part `Flips.moduliPart` is a function on the prime divisors of `W`; "`M_W` is nef" is
  the statement that it is the coefficient function of a nef `ℚ`-divisor `M`
  (`Mori.QDivisor.IsNef`). A canonical divisor of `W` is a divisor `K_W` with
  `Mori.Divisor.IsCanonicalDivisor` for some dimension `m`, which is then `dim W`.
* The discriminant is a function on prime divisors, so `Supp B_W ⊆ Σ_W` reads: every prime divisor
  with nonzero coefficient in `B_W` is a component of the reduced divisor `Σ_W`.
* That `σ` is a morphism of `ℂ`-varieties is the equation `σ ≫ s_Y = s_W`. The base field is `ℂ`,
  and all schemes live in `Scheme.{0}`, as in
  `Flips.IsKltTrivialFibration.exists_isSemistableRootModel`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Theorem 4.8
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

section Aux

variable {Y W : Scheme.{0}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
  [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]

omit [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [IsLocallyNoetherian W] [IsNormal W] in
/-- A dominant morphism of integral schemes maps the generic point of `W` outside the support of
every `ℚ`-divisor. -/
private theorem msnef_notMem_qsupp (σ : W ⟶ Y) [IsDominant σ] (D : QDivisor Y)
    (Z : irreducibleComponents W) : σ (componentGenericPoint W Z) ∉ D.supp := by
  intro hmem
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  exact map_componentGenericPoint_notMem_supp_of_isDominant σ (Finsupp.single E 1 : Divisor Y) Z
    (DivisorWithCoeffs.support_subset_supp
      (by rw [DivisorWithCoeffs.coeff_single_self]; exact one_ne_zero) hE)

omit [IsIntegral Y] in
/-- `B'` is the pull-back of `B` as soon as one positive multiple `N B` is a Cartier divisor whose
pull-back is `N B'`. -/
private theorem msnef_isPullback_of_exists [CompactSpace W] {g : W ⟶ Y} [IsDominant g]
    {B : QDivisor Y} (hB : ∀ C : irreducibleComponents W, g (componentGenericPoint W C) ∉ B.supp)
    {B' : QDivisor W} {N : ℕ} (hN : 0 < N) {E : Divisor Y}
    (hE : Divisor.toQDivisor E = (N : ℤ) • B) (hEc : E.IsCartier) {E' : Divisor W}
    (hE' : Divisor.toQDivisor E' = (N : ℤ) • B')
    (hp : E.IsPullback g (map_componentGenericPoint_notMem_supp_of_isDominant g E) E') :
    B.IsPullback g hB B' := by
  intro m hm D hD hDc
  have key : (N : ℤ) • D = (m : ℤ) • E := Divisor.toQDivisor_injective (by
    rw [map_zsmul, map_zsmul, hD, hE, smul_smul, smul_smul, mul_comm])
  have hDB := map_componentGenericPoint_notMem_supp_of_isDominant g D
  have hD' := Divisor.isPullback_pullback hDc hDB
  refine ⟨D.pullback hDc hDB, ?_, hD'⟩
  have h1 := hD'.zsmul hDc (N : ℤ) (map_componentGenericPoint_notMem_supp_of_isDominant g _)
  have h2 := (hp.zsmul hEc (m : ℤ) (map_componentGenericPoint_notMem_supp_of_isDominant g _)).of_eq
    key.symm (hB₂ := map_componentGenericPoint_notMem_supp_of_isDominant g _)
  have h3 : (N : ℤ) • D.pullback hDc hDB = (m : ℤ) • E' := h1.eq (hDc.zsmul _) h2
  have h4 := congrArg Divisor.toQDivisor h3
  rw [map_zsmul, map_zsmul, hE', smul_smul, mul_comm, ← smul_smul] at h4
  exact smul_right_injective _ (by exact_mod_cast hN.ne') h4

omit [IsIntegral Y] in
/-- **Linearity of the pull-back.** `g^*(A + cT) = g^*A + c g^*T` for `ℚ`-Cartier `A`, `T`. -/
private theorem msnef_isPullback_add_smul [CompactSpace W] {g : W ⟶ Y} [IsDominant g]
    {A T : QDivisor Y} (hA : A.IsQCartier) (hT : T.IsQCartier)
    {hAB : ∀ C : irreducibleComponents W, g (componentGenericPoint W C) ∉ A.supp}
    {hTB : ∀ C : irreducibleComponents W, g (componentGenericPoint W C) ∉ T.supp}
    {A' T' : QDivisor W} (h₁ : A.IsPullback g hAB A') (h₂ : T.IsPullback g hTB T') (c : ℚ)
    (hB : ∀ C : irreducibleComponents W, g (componentGenericPoint W C) ∉ (A + c • T).supp) :
    (A + c • T).IsPullback g hB (A' + c • T') := by
  obtain ⟨NA, hNA, DA, hDA, hDAc⟩ := hA.exists_pos
  obtain ⟨NT, hNT, DT, hDT, hDTc⟩ := hT.exists_pos
  obtain ⟨DA', hDA', hpA⟩ := h₁ NA hNA DA hDA hDAc
  obtain ⟨DT', hDT', hpT⟩ := h₂ NT hNT DT hDT hDTc
  set a : ℤ := c.num
  set b : ℕ := c.den
  have hb : 0 < b := c.den_pos
  have hc : c = a / b := (Rat.num_div_den c).symm
  have hcomb : ∀ (U : Scheme.{0}) (A₀ T₀ : QDivisor U)
      (DA₀ DT₀ : Divisor U), Divisor.toQDivisor DA₀ = (NA : ℤ) • A₀ →
      Divisor.toQDivisor DT₀ = (NT : ℤ) • T₀ →
      Divisor.toQDivisor (((NT * b : ℕ) : ℤ) • DA₀ + ((NA : ℤ) * a) • DT₀) =
        ((NA * NT * b : ℕ) : ℤ) • (A₀ + c • T₀) := by
    intro U A₀ T₀ DA₀ DT₀ h1 h2
    rw [map_add, map_zsmul, map_zsmul, h1, h2]
    ext P
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul,
      zsmul_eq_mul]
    rw [hc]
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    push_cast
    field_simp
  refine msnef_isPullback_of_exists hB (by positivity : 0 < NA * NT * b)
    (hcomb Y A T DA DT hDA hDT) ((hDAc.zsmul _).add (hDTc.zsmul _))
    (hcomb W A' T' DA' DT' hDA' hDT') ?_
  exact Divisor.IsPullback.add (hDAc.zsmul _) (hDTc.zsmul _) _
    (hpA.zsmul hDAc _ (map_componentGenericPoint_notMem_supp_of_isDominant g _))
    (hpT.zsmul hDTc _ (map_componentGenericPoint_notMem_supp_of_isDominant g _))

omit [IsIntegral W] in
/-- A rational multiple of a principal divisor plus a principal divisor is nef: it is
`ℚ`-Cartier and meets every curve in degree zero. -/
private theorem msnef_isNef_smul_principal_add [CompactSpace W] {sW : W ⟶ Spec (.of ℂ)}
    [QuasiCompact sW] {r : ℕ} (hr : 0 < r) (u ψ : (RationalFunctions W)ˣ) :
    ((r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor u) +
      Divisor.toQDivisor (principalDivisor ψ)).IsNef ℂ sW := by
  set N : QDivisor W := (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor u) +
      Divisor.toQDivisor (principalDivisor ψ) with hN
  set E : Divisor W := principalDivisor u + (r : ℤ) • principalDivisor ψ with hEdef
  have hEc : E.IsCartier :=
    (Divisor.isCartier_principalDivisor u).add ((Divisor.isCartier_principalDivisor ψ).zsmul _)
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hE : Divisor.toQDivisor E = (r : ℤ) • N := by
    rw [hEdef, hN, map_add, map_zsmul, smul_add]
    congr 1
    rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    simp [hr']
  have hNq : N.IsQCartier := ⟨r, by exact_mod_cast hr.ne', ⟨E, hE, hEc⟩⟩
  refine ⟨hNq, fun C i _ _ _ hC => ?_⟩
  rw [QDivisor.intersectionNumber_eq_of_smul ℂ sW i hC.le N hNq hr E hEc hE]
  have hlin : E.LinearlyEquivalent 0 := ⟨u * ψ ^ r, by
    refine Finsupp.ext fun P => ?_
    change (E - 0).coeff P = (principalDivisor (u * ψ ^ r)).coeff P
    rw [sub_zero, coeff_principalDivisor, PrimeDivisor.ord_mul, PrimeDivisor.ord_pow, hEdef,
      DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, coeff_principalDivisor,
      coeff_principalDivisor]
    simp⟩
  have := hEc.isInvertibleModule_divisorialSheaf
  have := (Divisor.isCartier_zero (X := W)).isInvertibleModule_divisorialSheaf
  have h1 : E.degreeOn ℂ sW i hC.le hEc =
      (0 : Divisor W).degreeOn ℂ sW i hC.le Divisor.isCartier_zero :=
    degreeOn_eq_of_iso ℂ sW i hC.le hlin.divisorialSheafIso
  rw [h1, Divisor.degreeOn_zero']
  simp

end Aux

/-- **The moduli part is nef on a smooth model of the base.** Let `f : (X, B) → Y` be a
klt-trivial fibration of normal projective complex varieties, with the form `Ω` and the data
`(r, φ, D)`, such that `a_ℓ(F, X, B) > 0` for every divisor `F` of `ℂ(X)` with nonempty centre
on `X`. Then there are a smooth projective variety `W`, a projective birational morphism
`σ : W ⟶ Y` of `ℂ`-varieties and an snc divisor `Σ_W` on `W` such that, for every fibration
`f_W : (X_W, B_W') → W`, with `ν_X : X_W ⟶ X`, induced by `σ`, with discriminant `B_W` computed
with `K_{X_W} = div(ν_X^* Ω)`: the moduli part `M_W` with respect to any canonical divisor `K_W`
of `W` is a nef `ℚ`-divisor, every prime divisor with nonzero coefficient in `B_W` is a component
of `Σ_W`, and every coefficient of `B_W` is `< 1`. -/
@[mmp "thm_msp_model_nef"]
public theorem IsKltTrivialFibration.exists_isNef_moduliPart
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    {r : ℕ} {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (h : IsKltTrivialFibration sX sY f n Ω B r φ D)
    (hX : Mori.IsProjectiveVariety ℂ sX) (hY : Mori.IsProjectiveVariety ℂ sY)
    (hlog : ∀ (F : Valuation X.functionField ℤᵐ⁰) (b : ℝ),
      IsLogDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) F b → 0 < b) :
    ∃ (W : Scheme.{0}) (sW : W ⟶ Spec (.of ℂ)) (_ : IsIntegral W) (_ : IsLocallyNoetherian W)
      (_ : IsNormal W) (_ : QuasiCompact sW) (σ : W ⟶ Y) (SW : Divisor W),
      Mori.IsProjectiveVariety ℂ sW ∧ IsSmoothScheme sW ∧ σ ≫ sY = sW ∧ IsProjective σ ∧
        IsBirationalMorphism σ ∧ IsSNCDivisor sW SW ∧
      ∀ (X' : Scheme.{0}) [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
        (νX : X' ⟶ X) [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] (f' : X' ⟶ W)
        (B' : QDivisor X') (φ' : (RationalFunctions X')ˣ) (D' : QDivisor W),
        IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ D νX f'
          (QDivisor.toRDivisor B') φ' D' →
        -- `M_W` is nef, for every canonical divisor `K_W` of `W`
        (∀ (m : ℕ) (KW : Divisor W), KW.IsCanonicalDivisor sW m →
          ∃ M : QDivisor W, (∀ P : Mori.PrimeDivisor W,
            moduliPart (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
              (QDivisor.toRDivisor B') D' KW P = (M.coeff P : ℝ)) ∧ M.IsNef ℂ sW) ∧
        -- `Supp B_W ⊆ Σ_W`
        (∀ P : Mori.PrimeDivisor W,
          discriminant (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
            (QDivisor.toRDivisor B') P ≠ 0 → P ∈ SW.support) ∧
        -- every coefficient of `B_W` is `< 1`
        ∀ P : Mori.PrimeDivisor W,
          discriminant (νX ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX νX Ω))
            (QDivisor.toRDivisor B') P < 1 := by
  obtain ⟨-, -, -, -, -, -, hr, hDq, -⟩ := id h
  have : QuasiCompact sY := hY.toIsVariety.toQuasiCompact
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  obtain ⟨θ, b, φ₁, -, -, W, sW, iW1, iW2, iW3, iW4, iW5, iW6, σ, SW, nW, ωW, hWp, hWs, hσ,
    hσp, hσb, hSW, hdim, hω0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, -, hall⟩ := h.exists_isSemistableRootModel hX hY hlog
  have : IsDominant σ := hσb.isDominant
  refine ⟨W, sW, iW1, iW2, iW3, iW6, σ, SW, hWp, hWs, hσ, hσp, hσb, hSW, ?_⟩
  intro X' _ _ _ _ νX _ _ f' B' φW DW hind
  have hθ := msnef_notMem_qsupp σ (Divisor.toQDivisor (principalDivisor θ))
  have hθ' : ∀ Z : irreducibleComponents W,
      σ (componentGenericPoint W Z) ∉ (principalDivisor θ).supp := fun Z hZ =>
    map_componentGenericPoint_notMem_supp_of_isDominant σ _ Z hZ
  set u := pullbackRationalFunction σ θ hθ' with hu
  have hθc := Divisor.isCartier_principalDivisor θ
  have hpθ : (Divisor.toQDivisor (principalDivisor θ)).IsPullback σ hθ
      (Divisor.toQDivisor (principalDivisor u)) :=
    QDivisor.isPullback_toQDivisor hθc hθ (Divisor.isPullback_principalDivisor θ hθ')
  have hind' : IsInducedFibration sX f σ n Ω (QDivisor.toRDivisor B) φ₁
      (D - (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor θ)) νX f'
      (QDivisor.toRDivisor B')
      (Units.map ((rationalFunctionsEquivFunctionField X').symm.toRingHom.comp
        ((functionFieldMap νX).comp (rationalFunctionsEquivFunctionField X).toRingHom)).toMonoidHom
          φ₁)
      (DW - (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor u)) := by
    unfold IsInducedFibration at hind ⊢
    obtain ⟨hZ, e, h1, h2, h3, -, _hD, hDp⟩ := hind
    refine ⟨hZ, e, h1, h2, h3, rfl, msnef_notMem_qsupp σ _, ?_⟩
    rw [sub_eq_add_neg D, ← neg_smul, sub_eq_add_neg DW, ← neg_smul]
    exact msnef_isPullback_add_smul hDq (QDivisor.isQCartier_toQDivisor hθc) hDp hpθ _ _
  obtain ⟨MW, -, hMW, -, -, hnef, hsupp, hlt⟩ := hall X' νX f' B' _ _ hind'
  refine ⟨?_, hsupp, hlt⟩
  intro m KW hK
  have hm : m = nW := by
    have h1 := hK.topologicalKrullDim_eq
    rw [hdim] at h1
    exact_mod_cast h1.symm
  subst hm
  have hWv : IsNormalVariety ℂ sW := ⟨hWp.toIsVariety, inferInstance⟩
  obtain ⟨ψ, hψ⟩ := MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hWv hK hω0
  rw [one_smul] at hψ
  refine ⟨MW + ((r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor u) +
      Divisor.toQDivisor (principalDivisor ψ)), fun P => ?_,
    hnef.add (msnef_isNef_smul_principal_add hr u ψ)⟩
  have h1 := hMW P
  have h2 := congrArg (fun G : Divisor W => G P) hψ
  simp only [Finsupp.sub_apply] at h2
  simp only [moduliPart, Pi.sub_apply] at h1 ⊢
  change ((DW P : ℚ) : ℝ) - ((KW P : ℤ) : ℝ) - _ = ((MW P + (_ + _) : ℚ) : ℝ)
  change (((DW - (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor u)) P : ℚ) : ℝ) -
    (((divisorOfForm ωW) P : ℤ) : ℝ) - _ = ((MW P : ℚ) : ℝ) at h1
  simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h1 ⊢
  change _ = (((MW P + ((r : ℚ)⁻¹ * ((principalDivisor u P : ℤ) : ℚ) +
    ((principalDivisor ψ P : ℤ) : ℚ)) : ℚ)) : ℝ)
  change (((DW P - (r : ℚ)⁻¹ * ((principalDivisor u P : ℤ) : ℚ) : ℚ)) : ℝ) - _ - _ = _ at h1
  rw [← h2]
  push_cast at h1 ⊢
  linarith

end MMP.Flips
