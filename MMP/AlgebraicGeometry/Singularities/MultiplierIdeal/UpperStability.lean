module
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.WellDefined
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.IndependentOfResolution
public import MMP.AlgebraicGeometry.Divisor.SmoothRDivisors
public import MMP.AlgebraicGeometry.Singularities.LogResolution.SmallerSupport
public import MMP.AlgebraicGeometry.Divisor.PullbackOrder

/-!
# Multiplier ideals do not change under small upward perturbation

Let `X` be a non-singular variety over a field `k` of characteristic zero, `D` an effective
`ℝ`-divisor on `X` and `S = (Supp D)_red` the reduced divisor on its support. There is `δ > 0`
such that `𝒥(X, D') = 𝒥(X, D)` for every `ℝ`-divisor `D'` with `D ≤ D' ≤ D + δ S`.

On a log resolution `μ` of `D` the coefficients `b_j` of `μ^*D` and `s_j > 0` of `μ^*S` along the
finitely many prime divisors `E_j` of `Supp μ^*D` give a `δ > 0` with `δ s_j < ⌊b_j⌋ + 1 - b_j`
for all `j`; then `μ` is a log resolution of `D'` and `⌊μ^*D'⌋ = ⌊μ^*D⌋`.

## Main results

* `exists_pos_isMultiplierIdeal_iff_of_le_of_le`: the upper stability of multiplier ideals.

## Implementation notes

* `𝒥(X, D)` is any `J` with `IsMultiplierIdeal sX D J`; it is unique
  (`existsUnique_isMultiplierIdeal`), so `𝒥(X, D') = 𝒥(X, D)` is stated as
  `IsMultiplierIdeal sX D' J ↔ IsMultiplierIdeal sX D J` for every `J`.
* The inequalities `D ≤ D' ≤ D + δ S` and effectivity of `D` are read on the Weil `ℝ`-divisors
  `wD`, `wD'` of `D`, `D'` (`IsWeilRDivisorOf`), coefficientwise; on the non-singular `X` Weil
  and Cartier `ℝ`-divisors agree. The reduced divisor `S = (Supp D)_red` is
  `reducedDivisorOf wD.support`, the sum of the prime divisors along which `D` has nonzero
  coefficient.
* The proof bounds the coefficients of `μ^*D'` between those of `μ^*D` and `(1 + ε)` times
  those of `μ^*D`, where `ε` is small enough that this does not change any round-down; since
  `D ≤ D' ≤ D + δ S ≤ (1 + ε) D` for `δ = ε a`, with `a` below the smallest nonzero coefficient
  of `D`, this follows from the preservation of effectivity under pull-back, and it avoids
  pulling back `S`.

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry II*][lazarsfeld2004], §9.2
-/

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace MMP.Intersection

open MMP.Mori (Divisor RDivisor)

/-! ### Orders of pull-backs -/

section PullOrd

variable {X X' : Scheme.{u}}
  [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
  [IsNormal X'] (μ : X' ⟶ X) [IsDominant μ] (P : MMP.Mori.PrimeDivisor X')

/-- The order along `P` of a pull-back of a local equation at the centre `μ(η_P)`. -/
private noncomputable def pullOrdFun' (A : X.CartierDivisor) : ℤ :=
  X'.ord (functionFieldMap μ (totalQuotientStalkToFunctionField (μ P.genericPoint)
    (exists_isLocalEquationAt A (μ P.genericPoint)).choose)) P.genericPoint

private theorem functionFieldMap_ne_zero_of_isLocalEquationAt' {A : X.CartierDivisor}
    {g : X.totalQuotientSheaf.presheaf.stalk (μ P.genericPoint)}
    (hg : IsLocalEquationAt A (μ P.genericPoint) g) :
    functionFieldMap μ (totalQuotientStalkToFunctionField _ g) ≠ 0 :=
  (map_ne_zero _).2 (totalQuotientStalkToFunctionField_ne_zero_of_isLocalEquationAt hg)

private theorem pullOrdFun_eq' {A : X.CartierDivisor}
    {g : X.totalQuotientSheaf.presheaf.stalk (μ P.genericPoint)}
    (hg : IsLocalEquationAt A (μ P.genericPoint) g) :
    pullOrdFun' μ P A =
      X'.ord (functionFieldMap μ (totalQuotientStalkToFunctionField _ g)) P.genericPoint := by
  have h₀ := (exists_isLocalEquationAt A (μ P.genericPoint)).choose_spec
  obtain ⟨w, hw⟩ := h₀.exists_eq_mul_units hg
  rw [hw, map_mul, totalQuotientStalkToFunctionField_stalkToTotalQuotient, map_mul,
    Scheme.ord_mul (functionFieldMap_ne_zero_of_isLocalEquationAt' μ P h₀)
      (Mori.functionFieldMap_algebraMap_ne_zero μ w.ne_zero),
    Mori.PrimeDivisor.ord_functionFieldMap_algebraMap_unit, add_zero]
  rfl

/-- `A ↦ ord_P(μ^* A)`, an additive map on Cartier divisors of `X`. -/
private noncomputable def pullOrd' : X.CartierDivisor →+ ℤ :=
  AddMonoidHom.mk' (pullOrdFun' μ P) fun A B => by
    have hA := (exists_isLocalEquationAt A (μ P.genericPoint)).choose_spec
    have hB := (exists_isLocalEquationAt B (μ P.genericPoint)).choose_spec
    rw [pullOrdFun_eq' μ P (hA.add hB), map_mul, map_mul,
      Scheme.ord_mul (functionFieldMap_ne_zero_of_isLocalEquationAt' μ P hA)
        (functionFieldMap_ne_zero_of_isLocalEquationAt' μ P hB)]
    rfl

private theorem pullOrd_nonneg' {A : X.CartierDivisor} (hA : IsEffective A) :
    0 ≤ pullOrd' μ P A := by
  obtain ⟨U, hxU, s, hs, hsA⟩ := hA (μ P.genericPoint)
  have hf : IsLocalEquationAt A (μ P.genericPoint)
      (stalkToTotalQuotient _ (X.presheaf.germ U (μ P.genericPoint) hxU s)) :=
    ⟨U, hxU, hs.unit, hsA, germ_toTotalQuotient hxU s⟩
  have hne := totalQuotientStalkToFunctionField_ne_zero_of_isLocalEquationAt hf
  rw [totalQuotientStalkToFunctionField_stalkToTotalQuotient] at hne
  change 0 ≤ pullOrdFun' μ P A
  rw [pullOrdFun_eq' μ P hf, totalQuotientStalkToFunctionField_stalkToTotalQuotient]
  exact Mori.PrimeDivisor.ord_functionFieldMap_algebraMap_nonneg μ P fun h =>
    hne (by rw [h, map_zero])

/-- The order along a prime divisor `P` is the order at `η_P` of a local equation there. -/
private theorem ord_eq_of_isOrderAlong' {G : X'.CartierDivisor} {N : ℤ}
    (hGP : IsOrderAlong G (primeDivisorSubvariety P) N)
    {f : X'.totalQuotientSheaf.presheaf.stalk P.genericPoint}
    (hf : IsLocalEquationAt G P.genericPoint f) :
    X'.ord (totalQuotientStalkToFunctionField P.genericPoint f) P.genericPoint = N := by
  rw [← cartierMultiplicity_eq_ord_of_isLocalEquationAt hf]
  unfold IsOrderAlong at hGP
  dsimp only [primeDivisorSubvariety_genericPoint] at hGP
  obtain ⟨a, b, ha, hb, ⟨g, hg, hgab⟩, la, lb, hla, hlb, hN⟩ := hGP
  rw [cartierMultiplicity_eq_ord_of_isLocalEquationAt hg, hN]
  have hcoh : Order.coheight (MMP.Mori.PrimeDivisor.genericPoint P) = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap (X'.presheaf.stalk _) X'.functionField b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have key : totalQuotientStalkToFunctionField _ g *
      algebraMap (X'.presheaf.stalk _) X'.functionField b =
      algebraMap (X'.presheaf.stalk _) X'.functionField a := by
    have := congrArg (totalQuotientStalkToFunctionField _) hgab.2
    rw [map_mul, totalQuotientStalkToFunctionField_stalkToTotalQuotient,
      totalQuotientStalkToFunctionField_stalkToTotalQuotient] at this
    exact (mul_comm _ _).trans this
  have hTg := totalQuotientStalkToFunctionField_ne_zero_of_isLocalEquationAt hg
  have hord := X'.ord_mul (x := MMP.Mori.PrimeDivisor.genericPoint P) hTg hbK
  rw [key, ord_algebraMap_stalk _ hcoh a ha0, ord_algebraMap_stalk _ hcoh b hb0] at hord
  erw [hla, hlb, ENat.toNat_coe, ENat.toNat_coe] at hord
  omega

/-- `ord_P(A') = ord_P(μ^* A)` for a pull-back `A'` of `A`. -/
private theorem primeDivisorOrder_eq_pullOrd' {A : X.CartierDivisor} {A' : X'.CartierDivisor}
    (h : MMP.Intersection.IsPullback μ A A') : primeDivisorOrder P A' = pullOrd' μ P A := by
  obtain ⟨a, b, ⟨g, hg, hab⟩, -, hb', g', hg', hab'⟩ := h.2 P.genericPoint
  have hbK : algebraMap (X'.presheaf.stalk _) X'.functionField (μ.stalkMap _ b) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb'
  have e1 := congrArg (fun t => functionFieldMap μ (totalQuotientStalkToFunctionField _ t)) hab.2
  have e2 := congrArg (totalQuotientStalkToFunctionField P.genericPoint) hab'.2
  simp only [map_mul, totalQuotientStalkToFunctionField_stalkToTotalQuotient,
    MMP.Mori.functionFieldMap_algebraMap_stalk] at e1 e2
  have key : totalQuotientStalkToFunctionField P.genericPoint g' =
      functionFieldMap μ (totalQuotientStalkToFunctionField _ g) :=
    mul_left_cancel₀ hbK (e2.trans e1.symm)
  rw [← ord_eq_of_isOrderAlong' P (isOrderAlong_primeDivisorOrder A' P) hg', key]
  exact (pullOrdFun_eq' μ P hg).symm

/-- The extension `Div_ℝ(X) → ℝ` of `pullOrd' μ P`, `A ⊗ c ↦ c · ord_P(μ^* A)`. -/
private noncomputable def pullOrdR' : RCartierDivisor X →ₗ[ℤ] ℝ :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun (A : X.CartierDivisor) (r : ℝ) =>
      (pullOrd' μ P A : ℝ) * r)
    (fun D₁ D₂ r => by rw [map_add, Int.cast_add, add_mul])
    (fun n D r => by rw [map_zsmul, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring)
    (fun D r₁ r₂ => mul_add _ _ _)
    (fun n D r => by rw [zsmul_eq_mul, zsmul_eq_mul]; ring))

private theorem pullOrdR_sum' {m : ℕ} (c : Fin m → ℝ) (A : Fin m → X.CartierDivisor) :
    pullOrdR' μ P (∑ i, A i ⊗ₜ c i) = ∑ i, (pullOrd' μ P (A i) : ℝ) * c i := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => TensorProduct.lift.tmul _ _

/-- The coefficient of a Weil divisor of a pull-back `μ^*D` along `P` is `ord_P(μ^*D)`. -/
private theorem coeff_eq_pullOrdR' {D : RCartierDivisor X} {F : RDivisor X'}
    (hF : IsWeilPullback μ D F) : F.coeff P = pullOrdR' μ P D := by
  obtain ⟨m, c, A, D', ⟨hrep, -, A', hrep', hA'⟩, hD'⟩ := hF
  rw [hD'.coeff_eq_primeDivisorOrderR P, hrep', primeDivisorOrderR_sum, hrep, pullOrdR_sum']
  simp only [primeDivisorOrder_eq_pullOrd' μ P (hA' _)]

/-- **Pull-backs of effective `ℝ`-divisors are effective.** -/
private theorem pullOrdR_nonneg' {D : RCartierDivisor X}
    (hDeff : CartierDivisorWithCoeffs.IsEffective D) : 0 ≤ pullOrdR' μ P D := by
  obtain ⟨m', d, B, hrepB, hB⟩ := hDeff
  rw [hrepB, pullOrdR_sum']
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (Int.cast_nonneg (pullOrd_nonneg' μ P (hB i).2)) (hB i).1

end PullOrd

/-! ### Effectivity from the Weil divisor -/

/-- On a non-singular variety an `ℝ`-divisor whose Weil divisor is effective is effective. -/
private theorem isEffective_of_isWeilRDivisorOf' {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] {sX : X ⟶ Spec (.of k)}
    (hX : MMP.Mori.IsVariety k sX) (hsm : MMP.Mori.IsSmoothScheme sX)
    {D : RCartierDivisor X} {wD : RDivisor X} (hw : IsWeilRDivisorOf D wD)
    (hD : WeilRDivisor.IsEffective wD) : CartierDivisorWithCoeffs.IsEffective D := by
  letI : X.Over (Spec (.of k)) := ⟨sX⟩
  haveI : MMP.Mori.IsVariety k (X ↘ Spec (.of k)) := hX
  haveI : AlgebraicGeometry.IsVariety k sX := hX
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := {}
  obtain ⟨n, hn⟩ : ∃ n : ℕ, topologicalKrullDim X = (n : WithBot ℕ∞) := by
    have hne := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX
    have hbot : topologicalKrullDim X ≠ ⊥ := by
      rw [topologicalKrullDim, ne_eq, Order.krullDim_eq_bot_iff, not_isEmpty_iff]
      exact ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
    rw [← hm] at hne
    have hm' : m ≠ ⊤ := fun h => hne (by rw [h]; rfl)
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hm'
    exact ⟨n, hm.symm⟩
  have hpd : IsPureDimensional X n := by
    intro Z hZ
    rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hZ
    subst hZ
    rw [(Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hn]
  have hsm' : MMP.Mori.IsSmoothScheme (X ↘ Spec (.of k)) := hsm
  refine (CartierDivisorWithCoeffs.isEffective_iff_of_isSmoothScheme (k := k) hpd hsm' D).2 ?_
  intro V
  have hcoh : Order.coheight V.1.genericPoint = 1 :=
    (subvarietyDim_add_one_eq_iff k hpd V.1).1 V.2
  let P := AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hcoh
  have hPV : primeDivisorSubvariety P = V.1 := Scheme.Subvariety.ext_genericPoint
    (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hcoh)
  have h := hD P
  rw [hw.coeff_eq_primeDivisorOrderR P] at h
  obtain ⟨m, c, A, -, hrep, -, -⟩ := hw
  rw [hrep, primeDivisorOrderR_sum] at h
  rw [hrep, CartierDivisorWithCoeffs.weilDivisorTensorEquiv_cycleMap_sum]
  have e : ∀ i, cycleMap hpd (A i) V = primeDivisorOrder P (A i) := fun i => by
    rw [cycleMap_apply, orderAlong_eq_iff]
    have := isOrderAlong_primeDivisorOrder (A i) P
    rwa [hPV] at this
  simpa only [e] using h

/-! ### Existence of Weil divisors and of pull-backs -/

private theorem exists_isWeilRDivisorOf_aux' {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [TopologicalSpace.NoetherianSpace X] (D : RCartierDivisor X) :
    ∃ w, IsWeilRDivisorOf D w := by
  obtain ⟨m, c, A, hA⟩ := CartierDivisorWithCoeffs.exists_isRepresentation D
  choose wA hwA using fun i => exists_isWeilDivisorOfCartier (A i)
  exact ⟨_, m, c, A, wA, hA, hwA, rfl⟩

private theorem pullbackCondition_of_isDominant_aux' {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact notMem_cartierSupport_of_isArtinianRing A (genericPoint X) (hdense (Set.mem_univ _))

private theorem exists_isWeilPullback_aux' {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    [TopologicalSpace.NoetherianSpace X']
    (μ : X' ⟶ X) [IsDominant μ] (D : RCartierDivisor X) : ∃ F, IsWeilPullback μ D F := by
  obtain ⟨m, c, A, hA⟩ := CartierDivisorWithCoeffs.exists_isRepresentation D
  choose A' hA' using fun i => exists_isPullback (pullbackCondition_of_isDominant_aux' μ (A i))
  obtain ⟨F, hF⟩ := exists_isWeilRDivisorOf_aux' (∑ i, A' i ⊗ₜ c i)
  exact ⟨F, m, c, A, _, ⟨hA, fun i => pullbackCondition_of_isDominant_aux' μ (A i), A', rfl, hA'⟩,
    hF⟩

/-- Coefficientwise bounds for `wD ≤ wD' ≤ wD + (ε a) S`, where `S = (Supp wD)_red` and `a` is
below every nonzero coefficient of `wD`: `wD' ≤ (1 + ε) wD` and `Supp wD' ⊆ Supp wD`. -/
public theorem coeff_le_add_mul_and_supp_le_of_le_add_smul {X : Scheme.{u}}
    {wD wD' : RDivisor X} {ε a : ℝ} (hε : 0 ≤ ε)
    (haw : ∀ P ∈ wD.support, a * |(1 : ℝ)| < wD.coeff P) (h1 : wD ≤ wD')
    (h2 : wD' ≤ wD + (ε * a) • MMP.Mori.Divisor.toRDivisor (reducedDivisorOf wD.support)) :
    (∀ P, wD'.coeff P ≤ wD.coeff P + ε * wD.coeff P) ∧ wD'.supp ≤ wD.supp := by
  classical
  have c1 : ∀ P, wD.coeff P ≤ wD'.coeff P := fun P => Finsupp.le_def.mp h1 P
  have c2 : ∀ P, wD'.coeff P ≤ wD.coeff P + ε * a * (if P ∈ wD.support then 1 else 0) := by
    intro P
    have h2' : wD'.coeff P ≤
        (wD + (ε * a) • MMP.Mori.Divisor.toRDivisor (reducedDivisorOf wD.support)).coeff P :=
      Finsupp.le_def.mp h2 P
    have e : (wD + (ε * a) • MMP.Mori.Divisor.toRDivisor
        (reducedDivisorOf wD.support)).coeff P =
        wD.coeff P + ε * a * (if P ∈ wD.support then 1 else 0) := by
      rw [MMP.Mori.DivisorWithCoeffs.coeff_add, MMP.Mori.DivisorWithCoeffs.coeff_smul,
        MMP.Mori.Divisor.coeff_toRDivisor, coeff_reducedDivisorOf]
      split_ifs <;> simp
    rwa [e] at h2'
  have c3 : ∀ P, wD'.coeff P ≤ wD.coeff P + ε * wD.coeff P := by
    intro P
    by_cases hP : P ∈ wD.support
    · have h5 := c2 P
      have h6 := haw P hP
      rw [if_pos hP] at h5
      rw [abs_one, mul_one] at h6
      have := mul_le_mul_of_nonneg_left h6.le hε
      linarith
    · have h0 : wD.coeff P = 0 := by
        simpa [MMP.Mori.DivisorWithCoeffs.coeff_apply] using hP
      have := c2 P
      rw [if_neg hP] at this
      rw [h0]
      linarith
  have c4 : ∀ P, wD.coeff P = 0 → wD'.coeff P = 0 := fun P h0 => by
    have h5 := c1 P
    have h6 := c3 P
    rw [h0] at h5 h6
    linarith
  refine ⟨c3, fun x hx => ?_⟩
  obtain ⟨P, hP, hxP⟩ := MMP.Mori.DivisorWithCoeffs.mem_supp_iff.mp hx
  exact MMP.Mori.DivisorWithCoeffs.mem_supp_iff.mpr ⟨P, fun h => hP (c4 P h), hxP⟩

/-- If the coefficients of `F'` lie between those of an effective `F` and `(1 + ε) F`, with `ε`
small enough that no coefficient of `F` reaches the next integer, then `⌊F'⌋ = ⌊F⌋`. -/
public theorem roundDown_eq_of_le_of_le_add_mul {X : Scheme.{u}} {F F' : RDivisor X} {ε : ℝ}
    (hε : 0 < ε) (hεF : ∀ P ∈ F.support, ε * |F.coeff P| < 1 - Int.fract (F.coeff P))
    (b0 : ∀ P, 0 ≤ F.coeff P) (b1 : ∀ P, F.coeff P ≤ F'.coeff P)
    (b2 : ∀ P, F'.coeff P ≤ F.coeff P + ε * F.coeff P) :
    WeilRDivisor.roundDown F' = WeilRDivisor.roundDown F := by
  refine MMP.Mori.DivisorWithCoeffs.ext' fun P => ?_
  rw [WeilRDivisor.coeff_roundDown, WeilRDivisor.coeff_roundDown]
  refine Int.floor_eq_of_le_of_le_add_mul (b1 P) (b2 P) (b0 P) fun hb => ?_
  have hP : P ∈ F.support := by
    simpa [MMP.Mori.DivisorWithCoeffs.coeff_apply] using hb
  have := hεF P hP
  have h5 : ε * F.coeff P ≤ ε * |F.coeff P| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
  linarith

private theorem pullOrdR_mono' {k : Type u} [Field k] {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] {sX : X ⟶ Spec (.of k)} (hX : MMP.Mori.IsVariety k sX)
    (hsm : MMP.Mori.IsSmoothScheme sX) (μ : X' ⟶ X) [IsDominant μ]
    (P : MMP.Mori.PrimeDivisor X') {D₁ D₂ : RCartierDivisor X}
    (h : ∀ Q, primeDivisorOrderR Q D₁ ≤ primeDivisorOrderR Q D₂) :
    pullOrdR' μ P D₁ ≤ pullOrdR' μ P D₂ := by
  obtain ⟨w, hw⟩ := exists_isWeilRDivisorOf_aux' (D₂ - D₁)
  have := pullOrdR_nonneg' μ P (isEffective_of_isWeilRDivisorOf' hX hsm hw fun Q => by
    rw [hw.coeff_eq_primeDivisorOrderR Q, map_sub]
    linarith [h Q])
  rw [map_sub] at this
  linarith

/-- The coefficients of the pull-backs `F`, `F'` of `D ≤ D' ≤ (1 + ε) D` satisfy
`0 ≤ F ≤ F' ≤ (1 + ε) F`. -/
private theorem pullback_coeff_bounds' {k : Type u} [Field k] {X X' : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNoetherian X] [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] {sX : X ⟶ Spec (.of k)} (hX : MMP.Mori.IsVariety k sX)
    (hsm : MMP.Mori.IsSmoothScheme sX) (μ : X' ⟶ X) [IsDominant μ] {D D' : RCartierDivisor X}
    {wD wD' : RDivisor X} {F F' : RDivisor X'} (hw : IsWeilRDivisorOf D wD)
    (hD : WeilRDivisor.IsEffective wD) (hw' : IsWeilRDivisorOf D' wD') {ε : ℝ}
    (c1 : ∀ P, wD.coeff P ≤ wD'.coeff P) (c3 : ∀ P, wD'.coeff P ≤ wD.coeff P + ε * wD.coeff P)
    (hF : IsWeilPullback μ D F) (hF' : IsWeilPullback μ D' F') :
    (∀ P, 0 ≤ F.coeff P) ∧ (∀ P, F.coeff P ≤ F'.coeff P) ∧
      ∀ P, F'.coeff P ≤ F.coeff P + ε * F.coeff P := by
  obtain ⟨m, c, A, -, hrep, -, -⟩ := id hw
  set Dε : RCartierDivisor X := ∑ i, A i ⊗ₜ (ε * c i) with hDε
  have hε1 : ∀ P, primeDivisorOrderR P Dε = ε * wD.coeff P := by
    intro P
    rw [hw.coeff_eq_primeDivisorOrderR P, hrep, hDε, primeDivisorOrderR_sum,
      primeDivisorOrderR_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hFc : ∀ P, F.coeff P = pullOrdR' μ P D := fun P => coeff_eq_pullOrdR' μ P hF
  have hF'c : ∀ P, F'.coeff P = pullOrdR' μ P D' := fun P => coeff_eq_pullOrdR' μ P hF'
  have hDεc : ∀ P, pullOrdR' μ P Dε = ε * F.coeff P := by
    intro P
    rw [hFc, hrep, hDε, pullOrdR_sum', pullOrdR_sum', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun P => ?_, fun P => ?_, fun P => ?_⟩
  · rw [hFc]
    exact pullOrdR_nonneg' μ P (isEffective_of_isWeilRDivisorOf' hX hsm hw hD)
  · rw [hFc, hF'c]
    exact pullOrdR_mono' hX hsm μ P fun Q => by
      rw [← hw.coeff_eq_primeDivisorOrderR Q, ← hw'.coeff_eq_primeDivisorOrderR Q]
      exact c1 Q
  · have := pullOrdR_mono' hX hsm μ P (D₁ := D') (D₂ := D + Dε) fun Q => by
      rw [map_add, hε1, ← hw'.coeff_eq_primeDivisorOrderR Q, ← hw.coeff_eq_primeDivisorOrderR Q]
      linarith [c3 Q]
    rw [map_add, hDεc, ← hFc, ← hF'c] at this
    exact this

/-- **Upper stability of multiplier ideals** (Lazarsfeld §9.2): for an effective `ℝ`-divisor `D`
on a non-singular variety `X` over a field of characteristic zero, with Weil `ℝ`-divisor `wD`
and `S = (Supp D)_red`, there is `δ > 0` such that every `ℝ`-divisor `D'` with
`D ≤ D' ≤ D + δ S` has the same multiplier ideal as `D`. -/
@[mmp "lem_ami_multiplier_ideal_upper_stability"]
public theorem exists_pos_isMultiplierIdeal_iff_of_le_of_le {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec (.of k)) [MMP.Mori.IsVariety k sX]
    (hXs : MMP.Mori.IsSmoothScheme sX) {D : RCartierDivisor X} {wD : RDivisor X}
    (hw : IsWeilRDivisorOf D wD) (hD : WeilRDivisor.IsEffective wD) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (D' : RCartierDivisor X) (wD' : RDivisor X), IsWeilRDivisorOf D' wD' →
      wD ≤ wD' → wD' ≤ wD + δ • MMP.Mori.Divisor.toRDivisor (reducedDivisorOf wD.support) →
        ∀ J : X.Opens → Set X.functionField,
          IsMultiplierIdeal sX D' J ↔ IsMultiplierIdeal sX D J := by
  classical
  have hX : MMP.Mori.IsVariety k sX := inferInstance
  haveI : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := {}
  obtain ⟨J₀, ⟨X₁, μ, hJ₀⟩, huniq⟩ := existsUnique_isMultiplierIdeal sX hXs D
  have hJ₀' := hJ₀
  obtain ⟨hlog, hI, hLN, hNm, hdom, K, wK, F, hK, hwK, hF, hJeq⟩ := hJ₀
  haveI : MMP.Mori.IsVariety k (μ ≫ sX) := hlog.2.2.1
  haveI : LocallyOfFiniteType (μ ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : CompactSpace X₁ := QuasiCompact.compactSpace_of_compactSpace (μ ≫ sX)
  haveI : IsNoetherian X₁ := {}
  obtain ⟨a, ha, haw⟩ := Finset.exists_pos_mul_abs_lt wD.support (fun _ => (1 : ℝ))
    wD.coeff (fun P hP => lt_of_le_of_ne (hD P)
      (Ne.symm (by simpa [MMP.Mori.DivisorWithCoeffs.coeff_apply] using hP)))
  obtain ⟨ε, hε, hεF⟩ := Finset.exists_pos_mul_abs_lt F.support F.coeff
    (fun P => 1 - Int.fract (F.coeff P)) (fun P _ => sub_pos.mpr (Int.fract_lt_one _))
  refine ⟨ε * a, mul_pos hε ha, ?_⟩
  intro D' wD' hw' h1 h2 J
  obtain ⟨c3, hsupp⟩ := coeff_le_add_mul_and_supp_le_of_le_add_smul hε.le haw h1 h2
  have hlog' : IsLogResolution sX D' μ := IsLogResolution.of_supp_le hlog hw hw' hsupp
  obtain ⟨F', hF'⟩ := exists_isWeilPullback_aux' μ D'
  obtain ⟨b0, b1, b2⟩ := pullback_coeff_bounds' hX hXs μ hw hD hw' (Finsupp.le_def.mp h1)
    c3 hF hF'
  have hround := roundDown_eq_of_le_of_le_add_mul hε hεF b0 b1 b2
  have hJ'' : IsMultiplierIdealOn sX D' μ J₀ :=
    ⟨hlog', hI, hLN, hNm, hdom, K, wK, F', hK, hwK, hF', by rw [hJeq, hround]⟩
  constructor
  · rintro ⟨X₂, μ₂, h₂⟩
    have := IsMultiplierIdealOn.unique hX hXs h₂ hJ''
    subst this
    exact ⟨X₁, μ, hJ₀'⟩
  · intro hJ
    have := huniq J hJ
    subst this
    exact ⟨X₁, μ, hJ''⟩

end MMP.Intersection
