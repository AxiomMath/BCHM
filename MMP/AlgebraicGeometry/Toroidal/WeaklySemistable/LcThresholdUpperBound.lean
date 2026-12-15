module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimePullbackReduced
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOver

/-!
# Upper bound on log canonical thresholds over a prime divisor

Let `k` be a perfect field, let `(T, Σ_T)` be an snc pair over `k`, let `h : V → T` be weakly
semistable with respect to `Σ_T`, let `K_V` be a canonical divisor of `V`, `B_V` an `ℝ`-divisor on
`V` and `P` a prime divisor of `T`, and write `𝒬_P(h)` for the set of prime divisors `Q` of `V`
with `h(Q) = P`. For an open `U ⊆ T` write `P_U = P|_U`, and let `η_P` be the generic point of `P`.
Let `S_P(h, B_V)` be the set of real numbers `t` such that `(V, B_V|_{h⁻¹(U)} + t h^*P_U)` is
sub-lc over some open `U ∋ η_P`. Then `t + coeff_Q(B_V) ≤ 1` for every `t ∈ S_P(h, B_V)` and every
`Q ∈ 𝒬_P(h)`.

Given `t ∈ S_P(h, B_V)` and an open `U ∋ η_P` witnessing it, the pull-back
`h^*P = ∑_{Q ∈ 𝒬_P(h)} Q` is reduced, as the fibres of `h` are reduced, and the generic point of
each `Q ∈ 𝒬_P(h)` lies in `h⁻¹(U)`; the log discrepancy of `ord_Q` with respect to
`(h⁻¹(U), B_V|_{h⁻¹(U)} + t h^*P_U)` is `1 - coeff_Q(B_V) - t`, and it is nonnegative by
sub-log-canonicity.

## Main results

* `IsWeaklySemistableWithReducedFibres.add_coeff_le_one_of_mem_lcThresholdSet`:
  `t + coeff_Q(B_V) ≤ 1` for `t ∈ S_P(h, B_V)` and `Q ∈ 𝒬_P(h)`.

## Implementation notes

* The threshold set `S_P(h, B_V)` is written out with the data of `Flips.lcThresholdOver`: an open
  `U ∋ η_P` with `h⁻¹(U)` non-empty, the restriction `P|_U` Cartier, and a pull-back `P'` of `P|_U`
  along `h ∣_ U` with `(V, B_V|_{h⁻¹(U)} + t P')` sub-lc over `U`.
* Sub-log-canonicity is computed for `V` as a `k`-scheme through an arbitrary structure morphism
  `s_V`. It need not be `h ≫ s_T`, for `s_T : T ⟶ Spec k` the structure morphism of `T`, which is
  the one used by `IsWeaklySemistableWithReducedFibres`, because weak semistability enters only
  through the reducedness of `h^*P`, which does not involve the structure morphism of `V`.
* [Ambro2004] takes `K_V = div_V(Ω_V)` for a non-zero rational top form `Ω_V` and assumes
  `K_V + B_V` `ℝ`-Cartier. Here `K_V` is an arbitrary divisor: that it is a canonical divisor,
  hence the divisor of a non-zero rational top form, and that
  `K_V|_{h⁻¹(U)} + B_V|_{h⁻¹(U)} + t P'` is `ℝ`-Cartier are part of `Flips.IsSubLcOver`, and only
  this restriction to `h⁻¹(U)` is used.
* [Ambro2004] works over `ℂ`; here `k` is any perfect field, over which the log discrepancy of a
  prime divisor is a single number.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2, proof of Lemma ex(5)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP

open MMP.Mori MMP.Flips

section Aux

/-- The divisorial valuation of a prime divisor `E'` of an open subscheme `V ⊆ Y` is that of its
closure `E` in `Y`, through the identification `k(Y) ≅ k(V)`. -/
private theorem divisorialValuation_primeDivisorMap_aux {Y V : Scheme.{u}} [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsLocallyNoetherian V] [IsNormal Y] [IsNormal V]
    (j : V ⟶ Y) [IsOpenImmersion j] [IsDominant j] (E' : Mori.PrimeDivisor V) :
    Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap j E') =
      E'.divisorialValuation.comap (functionFieldMap j) := by
  ext g
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [Valuation.comap_apply, Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).2 hg),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap j E').symm]

/-- In a pair that is sub-lc over `U`, every coefficient of the boundary is `≤ 1`. -/
private theorem coeff_le_one_of_isSubLcOver {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    [Nonempty (f ⁻¹ᵁ U)] {n : ℕ} {K : Divisor X} {D : RDivisor (f ⁻¹ᵁ U)}
    (h : IsSubLcOver sX f U n K D) (Q' : Mori.PrimeDivisor (f ⁻¹ᵁ U)) :
    D.coeff Q' ≤ 1 := by
  haveI : IsDominant (f ⁻¹ᵁ U).ι :=
    Opens.isDominant_ι ((f ⁻¹ᵁ U).isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  haveI : IsNoetherian X := {}
  haveI : CompactSpace (f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  obtain ⟨hX, hK, hKD, hall⟩ := h
  have hXV : IsNormalVariety k ((f ⁻¹ᵁ U).ι ≫ sX) := hX.restrictOpen (f ⁻¹ᵁ U)
  have hKV : Divisor.IsCanonicalDivisor ((f ⁻¹ᵁ U).ι ≫ sX) n (K.restrictOpen (f ⁻¹ᵁ U)) :=
    hK.restrictOpen hX (f ⁻¹ᵁ U)
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hXV hKV
  have hKω : divisorOfForm ω = K.restrictOpen (f ⁻¹ᵁ U) := DivisorWithCoeffs.ext' fun Γ => by
    rw [coeff_divisorOfForm, hω]
  have hdisc := isDiscrepancy_divisorialValuation hXV ω hω0 (hKω ▸ hKV) (hKω ▸ hKD) Q'
  rw [hKω] at hdisc
  let Q : Mori.PrimeDivisor X := OpenWeilRestriction.primeDivisorMap (f ⁻¹ᵁ U).ι Q'
  let E : ProperDivisorOver k sX :=
    ⟨DivisorOver.ofPrimeDivisor k hX Q, (inferInstance : IsProper (𝟙 X))⟩
  have hE : E.f E.E.genericPoint ∈ f ⁻¹ᵁ U := by
    show (𝟙 X) (OpenWeilRestriction.primeDivisorMap (f ⁻¹ᵁ U).ι Q').genericPoint ∈ f ⁻¹ᵁ U
    rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
    exact Q'.genericPoint.2
  have hEv : E.valuation = Q.divisorialValuation := Valuation.ext fun φ => by
    change Q.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
    rw [functionFieldMap_id_apply]
  have hF : Q'.divisorialValuation.comap (functionFieldMap (f ⁻¹ᵁ U).ι) = E.valuation := by
    rw [hEv]
    exact (divisorialValuation_primeDivisorMap_aux (f ⁻¹ᵁ U).ι Q').symm
  have := hall E hE Q'.divisorialValuation hF (1 + -D.coeff Q') ⟨_, hdisc, rfl⟩
  linarith

/-- The generic point of a prime divisor lying over `P` maps to the generic point of `P`. -/
private theorem map_genericPoint_eq_of_mem_primesOver {V T : Scheme.{u}} {h : V ⟶ T}
    {P : Mori.PrimeDivisor T} {E : Mori.PrimeDivisor V} (hE : E ∈ PrimeDivisor.primesOver h P) :
    h E.genericPoint = P.genericPoint := by
  have hE' : h '' (E.support : Set V) = P.support := hE
  have h1 : h E.genericPoint ∈ (P.support : Set T) := by
    rw [← hE']
    exact ⟨E.genericPoint, MMP.Positivity.PrimeDivisor.genericPoint_mem_support' E, rfl⟩
  have h2 : P.genericPoint ∈ h '' (E.support : Set V) := by
    rw [hE']
    exact MMP.Positivity.PrimeDivisor.genericPoint_mem_support' P
  obtain ⟨w, hw, hwη⟩ := h2
  have hw' : E.genericPoint ⤳ w := by
    rw [specializes_iff_mem_closure,
      ← AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact hw
  have h3 : h E.genericPoint ⤳ P.genericPoint := hwη ▸ hw'.map h.continuous
  have h4 : P.genericPoint ⤳ h E.genericPoint := by
    rw [specializes_iff_mem_closure,
      ← AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact h1
  exact (h3.antisymm h4).eq

/-- The pull-back of `P|_U` along `h ∣_ U` has coefficient one along a prime divisor of `h⁻¹(U)`
lying over `P`. -/
private theorem coeff_pullback_eq_one {k : Type u} [Field k] {V T : Scheme.{u}}
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsLocallyNoetherian T] [IsNormal T] {SigmaT : Divisor T} {sT : T ⟶ Spec (.of k)}
    {h : V ⟶ T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h) (P : Mori.PrimeDivisor T)
    (U : T.Opens) (hηU : P.genericPoint ∈ U) [Nonempty (h ⁻¹ᵁ U)]
    (hP : ∀ Z : irreducibleComponents (h ⁻¹ᵁ U),
      (h ∣_ U) (componentGenericPoint (h ⁻¹ᵁ U) Z) ∉
        DivisorWithCoeffs.supp
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)))
    (P' : Divisor (h ⁻¹ᵁ U))
    (hpb : Divisor.IsPullback (h ∣_ U)
      (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)) hP P')
    {Q : Mori.PrimeDivisor V} (hQ : Q ∈ PrimeDivisor.primesOver h P)
    (Q' : Mori.PrimeDivisor (h ⁻¹ᵁ U))
    (hQ' : OpenWeilRestriction.primeDivisorMap (h ⁻¹ᵁ U).ι Q' = Q) :
    P'.coeff Q' = 1 := by
  classical
  obtain ⟨hBg, hΔ⟩ := hh.exists_isPullback_single_sum_primesOver P
  haveI hTi : IsIntegral T := hh.isSNCPair.isVariety.toIsIntegral
  haveI := hh.isSNCPair.isVariety
  haveI hTc : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace sT
  haveI : IsNoetherian T := {}
  haveI : IsDominant h := by
    haveI := hh.surjective
    infer_instance
  haveI hUne : Nonempty U := ⟨⟨P.genericPoint, hηU⟩⟩
  haveI : IsDominant U.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  haveI : IsDominant (h ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsNoetherian V := {}
  haveI : CompactSpace U :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : CompactSpace (h ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hCc : Divisor.IsCartier (Finsupp.single P 1 : Divisor T) :=
    MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hh.isSNCPair.isSmoothScheme P
  have hU1 := Helpers_lem_bqp_exceptional_contracted.isPullback_restrictOpen U hCc
  have hΔc := hΔ.isCartier hCc
  have hV1 := Helpers_lem_bqp_exceptional_contracted.isPullback_restrictOpen (h ⁻¹ᵁ U) hΔc
  haveI : IsDominant ((h ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι]; infer_instance
  haveI : IsDominant ((h ⁻¹ᵁ U).ι ≫ h) := inferInstance
  have hc1 := Divisor.IsPullback.comp hCc hU1 hpb
    (fun W => MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant
      ((h ∣_ U) ≫ U.ι) _ W)
  have hc2 := Divisor.IsPullback.comp hCc hΔ hV1
    (fun W => MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant
      ((h ⁻¹ᵁ U).ι ≫ h) _ W)
  have hc1' := Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom (morphismRestrict_ι h U)
    (hB' := fun W => MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant
      ((h ⁻¹ᵁ U).ι ≫ h) _ W) hc1
  have heq := Divisor.IsPullback.eq hCc hc1' hc2
  rw [heq, DivisorWithCoeffs.coeff_restrictOpen, hQ']
  show (∑ Q' ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q' (1 : ℤ)) Q = 1
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Set.Finite.mem_toFinset]
  exact if_pos hQ

end Aux

/-- **Elements of the threshold set are bounded by the coefficients over the divisor.** Let
`h : V ⟶ T` be weakly semistable with respect to `Σ_T`, `K` a divisor and `B` an `ℝ`-divisor on
`V`, and `P` a prime divisor of `T`. Let `t` lie in the threshold set `S_P(h, B)`: there are an
open `U ∋ η_P` with `h⁻¹(U)` non-empty and `P|_U` Cartier, and a pull-back `P'` of `P|_U` along
`h ∣_ U` such that `(V, B|_{h⁻¹(U)} + t P')` is sub-lc over `U`, computed with `K`. Then
`t + coeff_Q(B) ≤ 1` for every prime divisor `Q` of `V` with `h(Q) = P`. -/
@[mmp "lem_msp_lct_on_model_upper_bound"]
public theorem IsWeaklySemistableWithReducedFibres.add_coeff_le_one_of_mem_lcThresholdSet
    {k : Type u} [Field k] [PerfectField k] {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)}
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsLocallyNoetherian T] [IsNormal T] {SigmaT : Divisor T} {h : V ⟶ T}
    {sV : V ⟶ Spec (.of k)} [LocallyOfFiniteType sV]
    (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h) {n : ℕ} {K : Divisor V}
    {B : RDivisor V} {P : Mori.PrimeDivisor T} {t : ℝ}
    (ht : ∃ (U : T.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (h ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)))
      (hP : ∀ Z : irreducibleComponents (h ⁻¹ᵁ U),
        (h ∣_ U) (componentGenericPoint (h ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)))
      (P' : Divisor (h ⁻¹ᵁ U)),
        Divisor.IsPullback (h ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)) hP P' ∧
          IsSubLcOver sV h U n K (B.restrictOpen (h ⁻¹ᵁ U) + t • Divisor.toRDivisor P'))
    {Q : Mori.PrimeDivisor V} (hQ : Q ∈ PrimeDivisor.primesOver h P) :
    t + B.coeff Q ≤ 1 := by
  obtain ⟨U, hηU, hne, -, hP, P', hpb, hsub⟩ := ht
  obtain ⟨Q', hQ'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff (h ⁻¹ᵁ U).ι Q).2
    (by
      rw [Scheme.Opens.range_ι]
      show h Q.genericPoint ∈ U
      rw [map_genericPoint_eq_of_mem_primesOver hQ]
      exact hηU)
  have h1 := coeff_pullback_eq_one hh P U hηU hP P' hpb hQ Q' hQ'
  have hle := coeff_le_one_of_isSubLcOver h U hsub Q'
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
    DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor, smul_eq_mul, hQ', h1,
    Int.cast_one] at hle
  linarith

end MMP
