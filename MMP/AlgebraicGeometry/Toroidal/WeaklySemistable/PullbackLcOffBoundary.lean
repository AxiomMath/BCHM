module
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOver
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.SmoothOffDivisor
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimePullbackReduced
public import MMP.AlgebraicGeometry.Singularities.Snc.EtalePullback
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor
import all MMP.AlgebraicGeometry.Singularities.Snc.EtalePullback

/-!
# The pull-back of a divisor off the boundary is log canonical near its preimage

Let `h : V → T` be weakly semistable with respect to `Σ_T`, let `Ω ≠ 0` be a rational top form
on `V` with divisor `K_V = div(Ω)`, let `P` be a prime divisor of `T` and `U ⊆ T` an open subset
containing the generic point of `P`, disjoint from `Supp Σ_T`, on which `P ∩ U` is smooth. Put
`V_U = h⁻¹(U)` and `Δ_U = (h^*P)|_{V_U}`. Then `V_U` is smooth, `Δ_U` is a reduced snc divisor,
`K_V|_{V_U} + Δ_U` is Cartier and `(V, Δ_U)` is sub-lc over `U`.

Indeed `h` is smooth over `T ∖ Supp Σ_T`, so `V_U` is smooth; if `p` is a local equation of `P`,
then `h^*p` cuts out `h⁻¹(P ∩ U)`, which is smooth over the smooth `P ∩ U`. Hence `Δ_U` is the
sum of the pairwise disjoint smooth components of `h⁻¹(P ∩ U)`, and the log discrepancy formula
over an snc divisor with all coefficients `1` gives non-negative log discrepancies.

## Main results

* `IsWeaklySemistableWithReducedFibres.isSubLcOver_restrictOpen_of_isPullback`: `V_U` is smooth,
  `Δ_U` is an snc divisor, `K_V|_{V_U} + Δ_U` is Cartier and `(V, Δ_U)` is sub-lc over `U`.

## Implementation notes

* [Ambro2004] works over `ℂ`; the statement is given over any perfect field `k`, over which the
  log discrepancy formula for snc divisors holds and a nonzero rational top form has a canonical
  divisor.
* The prime divisor `P` is the divisor `Finsupp.single P 1`, and `h^*P` is any divisor `Δ` on `V`
  with `Mori.Divisor.IsPullback h (Finsupp.single P 1) hB Δ`; such a `Δ` exists and is unique, as
  `P` is Cartier on the smooth `T`.
* The smoothness of `P ∩ U` is the smoothness over `k` of the open subscheme over `U` of the
  reduced closed subscheme `P` of `T`.
* "`Δ_U` is reduced and its support is an snc divisor" is `Flips.IsSNCDivisor` of `Δ_U`, which
  includes the condition that every coefficient is `0` or `1`.
* The non-emptiness of `V_U`, which follows from the surjectivity of `h`, is an instance argument,
  as it is needed to form `Flips.IsSubLcOver`. The instances on `V` and `T` needed to form divisors
  of forms and pull-backs follow from the weak semistability of `h`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP

open MMP.Mori

namespace SmoothLcAux

/-- The restriction of a weakly semistable morphism over an open set off `Supp Σ_T` is smooth. -/
private theorem smooth_ι_comp {k : Type u} [Field k] {V T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {SigmaT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h) (U : T.Opens)
    (hU : U ≤ SigmaT.supp.compl) : Smooth ((h ⁻¹ᵁ U).ι ≫ h) := by
  haveI := hh.smooth_morphismRestrict
  have h1 : Smooth ((h ⁻¹ᵁ SigmaT.supp.compl).ι ≫ h) := by
    rw [← morphismRestrict_ι]; infer_instance
  have hle : h ⁻¹ᵁ U ≤ h ⁻¹ᵁ SigmaT.supp.compl := fun x hx => hU hx
  have : (h ⁻¹ᵁ U).ι ≫ h = V.homOfLE hle ≫ (h ⁻¹ᵁ SigmaT.supp.compl).ι ≫ h := by
    rw [← Category.assoc, Scheme.homOfLE_ι]
  rw [this]
  infer_instance

/-- At a point of `U` on a closed subscheme whose intersection with `U` is smooth over a field,
the quotient of the local ring by the stalk of the ideal sheaf is regular. -/
private theorem isRegularLocalRing_quotient_stalk_of_open {k : Type u} [Field k] {T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (J : T.IdealSheafData) (U : T.Opens)
    (hJ : IsSmoothScheme ((J.subschemeι ⁻¹ᵁ U).ι ≫ J.subschemeι ≫ sT)) {x : T}
    (hx : x ∈ J.support) (hxU : x ∈ U) :
    IsRegularLocalRing (T.presheaf.stalk x ⧸ IdealSheafData.stalk J x) := by
  obtain ⟨z, rfl⟩ : ∃ z, J.subschemeι z = x := by
    rwa [← SetLike.mem_coe, ← J.range_subschemeι] at hx
  have hzW : z ∈ J.subschemeι ⁻¹ᵁ U := hxU
  have : LocallyOfFinitePresentation ((J.subschemeι ⁻¹ᵁ U).ι ≫ J.subschemeι ≫ sT) :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType
      (f := (J.subschemeι ⁻¹ᵁ U).ι ≫ J.subschemeι ≫ sT)).mpr inferInstance
  have hsm : Smooth ((J.subschemeι ⁻¹ᵁ U).ι ≫ J.subschemeι ≫ sT) := (isSmoothScheme_iff _).1 hJ
  have h1 := isRegularLocalRing_stalk_of_smooth_over_field
    ((J.subschemeι ⁻¹ᵁ U).ι ≫ J.subschemeι ≫ sT) ⟨z, hzW⟩
  haveI : IsIso ((J.subschemeι ⁻¹ᵁ U).ι.stalkMap ⟨z, hzW⟩) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap _ _
  have h2 : IsRegularLocalRing (J.subscheme.presheaf.stalk z) :=
    IsRegularLocalRing.of_ringEquiv
      (asIso ((J.subschemeι ⁻¹ᵁ U).ι.stalkMap ⟨z, hzW⟩)).commRingCatIsoToRingEquiv.symm
  exact IsRegularLocalRing.of_ringEquiv (MMP.Flips.ResolutionInputs.stalkQuotientEquiv J z).symm

/-- **Local equations of a smooth prime divisor.** On a scheme `T` smooth over a field, if a prime
divisor `P` has smooth intersection with the open `U`, then at every point of `U` the stalk of its
ideal sheaf is generated by a member of a regular system of parameters (when the point lies on
`P`; otherwise there is nothing to say). -/
private theorem exists_coordinates_prime {k : Type u} [Field k] {T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} [Smooth sT] (P : Mori.PrimeDivisor T) (U : T.Opens)
    (hPsm : IsSmoothScheme ((P.idealSheaf.subschemeι ⁻¹ᵁ U).ι ≫ P.idealSheaf.subschemeι ≫ sT))
    (t : T) (ht : t ∈ U) :
    ∃ (n : ℕ) (z : Fin n → T.presheaf.stalk t)
      (c : {i : Unit // t ∈ ((fun _ : Unit => P.idealSheaf) i).support} → Fin n),
      IsRegularSystemOfParameters z ∧
        (∀ i, IdealSheafData.stalk ((fun _ : Unit => P.idealSheaf) i.1) t =
          Ideal.span {z (c i)}) ∧ Function.Injective c := by
  haveI : IsRegularLocalRing (T.presheaf.stalk t) :=
    isRegularLocalRing_stalk_of_smooth_over_field sT t
  by_cases htP : t ∈ P.idealSheaf.support
  · obtain ⟨q, -, hqI, hq1⟩ := MMP.Intersection.exists_stalk_idealSheaf_eq_of_mem_support P htP
    have hreg := isRegularLocalRing_quotient_stalk_of_open (sT := sT) P.idealSheaf U hPsm htP ht
    haveI : (IdealSheafData.stalk P.idealSheaf t).IsPrime := hqI ▸ q.isPrime
    have hIdim := MMP.Flips.ResolutionInputs.ringKrullDim_quotient_add_one_of_height_eq_one
      (IdealSheafData.stalk P.idealSheaf t) (by rw [hqI]; exact hq1)
    have hdI : ringKrullDim (T.presheaf.stalk t ⧸ IdealSheafData.stalk P.idealSheaf t) =
        ((IsLocalRing.maximalIdeal
          (T.presheaf.stalk t ⧸ IdealSheafData.stalk P.idealSheaf t)).spanFinrank :
          ℕ) := (IsRegularLocalRing.spanFinrank_maximalIdeal).symm
    have hR : ringKrullDim (T.presheaf.stalk t) = ((1 +
        (IsLocalRing.maximalIdeal
          (T.presheaf.stalk t ⧸ IdealSheafData.stalk P.idealSheaf t)).spanFinrank :
          ℕ) : WithBot ℕ∞) := by
      rw [← hIdim, hdI, Nat.cast_add, Nat.cast_one, add_comm]
    obtain ⟨x, y, hxy, -, hI⟩ := MMP.Flips.ResolutionInputs.exists_flag_isRegularSystemOfParameters
      (I := IdealSheafData.stalk P.idealSheaf t) (J := IdealSheafData.stalk P.idealSheaf t) le_rfl
      hreg hIdim hreg (r := 1) (le_refl 1) hR hdI
    refine ⟨_, Fin.append x y, fun _ => Fin.castAdd _ ⟨0, Nat.one_pos⟩, hxy, fun i => ?_,
      fun a b _ => Subtype.ext (Subsingleton.elim _ _)⟩
    rw [Fin.append_left]
    exact hI
  · obtain ⟨n, z, hz⟩ := exists_isRegularSystemOfParameters (T.presheaf.stalk t)
    exact ⟨n, z, fun i => absurd i.2 htP, hz, fun i => absurd i.2 htP, fun i => absurd i.2 htP⟩

/-- **Snc divisors pull back along smooth morphisms.** Let `g : Y ⟶ T` be a smooth morphism with
`T` smooth over a perfect field `k`, `P` a prime divisor of `T` whose intersection with an open
`U ⊇ g(Y)` is smooth. Then a divisor on `Y` all of whose components have generic point mapping
into `P` is snc over `k`. -/
private theorem isSNC_of_smooth_comap {k : Type u} [Field k] [PerfectField k] {Y T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} [Smooth sT] (g : Y ⟶ T) [Smooth g] (P : Mori.PrimeDivisor T)
    (U : T.Opens) (hgU : ∀ y : Y, g y ∈ U)
    (hPsm : IsSmoothScheme ((P.idealSheaf.subschemeι ⁻¹ᵁ U).ι ≫ P.idealSheaf.subschemeι ≫ sT))
    {R : Type*} [Zero R] (D : DivisorWithCoeffs R Y)
    (hD : ∀ E ∈ D.support, g E.genericPoint ∈ (P.support : Set T)) :
    D.IsSNC (g ≫ sT) := by
  classical
  haveI : LocallyOfFiniteType (g ≫ sT) := inferInstance
  haveI : LocallyOfFiniteType sT := inferInstance
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sT)
  have hPcl : IsClosed (P.support : Set T) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]; exact isClosed_closure
  have hS' : ∀ y, MMP.Resolution.IsSNCAt (g.base ⁻¹' (P.support : Set T)) y := by
    intro y
    obtain ⟨n, z, c, hz, hc, hinj⟩ := exists_coordinates_prime (sT := sT) P U hPsm (g y) (hgU y)
    obtain ⟨m, w, c', hw, hstalk, -⟩ := MMP.Resolution.exists_coordinates_comap_of_flat g y
      (Flat.stalkMap g y) (MMP.Resolution.isRegularLocalRing_closedFibre_of_smooth g y)
      (fun _ : Unit => P.idealSheaf) hz hc hinj
    obtain ⟨C, hC⟩ := MMP.Resolution.isSNCAt_iUnion_support
      (fun _ : Unit => P.idealSheaf.comap g) y hstalk
    refine ⟨m, w, C, hw, ?_⟩
    rw [← hC]
    have hpre : g.base ⁻¹' (P.support : Set T) =
        ⋃ _ : Unit, ((P.idealSheaf.comap g).support : Set Y) := by
      ext y'
      rw [Set.iUnion_const]
      exact (MMP.Resolution.mem_support_comap_iff g P.idealSheaf y').symm
    rw [hpre]
  refine DivisorWithCoeffs.isSNC_of_forall_isSNCAt (g ≫ sT) (hPcl.preimage g.continuous) hS' D
    fun E hE => ?_
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
  exact closure_minimal (Set.singleton_subset_iff.2 (hD E hE)) (hPcl.preimage g.continuous)

/-- A valuation of a field is determined by its comap along a surjective ring map. -/
private theorem valuation_eq_of_comap_eq {K L : Type*} [Field K] [Field L]
    (ψ : K →+* L) (hψ : Function.Surjective ψ) {F G : Valuation L ℤᵐ⁰}
    (h : F.comap ψ = G.comap ψ) : F = G := by
  ext y
  obtain ⟨x, rfl⟩ := hψ y
  exact congrArg (fun w : Valuation K ℤᵐ⁰ => w x) h

/-- The divisorial valuation of a prime divisor `E'` of an open subscheme `V ⊆ Y` is that of its
closure `E` in `Y`, through the identification `k(Y) ≅ k(V)`. -/
private theorem divisorialValuation_primeDivisorMap {Y V : Scheme.{u}} [IsIntegral Y]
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

/-- `E` and `E ∩ f⁻¹(U)` have the same valuation. -/
private theorem valuation_eq_comap {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] (D : Flips.ProperDivisorOver k sX) (U : X.Opens)
    [Nonempty U] [IsDominant U.ι] (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (D.f ∣_ U)) (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    D.valuation =
      (DivisorOver.valuation (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))).comap
        (functionFieldMap U.ι) := by
  have := D.isIntegral
  have := D.isNormal
  have := D.isLocallyNoetherian
  have := D.isDominant
  have := hY.1.toIsIntegral
  have := hY.2
  haveI : LocallyOfFiniteType ((D.f ∣_ U) ≫ U.ι ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (D.f ⁻¹ᵁ U).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((D.f ∣_ U) ≫ U.ι ≫ sX)
  have : IsDominant (D.f ∣_ U) := hf.isDominant
  haveI : Nonempty (D.f ⁻¹ᵁ U) := ⟨E'.genericPoint⟩
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap]
  rfl

/-- The coefficients of the pull-back `h^*P` are `0` or `1`, and a prime divisor with coefficient
`1` has generic point mapping into `P`. -/
private theorem coeff_of_isPullback {k : Type u} [Field k] {V T : Scheme.{u}}
    [IsLocallyNoetherian V] [IsNormal V] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {SigmaT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h) (P : Mori.PrimeDivisor T)
    {hB : ∀ Z : irreducibleComponents V,
      h (componentGenericPoint V Z) ∉ DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor T)}
    {Δ : Divisor V} (hΔ : Divisor.IsPullback h (Finsupp.single P 1) hB Δ)
    (Q : Mori.PrimeDivisor V) :
    Δ.coeff Q = 0 ∨ (Δ.coeff Q = 1 ∧ h Q.genericPoint ∈ (P.support : Set T)) := by
  classical
  obtain ⟨hB', hp⟩ := hh.exists_isPullback_single_sum_primesOver P
  have hcart : Divisor.IsCartier (Finsupp.single P 1 : Divisor T) :=
    MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hh.isSNCPair.isSmoothScheme P
  have hΔeq : Δ = ∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q 1 := hΔ.eq hcart hp
  have hcoeff : Δ.coeff Q = if Q ∈ PrimeDivisor.primesOver h P then 1 else 0 := by
    rw [hΔeq]
    show (∑ Q' ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q' (1 : ℤ)) Q = _
    rw [Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Set.Finite.mem_toFinset]
  by_cases hQ : Q ∈ PrimeDivisor.primesOver h P
  · right
    refine ⟨by rw [hcoeff, if_pos hQ], ?_⟩
    have hQ' : h '' (Q.support : Set V) = P.support := hQ
    rw [← hQ']
    refine ⟨Q.genericPoint, ?_, rfl⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact subset_closure rfl
  · left
    rw [hcoeff, if_neg hQ]

/-- **Smoothness, snc-ness and Cartier-ness over `U`.** Under the hypotheses of
`IsWeaklySemistableWithReducedFibres.isSubLcOver_restrictOpen_of_isPullback`, `h⁻¹(U)` is smooth,
`(h^*P)|_{h⁻¹(U)}` is an snc divisor, and `K + Δ` is Cartier there for every divisor `K`. -/
private theorem isSmooth_and_isSNCDivisor_and_isCartier {k : Type u} [Field k] [PerfectField k]
    {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {SigmaT : Divisor T} {h : V ⟶ T} [LocallyOfFiniteType (h ≫ sT)]
    (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h) (K : Divisor V)
    (P : Mori.PrimeDivisor T) (U : T.Opens)
    (hUSigma : U ≤ SigmaT.supp.compl)
    (hPsm : IsSmoothScheme
      ((P.idealSheaf.subschemeι ⁻¹ᵁ U).ι ≫ P.idealSheaf.subschemeι ≫ sT))
    [Nonempty (h ⁻¹ᵁ U)]
    {hB : ∀ Z : irreducibleComponents V,
      h (componentGenericPoint V Z) ∉ DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor T)}
    {Δ : Divisor V} (hΔ : Divisor.IsPullback h (Finsupp.single P 1) hB Δ) :
    IsSmoothScheme ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) ∧
      Flips.IsSNCDivisor ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) (Δ.restrictOpen (h ⁻¹ᵁ U)) ∧
      Divisor.IsCartier (K.restrictOpen (h ⁻¹ᵁ U) + Δ.restrictOpen (h ⁻¹ᵁ U)) := by
  classical
  haveI hlft : LocallyOfFiniteType sT := hh.isSNCPair.isVariety.toLocallyOfFiniteType
  haveI hsT : Smooth sT := (isSmoothScheme_iff sT).1 hh.isSNCPair.isSmoothScheme
  haveI hsmg : Smooth ((h ⁻¹ᵁ U).ι ≫ h) := SmoothLcAux.smooth_ι_comp hh U hUSigma
  haveI hsmV' : Smooth ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) := by rw [← Category.assoc]; infer_instance
  have hsmV : IsSmoothScheme ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) := (isSmoothScheme_iff _).2 hsmV'
  have hvarV : IsNormalVariety k ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) :=
    hh.isNormalVariety.restrictOpen (h ⁻¹ᵁ U)
  have hcoeff : ∀ E : Mori.PrimeDivisor (h ⁻¹ᵁ U).toScheme,
      (Δ.restrictOpen (h ⁻¹ᵁ U)).coeff E = 0 ∨ ((Δ.restrictOpen (h ⁻¹ᵁ U)).coeff E = 1 ∧
        ((h ⁻¹ᵁ U).ι ≫ h) E.genericPoint ∈ (P.support : Set T)) := by
    intro E
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    rcases SmoothLcAux.coeff_of_isPullback hh P hΔ
      (OpenWeilRestriction.primeDivisorMap (h ⁻¹ᵁ U).ι E) with h0 | ⟨h1, hmem⟩
    · exact Or.inl h0
    · have e : Mori.PrimeDivisor.genericPoint
          (OpenWeilRestriction.primeDivisorMap (h ⁻¹ᵁ U).ι E) = (h ⁻¹ᵁ U).ι E.genericPoint :=
        OpenWeilRestriction.genericPoint_primeDivisorMap _ E
      rw [e] at hmem
      exact Or.inr ⟨h1, hmem⟩
  have hΔsnc : DivisorWithCoeffs.IsSNC ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) (Δ.restrictOpen (h ⁻¹ᵁ U)) := by
    have := SmoothLcAux.isSNC_of_smooth_comap (sT := sT) ((h ⁻¹ᵁ U).ι ≫ h) P U (fun y => y.2)
      hPsm (Δ.restrictOpen (h ⁻¹ᵁ U)) (fun E hE => by
        rcases hcoeff E with h0 | ⟨-, hmem⟩
        · exact absurd h0 (Finsupp.mem_support_iff.1 hE)
        · exact hmem)
    rwa [Category.assoc] at this
  have hsnc : Flips.IsSNCDivisor ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) (Δ.restrictOpen (h ⁻¹ᵁ U)) :=
    ⟨fun E => (hcoeff E).elim Or.inl fun h1 => Or.inr h1.1, hΔsnc.1, fun p _ => hΔsnc.2 p⟩
  haveI : AlgebraicGeometry.IsVariety k ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) := hvarV.1
  haveI : IsSmoothVariety k ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) := ⟨⟩
  have hcartV : ∀ D : Divisor (h ⁻¹ᵁ U).toScheme, D.IsCartier :=
    (Divisor.cartier_weil_dictionary_of_isSmoothVariety k ((h ⁻¹ᵁ U).ι ≫ h ≫ sT)).1
  exact ⟨hsmV, hsnc, hcartV _⟩

/-- **Sub-log-canonicity over `U`.** If `h⁻¹(U)` is smooth, `Δ|_{h⁻¹(U)}` is an snc divisor and
`K_V|_{h⁻¹(U)} + Δ|_{h⁻¹(U)}` is Cartier, then `(V, Δ|_{h⁻¹(U)})` is sub-lc over `U`: the log
discrepancies are `l + ∑ nᵢ (1 - 1) = l ≥ 0` by the snc formula. -/
private theorem isSubLcOver_of_isSNCDivisor {k : Type u} [Field k] [PerfectField k]
    {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {SigmaT : Divisor T} {h : V ⟶ T} [LocallyOfFiniteType (h ≫ sT)]
    (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {n : ℕ} (hn : topologicalKrullDim V = n) {Ω : RationalPluriForms (h ≫ sT) n 1} (hΩ : Ω ≠ 0)
    (U : T.Opens) [Nonempty (h ⁻¹ᵁ U)] {Δ : Divisor V}
    (hsmV : IsSmoothScheme ((h ⁻¹ᵁ U).ι ≫ h ≫ sT))
    (hsnc : Flips.IsSNCDivisor ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) (Δ.restrictOpen (h ⁻¹ᵁ U)))
    (hcart : Divisor.IsCartier
      ((divisorOfForm Ω).restrictOpen (h ⁻¹ᵁ U) + Δ.restrictOpen (h ⁻¹ᵁ U))) :
    Flips.IsSubLcOver (h ≫ sT) h U n (divisorOfForm Ω)
      (Divisor.toRDivisor (Δ.restrictOpen (h ⁻¹ᵁ U))) := by
  classical
  have hvarV : IsNormalVariety k ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) :=
    hh.isNormalVariety.restrictOpen (h ⁻¹ᵁ U)
  have hKΩ : (divisorOfForm Ω).IsCanonicalDivisor (h ≫ sT) n := by
    obtain ⟨K₀, hK₀⟩ :=
      MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (h ≫ sT) hh.isNormalVariety hn
    exact hK₀.of_linearlyEquivalent (by
      simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hh.isNormalVariety hK₀ hΩ)
  haveI : IsDominant (h ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsNoetherian V := {}
  haveI : CompactSpace (h ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hcc : Flips.IsCartierCombination (Divisor.toRDivisor ((divisorOfForm Ω).restrictOpen
      (h ⁻¹ᵁ U)) + Divisor.toRDivisor (Δ.restrictOpen (h ⁻¹ᵁ U))) :=
    ⟨1, fun _ => 1, fun _ => (divisorOfForm Ω).restrictOpen (h ⁻¹ᵁ U) +
      Δ.restrictOpen (h ⁻¹ᵁ U), fun _ => hcart, by
        ext P
        simp [Divisor.coeff_toRDivisor, Flips.toRDivisor_eq_mapCoeffs]⟩
  unfold Flips.IsSubLcOver
  refine ⟨hh.isNormalVariety, hKΩ, hcc, ?_⟩
  intro E hE F hF b hb
  have hcen : E.f E.E.genericPoint ∈ (E.center : Set V) := by
    rw [Flips.ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint]
    exact subset_closure rfl
  have hU' : ((E.center : Set V) ∩ (h ⁻¹ᵁ U)).Nonempty := ⟨E.f E.E.genericPoint, hcen, hE⟩
  obtain ⟨hYE, hfE, hpE, E', hE'⟩ :=
    Flips.ProperDivisorOver.exists_restrictOpen E (h ⁻¹ᵁ U) hU'
  have hFval : F = (Flips.ProperDivisorOver.mk ⟨_, E.f ∣_ (h ⁻¹ᵁ U), hYE, hfE, E'⟩ hpE).valuation :=
    SmoothLcAux.valuation_eq_of_comap_eq (functionFieldMap (h ⁻¹ᵁ U).ι)
      (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective _).2
      (hF.trans (SmoothLcAux.valuation_eq_comap E (h ⁻¹ᵁ U) hYE hfE E' hE'))
  rw [hFval] at hb
  have hBS : ∀ P', (Divisor.toRDivisor (Δ.restrictOpen (h ⁻¹ᵁ U))).coeff P' ≠ 0 →
      P' ∈ (Δ.restrictOpen (h ⁻¹ᵁ U)).support := fun P' hP' => by
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP'
    rw [Divisor.coeff_toRDivisor]
    exact_mod_cast h0
  obtain ⟨l, nn, hbeq, -⟩ := Flips.exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor
    ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) hvarV.1 hsmV hsnc hBS _ hb
  rw [hbeq]
  refine add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun P' hP' => ?_)
  have h1 : (Divisor.toRDivisor (Δ.restrictOpen (h ⁻¹ᵁ U))).coeff P' = 1 := by
    rw [Divisor.coeff_toRDivisor]
    rcases hsnc.1 P' with h0 | h1
    · exact absurd h0 (Finsupp.mem_support_iff.1 hP')
    · exact_mod_cast h1
  rw [h1]
  simp

end SmoothLcAux

/-- **The pull-back of a divisor off the boundary is log canonical near its preimage.** Let
`h : V ⟶ T` be weakly semistable with respect to `Σ_T`, `Ω ≠ 0` a rational top form on the
`n`-dimensional `V`, `P` a prime divisor of `T` and `U ⊆ T` an open subset containing the generic
point of `P`, disjoint from `Supp Σ_T`, with `P ∩ U` smooth. If `Δ = h^*P`, then `V_U = h⁻¹(U)` is
smooth, `Δ|_{V_U}` is a (reduced) snc divisor, `div(Ω)|_{V_U} + Δ|_{V_U}` is Cartier, and
`(V, Δ|_{V_U})` is sub-lc over `U` with respect to `K_V = div(Ω)`. -/
@[mmp "lem_msp_lct_on_model_smooth_lc"]
public theorem IsWeaklySemistableWithReducedFibres.isSubLcOver_restrictOpen_of_isPullback
    {k : Type u} [Field k] [PerfectField k] {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {SigmaT : Divisor T} {h : V ⟶ T} [LocallyOfFiniteType (h ≫ sT)]
    (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {n : ℕ} (hn : topologicalKrullDim V = n) {Ω : RationalPluriForms (h ≫ sT) n 1} (hΩ : Ω ≠ 0)
    (P : Mori.PrimeDivisor T) (U : T.Opens) (hPU : P.genericPoint ∈ U)
    (hUSigma : U ≤ SigmaT.supp.compl)
    (hPsm : IsSmoothScheme
      ((P.idealSheaf.subschemeι ⁻¹ᵁ U).ι ≫ P.idealSheaf.subschemeι ≫ sT))
    [Nonempty (h ⁻¹ᵁ U)]
    {hB : ∀ Z : irreducibleComponents V,
      h (componentGenericPoint V Z) ∉ DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor T)}
    {Δ : Divisor V} (hΔ : Divisor.IsPullback h (Finsupp.single P 1) hB Δ) :
    IsSmoothScheme ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) ∧
      Flips.IsSNCDivisor ((h ⁻¹ᵁ U).ι ≫ h ≫ sT) (Δ.restrictOpen (h ⁻¹ᵁ U)) ∧
      Divisor.IsCartier ((divisorOfForm Ω).restrictOpen (h ⁻¹ᵁ U) + Δ.restrictOpen (h ⁻¹ᵁ U)) ∧
      Flips.IsSubLcOver (h ≫ sT) h U n (divisorOfForm Ω)
        (Divisor.toRDivisor (Δ.restrictOpen (h ⁻¹ᵁ U))) := by
  obtain ⟨hsmV, hsnc, hcart⟩ := SmoothLcAux.isSmooth_and_isSNCDivisor_and_isCartier hh
    (divisorOfForm Ω) P U hUSigma hPsm hΔ
  exact ⟨hsmV, hsnc, hcart, SmoothLcAux.isSubLcOver_of_isSNCDivisor hh hn hΩ U hsmV hsnc hcart⟩

end MMP

end
