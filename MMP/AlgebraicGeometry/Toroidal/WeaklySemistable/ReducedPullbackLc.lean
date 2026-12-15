module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.WithReducedFibres
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOver
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Divisor.Canonical.PluricanonicalForms
public import MMP.AlgebraicGeometry.Toroidal.Embedding.LogCanonical
public import MMP.AlgebraicGeometry.Divisor.Canonical.DivisorOfFormIsCanonical
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimePullbackReduced
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimesOverComponents
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LogDiscrepancyLocal
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.RingTheory.Valuation.Comap

/-!
# The reduced pull-back of a boundary component is log canonical near its preimage

Let `h : V → T` be weakly semistable with respect to `Σ_T`, over `ℂ`, let `Ω_V ≠ 0` be a rational
top form on `V` and `K_V = div_V(Ω_V)`. Let `P` be a prime divisor of `T` contained in
`Supp Σ_T`, and `U ⊆ T` an open subset containing the generic point `η_P` such that
`U ∩ Supp Σ_T ⊆ P`. Put `V_U = h⁻¹(U)` and `Δ_U = (h^*P)|_{V_U}`; the pull-back exists since `T`
is smooth, so `P` is Cartier. Then `K_V|_{V_U} + Δ_U` is `ℝ`-Cartier and `(V, Δ_U)` is sub-lc
over `U`.

Over `V_U` the divisor `Δ_U` is the boundary `D_V = h^*Σ_T` of the toroidal embedding
`h⁻¹(T ∖ Supp Σ_T) ⊆ V`, restricted to `V_U`, as the components of `Σ_T` other than `P` do not
meet `U`; and `(V, D_V)` is log canonical.

## Main results

* `IsWeaklySemistableWithReducedFibres.isSubLcOver_restrictOpen_pullback`: the pair
  `(V, (h^*P)|_{h⁻¹(U)})` is sub-lc over `U`.

## Implementation notes

* The statement is over `ℂ` and in `Scheme.{0}`, as in [Ambro2004]: log canonicity of the
  boundary of a toroidal embedding is known over `ℂ`.
* The variety `V` is a `ℂ`-scheme through `h ≫ s_T`, and a rational top form is a rational
  `1`-canonical form of degree `n = dim V`.
* The pull-back `h^*P` is any divisor `Δ` of `V` with `Mori.Divisor.IsPullback h P hB Δ`, `P`
  being the divisor `Finsupp.single P 1`; such a divisor exists.
* `Flips.IsSubLcOver` contains the condition that `K_V|_{V_U} + Δ_U` be `ℝ`-Cartier, so the
  conclusion records both assertions of [Ambro2004].
* [Ambro2004] assumes `η_P ∈ U`; the conclusion holds without it, as only `U ∩ Supp Σ_T ⊆ P`
  enters, and the hypothesis is omitted. In its place the non-emptiness of `h⁻¹(U)`, needed to
  form `Flips.IsSubLcOver`, is an instance argument; it holds when `η_P ∈ U`, since `h` is
  surjective.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2, Lemma ex(5)
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped WithZero

universe u

namespace MMP.IsWeaklySemistableWithReducedFibres

open MMP.Mori MMP.Flips Helpers_lem_bcv_model_dlt_lc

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

/-- `E` and `E ∩ f⁻¹(U)` have the same valuation. -/
private theorem valuation_eq_comap_restrict_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    (D : DivisorOver k sX) (U : X.Opens) [Nonempty U]
    [IsDominant U.ι] (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (D.f ∣_ U)) (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    D.valuation =
      (DivisorOver.valuation (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))).comap
        (functionFieldMap U.ι) := by
  have := D.isIntegral
  have := D.isNormal
  have := D.isLocallyNoetherian
  have := D.isDominant
  have := hY.isIntegral
  have := hY.isNormal
  have := hY.isLocallyNoetherian
  have : IsDominant (D.f ∣_ U) := hf.isDominant
  have := isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap_aux]
  rfl

/-- **Log canonicity restricts to the preimage of an open subset of the base.** If `(X, Θ)` is
log canonical over a perfect field, then `(X, Θ|_{f⁻¹(U)})` is sub-lc over `U` for every morphism
`f : X ⟶ Y` and open `U ⊆ Y` with `f⁻¹(U)` non-empty. -/
private theorem isSubLcOver_restrictOpen_of_isLogCanonical {k : Type u} [Field k] [PerfectField k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {n : ℕ} {K : Divisor X}
    {Θ : RDivisor X} (hlc : IsLogCanonical sX n K Θ) (f : X ⟶ Y) (U : Y.Opens)
    [Nonempty (f ⁻¹ᵁ U)] :
    IsSubLcOver sX f U n K (DivisorWithCoeffs.restrictOpen (f ⁻¹ᵁ U) Θ) := by
  classical
  have hlc' := (isLogCanonical_iff_logDiscrepancy sX n K Θ).1 hlc
  obtain ⟨hlcv, hK, hKΘ, hall⟩ := hlc'
  have hX := hlcv.isNormalVariety
  set W := f ⁻¹ᵁ U with hW
  haveI : IsDominant W.ι := isDominant_ι_of_nonempty W
  haveI : IsNoetherian X := {}
  haveI : CompactSpace W := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  unfold IsSubLcOver
  refine ⟨hX, hK, ?_, ?_⟩
  · obtain ⟨m, r, L, hLc, hsum⟩ := hKΘ
    refine ⟨m, r, fun j => (L j).restrictOpen W, fun j => isCartier_restrictOpen (hLc j) W, ?_⟩
    have hsum' : Divisor.toRDivisor K + Θ = ∑ j, r j • Divisor.toRDivisor (L j) := hsum
    show Divisor.toRDivisor (K.restrictOpen W) + DivisorWithCoeffs.restrictOpen W Θ =
      ∑ j, r j • Divisor.toRDivisor ((L j).restrictOpen W)
    ext P
    have key := congrArg
      (fun D : RDivisor X => D.coeff (OpenWeilRestriction.primeDivisorMap W.ι P)) hsum'
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      coeff_sum_smul_toRDivisor] at key
    rw [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_restrictOpen,
      coeff_sum_smul_toRDivisor]
    simp only [DivisorWithCoeffs.coeff_restrictOpen]
    exact key
  · intro E hE F hF b hb
    have hη : ((E.center : Set X) ∩ W).Nonempty := by
      refine ⟨E.f E.E.genericPoint, ?_, hE⟩
      rw [ProperDivisorOver.center_eq_toDivisorOver_center,
        DivisorOver.center_eq_closure_genericPoint]
      exact subset_closure rfl
    obtain ⟨hY, hf, hp, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen E W hη
    have h1 := valuation_eq_comap_restrict_aux E.toDivisorOver W hY hf E' hE'
    have hF' : F = (ProperDivisorOver.mk ⟨_, E.f ∣_ W, hY, hf, E'⟩ hp).valuation :=
      Valuation.comap_injective_of_surjective (functionFieldMap_ι_bijective W).2 (hF.trans h1)
    rw [hF'] at hb
    have := (ProperDivisorOver.isLogDiscrepancy_restrict_iff hX hK hKΘ E W hη hY hf E' hE' b).1 hb
    exact hall _ (hasNonemptyCenter_valuation E) b this

end Aux

section Boundary

open Classical in
/-- The coefficient of a prime divisor in the divisorial part of `f⁻¹(Z)`, for a Noetherian
source. -/
private theorem coeff_preimageDivisor_aux {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B) (E : Mori.PrimeDivisor X) :
    DivisorWithCoeffs.coeff (preimageDivisor f Z) E =
      if Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) E.support
        then 1 else 0 := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp only [hfin.mem_toFinset, Set.mem_setOf_eq]
  rfl

/-- A prime divisor whose generic point lies on another prime divisor is that prime divisor:
both generic points have coheight one, so neither can be a proper generization of the other. -/
private theorem eq_of_genericPoint_mem_support_aux {Y : Scheme.{u}} {E P : Mori.PrimeDivisor Y}
    (hE : E.genericPoint ∈ P.support) : E = P := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have hle : E.genericPoint ≤ P.genericPoint := specializes_iff_mem_closure.mpr hE
  by_contra hne
  have hlt : E.genericPoint < P.genericPoint := lt_of_le_not_ge hle fun h =>
    hne (AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      (Specializes.antisymm (show E.genericPoint ⤳ P.genericPoint from h)
        (show P.genericPoint ⤳ E.genericPoint from hle)).eq)
  have h2 := Order.coheight_add_one_le hlt
  rw [Mori.PrimeDivisor.coheight_genericPoint, Mori.PrimeDivisor.coheight_genericPoint] at h2
  exact absurd h2 (by decide)

/-- A prime divisor `E` of `V` whose generic point maps into `U`, where `U ∩ Supp Σ_T ⊆ P`, is a
component of `h⁻¹(Supp Σ_T)` if and only if it lies over `P`. -/
private theorem maximal_iff_mem_primesOver {k : Type u} [Field k] {V T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {SigmaT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h) (P : Mori.PrimeDivisor T)
    (hP : (P.support : Set T) ⊆ SigmaT.supp) (U : T.Opens)
    (hUSigma : (U : Set T) ∩ SigmaT.supp ⊆ P.support) (E : Mori.PrimeDivisor V)
    (hE : h E.genericPoint ∈ U) :
    Maximal (fun S : Set V => IsIrreducible S ∧ S ⊆ h ⁻¹' (SigmaT.supp : Set T))
        (E.support : Set V) ↔ E ∈ PrimeDivisor.primesOver h P := by
  classical
  have hPcl : IsClosed (P.support : Set T) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]; exact isClosed_closure
  have hcomp := hh.image_support_primesOver P
  constructor
  · intro hmax
    have hEirr : IsIrreducible (E.support : Set V) := hmax.1.1
    have hηE : E.genericPoint ∈ (E.support : Set V) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
      exact subset_closure rfl
    have hηP : h E.genericPoint ∈ (P.support : Set T) := hUSigma ⟨hE, hmax.1.2 hηE⟩
    have hsub : (E.support : Set V) ⊆ h ⁻¹' (P.support : Set T) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
      exact closure_minimal (Set.singleton_subset_iff.2 hηP) (hPcl.preimage h.continuous)
    have hmaxP : Maximal (fun W : Set V => IsIrreducible W ∧ W ⊆ h ⁻¹' (P.support : Set T))
        (E.support : Set V) :=
      ⟨⟨hEirr, hsub⟩, fun y hy hle => hmax.2 ⟨hy.1, hy.2.trans (Set.preimage_mono hP)⟩ hle⟩
    have hmem : (E.support : Set V) ∈
        AlgebraicGeometry.PrimeDivisor.support '' PrimeDivisor.primesOver h P := by
      rw [hcomp]; exact hmaxP
    obtain ⟨Q, hQ, hQE⟩ := hmem
    have hQE' : Q = E := by
      apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hQE
      exact (inseparable_iff_closure_eq.mpr hQE).eq
    exact hQE' ▸ hQ
  · intro hEP
    have hmaxP : Maximal (fun W : Set V => IsIrreducible W ∧ W ⊆ h ⁻¹' (P.support : Set T))
        (E.support : Set V) := by
      have hmem : (E.support : Set V) ∈
          AlgebraicGeometry.PrimeDivisor.support '' PrimeDivisor.primesOver h P := ⟨E, hEP, rfl⟩
      rw [hcomp] at hmem; exact hmem
    have himgE : h '' (E.support : Set V) = P.support := hEP
    refine ⟨⟨hmaxP.1.1, fun x hx => hP ?_⟩, fun S hS hle => ?_⟩
    · have : h x ∈ h '' (E.support : Set V) := ⟨x, hx, rfl⟩
      rw [himgE] at this
      exact this
    · have himg : IsIrreducible (h '' S) := hS.1.image _ h.continuous.continuousOn
      have hcov : h '' S ⊆ ⋃₀ ((SigmaT.support.image
          fun E' : Mori.PrimeDivisor T => (E'.support : Set T) : Finset (Set T)) : Set (Set T)) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨E', hE'c, hxE'⟩ := DivisorWithCoeffs.mem_supp_iff.1 (hS.2 hx)
        refine Set.mem_sUnion.2 ⟨E'.support, ?_, hxE'⟩
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨E', Finsupp.mem_support_iff.2 hE'c, rfl⟩
      obtain ⟨z, hz, hSz⟩ := (isIrreducible_iff_sUnion_isClosed.1 himg)
        (SigmaT.support.image fun E' : Mori.PrimeDivisor T => (E'.support : Set T))
        (fun z hz => by
          obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hz
          rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
          exact isClosed_closure) hcov
      obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 hz
      have hηP : P.genericPoint ∈ (E'.support : Set T) := by
        have h1 : P.genericPoint ∈ (P.support : Set T) := by
          rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
          exact subset_closure rfl
        rw [← himgE] at h1
        obtain ⟨x, hx, hxe⟩ := h1
        exact hSz ⟨x, hle hx, hxe⟩
      have hPE' : P = E' := eq_of_genericPoint_mem_support_aux hηP
      subst hPE'
      exact hmaxP.2 ⟨hS.1, fun x hx => hSz ⟨x, hx, rfl⟩⟩ hle

end Boundary

/-- **The reduced pull-back of a boundary component is log canonical near its preimage.** Let
`h : V ⟶ T` be weakly semistable with respect to `Σ_T` over `ℂ`, `Ω_V ≠ 0` a rational top form
on `V`, `P` a prime divisor of `T` with `P ⊆ Supp Σ_T` and `U ⊆ T` open with `h⁻¹(U)`
non-empty and `U ∩ Supp Σ_T ⊆ P`. If `Δ = h^*P`, then `K_V|_{h⁻¹(U)} + Δ|_{h⁻¹(U)}` is
`ℝ`-Cartier and `(V, Δ|_{h⁻¹(U)})` is sub-lc over `U`, for `K_V = div_V(Ω_V)`. -/
@[mmp "lem_msp_lct_on_model_toroidal_lc"]
public theorem isSubLcOver_restrictOpen_pullback
    {V T : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsLocallyNoetherian T] [IsNormal T] {sT : T ⟶ Spec (.of ℂ)} {SigmaT : Divisor T}
    {h : V ⟶ T} [LocallyOfFiniteType (h ≫ sT)]
    (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {n : ℕ} (hn : topologicalKrullDim V = n) {ΩV : RationalPluriForms (h ≫ sT) n 1}
    (hΩV : ΩV ≠ 0) (P : Mori.PrimeDivisor T) (hP : (P.support : Set T) ⊆ SigmaT.supp)
    (U : T.Opens) (hUSigma : (U : Set T) ∩ SigmaT.supp ⊆ P.support) [Nonempty (h ⁻¹ᵁ U)]
    {hB : ∀ Z : irreducibleComponents V,
      h (componentGenericPoint V Z) ∉ DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor T)}
    {Δ : Divisor V} (hΔ : Divisor.IsPullback h (Finsupp.single P 1) hB Δ) :
    Flips.IsSubLcOver (h ≫ sT) h U n (divisorOfForm ΩV)
      (Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen (h ⁻¹ᵁ U) Δ)) := by
  classical
  haveI : IsNoetherian V := {}
  haveI : NoetherianSpace V := inferInstance
  have hX := hh.isNormalVariety
  have hK := isCanonicalDivisor_divisorOfForm hn hΩV
  have hlc := IsToroidalEmbedding.isLogCanonical hX hh.isToroidalEmbedding hK
  have hA := isSubLcOver_restrictOpen_of_isLogCanonical hlc h U
  obtain ⟨hB', hΔ'⟩ := hh.exists_isPullback_single_sum_primesOver P
  have hcart := MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme
    hh.isSNCPair.isSmoothScheme P
  have hΔeq : Δ = ∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q 1 :=
    hΔ.eq hcart hΔ'
  have hcoeff : ∀ E : Mori.PrimeDivisor V, h E.genericPoint ∈ U →
      Δ.coeff E = (boundaryDivisor (h ⁻¹ᵁ SigmaT.supp.compl)).coeff E := by
    intro E hE
    have hc := coeff_preimageDivisor_aux (𝟙 V) ((h ⁻¹ᵁ SigmaT.supp.compl).compl) E
    have hset : (𝟙 V : V ⟶ V).base ⁻¹' (((h ⁻¹ᵁ SigmaT.supp.compl).compl : Closeds V) : Set V) =
        h ⁻¹' (SigmaT.supp : Set T) := by
      ext x
      simp
    have hΔc : Δ.coeff E = if E ∈ PrimeDivisor.primesOver h P then 1 else 0 := by
      rw [hΔeq]
      show (∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q (1 : ℤ)) E = _
      rw [Finsupp.finset_sum_apply]
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq',
        Set.Finite.mem_toFinset]
    rw [hΔc]
    show _ = DivisorWithCoeffs.coeff (preimageDivisor (𝟙 V) _) E
    rw [hc, hset]
    exact (if_congr (maximal_iff_mem_primesOver hh P hP U hUSigma E hE).symm rfl rfl)
  have heq : Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen (h ⁻¹ᵁ U) Δ) =
      DivisorWithCoeffs.restrictOpen (h ⁻¹ᵁ U)
        (Divisor.toRDivisor (boundaryDivisor (h ⁻¹ᵁ SigmaT.supp.compl))) := by
    ext G
    rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_restrictOpen,
      DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor]
    congr 1
    refine hcoeff _ ?_
    have hgp := OpenWeilRestriction.genericPoint_primeDivisorMap (h ⁻¹ᵁ U).ι G
    change h (AlgebraicGeometry.PrimeDivisor.genericPoint
      (OpenWeilRestriction.primeDivisorMap (h ⁻¹ᵁ U).ι G)) ∈ U
    rw [hgp]
    exact G.genericPoint.2
  rw [heq]
  exact hA

end MMP.IsWeaklySemistableWithReducedFibres

end
