module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOver
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.FunctionField.ProperModelDivisorTransfer
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyCrepantPullback

/-!
# Sub-log-canonicity over the base is local on the source

Let `f : X ⟶ Y` be a morphism with `X` a normal variety over a perfect field `k`, `K` a canonical
divisor of `X`, `U ⊆ U₁ ⊆ Y` open subsets with `f⁻¹(U)` non-empty, and `D` an `ℝ`-divisor on
`f⁻¹(U)`. Then `(X, D)` is sub-lc over `U` if and only if `(f⁻¹(U₁), D)` is sub-lc over `U`, for
the restriction `f₁ : f⁻¹(U₁) ⟶ Y` of `f` and the canonical divisor `K|_{f⁻¹(U₁)}`.

## Main results

* `Flips.isSubLcOver_restrict_source_iff`: `(X, D)` is sub-lc over `U` if and only if
  `(f⁻¹(U₁), D)` is sub-lc over `U`.

## Implementation notes

The restriction `f₁` is the composite `(f ⁻¹ᵁ U₁).ι ≫ f`, a morphism to `Y` itself, and
`f⁻¹(U₁)` is a `k`-scheme through `(f ⁻¹ᵁ U₁).ι ≫ s_X`. The preimage `f₁⁻¹(U)` is the open
subscheme `(f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U` of `f⁻¹(U₁)`, a different scheme from the open subscheme
`f ⁻¹ᵁ U` of `X`; the open immersion `(f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U` between them (an isomorphism, as
`U ≤ U₁`) transports `D`: the coefficient of the transported divisor at a prime divisor `W` is the
coefficient of `D` at the image of `W`, via `OpenWeilRestriction.primeDivisorMap`.

The standing hypotheses — `X` a normal variety and `K` canonical of dimension `n` — are arguments:
`Flips.IsSubLcOver` for `f₁` only records them on `f⁻¹(U₁)`, and they do not pass from `f⁻¹(U₁)`
back to `X`. The `ℝ`-Cartier condition on `K|_{f⁻¹(U)} + D` is not an argument: it is part of
`Flips.IsSubLcOver` on both sides, and the two conditions correspond under the isomorphism
`(f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U`.

The base field is assumed perfect, so that the log discrepancy of a divisor over `X` depends only
on its valuation and can be compared between `X`, `f⁻¹(U₁)` and their opens.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

section IsoTransport

variable {P P' : Scheme.{u}} [IsIntegral P] [IsLocallyNoetherian P] [IsNormal P]
  [IsIntegral P'] [IsLocallyNoetherian P'] [IsNormal P']

/-- Taking the closure along an isomorphism and then along its inverse is the identity on prime
divisors. -/
private theorem primeDivisorMap_inv_apply (ι : P ⟶ P') [IsIso ι] (Q' : Mori.PrimeDivisor P') :
    OpenWeilRestriction.primeDivisorMap ι (OpenWeilRestriction.primeDivisorMap (inv ι) Q') = Q' := by
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  rw [OpenWeilRestriction.genericPoint_primeDivisorMap, OpenWeilRestriction.genericPoint_primeDivisorMap]
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

/-- Transport of the `ℝ`-Cartier property along an isomorphism. -/
private theorem isCartierCombination_of_isIso [CompactSpace P] (ι : P ⟶ P') [IsIso ι] {G : RDivisor P}
    {G' : RDivisor P'} (hG : ∀ Q : Mori.PrimeDivisor P,
      G.coeff Q = G'.coeff (OpenWeilRestriction.primeDivisorMap ι Q))
    (h : IsCartierCombination G') : IsCartierCombination G := by
  obtain ⟨m, r, L, hLc, hsum⟩ := h
  choose Q hQ using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant ι (hLc j)
  refine ⟨m, r, Q, fun j => (hQ j).isCartier (hLc j), ?_⟩
  ext P₀
  have key := congrArg (fun D : RDivisor P' =>
    D.coeff (OpenWeilRestriction.primeDivisorMap ι P₀)) hsum
  have hQcoeff : ∀ j, (Q j).coeff P₀ =
      (L j).coeff (OpenWeilRestriction.primeDivisorMap ι P₀) := fun j =>
    MMP.Positivity.coeff_eq_of_isPullback P₀ _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm (hLc j) (hQ j)
  simp only [← toRDivisor_eq_mapCoeffs, coeff_sum_smul_toRDivisor, Divisor.coeff_toRDivisor]
    at key ⊢
  rw [hG, key]
  simp [hQcoeff]

end IsoTransport

section Discrepancy

open Helpers_lem_bcv_model_dlt_lc

variable {k : Type u} [Field k] [PerfectField k] {P P' : Scheme.{u}} {sP : P ⟶ Spec (.of k)} {sP' : P' ⟶ Spec (.of k)}
  [IsIntegral P] [IsLocallyNoetherian P] [IsNormal P] [CompactSpace P] [LocallyOfFiniteType sP]
  [IsIntegral P'] [IsLocallyNoetherian P'] [IsNormal P'] [CompactSpace P']
  [LocallyOfFiniteType sP']

/-- Discrepancies are transported along an isomorphism `ι : P ≅ P'` of normal varieties over `k`
carrying the canonical divisors and boundaries into each other. -/
private theorem isDiscrepancy_iff_of_isIso (ι : P ⟶ P') [IsIso ι] (hs : ι ≫ sP' = sP)
    (hP : IsNormalVariety k sP) (hP' : IsNormalVariety k sP') {n : ℕ} {K : Divisor P}
    {K' : Divisor P'} (hK : K.IsCanonicalDivisor sP n) (hK' : K'.IsCanonicalDivisor sP' n)
    (hKK : ∀ Q : Mori.PrimeDivisor P,
      K.coeff Q = K'.coeff (OpenWeilRestriction.primeDivisorMap ι Q))
    {Δ : RDivisor P} {Γ : RDivisor P'}
    (hΔ : ∀ Q : Mori.PrimeDivisor P,
      Δ.coeff Q = Γ.coeff (OpenWeilRestriction.primeDivisorMap ι Q))
    (hKΓ : IsCartierCombination (Divisor.toRDivisor K' + Γ))
    (F : Valuation P.functionField ℤᵐ⁰) (a : ℝ) :
    IsDiscrepancy sP n K Δ F a ↔ IsDiscrepancy sP' n K' Γ (F.comap (functionFieldMap ι)) a := by
  subst hs
  haveI : IsDominant ι := inferInstance
  obtain ⟨ω', hω'0, hω'⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hP' hK'
  obtain rfl : divisorOfForm ω' = K' := DivisorWithCoeffs.ext' fun Γ => by
    rw [coeff_divisorOfForm, hω']
  have hn := hK'.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sP') hn
  have hbij : Function.Bijective (functionFieldMap ι) :=
    (isBirationalMorphism_of_isIso ι).functionFieldMap_bijective
  obtain ⟨m, r, L, hLc, hsum₀⟩ := hKΓ
  have hsum : Divisor.toRDivisor (divisorOfForm ω') + Γ = ∑ j, r j • Divisor.toRDivisor (L j) :=
    hsum₀
  have hcoeffK : ∀ Q : Mori.PrimeDivisor P,
      (divisorOfForm (pullbackRationalPluriForms sP' ι ω')).coeff Q =
        (divisorOfForm ω').coeff (OpenWeilRestriction.primeDivisorMap ι Q) := fun Q => by
    rw [coeff_divisorOfForm, coeff_divisorOfForm]
    exact MMP.Positivity.ordForm_pullbackRationalPluriForms_of_isIso ι hbij hd Q _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm ω'
  have hKeq : divisorOfForm (pullbackRationalPluriForms sP' ι ω') = K :=
    DivisorWithCoeffs.ext' fun Q => by rw [hcoeffK, hKK]
  choose Q hQ using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant ι (hLc j)
  have hQcoeff : ∀ j (Q₀ : Mori.PrimeDivisor P), (Q j).coeff Q₀ =
      (L j).coeff (OpenWeilRestriction.primeDivisorMap ι Q₀) := fun j Q₀ =>
    MMP.Positivity.coeff_eq_of_isPullback Q₀ _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm (hLc j) (hQ j)
  have hsumP : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sP' ι ω')) + Δ =
      ∑ j, r j • Divisor.toRDivisor (Q j) := by
    ext Q₀
    have key := congrArg (fun D : RDivisor P' =>
      D.coeff (OpenWeilRestriction.primeDivisorMap ι Q₀)) hsum
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      coeff_sum_smul_toRDivisor] at key
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_sum_smul_toRDivisor,
      hcoeffK, hQcoeff, hΔ]
    exact key
  have hDY : IsRCartierPullback ι
      (Divisor.toRDivisor (divisorOfForm ω') + Γ)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sP' ι ω')) + Δ) :=
    ⟨m, r, L, Q, hLc, hsum, fun j => ⟨_, hQ j⟩, hsumP⟩
  have hKY : (divisorOfForm (pullbackRationalPluriForms sP' ι ω')).IsCanonicalDivisor
      (ι ≫ sP') n := hKeq ▸ hK
  have key := fun (E : ProperDivisorOver k (ι ≫ sP')) (b : ℝ) =>
    isDiscrepancy_comap_functionFieldMap_iff_of_comp_eq hP' hω'0 hK'
      ⟨m, r, L, hLc, hsum₀⟩ ι rfl hP (isBirationalMorphism_of_isIso ι) hDY hKY E b
  rw [hKeq] at key
  constructor
  · intro h
    obtain ⟨-, -, -, E, -, -, -, -, hE, -, -⟩ := id h
    subst hE
    exact (key E a).mpr h
  · intro h
    obtain ⟨-, -, -, E', -, -, -, -, hE', -, -⟩ := id h
    letI := functionFieldAlgebra sP'
    letI := functionFieldAlgebra (ι ≫ sP')
    haveI : AlgebraicGeometry.IsVariety k (ι ≫ sP') := hP.1
    let ψ : P.functionField ≃ₐ[k] P'.functionField :=
      (functionFieldAlgEquiv sP' ι hbij).symm
    have hψ' : ∀ x : P'.functionField, ψ (functionFieldMap ι x) = x := fun x =>
      (functionFieldAlgEquiv sP' ι hbij).symm_apply_apply x
    have hψ : (ψ : P.functionField →+* P'.functionField).comp (functionFieldMap ι) =
        functionFieldMap (𝟙 P') := by
      ext x
      simp [hψ', functionFieldMap_id_apply]
    obtain ⟨D', hD'v, -⟩ := ProperDivisorOver.exists_valuation_eq_comap_of_isProper
      (s₁ := sP') (s₂ := ι ≫ sP') (𝟙 P') ι ψ hψ E'
    have hD'F : D'.valuation = F := by
      rw [hD'v, hE']
      ext x
      obtain ⟨y, rfl⟩ := hbij.2 x
      simp [hψ']
    rw [← hD'F]
    exact (key D' a).mp (hD'F ▸ h)

end Discrepancy

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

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
private theorem valuation_eq_comap_aux {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] (D : ProperDivisorOver k sX) (U : X.Opens)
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
    divisorialValuation_primeDivisorMap_aux]
  rfl

/-- The two sides of `isSubLcOver_restrict_source_iff`, for opens `V ≤ V₁` of `X`. -/
private theorem isSubLcOver_restrict_source_iff_aux [PerfectField k] (V V₁ : X.Opens)
    (hVV : V ≤ V₁) [Nonempty V] [Nonempty V₁] [Nonempty (V₁.ι ⁻¹ᵁ V)] [CompactSpace V]
    [CompactSpace V₁] [CompactSpace (V₁.ι ⁻¹ᵁ V)] [IsDominant V.ι] [IsDominant V₁.ι]
    [IsDominant (V₁.ι ⁻¹ᵁ V).ι] (n : ℕ) (K : Divisor X) (hX : IsNormalVariety k sX)
    (hK : K.IsCanonicalDivisor sX n) (D : RDivisor V) (D₁ : RDivisor (V₁.ι ⁻¹ᵁ V))
    (hD₁ : ∀ Q : Mori.PrimeDivisor (V₁.ι ⁻¹ᵁ V),
      D₁.coeff Q = D.coeff (OpenWeilRestriction.primeDivisorMap (V₁.ι ∣_ V) Q)) :
    (IsNormalVariety k sX ∧ K.IsCanonicalDivisor sX n ∧
      IsCartierCombination (Divisor.toRDivisor (K.restrictOpen V) + D) ∧
      ∀ E : ProperDivisorOver k sX, E.f E.E.genericPoint ∈ V →
        ∀ F : Valuation V.toScheme.functionField ℤᵐ⁰,
          F.comap (functionFieldMap V.ι) = E.valuation →
          ∀ b : ℝ, IsLogDiscrepancy (V.ι ≫ sX) n (K.restrictOpen V) D F b → 0 ≤ b) ↔
    (IsNormalVariety k (V₁.ι ≫ sX) ∧ Divisor.IsCanonicalDivisor (V₁.ι ≫ sX) n (K.restrictOpen V₁) ∧
      IsCartierCombination (Divisor.toRDivisor ((K.restrictOpen V₁).restrictOpen (V₁.ι ⁻¹ᵁ V)) +
        D₁) ∧
      ∀ E : ProperDivisorOver k (V₁.ι ≫ sX), E.f E.E.genericPoint ∈ V₁.ι ⁻¹ᵁ V →
        ∀ F : Valuation (V₁.ι ⁻¹ᵁ V).toScheme.functionField ℤᵐ⁰,
          F.comap (functionFieldMap (V₁.ι ⁻¹ᵁ V).ι) = E.valuation →
          ∀ b : ℝ, IsLogDiscrepancy ((V₁.ι ⁻¹ᵁ V).ι ≫ V₁.ι ≫ sX) n
            ((K.restrictOpen V₁).restrictOpen (V₁.ι ⁻¹ᵁ V)) D₁ F b → 0 ≤ b) := by
  haveI : IsNoetherian X := {}
  have hjι : (V₁.ι ∣_ V) ≫ V.ι = (V₁.ι ⁻¹ᵁ V).ι ≫ V₁.ι := morphismRestrict_ι V₁.ι V
  haveI : Surjective (V₁.ι ∣_ V) := ⟨fun y => ⟨⟨⟨y.1, hVV y.2⟩, y.2⟩, by
    apply V.ι.isOpenEmbedding.injective
    have h := Scheme.Hom.comp_apply (V₁.ι ∣_ V) V.ι ⟨⟨y.1, hVV y.2⟩, y.2⟩
    rw [hjι] at h
    exact h.symm.trans rfl⟩⟩
  haveI : IsIso (V₁.ι ∣_ V) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩
  have hpdm : ∀ Q : Mori.PrimeDivisor (V₁.ι ⁻¹ᵁ V),
      OpenWeilRestriction.primeDivisorMap V₁.ι
        (OpenWeilRestriction.primeDivisorMap (V₁.ι ⁻¹ᵁ V).ι Q) =
      OpenWeilRestriction.primeDivisorMap V.ι
        (OpenWeilRestriction.primeDivisorMap (V₁.ι ∣_ V) Q) := fun Q => by
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [OpenWeilRestriction.genericPoint_primeDivisorMap]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hjι]
  have hKK : ∀ Q : Mori.PrimeDivisor (V₁.ι ⁻¹ᵁ V),
      ((K.restrictOpen V₁).restrictOpen (V₁.ι ⁻¹ᵁ V)).coeff Q =
        (K.restrictOpen V).coeff (OpenWeilRestriction.primeDivisorMap (V₁.ι ∣_ V) Q) := fun Q => by
    simp only [DivisorWithCoeffs.coeff_restrictOpen, hpdm]
  have hX₁ : IsNormalVariety k (V₁.ι ≫ sX) := hX.restrictOpen V₁
  have hK₁ : Divisor.IsCanonicalDivisor (V₁.ι ≫ sX) n (K.restrictOpen V₁) :=
    hK.restrictOpen hX V₁
  have hX' : IsNormalVariety k ((V₁.ι ⁻¹ᵁ V).ι ≫ V₁.ι ≫ sX) := hX₁.restrictOpen (V₁.ι ⁻¹ᵁ V)
  have hK' : Divisor.IsCanonicalDivisor ((V₁.ι ⁻¹ᵁ V).ι ≫ V₁.ι ≫ sX) n
      ((K.restrictOpen V₁).restrictOpen (V₁.ι ⁻¹ᵁ V)) := hK₁.restrictOpen hX₁ (V₁.ι ⁻¹ᵁ V)
  have hXV : IsNormalVariety k (V.ι ≫ sX) := hX.restrictOpen V
  have hKV : Divisor.IsCanonicalDivisor (V.ι ≫ sX) n (K.restrictOpen V) := hK.restrictOpen hX V
  have hbj : Function.Bijective (functionFieldMap (V₁.ι ∣_ V)) :=
    (isBirationalMorphism_of_isIso (V₁.ι ∣_ V)).functionFieldMap_bijective
  have hbij₁ : Function.Bijective (functionFieldMap V₁.ι) :=
    Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective V₁
  have hCart : IsCartierCombination (Divisor.toRDivisor (K.restrictOpen V) + D) ↔
      IsCartierCombination (Divisor.toRDivisor ((K.restrictOpen V₁).restrictOpen (V₁.ι ⁻¹ᵁ V)) +
        D₁) := by
    constructor
    · intro h
      refine isCartierCombination_of_isIso (V₁.ι ∣_ V) (fun Q => ?_) h
      simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, hKK, hD₁]
    · intro h
      refine isCartierCombination_of_isIso (inv (V₁.ι ∣_ V)) (fun Q => ?_) h
      simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, hKK, hD₁,
        primeDivisorMap_inv_apply]
  have hs : (V₁.ι ∣_ V) ≫ V.ι ≫ sX = (V₁.ι ⁻¹ᵁ V).ι ≫ V₁.ι ≫ sX := by
    rw [← Category.assoc, hjι, Category.assoc]
  have hT : IsCartierCombination (Divisor.toRDivisor (K.restrictOpen V) + D) →
      ∀ (F : Valuation (V₁.ι ⁻¹ᵁ V).toScheme.functionField ℤᵐ⁰) (b : ℝ),
        IsLogDiscrepancy ((V₁.ι ⁻¹ᵁ V).ι ≫ V₁.ι ≫ sX) n
          ((K.restrictOpen V₁).restrictOpen (V₁.ι ⁻¹ᵁ V)) D₁ F b ↔
        IsLogDiscrepancy (V.ι ≫ sX) n (K.restrictOpen V) D
          (F.comap (functionFieldMap (V₁.ι ∣_ V))) b := by
    intro hc F b
    constructor
    · rintro ⟨a, ha, hba⟩
      exact ⟨a, (isDiscrepancy_iff_of_isIso (V₁.ι ∣_ V) hs hX' hXV hK' hKV hKK hD₁ hc F a).mp ha,
        hba⟩
    · rintro ⟨a, ha, hba⟩
      exact ⟨a, (isDiscrepancy_iff_of_isIso (V₁.ι ∣_ V) hs hX' hXV hK' hKV hKK hD₁ hc F a).mpr ha,
        hba⟩
  have hff : ∀ x : X.functionField,
      functionFieldMap (V₁.ι ∣_ V) (functionFieldMap V.ι x) =
        functionFieldMap (V₁.ι ⁻¹ᵁ V).ι (functionFieldMap V₁.ι x) := fun x => by
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply (V₁.ι ∣_ V) V.ι,
      MMP.Positivity.DivisorOver.functionFieldMap_congr hjι,
      ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply]
  constructor
  · rintro ⟨-, -, hc, hall⟩
    refine ⟨hX₁, hK₁, hCart.mp hc, ?_⟩
    intro E₁ hE₁ F' hF' b hb
    have hb' := (hT hc F' b).mp hb
    letI := functionFieldAlgebra sX
    letI := functionFieldAlgebra (V₁.ι ≫ sX)
    haveI : AlgebraicGeometry.IsVariety k sX := hX.1
    let ψ : X.functionField ≃ₐ[k] V₁.toScheme.functionField := functionFieldAlgEquiv sX V₁.ι hbij₁
    have hψ : (ψ : X.functionField →+* V₁.toScheme.functionField).comp
        (functionFieldMap (𝟙 X)) = functionFieldMap V₁.ι := by
      ext x
      simp [functionFieldMap_id_apply]
      rfl
    obtain ⟨E, hEv, hEf⟩ := ProperDivisorOver.exists_valuation_eq_comap_of_isProper
      (s₁ := V₁.ι ≫ sX) (s₂ := sX) V₁.ι (𝟙 X) ψ hψ E₁
    have hE : E.f E.E.genericPoint ∈ V := by
      have h1 : E.f E.E.genericPoint = V₁.ι (E₁.f E₁.E.genericPoint) := hEf
      rw [h1]
      exact hE₁
    refine hall E hE _ ?_ b hb'
    rw [hEv]
    ext x
    change F' (functionFieldMap (V₁.ι ∣_ V) (functionFieldMap V.ι x)) = E₁.valuation (ψ x)
    rw [hff, ← hF']
    rfl
  · rintro ⟨-, -, hc', hall⟩
    have hc := hCart.mpr hc'
    refine ⟨hX, hK, hc, ?_⟩
    intro E hE F hF b hb
    have hcen : E.f E.E.genericPoint ∈ (E.center : Set X) := by
      rw [ProperDivisorOver.center_eq_toDivisorOver_center,
        DivisorOver.center_eq_closure_genericPoint]
      exact subset_closure rfl
    obtain ⟨hY, hf, hp, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen E V₁
      ⟨E.f E.E.genericPoint, hcen, hVV hE⟩
    let E₁ : ProperDivisorOver k (V₁.ι ≫ sX) :=
      ProperDivisorOver.mk ⟨_, E.f ∣_ V₁, hY, hf, E'⟩ hp
    have hEval : E.valuation = E₁.valuation.comap (functionFieldMap V₁.ι) :=
      valuation_eq_comap_aux E V₁ hY hf E' hE'
    have hE₁ : E₁.f E₁.E.genericPoint ∈ V₁.ι ⁻¹ᵁ V := by
      have h := Scheme.Hom.comp_apply (E.f ∣_ V₁) V₁.ι E'.genericPoint
      rw [morphismRestrict_ι] at h
      have h2 : V₁.ι (E₁.f E₁.E.genericPoint) = E.f E.E.genericPoint := by
        refine h.symm.trans ?_
        rw [Scheme.Hom.comp_apply, Helpers_lem_bcv_model_dlt_lc.ι_genericPoint_eq E.toDivisorOver
          V₁ E' hE']
      show V₁.ι (E₁.f E₁.E.genericPoint) ∈ V
      rw [h2]
      exact hE
    let e : V.toScheme.functionField ≃+* (V₁.ι ⁻¹ᵁ V).toScheme.functionField :=
      RingEquiv.ofBijective (functionFieldMap (V₁.ι ∣_ V)) hbj
    let F' : Valuation (V₁.ι ⁻¹ᵁ V).toScheme.functionField ℤᵐ⁰ := F.comap (e.symm : _ →+* _)
    have hF'F : F'.comap (functionFieldMap (V₁.ι ∣_ V)) = F := by
      ext x
      change F (e.symm (e x)) = F x
      rw [e.symm_apply_apply]
    have hF'E : F'.comap (functionFieldMap (V₁.ι ⁻¹ᵁ V).ι) = E₁.valuation := by
      ext s
      obtain ⟨x, rfl⟩ := hbij₁.2 s
      have h2 : E₁.valuation (functionFieldMap V₁.ι x) = E.valuation x := by
        rw [hEval]
        rfl
      rw [Valuation.comap_apply, ← hff, h2, ← hF]
      change (F'.comap (functionFieldMap (V₁.ι ∣_ V))) (functionFieldMap V.ι x) = _
      rw [hF'F]
      rfl
    have hb' := (hT hc F' b).mpr (hF'F ▸ hb)
    exact hall E₁ hE₁ F' hF'E b hb'

/-- Sub-log-canonicity over an open `U` of the base is local on the source: for opens
`U ≤ U₁` of `Y`, `(X, D)` is sub-lc over `U` if and only if `(f⁻¹(U₁), D)` is sub-lc over `U` for
the restriction `f₁ = (f ⁻¹ᵁ U₁).ι ≫ f` and the canonical divisor `K|_{f⁻¹(U₁)}`, where `D` is
transported to `f₁⁻¹(U)` along the open immersion `(f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U`. -/
@[mmp "lem_cbf_threshold_local_sub_lc_source"]
public theorem isSubLcOver_restrict_source_iff [PerfectField k] {Y : Scheme.{u}} (f : X ⟶ Y)
    (U U₁ : Y.Opens) (hU : U ≤ U₁) [Nonempty (f ⁻¹ᵁ U)] (n : ℕ) (K : Divisor X)
    (hX : IsNormalVariety k sX) (hK : K.IsCanonicalDivisor sX n) (D : RDivisor (f ⁻¹ᵁ U)) :
    haveI : IsNoetherian X := {}
    haveI : CompactSpace (f ⁻¹ᵁ U₁) :=
      isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
    haveI : Nonempty (f ⁻¹ᵁ U₁) :=
      ⟨⟨(Classical.arbitrary (f ⁻¹ᵁ U)).1, hU (Classical.arbitrary (f ⁻¹ᵁ U)).2⟩⟩
    haveI : Nonempty (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U) :=
      ⟨⟨⟨(Classical.arbitrary (f ⁻¹ᵁ U)).1, hU (Classical.arbitrary (f ⁻¹ᵁ U)).2⟩,
        (Classical.arbitrary (f ⁻¹ᵁ U)).2⟩⟩
    IsSubLcOver sX f U n K D ↔
      IsSubLcOver ((f ⁻¹ᵁ U₁).ι ≫ sX) ((f ⁻¹ᵁ U₁).ι ≫ f) U n (K.restrictOpen (f ⁻¹ᵁ U₁))
        (Finsupp.comapDomain
          (OpenWeilRestriction.primeDivisorMap (X := (f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U)
            ((f ⁻¹ᵁ U₁).ι ∣_ (f ⁻¹ᵁ U))) D
          (OpenWeilRestriction.primeDivisorMap_injective _).injOn) := by
  unfold IsSubLcOver
  haveI : IsNoetherian X := {}
  have hVV : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U₁ := f.preimage_mono hU
  let x₀ : f ⁻¹ᵁ U := Classical.arbitrary (f ⁻¹ᵁ U)
  haveI : Nonempty (f ⁻¹ᵁ U₁) := ⟨⟨x₀.1, hVV x₀.2⟩⟩
  haveI : Nonempty ((f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U) := ⟨⟨⟨x₀.1, hVV x₀.2⟩, x₀.2⟩⟩
  haveI : CompactSpace (f ⁻¹ᵁ U) := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : CompactSpace (f ⁻¹ᵁ U₁) := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : CompactSpace ((f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : IsDominant (f ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsDominant (f ⁻¹ᵁ U₁).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsDominant ((f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  exact isSubLcOver_restrict_source_iff_aux sX (f ⁻¹ᵁ U) (f ⁻¹ᵁ U₁) hVV n K hX hK D _
    (fun Q => rfl)

end MMP.Flips
