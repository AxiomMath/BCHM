module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Sub-log-canonicity over the base passes to smaller opens

Let `f : X ⟶ Y` be a morphism with `X` a normal variety over a perfect field, `K` a canonical
divisor of `X`, and `U' ≤ U` opens of `Y` with `V' = f⁻¹(U')` non-empty. If `D` is an `ℝ`-divisor
on `V = f⁻¹(U)` such that `(X, D)` is sub-lc over `U` with respect to `K`
(`Flips.IsSubLcOver`), then `(X, D|_{V'})` is sub-lc over `U'` with respect to `K`.

## Main results

* `Flips.IsSubLcOver.restrict_of_le`: sub-lc over `U` implies sub-lc over any smaller open `U'`
  with non-empty preimage, for the restricted divisor.

## Implementation notes

The open subscheme `f⁻¹(U')` is not literally an open of the scheme `f⁻¹(U)`; it is an open
subscheme of `X` contained in `f⁻¹(U)`, with an open immersion `f⁻¹(U') ⟶ f⁻¹(U)`. The
restriction `D|_{V'}` is the comap of `D` along the injection on prime divisors induced by this
open immersion, which sends a prime divisor of `V'` to its closure in `V`.

The base field is assumed perfect, so that the log discrepancy of a divisor over `X` depends
only on its valuation.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.Flips

open MMP.Mori

section Aux

/-- The prime divisor of the source of an open immersion is functorial. -/
private theorem pdm_comp {A B C : Scheme.{u}} (g : A ⟶ B) (h : B ⟶ C) [IsOpenImmersion g]
    [IsOpenImmersion h] (W : Mori.PrimeDivisor A) :
    OpenWeilRestriction.primeDivisorMap (g ≫ h) W =
      OpenWeilRestriction.primeDivisorMap h (OpenWeilRestriction.primeDivisorMap g W) := by
  refine PrimeDivisor.genericPoint_injective ?_
  rw [OpenWeilRestriction.genericPoint_primeDivisorMap,
    OpenWeilRestriction.genericPoint_primeDivisorMap,
    OpenWeilRestriction.genericPoint_primeDivisorMap]
  rfl

/-- The prime divisor map only depends on the morphism. -/
private theorem pdm_congr {A B : Scheme.{u}} {g g' : A ⟶ B} [IsOpenImmersion g]
    [IsOpenImmersion g'] (h : g = g') (W : Mori.PrimeDivisor A) :
    OpenWeilRestriction.primeDivisorMap g W = OpenWeilRestriction.primeDivisorMap g' W := by
  subst h
  rfl

/-- The closure in `Y` of a prime divisor of an open `W` meeting `j⁻¹ V` meets `V`. -/
private theorem pdm_support_inter_nonempty {Y W : Scheme.{u}} (j : W ⟶ Y) [IsOpenImmersion j]
    {V : Y.Opens} (E : Mori.PrimeDivisor W) (hE : (E.support ∩ (j ⁻¹ᵁ V : W.Opens)).Nonempty) :
    ((OpenWeilRestriction.primeDivisorMap j E).support ∩ V).Nonempty := by
  rw [← MMP.Mori.PrimeDivisor.genericPoint_mem_iff]
  exact (congrArg (· ∈ V) (OpenWeilRestriction.genericPoint_primeDivisorMap j E)).mpr
    ((E.genericPoint_mem_iff _).2 hE)

/-- The restriction of a Cartier divisor along an open immersion from a nonempty scheme is
Cartier. -/
private theorem isCartier_comapDomain {Y W : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] (j : W ⟶ Y)
    [IsOpenImmersion j] [IsDominant j] {D : Divisor Y} (h : D.IsCartier) :
    Divisor.IsCartier (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) D
      (OpenWeilRestriction.primeDivisorMap_injective j).injOn : Divisor W) := by
  intro x
  obtain ⟨V, hxV, φ, hφ⟩ := h (j x)
  obtain ⟨g, hg, hφg⟩ := MMP.Positivity.exists_ord_eq_of_units φ
  obtain ⟨φ', hφ'⟩ := MMP.Positivity.exists_units_of_ne_zero
    ((map_ne_zero (functionFieldMap j)).2 hg)
  refine ⟨j ⁻¹ᵁ V, hxV, φ', fun E hE => ?_⟩
  rw [DivisorWithCoeffs.coeff_apply] at *
  change D.coeff (OpenWeilRestriction.primeDivisorMap j E) = _
  rw [hφ _ (pdm_support_inter_nonempty j E hE), hφg, hφ',
    MMP.Positivity.ord_functionFieldMap_of_isIso j E _
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]

/-- The pull-back of a Cartier divisor along an open immersion is its restriction. -/
private theorem isPullback_comapDomain {Y W : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsNormal Y] [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (j : W ⟶ Y) [IsOpenImmersion j] [IsDominant j] {D : Divisor Y} (hD : D.IsCartier) :
    D.IsPullback j (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp j D)
      (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) D
        (OpenWeilRestriction.primeDivisorMap_injective j).injOn : Divisor W) := by
  obtain ⟨D', hD'⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant j hD
  convert hD'
  ext E
  obtain ⟨V, hV, φ, hφ⟩ := hD (j E.genericPoint)
  rw [MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hD' hφ E hV
      (MMP.Mori.pointComponent (j E.genericPoint)),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E (OpenWeilRestriction.primeDivisorMap j E)
      (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm]
  change D.coeff (OpenWeilRestriction.primeDivisorMap j E) = _
  set P : MMP.Mori.PrimeDivisor Y := OpenWeilRestriction.primeDivisorMap j E
  have hPV : P.genericPoint ∈ V := by
    convert hV using 1
    exact OpenWeilRestriction.genericPoint_primeDivisorMap j E
  rw [hφ P ((P.genericPoint_mem_iff V).mp hPV), MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord]
  have hZ : P.component = MMP.Mori.pointComponent (j E.genericPoint) := Subsingleton.elim
    (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := Y)) _ _
  rw [hZ]

/-- The restrictions of a morphism over nested opens commute with the inclusions. -/
private theorem homOfLE_comp_morphismRestrict {A B : Scheme.{u}} (g : A ⟶ B) {W U : B.Opens}
    (h : W ≤ U) :
    A.homOfLE (g.preimage_mono h) ≫ g ∣_ U = g ∣_ W ≫ B.homOfLE h := by
  rw [← cancel_mono U.ι]
  simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι]
  rw [← Category.assoc, Scheme.homOfLE_ι, ← morphismRestrict_ι]

/-- The restriction of a divisor on an open `B` to a smaller open `A ⊆ B`: the comap along the
injection on prime divisors induced by the inclusion `A ⟶ B`. -/
private noncomputable abbrev comapLE {X : Scheme.{u}} {A B : X.Opens} (h : A ≤ B) {R : Type*}
    [Zero R] (L : DivisorWithCoeffs R B) : DivisorWithCoeffs R A :=
  Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (X.homOfLE h)) L
    (OpenWeilRestriction.primeDivisorMap_injective (X.homOfLE h)).injOn

/-- A dominant morphism of irreducible schemes restricts to a dominant morphism over a nonempty
open of the target with nonempty preimage. -/
private theorem isDominant_morphismRestrict {X U : Scheme.{u}} [IrreducibleSpace X]
    (π : X ⟶ U) [IsDominant π] (V : U.Opens) [Nonempty (π ⁻¹ᵁ V)] :
    IsDominant (π ∣_ V) := by
  haveI : IsDominant (π ⁻¹ᵁ V).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (π ⁻¹ᵁ V)
  have hc : (π ∣_ V) ≫ V.ι = (π ⁻¹ᵁ V).ι ≫ π := morphismRestrict_ι π V
  haveI : IsDominant ((π ⁻¹ᵁ V).ι ≫ π) := inferInstance
  rw [← hc] at this
  refine ⟨?_⟩
  have hd : DenseRange (V.ι.base ∘ (π ∣_ V).base) := this.denseRange
  rw [DenseRange, (V.ι.isOpenEmbedding.isInducing).dense_iff]
  intro x
  have := hd.closure_range
  rw [Set.range_comp] at this
  rw [this]
  trivial

/-- The pull-back of the restriction to `A ⊆ B` of a Cartier divisor `L` on `B` along `g ∣_ A`
has, along a prime divisor `EA` of `g⁻¹(A)`, the coefficient of the pull-back of `L` along `g ∣_ B`
along the prime divisor `EB` of `g⁻¹(B)` with the same closure. -/
private theorem coeff_eq_of_isPullback_restrict {X Z : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    [CompactSpace Z] (g : Z ⟶ X) [IsDominant g] {A B : X.Opens} (h : A ≤ B) [Nonempty A] [Nonempty B]
    [CompactSpace A] [Nonempty (g ⁻¹ᵁ A)] [CompactSpace (g ⁻¹ᵁ A)] [CompactSpace (g ⁻¹ᵁ B)]
    {L : Divisor B} (hL : L.IsCartier)
    {hQB : ∀ W : irreducibleComponents (g ⁻¹ᵁ B), (g ∣_ B) (componentGenericPoint _ W) ∉
      DivisorWithCoeffs.supp L}
    {Q : Divisor (g ⁻¹ᵁ B)} (hQ : Divisor.IsPullback (g ∣_ B) L hQB Q)
    {hQA : ∀ W : irreducibleComponents (g ⁻¹ᵁ A), (g ∣_ A) (componentGenericPoint _ W) ∉
      DivisorWithCoeffs.supp (comapLE h L)}
    {QA : Divisor (g ⁻¹ᵁ A)}
    (hQA' : Divisor.IsPullback (g ∣_ A) (comapLE h L) hQA QA)
    (EA : Mori.PrimeDivisor (g ⁻¹ᵁ A)) (EB : Mori.PrimeDivisor (g ⁻¹ᵁ B))
    (hE : OpenWeilRestriction.primeDivisorMap (Z.homOfLE (g.preimage_mono h)) EA = EB) :
    QA.coeff EA = Q.coeff EB := by
  haveI : Nonempty (g ⁻¹ᵁ B) := ⟨EB.genericPoint⟩
  haveI : IsDominant (X.homOfLE h) := MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant (Z.homOfLE (g.preimage_mono h)) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant (g ∣_ A) := isDominant_morphismRestrict g A
  haveI : IsDominant (g ∣_ B) := isDominant_morphismRestrict g B
  have hP1 := isPullback_comapDomain (X.homOfLE h) hL
  have hT := Divisor.IsPullback.comp hL hP1 hQA'
    (map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hQc := hQ.isCartier hL
  have hR := isPullback_comapDomain (Z.homOfLE (g.preimage_mono h)) hQc
  have hT' := Divisor.IsPullback.comp hL hQ hR
    (map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hT'' := Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom
    (homOfLE_comp_morphismRestrict g h)
    (hB' := fun W => map_componentGenericPoint_notMem_supp_of_isDominant _ L W) hT'
  have e := Divisor.IsPullback.eq hL hT hT''
  rw [e]
  change Q.coeff (OpenWeilRestriction.primeDivisorMap (Z.homOfLE (g.preimage_mono h)) EA) = _
  rw [hE]

/-- Restricting to a smaller open is restricting along the inclusion. -/
private theorem restrictOpen_eq_comapLE {Y : Scheme.{u}} (D : Divisor Y) {A B : Y.Opens}
    (h : A ≤ B) :
    DivisorWithCoeffs.restrictOpen A D = comapLE h (DivisorWithCoeffs.restrictOpen B D) := by
  refine Finsupp.ext fun W' => ?_
  change D (OpenWeilRestriction.primeDivisorMap A.ι W') =
    D (OpenWeilRestriction.primeDivisorMap B.ι
      (OpenWeilRestriction.primeDivisorMap (Y.homOfLE h) W'))
  rw [← pdm_comp]
  exact congrArg D (pdm_congr (by rw [Scheme.homOfLE_ι]) W')

/-- A presentation of `K|_B + D` as a combination of Cartier divisors restricts to a presentation
of `K|_A + D|_A`. -/
private theorem restrict_presentation {X : Scheme.{u}} {A B : X.Opens} (h : A ≤ B)
    (K : Divisor X) {D : RDivisor B} {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor B}
    (hsum : Divisor.toRDivisor (K.restrictOpen B) + D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    Divisor.toRDivisor (K.restrictOpen A) + comapLE h D =
      ∑ j, r j • Divisor.toRDivisor (comapLE h (L j)) := by
  ext P
  have key := congrArg (fun G : RDivisor B =>
    G.coeff (OpenWeilRestriction.primeDivisorMap (X.homOfLE h) P)) hsum
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
    coeff_sum_smul_toRDivisor] at key
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
    coeff_sum_smul_toRDivisor]
  rw [restrictOpen_eq_comapLE K h]
  exact key

end Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

open Helpers_lem_bcv_model_dlt_lc
open scoped WithZero

/-- A valuation is determined by its restriction along a surjective ring homomorphism. -/
private theorem valuation_eq_of_comap_eq {K L : Type*} [Field K] [Field L] {φ : K →+* L}
    (hφ : Function.Surjective φ) {v w : Valuation L ℤᵐ⁰} (h : v.comap φ = w.comap φ) : v = w := by
  ext x
  obtain ⟨y, rfl⟩ := hφ x
  exact congrArg (fun u : Valuation K ℤᵐ⁰ => u y) h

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
private theorem valuation_eq_comap_restrict (D : DivisorOver k sX) (U : X.Opens) [Nonempty U]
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
  have := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap]
  rfl

/-- **A discrepancy of a divisor over `X` computed over an open subscheme.** Let `(Y, f, E)` be a
divisor over `X` with `f(η_E) ∈ U`, and `E'` the prime divisor `E ∩ f⁻¹(U)` of `f⁻¹(U)`. For a
presentation `div(ω|_U) + D_U = ∑ r_j L_j` on `U`, with pull-backs `Q_j` of `L_j` along `f ∣_ U`,
the number `ord_E(f^*ω) - ∑ r_j coeff_{E'}(Q_j)` is the discrepancy of `(f⁻¹(U), f ∣_ U, E')`
over `U` computed with these choices. -/
private theorem isDiscrepancyWith_restrict [PerfectField k] (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (U : X.Opens) [Nonempty U] [CompactSpace U]
    (E : ProperDivisorOver k sX) [IsIntegral E.Y] [IsLocallyNoetherian E.Y] [IsNormal E.Y]
    (hY : IsNormalVariety k ((E.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (E.f ∣_ U)) (hp : IsProper (E.f ∣_ U))
    (E' : Mori.PrimeDivisor (E.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (E.f ⁻¹ᵁ U).ι E' = E.E)
    {ω : RationalPluriForms sX n 1} (hω0 : ω ≠ 0) {D_U : RDivisor U} {m : ℕ} {r : Fin m → ℝ}
    {L : Fin m → Divisor U} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX U.ι ω)) + D_U =
      ∑ j, r j • Divisor.toRDivisor (L j))
    {Q : Fin m → Divisor (E.f ⁻¹ᵁ U)}
    (hQ : ∀ j, ∃ hB : ∀ Z : irreducibleComponents (E.f ⁻¹ᵁ U),
        (E.f ∣_ U) (componentGenericPoint _ Z) ∉ (L j).supp,
      (L j).IsPullback (E.f ∣_ U) hB (Q j)) :
    IsDiscrepancyWith (U.ι ≫ sX) n D_U (pullbackRationalPluriForms sX U.ι ω) r L
      (ProperDivisorOver.mk ⟨_, E.f ∣_ U, hY, hf, E'⟩ hp)
      ((E.toDivisorOver.ordPullback ω : ℝ) - ∑ j, r j * (Q j).coeff E') := by
  haveI := isDominant_ι_of_nonempty U
  have hnU : topologicalKrullDim U = n := (topologicalKrullDim_opens_eq hX U).trans hn
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hω0U : pullbackRationalPluriForms sX U.ι ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero U.ι (functionFieldMap_ι_bijective U) hd hω0
  refine ⟨hX.restrictOpen U, hnU, hω0U, hLc, hsum, Q, hQ, ?_⟩
  rw [ordPullback_pullback_ι hX hn E.toDivisorOver U hY hf E' hE' ω]

/-- **The prime divisor over an open subscheme.** -/
private theorem exists_restrict_data (E : ProperDivisorOver k sX) (U : X.Opens)
    (hEU : E.f E.E.genericPoint ∈ U) :
    ∃ (hY : IsNormalVariety k ((E.f ∣_ U) ≫ U.ι ≫ sX))
      (hf : IsBirationalMorphism (E.f ∣_ U)) (hp : IsProper (E.f ∣_ U))
      (E' : Mori.PrimeDivisor (E.f ⁻¹ᵁ U).toScheme),
      OpenWeilRestriction.primeDivisorMap (E.f ⁻¹ᵁ U).ι E' = E.E := by
  refine ProperDivisorOver.exists_restrictOpen E U ⟨E.f E.E.genericPoint, ?_, hEU⟩
  rw [E.center_eq_toDivisorOver_center, Mori.DivisorOver.center_eq_closure_genericPoint]
  exact subset_closure rfl

/-- Sub-lc over the base passes to smaller opens: if `(X, D)` is sub-lc over `U` and `U' ≤ U`
with `f⁻¹(U')` non-empty, then `(X, D|_{f⁻¹(U')})` is sub-lc over `U'`. -/
@[mmp "lem_cbf_threshold_local_sub_lc_shrink"]
public theorem IsSubLcOver.restrict_of_le [PerfectField k] {Y : Scheme.{u}} {f : X ⟶ Y}
    {U U' : Y.Opens} (hUU' : U' ≤ U) [Nonempty (f ⁻¹ᵁ U')] {n : ℕ} {K : Divisor X}
    {D : RDivisor (f ⁻¹ᵁ U)} :
    haveI : Nonempty (f ⁻¹ᵁ U) :=
      Nonempty.map (fun x : f ⁻¹ᵁ U' => (⟨x.1, hUU' x.2⟩ : f ⁻¹ᵁ U)) ‹_›
    IsSubLcOver sX f U n K D →
      IsSubLcOver sX f U' n K
        (Finsupp.comapDomain
          (OpenWeilRestriction.primeDivisorMap (X.homOfLE (f.preimage_mono hUU'))) D
          (OpenWeilRestriction.primeDivisorMap_injective
            (X.homOfLE (f.preimage_mono hUU'))).injOn) := by
  intro hsub
  haveI hNB : Nonempty (f ⁻¹ᵁ U) :=
    Nonempty.map (fun x : f ⁻¹ᵁ U' => (⟨x.1, hUU' x.2⟩ : f ⁻¹ᵁ U)) ‹_›
  haveI : IsNoetherian X := {}
  haveI hCB : CompactSpace (f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI hCA : CompactSpace (f ⁻¹ᵁ U') :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have h : f ⁻¹ᵁ U' ≤ f ⁻¹ᵁ U := f.preimage_mono hUU'
  unfold IsSubLcOver at hsub ⊢
  obtain ⟨hX, hK, ⟨m, r, L, hLc, hsum⟩, hall⟩ := hsub
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  obtain rfl : divisorOfForm ω = K := DivisorWithCoeffs.ext' fun Γ => by
    rw [coeff_divisorOfForm, hω]
  have hn := hK.topologicalKrullDim_eq
  have hsum' : Divisor.toRDivisor ((divisorOfForm ω).restrictOpen (f ⁻¹ᵁ U)) + D =
      ∑ j, r j • Divisor.toRDivisor (L j) := hsum
  have hsumA := restrict_presentation h (divisorOfForm ω) hsum'
  have hLcA : ∀ j, Divisor.IsCartier (comapLE h (L j)) := fun j => by
    haveI : IsDominant (X.homOfLE h) :=
      MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
    exact isCartier_comapDomain (X.homOfLE h) (hLc j)
  refine ⟨hX, hK, ⟨m, r, fun j => comapLE h (L j), hLcA, hsumA⟩, ?_⟩
  intro E hEA F' hF' b hb
  have hEB : E.f E.E.genericPoint ∈ f ⁻¹ᵁ U := h hEA
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have := E.isProper
  have : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  have hωB := divisorOfForm_pullback_ι (f ⁻¹ᵁ U) hn ω
  have hωA := divisorOfForm_pullback_ι (f ⁻¹ᵁ U') hn ω
  haveI := isDominant_ι_of_nonempty (f ⁻¹ᵁ U)
  haveI := isDominant_ι_of_nonempty (f ⁻¹ᵁ U')
  obtain ⟨hYB, hfB, hpB, EB, hEB'⟩ := exists_restrict_data E (f ⁻¹ᵁ U) hEB
  obtain ⟨hYA, hfA, hpA, EA, hEA'⟩ := exists_restrict_data E (f ⁻¹ᵁ U') hEA
  haveI : IsDominant (E.f ∣_ f ⁻¹ᵁ U) := hfB.isDominant
  haveI : IsDominant (E.f ∣_ f ⁻¹ᵁ U') := hfA.isDominant
  haveI : Nonempty (E.f ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨⟨E.E.genericPoint, hEB⟩⟩
  haveI : Nonempty (E.f ⁻¹ᵁ (f ⁻¹ᵁ U')) := ⟨⟨E.E.genericPoint, hEA⟩⟩
  haveI : IsNoetherian E.Y := {}
  haveI : CompactSpace (E.f ⁻¹ᵁ (f ⁻¹ᵁ U)) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : CompactSpace (E.f ⁻¹ᵁ (f ⁻¹ᵁ U')) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  choose QB hQB using fun j =>
    MMP.Threefold.Bridges.exists_isPullback_of_isDominant (E.f ∣_ f ⁻¹ᵁ U) (hLc j)
  choose QA hQA using fun j =>
    MMP.Threefold.Bridges.exists_isPullback_of_isDominant (E.f ∣_ f ⁻¹ᵁ U') (hLcA j)
  have hwB := isDiscrepancyWith_restrict hX hn (f ⁻¹ᵁ U) E hYB hfB hpB EB hEB' hω0 hLc
    (by rw [hωB]; exact hsum') (fun j => ⟨_, hQB j⟩)
  have hwA := isDiscrepancyWith_restrict hX hn (f ⁻¹ᵁ U') E hYA hfA hpA EA hEA' hω0 hLcA
    (by rw [hωA]; exact hsumA) (fun j => ⟨_, hQA j⟩)
  have hpdm : OpenWeilRestriction.primeDivisorMap (E.Y.homOfLE (E.f.preimage_mono h)) EA = EB := by
    refine OpenWeilRestriction.primeDivisorMap_injective (E.f ⁻¹ᵁ (f ⁻¹ᵁ U)).ι ?_
    rw [← pdm_comp, hEB', ← hEA']
    exact pdm_congr (Scheme.homOfLE_ι _ _) EA
  have hcoeff : ∀ j, (QA j).coeff EA = (QB j).coeff EB := fun j =>
    coeff_eq_of_isPullback_restrict E.f h (hLc j) (hQB j) (hQA j) EA EB hpdm
  simp only [hcoeff] at hwA
  have hdiscB : IsDiscrepancy ((f ⁻¹ᵁ U).ι ≫ sX) n
      (DivisorWithCoeffs.restrictOpen (f ⁻¹ᵁ U) (divisorOfForm ω)) D
      (ProperDivisorOver.mk ⟨_, E.f ∣_ f ⁻¹ᵁ U, hYB, hfB, EB⟩ hpB).valuation
      ((E.toDivisorOver.ordPullback ω : ℝ) - ∑ j, r j * (QB j).coeff EB) :=
    ⟨hK.restrictOpen hX _, ⟨m, r, L, hLc, hsum⟩, hasNonemptyCenter_valuation _, _, _, m, r, L,
      rfl, hωB, hwB⟩
  have hdiscA : IsDiscrepancy ((f ⁻¹ᵁ U').ι ≫ sX) n
      (DivisorWithCoeffs.restrictOpen (f ⁻¹ᵁ U') (divisorOfForm ω)) (comapLE h D)
      (ProperDivisorOver.mk ⟨_, E.f ∣_ f ⁻¹ᵁ U', hYA, hfA, EA⟩ hpA).valuation
      ((E.toDivisorOver.ordPullback ω : ℝ) - ∑ j, r j * (QB j).coeff EB) :=
    ⟨hK.restrictOpen hX _, ⟨m, r, fun j => comapLE h (L j), hLcA, hsumA⟩,
      hasNonemptyCenter_valuation _, _, _, m, r, fun j => comapLE h (L j), rfl, hωA, hwA⟩
  have hFB := (valuation_eq_comap_restrict E.toDivisorOver (f ⁻¹ᵁ U) hYB hfB EB hEB').symm
  have hFA := (valuation_eq_comap_restrict E.toDivisorOver (f ⁻¹ᵁ U') hYA hfA EA hEA').symm
  have h0 := hall E hEB _ hFB _ ⟨_, hdiscB, rfl⟩
  have hF'eq : F' = (ProperDivisorOver.mk ⟨_, E.f ∣_ f ⁻¹ᵁ U', hYA, hfA, EA⟩ hpA).valuation :=
    valuation_eq_of_comap_eq (functionFieldMap_ι_bijective (f ⁻¹ᵁ U')).2 (hF'.trans hFA.symm)
  obtain ⟨a', ha', rfl⟩ := hb
  rw [hF'eq] at ha'
  rw [IsDiscrepancy.eq ha' hdiscA]
  exact h0

end MMP.Flips
