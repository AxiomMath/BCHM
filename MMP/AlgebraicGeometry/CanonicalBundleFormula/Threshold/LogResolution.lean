module
public import MMP.AlgebraicGeometry.FunctionField.ProperModelDivisorTransfer
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackAffine
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOver

/-!
# The threshold over a prime divisor on a log resolution

Let `f : X ⟶ Y` be a dominant morphism from a normal variety `X` over a perfect field `k` to an
integral, locally Noetherian, normal scheme `Y`, let `K_X = div_X(Ω)` for a nonzero rational top
form `Ω`, `B` an `ℝ`-divisor on `X` with `K_X + B` `ℝ`-Cartier, and `P` a prime divisor of `Y`.
Let `U₀ ⊆ Y` be open with `η_P ∈ U₀` such that `P₀ = P ∩ U₀` is Cartier, let `μ : X̃ ⟶ X` be
a proper birational morphism from a smooth variety, `h = f ∘ μ`, `B̃` the `ℝ`-divisor with
`div_{X̃}(μ^*Ω) + B̃ = μ^*(K_X + B)`, and `G` an snc divisor on `h⁻¹(U₀)` containing the supports
of `B̃|_{h⁻¹(U₀)}` and of `h^*P₀`. For the components `E` of `G` with `h(η_E) ∈ {η_Y, η_P}` write
`β_E = coeff_E(B̃)` and `m_E = coeff_E(h^*P₀)`. Then, for a real number `t`, there is an open
`U ∋ η_P` with `f⁻¹(U)` non-empty, `P|_U` Cartier and `(X, B|_{f⁻¹(U)} + t f^*P_U)` sub-lc over `U`
if and only if `β_E + t m_E ≤ 1` for every such `E`.

## Main results

* `exists_isSubLcOver_add_smul_iff_of_isSNCDivisor`: whether `t` lies in the set whose supremum is
  `lcThresholdOver` is read off the coefficients of `B̃` and `h^*P₀` along the components of `G`
  over `η_Y` and `η_P`.

## Implementation notes

* Membership of `t` in the set whose supremum `lcThresholdOver` takes is written out as in that
  definition: an open `U ∋ η_P` with `f⁻¹(U)` non-empty on which `P|_U` is Cartier, and a pull-back
  `f^*P_U` with `(X, B|_{f⁻¹(U)} + t f^*P_U)` sub-lc over `U`.
* The Cartier divisor `P₀` is a Cartier Weil divisor on the open subscheme `U₀`, equal to the
  restriction of `P` (the divisor `Finsupp.single P 1`) to `U₀`. The preimage `h⁻¹(U₀)` is the
  open subscheme `(μ ≫ f) ⁻¹ᵁ U₀` of `X̃`, a `k`-scheme through its inclusion followed by
  `μ ≫ s_X`, and `h^*P₀` is its pull-back (`Mori.Divisor.IsPullback`) along `(μ ≫ f) ∣_ U₀`.
* The divisor `B̃` is given by the `ℝ`-Cartier pull-back relation
  `div_{X̃}(μ^*Ω) + B̃ = μ^*(div_X(Ω) + B)` (`IsRCartierPullback`), and its restriction to
  `h⁻¹(U₀)` is `Mori.DivisorWithCoeffs.restrictOpen`.
* The condition `h(η_E) ∈ {η_Y, η_P}` on a component `E` of `G` is read on the generic point of
  `E` in `h⁻¹(U₀)`, mapped to `Y`.
* [FujinoMori2000] works over `ℂ` with `f` proper and surjective. The argument uses only that `k`
  is perfect (log discrepancies are then well defined and given by the snc formula) and that `f` is
  dominant (so that `f⁻¹(U)` is non-empty and its generic point lies off `P`); `Y` is any
  integral, locally Noetherian, normal scheme.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

open scoped WithZero

section Aux

/-- An open subscheme of a compact locally Noetherian scheme is compact. -/
private instance compactSpace_opens_of_compactSpace {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    [CompactSpace Z] (V : Z.Opens) : CompactSpace V := by
  haveI : IsNoetherian Z := {}
  exact isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)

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

/-- Generizations of the generic point of a prime divisor. -/
private theorem eq_or_eq_genericPoint_of_specializes {Y : Scheme.{u}} [IsIntegral Y]
    (P : AlgebraicGeometry.PrimeDivisor Y) (y : Y) (h : y ⤳ (P.genericPoint : Y)) :
    y = P.genericPoint ∨ y = genericPoint Y := by
  by_contra hcon
  rw [not_or] at hcon
  have h1 : (P.genericPoint : Y) < y := by
    rw [lt_iff_le_not_ge]
    refine ⟨Scheme.le_iff_specializes.2 h, fun hle => hcon.1 ?_⟩
    exact ((Scheme.le_iff_specializes.1 hle).antisymm h).eq.symm
  have h2 : y < (genericPoint Y : Y) := by
    rw [lt_iff_le_not_ge]
    refine ⟨Scheme.le_iff_specializes.2 ((genericPoint_spec Y).specializes trivial),
      fun hle => hcon.2 ?_⟩
    exact (((genericPoint_spec Y).specializes trivial).antisymm
      (Scheme.le_iff_specializes.1 hle)).eq.symm
  have h3 := Order.coheight_add_one_le h1
  have h4 := Order.coheight_add_one_le h2
  have h5 := P.coheight_genericPoint
  rw [h5] at h3
  have h6 : (1 : ℕ∞) ≤ Order.coheight y := le_trans (le_add_self) h4
  have h7 : (1 : ℕ∞) + 1 ≤ Order.coheight y + 1 := by gcongr
  have : (1 : ℕ∞) + 1 ≤ 1 := le_trans h7 h3
  have : (2 : ℕ∞) ≤ 1 := by simpa [one_add_one_eq_two] using this
  exact absurd this (by decide)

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

/-- A point of an open subscheme which is closed in the open subscheme is closed in the scheme,
for schemes locally of finite type over a field. -/
private theorem isClosed_singleton_of_isOpenImmersion {k : Type u} [Field k] {Y W : Scheme.{u}}
    (sX : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sX] (j : W ⟶ Y) [IsOpenImmersion j] {x : W}
    (hx : IsClosed ({x} : Set W)) : IsClosed ({j x} : Set Y) := by
  have := LocallyOfFiniteType.jacobsonSpace sX
  refine isClosed_singleton_of_isLocallyClosed_singleton ?_
  have h1 : ({j x} : Set Y) = j '' {x} := by simp
  rw [h1]
  exact (hx.isLocallyClosed).image j.isOpenEmbedding.toIsInducing
    j.isOpenEmbedding.isOpen_range.isLocallyClosed

/-- The restriction of a (reduced) snc divisor along an open immersion is snc. -/
private theorem isSNCDivisor_comapDomain {k : Type u} [Field k] {Y W : Scheme.{u}}
    (sX : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sX] (j : W ⟶ Y) [IsOpenImmersion j]
    {S : Divisor Y} (hS : IsSNCDivisor sX S) :
    IsSNCDivisor (j ≫ sX) (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) S
      (OpenWeilRestriction.primeDivisorMap_injective j).injOn : Divisor W) := by
  refine ⟨fun E => hS.1 _, fun E hE => ?_, fun p hp => ?_⟩
  · have hE' : OpenWeilRestriction.primeDivisorMap j E ∈ S.support := by
      rw [Finsupp.mem_support_iff] at hE ⊢
      exact hE
    have hsm := hS.2.1 _ hE'
    have : LocallyOfFinitePresentation
        ((OpenWeilRestriction.primeDivisorMap j E).idealSheaf.subschemeι ≫ sX) :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType
        (f := (OpenWeilRestriction.primeDivisorMap j E).idealSheaf.subschemeι ≫ sX)).mpr
        inferInstance
    refine (MMP.Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff j sX
      (OpenWeilRestriction.primeDivisorMap j E).idealSheaf E.idealSheaf
      (MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap j E)).mpr ?_
    intro z _
    have h1 : z ∈ smoothLocus
        ((OpenWeilRestriction.primeDivisorMap j E).idealSheaf.subschemeι ≫ sX) := by
      rw [hsm]; trivial
    rwa [smoothLocus_eq_smoothLocus] at h1
  · exact (MMP.Threefold.Mori.OpenRestriction.sncStalk_restrict_iff j S p).mpr
      (hS.2.2 _ (isClosed_singleton_of_isOpenImmersion sX j hp))

end Aux

section Abstract

variable {k : Type u} [Field k] [PerfectField k] {V V' : Scheme.{u}} {sV : V ⟶ Spec (.of k)}
  [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] [LocallyOfFiniteType sV]

/-- **Non-negativity of log discrepancies from a model.** Let `g : V' ⟶ V` be a proper birational
morphism of normal varieties with a crepant pull-back `D'` of `D_V`. If every log discrepancy
over `(V', D')` is non-negative, so is every log discrepancy over `(V, D_V)`. -/
private theorem logDiscrepancy_nonneg_of_model (hV : IsNormalVariety k sV) {n : ℕ}
    {ω : RationalPluriForms sV n 1} (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sV n)
    {D_V : RDivisor V} (hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D_V))
    (g : V' ⟶ V) [IsProper g] (hY : IsNormalVariety k (g ≫ sV)) (hg : IsBirationalMorphism g)
    [IsIntegral V'] [IsLocallyNoetherian V'] [IsNormal V'] [CompactSpace V']
    [LocallyOfFiniteType (g ≫ sV)] {D' : RDivisor V'}
    (hDY : haveI : IsDominant g := hg.isDominant
      IsRCartierPullback g (Divisor.toRDivisor (divisorOfForm ω) + D_V)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sV g ω)) + D'))
    (hKY : haveI : IsDominant g := hg.isDominant
      (divisorOfForm (pullbackRationalPluriForms sV g ω)).IsCanonicalDivisor (g ≫ sV) n)
    (hnn : haveI : IsDominant g := hg.isDominant
      ∀ (ν : ProperDivisorOver k (g ≫ sV)) (b : ℝ),
        IsLogDiscrepancy (g ≫ sV) n (divisorOfForm (pullbackRationalPluriForms sV g ω)) D'
          ν.valuation b → 0 ≤ b)
    (F : Valuation V.functionField ℤᵐ⁰) (b : ℝ)
    (hb : IsLogDiscrepancy sV n (divisorOfForm ω) D_V F b) : 0 ≤ b := by
  haveI : IsDominant g := hg.isDominant
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨-, -, -, Ev, -, -, -, -, hEvF, -, -⟩ := id ha
  haveI : AlgebraicGeometry.IsVariety k (g ≫ sV) := hY.1
  letI := functionFieldAlgebra (g ≫ sV)
  letI := functionFieldAlgebra sV
  let ψ : V'.functionField ≃ₐ[k] V.functionField :=
    (functionFieldAlgEquiv sV g hg.functionFieldMap_bijective).symm
  have hψ : (ψ : V'.functionField →+* V.functionField).comp (functionFieldMap g) =
      functionFieldMap (𝟙 V) := by
    ext x
    simp only [RingHom.comp_apply, functionFieldMap_id_apply]
    exact (functionFieldAlgEquiv sV g hg.functionFieldMap_bijective).symm_apply_apply x
  obtain ⟨D'', hD''v, -⟩ := ProperDivisorOver.exists_valuation_eq_comap_of_isProper (𝟙 V) g ψ hψ
    Ev
  have hF : F = D''.valuation.comap (functionFieldMap g) := by
    rw [← hEvF, hD''v]
    ext x
    change Ev.valuation x = Ev.valuation (ψ (functionFieldMap g x))
    rw [show ψ (functionFieldMap g x) = x from
      (functionFieldAlgEquiv sV g hg.functionFieldMap_bijective).symm_apply_apply x]
  rw [hF] at ha
  have := (isDiscrepancy_comap_functionFieldMap_iff hV hω hK hKD g hY hg hDY hKY D'' a).1 ha
  exact hnn D'' (1 + a) ⟨a, this, rfl⟩

/-- **The discrepancy of a prime divisor of a model.** In the situation of
`logDiscrepancy_nonneg_of_model`, the discrepancy of the divisor of `k(V)` given by a prime divisor
`E''` of `V'` is `-coeff_{E''}(D')`. -/
private theorem isDiscrepancy_primeDivisor_of_model (hV : IsNormalVariety k sV) {n : ℕ}
    {ω : RationalPluriForms sV n 1} (hω : ω ≠ 0) (hK : (divisorOfForm ω).IsCanonicalDivisor sV n)
    {D_V : RDivisor V} (hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D_V))
    (g : V' ⟶ V) [IsProper g] (hY : IsNormalVariety k (g ≫ sV)) (hg : IsBirationalMorphism g)
    [IsIntegral V'] [IsLocallyNoetherian V'] [IsNormal V'] [CompactSpace V']
    [LocallyOfFiniteType (g ≫ sV)] {D' : RDivisor V'}
    (hDY : haveI : IsDominant g := hg.isDominant
      IsRCartierPullback g (Divisor.toRDivisor (divisorOfForm ω) + D_V)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sV g ω)) + D'))
    (hKY : haveI : IsDominant g := hg.isDominant
      (divisorOfForm (pullbackRationalPluriForms sV g ω)).IsCanonicalDivisor (g ≫ sV) n)
    (E'' : Mori.PrimeDivisor V') :
    haveI : IsDominant g := hg.isDominant
    IsDiscrepancy sV n (divisorOfForm ω) D_V
      (E''.divisorialValuation.comap (functionFieldMap g)) (-D'.coeff E'') := by
  haveI : IsDominant g := hg.isDominant
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sV)
    hK.topologicalKrullDim_eq
  have hω' : pullbackRationalPluriForms sV g ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero g
      hg.functionFieldMap_bijective hd hω
  have hKD' : IsCartierCombination (Divisor.toRDivisor
      (divisorOfForm (pullbackRationalPluriForms sV g ω)) + D') :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hDY).2
  have h1 := isDiscrepancy_divisorialValuation hY (pullbackRationalPluriForms sV g ω) hω' hKY
    hKD' E''
  let E : ProperDivisorOver k (g ≫ sV) :=
    ⟨DivisorOver.ofPrimeDivisor k hY E'', (inferInstance : IsProper (𝟙 V'))⟩
  have hval : E.valuation = E''.divisorialValuation := Valuation.ext fun x => by
    change E''.divisorialValuation (functionFieldMap (𝟙 V') x) = _
    rw [functionFieldMap_id_apply]
  have h2 := (isDiscrepancy_comap_functionFieldMap_iff hV hω hK hKD g hY hg hDY hKY E
    (-D'.coeff E'')).2 (by rw [hval]; exact h1)
  rw [hval] at h2
  exact h2

/-- **Non-negativity of log discrepancies over an snc boundary.** On a smooth variety `Y` over a
perfect field, with an snc divisor `S` containing the support of `B` and `B.coeff P ≤ 1` along
`S`, every log discrepancy of a divisor over `Y` is non-negative. -/
private theorem logDiscrepancy_nonneg_of_isSNCDivisor {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k))
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hY : Mori.IsVariety k sY) (hsm : IsSmoothScheme sY) {S : Divisor Y} (hS : IsSNCDivisor sY S)
    {B : RDivisor Y} (hBS : ∀ P, B.coeff P ≠ 0 → P ∈ S.support)
    (hB1 : ∀ P ∈ S.support, B.coeff P ≤ 1) (ν : ProperDivisorOver k sY) {d : ℕ} {K : Divisor Y}
    {b : ℝ} (hb : IsLogDiscrepancy sY d K B ν.valuation b) : 0 ≤ b := by
  obtain ⟨l, n, hl, -⟩ := exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sY hY hsm hS hBS ν hb
  rw [hl]
  refine add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun P hP => ?_)
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hB1 P hP))

end Abstract

section Concrete

/-- The preimage of a nonempty open under a dominant morphism is nonempty. -/
private theorem nonempty_preimage_of_isDominant {A B : Scheme.{u}} (g : A ⟶ B) [IsDominant g]
    (V : B.Opens) [hV : Nonempty V] : Nonempty (g ⁻¹ᵁ V) := by
  obtain ⟨x, hx⟩ := (inferInstance : IsDominant g).denseRange.exists_mem_open V.isOpen
    ⟨_, (Classical.arbitrary V).2⟩
  exact ⟨⟨x, hx⟩⟩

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

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']

/-- The dimension of a variety birational to a variety of dimension `n` is `n`. -/
private theorem topologicalKrullDim_eq_of_birational (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (μ : X' ⟶ X) (hμ : IsBirationalMorphism μ)
    (hX' : IsNormalVariety k (μ ≫ sX)) : topologicalKrullDim X' = n := by
  haveI := hX.1
  haveI := hX'.1
  exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (μ ≫ sX) hμ).symm.trans
    hn

/-- The composite `μ ∣_ V ≫ V.ι ≫ s_X` is locally of finite type if `μ ≫ s_X` is. -/
private theorem locallyOfFiniteType_morphismRestrict_comp (μ : X' ⟶ X) (V : X.Opens)
    [LocallyOfFiniteType (μ ≫ sX)] : LocallyOfFiniteType (μ ∣_ V ≫ V.ι ≫ sX) := by
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  infer_instance

/-- The divisor of the pull-back along `μ ∣_ V` of the restriction of a form to `V` is the
restriction of the divisor of its pull-back along `μ`. -/
private theorem divisorOfForm_pullback_restrict (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (Ω : RationalPluriForms sX n 1) (μ : X' ⟶ X)
    (hμ : IsBirationalMorphism μ) (hX' : IsNormalVariety k (μ ≫ sX))
    [LocallyOfFiniteType (μ ≫ sX)] [CompactSpace X'] (V : X.Opens) [Nonempty V] [CompactSpace V]
    [Nonempty (μ ⁻¹ᵁ V)] [CompactSpace (μ ⁻¹ᵁ V)] :
    haveI : IsDominant μ := hμ.isDominant
    haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
    haveI : IsDominant (μ ∣_ V) := isDominant_morphismRestrict μ V
    haveI : LocallyOfFiniteType (μ ∣_ V ≫ V.ι ≫ sX) :=
      locallyOfFiniteType_morphismRestrict_comp μ V
    divisorOfForm (pullbackRationalPluriForms (V.ι ≫ sX) (μ ∣_ V)
      (pullbackRationalPluriForms sX V.ι Ω)) =
        (divisorOfForm (pullbackRationalPluriForms sX μ Ω)).restrictOpen (μ ⁻¹ᵁ V) := by
  haveI : IsDominant μ := hμ.isDominant
  haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  haveI : IsDominant (μ ∣_ V) := isDominant_morphismRestrict μ V
  haveI : IsDominant (μ ⁻¹ᵁ V).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : LocallyOfFiniteType (μ ∣_ V ≫ V.ι ≫ sX) := locallyOfFiniteType_morphismRestrict_comp μ V
  haveI : LocallyOfFiniteType (V.ι ≫ sX) := inferInstance
  have hn' := topologicalKrullDim_eq_of_birational hX hn μ hμ hX'
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hbijμ := hμ.functionFieldMap_bijective
  have hbijV := Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective V
  have hbijV' := Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective (μ ⁻¹ᵁ V)
  have hbijr := (MMP.Mori.isBirationalMorphism_morphismRestrict hμ V).functionFieldMap_bijective
  rw [← Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι (sX := μ ≫ sX) (μ ⁻¹ᵁ V) hn'
    (pullbackRationalPluriForms sX μ Ω)]
  ext E
  rw [coeff_divisorOfForm, coeff_divisorOfForm]
  rw [Helpers_lem_bcv_model_dlt_lc.ordForm_pullback_pullback V.ι (μ ∣_ V)
    ((μ ⁻¹ᵁ V).ι ≫ μ) (morphismRestrict_ι μ V) hbijV hbijr hd E Ω,
    Helpers_lem_bcv_model_dlt_lc.ordForm_pullback_pullback μ (μ ⁻¹ᵁ V).ι ((μ ⁻¹ᵁ V).ι ≫ μ) rfl
    hbijμ hbijV' hd E Ω]

/-- The pull-back of an `ℝ`-Cartier divisor along `p` restricts to the pull-back along the
restriction of `p` over an open subset. -/
private theorem isRCartierPullback_morphismRestrict {W Z : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    [CompactSpace W] [CompactSpace Z] {p : W ⟶ Z} [IsDominant p] (S : Z.Opens) [Nonempty S]
    [CompactSpace S] [Nonempty (p ⁻¹ᵁ S)] [CompactSpace (p ⁻¹ᵁ S)] {D : RDivisor Z}
    {G : RDivisor W} (hG : MMP.Flips.IsRCartierPullback p D G) :
    MMP.Flips.IsRCartierPullback (p ∣_ S) (DivisorWithCoeffs.restrictOpen S D)
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G) := by
  haveI : IsDominant S.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty S
  haveI : IsDominant (p ⁻¹ᵁ S).ι :=
    Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (p ⁻¹ᵁ S)
  haveI : IsDominant (p ∣_ S) := isDominant_morphismRestrict p S
  obtain ⟨hDcc, hGcc⟩ :=
    Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hG
  have hres := Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen S hDcc
  have hresW :=
    Helpers_lem_bqp_exceptional_contracted.isRCartierPullback_restrictOpen (p ⁻¹ᵁ S) hGcc
  obtain ⟨Gp, hGp, -⟩ := MMP.Flips.existsUnique_isRCartierPullback (p ∣_ S)
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hres).2
  have h1 : MMP.Flips.IsRCartierPullback ((p ∣_ S) ≫ S.ι) D Gp :=
    (MMP.Flips.IsRCartierPullback.comp_iff hres).mpr hGp
  have h2 : MMP.Flips.IsRCartierPullback ((p ⁻¹ᵁ S).ι ≫ p) D
      (DivisorWithCoeffs.restrictOpen (p ⁻¹ᵁ S) G) :=
    (MMP.Flips.IsRCartierPullback.comp_iff hG).mpr hresW
  rw [morphismRestrict_ι] at h1
  rwa [MMP.Flips.IsRCartierPullback.eq _ h1 h2] at hGp

/-- A Cartier divisor and its pull-back form an `ℝ`-Cartier pull-back. -/
private theorem isRCartierPullback_toRDivisor_of_isPullback {A B : Scheme.{u}}
    [IsLocallyNoetherian A] [IsNormal A] [IsLocallyNoetherian B] [IsNormal B] {g : A ⟶ B}
    {L : Divisor B} (hL : L.IsCartier) {hB : ∀ Z : irreducibleComponents A,
      g (componentGenericPoint A Z) ∉ L.supp} {L' : Divisor A} (h : L.IsPullback g hB L') :
    IsRCartierPullback g (Divisor.toRDivisor L) (Divisor.toRDivisor L') :=
  ⟨1, fun _ => 1, fun _ => L, fun _ => L', fun _ => hL, by simp, fun _ => ⟨hB, h⟩, by simp⟩

/-- The restriction of a sum of a divisor and a prime-supported one. -/
private theorem restrictOpen_toRDivisor_add {Z : Scheme.{u}} (V : Z.Opens) (K : Divisor Z)
    (B : RDivisor Z) :
    DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor K + B) =
      Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen V K) + DivisorWithCoeffs.restrictOpen V B :=
  by
  ext E
  simp [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_add,
    Divisor.coeff_toRDivisor]

/-- **The crepant pull-back over an open subset.** Let `μ : X' ⟶ X` be a birational morphism with
`div(μ^*Ω) + B'` the `ℝ`-Cartier pull-back of `div(Ω) + B`, `V ⊆ X` open and `P'` a Cartier
divisor on `V`. Then the pull-back `Q` of `P'` along `μ ∣_ V` exists, and
`div((μ ∣_ V)^*Ω|_V) + B'|_{μ⁻¹V} + t Q` is the `ℝ`-Cartier pull-back of
`div(Ω|_V) + B|_V + t P'`. -/
private theorem exists_isRCartierPullback_restrict (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {Ω : RationalPluriForms sX n 1} (μ : X' ⟶ X)
    (hμ : IsBirationalMorphism μ) (hX' : IsNormalVariety k (μ ≫ sX))
    [LocallyOfFiniteType (μ ≫ sX)] [CompactSpace X'] {B : RDivisor X} {B' : RDivisor X'}
    (hRC : haveI : IsDominant μ := hμ.isDominant
      IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + B)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B'))
    (V : X.Opens) [Nonempty V] [CompactSpace V] [Nonempty (μ ⁻¹ᵁ V)] [CompactSpace (μ ⁻¹ᵁ V)]
    {P' : Divisor V} (hP' : P'.IsCartier) (t : ℝ) :
    haveI : IsDominant μ := hμ.isDominant
    haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
    haveI : IsDominant (μ ∣_ V) := isDominant_morphismRestrict μ V
    haveI : LocallyOfFiniteType (μ ∣_ V ≫ V.ι ≫ sX) :=
      locallyOfFiniteType_morphismRestrict_comp μ V
    ∃ (Q : Divisor (μ ⁻¹ᵁ V)) (hQ : ∀ Z : irreducibleComponents (μ ⁻¹ᵁ V),
        (μ ∣_ V) (componentGenericPoint _ Z) ∉ P'.supp),
      P'.IsPullback (μ ∣_ V) hQ Q ∧
      IsRCartierPullback (μ ∣_ V)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX V.ι Ω)) +
          (B.restrictOpen V + t • Divisor.toRDivisor P'))
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (V.ι ≫ sX) (μ ∣_ V)
          (pullbackRationalPluriForms sX V.ι Ω))) +
          (B'.restrictOpen (μ ⁻¹ᵁ V) + t • Divisor.toRDivisor Q)) := by
  haveI : IsDominant μ := hμ.isDominant
  haveI : IsDominant V.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty V
  haveI : IsDominant (μ ∣_ V) := isDominant_morphismRestrict μ V
  obtain ⟨Q, hQ⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant (μ ∣_ V) hP'
  refine ⟨Q, _, hQ, ?_⟩
  have h1 := isRCartierPullback_morphismRestrict V hRC
  have h2 := isRCartierPullback_toRDivisor_of_isPullback hP' hQ
  have h3 := h1.add_smul h2 t
  rw [restrictOpen_toRDivisor_add, restrictOpen_toRDivisor_add,
    Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι V hn Ω,
    divisorOfForm_pullback_restrict hX hn Ω μ hμ hX' V, add_assoc, add_assoc] at *
  exact h3

end Concrete

section Compare

/-- The restrictions of a morphism over nested opens commute with the inclusions. -/
private theorem homOfLE_comp_morphismRestrict {A B : Scheme.{u}} (g : A ⟶ B) {W U : B.Opens}
    (h : W ≤ U) :
    A.homOfLE (g.preimage_mono h) ≫ g ∣_ U = g ∣_ W ≫ B.homOfLE h := by
  rw [← cancel_mono U.ι]
  simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι]
  rw [← Category.assoc, Scheme.homOfLE_ι, ← morphismRestrict_ι]

variable {X Y X' : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [IsIntegral Y] [IsLocallyNoetherian Y]
  [IsNormal Y]

/-- **Comparison of pull-backs.** Let `D` be a divisor on `Y` and `U, U₀ ⊆ Y` open subsets on
which `D` restricts to Cartier divisors `D|_U`, `D|_{U₀}`, with pull-backs `P'` along `f ∣_ U`,
`Q` of `P'` along `μ ∣_ f⁻¹U`, and `P₀'` of `D|_{U₀}` along `(μ ≫ f) ∣_ U₀`. Then `Q` and `P₀'`
have the same coefficient along prime divisors `E''` and `E` of `(μ ≫ f)⁻¹ U` and `(μ ≫ f)⁻¹ U₀`
with the same closure in `X'`, provided the image of the generic point lies in a compact open
`W ⊆ U ∩ U₀`. -/
private theorem coeff_eq_of_isPullback (f : X ⟶ Y) [IsDominant f] (μ : X' ⟶ X) [IsDominant μ]
    [CompactSpace X'] (D : Divisor Y) (U U₀ W : Y.Opens) (hWU : W ≤ U) (hWU₀ : W ≤ U₀)
    [Nonempty W] [CompactSpace W] (hPc : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U D))
    (hPc₀ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U₀ D))
    {hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U), (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
      (DivisorWithCoeffs.restrictOpen U D).supp} {P' : Divisor (f ⁻¹ᵁ U)}
    (hP' : Divisor.IsPullback (f ∣_ U) (DivisorWithCoeffs.restrictOpen U D) hB P')
    {hQ : ∀ Z : irreducibleComponents (μ ⁻¹ᵁ (f ⁻¹ᵁ U)),
      (μ ∣_ (f ⁻¹ᵁ U)) (componentGenericPoint _ Z) ∉ P'.supp}
    {Q : Divisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))} (hQ' : P'.IsPullback (μ ∣_ (f ⁻¹ᵁ U)) hQ Q)
    {hB₀ : ∀ Z : irreducibleComponents ((μ ≫ f) ⁻¹ᵁ U₀),
      ((μ ≫ f) ∣_ U₀) (componentGenericPoint _ Z) ∉ (DivisorWithCoeffs.restrictOpen U₀ D).supp}
    {P₀' : Divisor ((μ ≫ f) ⁻¹ᵁ U₀)}
    (hP₀' : Divisor.IsPullback ((μ ≫ f) ∣_ U₀) (DivisorWithCoeffs.restrictOpen U₀ D) hB₀ P₀')
    (E'' : Mori.PrimeDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))) (E : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀))
    (hEE : OpenWeilRestriction.primeDivisorMap (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E'' =
      OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E)
    (hW : (μ ≫ f) ((μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint) ∈ W) :
    Q.coeff E'' = P₀'.coeff E := by
  haveI hNU : Nonempty U := ⟨⟨_, hWU (Classical.arbitrary W).2⟩⟩
  haveI hNU₀ : Nonempty U₀ := ⟨⟨_, hWU₀ (Classical.arbitrary W).2⟩⟩
  haveI hNV' : Nonempty (μ ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨E''.genericPoint⟩
  have hxM : (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint ∈ ((μ ≫ f) ⁻¹ᵁ W : X'.Opens) := hW
  haveI hNM : Nonempty ((μ ≫ f) ⁻¹ᵁ W) := ⟨⟨_, hxM⟩⟩
  haveI hNX0 : Nonempty ((μ ≫ f) ⁻¹ᵁ U₀) := ⟨E.genericPoint⟩
  haveI : IsNoetherian X' := {}
  haveI hCM : CompactSpace ((μ ≫ f) ⁻¹ᵁ W) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hm₁ : (μ ≫ f) ⁻¹ᵁ W ≤ μ ⁻¹ᵁ (f ⁻¹ᵁ U) := (μ ≫ f).preimage_mono hWU
  have hm₂ : (μ ≫ f) ⁻¹ᵁ W ≤ (μ ≫ f) ⁻¹ᵁ U₀ := (μ ≫ f).preimage_mono hWU₀
  have c1 : X'.homOfLE hm₁ ≫ ((μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ∣_ U)) =
      ((μ ≫ f) ∣_ W) ≫ Y.homOfLE hWU :=
    (congrArg (X'.homOfLE hm₁ ≫ ·)
      (morphismRestrict_comp μ f U).symm).trans (homOfLE_comp_morphismRestrict (μ ≫ f) hWU)
  have c2 : X'.homOfLE hm₂ ≫ ((μ ≫ f) ∣_ U₀) =
      ((μ ≫ f) ∣_ W) ≫ Y.homOfLE hWU₀ := homOfLE_comp_morphismRestrict (μ ≫ f) hWU₀
  have hRR : Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (Y.homOfLE hWU))
        (DivisorWithCoeffs.restrictOpen U D)
        (OpenWeilRestriction.primeDivisorMap_injective (Y.homOfLE hWU)).injOn =
      Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (Y.homOfLE hWU₀))
        (DivisorWithCoeffs.restrictOpen U₀ D)
        (OpenWeilRestriction.primeDivisorMap_injective (Y.homOfLE hWU₀)).injOn := by
    refine Finsupp.ext fun W' => ?_
    change D (OpenWeilRestriction.primeDivisorMap U.ι
        (OpenWeilRestriction.primeDivisorMap (Y.homOfLE hWU) W')) =
      D (OpenWeilRestriction.primeDivisorMap U₀.ι
        (OpenWeilRestriction.primeDivisorMap (Y.homOfLE hWU₀) W'))
    rw [← pdm_comp, ← pdm_comp]
    exact congrArg D (pdm_congr (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]) W')
  haveI hNV'' : Nonempty ((μ ≫ f) ⁻¹ᵁ U) := hNV'
  haveI hNfU : Nonempty (f ⁻¹ᵁ U) := ⟨⟨μ ((μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint), hWU hW⟩⟩
  haveI : IsDominant (μ ∣_ (f ⁻¹ᵁ U)) := isDominant_morphismRestrict μ (f ⁻¹ᵁ U)
  haveI : IsDominant (f ∣_ U) := isDominant_morphismRestrict f U
  haveI : IsDominant (Y.homOfLE hWU) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant (Y.homOfLE hWU₀) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant (X'.homOfLE hm₁) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant (X'.homOfLE hm₂) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant ((μ ≫ f) ∣_ W) := isDominant_morphismRestrict (μ ≫ f) W
  haveI : IsDominant ((μ ≫ f) ∣_ U₀) := isDominant_morphismRestrict (μ ≫ f) U₀
  have hP₁ := isPullback_comapDomain (Y.homOfLE hWU) hPc
  have hP₂ := isPullback_comapDomain (Y.homOfLE hWU₀) hPc₀
  rw [← hRR] at hP₂
  have hRc := isCartier_comapDomain (Y.homOfLE hWU) hPc
  obtain ⟨T, hT⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant ((μ ≫ f) ∣_ W) hRc
  have hT₁ := Divisor.IsPullback.comp hPc hP₁ hT
    (map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hT₂ := Divisor.IsPullback.comp hPc₀ hP₂ hT
    (map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hP'c := hP'.isCartier hPc
  have hQc := hQ'.isCartier hP'c
  have hP₀c := hP₀'.isCartier hPc₀
  have hQM := isPullback_comapDomain (X'.homOfLE hm₁) hQc
  have hP₀M := isPullback_comapDomain (X'.homOfLE hm₂) hP₀c
  have hQM' := Divisor.IsPullback.comp hPc
    (Divisor.IsPullback.comp hPc hP' hQ' (map_componentGenericPoint_notMem_supp_of_isDominant _ _))
    hQM (map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hP₀M' := Divisor.IsPullback.comp hPc₀ hP₀' hP₀M
    (map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have e1 := Divisor.IsPullback.eq hPc hQM'
    (Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom c1.symm hT₁)
  have e2 := Divisor.IsPullback.eq hPc₀ hP₀M'
    (Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom c2.symm hT₂)
  have hmem : E''.genericPoint ∈ Set.range (X'.homOfLE hm₁) := by
    refine ⟨⟨(μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint, hxM⟩, ?_⟩
    refine (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι.isOpenEmbedding.injective ?_
    exact (congrArg (fun φ => φ ⟨(μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint, hxM⟩)
      (Scheme.homOfLE_ι X' hm₁)).trans rfl
  obtain ⟨Em, hEm⟩ :=
    (OpenWeilRestriction.mem_range_primeDivisorMap_iff (X'.homOfLE hm₁) E'').2 hmem
  have hEm₂ : OpenWeilRestriction.primeDivisorMap (X'.homOfLE hm₂) Em = E := by
    refine OpenWeilRestriction.primeDivisorMap_injective ((μ ≫ f) ⁻¹ᵁ U₀).ι ?_
    rw [← pdm_comp, ← hEE, ← hEm, ← pdm_comp]
    exact pdm_congr (by rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]) Em
  have h1 : Q.coeff E'' = T.coeff Em := by
    rw [← e1, ← hEm]; rfl
  have h2 : P₀'.coeff E = T.coeff Em := by
    rw [← e2, ← hEm₂]; rfl
  rw [h1, h2]

/-- A compact open neighbourhood of a point inside two opens. -/
private theorem exists_affineOpen_mem_le {Y : Scheme.{u}} (U U₀ : Y.Opens) (y : Y) (hU : y ∈ U)
    (hU₀ : y ∈ U₀) : ∃ W : Y.Opens, IsAffineOpen W ∧ y ∈ W ∧ W ≤ U ∧ W ≤ U₀ := by
  obtain ⟨W, hW, hyW, hWle⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens)
    (show y ∈ U ⊓ U₀ from ⟨hU, hU₀⟩)
  exact ⟨W, hW, hyW, hWle.trans inf_le_left, hWle.trans inf_le_right⟩

/-- **Comparison of pull-backs, pointwise version.** As `coeff_eq_of_isPullback`, but only asking
that the image of the generic point of `E''` lie in `U ∩ U₀`. -/
private theorem coeff_eq_of_isPullback' (f : X ⟶ Y) [IsDominant f] (μ : X' ⟶ X) [IsDominant μ]
    [CompactSpace X'] (D : Divisor Y) (U U₀ : Y.Opens)
    (hPc : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U D))
    (hPc₀ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U₀ D))
    {hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U), (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
      (DivisorWithCoeffs.restrictOpen U D).supp} {P' : Divisor (f ⁻¹ᵁ U)}
    (hP' : Divisor.IsPullback (f ∣_ U) (DivisorWithCoeffs.restrictOpen U D) hB P')
    {hQ : ∀ Z : irreducibleComponents (μ ⁻¹ᵁ (f ⁻¹ᵁ U)),
      (μ ∣_ (f ⁻¹ᵁ U)) (componentGenericPoint _ Z) ∉ P'.supp}
    {Q : Divisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))} (hQ' : P'.IsPullback (μ ∣_ (f ⁻¹ᵁ U)) hQ Q)
    {hB₀ : ∀ Z : irreducibleComponents ((μ ≫ f) ⁻¹ᵁ U₀),
      ((μ ≫ f) ∣_ U₀) (componentGenericPoint _ Z) ∉ (DivisorWithCoeffs.restrictOpen U₀ D).supp}
    {P₀' : Divisor ((μ ≫ f) ⁻¹ᵁ U₀)}
    (hP₀' : Divisor.IsPullback ((μ ≫ f) ∣_ U₀) (DivisorWithCoeffs.restrictOpen U₀ D) hB₀ P₀')
    (E'' : Mori.PrimeDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))) (E : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀))
    (hEE : OpenWeilRestriction.primeDivisorMap (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E'' =
      OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E)
    (hU : (μ ≫ f) ((μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint) ∈ U)
    (hU₀ : (μ ≫ f) ((μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint) ∈ U₀) :
    Q.coeff E'' = P₀'.coeff E := by
  obtain ⟨W, hWaff, hyW, hWU, hWU₀⟩ := exists_affineOpen_mem_le U U₀ _ hU hU₀
  haveI : IsAffine W := hWaff
  haveI : Nonempty W := ⟨⟨_, hyW⟩⟩
  exact coeff_eq_of_isPullback f μ D U U₀ W hWU hWU₀ hPc hPc₀ hP' hQ' hP₀' E'' E hEE hyW

/-- Restricting to a smaller open is restricting along the inclusion. -/
private theorem restrictOpen_eq_comapDomain_homOfLE (D : Divisor Y) {U U₀ : Y.Opens}
    (h : U ≤ U₀) :
    DivisorWithCoeffs.restrictOpen U D =
      Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (Y.homOfLE h))
        (DivisorWithCoeffs.restrictOpen U₀ D)
        (OpenWeilRestriction.primeDivisorMap_injective (Y.homOfLE h)).injOn := by
  refine Finsupp.ext fun W' => ?_
  change D (OpenWeilRestriction.primeDivisorMap U.ι W') =
    D (OpenWeilRestriction.primeDivisorMap U₀.ι
      (OpenWeilRestriction.primeDivisorMap (Y.homOfLE h) W'))
  rw [← pdm_comp]
  exact congrArg D (pdm_congr (by rw [Scheme.homOfLE_ι]) W')

end Compare

section OnlyIf

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']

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

/-- **Sub-log-canonicity bounds the coefficients on a model.** If `(X, D_V)` is sub-lc over `U`
and `D'` is the crepant pull-back of `D_V` to the preimage `V'` of `V = f⁻¹(U)` in a proper
birational model `μ : X' ⟶ X`, then every coefficient of `D'` is at most `1`. -/
private theorem coeff_le_one_of_isSubLcOver (hX : IsNormalVariety k sX) {n : ℕ}
    {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0) {Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    [Nonempty (f ⁻¹ᵁ U)] (μ : X' ⟶ X) [IsProper μ] (hμ : IsBirationalMorphism μ)
    (hX' : IsNormalVariety k (μ ≫ sX)) [CompactSpace X'] [LocallyOfFiniteType (μ ≫ sX)]
    [Nonempty (μ ⁻¹ᵁ (f ⁻¹ᵁ U))] {D_V : RDivisor (f ⁻¹ᵁ U)}
    {D' : RDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))}
    (hsub : IsSubLcOver sX f U n (divisorOfForm Ω) D_V)
    (E'' : Mori.PrimeDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))) :
    haveI : IsDominant μ := hμ.isDominant
    haveI : IsDominant (f ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
    haveI : IsDominant (μ ∣_ (f ⁻¹ᵁ U)) := isDominant_morphismRestrict μ (f ⁻¹ᵁ U)
    haveI : LocallyOfFiniteType (μ ∣_ (f ⁻¹ᵁ U) ≫ (f ⁻¹ᵁ U).ι ≫ sX) :=
      locallyOfFiniteType_morphismRestrict_comp μ (f ⁻¹ᵁ U)
    IsRCartierPullback (μ ∣_ (f ⁻¹ᵁ U))
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω)) + D_V)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms ((f ⁻¹ᵁ U).ι ≫ sX)
          (μ ∣_ (f ⁻¹ᵁ U)) (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω))) + D') →
      D'.coeff E'' ≤ 1 := by
  haveI : IsDominant μ := hμ.isDominant
  haveI : IsDominant (f ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsDominant (μ ∣_ (f ⁻¹ᵁ U)) := isDominant_morphismRestrict μ (f ⁻¹ᵁ U)
  haveI : LocallyOfFiniteType (μ ∣_ (f ⁻¹ᵁ U) ≫ (f ⁻¹ᵁ U).ι ≫ sX) :=
    locallyOfFiniteType_morphismRestrict_comp μ (f ⁻¹ᵁ U)
  intro hpb
  haveI : IsNoetherian X' := {}
  unfold IsSubLcOver at hsub
  obtain ⟨-, hK, hKD, hcl⟩ := hsub
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hωV : pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero _
      (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective _) hd hΩ
  have hKV_eq : divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω) =
      (divisorOfForm Ω).restrictOpen (f ⁻¹ᵁ U) :=
    Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι _ hn Ω
  have hKV : (divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω)).IsCanonicalDivisor
      ((f ⁻¹ᵁ U).ι ≫ sX) n := by
    rw [hKV_eq]
    exact hK.restrictOpen hX _
  have hKDV : IsCartierCombination (Divisor.toRDivisor
      (divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω)) + D_V) := by
    rw [hKV_eq]
    exact hKD
  have hY : IsNormalVariety k ((μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ⁻¹ᵁ U).ι ≫ sX) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact hX'.restrictOpen _
  have hg : IsBirationalMorphism (μ ∣_ (f ⁻¹ᵁ U)) :=
    MMP.Mori.isBirationalMorphism_morphismRestrict hμ _
  haveI : IsProper (μ ∣_ (f ⁻¹ᵁ U)) := inferInstance
  have hKY := (MMP.Mori.isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback
    (hX.restrictOpen (f ⁻¹ᵁ U)) hωV hKV (μ ∣_ (f ⁻¹ᵁ U)) hY hg).1
  have hEdisc := isDiscrepancy_primeDivisor_of_model (hX.restrictOpen (f ⁻¹ᵁ U)) hωV hKV hKDV
    (μ ∣_ (f ⁻¹ᵁ U)) hY hg hpb hKY E''
  let EX : ProperDivisorOver k sX :=
    ⟨⟨X', μ, hX', hμ, OpenWeilRestriction.primeDivisorMap (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''⟩,
      inferInstance⟩
  have hEXU : EX.f EX.E.genericPoint ∈ f ⁻¹ᵁ U := by
    change μ (OpenWeilRestriction.primeDivisorMap (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E'').genericPoint ∈ _
    rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
    exact E''.genericPoint.2
  have hcen : ((EX.center : Set X) ∩ (f ⁻¹ᵁ U)).Nonempty := by
    refine ⟨EX.f EX.E.genericPoint, ?_, hEXU⟩
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint]
    exact subset_closure rfl
  obtain ⟨hY', hf', hp', E', hE'⟩ := ProperDivisorOver.exists_restrictOpen EX (f ⁻¹ᵁ U) hcen
  have hval := valuation_eq_comap_restrict EX.toDivisorOver (f ⁻¹ᵁ U) hY' hf' E'' rfl
  have hb : IsLogDiscrepancy ((f ⁻¹ᵁ U).ι ≫ sX) n ((divisorOfForm Ω).restrictOpen (f ⁻¹ᵁ U)) D_V
      (DivisorOver.valuation (⟨_, μ ∣_ (f ⁻¹ᵁ U), hY', hf', E''⟩ :
        DivisorOver k ((f ⁻¹ᵁ U).ι ≫ sX))) (1 + -D'.coeff E'') :=
    ⟨_, by rw [← hKV_eq]; exact hEdisc, rfl⟩
  have := hcl EX hEXU _ hval.symm _ hb
  linarith

end OnlyIf

section If

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']

/-- **Sub-log-canonicity from a model.** If the crepant pull-back `D'` of `D_V` to the preimage
of `V = f⁻¹(U)` in a proper birational model has all its log discrepancies non-negative, then
`(X, D_V)` is sub-lc over `U`. -/
private theorem isSubLcOver_of_forall_nonneg (hX : IsNormalVariety k sX) {n : ℕ}
    {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0)
    (hK : (divisorOfForm Ω).IsCanonicalDivisor sX n) {Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    [Nonempty (f ⁻¹ᵁ U)] (μ : X' ⟶ X) [IsProper μ] (hμ : IsBirationalMorphism μ)
    (hX' : IsNormalVariety k (μ ≫ sX)) [CompactSpace X'] [LocallyOfFiniteType (μ ≫ sX)]
    [Nonempty (μ ⁻¹ᵁ (f ⁻¹ᵁ U))] {D_V : RDivisor (f ⁻¹ᵁ U)}
    {D' : RDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))} :
    haveI : IsDominant μ := hμ.isDominant
    haveI : IsDominant (f ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
    haveI : IsDominant (μ ∣_ (f ⁻¹ᵁ U)) := isDominant_morphismRestrict μ (f ⁻¹ᵁ U)
    haveI : LocallyOfFiniteType (μ ∣_ (f ⁻¹ᵁ U) ≫ (f ⁻¹ᵁ U).ι ≫ sX) :=
      locallyOfFiniteType_morphismRestrict_comp μ (f ⁻¹ᵁ U)
    IsRCartierPullback (μ ∣_ (f ⁻¹ᵁ U))
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω)) + D_V)
        (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms ((f ⁻¹ᵁ U).ι ≫ sX)
          (μ ∣_ (f ⁻¹ᵁ U)) (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω))) + D') →
      (∀ (ν : ProperDivisorOver k ((μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ⁻¹ᵁ U).ι ≫ sX)) (b : ℝ),
        IsLogDiscrepancy ((μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ⁻¹ᵁ U).ι ≫ sX) n
          (divisorOfForm (pullbackRationalPluriForms ((f ⁻¹ᵁ U).ι ≫ sX) (μ ∣_ (f ⁻¹ᵁ U))
            (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω))) D' ν.valuation b → 0 ≤ b) →
      IsSubLcOver sX f U n (divisorOfForm Ω) D_V := by
  haveI : IsDominant μ := hμ.isDominant
  haveI : IsDominant (f ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI : IsDominant (μ ∣_ (f ⁻¹ᵁ U)) := isDominant_morphismRestrict μ (f ⁻¹ᵁ U)
  haveI : LocallyOfFiniteType (μ ∣_ (f ⁻¹ᵁ U) ≫ (f ⁻¹ᵁ U).ι ≫ sX) :=
    locallyOfFiniteType_morphismRestrict_comp μ (f ⁻¹ᵁ U)
  intro hpb hnn
  haveI : IsNoetherian X' := {}
  have hn := hK.topologicalKrullDim_eq
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  have hωV : pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero _
      (Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective _) hd hΩ
  have hKV_eq : divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω) =
      (divisorOfForm Ω).restrictOpen (f ⁻¹ᵁ U) :=
    Helpers_lem_bcv_model_dlt_lc.divisorOfForm_pullback_ι _ hn Ω
  have hKV : (divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω)).IsCanonicalDivisor
      ((f ⁻¹ᵁ U).ι ≫ sX) n := by
    rw [hKV_eq]
    exact hK.restrictOpen hX _
  have hKDV : IsCartierCombination (Divisor.toRDivisor
      (divisorOfForm (pullbackRationalPluriForms sX (f ⁻¹ᵁ U).ι Ω)) + D_V) :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hpb).1
  have hY : IsNormalVariety k ((μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ⁻¹ᵁ U).ι ≫ sX) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact hX'.restrictOpen _
  have hg : IsBirationalMorphism (μ ∣_ (f ⁻¹ᵁ U)) :=
    MMP.Mori.isBirationalMorphism_morphismRestrict hμ _
  haveI : IsProper (μ ∣_ (f ⁻¹ᵁ U)) := inferInstance
  have hKY := (MMP.Mori.isCanonicalDivisor_and_transformDivisor_divisorOfForm_pullback
    (hX.restrictOpen (f ⁻¹ᵁ U)) hωV hKV (μ ∣_ (f ⁻¹ᵁ U)) hY hg).1
  unfold IsSubLcOver
  refine ⟨hX, hK, by rw [← hKV_eq]; exact hKDV, fun E _ F _ b hb => ?_⟩
  rw [← hKV_eq] at hb
  exact logDiscrepancy_nonneg_of_model (hX.restrictOpen (f ⁻¹ᵁ U)) hωV hKV hKDV
    (μ ∣_ (f ⁻¹ᵁ U)) hY hg hpb hKY hnn F b hb

end If

section Main

variable {k : Type u} [Field k] [PerfectField k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  (hX : IsNormalVariety k sX) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
  (f : X ⟶ Y) [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0)
  (hK : (divisorOfForm Ω).IsCanonicalDivisor sX n) {B : RDivisor X}
  (P : Mori.PrimeDivisor Y) {U₀ : Y.Opens} (hU₀ : P.genericPoint ∈ U₀) {P₀ : Divisor U₀}
  (hP₀ : P₀.IsCartier) (hP₀P : P₀ = DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1))
  {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] (μ : X' ⟶ X)
  [IsProper μ] [IsDominant μ] (hμ : IsBirationalMorphism μ) (hX'v : Mori.IsVariety k (μ ≫ sX))
  (hX's : IsSmoothScheme (μ ≫ sX)) [CompactSpace X']

include hX hΩ hK hP₀ hP₀P hX'v hμ

/-- The direction "only if" of `exists_isSubLcOver_add_smul_iff_of_isSNCDivisor`. -/
private theorem coeff_le_one_of_mem_threshold_set (B' : RDivisor X')
    (P₀' : Divisor ((μ ≫ f) ⁻¹ᵁ U₀)) (G : Divisor ((μ ≫ f) ⁻¹ᵁ U₀))
    (hRC : IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B'))
    (hP₀' : ∃ hP₀' : ∀ Z : irreducibleComponents ((μ ≫ f) ⁻¹ᵁ U₀),
        ((μ ≫ f) ∣_ U₀) (componentGenericPoint _ Z) ∉ P₀.supp,
      P₀.IsPullback ((μ ≫ f) ∣_ U₀) hP₀' P₀') (t : ℝ)
    (h : ∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f ⁻¹ᵁ U))
          (_ : Divisor.IsCartier
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
          (hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
            (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
              DivisorWithCoeffs.supp
                (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
          (P' : Divisor (f ⁻¹ᵁ U)),
            Divisor.IsPullback (f ∣_ U)
              (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hB P' ∧
            IsSubLcOver sX f U n (divisorOfForm Ω)
              (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')) :
    ∀ E ∈ G.support,
        (f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = genericPoint Y ∨
          f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = P.genericPoint) →
        (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E + t * (P₀'.coeff E : ℝ) ≤ 1 := by
  obtain ⟨U, hηU, hNe, hCart, hB, P', hP', hsub⟩ := h
  intro E _ hcond
  subst hP₀P
  obtain ⟨hP₀', hP₀pb⟩ := hP₀'
  haveI := hNe
  haveI : LocallyOfFiniteType (μ ≫ sX) := hX'v.toLocallyOfFiniteType
  have hX'nv : IsNormalVariety k (μ ≫ sX) := ⟨hX'v, inferInstance⟩
  have hn := hK.topologicalKrullDim_eq
  have hηY : genericPoint Y ∈ U :=
    ((genericPoint_spec Y).specializes trivial).mem_open U.isOpen hηU
  have hhU : f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) ∈ U := by
    rcases hcond with h | h
    · rw [h]; exact hηY
    · rw [h]; exact hηU
  have hxV' : ((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint ∈ μ ⁻¹ᵁ (f ⁻¹ᵁ U) := hhU
  obtain ⟨E'', hE''⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff
    (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E)).2 (by
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap, Scheme.Opens.range_ι]
      exact hxV')
  haveI : Nonempty (μ ⁻¹ᵁ (f ⁻¹ᵁ U)) := ⟨E''.genericPoint⟩
  obtain ⟨Q, hQ, hQpb, hcrep⟩ := exists_isRCartierPullback_restrict hX hn μ hμ hX'nv hRC
    (f ⁻¹ᵁ U) (hP'.isCartier hCart) t
  have hle := coeff_le_one_of_isSubLcOver hX hΩ f U μ hμ hX'nv hsub E'' hcrep
  have hgp : (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι E''.genericPoint = ((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint := by
    rw [← OpenWeilRestriction.genericPoint_primeDivisorMap, hE'',
      OpenWeilRestriction.genericPoint_primeDivisorMap]
  have hcoeff : Q.coeff E'' = P₀'.coeff E :=
    coeff_eq_of_isPullback' f μ _ U U₀ hCart hP₀ hP' hQpb hP₀pb E'' E hE''
      (by rw [hgp]; exact hhU) (by rw [hgp]; exact E.genericPoint.2)
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
    Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_restrictOpen, smul_eq_mul] at hle ⊢
  rw [hE'', hcoeff] at hle
  exact hle

include hU₀ hX's

/-- The direction "if" of `exists_isSubLcOver_add_smul_iff_of_isSNCDivisor`. -/
private theorem exists_mem_threshold_set_of_coeff_le (B' : RDivisor X')
    (P₀' : Divisor ((μ ≫ f) ⁻¹ᵁ U₀)) (G : Divisor ((μ ≫ f) ⁻¹ᵁ U₀))
    (hRC : IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B'))
    (hP₀' : ∃ hP₀' : ∀ Z : irreducibleComponents ((μ ≫ f) ⁻¹ᵁ U₀),
        ((μ ≫ f) ∣_ U₀) (componentGenericPoint _ Z) ∉ P₀.supp,
      P₀.IsPullback ((μ ≫ f) ∣_ U₀) hP₀' P₀')
    (hG : IsSNCDivisor (((μ ≫ f) ⁻¹ᵁ U₀).ι ≫ μ ≫ sX) G)
    (hBG : ∀ E, (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E ≠ 0 → E ∈ G.support)
    (hPG : ∀ E, P₀'.coeff E ≠ 0 → E ∈ G.support) (t : ℝ)
    (hall : ∀ E ∈ G.support,
        (f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = genericPoint Y ∨
          f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = P.genericPoint) →
        (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E + t * (P₀'.coeff E : ℝ) ≤ 1) :
    ∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f ⁻¹ᵁ U))
          (_ : Divisor.IsCartier
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
          (hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
            (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
              DivisorWithCoeffs.supp
                (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
          (P' : Divisor (f ⁻¹ᵁ U)),
            Divisor.IsPullback (f ∣_ U)
              (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hB P' ∧
            IsSubLcOver sX f U n (divisorOfForm Ω)
              (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P') := by
  classical
  subst hP₀P
  obtain ⟨hP₀', hP₀pb⟩ := hP₀'
  haveI : Nonempty U₀ := ⟨⟨P.genericPoint, hU₀⟩⟩
  haveI : LocallyOfFiniteType (μ ≫ sX) := hX'v.toLocallyOfFiniteType
  have hX'nv : IsNormalVariety k (μ ≫ sX) := ⟨hX'v, inferInstance⟩
  have hn := hK.topologicalKrullDim_eq
  -- the closed set to remove
  let cond : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀) → Prop := fun E =>
    f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = genericPoint Y ∨
      f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = P.genericPoint
  let Z : Set Y := ⋃ E ∈ G.support.filter (fun E => ¬ cond E),
    closure {f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint))}
  have hZ : IsClosed Z := isClosed_biUnion_finset fun E _ => isClosed_closure
  let U : Y.Opens := U₀ ⊓ ⟨Zᶜ, hZ.isOpen_compl⟩
  have hηZ : P.genericPoint ∉ Z := by
    intro hmem
    simp only [Z, Set.mem_iUnion] at hmem
    obtain ⟨E, hE, hcl⟩ := hmem
    rw [Finset.mem_filter] at hE
    have hsp := specializes_iff_mem_closure.mpr hcl
    refine hE.2 ?_
    rcases eq_or_eq_genericPoint_of_specializes P _ hsp with h | h
    exacts [Or.inr h, Or.inl h]
  have hηU : P.genericPoint ∈ U := ⟨hU₀, hηZ⟩
  have hUU₀ : U ≤ U₀ := inf_le_left
  haveI hNU : Nonempty U := ⟨⟨P.genericPoint, hηU⟩⟩
  haveI hNe : Nonempty (f ⁻¹ᵁ U) := nonempty_preimage_of_isDominant f U
  haveI : Nonempty (μ ⁻¹ᵁ (f ⁻¹ᵁ U)) := nonempty_preimage_of_isDominant μ (f ⁻¹ᵁ U)
  haveI : IsDominant (Y.homOfLE hUU₀) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  haveI : IsDominant (f ∣_ U) := isDominant_morphismRestrict f U
  have hCart : Divisor.IsCartier
      (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) := by
    rw [restrictOpen_eq_comapDomain_homOfLE _ hUU₀]
    exact isCartier_comapDomain (Y.homOfLE hUU₀) hP₀
  obtain ⟨P', hP'⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant (f ∣_ U) hCart
  refine ⟨U, hηU, hNe, hCart, _, P', hP', ?_⟩
  obtain ⟨Q, hQ, hQpb, hcrep⟩ := exists_isRCartierPullback_restrict hX hn μ hμ hX'nv hRC
    (f ⁻¹ᵁ U) (hP'.isCartier hCart) t
  have hjV : μ ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ (μ ≫ f) ⁻¹ᵁ U₀ := (μ ≫ f).preimage_mono hUU₀
  haveI : Nonempty ((μ ≫ f) ⁻¹ᵁ U₀) :=
    ⟨⟨_, hjV (Classical.arbitrary (μ ⁻¹ᵁ (f ⁻¹ᵁ U))).2⟩⟩
  haveI : IsDominant (X'.homOfLE hjV) :=
    MMP.Positivity.DivisorOver.isDominant_of_isOpenImmersion _
  have hs : (μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ⁻¹ᵁ U).ι ≫ sX =
      X'.homOfLE hjV ≫ ((μ ≫ f) ⁻¹ᵁ U₀).ι ≫ μ ≫ sX := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc,
      ← Category.assoc (X'.homOfLE hjV), Scheme.homOfLE_ι]
  have hS : IsSNCDivisor ((μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ⁻¹ᵁ U).ι ≫ sX)
      (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV)) G
        (OpenWeilRestriction.primeDivisorMap_injective (X'.homOfLE hjV)).injOn :
        Divisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))) := by
    rw [hs]
    exact isSNCDivisor_comapDomain _ (X'.homOfLE hjV) hG
  have hY : IsNormalVariety k ((μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ⁻¹ᵁ U).ι ≫ sX) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact hX'nv.restrictOpen _
  have hsm : IsSmoothScheme ((μ ∣_ (f ⁻¹ᵁ U)) ≫ (f ⁻¹ᵁ U).ι ≫ sX) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact MMP.Threefold.Resolution.isSmoothScheme_ι k hX's _
  have hEE : ∀ P'' : Mori.PrimeDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U)),
      OpenWeilRestriction.primeDivisorMap (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι P'' =
        OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι
          (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'') := fun P'' => by
    rw [← pdm_comp]
    exact pdm_congr (Scheme.homOfLE_ι X' hjV).symm P''
  have hcoef : ∀ P'' : Mori.PrimeDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U)),
      (B'.restrictOpen (μ ⁻¹ᵁ (f ⁻¹ᵁ U)) + t • Divisor.toRDivisor Q).coeff P'' =
        (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff
          (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'') +
        t * (P₀'.coeff (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'') : ℝ) :=
    fun P'' => by
    have hy : (μ ≫ f) ((μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι P''.genericPoint) ∈ U := P''.genericPoint.2
    have hQc : Q.coeff P'' = P₀'.coeff (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'') :=
      coeff_eq_of_isPullback' f μ _ U U₀ hCart hP₀ hP' hQpb hP₀pb P'' _ (hEE P'') hy (hUU₀ hy)
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_restrictOpen, smul_eq_mul]
    rw [hEE P'', hQc]
  have hBS : ∀ P'' : Mori.PrimeDivisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U)),
      (B'.restrictOpen (μ ⁻¹ᵁ (f ⁻¹ᵁ U)) + t • Divisor.toRDivisor Q).coeff P'' ≠ 0 →
      P'' ∈ (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV)) G
        (OpenWeilRestriction.primeDivisorMap_injective (X'.homOfLE hjV)).injOn :
        Divisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))).support := by
    intro P'' h0
    rw [hcoef] at h0
    rw [Finsupp.mem_support_iff]
    change G (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'') ≠ 0
    rw [← Finsupp.mem_support_iff]
    by_contra hno
    apply h0
    have h1 : (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff
        (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'') = 0 :=
      by_contra fun h => hno (hBG _ h)
    have h2 : P₀'.coeff (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'') = 0 :=
      by_contra fun h => hno (hPG _ h)
    rw [h1, h2]
    simp
  have hB1 : ∀ P'' ∈ (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV)) G
        (OpenWeilRestriction.primeDivisorMap_injective (X'.homOfLE hjV)).injOn :
        Divisor (μ ⁻¹ᵁ (f ⁻¹ᵁ U))).support,
      (B'.restrictOpen (μ ⁻¹ᵁ (f ⁻¹ᵁ U)) + t • Divisor.toRDivisor Q).coeff P'' ≤ 1 := by
    intro P'' hP''
    rw [hcoef]
    have hEG : OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'' ∈ G.support := by
      rw [Finsupp.mem_support_iff] at hP'' ⊢
      exact hP''
    refine hall _ hEG ?_
    by_contra hnc
    have hmemZ : f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι
        (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'').genericPoint)) ∈ Z := by
      simp only [Z, Set.mem_iUnion]
      exact ⟨_, Finset.mem_filter.2 ⟨hEG, hnc⟩, subset_closure rfl⟩
    have hgp : ((μ ≫ f) ⁻¹ᵁ U₀).ι
        (OpenWeilRestriction.primeDivisorMap (X'.homOfLE hjV) P'').genericPoint =
        (μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι P''.genericPoint := by
      rw [OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact congrArg (fun φ => φ P''.genericPoint) (Scheme.homOfLE_ι X' hjV)
    rw [hgp] at hmemZ
    exact (P''.genericPoint.2 : (μ ≫ f) ((μ ⁻¹ᵁ (f ⁻¹ᵁ U)).ι P''.genericPoint) ∈ U).2 hmemZ
  refine isSubLcOver_of_forall_nonneg hX hΩ hK f U μ hμ hX'nv hcrep ?_
  intro ν b hb
  exact logDiscrepancy_nonneg_of_isSNCDivisor _ hY.1 hsm hS hBS hB1 ν hb

end Main

/-- **The threshold on a log resolution.** Let `f : X ⟶ Y` be a dominant morphism from a normal
variety `X` over a perfect field to an integral, locally Noetherian, normal scheme `Y`, `Ω ≠ 0` a
rational top form with `K_X = div_X(Ω)` canonical, `B` an `ℝ`-divisor with `K_X + B` `ℝ`-Cartier
and `P` a prime divisor of `Y`. Let `U₀ ∋ η_P` be open with `P₀ = P|_{U₀}` Cartier, `μ : X̃ ⟶ X` a
proper birational morphism from a smooth variety, `B̃` with `div_{X̃}(μ^*Ω) + B̃ = μ^*(K_X + B)`,
`h^*P₀` the pull-back of `P₀` along `h = f ∘ μ`, and `G` an snc divisor on `h⁻¹(U₀)` containing the
supports of `B̃|_{h⁻¹(U₀)}` and `h^*P₀`. Then, for `t : ℝ`, there is an open `U ∋ η_P` with
`f⁻¹(U)` non-empty, `P|_U` Cartier and `(X, B|_{f⁻¹(U)} + t f^*P_U)` sub-lc over `U` if and only if
`coeff_E(B̃) + t coeff_E(h^*P₀) ≤ 1` for every component `E` of `G` with `h(η_E) = η_Y` or
`h(η_E) = η_P`. -/
@[mmp "lem_cbf_threshold_resolution"]
public theorem exists_isSubLcOver_add_smul_iff_of_isSNCDivisor {k : Type u} [Field k]
    [PerfectField k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    (hX : IsNormalVariety k sX) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : X ⟶ Y) [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0)
    (hK : (divisorOfForm Ω).IsCanonicalDivisor sX n) {B : RDivisor X}
    (hKB : IsCartierCombination (Divisor.toRDivisor (divisorOfForm Ω) + B))
    (P : Mori.PrimeDivisor Y) {U₀ : Y.Opens} (hU₀ : P.genericPoint ∈ U₀) {P₀ : Divisor U₀}
    (hP₀ : P₀.IsCartier) (hP₀P : P₀ = DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1))
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] (μ : X' ⟶ X)
    [IsProper μ] (hμ : IsBirationalMorphism μ) (hX'v : Mori.IsVariety k (μ ≫ sX))
    (hX's : IsSmoothScheme (μ ≫ sX)) :
    haveI : IsDominant μ := hμ.isDominant
    haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace μ
    ∀ (B' : RDivisor X') (P₀' : Divisor ((μ ≫ f) ⁻¹ᵁ U₀)) (G : Divisor ((μ ≫ f) ⁻¹ᵁ U₀)),
      IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + B)
          (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B') →
      (∃ hP₀' : ∀ Z : irreducibleComponents ((μ ≫ f) ⁻¹ᵁ U₀),
          ((μ ≫ f) ∣_ U₀) (componentGenericPoint _ Z) ∉ P₀.supp,
        P₀.IsPullback ((μ ≫ f) ∣_ U₀) hP₀' P₀') →
      IsSNCDivisor (((μ ≫ f) ⁻¹ᵁ U₀).ι ≫ μ ≫ sX) G →
      (∀ E, (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E ≠ 0 → E ∈ G.support) →
      (∀ E, P₀'.coeff E ≠ 0 → E ∈ G.support) →
      ∀ t : ℝ,
        (∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f ⁻¹ᵁ U))
          (_ : Divisor.IsCartier
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
          (hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
            (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
              DivisorWithCoeffs.supp
                (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
          (P' : Divisor (f ⁻¹ᵁ U)),
            Divisor.IsPullback (f ∣_ U)
              (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hB P' ∧
            IsSubLcOver sX f U n (divisorOfForm Ω)
              (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')) ↔
        ∀ E ∈ G.support,
          (f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = genericPoint Y ∨
            f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = P.genericPoint) →
          (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E + t * (P₀'.coeff E : ℝ) ≤ 1 := by
  haveI : IsDominant μ := hμ.isDominant
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace μ
  intro B' P₀' G hRC hP₀' hG hBG hPG t
  exact ⟨coeff_le_one_of_mem_threshold_set hX f hΩ hK P hP₀ hP₀P μ hμ hX'v B' P₀' G hRC hP₀' t,
    exists_mem_threshold_set_of_coeff_le hX f hΩ hK P hU₀ hP₀ hP₀P μ hμ hX'v hX's B' P₀' G hRC
      hP₀' hG hBG hPG t⟩

end MMP.Flips
