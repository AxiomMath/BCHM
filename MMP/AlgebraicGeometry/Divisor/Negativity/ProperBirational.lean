module

public import MMP.AlgebraicGeometry.Divisor.Negativity.NegativityLemma
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant

/-!
# The negativity lemma for proper birational morphisms, and common resolutions

Let `h : Z ⟶ Y` be a proper birational morphism of normal varieties over a field `k`. The
negativity lemma says that an `ℝ`-divisor `B` on `Z` with `-B` nef over `Y` and `h_* B` effective
is effective. Here it is proved over an arbitrary field: a prime divisor of `Z` which is not
exceptional over `Y` maps onto a prime divisor `P` of `Y`, and the coefficient of `P` in `h_* B` is
the coefficient of the prime divisor in `B`, so the hypothesis on `h_* B` says that `B` has
nonnegative coefficients along the prime divisors which are not exceptional over `Y`.

The file also collects the facts about morphisms used to turn a resolution `p : W ⟶ X` of a
birational map `φ : X ⤏ Y` into a common resolution `(W, p, q)`: `q` is birational when `φ` is,
and `q` is projective when `p` and `X ⟶ U` are projective and `Y ⟶ U` is separated over a
separated base `U`; and a divisor on `W` nef over `q ≫ (Y ⟶ U)` is nef over `q`.

## Main results

* `MMP.Flips.isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor_of_isProper`:
  the negativity lemma for a proper birational morphism of normal varieties over any field.
* `MMP.Flips.IsRelativelyNef.of_comp`: a divisor nef over `f ≫ g` is nef over `f`.
* `AlgebraicGeometry.IsProjective.of_comp_eq_comp`: in a commutative square `p ≫ π = q ≫ π_Y`
  over a separated base with `p`, `π` projective and `π_Y` separated, `q` is projective.
* `MMP.Mori.IsBirationalMorphism.of_isOpenImmersion_comp`: a morphism of irreducible schemes
  which is an open immersion on a nonempty open is birational.
* `MMP.Mori.IsBirationalMorphism.of_isInverse_of_compHom_eq`: if `h : X ⤏ W` is the inverse of a
  morphism `p : W ⟶ X` and `q ∘ h` is birational, then `q : W ⟶ Y` is a birational morphism.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

/-- A compact subset of a scheme is contained in a compact open subset. -/
private theorem exists_isCompact_opens {U : Scheme.{u}} {K : Set U} (hK : IsCompact K) :
    ∃ V : U.Opens, K ⊆ V ∧ IsCompact (V : Set U) := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : U.affineOpens => (i.1 : Set U))
    (fun i => i.1.2) (fun x _ => by
      obtain ⟨V, hV, hxV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 U.isBasis_affineOpens
        (show x ∈ (⊤ : U.Opens) from trivial)
      exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hxV⟩)
  refine ⟨⨆ i ∈ t, i.1, fun x hx => ?_, ?_⟩
  · simpa only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion] using ht hx
  · simp only [TopologicalSpace.Opens.coe_iSup]
    exact t.isCompact_biUnion fun i _ => i.2.isCompact

/-- In a commutative square `p ≫ π = q ≫ π_Y` over a separated base `U`, with `X` and `Y`
quasi-compact, `p` and `π` projective and `π_Y` separated, the morphism `q` is projective: over a
compact open subset of `U` containing the images of `X` and `Y` the composite `p ≫ π = q ≫ π_Y` is
projective. -/
theorem IsProjective.of_comp_eq_comp {W X Y U : Scheme.{u}} [CompactSpace X] [CompactSpace Y]
    [U.IsSeparated] (p : W ⟶ X) (π : X ⟶ U) (q : W ⟶ Y) (πY : Y ⟶ U)
    [IsSeparated πY] (hp : IsProjective p) (hπ : IsProjective π) (hbase : p ≫ π = q ≫ πY) :
    IsProjective q := by
  have hK : IsCompact (Set.range π ∪ Set.range πY) :=
    (isCompact_range π.continuous).union (isCompact_range πY.continuous)
  obtain ⟨V, hKV, hV⟩ := exists_isCompact_opens hK
  haveI : CompactSpace V := isCompact_iff_compactSpace.1 hV
  haveI : V.toScheme.IsSeparated := ⟨by rw [← Limits.terminal.comp_from V.ι]; infer_instance⟩
  have h1 : Set.range π ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]; exact fun x hx => hKV (Or.inl hx)
  have h2 : Set.range πY ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]; exact fun x hx => hKV (Or.inr hx)
  let π' : X ⟶ V := IsOpenImmersion.lift V.ι π h1
  let πY' : Y ⟶ V := IsOpenImmersion.lift V.ι πY h2
  have e1 : π' ≫ V.ι = π := IsOpenImmersion.lift_fac _ _ _
  have e2 : πY' ≫ V.ι = πY := IsOpenImmersion.lift_fac _ _ _
  have hπ' : IsProjective π' := IsProjective.of_comp π' V.ι (by rw [e1]; exact hπ)
  haveI : IsSeparated (πY' ≫ V.ι) := by rw [e2]; infer_instance
  haveI : IsSeparated πY' := IsSeparated.of_comp πY' V.ι
  have hb : p ≫ π' = q ≫ πY' := by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, e1, e2, hbase]
  exact IsProjective.of_comp q πY' (hb ▸ IsProjective.comp hp hπ')

end AlgebraicGeometry

namespace MMP.Mori

/-- A morphism `f : Γ ⟶ Y` of irreducible schemes is birational if `j ≫ f` is an open immersion
for an open immersion `j : O ⟶ Γ` of a nonempty scheme: `f` restricts to an isomorphism from the
image of `j` onto the image of `j ≫ f`. -/
theorem IsBirationalMorphism.of_isOpenImmersion_comp {O Γ Y : Scheme.{u}}
    [IrreducibleSpace Γ] [IrreducibleSpace Y] [Nonempty O] (j : O ⟶ Γ) [IsOpenImmersion j]
    (f : Γ ⟶ Y) [IsOpenImmersion (j ≫ f)] : IsBirationalMorphism f := by
  have hle : j.opensRange ≤ f ⁻¹ᵁ (j ≫ f).opensRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨o⟩ := ‹Nonempty O›
  refine MMP.Flips.isBirationalMorphism_of_isIso_resLE f j.opensRange (j ≫ f).opensRange
    ⟨j o, o, rfl⟩ ⟨(j ≫ f) o, o, rfl⟩ hle ?_
  have h : f.resLE _ _ hle =
      (Scheme.Hom.isoOpensRange j).inv ≫ (Scheme.Hom.isoOpensRange (j ≫ f)).hom := by
    rw [Iso.eq_inv_comp, ← cancel_mono (j ≫ f).opensRange.ι, Category.assoc,
      Scheme.Hom.resLE_comp_ι, Scheme.Hom.isoOpensRange_hom_ι_assoc,
      Scheme.Hom.isoOpensRange_hom_ι]
  rw [h]
  infer_instance

/-- Let `h : X ⤏ W` be the inverse of a morphism `p : W ⟶ X`, with `X` nonempty and `W`, `Y`
irreducible. If the composite `q ∘ h` with a morphism `q : W ⟶ Y` is a birational map, then `q` is
a birational morphism: on a dense open of `X` where `h` and `q ∘ h` are open immersions, `q` is an
open immersion on the image of `h`. -/
theorem IsBirationalMorphism.of_isInverse_of_compHom_eq {X W Y : Scheme.{u}} [Nonempty X]
    [IrreducibleSpace W] [IrreducibleSpace Y] {p : W ⟶ X} {h : X.RationalMap W}
    {φ : X.RationalMap Y} (H : RationalMap.IsInverse (X := W) p.toRationalMap h)
    (hφ : RationalMap.IsBirational φ) {q : W ⟶ Y} (hh : h.compHom q = φ) :
    IsBirationalMorphism q := by
  obtain ⟨e', -, rfl⟩ := H
  obtain ⟨e, he⟩ := hφ
  rw [Scheme.PartialIso.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← he, Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at hh
  obtain ⟨V, hV, hV1, hV2, heq⟩ := hh
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom,
    Category.assoc] at heq
  have hV1' : V ≤ e'.target := hV1
  have hV2' : V ≤ e.source := hV2
  haveI : Nonempty V := hV.nonempty.to_subtype
  let j : V.toScheme ⟶ W := X.homOfLE hV1' ≫ e'.iso.inv ≫ e'.source.ι
  have hj : j ≫ q = X.homOfLE hV2' ≫ e.iso.hom ≫ e.target.ι := by
    simp only [j, Category.assoc]; exact heq
  haveI : IsOpenImmersion j := by simp only [j]; infer_instance
  haveI : IsOpenImmersion (j ≫ q) := by rw [hj]; infer_instance
  exact .of_isOpenImmersion_comp j q

end MMP.Mori

namespace MMP.Flips

open MMP.Mori

/-- A divisor nef over `f ≫ g` is nef over `f`: a curve contracted by `f` is contracted by
`f ≫ g`. -/
theorem IsRelativelyNef.of_comp {k : Type u} [Field k] {X Y Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [QuasiCompact sX] [IsLocallyNoetherian X] [IsNormal X]
    {f : X ⟶ Y} {g : Y ⟶ Z} {D : RDivisor X}
    (h : IsRelativelyNef k sX (f ≫ g) D) : IsRelativelyNef k sX f D := by
  obtain ⟨m, r, L, hL, hD, hn⟩ := h
  exact ⟨m, r, L, hL, hD, fun C hC x hx => hn C (fun y hy => by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hC y hy]) x hx⟩

/-- A prime divisor `E` of `W` that is not exceptional over `Y` lies over a prime divisor `P` of
`Y`, and the coefficient of `P` in a push-forward `q_* D` is the coefficient of `E` in `D`. -/
private theorem exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
    {k : Type u} [Field k] {W Y : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [IsLocallyNoetherian Y] [IsNormal Y] {sY : Y ⟶ Spec (.of k)} (hY : IsNormalVariety k sY)
    (q : W ⟶ Y) (hW : IsNormalVariety k (q ≫ sY)) [IsProper q] (hqb : IsBirationalMorphism q)
    (E : Mori.PrimeDivisor W) (hE : ¬ IsExceptionalPrimeDivisor sY q E) :
    ∃ P : Mori.PrimeDivisor Y,
      ∀ D : RDivisor W, RationalMap.transformDivisor q.toRationalMap D P = D E := by
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : IsSeparated sY := hY.1.toIsSeparated
  haveI : IsSeparated q := IsSeparated.of_comp q sY
  haveI : IsDominant q := hqb.isDominant
  set DE : ProperDivisorOver k sY := ProperDivisorOver.mk ⟨W, q, hW, hqb, E⟩ inferInstance
  have hnot : ¬ DE.IsExceptional := fun h => hE ⟨hW, hqb, inferInstance, h⟩
  have hc : ¬ 2 ≤ codimension DE.toDivisorOver.center := by
    intro h2
    refine hnot ?_
    rw [MMP.Positivity.DivisorOver.codimension_center] at h2
    unfold ProperDivisorOver.IsExceptional
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint,
      ← topologicalKrullDim_closure_singleton_add_coheight sY
        (DE.toDivisorOver.f DE.toDivisorOver.E.genericPoint)]
    gcongr
    rw [← WithBot.coe_ofNat]
    exact WithBot.coe_le_coe.mpr h2
  rw [MMP.Positivity.DivisorOver.two_le_codimension_center_iff hY] at hc
  simp only [not_forall, not_not] at hc
  obtain ⟨P, hv⟩ := hc
  have hEP : q E.genericPoint = P.genericPoint :=
    MMP.Positivity.DivisorOver.map_genericPoint_eq_of_valuation_eq hY.1 hv
  obtain ⟨E', hE'P, _, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hW hqb P
  have hbij := hqb.functionFieldMap_bijective
  have := P.isDiscreteValuationRing_localRing
  have : ValuationRing (Y.presheaf.stalk (q E.genericPoint)) := by rw [hEP]; infer_instance
  have : ValuationRing (Y.presheaf.stalk (q E'.genericPoint)) := by rw [hE'P]; infer_instance
  have := MMP.Positivity.isIso_stalkMap_of_valuationRing q hbij E.genericPoint
  have hEE' : E'.genericPoint = E.genericPoint :=
    MMP.Positivity.eq_of_isIso_stalkMap q hbij (hEP.trans hE'P.symm)
  obtain rfl : E' = E := AlgebraicGeometry.PrimeDivisor.genericPoint_injective hEE'
  exact ⟨P, htr⟩

/-- The negativity lemma, coefficient form: if `-B` is nef over `Y` for a proper birational
morphism `h : Z ⟶ Y` of normal varieties, and `B` has nonnegative coefficients along the prime
divisors which are not exceptional over `Y`, then `B` is effective. -/
private theorem isEffective_of_isRelativelyNef_neg_of_coeff_nonneg {k : Type u} [Field k]
    {Y Z : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k)) [QuasiCompact sZ]
    [IsLocallyNoetherian Z] [IsNormal Z] (hY : IsNormalVariety k sY) (hZ : IsNormalVariety k sZ)
    (h : Z ⟶ Y) (hh : h ≫ sY = sZ) [IsProper h] (hhb : IsBirationalMorphism h) {B : RDivisor Z}
    (hnef : IsRelativelyNef k sZ h (-B))
    (hBG : ∀ P : Mori.PrimeDivisor Z, ¬ IsExceptionalPrimeDivisor sY h P → 0 ≤ B.coeff P) :
    B.IsEffective := by
  have : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsNormal Y := hY.2
  have hMc : IsCartierCombination (-B) := by
    obtain ⟨m, r, L, hL, hD, -⟩ := hnef
    exact ⟨m, r, L, hL, hD⟩
  have hB : IsCartierCombination B := by
    obtain ⟨m, r, L, hL, hD⟩ := hMc
    exact ⟨m, -r, L, hL, by rw [← neg_neg B, hD]; simp [neg_smul, Finset.sum_neg_distrib]⟩
  have hz : ∀ {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X],
      IsCartierCombination (0 : RDivisor X) := fun {X} _ _ =>
    ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩
  refine isEffective_of_isNumericallyEquivalentOver_pullback k sY sZ hY hZ h hh hhb
    (L := 0) (L' := 0) hz
    ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp, fun j => j.elim0, by simp⟩
    hMc hnef hB hBG ?_
  rw [neg_add_cancel]
  exact ⟨hz, hz, fun C _ _ r₁ L₁ x₁ _ r₂ L₂ x₂
    h₁ h₂ => (IsRIntersectionNumber.eq_and_linear k sZ C).1 0 r₁ L₁ r₂ L₂ x₁ x₂ h₁ h₂⟩

/-- **The negativity lemma** for a proper birational morphism `h : Z ⟶ Y` of normal varieties over
an arbitrary field: if `-B` is nef over `Y` and the push-forward `h_* B` is effective, then `B` is
effective. -/
theorem isEffective_of_isRelativelyNef_neg_of_isEffective_transformDivisor_of_isProper
    {k : Type u} [Field k] {Y Z : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) (sZ : Z ⟶ Spec (.of k))
    [QuasiCompact sZ] [IsLocallyNoetherian Z] [IsNormal Z] (hY : IsNormalVariety k sY)
    (hZ : IsNormalVariety k sZ) (h : Z ⟶ Y) (hh : h ≫ sY = sZ) [IsProper h]
    (hhb : IsBirationalMorphism h) {B : RDivisor Z} (hnef : IsRelativelyNef k sZ h (-B))
    (hpush : (RationalMap.transformDivisor h.toRationalMap B).IsEffective) :
    B.IsEffective := by
  have : IsIntegral Z := hZ.1.toIsIntegral
  have : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have : IsNormal Y := hY.2
  refine isEffective_of_isRelativelyNef_neg_of_coeff_nonneg sY sZ hY hZ h hh hhb hnef
    fun P hP => ?_
  obtain ⟨Q, htr⟩ := exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor hY h
    (hh ▸ hZ) hhb P hP
  rw [DivisorWithCoeffs.coeff_apply, ← htr B]
  exact hpush Q

end MMP.Flips

namespace Helpers_lem_bsl_nef_not_contracted

@[deprecated AlgebraicGeometry.Scheme.RationalMap.compHom_compHom (since := "2026-11-28")]
alias compHom_comp_eq := AlgebraicGeometry.Scheme.RationalMap.compHom_compHom

end Helpers_lem_bsl_nef_not_contracted
