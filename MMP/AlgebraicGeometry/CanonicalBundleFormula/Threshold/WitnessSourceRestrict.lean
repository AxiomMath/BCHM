module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOver
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverSourceLocal
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen

/-!
# Sub-lc pairs over an open under restriction of the source to a larger open

Let `f : X ⟶ Y` be a morphism with `X` a normal variety over a perfect field `k` with structure
morphism `s_X : X ⟶ Spec k`, `K` a canonical divisor of `X`, `B` an `ℝ`-divisor on `X` and
`t ∈ ℝ`. Let `U ⊆ U₁ ⊆ Y` be opens with `f⁻¹(U)` non-empty and `P_U` a Cartier divisor on `U`.
Write `X₁ = f⁻¹(U₁)` and `f₁ = f|_{X₁} : X₁ ⟶ Y`, so that `f₁⁻¹(U)` is `f⁻¹(U)`. Then
`(X, B|_{f⁻¹(U)} + t f^*P_U)` is sub-lc over `U` if and only if `(X₁, B|_{f⁻¹(U)} + t f₁^*P_U)`
is sub-lc over `U`, for `f₁` and the canonical divisor `K|_{X₁}`.

## Main results

* `Flips.exists_isPullback_isSubLcOver_iff_ι_comp`: the threshold condition of
  `Flips.lcThresholdOver` for an open `U` holds for `f` if and only if it holds for the
  restriction `f₁` of `f` to `f⁻¹(U₁)`, for any open `U₁ ⊇ U`.

## Implementation notes

The restriction `f₁` is the composite `(f ⁻¹ᵁ U₁).ι ≫ f`, a morphism to `Y` itself, and the
open subscheme `X₁` is a `k`-scheme through `(f ⁻¹ᵁ U₁).ι ≫ s_X`. The open `f₁⁻¹(U)` of `X₁` is
a scheme isomorphic to, but distinct from, the open `f⁻¹(U)` of `X`; the restriction of `B` to it
is `(B|_{X₁})|_{f₁⁻¹(U)}`.

As in `Flips.lcThresholdOver`, the pull-back `f^*P_U` is any divisor `P'` on `f⁻¹(U)` with
`Mori.Divisor.IsPullback (f ∣_ U) P_U hB P'`, where `hB` states that `f ∣_ U` maps no generic point
of an irreducible component of `f⁻¹(U)` into the support of `P_U`; both sides of the equivalence
assert this condition and the existence of such a pull-back together with the sub-lc condition.
The pull-back is unique by `Mori.Divisor.IsPullback.eq`.

The statement holds for every Cartier divisor `P_U` on `U`, in particular for `P|_U` with `P` a
prime divisor of `Y` with `η_P ∈ U`. Dominance of `f` is not assumed: for dominant `f` and
`η_P ∈ U` it gives the non-emptiness of `f⁻¹(U)` and the condition on generic points, which are
here an argument and part of the condition respectively. Normality of `X` and canonicity of `K`
are arguments, since the sub-lc condition for `f₁` only records them on `X₁`.

The base field is perfect so that log discrepancies over `f⁻¹(U)` computed in `X` and in `X₁`
are determined by the valuation and agree.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

section IsoPullback

variable {W V Y : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
  [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
  [IsLocallyNoetherian Y] [IsNormal Y]

/-- If `g` maps no generic point of an irreducible component of `V` into the support of `PU`,
then neither does `j ≫ g` for an isomorphism `j : W ⟶ V`. -/
private theorem notMem_supp_comp_of_isIso (j : W ⟶ V) [IsIso j] (g : V ⟶ Y) (PU : Divisor Y)
    (hB : ∀ Z : irreducibleComponents V, g (componentGenericPoint V Z) ∉ PU.supp)
    (Z : irreducibleComponents W) : (j ≫ g) (componentGenericPoint W Z) ∉ PU.supp := by
  have h1 : (j ≫ g) (componentGenericPoint W Z) =
      g (componentGenericPoint V (pointComponent (genericPoint V))) := by
    rw [MMP.Threefold.Mori.CanonUniq.componentGenericPoint_eq,
      MMP.Threefold.Mori.CanonUniq.componentGenericPoint_eq, Scheme.Hom.comp_apply,
      MMP.Positivity.map_genericPoint_eq_of_isDominant j]
  rw [h1]
  exact hB _

/-- The pull-backs of a Cartier divisor along `g` and along `j ≫ g`, for an isomorphism `j`,
correspond through `j`. -/
private theorem coeff_eq_of_isPullback_of_isIso [CompactSpace W] (j : W ⟶ V) [IsIso j]
    (g : V ⟶ Y) {PU : Divisor Y} (hC : PU.IsCartier)
    {hB : ∀ Z : irreducibleComponents V, g (componentGenericPoint V Z) ∉ PU.supp}
    {P' : Divisor V} (hpb : PU.IsPullback g hB P') {g₁ : W ⟶ Y} (hg : j ≫ g = g₁)
    {hB₁ : ∀ Z : irreducibleComponents W, g₁ (componentGenericPoint W Z) ∉ PU.supp}
    {P₁ : Divisor W} (hpb₁ : PU.IsPullback g₁ hB₁ P₁) (Q : Mori.PrimeDivisor W) :
    P₁.coeff Q = P'.coeff (OpenWeilRestriction.primeDivisorMap j Q) := by
  obtain ⟨P₂, hP₂⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant j
    (hpb.isCartier hC)
  have h1 := Divisor.IsPullback.comp hC hpb hP₂ (notMem_supp_comp_of_isIso j g PU hB)
  have h2 : PU.IsPullback g₁ hB₁ P₂ :=
    Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom hg h1
  rw [h2.eq hC hpb₁ |>.symm]
  exact MMP.Positivity.coeff_eq_of_isPullback Q _
    (OpenWeilRestriction.genericPoint_primeDivisorMap _ _).symm (hpb.isCartier hC) hP₂

end IsoPullback

/-- Let `f : X ⟶ Y` be a morphism from a normal variety `X` over a perfect field, with canonical
divisor `K`, let `B` be an `ℝ`-divisor on `X` and `t ∈ ℝ`, and let `U ≤ U₁` be opens of `Y` with
`f⁻¹(U)` non-empty and `P_U` a Cartier divisor on `U`. Then `(X, B|_{f⁻¹(U)} + t f^*P_U)` is
sub-lc over `U` (for some pull-back `f^*P_U` along `f ∣_ U`) if and only if
`(f⁻¹(U₁), B|_{f⁻¹(U)} + t f₁^*P_U)` is sub-lc over `U` for the restriction
`f₁ = (f ⁻¹ᵁ U₁).ι ≫ f` and the canonical divisor `K|_{f⁻¹(U₁)}`. -/
@[mmp "lem_cbf_threshold_local_witness_source"]
public theorem exists_isPullback_isSubLcOver_iff_ι_comp [PerfectField k] {Y : Scheme.{u}}
    [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) (n : ℕ) (K : Divisor X) (B : RDivisor X)
    (hX : IsNormalVariety k sX) (hK : K.IsCanonicalDivisor sX n) (t : ℝ) {U U₁ : Y.Opens}
    (hUU₁ : U ≤ U₁) [Nonempty (f ⁻¹ᵁ U)] (PU : Divisor U) (hC : PU.IsCartier) :
    haveI : Nonempty (f ⁻¹ᵁ U₁) :=
      Nonempty.map (fun x : f ⁻¹ᵁ U => (⟨x.1, hUU₁ x.2⟩ : f ⁻¹ᵁ U₁)) ‹_›
    haveI : Nonempty (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U) :=
      Nonempty.map (fun x : f ⁻¹ᵁ U =>
        (⟨⟨x.1, hUU₁ x.2⟩, x.2⟩ : ((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U)) ‹_›
    haveI : IsNoetherian X := {}
    haveI : CompactSpace (f ⁻¹ᵁ U₁) :=
      isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
    (∃ (hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
        (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉ PU.supp)
      (P' : Divisor (f ⁻¹ᵁ U)),
        PU.IsPullback (f ∣_ U) hB P' ∧
          IsSubLcOver sX f U n K (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')) ↔
    (∃ (hB₁ : ∀ Z : irreducibleComponents (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U),
        (((f ⁻¹ᵁ U₁).ι ≫ f) ∣_ U)
            (componentGenericPoint (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U) Z) ∉ PU.supp)
      (P₁ : Divisor (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U)),
        PU.IsPullback (((f ⁻¹ᵁ U₁).ι ≫ f) ∣_ U) hB₁ P₁ ∧
          IsSubLcOver ((f ⁻¹ᵁ U₁).ι ≫ sX) ((f ⁻¹ᵁ U₁).ι ≫ f) U n
            (K.restrictOpen (f ⁻¹ᵁ U₁))
            ((B.restrictOpen (f ⁻¹ᵁ U₁)).restrictOpen (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U) +
              t • Divisor.toRDivisor P₁)) := by
  haveI : IsNoetherian X := {}
  have hVV : f ⁻¹ᵁ U ≤ f ⁻¹ᵁ U₁ := f.preimage_mono hUU₁
  let x₀ : f ⁻¹ᵁ U := Classical.arbitrary (f ⁻¹ᵁ U)
  haveI : Nonempty (f ⁻¹ᵁ U₁) := ⟨⟨x₀.1, hVV x₀.2⟩⟩
  haveI : Nonempty ((f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U) := ⟨⟨⟨x₀.1, hVV x₀.2⟩, x₀.2⟩⟩
  haveI : CompactSpace (f ⁻¹ᵁ U) := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : CompactSpace (f ⁻¹ᵁ U₁) := isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  haveI : CompactSpace ((f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (NoetherianSpace.isCompact _)
  have hjι : ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U) ≫ (f ⁻¹ᵁ U).ι =
      ((f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ U₁).ι := morphismRestrict_ι _ _
  haveI : Surjective ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U) := ⟨fun y => ⟨⟨⟨y.1, hVV y.2⟩, y.2⟩, by
    apply (f ⁻¹ᵁ U).ι.isOpenEmbedding.injective
    have h := Scheme.Hom.comp_apply ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U) (f ⁻¹ᵁ U).ι ⟨⟨y.1, hVV y.2⟩, y.2⟩
    rw [hjι] at h
    exact h.symm.trans rfl⟩⟩
  haveI : IsIso ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U) :=
    (isIso_iff_isOpenImmersion_and_surjective _).2 ⟨inferInstance, inferInstance⟩
  have hjf : ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U) ≫ (f ∣_ U) = ((f ⁻¹ᵁ U₁).ι ≫ f) ∣_ U :=
    (morphismRestrict_comp (f ⁻¹ᵁ U₁).ι f U).symm
  have key := isSubLcOver_restrict_source_iff sX f U U₁ hUU₁ n K hX hK
  have hpdm : ∀ Q : Mori.PrimeDivisor ((f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U),
      OpenWeilRestriction.primeDivisorMap (f ⁻¹ᵁ U₁).ι
        (OpenWeilRestriction.primeDivisorMap ((f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U).ι Q) =
      OpenWeilRestriction.primeDivisorMap (f ⁻¹ᵁ U).ι
        (OpenWeilRestriction.primeDivisorMap ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U) Q) := fun Q => by
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [OpenWeilRestriction.genericPoint_primeDivisorMap]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hjι]
  have hD : ∀ (P' : Divisor (f ⁻¹ᵁ U)) (P₁ : Divisor (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U)),
      (∀ Q, P₁.coeff Q = P'.coeff
        (OpenWeilRestriction.primeDivisorMap ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U) Q)) →
      (B.restrictOpen (f ⁻¹ᵁ U₁)).restrictOpen (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U) +
          t • Divisor.toRDivisor P₁ =
        Finsupp.comapDomain
          (OpenWeilRestriction.primeDivisorMap (X := (f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U)
            ((f ⁻¹ᵁ U₁).ι ∣_ (f ⁻¹ᵁ U)))
          (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')
          (OpenWeilRestriction.primeDivisorMap_injective _).injOn := fun P' P₁ h => by
    ext Q
    have e : DivisorWithCoeffs.coeff (Finsupp.comapDomain
          (OpenWeilRestriction.primeDivisorMap (X := (f ⁻¹ᵁ U₁).ι ⁻¹ᵁ f ⁻¹ᵁ U)
            ((f ⁻¹ᵁ U₁).ι ∣_ (f ⁻¹ᵁ U)))
          (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')
          (OpenWeilRestriction.primeDivisorMap_injective _).injOn) Q =
        (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P').coeff
          (OpenWeilRestriction.primeDivisorMap ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U) Q) := rfl
    refine Eq.trans ?_ e.symm
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_restrictOpen, h]
    exact congrArg (· + _) (congrArg (fun Q' => B.coeff Q') (hpdm Q))
  constructor
  · rintro ⟨hB, P', hpb, hs⟩
    have hB₁ : ∀ Z : irreducibleComponents (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U),
        (((f ⁻¹ᵁ U₁).ι ≫ f) ∣_ U)
          (componentGenericPoint (((f ⁻¹ᵁ U₁).ι ≫ f) ⁻¹ᵁ U) Z) ∉ PU.supp := fun Z => by
      have := notMem_supp_comp_of_isIso ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U) (f ∣_ U) PU hB Z
      rwa [hjf] at this
    obtain ⟨P₁, hpb₁⟩ := hC.exists_isPullback hB₁
    refine ⟨hB₁, P₁, hpb₁, ?_⟩
    rw [hD P' P₁ (coeff_eq_of_isPullback_of_isIso _ (f ∣_ U) hC hpb hjf hpb₁)]
    exact (key _).mp hs
  · rintro ⟨hB₁, P₁, hpb₁, hs⟩
    have hB : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
        (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉ PU.supp := fun Z => by
      have := notMem_supp_comp_of_isIso (inv ((f ⁻¹ᵁ U₁).ι ∣_ f ⁻¹ᵁ U))
        (((f ⁻¹ᵁ U₁).ι ≫ f) ∣_ U) PU hB₁ Z
      rwa [← hjf, IsIso.inv_hom_id_assoc] at this
    obtain ⟨P', hpb⟩ := hC.exists_isPullback hB
    refine ⟨hB, P', hpb, ?_⟩
    rw [hD P' P₁ (coeff_eq_of_isPullback_of_isIso _ (f ∣_ U) hC hpb hjf hpb₁)] at hs
    exact (key _).mpr hs

end MMP.Flips
