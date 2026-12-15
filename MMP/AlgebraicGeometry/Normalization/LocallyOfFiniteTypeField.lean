module

public import MMP.Attr
public import StacksFrontier.AlgebraicGeometry.Etale.FpqcDescentApplication.OpenImmersion
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Components
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.EtaleBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic

/-!
# Normalization of schemes locally of finite type over a field

Let `Y` be a scheme of finite type over a field `k` and `ν : Yᵛ ⟶ Y` the normalization of `Y`
(`AlgebraicGeometry.Scheme.normalization`), the relative normalization of `Y` in the disjoint
union of the spectra of the residue fields at the generic points of the irreducible components of
`Y`. Then `Yᵛ` is a finite disjoint union of normal integral schemes and `ν` is finite and
surjective. For every open `U ⊆ Y` the restriction `ν⁻¹(U) ⟶ U` is the normalization of `U`,
and it is an isomorphism when `U` is normal. A morphism `g : Z ⟶ Y` from a normal scheme
carrying the generic points of the irreducible components of `Z` to generic points of
irreducible components of `Y` factors uniquely through `ν`. If `Y = Spec R` with `R` reduced,
then `Yᵛ = Spec ∏ᵢ R'ᵢ` over `Y`, where `𝔮ᵢ` runs over the minimal primes of `R` and `R'ᵢ` is
the integral closure of `R ⧸ 𝔮ᵢ` in the fraction field of `R ⧸ 𝔮ᵢ`.

## Main results

* `normalization_structure_of_locallyOfFiniteType`: `Yᵛ` is a finite disjoint union of normal
  integral schemes, `ν` is finite, surjective, compatible with restriction to opens and universal
  for morphisms from normal schemes preserving generic points, and over `Y = Spec R` with `R`
  reduced `Yᵛ` is the spectrum of the product of the integral closures of `R ⧸ 𝔮ᵢ`.

## Implementation notes

The base field `k` is arbitrary, and finite type is expressed as `LocallyOfFiniteType` together
with `QuasiCompact` for the structure morphism. The finite-type hypothesis is used only for the
finiteness of `ν` (a scheme locally of finite type over a field is Nagata) and for the finiteness
of the set of components of `Yᵛ` (`Y` is quasi-compact).

`AlgebraicGeometry.Scheme.normalization` is only defined when every quasi-compact open of `Y` has
finitely many irreducible components, so `normalization_structure_of_locallyOfFiniteType` takes a
proof `hY` that every quasi-compact open of `Y` has finitely many irreducible components as an
argument. Every quasi-compact open of a locally Noetherian scheme, in particular of `Y`, has
finitely many irreducible components, and the normalization does not depend on `hY`. In the
restriction property each open `U ⊆ Y` is quantified together with a proof that every
quasi-compact open of `U` has finitely many irreducible components.

The condition that each irreducible component of `Z` dominates an irreducible component of `Y`
is stated as the generic point of every irreducible component of `Z` mapping to the generic point
of an irreducible component of `Y`, which is equivalent since schemes are sober.

In the affine case the product `∏ᵢ R'ᵢ` is indexed by the set `minimalPrimes R` itself, and `R`
maps to it through the quotient maps `R ⟶ R ⧸ 𝔮ᵢ ⟶ R'ᵢ`.

## References

* [Stacks Project, Tag 035Q](https://stacks.math.columbia.edu/tag/035Q)
* [Stacks Project, Tag 035P](https://stacks.math.columbia.edu/tag/035P)
* [Stacks Project, Tag 035S](https://stacks.math.columbia.edu/tag/035S)
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace MMP

/-- **Normalization of a scheme of finite type over a field** (Stacks, Tags 035Q, 035P, 035S).
Let `Y` be of finite type over a field `k` and `ν : Yᵛ ⟶ Y` its normalization. Then `Yᵛ` is a
finite disjoint union of normal integral schemes; `ν` is finite and surjective; over every open
`U ⊆ Y`, `ν⁻¹(U) ⟶ U` is the normalization of `U`, and an isomorphism if `U` is normal; every
morphism from a normal scheme sending generic points of irreducible components to such generic
points factors uniquely through `ν`; and if `Y ≅ Spec R` with `R` reduced, then
`Yᵛ ≅ Spec ∏_{𝔮 minimal} (integral closure of R ⧸ 𝔮 in its fraction field)` over `Y`. -/
@[mmp "lem_tsr_lib_normalization_universal"]
public theorem normalization_structure_of_locallyOfFiniteType (k : Type u) [Field k]
    {Y : AlgebraicGeometry.Scheme.{u}} (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f]
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite) :
    (∃ (ι : Type u) (_ : Finite ι) (Z : ι → AlgebraicGeometry.Scheme.{u})
        (_ : ∀ i, IsNormal (Z i)) (_ : ∀ i, IsIntegral (Z i)),
        Nonempty (Y.normalizationScheme hY ≅ ∐ Z)) ∧
      IsFinite (Y.normalization hY) ∧ Surjective (Y.normalization hY) ∧
      (∀ (U : Y.Opens)
          (hU : ∀ V : U.toScheme.Opens, IsCompact (V : Set U.toScheme) →
            (irreducibleComponents V).Finite),
          ∃ e : (Y.normalization hY ⁻¹ᵁ U).toScheme ≅ U.toScheme.normalizationScheme hU,
            e.hom ≫ U.toScheme.normalization hU = Y.normalization hY ∣_ U) ∧
      (∀ U : Y.Opens, IsNormal U.toScheme → IsIso (Y.normalization hY ∣_ U)) ∧
      (∀ {Z : AlgebraicGeometry.Scheme.{u}} [IsNormal Z] (g : Z ⟶ Y),
          (∀ z ∈ genericPoints Z, g z ∈ genericPoints Y) →
          ∃! h : Z ⟶ Y.normalizationScheme hY, h ≫ Y.normalization hY = g) ∧
      (∀ (R : CommRingCat.{u}) [_root_.IsReduced R] (φ : Spec R ≅ Y),
          ∃ e : Y.normalizationScheme hY ≅ Spec (.of (∀ p : minimalPrimes R,
              integralClosure (R ⧸ (p : Ideal R)) (FractionRing (R ⧸ (p : Ideal R))))),
            e.hom ≫ Spec.map (CommRingCat.ofHom (Pi.ringHom fun p : minimalPrimes R ↦
                (algebraMap (R ⧸ (p : Ideal R)) (integralClosure (R ⧸ (p : Ideal R))
                  (FractionRing (R ⧸ (p : Ideal R))))).comp (Ideal.Quotient.mk (p : Ideal R))))
              ≫ φ.hom = Y.normalization hY) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian Y := {}
  have hres : ∀ (U : Y.Opens)
      (hU : ∀ V : U.toScheme.Opens, IsCompact (V : Set U.toScheme) →
        (irreducibleComponents V).Finite),
      ∃ e : (Y.normalization hY ⁻¹ᵁ U).toScheme ≅ U.toScheme.normalizationScheme hU,
        e.hom ≫ U.toScheme.normalization hU = Y.normalization hY ∣_ U := by
    intro U hU
    have hp := isPullback_normalizationSchemeMap_of_etale U.ι hY
    have hq := (isPullback_morphismRestrict (Y.normalization hY) U).flip
    exact ⟨hq.isoIsPullback _ _ hp, hq.isoIsPullback_hom_snd _ _ hp⟩
  refine ⟨?_, Scheme.isFinite_normalization
      (isNagataScheme_of_locallyOfFiniteType_over_field k f) hY,
    Scheme.surjective_normalization Y hY, hres, ?_, ?_, ?_⟩
  · obtain ⟨e, -⟩ := Y.exists_iso_normalizationScheme_sigma_reducedComponent hY
    have : Finite (irreducibleComponents Y) :=
      (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).to_subtype
    exact ⟨_, inferInstance, _, fun Z ↦ (Y.reducedComponent Z).isNormal_normalizationScheme _,
      fun _ ↦ inferInstance, ⟨e.symm⟩⟩
  · intro U hU
    obtain ⟨e, he⟩ := hres U (finite_irreducibleComponents_of_smooth U.ι hY)
    have := (U.toScheme.isIso_normalization_iff_isNormal
      (finite_irreducibleComponents_of_smooth U.ι hY)).2 hU
    rw [← he]
    infer_instance
  · intro Z _ g hg
    exact Scheme.existsUnique_lift_normalization hY g fun η ↦ hg η.1 η.2
  · intro R _ φ
    have : IsReduced Y := isReduced_of_isOpenImmersion φ.inv
    let eU : Spec (.of R) ≅ (⊤ : Y.Opens).toScheme := φ ≪≫ Y.topIso.symm
    have hA := finite_minimalPrimes_of_affine_open hY ⊤ eU
    letI : (p : minimalPrimes R) → Algebra R
        (integralClosure (R ⧸ (p : Ideal R)) (FractionRing (R ⧸ (p : Ideal R)))) := fun p ↦
      ((algebraMap (R ⧸ (p : Ideal R)) (integralClosure (R ⧸ (p : Ideal R))
        (FractionRing (R ⧸ (p : Ideal R))))).comp (Ideal.Quotient.mk (p : Ideal R))).toAlgebra
    obtain ⟨ψ⟩ := minimalPrimes.integralClosure_fractionRing_algEquiv_pi_quotient hA
    have : IsIso (Y.normalization hY ⁻¹ᵁ ⊤).ι := by
      rw [Scheme.Hom.preimage_top, ← Scheme.topIso_hom]; infer_instance
    refine ⟨(asIso (Y.normalization hY ⁻¹ᵁ ⊤).ι).symm ≪≫
      preimageNormalizationIsoSpecIntegralClosure hY ⊤ eU ≪≫
      Scheme.Spec.mapIso ψ.toRingEquiv.toCommRingCatIso.symm.op, ?_⟩
    have h1 := preimageNormalizationIsoSpecIntegralClosure_hom_comp hY ⊤ eU
    have h2 : CommRingCat.ofHom (Pi.ringHom fun p : minimalPrimes R ↦
        (algebraMap (R ⧸ (p : Ideal R)) (integralClosure (R ⧸ (p : Ideal R))
          (FractionRing (R ⧸ (p : Ideal R))))).comp (Ideal.Quotient.mk (p : Ideal R))) ≫
        ψ.toRingEquiv.toCommRingCatIso.inv =
        CommRingCat.ofHom (algebraMap R (integralClosure R (FractionRing R))) := by
      ext r
      exact congrArg Subtype.val (ψ.symm.commutes r)
    simp only [Iso.trans_hom, Iso.symm_hom, asIso_inv, Functor.mapIso_hom, Iso.op_hom,
      Scheme.Spec_map, Quiver.Hom.unop_op, Category.assoc]
    rw [← Spec.map_comp_assoc, h2, reassoc_of% h1]
    simp only [eU, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Scheme.topIso_hom, morphismRestrict_ι, IsIso.inv_hom_id_assoc]

end MMP
