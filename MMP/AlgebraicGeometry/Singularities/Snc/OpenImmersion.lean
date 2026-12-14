module

public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical

/-!
# Snc divisors along open immersions

Let `D` be a simple normal crossing divisor, in the sense of Kollár et al., on a scheme `B` locally
of finite type over a field `k`. If `j : A ⟶ B` is an open immersion, the restriction of `D` to
`A` is again snc: its components are open subschemes of the components of `D`, hence smooth, and
the local condition at a closed point `x` of `A` is the local condition at `j x`, a closed point
of `B` because `B` is a Jacobson space. A reduced effective divisor whose components are among
those of `D` is snc as well, by forgetting the parameters of the omitted components.

Two facts that go with these restrictions are recorded alongside: if `f ∣_ V` is an isomorphism,
then `V` is an open subscheme of the source of `f` over its inclusion in the target; and a reduced
effective divisor is the reduced divisor on its own support.

## Main results

* `MMP.Flips.IsSNCDivisor.of_support_subset`: a reduced effective divisor supported on an snc
  divisor is snc.
* `MMP.Flips.IsSNCDivisor.comapDomain_primeDivisorMap`: the restriction of an snc divisor along an
  open immersion is snc.
* `AlgebraicGeometry.Scheme.Hom.exists_isOpenImmersion_comp_eq_ι`: an open over which a morphism
  is an isomorphism embeds into its source.
* `MMP.Intersection.IsReducedEffective.reducedDivisor_toRDivisor`: `[G]_red = G` for a reduced
  effective divisor `G`.
* `MMP.Mori.QDivisor.toRDivisor_smul`: regarding a `ℚ`-divisor as an `ℝ`-divisor commutes with
  rational multiples.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- A reduced effective divisor whose components are among those of an snc divisor is snc. -/
theorem IsSNCDivisor.of_support_subset {k : Type u} [Field k] {Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} {D D' : Divisor Y} (hD : IsSNCDivisor sY D)
    (hD' : ∀ P, D'.coeff P = 0 ∨ D'.coeff P = 1) (h : D'.support ⊆ D.support) :
    IsSNCDivisor sY D' := by
  refine ⟨hD', fun E hE => hD.2.1 E (h hE), fun p hp => ?_⟩
  obtain ⟨n, z, j, hz, hj, hloc⟩ := hD.2.2 p hp
  exact ⟨n, z, fun E => j ⟨E.1, h E.2.1, E.2.2⟩, hz,
    fun a b hab => Subtype.ext (Subtype.mk.inj (hj hab)), fun E => hloc ⟨E.1, h E.2.1, E.2.2⟩⟩

/-- The restriction of an snc divisor on a scheme locally of finite type over a field along an
open immersion is snc. -/
theorem IsSNCDivisor.comapDomain_primeDivisorMap {k : Type u} [Field k] {A B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} [LocallyOfFiniteType sB] {S : Divisor B} (hS : IsSNCDivisor sB S)
    (j : A ⟶ B) [IsOpenImmersion j] :
    IsSNCDivisor (j ≫ sB) (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) S
      (OpenWeilRestriction.primeDivisorMap_injective j).injOn : Divisor A) := by
  refine ⟨fun E => hS.1 _, fun E hE => ?_, fun p hp => ?_⟩
  · set P := OpenWeilRestriction.primeDivisorMap j E
    have hsm := hS.2.1 P (by simpa [Finsupp.mem_support_iff] using hE)
    have : LocallyOfFinitePresentation (P.idealSheaf.subschemeι ≫ sB) :=
      (LocallyOfFinitePresentation.iff_locallyOfFiniteType
        (f := P.idealSheaf.subschemeι ≫ sB)).mpr inferInstance
    refine (Threefold.Mori.OpenRestriction.isSmoothScheme_comap_iff j sB P.idealSheaf
      E.idealSheaf (Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap j E)).mpr
      fun z _ => ?_
    rw [← smoothLocus_eq_smoothLocus, hsm]
    trivial
  · have := LocallyOfFiniteType.jacobsonSpace sB
    have hjp : p ∈ j ⁻¹' closedPoints B := by
      rw [j.isOpenEmbedding.preimage_closedPoints]
      exact hp
    exact (Threefold.Mori.OpenRestriction.sncStalk_restrict_iff j S p).mpr (hS.2.2 _ hjp)

end MMP.Flips

namespace AlgebraicGeometry.Scheme.Hom

/-- If `f ∣_ V` is an isomorphism, then `V` embeds into the source of `f` as an open subscheme
lying over its inclusion in the target. -/
theorem exists_isOpenImmersion_comp_eq_ι {Y X : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens)
    [IsIso (f ∣_ V)] : ∃ j : V.toScheme ⟶ Y, IsOpenImmersion j ∧ j ≫ f = V.ι :=
  ⟨inv (f ∣_ V) ≫ (f ⁻¹ᵁ V).ι, inferInstance, by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]⟩

end AlgebraicGeometry.Scheme.Hom

namespace MMP.Intersection

open MMP.Mori

/-- The reduced divisor on the support of a reduced effective divisor is the divisor itself. -/
theorem IsReducedEffective.reducedDivisor_toRDivisor {Y : Scheme.{u}} {G : Divisor Y}
    (hG : IsReducedEffective G) : reducedDivisor (Divisor.toRDivisor G) = G := by
  classical
  ext P
  rw [reducedDivisor, coeff_reducedDivisorOf]
  have hmem : P ∈ (Divisor.toRDivisor G).support ↔ G.coeff P ≠ 0 := by
    rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor]
    exact_mod_cast Iff.rfl
  rcases hG P with h | h <;> simp [hmem, h]

end MMP.Intersection

namespace MMP.Mori.QDivisor

/-- Regarding a `ℚ`-divisor as an `ℝ`-divisor commutes with multiplication by a rational. -/
theorem toRDivisor_smul {X : Scheme.{u}} (q : ℚ) (D : QDivisor X) :
    toRDivisor (q • D) = (q : ℝ) • toRDivisor D := by
  ext P
  simp [coeff_toRDivisor, DivisorWithCoeffs.coeff_smul]

end MMP.Mori.QDivisor
