module
public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
# Prime divisors under an algebraic extension of the base field

Let `k ⊆ L` be an algebraic field extension, `Z` a scheme over `k`, `Z_L = Z ×_k Spec L` and
`θ : Z_L → Z` the first projection. The image `θ(ξ_Q)` of the generic point `ξ_Q` of a prime
divisor `Q` of `Z_L` is the generic point of a prime divisor `P` of `Z`, namely the closure of
`θ(ξ_Q)`.

Over an affine open `Spec A ⊆ Z`, the projection `θ` is `Spec (A ⊗_k L) → Spec A`, which is flat
and integral. Incomparability for the integral extension `A → A ⊗_k L` bounds the height of
`ξ_Q` above by that of `θ(ξ_Q)`, and going down for the flat extension bounds it below, so
`θ(ξ_Q)` has codimension one in `Z`.

## Main results

* `exists_support_eq_closure_pullback_fst_genericPoint`: the closure of `θ(ξ_Q)` is a prime
  divisor of `Z`.

## Implementation notes

`exists_support_eq_closure_pullback_fst_genericPoint` holds for every scheme `Z` over `k`:
normality, integrality and finiteness of type of `Z` and of `Z_L` are not needed, since the
projection `θ` is flat and integral for any `Z`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori]
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace MMP.Mori.PrimeDivisor

private theorem lt_of_le_of_ne_scheme {X : Scheme.{u}} {x y : X} (h : x ≤ y) (hne : x ≠ y) :
    x < y :=
  lt_of_le_not_ge h fun h' => hne
    ((Scheme.le_iff_specializes.mp h').antisymm (Scheme.le_iff_specializes.mp h)).eq

/-- Incomparability for an integral morphism of schemes: two points in the same fibre, one a
generization of the other, coincide. -/
private theorem eq_of_specializes_of_apply_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f]
    {a b : X} (h : b ⤳ a) (hf : f a = f b) : a = b := by
  obtain ⟨U, hU, hfa, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤)
    (x := f a) trivial
  have hV : IsAffineOpen (f ⁻¹ᵁ U) := IsAffineHom.isAffine_preimage U hU
  have ha : a ∈ f ⁻¹ᵁ U := hfa
  have hb : b ∈ f ⁻¹ᵁ U := show f b ∈ U from hf ▸ hfa
  obtain ⟨a', ha'⟩ : a ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact ha
  obtain ⟨b', hb'⟩ : b ∈ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hb
  haveI := hV.isOpenImmersion_fromSpec
  haveI := hU.isOpenImmersion_fromSpec
  have hspec : b' ⤳ a' := by
    rw [← hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff, ha', hb']
    exact h
  have hint : (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.IsIntegral := by
    rw [Scheme.Hom.appLE_eq_app]
    exact f.isIntegral_app U hU
  have hcomm : ∀ x, hU.fromSpec ((Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) x) = f (hV.fromSpec x) :=
    fun x => by
      rw [← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec f hU hV le_rfl,
        Scheme.Hom.comp_apply]
  have hmap : (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) a' =
      (Spec.map (f.appLE U (f ⁻¹ᵁ U) le_rfl)) b' := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [hcomm, hcomm, ha', hb', hf]
  letI := (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  haveI : Algebra.IsIntegral _ _ := ⟨hint⟩
  haveI : b'.asIdeal.IsPrime := b'.isPrime
  have hle : b'.asIdeal ≤ a'.asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr hspec
  have heq : b' = a' := by
    refine PrimeSpectrum.ext (hle.eq_of_not_lt fun hlt => ?_)
    have := Ideal.IsIntegral.comap_lt_comap (R := Γ(Y, U)) hlt
    exact this.ne (congrArg PrimeSpectrum.asIdeal hmap).symm
  rw [← ha', ← hb', heq]

/-- Let `k ⊆ L` be an algebraic field extension, `Z` a scheme over `k` and
`θ : Z ×_k Spec L ⟶ Z` the projection. For a prime divisor `Q` of `Z ×_k Spec L`, the closure
of `θ(ξ_Q)` is (the support of) a prime divisor `P` of `Z`, whose generic point is `θ(ξ_Q)`. -/
@[mmp "lem_bfd_field_extension_prime_image"]
public theorem exists_support_eq_closure_pullback_fst_genericPoint {k L : Type u} [Field k]
    [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    (Q : PrimeDivisor (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))))) :
    ∃ P : PrimeDivisor Z,
      P.support =
          closure {pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) Q.genericPoint} ∧
        P.genericPoint =
          pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) Q.genericPoint := by
  set θ := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L)))
  have hint0 : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    rw [IsIntegralHom.SpecMap_iff]
    exact Algebra.IsIntegral.isIntegral
  have hflat0 : Flat (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    change (algebraMap k L).Flat
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  haveI : IsIntegralHom θ := inferInstance
  haveI : Flat θ := inferInstance
  have hmono : StrictMono θ := by
    intro a b hab
    have h1 : b ⤳ a := Scheme.le_iff_specializes.mp hab.le
    refine lt_of_le_of_ne_scheme (Scheme.le_iff_specializes.mpr (h1.map θ.continuous))
      fun h => ?_
    exact hab.ne (eq_of_specializes_of_apply_eq θ h1 h)
  have hlift : ∀ (a : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L))) : Scheme.{u}))
      (b : Z), θ a < b → ∃ a', a < a' ∧ θ a' = b := by
    intro a b hab
    obtain ⟨a', ha', rfl⟩ := Flat.generalizingMap θ
      (Scheme.le_iff_specializes.mp hab.le : b ⤳ θ a)
    exact ⟨a', lt_of_le_of_ne_scheme (Scheme.le_iff_specializes.mpr ha')
      fun h => hab.ne (by rw [h]), rfl⟩
  have hcoh : Order.coheight (θ Q.genericPoint) = 1 := by
    rw [← Order.coheight_eq_of_strictMono θ hmono hlift]
    exact Q.coheight_genericPoint
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hcoh, ?_, ?_⟩
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne]
  · exact AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _

end MMP.Mori.PrimeDivisor
