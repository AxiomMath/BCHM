module
public import MMP.AlgebraicGeometry.Divisor.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.GenericPoint

/-!
# Every prime divisor lifts along an algebraic extension of the base field

Let `k ⊆ L` be an algebraic field extension, `Z` a scheme over `k`, `Z_L = Z ×_{Spec k} Spec L`
and `θ : Z_L ⟶ Z` the first projection. For a prime divisor `D`, write `ξ_D` for the generic
point of `D`. For every prime divisor `P` of `Z` there is a prime divisor `Q` of `Z_L` with
`θ(ξ_Q) = ξ_P`; equivalently, the closure of `θ(ξ_Q)` is `P`.

## Main results

* `Mori.PrimeDivisor.exists_pullback_fst_genericPoint_eq`: every prime divisor `P` of `Z` is the
  closure of the image of the generic point of some prime divisor of `Z_L`.

## Implementation notes

[BCHM] states the lifting of prime divisors along `θ` for `Z` a normal integral scheme of finite
type over `k` with `Z_L` normal and integral. `exists_pullback_fst_genericPoint_eq` assumes neither
normality, integrality nor finite type, and uses only that `θ` is the base change of
`Spec L ⟶ Spec k` with `L` algebraic over `k`, through surjectivity of `θ` and, for each affine
open `Spec A` of `Z`, going down for the flat ring map `A → A ⊗_k L` and incomparability for the
integral ring map `A → A ⊗_k L`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.Mori.PrimeDivisor

/-- An open affine neighbourhood of any point of a scheme. -/
private theorem exists_isAffineOpen_mem {Z : Scheme.{u}} (z : Z) :
    ∃ V : Z.Opens, IsAffineOpen V ∧ z ∈ V := by
  obtain ⟨V, hV, hz, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens)
    (show z ∈ (⊤ : Z.Opens) from trivial)
  exact ⟨V, hV, hz⟩

/-- **Incomparability** for an integral morphism: two points of the source with the same image,
one a specialization of the other, coincide. -/
private theorem eq_of_specializes_of_isIntegralHom {X Z : Scheme.{u}} (θ : X ⟶ Z)
    [IsIntegralHom θ] (a b : X) (hab : a ⤳ b) (h : θ a = θ b) : a = b := by
  obtain ⟨V, hV, hz⟩ := exists_isAffineOpen_mem (θ b)
  have hU : IsAffineOpen (θ ⁻¹ᵁ V) := IsAffineHom.isAffine_preimage V hV
  have hbU : b ∈ θ ⁻¹ᵁ V := hz
  have haU : a ∈ θ ⁻¹ᵁ V := hab.mem_open (θ ⁻¹ᵁ V).isOpen hbU
  obtain ⟨qa, rfl⟩ : a ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact haU
  obtain ⟨qb, rfl⟩ : b ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hbU
  have hsq : Spec.map (θ.app V) ≫ hV.fromSpec = hU.fromSpec ≫ θ := by
    have := IsAffineOpen.SpecMap_appLE_fromSpec θ hV hU le_rfl
    rwa [Scheme.Hom.appLE_eq_app] at this
  have hint := IsIntegralHom.isIntegral_app θ V hV
  have key : ∀ q, θ (hU.fromSpec q) = hV.fromSpec (Spec.map (θ.app V) q) := by
    intro q
    calc θ (hU.fromSpec q) = (hU.fromSpec ≫ θ) q := rfl
      _ = (Spec.map (θ.app V) ≫ hV.fromSpec) q := by rw [hsq]
      _ = _ := rfl
  rw [key, key] at h
  have hinj := (Scheme.Hom.isOpenEmbedding hV.fromSpec).injective h
  have hspec : qa ⤳ qb :=
    (Scheme.Hom.isOpenEmbedding hU.fromSpec).isInducing.specializes_iff.mp hab
  by_contra hne
  have hne' : qa ≠ qb := fun e => hne (by rw [e])
  letI : Algebra Γ(Z, V) Γ(X, θ ⁻¹ᵁ V) := (θ.app V).hom.toAlgebra
  haveI : Algebra.IsIntegral Γ(Z, V) Γ(X, θ ⁻¹ᵁ V) := ⟨hint⟩
  haveI := qa.isPrime
  have hlt : qa.asIdeal < qb.asIdeal :=
    lt_of_le_of_ne ((PrimeSpectrum.le_iff_specializes _ _).mpr hspec)
      (fun e => hne' (PrimeSpectrum.ext e))
  exact (Ideal.IsIntegral.under_lt_under (R := Γ(Z, V)) hlt).ne
    (congrArg PrimeSpectrum.asIdeal hinj)

/-- A generalizing map with incomparability preserves the coheight of points: chains of
generizations lift (going down) and map to strict chains (incomparability). -/
private theorem coheight_eq_of_generalizingMap {X Z : Scheme.{u}} (θ : X ⟶ Z)
    (hG : GeneralizingMap θ) (hI : ∀ a b : X, a ⤳ b → θ a = θ b → a = b) (y : X) :
    Order.coheight y = Order.coheight (θ y) := by
  have hlt : StrictMono θ := by
    intro a b hab
    rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes] at hab ⊢
    refine ⟨hab.1.map θ.continuous, fun h => hab.2 ?_⟩
    have : θ b = θ a := (h.antisymm (hab.1.map θ.continuous)).eq.symm
    rw [hI b a hab.1 this]
  refine Order.coheight_eq_of_strictMono θ hlt ?_ y
  intro a z haz
  rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes] at haz
  obtain ⟨a', ha', rfl⟩ := hG haz.1
  refine ⟨a', ?_, rfl⟩
  rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes]
  exact ⟨ha', fun h => haz.2 (h.map θ.continuous)⟩

/-- Every prime divisor `P` of a `k`-scheme `Z` lifts along an algebraic extension `L` of `k`:
with `θ : Z ×_{Spec k} Spec L ⟶ Z` the first projection, there is a prime divisor `Q` of the base
change whose generic point maps to the generic point of `P`, so that `P` is the closure of
`θ(ξ_Q)`. -/
@[mmp "lem_bfd_field_extension_primes_surjective"]
public theorem exists_pullback_fst_genericPoint_eq {k L : Type u} [Field k] [Field L]
    [Algebra k L] [Algebra.IsAlgebraic k L] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    (P : PrimeDivisor Z) :
    ∃ Q : PrimeDivisor (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k L)))),
      P.support =
          closure {pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) Q.genericPoint} ∧
        pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) Q.genericPoint =
          P.genericPoint := by
  haveI : IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    rw [IsIntegralHom.SpecMap_iff]
    have : Algebra.IsIntegral k L := inferInstance
    exact this.isIntegral
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    show RingHom.Flat (algebraMap k L)
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k L))) := inferInstance
  set θ := pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k L))) with hθ
  haveI : IsIntegralHom θ := inferInstance
  haveI : Flat θ := inferInstance
  haveI : Surjective θ := inferInstance
  obtain ⟨y, hy⟩ := Surjective.surj (f := θ) P.genericPoint
  have hco : Order.coheight y = 1 := by
    rw [coheight_eq_of_generalizingMap θ (Flat.generalizingMap θ)
      (eq_of_specializes_of_isIntegralHom θ) y, hy]
    exact AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
  have hg : MMP.Mori.PrimeDivisor.genericPoint
      (AlgebraicGeometry.PrimeDivisor.ofCoheightOne y hco) = y :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y hco
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne y hco, ?_, ?_⟩
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, hg, hy]
  · rw [hg, hy]

end MMP.Mori.PrimeDivisor
