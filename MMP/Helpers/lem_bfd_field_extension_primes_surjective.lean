module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
Helpers of card `lem_bfd_field_extension_primes_surjective`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bfd_field_extension_primes_surjective` is a card.
-/

@[expose] public section

namespace Helpers_lem_bfd_field_extension_primes_surjective

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- An open affine neighbourhood of any point of a scheme. -/
theorem exists_isAffineOpen_mem {Z : Scheme.{u}} (z : Z) :
    ∃ V : Z.Opens, IsAffineOpen V ∧ z ∈ V := by
  obtain ⟨V, hV, hz, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens)
    (show z ∈ (⊤ : Z.Opens) from trivial)
  exact ⟨V, hV, hz⟩

/-- **Incomparability** for an integral morphism: two points of the source with the same image,
one a specialization of the other, coincide. -/
theorem eq_of_specializes_of_isIntegralHom {X Z : Scheme.{u}} (θ : X ⟶ Z)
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
  have := Ideal.IsIntegral.under_lt_under (R := Γ(Z, V)) hlt
  apply this.ne
  exact congrArg PrimeSpectrum.asIdeal hinj

/-- A generalizing map with incomparability preserves the coheight of points: chains of
generizations lift (going down) and map to strict chains (incomparability). -/
theorem coheight_eq_of_generalizingMap {X Z : Scheme.{u}} (θ : X ⟶ Z)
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

end Helpers_lem_bfd_field_extension_primes_surjective
