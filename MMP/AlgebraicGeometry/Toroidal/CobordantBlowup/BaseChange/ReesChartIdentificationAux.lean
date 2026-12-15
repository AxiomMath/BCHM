module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_cb_blowup_base_change_identification`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_cb_blowup_base_change_identification` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_cb_blowup_base_change_identification

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial




theorem irreducibleComponents_finite_of_isNoetherian {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (U : X.Opens) :
    (irreducibleComponents U).Finite := by
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  have h := TopologicalSpace.NoetherianSpace.set (U : Set X)
  exact @TopologicalSpace.NoetherianSpace.finite_irreducibleComponents _ _ h

/-- A dense open subset of a noetherian space contains every generic point of an irreducible
component. -/
theorem mem_of_dense_isOpen_of_mem_genericPoints {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.NoetherianSpace X] {U : Set X} (hU : IsOpen U) (hd : Dense U) {x : X}
    (hx : x ∈ genericPoints X) : x ∈ U := by
  by_contra hxU
  have hZU : closure {x} ⊆ Uᶜ :=
    closure_minimal (by simpa using hxU) hU.isClosed_compl
  set C : Set (Set X) := irreducibleComponents X \ {closure {x}} with hC
  have hCfin : C.Finite :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).diff
  have hK : IsClosed (⋃ Z ∈ C, Z) :=
    hCfin.isClosed_biUnion (fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1)
  have hUK : U ⊆ ⋃ Z ∈ C, Z := by
    intro y hy
    refine Set.mem_biUnion (x := irreducibleComponent y)
      ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩ (mem_irreducibleComponent)
    intro h
    have : y ∈ closure {x} := by
      have h2 : irreducibleComponent y = closure {x} := h
      rw [← h2]; exact mem_irreducibleComponent
    exact hZU this hy
  have hall : (⋃ Z ∈ C, Z) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hd.closure_eq]
    exact closure_minimal hUK hK
  have hxK : x ∈ ⋃ Z ∈ C, Z := by rw [hall]; trivial
  obtain ⟨Z', hZ', hxZ'⟩ := Set.mem_iUnion₂.1 hxK
  have hle : closure {x} ⊆ Z' := closure_minimal (by simpa using hxZ')
    (isClosed_of_mem_irreducibleComponents Z' hZ'.1)
  have : closure {x} = Z' := hx.eq_of_le hZ'.1.prop hle
  exact hZ'.2 this.symm

/-- The relative normalization of an open immersion is, over the image, the identity: the
square `A ⟶ N`, `A ⟶ A`, `N ⟶ Z`, `A ⟶ Z` is a pullback. -/
theorem isPullback_toNormalization_of_isOpenImmersion {A Z : Scheme.{u}} (j : A ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j] :
    haveI : QuasiSeparated j := instQuasiSeparatedOfMonoScheme _
    IsPullback (Scheme.Hom.toNormalization j) (𝟙 A) (Scheme.Hom.fromNormalization j) j := by
  haveI : QuasiSeparated j := instQuasiSeparatedOfMonoScheme _
  have hs : IsIso (pullback.snd j j) := inferInstance
  have hfs : pullback.fst j j = pullback.snd j j := by
    rw [← cancel_mono j]; exact pullback.condition
  haveI : IsIso (Scheme.Hom.toNormalization (pullback.snd j j)) := inferInstance
  haveI : IsIso (Scheme.Hom.normalizationPullback j j) := inferInstance
  let δ : A ⟶ pullback j j := inv (pullback.snd j j)
  let Ψ : A ⟶ pullback (Scheme.Hom.fromNormalization j) j :=
    δ ≫ Scheme.Hom.toNormalization (pullback.snd j j) ≫ Scheme.Hom.normalizationPullback j j
  have hΨ : IsIso Ψ := by dsimp [Ψ]; infer_instance
  have h1 : Ψ ≫ pullback.snd _ _ = 𝟙 A := by
    simp [Ψ, δ]
  have h2 : Ψ ≫ pullback.fst _ _ = Scheme.Hom.toNormalization j := by
    simp [Ψ, δ, hfs]
  refine IsPullback.of_iso_pullback ⟨by simp⟩ (asIso Ψ) ?_ ?_
  · simpa using h2
  · simpa using h1



end Helpers_lem_tzn1_cb_blowup_base_change_identification
