module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_model_boundary_codim_one`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_model_boundary_codim_one` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_model_boundary_codim_one

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace




/-- Dimension inequality for a prime of a noetherian algebra which is minimal over the extension of
its contraction. -/
lemma height_le_height_comap_of_minimal {A S : Type*} [CommRing A] [CommRing S]
    [IsNoetherianRing A] [IsNoetherianRing S] (φ : A →+* S) (P : Ideal S) [P.IsPrime]
    (h : ∀ Q : Ideal S, Q.IsPrime → Q ≤ P → P.comap φ ≤ Q.comap φ → Q = P) :
    P.height ≤ (P.comap φ).height := by
  letI := φ.toAlgebra
  haveI : (P.comap φ).IsPrime := Ideal.comap_isPrime φ P
  haveI : P.LiesOver (P.comap φ) := ⟨rfl⟩
  have key := Ideal.height_le_height_add_of_liesOver (R := A) (S := S) (P.comap φ) P
  have hI : Ideal.map (algebraMap A S) (P.comap φ) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    exact le_rfl
  set I := Ideal.map (algebraMap A S) (P.comap φ) with hIdef
  have h0 : (Ideal.map (Ideal.Quotient.mk I) P).height = 0 := by
    haveI : (Ideal.map (Ideal.Quotient.mk I) P).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by simpa using hI)
    have : (Ideal.map (Ideal.Quotient.mk I) P).height ≤ ((0 : ℕ) : ℕ∞) := by
      rw [Ideal.height_le_iff]
      intro q hq hlt
      exfalso
      set Q := Ideal.comap (Ideal.Quotient.mk I) q with hQ
      haveI : Q.IsPrime := Ideal.comap_isPrime _ q
      have hmap : Ideal.map (Ideal.Quotient.mk I) Q = q :=
        Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q
      have hcomapP : Ideal.comap (Ideal.Quotient.mk I) (Ideal.map (Ideal.Quotient.mk I) P) = P := by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
        refine sup_eq_left.2 ?_
        rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
        exact hI
      have hQP : Q ≤ P := by
        rw [← hcomapP]; exact Ideal.comap_mono hlt.le
      have hIQ : I ≤ Q := by
        intro x hx
        simp [hQ, Ideal.Quotient.eq_zero_iff_mem.2 hx]
      have hpQ : P.comap φ ≤ Q.comap φ := by
        rw [← Ideal.map_le_iff_le_comap]; exact hIQ
      have := h Q inferInstance hQP hpQ
      rw [← hmap, this] at hlt
      exact lt_irrefl _ hlt
    exact le_antisymm this bot_le
  simpa [h0] using key

/-- The coheight of a point of an affine open is the height of the corresponding prime. -/
lemma coheight_eq_height_primeIdealOf_aux {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) :
    Order.coheight (x : X) = (hU.primeIdealOf x).asIdeal.height := by
  have := hU.isLocalization_stalk x
  have h₂ := IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf x).asIdeal
    (X.presheaf.stalk (x : X))
  rw [ringKrullDim_stalk_eq_coheight] at h₂
  exact_mod_cast h₂

/-- For a morphism locally of finite type to a locally Noetherian scheme, the coheight of a point
`η` is at most the coheight of its image if `η` is minimal in its fibre among generizations. -/
lemma coheight_le_coheight_image {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
    [IsLocallyNoetherian Y] (η : X) (hη : ∀ η' : X, η' ⤳ η → f η' = f η → η' = η) :
    Order.coheight η ≤ Order.coheight (f η) := by
  obtain ⟨U', hU', hyU', -⟩ := exists_isAffineOpen_mem_and_subset
    (x := f η) (U := ⊤) trivial
  obtain ⟨V, hV, hxV, hVsub⟩ := exists_isAffineOpen_mem_and_subset
    (x := η) (U := f ⁻¹ᵁ U') hyU'
  have i : V ≤ f ⁻¹ᵁ U' := hVsub
  let φ : Γ(Y, U') →+* Γ(X, V) := (f.appLE U' V i).hom
  haveI : IsNoetherianRing Γ(Y, U') :=
    IsLocallyNoetherian.component_noetherian (X := Y) ⟨U', hU'⟩
  haveI : IsNoetherianRing Γ(X, V) := by
    have hft : φ.FiniteType :=
      HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨U', hU'⟩ ⟨V, hV⟩ i
    letI := φ.toAlgebra
    haveI : Algebra.FiniteType Γ(Y, U') Γ(X, V) := hft
    exact Algebra.FiniteType.isNoetherianRing Γ(Y, U') Γ(X, V)
  set x : V := ⟨η, hxV⟩ with hx
  set y : U' := ⟨f η, hyU'⟩ with hy
  have hcomm : ∀ q : PrimeSpectrum Γ(X, V),
      f (hV.fromSpec q) = hU'.fromSpec (PrimeSpectrum.comap φ q) := by
    intro q
    have := IsAffineOpen.SpecMap_appLE_fromSpec f hU' hV i
    exact (congrArg (fun g => g.base q) this).symm
  have hpy : hU'.primeIdealOf y = PrimeSpectrum.comap φ (hV.primeIdealOf x) := by
    apply hU'.fromSpec.isOpenEmbedding.injective
    rw [hU'.fromSpec_primeIdealOf, ← hcomm, hV.fromSpec_primeIdealOf]
  show Order.coheight (x : X) ≤ Order.coheight (y : Y)
  rw [coheight_eq_height_primeIdealOf_aux hV x, coheight_eq_height_primeIdealOf_aux hU' y, hpy]
  haveI := (hV.primeIdealOf x).isPrime
  refine height_le_height_comap_of_minimal φ (hV.primeIdealOf x).asIdeal ?_
  intro Q hQ hQP hpQ
  let q : PrimeSpectrum Γ(X, V) := ⟨Q, hQ⟩
  have hqx : q ≤ hV.primeIdealOf x := hQP
  have hspec : hV.fromSpec q ⤳ η := by
    have := ((PrimeSpectrum.le_iff_specializes q _).1 hqx).map hV.fromSpec.continuous
    rwa [hV.fromSpec_primeIdealOf x] at this
  have hcq : PrimeSpectrum.comap φ q = PrimeSpectrum.comap φ (hV.primeIdealOf x) :=
    PrimeSpectrum.ext (le_antisymm (Ideal.comap_mono hQP) hpQ)
  have himg : f (hV.fromSpec q) = f η := by
    rw [hcomm, hcq, ← hcomm, hV.fromSpec_primeIdealOf]
  have := hη _ hspec himg
  have hqe : q = hV.primeIdealOf x := by
    apply hV.fromSpec.isOpenEmbedding.injective
    rw [hV.fromSpec_primeIdealOf]; exact this
  exact congrArg PrimeSpectrum.asIdeal hqe

/-- Pure codimension one of the preimage of a closed set `B` under a flat morphism locally of finite
type to a locally Noetherian scheme, when `B` is of pure codimension one. -/
lemma coheight_eq_one_of_maximal_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [LocallyOfFiniteType f] [IsLocallyNoetherian Y] (B : Set Y) (hB : IsClosed B)
    (hY : ∀ Z' : IrreducibleCloseds Y,
      Maximal (fun W : IrreducibleCloseds Y ↦ (W : Set Y) ⊆ B) Z' → Order.coheight Z' = 1)
    (Z : IrreducibleCloseds X)
    (hZ : Maximal (fun W : IrreducibleCloseds X ↦ (W : Set X) ⊆ f ⁻¹' B) Z) :
    Order.coheight Z = 1 := by
  set e := irreducibleSetEquivPoints (α := X) with he
  set eY := irreducibleSetEquivPoints (α := Y) with heY
  set η : X := e Z with hη
  have hZe : e.symm η = Z := e.symm_apply_apply Z
  have hZη : (Z : Set X) = closure {η} := by
    rw [← hZe]; rfl
  have hηB : f η ∈ B := hZ.1 (hZη ▸ subset_closure rfl)
  have hgd : GeneralizingMap f := Flat.generalizingMap f
  -- minimality of `η` among generizations lying over `B`
  have K1 : ∀ η' : X, η' ⤳ η → f η' ∈ B → η' = η := by
    intro η' hsp hη'B
    have hsub : closure {η} ⊆ closure {η'} :=
      closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp))
        isClosed_closure
    let W : IrreducibleCloseds X := ⟨closure {η'}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hWB : (W : Set X) ⊆ f ⁻¹' B :=
      closure_minimal (Set.singleton_subset_iff.mpr hη'B) (hB.preimage f.continuous)
    have hZW : Z ≤ W := by
      show (Z : Set X) ⊆ closure {η'}
      rw [hZη]; exact hsub
    have hle : W ≤ Z := hZ.2 (y := W) hWB hZW
    have h1 : η' ∈ (Z : Set X) := hle (subset_closure rfl)
    rw [hZη] at h1
    have hsp'' : η ⤳ η' := specializes_iff_mem_closure.mpr h1
    exact (hsp.antisymm hsp'').eq
  -- the image point is a generic point of a component of `B`
  set ξ : Y := f η with hξ
  have hmax : Maximal (fun W : IrreducibleCloseds Y ↦ (W : Set Y) ⊆ B) (eY.symm ξ) := by
    refine ⟨?_, ?_⟩
    · show closure {ξ} ⊆ B
      exact closure_minimal (Set.singleton_subset_iff.mpr hηB) hB
    · intro W hWB hle
      set ξ' : Y := eY W with hξ'
      have hWe : eY.symm ξ' = W := eY.symm_apply_apply W
      have hWξ : (W : Set Y) = closure {ξ'} := by rw [← hWe]; rfl
      have hξW : ξ ∈ (W : Set Y) := hle (subset_closure rfl)
      have hsp : ξ' ⤳ ξ := specializes_iff_mem_closure.mpr (hWξ ▸ hξW)
      obtain ⟨η', hη'sp, hη'⟩ := hgd (a := η) (b := ξ') hsp
      have hξ'B : ξ' ∈ B := hWB (hWξ ▸ subset_closure rfl)
      have := K1 η' hη'sp (by rw [hη']; exact hξ'B)
      have hξξ' : ξ' = ξ := by rw [← hη', this]
      rw [← hWe, hξξ']
  have hcoξ : Order.coheight ξ = 1 := by
    rw [← Order.coheight_orderIso eY.symm ξ]
    exact hY _ hmax
  have hle : Order.coheight η ≤ Order.coheight ξ :=
    coheight_le_coheight_image f η (fun η' hsp hf => K1 η' hsp (by rw [hf]; exact hηB))
  have hge : 1 ≤ Order.coheight η := by
    have hnm : ¬ IsMax ξ := by
      rw [← Order.coheight_eq_zero, hcoξ]; exact one_ne_zero
    obtain ⟨ξ1, hξ1⟩ := not_isMax_iff.mp hnm
    obtain ⟨η1, hη1sp, hη1⟩ := hgd (a := η) (b := ξ1) (Scheme.le_iff_specializes.mp hξ1.le)
    have hlt : η < η1 := by
      refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hη1sp) ?_
      intro h
      have : η1 = η := ((Scheme.le_iff_specializes.mp h).antisymm hη1sp).eq.symm
      rw [this] at hη1
      exact hξ1.ne hη1
    have := Order.coheight_add_one_le hlt
    exact le_trans le_add_self this
  rw [← hZe, Order.coheight_orderIso]
  exact le_antisymm (hcoξ ▸ hle) hge

end Helpers_lem_tzn1_model_boundary_codim_one
