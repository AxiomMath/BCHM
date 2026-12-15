module
public import MMP.AlgebraicGeometry.Toric.ToricBoundaryDivisor
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The boundary of a toroidal chart model is a divisor

Let `k` be a field, `Q` a toric monoid, `θ : P → Q` a homomorphism of commutative monoids and
`u : V → 𝔸_P = Spec k[P]` a smooth morphism of schemes. The *model*
`M = V ×_{𝔸_P} 𝔸_Q × 𝔸^n` (with `n` finite) carries the boundary
`∂M = V ×_{𝔸_P} ∂𝔸_Q × 𝔸^n`, the preimage of the toric boundary `∂𝔸_Q` under the projection
`ϖ : M → 𝔸_Q`. The boundary is empty or of pure codimension one in `M`.

Indeed `ϖ` is smooth (a base change of `u` followed by the projection of an affine space), hence
flat. If `η` is the generic point of an irreducible component of `∂M = ϖ⁻¹(∂𝔸_Q)`, going down for
`ϖ` shows that `ξ = ϖ(η)` is the generic point of an irreducible component of `∂𝔸_Q`, which has
codimension one (`coheight_eq_one_of_maximal_subset_support_monoidToricBoundary`); and `η` is a
generic point of the fibre `ϖ⁻¹(ξ)`, so the dimension formula for the flat local homomorphism
`𝒪_{𝔸_Q,ξ} → 𝒪_{M,η}` gives `dim 𝒪_{M,η} = 1 + 0 = 1`.

## Main results

* `coheight_eq_one_of_maximal_subset_support_toroidalModelBoundary`: every irreducible component
  of the boundary `∂M` of the model `M` has codimension one in `M`.

## Implementation notes

* The model is written as in `ToroidalChartOverBase`: `M` is the relative affine space
  `𝔸(n; V ×_{𝔸_P} 𝔸_Q)`, the morphism `𝔸_Q → 𝔸_P` is `Spec.map` of
  `AddMonoidAlgebra.mapDomainRingHom k θ`, and `∂M` is the scheme-theoretic preimage
  (`Scheme.IdealSheafData.comap`) of `monoidToricBoundary k Q` under the structure morphism of the
  affine space followed by the second projection of the fibre product.
* For a toroidal chart `c : ToroidalChartOverBase sB DB f DW w`, `P = ℕ^r`, `u` is the morphism
  `(u_1, …, u_r) : V → 𝔸^r` given by the functions `c.u` of the base chart (`IsBaseChart`), and
  `n = Fin c.m`. Only the smoothness of `u` is used, so the result is stated for an arbitrary
  commutative monoid `P`, an arbitrary homomorphism `θ` and an arbitrary smooth `u`; the
  conditions on `c.θ` and the remaining conditions of `IsBaseChart` play no role.
* As in `coheight_eq_one_of_maximal_subset_support_monoidToricBoundary`, the codimension of an
  irreducible closed subset `Z` of `M` is its coheight in `TopologicalSpace.IrreducibleCloseds M`,
  and the irreducible components of the closed set `∂M` are the irreducible closed subsets maximal
  among those contained in its support. "Empty or of pure codimension one" is the statement that
  each of them has coheight one; when `∂M` is empty it is vacuous.
* Abramovich and Karu work over `ℂ`; the argument works over any field.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), arXiv:alg-geom/9707012.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace MMP

/-- Dimension inequality for a prime of a noetherian algebra which is minimal over the extension of
its contraction. -/
private lemma height_le_height_comap_of_minimal {A S : Type*} [CommRing A] [CommRing S]
    [IsNoetherianRing A] [IsNoetherianRing S] (φ : A →+* S) (P : Ideal S) [P.IsPrime]
    (h : ∀ Q : Ideal S, Q.IsPrime → Q ≤ P → P.comap φ ≤ Q.comap φ → Q = P) :
    P.height ≤ (P.comap φ).height := by
  letI := φ.toAlgebra
  haveI : (P.comap φ).IsPrime := Ideal.comap_isPrime φ P
  haveI : P.LiesOver (P.comap φ) := ⟨rfl⟩
  have key := Ideal.height_le_height_add_of_liesOver (R := A) (S := S) (P.comap φ) P
  have hI : Ideal.map (algebraMap A S) (P.comap φ) ≤ P :=
    Ideal.map_le_iff_le_comap.2 le_rfl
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
        rw [← hcomapP]
        exact Ideal.comap_mono hlt.le
      have hIQ : I ≤ Q := by
        intro x hx
        simp [hQ, Ideal.Quotient.eq_zero_iff_mem.2 hx]
      have hpQ : P.comap φ ≤ Q.comap φ :=
        Ideal.map_le_iff_le_comap.1 hIQ
      have := h Q inferInstance hQP hpQ
      rw [← hmap, this] at hlt
      exact lt_irrefl _ hlt
    exact le_antisymm this bot_le
  simpa [h0] using key

/-- The coheight of a point of an affine open is the height of the corresponding prime. -/
private lemma coheight_eq_height_primeIdealOf_aux {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : U) :
    Order.coheight (x : X) = (hU.primeIdealOf x).asIdeal.height := by
  have := hU.isLocalization_stalk x
  have h₂ := IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf x).asIdeal
    (X.presheaf.stalk (x : X))
  rw [ringKrullDim_stalk_eq_coheight] at h₂
  exact_mod_cast h₂

/-- For a morphism locally of finite type to a locally Noetherian scheme, the coheight of a point
`η` is at most the coheight of its image if `η` is minimal in its fibre among generizations. -/
private lemma coheight_le_coheight_image {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]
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
  exact congrArg PrimeSpectrum.asIdeal <| hV.fromSpec.isOpenEmbedding.injective <|
    this.trans (hV.fromSpec_primeIdealOf x).symm

/-- If `η` is the generic point of a maximal irreducible closed subset `Z` of `f ⁻¹' B`, then `η`
has no proper generization mapping into `B`. -/
private lemma eq_of_specializes_of_maximal_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) (B : Set Y)
    (hB : IsClosed B) (Z : IrreducibleCloseds X)
    (hZ : Maximal (fun W : IrreducibleCloseds X ↦ (W : Set X) ⊆ f ⁻¹' B) Z) (η : X)
    (hZη : (Z : Set X) = closure {η}) :
    ∀ η' : X, η' ⤳ η → f η' ∈ B → η' = η := by
  intro η' hsp hη'B
  have hsub : closure {η} ⊆ closure {η'} :=
    closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp))
      isClosed_closure
  let W : IrreducibleCloseds X := ⟨closure {η'}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hWB : (W : Set X) ⊆ f ⁻¹' B :=
    closure_minimal (Set.singleton_subset_iff.mpr hη'B) (hB.preimage f.continuous)
  have hZW : Z ≤ W := by
    show (Z : Set X) ⊆ closure {η'}
    rw [hZη]
    exact hsub
  have hle : W ≤ Z := hZ.2 (y := W) hWB hZW
  have h1 : η' ∈ (Z : Set X) := hle (subset_closure rfl)
  rw [hZη] at h1
  exact (hsp.antisymm (specializes_iff_mem_closure.mpr h1)).eq

/-- Pure codimension one of the preimage of a closed set `B` under a flat morphism locally of
finite type to a locally Noetherian scheme, when `B` is of pure codimension one. -/
private lemma coheight_eq_one_of_maximal_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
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
  have K1 := eq_of_specializes_of_maximal_preimage f B hB Z hZ η hZη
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
      rw [← Order.coheight_eq_zero, hcoξ]
      exact one_ne_zero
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

/-- **The boundary of the model is a divisor.** Let `k` be a field, `Q` a toric monoid,
`θ : P →+ Q` a monoid homomorphism and `u : V ⟶ 𝔸_P = Spec k[P]` a smooth morphism, and let
`M = 𝔸(n; V ×_{𝔸_P} 𝔸_Q)` with `n` finite. Then every irreducible component `Z` of the boundary
`∂M = V ×_{𝔸_P} ∂𝔸_Q × 𝔸^n`, the preimage of `∂𝔸_Q` under the projection `M ⟶ 𝔸_Q`, has
codimension one in `M`: `Order.coheight Z = 1` in the poset of irreducible closed subsets of
`M`. -/
@[mmp "lem_tzn1_model_boundary_codim_one"]
public theorem coheight_eq_one_of_maximal_subset_support_toroidalModelBoundary
    (k : Type u) [Field k] {P Q : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    [IsToricAddMonoid Q] {V : Scheme.{u}} (u : V ⟶ Spec (.of (AddMonoidAlgebra k P))) [Smooth u]
    (θ : P →+ Q) (n : Type u) [Finite n]
    (Z : IrreducibleCloseds
      𝔸(n; pullback u (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))))
    (hZ : Maximal (fun W : IrreducibleCloseds
        𝔸(n; pullback u (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↦
      (W : Set 𝔸(n; pullback u
        (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))) ⊆
        ((monoidToricBoundary k Q).comap ((𝔸(n; pullback u
          (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
            pullback.snd u (Spec.map (CommRingCat.ofHom
              (AddMonoidAlgebra.mapDomainRingHom k θ))))).support) Z) :
    Order.coheight Z = 1 := by
  obtain ⟨-, hN, -⟩ := isDomain_isNoetherianRing_isIntegrallyClosed_addMonoidAlgebra k Q
  haveI : Smooth ((𝔸(n; pullback u
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
        pullback.snd u (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) :=
    inferInstance
  haveI : IsLocallyNoetherian (Spec (.of (AddMonoidAlgebra k Q))) := inferInstance
  refine coheight_eq_one_of_maximal_preimage
    ((𝔸(n; pullback u
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))) ↘ _) ≫
        pullback.snd u (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))))
    ((monoidToricBoundary k Q).support : Set (Spec (.of (AddMonoidAlgebra k Q))))
    (monoidToricBoundary k Q).support.isClosed
    (fun Z' hZ' ↦ coheight_eq_one_of_maximal_subset_support_monoidToricBoundary k Q Z' hZ') Z ?_
  rwa [Scheme.IdealSheafData.support_comap] at hZ

end MMP
