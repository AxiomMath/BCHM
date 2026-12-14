module

public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties

/-!
# Representatives of birational maps, and centres of valuation rings

Let `φ : X ⤏ Y` be a birational map of integral schemes and `g` a representative of `φ`, a
morphism from a dense open `dom g ⊆ X` to `Y`. Then `g` is an open immersion on a nonempty open
subset of its domain, so it is dominant. If `θ : K(Y) → K(X)` is the identification of function
fields induced by `φ`, then `θ` is surjective, and on the function field of `dom g` it agrees with
`g^*`.

A discrete valuation ring `O` with fraction field `K` is a maximal proper subring of `K`: every
subring of `K` that contains `O` and is not all of `K` is `O` itself.

On an integral separated scheme `X`, a valuation ring `R` of the function field dominates the local
ring of at most one point (valuative criterion of separatedness); in particular a point of `X` is
determined by its local ring, once that local ring is a valuation ring of `K(X)`.

## Main results

* `MMP.Mori.RationalMap.IsBirational.exists_isOpenImmersion_homOfLE_comp`: a representative `g`
  of a birational map is an open immersion on a nonempty open subset of `dom g`.
* `MMP.Mori.RationalMap.IsBirational.isDominant_hom`: a representative of a birational map is
  dominant.
* `MMP.Mori.RationalMap.IsBirational.surjective_of_fromFunctionField_eq`: the identification
  `θ : K(Y) → K(X)` of function fields induced by a birational map is surjective.
* `MMP.Mori.RationalMap.functionFieldMap_domain_ι_apply`: `θ` followed by the identification
  `K(X) ≅ K(dom g)` is `g^*`.
* `IsDiscreteValuationRing.subring_le_map_range_algebraMap`: a proper subring of the fraction field
  of a discrete valuation ring `O` containing `O` is contained in `O`.
* `MMP.Flips.eq_of_range_algebraMap_stalk_eq`: on an integral separated scheme, two points whose
  local rings have the same image `R` in the function field, with `R` a valuation ring, are equal.

## Implementation notes

The identification `K(Y) ≅ K(X)` through a rational map `φ` is a ring map `θ : K(Y) → K(X)` such
that `Spec θ`, followed by the generic point `Spec K(Y) ⟶ Y`, is the restriction
`φ.fromFunctionField : Spec K(X) ⟶ Y` of `φ` to the generic point. The statements about `θ` take
this equation as a hypothesis.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

/-- A nonempty open subscheme of an irreducible scheme is dominant. -/
theorem AlgebraicGeometry.Scheme.Opens.isDominant_ι_of_nonempty {X : Scheme.{u}}
    [IrreducibleSpace X] (U : X.Opens) [Nonempty U] : IsDominant U.ι := by
  obtain ⟨x⟩ := ‹Nonempty U›
  exact ⟨U.ι.isOpenEmbedding.isOpen_range.dense ⟨_, ⟨x, rfl⟩⟩⟩

/-- The generic point of an irreducible scheme lies in the domain of every partial map. -/
theorem AlgebraicGeometry.Scheme.PartialMap.genericPoint_mem_domain {X Y : Scheme.{u}}
    [IrreducibleSpace X] (g : X.PartialMap Y) : genericPoint X ∈ g.domain :=
  haveI := IrreducibleSpace.toNonempty (X := X)
  (_root_.genericPoint_specializes _).mem_open g.domain.2 g.dense_domain.nonempty.choose_spec

namespace MMP.Mori.RationalMap

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- A ring map `θ : K(Y) → K(X)` with `Spec θ ≫ η_Y = Spec K(X) ⟶ U ⟶ Y`, for an open `U ∋ η_X` of
`X` and a dominant `f : U ⟶ Y`, satisfies `ι^* ∘ θ = f^*`, where `ι : U ⟶ X` is the inclusion. -/
private theorem functionFieldMap_ι_comp_eq (θ : Y.functionField →+* X.functionField)
    (U : X.Opens) (hx : genericPoint X ∈ U) (f : U.toScheme ⟶ Y) [IsIntegral U.toScheme]
    [IsDominant U.ι] [IsDominant f]
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      U.fromSpecStalkOfMem (genericPoint X) hx ≫ f) :
    (functionFieldMap U.ι).comp θ = functionFieldMap f := by
  have hA : Spec.map (CommRingCat.ofHom (functionFieldMap U.ι)) ≫
      U.fromSpecStalkOfMem (genericPoint X) hx =
        U.toScheme.fromSpecStalk (genericPoint U.toScheme) := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      functionFieldMap_fromSpecStalk U.ι]
  have key : Spec.map (CommRingCat.ofHom ((functionFieldMap U.ι).comp θ)) ≫
      Y.fromSpecStalk (genericPoint Y) =
      Spec.map (CommRingCat.ofHom (functionFieldMap f)) ≫ Y.fromSpecStalk (genericPoint Y) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hθ, ← Category.assoc, hA,
      functionFieldMap_fromSpecStalk f]
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).mp key))

/-- The equation defining `θ` for a rational map `h`, rewritten through a representative `g`. -/
private theorem spec_map_comp_eq_of_toRationalMap_eq {h : X.RationalMap Y}
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      h.fromFunctionField)
    (g : X.PartialMap Y) (hg : g.toRationalMap = h) :
    Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      g.domain.fromSpecStalkOfMem (genericPoint X) g.genericPoint_mem_domain ≫ g.hom := by
  rw [hθ, ← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]
  rfl

/-- If `θ : K(Y) → K(X)` is induced by a rational map `h` and `g` represents `h`, then `θ`
followed by the identification `K(X) ≅ K(dom g)` is `g^*`. -/
theorem functionFieldMap_domain_ι_apply {h : X.RationalMap Y}
    (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      h.fromFunctionField)
    (g : X.PartialMap Y) (hg : g.toRationalMap = h) [IsIntegral g.domain.toScheme]
    [IsDominant g.domain.ι] [IsDominant g.hom] (s : Y.functionField) :
    functionFieldMap g.domain.ι (θ s) = functionFieldMap g.hom s :=
  RingHom.congr_fun (functionFieldMap_ι_comp_eq θ g.domain g.genericPoint_mem_domain g.hom
    (spec_map_comp_eq_of_toRationalMap_eq θ hθ g hg)) s

namespace IsBirational

variable {h : X.RationalMap Y} (hh : IsBirational h)
include hh

/-- A representative `g` of a birational map is an open immersion on a nonempty open subset of
its domain. -/
theorem exists_isOpenImmersion_homOfLE_comp (g : X.PartialMap Y) (hg : g.toRationalMap = h) :
    ∃ (W : X.Opens) (hWg : W ≤ g.domain), (W : Set X).Nonempty ∧
      IsOpenImmersion (X.homOfLE hWg ≫ g.hom) := by
  obtain ⟨e, he⟩ := hh
  obtain ⟨W, hW, hWg, hWe, hrest⟩ :=
    Scheme.PartialMap.toRationalMap_eq_iff.mp (hg.trans he.symm)
  simp only [Scheme.PartialMap.restrict_hom] at hrest
  refine ⟨W, hWg, hW.nonempty, ?_⟩
  have hWe' : W ≤ e.source := hWe
  have : X.homOfLE hWg ≫ g.hom = X.homOfLE hWe' ≫ e.iso.hom ≫ e.target.ι := hrest
  rw [this]
  infer_instance

/-- A representative `g` of a birational map restricts to a dominant open immersion on a nonempty
open subset `W` of its domain. -/
private theorem exists_isDominant_homOfLE_comp (g : X.PartialMap Y) (hg : g.toRationalMap = h) :
    ∃ (W : X.Opens) (hWg : W ≤ g.domain), (W : Set X).Nonempty ∧
      IsOpenImmersion (X.homOfLE hWg ≫ g.hom) ∧ IsDominant (X.homOfLE hWg ≫ g.hom) := by
  obtain ⟨W, hWg, ⟨x, hx⟩, _⟩ := hh.exists_isOpenImmersion_homOfLE_comp g hg
  exact ⟨W, hWg, ⟨x, hx⟩, ‹_›,
    ⟨(X.homOfLE hWg ≫ g.hom).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨⟨x, hx⟩, rfl⟩⟩⟩⟩

/-- A representative of a birational map is dominant. -/
theorem isDominant_hom (g : X.PartialMap Y) (hg : g.toRationalMap = h) : IsDominant g.hom := by
  obtain ⟨W, hWg, -, -, _⟩ := hh.exists_isDominant_homOfLE_comp g hg
  exact IsDominant.of_comp (X.homOfLE hWg) g.hom

/-- The identification `θ : K(Y) → K(X)` of function fields induced by a birational map is
surjective. -/
theorem surjective_of_fromFunctionField_eq (θ : Y.functionField →+* X.functionField)
    (hθ : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      h.fromFunctionField) : Function.Surjective θ := by
  obtain ⟨g, hg⟩ := h.exists_rep
  obtain ⟨W, hWg, hWne, _, _⟩ := hh.exists_isDominant_homOfLE_comp g hg
  have hxW : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
  haveI : Nonempty W := ⟨⟨_, hxW⟩⟩
  haveI := Scheme.Opens.isDominant_ι_of_nonempty W
  have hθW : Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
      W.fromSpecStalkOfMem (genericPoint X) hxW ≫ (X.homOfLE hWg ≫ g.hom) := by
    rw [spec_map_comp_eq_of_toRationalMap_eq θ hθ g hg, ← Category.assoc]
    congr 1
    rw [← cancel_mono g.domain.ι]
    simp
  have hbW := functionFieldMap_ι_comp_eq θ W hxW (X.homOfLE hWg ≫ g.hom) hθW
  have hι : Function.Bijective (functionFieldMap W.ι) :=
    functionFieldMap_bijective_of_isOpenImmersion W.ι ⊤ ⟨⟨_, hxW⟩, trivial⟩
  have hq : Function.Bijective (functionFieldMap (X.homOfLE hWg ≫ g.hom)) :=
    functionFieldMap_bijective_of_isOpenImmersion _ ⊤ ⟨⟨_, hxW⟩, trivial⟩
  intro t
  obtain ⟨c, hc⟩ := hq.2 (functionFieldMap W.ι t)
  exact ⟨c, hι.1 ((RingHom.congr_fun hbW c).trans hc)⟩

end IsBirational

end MMP.Mori.RationalMap

/-- **A discrete valuation ring is a maximal proper subring of its fraction field.** Let `O` be a
discrete valuation ring with fraction field `K` and `θ : K → K'` a surjective ring map to a field.
A subring `A` of `K'` which contains the image of `O` and is not all of `K'` is contained in the
image of `O`. -/
theorem IsDiscreteValuationRing.subring_le_map_range_algebraMap {K K' O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Field K'] [Algebra O K]
    [IsFractionRing O K] (θ : K →+* K') (hθ : Function.Surjective θ) (A : Subring K')
    (hA : ∀ a : O, θ (algebraMap O K a) ∈ A) (hne : ∃ z : K', z ∉ A) :
    A ≤ (algebraMap O K).range.map θ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  -- elements of `K` outside `O` are `(ϖⁿ u)⁻¹` with `n ≥ 1`
  have key : ∀ y : K, y ∉ (algebraMap O K).range →
      ∃ (n : ℕ) (u : Oˣ), 1 ≤ n ∧ y = (algebraMap O K ϖ ^ n * algebraMap O K u)⁻¹ := by
    intro y hy
    rcases ValuationRing.isInteger_or_isInteger O y with h | ⟨c, hc⟩
    · exact absurd h hy
    have hc0 : c ≠ 0 := by
      rintro rfl
      refine hy ⟨0, ?_⟩
      rw [map_zero, eq_comm, ← inv_eq_zero, ← hc, map_zero]
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
    have hy' : y = (algebraMap O K (u * ϖ ^ n))⁻¹ := by rw [hc, inv_inv]
    refine ⟨n, u, Nat.one_le_iff_ne_zero.mpr fun hn => hy ⟨((u⁻¹ : Oˣ) : O), ?_⟩, ?_⟩
    · rw [hy', hn, pow_zero, mul_one, map_units_inv]
    · rw [hy', map_mul, map_pow, mul_comm]
  set w : K' := θ (algebraMap O K ϖ)
  have hw : w ≠ 0 := (map_ne_zero θ).mpr ((map_ne_zero_iff _ hinj).mpr hϖ.ne_zero)
  have hform : ∀ y : K, y ∉ (algebraMap O K).range →
      ∃ (n : ℕ) (u : Oˣ), 1 ≤ n ∧ θ y = (w ^ n * θ (algebraMap O K u))⁻¹ := by
    intro y hy
    obtain ⟨n, u, hn, rfl⟩ := key y hy
    exact ⟨n, u, hn, by rw [map_inv₀, map_mul, map_pow]⟩
  have hunit : ∀ u : Oˣ, θ (algebraMap O K u) ≠ 0 := fun u =>
    (map_ne_zero θ).mpr ((map_ne_zero_iff _ hinj).mpr u.ne_zero)
  have hunit_inv : ∀ u : Oˣ, (θ (algebraMap O K u))⁻¹ ∈ A := fun u => by
    have := hA ((u⁻¹ : Oˣ) : O)
    rwa [map_units_inv (algebraMap O K) u, map_inv₀] at this
  intro x hxA
  by_contra hx
  obtain ⟨y, rfl⟩ := hθ x
  obtain ⟨n, u, hn, hyn⟩ := hform y fun h => hx ⟨y, h, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- `w⁻¹ = wᵐ · θ(y) · θ(u)` lies in `A`, hence so does every element of `K'`
  have hwA : w⁻¹ ∈ A := by
    have hu := hunit u
    have : w⁻¹ = w ^ m * (θ y * θ (algebraMap O K u)) := by
      rw [hyn]
      field_simp
      ring
    rw [this]
    refine A.mul_mem ?_ (A.mul_mem hxA (hA _))
    simpa only [map_pow] using hA (ϖ ^ m)
  obtain ⟨z, hz⟩ := hne
  apply hz
  obtain ⟨y', rfl⟩ := hθ z
  by_cases hy' : y' ∈ (algebraMap O K).range
  · obtain ⟨c, rfl⟩ := hy'
    exact hA c
  · obtain ⟨n', u', -, h'⟩ := hform y' hy'
    rw [h', mul_inv, ← inv_pow]
    exact A.mul_mem (A.pow_mem hwA _) (hunit_inv u')

namespace MMP.Flips

/-- If the image of the stalk at `x` in the function field is a valuation subring `R`, then the
stalk lands in `R` and its maximal ideal lands in the maximal ideal of `R`. -/
private theorem stalk_le_valuationSubring {X : Scheme.{u}} [IsIntegral X]
    (R : ValuationSubring X.functionField) (x : X)
    (hR : (algebraMap (X.presheaf.stalk x) X.functionField).range = R.toSubring) :
    (∀ a, algebraMap (X.presheaf.stalk x) X.functionField a ∈ R) ∧
      (∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x),
        algebraMap (X.presheaf.stalk x) X.functionField a ∈ R.nonunits) := by
  have hmem : ∀ a, algebraMap (X.presheaf.stalk x) X.functionField a ∈ R := fun a =>
    show _ ∈ R.toSubring from hR ▸ ⟨a, rfl⟩
  refine ⟨hmem, fun a ha => ?_⟩
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal]
  refine ⟨hmem a, ?_⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hunit
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hunit
  obtain ⟨c, hc⟩ : (b : X.functionField) ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range := hR ▸ b.2
  have h1 : algebraMap (X.presheaf.stalk x) X.functionField (a * c) =
      algebraMap (X.presheaf.stalk x) X.functionField 1 := by
    rw [map_mul, map_one, hc]
    exact congrArg Subtype.val hb
  exact (IsLocalRing.mem_maximalIdeal _).1 ha
    (IsUnit.of_mul_eq_one c (IsFractionRing.injective _ X.functionField h1))

/-- A valuation ring of the function field of an integral separated scheme dominates the local
ring of at most one point (valuative criterion of separatedness). -/
private theorem eq_of_isLocal_le {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    (R : ValuationSubring X.functionField) {x x' : X}
    (h : ∀ a : X.presheaf.stalk x, algebraMap _ X.functionField a ∈ R)
    (hl : ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x),
      algebraMap _ X.functionField a ∈ R.nonunits)
    (h' : ∀ a : X.presheaf.stalk x', algebraMap _ X.functionField a ∈ R)
    (hl' : ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x'),
      algebraMap _ X.functionField a ∈ R.nonunits) :
    x = x' := by
  obtain ⟨l, hl0, hlx⟩ := exists_spec_valuationSubring_hom_of_le R x h hl
  obtain ⟨l', hl0', hlx'⟩ := exists_spec_valuationSubring_hom_of_le R x' h' hl'
  let S : ValuativeCommSq (X ↘ ⊤_ Scheme) :=
    { R := R
      K := X.functionField
      i₁ := X.fromSpecStalk (genericPoint X)
      i₂ := l ≫ (X ↘ ⊤_ Scheme)
      commSq := ⟨by rw [← hl0, Category.assoc]⟩ }
  have := IsSeparated.valuativeCriterion (X ↘ ⊤_ Scheme) S
  let L : S.commSq.LiftStruct := ⟨l, hl0, rfl⟩
  let L' : S.commSq.LiftStruct := ⟨l', hl0', Limits.terminal.hom_ext _ _⟩
  rw [← hlx, ← hlx', show l = l' from congrArg CommSq.LiftStruct.l (Subsingleton.elim L L')]

/-- **Uniqueness of a centre on a separated scheme.** On an integral separated scheme, two points
whose local rings have the same image `R` in the function field, with `R` a valuation ring, are
equal. -/
theorem eq_of_range_algebraMap_stalk_eq {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    (R : ValuationSubring X.functionField) {x x' : X}
    (hx : (algebraMap (X.presheaf.stalk x) X.functionField).range = R.toSubring)
    (hx' : (algebraMap (X.presheaf.stalk x') X.functionField).range = R.toSubring) :
    x = x' :=
  eq_of_isLocal_le R (stalk_le_valuationSubring R x hx).1 (stalk_le_valuationSubring R x hx).2
    (stalk_le_valuationSubring R x' hx').1 (stalk_le_valuationSubring R x' hx').2

end MMP.Flips

/-! The names under which these results were first stated, kept for the files that still use
them. -/

namespace Helpers_lem_bcv_poly_pushforward_prime

@[deprecated AlgebraicGeometry.Scheme.Opens.isDominant_ι_of_nonempty (since := "2026-11-28")]
alias isDominant_opens_ι' := AlgebraicGeometry.Scheme.Opens.isDominant_ι_of_nonempty

@[deprecated AlgebraicGeometry.Scheme.PartialMap.genericPoint_mem_domain (since := "2026-11-28")]
alias genericPoint_mem_domain := AlgebraicGeometry.Scheme.PartialMap.genericPoint_mem_domain

@[deprecated MMP.Mori.RationalMap.IsBirational.exists_isOpenImmersion_homOfLE_comp
  (since := "2026-11-28")]
alias rep_open := MMP.Mori.RationalMap.IsBirational.exists_isOpenImmersion_homOfLE_comp

end Helpers_lem_bcv_poly_pushforward_prime
