module

public import MMP.AlgebraicGeometry.Divisor.BirationalPushforward

/-!
# The valuation ring of a stalk, and morphisms that are isomorphisms on function fields

Let `X` be an integral scheme and `x` a point whose local ring `𝒪_{X,x}` is a valuation ring.
Its image in the function field `K(X)` is a valuation subring `stalkValuationSubring x`,
isomorphic to `𝒪_{X,x}`, whose valuation is less than one exactly on the maximal ideal.

Let `p : W ⟶ X` be a dominant morphism of integral schemes inducing an isomorphism
`p^* : K(X) ≅ K(W)` of function fields, and `v` a point of `W` with `p v = x`. Then
`p^♯ : 𝒪_{X,x} ⟶ 𝒪_{W,v}` is an isomorphism (`MMP.Positivity.isIso_stalkMap_of_valuationRing`),
so the valuation ring `𝒪_{X,x}`, transported to `K(W)`, dominates `𝒪_{W,v}`, and `v` has the
coheight of `x`. These two facts identify the strict transform of a prime divisor under a proper
birational morphism with the centre of its discrete valuation ring.

## Main definitions

* `MMP.Mori.stalkValuationSubring`: the image of a valuation-ring stalk `𝒪_{X,x}` in `K(X)`.
* `MMP.Mori.stalkEquivStalkValuationSubring`: the isomorphism of `𝒪_{X,x}` onto that image.

## Main results

* `ValuationSubring.valuation_comap_lt_one_iff`: the valuation of `A.comap f` is less than one at
  `y` exactly when the valuation of `A` is less than one at `f y`.
* `AlgebraicGeometry.Scheme.Hom.coheight_eq_of_isIso_stalkMap`: a point at which `f^♯` is an
  isomorphism has the coheight of its image.
* `MMP.Mori.valuation_stalkValuationSubring_lt_one_iff`: on `𝒪_{X,x}`, the valuation of
  `stalkValuationSubring x` is less than one exactly on the maximal ideal.
* `MMP.Mori.functionFieldMap_algebraMap_of_specializes`: `p^*` on the image of `𝒪_{X,x}`, for a
  specialization `x` of `p(η_W)`, is `𝒪_{X,x} ⟶ 𝒪_{X,p(η_W)} ⟶ 𝒪_{W,η_W} = K(W)`.
* `MMP.Mori.coheight_eq_of_functionFieldMap_bijective`: if `p^*` is bijective, `v` has the
  coheight of `x`.
* `MMP.Mori.comap_stalkValuationSubring_dominates`: if `p^*` is bijective, the valuation ring
  `𝒪_{X,x}`, transported to `K(W)` along `p^*`, dominates `𝒪_{W,v}`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

/-- The valuation of the pull-back `A.comap f` of a valuation subring is less than one at `y`
exactly when the valuation of `A` is less than one at `f y`. -/
theorem ValuationSubring.valuation_comap_lt_one_iff {K L : Type*} [Field K] [Field L]
    (A : ValuationSubring L) (f : K →+* L) {y : K} :
    (A.comap f).valuation y < 1 ↔ A.valuation (f y) < 1 :=
  (Valuation.isEquiv_iff_val_le_one (v := (A.comap f).valuation)
    (v' := A.valuation.comap f)).2 (by
      intro x
      rw [valuation_le_one_iff, mem_comap, ← valuation_le_one_iff]
      rfl) |>.lt_one_iff_lt_one

/-- A point at which `f^♯` is an isomorphism of local rings has the coheight of its image. -/
theorem AlgebraicGeometry.Scheme.Hom.coheight_eq_of_isIso_stalkMap {Y Z : Scheme.{u}}
    (f : Y ⟶ Z) (y : Y) [IsIso (f.stalkMap y)] : Order.coheight y = Order.coheight (f y) := by
  have h := ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h.symm

namespace MMP.Mori

variable {X W : Scheme.{u}}

section StalkValuationSubring

variable [IsIntegral X] (x : X) [ValuationRing (X.presheaf.stalk x)]

/-- The local ring `𝒪_{X,x}` at a point whose stalk is a valuation ring, as a valuation subring
of the function field `K(X)`: the image of `𝒪_{X,x} → K(X)`. -/
def stalkValuationSubring : ValuationSubring X.functionField where
  toSubring := (algebraMap (X.presheaf.stalk x) X.functionField).range
  mem_or_inv_mem' y := by
    rcases ValuationRing.isInteger_or_isInteger (X.presheaf.stalk x) y with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨a, ha⟩

variable {x}

/-- The elements of `stalkValuationSubring x` are the images of elements of `𝒪_{X,x}`. -/
theorem mem_stalkValuationSubring {y : X.functionField} :
    y ∈ stalkValuationSubring x ↔ ∃ a : X.presheaf.stalk x, algebraMap _ _ a = y :=
  Iff.rfl

/-- The image of an element of `𝒪_{X,x}` lies in `stalkValuationSubring x`. -/
theorem algebraMap_mem_stalkValuationSubring (a : X.presheaf.stalk x) :
    algebraMap _ X.functionField a ∈ stalkValuationSubring x :=
  ⟨a, rfl⟩

variable (x) in
/-- The local ring `𝒪_{X,x}` is isomorphic to its image `stalkValuationSubring x` in `K(X)`. -/
def stalkEquivStalkValuationSubring :
    X.presheaf.stalk x ≃+* stalkValuationSubring x :=
  RingEquiv.ofBijective
    ((algebraMap _ X.functionField).codRestrict _ algebraMap_mem_stalkValuationSubring)
    ⟨fun _ _ h => IsFractionRing.injective _ X.functionField (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩

@[simp]
theorem coe_stalkEquivStalkValuationSubring_apply (a : X.presheaf.stalk x) :
    (stalkEquivStalkValuationSubring x a : X.functionField) = algebraMap _ _ a :=
  rfl

/-- The valuation of `stalkValuationSubring x` is less than one at the image of `a ∈ 𝒪_{X,x}`
exactly when `a` lies in the maximal ideal. -/
theorem valuation_stalkValuationSubring_lt_one_iff {a : X.presheaf.stalk x} :
    (stalkValuationSubring x).valuation (algebraMap _ X.functionField a) < 1 ↔
      a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  rw [← coe_stalkEquivStalkValuationSubring_apply, ← ValuationSubring.valuation_lt_one_iff,
    IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    mem_nonunits_iff, isUnit_map_iff]

end StalkValuationSubring

variable [IsIntegral X] [IsIntegral W] (p : W ⟶ X) [IsDominant p]

/-- The extension of function fields `p^*` of a dominant morphism, applied to the image of
`a ∈ 𝒪_{X,x}` for a specialization `x` of `p(η_W)`, is the image of `a` under
`𝒪_{X,x} ⟶ 𝒪_{X,p(η_W)} ⟶ 𝒪_{W,η_W} = K(W)`. -/
theorem functionFieldMap_algebraMap_of_specializes {x : X} (hx : p (genericPoint W) ⤳ x)
    (a : X.presheaf.stalk x) :
    functionFieldMap p (algebraMap _ X.functionField a) =
      (X.presheaf.stalkSpecializes hx ≫ p.stalkMap (genericPoint W)).hom a := by
  rw [← algebraMap_stalkSpecializes hx, functionFieldMap_algebraMap_stalk]
  change (W.presheaf.stalkSpecializes _).hom _ = _
  simp

variable {p} (hbij : Function.Bijective (functionFieldMap p)) {x : X}
  [ValuationRing (X.presheaf.stalk x)] {v : W}

include hbij in
/-- If `p^*` is bijective, a point `v` over a point `x` whose local ring is a valuation ring has
the coheight of `x`. -/
theorem coheight_eq_of_functionFieldMap_bijective (hv : p v = x) :
    Order.coheight v = Order.coheight x := by
  subst hv
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing p hbij v
  exact p.coheight_eq_of_isIso_stalkMap v

/-- **`𝒪_{X,x}` dominates the local rings over `x`.** If `p^*` is bijective and `v` lies over a
point `x` whose local ring is a valuation ring, then the valuation ring `𝒪_{X,x}`, transported to
`K(W)` along `p^*`, dominates `𝒪_{W,v}`: its valuation is at most one on `𝒪_{W,v}` and less than
one on the maximal ideal. -/
theorem comap_stalkValuationSubring_dominates (hv : p v = x) :
    (∀ a : W.presheaf.stalk v,
      ((stalkValuationSubring x).comap
        (RingEquiv.ofBijective (functionFieldMap p) hbij).symm.toRingHom).valuation
          (algebraMap _ W.functionField a) ≤ 1) ∧
    (∀ a ∈ IsLocalRing.maximalIdeal (W.presheaf.stalk v),
      ((stalkValuationSubring x).comap
        (RingEquiv.ofBijective (functionFieldMap p) hbij).symm.toRingHom).valuation
          (algebraMap _ W.functionField a) < 1) := by
  subst hv
  haveI := MMP.Positivity.isIso_stalkMap_of_valuationRing p hbij v
  have hcomp (b : X.presheaf.stalk (p v)) :
      (RingEquiv.ofBijective (functionFieldMap p) hbij).symm.toRingHom
        (algebraMap _ W.functionField ((p.stalkMap v).hom b)) =
        algebraMap _ X.functionField b :=
    (RingEquiv.symm_apply_eq _).2 (functionFieldMap_algebraMap_stalk p v b).symm
  have hsurj := (ConcreteCategory.bijective_of_isIso (p.stalkMap v)).2
  refine ⟨fun a => ?_, fun a ha => ?_⟩ <;> obtain ⟨b, rfl⟩ := hsurj a
  · rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, hcomp]
    exact algebraMap_mem_stalkValuationSubring b
  · rw [ValuationSubring.valuation_comap_lt_one_iff, hcomp,
      valuation_stalkValuationSubring_lt_one_iff]
    exact (IsLocalRing.mem_maximalIdeal _).2 fun hb =>
      (IsLocalRing.mem_maximalIdeal _).1 ha (hb.map (p.stalkMap v).hom)

end MMP.Mori
