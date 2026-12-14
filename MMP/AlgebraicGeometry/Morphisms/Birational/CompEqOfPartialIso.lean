module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Morphisms agreeing along an isomorphism of dense opens

Let `W` be a reduced scheme, `X` a scheme and `U` a separated scheme, and let `E : A ≅ B` be an
isomorphism between dense opens `A ⊆ W` and `B ⊆ X`, that is, a birational identification of `W`
with `X`. If `p : W ⟶ X` agrees with `E` on a dense open `V ⊆ A`, and `r ∘ E⁻¹` agrees with
`π : X ⟶ U` on a dense open `V' ⊆ B`, for some `r : W ⟶ U`, then `π ∘ p = r`. Indeed both
morphisms agree on the dense open `V ∩ E⁻¹(V')` of the reduced scheme `W`, and `U` is separated.

## Main results

* `AlgebraicGeometry.comp_eq_of_partialIso`: `p ≫ π = r`.
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- Two morphisms `p ≫ π` and `r` from a reduced scheme `W` to a separated scheme `U` agree if
they agree along an isomorphism `E : A ≅ B` between an open `A` of `W` and an open `B` of `X`:
`p` agrees with `E` on a dense open `V ⊆ A`, and `r ∘ E⁻¹` agrees with `π` on a dense open
`V' ⊆ B`. -/
theorem comp_eq_of_partialIso {W X U : Scheme.{u}} [IsReduced W] [U.IsSeparated]
    (p : W ⟶ X) (π : X ⟶ U) (r : W ⟶ U) {A : W.Opens} {B : X.Opens}
    (E : A.toScheme ≅ B.toScheme)
    {V : W.Opens} (hV : Dense (V : Set W)) (hVA : V ≤ A)
    {V' : X.Opens} (hV' : Dense (V' : Set X)) (hV'B : V' ≤ B)
    (h1 : W.homOfLE hVA ≫ E.hom ≫ B.ι = V.ι ≫ p)
    (h2 : X.homOfLE hV'B ≫ E.inv ≫ A.ι ≫ r = V'.ι ≫ π) :
    p ≫ π = r := by
  set ι0 : V'.toScheme ⟶ W := X.homOfLE hV'B ≫ E.inv ≫ A.ι with hι0
  have := Opens.isDominant_homOfLE hV' hV'B
  have := Opens.isDominant_ι (hV.mono hVA)
  have := Opens.isDominant_ι (U := ι0 ⁻¹ᵁ V) (hV.preimage ι0.isOpenEmbedding.isOpenMap)
  refine ext_of_isDominant ((ι0 ⁻¹ᵁ V).ι ≫ ι0) ?_
  have hl : (ι0 ∣_ V) ≫ W.homOfLE hVA = (ι0 ⁻¹ᵁ V).ι ≫ X.homOfLE hV'B ≫ E.inv := by
    rw [← cancel_mono A.ι]
    simpa [hι0] using morphismRestrict_ι ι0 V
  have hp : ((ι0 ⁻¹ᵁ V).ι ≫ ι0) ≫ p = (ι0 ⁻¹ᵁ V).ι ≫ V'.ι := by
    rw [← morphismRestrict_ι, Category.assoc, ← h1, reassoc_of% hl]
    simp
  rw [← Category.assoc, hp, Category.assoc, ← h2]
  simp [hι0]

end AlgebraicGeometry
