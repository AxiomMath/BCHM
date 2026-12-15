module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction

/-!
# Stable ideals on trivial torus bundles

Let `S₀` be a scheme, `G` a monoid object of `Over S₀` and `X : Over S₀`. The monoid `G` acts on
`X × G` by left translation on the second factor, through the morphism
`act : G × (X × G) → X × G`, `(t, (x, u)) ↦ (x, t u)`; let `pr : G × (X × G) → X × G` be the
projection. Let `ι : X → X × G`, `x ↦ (x, 1)`, be the unit section and `pr_X : X × G → X` the
projection. A `G`-stable ideal sheaf `L` on `X × G`, that is one with `act* L = pr* L`, is pulled
back from `X`: `L = pr_X* ι* L`. For `G` the split torus `𝔾ₘᵉ` over a field this says that a
torus-stable ideal on a trivial torus bundle is pulled back from the base.

The morphism `g : X × G → G × (X × G)`, `(x, u) ↦ (u, (x, 1))`, satisfies `act ∘ g = id` and
`pr ∘ g = ι ∘ pr_X`, so pulling the stability equation back along `g` gives
`L = g* act* L = g* pr* L = pr_X* ι* L`.

## Main results

* `eq_comap_fst_comap_lift_one`: a `G`-stable ideal sheaf `L` on `X × G`, for the action of `G` by
  left translation on the second factor, satisfies `L = pr_X* ι* L`.

## Implementation notes

* The action is a `CategoryTheory.ModObj G (X ⊗ G)` structure in the category `Over S₀`, the
  product `X × G` is the tensor product `X ⊗ G` (the fibre product over `S₀`), the projection
  `pr : G × (X × G) → X × G` is `CartesianMonoidalCategory.snd`, and `G`-stability of `L` is
  `L.comap act = L.comap pr` (`Scheme.IdealSheafData.comap`). That the action is translation on
  the second factor is the hypothesis that `ModObj.smul` is the morphism `(t, (x, u)) ↦ (x, t u)`.
  The unit section is `ι = lift (𝟙 X) (toUnit X ≫ MonObj.one)` and `pr_X` is
  `CartesianMonoidalCategory.fst X G`.
* Włodarczyk states the result for the split torus `𝔾ₘᵉ` over a field acting on the product of a
  log smooth scheme with the torus, and for a coherent ideal. The argument only uses the right unit
  law of the multiplication of the torus, so the result is stated for an arbitrary monoid object
  `G` of `Over S₀` over an arbitrary base scheme `S₀`, an arbitrary `X : Over S₀` and an arbitrary
  ideal sheaf `L`; the log structure plays no role.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- **Stable ideals on trivial torus bundles.** Let the monoid object `G` of `Over S₀` act on
`X × G` by left translation on the second factor, `t · (x, u) = (x, t u)`, and let
`ι : X → X × G`, `x ↦ (x, 1)`, be the unit section. If the ideal sheaf `L` on `X × G` is
`G`-stable, `act* L = pr* L`, then `L = pr_X* ι* L`. -/
@[mmp "lem_tzn1_al_stable_ideal_product"]
public theorem eq_comap_fst_comap_lift_one {S₀ : Scheme.{u}} (G : Over S₀) [MonObj G]
    (X : Over S₀) [ModObj G (X ⊗ G)]
    (hsmul : ModObj.smul (M := G) (X := X ⊗ G) =
      lift (snd G (X ⊗ G) ≫ fst X G)
        (lift (fst G (X ⊗ G)) (snd G (X ⊗ G) ≫ snd X G) ≫ MonObj.mul))
    {L : (X ⊗ G).left.IdealSheafData}
    (hL : L.comap (ModObj.smul (M := G) (X := X ⊗ G)).left = L.comap (snd G (X ⊗ G)).left) :
    L = (L.comap (lift (𝟙 X) (toUnit X ≫ MonObj.one) : X ⟶ X ⊗ G).left).comap
      (fst X G).left := by
  let g : X ⊗ G ⟶ G ⊗ (X ⊗ G) := lift (snd X G) (lift (fst X G) (toUnit _ ≫ MonObj.one))
  have h1 : g ≫ ModObj.smul (M := G) (X := X ⊗ G) = 𝟙 _ := by
    rw [hsmul]
    apply CartesianMonoidalCategory.hom_ext
    · simp [g]
    · have h0 : g ≫ lift (fst G (X ⊗ G)) (snd G (X ⊗ G) ≫ snd X G) =
          lift (snd X G) (toUnit (X ⊗ G) ≫ MonObj.one) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [g]
      have h2 : lift (snd X G) (toUnit (X ⊗ G) ≫ MonObj.one) =
          snd X G ≫ (ρ_ G).inv ≫ (G ◁ (MonObj.one : 𝟙_ _ ⟶ G)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      simp only [Category.assoc, Category.id_comp, CartesianMonoidalCategory.lift_snd]
      rw [← Category.assoc g, h0, h2]
      simp
  have h2 : g ≫ snd G (X ⊗ G) = fst X G ≫ lift (𝟙 X) (toUnit X ≫ MonObj.one) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [g]
  have h3 := congrArg (fun f => L.comap f.left) h1
  have h4 := congrArg (fun f => L.comap f.left) h2
  simp only [Over.comp_left, Over.id_left, Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.comap_id] at h3 h4
  rw [← h4, ← hL, h3]

end MMP

end
