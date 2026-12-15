module
public import Mathlib
public import MMP.Attr
public import MMP.Formalized.def_tzn1_qt_good_quotient
public import MMP.Formalized.lem_tzn1_qt_good_quotient_categorical

/-!
# Group actions descend to good quotients

Let the diagonalizable group `T = Spec k[M]` act on a `k`-scheme `X` with a good quotient
`π : X → Y` (`IsGoodQuotient`), and let a group `G` act on `X` by automorphisms of the `k`-scheme
`X` commuting with the action of `T`, that is `γ ∘ act = act ∘ (id_T × γ)` for every `γ ∈ G`. Then
there is exactly one action of `G` on `Y` for which `π` is `G`-equivariant.

For `γ ∈ G` the composite `π ∘ γ` is `T`-invariant, so by the universal property of good
quotients it factors uniquely as `γ_Y ∘ π`; uniqueness of the factorisation makes `γ ↦ γ_Y` a
group homomorphism, and shows that it is the only equivariant action.

## Main results

* `IsGoodQuotient.existsUnique_monoidHom_aut`: an action of `G` on `X` commuting with `T` descends
  uniquely to an action on the good quotient `Y` making `π` equivariant.

## Implementation notes

* Włodarczyk works over `ℂ` with a torus, `X` of finite type and `G` finite. Here `k` is any
  field of characteristic zero, the acting diagonalizable group is `Spec k[M]` for any abelian
  group `M`, `X` is any `k`-scheme and `G` is any group: these are the hypotheses under which
  good quotients are categorical quotients, and finiteness of `G` is not used.
* The action of `T` is a `CategoryTheory.ModObj` structure of `Spec k[M]` on `X` in
  `Over (Spec k)`, as in `IsGoodQuotient`. The action of `G` on `X` is a group homomorphism
  `ρ : G →* Aut X` in `Over (Spec k)`, so each `ρ g` is an automorphism of the `k`-scheme `X`;
  `id_T × γ` is the whiskering `T ◁ γ`. The action on `Y` is a group homomorphism
  `σ : G →* Aut Y` in the category of schemes. In `Aut X` the product `a * b` has underlying
  morphism `b.asIso.hom ≫ a.asIso.hom`, the composite `a ∘ b`.

## References

* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u v

namespace MMP

/-- **Group actions descend to good quotients.** Let `π : X → Y` be a good quotient of a
`k`-scheme `X` by `T = Spec k[M]`, and let a group `G` act on the `k`-scheme `X` through
`ρ : G →* Aut X` by automorphisms commuting with the action of `T`,
`(T ◁ γ) ≫ act = act ≫ γ`. Then there is exactly one action `σ : G →* Aut Y` of `G` on `Y`
for which `π` is equivariant, `γ_X ≫ π = π ≫ γ_Y`. -/
@[mmp "lem_tzn1_qt_quotient_group_action"]
public theorem IsGoodQuotient.existsUnique_monoidHom_aut {k : Type u} [Field k] [CharZero k]
    {M : Type u} [AddCommGroup M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π)
    {G : Type v} [Group G] (ρ : G →* Aut X)
    (hρ : ∀ g : G,
      ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ◁ (ρ g).asIso.hom) ≫
          ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (X := X) =
        ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (X := X) ≫
          (ρ g).asIso.hom) :
    ∃! σ : G →* Aut Y, ∀ g : G, (ρ g).asIso.hom.left ≫ π = π ≫ (σ g).asIso.hom := by
  classical
  have hπinv := hπ.2.1
  have hinv : ∀ g : G,
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (X := X)).left ≫ ((ρ g).asIso.hom.left ≫ π) =
        (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫
          ((ρ g).asIso.hom.left ≫ π) := by
    intro g
    have h1 := congrArg (fun f => Over.Hom.left f) (hρ g)
    simp only [Over.comp_left] at h1
    have h2 : (((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ◁
          (ρ g).asIso.hom).left ≫ (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver
            (Spec (.of k))) X).left =
        (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left ≫
          (ρ g).asIso.hom.left := by
      rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
    calc _ = (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (X := X)).left ≫ (ρ g).asIso.hom.left ≫ π := rfl
      _ = (((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ◁
          (ρ g).asIso.hom).left ≫ (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver
            (Spec (.of k))) (X := X)).left ≫ π := by
        rw [← Category.assoc, ← h1, Category.assoc]
      _ = _ := by
        rw [hπinv, ← Category.assoc, h2, Category.assoc]
  have hcancel : ∀ {Z : Scheme.{u}} (a b : Y ⟶ Z), π ≫ a = π ≫ b → a = b := by
    intro Z a b h
    obtain ⟨c, hc, huniq⟩ := hπ.existsUnique_comp_eq (π ≫ a) (by
      rw [← Category.assoc, hπinv, Category.assoc])
    exact (huniq a rfl).trans (huniq b h.symm).symm
  have hex : ∀ g : G, ∃ f : Y ⟶ Y, π ≫ f = (ρ g).asIso.hom.left ≫ π :=
    fun g => (hπ.existsUnique_comp_eq _ (hinv g)).exists
  choose f hf using hex
  have hone : f 1 = 𝟙 Y := by
    apply hcancel
    rw [hf, Category.comp_id]
    simp
  have hmul : ∀ g h : G, f (g * h) = f h ≫ f g := by
    intro g h
    apply hcancel
    rw [hf, ← Category.assoc, hf, Category.assoc, hf, ← Category.assoc]
    simp [map_mul, Aut.Aut_mul_def]
  let σ : G →* Aut Y :=
    { toFun := fun g => ⟨⟨f g, f g⁻¹, by rw [← hmul]; simpa using hone,
        by rw [← hmul]; simpa using hone⟩⟩
      map_one' := by
        apply Aut.ext
        apply Iso.ext
        simpa using hone
      map_mul' := fun g h => by
        apply Aut.ext
        apply Iso.ext
        simpa [Aut.Aut_mul_def] using hmul g h }
  refine ⟨σ, fun g => (hf g).symm, fun σ' hσ' => ?_⟩
  ext1 g
  apply Aut.ext
  apply Iso.ext
  exact hcancel _ _ ((hσ' g).symm.trans (hf g).symm)

end MMP
