module
public import MMP.Formalized.def_tzn1_qt_good_quotient

/-!
# Good quotients along an isomorphism of diagonalizable groups

Let `T = Spec k[M]` act on a `k`-scheme `X` by `act : T × X → X`, let `φ : T' → T` be an
isomorphism from `T' = Spec k[M']`, and let `T'` act on `X` through `φ`, by
`act' = act ∘ (φ × id_X)`. Since `φ × id_X` is an isomorphism commuting with the projections to
`X`, a section `a` of `𝒪_X` satisfies `act'^* a = 1 ⊗ a` if and only if `act^* a = 1 ⊗ a`: the
invariant sections for the two actions coincide. Likewise `π ∘ act' = π ∘ pr₂` if and only if
`π ∘ act = π ∘ pr₂`, so a morphism `π : X → Y` is a good quotient of `X` by `T` if and only if it
is a good quotient of `X` by `T'`.

## Main results

* `homogeneousSections_zero_eq_and_isGoodQuotient_iff_of_isIso`: for an isomorphism
  `φ : Spec k[M'] ⟶ Spec k[M]` and actions with `act' = (φ ▷ X) ≫ act`, the degree-`0` sections
  over every open of `X` agree for the two actions, and `π` is a good quotient for one action if
  and only if it is one for the other.

## Implementation notes

* In Włodarczyk's *Cobordant blow-ups*, `φ` is an isomorphism of group schemes between tori. Only
  the facts that `φ` is an isomorphism of `k`-schemes and that the degree-`0` monomial is `1` are
  used, so `φ` is any isomorphism `Spec k[M'] ⟶ Spec k[M]` in `Over (Spec k)`, for commutative
  monoids `M`, `M'` (tori are `M = ℤⁿ`).
* In Włodarczyk's *Cobordant blow-ups*, the degree-`0` parts are compared over affine opens stable
  under both actions. The comparison holds over every open `V ⊆ X`, with `homogeneousSections`
  computed on `act⁻¹(V) ∩ pr₂⁻¹(V)`.
* The two actions are explicit arguments rather than instances, so that `M = M'` (an automorphism
  of one torus) is allowed.

## References

* [J. Włodarczyk, *Cobordant blow-ups*](https://arxiv.org/abs/2203.03090)
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

private lemma generic_left {P P' Xs : Scheme.{u}} (ψ : P' ⟶ P) (f g : P ⟶ Xs) (V : Xs.Opens)
    (x : Γ(Xs, V)) :
      ((ψ ≫ f).app V ≫ P'.presheaf.map (homOfLE (inf_le_left (b := (ψ ≫ g) ⁻¹ᵁ V))).op).hom x
        = (ψ.app (f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V)).hom
          ((f.app V ≫ P.presheaf.map (homOfLE (inf_le_left (b := g ⁻¹ᵁ V))).op).hom x) := by
  have := congrArg (fun F => CommRingCat.Hom.hom F (f.app V x))
    (ψ.c.naturality (homOfLE (inf_le_left (b := g ⁻¹ᵁ V))).op)
  simp only [Scheme.Hom.comp_app]
  exact this.symm

private lemma generic_right {P P' Xs : Scheme.{u}} (ψ : P' ⟶ P) (f g : P ⟶ Xs) (V : Xs.Opens)
    (x : Γ(Xs, V)) :
      ((ψ ≫ g).app V ≫ P'.presheaf.map (homOfLE (inf_le_right (a := (ψ ≫ f) ⁻¹ᵁ V))).op).hom x
        = (ψ.app (f ⁻¹ᵁ V ⊓ g ⁻¹ᵁ V)).hom
          ((g.app V ≫ P.presheaf.map (homOfLE (inf_le_right (a := f ⁻¹ᵁ V))).op).hom x) := by
  have := congrArg (fun F => CommRingCat.Hom.hom F (g.app V x))
    (ψ.c.naturality (homOfLE (inf_le_right (a := f ⁻¹ᵁ V))).op)
  simp only [Scheme.Hom.comp_app]
  exact this.symm

private lemma generic_iff {P P' Xs : Scheme.{u}} (ψ : P' ⟶ P) [IsIso ψ] (a a' pr pr' : _)
    (ha : a' = ψ ≫ a) (hp : pr' = ψ ≫ pr) (V : Xs.Opens) (x : Γ(Xs, V)) :
    (a'.app V ≫ P'.presheaf.map (homOfLE (inf_le_left (b := pr' ⁻¹ᵁ V))).op).hom x =
      (pr'.app V ≫ P'.presheaf.map (homOfLE (inf_le_right (a := a' ⁻¹ᵁ V))).op).hom x ↔
    (a.app V ≫ P.presheaf.map (homOfLE (inf_le_left (b := pr ⁻¹ᵁ V))).op).hom x =
      (pr.app V ≫ P.presheaf.map (homOfLE (inf_le_right (a := a ⁻¹ᵁ V))).op).hom x := by
  subst ha hp
  rw [generic_left, generic_right]
  exact (ConcreteCategory.injective_of_mono_of_preservesPullback (ψ.app _)).eq_iff

private lemma c_eq_one {P S : Scheme.{u}} (O : P.Opens) (f : P ⟶ S) (e : Γ(S, ⊤))
    (he : e = 1) :
    P.presheaf.map (homOfLE (le_top (a := O))).op (f.appTop e) = 1 := by
  subst he
  simp

private lemma of'_zero_eq_one {k : Type u} [Field k] {M : Type u} [AddCommMonoid M] :
    (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M 0) = 1 := by
  have : AddMonoidAlgebra.of' k M 0 = 1 := by
    rw [AddMonoidAlgebra.one_def]; rfl
  rw [this]
  simp

private lemma mem_eqLocus_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f g : A →+ B)
    (y : A) : y ∈ f.eqLocus g ↔ f y = g y := Iff.rfl

private lemma mem_homogeneousSections_zero_iff {k : Type u} [Field k] {M : Type u}
    [AddCommMonoid M] {X : Over (Spec (.of k))}
    (act : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X)
    (V : X.left.Opens) (x : Γ(X.left, V)) :
    x ∈ @homogeneousSections k _ M _ 0 X act V ↔
      ((act.smul).left.app V ≫
        ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ⊗ X).left.presheaf.map
          (homOfLE (inf_le_left (b := (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver
            (Spec (.of k))) X).left ⁻¹ᵁ V))).op).hom x =
      ((snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.app V ≫
        ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ⊗ X).left.presheaf.map
          (homOfLE (inf_le_right (a := (act.smul).left ⁻¹ᵁ V))).op).hom x := by
  simp only [homogeneousSections]
  rw [mem_eqLocus_iff]
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
  erw [c_eq_one _ _ _ of'_zero_eq_one, one_mul]
  rfl

/-- **Good quotients along an isomorphism of diagonalizable groups.** Let `Spec k[M]` act on the
`k`-scheme `X` by `act`, let `φ : Spec k[M'] ⟶ Spec k[M]` be an isomorphism, and let
`Spec k[M']` act on `X` by `act' = act ∘ (φ × id_X)`. Then over every open `V ⊆ X` the invariant
sections for the two actions coincide, and a morphism `π : X → Y` is a good quotient of `X` by
`Spec k[M']` if and only if it is a good quotient of `X` by `Spec k[M]`. -/
@[mmp "lem_tzn1_qt_tower_transfer"]
public theorem homogeneousSections_zero_eq_and_isGoodQuotient_iff_of_isIso {k : Type u}
    [Field k] {M M' : Type u} [AddCommMonoid M] [AddCommMonoid M'] {X : Over (Spec (.of k))}
    (φ : (Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k)) ⟶
      (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) [IsIso φ]
    (act : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X)
    (act' : ModObj ((Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k))) X)
    (hφ : act'.smul = (φ ▷ X) ≫ act.smul) :
    (∀ V : X.left.Opens,
      @homogeneousSections k _ M' _ 0 X act' V = @homogeneousSections k _ M _ 0 X act V) ∧
    ∀ {Y : Scheme.{u}} (π : X.left ⟶ Y),
      @IsGoodQuotient k _ M' _ X act' Y π ↔ @IsGoodQuotient k _ M _ X act Y π := by
  haveI : IsIso (φ ▷ X) :=
    ⟨⟨inv φ ▷ X, by rw [← comp_whiskerRight]; simp, by rw [← comp_whiskerRight]; simp⟩⟩
  haveI : IsIso (φ ▷ X).left := (Over.forget _).map_isIso (φ ▷ X)
  have ha : act'.smul.left = (φ ▷ X).left ≫ act.smul.left := by
    rw [hφ]; rfl
  have hp : (snd ((Spec (.of (AddMonoidAlgebra k M'))).asOver (Spec (.of k))) X).left =
      (φ ▷ X).left ≫ (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left := by
    rw [← Over.comp_left, whiskerRight_snd]
  have part1 : ∀ V : X.left.Opens,
      @homogeneousSections k _ M' _ 0 X act' V = @homogeneousSections k _ M _ 0 X act V := by
    intro V
    ext x
    rw [mem_homogeneousSections_zero_iff act', mem_homogeneousSections_zero_iff act]
    exact generic_iff _ _ _ _ _ ha hp V x
  refine ⟨part1, fun {Y} π => ?_⟩
  unfold IsGoodQuotient
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [ha, hp, Category.assoc, Category.assoc, cancel_epi]
  · refine forall_congr' fun V => imp_congr_right fun _ => ?_
    rw [part1]

end MMP
