module
public import Mathlib.Algebra.Category.MonCat.Basic
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.GroupTheory.Torsion
public import MMP.Attr

/-!
# Saturated pushouts of commutative monoids

Let `θ : P → Q` and `ϑ : P → R` be homomorphisms of commutative monoids, written additively. For a
commutative monoid `M` write `Mᵍᵖ` for its group completion, and for a homomorphism `f` write
`fᵍᵖ` for the induced homomorphism of group completions. Let `Γ` be the quotient of `Rᵍᵖ × Qᵍᵖ`
by the subgroup `{(ϑᵍᵖ(v), -θᵍᵖ(v)) : v ∈ Pᵍᵖ}`, with classes `[(y, q)]`; the group `Γ` is the
pushout of `ϑᵍᵖ` and `θᵍᵖ` in abelian groups. Let `Γ_t` be the torsion subgroup of `Γ` and
`Γ_f = Γ / Γ_t`, and write `[(y, q)]‾ ∈ Γ_f` for the image of `[(y, q)]`. Let `Q̄₀ ⊆ Γ_f` be the
image of `R × Q` under `(y, q) ↦ [(y, q)]‾`. The *saturated pushout* of `(θ, ϑ)` is the submonoid
`Q'' = {x ∈ Γ_f : n • x ∈ Q̄₀ for some integer n ≥ 1}`, together with the homomorphisms
`θ'' : R → Q''`, `y ↦ [(y, 0)]‾`, and `ι : Q → Q''`, `q ↦ [(0, q)]‾`. The homomorphisms satisfy
`ι ∘ θ = θ'' ∘ ϑ`, because `[(0, θ(a))] = [(ϑ(a), 0)]` for every `a ∈ P`.

## Main definitions

* `saturatedPushout`: the saturated pushout of `(θ, ϑ)`, as a commutative square of commutative
  monoids. Its point is `Q''`, its left leg `CategoryTheory.Limits.PushoutCocone.inl` is
  `ι : Q → Q''` and its right leg `CategoryTheory.Limits.PushoutCocone.inr` is `θ'' : R → Q''`.

## Implementation notes

* No hypothesis is placed on the commutative monoids `P`, `Q`, `R` or on `θ` and `ϑ`. Group
  completions are `Algebra.GrothendieckAddGroup`, and `ϑᵍᵖ`, `θᵍᵖ` are the lifts
  `Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp ϑ)` and
  `Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp θ)`.
* The triple `(Q'', θ'', ι)`, together with the identity `ι ∘ θ = θ'' ∘ ϑ`, is packaged as a
  `CategoryTheory.Limits.PushoutCocone` of `θ` and `ϑ` in `AddCommMonCat`. In general this cocone
  is not a pushout in `AddCommMonCat`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Algebra

universe u

namespace MMP

/-- The *saturated pushout* of homomorphisms `θ : P → Q` and `ϑ : P → R` of commutative monoids.
With `ᵍᵖ` denoting group completion, let `Γ = (Rᵍᵖ × Qᵍᵖ) / {(ϑᵍᵖ v, -θᵍᵖ v)}`, let
`Γ_f = Γ / Γ_t` be its quotient by its torsion subgroup `Γ_t`, write `[(y, q)]‾ ∈ Γ_f` for the
class of `(y, q)`, and let `Q̄₀` be the image of `R × Q` in `Γ_f`. The saturated pushout is the
submonoid `Q'' = {x ∈ Γ_f | n • x ∈ Q̄₀ for some n ≥ 1}`, with the homomorphisms `ι : Q → Q''`,
`q ↦ [(0, q)]‾`, the leg `PushoutCocone.inl`, and `θ'' : R → Q''`, `y ↦ [(y, 0)]‾`, the leg
`PushoutCocone.inr`, which satisfy `ι ∘ θ = θ'' ∘ ϑ`. -/
@[mmp "def_tzn1_base_change_chart_saturated_pushout"]
public noncomputable def saturatedPushout {P Q R : Type u} [AddCommMonoid P] [AddCommMonoid Q]
    [AddCommMonoid R] (θ : P →+ Q) (ϑ : P →+ R) :
    PushoutCocone (AddCommMonCat.ofHom θ) (AddCommMonCat.ofHom ϑ) :=
  -- `Γ = (Rᵍᵖ × Qᵍᵖ) / {(ϑᵍᵖ v, -θᵍᵖ v)}`
  let Γ := (GrothendieckAddGroup R × GrothendieckAddGroup Q) ⧸
    ((GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp ϑ)).prod
      (-GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp θ))).range
  -- `(y, q) ↦ [(y, q)]‾ ∈ Γ_f = Γ / Γ_t`
  let π : R × Q →+ Γ ⧸ AddCommGroup.torsion Γ :=
    (QuotientAddGroup.mk' _).comp ((QuotientAddGroup.mk' _).comp
      (GrothendieckAddGroup.of.prodMap GrothendieckAddGroup.of))
  -- `Q'' = {x ∈ Γ_f | n • x ∈ Q̄₀ for some n ≥ 1}`, where `Q̄₀` is the range of `π`
  let Q'' : AddSubmonoid (Γ ⧸ AddCommGroup.torsion Γ) :=
    { carrier := {x | ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ AddMonoidHom.mrange π}
      zero_mem' := ⟨1, one_ne_zero, by simpa using (AddMonoidHom.mrange π).zero_mem⟩
      add_mem' := by
        rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
        refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
        rw [smul_add, mul_comm m n, mul_smul, mul_comm n m, mul_smul]
        exact (AddMonoidHom.mrange π).add_mem ((AddMonoidHom.mrange π).nsmul_mem hx n)
          ((AddMonoidHom.mrange π).nsmul_mem hy m) }
  have hmem : ∀ z, π z ∈ Q'' := fun z ↦ ⟨1, one_ne_zero, by simp⟩
  PushoutCocone.mk
    (AddCommMonCat.ofHom ((π.comp (AddMonoidHom.inr R Q)).codRestrict Q'' fun q ↦ hmem _))
    (AddCommMonCat.ofHom ((π.comp (AddMonoidHom.inl R Q)).codRestrict Q'' fun y ↦ hmem _)) <| by
      have hlift : ∀ {M : Type u} [AddCommMonoid M] (f : P →+ M) (a : P),
          GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp f) (GrothendieckAddGroup.of a)
            = GrothendieckAddGroup.of (f a) := fun f a ↦
        congr($(GrothendieckAddGroup.lift.symm_apply_apply (GrothendieckAddGroup.of.comp f)) a)
      ext a
      simp only [AddCommMonCat.hom_comp, AddCommMonCat.hom_ofHom, AddMonoidHom.coe_comp,
        Function.comp_apply, AddMonoidHom.codRestrict_apply, AddMonoidHom.inr_apply,
        AddMonoidHom.inl_apply, π]
      congr 1
      refine (QuotientAddGroup.eq_iff_sub_mem).2 ⟨-GrothendieckAddGroup.of a, ?_⟩
      rw [map_neg, AddMonoidHom.prod_apply, AddMonoidHom.neg_apply, hlift, hlift]
      simp
      exact ⟨rfl, rfl⟩

end MMP

end
