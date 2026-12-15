module
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs

/-!
# Test morphisms

Let `(W, D_W, f)` be a `B`-scheme over the base `(B, D_B)`. A *test morphism* to `W` is a
morphism `g : W̃ ⟶ W` of one of two kinds:

* a smooth morphism, where `W̃` lies over the same base `B` with structure morphism `f ∘ g` and
  boundary `D_{W̃} = g⁻¹(D_W)`;
* the projection `W'' ⟶ W` of the base change of `(W, D_W, f)` along a base modification
  `β : (B'', D'') ⟶ (B, D_B)` (`IsBaseModification`, `IsNormalizedBaseChange`), where `W''` lies
  over `B''` with its own projection `f'' : W'' ⟶ B''` and boundary `D_{W''}`.

For an ideal `ℐ` on `W`, its pullback `g^*ℐ := ℐ 𝒪_{W̃}` along a test morphism is given by
`AlgebraicGeometry.Scheme.IdealSheafData.comap`.

## Main definitions

* `IsTestMorphism`: the morphism `g : W' ⟶ W`, where `W'` is a scheme over the base
  `(B', D_{B'})` with structure morphism `f'` and boundary `D_{W'}`, is a test morphism to
  `(W, D_W, f)`.

## Implementation notes

* A test morphism changes the base in the second case, so the predicate records the whole new
  datum `(B', D_{B'}, W', D_{W'}, f')` together with `g`. It is an inductive predicate with one
  constructor for each kind; in the smooth case the new base is `(B, D_B)` itself.
* In the smooth case the boundary is the reduced preimage `g⁻¹(D_W)_red`, the radical
  (`AlgebraicGeometry.Scheme.IdealSheafData.radical`) of the pullback of `D_W` along `g`. When
  `D_W` is reduced, which holds for a log smooth `B`-scheme, the preimage `g⁻¹(D_W)` along a
  smooth `g` is already reduced, so then the boundary is `g⁻¹(D_W)` itself.
* Log smoothness of `(W, D_W, f)` is not part of the definition.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5.1
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.2
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- `g : W' ⟶ W` is a *test morphism* to the `B`-scheme `(W, D_W, f)` over `(B, D_B)`, where `W'`
is a scheme over the base `(B', D_{B'})` with structure morphism `f'` and boundary `D_{W'}`:
either `g` is smooth, `(B', D_{B'}) = (B, D_B)`, `f' = f ∘ g` and `D_{W'} = g⁻¹(D_W)_red`; or
`(W', D_{W'}, f')` with `g` is the base change of `(W, D_W, f)` along a base modification
`(B', D_{B'}) ⟶ (B, D_B)`. -/
@[mmp "def_tzn1_mk_test_morphism"]
public inductive IsTestMorphism {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :
    ∀ {B' W' : Scheme.{u}}, (B' ⟶ Spec (.of k)) → Mori.Divisor B' → (W' ⟶ B') →
      W'.IdealSheafData → (W' ⟶ W) → Prop
  /-- A smooth morphism `g : W' ⟶ W`, with `W'` over the same base via `f ∘ g` and with
  boundary `g⁻¹(D_W)_red`, is a test morphism. -/
  | of_smooth {W' : Scheme.{u}} (g : W' ⟶ W) [Smooth g] :
      IsTestMorphism sB DB f DW sB DB (g ≫ f) (DW.comap g).radical g
  /-- The projection `g : W'' ⟶ W` of the base change of `(W, D_W, f)` along a base
  modification `β : (B'', D'') ⟶ (B, D_B)` is a test morphism, `W''` being over `B''`. -/
  | of_isNormalizedBaseChange {B'' W'' : Scheme.{u}} {sB'' : B'' ⟶ Spec (.of k)}
      {D'' : Mori.Divisor B''} {β : B'' ⟶ B} (hβ : IsBaseModification sB sB'' DB D'' β)
      {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
      (h : IsNormalizedBaseChange f DW β D'' g f'' DW'') :
      IsTestMorphism sB DB f DW sB'' D'' f'' DW'' g

end MMP

end
