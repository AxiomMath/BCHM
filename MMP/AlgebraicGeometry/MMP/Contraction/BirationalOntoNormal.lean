module
public import MMP.AlgebraicGeometry.MMP.Contraction.Defs
public import MMP.AlgebraicGeometry.Morphisms.SteinFactorization

/-!
# Proper birational morphisms onto normal varieties are contractions

Let `t : Y ⟶ X` be a proper birational morphism of varieties over a field `k`, with `X` normal.
In the Stein factorization `Y ⟶ Y' ⟶ X` of `t`, the finite part `Y' ⟶ X` is birational onto the
normal `X`, hence an isomorphism. So the natural map `𝒪_X ⟶ t_* 𝒪_Y` is an isomorphism, `t` is a
contraction, and every fibre of `t` is connected.

## Main results

* `isContraction_and_isConnected_of_isBirationalMorphism`: a proper birational morphism of
  varieties with normal target is a contraction with connected fibres.

## Implementation notes

In [BCHM] both `X` and `Y` are assumed normal. Only the normality of the target `X` is used, so
`Y` is only assumed to be a variety. Connectedness of a fibre is `IsConnected (t ⁻¹' {x})` for the
topological fibre, which includes nonemptiness (a proper birational morphism is surjective).

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
* [The Stacks project][stacks-project], Tag 0AY8
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

/-- **Proper birational morphisms onto normal varieties are contractions.** Let `t : Y ⟶ X` be a
proper birational morphism of `k`-varieties with `X` normal. Then `t` is a contraction
(`𝒪_X ⟶ t_* 𝒪_Y` is an isomorphism) and every fibre of `t` is connected. -/
@[mmp "lem_bqp_birational_contraction_normal"]
public theorem isContraction_and_isConnected_of_isBirationalMorphism {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    (hX : Mori.IsNormalVariety k sX) (hY : Mori.IsVariety k sY) {t : Y ⟶ X} (ht : t ≫ sX = sY)
    [IsProper t] (hb : Mori.IsBirationalMorphism t) :
    IsContraction k sX sY t ∧ ∀ x : X, _root_.IsConnected (t ⁻¹' {x}) := by
  obtain ⟨h1, h2⟩ := MMP.Resolution.Bridges.isIso_app_and_isConnected_of_isBirationalMorphism
    sY sX hY hX t hb
  exact ⟨⟨hX.1, hY, ht, inferInstance, h1⟩, h2⟩

end MMP.Flips
