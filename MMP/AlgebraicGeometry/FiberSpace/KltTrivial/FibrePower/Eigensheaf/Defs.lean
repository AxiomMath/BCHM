module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalDivisor

/-!
# The eigensheaves of a fibre power

Let `h : V → T` be a morphism of schemes over a field `k` with automorphisms `ĝ_V` of `V` over `T`
for `g ∈ μ_b`, as in a semistable root model, let `V^{(s)} = V ×_T ⋯ ×_T V` be the `s`-th fibre
power with structure morphism `h^{(s)} : V^{(s)} → T` and automorphisms
`ĝ^{(s)} = ĝ_{1,V} ×_T ⋯ ×_T ĝ_{s,V}` for `g = (g_1, …, g_s) ∈ μ_b^s`, and let `K^{(s)}` be the
relative canonical divisor of the fibre power. For `g ∈ μ_b^s` put `χ(g) = g_1 ⋯ g_s`. The *`s`-th
eigensheaf* `𝓕_s` is the `𝒪_T`-submodule of `h^{(s)}_* 𝒪_{V^{(s)}}(K^{(s)})` whose sections over an
open `U ⊆ T` are the sections `u` of `𝒪_{V^{(s)}}(K^{(s)})` over `(h^{(s)})⁻¹(U)` with
`u ∘ ĝ^{(s)} = χ(g) u` for all `g ∈ μ_b^s`.

## Main definitions

* `fibrePowerEigensheaf`: the sections `𝓕_s(U)` of the `s`-th eigensheaf over an open `U ⊆ T`, as
  an additive subgroup of the rational functions on `(h^{(s)})⁻¹(U)`.

## Implementation notes

The fibre power is `CategoryTheory.Limits.widePullback` of `s` copies of `h`, with structure
morphism `h^{(s)}` given by `CategoryTheory.Limits.WidePullback.base`, and `ĝ^{(s)}` is
`widePullbackAut` applied to the automorphisms `ĝ_{i,V}`. Only the structure morphism `h`, the
automorphisms `ĝ_V` and the relation `ĝ_V ≫ h = h` enter, so the definition takes these rather than
a whole semistable root model; it also takes the data of `fibrePowerRelativeCanonicalDivisor`, and
the fibre power is assumed locally Noetherian and normal, so that its divisorial sheaves are
defined.

The divisor `K^{(s)}` is a `ℚ`-divisor, and `𝒪_{V^{(s)}}(K^{(s)})` is the divisorial sheaf of its
round-down `⌊K^{(s)}⌋`: since valuations are integers, `v_E(u) + d_E ≥ 0` is equivalent to
`v_E(u) + ⌊d_E⌋ ≥ 0`. For a semistable root model `K^{(s)}` has integral coefficients anyway.

A section `u` of `𝒦_{V^{(s)}}` over `W = (h^{(s)})⁻¹(U)` is a family of germs `u_Z` at the generic
points `η_Z` of the irreducible components `Z` meeting `W`. Since `ĝ^{(s)}` lies over `T`, it
preserves `W`, and the pull-back `u ∘ ĝ^{(s)}` has, at a component `Z'`, the image of `u_Z` under
the stalk map `𝒪_{η_Z} → 𝒪_{η_{Z'}}` of `ĝ^{(s)}`, where `Z` is the component with
`ĝ^{(s)}(η_{Z'}) = η_Z`. The condition `u ∘ ĝ^{(s)} = χ(g) u` is stated component by component in
this form, with `χ(g) ∈ k` acting through the `k`-structure `h^{(s)} ≫ s_T` of `V^{(s)}`. Over
`ℂ` this is the condition of [Ambro2004]; here `k` is any field and `μ_b = rootsOfUnity b k`.

The sections form an additive group, and they are stable under multiplication by `Γ(T, U)` through
`h^{(s)}` and under restriction, because `ĝ^{(s)}` lies over `T`; these make `𝓕_s` an
`𝒪_T`-submodule of `h^{(s)}_* 𝒪_{V^{(s)}}(⌊K^{(s)}⌋)`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace MMP.Flips

open MMP.Mori

variable {k : Type u} [Field k] {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]

/-- The sections over an open `U ⊆ T` of the `s`-th eigensheaf of the fibre power `V^{(s)}` of
`h : V ⟶ T`: the sections `u` of the divisorial sheaf of the round-down of
`fibrePowerRelativeCanonicalDivisor` over the preimage of `U` under
`CategoryTheory.Limits.WidePullback.base`, such that `u ∘ ĝ = χ(g) u` for every
`g : Fin s → rootsOfUnity b k`, where `χ(g) = ∏ i, g i` and `ĝ` is `widePullbackAut` of the
automorphisms `gV (g i)`. The pull-back `u ∘ ĝ` is taken on each irreducible component `Z'`: its
germ at the generic point of `Z'` is the image of the germ of `u` at the generic point of `Z` under
the stalk map of `ĝ`, where `ĝ` sends the generic point of `Z'` to that of `Z`. -/
@[mmp "def_msp_power_eigensheaf"]
public noncomputable def fibrePowerEigensheaf {n nT : ℕ}
    (Ω : RationalPluriForms sX n 1)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (ωT : RationalPluriForms sT nT 1)
    (hωT : (divisorOfForm ωT).IsCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    (p : V ⟶ X) [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] (h : V ⟶ T) [IsDominant h]
    [LocallyOfFinitePresentation h] {b : ℕ} (gV : rootsOfUnity b k → (V ≅ V))
    (hgV : ∀ g, (gV g).hom ≫ h = h) (s : ℕ)
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))] (U : T.Opens) :
    AddSubgroup ((rationalFunctionsPresheaf (widePullback T (fun _ : Fin s => V) (fun _ => h))).obj
      (op (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U))) where
  carrier := {φ | φ ∈ (DivisorWithCoeffs.roundDown
      (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s)).divisorialSubmodule
        (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) ∧
    ∀ (g : Fin s → rootsOfUnity b k)
      (Z' Z : irreducibleComponents
        (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}))
      (hZ' : componentGenericPoint _ Z' ∈ WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U)
      (hZ : componentGenericPoint _ Z ∈ WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U)
      (e : (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h)
          (fun i => gV (g i)) (fun i => hgV (g i))).hom
        (componentGenericPoint _ Z') = componentGenericPoint _ Z),
      ((widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h)
          (fun i => gV (g i)) (fun i => hgV (g i))).hom.stalkMap
          (componentGenericPoint _ Z')).hom
        (((widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.stalkSpecializes
          (specializes_of_eq e)).hom (φ ⟨Z, hZ⟩)) =
      ((widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.germ ⊤
          (componentGenericPoint _ Z') trivial).hom
        ((WidePullback.base (fun _ : Fin s => h) ≫ sT).appTop.hom
          ((Scheme.ΓSpecIso (.of k)).inv.hom (∏ i, ((g i : kˣ) : k)))) * φ ⟨Z', hZ'⟩}
  zero_mem' := ⟨Submodule.zero_mem _, fun g Z' Z hZ' hZ e => by
    erw [map_zero, map_zero, mul_zero]⟩
  add_mem' := fun {φ ψ} hφ hψ => ⟨Submodule.add_mem _ hφ.1 hψ.1, fun g Z' Z hZ' hZ e => by
    erw [map_add, map_add, hφ.2 g Z' Z hZ' hZ e, hψ.2 g Z' Z hZ' hZ e, ← mul_add]; rfl⟩
  neg_mem' := fun {φ} hφ => ⟨Submodule.neg_mem _ hφ.1, fun g Z' Z hZ' hZ e => by
    erw [map_neg, map_neg, hφ.2 g Z' Z hZ' hZ e, ← mul_neg]; rfl⟩

end MMP.Flips

end
