module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ControlledTransform

/-!
# The strict transform of a submanifold along a cobordant blow-up

Let `J = K^{1/d}` be a centre on a log smooth `B`-scheme `W`, let `σ : W' → W` be the cobordant
blow-up of `W` along `J` (`IsCobordantBlowup`), with exceptional coordinate `s`, and let `H ⊆ W` be
a `B`-submanifold (`IsSubmanifoldOverBase`) with ideal sheaf `𝓘_H`. The centre `J` is
*`H`-admissible* if it is `1`-admissible for `𝓘_H` (`IsAdmissibleFor K d 𝓘_H 1`), i.e. `𝓘_H ⊆ J_1`.
The *strict transform* of `H` is then the closed subscheme `H' = V(σ^c(𝓘_H, 1)) ⊆ W'` cut out by
the controlled transform of `𝓘_H` with weight `1` (`cobordantControlledTransform`), with boundary
`D_{H'} = (D_{W'} ∩ H')_red`.

## Main definitions

* `cobordantStrictTransform σ s 𝓘_H`: the ideal sheaf `σ^c(𝓘_H, 1)` of the strict transform `H'`
  of `H`.

## Implementation notes

* The closed subscheme `H'` is given by its ideal sheaf `σ^c(𝓘_H, 1) : W'.IdealSheafData`; its
  points are its `support` and its underlying scheme is its `subscheme`, with closed immersion
  `subschemeι`, as for `IsSubmanifoldOverBase`.
* The controlled transform is defined for every morphism `σ` and global section `s`, so the strict
  transform is too: the definition does not require `σ` to be a cobordant blow-up of a centre
  `J`, `H` to be a `B`-submanifold, or `J` to be `H`-admissible.
* The boundary of `H'` is `D_{H'} = (D_{W'} ∩ H')_red`, where
  `D_{W'} = (D_W.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical` is the
  boundary of the cobordant blow-up; as an ideal sheaf on `H'` it is
  `(D_{W'}.comap (cobordantStrictTransform σ s 𝓘_H).subschemeι).radical`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*],
  §4.3
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace MMP

/-- The *strict transform* `H' = V(σ^c(𝓘_H, 1))` of the closed subscheme `H` of `W` (given by its
ideal sheaf) along `σ : W' ⟶ W` with exceptional coordinate `s`: the controlled transform of
`𝓘_H` with weight `1`. When `σ` is the cobordant blow-up of a centre `J` with `𝓘_H ⊆ J_1`, this
is the ideal sheaf `s^{-1} 𝓘_H 𝒪_{W'}`. -/
@[mmp "def_tzn1_cb_strict_transform"]
public noncomputable abbrev cobordantStrictTransform {W W' : Scheme.{u}} (σ : W' ⟶ W)
    (s : Γ(W', ⊤)) (H : W.IdealSheafData) : W'.IdealSheafData :=
  cobordantControlledTransform σ s H 1

end MMP

end
