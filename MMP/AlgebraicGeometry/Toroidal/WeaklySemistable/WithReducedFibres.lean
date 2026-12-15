module
public import MMP.AlgebraicGeometry.Toroidal.Embedding.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective

/-!
# Weakly semistable morphisms with all fibres reduced

Let `(T, Σ_T)` be an snc pair (`IsSNCPair`): `T` is a smooth variety over a field `k` and `Σ_T`
a reduced snc divisor on `T`. Put `U_T = T ∖ Supp Σ_T`. A morphism `h : V → T` is *weakly
semistable with respect to `Σ_T`* if

* `V` is a normal variety over `k`;
* `h` is projective and surjective;
* `h` is weakly semistable over `(T, Σ_T)` in the chart sense (`IsWeaklySemistable`);
* `h⁻¹(U_T) ⊆ V` is a toroidal embedding (`IsToroidalEmbedding`);
* every irreducible component of the fibre of `h` over a closed point `t ∈ T` has dimension
  `dim V - dim T`;
* the scheme-theoretic fibre `V_t = V ×_T Spec κ(t)` is reduced for every point `t ∈ T`, closed
  or not.

## Main definitions

* `IsWeaklySemistableWithReducedFibres sT DT h`: the morphism `h : V ⟶ T` is weakly semistable
  with respect to `Σ_T`, where `T` is a `k`-scheme with structure morphism `sT`.

## Implementation notes

* Abramovich and Karu work over `ℂ`; the definition is stated over an arbitrary field `k`. The
  variety `V` is a `k`-scheme through `h ≫ sT`.
* The standing assumption that `(T, Σ_T)` is an snc pair is recorded as the field `isSNCPair`,
  so that every result about these morphisms has it at hand.
* Projectivity is `IsGrothendieckProjective`.
* The fibres are Mathlib's scheme-theoretic fibres `h.fiber t`, whose underlying space is
  homeomorphic to the set-theoretic fibre `h⁻¹(t)`; dimensions are topological Krull dimensions.
* The equality `dim Z = dim V - dim T` is written `dim Z + dim T = dim V`, which avoids
  truncated subtraction in `WithBot ℕ∞`; the dimensions of varieties are finite, so the two
  forms agree.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

/-- `h : V ⟶ T` is *weakly semistable with respect to `Σ_T`*, where `T` is a `k`-scheme with
structure morphism `sT`: `(T, Σ_T)` is an snc pair, `V` is a normal variety, `h` is projective,
surjective and weakly semistable over `(T, Σ_T)`, `h⁻¹(T ∖ Supp Σ_T) ⊆ V` is a toroidal
embedding, every irreducible component of a closed fibre has dimension `dim V - dim T`, and every
scheme-theoretic fibre is reduced. -/
@[mmp "def_tzn2_weakly_semistable"]
public structure IsWeaklySemistableWithReducedFibres {k : Type u} [Field k] {V T : Scheme.{u}}
    (sT : T ⟶ Spec (.of k)) (DT : Divisor T) (h : V ⟶ T) : Prop where
  /-- `(T, Σ_T)` is an snc pair. -/
  isSNCPair : IsSNCPair sT DT
  /-- `V` is a normal variety over `k`. -/
  isNormalVariety : IsNormalVariety k (h ≫ sT)
  /-- `h` is projective. -/
  isGrothendieckProjective : IsGrothendieckProjective h
  /-- `h` is surjective. -/
  surjective : Surjective h
  /-- `h` is weakly semistable over `(T, Σ_T)`. -/
  isWeaklySemistable : IsWeaklySemistable sT DT h
  /-- `h⁻¹(T ∖ Supp Σ_T) ⊆ V` is a toroidal embedding. -/
  isToroidalEmbedding : IsToroidalEmbedding (h ≫ sT) (h ⁻¹ᵁ DT.supp.compl)
  /-- Every irreducible component of a fibre over a closed point has dimension
  `dim V - dim T`. -/
  dim_irreducibleComponent_fiber : ∀ t ∈ closedPoints T, ∀ Z ∈ irreducibleComponents (h.fiber t),
    topologicalKrullDim Z + topologicalKrullDim T = topologicalKrullDim V
  /-- Every scheme-theoretic fibre is reduced. -/
  isReduced_fiber : ∀ t : T, IsReduced (h.fiber t)

end MMP

end
