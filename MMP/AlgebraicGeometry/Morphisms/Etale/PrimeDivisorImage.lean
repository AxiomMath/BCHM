module
public import MMP.AlgebraicGeometry.Morphisms.Etale.StalkMap
public import MMP.AlgebraicGeometry.Divisor.Principal

/-!
# Images of prime divisors under étale morphisms

Let `g : W ⟶ X` be an étale morphism of schemes with `X` locally Noetherian, and let `Γ'` be a
prime divisor of `W` with generic point `η`. Then the closure of `g η` is a prime divisor of
`X`: the reduced closed subscheme on it is integral, and it has codimension one because the
stalk map `𝒪_{X,g η} ⟶ 𝒪_{W,η}` of an étale morphism preserves Krull dimension, while the
codimension of the closure of a point is the dimension of the local ring there.

## Main results

* `Etale.exists_primeDivisor_genericPoint_eq`: the closure of the image of the generic point
  of a prime divisor under an étale morphism is a prime divisor.

## Implementation notes

In [KollarMori] the result concerns an étale morphism of varieties. Only local Noetherianity of
the target is used, so `exists_primeDivisor_genericPoint_eq` is stated for an étale morphism of
schemes with locally Noetherian target; a variety over a field is locally Noetherian. That the
closure of `g η` is a prime divisor is expressed by the existence of a prime divisor of `X` whose
generic point is `g η`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori]
-/

universe u

open AlgebraicGeometry

namespace MMP.Etale

/-- **Image of a prime divisor under an étale morphism.** If `g : W ⟶ X` is étale with `X`
locally Noetherian and `Γ'` is a prime divisor of `W`, then the closure of `g η_{Γ'}` is a prime
divisor of `X`: there is a prime divisor `Γ` of `X` with generic point `g η_{Γ'}`. -/
@[mmp "lem_tsr_etale_image_prime_divisor"]
public theorem exists_primeDivisor_genericPoint_eq {W X : Scheme.{u}} (g : W ⟶ X) [Etale g]
    [IsLocallyNoetherian X] (Γ' : Mori.PrimeDivisor W) :
    ∃ Γ : Mori.PrimeDivisor X, Γ.genericPoint = g Γ'.genericPoint := by
  have h := (stalkMap_structure g Γ'.genericPoint).2.2.2.2.2
  have h1 : Order.coheight (g Γ'.genericPoint) = 1 := by
    rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight,
      Γ'.coheight_genericPoint] at h
    have : ((Order.coheight (g Γ'.genericPoint) : ℕ∞) : WithBot ℕ∞) = ((1 : ℕ∞) : WithBot ℕ∞) :=
      h.symm
    exact_mod_cast this
  exact ⟨PrimeDivisor.ofCoheightOne _ h1, PrimeDivisor.genericPoint_ofCoheightOne _ h1⟩

end MMP.Etale
