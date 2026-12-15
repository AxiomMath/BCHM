module
public import Mathlib
public import MMP.Attr

/-!
# Derivations of a stalk along a formally unramified morphism

Let `ψ : U ⟶ M` be a formally unramified (for instance étale) morphism of schemes, `x ∈ U`
and `y = ψ x`. The stalk map `𝒪_{M,y} → 𝒪_{U,x}` is formally unramified, i.e.
`Ω[𝒪_{U,x}⁄𝒪_{M,y}] = 0`. A derivation `D : 𝒪_{U,x} → N` into an `𝒪_{U,x}`-module `N` which
vanishes on the image of `𝒪_{M,y}` is an `𝒪_{M,y}`-derivation, factors through
`Ω[𝒪_{U,x}⁄𝒪_{M,y}] = 0`, and is therefore zero. For `ψ` étale, every `ℂ`-derivation
`𝒪_{U,x} → κ(x)` vanishing on the image of `𝒪_{M,y}` is zero.

## Main results

* `FormallyUnramified.derivation_eq_zero_of_apply_stalkMap_eq_zero`: a derivation of `𝒪_{U,x}`
  killing the image of `ψ.stalkMap x` is zero.

## Implementation notes

* The morphism `ψ` is only assumed formally unramified, which étale morphisms are
  (`AlgebraicGeometry.Etale.instFormallyUnramified`). The derivation is over an arbitrary
  commutative ring `R` acting on `𝒪_{U,x}`, with values in an arbitrary `𝒪_{U,x}`-module `N`
  compatible with `R`. The case of an étale morphism of `ℂ`-schemes and a `ℂ`-derivation
  `𝒪_{U,x} → κ(x)` is `R = ℂ` and `N = κ(x)`, with the `𝒪_{U,x}`-module structure on `κ(x)` given
  by `U.residue x`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AbramovichKaru2000]
* [The Stacks project, Tags 0H93 and 00RT]
-/

open AlgebraicGeometry

universe u

namespace MMP

private theorem derivation_eq_zero_of_formallyUnramified
    {A B N : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.FormallyUnramified A B]
    [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (D : Derivation A B N) : D = 0 := by
  ext b
  rw [← Derivation.liftKaehlerDifferential_comp_D D b]
  simp [Subsingleton.elim (KaehlerDifferential.D A B b) 0]

/-- **Derivations along a formally unramified morphism.** Let `ψ : U ⟶ M` be formally
unramified (e.g. étale), `x ∈ U`, and `D : 𝒪_{U,x} → N` an `R`-derivation into an
`𝒪_{U,x}`-module `N` (e.g. `N = κ(x)`). If `D ∘ ψ^# = 0` on `𝒪_{M,ψ x}`, then `D = 0`. -/
@[mmp "lem_tzn1_centred_chart_residue_derivation"]
public theorem FormallyUnramified.derivation_eq_zero_of_apply_stalkMap_eq_zero
    {U M : Scheme.{u}} (ψ : U ⟶ M) [FormallyUnramified ψ] (x : U)
    {R : Type*} [CommRing R] [Algebra R (U.presheaf.stalk x)]
    {N : Type*} [AddCommGroup N] [Module (U.presheaf.stalk x) N] [Module R N]
    [IsScalarTower R (U.presheaf.stalk x) N]
    (D : Derivation R (U.presheaf.stalk x) N)
    (hD : ∀ a, D (ψ.stalkMap x a) = 0) : D = 0 := by
  letI : Algebra (M.presheaf.stalk (ψ x)) (U.presheaf.stalk x) := (ψ.stalkMap x).hom.toAlgebra
  haveI : Algebra.FormallyUnramified (M.presheaf.stalk (ψ x)) (U.presheaf.stalk x) :=
    AlgebraicGeometry.FormallyUnramified.stalkMap ψ x
  letI : Module (M.presheaf.stalk (ψ x)) N :=
    Module.compHom N (algebraMap (M.presheaf.stalk (ψ x)) (U.presheaf.stalk x))
  haveI : IsScalarTower (M.presheaf.stalk (ψ x)) (U.presheaf.stalk x) N :=
    ⟨fun a b n => by
      show (algebraMap (M.presheaf.stalk (ψ x)) (U.presheaf.stalk x) a * b) • n
        = (algebraMap (M.presheaf.stalk (ψ x)) (U.presheaf.stalk x) a) • (b • n)
      rw [mul_smul]⟩
  let D' : Derivation (M.presheaf.stalk (ψ x)) (U.presheaf.stalk x) N :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun a b => by
        show D (algebraMap _ _ a * b) =
          (algebraMap (M.presheaf.stalk (ψ x)) (U.presheaf.stalk x) a) • D b
        have h0 : D (algebraMap (M.presheaf.stalk (ψ x)) (U.presheaf.stalk x) a) = 0 := hD a
        rw [D.leibniz, h0]
        simp [mul_comm]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have := derivation_eq_zero_of_formallyUnramified D'
  ext b
  have h : D' b = 0 := by rw [this]; rfl
  exact h

end MMP
