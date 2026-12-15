module
public import MMP.AlgebraicGeometry.Morphisms.Etale.DominantSameDimension

/-!
# Étale pull-backs of rational pluricanonical forms are nonzero

Let `g : W ⟶ X` be an étale morphism of varieties over a perfect field `k`, of dimension `d`.
Then `g` is dominant and `dim W = dim X`, so the pull-back `g^*τ` of a rational `m`-canonical
form `τ` on `X` is defined. If `τ ≠ 0` then `g^*τ ≠ 0`: the extension `k(X) → k(W)` is finite
separable, so a generator `σ₀` of the one-dimensional `k(X)`-vector space `Ω^d_{k(X)/k}` pulls
back to a generator of `Ω^d_{k(W)/k}`, and writing `τ = φ σ₀^{⊗m}` with `φ ≠ 0` gives
`g^*τ = g^*φ (g^*σ₀)^{⊗m} ≠ 0`.

## Main results

* `Mori.pullbackRationalPluriForms_ne_zero_of_etale`: the pull-back of a nonzero rational
  `m`-canonical form along an étale morphism of varieties is nonzero.

## Implementation notes

Kollár and Mori [KollarMori] work with varieties over `ℂ`. We allow `k` to be any perfect field,
which makes `Ω^d_{k(X)/k}` one-dimensional for `d = dim X`; over an imperfect field this can fail
(for instance for the regular curve `y^p = t + x^p` over `𝔽_p(t)`, whose function field
`𝔽_p(t^{1/p})(x)` has a two-dimensional space of differentials), and then the pull-back of forms is
zero by definition even along the identity. Rather than assuming that `W` and `X` are varieties,
`pullbackRationalPluriForms_ne_zero_of_etale` assumes that `X` is integral and locally of finite
type over `k` via `sX`, and that `W` is integral, with structure morphism `g ≫ sX`. The dominance
of `g` needed to form `g^*τ` is supplied by `isDominant_and_topologicalKrullDim_eq_of_etale`.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.2
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Mori

/-- The extension of function fields `k(X) → k(W)` induced by an étale morphism of integral schemes
is formally étale: it is the stalk map at the generic point, which is formally unramified and
essentially of finite type, between fields. -/
private theorem formallyEtale_functionFieldMapAlgebra {W X : Scheme.{u}} [IsIntegral X]
    [IsIntegral W] (g : W ⟶ X) [Etale g] [IsDominant g] :
    letI := functionFieldMapAlgebra g
    Algebra.FormallyEtale X.functionField W.functionField := by
  have h1 : ((g.stalkMap (genericPoint W)).hom).FormallyUnramified :=
    FormallyUnramified.stalkMap g _
  have h2 : ((g.stalkMap (genericPoint W)).hom).EssFiniteType :=
    LocallyOfFiniteType.stalkMap g _
  set c := (X.presheaf.stalkCongr
    (Inseparable.of_eq (map_genericPoint_of_isDominant g).symm)).hom.hom
  have hb : Function.Bijective c := ConcreteCategory.bijective_of_isIso _
  have h3 : c.FormallyUnramified := RingHom.FormallyUnramified.of_surjective hb.2
  have h4 : c.EssFiniteType := (RingHom.FiniteType.of_surjective _ hb.2).essFiniteType
  have e : functionFieldMap g = (g.stalkMap (genericPoint W)).hom.comp c := rfl
  have hu : (functionFieldMap g).FormallyUnramified := by
    rw [e]
    exact RingHom.FormallyUnramified.comp h3 h1
  have hf : (functionFieldMap g).EssFiniteType := by
    rw [e]
    exact RingHom.EssFiniteType.comp h4 h2
  letI := functionFieldMapAlgebra g
  have : Algebra.FormallyUnramified X.functionField W.functionField := hu
  have : Algebra.EssFiniteType X.functionField W.functionField := hf
  exact Algebra.FormallyEtale.of_formallyUnramified_of_field _ _

/-- Let `g : W ⟶ X` be an étale morphism of integral schemes, with `X` locally of finite type over
a perfect field `k` and of dimension `d`. Then `g` is dominant, and the pull-back `g^*τ` of a
nonzero rational `m`-canonical form `τ` on `X` is nonzero. -/
@[mmp "lem_tsr_etale_pullback_form_nonzero"]
public theorem pullbackRationalPluriForms_ne_zero_of_etale {k : Type u} [Field k]
    [PerfectField k] {W X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [LocallyOfFiniteType sX] [IsIntegral W] (g : W ⟶ X) [Etale g] {d : ℕ}
    (hd : topologicalKrullDim X = d) {m : ℤ} {τ : RationalPluriForms sX d m} (hτ : τ ≠ 0) :
    haveI := (isDominant_and_topologicalKrullDim_eq_of_etale sX g).1
    pullbackRationalPluriForms sX g τ ≠ 0 := by
  haveI := (isDominant_and_topologicalKrullDim_eq_of_etale sX g).1
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (g ≫ sX)
  let := functionFieldMapAlgebra g
  have := isScalarTower_functionFieldMap sX g
  have := formallyEtale_functionFieldMapAlgebra g
  have := essFiniteType_functionField (sX := sX)
  have hfd : FiniteDimensional X.functionField Ω[X.functionField⁄k] :=
    (trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k X.functionField).1
  have hrank : Module.finrank X.functionField Ω[X.functionField⁄k] = d :=
    (finrank_kaehlerDifferential_eq_trdeg k X.functionField).trans
      (toNat_trdeg_functionField_of_topologicalKrullDim_eq hd)
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_formallyEtale (k := k)
    (K' := W.functionField) hrank
  have hpull : pullbackRationalPluriForms sX g τ = pullbackFormsAlong hω m τ :=
    pullbackForms_eq hω m τ
  have hrepr := repr_pullbackFormsAlong hω m τ
  intro h0
  have h0' : pullbackFormsAlong hω m τ = 0 := hpull ▸ h0
  have h1 : algebraMap X.functionField W.functionField
      ((ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) m).repr τ ()) = 0 := by
    rw [← hrepr, h0']
    simp
  exact repr_ne_zero_of_ne_zero _ hτ ((map_eq_zero_iff _ (algebraMap _ _).injective).mp h1)

end MMP.Mori
