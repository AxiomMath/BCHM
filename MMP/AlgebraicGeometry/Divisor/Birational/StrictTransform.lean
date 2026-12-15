module
public import MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
import MMP.AlgebraicGeometry.Morphisms.Birational.StalkValuationSubring

/-!
# Strict transforms of prime divisors under proper birational morphisms

Let `p : W ⟶ X` be a proper birational morphism of varieties over a field `k` with `X` normal,
and let `P` be a prime divisor of `X`. Then there is exactly one prime divisor `G` of `W` whose
push-forward `p_* G` is `P`: the centre on `W` of the discrete valuation ring `𝒪_{X,P}`, which
exists and is unique by the valuative criterion of properness, is the generic point of `G`, and
any `G` with `p_* G = P` has local ring `𝒪_{W,G} = 𝒪_{X,P}`, so its generic point is that centre.

## Main results

* `BCHM.existsUnique_transformPrimeDivisor_eq_some`: every prime divisor `P` of `X` is the
  push-forward of exactly one prime divisor of `W`.

## Implementation notes

For a prime divisor `G`, the push-forward `p_* G` is either `0` or a single prime divisor with
coefficient one, and the divisor-level push-forward is the linear extension of the
prime-divisor-level one (`Mori.RationalMap.transformDivisor_single_of_eq_some`). The statement is
therefore given at the level of prime divisors: `p_* G = P` is
`Mori.RationalMap.transformPrimeDivisor p.toRationalMap G = some P`.

In [BCHM] `W` and `X` are normal varieties over `ℂ`. Only the normality of `X` is used (`𝒪_{X,P}`
is a discrete valuation ring), and any base field will do.

## References

* [C. Birkar, P. Cascini, C. Hacon and J. McKernan, *Existence of minimal models for varieties
  of log general type*][BCHM], §3.1
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori

/-- **Strict transforms of prime divisors exist and are unique.** Let `p : W ⟶ X` be a proper
birational morphism of varieties over `k` with `X` normal, and `P` a prime divisor of `X`. Then
there is exactly one prime divisor `G` of `W` whose push-forward `p_* G` is `P`. -/
@[mmp "lem_bcv_model_strict_transform"]
public theorem existsUnique_transformPrimeDivisor_eq_some
    {k : Type u} [Field k] {X W : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    (hX : IsNormalVariety k sX) {p : W ⟶ X} (hW : Mori.IsVariety k (p ≫ sX)) [IsProper p]
    (hp : IsBirationalMorphism p) (P : Mori.PrimeDivisor X) :
    ∃! G : Mori.PrimeDivisor W,
      RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P := by
  classical
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : IsIntegral W := hW.toIsIntegral
  haveI : IsSeparated sX := hX.1.toIsSeparated
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsNormal X := hX.2
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : IsDominant p := hp.isDominant
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := by
    rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of k) ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hbij := hp.functionFieldMap_bijective
  haveI := P.isDiscreteValuationRing_localRing
  haveI : ValuationRing (X.presheaf.stalk P.genericPoint) := inferInstance
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (p ≫ sX)
  let Eu := functionFieldAlgEquiv sX p hbij
  let e : X.functionField ≃+* W.functionField := RingEquiv.ofBijective (functionFieldMap p) hbij
  let R : ValuationSubring W.functionField :=
    (stalkValuationSubring P.genericPoint).comap e.symm.toRingHom
  have hη : p (genericPoint W) ⤳ P.genericPoint := by
    rw [map_genericPoint_of_isDominant p]
    exact (genericPoint_spec X).specializes trivial
  have hcomp : ∀ a : X.presheaf.stalk P.genericPoint,
      (X.presheaf.stalkSpecializes hη ≫ p.stalkMap (genericPoint W)).hom a =
        e (algebraMap _ X.functionField a) := fun a =>
    (functionFieldMap_algebraMap_of_specializes p hη a).symm
  have h1 : ∀ a : X.presheaf.stalk P.genericPoint, R.valuation
      ((X.presheaf.stalkSpecializes hη ≫ p.stalkMap (genericPoint W)).hom a) ≤ 1 := by
    intro a
    rw [hcomp, ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]
    exact ⟨a, by simp⟩
  have h2 : ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk P.genericPoint), R.valuation
      ((X.presheaf.stalkSpecializes hη ≫ p.stalkMap (genericPoint W)).hom a) < 1 := by
    intro a ha
    rw [hcomp, ValuationSubring.valuation_comap_lt_one_iff]
    simpa using valuation_stalkValuationSubring_lt_one_iff.2 ha
  have hk : ∀ c : k, algebraMap k W.functionField c ∈ R := by
    intro c
    have hsymm : ∀ y, e.symm y = Eu.symm y := fun y =>
      e.injective (by rw [e.apply_symm_apply]; exact (Eu.apply_symm_apply y).symm)
    rw [ValuationSubring.mem_comap]
    change e.symm _ ∈ _
    rw [hsymm, show algebraMap k W.functionField c = Eu (algebraMap k X.functionField c) from
      (Eu.commutes c).symm, AlgEquiv.symm_apply_apply]
    letI := stalkAlgebra sX P.genericPoint
    haveI := isScalarTower_stalk_functionField sX P.genericPoint
    rw [IsScalarTower.algebraMap_apply k (X.presheaf.stalk P.genericPoint) X.functionField]
    exact ⟨_, rfl⟩
  obtain ⟨v, hv, -, -, huniq⟩ :=
    (MMP.existsUnique_center_of_isProper hW hX.1 p rfl).1 R hk P.genericPoint hη h1 h2
  have hcoh : Order.coheight v = 1 :=
    (coheight_eq_of_functionFieldMap_bijective hbij hv).trans P.coheight_genericPoint
  have key : ∀ G : Mori.PrimeDivisor W,
      RationalMap.transformPrimeDivisor (X := W) p.toRationalMap G = some P ↔
        p G.genericPoint = P.genericPoint :=
    fun G => MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G P
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne v hcoh, (key _).2 ?_, fun G hG => ?_⟩
  · exact (congrArg p (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne v hcoh)).trans hv
  · obtain ⟨hG1, hG2⟩ := comap_stalkValuationSubring_dominates hbij ((key G).1 hG)
    exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      ((huniq G.genericPoint hG1 hG2).trans
        (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne v hcoh).symm)

end MMP.BCHM
