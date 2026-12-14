module
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import MMP.Attr

/-!
# Local rings of an étale morphism

Let `g : W ⟶ X` be an étale morphism of schemes with `X` locally Noetherian, let `w ∈ W` and
`x = g w`. Then the stalk map `𝒪_{X,x} ⟶ 𝒪_{W,w}` is a flat local homomorphism, the maximal
ideal of `𝒪_{X,x}` generates the maximal ideal of `𝒪_{W,w}`, the residue field extension
`κ(w) / κ(x)` is finite and separable, and `dim 𝒪_{W,w} = dim 𝒪_{X,x}`.

The first three assertions come from flatness and formal unramifiedness of the stalk map; the
residue field extension is separable and essentially of finite type, hence finite. For the
dimension, flatness gives going down, so `ht 𝔪_w = ht 𝔪_x + ht (𝔪_w / 𝔪_x 𝒪_{W,w})`, and the
last term vanishes because `𝔪_x 𝒪_{W,w} = 𝔪_w`.

## Main results

* `Etale.stalkMap_structure`: the local structure of an étale morphism at a point.

## Implementation notes

Only `X` is assumed locally Noetherian: `W` is then automatically so, since an étale morphism
is locally of finite type. The residue field extension is `Scheme.Hom.residueFieldMap`, and its
finiteness is stated as `RingHom.Finite`.

## References

* [The Stacks Project, Tags 02GU, 00ON and 00HS][stacks-project]
-/

universe u

open AlgebraicGeometry IsLocalRing

namespace MMP.Etale

/-- **Local rings of an étale morphism.** If `g : W ⟶ X` is étale with `X` locally Noetherian
and `w : W`, then `𝒪_{X,g w} ⟶ 𝒪_{W,w}` is a flat local homomorphism with
`𝔪_{g w} 𝒪_{W,w} = 𝔪_w`, the residue field extension `κ(w) / κ(g w)` is finite separable, and
`dim 𝒪_{W,w} = dim 𝒪_{X,g w}`. -/
@[mmp "lem_tsr_lib_etale_local_ring"]
public theorem stalkMap_structure {W X : Scheme.{u}} (g : W ⟶ X) [Etale g]
    [IsLocallyNoetherian X] (w : W) :
    (g.stalkMap w).hom.Flat ∧ IsLocalHom (g.stalkMap w).hom ∧
    (maximalIdeal (X.presheaf.stalk (g w))).map (g.stalkMap w).hom =
      maximalIdeal (W.presheaf.stalk w) ∧
    (g.residueFieldMap w).hom.Finite ∧
    (letI := (g.residueFieldMap w).hom.toAlgebra;
      Algebra.IsSeparable (X.residueField (g w)) (W.residueField w)) ∧
    ringKrullDim (W.presheaf.stalk w) = ringKrullDim (X.presheaf.stalk (g w)) := by
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian g
  algebraize [(g.stalkMap w).hom]
  have : IsLocalHom (algebraMap (X.presheaf.stalk (g w)) (W.presheaf.stalk w)) :=
    inferInstanceAs <| IsLocalHom (g.stalkMap w).hom
  have : Algebra.EssFiniteType (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap g w
  have : Algebra.FormallyUnramified (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap g w
  have : Module.Flat (X.presheaf.stalk (g w)) (W.presheaf.stalk w) := by
    rw [← RingHom.flat_algebraMap_iff, RingHom.algebraMap_toAlgebra]
    exact Flat.stalkMap g w
  have hmax := Algebra.FormallyUnramified.map_maximalIdeal (R := X.presheaf.stalk (g w))
    (S := W.presheaf.stalk w)
  refine ⟨Flat.stalkMap g w, inferInstance, hmax, ?_, inferInstance, ?_⟩
  · have h := Algebra.FormallyUnramified.finite_of_free (ResidueField (X.presheaf.stalk (g w)))
      (ResidueField (W.presheaf.stalk w))
    letI := (g.residueFieldMap w).hom.toAlgebra
    change Module.Finite (X.residueField (g w)) (W.residueField w)
    convert! h
    refine Algebra.algebra_ext _ _ fun x ↦ ?_
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
    rfl
  · have : Algebra.HasGoingDown (X.presheaf.stalk (g w)) (W.presheaf.stalk w) :=
      Algebra.HasGoingDown.of_flat
    have : (maximalIdeal (W.presheaf.stalk w)).LiesOver (maximalIdeal (X.presheaf.stalk (g w))) :=
      ⟨(IsLocalRing.maximalIdeal_comap (algebraMap _ (W.presheaf.stalk w))).symm⟩
    have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
      (maximalIdeal (X.presheaf.stalk (g w))) (maximalIdeal (W.presheaf.stalk w))
    rw [hmax, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, h]

end MMP.Etale
