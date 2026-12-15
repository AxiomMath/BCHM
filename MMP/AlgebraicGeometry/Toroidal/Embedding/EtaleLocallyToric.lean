module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.AlgebraicGeometry.Toroidal.Embedding.Defs
public import MMP.AlgebraicGeometry.Toroidal.Chart.EtaleNormal

/-!
# Toroidal embeddings are étale locally toric

A toroidal embedding $U ⊆ X$ over a field $k$ is, étale locally at each closed point $x ∈ X$, an
affine toric variety with its toric boundary: there are a lattice $N$, a cone $σ ⊆ N_ℝ$, a normal
variety $W$ with a point $w$, and étale morphisms $g : W → X$ and $c : W → X_σ$ to the affine toric
variety $X_σ$ of $σ$ such that $g(w) = x$ and $g⁻¹(X ∖ U) = c⁻¹(∂X_σ)$ as subsets of $W$.

## Main results

* `IsToroidalEmbedding.exists_etale_affineToricVariety`: a toroidal embedding is, étale locally
  at every closed point, an affine toric variety together with its toric boundary.

## Implementation notes

* Kempf, Knudsen, Mumford and Saint-Donat work over $ℂ$ with $X$ normal;
  `IsToroidalEmbedding.exists_etale_affineToricVariety` holds over an arbitrary field $k$ and for
  any $X$.
* A lattice is a type `N : Type` with `[AddCommGroup N]`, `[Module.Free ℤ N]` and
  `[Module.Finite ℤ N]`, the dual lattice is `Module.Dual ℤ N` with the evaluation pairing
  `LinearMap.id`, and a cone $σ ⊆ N_ℝ = ℝ ⊗_ℤ N$ is a salient pointed cone with
  `PointedCone.IsRationalPolyhedral σ`.
* $W$ is a normal variety over $k$ through the composite of $g$ with the structure morphism of
  $X$ (`Mori.IsNormalVariety`), and $∂X_σ$ is the support of `toricBoundary`.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*
* G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*
-/

open CategoryTheory AlgebraicGeometry TensorProduct

public section

namespace MMP

universe u

private lemma etale_comp_fst {X S V W : Scheme.{u}} (f : X ⟶ S) (z : V ⟶ S) [Etale z]
    (c : W ⟶ CategoryTheory.Limits.pullback f z) [Etale c] :
    Etale (c ≫ CategoryTheory.Limits.pullback.fst f z) := by
  haveI : Etale (CategoryTheory.Limits.pullback.fst f z) :=
    MorphismProperty.of_isPullback (P := @Etale)
      (CategoryTheory.IsPullback.of_hasPullback f z).flip inferInstance
  infer_instance

/-- If `W` is étale over the fibre product of the affine toric variety `X_σ` of a strictly convex
rational polyhedral cone `σ` with a smooth `V ⟶ S`, then `W` is normal. -/
private lemma isNormal_of_etale_pullback {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {S V W : Scheme.{u}}
    (f : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (ℝ ⊗[ℤ] N)) ⟶ S) (z : V ⟶ S) [Smooth z]
    (g : W ⟶ CategoryTheory.Limits.pullback f z) [Etale g] : IsNormal W := by
  haveI : IsNormal (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k LinearMap.id hσ hσs
  haveI : Smooth (CategoryTheory.Limits.pullback.fst f z) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (CategoryTheory.IsPullback.of_hasPullback f z).flip ‹_›
  haveI : IsNormal (CategoryTheory.Limits.pullback f z) :=
    isNormal_of_smooth (CategoryTheory.Limits.pullback.fst f z)
  exact isNormal_of_etale g

/-- **Toroidal embeddings are étale locally toric.** Let `U ⊆ X` be a toroidal embedding over a
field `k` and `x` a closed point of `X`. There are a lattice `N`, a strictly convex rational
polyhedral cone `σ ⊆ N_ℝ`, a normal variety `W` (over `k` through `g ≫ sX`) with a point `w`, and
étale morphisms `g : W ⟶ X` and `c : W ⟶ X_σ` with `g w = x` and `g⁻¹(X ∖ U) = c⁻¹(∂X_σ)`. -/
@[mmp "lem_tsr_sing_embedding_chart"]
public theorem IsToroidalEmbedding.exists_etale_affineToricVariety {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {U : X.Opens} (hU : IsToroidalEmbedding sX U)
    {x : X} (hx : x ∈ closedPoints X) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module.Free ℤ N) (_ : Module.Finite ℤ N)
      (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)),
      PointedCone.IsRationalPolyhedral σ ∧ (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient ∧
      ∃ (W : Scheme.{u}) (w : W) (g : W ⟶ X)
        (c : W ⟶ affineToricVariety k ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))),
        Mori.IsNormalVariety k (g ≫ sX) ∧ Etale g ∧ Etale c ∧ g.base w = x ∧
        g.base ⁻¹' (U : Set X)ᶜ =
          c.base ⁻¹'
            ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
              Set _) := by
  obtain ⟨ch⟩ := hU.isToroidal x hx
  letI := ch.addCommGroup
  haveI := ch.free
  haveI := ch.finite
  have hs := ch.isSNCChart
  haveI : Etale ch.q := hs.etale
  haveI : IsEmpty (ULift.{u} (Fin ch.n)) := by
    haveI : IsEmpty {E : Mori.PrimeDivisor (Spec (.of k)) //
        E ∈ (0 : Mori.Divisor (Spec (.of k))).support ∧ sX.base x ∈ E.support} := by
      refine ⟨fun e => ?_⟩
      simpa using e.2.1
    haveI : IsEmpty (Fin ch.n) := Function.isEmpty ch.i
    infer_instance
  haveI hZe : Etale (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
      fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) := by
    haveI : Etale (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
        (fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) ≫
        (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k))) := by
      rw [AffineSpace.homOfVector_over]
      infer_instance
    exact Etale.of_comp _ (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k))
  haveI hZs : Smooth (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
      fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) := inferInstance
  haveI := ch.etale_p
  haveI := ch.etale_c
  haveI : Etale (CategoryTheory.Limits.pullback.fst sX ch.q) :=
    MorphismProperty.of_isPullback (P := @Etale)
      (CategoryTheory.IsPullback.of_hasPullback sX ch.q).flip inferInstance
  have hvar := ch.isVariety
  have hgs : (ch.p ≫ CategoryTheory.Limits.pullback.fst sX ch.q) ≫ sX =
      ch.p ≫ CategoryTheory.Limits.pullback.snd sX ch.q ≫ ch.q ≫ 𝟙 (Spec (.of k)) := by
    rw [Category.assoc, CategoryTheory.Limits.pullback.condition]
    simp
  refine ⟨ch.N, ch.addCommGroup, ch.free, ch.finite, ch.σ, ch.isRationalPolyhedral, ch.salient,
    ch.W, ch.w, ch.p ≫ CategoryTheory.Limits.pullback.fst sX ch.q,
    ch.c ≫ CategoryTheory.Limits.pullback.fst _ _, ⟨?_, ?_⟩, inferInstance, ?_, ch.fst_apply, ?_⟩
  · rw [hgs]; exact hvar
  · exact isNormal_of_etale_pullback ch.isRationalPolyhedral ch.salient _ _ ch.c
  · exact etale_comp_fst _ _ ch.c
  · have e : ((Mori.boundaryDivisor U).supp : Set X) = (U : Set X)ᶜ := by
      rw [hU.supp_boundaryDivisor]; rfl
    exact (congrArg (fun S => (ch.p ≫ CategoryTheory.Limits.pullback.fst sX ch.q).base ⁻¹' S)
      e).symm.trans ch.preimage_supp

end MMP

end
