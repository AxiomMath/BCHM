module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Field

/-!
# Schemes étale over a field

Let `k` be a field. An étale `k`-algebra is a finite product of finite separable field
extensions of `k`, so every point of its spectrum is open and is the spectrum of such an
extension. Covering a scheme `F` étale over `Spec k` by affine opens, every point of `F` is the
image of an open immersion `Spec K ⟶ F` over `Spec k`, with `K` a finite separable extension
of `k`. These open points cover `F` and are pairwise disjoint, so `F` is, over `Spec k`, the
disjoint union of the spectra of finite separable field extensions of `k`.

## Main results

* `MMP.Etale.exists_isOpenImmersion_spec_field_of_etale`: every point of a scheme étale over
  `Spec k` is the image of an open immersion from `Spec K`, over `Spec k`, with `K` a finite
  separable extension of `k`.
* `MMP.Etale.exists_iso_sigma_spec_of_etale`: a scheme étale over `Spec k` is isomorphic over
  `Spec k` to a coproduct `∐ i, Spec K i` of spectra of finite separable extensions of `k`.

## Implementation notes

The disjoint union is the categorical coproduct in `Scheme`, indexed by the points of the
scheme itself, since the scheme need not be quasi-compact.

## References

* [The Stacks Project, Tag 02GL][stacks-project]
* [The Stacks Project, Tag 00U3][stacks-project]
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory Limits

namespace MMP.Etale

/-- A point of the spectrum of an étale algebra `A` over a field `k` is the image of an open
immersion, over `Spec k`, from the spectrum of a finite separable field extension of `k`. -/
private lemma exists_isOpenImmersion_spec_field {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [Algebra.Etale k A] (p : Spec (.of A)) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Module.Finite k K ∧ Algebra.IsSeparable k K ∧
      ∃ j : Spec (.of K) ⟶ Spec (.of A), IsOpenImmersion j ∧ Set.range j = {p} ∧
        j ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) =
          Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  obtain ⟨I, _, Ai, _, _, e, h⟩ := (Algebra.Etale.iff_exists_algEquiv_prod k A).1 ‹_›
  let R : I → CommRingCat := fun i => CommRingCat.of (Ai i)
  let E : CommRingCat.of A ⟶ CommRingCat.of (∀ i, Ai i) :=
    CommRingCat.ofHom e.toRingEquiv.toRingHom
  have hE : IsIso (Spec.map E) := by
    have : IsIso E := (e.toRingEquiv.toCommRingCatIso).isIso_hom
    infer_instance
  let ev : ∀ i, CommRingCat.of (∀ i, Ai i) ⟶ R i :=
    fun i => CommRingCat.ofHom (Pi.evalRingHom _ i)
  let j : ∀ i, Spec (R i) ⟶ Spec (.of A) := fun i => Spec.map (ev i) ≫ Spec.map E
  have hj' : ∀ i, Spec.map (ev i) = Sigma.ι (fun i => Spec (R i)) i ≫ sigmaSpec R :=
    fun i => (ι_sigmaSpec R i).symm
  have hj : ∀ i, IsOpenImmersion (j i) := by
    intro i
    simp only [j, hj' i]
    infer_instance
  have hcov : ∃ i, p ∈ Set.range (j i) := by
    set z := inv (sigmaSpec R) (inv (Spec.map E) p) with hz
    set t := (sigmaMk (fun i => Spec (R i))).symm z with ht
    refine ⟨t.1, t.2, ?_⟩
    have h1 : Sigma.ι (fun i => Spec (R i)) t.1 t.2 = z := by
      rw [← sigmaMk_mk]; simp [ht]
    have : j t.1 t.2 = (Sigma.ι (fun i => Spec (R i)) t.1 ≫ sigmaSpec R ≫ Spec.map E) t.2 := by
      simp only [j, hj' t.1, Category.assoc]
    have e1 : ∀ x, sigmaSpec R (inv (sigmaSpec R) x) = x := fun x => by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    have e2 : ∀ x, Spec.map E (inv (Spec.map E) x) = x := fun x => by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    rw [this, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, h1, hz, e1, e2]
  obtain ⟨i, hi⟩ := hcov
  refine ⟨Ai i, inferInstance, inferInstance, (h i).1, (h i).2, j i, hj i, ?_, ?_⟩
  · apply Set.eq_singleton_iff_unique_mem.2 ⟨hi, ?_⟩
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := hi
    congr 1
    exact Subsingleton.elim _ _
  · simp only [j, Category.assoc, ← Spec.map_comp]
    congr 1
    ext a
    simp [E, ev]

/-- Every point of a scheme étale over a field `k` is the image of an open immersion, over
`Spec k`, from the spectrum of a finite separable field extension of `k`. -/
lemma exists_isOpenImmersion_spec_field_of_etale {k : Type u} [Field k] {F : Scheme.{u}}
    (s : F ⟶ Spec (.of k)) [Etale s] (y : F) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K),
      Module.Finite k K ∧ Algebra.IsSeparable k K ∧
      ∃ f : Spec (.of K) ⟶ F, IsOpenImmersion f ∧ Set.range f = {y} ∧
        f ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
  let ψ : CommRingCat.of k ⟶ Γ(F, U) := Spec.preimage (hU.fromSpec ≫ s)
  have hψ : Spec.map ψ = hU.fromSpec ≫ s := Spec.map_preimage _
  letI : Algebra k Γ(F, U) := ψ.hom.toAlgebra
  haveI : Etale (Spec.map ψ) := by rw [hψ]; infer_instance
  haveI : Algebra.Etale k Γ(F, U) := (HasRingHomProperty.Spec_iff (P := @Etale)).1 this
  obtain ⟨p, hp⟩ : y ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hyU
  obtain ⟨K, _, _, h1, h2, j, hj, hrange, hcomp⟩ :=
    exists_isOpenImmersion_spec_field (k := k) (A := Γ(F, U)) p
  refine ⟨K, inferInstance, inferInstance, h1, h2, j ≫ hU.fromSpec, inferInstance, ?_, ?_⟩
  · have : ⇑(j ≫ hU.fromSpec) = hU.fromSpec ∘ j := rfl
    rw [this, Set.range_comp, hrange, Set.image_singleton, hp]
  · rw [Category.assoc, ← hψ]; exact hcomp

/-- A scheme étale over a field `k` is, over `Spec k`, a disjoint union of spectra of finite
separable field extensions of `k`. -/
lemma exists_iso_sigma_spec_of_etale {k : Type u} [Field k] {F : Scheme.{u}}
    (s : F ⟶ Spec (.of k)) [Etale s] :
    ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra k (K i)),
      (∀ i, Module.Finite k (K i) ∧ Algebra.IsSeparable k (K i)) ∧
      ∃ e : F ≅ ∐ fun i ↦ Spec (.of (K i)),
        e.hom ≫ Sigma.desc (fun i ↦ Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) = s := by
  choose K hF hA hfin hsep f hf hr hc using exists_isOpenImmersion_spec_field_of_etale s
  have : ∀ i, IsOpenImmersion (f i) := hf
  have hcov : ⨆ i, (f i).opensRange = ⊤ := by
    refine top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, ?_⟩
    show z ∈ Set.range (f z)
    rw [hr]; rfl
  have hdisj : Pairwise (Function.onFun Disjoint fun i => (f i).opensRange) := by
    intro i j hij
    rw [Function.onFun, disjoint_iff_inf_le]
    intro w ⟨hw1, hw2⟩
    have h1 : w ∈ Set.range (f i) := hw1
    have h2 : w ∈ Set.range (f j) := hw2
    rw [hr] at h1 h2
    exact absurd (h1.symm.trans h2) hij
  obtain ⟨hcol⟩ := nonempty_isColimit_cofanMk_of f hcov hdisj
  let e' : (∐ fun i ↦ Spec (.of (K i))) ≅ F :=
    (coproductIsCoproduct _).coconePointUniqueUpToIso hcol
  have he' : e'.hom = Sigma.desc f := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_desc]
    exact (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hcol ⟨i⟩
  refine ⟨F, K, hF, hA, fun i => ⟨hfin i, hsep i⟩, e'.symm, ?_⟩
  rw [Iso.symm_hom, Iso.inv_comp_eq, he']
  exact Sigma.hom_ext _ _ fun i => by simp [hc]

end MMP.Etale
