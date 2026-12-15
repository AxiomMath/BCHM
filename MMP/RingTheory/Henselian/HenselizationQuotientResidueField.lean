module
public import Mathlib
public import MMP.Attr
public import MMP.RingTheory.Henselian.ArtinApproximation

/-!
# Henselization commutes with quotients

Let `(R, 𝔪)` be a local ring, `Rʰ` a henselization of `R` and `I ⊆ 𝔪` an ideal. Then the
quotient `Rʰ / I Rʰ` is a henselization of the local ring `R / I`, for the `R / I`-algebra
structure induced by `R → Rʰ`.

## Main results

* `isHenselization_quotient`: `Rʰ / I Rʰ` is a henselization of `R / I`.

## Implementation notes

* "`Rʰ` is the henselization of `R`" is the predicate
  `IsLocalRing.IsHenselization R (ResidueField R) Rʰ`: `Rʰ` is a henselian local ring,
  ind-étale over `R`, with residue field identified with that of `R`. The conclusion is the same
  predicate for `R ⧸ I` and `Rʰ ⧸ I.map (algebraMap R Rʰ)`, with the residue field of `R ⧸ I`
  prescribed.
* The two quotients are local because `I ⊆ 𝔪` and `I Rʰ ⊆ 𝔪 Rʰ = 𝔪_{Rʰ}`; these instances are
  supplied inside the statement.
* `R` and `Rʰ` live in independent universes.

## References

* [Stacks Project, Tag 05WQ](https://stacks.math.columbia.edu/tag/05WQ)
-/

@[expose] public section

open IsLocalRing

namespace MMP

private theorem isLocalHom_quotientMk {A : Type*} [CommRing A] [IsLocalRing A] (J : Ideal A)
    (hJ : J ≤ maximalIdeal A) : IsLocalHom (Ideal.Quotient.mk J) :=
  isLocalHom_of_le_jacobson_bot _ (by rwa [jacobson_eq_maximalIdeal ⊥ bot_ne_top])

private theorem bijective_residueMap_quotientMk {A : Type*} [CommRing A] [IsLocalRing A]
    (J : Ideal A) (hJ : J ≤ maximalIdeal A) [IsLocalRing (A ⧸ J)] :
    haveI := isLocalHom_quotientMk J hJ
    Function.Bijective (ResidueField.map (Ideal.Quotient.mk J)) := by
  haveI := isLocalHom_quotientMk J hJ
  refine ⟨(ResidueField.map (Ideal.Quotient.mk J)).injective, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := residue_surjective x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨residue A a, ResidueField.map_residue _ _⟩

/-- **Henselization commutes with quotients** (Stacks 05WQ). If `Rh` is a henselization of the
local ring `R` and `I ⊆ 𝔪_R` is an ideal, then `Rh ⧸ I Rh` is a henselization of `R ⧸ I`. -/
@[mmp "lem_tzn1_cb_henselization_quotient"]
public theorem isHenselization_quotient {R : Type*} [CommRing R] [IsLocalRing R]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R (ResidueField R) Rh] {I : Ideal R} (hI : I ≤ maximalIdeal R) :
    letI : IsLocalRing (R ⧸ I) :=
      haveI : Nontrivial (R ⧸ I) :=
        Ideal.Quotient.nontrivial_iff.mpr
          (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
      .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    letI : IsLocalRing (Rh ⧸ I.map (algebraMap R Rh)) :=
      haveI : Nontrivial (Rh ⧸ I.map (algebraMap R Rh)) :=
        Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal Rh).ne_top
          ((Ideal.map_mono hI).trans
            (IsHenselization.map_maximalIdeal (R := R) (L := ResidueField R)).le))
      .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    IsHenselization (R ⧸ I) (ResidueField (R ⧸ I)) (Rh ⧸ I.map (algebraMap R Rh)) := by
  have hJ : I.map (algebraMap R Rh) ≤ maximalIdeal Rh :=
    (Ideal.map_mono hI).trans
      (IsHenselization.map_maximalIdeal (R := R) (L := ResidueField R)).le
  haveI : Nontrivial (R ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI)
  haveI : IsLocalRing (R ⧸ I) :=
    .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  haveI : Nontrivial (Rh ⧸ I.map (algebraMap R Rh)) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal Rh).ne_top hJ)
  haveI : IsLocalRing (Rh ⧸ I.map (algebraMap R Rh)) :=
    .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  refine IsHenselization.mk ?_ ?_ ?_
  · haveI : HenselianLocalRing Rh :=
      IsHenselization.henselian (R := R) (L := ResidueField R) (Rh := Rh)
    exact Stacks.Henselian.henselianLocalRing_quotient
      (ne_top_of_le_ne_top (maximalIdeal.isMaximal Rh).ne_top hJ)
  · have h1 : StacksDraft.IndEtale R Rh :=
      IsHenselization.ind_etale (R := R) (L := ResidueField R) (Rh := Rh)
    have h2 := StacksDraft.indEtale_tensorProduct (R ⧸ I) h1
    let e : TensorProduct R (R ⧸ I) Rh ≃+* Rh ⧸ I.map (algebraMap R Rh) :=
      (Algebra.TensorProduct.comm R (R ⧸ I) Rh).toRingEquiv.trans
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Rh I).symm.toRingEquiv
    refine StacksDraft.indEtale_of_equiv (RingEquiv.refl _) e ?_ h2
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [RingEquiv.refl_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]
    have h3 : (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Rh I).symm
        ((1 : Rh) ⊗ₜ[R] Ideal.Quotient.mk I x) =
        Ideal.Quotient.mk (I.map (algebraMap R Rh)) (algebraMap R Rh x) := by
      rw [AlgEquiv.symm_apply_eq, Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
      exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (A := Rh) (B := R ⧸ I) x).symm
    simpa [e, Algebra.TensorProduct.algebraMap_apply] using h3
  · obtain ⟨e0, he0⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := ResidueField R)
      (Rh := Rh)
    haveI := isLocalHom_quotientMk I hI
    haveI := isLocalHom_quotientMk (I.map (algebraMap R Rh)) hJ
    let eR := RingEquiv.ofBijective _ (bijective_residueMap_quotientMk I hI)
    let eH := RingEquiv.ofBijective _
      (bijective_residueMap_quotientMk (I.map (algebraMap R Rh)) hJ)
    refine ⟨eR.symm.trans (e0.trans eH), fun a => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h4 : eR (residue R x) = residue (R ⧸ I) (Ideal.Quotient.mk I x) :=
      ResidueField.map_residue _ _
    have h5 : eR.symm (residue (R ⧸ I) (Ideal.Quotient.mk I x)) = residue R x := by
      rw [← h4]
      exact eR.symm_apply_apply _
    have h6 := he0 x
    simp only [Algebra.algebraMap_self_apply] at h6 ⊢
    rw [RingEquiv.trans_apply, RingEquiv.trans_apply, h5, h6,
      Ideal.Quotient.algebraMap_quotient_map_quotient]
    exact ResidueField.map_residue _ _

end MMP
