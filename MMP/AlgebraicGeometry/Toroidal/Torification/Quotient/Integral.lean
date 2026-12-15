module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.FiniteOverQuotientBlowup
public import MMP.AlgebraicGeometry.GoodQuotient.StableSubschemeImage

/-!
# Good quotients of normalized blow-ups of integral schemes are integral

Let `k` be a field, `M` a commutative monoid, `X` an integral `k`-scheme and `I` a nonzero ideal
sheaf on `X`. Let `Z` be the normalization of the blow-up of `X` along `I`, and suppose the
diagonalizable group `T = Spec k[M]` acts on `Z`. If `π : Z → Y` is a good quotient by `T`,
then `Y` is integral.

The blow-up of an integral scheme along a nonzero ideal sheaf is integral, hence so is its
normalization `Z`. A good quotient is surjective, so `Y = π(Z)` is irreducible; and for an affine
open `V ⊆ Y` the ring `𝒪(V)` injects into the domain `𝒪(π⁻¹ V)`, so `Y` is reduced.

## Main results

* `IsGoodQuotient.isIntegral_of_normalizedBlowUp`: the target of a good quotient of the normalized
  blow-up of an integral scheme along a nonzero ideal sheaf is integral.

## Implementation notes

* The hypotheses are that `X` is integral, that `I ≠ ⊥`, that the irreducible components of every
  quasi-compact open of the blow-up are finite in number (so that its normalization is defined),
  an action of `T` on `Z`, and a good quotient `π`. No equivariance of `Z → X` and no hypothesis
  on the characteristic of `k` is assumed.
* The hypothesis `I ≠ ⊥` cannot be dropped: for `I = ⊥` the blow-up, hence `Z` and `Y`, are
  empty, and an integral scheme is nonempty.

## References

* D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*,
  §4.2.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- Let `X` be an integral `k`-scheme, `I` a nonzero ideal sheaf on `X`, and `Z` the normalized
blow-up of `X` along `I`, with an action of `T = Spec k[M]` on `Z`. If `π : Z → Y` is a good
quotient by `T`, then `Y` is integral. -/
@[mmp "lem_tzn1_qt_torific_quotient_integral"]
public theorem IsGoodQuotient.isIntegral_of_normalizedBlowUp {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] {X : Over (Spec (.of k))} [IsIntegral X.left]
    (I : X.left.IdealSheafData) (hI0 : I ≠ ⊥)
    (hX : ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite)
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (normalizedBlowUp I hX ≫ X.hom))]
    {Ytor : Scheme.{u}}
    {πtor : Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX ⟶ Ytor}
    (hπtor : IsGoodQuotient (X := Over.mk (normalizedBlowUp I hX ≫ X.hom)) M πtor) :
    IsIntegral Ytor := by
  haveI : IsAffineHom πtor := hπtor.1
  haveI hB : IsIntegral (blowUp I) := isIntegral_blowUp I hI0
  haveI hZ : IsIntegral (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp I) hX) := Scheme.isIntegral_normalizationScheme _ hX
  have hsurj : Function.Surjective πtor := by
    have h := IsGoodQuotient.image_support_eq_support_map hπtor ⊥
      (by rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.comap_bot])
    intro y
    have hy : y ∈ ((⊥ : (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp I) hX).IdealSheafData).map πtor).support := by
      have hb : (⊥ : (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
          (blowUp I) hX).IdealSheafData).map πtor = ⊥ := by
        apply Scheme.IdealSheafData.ext
        funext V
        rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
        obtain ⟨hinj, -⟩ := hπtor.2.2 V.1 V.2
        simp only [Scheme.IdealSheafData.ideal_bot]
        exact Ideal.comap_bot_of_injective _ hinj
      rw [hb, Scheme.IdealSheafData.support_bot]
      trivial
    have : y ∈ πtor '' ((⊥ : (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp I) hX).IdealSheafData).support : Set _) := by
      rw [h]; exact hy
    obtain ⟨x, -, hx⟩ := this
    exact ⟨x, hx⟩
  haveI : Nonempty (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp I) hX) := hZ.nonempty
  haveI : IsReduced (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp I) hX) := (fun (Z : Scheme.{u}) [IsIntegral Z] => (inferInstance : IsReduced Z)) _
  haveI : Nonempty Ytor := ⟨πtor hZ.nonempty.some⟩
  haveI : IrreducibleSpace Ytor := Function.Surjective.irreducibleSpace πtor.continuous hsurj
  haveI : IsReduced Ytor := by
    have hcov : TopologicalSpace.IsOpenCover
        (fun V : {V : Ytor.Opens // IsAffineOpen V} => V.1) := by
      refine TopologicalSpace.IsOpenCover.mk ?_
      refine top_unique fun y _ => ?_
      obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
      exact (TopologicalSpace.Opens.mem_iSup).2 ⟨⟨V, hV⟩, hyV⟩
    let 𝒰 := Ytor.openCoverOfIsOpenCover (fun V : {V : Ytor.Opens // IsAffineOpen V} => V.1) hcov
    haveI : ∀ V, IsReduced (𝒰.X V) := by
      intro V
      haveI : IsAffine (V.1 : Scheme) := V.2
      haveI : IsReduced ((Stacks.AlgebraicGeometry.Normalization.normalizationScheme
          (blowUp I) hX).presheaf.obj (Opposite.op (πtor ⁻¹ᵁ V.1))) :=
        IsReduced.component_reduced _
      let f : Γ((V.1 : Scheme), ⊤) →+*
          Γ((Stacks.AlgebraicGeometry.Normalization.normalizationScheme (blowUp I) hX),
            πtor ⁻¹ᵁ V.1) :=
        (V.1.topIso.hom ≫ πtor.app V.1).hom
      have hf : Function.Injective f := by
        refine (hπtor.2.2 V.1 V.2).1.comp ?_
        exact (ConcreteCategory.bijective_of_isIso V.1.topIso.hom).1
      haveI : IsReduced Γ((V.1 : Scheme), ⊤) := isReduced_of_injective f hf
      exact isReduced_of_isAffine_isReduced (V.1 : Scheme)
    exact IsReduced.of_openCover Ytor 𝒰
  exact isIntegral_of_irreducibleSpace_of_isReduced Ytor

end MMP
