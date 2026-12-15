module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.Quotient.DescendedIdeal
public import MMP.AlgebraicGeometry.DiagonalizableAction.PointStabilizer
public import MMP.AlgebraicGeometry.Toroidal.Torification.TorificIdeal
public import MMP.AlgebraicGeometry.GoodQuotient.StableSubschemeImage
public import MMP.AlgebraicGeometry.Toroidal.Torification.IdealTrivialFreeLocus

/-!
# The descended torific centre is nonzero

Let a split torus `T = Spec k[M]` over an algebraically closed field `k` of characteristic zero
act on an integral `k`-scheme `Z` locally of finite type, with a good quotient `π : Z → Y`
(`IsGoodQuotient`). Assume every `k`-point of `Z` has finite stabilizer and some `k`-point `z₀`
has trivial stabilizer (`pointStabilizer`). Let `l` be a finite family of characters, let
`𝓘 ⊆ 𝒪_Z` be an ideal sheaf with `𝓘(π⁻¹ V) = ∏_j (R_{l_j} · R)` for every affine open `V ⊆ Y`,
`R = Γ(Z, π⁻¹ V)`, and let `J ⊆ 𝒪_Y` be an ideal sheaf with `𝓘 = π⁻¹ J · 𝒪_Z`, as produced by
`IsGoodQuotient.exists_idealSheafData_comap_eq`. Then `Y` is integral, `J ≠ 0`, `𝓘 ≠ 0`, and the
open complement `Y ∖ V(J)` of the support of `J` is dense in `Y`.

Indeed `π` is surjective, so `Y` is irreducible, and `𝒪_Y(V) ≅ R_0` is a subring of the domain
`R`, so `Y` is reduced. The point `z₀` lies outside `V(𝓘) = π⁻¹ V(J)`, so `V(J) ≠ Y`, and a
nonempty open subset of the irreducible space `Y` is dense.

## Main results

* `IsGoodQuotient.isIntegral_and_dense_compl_support`: `Y` is integral, `J ≠ ⊥`, `𝓘 ≠ ⊥`,
  and `(J.support)ᶜ` is dense.

## Implementation notes

* As in `pointStabilizer`, closed points are `k`-points `Spec k ⟶ Z`; over the algebraically
  closed field `k` these are the closed points of a scheme locally of finite type.
* The ideal sheaf `J` is a hypothesis subject only to `J.comap π = 𝓘`; its sections over
  affine opens are not needed. The conditions `∑_j l_j = 0` and noetherianity of `Y`, which
  [AT] use to construct `J`, are not assumed.
* `J.support` is a closed subset (`TopologicalSpace.Closeds`), so its complement is open
  automatically; only density is stated.
* Where [AT] work over `ℂ` with `Z` of finite type, `Z` here is `LocallyOfFiniteType` over an
  algebraically closed field of characteristic zero, as in
  `IsGoodQuotient.notMem_support_torificIdeal`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
  [AT], §4.2.1
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

attribute [local instance] Hom.group

universe u

namespace MMP

/-- A good quotient is surjective. -/
private theorem surjective_of_isGoodQuotient {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π) : Function.Surjective π := by
  have h := IsGoodQuotient.image_support_eq_support_map hπ ⊥
    (by rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.comap_bot])
  intro y
  have hy : y ∈ ((⊥ : X.left.IdealSheafData).map π).support := by
    haveI : IsAffineHom π := hπ.1
    have hb : (⊥ : X.left.IdealSheafData).map π = ⊥ := by
      apply Scheme.IdealSheafData.ext
      funext V
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom]
      obtain ⟨hinj, -⟩ := hπ.2.2 V.1 V.2
      simp only [Scheme.IdealSheafData.ideal_bot]
      exact Ideal.comap_bot_of_injective _ hinj
    rw [hb, Scheme.IdealSheafData.support_bot]
    trivial
  have : y ∈ π '' ((⊥ : X.left.IdealSheafData).support : Set X.left) := by
    rw [h]; exact hy
  obtain ⟨x, -, hx⟩ := this
  exact ⟨x, hx⟩

/-- Let `T = Spec k[M]` act on an integral `k`-scheme `X` locally of finite type, `k`
algebraically closed of characteristic zero, with a good quotient `π : X → Y`, every `k`-point
having finite stabilizer and some `k`-point `z₀` having trivial stabilizer. Let `I` be an ideal
sheaf on `X` with `I(π⁻¹ V) = ∏ j, R_{l j} · R` for every affine open `V ⊆ Y`, and `J` an ideal
sheaf on `Y` with `J.comap π = I`. Then `Y` is integral, `J ≠ ⊥`, `I ≠ ⊥`, and the complement
of the support of `J` is dense in `Y`. -/
@[mmp "lem_tzn1_qt_torific_quotient_nonzero"]
public theorem IsGoodQuotient.isIntegral_and_dense_compl_support {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π)
    (hfin : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ X,
      (pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X y :
        Set (𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver
          (Spec (.of k)))).Finite)
    (z₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (hz₀ : pointStabilizer ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X z₀ = ⊥)
    {ι : Type*} [Fintype ι] (l : ι → M) (I : X.left.IdealSheafData)
    (hI : ∀ V : Y.affineOpens,
      I.ideal ⟨π ⁻¹ᵁ V.1, @IsAffineHom.isAffine_preimage _ _ π hπ.1 V.1 V.2⟩ =
        ∏ j, Ideal.span (homogeneousSections (l j) X (π ⁻¹ᵁ V.1) : Set Γ(X.left, π ⁻¹ᵁ V.1)))
    (J : Y.IdealSheafData) (hJ : J.comap π = I) :
    IsIntegral Y ∧ J ≠ ⊥ ∧ I ≠ ⊥ ∧ Dense ((J.support : Set Y)ᶜ) := by
  classical
  haveI : IsAffineHom π := hπ.1
  have hsurj : Function.Surjective π := surjective_of_isGoodQuotient hπ
  have hz : z₀.left (IsLocalRing.closedPoint k) ∉ (torificIdeal X π l).support :=
    IsGoodQuotient.notMem_support_torificIdeal hπ hfin l z₀ hz₀
  obtain ⟨V, hV, hxV⟩ : ∃ V : Y.Opens, IsAffineOpen V ∧
      π (z₀.left (IsLocalRing.closedPoint k)) ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (π (z₀.left (IsLocalRing.closedPoint k)))) isOpen_univ
    exact ⟨V, hV, hxV⟩
  have hU : IsAffineOpen (π ⁻¹ᵁ V) := hV.preimage π
  have hxU : z₀.left (IsLocalRing.closedPoint k) ∈ π ⁻¹ᵁ V := hxV
  have hle : (torificIdeal X π l).ideal ⟨π ⁻¹ᵁ V, hU⟩ ≤ I.ideal ⟨π ⁻¹ᵁ V, hU⟩ := by
    have h : (torificIdeal X π l).ideal ≤ _ := Scheme.IdealSheafData.ideal_ofIdeals_le _
    refine (h ⟨π ⁻¹ᵁ V, hU⟩).trans ?_
    dsimp only
    rw [iInf_pos ⟨⟨V, hV⟩, rfl⟩]
    exact (hI ⟨V, hV⟩).ge
  have hpI : z₀.left (IsLocalRing.closedPoint k) ∉ I.support := by
    intro h
    apply hz
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨π ⁻¹ᵁ V, hU⟩) hxU] at h ⊢
    exact Scheme.zeroLocus_mono X.left (SetLike.coe_subset_coe.2 hle) h
  have hJp : π (z₀.left (IsLocalRing.closedPoint k)) ∉ J.support := by
    intro h
    apply hpI
    rw [← hJ, Scheme.IdealSheafData.support_comap]
    exact h
  haveI : Nonempty Y := ⟨π (z₀.left (IsLocalRing.closedPoint k))⟩
  haveI : IrreducibleSpace Y := Function.Surjective.irreducibleSpace π.continuous hsurj
  haveI : IsReduced Y := by
    have hcov : TopologicalSpace.IsOpenCover
        (fun V : {V : Y.Opens // IsAffineOpen V} => V.1) := by
      refine TopologicalSpace.IsOpenCover.mk ?_
      refine top_unique fun y _ => ?_
      obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) trivial
      exact (TopologicalSpace.Opens.mem_iSup).2 ⟨⟨V, hV⟩, hyV⟩
    let 𝒰 := Y.openCoverOfIsOpenCover (fun V : {V : Y.Opens // IsAffineOpen V} => V.1) hcov
    haveI : ∀ V, IsReduced (𝒰.X V) := by
      intro V
      haveI : IsAffine (V.1 : Scheme) := V.2
      haveI : IsReduced (X.left.presheaf.obj (Opposite.op (π ⁻¹ᵁ V.1))) :=
        IsReduced.component_reduced _
      let f : Γ((V.1 : Scheme), ⊤) →+* Γ(X.left, π ⁻¹ᵁ V.1) :=
        (V.1.topIso.hom ≫ π.app V.1).hom
      have hf : Function.Injective f := by
        refine (hπ.2.2 V.1 V.2).1.comp ?_
        exact (ConcreteCategory.bijective_of_isIso V.1.topIso.hom).1
      haveI : IsReduced Γ((V.1 : Scheme), ⊤) := isReduced_of_injective f hf
      exact isReduced_of_isAffine_isReduced (V.1 : Scheme)
    exact IsReduced.of_openCover Y 𝒰
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced Y, ?_, ?_, ?_⟩
  · rintro rfl
    exact hJp (by rw [Scheme.IdealSheafData.support_bot]; trivial)
  · rintro rfl
    exact hpI (by rw [Scheme.IdealSheafData.support_bot]; trivial)
  · refine IsOpen.dense ?_ ⟨_, hJp⟩
    exact J.support.isClosed.isOpen_compl

end MMP

end
