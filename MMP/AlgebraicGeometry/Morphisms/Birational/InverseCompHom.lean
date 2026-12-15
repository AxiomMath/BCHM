module

public import MMP.AlgebraicGeometry.Resolution.CommonNormalModel
public import MMP.AlgebraicGeometry.Variety.QuasiProjective

/-!
# Inverses of birational morphisms through a representative

Let `p : W ⟶ X` be a birational morphism and `q : W ⟶ Y` a morphism, and let `φ : X ⇢ Y` be a
partial map such that `q = φ ∘ p` on `p⁻¹(dom φ)`. Then `p` has an inverse rational map
`h : X ⤏ W` with `q ∘ h = φ` as rational maps. Indeed `p` is an open immersion on a dense open
`V ⊆ W`, onto a dense open of `X` since `p` is dominant; the inverse of `p|_V` is the required
`h`, and `q ∘ h` agrees with `φ` on the dense open `p(V) ∩ dom φ`.

The relation `q = φ ∘ p` on `p⁻¹(dom φ)` is stable under precomposing `p` and `q` with any
morphism `m : W' ⟶ W`, so it passes to every model dominating `W`.

We also record that a quasi-projective variety over a field carries an ample invertible sheaf,
which is how relative and absolute projectivity are compared over such a variety.

## Main results

* `MMP.Mori.IsBirationalMorphism.exists_isInverse_compHom`: a birational morphism `p` with
  `q = φ ∘ p` on `p⁻¹(dom φ)` has an inverse `h` with `q ∘ h = φ`.
* `MMP.Mori.preimage_ι_comp_eq_morphismRestrict_comp_precomp`: the relation `q = φ ∘ p` on
  `p⁻¹(dom φ)` is stable under precomposition.
* `MMP.Mori.IsQuasiProjectiveVariety.hasAmpleInvertibleSheaf`: a quasi-projective variety carries
  an ample invertible sheaf.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori

/-- A birational morphism is an open immersion on a dense open. -/
private theorem IsBirationalMorphism.exists_dense_isOpenImmersion {X Y : Scheme.{u}}
    {f : X ⟶ Y} (hf : IsBirationalMorphism f) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsOpenImmersion (U.ι ≫ f) := by
  obtain ⟨e, he⟩ := hf
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  simp only [Scheme.PartialMap.restrict_hom] at h
  have : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  refine ⟨W, hW, ?_⟩
  have : W.ι ≫ f = X.homOfLE hWf ≫ f.toPartialMap.hom := by
    change W.ι ≫ f = (X.homOfLE (le_top : W ≤ ⊤) ≫ X.topIso.hom) ≫ f
    simp only [Scheme.topIso_hom, Scheme.homOfLE_ι]
  rw [this, ← h]
  infer_instance

/-- The partial isomorphism `U ≅ f(U)` given by a dominant morphism `f` which is an open
immersion on a dense open `U`. -/
private noncomputable def partialIsoOfIsOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsDominant f] (U : X.Opens) (hU : Dense (U : Set X)) [IsOpenImmersion (U.ι ≫ f)] :
    X.PartialIso Y where
  source := U
  dense_source := hU
  target := (U.ι ≫ f).opensRange
  dense_target := by
    rw [Scheme.Hom.coe_opensRange, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.Opens.range_ι]
    exact f.denseRange.dense_image f.continuous hU
  iso := (U.ι ≫ f).isoOpensRange

/-- The partial isomorphism `partialIsoOfIsOpenImmersion f U hU` represents `f`. -/
private theorem toRationalMap_partialIsoOfIsOpenImmersion {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsDominant f] (U : X.Opens) (hU : Dense (U : Set X)) [IsOpenImmersion (U.ι ≫ f)] :
    (partialIsoOfIsOpenImmersion f U hU).toRationalMap = f.toRationalMap := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨U, hU, le_rfl, le_top, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, partialIsoOfIsOpenImmersion, Scheme.Hom.isoOpensRange_hom_ι]
  refine (Scheme.homOfLE_ι_assoc _ _ _).trans ?_
  rw [Scheme.topIso_hom]
  exact (Scheme.homOfLE_ι_assoc _ _ _).symm

/-- If `p : W ⟶ X` is a birational morphism and `q = φ ∘ p` on `p⁻¹(dom φ)` for a partial map
`φ : X ⇢ Y`, then `p` has an inverse rational map `h` with `q ∘ h = φ`. The inverse is that of
`p` restricted to a dense open on which it is an open immersion. -/
theorem IsBirationalMorphism.exists_isInverse_compHom {W X Y : Scheme.{u}} {p : W ⟶ X}
    (hp : IsBirationalMorphism p) {q : W ⟶ Y} {φ : X.PartialMap Y}
    (H : (p ⁻¹ᵁ φ.domain).ι ≫ q = (p ∣_ φ.domain) ≫ φ.hom) :
    ∃ h : RationalMap X W, RationalMap.IsInverse p.toRationalMap h ∧
      h.compHom q = φ.toRationalMap := by
  have := hp.isDominant
  obtain ⟨V, hV, _⟩ := hp.exists_dense_isOpenImmersion
  let e := partialIsoOfIsOpenImmersion p V hV
  refine ⟨e.symm.toRationalMap, ⟨e, toRationalMap_partialIsoOfIsOpenImmersion p V hV, rfl⟩, ?_⟩
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  set W' : X.Opens := e.target ⊓ φ.domain
  refine ⟨W', e.dense_target.inter_of_isOpen_left φ.dense_domain e.target.isOpen,
    inf_le_left, inf_le_right, ?_⟩
  -- the inverse of `p` on `W'`, and its factorisation through `p⁻¹(dom φ)`
  let A : W'.toScheme ⟶ W := X.homOfLE (inf_le_left : W' ≤ e.target) ≫ e.iso.inv ≫ V.ι
  have hA : A ≫ p = W'.ι := by
    simp only [A, Category.assoc, e, partialIsoOfIsOpenImmersion,
      Scheme.Hom.isoOpensRange_inv_comp]
    exact Scheme.homOfLE_ι X _
  let B : W'.toScheme ⟶ p ⁻¹ᵁ φ.domain := IsOpenImmersion.lift (p ⁻¹ᵁ φ.domain).ι A (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change p (A x) ∈ φ.domain
    rw [← Scheme.Hom.comp_apply, hA]
    exact x.2.2)
  have hB : B ≫ (p ⁻¹ᵁ φ.domain).ι = A := IsOpenImmersion.lift_fac _ _ _
  have hBp : B ≫ (p ∣_ φ.domain) = X.homOfLE (inf_le_right : W' ≤ φ.domain) := by
    rw [← cancel_mono φ.domain.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hB, hA,
      Scheme.homOfLE_ι]
  change X.homOfLE (inf_le_left : W' ≤ e.target) ≫ (e.iso.inv ≫ V.ι) ≫ q =
    X.homOfLE (inf_le_right : W' ≤ φ.domain) ≫ φ.hom
  rw [← hBp, Category.assoc, ← H, reassoc_of% hB]
  simp only [A, Category.assoc]

/-- The relation `q = φ ∘ p` on the preimage of the domain of a partial map `φ` is stable under
precomposing `p` and `q` with a morphism `m`. -/
theorem preimage_ι_comp_eq_morphismRestrict_comp_precomp {W Z X Y : Scheme.{u}} (m : W ⟶ Z)
    {p : Z ⟶ X} {q : Z ⟶ Y} {φ : X.PartialMap Y}
    (H : (p ⁻¹ᵁ φ.domain).ι ≫ q = (p ∣_ φ.domain) ≫ φ.hom) :
    ((m ≫ p) ⁻¹ᵁ φ.domain).ι ≫ m ≫ q = ((m ≫ p) ∣_ φ.domain) ≫ φ.hom := by
  have h : (m ⁻¹ᵁ p ⁻¹ᵁ φ.domain).ι ≫ m ≫ q =
      (m ∣_ p ⁻¹ᵁ φ.domain) ≫ (p ⁻¹ᵁ φ.domain).ι ≫ q :=
    (morphismRestrict_ι_assoc m _ q).symm
  exact h.trans ((congrArg (_ ≫ ·) H).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ φ.hom) (morphismRestrict_comp m p φ.domain).symm)))

/-- A quasi-projective variety over a field carries an ample invertible sheaf. -/
theorem IsQuasiProjectiveVariety.hasAmpleInvertibleSheaf {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsQuasiProjectiveVariety k sX) :
    HasAmpleInvertibleSheaf X :=
  (hasAmpleInvertibleSheaf_iff X).2
    (Stacks.QuasiProjectiveFieldDescent.hasAmpleModule_of_isQuasiProjective_of_isAffine sX
      ((isQuasiProjectiveVariety_iff k sX).1 hX).2)

end MMP.Mori
