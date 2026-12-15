module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.CrepantBoundary
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.VerticalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Adjunction
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DominatesTotalSpace
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.RootFieldIsField
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.Finite
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibrationFunctionField
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.KltTrivialBaseChange
import all MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Adjunction

/-!
# The horizontal part of the boundary of a semistable root model

Let `f : (X, B) → Y` be a klt-trivial fibration of normal projective varieties over a field `k`
of characteristic zero, with a rational form `Ω` such that `K_X = div_X(Ω)`, a positive integer
`b`, a rational function `φ` on `X` and a `ℚ`-divisor `D` on `Y` such that
`K_X + B + (1/b) div_X(φ) = f^*D`, and let `π : X̃ → X` be the root cover of `f`, the normalization
of `X` in `k(X)[t]/(t^b - φ)`. Let `V` be a semistable root model of `f`, with morphisms
`h : V → T` to a smooth projective variety `T` and `ρ : V → X̃`, and with boundary
`B_V = (π ∘ ρ)^*(K_X + B) - div_V((π ∘ ρ)^* Ω)`. Then the coefficient in `B_V` of every prime
divisor `Q` of `V` horizontal over `T` is an integer `≤ 0`.

Integrality holds because, by adjunction on `V`, `B_V` differs from `-div_V(ψ_V) - K_V`, where
`ψ_V` is the root function of `V`, with `ψ_V^b = (π ∘ ρ)^* φ`, and `K_V = div_V((π ∘ ρ)^* Ω)`, by
a pull-back from `T`, which has no horizontal components. The bound holds because the log
discrepancy `1 - coeff_Q(B_V)` of the valuation `ord_Q` of `k(V)` along `Q` is a positive multiple
of the log discrepancy of a divisorial valuation of `k(X)` whose centre dominates `Y`, which is
positive since `f` is klt-trivial.

## Main results

* `Flips.IsSemistableRootModel.exists_int_coeff_crepantBoundary_eq_of_isHorizontal`: the
  coefficient of a horizontal prime divisor in the boundary of a semistable root model is a
  non-positive integer.

## Implementation notes

[Ambro2004] works over `ℂ`; here `k` is any field of characteristic zero, and the inclusion
`μ_b ⊆ ℂ ⊆ ℂ(X)` is replaced by the hypothesis that `t^b - 1` splits over `k(X)`. In
`Flips.IsKltTrivialFibration` the boundary `B` is a `ℚ`-divisor, while
`Flips.IsSemistableRootModel` takes the `ℝ`-divisor `Mori.QDivisor.toRDivisor B`. The boundary
`B_V` is `Flips.crepantBoundary` of the composite `π ∘ ρ`, which takes as arguments that `K_X + B`
is `ℚ`-Cartier, that `π ∘ ρ` is dominant, that `V` is of finite type over `k`, and that `V` is
integral, locally Noetherian, normal and quasi-compact; all of these hold for every semistable root
model. A prime divisor `Q` is horizontal over `T` when `h(Q)` is dense in `T`
(`Mori.PrimeDivisor.IsHorizontal`).

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

section Geometry

open TensorProduct

/-- If the tensor product of the residue fields at the two projections of a point `p` of a fibre
product is Artinian, then it maps onto the residue field of `p`. -/
private theorem hb_surjective_ofPointTensor_of_artinian {X Y S : Scheme.{u}}
    {f : X ⟶ S} {g : Y ⟶ S} (p : ↥(pullback f g))
    (hArt : IsArtinianRing (Scheme.Pullback.Triplet.ofPoint p).tensor) :
    Function.Surjective (Scheme.Pullback.ofPointTensor p) := by
  set T := Scheme.Pullback.Triplet.ofPoint p with hT
  have := isPreimmersion_specTensorTo T
  set lam : T.tensor ⟶ (pullback f g).residueField p := Scheme.Pullback.ofPointTensor p with hlam
  have hlam_comp : Spec.map lam ≫ T.SpecTensorTo = (pullback f g).fromSpecResidueField p :=
    Scheme.Pullback.ofPointTensor_SpecTensorTo p
  set I : Ideal T.tensor := RingHom.ker lam.hom with hI
  have : I.IsPrime := RingHom.ker_isPrime _
  have : I.IsMaximal := IsArtinianRing.isMaximal_of_isPrime I
  letI : Field (T.tensor ⧸ I) := Ideal.Quotient.field I
  let lamBar : T.tensor ⧸ I →+* (pullback f g).residueField p :=
    Ideal.Quotient.lift I lam.hom (fun a ha => ha)
  let mk : T.tensor ⟶ CommRingCat.of (T.tensor ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have hmk : Function.Surjective mk := Ideal.Quotient.mk_surjective
  have : IsClosedImmersion (Spec.map mk) := IsClosedImmersion.spec_of_surjective mk hmk
  let eps : Spec (CommRingCat.of (T.tensor ⧸ I)) ⟶ pullback f g := Spec.map mk ≫ T.SpecTensorTo
  have hcomp : mk ≫ CommRingCat.ofHom lamBar = lam := by
    ext x; rfl
  have hcomp' : Spec.map (CommRingCat.ofHom lamBar) ≫ eps =
      (pullback f g).fromSpecResidueField p := by
    rw [← hlam_comp, ← hcomp, Spec.map_comp, Category.assoc]
  have hclosed : eps (IsLocalRing.closedPoint (T.tensor ⧸ I)) = p := by
    have h2 : ∀ y : ↥(Spec ((pullback f g).residueField p)),
        Spec.map (CommRingCat.ofHom lamBar) y = IsLocalRing.closedPoint (T.tensor ⧸ I) :=
      fun y => Subsingleton.elim _ _
    obtain ⟨y⟩ : Nonempty ↥(Spec ((pullback f g).residueField p)) := inferInstance
    have h1 : eps (Spec.map (CommRingCat.ofHom lamBar) y) = p := by
      rw [← Scheme.Hom.comp_apply, hcomp']
      exact Scheme.fromSpecResidueField_apply _ _
    rwa [h2 y] at h1
  have := surjective_of_comp_spec_eq p eps hclosed (CommRingCat.ofHom lamBar) hcomp'
  intro y
  obtain ⟨z, hz⟩ := this y
  obtain ⟨x, rfl⟩ := hmk z
  exact ⟨x, hz⟩

/-- Let `u : V ⟶ A ×_S B` be a morphism of integral schemes, with dominant components, such that
`B` is generically finite over `S` and `u` is surjective on residue fields at the generic point.
Then every rational function on `V` is a finite sum of products of a pull-back from `A` and a
pull-back from `B`. -/
private theorem hb_mem_closure_of_surjective_residueFieldMap {V A B S : Scheme.{u}}
    [IsIntegral V] [IsIntegral A] [IsIntegral B] [IsIntegral S]
    (f : A ⟶ S) (g : B ⟶ S) [IsDominant f] [IsDominant g]
    (hg : letI := functionFieldMapAlgebra g; Module.Finite S.functionField B.functionField)
    (u : V ⟶ pullback f g) [IsDominant (u ≫ pullback.fst f g)]
    [IsDominant (u ≫ pullback.snd f g)]
    (hu : Function.Surjective (u.residueFieldMap (genericPoint V))) (e : V.functionField) :
    e ∈ Subring.closure (Set.range (functionFieldMap (u ≫ pullback.fst f g)) ∪
      Set.range (functionFieldMap (u ≫ pullback.snd f g))) := by
  classical
  set p : ↥(pullback f g) := u (genericPoint V) with hp
  have hfst : pullback.fst f g p = genericPoint A :=
    apply_genericPoint_eq_genericPoint (u ≫ pullback.fst f g)
  have hsnd : pullback.snd f g p = genericPoint B :=
    apply_genericPoint_eq_genericPoint (u ≫ pullback.snd f g)
  letI := functionFieldMapAlgebra f
  letI := functionFieldMapAlgebra g
  have := hg
  have hx : (Scheme.Pullback.Triplet.ofPoint p).x = genericPoint A := hfst
  have hy : (Scheme.Pullback.Triplet.ofPoint p).y = genericPoint B := hsnd
  have hs : (Scheme.Pullback.Triplet.ofPoint p).s = genericPoint S := by
    show f (pullback.fst f g p) = _
    rw [hfst]; exact apply_genericPoint_eq_genericPoint f
  obtain ⟨θ, hθl, hθr⟩ : ∃ θ : A.functionField ⊗[S.functionField] B.functionField ≃+*
      (Scheme.Pullback.Triplet.ofPoint p).tensor,
      (∀ a : A.functionField, θ (a ⊗ₜ 1) =
        (Scheme.Pullback.Triplet.ofPoint p).tensorInl
          ((genIso A (Scheme.Pullback.Triplet.ofPoint p).x hx).hom a)) ∧
      (∀ c : B.functionField, θ (1 ⊗ₜ c) =
        (Scheme.Pullback.Triplet.ofPoint p).tensorInr
          ((genIso B (Scheme.Pullback.Triplet.ofPoint p).y hy).hom c)) :=
    exists_tensor_equiv_pushout (F := S.functionField) (E := A.functionField)
      (E' := B.functionField)
      ((Scheme.residueFieldCongr (Scheme.Pullback.Triplet.ofPoint p).hx).inv ≫
        f.residueFieldMap (Scheme.Pullback.Triplet.ofPoint p).x)
      ((Scheme.residueFieldCongr (Scheme.Pullback.Triplet.ofPoint p).hy).inv ≫
        g.residueFieldMap (Scheme.Pullback.Triplet.ofPoint p).y)
      (genIso S (Scheme.Pullback.Triplet.ofPoint p).s hs)
      (genIso A (Scheme.Pullback.Triplet.ofPoint p).x hx)
      (genIso B (Scheme.Pullback.Triplet.ofPoint p).y hy)
      (genIso_square f _ hx _ hs (Scheme.Pullback.Triplet.ofPoint p).hx)
      (genIso_square g _ hy _ hs (Scheme.Pullback.Triplet.ofPoint p).hy)
  have : IsArtinianRing (A.functionField ⊗[S.functionField] B.functionField) :=
    IsArtinianRing.of_finite A.functionField _
  have : IsArtinianRing (Scheme.Pullback.Triplet.ofPoint p).tensor := θ.isArtinianRing
  have hsurj := hb_surjective_ofPointTensor_of_artinian p inferInstance
  let eK : V.functionField ≃+* V.residueField (genericPoint V) :=
    (genIso V (genericPoint V) rfl).commRingCatIsoToRingEquiv
  let Θ : (A.functionField ⊗[S.functionField] B.functionField) →+* V.functionField :=
    (eK.symm.toRingHom).comp (((u.residueFieldMap (genericPoint V)).hom).comp
      (((Scheme.Pullback.ofPointTensor p).hom).comp θ.toRingHom))
  have hΘ : ∀ t, eK (Θ t) = u.residueFieldMap (genericPoint V)
      (Scheme.Pullback.ofPointTensor p (θ t)) := fun t => by
    simp only [Θ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.apply_symm_apply]
  have hΘa : ∀ a : A.functionField, Θ (a ⊗ₜ 1) = functionFieldMap (u ≫ pullback.fst f g) a := by
    intro a
    apply eK.injective
    rw [hΘ, hθl a, ofPointTensor_inl]
    exact (genIso_comp_apply u (pullback.fst f g) hfst a).symm
  have hΘb : ∀ c : B.functionField, Θ (1 ⊗ₜ c) = functionFieldMap (u ≫ pullback.snd f g) c := by
    intro c
    apply eK.injective
    rw [hΘ, hθr c, ofPointTensor_inr]
    exact (genIso_comp_apply u (pullback.snd f g) hsnd c).symm
  obtain ⟨y, hy'⟩ := hu (eK e)
  obtain ⟨r, hr⟩ := hsurj y
  have he : Θ (θ.symm r) = e := by
    apply eK.injective
    rw [hΘ, RingEquiv.apply_symm_apply, hr, hy']
  rw [← he]
  generalize θ.symm r = t
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | tmul a c =>
    have : a ⊗ₜ[S.functionField] c = (a ⊗ₜ 1) * (1 ⊗ₜ c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this, map_mul, hΘa, hΘb]
    exact Subring.mul_mem _ (Subring.subset_closure (Or.inl ⟨a, rfl⟩))
      (Subring.subset_closure (Or.inr ⟨c, rfl⟩))
  | add x y hx hy => rw [map_add]; exact Subring.add_mem _ hx hy

/-- The pull-back of rational functions only depends on the morphism. -/
private theorem hb_functionFieldMap_congr {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    {p q : A ⟶ B} [IsDominant p] [IsDominant q] (h : p = q) :
    functionFieldMap p = functionFieldMap q := by
  subst h; rfl

/-- If `p ≫ q` is dominant, then `q` is dominant. -/
private theorem hb_isDominant_of_comp_right {A B C : Scheme.{u}} (p : A ⟶ B) (q : B ⟶ C)
    [IsDominant (p ≫ q)] : IsDominant q := by
  refine ⟨?_⟩
  have h : DenseRange (⇑(p ≫ q)) := IsDominant.denseRange
  have h2 : DenseRange (q ∘ p) := h
  exact DenseRange.of_comp h2

/-- A variant of `hb_mem_closure_of_surjective_residueFieldMap` for a morphism given by its two
components. -/
private theorem hb_mem_closure_of_lift {V A B S : Scheme.{u}}
    [IsIntegral V] [IsIntegral A] [IsIntegral B] [IsIntegral S]
    (f : A ⟶ S) (g : B ⟶ S) [IsDominant f] [IsDominant g]
    (hg : letI := functionFieldMapAlgebra g; Module.Finite S.functionField B.functionField)
    (ρ : V ⟶ A) (h : V ⟶ B) [IsDominant ρ] [IsDominant h] (hρh : ρ ≫ f = h ≫ g)
    (hu : Function.Surjective ((pullback.lift ρ h hρh).residueFieldMap (genericPoint V)))
    (e : V.functionField) :
    e ∈ Subring.closure (Set.range (functionFieldMap ρ) ∪ Set.range (functionFieldMap h)) := by
  have : IsDominant (pullback.lift ρ h hρh ≫ pullback.fst f g) := by
    rw [pullback.lift_fst]; infer_instance
  have : IsDominant (pullback.lift ρ h hρh ≫ pullback.snd f g) := by
    rw [pullback.lift_snd]; infer_instance
  have := hb_mem_closure_of_surjective_residueFieldMap f g hg (pullback.lift ρ h hρh) hu e
  rwa [hb_functionFieldMap_congr (pullback.lift_fst ρ h hρh),
    hb_functionFieldMap_congr (pullback.lift_snd ρ h hρh)] at this

/-- A birational morphism from an integral scheme restricts to an open immersion on a nonempty
open subset. -/
private theorem hb_exists_open_isOpenImmersion_of_isBirationalMorphism {V Z : Scheme.{u}}
    [IsIntegral V] {ℓ : V ⟶ Z} (hℓ : IsBirationalMorphism ℓ) :
    ∃ W : V.Opens, (W : Set V).Nonempty ∧ IsOpenImmersion (W.ι ≫ ℓ) := by
  obtain ⟨e, he⟩ := hℓ
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  simp only [Scheme.PartialMap.restrict_hom] at h
  have he' : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  refine ⟨W, hW.nonempty, ?_⟩
  have : W.ι ≫ ℓ = V.homOfLE hWf ≫ ℓ.toPartialMap.hom := by
    change W.ι ≫ ℓ = (V.homOfLE (le_top : W ≤ ⊤) ≫ V.topIso.hom) ≫ ℓ
    simp only [Scheme.topIso_hom, Scheme.homOfLE_ι]
  rw [this, ← h]
  infer_instance

/-- The residue field map at the generic point of the source of a birational morphism into a
scheme `W`, composed with a preimmersion, is surjective. -/
private theorem hb_residueFieldMap_surjective_of_isBirationalMorphism {V Zs W : Scheme.{u}}
    [IsIntegral V] (ℓ : V ⟶ Zs) (ι : Zs ⟶ W) [IsPreimmersion ι] (hℓ : IsBirationalMorphism ℓ)
    {u : V ⟶ W} (hu : ℓ ≫ ι = u) :
    Function.Surjective (u.residueFieldMap (genericPoint V)) := by
  subst hu
  obtain ⟨W', hW', hι⟩ := hb_exists_open_isOpenImmersion_of_isBirationalMorphism hℓ
  have hη : genericPoint V ∈ W' :=
    ((genericPoint_spec V).mem_open_set_iff W'.isOpen).mpr (by simpa using hW')
  let y : W'.toScheme := ⟨genericPoint V, hη⟩
  have h1 : IsIso ((W'.ι ≫ ℓ).stalkMap y) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap (W'.ι ≫ ℓ) y
  rw [Scheme.Hom.stalkMap_comp] at h1
  have h0 : IsIso (W'.ι.stalkMap y) := IsOpenImmersion.instIsIsoCommRingCatStalkMap W'.ι y
  have h2 : IsIso (ℓ.stalkMap (W'.ι y)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ (ℓ.stalkMap (W'.ι y)) (W'.ι.stalkMap y) h0 h1
  have h3 : IsIso (ℓ.stalkMap (genericPoint V)) := h2
  refine residueFieldMap_surjective _ _ ?_
  rw [Scheme.Hom.stalkMap_comp]
  exact (ConcreteCategory.bijective_of_isIso (ℓ.stalkMap (genericPoint V))).2.comp
    (IsPreimmersion.toSurjectiveOnStalks.stalkMap_surjective _)

/-- If a birational morphism `ℓ` from an integral scheme maps into a closed subscheme with
irreducible support, the image of the generic point is the generic point of the support. -/
private theorem hb_isGenericPoint_apply_genericPoint_of_isBirationalMorphism
    {V Zs W : Scheme.{u}}
    [IsIntegral V] (ℓ : V ⟶ Zs) (ι : Zs ⟶ W) [IsClosedImmersion ι] (hℓ : IsBirationalMorphism ℓ)
    (Z : Set W) (hZ' : IsIrreducible Z) (hZr : Set.range ι = Z) {u : V ⟶ W} (hu : ℓ ≫ ι = u) :
    IsGenericPoint (u (genericPoint V)) Z := by
  subst hu hZr
  have hZ := hZ'
  obtain ⟨W', hW', hι⟩ := hb_exists_open_isOpenImmersion_of_isBirationalMorphism hℓ
  have hclosed : IsClosed (Set.range ι) := ι.isClosedEmbedding.isClosed_range
  obtain ⟨z0, hz0⟩ := QuasiSober.sober hZ hclosed
  have hO : IsOpen (Set.range (W'.ι ≫ ℓ)) := (W'.ι ≫ ℓ).isOpenEmbedding.isOpen_range
  obtain ⟨t, ht, htO⟩ := ι.isClosedEmbedding.isInducing.isOpen_iff.mp hO
  obtain ⟨v, hv⟩ := hW'
  have hot : ℓ v ∈ ι ⁻¹' t := by
    rw [htO]; exact ⟨⟨v, hv⟩, rfl⟩
  have hz0t : z0 ∈ t := (hz0.specializes ⟨ℓ v, rfl⟩).mem_open ht hot
  obtain ⟨z1, hz1⟩ := hz0.mem
  have hz1O : z1 ∈ Set.range (W'.ι ≫ ℓ) := by rw [← htO]; show ι z1 ∈ t; rw [hz1]; exact hz0t
  obtain ⟨v', hv'⟩ := hz1O
  have hw : (ℓ ≫ ι) (genericPoint V) ∈ Set.range ι := ⟨ℓ (genericPoint V), rfl⟩
  have h1 : (ℓ ≫ ι) (genericPoint V) ⤳ z0 := by
    have : (ℓ ≫ ι) (genericPoint V) ⤳ (ℓ ≫ ι) (v'.1) :=
      (genericPoint_specializes v'.1).map (ℓ ≫ ι).continuous
    have e : (ℓ ≫ ι) (v'.1) = z0 := by
      rw [Scheme.Hom.comp_apply]
      have : ℓ (v'.1) = z1 := hv'
      rw [this, hz1]
    rwa [e] at this
  have h2 : z0 ⤳ (ℓ ≫ ι) (genericPoint V) := hz0.specializes hw
  have : (ℓ ≫ ι) (genericPoint V) = z0 := (h1.antisymm h2).eq
  rw [this]; exact hz0

/-- A morphism which maps the generic point `z` of a set `Z` onto a dense subset sends `z` to the
generic point of an irreducible target. -/
private theorem hb_apply_eq_genericPoint_of_dense {W T : Scheme.{u}} [IrreducibleSpace T]
    (p : W ⟶ T) (Z : Set W) (z : W) (hz : IsGenericPoint z Z) (hd : Dense (p '' Z)) :
    p z = genericPoint T := by
  have hcl : closure {p z} = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    have h1 : p '' Z ⊆ closure {p z} := by
      rw [← hz.def]
      refine (image_closure_subset_closure_image p.continuous).trans ?_
      rw [Set.image_singleton]
    calc (Set.univ : Set T) = closure (p '' Z) := hd.closure_eq.symm
      _ ⊆ closure (closure {p z}) := closure_mono h1
      _ = closure {p z} := closure_closure
  exact (isGenericPoint_def.mpr hcl).eq (genericPoint_spec T)

/-- A birational morphism from an integral scheme onto an irreducible component `Z` of `W` sends
the generic point to the generic point of `Z` and is surjective on residue fields there. -/
private theorem hb_isGenericPoint_and_surjective_of_isBirationalMorphism {V W : Scheme.{u}}
    [IsIntegral V] (Z : Set W) (hZ : Z ∈ irreducibleComponents W) (u : V ⟶ W)
    (ℓ : V ⟶ (Scheme.IdealSheafData.vanishingIdeal
      ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme)
    (hℓ : ℓ ≫ Scheme.IdealSheafData.subschemeι _ = u) (hbir : IsBirationalMorphism ℓ) :
    IsGenericPoint (u (genericPoint V)) Z ∧
      Function.Surjective (u.residueFieldMap (genericPoint V)) := by
  have hrange := Scheme.IdealSheafData.range_subschemeι
    (Scheme.IdealSheafData.vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩)
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hrange
  exact ⟨hb_isGenericPoint_apply_genericPoint_of_isBirationalMorphism ℓ _ hbir Z hZ.1 hrange hℓ,
    hb_residueFieldMap_surjective_of_isBirationalMorphism ℓ _ hbir hℓ⟩

/-- A point of an integral scheme lying over the generic point under an integral morphism of
integral schemes is the generic point. -/
private theorem hb_eq_genericPoint_of_isIntegralHom {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (π : X ⟶ Y) [IsIntegralHom π] (x : X) (hx : π x = genericPoint Y) :
    x = genericPoint X := by
  obtain ⟨_, ⟨U, hU0, rfl⟩, hηU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (genericPoint Y)) isOpen_univ
  have hU : IsAffineOpen U := hU0
  have : Nonempty U := ⟨⟨_, hηU⟩⟩
  have hV : IsAffineOpen (π ⁻¹ᵁ U) := hU.preimage π
  have hxV : x ∈ π ⁻¹ᵁ U := by
    show π x ∈ U
    rw [hx]; exact hηU
  have : Nonempty (π ⁻¹ᵁ U) := ⟨⟨x, hxV⟩⟩
  have hint : (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.IsIntegral := by
    rw [← Scheme.Hom.app_eq_appLE]
    exact IsIntegralHom.isIntegral_app π U hU
  obtain ⟨q, hq⟩ : x ∈ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]; exact hxV
  have h1 : hU.fromSpec (Spec.map (π.appLE U (π ⁻¹ᵁ U) le_rfl) q) = genericPoint Y := by
    rw [← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec π hU hV le_rfl,
      Scheme.Hom.comp_apply, hq, hx]
  have h2 : Spec.map (π.appLE U (π ⁻¹ᵁ U) le_rfl) q = genericPoint (Spec Γ(Y, U)) := by
    apply hU.fromSpec.isOpenEmbedding.injective
    rw [h1, genericPoint_eq_of_isOpenImmersion hU.fromSpec]
  letI : Algebra Γ(Y, U) Γ(X, π ⁻¹ᵁ U) := (π.appLE U (π ⁻¹ᵁ U) le_rfl).hom.toAlgebra
  have : Algebra.IsIntegral Γ(Y, U) Γ(X, π ⁻¹ᵁ U) := ⟨hint⟩
  have h3 : q.asIdeal.comap (algebraMap Γ(Y, U) Γ(X, π ⁻¹ᵁ U)) = ⊥ := by
    have := congrArg PrimeSpectrum.asIdeal h2
    rw [genericPoint_eq_bot_of_affine] at this
    exact this
  have h4 : q = genericPoint (Spec Γ(X, π ⁻¹ᵁ U)) := by
    rw [genericPoint_eq_bot_of_affine]
    exact PrimeSpectrum.ext (Ideal.eq_bot_of_comap_eq_bot h3)
  rw [← hq, h4, genericPoint_eq_of_isOpenImmersion hV.fromSpec]

end Geometry

section Algebra

/-- **A field generated by two subfields, one finite over a common subfield, is finite.** Let `L`
be a field which is generated as a ring by the images of two ring maps `a : A → L` and `c : C → L`
that agree on a common field `S` (`c ∘ s = a ∘ t`), with `C` finite over `S`. Then `L` is finite
over `A`, and so finite over any `K` with `A` finite over `K`. -/
private theorem hb_finite_of_closure {K A C S L : Type*} [Field K] [Field A] [Field C] [Field S]
    [Field L] (i : K →+* A) (a : A →+* L) (c : C →+* L) (s : S →+* C) (t : S →+* A)
    (hi : letI := i.toAlgebra; Module.Finite K A)
    (hs : letI := s.toAlgebra; Module.Finite S C)
    (hcomm : c.comp s = a.comp t)
    (hL : ∀ e : L, e ∈ Subring.closure (Set.range a ∪ Set.range c)) :
    letI := (a.comp i).toAlgebra; Module.Finite K L := by
  classical
  letI : Algebra K A := i.toAlgebra
  letI : Algebra A L := a.toAlgebra
  letI : Algebra K L := (a.comp i).toAlgebra
  have : IsScalarTower K A L := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have : Module.Finite K A := hi
  letI : Algebra S C := s.toAlgebra
  have : Module.Finite S C := hs
  obtain ⟨F, hF⟩ := (Module.Finite.fg_top (R := S) (M := C))
  have hspan : ∀ x : C, c x ∈ Submodule.span A (c '' (F : Set C)) := by
    intro x
    have hx : x ∈ Submodule.span S (F : Set C) := by rw [hF]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
    | smul σ y _ h1 =>
      have e1 : c (σ • y) = a (t σ) * c y := by
        rw [Algebra.smul_def, map_mul]
        have := congrArg (fun r : S →+* L => r σ) hcomm
        simp only [RingHom.comp_apply] at this
        change c (s σ) * c y = _
        rw [this]
      rw [e1]
      have : a (t σ) * c y = (t σ) • c y := rfl
      rw [this]
      exact Submodule.smul_mem _ _ h1
  have hfin : Module.Finite A L := by
    refine ⟨⟨F.image c, ?_⟩⟩
    rw [eq_top_iff]
    intro e _
    have h1 : e ∈ (Algebra.adjoin A (Set.range c)).toSubring := by
      rw [Algebra.adjoin_eq_ring_closure]
      exact hL e
    have h2 : e ∈ (Algebra.adjoin A (Set.range c)).toSubmodule := h1
    rw [Algebra.adjoin_eq_span] at h2
    have h3 : Submodule.span A (Submonoid.closure (Set.range c) : Set L) ≤
        Submodule.span A (c '' (F : Set C)) := by
      refine Submodule.span_le.mpr fun y hy => ?_
      have hy' : y ∈ (MonoidHom.mrange (c : C →* L) : Set L) := by
        have := (Submonoid.closure_le (S := MonoidHom.mrange (c : C →* L))
          (s := Set.range c)).mpr (fun z hz => hz) hy
        exact this
      obtain ⟨x, rfl⟩ := hy'
      exact hspan x
    have h4 := h3 h2
    simpa [Finset.coe_image] using h4
  exact Module.Finite.trans A L

/-- A field `B` with a ring map `i : K → B` which is identified with a finite `K`-algebra `A` by a
ring isomorphism compatible with the structure maps is finite over `K`. -/
private theorem hb_finite_of_ringEquiv {K A B : Type*} [Field K] [Field A] [Field B] [Algebra K A]
    [Module.Finite K A] (i : K →+* B) (Φ : B ≃+* A) (hΦ : ∀ a, Φ (i a) = algebraMap K A a) :
    letI := i.toAlgebra; Module.Finite K B := by
  letI := i.toAlgebra
  let e : B ≃ₗ[K] A :=
    { Φ.toAddEquiv with
      map_smul' := fun a x => by
        show Φ (a • x) = a • Φ x
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact hΦ a }
  exact Module.Finite.equiv e.symm

end Algebra

section Horizontal

private theorem hb_coeff_sub_toQDivisor {T : Scheme.{u}} [IsLocallyNoetherian T] [IsNormal T]
    (DT : QDivisor T) (K : Divisor T) (P : Mori.PrimeDivisor T) :
    (DT + Divisor.toQDivisor (-K)).coeff P = DT.coeff P - ((K.coeff P : ℤ) : ℚ) := by
  rw [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor]
  have hneg : (-K).coeff P = -(K.coeff P) := Finsupp.neg_apply _ _
  rw [hneg]
  push_cast
  ring

private theorem hb_int_of_sum {x : ℚ} {a c : ℤ} (h : (a : ℚ) + x + c = 0) :
    ∃ m : ℤ, x = m := ⟨-a - c, by push_cast; linarith⟩

/-- The coefficients of `D + (-K)` are those of `D` minus those of `K`, written as
`d P + (D - K - d) P` for any real function `d`. -/
private theorem hb_coeff_cast_eq_add {T : Scheme.{u}} [IsLocallyNoetherian T] [IsNormal T]
    (DT : QDivisor T) (K : Divisor T) (d : Mori.PrimeDivisor T → ℝ) (P : Mori.PrimeDivisor T) :
    (((DT + Divisor.toQDivisor (-K)).coeff P : ℚ) : ℝ) =
      d P + (⇑(QDivisor.toRDivisor DT) - ⇑(Divisor.toRDivisor K) - d) P := by
  have e1 : (QDivisor.toRDivisor DT) P = ((DT.coeff P : ℚ) : ℝ) := rfl
  have e2 : (Divisor.toRDivisor K) P = ((K.coeff P : ℤ) : ℝ) := rfl
  rw [Pi.sub_apply, Pi.sub_apply, e1, e2, hb_coeff_sub_toQDivisor]
  push_cast
  ring

/-- A horizontal prime divisor lies over the generic point. -/
private theorem hb_map_genericPoint_of_isHorizontal {V T : Scheme.{u}} [IsIntegral T]
    {h : V ⟶ T} {Q : Mori.PrimeDivisor V} (hQ : Mori.PrimeDivisor.IsHorizontal h Q) :
    h Q.genericPoint = _root_.genericPoint T := by
  have hs : (Q.support : Set V) = closure {Q.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure Q
  have h1 : Dense (closure {h Q.genericPoint} : Set T) := by
    have hQ' : Dense (h '' (Q.support : Set V)) := hQ
    rw [hs] at hQ'
    exact hQ'.mono ((image_closure_subset_closure_image h.continuous).trans (by simp))
  have h2 : IsGenericPoint (h Q.genericPoint) (Set.univ : Set T) := by
    simpa [IsGenericPoint, dense_iff_closure_eq] using h1.closure_eq
  exact ((genericPoint_spec T).eq h2).symm

/-- The pull-back of a `ℚ`-Cartier `ℚ`-divisor has coefficient zero along a prime divisor mapping
to the generic point. -/
private theorem hb_coeff_pullback_eq_zero_of_horizontal {V T : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] [IsIntegral T] [IsLocallyNoetherian T]
    [IsNormal T] (g : V ⟶ T) {M : QDivisor T} (hM : M.IsQCartier)
    (hMf : ∀ Z : irreducibleComponents V, g (componentGenericPoint V Z) ∉ M.supp)
    (Γ : Mori.PrimeDivisor V) (hΓ : g Γ.genericPoint = genericPoint T) :
    (M.pullback hM hMf) Γ = 0 := by
  classical
  obtain ⟨D, hD, hDc⟩ := QDivisor.isCartierDivisor_cartierIndex_smul hM
  obtain ⟨D', hD', hp⟩ := QDivisor.isPullback_pullback (f := g) hM hMf _
    (QDivisor.cartierIndex_pos hM) D hD hDc
  set U : T.Opens := ⟨(D.supp : Set T)ᶜ, D.isClosed_supp.isOpen_compl⟩
  have h1 : D.IsLocalEquation U 1 := by
    rintro E ⟨x, hxE, hxU⟩
    rw [PrimeDivisor.ord_one]
    by_contra hne
    exact hxU (DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, hne, hxE⟩)
  have hηU : g Γ.genericPoint ∈ U := by
    change g Γ.genericPoint ∉ (D.supp : Set T)
    rw [hΓ]
    exact MMP.Fourfold.genericPoint_notMem_supp D
  have hΓU : (Γ.support ∩ g ⁻¹ᵁ U).Nonempty := by
    refine ⟨Γ.genericPoint, ?_, hηU⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hc := hp U 1 h1 Γ hΓU
  rw [pullbackComponent_eq _ h1 _ (mem_pointComponent _) 1 (by simp), map_one,
    PrimeDivisor.ordUnit_one] at hc
  have h2 := congrArg (fun G : QDivisor V => G Γ) hD'
  simp only [Finsupp.smul_apply, zsmul_eq_mul] at h2
  have h3 : ((D' Γ : ℤ) : ℚ) = 0 := by
    change ((DivisorWithCoeffs.coeff D' Γ : ℤ) : ℚ) = 0
    rw [hc]; simp
  have hm : ((QDivisor.cartierIndex M hM : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (QDivisor.cartierIndex_pos hM).ne'
  have h4 : (Divisor.toQDivisor D') Γ = ((D' Γ : ℤ) : ℚ) := by
    change DivisorWithCoeffs.coeff (Divisor.toQDivisor D') Γ = _
    rw [Divisor.coeff_toQDivisor]; rfl
  rw [h4, h3] at h2
  push_cast at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hm

/-- If `g ≫ f = h ≫ α` and a divisor `E'` over `V` with centre over the generic point of `T` has a
valuation which is a positive power of that of a divisor `E₁` over `X`, then the centre of `E₁`
dominates `Y`. -/
private theorem hb_center_eq_genericPoint_of_comp {k : Type u} [Field k] {X Y T V : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsIntegral Y] [IsIntegral T] [IsIntegral V]
    (f : X ⟶ Y) (α : T ⟶ Y) (g : V ⟶ X) (h : V ⟶ T) [IsDominant f] [IsDominant α]
    [IsDominant g] [IsDominant h] (hgf : g ≫ f = h ≫ α) (E₁ : DivisorOver k sX)
    (E' : DivisorOver k (g ≫ sX)) (e : ℕ) (he : e ≠ 0)
    (hvg : ∀ a, E'.valuation (functionFieldMap g a) = E₁.valuation a ^ e)
    (hD : h (E'.f E'.E.genericPoint) = genericPoint T) :
    f (E₁.f E₁.E.genericPoint) = genericPoint Y := by
  refine divisorOver_center_eq_genericPoint_of_valuation_eq_one E₁ f fun a₀ ha₀ => ?_
  have hα0 : functionFieldMap α a₀ ≠ 0 := fun h0 =>
    ha₀ ((map_eq_zero_iff _ (functionFieldMap α).injective).mp h0)
  have h2 : functionFieldMap g (functionFieldMap f a₀) =
      functionFieldMap h (functionFieldMap α a₀) :=
    (Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply g f a₀).symm.trans
      ((RingHom.congr_fun (hb_functionFieldMap_congr hgf) a₀).trans
        (Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply h α a₀))
  have h3 : E'.valuation (functionFieldMap g (functionFieldMap f a₀)) = 1 := by
    rw [h2]; exact divisorOver_valuation_functionFieldMap_eq_one E' h hD hα0
  rw [hvg] at h3
  exact (pow_eq_one_iff_left he).mp h3

/-- The pull-back of `K_X + B` along a dominant morphism is `div(g^* Ω)` plus the crepant
boundary. -/
private theorem hb_exists_isPullback_crepantBoundary {k : Type u} [Field k] {X V : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {n : ℕ} (Ω : RationalPluriForms sX n 1) {B : QDivisor X}
    (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier) (g : V ⟶ X) [IsDominant g]
    [LocallyOfFiniteType (g ≫ sX)] :
    ∃ hB' : (∀ Z : irreducibleComponents V, g (componentGenericPoint V Z) ∉
        (Divisor.toQDivisor (divisorOfForm Ω) + B).supp),
      (Divisor.toQDivisor (divisorOfForm Ω) + B).IsPullback g hB'
        (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX g Ω)) +
          crepantBoundary sX Ω B hB g) := by
  have hsupp : ∀ Z : irreducibleComponents V, g (componentGenericPoint V Z) ∉
      (Divisor.toQDivisor (divisorOfForm Ω) + B).supp := fun Z =>
    notMem_supp_qDivisor g _ Z
  refine ⟨hsupp, ?_⟩
  have e : Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sX g Ω)) +
      crepantBoundary sX Ω B hB g =
      (Divisor.toQDivisor (divisorOfForm Ω) + B).pullback (f := g) hB hsupp := by
    unfold crepantBoundary; abel
  rw [e]
  exact QDivisor.isPullback_pullback (f := g) hB hsupp

/-- **The crepant boundary is below one along a prime divisor horizontal over the base.** Let `g`
be a proper surjective morphism of normal varieties with `k(V)` finite over `k(X)`, lying over a
klt-trivial fibration `f` via `g ≫ f = h ≫ α`. Then the coefficient in `B_V` of a prime divisor
`Q` of `V` with `h(Q)` dense is `< 1`. -/
private theorem hb_coeff_crepantBoundary_lt_one {k : Type u} [Field k] [CharZero k]
    {X Y T V : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsIntegral Y] [IsIntegral T]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {f : X ⟶ Y} [IsDominant f] {α : T ⟶ Y} [IsDominant α] {g : V ⟶ X} [IsDominant g]
    [LocallyOfFiniteType (g ≫ sX)] [IsProper g] [Surjective g] {h : V ⟶ T} [IsDominant h]
    {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X}
    (hXv : IsNormalVariety k sX) (hW' : IsNormalVariety k (g ≫ sX))
    (hfinV : letI := functionFieldMapAlgebra g; Module.Finite X.functionField V.functionField)
    (hΩ0 : Ω ≠ 0) (hKcan : (divisorOfForm Ω).IsCanonicalDivisor sX n)
    (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    (hC1 : ∀ E : ProperDivisorOver k sX, f (E.f E.E.genericPoint) = genericPoint Y →
      ∀ a : ℝ, IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) E.valuation a →
        -1 < a)
    (hgf : g ≫ f = h ≫ α) (Q : Mori.PrimeDivisor V) (hQ : h Q.genericPoint = genericPoint T) :
    (crepantBoundary sX Ω B hB g).coeff Q < 1 := by
  classical
  have : AlgebraicGeometry.IsVariety k sX := hXv.1
  have : AlgebraicGeometry.IsVariety k (g ≫ sX) := hW'.1
  have hpull := hb_exists_isPullback_crepantBoundary Ω hB g
  have hn : topologicalKrullDim X = n := hKcan.topologicalKrullDim_eq
  have hn' : topologicalKrullDim V = n :=
    (topologicalKrullDim_eq_of_finite_functionField' (sW := sX) g hfinV).trans hn
  have hΩ' : pullbackRationalPluriForms sX g Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_dim_eq' g hn hn' hΩ0
  have hKV := isCanonicalDivisor_divisorOfForm' hW' hn' hΩ'
  have hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm
      (pullbackRationalPluriForms sX g Ω)) +
      QDivisor.toRDivisor (crepantBoundary sX Ω B hB g)) := by
    have := ProperDivisorOver.isCartierCombination_of_isQCartier'
      (isQCartier_of_isPullback hB hpull.choose_spec)
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using this
  let E' : ProperDivisorOver k (g ≫ sX) :=
    ⟨DivisorOver.ofPrimeDivisor k hW' Q, (inferInstance : IsProper (𝟙 V))⟩
  obtain ⟨v, e, he0, hv, hvφ, hiff⟩ := ProperDivisorOver.core_comparison g hXv hW'
    hfinV (n := n) (Ω := Ω) (fun _ => hΩ0) hB hpull E'
  have hdisc := isDiscrepancy_divisorialValuation hW' (pullbackRationalPluriForms sX g Ω)
    hΩ' hKV hKD Q
  have hval : E'.valuation = Q.divisorialValuation := Valuation.ext fun a => by
    change Q.divisorialValuation (functionFieldMap (𝟙 V) a) = _
    rw [functionFieldMap_id_apply]
  rw [QDivisor.coeff_toRDivisor] at hdisc
  have hlog : IsLogDiscrepancy (g ≫ sX) n (divisorOfForm (pullbackRationalPluriForms sX g Ω))
      (QDivisor.toRDivisor (crepantBoundary sX Ω B hB g)) E'.valuation
      (1 + -(((crepantBoundary sX Ω B hB g).coeff Q : ℚ) : ℝ)) :=
    ⟨_, by rw [hval]; exact hdisc, rfl⟩
  obtain ⟨Dv, hDv, hvD⟩ := hv
  let E₁ : ProperDivisorOver k sX := ⟨Dv, hDv⟩
  have hE₁v : E₁.valuation = v := hvD.symm
  have hvg : ∀ a, E'.valuation (functionFieldMap g a) = E₁.valuation a ^ e := fun a => by
    rw [hvφ a, hE₁v]
  have hdom : f (E₁.f E₁.E.genericPoint) = genericPoint Y :=
    hb_center_eq_genericPoint_of_comp f α g h hgf E₁.toDivisorOver E'.toDivisorOver e he0.ne'
      hvg hQ
  have hepos : (0 : ℝ) < e := by exact_mod_cast he0
  obtain ⟨a₁, ha₁, hb₁⟩ :=
    (hiff ((1 + -(((crepantBoundary sX Ω B hB g).coeff Q : ℚ) : ℝ)) / e)).mpr
      (by rw [mul_div_cancel₀ _ hepos.ne']; exact hlog)
  have ha₁' : -1 < a₁ := hC1 E₁ hdom a₁ (by rw [hE₁v]; exact ha₁)
  have hpos : 0 < (1 + -(((crepantBoundary sX Ω B hB g).coeff Q : ℚ) : ℝ)) / e := by
    rw [hb₁]; linarith
  have h5 := (div_pos_iff_of_pos_right hepos).mp hpos
  have : (((crepantBoundary sX Ω B hB g).coeff Q : ℚ) : ℝ) < 1 := by linarith
  exact_mod_cast this

end Horizontal

/-- **`k(V)` is finite over `k(X)`.** Let `ρ : V ⟶ X̃` and `h : V ⟶ T` be dominant morphisms of
integral schemes over `Y` (`ρ ≫ π ≫ f = h ≫ α`) with `V ⟶ X̃ ×_Y T` surjective on the residue field
of the generic point, `k(T)` finite over `k(Y)` and `k(X̃)` finite over `k(X)`. Then `k(V)` is
finite over `k(X)`. -/
private theorem hb_finite_functionField_of_residue {X Y Xt T V : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [IsIntegral Xt] [IsIntegral T] [IsIntegral V]
    (π : Xt ⟶ X) (f : X ⟶ Y) (α : T ⟶ Y) (ρ : V ⟶ Xt) (h : V ⟶ T)
    [IsDominant π] [IsDominant f] [IsDominant α] [IsDominant ρ] [IsDominant h]
    (hπ : letI := functionFieldMapAlgebra π; Module.Finite X.functionField Xt.functionField)
    (hα : letI := functionFieldMapAlgebra α; Module.Finite Y.functionField T.functionField)
    (hρh : ρ ≫ π ≫ f = h ≫ α)
    (hu : Function.Surjective ((pullback.lift ρ h hρh).residueFieldMap (genericPoint V))) :
    letI := functionFieldMapAlgebra (ρ ≫ π)
    Module.Finite X.functionField V.functionField := by
  have hcl := hb_mem_closure_of_lift (π ≫ f) α hα ρ h hρh hu
  have hcomm : (functionFieldMap h).comp (functionFieldMap α) =
      (functionFieldMap ρ).comp (functionFieldMap (π ≫ f)) := by
    ext y
    simp only [RingHom.comp_apply]
    rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply h α,
      ← hb_functionFieldMap_congr hρh,
      Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply ρ (π ≫ f)]
  have key := hb_finite_of_closure (functionFieldMap π) (functionFieldMap ρ) (functionFieldMap h)
    (functionFieldMap α) (functionFieldMap (π ≫ f)) hπ hα hcomm hcl
  have heq : (functionFieldMap ρ).comp (functionFieldMap π) = functionFieldMap (ρ ≫ π) := by
    ext y
    exact (Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply ρ π y).symm
  rw [heq] at key
  exact key

/-- The root cover `π : X̃ ⟶ X`, the normalization of `X` in `k(X)[t]/(t^b - φ)`. -/
private noncomputable abbrev rootCover (X : Scheme.{u}) [IsIntegral X] (b : ℕ)
    (φ : (RationalFunctions X)ˣ) :
    (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization ⟶ X :=
  (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
    (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
    X.fromSpecStalk (genericPoint X)).fromNormalization

section SemistableRootModel

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety k sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety k sY)
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [CompactSpace V] {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV
      h ρ νX fT BXT φT DT ν)

include hX hY hK hφ hsplit hM

omit [CharZero k] hY [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
  [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
    (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
    X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)] in
/-- For a semistable root model, `ρ` and `h` are dominant and `k(V)` is finite over `k(X)`. -/
private theorem IsSemistableRootModel.isDominant_and_finite_functionField :
    IsDominant ρ ∧ IsDominant h ∧
      (letI := functionFieldMapAlgebra (ρ ≫ rootCover X b φ)
       Module.Finite X.functionField V.functionField) := by
  classical
  have := hX
  have : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X φ))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp
      (IsNormalizedData.isField_adjoinRoot hφ hK.2.2.2.2.2.2.1 hsplit)⟩
  have : IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization := inferInstance
  have hfinπ := isFinite_surjective_isNormal_normalization_adjoinRoot sX
    (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))
  have : IsFinite (rootCover X b φ) := hfinπ.1
  have : IsDominant (rootCover X b φ) := hb_isDominant_of_comp_right ρ _
  have hρη : ρ (genericPoint V) = genericPoint _ := by
    apply hb_eq_genericPoint_of_isIntegralHom (rootCover X b φ)
    rw [← Scheme.Hom.comp_apply]
    exact apply_genericPoint_eq_genericPoint (ρ ≫ rootCover X b φ)
  have : IsDominant ρ := isDominant_of_apply_generic ρ hρη
  obtain ⟨Z, hZ, hdense, ℓ, hℓ, hbirℓ⟩ := hM.exists_isBirationalMorphism
  obtain ⟨hgen, hu⟩ := hb_isGenericPoint_and_surjective_of_isBirationalMorphism Z hZ
    (pullback.lift ρ h hM.ρ_comp) ℓ hℓ hbirℓ
  have hsnd : h (genericPoint V) = genericPoint T := by
    have := hb_apply_eq_genericPoint_of_dense (pullback.snd _ α) Z _ hgen hdense
    rwa [← Scheme.Hom.comp_apply, pullback.lift_snd] at this
  have : IsDominant h := isDominant_of_apply_generic h hsnd
  have := hM.surjective_α
  obtain ⟨Φ, hΦ⟩ := exists_ringEquiv_normalization_adjoinRoot sX
    (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))
  have : FiniteDimensional X.functionField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X φ))) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X φ))).ne_zero).finite
  exact ⟨inferInstance, inferInstance, hb_finite_functionField_of_residue (rootCover X b φ) f α ρ h
    (hb_finite_of_ringEquiv (functionFieldMap (rootCover X b φ)) Φ hΦ)
    hM.finite_functionField hM.ρ_comp hu⟩

omit [CharZero k] hY hφ hsplit [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
  [CompactSpace V] [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
    (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
    X.fromSpecStalk (genericPoint X)).fromNormalization)]
  [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
    (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
    X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)] in
/-- For a semistable root model, `π ∘ ρ` is proper and `V` is a normal variety over `k` via it. -/
private theorem IsSemistableRootModel.isProper_and_isNormalVariety_comp :
    IsProper (ρ ≫ rootCover X b φ) ∧ IsNormalVariety k ((ρ ≫ rootCover X b φ) ≫ sX) := by
  have := hX
  have := hM.isProjectiveVariety_V
  have hsXeq : f ≫ sY = sX := hK.1.comp_eq
  have hstr : (ρ ≫ rootCover X b φ) ≫ sX = h ≫ sT := by
    have h1 : (ρ ≫ rootCover X b φ ≫ f) ≫ sY = (h ≫ α) ≫ sY :=
      congrArg (· ≫ sY) hM.ρ_comp
    rw [Category.assoc, Category.assoc, hsXeq, Category.assoc, hM.α_comp_sY] at h1
    rw [Category.assoc]
    exact h1
  have : IsProper (h ≫ sT) :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_V.isProjective).isProper
  have : IsProper sX := (IsProjectiveMorphism.isProjective hX.isProjective).isProper
  have : IsProper ((ρ ≫ rootCover X b φ) ≫ sX) := by
    rw [hstr]
    infer_instance
  exact ⟨IsProper.of_comp _ sX, by rw [hstr]; exact hM.isNormalVariety_V⟩

omit [CharZero k] hX hY in
/-- For a semistable root model and a prime divisor `Q` of `V` lying over the generic point of
`T`, the coefficient of `Q` in the crepant boundary of `π ∘ ρ` is an integer. -/
private theorem IsSemistableRootModel.exists_int_coeff_crepantBoundary_eq_of_map_genericPoint
    [IsDominant ρ] [IsDominant h] (Q : Mori.PrimeDivisor V)
    (hQ : h Q.genericPoint = genericPoint T) :
    ∃ m : ℤ, (crepantBoundary sX Ω B hK.2.2.2.2.2.1 (ρ ≫ rootCover X b φ)).coeff Q = m := by
  classical
  have := hM.isProjectiveVariety_T
  have := hM.isProjectiveVariety_V
  obtain ⟨-, -, -, -, -, -, hb, hDq, -⟩ := id hK
  have : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X φ))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp (IsNormalizedData.isField_adjoinRoot hφ hb hsplit)⟩
  have : IsIntegral (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization := inferInstance
  have : IsProper sT :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_T.isProjective).isProper
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace sT
  have hωT : (divisorOfForm ωT).IsCartier :=
    MMP.Fourfold.isCartier_of_isSmoothScheme hM.isSmoothScheme_T _
  obtain ⟨-, -, -, -, -, -, hDα, hDTpb⟩ := hM.isInducedFibration
  let E : QDivisor T := DT + Divisor.toQDivisor (-(divisorOfForm ωT))
  have hEq : E.IsQCartier :=
    (isQCartier_of_isPullback hDq hDTpb).add (QDivisor.isQCartier_toQDivisor hωT.neg)
  have hEs : ∀ Z : irreducibleComponents V, h (componentGenericPoint V Z) ∉ E.supp := fun Z =>
    notMem_supp_qDivisor h E Z
  have hE : ∀ P : Mori.PrimeDivisor T, ((E.coeff P : ℚ) : ℝ) =
      discriminant (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT P +
        moduliPart (νX ≫ sX) fT n (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT DT
          (divisorOfForm ωT) P := fun P =>
    hb_coeff_cast_eq_add DT (divisorOfForm ωT) (discriminant (νX ≫ sX) fT n
      (divisorOfForm (pullbackRationalPluriForms sX νX Ω)) BXT) P
  have hcoeff := congrArg (fun G : QDivisor V => G.coeff Q)
    (hM.relativeCanonicalDivisor_add_crepantBoundary_add_principalDivisor_eq_pullback hK hωT E hE
      hEq hEs)
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at hcoeff
  have hz : (E.pullback (f := h) hEq hEs).coeff Q = 0 :=
    hb_coeff_pullback_eq_zero_of_horizontal h hEq hEs Q hQ
  rw [hz] at hcoeff
  exact hb_int_of_sum hcoeff

end SemistableRootModel

/-- **The horizontal part of the boundary is integral and non-positive.** Let
`f : (X, B) → Y` be a klt-trivial fibration of normal projective varieties over a field `k` of
characteristic zero, with normalized data `(b, φ, D)`, and suppose `t^b - 1` splits over `k(X)`.
Let `π : X̃ ⟶ X` be the root cover. For a semistable root model
`(T, ω_T, α, Σ_T, V, ĝ_V, h, ρ, ν)` of `f` and a prime divisor `Q` of `V` horizontal over `T`,
the coefficient of `Q` in the boundary `B_V = (π ∘ ρ)^*(K_X + B) - div_V((π ∘ ρ)^* Ω)` is an
integer `m ≤ 0`. -/
@[mmp "lem_msp_horizontal_boundary"]
public theorem IsSemistableRootModel.exists_int_coeff_crepantBoundary_eq_of_isHorizontal
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety k sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety k sY)
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits)
    (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [CompactSpace V] {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV
      h ρ νX fT BXT φT DT ν)
    (Q : Mori.PrimeDivisor V) (hQ : Q.IsHorizontal h) :
    ∃ m : ℤ, m ≤ 0 ∧ (crepantBoundary sX Ω B hB (ρ ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)).coeff Q = m := by
  classical
  obtain ⟨hcontr, hXv, -, hΩ0, hKcan, -, hb, -, -, hC1, -⟩ := id hK
  obtain ⟨hρd, hhd, hfinV⟩ := hM.isDominant_and_finite_functionField hX hK hφ hsplit
  obtain ⟨hprop, hW'⟩ := hM.isProper_and_isNormalVariety_comp hX hK
  have := hρd
  have := hhd
  have := hprop
  have := hM.surjective_α
  have := IsSemistableRootModel.surjective_comp_fromNormalization hX hY hcontr.isIso_app
    hφ hb hsplit hM
  have hQ' : h Q.genericPoint = genericPoint T := hb_map_genericPoint_of_isHorizontal hQ
  have hcomm : (ρ ≫ rootCover X b φ) ≫ f = h ≫ α := by
    rw [Category.assoc]
    exact hM.ρ_comp
  have hlt := hb_coeff_crepantBoundary_lt_one hXv hW' hfinV hΩ0 hKcan hB hC1 hcomm Q hQ'
  obtain ⟨m, hm⟩ := hM.exists_int_coeff_crepantBoundary_eq_of_map_genericPoint hK hφ hsplit Q hQ'
  refine ⟨m, ?_, hm⟩
  have : m < 1 := by exact_mod_cast lt_of_eq_of_lt hm.symm hlt
  omega

end MMP.Flips
