module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.SNCPullback
public import MMP.AlgebraicGeometry.Variety.SmoothVarietyConstructions

/-!
Helpers of card `lem_tsr_tor_snc_product`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_tor_snc_product` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_tor_snc_product

universe u

open CategoryTheory Limits AlgebraicGeometry
open MMP.Mori





section PullbackVariety

variable {k : Type u} [Field k] {X Y P : Scheme.{u}} {f : X ⟶ Spec (.of k)} {g : Y ⟶ Spec (.of k)} {p : P ⟶ X} {q : P ⟶ Y}


theorem topologicalKrullDim_closure_genericPoint {T S : Scheme.{u}} (i : T ⟶ S)
    [IsClosedImmersion i] [AlgebraicGeometry.IsIntegral T] :
    topologicalKrullDim (closure {i (genericPoint T)} : Set S) = topologicalKrullDim T := by
  have hi := IsClosedImmersion.isClosedEmbedding i
  have hrange : closure {i (genericPoint T)} = Set.range i := by
    have : closure {i (genericPoint T)} = i '' closure {genericPoint T} := by
      rw [← Set.image_singleton]
      exact hi.isClosedMap.closure_image_eq_of_continuous i.continuous _
    rw [this, (genericPoint_spec T).def, Set.image_univ]
  rw [hrange]
  exact (IsHomeomorph.topologicalKrullDim_eq _ hi.isEmbedding.toHomeomorph.isHomeomorph).symm


theorem isPullback_comap (hP : IsPullback p q f g) (I : X.IdealSheafData) :
    IsPullback ((I.comapIso p).hom ≫ pullback.snd p I.subschemeι)
      ((I.comap p).subschemeι ≫ q) (I.subschemeι ≫ f) g := by
  have h1 := (IsPullback.of_hasPullback p I.subschemeι).flip
  have h2 := h1.paste_vert hP
  refine IsPullback.of_iso h2 (I.comapIso p).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_
    ?_
  · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc]
  · rw [← Scheme.IdealSheafData.comapIso_hom_fst I p]
    simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc]
  · simp
  · simp

theorem isVariety_subscheme [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    (E : AlgebraicGeometry.PrimeDivisor X) :
    AlgebraicGeometry.IsVariety k (E.idealSheaf.subschemeι ≫ f) := by
  haveI := E.integral
  exact ⟨⟩

theorem comap_structure_eq (I : X.IdealSheafData) :
    (I.comap p).subschemeι ≫ p ≫ f =
      ((I.comapIso p).hom ≫ pullback.snd p I.subschemeι) ≫ I.subschemeι ≫ f := by
  rw [← Scheme.IdealSheafData.comapIso_hom_fst I p]
  simp only [Category.assoc]
  rw [← Category.assoc (pullback.fst p I.subschemeι), pullback.condition]
  simp only [Category.assoc]


theorem topologicalKrullDim_comap [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g)
    (E : AlgebraicGeometry.PrimeDivisor X) :
    topologicalKrullDim (E.idealSheaf.comap p).subscheme =
      topologicalKrullDim E.idealSheaf.subscheme + topologicalKrullDim Y := by
  haveI := isVariety_subscheme (f := f) E
  have hW := isPullback_comap hP E.idealSheaf
  rw [← topologicalKrullDim_pullback_of_isVariety k (E.idealSheaf.subschemeι ≫ f) g]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso hW.isoPullback).isHomeomorph

theorem topologicalKrullDim_isPullback [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g) :
    topologicalKrullDim P = topologicalKrullDim X + topologicalKrullDim Y := by
  rw [← topologicalKrullDim_pullback_of_isVariety k f g]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso hP.isoPullback).isHomeomorph



theorem lfp_of_isVariety {Z : Scheme.{u}} {s : Z ⟶ Spec (.of k)}
    [AlgebraicGeometry.IsVariety k s] : LocallyOfFinitePresentation s :=
  (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := s)).mpr inferInstance



theorem surjective_of_isPullback (hP : IsPullback p q f g) [Nonempty Y] :
    Function.Surjective p := by
  intro x
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x
    y (Subsingleton.elim _ _)
  refine ⟨hP.isoPullback.inv z, ?_⟩
  have h1 := congrArg (fun φ : _ ⟶ X => φ (hP.isoPullback.inv z)) hP.isoPullback_hom_fst
  have h2 : hP.isoPullback.hom (hP.isoPullback.inv z) = z := by
    rw [← Scheme.Hom.comp_apply]; simp
  simp only [Scheme.Hom.comp_apply, h2] at h1
  rw [← h1, hz]

theorem eq_of_support_eq {E E' : AlgebraicGeometry.PrimeDivisor X}
    (h : E.support = E'.support) : E = E' := by
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  exact (inseparable_iff_closure_eq.mpr h).eq

theorem exists_point_of_isPullback (hP : IsPullback p q f g) (x : X) (y : Y) :
    ∃ z : P, p z = x ∧ q z = y := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x
    y (Subsingleton.elim _ _)
  refine ⟨hP.isoPullback.inv z, ?_, ?_⟩
  · have h1 := congrArg (fun φ : _ ⟶ X => φ (hP.isoPullback.inv z)) hP.isoPullback_hom_fst
    have h2 : hP.isoPullback.hom (hP.isoPullback.inv z) = z := by
      rw [← Scheme.Hom.comp_apply]; simp
    simp only [Scheme.Hom.comp_apply, h2] at h1
    rw [← h1, hz1]
  · have h1 := congrArg (fun φ : _ ⟶ Y => φ (hP.isoPullback.inv z)) hP.isoPullback_hom_snd
    have h2 : hP.isoPullback.hom (hP.isoPullback.inv z) = z := by
      rw [← Scheme.Hom.comp_apply]; simp
    simp only [Scheme.Hom.comp_apply, h2] at h1
    rw [← h1, hz2]

theorem support_ne_univ (E : AlgebraicGeometry.PrimeDivisor X) :
    E.support ≠ Set.univ := by
  intro h
  have h1 := E.codimension_closureSingleton_genericPoint
  rw [codimension_eq_coheight] at h1
  have hmax : IsMax (TopologicalSpace.IrreducibleCloseds.closureSingleton E.genericPoint) := by
    intro b _
    rw [← SetLike.coe_subset_coe]
    intro x _
    have : x ∈ E.support := by rw [h]; trivial
    rwa [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
  rw [Order.coheight_eq_zero.mpr hmax] at h1
  exact zero_ne_one h1



/-- At a closed point `x` of a variety over an algebraically closed field, the composite
`Spec κ(x) ⟶ Y ⟶ Spec k` is an isomorphism. -/
theorem isIso_fromSpecResidueField_comp [IsAlgClosed k] (hg : LocallyOfFiniteType g)
    (x : Y) (hx : IsClosed ({x} : Set Y)) : IsIso (Y.fromSpecResidueField x ≫ g) := by
  rw [← SpecMap_residueFieldIsoBase_inv g x hx]
  infer_instance

theorem isPullback_fiber [IsAlgClosed k] (hP : IsPullback p q f g) (x : Y) :
    IsPullback (q.fiberι x ≫ p) (q.fiberToSpecResidueField x) f (Y.fromSpecResidueField x ≫ g) :=
  (IsPullback.of_hasPullback q (Y.fromSpecResidueField x)).paste_horiz hP

theorem isIso_fiberι_comp [IsAlgClosed k] (hg : LocallyOfFiniteType g)
    (hP : IsPullback p q f g) (x : Y) (hx : IsClosed ({x} : Set Y)) :
    IsIso (q.fiberι x ≫ p) := by
  haveI := isIso_fromSpecResidueField_comp (g := g) hg x hx
  exact (isPullback_fiber hP x).isIso_fst_of_isIso

/-- **The closed fibre of a product at a rational point.** Let `y` be a point of `P = X ×_k Y`
over a closed point `q y` of `Y`. The composite `𝒪_{X,p y} → 𝒪_{P,y} → 𝒪_{P,y} / 𝔪_{q y}𝒪_{P,y}`
is bijective. -/
theorem bijective_stalk_quotient [IsAlgClosed k] (hg : LocallyOfFiniteType g)
    (hP : IsPullback p q f g) (y : P) (hy : IsClosed ({q y} : Set Y)) :
    Function.Bijective ((Ideal.Quotient.mk (Ideal.map (q.stalkMap y).hom
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (q y))))).comp (p.stalkMap y).hom) := by
  haveI := isIso_fiberι_comp hg hP (q y) hy
  set a := q.asFiber y with ha
  set y' := q.fiberι (q y) a with hy'
  have hyy : y' = y := q.fiberι_asFiber y
  let Q : P → Prop := fun w => Function.Bijective ((Ideal.Quotient.mk (Ideal.map
    (q.stalkMap w).hom (IsLocalRing.maximalIdeal (Y.presheaf.stalk (q w))))).comp
      (p.stalkMap w).hom)
  have key : Q y' := by
    obtain ⟨e, he⟩ := quotientStalk_bridge q y
    have hcomp : ∀ r, e (Ideal.Quotient.mk _ ((p.stalkMap y').hom r)) =
        ((q.fiberι (q y) ≫ p).stalkMap a).hom r := by
      intro r
      rw [he, Scheme.Hom.stalkMap_comp]
      rfl
    have hiso : IsIso ((q.fiberι (q y) ≫ p).stalkMap a) :=
      ((isIso_iff_isIso_stalkMap (q.fiberι (q y) ≫ p)).mp ‹_›).2 a
    have hb : Function.Bijective ((q.fiberι (q y) ≫ p).stalkMap a).hom :=
      (ConcreteCategory.isIso_iff_bijective _).mp hiso
    have h2 : Function.Bijective (e ∘ (Ideal.Quotient.mk (Ideal.map
        (q.stalkMap y').hom (IsLocalRing.maximalIdeal (Y.presheaf.stalk (q y'))))).comp
          (p.stalkMap y').hom) := by
      have : (e ∘ (Ideal.Quotient.mk (Ideal.map
        (q.stalkMap y').hom (IsLocalRing.maximalIdeal (Y.presheaf.stalk (q y'))))).comp
          (p.stalkMap y').hom) = ((q.fiberι (q y) ≫ p).stalkMap a).hom := funext hcomp
      rw [this]; exact hb
    exact (Function.Bijective.of_comp_iff' e.bijective _).mp h2
  exact (congrArg Q hyy).mp key

theorem isRSP_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (e : A ≃+* B) {n : ℕ} {z : Fin n → A} (hz : IsRegularSystemOfParameters z) :
    IsRegularSystemOfParameters (fun i => e (z i)) := by
  refine ⟨?_, ?_⟩
  · have h : Ideal.map (e : A →+* B) (IsLocalRing.maximalIdeal A) =
        IsLocalRing.maximalIdeal B := by
      apply IsLocalRing.eq_maximalIdeal
      exact Ideal.map_isMaximal_of_equiv e
    rw [← h, ← hz.1, Ideal.map_span, ← Set.range_comp]
    rfl
  · rw [← ringKrullDim_eq_of_ringEquiv e]; exact hz.2

theorem flat_of_field {Z : Scheme.{u}} (s : Z ⟶ Spec (.of k)) : Flat s := by
  infer_instance

/-- Regular systems of parameters of `𝒪_{Y,q y}` and `𝒪_{X,p y}` concatenate to a regular system
of parameters of `𝒪_{P,y}` at a point of `P = X ×_k Y` over a closed point of `Y`. -/
theorem isRSP_append_stalk [IsAlgClosed k] (hf : LocallyOfFiniteType f)
    (hg : LocallyOfFiniteType g) (hP : IsPullback p q f g) (y : P)
    (hy : IsClosed ({q y} : Set Y)) {n₁ n₂ : ℕ} {z₁ : Fin n₁ → X.presheaf.stalk (p y)}
    {z₂ : Fin n₂ → Y.presheaf.stalk (q y)} (h₁ : IsRegularSystemOfParameters z₁)
    (h₂ : IsRegularSystemOfParameters z₂) :
    IsRegularSystemOfParameters (Fin.append (fun i => (q.stalkMap y).hom (z₂ i))
      (fun i => (p.stalkMap y).hom (z₁ i))) := by
  have hK := bijective_stalk_quotient hg hP y hy
  haveI : LocallyOfFiniteType p :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hP.flip hg
  haveI : LocallyOfFiniteType q :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hP hf
  haveI : LocallyOfFiniteType (p ≫ f) := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (p ≫ f)
  haveI : Flat f := flat_of_field f
  haveI : Flat q := MorphismProperty.of_isPullback (P := @Flat) hP ‹_›
  letI : Algebra (Y.presheaf.stalk (q y)) (P.presheaf.stalk y) := (q.stalkMap y).hom.toAlgebra
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (q y)) (P.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (q.stalkMap y).hom)
  haveI : Module.Flat (Y.presheaf.stalk (q y)) (P.presheaf.stalk y) := Flat.stalkMap q y
  haveI hloc : IsLocalRing (ClosedFibre (Y.presheaf.stalk (q y)) (P.presheaf.stalk y)) :=
    inferInstance
  let φ : X.presheaf.stalk (p y) →+*
      ClosedFibre (Y.presheaf.stalk (q y)) (P.presheaf.stalk y) :=
    (Ideal.Quotient.mk _).comp (p.stalkMap y).hom
  let e := RingEquiv.ofBijective φ hK
  have hb := @isRSP_map_ringEquiv _ _ _ _ _ hloc e _ _ h₁
  exact MMP.Flips.ResolutionInputs.isRegularSystemOfParameters_append_of_flat
    (A := Y.presheaf.stalk (q y)) (B := P.presheaf.stalk y) h₂ (bbar := fun i => e (z₁ i)) hb
    (b := fun i => (p.stalkMap y).hom (z₁ i)) rfl

theorem fin_castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
  omega


end PullbackVariety

end Helpers_lem_tsr_tor_snc_product
