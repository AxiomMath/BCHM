module

public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Variety.ProductAlgClosed
public import MMP.AlgebraicGeometry.Dimension.VarietyDimensionFormula
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Singularities.Snc.Basic
public import MMP.RingTheory.RegularLocalRing.FlatRegularParameters
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegree
public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.ClosedImmersion

/-!
# Products of snc pairs

Let `(B₁, D₁ = ∑_{i ∈ I₁} D_{1,i})` and `(B₂, D₂ = ∑_{i ∈ I₂} D_{2,i})` be snc pairs over an
algebraically closed field `k`, and `pr₁ : B₁ ×_k B₂ ⟶ B₁`, `pr₂ : B₁ ×_k B₂ ⟶ B₂` the
projections. For every component `D` of `D₁` the closed subscheme `pr₁⁻¹(D) = D ×_k B₂` is a
prime divisor of `B₁ ×_k B₂`, and for every component `D` of `D₂` the closed subscheme
`pr₂⁻¹(D) = B₁ ×_k D` is a prime divisor of `B₁ ×_k B₂`; the product `B₁ ×_k B₂`, with the
divisor `∑_{i ∈ I₁} D_{1,i} × B₂ + ∑_{i ∈ I₂} B₁ × D_{2,i}`, is an snc pair.

## Main results

* `IsSNCPair.prod`: the product of two snc pairs is an snc pair.

## Implementation notes

The prime divisor `D × B₂` is described through its ideal sheaf: it is the prime divisor whose
ideal sheaf is the pull-back `Scheme.IdealSheafData.comap` of the ideal sheaf of `D` along the
first projection, i.e. the scheme-theoretic preimage `pr₁⁻¹(D)`. A prime divisor is determined
by its ideal sheaf, so each component `D × B₂` is determined uniquely; `IsSNCPair.prod`
asserts that the preimages `pr₁⁻¹(D)` and `pr₂⁻¹(D)` are prime divisors and that the reduced
divisor they form is snc.

The base field `k` is any algebraically closed field, not only `ℂ` as in [AbramovichKaru2000].
Algebraic closedness cannot be dropped: `Spec ℚ(i)` is a smooth variety over `ℚ` whose square is
not integral.

`IsSNCPair.prod` is proved for an arbitrary cartesian square `P = X ×_k Y`. The preimage
`pr⁻¹(E)` of a prime divisor `E` of the variety `X` is a prime divisor because `pr⁻¹(E) ≅ E ×_k Y`
is a variety, of dimension `dim E + dim Y = dim P - 1`. At a closed point `y` of `P` the fibre of
the second projection over the rational point `pr₂(y)` is isomorphic to `X`, so the closed fibre of
`𝒪_{Y,pr₂(y)} → 𝒪_{P,y}` is isomorphic to `𝒪_{X,pr₁(y)}`; regular systems of parameters of
`𝒪_{X,pr₁(y)}` and `𝒪_{Y,pr₂(y)}` therefore concatenate to a regular system of parameters of
`𝒪_{P,y}`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AbramovichKaru2000]
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

section PullbackVariety

variable {k : Type u} [Field k] {X Y P : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {g : Y ⟶ Spec (.of k)} {p : P ⟶ X} {q : P ⟶ Y}

private theorem isVariety_of_isPullback [IsAlgClosed k] (hP : IsPullback p q f g)
    [AlgebraicGeometry.IsVariety k f] [AlgebraicGeometry.IsVariety k g] :
    AlgebraicGeometry.IsVariety k (p ≫ f) := by
  have hv := isVariety_pullback_of_isAlgClosed k f g
  let e := hP.isoPullback
  have h : p ≫ f = e.hom ≫ (pullback.fst f g ≫ f) := by
    rw [← Category.assoc, hP.isoPullback_hom_fst]
  rw [h]
  have : AlgebraicGeometry.IsIntegral (pullback f g) := hv.toIsIntegral
  have : Nonempty P := ⟨e.inv (Classical.arbitrary _)⟩
  have : AlgebraicGeometry.IsIntegral P := isIntegral_of_isOpenImmersion e.hom
  exact ⟨⟩

private theorem topologicalKrullDim_closure_genericPoint {T S : Scheme.{u}} (i : T ⟶ S)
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

private theorem codimension_closure_genericPoint_eq_one_iff {S T : Scheme.{u}}
    (s : S ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral S] [LocallyOfFiniteType s]
    (i : T ⟶ S) [IsClosedImmersion i] [AlgebraicGeometry.IsIntegral T] :
    codimension (TopologicalSpace.IrreducibleCloseds.closureSingleton (i (genericPoint T))) = 1 ↔
      topologicalKrullDim T + 1 = topologicalKrullDim S := by
  have h := dimension_formula_of_isGenericPoint s
    (W := TopologicalSpace.IrreducibleCloseds.closureSingleton (i (genericPoint T)))
    (η := i (genericPoint T)) rfl
  rw [h.2.2.2.1, h.2.2.2.2]
  change topologicalKrullDim (closure {i (genericPoint T)} : Set S) + 1 = _ ↔ _
  rw [topologicalKrullDim_closure_genericPoint i]

private theorem isPullback_comap (hP : IsPullback p q f g) (I : X.IdealSheafData) :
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

private theorem isVariety_subscheme [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    (E : AlgebraicGeometry.PrimeDivisor X) :
    AlgebraicGeometry.IsVariety k (E.idealSheaf.subschemeι ≫ f) := by
  haveI := E.integral
  exact ⟨⟩

private theorem comap_structure_eq (I : X.IdealSheafData) :
    (I.comap p).subschemeι ≫ p ≫ f =
      ((I.comapIso p).hom ≫ pullback.snd p I.subschemeι) ≫ I.subschemeι ≫ f := by
  rw [← Scheme.IdealSheafData.comapIso_hom_fst I p]
  simp only [Category.assoc]
  rw [← Category.assoc (pullback.fst p I.subschemeι), pullback.condition]
  simp only [Category.assoc]

private theorem isVariety_comap [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g)
    (E : AlgebraicGeometry.PrimeDivisor X) :
    AlgebraicGeometry.IsVariety k ((E.idealSheaf.comap p).subschemeι ≫ p ≫ f) := by
  haveI := isVariety_subscheme (f := f) E
  rw [comap_structure_eq]
  exact isVariety_of_isPullback (isPullback_comap hP E.idealSheaf)

private theorem topologicalKrullDim_comap [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g)
    (E : AlgebraicGeometry.PrimeDivisor X) :
    topologicalKrullDim (E.idealSheaf.comap p).subscheme =
      topologicalKrullDim E.idealSheaf.subscheme + topologicalKrullDim Y := by
  haveI := isVariety_subscheme (f := f) E
  have hW := isPullback_comap hP E.idealSheaf
  rw [← topologicalKrullDim_pullback_of_isVariety k (E.idealSheaf.subschemeι ≫ f) g]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso hW.isoPullback).isHomeomorph

private theorem topologicalKrullDim_isPullback [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g) :
    topologicalKrullDim P = topologicalKrullDim X + topologicalKrullDim Y := by
  rw [← topologicalKrullDim_pullback_of_isVariety k f g]
  exact IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso hP.isoPullback).isHomeomorph

/-- The prime divisor `pr⁻¹(E)` of a fibre product `P = X ×_k Y`, for a prime divisor `E` of
the variety `X`. -/
private noncomputable def comapPrimeDivisor [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g)
    (E : AlgebraicGeometry.PrimeDivisor X) : AlgebraicGeometry.PrimeDivisor P where
  idealSheaf := E.idealSheaf.comap p
  integral := (isVariety_comap hP E).toIsIntegral
  codimension_one := by
    haveI hi := (isVariety_comap hP E).toIsIntegral
    haveI hvP := isVariety_of_isPullback hP
    haveI := hvP.toIsIntegral
    haveI := E.integral
    haveI := (isVariety_comap hP E).toLocallyOfFiniteType
    haveI hvX : AlgebraicGeometry.IsVariety k f := inferInstance
    haveI := hvX.toIsIntegral
    rw [codimension_closure_genericPoint_eq_one_iff (p ≫ f) (E.idealSheaf.comap p).subschemeι,
      topologicalKrullDim_comap hP E, topologicalKrullDim_isPullback hP]
    have := (codimension_closure_genericPoint_eq_one_iff f E.idealSheaf.subschemeι).mp
      E.codimension_one
    rw [← this, add_right_comm]

private theorem comapPrimeDivisor_idealSheaf [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g)
    (E : AlgebraicGeometry.PrimeDivisor X) :
    (comapPrimeDivisor hP E).idealSheaf = E.idealSheaf.comap p := rfl

private theorem lfp_of_isVariety {Z : Scheme.{u}} {s : Z ⟶ Spec (.of k)}
    [AlgebraicGeometry.IsVariety k s] : LocallyOfFinitePresentation s :=
  (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := s)).mpr inferInstance

private theorem isSmoothScheme_comap [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g) (hg : IsSmoothScheme g)
    (E : AlgebraicGeometry.PrimeDivisor X) (hE : IsSmoothScheme (E.idealSheaf.subschemeι ≫ f)) :
    IsSmoothScheme ((E.idealSheaf.comap p).subschemeι ≫ p ≫ f) := by
  haveI := isVariety_subscheme (f := f) E
  haveI := isVariety_comap hP E
  haveI := lfp_of_isVariety (s := E.idealSheaf.subschemeι ≫ f)
  haveI := lfp_of_isVariety (s := g)
  haveI := lfp_of_isVariety (s := (E.idealSheaf.comap p).subschemeι ≫ p ≫ f)
  rw [isSmoothScheme_iff] at hE hg ⊢
  have h1 : Smooth ((E.idealSheaf.comapIso p).hom ≫ pullback.snd p E.idealSheaf.subschemeι) :=
    MorphismProperty.of_isPullback (P := @Smooth) (isPullback_comap hP E.idealSheaf).flip hg
  rw [comap_structure_eq]
  infer_instance

private theorem support_comapPrimeDivisor [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g)
    (E : AlgebraicGeometry.PrimeDivisor X) :
    (comapPrimeDivisor hP E).support = p ⁻¹' E.support := by
  ext y
  simp only [AlgebraicGeometry.PrimeDivisor.support, comapPrimeDivisor,
    Scheme.IdealSheafData.support_comap]
  rfl

private theorem exists_point_of_isPullback (hP : IsPullback p q f g) (x : X) (y : Y) :
    ∃ z : P, p z = x ∧ q z = y := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x
    y (Subsingleton.elim _ _)
  refine ⟨hP.isoPullback.inv z, ?_, ?_⟩
  · have h1 := congrArg (fun φ : _ ⟶ X => φ (hP.isoPullback.inv z)) hP.isoPullback_hom_fst
    have h2 : hP.isoPullback.hom (hP.isoPullback.inv z) = z := by
      rw [← Scheme.Hom.comp_apply]
      simp
    simp only [Scheme.Hom.comp_apply, h2] at h1
    rw [← h1, hz1]
  · have h1 := congrArg (fun φ : _ ⟶ Y => φ (hP.isoPullback.inv z)) hP.isoPullback_hom_snd
    have h2 : hP.isoPullback.hom (hP.isoPullback.inv z) = z := by
      rw [← Scheme.Hom.comp_apply]
      simp
    simp only [Scheme.Hom.comp_apply, h2] at h1
    rw [← h1, hz2]

private theorem surjective_of_isPullback (hP : IsPullback p q f g) [Nonempty Y] :
    Function.Surjective p := by
  intro x
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨z, hz, -⟩ := exists_point_of_isPullback hP x y
  exact ⟨z, hz⟩

private theorem eq_of_support_eq {E E' : AlgebraicGeometry.PrimeDivisor X}
    (h : E.support = E'.support) : E = E' := by
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  exact (inseparable_iff_closure_eq.mpr h).eq

private theorem support_ne_univ (E : AlgebraicGeometry.PrimeDivisor X) :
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

private theorem comapPrimeDivisor_injective [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g) :
    Function.Injective (comapPrimeDivisor hP) := by
  intro E E' h
  apply eq_of_support_eq
  have h' := congrArg AlgebraicGeometry.PrimeDivisor.support h
  rw [support_comapPrimeDivisor, support_comapPrimeDivisor] at h'
  haveI : Nonempty Y := (inferInstance : AlgebraicGeometry.IsVariety k g).toIsIntegral.nonempty
  exact (surjective_of_isPullback hP).preimage_injective h'

private theorem comapPrimeDivisor_ne_flip [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g)
    (E : AlgebraicGeometry.PrimeDivisor X) (E' : AlgebraicGeometry.PrimeDivisor Y) :
    comapPrimeDivisor hP E ≠ comapPrimeDivisor hP.flip E' := by
  intro h
  have h' := congrArg AlgebraicGeometry.PrimeDivisor.support h
  rw [support_comapPrimeDivisor, support_comapPrimeDivisor] at h'
  obtain ⟨x, hx⟩ : ∃ x, x ∉ E.support := by
    by_contra hc
    push Not at hc
    exact support_ne_univ E (Set.eq_univ_of_forall hc)
  have hy : E'.genericPoint ∈ E'.support := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  obtain ⟨z, hz1, hz2⟩ := exists_point_of_isPullback hP x E'.genericPoint
  have hz : z ∈ q ⁻¹' E'.support := by simpa [hz2] using hy
  rw [← h'] at hz
  exact hx (hz1 ▸ hz)

/-- At a closed point `x` of a variety over an algebraically closed field, the composite
`Spec κ(x) ⟶ Y ⟶ Spec k` is an isomorphism. -/
private theorem isIso_fromSpecResidueField_comp [IsAlgClosed k] (hg : LocallyOfFiniteType g)
    (x : Y) (hx : IsClosed ({x} : Set Y)) : IsIso (Y.fromSpecResidueField x ≫ g) := by
  rw [← SpecMap_residueFieldIsoBase_inv g x hx]
  infer_instance

private theorem isPullback_fiber [IsAlgClosed k] (hP : IsPullback p q f g) (x : Y) :
    IsPullback (q.fiberι x ≫ p) (q.fiberToSpecResidueField x) f (Y.fromSpecResidueField x ≫ g) :=
  (IsPullback.of_hasPullback q (Y.fromSpecResidueField x)).paste_horiz hP

private theorem isIso_fiberι_comp [IsAlgClosed k] (hg : LocallyOfFiniteType g)
    (hP : IsPullback p q f g) (x : Y) (hx : IsClosed ({x} : Set Y)) :
    IsIso (q.fiberι x ≫ p) := by
  haveI := isIso_fromSpecResidueField_comp (g := g) hg x hx
  exact (isPullback_fiber hP x).isIso_fst_of_isIso

/-- **The closed fibre of a product at a rational point.** Let `y` be a point of `P = X ×_k Y`
over a closed point `q y` of `Y`. The composite `𝒪_{X,p y} → 𝒪_{P,y} → 𝒪_{P,y} / 𝔪_{q y}𝒪_{P,y}`
is bijective. -/
private theorem bijective_stalk_quotient [IsAlgClosed k] (hg : LocallyOfFiniteType g)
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
      rw [this]
      exact hb
    exact (Function.Bijective.of_comp_iff' e.bijective _).mp h2
  exact (congrArg Q hyy).mp key

private theorem isRSP_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (e : A ≃+* B) {n : ℕ} {z : Fin n → A} (hz : IsRegularSystemOfParameters z) :
    IsRegularSystemOfParameters (fun i => e (z i)) := by
  refine ⟨?_, ?_⟩
  · have h : Ideal.map (e : A →+* B) (IsLocalRing.maximalIdeal A) =
        IsLocalRing.maximalIdeal B :=
      IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)
    rw [← h, ← hz.1, Ideal.map_span, ← Set.range_comp]
    rfl
  · rw [← ringKrullDim_eq_of_ringEquiv e]
    exact hz.2

/-- Regular systems of parameters of `𝒪_{Y,q y}` and `𝒪_{X,p y}` concatenate to a regular system
of parameters of `𝒪_{P,y}` at a point of `P = X ×_k Y` over a closed point of `Y`. -/
private theorem isRSP_append_stalk [IsAlgClosed k] (hf : LocallyOfFiniteType f)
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
  haveI : Flat f := inferInstance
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

private theorem fin_castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
  omega

private theorem stalk_comapPrimeDivisor_eq_span [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g)
    {E : AlgebraicGeometry.PrimeDivisor X} {T : AlgebraicGeometry.PrimeDivisor P}
    (hET : comapPrimeDivisor hP E = T) {y : P} {z : X.presheaf.stalk (p y)}
    (hI : IdealSheafData.stalk E.idealSheaf (p y) = Ideal.span {z}) :
    IdealSheafData.stalk T.idealSheaf y = Ideal.span {(p.stalkMap y).hom z} := by
  subst hET
  simp only [comapPrimeDivisor_idealSheaf]
  rw [IdealSheafData.stalk_comap, hI, Ideal.map_span, Set.image_singleton]

private theorem exists_subtype_of_comapPrimeDivisor [IsAlgClosed k]
    [AlgebraicGeometry.IsVariety k f] [AlgebraicGeometry.IsVariety k g]
    (hP : IsPullback p q f g) {D₁ : Divisor X} {y : P} {T : AlgebraicGeometry.PrimeDivisor P}
    (hy : y ∈ T.support) (h : ∃ E ∈ D₁.support, comapPrimeDivisor hP E = T) :
    ∃ E : {E : AlgebraicGeometry.PrimeDivisor X // E ∈ D₁.support ∧ p y ∈ E.support},
      comapPrimeDivisor hP E.1 = T := by
  obtain ⟨E, hE, rfl⟩ := h
  rw [support_comapPrimeDivisor] at hy
  exact ⟨⟨E, hE, hy⟩, rfl⟩

private theorem mem_support_reducedDivisorOf {Z : Scheme.{u}}
    (S : Finset (Mori.PrimeDivisor Z)) (T : Mori.PrimeDivisor Z) :
    T ∈ (MMP.Intersection.reducedDivisorOf S).support ↔ T ∈ S := by
  classical
  rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply,
    MMP.Intersection.coeff_reducedDivisorOf]
  split_ifs with h <;> simp [h]

/-- **Transversality at closed points of a product.** The components of a divisor on
`P = X ×_k Y` that are preimages of components of snc divisors `D₁` on `X` and `D₂` on `Y` are
cut out, at a closed point `y`, by members of a regular system of parameters of `𝒪_{P,y}`. -/
private theorem exists_regularSystem_sum [IsAlgClosed k] [AlgebraicGeometry.IsVariety k f]
    [AlgebraicGeometry.IsVariety k g] (hP : IsPullback p q f g) {D₁ : Divisor X}
    {D₂ : Divisor Y} (hD₁ : MMP.Flips.IsSNCDivisor f D₁) (hD₂ : MMP.Flips.IsSNCDivisor g D₂)
    (D : Divisor P) (hsupp : ∀ T, T ∈ D.support ↔
      ((∃ E ∈ D₁.support, comapPrimeDivisor hP E = T) ∨
        (∃ E ∈ D₂.support, comapPrimeDivisor hP.flip E = T)))
    (y : P) (hy : IsClosed ({y} : Set P)) :
    ∃ (n : ℕ) (z : Fin n → P.presheaf.stalk y)
      (j : {T : AlgebraicGeometry.PrimeDivisor P // T ∈ D.support ∧ y ∈ T.support} → Fin n),
      IsRegularSystemOfParameters z ∧ Function.Injective j ∧
        ∀ T, IdealSheafData.stalk T.1.idealSheaf y = Ideal.span {z (j T)} := by
  classical
  haveI hvf : LocallyOfFiniteType f := inferInstance
  haveI hvg : LocallyOfFiniteType g := inferInstance
  haveI : LocallyOfFiniteType p :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hP.flip hvg
  haveI : LocallyOfFiniteType (p ≫ f) := inferInstance
  have hp : IsClosed ({p y} : Set X) :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (p ≫ f) f p rfl y hy
  have hq : IsClosed ({q y} : Set Y) :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (p ≫ f) g q hP.w.symm y hy
  obtain ⟨n₁, z₁, j₁, hz₁, hj₁, hI₁⟩ := hD₁.2.2 (p y) hp
  obtain ⟨n₂, z₂, j₂, hz₂, hj₂, hI₂⟩ := hD₂.2.2 (q y) hq
  let S₁ : AlgebraicGeometry.PrimeDivisor P → Prop :=
    fun T => ∃ E ∈ D₁.support, comapPrimeDivisor hP E = T
  let S₂ : AlgebraicGeometry.PrimeDivisor P → Prop :=
    fun T => ∃ E ∈ D₂.support, comapPrimeDivisor hP.flip E = T
  have h1 : ∀ T : {T : AlgebraicGeometry.PrimeDivisor P // T ∈ D.support ∧ y ∈ T.support},
      S₁ T.1 → ∃ E : {E : AlgebraicGeometry.PrimeDivisor X // E ∈ D₁.support ∧ p y ∈ E.support},
        comapPrimeDivisor hP E.1 = T.1 := fun T h =>
    exists_subtype_of_comapPrimeDivisor (D₁ := D₁) hP T.2.2 h
  have h2 : ∀ T : {T : AlgebraicGeometry.PrimeDivisor P // T ∈ D.support ∧ y ∈ T.support},
      S₂ T.1 → ∃ E : {E : AlgebraicGeometry.PrimeDivisor Y // E ∈ D₂.support ∧ q y ∈ E.support},
        comapPrimeDivisor hP.flip E.1 = T.1 := fun T h =>
    exists_subtype_of_comapPrimeDivisor (D₁ := D₂) hP.flip T.2.2 h
  choose e1 he1 using h1
  choose e2 he2 using h2
  have hT : ∀ T : {T : AlgebraicGeometry.PrimeDivisor P // T ∈ D.support ∧ y ∈ T.support},
      S₁ T.1 ∨ S₂ T.1 := fun T => (hsupp T.1).mp T.2.1
  let j : {T : AlgebraicGeometry.PrimeDivisor P // T ∈ D.support ∧ y ∈ T.support} →
      Fin (n₂ + n₁) := fun T =>
    if h : S₁ T.1 then Fin.natAdd n₂ (j₁ (e1 T h))
    else Fin.castAdd n₁ (j₂ (e2 T ((hT T).resolve_left h)))
  refine ⟨n₂ + n₁, Fin.append (fun i => (q.stalkMap y).hom (z₂ i))
    (fun i => (p.stalkMap y).hom (z₁ i)), j,
    isRSP_append_stalk hvf hvg hP y hq hz₁ hz₂, ?_, ?_⟩
  · intro T T' hTT'
    by_cases h : S₁ T.1 <;> by_cases h' : S₁ T'.1
    · simp only [j, dif_pos h, dif_pos h'] at hTT'
      have := hj₁ (Fin.natAdd_injective _ _ hTT')
      apply Subtype.ext
      rw [← he1 T h, ← he1 T' h', this]
    · simp only [j, dif_pos h, dif_neg h'] at hTT'
      exact absurd hTT'.symm (fin_castAdd_ne_natAdd _ _)
    · simp only [j, dif_neg h, dif_pos h'] at hTT'
      exact absurd hTT' (fin_castAdd_ne_natAdd _ _)
    · simp only [j, dif_neg h, dif_neg h'] at hTT'
      have := hj₂ (Fin.castAdd_injective _ _ hTT')
      apply Subtype.ext
      rw [← he2 T ((hT T).resolve_left h), ← he2 T' ((hT T').resolve_left h'), this]
  · intro T
    by_cases h : S₁ T.1
    · simp only [j, dif_pos h, Fin.append_right]
      exact stalk_comapPrimeDivisor_eq_span hP (he1 T h) (hI₁ (e1 T h))
    · simp only [j, dif_neg h, Fin.append_left]
      exact stalk_comapPrimeDivisor_eq_span hP.flip (he2 T ((hT T).resolve_left h))
        (hI₂ (e2 T ((hT T).resolve_left h)))

end PullbackVariety

/-- The product of two snc pairs is an snc pair: if `(B₁, D₁)` and `(B₂, D₂)` are snc pairs over
an algebraically closed field `k`, then for each component `E` of `D₁` the preimage
`pr₁⁻¹(E) = E × B₂` is a prime divisor of `B₁ ×_k B₂`, likewise `pr₂⁻¹(E) = B₁ × E` for each
component `E` of `D₂`, and `(B₁ ×_k B₂, ∑ E × B₂ + ∑ B₁ × E)` is an snc pair. -/
@[mmp "lem_tsr_tor_snc_product"]
public theorem IsSNCPair.prod {k : Type u} [Field k] [IsAlgClosed k] {B₁ B₂ : Scheme.{u}}
    {s₁ : B₁ ⟶ Spec (.of k)} {s₂ : B₂ ⟶ Spec (.of k)} {D₁ : Divisor B₁} {D₂ : Divisor B₂}
    (h₁ : IsSNCPair s₁ D₁) (h₂ : IsSNCPair s₂ D₂) :
    ∃ (E₁ : Mori.PrimeDivisor B₁ → Mori.PrimeDivisor (pullback s₁ s₂))
      (E₂ : Mori.PrimeDivisor B₂ → Mori.PrimeDivisor (pullback s₁ s₂)),
      (∀ E ∈ D₁.support, (E₁ E).idealSheaf = E.idealSheaf.comap (pullback.fst s₁ s₂)) ∧
      (∀ E ∈ D₂.support, (E₂ E).idealSheaf = E.idealSheaf.comap (pullback.snd s₁ s₂)) ∧
      IsSNCPair (pullback.fst s₁ s₂ ≫ s₁)
        ((∑ E ∈ D₁.support, Finsupp.single (E₁ E) 1) +
          ∑ E ∈ D₂.support, Finsupp.single (E₂ E) 1) := by
  classical
  haveI hv₁ := h₁.isVariety
  haveI hv₂ := h₂.isVariety
  have hP : IsPullback (pullback.fst s₁ s₂) (pullback.snd s₁ s₂) s₁ s₂ :=
    IsPullback.of_hasPullback s₁ s₂
  refine ⟨comapPrimeDivisor hP, comapPrimeDivisor hP.flip, fun E _ => rfl, fun E _ => rfl, ?_⟩
  have hv : AlgebraicGeometry.IsVariety k (pullback.fst s₁ s₂ ≫ s₁) := isVariety_of_isPullback hP
  haveI : LocallyOfFinitePresentation s₁ := lfp_of_isVariety (s := s₁)
  haveI : LocallyOfFinitePresentation s₂ := lfp_of_isVariety (s := s₂)
  have hsm₁ : Smooth s₁ := (isSmoothScheme_iff _).mp h₁.isSmoothScheme
  have hsm₂ : Smooth s₂ := (isSmoothScheme_iff _).mp h₂.isSmoothScheme
  refine ⟨hv, ?_, ?_⟩
  · haveI := lfp_of_isVariety (s := pullback.fst s₁ s₂ ≫ s₁)
    rw [isSmoothScheme_iff]
    haveI : Smooth (pullback.fst s₁ s₂) :=
      MorphismProperty.of_isPullback (P := @Smooth) hP.flip hsm₂
    infer_instance
  · have hdisj : Disjoint (D₁.support.image (comapPrimeDivisor hP))
        (D₂.support.image (comapPrimeDivisor hP.flip)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨E, -, rfl⟩ := Finset.mem_image.mp hT1
      obtain ⟨E', -, h⟩ := Finset.mem_image.mp hT2
      exact comapPrimeDivisor_ne_flip hP E E' h.symm
    have hD : (∑ E ∈ D₁.support, Finsupp.single (comapPrimeDivisor hP E) (1 : ℤ)) +
        ∑ E ∈ D₂.support, Finsupp.single (comapPrimeDivisor hP.flip E) (1 : ℤ) =
        MMP.Intersection.reducedDivisorOf (D₁.support.image (comapPrimeDivisor hP) ∪
          D₂.support.image (comapPrimeDivisor hP.flip)) := by
      unfold MMP.Intersection.reducedDivisorOf
      rw [Finset.sum_union hdisj,
        Finset.sum_image (comapPrimeDivisor_injective hP).injOn,
        Finset.sum_image (comapPrimeDivisor_injective hP.flip).injOn]
    rw [hD]
    have hmem : ∀ T, T ∈ (MMP.Intersection.reducedDivisorOf (D₁.support.image
        (comapPrimeDivisor hP) ∪ D₂.support.image (comapPrimeDivisor hP.flip))).support ↔
        ((∃ E ∈ D₁.support, comapPrimeDivisor hP E = T) ∨
          (∃ E ∈ D₂.support, comapPrimeDivisor hP.flip E = T)) := by
      intro T
      rw [mem_support_reducedDivisorOf]
      simp only [Finset.mem_union, Finset.mem_image]
    refine ⟨fun E => ?_, fun T hT => ?_, fun y hy => ?_⟩
    · rw [MMP.Intersection.coeff_reducedDivisorOf]
      split_ifs <;> simp
    · rcases (hmem T).mp hT with ⟨E, hE, rfl⟩ | ⟨E, hE, rfl⟩
      · exact isSmoothScheme_comap hP h₂.isSmoothScheme E (h₁.isSNCDivisor.2.1 E hE)
      · have := isSmoothScheme_comap hP.flip h₁.isSmoothScheme E (h₂.isSNCDivisor.2.1 E hE)
        rwa [← hP.w] at this
    · exact exists_regularSystem_sum hP h₁.isSNCDivisor h₂.isSNCDivisor _ hmem y hy

end MMP
