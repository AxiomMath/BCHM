module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence
public import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Proper
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.AffineFiniteType

/-!
# Finiteness of normalized blow-ups, log smooth schemes and toroidal models

Let `Y` be a scheme of finite type over a field `k`, `J` an ideal sheaf on `Y`,
`μ : Bl_J Y ⟶ Y` the blow-up of `J` and `ν : Y' ⟶ Bl_J Y` its normalization. Then `Bl_J Y` and
`Y'` are of finite type over `k`, `ν` is finite, every open subset of `Bl_J Y` has finitely many
irreducible components, and every scheme étale over `Y` or over `Y'` is locally of finite type
over `k`. Over an algebraically closed field, the closed points of a scheme locally of
finite type over `k` are exactly its `k`-points.

Let `B` be a scheme locally of finite type over `k` with a divisor `D_B`. If `S` is an affine
scheme with a morphism `f : S ⟶ B` and an ideal sheaf `D_S` such that `(S, D_S)` is log smooth
over `(B, D_B)` along `f`, then `S` is of finite type over `k`. For an affine open `V` of `B`, a
morphism `u : V ⟶ 𝔸^r`, a finitely generated monoid `Q` with a homomorphism `θ : ℕ^r → Q`, the
monoid scheme `𝔸_Q = Spec k[Q]` and `m : ℕ`, the model `V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is affine and
locally of finite type over `k`.

## Main results

* `finiteType_normalizedBlowUp_and_models`: `Bl_J Y` and `Y'` are of finite type over `k`, `ν` is
  finite, closed points over an algebraically closed field are `k`-points, affine log smooth
  `B`-schemes are of finite type over `k`, and the models `V ×_{𝔸^r} 𝔸_Q × 𝔸^m` are affine and
  locally of finite type over `k`.

## Implementation notes

* A scheme of finite type over `k` is a morphism `s : Y ⟶ Spec k` which is
  `AlgebraicGeometry.LocallyOfFiniteType` and `AlgebraicGeometry.QuasiCompact`.
  Abramovich–Temkin take `Y` affine and `J ⊆ 𝒪(Y)`; here `Y` is any quasi-compact scheme and
  `J : Y.IdealSheafData` any ideal sheaf (an ideal of `𝒪(Y)` gives one through
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop`).
* The blow-up is `AlgebraicGeometry.blowUp J` with `AlgebraicGeometry.blowUpToBase J`; the
  normalization `AlgebraicGeometry.Scheme.normalization` takes as argument a proof that the
  quasi-compact opens of `Bl_J Y` have finitely many irreducible components, which is the second
  conjunct of `finiteType_normalizedBlowUp_and_models`.
* A `k`-point of `X` is a section `a : Spec k ⟶ X` of the structure morphism, and its point is
  the image of the closed point of `Spec k`.
* For the log smooth case `B` is assumed locally of finite type over `k` (in Abramovich–Temkin
  the SNC base is a quasi-projective variety). For the model, `u : V ⟶ 𝔸^r` is any morphism and
  the model maps to `B` through the projection `V ×_{𝔸^r} 𝔸_Q × 𝔸^m ⟶ V ⊆ B`. Only `V` affine,
  `B` locally of finite type over `k` and `Q` finitely generated are used, so the condition that
  `(V, u)` is a base chart of `(B, D_B)` and the toric hypotheses on `Q` and `θ` are omitted.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*]
* [Stacks Project, Tag 00FV](https://stacks.math.columbia.edu/tag/00FV)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

private theorem finiteType_part1 (k : Type u) [Field k] {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] (J : Y.IdealSheafData) :
      (LocallyOfFiniteType (blowUpToBase J ≫ s) ∧ QuasiCompact (blowUpToBase J ≫ s)) ∧
      (∀ U : (blowUp J).Opens, (irreducibleComponents U).Finite) ∧
      (∀ hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
          (irreducibleComponents U).Finite,
        IsFinite ((blowUp J).normalization hX) ∧
        LocallyOfFiniteType ((blowUp J).normalization hX ≫ blowUpToBase J ≫ s) ∧
        QuasiCompact ((blowUp J).normalization hX ≫ blowUpToBase J ≫ s) ∧
        ∀ {U : Scheme.{u}} (g : U ⟶ (blowUp J).normalizationScheme hX) [Etale g],
          LocallyOfFiniteType (g ≫ (blowUp J).normalization hX ≫ blowUpToBase J ≫ s)) ∧
      ∀ {U : Scheme.{u}} (g : U ⟶ Y) [Etale g], LocallyOfFiniteType (g ≫ s) := by
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian s
  have hμ : IsProper (blowUpToBase J) := isProper_blowUpToBase J
  haveI : LocallyOfFiniteType (blowUpToBase J ≫ s) := inferInstance
  haveI : QuasiCompact (blowUpToBase J ≫ s) := inferInstance
  refine ⟨⟨inferInstance, inferInstance⟩, ?_, ?_, fun g _ => inferInstance⟩
  · haveI : IsLocallyNoetherian (blowUp J) :=
      LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase J ≫ s)
    haveI : CompactSpace (blowUp J) :=
      QuasiCompact.compactSpace_of_compactSpace (blowUpToBase J ≫ s)
    haveI : AlgebraicGeometry.IsNoetherian (blowUp J) := {}
    intro U
    haveI : TopologicalSpace.NoetherianSpace U :=
      TopologicalSpace.NoetherianSpace.set (U : Set (blowUp J))
    exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  · intro hX
    have hfin : IsFinite ((blowUp J).normalization hX) :=
      (normalization_structure_of_locallyOfFiniteType k (blowUpToBase J ≫ s) hX).2.1
    haveI := hfin
    refine ⟨hfin, inferInstance, inferInstance, fun g _ => ?_⟩
    haveI : LocallyOfFiniteType ((blowUp J).normalization hX ≫ blowUpToBase J ≫ s) :=
      inferInstance
    infer_instance

private theorem exists_kPoint_of_isClosed_aux {k : Type u} [Field k] [IsAlgClosed k]
    {W : Scheme.{u}} (s : W ⟶ Spec (.of k)) [LocallyOfFiniteType s] (w : W)
    (hw : IsClosed ({w} : Set W)) :
    ∃ a : Spec (.of k) ⟶ W, a ≫ s = 𝟙 _ ∧ a (IsLocalRing.closedPoint k) = w := by
  have hbij := ((MMP.closedPoints_of_locallyOfFiniteType_field k).1 s w).1 hw
  haveI : IsIso (s.residueFieldMap w) := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  haveI : IsIso ((Spec (.of k)).fromSpecResidueField (s w)) := Flat.isIso_of_surjective_of_mono _
  have hcomp := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s w).symm
  haveI : IsIso (Spec.map (s.residueFieldMap w)) := inferInstance
  let ψ := Spec.map (s.residueFieldMap w) ≫ (Spec (.of k)).fromSpecResidueField (s w)
  haveI : IsIso ψ := inferInstance
  refine ⟨inv ψ ≫ W.fromSpecResidueField w, ?_, ?_⟩
  · rw [Category.assoc, hcomp]
    exact IsIso.inv_hom_id ψ
  · exact (Scheme.Hom.comp_apply (inv ψ) (W.fromSpecResidueField w) _).trans
      (Scheme.fromSpecResidueField_apply (x := w) _)

private theorem finiteType_part2 (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (x : X) :
      IsClosed ({x} : Set X) ↔
        ∃ a : Spec (.of k) ⟶ X, a ≫ s = 𝟙 _ ∧ a (IsLocalRing.closedPoint k) = x := by
  refine ⟨exists_kPoint_of_isClosed_aux s x, ?_⟩
  rintro ⟨a, ha, rfl⟩
  have hcp : IsClosed ({IsLocalRing.closedPoint k} : Set (Spec (.of k))) := by
    have : ({IsLocalRing.closedPoint k} : Set (Spec (.of k))) = Set.univ :=
      Set.eq_univ_of_forall fun y => Subsingleton.elim y _
    rw [this]; exact isClosed_univ
  haveI : LocallyOfFiniteType (𝟙 (Spec (.of k))) := inferInstance
  exact (closedPoints_of_locallyOfFiniteType_field k).2.2 (𝟙 _) s a ha _ hcp

private theorem finiteType_part3 {k : Type u} [Field k] {B S : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} [LocallyOfFiniteType sB] {DB : Mori.Divisor B} {f : S ⟶ B}
    {DS : S.IdealSheafData} [IsAffine S] (h : IsLogSmoothOver sB DB f DS) :
    LocallyOfFiniteType (f ≫ sB) ∧ QuasiCompact (f ≫ sB) := by
  have hft := h.finiteType_appTop
  rw [CommRingCat.hom_comp] at hft
  refine ⟨(HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).2
    (RingHom.FiniteType.of_comp_finiteType hft), ?_⟩
  haveI : CompactSpace S := inferInstance
  haveI : QuasiSeparatedSpace (Spec (.of k)) := inferInstance
  exact quasiCompact_of_compactSpace (f ≫ sB)

/-- **Finite type of normalized blow-ups and of the models.** Let `k` be a field.

1. If `s : Y ⟶ Spec k` is of finite type and `J` is an ideal sheaf on `Y`, then `Bl_J Y` is of
   finite type over `k`, every open subset of `Bl_J Y` has finitely many irreducible components,
   the normalization `ν : Y' ⟶ Bl_J Y` is finite, `Y'` is of finite type over `k`, and every
   scheme étale over `Y` or over `Y'` is locally of finite type over `k`.
2. If `k` is algebraically closed, a point of a scheme locally of finite type over `k` is closed
   iff it is the image of a `k`-point.
3. An affine log smooth `B`-scheme `(S, D_S, f)`, `B` locally of finite type over `k`, is of
   finite type over `k`.
4. For an affine open `V` of a scheme `B` locally of finite type over `k`, `u : V ⟶ 𝔸^r`, a
   finitely generated monoid `Q` and `θ : ℕ^r → Q`, the model `V ×_{𝔸^r} 𝔸_Q × 𝔸^m` is affine and
   locally of finite type over `k`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_finite_type"]
public theorem finiteType_normalizedBlowUp_and_models (k : Type u) [Field k] :
    -- 1. the normalized blow-up of a scheme of finite type over `k`
    (∀ {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
        (J : Y.IdealSheafData),
      -- `Bl_J Y` is of finite type over `k`
      (LocallyOfFiniteType (blowUpToBase J ≫ s) ∧ QuasiCompact (blowUpToBase J ≫ s)) ∧
      -- every open subset of `Bl_J Y` has finitely many irreducible components
      (∀ U : (blowUp J).Opens, (irreducibleComponents U).Finite) ∧
      -- `ν` is finite, `Y'` is of finite type over `k`, and so is everything étale over `Y'`
      (∀ hX : ∀ U : (blowUp J).Opens, IsCompact (U : Set (blowUp J)) →
          (irreducibleComponents U).Finite,
        IsFinite ((blowUp J).normalization hX) ∧
        LocallyOfFiniteType ((blowUp J).normalization hX ≫ blowUpToBase J ≫ s) ∧
        QuasiCompact ((blowUp J).normalization hX ≫ blowUpToBase J ≫ s) ∧
        ∀ {U : Scheme.{u}} (g : U ⟶ (blowUp J).normalizationScheme hX) [Etale g],
          LocallyOfFiniteType (g ≫ (blowUp J).normalization hX ≫ blowUpToBase J ≫ s)) ∧
      -- everything étale over `Y` is locally of finite type over `k`
      ∀ {U : Scheme.{u}} (g : U ⟶ Y) [Etale g], LocallyOfFiniteType (g ≫ s)) ∧
    -- 2. closed points are `k`-points
    (∀ [IsAlgClosed k] {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] (x : X),
      IsClosed ({x} : Set X) ↔
        ∃ a : Spec (.of k) ⟶ X, a ≫ s = 𝟙 _ ∧ a (IsLocalRing.closedPoint k) = x) ∧
    -- 3. affine log smooth `B`-schemes are of finite type over `k`
    (∀ {B S : Scheme.{u}} {sB : B ⟶ Spec (.of k)} [LocallyOfFiniteType sB]
        {DB : Mori.Divisor B} {f : S ⟶ B} {DS : S.IdealSheafData} [IsAffine S],
      IsLogSmoothOver sB DB f DS → LocallyOfFiniteType (f ≫ sB) ∧ QuasiCompact (f ≫ sB)) ∧
    -- 4. the models `V ×_{𝔸^r} 𝔸_Q × 𝔸^m` are affine of finite type over `k`
    (∀ {B : Scheme.{u}} (sB : B ⟶ Spec (.of k)) [LocallyOfFiniteType sB] {V : B.Opens},
      IsAffineOpen V → ∀ {r : ℕ} (u : Fin r → Γ(B, V)) (Q : Type u) [AddCommMonoid Q]
        [AddMonoid.FG Q] (θ : (ULift.{u} (Fin r) →₀ ℕ) →+ Q) (m : ℕ),
      -- the morphism `u : V ⟶ 𝔸^r`
      let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
        V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
            fun i : ULift.{u} (Fin r) ↦ V.topIso.inv (u i.down)) :
            CommRingCat.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
      -- the morphism `𝔸_Q ⟶ 𝔸^r` induced by `θ`
      let c : Spec (.of (AddMonoidAlgebra k Q)) ⟶
          Spec (.of (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) :=
        Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
      -- the projection `pr_V : M ⟶ V ⊆ B`
      let prV : 𝔸(ULift.{u} (Fin m); pullback a c) ⟶ B :=
        (𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫ pullback.fst a c ≫ V.ι
      IsAffine 𝔸(ULift.{u} (Fin m); pullback a c) ∧ LocallyOfFiniteType (prV ≫ sB)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Y s _ _ J
    exact finiteType_part1 k s J
  · intro _ X s _ x
    exact finiteType_part2 k s x
  · intro B S sB _ DB f DS _ h
    exact finiteType_part3 h
  intro B sB _ V hV r u Q _ _ θ m a c prV
  haveI : IsAffine V.toScheme := hV
  haveI hc : LocallyOfFiniteType c := by
    show LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    refine RingHom.FiniteType.of_comp_finiteType
      (f := algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) ?_
    have : (AddMonoidAlgebra.mapDomainRingHom k θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ))) =
        algebraMap k (AddMonoidAlgebra k Q) :=
      (AddMonoidAlgebra.mapDomainAlgHom k k θ).comp_algebraMap
    show ((AddMonoidAlgebra.mapDomainRingHom k θ).comp
        (algebraMap k (AddMonoidAlgebra k (ULift.{u} (Fin r) →₀ ℕ)))).FiniteType
    rw [this]
    exact RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg k Q)
  refine ⟨inferInstance, ?_⟩
  show LocallyOfFiniteType (((𝔸(ULift.{u} (Fin m); pullback a c) ↘ pullback a c) ≫
    pullback.fst a c ≫ V.ι) ≫ sB)
  infer_instance

end MMP
