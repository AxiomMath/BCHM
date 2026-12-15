module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.BaseChange.InducedFibration
public import MMP.AlgebraicGeometry.Morphisms.GenericFlatness
public import MMP.AlgebraicGeometry.Morphisms.FlatteningByBlowup
public import MMP.AlgebraicGeometry.Resolution.StrongResolutionCharZero
public import MMP.AlgebraicGeometry.Dimension.HeightCoheight
public import MMP.AlgebraicGeometry.Morphisms.FiniteCoheight
public import MMP.AlgebraicGeometry.Morphisms.VarietyFibreDimension
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.LinEquiv
public import MMP.AlgebraicGeometry.Divisor.BirationalPushforwardSections
public import MMP.AlgebraicGeometry.Resolution.Surface.PointBlowupCurvePullback

/-!
# An equidimensional smooth model of the base of a contraction

Let `k` be a field of characteristic zero and `f : X ⟶ Y` a contraction of normal projective
`k`-varieties. There are a smooth projective variety `C'` and a projective birational morphism
`σ : C' ⟶ Y` such that, for the fibration `f' : X' → C'` induced by `σ`, where `X'` is the
normalisation of the closure of the image of `X ×_Y Spec k(C')` in `X ×_Y C'`, the closure of the
image of every prime divisor `Q` of `X'` is either `C'` or a prime divisor of `C'`.

By generic flatness, `exists_nonempty_flat_morphismRestrict_of_isVariety`, `f` is flat over a
nonempty open `U ⊆ Y`; by flattening, `exists_flattening_of_flat_morphismRestrict`, there is a
projective birational `β : Y₁ ⟶ Y`, an isomorphism over `U`, such that the closure `X₁` of `f⁻¹(U)`
in `X ×_Y Y₁` is flat over `Y₁`, so the fibres of `X₁ ⟶ Y₁` have pure dimension `dim X - dim Y`.
Let `ρ : C' ⟶ Y₁` be a projective resolution of singularities and `σ = β ∘ ρ`. The induced
fibration `f'` factors through the normalisation of a closed subscheme of `X ×_Y C'` lying in
`X₁ ×_{Y₁} C'`, so all fibres of `f'` have dimension at most `dim X - dim Y`. A prime divisor `Q`
of `X'` has dimension `dim X - 1`, so the image of `Q` in `C'` cannot have codimension at least
two.

## Main results

* `IsContraction.exists_equidimensional_smooth_model`: the smooth model `σ : C' ⟶ Y`.

## Implementation notes

* The fibration induced by `σ` is `IsInducedFibration`, which also carries a form `Ω`, a boundary
  `B` and data `(φ, D)`. None of `Ω`, `B`, `φ` and `D` affects `X'` or `f'`, and
  `IsContraction.exists_equidimensional_smooth_model` is stated for every induced fibration.
* The closure of `f'(Q)` is `C'` exactly when `f'` maps the generic point of `Q` to the generic
  point of `C'`, and it is a prime divisor `P` of `C'` exactly when `f'` maps the generic point of
  `Q` to the generic point of `P`; `IsContraction.exists_equidimensional_smooth_model` is stated
  through generic points.
* With `sY : Y ⟶ Spec k` and `sC' : C' ⟶ Spec k` the structure morphisms, the condition that `σ`
  is a morphism of `k`-varieties is the equation `σ ≫ sY = sC'`. The integrality, local
  Noetherianity and normality of `C'` follow from `C'` being a smooth variety, and
  `IsContraction.exists_equidimensional_smooth_model` records them as the instances needed to form
  the fibration induced by `σ`.
* [FujinoMori2000] states `IsContraction.exists_equidimensional_smooth_model` over `ℂ`. It holds
  over any field `k` of characteristic zero, over which `Y₁` has a resolution of singularities.
* The bound on the dimension of the fibres of `f'` is proved pointwise. The height of a point `x`
  (the dimension of its closure) is the transcendence degree of the residue field `κ(x)`, and
  the height and coheight of a point of a variety sum to the dimension. For a point `x` of `X'`,
  the transcendence degree of `κ(x)` over `κ(f' x)` is bounded, by base change, by the relative
  transcendence degree of `X₁ ⟶ Y₁` at the image of `x` in `X₁`. For a point `z` of `X₁` the
  coheight of `z` is at most the coheight of its image in `Y₁`, by the local dimension formula for
  the flat morphism `X₁ ⟶ Y₁`, used in place of the pure dimension of the fibres of `X₁ ⟶ Y₁`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], 4.4 (iii)
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

section Heights

variable {k : Type u} [Field k]

/-- The height of a point is the transcendence degree of its residue field. -/
private lemma height_eq_toENat_trdeg {V : Scheme.{u}} (sV : V ⟶ Spec (.of k))
    [LocallyOfFiniteType sV] (x : V) :
    letI : Algebra k (V.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sV.appTop ≫ V.Γevaluation x).hom.toAlgebra
    Order.height x = (Algebra.trdeg k (V.residueField x)).toENat := by
  letI : Algebra k (V.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sV.appTop ≫ V.Γevaluation x).hom.toAlgebra
  have h1 := MMP.topologicalKrullDim_closure_singleton_eq_height x
  have h2 := topologicalKrullDim_closure_singleton_eq_trdeg k V sV x
  rw [h1] at h2
  exact_mod_cast h2

/-- The relative transcendence degree of the residue field extension `κ(g x) ⊆ κ(x)`. -/
private noncomputable def relTrdeg {V W : Scheme.{u}} (g : V ⟶ W) (x : V) : ℕ∞ :=
  letI : Algebra (W.residueField (g x)) (V.residueField x) := (g.residueFieldMap x).hom.toAlgebra
  (Algebra.trdeg (W.residueField (g x)) (V.residueField x)).toENat

private lemma height_eq_add_relTrdeg {V W : Scheme.{u}} (sV : V ⟶ Spec (.of k))
    (sW : W ⟶ Spec (.of k)) [LocallyOfFiniteType sV] [LocallyOfFiniteType sW] (g : V ⟶ W)
    (hg : g ≫ sW = sV) (x : V) :
    Order.height x = Order.height (g x) + relTrdeg g x := by
  rw [height_eq_toENat_trdeg sV x, height_eq_toENat_trdeg sW (g x)]
  have := trdeg_residueField_add sV sW g hg x
  unfold relTrdeg
  rw [← map_add]
  exact congrArg Cardinal.toENat this.symm

private lemma relTrdeg_baseChange_le {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} (h : IsPullback g' f' f g) [LocallyOfFiniteType f] (x' : X') :
    relTrdeg f' x' ≤ relTrdeg f (g' x') := by
  have := trdeg_residueField_le_of_baseChange h x'
  exact OrderHomClass.mono Cardinal.toENat this

private lemma relTrdeg_eq_zero_of_finite {V W : Scheme.{u}} (g : V ⟶ W) (x : V)
    (h : (g.residueFieldMap x).hom.Finite) : relTrdeg g x = 0 := by
  letI : Algebra (W.residueField (g x)) (V.residueField x) := (g.residueFieldMap x).hom.toAlgebra
  have : Module.Finite (W.residueField (g x)) (V.residueField x) := h
  unfold relTrdeg
  haveI : Algebra.IsAlgebraic (W.residueField (g x)) (V.residueField x) :=
    Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.trdeg (W.residueField (g x)) (V.residueField x) = 0 := trdeg_eq_zero
  simp [this]

/-- Integral morphisms locally of finite type preserve the height of a point. -/
private lemma height_eq_of_isIntegralHom {V W : Scheme.{u}} (sV : V ⟶ Spec (.of k))
    (sW : W ⟶ Spec (.of k)) [LocallyOfFiniteType sV] [LocallyOfFiniteType sW] (g : V ⟶ W)
    [IsIntegralHom g] [LocallyOfFiniteType g] (hg : g ≫ sW = sV) (x : V) :
    Order.height (g x) = Order.height x := by
  have hfin : (g.residueFieldMap x).hom.Finite :=
    finite_residueFieldMap_of_surjective_of_locallyOfFiniteType (𝟙 V) g (fun v => ⟨v, rfl⟩) x
  rw [height_eq_add_relTrdeg sV sW g hg x, relTrdeg_eq_zero_of_finite g x hfin, add_zero]

/-- On an integral scheme of finite type over a field, height plus coheight of a point is the
height of the generic point. -/
private lemma height_add_coheight_eq {V : Scheme.{u}} (sV : V ⟶ Spec (.of k)) [IsIntegral V]
    [LocallyOfFiniteType sV] (x : V) :
    Order.height x + Order.coheight x = Order.height (genericPoint V) := by
  letI : V.Over (Spec (.of k)) := ⟨sV⟩
  have : LocallyOfFiniteType (V ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType sV)
  have h1 := MMP.height_add_coheight_eq_krullDim k x
  have h2 := MMP.height_add_coheight_eq_krullDim k (genericPoint V)
  have h3 : Order.coheight (genericPoint V) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y hy
    exact (Scheme.le_iff_specializes.mpr ((genericPoint_spec V).specializes (Set.mem_univ _)))
  rw [h3, add_zero] at h2
  exact WithBot.coe_injective (h1.trans h2.symm)

/-- The generic point of an integral `k`-scheme locally of finite type has finite height. -/
private lemma height_genericPoint_lt_top {V : Scheme.{u}} (sV : V ⟶ Spec (.of k)) [IsIntegral V]
    [LocallyOfFiniteType sV] : Order.height (genericPoint V) < ⊤ := by
  letI : V.Over (Spec (.of k)) := ⟨sV⟩
  have : LocallyOfFiniteType (V ↘ Spec (.of k)) := inferInstanceAs (LocallyOfFiniteType sV)
  have h1 := MMP.krullDim_lt_top_of_isIntegral k V
  have h2 := MMP.height_add_coheight_eq_krullDim k (genericPoint V)
  have h3 : Order.coheight (genericPoint V) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y hy
    exact (Scheme.le_iff_specializes.mpr ((genericPoint_spec V).specializes (Set.mem_univ _)))
  rw [h3, add_zero] at h2
  rw [← h2] at h1
  rwa [← WithBot.coe_top, WithBot.coe_lt_coe] at h1

/-- Flat morphisms do not decrease the codimension: `coheight (φ a) ≤ coheight a`. -/
private lemma coheight_map_le_of_flat {A B : Scheme.{u}} (φ : A ⟶ B) [Flat φ]
    [IsLocallyNoetherian A] [IsLocallyNoetherian B] (a : A) :
    Order.coheight (φ a) ≤ Order.coheight a := by
  have h := ringKrullDim_stalk_eq_add_ringKrullDim_stalk_fiber_of_flat φ a
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim ((Scheme.Hom.fiber φ (φ a)).presheaf.stalk
      (Scheme.Hom.asFiber φ a)) := ringKrullDim_nonneg_of_nontrivial
  have : ((Order.coheight (φ a) : ℕ∞) : WithBot ℕ∞) ≤ ((Order.coheight a : ℕ∞) : WithBot ℕ∞) := by
    rw [h]
    exact le_add_of_nonneg_right h0
  exact_mod_cast this

/-- The comparison `X ×_Y C' ⟶ X ×_Y Y₁` of the base change along `ρ ≫ β` with that along `β`. -/
private noncomputable def comparePullback {X Y Y₁ C' : Scheme.{u}} (f : X ⟶ Y) (β : Y₁ ⟶ Y)
    (ρ : C' ⟶ Y₁) : pullback f (ρ ≫ β) ⟶ pullback f β :=
  pullback.lift (pullback.fst f (ρ ≫ β)) (pullback.snd f (ρ ≫ β) ≫ ρ)
    (by rw [pullback.condition, Category.assoc])

private lemma comparePullback_isPullback {X Y Y₁ C' : Scheme.{u}} (f : X ⟶ Y) (β : Y₁ ⟶ Y)
    (ρ : C' ⟶ Y₁) :
    IsPullback (comparePullback f β ρ) (pullback.snd f (ρ ≫ β)) (pullback.snd f β) ρ := by
  refine IsPullback.of_right (h₁₂ := pullback.fst f β) (v₁₃ := f) (h₂₂ := β) ?_ ?_
    (IsPullback.of_hasPullback f β)
  · simpa [comparePullback] using IsPullback.of_hasPullback f (ρ ≫ β)
  · simp [comparePullback, pullback.condition]

/-- **The dimension count over the flat model.** Let `X₁ ⊆ X ×_Y Y₁` be a closed subscheme flat
over `Y₁`, `ρ : C' ⟶ Y₁`, and `p` a point of `X ×_Y C'` lying over a point of `X₁`. Then
`ht(p) + dim Y₁ ≤ ht(pr₂ p) + dim X₁`. -/
private lemma height_add_le_of_flat {X Y Y₁ C' X₁ : Scheme.{u}} (sY₁ : Y₁ ⟶ Spec (.of k))
    (sC' : C' ⟶ Spec (.of k)) (f : X ⟶ Y) (β : Y₁ ⟶ Y) (ρ : C' ⟶ Y₁) [LocallyOfFiniteType f]
    [IsIntegral Y₁] [LocallyOfFiniteType sY₁] (hρ : ρ ≫ sY₁ = sC') [LocallyOfFiniteType sC']
    (ι₁ : X₁ ⟶ pullback f β) [IsClosedImmersion ι₁] [IsIntegral X₁]
    [Flat (ι₁ ≫ pullback.snd f β)]
    (p : ↥(pullback f (ρ ≫ β))) (w' : X₁) (hw : ι₁ w' = comparePullback f β ρ p) :
    Order.height p + Order.height (genericPoint Y₁) ≤
      Order.height (pullback.snd f (ρ ≫ β) p) + Order.height (genericPoint X₁) := by
  have hf1 : LocallyOfFiniteType (pullback.snd f β ≫ sY₁) := inferInstance
  have hX₁ : LocallyOfFiniteType (ι₁ ≫ pullback.snd f β ≫ sY₁) := inferInstance
  have hP₃ : LocallyOfFiniteType (pullback.snd f (ρ ≫ β) ≫ sC') := inferInstance
  haveI : IsLocallyNoetherian X₁ :=
    LocallyOfFiniteType.isLocallyNoetherian (ι₁ ≫ pullback.snd f β ≫ sY₁)
  haveI : IsLocallyNoetherian Y₁ := LocallyOfFiniteType.isLocallyNoetherian sY₁
  set w := comparePullback f β ρ p with hwdef
  have e1 := height_eq_add_relTrdeg (pullback.snd f (ρ ≫ β) ≫ sC') sC' (pullback.snd f (ρ ≫ β))
    rfl p
  have e2 := relTrdeg_baseChange_le (comparePullback_isPullback f β ρ) p
  have e3 := height_eq_add_relTrdeg (pullback.snd f β ≫ sY₁) sY₁ (pullback.snd f β) rfl w
  have e4 := height_eq_of_isIntegralHom (ι₁ ≫ pullback.snd f β ≫ sY₁) (pullback.snd f β ≫ sY₁) ι₁
    rfl w'
  rw [hw] at e4
  have e5 := height_add_coheight_eq (ι₁ ≫ pullback.snd f β ≫ sY₁) w'
  have e6 := height_add_coheight_eq sY₁ (pullback.snd f β w)
  have e7 : Order.coheight (pullback.snd f β w) ≤ Order.coheight w' := by
    have := coheight_map_le_of_flat (ι₁ ≫ pullback.snd f β) w'
    simpa [hw] using this
  set h_c := Order.height (pullback.snd f (ρ ≫ β) p)
  set r := relTrdeg (pullback.snd f (ρ ≫ β)) p
  set r₁ := relTrdeg (pullback.snd f β) w
  calc Order.height p + Order.height (genericPoint Y₁)
      = h_c + r + (Order.height (pullback.snd f β w) + Order.coheight (pullback.snd f β w)) := by
        rw [e1, e6]
    _ ≤ h_c + r₁ + (Order.height (pullback.snd f β w) + Order.coheight w') := by
        gcongr
    _ = h_c + (Order.height (pullback.snd f β w) + r₁ + Order.coheight w') := by ring
    _ = h_c + (Order.height w + Order.coheight w') := by rw [e3]
    _ = h_c + (Order.height w' + Order.coheight w') := by rw [e4]
    _ = h_c + Order.height (genericPoint X₁) := by rw [e5]

/-- The topological Krull dimension of an irreducible scheme is the height of its generic point. -/
private lemma topologicalKrullDim_eq_height_genericPoint (V : Scheme.{u}) [IrreducibleSpace V] :
    topologicalKrullDim V = (Order.height (genericPoint V) : WithBot ℕ∞) := by
  rw [← MMP.topologicalKrullDim_closure_singleton_eq_height (genericPoint V),
    (genericPoint_spec V).def]
  exact ((Homeomorph.Set.univ V).isHomeomorph.topologicalKrullDim_eq).symm

/-- A dominant morphism does not decrease the dimension. -/
private lemma height_genericPoint_le_of_isDominant {V W : Scheme.{u}} [IsIntegral V]
    [IsIntegral W] (sV : V ⟶ Spec (.of k)) (sW : W ⟶ Spec (.of k)) [LocallyOfFiniteType sV]
    [LocallyOfFiniteType sW] (g : V ⟶ W) [IsDominant g] (hg : g ≫ sW = sV) :
    Order.height (genericPoint W) ≤ Order.height (genericPoint V) := by
  have h := height_eq_add_relTrdeg sV sW g hg (genericPoint V)
  rw [apply_genericPoint_eq_genericPoint g] at h
  exact h ▸ le_self_add

/-- In `ℕ∞`, if `A` and `b` are finite, `hq + 1 = A`, `hc + cc = b`, `hq + b ≤ hc + a` and `a ≤ A`,
then `cc ≤ 1`. -/
private lemma le_one_aux {A a b hq hc cc : ℕ∞} (hA : A ≠ ⊤) (hb : b ≠ ⊤) (h1 : hq + 1 = A)
    (h2 : hc + cc = b) (h3 : hq + b ≤ hc + a) (h4 : a ≤ A) : cc ≤ 1 := by
  have fq : hq ≠ ⊤ := fun h => hA (by rw [← h1, h]; simp)
  have fc : hc ≠ ⊤ := fun h => hb (by rw [← h2, h]; simp)
  have fcc : cc ≠ ⊤ := fun h => hb (by rw [← h2, h]; simp)
  have fa : a ≠ ⊤ := ne_top_of_le_ne_top hA h4
  lift hq to ℕ using fq
  lift hc to ℕ using fc
  lift cc to ℕ using fcc
  lift a to ℕ using fa
  lift A to ℕ using hA
  lift b to ℕ using hb
  norm_cast at h1 h2 h3 h4 ⊢
  omega

end Heights

section FlatModel

variable {k : Type u} [Field k] {X Y Y₁ : Scheme.{u}}

/-- The closed ideal sheaf of the closure of `X ×_Y β⁻¹(U)` in `X ×_Y Y₁`. -/
private noncomputable abbrev flatClosed (f : X ⟶ Y) (β : Y₁ ⟶ Y) (U : Y.Opens) :
    (pullback f β).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (TopologicalSpace.Closeds.closure (pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U : Set _))

/-- The open `X ×_Y β⁻¹(U)` of `X ×_Y Y₁`. -/
private noncomputable abbrev flatOpen (f : X ⟶ Y) (β : Y₁ ⟶ Y) (U : Y.Opens) :
    (pullback f β).Opens :=
  pullback.snd f β ⁻¹ᵁ β ⁻¹ᵁ U

private lemma isOpenImmersion_flatOpen_ι_fst (f : X ⟶ Y) (β : Y₁ ⟶ Y) (U : Y.Opens)
    [IsIso (β ∣_ U)] : IsOpenImmersion ((flatOpen f β U).ι ≫ pullback.fst f β) := by
  have hsq := (isPullback_morphismRestrict (pullback.snd f β) (β ⁻¹ᵁ U)).paste_vert
    (IsPullback.of_hasPullback f β).flip
  have : IsOpenImmersion ((β ⁻¹ᵁ U).ι ≫ β) := by
    rw [← morphismRestrict_ι]
    infer_instance
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hsq this

private lemma flatOpen_nonempty (f : X ⟶ Y) (hf : Function.Surjective f) (β : Y₁ ⟶ Y)
    (U : Y.Opens) (hU : (U : Set Y).Nonempty) [IsIso (β ∣_ U)] :
    ((flatOpen f β U : (pullback f β).Opens) : Set ↥(pullback f β)).Nonempty := by
  obtain ⟨y, hy⟩ := hU
  obtain ⟨x, hx⟩ := hf y
  obtain ⟨y₁, hy₁⟩ := (Scheme.homeoOfIso (asIso (β ∣_ U))).surjective (⟨y, hy⟩ : U)
  have hβy : β y₁.1 = y := by
    have h2 : (β ∣_ U) y₁ = ⟨y, hy⟩ := hy₁
    have := congrArg Subtype.val h2
    rwa [morphismRestrict_base_coe] at this
  obtain ⟨z, -, hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := β) x y₁.1
    (hx.trans hβy.symm)
  refine ⟨z, ?_⟩
  change β (pullback.snd f β z) ∈ U
  rw [hz, hβy]
  exact hy

private lemma flatOpen_subset_range (f : X ⟶ Y) (β : Y₁ ⟶ Y) (U : Y.Opens) :
    ((flatOpen f β U : (pullback f β).Opens) : Set ↥(pullback f β)) ⊆
      Set.range (flatClosed f β U).subschemeι := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact fun x hx => subset_closure hx

private lemma isIntegral_flatClosed_subscheme (f : X ⟶ Y) (β : Y₁ ⟶ Y) (U : Y.Opens)
    [IsIntegral X] [IsIso (β ∣_ U)] (hf : Function.Surjective f) (hU : (U : Set Y).Nonempty) :
    IsIntegral (flatClosed f β U).subscheme := by
  haveI := isOpenImmersion_flatOpen_ι_fst f β U
  haveI : Nonempty (flatOpen f β U) := (flatOpen_nonempty f hf β U hU).to_subtype
  haveI : IsIntegral (flatOpen f β U).toScheme :=
    isIntegral_of_isOpenImmersion ((flatOpen f β U).ι ≫ pullback.fst f β)
  set I := flatClosed f β U with hI
  have hirr : IsIrreducible (closure ((flatOpen f β U : Set ↥(pullback f β)))) := by
    have : IsIrreducible ((flatOpen f β U : Set ↥(pullback f β))) :=
      isIrreducible_iff_irreducibleSpace.mpr
        (show IrreducibleSpace (flatOpen f β U).toScheme from inferInstance)
    exact this.closure
  have hrange : Set.range I.subschemeι = closure ((flatOpen f β U : Set ↥(pullback f β))) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hI,
      Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have h1 : IrreducibleSpace (Set.range I.subschemeι) :=
    isIrreducible_iff_irreducibleSpace.mp (hrange ▸ hirr)
  have e := I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
  have : IrreducibleSpace I.subscheme := (Homeomorph.irreducibleSpace_iff e).mpr h1
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma height_flatClosed_le (sX : X ⟶ Spec (.of k)) (f : X ⟶ Y) (β : Y₁ ⟶ Y)
    (U : Y.Opens) [IsIntegral X] [LocallyOfFiniteType sX] [IsIso (β ∣_ U)]
    (hf : Function.Surjective f) (hU : (U : Set Y).Nonempty)
    [IsIntegral (flatClosed f β U).subscheme]
    (sX₁ : (flatClosed f β U).subscheme ⟶ Spec (.of k)) [LocallyOfFiniteType sX₁] :
    Order.height (genericPoint (flatClosed f β U).subscheme) ≤ Order.height (genericPoint X) := by
  haveI := isOpenImmersion_flatOpen_ι_fst f β U
  set ι₁ := (flatClosed f β U).subschemeι with hι₁
  set W := flatOpen f β U with hW
  have hne : (W : Set ↥(pullback f β)).Nonempty := flatOpen_nonempty f hf β U hU
  have hsub := flatOpen_subset_range f β U
  set W₁ : Set ↥(flatClosed f β U).subscheme := ι₁ ⁻¹' (W : Set ↥(pullback f β)) with hW₁
  have hW₁open : IsOpen W₁ := W.isOpen.preimage ι₁.continuous
  have hW₁ne : W₁.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨a, ha⟩ := hsub hz
    refine ⟨a, ?_⟩
    show ι₁ a ∈ (W : Set ↥(pullback f β))
    rw [show ι₁ a = z from ha]
    exact hz
  have h0 : topologicalKrullDim (flatClosed f β U).subscheme ≤ topologicalKrullDim X := by
    rw [topologicalKrullDim_eq_of_isOpen k _ sX₁ W₁ hW₁open hW₁ne]
    have h1 : topologicalKrullDim W₁ ≤ topologicalKrullDim (W : Set ↥(pullback f β)) :=
      (ι₁.isEmbedding.restrictPreimage (W : Set ↥(pullback f β))).isInducing.topologicalKrullDim_le
    have h2 : topologicalKrullDim (W : Set ↥(pullback f β)) ≤ topologicalKrullDim X :=
      ((W.ι ≫ pullback.fst f β).isOpenEmbedding.isInducing).topologicalKrullDim_le
    exact h1.trans h2
  rw [topologicalKrullDim_eq_height_genericPoint, topologicalKrullDim_eq_height_genericPoint] at h0
  exact_mod_cast h0

/-- A point of the closure of a set of points of `X ×_Y C'` lying over the generic point of `C'`
maps into the closed subscheme `X₁ ⊆ X ×_Y Y₁`. -/
private lemma comparePullback_mem_range_flatClosed {C' : Scheme.{u}} [IsIntegral Y]
    [IsIntegral Y₁] [IsIntegral C'] (f : X ⟶ Y) (β : Y₁ ⟶ Y) (ρ : C' ⟶ Y₁) [IsDominant β]
    [IsDominant ρ] (U : Y.Opens) (hU : (U : Set Y).Nonempty)
    (S : Set ↥(pullback f (ρ ≫ β)))
    (hS : ∀ s ∈ S, pullback.snd f (ρ ≫ β) s = genericPoint C')
    (z : ↥(pullback f (ρ ≫ β))) (hz : z ∈ closure S) :
    comparePullback f β ρ z ∈ Set.range (flatClosed f β U).subschemeι := by
  have hsub : (comparePullback f β ρ) '' S ⊆ ((flatOpen f β U : (pullback f β).Opens) :
      Set ↥(pullback f β)) := by
    rintro _ ⟨s, hs, rfl⟩
    show β (pullback.snd f β (comparePullback f β ρ s)) ∈ U
    have h1 : pullback.snd f β (comparePullback f β ρ s) = ρ (pullback.snd f (ρ ≫ β) s) := by
      show (comparePullback f β ρ ≫ pullback.snd f β) s = (pullback.snd f (ρ ≫ β) ≫ ρ) s
      rw [(comparePullback_isPullback f β ρ).w]
    rw [h1, hS s hs, apply_genericPoint_eq_genericPoint ρ, apply_genericPoint_eq_genericPoint β]
    obtain ⟨y, hy⟩ := hU
    exact ((genericPoint_spec Y).specializes (Set.mem_univ y)).mem_open U.isOpen hy
  have hcl : comparePullback f β ρ z ∈ closure ((flatOpen f β U : (pullback f β).Opens) :
      Set ↥(pullback f β)) :=
    closure_mono hsub (map_mem_closure (comparePullback f β ρ).continuous hz
      (Set.mapsTo_image _ _))
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact hcl

end FlatModel

section Core

variable {k : Type u} [Field k]

/-- **The dimension count for the induced fibration.** Let `Zs` be a closed subscheme of `X ×_Y C'`
lying over the flat model `X₁ ⊆ X ×_Y Y₁`, and `ν : X' ⟶ Zs` integral. Then every point `x` of
`X'` satisfies `ht(x) + dim Y₁ ≤ ht(pr₂ (ν x)) + dim X₁`. -/
private lemma core_height_le {X Y Y₁ C' X₁ Zs X' : Scheme.{u}} (sX' : X' ⟶ Spec (.of k))
    (sY₁ : Y₁ ⟶ Spec (.of k)) (sC' : C' ⟶ Spec (.of k)) (f : X ⟶ Y) (β : Y₁ ⟶ Y) (ρ : C' ⟶ Y₁)
    [LocallyOfFiniteType f] [IsIntegral Y₁] [LocallyOfFiniteType sY₁] (hρ : ρ ≫ sY₁ = sC')
    [LocallyOfFiniteType sC'] (ι₁ : X₁ ⟶ pullback f β) [IsClosedImmersion ι₁] [IsIntegral X₁]
    [Flat (ι₁ ≫ pullback.snd f β)] (ι : Zs ⟶ pullback f (ρ ≫ β)) [IsClosedImmersion ι]
    (hZ : ∀ z : Zs, comparePullback f β ρ (ι z) ∈ Set.range ι₁) (ν : X' ⟶ Zs)
    [IsIntegralHom ν] [LocallyOfFiniteType sX']
    (hν : ν ≫ ι ≫ pullback.snd f (ρ ≫ β) ≫ sC' = sX') (x : X') :
    Order.height x + Order.height (genericPoint Y₁) ≤
      Order.height ((ν ≫ ι ≫ pullback.snd f (ρ ≫ β)) x) + Order.height (genericPoint X₁) := by
  have hνlft : LocallyOfFiniteType ν := by
    have : LocallyOfFiniteType (ν ≫ ι ≫ pullback.snd f (ρ ≫ β) ≫ sC') := hν ▸ inferInstance
    exact locallyOfFiniteType_of_comp ν (ι ≫ pullback.snd f (ρ ≫ β) ≫ sC')
  have e1 := height_eq_of_isIntegralHom sX' (ι ≫ pullback.snd f (ρ ≫ β) ≫ sC') ν hν x
  have e2 := height_eq_of_isIntegralHom (ι ≫ pullback.snd f (ρ ≫ β) ≫ sC')
    (pullback.snd f (ρ ≫ β) ≫ sC') ι rfl (ν x)
  obtain ⟨w', hw'⟩ := hZ (ν x)
  have h := height_add_le_of_flat sY₁ sC' f β ρ hρ ι₁ (ι (ν x)) w' hw'
  rw [e2, e1] at h
  simpa using h

end Core

section Resolution

variable {k : Type u} [Field k]

/-- A dominant morphism which is an open immersion on a dense open is birational. -/
private theorem isBirationalMorphism_of_isOpenImmersion' {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsDominant f] (U : X.Opens) (hU : Dense (U : Set X)) [IsOpenImmersion (U.ι ≫ f)] :
    IsBirationalMorphism f := by
  have hd : Dense ((U.ι ≫ f).opensRange : Set Y) := by
    rw [Scheme.Hom.coe_opensRange, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Scheme.Opens.range_ι]
    exact f.denseRange.dense_image f.continuous hU
  let e : X.PartialIso Y :=
    { source := U
      dense_source := hU
      target := (U.ι ≫ f).opensRange
      dense_target := hd
      iso := (U.ι ≫ f).isoOpensRange }
  refine ⟨e, ?_⟩
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨U, hU, le_rfl, le_top, ?_⟩
  simp only [Scheme.PartialMap.restrict, Scheme.PartialIso.toPartialMap_hom,
    Scheme.Hom.toPartialMap_hom, e, Scheme.Hom.isoOpensRange_hom_ι]
  exact (Scheme.homOfLE_ι_assoc _ _ _).trans
    (by rw [Scheme.topIso_hom]; exact (Scheme.homOfLE_ι_assoc _ _ _).symm)

private theorem exists_dense_isOpenImmersion_of_isBirationalMorphism {X Y : Scheme.{u}}
    [IrreducibleSpace X] {f : X ⟶ Y} (hf : IsBirationalMorphism f) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsOpenImmersion (U.ι ≫ f) := by
  haveI : Nonempty X :=
    (IrreducibleSpace.isIrreducible_univ X).nonempty.to_subtype.map Subtype.val
  obtain ⟨U, hne, hU⟩ := hf.exists_isOpenImmersion
  exact ⟨U, U.2.dense hne, hU⟩

/-- A composite of birational morphisms out of an irreducible scheme is birational. -/
private theorem isBirationalMorphism_comp' {X Y Z : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsBirationalMorphism f)
    (hg : IsBirationalMorphism g) : IsBirationalMorphism (f ≫ g) := by
  haveI := hf.isDominant
  haveI := hg.isDominant
  obtain ⟨U₁, hU₁, h₁⟩ := exists_dense_isOpenImmersion_of_isBirationalMorphism hf
  obtain ⟨U₂, hU₂, h₂⟩ := exists_dense_isOpenImmersion_of_isBirationalMorphism hg
  let U : X.Opens := U₁ ⊓ f ⁻¹ᵁ U₂
  have hne : (U : Set X).Nonempty := by
    obtain ⟨x₀⟩ := (IrreducibleSpace.isIrreducible_univ X).nonempty
    haveI : Nonempty Y := ⟨f x₀⟩
    have hd : Dense (f '' U₁) := f.denseRange.dense_image f.continuous hU₁
    obtain ⟨y, hy₂, x, hx₁, rfl⟩ := (hU₂.inter_of_isOpen_left hd U₂.2).nonempty
    exact ⟨x, hx₁, hy₂⟩
  have hU : Dense (U : Set X) := U.2.dense hne
  have hle : U ≤ f ⁻¹ᵁ U₂ := inf_le_right
  have hle₁ : U ≤ U₁ := inf_le_left
  have hres : IsOpenImmersion (f.resLE U₂ U hle) := by
    have : f.resLE U₂ U hle ≫ U₂.ι = X.homOfLE hle₁ ≫ (U₁.ι ≫ f) := by
      rw [Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.homOfLE_ι]
    have : IsOpenImmersion (f.resLE U₂ U hle ≫ U₂.ι) := by rw [this]; infer_instance
    exact IsOpenImmersion.of_comp _ U₂.ι
  haveI : IsOpenImmersion (U.ι ≫ f ≫ g) := by
    rw [← Category.assoc, ← Scheme.Hom.resLE_comp_ι f hle, Category.assoc]
    infer_instance
  exact isBirationalMorphism_of_isOpenImmersion' (f ≫ g) U hU

/-- A projective morphism (in the sense of `Proj` of a graded algebra) onto a scheme which is
H-projective over a field is H-projective. -/
private theorem isProjectiveMorphism_of_isProjective_of_target {Y Z : Scheme.{u}}
    (sZ : Z ⟶ Spec (.of k)) (hsZ : IsProjectiveMorphism sZ) (f : Y ⟶ Z) (hf : IsProjective f) :
    IsProjectiveMorphism f := by
  haveI := Stacks.Ample.isInvertibleModule_unit (Spec (.of k))
  obtain ⟨L, hL, hLa⟩ := exists_isAmple_of_isQuasiProjective sZ _
    (Stacks.Ample.isAmple_unitModule_of_isAffine _)
    (isQuasiProjective_of_isHQuasiProjective _
      (isProjectiveMorphism_iff_isHQuasiProjective_and_isProper.1 hsZ).1)
  haveI := hL
  exact isProjectiveMorphism_of_isProjective f L hLa hf

/-- The smooth projective model of a variety `Y₁` projective and birational over a projective
variety `Y`. -/
private theorem exists_resolution_over [CharZero k] {Y Y₁ : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) (hY : Mori.IsProjectiveVariety k sY) (β : Y₁ ⟶ Y)
    (hβ : AlgebraicGeometry.IsVariety k (β ≫ sY)) (hβp : IsProjective β) :
    ∃ (C' : Scheme.{u}) (ρ : C' ⟶ Y₁), IsSmoothVariety k ((ρ ≫ β) ≫ sY) ∧
      Mori.IsProjectiveVariety k ((ρ ≫ β) ≫ sY) ∧ IsProjectiveMorphism (ρ ≫ β) ∧
      IsBirationalMorphism ρ := by
  obtain ⟨C', ρ, hCvar, hρp, hρb, hsm, -, -⟩ :=
    MMP.Resolution.exists_isStrongResolution (β ≫ sY) hβ
  have hCvar' : AlgebraicGeometry.IsVariety k ((ρ ≫ β) ≫ sY) := by rwa [Category.assoc]
  haveI := hCvar'
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : QuasiSeparatedSpace Y := quasiSeparatedSpace_of_quasiSeparated sY
  have hσp : IsProjective (ρ ≫ β) := hρp.comp hβp
  have hsY : IsProjective sY := hY.isProjective.isProjective
  refine ⟨C', ρ, ?_, ?_, ?_, hρb⟩
  · haveI := hCvar
    haveI : LocallyOfFiniteType (ρ ≫ β ≫ sY) := hCvar.toLocallyOfFiniteType
    haveI : LocallyOfFinitePresentation (ρ ≫ β ≫ sY) :=
      instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType _
    haveI : Smooth ((ρ ≫ β) ≫ sY) := by
      rw [Category.assoc]
      exact (Mori.isSmoothScheme_iff _).1 hsm
    exact {}
  · refine ⟨isProjectiveMorphism_of_isProjective_of_isAffine _ (hσp.comp hsY)⟩
  · exact isProjectiveMorphism_of_isProjective_of_target sY hY.isProjective _ hσp

end Resolution

section Final

variable {k : Type u} [Field k]

/-- **The codimension count.** Assume the dimension inequalities and the structure of the induced
fibration `f' = ν ≫ ι ≫ pr₂`. Then the image of the generic point of every prime divisor of `X'`
is the generic point of `C'` or the generic point of a prime divisor of `C'`. -/
private lemma image_genericPoint_primeDivisor {X Y Y₁ C' X₁ Zs X' : Scheme.{u}}
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [IsIntegral C'] [IsLocallyNoetherian C']
    [IsNormal C'] (sX : X ⟶ Spec (.of k)) (sY₁ : Y₁ ⟶ Spec (.of k)) (sC' : C' ⟶ Spec (.of k))
    (f : X ⟶ Y) (β : Y₁ ⟶ Y) (ρ : C' ⟶ Y₁)
    [LocallyOfFiniteType f] [IsIntegral Y₁] [LocallyOfFiniteType sY₁] (hρ : ρ ≫ sY₁ = sC')
    [LocallyOfFiniteType sC'] (ι₁ : X₁ ⟶ pullback f β) [IsClosedImmersion ι₁] [IsIntegral X₁]
    [Flat (ι₁ ≫ pullback.snd f β)] (ι : Zs ⟶ pullback f (ρ ≫ β)) [IsClosedImmersion ι]
    (hZ : ∀ z : Zs, comparePullback f β ρ (ι z) ∈ Set.range ι₁) (ν : X' ⟶ Zs)
    [IsIntegralHom ν] (νX : X' ⟶ X) [IsDominant νX] [IsIntegral X] [LocallyOfFiniteType sX]
    [LocallyOfFiniteType (νX ≫ sX)]
    (hν : ν ≫ ι ≫ pullback.snd f (ρ ≫ β) ≫ sC' = νX ≫ sX)
    (f' : X' ⟶ C') (hf' : f' = ν ≫ ι ≫ pullback.snd f (ρ ≫ β))
    (ha : Order.height (genericPoint X₁) ≤ Order.height (genericPoint X))
    (hb : Order.height (genericPoint C') = Order.height (genericPoint Y₁))
    (Q : Mori.PrimeDivisor X') :
    f' Q.genericPoint = _root_.genericPoint C' ∨
      ∃ P : Mori.PrimeDivisor C', f' Q.genericPoint = P.genericPoint := by
  set q := Q.genericPoint with hq
  set c := f' q with hc
  have h1 := core_height_le (νX ≫ sX) sY₁ sC' f β ρ hρ ι₁ ι hZ ν hν q
  rw [← hf'] at h1
  have e1 := height_add_coheight_eq (νX ≫ sX) q
  rw [Q.coheight_genericPoint] at e1
  have e2 := height_add_coheight_eq sC' c
  rw [hb] at e2
  have hA := height_genericPoint_lt_top (νX ≫ sX)
  have hb' := height_genericPoint_lt_top sC'
  have hbY : Order.height (genericPoint Y₁) ≠ ⊤ := by rw [← hb]; exact hb'.ne
  have hXX := height_genericPoint_le_of_isDominant (νX ≫ sX) sX νX rfl
  have hcoh : Order.coheight c ≤ 1 := le_one_aux hA.ne hbY e1 e2 h1 (ha.trans hXX)
  rcases lt_or_eq_of_le hcoh with h | h
  · left
    have hmax : IsMax c := Order.coheight_eq_zero.mp (Order.lt_one_iff.mp h)
    have hgen : genericPoint C' ⤳ c := (genericPoint_spec C').specializes trivial
    have hc' : c ⤳ genericPoint C' := hmax (show c ≤ genericPoint C' from hgen)
    exact ((hgen.antisymm hc').eq).symm
  · right
    exact ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne c h,
      (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne c h).symm⟩

/-- The induced fibration, in terms of the closed subset `Zc` of `X ×_Y C'`. -/
private lemma induced_aux {X Y Y₁ C' X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X']
    [IsNormal X'] [IsIntegral C'] [IsLocallyNoetherian C'] [IsNormal C']
    (sX : X ⟶ Spec (.of k)) (sY₁ : Y₁ ⟶ Spec (.of k)) (sC' : C' ⟶ Spec (.of k))
    (f : X ⟶ Y) (β : Y₁ ⟶ Y) (ρ : C' ⟶ Y₁) (U : Y.Opens) (hU : (U : Set Y).Nonempty)
    [LocallyOfFiniteType f] [IsIntegral Y] [IsIntegral Y₁] [LocallyOfFiniteType sY₁]
    (hρ : ρ ≫ sY₁ = sC') [LocallyOfFiniteType sC'] [IsDominant β] [IsDominant ρ]
    [IsIntegral (flatClosed f β U).subscheme]
    [Flat ((flatClosed f β U).subschemeι ≫ pullback.snd f β)]
    (νX : X' ⟶ X) [IsDominant νX] [IsIntegral X] [LocallyOfFiniteType sX]
    [LocallyOfFiniteType (νX ≫ sX)] (hcomm : pullback.fst f (ρ ≫ β) ≫ sX =
      pullback.snd f (ρ ≫ β) ≫ sC')
    (ha : Order.height (genericPoint (flatClosed f β U).subscheme) ≤
      Order.height (genericPoint X))
    (hb : Order.height (genericPoint C') = Order.height (genericPoint Y₁))
    (Zc : TopologicalSpace.Closeds ↥(pullback f (ρ ≫ β))) (S : Set ↥(pullback f (ρ ≫ β)))
    (hZc : (Zc : Set ↥(pullback f (ρ ≫ β))) = closure S)
    (hS : ∀ s ∈ S, pullback.snd f (ρ ≫ β) s = genericPoint C')
    (hZint : IsIntegral (Scheme.IdealSheafData.vanishingIdeal Zc).subscheme)
    (e : X' ≅ ((Scheme.IdealSheafData.vanishingIdeal Zc).subscheme.fromSpecStalk
      (genericPoint (Scheme.IdealSheafData.vanishingIdeal Zc).subscheme)).normalization)
    (hν : νX = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal Zc).subscheme.fromSpecStalk
      (genericPoint (Scheme.IdealSheafData.vanishingIdeal Zc).subscheme)).fromNormalization ≫
      (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι ≫ pullback.fst f (ρ ≫ β))
    (f' : X' ⟶ C')
    (hf' : f' = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal Zc).subscheme.fromSpecStalk
      (genericPoint (Scheme.IdealSheafData.vanishingIdeal Zc).subscheme)).fromNormalization ≫
      (Scheme.IdealSheafData.vanishingIdeal Zc).subschemeι ≫ pullback.snd f (ρ ≫ β))
    (Q : Mori.PrimeDivisor X') :
    f' Q.genericPoint = _root_.genericPoint C' ∨
      ∃ P : Mori.PrimeDivisor C', f' Q.genericPoint = P.genericPoint := by
  haveI := hZint
  set Z := Scheme.IdealSheafData.vanishingIdeal Zc with hZ
  set ν := e.hom ≫ (Z.subscheme.fromSpecStalk (genericPoint Z.subscheme)).fromNormalization
    with hνdef
  haveI : IsIntegralHom ν := inferInstance
  refine image_genericPoint_primeDivisor sX sY₁ sC' f β ρ hρ (flatClosed f β U).subschemeι
    Z.subschemeι ?_ ν νX ?_ f' ?_ ha hb Q
  · intro z
    refine comparePullback_mem_range_flatClosed f β ρ U hU S hS _ ?_
    have hz : Z.subschemeι z ∈ Set.range Z.subschemeι := ⟨z, rfl⟩
    rw [Scheme.IdealSheafData.range_subschemeι] at hz
    have h2 : Z.subschemeι z ∈ (Zc : Set ↥(pullback f (ρ ≫ β))) := by
      rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal Zc]
      exact hz
    rw [hZc] at h2
    exact h2
  · have hν' : νX = ν ≫ Z.subschemeι ≫ pullback.fst f (ρ ≫ β) := by
      rw [hν, hνdef, Category.assoc]
    calc ν ≫ Z.subschemeι ≫ pullback.snd f (ρ ≫ β) ≫ sC'
        = ν ≫ Z.subschemeι ≫ pullback.fst f (ρ ≫ β) ≫ sX := by rw [hcomm]
      _ = νX ≫ sX := by
        conv_rhs => rw [hν']
        simp only [Category.assoc]
  · rw [hf', hνdef, Category.assoc]

end Final

/-- **An equidimensional smooth model of the base.** Let `f : X ⟶ Y` be a contraction of normal
projective varieties over a field of characteristic zero. There are a smooth projective variety
`C'` and a projective birational morphism `σ : C' ⟶ Y` of `k`-varieties such that, for every
fibration `f' : X' → C'` induced by `σ` (with any form and data), every prime divisor `Q` of `X'`
has `f'(Q)` dense in `C'` or in a prime divisor of `C'`. -/
@[mmp "lem_cbf_equidimensional_model"]
public theorem IsContraction.exists_equidimensional_smooth_model {k : Type u} [Field k]
    [CharZero k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : X ⟶ Y} (hf : IsContraction k sY sX f) (hX : Mori.IsProjectiveVariety k sX)
    (hY : Mori.IsProjectiveVariety k sY) :
    ∃ (C' : Scheme.{u}) (sC' : C' ⟶ Spec (.of k)) (_ : IsIntegral C')
      (_ : IsLocallyNoetherian C') (_ : IsNormal C') (σ : C' ⟶ Y),
      IsSmoothVariety k sC' ∧ Mori.IsProjectiveVariety k sC' ∧ σ ≫ sY = sC' ∧
      IsProjectiveMorphism σ ∧ IsBirationalMorphism σ ∧
      ∀ (n : ℕ) (Ω : RationalPluriForms sX n 1) (B : RDivisor X) (φ : (RationalFunctions X)ˣ)
        (D : QDivisor Y) (X' : Scheme.{u}) [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X']
        [CompactSpace X'] (νX : X' ⟶ X) [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)]
        (f' : X' ⟶ C') (B' : RDivisor X') (φ' : (RationalFunctions X')ˣ) (D' : QDivisor C'),
        IsInducedFibration sX f σ n Ω B φ D νX f' B' φ' D' →
        ∀ Q : Mori.PrimeDivisor X', f' Q.genericPoint = _root_.genericPoint C' ∨
          ∃ P : Mori.PrimeDivisor C', f' Q.genericPoint = P.genericPoint := by
  have hXv : AlgebraicGeometry.IsVariety k sX := hf.isVariety_source
  have hYv : AlgebraicGeometry.IsVariety k sY := hf.isVariety_target
  have hcomp : f ≫ sY = sX := hf.comp_eq
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (f ≫ sY) := hcomp ▸ inferInstance
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sY
  have hsurj : Function.Surjective f := hf.surjective
  haveI : AlgebraicGeometry.IsVariety k (f ≫ sY) := hcomp ▸ hXv
  obtain ⟨U, hUne, hUflat⟩ :=
    MMP.exists_nonempty_flat_morphismRestrict_of_isVariety sX sY f hcomp
  obtain ⟨Y₁, β, hY₁, hβp, hβb, hβiso, hflat⟩ :=
    MMP.exists_flattening_of_flat_morphismRestrict sY f U hUflat
  obtain ⟨C', ρ, hsm, hproj, hσH, hρb⟩ := exists_resolution_over sY hY β hY₁ hβp
  haveI : AlgebraicGeometry.IsVariety k (β ≫ sY) := hY₁
  haveI : IsIntegral Y₁ := hY₁.toIsIntegral
  haveI hCsm : IsSmoothVariety k ((ρ ≫ β) ≫ sY) := hsm
  haveI : IsIntegral C' := hsm.toIsIntegral
  haveI : LocallyOfFiniteType ((ρ ≫ β) ≫ sY) := hsm.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian C' := LocallyOfFiniteType.isLocallyNoetherian ((ρ ≫ β) ≫ sY)
  haveI : Smooth ((ρ ≫ β) ≫ sY) := hsm.toSmooth
  haveI : LocallyOfFinitePresentation ((ρ ≫ β) ≫ sY) :=
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType _
  haveI : IsNormal C' :=
    (MMP.Threefold.Resolution.isLocallyNoetherian_and_isNormal_of_isSmoothScheme
      ((Mori.isSmoothScheme_iff ((ρ ≫ β) ≫ sY)).2 inferInstance)).2
  haveI : IsDominant β := hβb.isDominant
  haveI : IsDominant ρ := hρb.isDominant
  have hσb : IsBirationalMorphism (ρ ≫ β) := isBirationalMorphism_comp' hρb hβb
  refine ⟨C', (ρ ≫ β) ≫ sY, inferInstance, inferInstance, inferInstance, ρ ≫ β, hsm, hproj, rfl,
    hσH, hσb, ?_⟩
  intro n Ω B φ D X' _ _ _ _ νX _ _ f' B' φ' D' hind Q
  unfold IsInducedFibration at hind
  obtain ⟨hZint, e, hν, hf'eq, -⟩ := hind
  haveI : IsIso (β ∣_ U) := hβiso
  haveI : Flat ((flatClosed f β U).subschemeι ≫ pullback.snd f β) := hflat
  haveI hX₁ : IsIntegral (flatClosed f β U).subscheme :=
    isIntegral_flatClosed_subscheme f β U hsurj hUne
  haveI : LocallyOfFiniteType (β ≫ sY) := hY₁.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType ((flatClosed f β U).subschemeι ≫ pullback.snd f β ≫ β ≫ sY) :=
    inferInstance
  have ha := height_flatClosed_le sX f β U hsurj hUne
    ((flatClosed f β U).subschemeι ≫ pullback.snd f β ≫ β ≫ sY)
  have hb : Order.height (genericPoint C') = Order.height (genericPoint Y₁) := by
    haveI : Mori.IsVariety k (β ≫ sY) := hY₁
    haveI : Mori.IsVariety k (ρ ≫ β ≫ sY) := by
      have : AlgebraicGeometry.IsVariety k ((ρ ≫ β) ≫ sY) := hsm.toIsVariety
      rwa [Category.assoc] at this
    have h := MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism (β ≫ sY)
      (ρ ≫ β ≫ sY) hρb
    rw [topologicalKrullDim_eq_height_genericPoint,
      topologicalKrullDim_eq_height_genericPoint] at h
    exact (WithBot.coe_injective h).symm
  have hcomm : pullback.fst f (ρ ≫ β) ≫ sX = pullback.snd f (ρ ≫ β) ≫ (ρ ≫ β) ≫ sY := by
    rw [← hcomp, pullback.condition_assoc]
  refine induced_aux sX (β ≫ sY) ((ρ ≫ β) ≫ sY) f β ρ U hUne (Category.assoc ρ β sY).symm νX
    hcomm ha hb _ (Set.range (pullback.map f (C'.fromSpecStalk (genericPoint C') ≫ ρ ≫ β) f
      (ρ ≫ β) (𝟙 X) (C'.fromSpecStalk (genericPoint C')) (𝟙 Y) (by simp) (by simp))) rfl ?_
    hZint e hν f' hf'eq Q
  rintro _ ⟨t, rfl⟩
  have h1 : pullback.snd f (ρ ≫ β) ((pullback.map f (C'.fromSpecStalk (genericPoint C') ≫ ρ ≫ β) f
      (ρ ≫ β) (𝟙 X) (C'.fromSpecStalk (genericPoint C')) (𝟙 Y) (by simp) (by simp)) t) =
      C'.fromSpecStalk (genericPoint C')
        (pullback.snd f (C'.fromSpecStalk (genericPoint C') ≫ ρ ≫ β) t) := by
    show ((pullback.map f (C'.fromSpecStalk (genericPoint C') ≫ ρ ≫ β) f
      (ρ ≫ β) (𝟙 X) (C'.fromSpecStalk (genericPoint C')) (𝟙 Y) (by simp) (by simp)) ≫
        pullback.snd f (ρ ≫ β)) t = _
    rw [pullback.lift_snd]
    rfl
  rw [h1]
  have h : C'.fromSpecStalk (genericPoint C')
      (pullback.snd f (C'.fromSpecStalk (genericPoint C') ≫ ρ ≫ β) t) ∈
      Set.range (C'.fromSpecStalk (genericPoint C')) := ⟨_, rfl⟩
  rw [Scheme.range_fromSpecStalk] at h
  exact ((genericPoint_spec C').specializes trivial |>.antisymm h).eq.symm

end MMP.Flips

end
