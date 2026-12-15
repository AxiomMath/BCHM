module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.RootCover.GenericFibreGeometricallyIntegral
import all MMP.AlgebraicGeometry.Resolution.Surface.SncPointsCompletions

/-!
# A semistable root model dominates the root cover

Let `f : X ⟶ Y` be a contraction of varieties over a field `k` of characteristic zero, with `X`
normal, and let `(b, φ)` be normalized for `f` with `b ≥ 1`, where `k(X)` contains all `b`-th roots
of unity. Let `π : X̃ ⟶ X` be the root cover, the normalization of `X` in
`L = k(X)[t]/(t^b - φ)`. For a semistable root model `(T, ω_T, α, Σ_T, V, h, ρ, ν)` of `f`
(`Flips.IsSemistableRootModel`), the morphism `ρ : V ⟶ X̃` is surjective.

## Main results

* `Flips.IsSemistableRootModel.surjective_ρ`: the morphism `ρ : V ⟶ X̃` of a semistable root model
  is surjective.

## Implementation notes

[Ambro2004] proves the surjectivity of `ρ` for a klt-trivial fibration of complex normal projective
varieties. `Flips.IsSemistableRootModel.surjective_ρ` requires only that `f` is a contraction
(`Flips.IsContraction`: a proper morphism of `k`-varieties with `𝒪_Y = f_* 𝒪_X`) over a field `k`
of characteristic zero; that `k(X)` contains all `b`-th roots of unity is stated as the splitting
of `t^b - 1` over `k(X)`. The root cover `X̃` is the relative normalization of
`Spec L ⟶ Spec k(X) ⟶ X`, and surjectivity is `AlgebraicGeometry.Surjective`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- A field map out of the function field gives a morphism landing in every open containing the
generic point. -/
private theorem rc_top_le_preimage_fromSpecStalk_genericPoint (Z : Scheme.{u}) [IsIntegral Z]
    {L : CommRingCat.{u}} (φ : Z.functionField ⟶ L) {U : Z.Opens} (hU : genericPoint Z ∈ U) :
    ⊤ ≤ (Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U := fun y _ => by
  change Z.fromSpecStalk (genericPoint Z) (Spec.map φ y) ∈ U
  rwa [MMP.Resolution.fromSpecStalk_genericPoint_apply]

/-- Restricting a section over a nonempty open of an integral scheme to the spectrum of a field
through the generic point is the germ at the generic point followed by the field map. -/
private theorem rc_appLE_fromSpecStalk_genericPoint_ΓSpecIso (Z : Scheme.{u}) [IsIntegral Z]
    {L : CommRingCat.{u}} (φ : Z.functionField ⟶ L) (U : Z.Opens) [Nonempty U]
    (e : ⊤ ≤ (Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)) ⁻¹ᵁ U) :
    (Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)).appLE U ⊤ e ≫ (Scheme.ΓSpecIso L).hom =
      Z.germToFunctionField U ≫ φ := by
  have hU : genericPoint Z ∈ U :=
    ((genericPoint_spec Z).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  have htop : ⊤ ≤ Z.fromSpecStalk (genericPoint Z) ⁻¹ᵁ U := fun y _ => by
    change Z.fromSpecStalk (genericPoint Z) y ∈ U
    rwa [MMP.Resolution.fromSpecStalk_genericPoint_apply]
  have h₁ : (Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)).appLE U ⊤ e =
      (Z.fromSpecStalk (genericPoint Z)).appLE U ⊤ htop ≫ (Spec.map φ).appTop := by
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.appLE, Category.assoc]
    congr 1
  rw [h₁, Category.assoc, Scheme.ΓSpecIso_naturality, Scheme.Hom.appLE,
    Scheme.fromSpecStalk_app hU]
  simp only [Category.assoc, ← Functor.map_comp_assoc, ← op_comp, homOfLE_comp, homOfLE_refl,
    op_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact congrArg (fun t => Z.presheaf.germ U (genericPoint Z) hU ≫ t)
    (Iso.inv_hom_id_assoc (Scheme.ΓSpecIso (Z.presheaf.stalk (genericPoint Z))) φ)

/-- `appLE` of two equal morphisms. -/
private theorem rc_appLE_eq_of_eq {X Y : Scheme.{u}} {h₁ h₂ : X ⟶ Y} (h : h₁ = h₂) (U : Y.Opens)
    (V : X.Opens) (e₁ : V ≤ h₁ ⁻¹ᵁ U) (e₂ : V ≤ h₂ ⁻¹ᵁ U) :
    h₁.appLE U V e₁ = h₂.appLE U V e₂ := by
  subst h
  rfl

/-- If a morphism from the spectrum of a field lands in `U`, so does its map to the
normalization, into the preimage of `U`. -/
private theorem rc_top_le_preimage_toNormalization {Z : Scheme.{u}} {L : Type u} [Field L]
    (j : Spec (.of L) ⟶ Z) [QuasiCompact j] [QuasiSeparated j] {U : Z.Opens}
    (hjtop : ⊤ ≤ j ⁻¹ᵁ U) : ⊤ ≤ j.toNormalization ⁻¹ᵁ (j.fromNormalization ⁻¹ᵁ U) :=
  fun y hy => by
    change j.fromNormalization (j.toNormalization y) ∈ U
    rw [← Scheme.Hom.comp_apply, j.toNormalization_fromNormalization]
    exact hjtop hy

/-- Evaluating a section of `Z` pulled back to the normalization at the point of `Spec L` is
evaluating it along `j`. -/
private theorem rc_appLE_toNormalization_fromNormalization_app_apply {Z : Scheme.{u}} {L : Type u}
    [Field L] (j : Spec (.of L) ⟶ Z) [QuasiCompact j] [QuasiSeparated j] {U : Z.Opens}
    (hjtop : ⊤ ≤ j ⁻¹ᵁ U) (a : Γ(Z, U)) :
    (j.toNormalization.appLE _ ⊤ (rc_top_le_preimage_toNormalization j hjtop) ≫
      (Scheme.ΓSpecIso (.of L)).hom).hom ((j.fromNormalization.app U).hom a) =
      (j.appLE U ⊤ hjtop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom a := by
  have h : j.fromNormalization.app U ≫
      j.toNormalization.appLE _ ⊤ (rc_top_le_preimage_toNormalization j hjtop) =
      j.appLE U ⊤ hjtop :=
    (Scheme.Hom.comp_appLE _ _ U ⊤ _).symm.trans
      (rc_appLE_eq_of_eq j.toNormalization_fromNormalization _ _ _ _)
  rw [← h]
  rfl

/-- The normalization of an integral scheme in a field extension of its function field is
dominant over the scheme. -/
private theorem rc_isDominant_fromNormalization_of_algebra {Z : Scheme.{u}} [IsIntegral Z]
    (L : Type u) [Field L] [Algebra Z.functionField L] (j : Spec (.of L) ⟶ Z)
    (hj : j = Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
      Z.fromSpecStalk (genericPoint Z))
    [QuasiCompact j] [QuasiSeparated j] : IsDominant j.fromNormalization := by
  subst hj
  set j := Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
      Z.fromSpecStalk (genericPoint Z)
  let pt : Spec (.of L) := IsLocalRing.closedPoint L
  have hmem : genericPoint Z ∈ Set.range j.fromNormalization := ⟨j.toNormalization pt, by
    rw [← Scheme.Hom.comp_apply, j.toNormalization_fromNormalization]
    exact MMP.Resolution.fromSpecStalk_genericPoint_apply Z _⟩
  exact ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset
    (genericPoint_closure Z ▸ closure_mono (Set.singleton_subset_iff.mpr hmem)))⟩

/-- The function field of the normalization of an integral scheme `Z` in a field extension `L` of
its function field maps to `L`, compatibly with the maps from `k(Z)`. -/
private theorem rc_exists_ringHom_functionField_normalization {Z : Scheme.{u}} [IsIntegral Z]
    (L : Type u) [Field L] [Algebra Z.functionField L] (j : Spec (.of L) ⟶ Z)
    (hj : j = Spec.map (CommRingCat.ofHom (algebraMap Z.functionField L)) ≫
      Z.fromSpecStalk (genericPoint Z))
    [QuasiCompact j] [QuasiSeparated j] [IsIntegral j.normalization]
    [IsDominant j.fromNormalization] :
    ∃ Φ : j.normalization.functionField →+* L, ∀ a : Z.functionField,
      Φ (functionFieldMap j.fromNormalization a) = algebraMap Z.functionField L a := by
  subst hj
  set φ := CommRingCat.ofHom (algebraMap Z.functionField L)
  set j := Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)
  let X := j.normalization
  have hsub : Subsingleton ↥(Spec (CommRingCat.of L)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum L))
  let pt : Spec (.of L) := IsLocalRing.closedPoint L
  have hgen : genericPoint X = j.toNormalization pt :=
    MMP.Resolution.genericPoint_normalization_eq_toNormalization j
  have hsp : j.toNormalization pt ⤳ genericPoint X := hgen ▸ specializes_refl _
  let Φ : X.functionField →+* L := (X.presheaf.stalkSpecializes hsp ≫
    j.toNormalization.stalkMap pt ≫ (stalkClosedPointIso (.of L)).hom).hom
  have hle : ∀ (V : X.Opens) (hV : genericPoint X ∈ V), ⊤ ≤ j.toNormalization ⁻¹ᵁ V := by
    intro V hV y _
    rw [Subsingleton.elim y pt]
    change j.toNormalization pt ∈ V
    rwa [← hgen]
  have hΦ : ∀ (V : X.Opens) (hV : genericPoint X ∈ V) (t : Γ(X, V)),
      Φ (X.presheaf.germ V _ hV t) =
        (j.toNormalization.appLE V ⊤ (hle V hV) ≫ (Scheme.ΓSpecIso (.of L)).hom).hom t := by
    intro V hV t
    change (stalkClosedPointIso (.of L)).hom.hom (j.toNormalization.stalkMap pt
      (X.presheaf.stalkSpecializes hsp (X.presheaf.germ V _ hV t))) = _
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, Scheme.Hom.germ_stalkMap_apply,
      ← TopCat.Presheaf.germ_res_apply _ (homOfLE (hle V hV)) pt trivial,
      ← germ_stalkClosedPointIso_hom]
    rfl
  refine ⟨Φ, fun a => ?_⟩
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.germ_exist Z.presheaf
    (show Z.presheaf.stalk (genericPoint Z) from a)
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have hjtop := rc_top_le_preimage_fromSpecStalk_genericPoint Z φ hU
  have hηX : genericPoint X ∈ j.fromNormalization ⁻¹ᵁ U := by
    rw [hgen]
    exact rc_top_le_preimage_toNormalization j hjtop trivial
  have : Nonempty (j.fromNormalization ⁻¹ᵁ U) := ⟨⟨_, hηX⟩⟩
  have h1 := AlgebraicGeometry.functionFieldMap_germToFunctionField_app j.fromNormalization s
  change functionFieldMap j.fromNormalization (Z.presheaf.germ U _ hU s) = _ at h1
  rw [h1]
  change Φ (X.presheaf.germ _ _ hηX _) = _
  rw [hΦ, rc_appLE_toNormalization_fromNormalization_app_apply j hjtop,
    rc_appLE_fromSpecStalk_genericPoint_ΓSpecIso Z φ U hjtop]
  rfl

/-- If a field `F` over `K` maps to a `K`-algebra `L` in which every `K`-algebraic element comes
from `K`, compatibly with `K`, then `K` is algebraically closed in `F`. -/
private theorem rc_algebraicClosure_eq_bot_of_ringHom {K F L : Type*} [Field K] [Field F]
    [Algebra K F] [CommRing L] [Nontrivial L] [Algebra K L] (Φ : F →+* L)
    (hΦ : ∀ c : K, Φ (algebraMap K F c) = algebraMap K L c)
    (h : ∀ u : L, IsAlgebraic K u → ∃ c : K, algebraMap K L c = u) :
    algebraicClosure K F = ⊥ := by
  refine eq_bot_iff.mpr fun z hz => ?_
  let Φ' : F →ₐ[K] L := { Φ with commutes' := hΦ }
  have hzΦ : IsAlgebraic K (Φ z) :=
    (isAlgebraic_algHom_iff Φ' Φ.injective).mpr (mem_algebraicClosure_iff.mp hz)
  obtain ⟨c, hc⟩ := h (Φ z) hzΦ
  exact IntermediateField.mem_bot.mpr ⟨c, Φ.injective (by rw [← hc]; exact hΦ c)⟩

/-- The generic fibre of the root cover is geometrically integral. -/
private theorem rc_geometricallyIntegral
    {k : Type u} [Field k] [CharZero k] {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] [IsIntegral Y]
    (sY : Y ⟶ Spec (.of k)) {f : X ⟶ Y} [IsDominant f] (hf : ∀ U : Y.Opens, IsIso (f.app U))
    {b : ℕ} {φ : (RationalFunctions X)ˣ} (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits) :
    GeometricallyIntegral
      (((Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
        X.fromSpecStalk (genericPoint X)).fromNormalization ≫ f).fiberToSpecResidueField
        (genericPoint Y)) := by
  classical
  have hfield : IsField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    hφ.isField_adjoinRoot hb hsplit
  haveI : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp hfield⟩
  haveI : CharZero Y.functionField :=
    charZero_of_injective_ringHom
      (f := ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫
        Y.presheaf.germ ⊤ (genericPoint Y) trivial).hom) (RingHom.injective _)
  haveI : CharZero X.functionField :=
    charZero_of_injective_ringHom (f := functionFieldMap f) (RingHom.injective _)
  have hb' : (b : X.functionField) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hex := hφ.exists_algebraMap_eq_of_isAlgebraic_adjoinRoot hf hb' hsplit
  set j := Spec.map (CommRingCat.ofHom (algebraMap X.functionField
          (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
        X.fromSpecStalk (genericPoint X) with hjdef
  haveI : IsDominant j.fromNormalization :=
    rc_isDominant_fromNormalization_of_algebra _ j rfl
  haveI : IsIntegral j.normalization := inferInstance
  obtain ⟨Φ, hΦ⟩ := rc_exists_ringHom_functionField_normalization _ j rfl
  refine MMP.geometricallyIntegral_fiberToSpecResidueField_genericPoint_of_algebraicClosure_eq_bot
    sY (j.fromNormalization ≫ f) ?_
  letI := (functionFieldMap f).toAlgebra
  letI := (functionFieldMap (j.fromNormalization ≫ f)).toAlgebra
  have hcomm : ∀ c : Y.functionField,
      Φ (functionFieldMap (j.fromNormalization ≫ f) c) =
        algebraMap Y.functionField _ c := by
    intro c
    rw [Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply, hΦ]
    rfl
  exact rc_algebraicClosure_eq_bot_of_ringHom Φ hcomm hex

/-- Let `ξ` be the generic point of a scheme `X̃` with a morphism `f̃ : X̃ ⟶ Y` whose generic fibre
is geometrically irreducible, and let `α : T ⟶ Y` map the generic point of `T` to that of `Y`.
Then a generic point `z` of an irreducible component of `X̃ ×_Y T` lying over the generic point of
`T` maps to `ξ`. -/
private theorem fst_genericPoint_of_pullback {Xt Y T : Scheme.{u}} [IrreducibleSpace Xt]
    [IrreducibleSpace Y] [IrreducibleSpace T] (ft : Xt ⟶ Y) (α : T ⟶ Y)
    (hα : α (genericPoint T) = genericPoint Y)
    (gi : GeometricallyIrreducible (ft.fiberToSpecResidueField (genericPoint Y)))
    (z : ↥(pullback ft α)) (hz : pullback.snd ft α z = genericPoint T)
    (hmax : ∀ z', z' ⤳ z → z ⤳ z') :
    pullback.fst ft α z = genericPoint Xt := by
  classical
  have gi' : GeometricallyIrreducible (ft.fiberToSpecResidueField (α (genericPoint T))) := by
    rw [hα]; exact gi
  have hfz : ft (pullback.fst ft α z) = genericPoint Y := by
    have h1 : ft (pullback.fst ft α z) = α (pullback.snd ft α z) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    rw [h1, hz, hα]
  set η := genericPoint T with hη
  set κ := Spec.map (α.residueFieldMap η) with hκ
  let W := pullback (ft.fiberToSpecResidueField (α η)) κ
  haveI : IrreducibleSpace W := inferInstance
  have hA : IsPullback (Scheme.Hom.fiberι ft (α η)) (ft.fiberToSpecResidueField (α η)) ft
      (Y.fromSpecResidueField (α η)) := IsPullback.of_hasPullback _ _
  have hB : IsPullback (pullback.fst (ft.fiberToSpecResidueField (α η)) κ)
      (pullback.snd (ft.fiberToSpecResidueField (α η)) κ)
      (ft.fiberToSpecResidueField (α η)) κ := IsPullback.of_hasPullback _ _
  have hC := hB.paste_horiz hA
  have hcomm : κ ≫ Y.fromSpecResidueField (α η) = T.fromSpecResidueField η ≫ α :=
    α.SpecMap_residueFieldMap_fromSpecResidueField η
  let ι := T.fromSpecResidueField η
  let u : W ⟶ pullback ft α := pullback.lift
    (pullback.fst (ft.fiberToSpecResidueField (α η)) κ ≫ Scheme.Hom.fiberι ft (α η))
    (pullback.snd (ft.fiberToSpecResidueField (α η)) κ ≫ ι)
    (by rw [hC.w, Category.assoc, hcomm])
  have hu1 : u ≫ pullback.fst ft α = pullback.fst (ft.fiberToSpecResidueField (α η)) κ ≫
      Scheme.Hom.fiberι ft (α η) := pullback.lift_fst _ _ _
  have hu2 : u ≫ pullback.snd ft α = pullback.snd (ft.fiberToSpecResidueField (α η)) κ ≫ ι :=
    pullback.lift_snd _ _ _
  have hL : IsPullback u (pullback.snd (ft.fiberToSpecResidueField (α η)) κ)
      (pullback.snd ft α) ι := by
    refine IsPullback.of_right (h₁₂ := pullback.fst ft α) (h₂₂ := α) ?_ hu2
      (IsPullback.of_hasPullback ft α)
    rw [hu1, ← hcomm]
    exact hC
  obtain ⟨pt⟩ : Nonempty (Spec (T.residueField η)) := inferInstance
  have hpt : ι pt = η := Scheme.fromSpecResidueField_apply _ _
  obtain ⟨w1, hw1⟩ : ∃ w1 : W, u w1 = z := by
    obtain ⟨p, hp1, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := pullback.snd ft α) (g := ι) z pt (hz.trans hpt.symm)
    refine ⟨hL.isoPullback.inv p, ?_⟩
    rw [← Scheme.Hom.comp_apply, hL.isoPullback_inv_fst]
    exact hp1
  set w0 : W := genericPoint W with hw0
  have hs : u w0 ⤳ z := by
    rw [← hw1]
    exact (genericPoint_specializes w1).map u.continuous
  have hsz : u w0 = z := ((hs.antisymm (hmax _ hs)).eq)
  set ξ := genericPoint Xt with hξ
  have hξ1 : ft ξ = genericPoint Y := by
    have h1 : ft ξ ⤳ ft (pullback.fst ft α z) :=
      (genericPoint_specializes _).map ft.continuous
    rw [hfz] at h1
    exact ((genericPoint_specializes _).antisymm h1).eq.symm
  have hξ2 : ξ ∈ Set.range (Scheme.Hom.fiberι ft (α η)) := by
    rw [Scheme.Hom.range_fiberι]
    show ft ξ = α η
    rw [hξ1, hα]
  obtain ⟨q, hq⟩ := hξ2
  obtain ⟨w2, hw2, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := ft.fiberToSpecResidueField (α η)) (g := κ) q pt
    (@Subsingleton.elim _ (inferInstanceAs (Subsingleton (PrimeSpectrum
      (Y.residueField (α η))))) _ _)
  have hx : pullback.fst ft α z ⤳ ξ := by
    rw [← hsz]
    have h3 : pullback.fst ft α (u w2) = ξ := by
      rw [← Scheme.Hom.comp_apply, hu1, Scheme.Hom.comp_apply, hw2, hq]
    have h2 := ((genericPoint_specializes w2).map u.continuous).map
      (pullback.fst ft α).continuous
    rwa [h3] at h2
  exact ((genericPoint_specializes _).antisymm hx).eq.symm

/-- If `f̃ : X̃ ⟶ Y` has geometrically irreducible generic fibre, `α : T ⟶ Y` is surjective and
universally closed, and `V` maps surjectively onto an irreducible component `Z` of `X̃ ×_Y T`
dominating `T`, compatibly with maps `ρ : V ⟶ X̃` and `h : V ⟶ T`, then `ρ` is surjective. -/
private theorem surjective_of_component {Xt Y T V : Scheme.{u}} [IrreducibleSpace Xt]
    [IrreducibleSpace Y] [IrreducibleSpace T] (ft : Xt ⟶ Y) (α : T ⟶ Y) [UniversallyClosed α]
    (hsurj : Function.Surjective α)
    (gi : GeometricallyIrreducible (ft.fiberToSpecResidueField (genericPoint Y)))
    (ρ : V ⟶ Xt) (h : V ⟶ T) (w : ρ ≫ ft = h ≫ α)
    (Z : Set ↥(pullback ft α)) (hZ : Z ∈ irreducibleComponents ↥(pullback ft α))
    (hd : Dense (pullback.snd ft α '' Z))
    (ℓ : V ⟶ (Scheme.IdealSheafData.vanishingIdeal
      ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩).subscheme)
    (hℓ : ℓ ≫ Scheme.IdealSheafData.subschemeι _ = pullback.lift ρ h w)
    (hℓs : Function.Surjective ℓ) : Function.Surjective ρ := by
  have hZ' := hZ
  rw [irreducibleComponents_eq_maximals_closed] at hZ'
  obtain ⟨hZc, hZi⟩ := hZ'.1
  obtain ⟨z, hz⟩ := QuasiSober.sober hZi hZc
  have hzZ : z ∈ Z := hz.mem
  have hsnd : pullback.snd ft α z = genericPoint T := by
    have : closure {pullback.snd ft α z} = Set.univ := by
      apply Set.eq_univ_of_univ_subset
      rw [← hd.closure_eq]
      refine closure_minimal ?_ isClosed_closure
      rintro _ ⟨z', hz', rfl⟩
      exact ((hz.specializes hz').map (Scheme.Hom.continuous _)).mem_closure
    exact (isGenericPoint_def.mpr this).eq (genericPoint_spec T)
  have hα : α (genericPoint T) = genericPoint Y := by
    have : closure {α (genericPoint T)} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      obtain ⟨t, rfl⟩ := hsurj y
      exact ((genericPoint_specializes t).map α.continuous).mem_closure
    exact (isGenericPoint_def.mpr this).eq (genericPoint_spec Y)
  have hmax : ∀ z', z' ⤳ z → z ⤳ z' := by
    intro z' hz'
    have h1 : Z ⊆ closure {z'} := by
      rw [← hz.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hz'))
        isClosed_closure
    have h2 := hZ'.2 ⟨isClosed_closure, isIrreducible_singleton.closure⟩ h1
    exact specializes_iff_mem_closure.mpr (hz.def ▸ (h2 (subset_closure rfl)))
  have hfst := fst_genericPoint_of_pullback ft α hα gi z hsnd hmax
  have hcl : IsClosed (pullback.fst ft α '' Z) := Scheme.Hom.isClosedMap _ Z hZc
  have huniv : pullback.fst ft α '' Z = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec Xt).def]
    exact closure_minimal (Set.singleton_subset_iff.mpr ⟨z, hzZ, hfst⟩) hcl
  intro x
  have hx : x ∈ pullback.fst ft α '' Z := huniv ▸ Set.mem_univ x
  obtain ⟨z', hz', rfl⟩ := hx
  have hz'r : z' ∈ Set.range (Scheme.IdealSheafData.subschemeι
      (Scheme.IdealSheafData.vanishingIdeal ⟨Z, isClosed_of_mem_irreducibleComponents Z hZ⟩)) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact (Scheme.IdealSheafData.coe_support_vanishingIdeal _).symm ▸ hz'
  obtain ⟨c, rfl⟩ := hz'r
  obtain ⟨v, rfl⟩ := hℓs c
  refine ⟨v, ?_⟩
  have : (ℓ ≫ Scheme.IdealSheafData.subschemeι _ ≫ pullback.fst ft α) v =
      ρ v := by
    rw [← Category.assoc, hℓ, pullback.lift_fst]
  rw [← this]
  rfl

/-- A dominant morphism `ℓ : V ⟶ Z` to a closed subscheme `Z` of `X̃ ×_Y T`, such that
`V ⟶ Z ⟶ X̃ ×_Y T ⟶ T` is proper, is surjective, when `X̃ ⟶ X`, `X ⟶ S` and `T ⟶ Y` are
separated. -/
private theorem surjective_of_isProper_comp {Xt X Y T V Zs S : Scheme.{u}} (π : Xt ⟶ X)
    (f : X ⟶ Y) (sX : X ⟶ S) (sY : Y ⟶ S) (hc : f ≫ sY = sX) [IsSeparated π] [IsSeparated sX]
    (α : T ⟶ Y) [IsSeparated α] (sT : T ⟶ S) (hT : α ≫ sY = sT) (ρ : V ⟶ Xt) (h : V ⟶ T)
    (w : ρ ≫ π ≫ f = h ≫ α) [IsProper (h ≫ sT)] (ι : Zs ⟶ pullback (π ≫ f) α)
    [IsClosedImmersion ι] (ℓ : V ⟶ Zs) (hℓ : ℓ ≫ ι = pullback.lift ρ h (by simpa using w))
    [IsDominant ℓ] : Function.Surjective ℓ := by
  have hsep : IsSeparated (ι ≫ pullback.fst (π ≫ f) α ≫ π ≫ sX) := inferInstance
  have hℓg : ℓ ≫ ι ≫ pullback.fst (π ≫ f) α ≫ π ≫ sX = h ≫ sT := by
    rw [← Category.assoc, hℓ, pullback.lift_fst_assoc, ← hc, ← Category.assoc, ← Category.assoc,
      Category.assoc ρ, w, Category.assoc, hT]
  haveI : IsProper (ℓ ≫ ι ≫ pullback.fst (π ≫ f) α ≫ π ≫ sX) := by
    rw [hℓg]
    infer_instance
  haveI : IsProper ℓ := IsProper.of_comp ℓ (ι ≫ pullback.fst (π ≫ f) α ≫ π ≫ sX)
  have h1 : IsClosed (Set.range ℓ) := (Scheme.Hom.isClosedMap ℓ).isClosed_range
  have h2 : DenseRange ℓ := IsDominant.denseRange
  rw [← Set.range_eq_univ, ← h1.closure_eq, h2.closure_range]

/-- **A semistable root model dominates the root cover.** Let `f : X ⟶ Y` be a contraction of
`k`-varieties, `k` of characteristic zero and `X` normal, and let `(b, φ)` be normalized for `f`
with `b ≥ 1` and `t^b - 1` split over `k(X)`. For a semistable root model
`(T, ω_T, α, Σ_T, V, h, ρ, ν)` of `f`, the morphism `ρ : V ⟶ X̃` to the root cover is
surjective. -/
@[mmp "lem_msp_model_dominant_root_cover"]
public theorem IsSemistableRootModel.surjective_ρ {k : Type u} [Field k] [CharZero k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} [IsDominant f]
    (hf : IsContraction k sY sX f) {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : RDivisor X}
    {b : ℕ} {φ : (RationalFunctions X)ˣ} (hφ : IsNormalizedData f b φ) (hb : 0 < b)
    (hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits) {D : QDivisor Y}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{u}} {gV : rootsOfUnity b k → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    {XT : Scheme.{u}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω B b φ D sT nT ωT α SigmaT gV h ρ νX fT BXT φT DT ν) :
    Surjective ρ := by
  classical
  have hfield : IsField (AdjoinRoot (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    IsNormalizedData.isField_adjoinRoot hφ hb hsplit
  haveI : Fact (Irreducible (Polynomial.X ^ b -
      C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))) :=
    ⟨AdjoinRoot.isField_iff_irreducible.mp hfield⟩
  have gi := rc_geometricallyIntegral sY hf.isIso_app hφ hb hsplit
  set j := Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)))))) ≫
      X.fromSpecStalk (genericPoint X) with hj
  haveI : IsIntegral j.normalization := inferInstance
  obtain ⟨Z, hZ, hd, ℓ, hℓ, hbir⟩ := hM.exists_isBirationalMorphism
  haveI : IsSeparated sY := hf.isVariety_target.toIsSeparated
  haveI : IsProper (α ≫ sY) := by
    rw [hM.α_comp_sY]
    exact (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_T.isProjective).isProper
  haveI : IsProper α := IsProper.of_comp α sY
  haveI : IsDominant ℓ := hbir.isDominant
  haveI : IsSeparated sX := hf.isVariety_source.toIsSeparated
  haveI : IsSeparated j.fromNormalization := inferInstance
  haveI : IsProper (h ≫ sT) :=
    (IsProjectiveMorphism.isProjective hM.isProjectiveVariety_V.isProjective).isProper
  have hℓs : Function.Surjective ℓ :=
    surjective_of_isProper_comp j.fromNormalization f sX sY hf.comp_eq α sT hM.α_comp_sY ρ h
      hM.ρ_comp _ ℓ hℓ
  haveI : GeometricallyIrreducible
      ((j.fromNormalization ≫ f).fiberToSpecResidueField (genericPoint Y)) := inferInstance
  exact ⟨surjective_of_component (j.fromNormalization ≫ f) α hM.surjective_α.surj inferInstance ρ h
    hM.ρ_comp Z hZ hd ℓ hℓ hℓs⟩

end MMP.Flips

end
