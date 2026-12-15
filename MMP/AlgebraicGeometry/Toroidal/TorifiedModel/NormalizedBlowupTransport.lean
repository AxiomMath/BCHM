module
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLift
import all MMP.AlgebraicGeometry.Normalization.BlowupActionLift

/-!
# Normalized blow-ups along an equivariant isomorphism

Let a group scheme `G` act on schemes `Z₁`, `Z₂`, let `β : Z₁ ⟶ Z₂` be a `G`-equivariant
isomorphism, `J₂ ⊆ 𝒪_{Z₂}` a `G`-stable ideal sheaf, `act* J₂ · 𝒪_{G × Z₂} = pr* J₂ · 𝒪_{G × Z₂}`,
and `J₁ = β⁻¹ J₂ · 𝒪_{Z₁}`. For `i = 1, 2` let `b_i : Z'_i ⟶ Z_i` be the normalization of the
blow-up `Bl_{J_i} Z_i` composed with the blow-up morphism, and let `G` act on `Z'_i` so that `b_i`
is equivariant. Then there is a `G`-equivariant isomorphism `β' : Z'₁ ⟶ Z'₂` with
`b₂ ∘ β' = β ∘ b₁`.

The isomorphism comes from the universal properties of the blow-up and of the normalization,
applied to `β` and to its inverse. Its equivariance follows from the uniqueness of the action on
the normalized blow-up of a stable ideal (`existsUnique_modObj_normalization_blowUp`).

## Main results

* `exists_isIso_isModHom_normalization_blowUp_of_isIso`: an equivariant isomorphism of `G`-schemes
  lifts to an equivariant isomorphism of the normalized blow-ups of corresponding ideals.

## Implementation notes

* As in `existsUnique_modObj_normalization_blowUp`, everything lives in `Over S`: `G` is a group
  object with `G.hom` smooth, actions are `CategoryTheory.ModObj` structures, equivariance is
  `CategoryTheory.IsModHom`, `act` is `ModObj.smul` and `pr` is `CartesianMonoidalCategory.snd`.
  The normalized blow-up `Z'_i` is an `S`-scheme through `b_i`.
* Abramovich and Temkin [AT17] work over `ℂ`, with `G` a finite diagonalizable group and `Z_i`
  normal of finite type. Here the base `S` is arbitrary, `G` is any smooth group scheme over `S`,
  and only `Z₂` is assumed locally noetherian and normal; `Z₁` inherits both properties through
  `β`. The normalizations take as arguments proofs `hX₁`, `hX₂` that the quasi-compact opens of
  the blow-ups have finitely many irreducible components.
* The ideal `J₁` is an argument together with the equation `J₁ = J₂.comap β.left`, so that
  it may be given in any form equal to the inverse image of `J₂`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*,
  J. Algebra 472 (2017), arXiv:1506.00735][AT17]
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

/-- A morphism pulling `L` back to `K` lifts to the blow-ups. -/
private theorem exists_lift_blowUp_aux {X Y : Scheme.{u}} (K : X.IdealSheafData)
    (L : Y.IdealSheafData) (f : X ⟶ Y) (hf : L.comap f = K) :
    ∃ φ : blowUp K ⟶ blowUp L, φ ≫ blowUpToBase L = blowUpToBase K ≫ f := by
  have hK := Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal K
  obtain ⟨φ, hφ, -⟩ := existsUnique_comp_blowUpToBase_eq L (blowUpToBase K ≫ f) (by
    rw [Scheme.IdealSheafData.comap_comp, hf]; exact hK)
  exact ⟨φ, hφ⟩

/-- An isomorphism pulling `L` back to `K` lifts to an isomorphism of blow-ups. -/
private theorem exists_iso_blowUp_aux {X Y : Scheme.{u}} (K : X.IdealSheafData)
    (L : Y.IdealSheafData) (f : X ⟶ Y) [IsIso f] (hf : L.comap f = K) :
    ∃ φ : blowUp K ⟶ blowUp L, IsIso φ ∧ φ ≫ blowUpToBase L = blowUpToBase K ≫ f := by
  have hg : K.comap (inv f) = L := by
    rw [← hf, ← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  obtain ⟨φ, hφ⟩ := exists_lift_blowUp_aux K L f hf
  obtain ⟨ψ, hψ⟩ := exists_lift_blowUp_aux L K (inv f) hg
  have hidK := existsUnique_comp_blowUpToBase_eq K (blowUpToBase K)
    (Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal K)
  have hidL := existsUnique_comp_blowUpToBase_eq L (blowUpToBase L)
    (Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal L)
  refine ⟨φ, ⟨ψ, ?_, ?_⟩, hφ⟩
  · exact hidK.unique (by rw [Category.assoc, hψ, ← Category.assoc, hφ, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]) (Category.id_comp _)
  · exact hidL.unique (by rw [Category.assoc, hφ, ← Category.assoc, hψ, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]) (Category.id_comp _)

/-- An isomorphism lifts to an isomorphism of normalizations. -/
private theorem exists_iso_normalization_aux {X Y : Scheme.{u}}
    (hX : ∀ U : X.Opens, IsCompact (U : Set X) → (irreducibleComponents U).Finite)
    (hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite)
    (φ : X ⟶ Y) [IsIso φ] :
    ∃ φ' : X.normalizationScheme hX ⟶ Y.normalizationScheme hY, IsIso φ' ∧
      φ' ≫ Y.normalization hY = X.normalization hX ≫ φ := by
  haveI : IsNormal (X.normalizationScheme hX) := Scheme.isNormal_normalizationScheme _ hX
  haveI : IsNormal (Y.normalizationScheme hY) := Scheme.isNormal_normalizationScheme _ hY
  have hl : ∀ {A B : Scheme.{u}}
      (hA : ∀ U : A.Opens, IsCompact (U : Set A) → (irreducibleComponents U).Finite)
      (hB : ∀ U : B.Opens, IsCompact (U : Set B) → (irreducibleComponents U).Finite)
      (f : A ⟶ B) [IsIso f],
      ∀ η ∈ genericPoints (A.normalizationScheme hA), (A.normalization hA ≫ f) η ∈
        genericPoints B := by
    intro A B hA hB f _ η hη
    rw [Scheme.Hom.comp_apply]
    exact mem_genericPoints_of_flat f (Scheme.normalization_mem_genericPoints A hA hη)
  obtain ⟨a, ha, -⟩ := existsUnique_lift_normalization hY (X.normalization hX ≫ φ) (hl hX hY φ)
  obtain ⟨b, hb, -⟩ := existsUnique_lift_normalization hX (Y.normalization hY ≫ inv φ)
    (hl hY hX (inv φ))
  have hX0 := existsUnique_lift_normalization hX (X.normalization hX)
    (fun η hη => Scheme.normalization_mem_genericPoints X hX hη)
  have hY0 := existsUnique_lift_normalization hY (Y.normalization hY)
    (fun η hη => Scheme.normalization_mem_genericPoints Y hY hη)
  refine ⟨a, ⟨b, ?_, ?_⟩, ha⟩
  · exact hX0.unique (by rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]) (Category.id_comp _)
  · exact hY0.unique (by rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]) (Category.id_comp _)

/-- **Normalized blow-ups along an equivariant isomorphism.** Let a smooth group scheme `G` over
`S` act on `S`-schemes `Z₁`, `Z₂`, with `Z₂` locally noetherian and normal, let `β : Z₁ ⟶ Z₂` be a
`G`-equivariant isomorphism, `J₂` an ideal sheaf on `Z₂` with `act* J₂ = pr* J₂` on `G × Z₂`, and
`J₁ = β⁻¹ J₂ · 𝒪_{Z₁}`. Let `b_i : Z'_i ⟶ Z_i` be the normalization of `Bl_{J_i} Z_i` followed by
the blow-up morphism, and let `G` act on `Z'_i` so that `b_i` is equivariant. Then there is a
`G`-equivariant isomorphism `β' : Z'₁ ⟶ Z'₂` with `b₂ ∘ β' = β ∘ b₁`. -/
@[mmp "lem_tzn1_qt_model_torific_transport"]
public theorem exists_isIso_isModHom_normalization_blowUp_of_isIso {S : Scheme.{u}}
    (G : Over S) [GrpObj G] [Smooth G.hom] {Z₁ Z₂ : Over S} [ModObj G Z₁] [ModObj G Z₂]
    [IsLocallyNoetherian Z₂.left] [IsNormal Z₂.left]
    (β : Z₁ ⟶ Z₂) [IsIso β] (hβ : IsModHom G β)
    (J₂ : Z₂.left.IdealSheafData)
    (hJ₂ : J₂.comap (ModObj.smul (M := G) (X := Z₂)).left = J₂.comap (snd G Z₂).left)
    (J₁ : Z₁.left.IdealSheafData) (hJ₁ : J₁ = J₂.comap β.left)
    (hX₁ : ∀ U : (blowUp J₁).Opens, IsCompact (U : Set (blowUp J₁)) →
      (irreducibleComponents U).Finite)
    (hX₂ : ∀ U : (blowUp J₂).Opens, IsCompact (U : Set (blowUp J₂)) →
      (irreducibleComponents U).Finite) :
    -- the normalized blow-ups `Z'_i`, as `S`-schemes through `b_i`
    let Z₁' : Over S := Over.mk ((blowUp J₁).normalization hX₁ ≫ blowUpToBase J₁ ≫ Z₁.hom)
    let Z₂' : Over S := Over.mk ((blowUp J₂).normalization hX₂ ≫ blowUpToBase J₂ ≫ Z₂.hom)
    -- the normalized blow-up morphisms `b_i : Z'_i ⟶ Z_i`
    let b₁ : Z₁' ⟶ Z₁ := Over.homMk ((blowUp J₁).normalization hX₁ ≫ blowUpToBase J₁)
    let b₂ : Z₂' ⟶ Z₂ := Over.homMk ((blowUp J₂).normalization hX₂ ≫ blowUpToBase J₂)
    ∀ [ModObj G Z₁'] [ModObj G Z₂'], IsModHom G b₁ → IsModHom G b₂ →
      ∃ β' : Z₁' ⟶ Z₂', IsIso β' ∧ IsModHom G β' ∧ β' ≫ b₂ = b₁ ≫ β := by
  subst hJ₁
  intro Z₁' Z₂' b₁ b₂ _ _ hb₁ hb₂
  haveI : IsIso β.left := inferInstance
  obtain ⟨φ, hφiso, hφ⟩ := exists_iso_blowUp_aux (J₂.comap β.left) J₂ β.left rfl
  obtain ⟨φ', hφ'iso, hφ'⟩ := exists_iso_normalization_aux hX₁ hX₂ φ
  have hw : φ' ≫ Z₂'.hom = Z₁'.hom := by
    show φ' ≫ (blowUp J₂).normalization hX₂ ≫ blowUpToBase J₂ ≫ Z₂.hom =
      (blowUp (J₂.comap β.left)).normalization hX₁ ≫ blowUpToBase (J₂.comap β.left) ≫ Z₁.hom
    rw [reassoc_of% hφ', reassoc_of% hφ, Over.w β]
  let β' : Z₁' ⟶ Z₂' := Over.homMk φ' hw
  have hcomm : β' ≫ b₂ = b₁ ≫ β := by
    apply Over.OverMorphism.ext
    show φ' ≫ (blowUp J₂).normalization hX₂ ≫ blowUpToBase J₂ =
      ((blowUp (J₂.comap β.left)).normalization hX₁ ≫ blowUpToBase (J₂.comap β.left)) ≫ β.left
    rw [reassoc_of% hφ', hφ, Category.assoc]
  haveI : IsIso β'.left := hφ'iso
  haveI : IsIso ((Over.forget S).map β') := (inferInstance : IsIso β'.left)
  haveI : IsIso β' := isIso_of_reflects_iso β' (Over.forget S)
  have hb₁' : ModObj.smul (M := G) (X := Z₁') ≫ b₁ = G ◁ b₁ ≫ ModObj.smul (M := G) (X := Z₁) :=
    hb₁.smul_hom
  have hb₂' : ModObj.smul (M := G) (X := Z₂') ≫ b₂ = G ◁ b₂ ≫ ModObj.smul (M := G) (X := Z₂) :=
    hb₂.smul_hom
  have hβ' : ModObj.smul (M := G) (X := Z₁) ≫ β = G ◁ β ≫ ModObj.smul (M := G) (X := Z₂) :=
    hβ.smul_hom
  refine ⟨β', inferInstance, ?_, hcomm⟩
  haveI hnorm₁ : IsNormal Z₁'.left :=
    Scheme.isNormal_normalizationScheme _ hX₁
  haveI hsm : Smooth (snd G Z₁').left := smooth_snd_left_aux G Z₁'
  haveI : IsNormal (G ⊗ Z₁').left := isNormal_of_smooth (snd G Z₁').left
  haveI : UniversallyOpen (snd G Z₁').left := UniversallyOpen.of_flat _
  have hq : IsOpenMap (snd G Z₁' ≫ β').left :=
    (Scheme.Hom.isOpenEmbedding β'.left).isOpenMap.comp (snd G Z₁').left.isOpenMap
  have key := ext_over_aux G Z₂ J₂ hJ₂ hX₂ (G ⊗ Z₁') (snd G Z₁' ≫ β') hq
    (G ◁ b₁ ≫ G ◁ β) (by
      simp only [Category.assoc, whiskerLeft_snd_assoc, whiskerLeft_snd]
      exact congrArg (fun t => snd G Z₁' ≫ t) hcomm.symm)
    (f₁ := ModObj.smul (M := G) (X := Z₁') ≫ β') (f₂ := G ◁ β' ≫ ModObj.smul (M := G) (X := Z₂'))
    (by
      rw [Category.assoc]
      change ModObj.smul (M := G) (X := Z₁') ≫ β' ≫ b₂ = _
      rw [hcomm, ← Category.assoc, hb₁', Category.assoc, hβ']
      simp only [Category.assoc])
    (by
      rw [Category.assoc]
      change G ◁ β' ≫ ModObj.smul (M := G) (X := Z₂') ≫ b₂ = _
      rw [hb₂', ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hcomm,
        MonoidalCategory.whiskerLeft_comp])
  exact ⟨key⟩

end MMP
