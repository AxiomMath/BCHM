module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.DiagonalizablePoints
public import MMP.AlgebraicGeometry.Toroidal.Quotient.EquivariantChart.DiagonalizablePointsAux

/-!
# Equivariance under a finite diagonalizable group is tested on its points

Let `k` be an algebraically closed field of characteristic zero and `N` a finite abelian group,
so that the diagonalizable group scheme `H = Spec k[N]` over `Spec k` is the constant group
scheme on its `k`-points, the characters `N → kˣ`. Let `H` act on schemes `X` and `Y` over `k`.
For a `k`-point `h` of `H`, the action of `h` on `X` is the composite
`σ^X_h : X ≅ {h} ×_k X ⟶ H ×_k X ⟶ X`. A morphism `φ : X ⟶ Y` over `k` is `H`-equivariant if and
only if `φ ∘ σ^X_h = σ^Y_h ∘ φ` for every `k`-point `h` of `H`: since `H ×_k X` is the disjoint
union of the open and closed subschemes `{h} ×_k X ≅ X`, two morphisms out of it agree as soon as
they agree on every `{h} ×_k X`.

## Main results

* `isModHom_iff_forall_point_smul_comp`: a morphism of `H`-schemes over `k` is a homomorphism
  of `H`-module objects if and only if it commutes with the action of every `k`-point of `H`.

## Implementation notes

* The group `H` is the diagonalizable group scheme `Spec k[N]` of the finite abelian group `N`, a
  group object in schemes over `Spec k` (`AlgebraicGeometry.instGrpObjSpecAsOverSpec`). Actions
  are `CategoryTheory.ModObj` structures and equivariance is `CategoryTheory.IsModHom`.
* A point `h ∈ H` is a `k`-point `𝟙_ (Over (Spec k)) ⟶ H`; the embedding
  `X ≅ {h} ×_k X ⟶ H ×_k X` is `lift (toUnit X ≫ h) (𝟙 X)`.
* Abramovich and Karu work over `ℂ`; here `k` is any algebraically closed field of characteristic
  zero.
* Instead of decomposing `H ×_k X` as a coproduct, the proof uses that the embeddings
  `X ⟶ H ×_k X` attached to the points of `H` are open immersions (base changes of the open
  immersions `Spec k ⟶ Spec k[N]` given by the factors of `k[N] ≅ ∏_ψ k`) whose images cover
  `H ×_k X`, and that morphisms of schemes agree if they agree on an open cover.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

private lemma isPullback_lift_left {S : Scheme.{u}} {H X : Over S} (h : 𝟙_ (Over S) ⟶ H) :
    IsPullback (lift (toUnit X ≫ h) (𝟙 X)).left X.hom (fst H X).left h.left := by
  have hw : h.left ≫ H.hom = 𝟙 S := by simpa using Over.w h
  have h' : IsPullback (snd H X).left (fst H X).left X.hom H.hom :=
    (IsPullback.of_hasPullback H.hom X.hom).flip
  refine IsPullback.of_right (h₁₂ := (snd H X).left) (h₂₂ := H.hom) ?_ ?_ h'
  · have : (lift (toUnit X ≫ h) (𝟙 X)).left ≫ (snd H X).left = 𝟙 _ := by
      rw [← Over.comp_left]; simp
    rw [this, hw]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  · rw [← Over.comp_left]; simp

private lemma hom_ext_of_points {S : Scheme.{u}} {H X Y : Over S} {I : Type*}
    (hs : I → (𝟙_ (Over S) ⟶ H))
    (hopen : ∀ i, IsOpenImmersion (hs i).left)
    (hcov : ∀ p : H.left, ∃ i, p ∈ Set.range (hs i).left)
    (f g : H ⊗ X ⟶ Y)
    (h : ∀ i, lift (toUnit X ≫ hs i) (𝟙 X) ≫ f = lift (toUnit X ≫ hs i) (𝟙 X) ≫ g) : f = g := by
  ext1
  let 𝒰 : Scheme.Cover (Scheme.precoverage (@IsOpenImmersion)) (H ⊗ X).left :=
    Scheme.Cover.mkOfCovers I (fun _ => X.left) (fun i => (lift (toUnit X ≫ hs i) (𝟙 X)).left)
      ?_ ?_
  · refine 𝒰.hom_ext _ _ fun i => ?_
    have := congrArg (·.left) (h i)
    simp only [Over.comp_left] at this
    exact this
  · intro t
    obtain ⟨i, s, hs'⟩ := hcov ((fst H X).left t)
    have hP := isPullback_lift_left (X := X) (hs i)
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := (fst H X).left) (g := (hs i).left) t s hs'.symm
    refine ⟨i, hP.isoPullback.inv z, ?_⟩
    change (lift (toUnit X ≫ hs i) (𝟙 X)).left (hP.isoPullback.inv z) = t
    rw [← Scheme.Hom.comp_apply, hP.isoPullback_inv_fst, hz1]
  · intro i
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (isPullback_lift_left (X := X) (hs i)).flip (hopen i)

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]

private lemma spec_lift_comp (ψ : AddChar N k) :
    Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k N ψ.toMonoidHom).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k N))) =
        𝟙 (Spec (.of k)) := by
  rw [← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  simp

/-- The `k`-point of `Spec k[N]` given by an additive character `ψ : N → k`. -/
private noncomputable def pt (ψ : AddChar N k) : 𝟙_ (Over (Spec (.of k))) ⟶
    (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)) :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.lift k k N ψ.toMonoidHom).toRingHom)) (by
    simp only [OverClass.asOver_hom, specOverSpec_over]
    exact spec_lift_comp ψ)

private lemma isOpenImmersion_eval_comp {A ι : Type u} [CommRing A] (e : A ≃+* (ι → k)) (i : ι) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ι => k) i)) ≫
      Spec.map e.toCommRingCatIso.hom) := by
  infer_instance

private lemma pt_open [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)]
    (ψ : AddChar N k) : IsOpenImmersion (pt ψ).left := by
  have hb := MMP.bijective_addMonoidAlgebra_lift_addChar (k := k) (N := N)
  let Φ := Pi.algHom k (fun _ : AddChar N k ↦ k)
    fun ψ ↦ AddMonoidAlgebra.lift k k N ψ.toMonoidHom
  let e : AddMonoidAlgebra k N ≃+* (AddChar N k → k) := RingEquiv.ofBijective Φ hb
  have : (pt ψ).left =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : AddChar N k => k) ψ)) ≫
        Spec.map e.toCommRingCatIso.hom := by
    rw [← Spec.map_comp]
    rfl
  rw [this]
  exact isOpenImmersion_eval_comp e ψ

private lemma finite_addChar [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Finite (AddChar N k) :=
  Nat.finite_of_card_ne_zero (by
    rw [Helpers_lem_tzn1_qt_equivariant_neighbourhood_points.card_addChar_eq (k := k) (N := N)]
    exact Nat.card_pos.ne')

private lemma pt_cov [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)]
    (p : Spec (.of (AddMonoidAlgebra k N))) : ∃ ψ : AddChar N k, p ∈ Set.range (pt ψ).left := by
  have hb := MMP.bijective_addMonoidAlgebra_lift_addChar (k := k) (N := N)
  haveI := finite_addChar (k := k) (N := N)
  let Φ := Pi.algHom k (fun _ : AddChar N k ↦ k)
    fun ψ ↦ AddMonoidAlgebra.lift k k N ψ.toMonoidHom
  let e : AddMonoidAlgebra k N ≃+* (AddChar N k → k) := RingEquiv.ofBijective Φ hb
  have h := PrimeSpectrum.iUnion_range_comap_comp_evalRingHom (R := fun _ : AddChar N k => k)
    (e : AddMonoidAlgebra k N →+* (AddChar N k → k))
  let p' : PrimeSpectrum (AddMonoidAlgebra k N) := p
  have hp : p' ∈ Set.range
      (PrimeSpectrum.comap (e : AddMonoidAlgebra k N →+* (AddChar N k → k))) :=
    ⟨PrimeSpectrum.comap (e.symm : (AddChar N k → k) →+* AddMonoidAlgebra k N) p', by
      rw [← PrimeSpectrum.comap_comp_apply]
      have : (e.symm : (AddChar N k → k) →+* AddMonoidAlgebra k N).comp
          (e : AddMonoidAlgebra k N →+* (AddChar N k → k)) = RingHom.id _ :=
        RingHom.ext e.symm_apply_apply
      rw [this]
      rfl⟩
  rw [← h] at hp
  obtain ⟨ψ, hψ⟩ := Set.mem_iUnion.mp hp
  exact ⟨ψ, hψ⟩

/-- **Equivariance is tested on points.** Let the finite diagonalizable group `H = Spec k[N]`
act on schemes `X` and `Y` over an algebraically closed field `k` of characteristic zero. A
morphism `φ : X ⟶ Y` over `k` is `H`-equivariant if and only if, for every `k`-point `h` of `H`,
`φ` intertwines the actions `σ^X_h = act_X ∘ (h × 𝟙)` and `σ^Y_h = act_Y ∘ (h × 𝟙)`. -/
@[mmp "lem_tzn1_qt_equivariant_neighbourhood_equivariance"]
public theorem isModHom_iff_forall_point_smul_comp {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {N : Type u} [AddCommGroup N] [Finite N] {X Y : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) Y] (φ : X ⟶ Y) :
    IsModHom ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) φ ↔
      ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶ (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
        lift (toUnit X ≫ h) (𝟙 X) ≫
            ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
              (X := X) ≫ φ =
          φ ≫ lift (toUnit Y ≫ h) (𝟙 Y) ≫
            ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
              (X := Y) := by
  haveI : NeZero (AddMonoid.exponent N) := ⟨AddMonoid.exponent_ne_zero_of_finite⟩
  have key : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      lift (toUnit X ≫ h) (𝟙 X) ≫
        (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)) ◁ φ =
        φ ≫ lift (toUnit Y ≫ h) (𝟙 Y) := by
    intro h
    ext <;> simp
  have key' : ∀ h : 𝟙_ (Over (Spec (.of k))) ⟶
      (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)),
      lift (toUnit X ≫ h) (𝟙 X) ≫ MonoidalLeftActionStruct.actionHomRight
        ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) φ =
        φ ≫ lift (toUnit Y ≫ h) (𝟙 Y) := key
  constructor
  · intro hφ h
    rw [hφ.smul_hom, ← Category.assoc, key' h, Category.assoc]
  · intro H
    refine ⟨hom_ext_of_points pt pt_open pt_cov _ _ fun ψ => ?_⟩
    rw [H (pt ψ), ← Category.assoc φ, ← key' (pt ψ), Category.assoc]

end MMP
