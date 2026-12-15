module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.FiniteKernelCharactersAux

/-!
Helpers of card `lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Limits
open scoped MonObj
attribute [local instance] Hom.group


attribute [local instance] Hom.group




/-- The pullback of the inclusion of a point `s : 𝟙_ ⟶ G` along the projection `G ⊗ Y ⟶ G` is
`Y ⟶ G ⊗ Y`. -/
lemma isPullback_lift_toUnit {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G Y : C) (s : 𝟙_ C ⟶ G) :
    IsPullback (lift (toUnit Y ≫ s) (𝟙 Y)) (toUnit Y) (fst G Y) s := by
  refine IsPullback.of_isLimit' ⟨by simp⟩
    (PullbackCone.IsLimit.mk _ (fun c => c.fst ≫ snd G Y) ?_ ?_ ?_)
  · intro c
    have h : c.fst ≫ fst G Y = toUnit c.pt ≫ s := by
      rw [PullbackCone.condition, toUnit_unique c.snd (toUnit _)]
    apply CartesianMonoidalCategory.hom_ext
    · simp [h]
    · simp
  · intro c
    exact toUnit_unique _ _
  · intro c m h1 h2
    rw [← h1]; simp

/-- If the points of `G` form a coproduct cofan of `G` in `Scheme`, then for every `Y` the
inclusions `Y ⟶ G ⊗ Y` indexed by the points form a coproduct cofan of `G ⊗ Y` in `Over S`:
coproducts are stable under pullback in `Scheme`. -/
lemma isColimit_tensor_points {S : Scheme} (G : Over S)
    [Finite (𝟙_ (Over S) ⟶ G)]
    (hG : IsColimit (Cofan.mk (f := fun _ : 𝟙_ (Over S) ⟶ G => (𝟙_ (Over S)).left) G.left
      (fun s => s.left))) (Y : Over S) :
    Nonempty (IsColimit (Cofan.mk (f := fun _ : 𝟙_ (Over S) ⟶ G => Y) (G ⊗ Y)
      (fun s => lift (toUnit Y ≫ s) (𝟙 Y)))) := by
  have hU := FinitaryPreExtensive.isUniversal_finiteCoproducts hG
  let F' : Discrete (𝟙_ (Over S) ⟶ G) ⥤ Scheme := Discrete.functor (fun _ => Y.left)
  let c' : Cofan (fun _ : 𝟙_ (Over S) ⟶ G => Y.left) := Cofan.mk (G ⊗ Y).left
    (fun s => (lift (toUnit Y ≫ s) (𝟙 Y)).left)
  let α : F' ⟶ Discrete.functor (fun _ : 𝟙_ (Over S) ⟶ G => (𝟙_ (Over S)).left) :=
    Discrete.natTrans (fun _ => (toUnit Y).left)
  have := hU c' α (fst G Y).left ?_ (NatTrans.Equifibered.of_discrete α) ?_
  · obtain ⟨hc'⟩ := this
    exact ⟨isColimitOfReflects (Over.forget S)
      ((Cofan.isColimitMapCoconeEquiv (Over.forget S) _ _).symm hc')⟩
  · ext ⟨s⟩
    simp only [Functor.const_obj_obj, NatTrans.comp_app, Functor.const_map_app]
    show (toUnit Y).left ≫ s.left = (lift (toUnit Y ≫ s) (𝟙 Y)).left ≫ (fst G Y).left
    rw [← Over.comp_left, ← Over.comp_left, lift_fst]
  · rintro ⟨s⟩
    exact (isPullback_lift_toUnit G Y s).map (Over.forget S)

/-- A group object whose points form a coproduct cofan after tensoring with every object acts on
`X` as soon as the points act by automorphisms through a group homomorphism. -/
lemma exists_modObj_of_isColimit {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (G : C) [GrpObj G] (X : C)
    (hcol : ∀ Y : C, Nonempty (IsColimit (Cofan.mk (f := fun _ : 𝟙_ C ⟶ G => Y) (G ⊗ Y)
      (fun s => lift (toUnit Y ≫ s) (𝟙 Y)))))
    (τ : (𝟙_ C ⟶ G) →* Aut X) :
    ∃ _ : ModObj G X, ∀ h : 𝟙_ C ⟶ G,
      lift (toUnit X ≫ h) (𝟙 X) ≫ ModObj.smul (M := G) (X := X) = (τ h).asIso.hom := by
  have hc : ∀ Y : C, IsColimit (Cofan.mk (f := fun _ : 𝟙_ C ⟶ G => Y) (G ⊗ Y)
      (fun s => lift (toUnit Y ≫ s) (𝟙 Y))) := fun Y => (hcol Y).some
  let sm : G ⊗ X ⟶ X := Cofan.IsColimit.desc (hc X) (fun s => (τ s).asIso.hom)
  have hsm : ∀ s, lift (toUnit X ≫ s) (𝟙 X) ≫ sm = (τ s).asIso.hom :=
    fun s => Cofan.IsColimit.fac (hc X) _ s
  have hA : ∀ s t : 𝟙_ C ⟶ G, lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫
      (α_ G G X).inv ≫ μ[G] ▷ X = lift (toUnit X ≫ (s * t)) (𝟙 X) := by
    intro s t
    rw [Hom.mul_def]
    have key : lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫
        (α_ G G X).inv ≫ fst (G ⊗ G) X = toUnit X ≫ lift s t := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    apply CartesianMonoidalCategory.hom_ext
    · have := congrArg (· ≫ μ[G]) key
      simp only [Category.assoc] at this
      simpa using this
    · simp
  have hB : ∀ s : 𝟙_ C ⟶ G, lift (toUnit (G⊗X) ≫ s) (𝟙 (G⊗X)) ≫ G ◁ sm =
      sm ≫ lift (toUnit X ≫ s) (𝟙 X) := by
    intro s
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  refine ⟨{ smul := sm, one_smul := ?_, mul_smul := ?_ }, hsm⟩
  · show η[G] ▷ X ≫ sm = (λ_ X).hom
    rw [← cancel_epi (λ_ X).inv]
    have : (λ_ X).inv ≫ η[G] ▷ X = lift (toUnit X ≫ (1 : 𝟙_ C ⟶ G)) (𝟙 X) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [Hom.one_def]
      · simp
    rw [← Category.assoc, this, hsm, map_one]
    simp
  · show μ[G] ▷ X ≫ sm = (α_ G G X).hom ≫ G ◁ sm ≫ sm
    have key2 : (α_ G G X).inv ≫ μ[G] ▷ X ≫ sm = G ◁ sm ≫ sm := by
      refine Cofan.IsColimit.hom_ext (hc (G ⊗ X)) _ _ fun s => ?_
      refine Cofan.IsColimit.hom_ext (hc X) _ _ fun t => ?_
      change lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫
        (α_ G G X).inv ≫ μ[G] ▷ X ≫ sm = lift (toUnit X ≫ t) (𝟙 X) ≫
          lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫ G ◁ sm ≫ sm
      have e : lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫ G ◁ sm ≫ sm
          = (lift (toUnit X ≫ t) (𝟙 X) ≫ sm) ≫ (lift (toUnit X ≫ s) (𝟙 X) ≫ sm) := by
        rw [← Category.assoc (lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X))), hB s]
        simp only [Category.assoc]
      rw [e, hsm, hsm]
      calc _ = (lift (toUnit X ≫ t) (𝟙 X) ≫ lift (toUnit (G⊗X) ≫ s) (𝟙 (G ⊗ X)) ≫
            (α_ G G X).inv ≫ μ[G] ▷ X) ≫ sm := by simp only [Category.assoc]
        _ = (τ t).asIso.hom ≫ (τ s).asIso.hom := by
            rw [hA, hsm, map_mul, Aut.mul_asIso]; rfl
    calc μ[G] ▷ X ≫ sm = (α_ G G X).hom ≫ (α_ G G X).inv ≫ μ[G] ▷ X ≫ sm := by simp
      _ = _ := by rw [key2]

section Points

/-- The diagonalizable group scheme `Spec k[N]`, as an object over `Spec k`. -/
noncomputable abbrev Hs (k : Type u) [Field k] (N : Type u) [AddCommGroup N] : Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))

/-- The `k`-points of `Spec k[N]`. -/
abbrev Pts (k : Type u) [Field k] (N : Type u) [AddCommGroup N] : Type u :=
  𝟙_ (Over (Spec (.of k))) ⟶ Hs k N

variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N]

/-- The `k`-algebra homomorphism `k[N] → k` of a `k`-point of `Spec k[N]`. -/
noncomputable def ptAlg (s : Pts k N) : AddMonoidAlgebra k N →ₐ[k] k :=
  ((Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k N) (T := k)).symm
    (Helpers_lem_tzn1_qt_kernel_characters.precompEquiv s)).ofConv

lemma left_eq_ptAlg (s : Pts k N) :
    s.left = Spec.map (CommRingCat.ofHom (ptAlg s).toRingHom) := by
  obtain ⟨g, hg⟩ := (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k N) (T := k)).surjective
    (Helpers_lem_tzn1_qt_kernel_characters.precompEquiv s)
  have h1 : s = Helpers_lem_tzn1_qt_kernel_characters.precompEquiv.symm
      (Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k N) (T := k) g) := by
    rw [hg]; exact (Helpers_lem_tzn1_qt_kernel_characters.precompEquiv.symm_apply_apply s).symm
  have h2 : ptAlg s = g.ofConv := by
    unfold ptAlg; rw [← hg]; simp
  rw [h2]
  conv_lhs => rw [h1]
  exact Category.id_comp _

lemma ptAlg_bijective : Function.Bijective (ptAlg (k := k) (N := N)) := by
  have h1 : Function.Bijective
      (fun f : WithConv (AddMonoidAlgebra k N →ₐ[k] k) => f.ofConv) := (WithConv.equiv _).bijective
  exact h1.comp ((Spec.mapMulEquiv (R := k) (S := AddMonoidAlgebra k N) (T := k)).symm.bijective.comp
    Helpers_lem_tzn1_qt_kernel_characters.precompEquiv.bijective)




end Points

end Helpers_lem_tzn1_qt_equivariant_neighbourhood_action_from_automorphisms
