module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Intersection.ProperCurveDegree
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic
public import MMP.AlgebraicGeometry.Morphisms.SteinFactorization
public import MMP.AlgebraicGeometry.Morphisms.Birational.TransformBasics

/-!
Helpers of card `lem_bcv_model_resolve_maps`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_model_resolve_maps` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_model_resolve_maps

universe u v

open CategoryTheory AlgebraicGeometry




/-- A finite product of proper `k`-schemes: a proper `k`-scheme `Z` with projections `π i` to
the factors `Xi i` such that any family of `k`-morphisms `T ⟶ Xi i` factors through `Z`. -/
theorem exists_product {k : Type u} [Field k] {ι : Type v} [Finite ι]
    (Xi : ι → Scheme.{u}) (si : ∀ i, Xi i ⟶ Spec (.of k)) (hsi : ∀ i, IsProper (si i)) :
    ∃ (Z : Scheme.{u}) (sZ : Z ⟶ Spec (.of k)) (π : ∀ i, Z ⟶ Xi i),
      IsProper sZ ∧ (∀ i, π i ≫ si i = sZ) ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of k)) (ti : ∀ i, T ⟶ Xi i),
        (∀ i, ti i ≫ si i = t) →
        ∃ F : T ⟶ Z, F ≫ sZ = t ∧ ∀ i, F ≫ π i = ti i := by
  revert Xi
  refine Finite.induction_empty_option (P := fun α => ∀ (Xi : α → Scheme.{u})
    (si : ∀ i, Xi i ⟶ Spec (.of k)), (∀ i, IsProper (si i)) →
    ∃ (Z : Scheme.{u}) (sZ : Z ⟶ Spec (.of k)) (π : ∀ i, Z ⟶ Xi i),
      IsProper sZ ∧ (∀ i, π i ≫ si i = sZ) ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of k)) (ti : ∀ i, T ⟶ Xi i),
        (∀ i, ti i ≫ si i = t) →
        ∃ F : T ⟶ Z, F ≫ sZ = t ∧ ∀ i, F ≫ π i = ti i) ?_ ?_ ?_ ι
  · intro α β e h Xi si hsi
    obtain ⟨Z, sZ, π, hp, hπ, hl⟩ := h (fun a => Xi (e a)) (fun a => si (e a)) (fun a => hsi _)
    have key : ∀ (j j' : β) (hj : j' = j) (f : Z ⟶ Xi j'),
        (f ≫ eqToHom (congrArg Xi hj)) ≫ si j = f ≫ si j' := by
      intro j j' hj f; subst hj; simp
    refine ⟨Z, sZ, fun j => π (e.symm j) ≫ eqToHom (congrArg Xi (e.apply_symm_apply j)), hp,
      fun j => ?_, fun T t ti hti => ?_⟩
    · rw [key j _ (e.apply_symm_apply j) (π (e.symm j))]
      exact hπ _
    · obtain ⟨F, hF1, hF2⟩ := hl T t (fun a => ti (e a)) (fun a => hti _)
      refine ⟨F, hF1, fun j => ?_⟩
      have key3 : ∀ (j j' : β) (hj : j' = j), ti j' ≫ eqToHom (congrArg Xi hj) = ti j := by
        intro j j' hj; subst hj; simp
      rw [← Category.assoc, hF2]
      exact key3 _ _ (e.apply_symm_apply j)
  · intro Xi si hsi
    exact ⟨Spec (.of k), 𝟙 _, fun i => PEmpty.elim i, inferInstance, fun i => PEmpty.elim i,
      fun T t ti _ => ⟨t, by simp, fun i => PEmpty.elim i⟩⟩
  · intro α _ h Xi si hsi
    obtain ⟨Z, sZ, π, hp, hπ, hl⟩ := h (fun a => Xi (some a)) (fun a => si (some a))
      (fun a => hsi _)
    haveI := hp
    haveI := hsi none
    refine ⟨Limits.pullback sZ (si none), Limits.pullback.fst sZ (si none) ≫ sZ,
      fun o => Option.rec (Limits.pullback.snd sZ (si none))
        (fun a => Limits.pullback.fst sZ (si none) ≫ π a) o, inferInstance, fun o => ?_,
      fun T t ti hti => ?_⟩
    · cases o with
      | none => exact (Limits.pullback.condition).symm
      | some a => simp [hπ a]
    · obtain ⟨F, hF1, hF2⟩ := hl T t (fun a => ti (some a)) (fun a => hti _)
      refine ⟨Limits.pullback.lift F (ti none) (by rw [hF1, hti]), by simp [hF1], fun o => ?_⟩
      cases o with
      | none => simp
      | some a => simp [hF2 a]

/-- A finite intersection of dense open subsets is dense. -/
theorem dense_iInter_of_finite {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (D : ι → Set X) (ho : ∀ i, IsOpen (D i)) (hD : ∀ i, Dense (D i)) : Dense (⋂ i, D i) := by
  classical
  haveI := Fintype.ofFinite ι
  have : ∀ s : Finset ι, Dense (⋂ i ∈ s, D i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biInter_insert]
      exact (hD a).inter_of_isOpen_left ih (ho a)
  simpa using this Finset.univ








end Helpers_lem_bcv_model_resolve_maps
