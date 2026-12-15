module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Torification.SliceDataBaseChange

/-!
# Lifting points through a cartesian square over an action map

Let `S` be a scheme, let `T` be a monoid object of `Over S` acting on an object `X` by
`smul : T ⊗ X ⟶ X`, let `ι₀ : X₀ ⟶ X` be a morphism whose underlying morphism of schemes is
universally injective, and let `T ◁ ι₀ ≫ smul : T ⊗ X₀ ⟶ X` be the action map
`(t, x) ↦ t · ι₀(x)`. Let `b₀' : S₀tor ⟶ X₀`,
`b : Ztor ⟶ X` and `a : T ⊗ S₀tor ⟶ Ztor` be morphisms of `Over S` such that the square formed by
`a`, `T ◁ b₀'`, `b` and the action map is cartesian on underlying schemes.

Restricting to `{1} × X₀`, on which the action map is `ι₀` by the unit axiom of the action, shows
that `s ↦ a(1, s)` is the base change of `ι₀` along `b`. Hence it is injective on points, and for
every point `z₀` of `X₀`, every point `z'` of `Ztor` with `b(z') = ι₀(z₀)` is `a(1, s')` for a
point `s'` of `S₀tor` with `b₀'(s') = z₀`.

## Main results

* `injective_and_exists_lift_of_isPullback_smul`: `s ↦ a(1, s)` is injective on points, and for
  every point `z₀` of `X₀`, the points of `Ztor` over `ι₀(z₀)` lift to points of `S₀tor` over
  `z₀`.

## Implementation notes

* The principal instance is the cartesian square of
  `IsGoodQuotient.exists_isPullback_torificBlowUp_slice`, where `Ztor` is the torific blow-up,
  `S₀tor` the torific blow-up of the slice and `ι₀` the slice inclusion, a closed immersion
  followed by an open immersion and hence universally injective.
* Points are generalized points `Q ⟶ ·` in `Over S`; for `S = Spec k` and
  `Q = 𝟙_ (Over (Spec k))` they are the `k`-points. The point `1 ∈ T(Q)` is
  `toUnit Q ≫ MonObj.one`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629, §4.3–4.4
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

private theorem lift_one_smul_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T X Q : C} [MonObj T] [ModObj T X] (x : Q ⟶ X) :
    lift (toUnit Q ≫ (MonObj.one : 𝟙_ C ⟶ T)) x ≫ ModObj.smul (M := T) (X := X) = x := by
  have h : (MonObj.one : 𝟙_ C ⟶ T) ▷ X ≫ ModObj.smul (M := T) (X := X) = (λ_ X).hom :=
    ModObj.one_smul (M := T) X
  have : lift (toUnit Q ≫ (MonObj.one : 𝟙_ C ⟶ T)) x
      = x ≫ (λ_ X).inv ≫ (MonObj.one : 𝟙_ C ⟶ T) ▷ X := by
    ext <;> simp
  rw [this]
  simp [h]

private theorem isPullback_graph_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T A B : C} (e : 𝟙_ C ⟶ T) (f : A ⟶ B) :
    IsPullback (lift (toUnit A ≫ e) (𝟙 A)) f (T ◁ f) (lift (toUnit B ≫ e) (𝟙 B)) := by
  have w : lift (toUnit A ≫ e) (𝟙 A) ≫ T ◁ f = f ≫ lift (toUnit B ≫ e) (𝟙 B) := by
    ext <;> simp
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w
    (fun s => s.fst ≫ snd _ _) ?_ ?_ ?_)
  · intro s
    have h := s.condition
    have h1 := congrArg (· ≫ fst _ _) h
    simp only [Category.assoc, whiskerLeft_fst, lift_fst] at h1
    have hu : s.fst ≫ snd T A ≫ toUnit A = s.snd ≫ toUnit B := Subsingleton.elim _ _
    ext
    · simp only [PullbackCone.mk_pt, Category.assoc, lift_fst]
      rw [h1, ← Category.assoc s.snd, ← hu]
      simp
    · simp
  · intro s
    have h := s.condition
    have := congrArg (· ≫ snd _ _) h
    simpa using this
  · intro s m h1 h2
    rw [← h1]; simp

/-- Let `T` act on `X` in `Over S` by `smul : T ⊗ X ⟶ X`, let `ι₀ : X₀ ⟶ X` be universally
injective, and let `a : T ⊗ S₀tor ⟶ Ztor` make the square with `T ◁ b₀'`, `b` and the action map
`T ◁ ι₀ ≫ smul` cartesian. Then `s ↦ a(1, s)` is injective on points, and for every point `z₀` of
`X₀`, every point `z'` of `Ztor` with `b(z') = ι₀(z₀)` is `a(1, s')` for a point `s'` of `S₀tor`
with `b₀'(s') = z₀`. -/
@[mmp "lem_tzn1_qt_torific_slice_data_points"]
public theorem injective_and_exists_lift_of_isPullback_smul {S : Scheme.{u}}
    {T X X₀ S₀tor Ztor : Over S} [MonObj T] [ModObj T X]
    (ι₀ : X₀ ⟶ X) [UniversallyInjective ι₀.left] (b₀' : S₀tor ⟶ X₀) (b : Ztor ⟶ X)
    (a : T ⊗ S₀tor ⟶ Ztor)
    (ha : IsPullback a.left (T ◁ b₀').left b.left
      (T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)).left) :
    -- `s ↦ a(1, s)` is injective on points
    Function.Injective (lift (toUnit S₀tor ≫ (MonObj.one : 𝟙_ (Over S) ⟶ T)) (𝟙 S₀tor) ≫ a).left ∧
    -- every point of `b⁻¹(ι₀(z₀))` is `a(1, s')` with `s'` a point of `b₀'⁻¹(z₀)`
    ∀ (Q : Over S) (z₀ : Q ⟶ X₀) (z' : Q ⟶ Ztor), z' ≫ b = z₀ ≫ ι₀ →
      ∃ s' : Q ⟶ S₀tor, s' ≫ b₀' = z₀ ∧
        lift (toUnit Q ≫ (MonObj.one : 𝟙_ (Over S) ⟶ T)) s' ≫ a = z' := by
  refine ⟨?_, ?_⟩
  · have P1 := (isPullback_graph_aux (T := T) (MonObj.one : 𝟙_ (Over S) ⟶ T) b₀').map
      (Over.forget S)
    have P2 := P1.paste_horiz ha
    have e1 : lift (toUnit X₀ ≫ (MonObj.one : 𝟙_ (Over S) ⟶ T)) (𝟙 X₀) ≫
        (T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)) = ι₀ := by
      rw [← Category.assoc, lift_whiskerLeft, Category.id_comp]
      exact lift_one_smul_aux ι₀
    have P3 : IsPullback (lift (toUnit S₀tor ≫ (MonObj.one : 𝟙_ (Over S) ⟶ T)) (𝟙 S₀tor) ≫ a).left
        b₀'.left b.left ι₀.left := by
      have := P2
      simp only [Functor.id_obj, Over.forget_obj, Over.forget_map] at this
      rw [← Over.comp_left, ← Over.comp_left, e1] at this
      exact this
    haveI : UniversallyInjective
        (lift (toUnit S₀tor ≫ (MonObj.one : 𝟙_ (Over S) ⟶ T)) (𝟙 S₀tor) ≫ a).left :=
      MorphismProperty.of_isPullback P3.flip (inferInstance : UniversallyInjective ι₀.left)
    exact Scheme.Hom.injective _
  · intro Q z₀ z' hz
    set u : Q ⟶ T ⊗ X₀ := lift (toUnit Q ≫ (MonObj.one : 𝟙_ (Over S) ⟶ T)) z₀ with hu_def
    have hu : u ≫ (T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)) = z₀ ≫ ι₀ := by
      rw [hu_def, ← Category.assoc, lift_whiskerLeft]
      exact lift_one_smul_aux (z₀ ≫ ι₀)
    have hcond : z'.left ≫ b.left = u.left ≫ (T ◁ ι₀ ≫ ModObj.smul (M := T) (X := X)).left := by
      rw [← Over.comp_left, ← Over.comp_left, hz, hu]
    obtain ⟨w, hw1, hw2⟩ : ∃ w : Q.left ⟶ (T ⊗ S₀tor).left, w ≫ a.left = z'.left ∧
        w ≫ (T ◁ b₀').left = u.left :=
      ⟨ha.lift z'.left u.left hcond, ha.lift_fst _ _ _, ha.lift_snd _ _ _⟩
    have hwo : w ≫ (T ⊗ S₀tor).hom = Q.hom := by
      rw [← Over.w (T ◁ b₀'), ← Category.assoc, hw2, Over.w u]
    set s'' : Q ⟶ T ⊗ S₀tor := Over.homMk w hwo with hs''
    have h1 : s'' ≫ a = z' := Over.OverMorphism.ext (by simpa [hs''] using hw1)
    have h2 : s'' ≫ T ◁ b₀' = u := Over.OverMorphism.ext (by simpa [hs''] using hw2)
    refine ⟨s'' ≫ snd _ _, ?_, ?_⟩
    · rw [Category.assoc, ← whiskerLeft_snd, ← Category.assoc, h2, hu_def]
      simp
    · have : lift (toUnit Q ≫ (MonObj.one : 𝟙_ (Over S) ⟶ T)) (s'' ≫ snd _ _) = s'' := by
        ext
        · rw [lift_fst, ← whiskerLeft_fst T b₀', ← Category.assoc, h2, hu_def]
          simp
        · simp
      rw [this, h1]

end MMP
