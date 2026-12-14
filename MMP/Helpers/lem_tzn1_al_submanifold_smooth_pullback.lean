module

public import Mathlib
public import MMP.Attr

/-!
Helpers of card `lem_tzn1_al_submanifold_smooth_pullback`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tzn1_al_submanifold_smooth_pullback` is a card.
-/

@[expose] public section

namespace Helpers_lem_tzn1_al_submanifold_smooth_pullback

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry




/-- Over `S`, let `σ : X ⟶ 𝔸^n_S` be étale and `g : U ⟶ 𝔸^d_X` étale. Then the morphism
`U ⟶ 𝔸^{n+d}_S` whose first `n` coordinates are those of `σ` and whose last `d` coordinates are the
fibre coordinates of `g` is étale, being the composite of `g` and the base change of `σ`. -/
theorem etaleAffineSpacePullback {S X U : Scheme.{u}} (n d : ℕ) (f : X ⟶ S)
    (σ : X ⟶ 𝔸(ULift.{u} (Fin n); S)) [Etale σ] (hσ : σ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = f)
    (g : U ⟶ 𝔸(ULift.{u} (Fin d); X)) [Etale g] :
    ∃ e : U ⟶ 𝔸(ULift.{u} (Fin (n + d)); S), Etale e ∧
      e ≫ 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S = g ≫ 𝔸(ULift.{u} (Fin d); X) ↘ X ≫ f ∧
      (∀ l : Fin n, e.appTop (AffineSpace.coord S ⟨Fin.castAdd d l⟩) =
        g.appTop ((𝔸(ULift.{u} (Fin d); X) ↘ X).appTop (σ.appTop (AffineSpace.coord S ⟨l⟩)))) ∧
      ∀ j : Fin d, e.appTop (AffineSpace.coord S ⟨Fin.natAdd n j⟩) =
        g.appTop (AffineSpace.coord X ⟨j⟩) := by
  let π : 𝔸(ULift.{u} (Fin d); X) ⟶ X := 𝔸(ULift.{u} (Fin d); X) ↘ X
  let ρ : 𝔸(ULift.{u} (Fin (n + d)); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
    AffineSpace.homOfVector (𝔸(ULift.{u} (Fin (n + d)); S) ↘ S)
      (fun l => AffineSpace.coord S ⟨Fin.castAdd d l.down⟩)
  let ψ : 𝔸(ULift.{u} (Fin d); X) ⟶ 𝔸(ULift.{u} (Fin (n + d)); S) :=
    AffineSpace.homOfVector (π ≫ f)
      (fun j => Fin.addCases (motive := fun _ => Γ(𝔸(ULift.{u} (Fin d); X), ⊤))
        (fun l => π.appTop (σ.appTop (AffineSpace.coord S ⟨l⟩)))
        (fun j => AffineSpace.coord X ⟨j⟩) j.down)
  have hψS : ψ ≫ 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S = π ≫ f := AffineSpace.homOfVector_over _ _
  have hρS : ρ ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = 𝔸(ULift.{u} (Fin (n + d)); S) ↘ S :=
    AffineSpace.homOfVector_over _ _
  have hψl : ∀ l : Fin n, ψ.appTop (AffineSpace.coord S ⟨Fin.castAdd d l⟩) =
      π.appTop (σ.appTop (AffineSpace.coord S ⟨l⟩)) := by
    intro l
    simp only [ψ, AffineSpace.homOfVector_appTop_coord, Fin.addCases_left]
  have hψr : ∀ j : Fin d, ψ.appTop (AffineSpace.coord S ⟨Fin.natAdd n j⟩) =
      AffineSpace.coord X ⟨j⟩ := by
    intro j
    simp only [ψ, AffineSpace.homOfVector_appTop_coord, Fin.addCases_right]
  have hρl : ∀ l : Fin n, ρ.appTop (AffineSpace.coord S ⟨l⟩) =
      AffineSpace.coord S ⟨Fin.castAdd d l⟩ := fun l => AffineSpace.homOfVector_appTop_coord _ _ _
  have hw : π ≫ σ = ψ ≫ ρ := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hρS, hψS, hσ]
    · rintro ⟨l⟩
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
      rw [hρl, hψl]
  have hP : IsPullback π ψ σ ρ := by
    refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
      (fun s => AffineSpace.homOfVector s.fst
        (fun j => s.snd.appTop (AffineSpace.coord S ⟨Fin.natAdd n j.down⟩))) ?_ ?_ ?_)
    · intro s
      exact AffineSpace.homOfVector_over _ _
    · intro s
      have hl : AffineSpace.homOfVector s.fst
          (fun j : ULift.{u} (Fin d) => s.snd.appTop (AffineSpace.coord S ⟨Fin.natAdd n j.down⟩))
            ≫ π = s.fst := AffineSpace.homOfVector_over _ _
      refine AffineSpace.hom_ext ?_ ?_
      · rw [Category.assoc, hψS, ← Category.assoc, hl, ← hσ, ← Category.assoc, s.condition,
          Category.assoc, hρS]
      · rintro ⟨i⟩
        induction i using Fin.addCases with
        | left l =>
          rw [Scheme.Hom.comp_appTop]
          simp only [CommRingCat.hom_comp, RingHom.comp_apply]
          rw [hψl l, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hl,
            ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, s.condition,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hρl]
        | right j =>
          rw [Scheme.Hom.comp_appTop]
          simp only [CommRingCat.hom_comp, RingHom.comp_apply]
          rw [hψr j, AffineSpace.homOfVector_appTop_coord]
    · intro s m h1 h2
      refine AffineSpace.hom_ext ?_ ?_
      · rw [AffineSpace.homOfVector_over, h1]
      · rintro ⟨j⟩
        rw [AffineSpace.homOfVector_appTop_coord, ← h2, Scheme.Hom.comp_appTop]
        simp only [CommRingCat.hom_comp, RingHom.comp_apply]
        rw [hψr j]
  haveI : Etale ψ := MorphismProperty.of_isPullback (P := @Etale) hP ‹Etale σ›
  refine ⟨g ≫ ψ, inferInstance, ?_, ?_, ?_⟩
  · rw [Category.assoc, hψS]
  · intro l
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [hψl l]
  · intro j
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [hψr j]



/-- Stalk maps are compatible with a commuting square. -/
theorem stalkMap_square {X Y Z T : Scheme.{u}} (q : T ⟶ X) (φ : X ⟶ Z) (φ'' : T ⟶ Y)
    (g : Y ⟶ Z) (hc : q ≫ φ = φ'' ≫ g) (z : T) (h1 : φ.base (q.base z) = g.base (φ''.base z))
    (t : Z.presheaf.stalk (g.base (φ''.base z))) :
    (q.stalkMap z).hom ((φ.stalkMap (q.base z)).hom
      ((Z.presheaf.stalkCongr (.of_eq h1)).inv.hom t)) =
      (φ''.stalkMap z).hom ((g.stalkMap (φ''.base z)).hom t) := by
  have e := Scheme.Hom.stalkMap_congr_hom (q ≫ φ) (φ'' ≫ g) hc z
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at e
  have e2 : (q.stalkMap z).hom ((φ.stalkMap (q.base z)).hom
      ((Z.presheaf.stalkCongr (.of_eq h1)).inv.hom t)) =
      (φ''.stalkMap z).hom ((g.stalkMap (φ''.base z)).hom
        ((Z.presheaf.stalkCongr (.of_eq (by rw [hc] : (q ≫ φ).base z = (φ'' ≫ g).base z))).hom.hom
      ((Z.presheaf.stalkCongr (.of_eq h1)).inv.hom t))) :=
    congrArg (fun F => F.hom ((Z.presheaf.stalkCongr (.of_eq h1)).inv.hom t)) e
  refine e2.trans ?_
  congr 2
  exact (Z.presheaf.stalkCongr (.of_eq h1)).inv_hom_id_apply t

/-- The evaluation of a pulled back section at `x` vanishes iff the evaluation of the section at
`h x` does. -/
theorem evaluation_appTop_eq_zero_iff {X Z : Scheme.{u}} (h : X ⟶ Z) (x : X)
    (s : Γ(Z, ⊤)) :
    X.evaluation ⊤ x trivial (h.appTop s) = 0 ↔ Z.evaluation ⊤ (h.base x) trivial s = 0 := by
  have := Scheme.evaluation_naturality_apply h x (V := ⊤) trivial s
  constructor
  · intro h0
    apply (h.residueFieldMap x).hom.injective
    rw [map_zero]
    exact this.trans h0
  · intro h0
    rw [h0, map_zero] at this
    exact this.symm

/-- Stalk maps along a commuting square, with the points given up to equality. -/
theorem stalkMap_square' {X Y Z T : Scheme.{u}} (q : T ⟶ X) (φ : X ⟶ Z) (φ'' : T ⟶ Y)
    (g : Y ⟶ Z) (hc : q ≫ φ = φ'' ≫ g) (z : T) (y : Y)
    (hy : φ''.base z = y) (w : Z) (hxw : φ.base (q.base z) = w) (hyw : g.base y = w)
    (t : Z.presheaf.stalk w) :
    (φ''.stalkMap z).hom ((Y.presheaf.stalkCongr (.of_eq hy)).inv.hom
      ((g.stalkMap y).hom ((Z.presheaf.stalkCongr (.of_eq hyw)).inv.hom t))) =
    (q.stalkMap z).hom ((φ.stalkMap (q.base z)).hom
      ((Z.presheaf.stalkCongr (.of_eq hxw)).inv.hom t)) := by
  subst hy hyw
  have := stalkMap_square q φ φ'' g hc z hxw t
  have hid : ∀ a : Y.presheaf.stalk (φ''.base z),
      (Y.presheaf.stalkCongr (.of_eq rfl)).inv.hom a = a := fun a => by simp
  have hidZ : ∀ a : Z.presheaf.stalk (g.base (φ''.base z)),
      (Z.presheaf.stalkCongr (.of_eq rfl)).inv.hom a = a := fun a => by simp
  rw [hid, hidZ]
  exact this.symm

theorem stalkCongr_inv_rfl {X : TopCat.{u}} (F : TopCat.Presheaf CommRingCat.{u} X) (p : X)
    (a : F.stalk p) : (F.stalkCongr (.of_eq (rfl : p = p))).inv.hom a = a := by simp

/-- Transport of the germ and vanishing conditions of a relative parameter along a commuting
square of morphisms. -/
theorem germ_and_evaluation_of_square {X Y W T S S' : Scheme.{u}} (g : Y ⟶ W) (φ : X ⟶ W)
    (ψ : X ⟶ S) (q : T ⟶ X) (φ'' : T ⟶ Y) (ψ'' : T ⟶ S') (hq : q ≫ φ = φ'' ≫ g)
    (a : Γ(S, ⊤)) (a'' : Γ(S', ⊤)) (ha : ψ''.appTop a'' = q.appTop (ψ.appTop a))
    (U : W.Opens) (U' : Y.Opens) (hU'le : U' ≤ g ⁻¹ᵁ U) (s : Γ(W, U)) (z : T) (y : Y)
    (hz2 : φ''.base z = y) (hyU' : y ∈ U') (hgyU : g.base y ∈ U)
    (hx : φ.base (q.base z) = g.base y)
    (hc : (φ.stalkMap (q.base z)).hom ((W.presheaf.stalkCongr (.of_eq hx)).inv.hom
          (W.presheaf.germ U (g.base y) hgyU s)) =
        X.presheaf.germ ⊤ (q.base z) trivial (ψ.appTop.hom a) ∧
      S.evaluation ⊤ (ψ.base (q.base z)) trivial a = 0) :
    (φ''.stalkMap z).hom ((Y.presheaf.stalkCongr (.of_eq hz2)).inv.hom
        (Y.presheaf.germ U' y hyU' (g.appLE U U' hU'le s))) =
      T.presheaf.germ ⊤ z trivial (ψ''.appTop.hom a'') ∧
    S'.evaluation ⊤ (ψ''.base z) trivial a'' = 0 := by
  constructor
  · have hgerm : Y.presheaf.germ U' y hyU' (g.appLE U U' hU'le s) =
        (g.stalkMap y).hom (W.presheaf.germ U (g.base y) hgyU s) := by
      rw [Scheme.Hom.germ_stalkMap_apply]
      simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
      exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
    have e1 := stalkMap_square' q φ φ'' g hq z y hz2 (g.base y) hx rfl
      (W.presheaf.germ U (g.base y) hgyU s)
    rw [stalkCongr_inv_rfl] at e1
    rw [hgerm, e1, hc.1]
    refine (Scheme.Hom.germ_stalkMap_apply q ⊤ z trivial _).trans ?_
    rw [ha]
    rfl
  · refine (evaluation_appTop_eq_zero_iff ψ'' z _).1 ?_
    rw [ha]
    exact (evaluation_appTop_eq_zero_iff q z _).2 ((evaluation_appTop_eq_zero_iff ψ _ _).2 hc.2)

end Helpers_lem_tzn1_al_submanifold_smooth_pullback
