module
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections

/-!
# Diagonalizable group actions on invariant basic opens

Let `N` be a commutative monoid, `k` a field, and let a diagonalizable group `H = Spec k[N]` act
on a `k`-scheme `X`. Let `g ∈ Γ(X, 𝒪_X)` be invariant, i.e. homogeneous of degree `0`
(`homogeneousSections`). Then `act^* g = 1 ⊗ g`, so
`act⁻¹(D(g)) = D(act^* g) = D(pr₂^* g) = pr₂⁻¹(D(g))`: the basic open `D(g)` is `H`-stable. Hence
`act ∘ (id_H × j)` factors uniquely through the open immersion `j : D(g) → X`, which gives the
unique action of `H` on `D(g)` for which `j` is `H`-equivariant. For this action of `H` on
`D(g)`, composites `φ ∘ j` with equivariant `φ` are equivariant, composites `q ∘ j` with invariant
`q` are invariant, and a `k`-point of `X` fixed by `H` at which `g` does not vanish is the image of
a `k`-point of `D(g)` fixed by `H`.

## Main results

* `existsUnique_modObj_basicOpen`: the basic open `D(g)` of an invariant global section `g` is
  stable and carries exactly one action making the inclusion `j` equivariant; for this action,
  `φ ∘ j` is equivariant for equivariant `φ`, `q ∘ j` is invariant for invariant `q`, and every
  fixed `k`-point of `X` where `g` does not vanish lifts to a fixed `k`-point of `D(g)`.

## Implementation notes

* As in `homogeneousSections`, the acting group is `Spec k[N]` viewed over `Spec k`, actions are
  `CategoryTheory.ModObj` structures in `Over (Spec k)`, and equivariance is
  `CategoryTheory.IsModHom`. Abramovich and Temkin take `H` a finite subgroup of a torus over `ℂ`,
  so `H = Spec ℂ[X(H)]` with `X(H)` a finite abelian group, and `X = Spec A` affine. Neither
  finiteness, nor the group structure of `N`, nor affineness of `X`, nor the base field is used:
  `existsUnique_modObj_basicOpen` holds for any commutative monoid `N`, any field `k` and any
  `k`-scheme `X`.
* `D(g)` is the open subscheme `X.basicOpen g`, viewed over `Spec k` through `X`. Stability is the
  equality of opens `act⁻¹(D(g)) = pr₂⁻¹(D(g))` of `H × X`. A morphism `q : X → Z` to an arbitrary
  scheme is invariant when `q ∘ act = q ∘ pr₂`.
* A `k`-point of `X` is a morphism `x : 𝟙_ ⟶ X` in `Over (Spec k)`. It is fixed by `H` when
  `act ∘ (id_H × x) = x ∘ t`, written `lift (𝟙 G) (toUnit G ≫ x) ≫ act = toUnit G ≫ x`. The value
  `g(x)` is the pullback `x^* g ∈ Γ(Spec k, ⊤) ≅ k`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace MMP

section restrict

open MonObj Opposite

variable {S : Scheme.{u}} (G : Over S) [MonObj G] {Q X : Over S} (j : Q ⟶ X)
  [IsOpenImmersion j.left] [ModObj G X]

/-- A condition for an open subscheme to be stable: `G` maps points over it into it. -/
private def IsStableRange (j : Q ⟶ X) : Prop :=
  ∀ p : (G ⊗ X).left, (snd G X).left p ∈ Set.range j.left →
    (ModObj.smul (M := G) (X := X)).left p ∈ Set.range j.left

private lemma range_smul_subset (hst : IsStableRange G j) :
    Set.range ((G ◁ j).left ≫ (ModObj.smul (M := G) (X := X)).left) ⊆
      Set.range j.left := by
  rintro _ ⟨p, rfl⟩
  refine hst _ ?_
  have : (snd G X).left ((G ◁ j).left p) = j.left ((snd G Q).left p) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
    exact congrArg (fun t => t p) (congrArg Over.Hom.left (whiskerLeft_snd G j))
  exact ⟨_, this.symm⟩

private noncomputable def restrictSmul (hst : IsStableRange G j) : G ⊗ Q ⟶ Q :=
  Over.homMk (IsOpenImmersion.lift j.left ((G ◁ j).left ≫
    (ModObj.smul (M := G) (X := X)).left) (range_smul_subset G j hst)) (by
    have h1 := Over.w j
    have h2 : (ModObj.smul (M := G) (X := X)).left ≫ X.hom = (G ⊗ X).hom :=
      Over.w (ModObj.smul (M := G) (X := X))
    have h3 := Over.w (G ◁ j)
    have h4 := IsOpenImmersion.lift_fac j.left ((G ◁ j).left ≫
      (ModObj.smul (M := G) (X := X)).left) (range_smul_subset G j hst)
    rw [← h1, ← Category.assoc, h4, Category.assoc, h2, h3])

private lemma restrictSmul_comp (hst : IsStableRange G j) :
    restrictSmul G j hst ≫ j =
      (G ◁ j) ≫ (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
  ext1
  exact IsOpenImmersion.lift_fac j.left _ (range_smul_subset G j hst)

/-- The action of `G` on an open subscheme which is stable under `G`. -/
@[instance_reducible] private noncomputable def restrictAction
    (hst : IsStableRange G j) : ModObj G Q where
  smul := restrictSmul G j hst
  one_smul := by
    haveI : Mono j.left := inferInstance
    haveI : Mono j := Over.mono_of_mono_left j
    rw [← cancel_mono j]
    change (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ Q ≫ restrictSmul G j hst ≫ j = (λ_ Q).hom ≫ j
    calc (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ Q ≫ restrictSmul G j hst ≫ j
        = (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ Q ≫ (G ◁ j) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [restrictSmul_comp]
      _ = (𝟙_ _ ◁ j ≫ (MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ X) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [whisker_exchange, Category.assoc]
      _ = 𝟙_ _ ◁ j ≫ ((MonObj.one : 𝟙_ (Over S) ⟶ G) ▷ X ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X)) := by
          simp
      _ = 𝟙_ _ ◁ j ≫ (λ_ X).hom := by rw [ModObj.one_smul_self G X]
      _ = (λ_ Q).hom ≫ j := leftUnitor_naturality j
  mul_smul := by
    haveI : Mono j.left := inferInstance
    haveI : Mono j := Over.mono_of_mono_left j
    rw [← cancel_mono j]
    change (MonObj.mul : G ⊗ G ⟶ G) ▷ Q ≫ restrictSmul G j hst ≫ j =
      ((α_ G G Q).hom ≫ G ◁ restrictSmul G j hst ≫ restrictSmul G j hst) ≫ j
    calc (MonObj.mul : G ⊗ G ⟶ G) ▷ Q ≫ restrictSmul G j hst ≫ j
        = (MonObj.mul : G ⊗ G ⟶ G) ▷ Q ≫ (G ◁ j) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [restrictSmul_comp]
      _ = ((G ⊗ G) ◁ j ≫ (MonObj.mul : G ⊗ G ⟶ G) ▷ X) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [whisker_exchange, Category.assoc]
      _ = (G ⊗ G) ◁ j ≫ ((MonObj.mul : G ⊗ G ⟶ G) ▷ X ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X)) := by simp
      _ = (G ⊗ G) ◁ j ≫ ((α_ G G X).hom ≫ G ◁
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X)) := by
          rw [ModObj.mul_smul_self G X]
      _ = (α_ G G Q).hom ≫ G ◁ (G ◁ j) ≫ G ◁
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          rw [← Category.assoc, associator_naturality_right]; simp
      _ = (α_ G G Q).hom ≫ G ◁ ((G ◁ j) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X)) ≫
            (ModObj.smul (M := G) (X := X) : G ⊗ X ⟶ X) := by
          simp
      _ = ((α_ G G Q).hom ≫ G ◁ restrictSmul G j hst ≫
            restrictSmul G j hst) ≫ j := by
          simp only [Category.assoc]
          rw [restrictSmul_comp, ← Category.assoc (G ◁ restrictSmul G j hst),
            ← whiskerLeft_comp, restrictSmul_comp]

/-- The inclusion of a stable open subscheme is equivariant. -/
private lemma restrictAction_isModHom (hst : IsStableRange G j) :
    letI := restrictAction G j hst
    IsModHom G j :=
  letI := restrictAction G j hst
  ⟨restrictSmul_comp G j hst⟩

end restrict

section grading

open Opposite

private lemma restrict_injective_of_eq_top {Z : Scheme.{u}} {U : Z.Opens} (h : U = ⊤) :
    Function.Injective (Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst h
  have : (homOfLE (le_top : (⊤ : Z.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, CategoryTheory.Functor.map_id]
  exact Function.injective_id

private lemma top_iff {X Y : Scheme.{u}} (a pr : Y ⟶ X) (c0 : Γ(Y, ⊤)) (x : Γ(X, ⊤)) :
    (a.app ⊤ ≫ Y.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      Y.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op c0 *
        (pr.app ⊤ ≫ Y.presheaf.map (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x ↔
      a.appTop x = c0 * pr.appTop x := by
  have hO : (a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ : Y.Opens) = ⊤ := by simp
  refine ⟨fun h => restrict_injective_of_eq_top hO ?_, fun h => ?_⟩
  · simp only [map_mul]
    exact h
  · have := congrArg (Y.presheaf.map (homOfLE (le_top : (a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ : Y.Opens) ≤ ⊤)).op) h
    simp only [map_mul] at this
    exact this

/-- An invariant global section is unchanged by the action: `act^* g = pr₂^* g`. -/
private lemma smul_appTop_eq {k : Type u} [Field k] {N : Type u} [AddCommMonoid N]
    (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    {g : Γ(X.left, ⊤)} (hg : g ∈ homogeneousSections (0 : N) X ⊤) :
    (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (X := X)).left.appTop g =
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left.appTop g := by
  have hg0 := (top_iff _ _ _ g).1 hg
  have hone : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N 0) =
      1 := by
    have : AddMonoidAlgebra.of' k N 0 = 1 := rfl
    rw [this, map_one]
  have hc0 : (fst ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N 0)) = 1 := by
    rw [hone]
    exact map_one _
  rw [hc0, one_mul] at hg0
  exact hg0

end grading

/-- **The action on an invariant basic open.** Let `H = Spec k[N]` act on the `k`-scheme `X`, let
`g ∈ Γ(X, ⊤)` be invariant and `j : D(g) → X` the inclusion. Then `act⁻¹(D(g)) = pr₂⁻¹(D(g))`, and
there is exactly one action of `H` on `D(g)` for which `j` is equivariant. For it:
(i) `φ ∘ j` is equivariant for every equivariant `φ : X → Y`, and `q ∘ j` is invariant for every
invariant `q : X → Z`; (ii) every `k`-point `x` of `X` fixed by `H` with `g(x) ≠ 0` is `j ∘ x_g`
for a `k`-point `x_g` of `D(g)` fixed by `H`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_open_action"]
public theorem existsUnique_modObj_basicOpen {k : Type u} [Field k] {N : Type u}
    [AddCommMonoid N] (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X]
    {g : Γ(X.left, ⊤)} (hg : g ∈ homogeneousSections (0 : N) X ⊤) :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the basic open `D(g)` as a `k`-scheme, and the inclusion `j : D(g) ⟶ X`
    let U : Over (Spec (.of k)) := Over.mk ((X.left.basicOpen g).ι ≫ X.hom)
    let j : U ⟶ X := Over.homMk (X.left.basicOpen g).ι
    -- `D(g)` is `H`-stable
    (ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ X.left.basicOpen g =
        (snd G X).left ⁻¹ᵁ X.left.basicOpen g ∧
    ∃ inst : ModObj G U,
      -- `j` is equivariant, and this determines the action
      IsModHom G j ∧
      (∀ inst' : ModObj G U, @IsModHom _ _ _ _ _ _ G _ U X inst' _ j → inst' = inst) ∧
      -- (i) equivariant and invariant morphisms restrict
      (∀ (Y : Over (Spec (.of k))) [ModObj G Y] (φ : X ⟶ Y), IsModHom G φ →
        IsModHom G (j ≫ φ)) ∧
      (∀ (Z : Scheme.{u}) (q : X.left ⟶ Z),
        (ModObj.smul (M := G) (X := X)).left ≫ q = (snd G X).left ≫ q →
          (ModObj.smul (M := G) (X := U)).left ≫ j.left ≫ q = (snd G U).left ≫ j.left ≫ q) ∧
      -- (ii) fixed `k`-points with `g(x) ≠ 0` lift to fixed `k`-points of `D(g)`
      (∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ X,
        lift (𝟙 G) (toUnit G ≫ x) ≫ ModObj.smul (M := G) (X := X) = toUnit G ≫ x →
        x.left.appTop g ≠ 0 →
        ∃ xg : 𝟙_ (Over (Spec (.of k))) ⟶ U, xg ≫ j = x ∧
          lift (𝟙 G) (toUnit G ≫ xg) ≫ ModObj.smul (M := G) (X := U) = toUnit G ≫ xg) := by
  intro G U j
  have hgg := smul_appTop_eq X hg
  have hstab : (ModObj.smul (M := G) (X := X)).left ⁻¹ᵁ X.left.basicOpen g =
      (snd G X).left ⁻¹ᵁ X.left.basicOpen g := by
    rw [Scheme.preimage_basicOpen_top, Scheme.preimage_basicOpen_top]
    exact congrArg _ hgg
  refine ⟨hstab, ?_⟩
  haveI : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (X.left.basicOpen g).ι)
  haveI : Mono j.left := inferInstance
  haveI : Mono j := Over.mono_of_mono_left j
  have hr : Set.range j.left = (X.left.basicOpen g : Set X.left) :=
    Scheme.Opens.range_ι _
  have hst : IsStableRange G j := by
    intro p hp
    rw [hr] at hp ⊢
    have hp' : p ∈ (snd G X).left ⁻¹ᵁ X.left.basicOpen g := hp
    rw [← hstab] at hp'
    exact hp'
  letI inst : ModObj G U := restrictAction G j hst
  have hj : IsModHom G j := restrictAction_isModHom G j hst
  have hsm : (ModObj.smul (M := G) (X := U)) ≫ j =
      (G ◁ j) ≫ (ModObj.smul (M := G) (X := X)) := restrictSmul_comp G j hst
  refine ⟨inst, hj, ?_, ?_, ?_, ?_⟩
  · intro inst' hj'
    have h1 : @ModObj.smul _ _ _ _ _ _ G _ U inst' = @ModObj.smul _ _ _ _ _ _ G _ U inst := by
      refine (cancel_mono j).1 ?_
      rw [hsm]
      exact (@IsModHom.smul_hom _ _ _ _ _ _ G _ U X inst' _ j hj')
    apply ModObj.ext
    exact h1
  · intro Y _ φ hφ
    haveI := hj
    haveI := hφ
    infer_instance
  · intro Z q hq
    have h1 : (ModObj.smul (M := G) (X := U)).left ≫ j.left =
        (G ◁ j).left ≫ (ModObj.smul (M := G) (X := X)).left := congrArg Over.Hom.left hsm
    have h2 : (G ◁ j).left ≫ (snd G X).left = (snd G U).left ≫ j.left :=
      congrArg Over.Hom.left (whiskerLeft_snd G j)
    rw [← Category.assoc, h1, Category.assoc, hq, ← Category.assoc, h2, Category.assoc]
  · intro x hx hx0
    have hu : IsUnit (x.left.appTop g) := by
      let E := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
      have h1 : E (x.left.appTop g) ≠ 0 := (map_ne_zero_iff E E.injective).2 hx0
      exact (isUnit_map_iff E _).1 (isUnit_iff_ne_zero.2 h1)
    have hpre : x.left ⁻¹ᵁ X.left.basicOpen g = ⊤ := by
      rw [Scheme.preimage_basicOpen_top]
      exact Scheme.basicOpen_of_isUnit _ hu
    have hxr : Set.range x.left ⊆ Set.range j.left := by
      rw [hr]
      rintro _ ⟨p, rfl⟩
      have : p ∈ x.left ⁻¹ᵁ X.left.basicOpen g := by rw [hpre]; trivial
      exact this
    let xl := IsOpenImmersion.lift j.left x.left hxr
    have hxl : xl ≫ j.left = x.left := IsOpenImmersion.lift_fac _ _ _
    let xg : 𝟙_ (Over (Spec (.of k))) ⟶ U := Over.homMk xl (by
      change xl ≫ ((X.left.basicOpen g).ι ≫ X.hom) = _
      rw [← Category.assoc]
      exact (congrArg (· ≫ X.hom) hxl).trans (Over.w x))
    have hxg : xg ≫ j = x := by
      ext1
      exact hxl
    refine ⟨xg, hxg, ?_⟩
    refine (cancel_mono j).1 ?_
    rw [Category.assoc, hsm, ← Category.assoc, lift_whiskerLeft, Category.assoc, hxg, hx]

end MMP

end
