module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.TorusSplitting
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Limits.Shapes.Connected

/-!
# Pulling a slice chart back along an equivariant morphism

Let a torus `T` act on schemes `Q` and `W`, let `φ : Q → W` be `T`-equivariant, and let
`ρ : T × S → W` be an étale morphism which is `T`-equivariant for translation on the first factor
of `T × S`. Let `P = (T × S) ×_W Q` be the fibre product along `ρ` and `φ`, with projections
`q : P → T × S` and `p_Q : P → Q`, and let `P₁ ⊆ P` be the fibre over `1` of the composite
`pr_T ∘ q : P → T`. Then, with `a : P₁ → S` the composite `P₁ → P → T × S → S`, the morphism
`ρ_Q : T × P₁ → Q`, `(t, x) ↦ t · p_Q(x)`, is étale and `T`-equivariant for translation, the square
formed by `ρ_Q`, `id_T × a`, `φ` and `ρ` is cartesian, and `ρ_Q(1, x) = p_Q(x)`. Moreover `ρ_Q` is
surjective if `ρ` is, `id_T × a` and `a` are smooth if `φ` is, and
`ι^* ρ_Q^* φ^* 𝓘 = a^* ι^* ρ^* 𝓘` for every ideal `𝓘 ⊆ 𝒪_W`, where `ι` denotes the unit sections
`x ↦ (1, x)`.

## Main results

* `exists_etale_isPullback_whiskerLeft_of_isPullback`: for an equivariant `φ : Q → W` and an
  equivariant étale `ρ : T × S → W`, there are an equivariant étale `ρ_Q : T × P₁ → Q` and a
  morphism `a : P₁ → S` such that `ρ_Q`, `id_T × a`, `φ` and `ρ` form a cartesian square.

## Implementation notes

* `exists_etale_isPullback_whiskerLeft_of_isPullback` is stated for a group object `G`
  (`CategoryTheory.GrpObj`) of the category `Over Z` of schemes over an arbitrary base scheme `Z`,
  acting on `Q` and `W` through `CategoryTheory.ModObj`; the split torus `T` over `Z = Spec k` is
  a special case. Products such as `T × S` are the tensor products `G ⊗ S` of `Over Z`, i.e.
  fibre products over `Z`.
* Equivariance of `φ` is the equation `γ_Q ≫ φ = G ◁ φ ≫ γ_W`. Translation of `G` on the first
  factor of `G ⊗ S` is `(α_ G G S).inv ≫ μ ▷ S`, and equivariance of `ρ` is the equation
  `(α_ G G S).inv ≫ μ ▷ S ≫ ρ = G ◁ ρ ≫ γ_W`.
* The fibre product `P` and the fibre `P₁` over the unit `η : 𝟙_ ⟶ G` are arbitrary pullbacks,
  given by `CategoryTheory.IsPullback` squares. The diagonal action on `P` is not needed to state
  the conclusion, which only involves `P₁`, its inclusion `i : P₁ ⟶ P` and `p_Q`.
* The morphism `a` is the composite `i ≫ q ≫ pr_S`. The relation `φ ∘ ρ_Q = ρ ∘ (id_T × a)` is
  the commutativity of the cartesian square, and is not recorded separately.
* Étaleness, smoothness and surjectivity are those of the underlying morphisms of schemes, and the
  pullback `f^* 𝓘 · 𝒪` of an ideal sheaf is `AlgebraicGeometry.Scheme.IdealSheafData.comap`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*][wlodarczyk2020]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative], §7.3
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace MMP

section Aux

variable {C : Type*} [Category C] [CartesianMonoidalCategory C]

private theorem one_mul_pt' {M : C} [MonObj M] {A : C} (b : A ⟶ M) :
    lift (toUnit A ≫ η[M]) b ≫ μ[M] = b := by
  have h : η[M] ▷ M ≫ μ[M] = (λ_ M).hom := MonObj.one_mul M
  have : lift (toUnit A ≫ η[M]) b = b ≫ (λ_ M).inv ≫ η[M] ▷ M := by
    ext <;> simp
  rw [this]; simp [h]

private theorem smul_smul_pt' {M X : C} [MonObj M] [ModObj M X] {A : C} (a c : A ⟶ M)
    (b : A ⟶ X) :
    lift a (lift c b ≫ γ[M, X]) ≫ γ[M, X] = lift (lift a c ≫ μ[M]) b ≫ γ[M, X] := by
  have h := ModObj.mul_smul (M := M) X
  have h' : μ[M] ▷ X ≫ γ[M, X] = (α_ M M X).hom ≫ M ◁ γ[M, X] ≫ γ[M, X] := h
  have : lift (lift a c ≫ μ[M]) b = lift (lift a c) b ≫ μ[M] ▷ X := by simp
  rw [this, Category.assoc, h']
  have e : lift (lift a c) b ≫ (α_ M M X).hom = lift a (lift c b) := by
    ext <;> simp
  rw [← Category.assoc, ← Category.assoc, e, Category.assoc]
  simp [← Category.assoc]

private theorem one_smul_pt' {M X : C} [MonObj M] [ModObj M X] {A : C} (b : A ⟶ X) :
    lift (toUnit A ≫ η[M]) b ≫ γ[M, X] = b := by
  have h : η[M] ▷ X ≫ γ[M, X] = (λ_ X).hom := ModObj.one_smul (M := M) X
  have : lift (toUnit A ≫ η[M]) b = b ≫ (λ_ X).inv ≫ η[M] ▷ X := by
    ext <;> simp
  rw [this]; simp [h]

/-- An action given by its effect on generalized points. -/
@[instance_reducible] private def modObjOfPt {M X : C} [MonObj M] (s : M ⊗ X ⟶ X)
    (h1 : ∀ {A : C} (b : A ⟶ X), lift (toUnit A ≫ η[M]) b ≫ s = b)
    (h2 : ∀ {A : C} (a c : A ⟶ M) (b : A ⟶ X),
      lift a (lift c b ≫ s) ≫ s = lift (lift a c ≫ μ[M]) b ≫ s) : ModObj M X where
  smul := s
  one_smul := by
    have e : η[M] ▷ X = lift (toUnit _ ≫ η[M]) (snd _ _) := by
      ext <;> simp [Subsingleton.elim (fst (𝟙_ C) X) (toUnit _)]
    show η[M] ▷ X ≫ s = (λ_ X).hom
    rw [e, h1]; exact (leftUnitor_hom X).symm
  mul_smul := by
    show μ[M] ▷ X ≫ s = (α_ M M X).hom ≫ M ◁ s ≫ s
    have hα : (α_ M M X).hom = lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) := by
      ext <;> simp
    have hL : μ[M] ▷ X = lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ μ[M])
        (snd (M ⊗ M) X) := by
      ext <;> simp
    have hR : M ◁ s = lift (fst M (M ⊗ X)) (snd M (M ⊗ X) ≫ s) := by
      ext <;> simp
    have e1 : lift (fst (M ⊗ M) X ≫ fst M M) (lift (fst (M ⊗ M) X ≫ snd M M)
        (snd (M ⊗ M) X)) ≫ lift (fst M (M ⊗ X)) (snd M (M ⊗ X) ≫ s) =
        lift (fst (M ⊗ M) X ≫ fst M M) (lift (fst (M ⊗ M) X ≫ snd M M)
          (snd (M ⊗ M) X) ≫ s) := by
      apply hom_ext
      · simp
      · simp
    rw [hL, hα, hR, ← Category.assoc, e1]
    exact (h2 _ _ _).symm

private theorem mul_mul_pt' {M : C} [MonObj M] {A : C} (a c d : A ⟶ M) :
    lift a (lift c d ≫ μ[M]) ≫ μ[M] = lift (lift a c ≫ μ[M]) d ≫ μ[M] := by
  have h : μ[M] ▷ M ≫ μ[M] = (α_ M M M).hom ≫ M ◁ μ[M] ≫ μ[M] := MonObj.mul_assoc M
  have : lift (lift a c ≫ μ[M]) d = lift (lift a c) d ≫ μ[M] ▷ M := by simp
  rw [this, Category.assoc, h]
  have e : lift (lift a c) d ≫ (α_ M M M).hom = lift a (lift c d) := by
    ext <;> simp
  rw [← Category.assoc, ← Category.assoc, e, Category.assoc]
  simp [← Category.assoc]

end Aux

section Pullback

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C) [MonObj G]

/-- Translation of `G` on the first factor of `G ⊗ S`. -/
private abbrev transl (S : C) : G ⊗ (G ⊗ S) ⟶ G ⊗ S := (α_ G G S).inv ≫ μ[G] ▷ S

private theorem transl_eq (S : C) :
    transl G S = lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ μ[G]) (snd _ _ ≫ snd _ _) := by
  have hα : (α_ G G S).inv =
      lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _) := by
    ext <;> simp
  have hL : μ[G] ▷ S = lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ μ[G])
      (snd (G ⊗ G) S) := by
    ext <;> simp
  simp only [transl]
  rw [hα, hL]
  apply hom_ext
  · simp only [Category.assoc, lift_fst, comp_lift]
    simp
  · simp

private theorem lift_transl {S A : C} (a : A ⟶ G) (x : A ⟶ G ⊗ S) :
    lift a x ≫ transl G S = lift (lift a (x ≫ fst G S) ≫ μ[G]) (x ≫ snd G S) := by
  rw [transl_eq, comp_lift]
  congr 1
  · rw [← Category.assoc]
    congr 1
    ext <;> simp
  · rw [← Category.assoc]
    simp

variable {G} {Q W S P : C} [ModObj G Q] [ModObj G W]
  {φ : Q ⟶ W} (hφ : γ[G, Q] ≫ φ = G ◁ φ ≫ γ[G, W])
  {ρ : G ⊗ S ⟶ W} (hρ : (α_ G G S).inv ≫ μ[G] ▷ S ≫ ρ = G ◁ ρ ≫ γ[G, W])
  {q : P ⟶ G ⊗ S} {pQ : P ⟶ Q} (hP : IsPullback q pQ ρ φ)

include hφ hρ hP in
private theorem pullbackSmul_cond :
    (G ◁ q ≫ transl G S) ≫ ρ = (G ◁ pQ ≫ γ[G, Q]) ≫ φ := by
  have hρ' : transl G S ≫ ρ = G ◁ ρ ≫ γ[G, W] := by
    simpa only [Category.assoc] using hρ
  rw [Category.assoc, hρ', ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hP.w,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hφ, Category.assoc]

/-- The diagonal action on a fibre product, as a morphism. -/
private noncomputable def pullbackSmul : G ⊗ P ⟶ P :=
  hP.lift (G ◁ q ≫ transl G S) (G ◁ pQ ≫ γ[G, Q]) (pullbackSmul_cond hφ hρ hP)

private theorem pullbackSmul_fst :
    pullbackSmul hφ hρ hP ≫ q = G ◁ q ≫ transl G S := hP.lift_fst _ _ _

private theorem pullbackSmul_snd :
    pullbackSmul hφ hρ hP ≫ pQ = G ◁ pQ ≫ γ[G, Q] := hP.lift_snd _ _ _

/-- The diagonal action on a fibre product. -/
@[instance_reducible] private noncomputable def pullbackModObj : ModObj G P :=
  modObjOfPt (pullbackSmul hφ hρ hP)
    (fun {A} b => by
      apply hP.hom_ext
      · rw [Category.assoc, pullbackSmul_fst, ← Category.assoc, lift_whiskerLeft,
          lift_transl]
        simp only [one_mul_pt']
        ext <;> simp
      · rw [Category.assoc, pullbackSmul_snd, ← Category.assoc, lift_whiskerLeft,
          one_smul_pt'])
    (fun {A} a c b => by
      apply hP.hom_ext
      · have key : ∀ {A : C} (c : A ⟶ G) (b : A ⟶ P),
            lift c b ≫ pullbackSmul hφ hρ hP ≫ q =
              lift (lift c (b ≫ q ≫ fst G S) ≫ μ[G]) (b ≫ q ≫ snd G S) := by
          intro A c b
          rw [pullbackSmul_fst, ← Category.assoc, lift_whiskerLeft, lift_transl]
          simp
        rw [Category.assoc, Category.assoc, key (lift a c ≫ μ[G]) b, pullbackSmul_fst,
          ← Category.assoc, lift_whiskerLeft, Category.assoc, key c b, lift_transl]
        simp only [lift_fst, lift_snd, Category.assoc, mul_mul_pt']
      · rw [Category.assoc, Category.assoc, pullbackSmul_snd, ← Category.assoc, lift_whiskerLeft,
          Category.assoc, pullbackSmul_snd, ← Category.assoc]
        rw [lift_whiskerLeft, ← Category.assoc, lift_whiskerLeft]
        exact smul_smul_pt' a c (b ≫ pQ))

end Pullback

section CatPart

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C) [GrpObj G]
  {Q W S P P₁ : C} [ModObj G Q] [ModObj G W]
  {φ : Q ⟶ W} (hφ : γ[G, Q] ≫ φ = G ◁ φ ≫ γ[G, W])
  {ρ : G ⊗ S ⟶ W} (hρ : (α_ G G S).inv ≫ μ[G] ▷ S ≫ ρ = G ◁ ρ ≫ γ[G, W])
  {q : P ⟶ G ⊗ S} {pQ : P ⟶ Q} (hP : IsPullback q pQ ρ φ)
  {i : P₁ ⟶ P} (hP₁ : IsPullback i (toUnit P₁) (q ≫ fst G S) η[G])

include hφ hρ hP hP₁ in
private theorem cat_part :
    ∃ ρQ : G ⊗ P₁ ⟶ Q, IsPullback ρQ (G ◁ (i ≫ q ≫ snd G S)) φ ρ ∧
      transl G P₁ ≫ ρQ = G ◁ ρQ ≫ γ[G, Q] ∧
      lift (toUnit P₁ ≫ η[G]) (𝟙 P₁) ≫ ρQ = i ≫ pQ := by
  letI : ModObj G P := pullbackModObj hφ hρ hP
  have hγq : γ[G, P] ≫ q = G ◁ q ≫ transl G S := pullbackSmul_fst hφ hρ hP
  have hγp : γ[G, P] ≫ pQ = G ◁ pQ ≫ γ[G, Q] := pullbackSmul_snd hφ hρ hP
  have hp : γ[G, P] ≫ (q ≫ fst G S) = G ◁ (q ≫ fst G S) ≫ μ[G] := by
    rw [← Category.assoc, hγq, Category.assoc, transl_eq, lift_fst, ← Category.assoc]
    congr 1
    ext <;> simp
  obtain ⟨hiso, h2, h3⟩ := isIso_whiskerLeft_comp_smul_of_isPullback G P (q ≫ fst G S) hp i hP₁
  have hα : (G ◁ i ≫ γ[G, P]) ≫ q = G ◁ (i ≫ q ≫ snd G S) := by
    apply hom_ext
    · rw [Category.assoc, h2]
      simp
    · simp only [Category.assoc]
      rw [← Category.assoc γ[G, P] q, hγq, Category.assoc (G ◁ q), transl_eq, lift_snd]
      simp
  refine ⟨(G ◁ i ≫ γ[G, P]) ≫ pQ, ?_, ?_, ?_⟩
  · haveI := hiso
    exact hP.flip.of_iso (asIso (G ◁ i ≫ γ[G, P])).symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by rw [← hα]; simp) (by simp) (by simp)
  · have e : transl G P₁ ≫ (G ◁ i ≫ γ[G, P]) = G ◁ (G ◁ i ≫ γ[G, P]) ≫ γ[G, P] := by
      rw [h3]; simp only [transl, Category.assoc]
    rw [← Category.assoc, e, Category.assoc, hγp, ← Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp]
  · rw [← Category.assoc, ← Category.assoc, lift_whiskerLeft, Category.id_comp, one_smul_pt']

end CatPart

section Unit

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C) [MonObj G]

/-- The square `X → G ⊗ X`, `Y → G ⊗ Y` along the unit sections is cartesian. -/
private theorem isPullback_unit {X Y : C} (f : X ⟶ Y) :
    IsPullback (lift (toUnit X ≫ η[G]) (𝟙 X)) f (G ◁ f) (lift (toUnit Y ≫ η[G]) (𝟙 Y)) := by
  have w : lift (toUnit X ≫ η[G]) (𝟙 X) ≫ G ◁ f = f ≫ lift (toUnit Y ≫ η[G]) (𝟙 Y) := by
    ext <;> simp
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd G X) ?_ ?_ ?_)
  · intro s
    have h1 := congrArg (· ≫ fst G Y) s.condition
    simp at h1
    ext
    · simp [h1]
    · simp
  · intro s
    have h1 := congrArg (· ≫ snd G Y) s.condition
    simpa using h1
  · intro s m h1 h2
    rw [← h1]
    simp

end Unit

/-- **Pulling a slice chart back along an equivariant morphism.** Let a group object `G` of
schemes over `Z` act on `Q` and `W`, let `φ : Q ⟶ W` be equivariant, and let `ρ : G ⊗ S ⟶ W` be
étale and equivariant for translation on the first factor. Let `P` with projections
`q : P ⟶ G ⊗ S`, `pQ : P ⟶ Q` be the fibre product of `ρ` and `φ`, and `i : P₁ ⟶ P` the fibre of
`q ≫ fst G S : P ⟶ G` over the unit. Then `a = i ≫ q ≫ snd G S : P₁ ⟶ S` and some étale morphism
`ρQ : G ⊗ P₁ ⟶ Q`, equivariant for translation, form with `φ` and `ρ` a cartesian square
(`ρQ ≫ φ = (G ◁ a) ≫ ρ`) with `ρQ (1, x) = pQ x`; `ρQ` is surjective if `ρ` is, `G ◁ a` and `a`
are smooth if `φ` is, and `ι^* ρQ^* φ^* 𝓘 = a^* ι^* ρ^* 𝓘` for every ideal sheaf `𝓘` on `W`,
`ι` the unit sections `x ↦ (1, x)`. -/
@[mmp "lem_tzn1_al_equivariant_pullback_fibre_product"]
public theorem exists_etale_isPullback_whiskerLeft_of_isPullback {Z : Scheme.{u}}
    (G : Over Z) [GrpObj G] {Q W : Over Z} [ModObj G Q] [ModObj G W]
    (φ : Q ⟶ W) (hφ : γ[G, Q] ≫ φ = G ◁ φ ≫ γ[G, W])
    {S : Over Z} (ρ : G ⊗ S ⟶ W) [Etale ρ.left]
    (hρ : (α_ G G S).inv ≫ μ[G] ▷ S ≫ ρ = G ◁ ρ ≫ γ[G, W])
    {P : Over Z} (q : P ⟶ G ⊗ S) (pQ : P ⟶ Q) (hP : IsPullback q pQ ρ φ)
    {P₁ : Over Z} (i : P₁ ⟶ P) (hP₁ : IsPullback i (toUnit P₁) (q ≫ fst G S) η[G]) :
    ∃ (a : P₁ ⟶ S) (ρQ : G ⊗ P₁ ⟶ Q),
      i ≫ q ≫ snd G S = a ∧
      Etale ρQ.left ∧
      (α_ G G P₁).inv ≫ μ[G] ▷ P₁ ≫ ρQ = G ◁ ρQ ≫ γ[G, Q] ∧
      IsPullback ρQ (G ◁ a) φ ρ ∧
      lift (toUnit P₁ ≫ η[G]) (𝟙 P₁) ≫ ρQ = i ≫ pQ ∧
      (Surjective ρ.left → Surjective ρQ.left) ∧
      (Smooth φ.left → Smooth (G ◁ a).left ∧ Smooth a.left) ∧
      ∀ I : W.left.IdealSheafData,
        ((I.comap φ.left).comap ρQ.left).comap (lift (toUnit P₁ ≫ η[G]) (𝟙 P₁)).left =
          ((I.comap ρ.left).comap (lift (toUnit S ≫ η[G]) (𝟙 S)).left).comap a.left := by
  obtain ⟨ρQ, hpb, heq, hunit⟩ := cat_part G hφ hρ hP hP₁
  generalize ha : i ≫ q ≫ snd G S = a at hpb
  have hpbL : IsPullback ρQ.left (G ◁ a).left φ.left ρ.left := hpb.map (Over.forget Z)
  have hιL : IsPullback (lift (toUnit P₁ ≫ η[G]) (𝟙 P₁)).left a.left (G ◁ a).left
      (lift (toUnit S ≫ η[G]) (𝟙 S)).left :=
    (isPullback_unit G a).map (Over.forget Z)
  have hsmooth : Smooth φ.left → Smooth (G ◁ a).left := fun h =>
    MorphismProperty.of_isPullback (P := @Smooth) hpbL h
  refine ⟨a, ρQ, rfl, ?_, ?_, hpb, hunit, ?_, ?_, ?_⟩
  · exact MorphismProperty.of_isPullback (P := @Etale) hpbL.flip ‹_›
  · rw [← Category.assoc]; exact heq
  · exact fun h => MorphismProperty.of_isPullback (P := @Surjective) hpbL.flip h
  · exact fun h => ⟨hsmooth h, MorphismProperty.of_isPullback (P := @Smooth) hιL (hsmooth h)⟩
  · intro I
    have hsq : lift (toUnit P₁ ≫ η[G]) (𝟙 P₁) ≫ ρQ ≫ φ =
        a ≫ lift (toUnit S ≫ η[G]) (𝟙 S) ≫ ρ := by
      rw [hpb.w, ← Category.assoc, ← Category.assoc]
      congr 1
      exact (isPullback_unit G a).w
    have h := congrArg (fun f => f.left) hsq
    simp only [Over.comp_left] at h
    simp only [← Scheme.IdealSheafData.comap_comp]
    rw [h]

end MMP

end
