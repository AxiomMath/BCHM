module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Action.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.TorusSplitting
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.TorusReductionAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogSmooth
public import MMP.AlgebraicGeometry.DiagonalizableAction.HomogeneousSections
public import MMP.AlgebraicGeometry.Normalization.BlowupActionLiftAux
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.BoundaryAux
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.BaseChartPullbackAux
import all MMP.AlgebraicGeometry.Toroidal.Slice.Submanifold

/-!
# The fibre over `1` of a torus-equivariant map to the torus

Let `T' = 𝔾ₘʲ` and a monoid `k`-scheme `T''` act, through `T' × T''`, on a log smooth `B`-scheme
`(P, D_P, f_P)` (`IsLogAction`), and let `π : P → T'` satisfy `π((t, t'') · x) = t π(x)`. Let
`P₁ = π⁻¹(1)`, with boundary `D_{P₁} = (D_P ∩ P₁)_red` and structure morphism `f_{P₁} = f_P|_{P₁}`.
Then `(P₁, D_{P₁}, f_{P₁})` is a log smooth `B`-scheme, `P₁` is `T''`-stable and `T''` acts on the
log smooth `B`-scheme `P₁`, and `a : T' × P₁ → P`, `(t, x) ↦ (t, 1) · x`, is a
`T' × T''`-equivariant isomorphism (`T'` translating the first factor, `T''` acting on `P₁`) with
`a⁻¹(D_P) = T' × D_{P₁}` and `f_P ∘ a = f_{P₁} ∘ pr_{P₁}`.

## Main results

* `IsLogSmoothOver.isLogSmoothOver_fibre_one_torus`: the fibre `P₁` is log smooth, carries the
  induced log action of `T''`, and the action map `T' × P₁ → P` is an equivariant isomorphism
  compatible with the boundaries and the morphisms to `B`.

## Implementation notes

* The torus `T' = 𝔾ₘʲ` is the `j`-fold tensor power of `Spec k[T, T⁻¹]` in the category of monoid
  objects of `Over (Spec k)`; the second factor `T''` is an arbitrary monoid object, as no property
  of the torus `T''` is used. The product torus `T' × T''` is the tensor product `T' ⊗ T''` of
  monoid objects.
* The fibre `P₁ = π⁻¹(1)` is any `B`-scheme `f_{P₁} : P₁ → B` with a morphism of `k`-schemes
  `i : P₁ → P` exhibiting it as a pullback of `π` along the unit `1 : Spec k → T'` in
  `Over (Spec k)`, and with `f_{P₁} = f_P ∘ i`. The boundary `D_{P₁}` is any ideal sheaf equal to
  the reduced intersection `(D_P ∩ P₁)_red`, the radical of the scheme-theoretic preimage of
  `D_P` under `i`, and the action map `a` is any morphism equal to `(t, x) ↦ (t, 1) · i(x)`; these
  defining equations are hypotheses, so that the statement applies to any presentation of them.
* Preimages of closed subschemes are scheme-theoretic, as in `IsLogAction`, so `T' × D_{P₁}` is the
  preimage of `D_{P₁}` under the projection `T' × P₁ → P₁`.
* The action of `T''` on `P₁` is asserted to exist; it is the unique action for which `i` is
  `T''`-equivariant, `T''` acting on `P` through `t'' ↦ (1, t'')`.
* The field `k` is assumed to have characteristic zero.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  MonObj

universe v u

namespace MMP

section Categorical

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

private theorem lift_lift_mul_tensor {G H A : C} [MonObj G] [MonObj H] (g₁ g₂ : A ⟶ G)
    (h₁ h₂ : A ⟶ H) :
    lift (lift g₁ h₁) (lift g₂ h₂) ≫ μ[G ⊗ H] = lift (lift g₁ g₂ ≫ μ[G]) (lift h₁ h₂ ≫ μ[H]) := by
  rw [MonObj.tensorObj.mul_def]
  ext
  · simp [tensorμ]
  · simp [tensorμ]

private theorem smul_smul_pt {M X : C} [MonObj M] [ModObj M X] {A : C} (a c : A ⟶ M)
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

private theorem one_mul_pt {M : C} [MonObj M] {A : C} (b : A ⟶ M) :
    lift (toUnit A ≫ η[M]) b ≫ μ[M] = b := by
  have h : η[M] ▷ M ≫ μ[M] = (λ_ M).hom := MonObj.one_mul M
  have : lift (toUnit A ≫ η[M]) b = b ≫ (λ_ M).inv ≫ η[M] ▷ M := by
    ext <;> simp
  rw [this]; simp [h]

private theorem mul_one_pt {M : C} [MonObj M] {A : C} (b : A ⟶ M) :
    lift b (toUnit A ≫ η[M]) ≫ μ[M] = b := by
  have h : M ◁ η[M] ≫ μ[M] = (ρ_ M).hom := MonObj.mul_one M
  have : lift b (toUnit A ≫ η[M]) = b ≫ (ρ_ M).inv ≫ M ◁ η[M] := by
    ext <;> simp
  rw [this]; simp [h]

private theorem one_smul_pt {M X : C} [MonObj M] [ModObj M X] {A : C} (b : A ⟶ X) :
    lift (toUnit A ≫ η[M]) b ≫ γ[M, X] = b := by
  have h : η[M] ▷ X ≫ γ[M, X] = (λ_ X).hom := ModObj.one_smul (M := M) X
  have : lift (toUnit A ≫ η[M]) b = b ≫ (λ_ X).inv ≫ η[M] ▷ X := by
    ext <;> simp
  rw [this]; simp [h]

private theorem toUnit_one_tensor {G H A : C} [MonObj G] [MonObj H] :
    toUnit A ≫ η[G ⊗ H] = lift (toUnit A ≫ η[G]) (toUnit A ≫ η[H]) := by
  rw [MonObj.tensorObj.one_def]
  ext <;> simp

private theorem lift_rho {G H X A : C} [MonObj H] (g : A ⟶ G) (x : A ⟶ X) :
    lift g x ≫ lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) =
      lift (lift g (toUnit A ≫ η[H])) x := by
  ext <;> simp

private theorem resAct_mul (G H X : C) [MonObj G] [MonObj H] [ModObj (G ⊗ H) X] :
    μ[G] ▷ X ≫ (lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]) =
      (α_ G G X).hom ≫ G ◁ (lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]) ≫
        (lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]) := by
  have hα : (α_ G G X).hom = lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) := by
    ext <;> simp
  have hL : μ[G] ▷ X =
      lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ μ[G]) (snd (G ⊗ G) X) := by
    ext <;> simp
  have hR : G ◁ (lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]) =
      lift (fst G (G ⊗ X)) (snd G (G ⊗ X) ≫
        lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]) := by
    ext <;> simp
  rw [hα, hR, hL]
  rw [← Category.assoc, ← Category.assoc, lift_rho]
  have e1 : lift (fst (G ⊗ G) X ≫ fst G G) (lift (fst (G ⊗ G) X ≫ snd G G) (snd (G ⊗ G) X)) ≫
      lift (fst G (G ⊗ X)) (snd G (G ⊗ X) ≫
        lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]) =
      lift (fst (G ⊗ G) X ≫ fst G G) (lift (lift (fst (G ⊗ G) X ≫ snd G G) (toUnit _ ≫ η[H]))
        (snd (G ⊗ G) X) ≫ γ[G ⊗ H, X]) := by
    apply hom_ext
    · simp
    · simp only [Category.assoc, lift_snd]
      rw [← Category.assoc, ← Category.assoc, lift_snd, lift_rho]
  rw [e1, ← Category.assoc, lift_rho, smul_smul_pt, lift_lift_mul_tensor, one_mul_pt]

/-- Restriction of an action of `G ⊗ H` to `G`. -/
@[instance_reducible] private noncomputable def resAct (G H X : C) [MonObj G] [MonObj H] [ModObj (G ⊗ H) X] :
    ModObj G X where
  smul := lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]
  one_smul := by
    have e : η[G] ▷ X ≫ lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) =
        lift (toUnit _ ≫ η[G ⊗ H]) (snd _ _) := by
      rw [toUnit_one_tensor]
      apply hom_ext
      · apply hom_ext
        · simp; congr 1; exact Subsingleton.elim _ _
        · simp
      · simp
    have key : η[G] ▷ X ≫ (lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]) =
        (λ_ X).hom := by
      rw [← Category.assoc, e, one_smul_pt]; exact (leftUnitor_hom X).symm
    exact key
  mul_smul := resAct_mul G H X

/-- The categorical half of the fibre theorem: for a group object `G` and a monoid object `H`
acting through `G ⊗ H` on `X`, with `π : X ⟶ G` equivariant and `i : X₁ ⟶ X` its fibre over the
unit, the map `a : G ⊗ X₁ ⟶ X`, `(t, x) ↦ (t, 1) • i x`, is an isomorphism, and `X₁` carries an
action of `H` for which `i` and `a` are equivariant. -/
private theorem fibre_cat (G H X X₁ : C) [m : MonObj G] (hG : ∃ g : GrpObj G, g.toMonObj = m)
    [MonObj H] [ModObj (G ⊗ H) X] (π : X ⟶ G)
    (hπ : γ[G ⊗ H, X] ≫ π = lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ π) ≫ μ[G])
    (i : X₁ ⟶ X) (hi : IsPullback i (toUnit _) π η[G])
    (a : G ⊗ X₁ ⟶ X)
    (ha : a = lift (lift (fst _ _) (toUnit _ ≫ η[H])) (snd _ _ ≫ i) ≫ γ[G ⊗ H, X]) :
    IsIso a ∧ ∃ _ : ModObj H X₁,
      γ[H, X₁] ≫ i = lift (lift (toUnit _ ≫ η[G]) (fst _ _)) (snd _ _ ≫ i) ≫ γ[G ⊗ H, X] ∧
      (G ⊗ H) ◁ a ≫ γ[G ⊗ H, X] =
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ μ[G])
          (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ γ[H, X₁]) ≫ a := by
  obtain ⟨g, rfl⟩ := hG
  letI : ModObj G X := resAct G H X
  have hp : γ[G, X] ≫ π = G ◁ π ≫ μ[G] := by
    show (lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]) ≫ π = _
    rw [Category.assoc, hπ, ← Category.assoc]
    have : lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫
        lift (fst (G ⊗ H) X ≫ fst G H) (snd (G ⊗ H) X ≫ π) = G ◁ π := by
      ext <;> simp
    rw [this]
  have haeq : a = G ◁ i ≫ γ[G, X] := by
    rw [ha]
    show _ = G ◁ i ≫ lift (lift (fst G X) (toUnit _ ≫ η[H])) (snd G X) ≫ γ[G ⊗ H, X]
    rw [← Category.assoc]
    congr 1
    ext <;> simp
  obtain ⟨hiso, -, -⟩ := MMP.isIso_whiskerLeft_comp_smul_of_isPullback G X π hp i hi
  refine ⟨haeq ▸ hiso, ?_⟩
  have hw : i ≫ π = toUnit X₁ ≫ η[G] := hi.w
  have cond : (lift (lift (toUnit _ ≫ η[G]) (fst H X₁)) (snd H X₁ ≫ i) ≫ γ[G ⊗ H, X]) ≫ π =
      toUnit (H ⊗ X₁) ≫ η[G] := by
    rw [Category.assoc, hπ, ← Category.assoc]
    have : lift (lift (toUnit _ ≫ η[G]) (fst H X₁)) (snd H X₁ ≫ i) ≫
        lift (fst (G ⊗ H) X ≫ fst G H) (snd (G ⊗ H) X ≫ π) =
        lift (toUnit (H ⊗ X₁) ≫ η[G]) (toUnit (H ⊗ X₁) ≫ η[G]) := by
      apply hom_ext
      · simp
      · simp [hw]
    rw [this, one_mul_pt]
  let γ₁ : H ⊗ X₁ ⟶ X₁ :=
    hi.lift (lift (lift (toUnit _ ≫ η[G]) (fst H X₁)) (snd H X₁ ≫ i) ≫ γ[G ⊗ H, X])
      (toUnit _) cond
  have hγ₁ : γ₁ ≫ i = lift (lift (toUnit _ ≫ η[G]) (fst H X₁)) (snd H X₁ ≫ i) ≫ γ[G ⊗ H, X] :=
    hi.lift_fst _ _ _
  have P : ∀ {A : C} (h : A ⟶ H) (x : A ⟶ X₁), lift h x ≫ γ₁ ≫ i =
      lift (lift (toUnit A ≫ η[G]) h) (x ≫ i) ≫ γ[G ⊗ H, X] := by
    intro A h x
    rw [hγ₁, ← Category.assoc]
    congr 1
    ext <;> simp
  let inst : ModObj H X₁ :=
    { smul := γ₁
      one_smul := by
        have key : η[H] ▷ X₁ ≫ γ₁ = (λ_ X₁).hom := by
          apply hi.hom_ext
          · have hfs : fst (𝟙_ C) X₁ = toUnit _ := Subsingleton.elim _ _
            have e : η[H] ▷ X₁ = lift (toUnit _ ≫ η[H]) (snd _ _) := by ext <;> simp [hfs]
            rw [Category.assoc, e, P, ← toUnit_one_tensor, one_smul_pt, leftUnitor_hom]
          · exact Subsingleton.elim _ _
        exact key
      mul_smul := by
        have key : μ[H] ▷ X₁ ≫ γ₁ = (α_ H H X₁).hom ≫ H ◁ γ₁ ≫ γ₁ := by
          apply hi.hom_ext
          · have hα : (α_ H H X₁).hom =
                lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) := by
              ext <;> simp
            have hL : μ[H] ▷ X₁ = lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ μ[H])
                (snd (H ⊗ H) X₁) := by
              ext <;> simp
            have hR : H ◁ γ₁ = lift (fst H (H ⊗ X₁)) (snd H (H ⊗ X₁) ≫ γ₁) := by
              ext <;> simp
            have e1 : lift (fst (H ⊗ H) X₁ ≫ fst H H) (lift (fst (H ⊗ H) X₁ ≫ snd H H)
                (snd (H ⊗ H) X₁)) ≫ lift (fst H (H ⊗ X₁)) (snd H (H ⊗ X₁) ≫ γ₁) =
                lift (fst (H ⊗ H) X₁ ≫ fst H H) (lift (fst (H ⊗ H) X₁ ≫ snd H H)
                  (snd (H ⊗ H) X₁) ≫ γ₁) := by
              apply hom_ext
              · simp
              · simp
            simp only [Category.assoc]
            rw [← Category.assoc (α_ H H X₁).hom, hα, hR, e1, hL, P, P,
              Category.assoc (lift _ _) γ₁ i, P, smul_smul_pt, lift_lift_mul_tensor, one_mul_pt]
          · exact Subsingleton.elim _ _
        exact key }
  refine ⟨inst, hγ₁, ?_⟩
  show (G ⊗ H) ◁ a ≫ γ[G ⊗ H, X] =
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ μ[G])
      (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ γ₁) ≫ a
  subst ha
  have hL : (G ⊗ H) ◁ (lift (lift (fst G X₁) (toUnit _ ≫ η[H])) (snd G X₁ ≫ i) ≫ γ[G ⊗ H, X]) =
      lift (fst (G ⊗ H) (G ⊗ X₁)) (lift (lift (snd (G ⊗ H) (G ⊗ X₁) ≫ fst G X₁)
        (toUnit _ ≫ η[H])) (snd (G ⊗ H) (G ⊗ X₁) ≫ snd G X₁ ≫ i) ≫ γ[G ⊗ H, X]) := by
    apply hom_ext
    · rw [whiskerLeft_fst, lift_fst]
    · rw [whiskerLeft_snd, lift_snd, ← Category.assoc]
      congr 1
      ext <;> simp
  have hR : ∀ (p : (G ⊗ H) ⊗ (G ⊗ X₁) ⟶ G) (y : (G ⊗ H) ⊗ (G ⊗ X₁) ⟶ X₁),
      lift p y ≫ lift (lift (fst G X₁) (toUnit _ ≫ η[H])) (snd G X₁ ≫ i) =
        lift (lift p (toUnit _ ≫ η[H])) (y ≫ i) := by
    intro p y; ext <;> simp
  have hmul : ∀ {A : C} (a c : A ⟶ G ⊗ H), lift a c ≫ μ[G ⊗ H] =
      lift (lift (a ≫ fst _ _) (c ≫ fst _ _) ≫ μ[G]) (lift (a ≫ snd _ _) (c ≫ snd _ _) ≫ μ[H]) := by
    intro A a c
    have h1 : lift a c =
        lift (lift (a ≫ fst _ _) (a ≫ snd _ _)) (lift (c ≫ fst _ _) (c ≫ snd _ _)) := by
      ext <;> simp
    rw [h1, lift_lift_mul_tensor]
  have hR' : ∀ (p : (G ⊗ H) ⊗ (G ⊗ X₁) ⟶ G) (y : (G ⊗ H) ⊗ (G ⊗ X₁) ⟶ X₁),
      lift p y ≫ lift (lift (fst G X₁) (toUnit _ ≫ η[H])) (snd G X₁ ≫ i) ≫ γ[G ⊗ H, X] =
        lift (lift p (toUnit _ ≫ η[H])) (y ≫ i) ≫ γ[G ⊗ H, X] := by
    intro p y; rw [← Category.assoc, hR]
  rw [hL, smul_smul_pt, hR', Category.assoc (lift _ _) γ₁ i, P, smul_smul_pt, hmul, hmul]
  simp only [lift_fst, lift_snd, Category.assoc, mul_one_pt, one_mul_pt]

end Categorical

section Translation

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

private theorem one_mul_pt' {M : C} [MonObj M] {A : C} (b : A ⟶ M) :
    lift (toUnit A ≫ η[M]) b ≫ μ[M] = b := by
  have h : η[M] ▷ M ≫ μ[M] = (λ_ M).hom := MonObj.one_mul M
  have : lift (toUnit A ≫ η[M]) b = b ≫ (λ_ M).inv ≫ η[M] ▷ M := by
    ext <;> simp
  rw [this]; simp [h]

private theorem mul_assoc_pt {M : C} [MonObj M] {A : C} (a c b : A ⟶ M) :
    lift a (lift c b ≫ μ[M]) ≫ μ[M] = lift (lift a c ≫ μ[M]) b ≫ μ[M] := by
  have h := MonObj.mul_assoc M
  have : lift (lift a c ≫ μ[M]) b = lift (lift a c) b ≫ μ[M] ▷ M := by simp
  rw [this, Category.assoc, h]
  have e : lift (lift a c) b ≫ (α_ M M M).hom = lift a (lift c b) := by
    ext <;> simp
  rw [← Category.assoc, ← Category.assoc, e]
  simp [← Category.assoc]

/-- The translation action `G ⊗ (G ⊗ X) ⟶ G ⊗ X`, `(g, (h, x)) ↦ (g h, x)`. -/
private noncomputable def transSmul (G X : C) [MonObj G] : G ⊗ (G ⊗ X) ⟶ G ⊗ X :=
  lift (lift (fst G (G ⊗ X)) (snd G (G ⊗ X) ≫ fst G X) ≫ μ[G]) (snd G (G ⊗ X) ≫ snd G X)

private theorem transSmul_fst (G X : C) [MonObj G] : transSmul G X ≫ fst G X =
    lift (fst G (G ⊗ X)) (snd G (G ⊗ X) ≫ fst G X) ≫ μ[G] := by simp [transSmul]

private theorem transSmul_snd (G X : C) [MonObj G] : transSmul G X ≫ snd G X =
    snd G (G ⊗ X) ≫ snd G X := by simp [transSmul]

private theorem transSmul_one (G X : C) [MonObj G] :
    η[G] ▷ (G ⊗ X) ≫ transSmul G X = (λ_ (G ⊗ X)).hom := by
  apply hom_ext
  · rw [Category.assoc, transSmul_fst, ← Category.assoc]
    have : η[G] ▷ (G ⊗ X) ≫ lift (fst G (G ⊗ X)) (snd G (G ⊗ X) ≫ fst G X) =
        lift (toUnit _ ≫ η[G]) (snd _ _ ≫ fst _ _) := by
      apply hom_ext
      · have hfs : fst (𝟙_ C) (G ⊗ X) = toUnit _ := Subsingleton.elim _ _
        simp [hfs]
      · simp
    rw [this, one_mul_pt', leftUnitor_hom]
  · rw [Category.assoc, transSmul_snd]
    simp [leftUnitor_hom]

private theorem transSmul_mul (G X : C) [MonObj G] :
    μ[G] ▷ (G ⊗ X) ≫ transSmul G X =
      (α_ G G (G ⊗ X)).hom ≫ G ◁ transSmul G X ≫ transSmul G X := by
  have hα : (α_ G G (G ⊗ X)).hom =
      lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) := by ext <;> simp
  have hL : μ[G] ▷ (G ⊗ X) =
      lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ μ[G]) (snd (G ⊗ G) (G ⊗ X)) := by
    ext <;> simp
  have hR2 : G ◁ transSmul G X ≫ lift (fst G (G ⊗ X)) (snd G (G ⊗ X) ≫ fst G X) =
      lift (fst G (G ⊗ G ⊗ X)) (snd G (G ⊗ G ⊗ X) ≫
        lift (fst G (G ⊗ X)) (snd G (G ⊗ X) ≫ fst G X) ≫ μ[G]) := by
    apply hom_ext
    · simp
    · simp [transSmul_fst]
  have eL : (μ[G] ▷ (G ⊗ X) ≫ transSmul G X) ≫ fst G X =
      lift (lift (fst (G ⊗ G) (G ⊗ X) ≫ fst G G) (fst (G ⊗ G) (G ⊗ X) ≫ snd G G) ≫ μ[G])
        (snd (G ⊗ G) (G ⊗ X) ≫ fst G X) ≫ μ[G] := by
    rw [Category.assoc, transSmul_fst, hL, ← Category.assoc]
    congr 1
    apply hom_ext <;> simp
  have eR : ((α_ G G (G ⊗ X)).hom ≫ G ◁ transSmul G X ≫ transSmul G X) ≫ fst G X =
      lift (fst (G ⊗ G) (G ⊗ X) ≫ fst G G) (lift (fst (G ⊗ G) (G ⊗ X) ≫ snd G G)
        (snd (G ⊗ G) (G ⊗ X) ≫ fst G X) ≫ μ[G]) ≫ μ[G] := by
    rw [Category.assoc, Category.assoc, transSmul_fst, ← Category.assoc (G ◁ transSmul G X), hR2,
      ← Category.assoc, hα]
    congr 1
    apply hom_ext
    · simp
    · simp only [Category.assoc, lift_snd]
      rw [← Category.assoc, lift_snd, ← Category.assoc]
      congr 1
      apply hom_ext <;> simp
  have sL : (μ[G] ▷ (G ⊗ X) ≫ transSmul G X) ≫ snd G X = snd (G ⊗ G) (G ⊗ X) ≫ snd G X := by
    rw [Category.assoc, transSmul_snd, hL]; simp
  have sR : ((α_ G G (G ⊗ X)).hom ≫ G ◁ transSmul G X ≫ transSmul G X) ≫ snd G X =
      snd (G ⊗ G) (G ⊗ X) ≫ snd G X := by
    rw [Category.assoc, Category.assoc, transSmul_snd, ← Category.assoc (G ◁ transSmul G X)]
    have : G ◁ transSmul G X ≫ snd G (G ⊗ X) = snd G (G ⊗ G ⊗ X) ≫ transSmul G X := by simp
    rw [Category.assoc, ← Category.assoc (G ◁ transSmul G X), this, hα]
    simp [transSmul_snd]
  apply hom_ext
  · rw [eL, eR]; exact (mul_assoc_pt _ _ _).symm
  · rw [sL, sR]

/-- A monoid object `G` acts by translation on `G ⊗ X`. -/
@[instance_reducible] private noncomputable def transModObj (G X : C) [MonObj G] :
    ModObj G (G ⊗ X) where
  smul := transSmul G X
  one_smul := transSmul_one G X
  mul_smul := transSmul_mul G X

end Translation

section Hopf

open CategoryTheory.Limits

private theorem appTop_spec_map_inv {R S : CommRingCat} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  have := Scheme.ΓSpecIso_inv_naturality f
  have h := congrArg (fun g => g.hom x) this
  exact h.symm

variable {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]

private theorem appTop_pb_mul {Y : Scheme.{u}}
    (L : Y ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))))
    (a b : Y ⟶ Spec (.of (AddMonoidAlgebra k M))) (h1 : L ≫ pullback.fst _ _ = a)
    (h2 : L ≫ pullback.snd _ _ = b) (m : M) :
    (L ≫ (pullbackSpecIso k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)).hom ≫
      Spec.map (CommRingCat.ofHom
        (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M)).toRingHom)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M m)) =
    a.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M m)) *
    b.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M m)) := by
  subst h1 h2
  have hc : Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (AddMonoidAlgebra.of' k M m) =
      (AddMonoidAlgebra.of' k M m) ⊗ₜ (AddMonoidAlgebra.of' k M m) := by
    simp [AddMonoidAlgebra.of']
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rw [appTop_spec_map_inv]
  have hl : ∀ y : AddMonoidAlgebra k M,
      (pullbackSpecIso k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)).hom.appTop
        ((Scheme.ΓSpecIso (.of (TensorProduct k (AddMonoidAlgebra k M)
          (AddMonoidAlgebra k M)))).inv (Algebra.TensorProduct.includeLeftRingHom y)) =
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
                (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv y) := by
    intro y
    rw [← pullbackSpecIso_hom_fst k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M),
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, appTop_spec_map_inv]
    rfl
  have hr : ∀ y : AddMonoidAlgebra k M,
      (pullbackSpecIso k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M)).hom.appTop
        ((Scheme.ΓSpecIso (.of (TensorProduct k (AddMonoidAlgebra k M)
          (AddMonoidAlgebra k M)))).inv (Algebra.TensorProduct.includeRight y)) =
      (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
                (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))).appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv y) := by
    intro y
    rw [← pullbackSpecIso_hom_snd k (AddMonoidAlgebra k M) (AddMonoidAlgebra k M),
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, appTop_spec_map_inv]
    rfl
  have hx : (CommRingCat.ofHom (Bialgebra.comulAlgHom k (AddMonoidAlgebra k M)).toRingHom)
      (AddMonoidAlgebra.of' k M m) =
      Algebra.TensorProduct.includeLeftRingHom (AddMonoidAlgebra.of' k M m) *
        Algebra.TensorProduct.includeRight (AddMonoidAlgebra.of' k M m) := by
    show Bialgebra.comulAlgHom k (AddMonoidAlgebra k M) (AddMonoidAlgebra.of' k M m) = _
    rw [hc]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [hx, map_mul, map_mul, map_mul, hl, hr]

/-- The pullback of the group-like monomial `of' m` along a product of two morphisms to the torus
is the product of the pullbacks. -/
private theorem appTop_lift_mul {Z : Over (Spec (.of k))}
    (a b : Z ⟶ (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) (m : M) :
    (lift a b ≫ μ[(Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))]).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M m)) =
    a.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M m)) *
    b.left.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv
      (AddMonoidAlgebra.of' k M m)) := by
  rw [Over.comp_left, Over.lift_left, mul_spec_asOver_spec_left]
  exact appTop_pb_mul (pullback.lift a.left b.left ((Over.w a).trans (Over.w b).symm))
    a.left b.left (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) m

private theorem restr_top_injective' {P : Scheme.{u}} (U : P.Opens) (hU : U = ⊤) :
    Function.Injective (P.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  subst hU
  have : (homOfLE (le_top : (⊤ : P.Opens) ≤ ⊤)) = 𝟙 _ := rfl
  rw [this, op_id, P.presheaf.map_id]
  exact fun _ _ h => h

private theorem mem_aux' {P Y : Scheme.{u}} (a pr : P ⟶ Y) (c0 : Γ(P, ⊤)) (x : Γ(Y, ⊤)) :
    ((a.app ⊤ ≫ P.presheaf.map (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      (P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op c0) *
        (pr.app ⊤ ≫ P.presheaf.map
          (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x) ↔
      a.appTop x = c0 * pr.appTop x := by
  have hO : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ = ⊤ := by simp
  have e1 : (a.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_left : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ a ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (a.appTop x) := rfl
  have e2 : (pr.app ⊤ ≫ P.presheaf.map
      (homOfLE (inf_le_right : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ pr ⁻¹ᵁ ⊤)).op) x =
      P.presheaf.map (homOfLE (le_top : a ⁻¹ᵁ ⊤ ⊓ pr ⁻¹ᵁ ⊤ ≤ ⊤)).op (pr.appTop x) := rfl
  rw [e1, e2, ← map_mul, (restr_top_injective' _ hO).eq_iff]

/-- Membership in the homogeneous sections over `⊤`, unfolded. -/
private theorem mem_homogeneousSections_top_iff' (χ : M) (X : Over (Spec (.of k)))
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    (x : Γ(X.left, ⊤)) :
    x ∈ homogeneousSections χ X ⊤ ↔
      (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (X := X)).left.appTop x =
        (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop
          ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M χ)) *
          (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left.appTop x :=
  mem_aux' _ _ _ x

/-- The coordinate of the torus, pulled back to `G ⊗ V`, is homogeneous for the translation
action. -/
private theorem mem_homogeneousSections_trans (m : M) (V : Over (Spec (.of k))) :
    letI := transModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) V
    (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) V).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k M))).inv (AddMonoidAlgebra.of' k M m)) ∈
      homogeneousSections m ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ⊗ V) ⊤ := by
  letI := transModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) V
  rw [mem_homogeneousSections_top_iff']
  have hγ : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (X := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ⊗ V)) =
      transSmul ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) V := rfl
  have h1 := appTop_lift_mul
    (fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ⊗ V))
    (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)) ⊗ V) ≫
      fst ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) V) m
  rw [← transSmul_fst] at h1
  simp only [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1 ⊢
  rw [hγ]
  exact h1

end Hopf

section TorusG

open CategoryTheory.Limits

private theorem single_up_mul {k : Type u} [Field k] (a b : ℤ) :
    (AddMonoidAlgebra.single (ULift.up a) (1 : k) : AddMonoidAlgebra k (ULift.{u} ℤ)) *
      AddMonoidAlgebra.single (ULift.up b) 1 = AddMonoidAlgebra.single (ULift.up (a + b)) 1 := by
  rw [AddMonoidAlgebra.single_mul_single, _root_.mul_one]; rfl

private theorem single_up_zero {k : Type u} [Field k] :
    (AddMonoidAlgebra.single (ULift.up (0 : ℤ)) (1 : k) :
      AddMonoidAlgebra k (ULift.{u} ℤ)) = 1 := by
  rw [AddMonoidAlgebra.one_def]; rfl

private theorem isUnit_single_up {k : Type u} [Field k] :
    IsUnit (AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k) :
        AddMonoidAlgebra k (ULift.{u} ℤ)) := by
  refine isUnit_iff_exists_inv.2 ⟨AddMonoidAlgebra.single (ULift.up (-1 : ℤ)) (1 : k), ?_⟩
  rw [single_up_mul]
  have : (1 : ℤ) + -1 = 0 := by norm_num
  rw [this]; exact single_up_zero

private theorem ring_ext_torus {k : Type u} [Field k] {S : Type*} [CommRing S]
    (φ₁ φ₂ : AddMonoidAlgebra k (ULift.{u} ℤ) →+* S)
    (hk : ∀ r : k, φ₁ (algebraMap k _ r) = φ₂ (algebraMap k _ r))
    (h1 : φ₁ (AddMonoidAlgebra.single (ULift.up 1) 1) =
      φ₂ (AddMonoidAlgebra.single (ULift.up 1) 1)) :
    φ₁ = φ₂ := by
  apply AddMonoidAlgebra.ringHom_ext
  · intro r
    have : (AddMonoidAlgebra.single (0 : ULift.{u} ℤ) r : AddMonoidAlgebra k (ULift.{u} ℤ)) =
        algebraMap k _ r := by
      simp [AddMonoidAlgebra.coe_algebraMap]
    rw [this]; exact hk r
  · rintro ⟨n⟩
    have hu₂ : IsUnit (φ₂ (AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k))) :=
      isUnit_single_up.map φ₂
    induction n using Int.induction_on with
    | zero => rw [single_up_zero, map_one, map_one]
    | succ i ih =>
      rw [← single_up_mul, map_mul, map_mul, ih, h1]
    | pred i ih =>
      have : (AddMonoidAlgebra.single (ULift.up (-(i : ℤ))) (1 : k) :
          AddMonoidAlgebra k (ULift.{u} ℤ)) =
          AddMonoidAlgebra.single (ULift.up (-(i : ℤ) - 1)) (1 : k) *
            AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k) := by
        rw [single_up_mul]; congr 2; ring
      rw [this, map_mul, map_mul, h1] at ih
      exact (hu₂.mul_left_inj.1 ih)

/-- Two morphisms to the torus `Spec k[ULift ℤ]` over `Spec k` which agree on the coordinate
`T` agree. -/
private theorem ext_to_torus {k : Type u} [Field k] {Y : Scheme.{u}}
    (x₁ x₂ : Y ⟶ Spec (.of (AddMonoidAlgebra k (ULift.{u} ℤ))))
    (hk : x₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} ℤ)))) =
      x₂ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} ℤ)))))
    (h1 : x₁.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} ℤ)))).inv
        (AddMonoidAlgebra.of' k _ (ULift.up 1))) =
      x₂.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} ℤ)))).inv
        (AddMonoidAlgebra.of' k _ (ULift.up 1)))) : x₁ = x₂ := by
  apply ext_to_Spec
  rw [Scheme.Γ_map_op, Scheme.Γ_map_op]
  apply CommRingCat.hom_ext
  apply ring_ext_torus
  · intro r
    have e := appTop_spec_map_inv (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} ℤ))))
      (show (CommRingCat.of k) from r)
    have h := congrArg (fun z => z.appTop ((Scheme.ΓSpecIso (.of k)).inv r)) hk
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
    rw [e] at h
    exact h
  · exact h1

/-- The torus `Spec k[ULift ℤ]`, living in the universe of `k`. -/
private noncomputable abbrev tG (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of (AddMonoidAlgebra k (ULift.{u} ℤ)))).asOver (Spec (.of k))

private noncomputable def tEquiv (k : Type u) [Field k] :
    k[T;T⁻¹] ≃ₐ[k] AddMonoidAlgebra k (ULift.{u} ℤ) :=
  AddMonoidAlgebra.domCongr k k (AddEquiv.ulift.symm : ℤ ≃+ ULift.{u} ℤ)

/-- `𝔾ₘ = Spec k[T, T⁻¹]` and `Spec k[ULift ℤ]` are isomorphic over `Spec k`. -/
private noncomputable def tIso (k : Type u) [Field k] :
    (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ≅ tG k :=
  Over.isoMk (Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso (tEquiv k).toRingEquiv).op).symm (by
    change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k
      (AddMonoidAlgebra k (ULift.{u} ℤ)))) = Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))
    rw [← Spec.map_comp]
    congr 1
    ext x
    simp [tEquiv])

private theorem smooth_tG (k : Type u) [Field k] : Smooth (tG k).hom := by
  haveI : Algebra.Smooth k (AddMonoidAlgebra k (ULift.{u} ℤ)) :=
    Helpers_lem_tzn1_qt_drop_units_boundary.algebraSmooth_addMonoidAlgebra_of_free
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k (ULift.{u} ℤ)))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

private theorem isAffine_tG_tensor {k : Type u} [Field k] (V : Over (Spec (.of k)))
    [IsAffine V.left] : IsAffine (tG k ⊗ V).left := by
  show IsAffine (pullback _ _)
  haveI : IsAffineHom (tG k).hom := by
    show IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k
      (AddMonoidAlgebra k (ULift.{u} ℤ)))))
    infer_instance
  haveI : IsAffineHom V.hom := inferInstance
  exact isAffine_of_isAffineHom (pullback.snd _ V.hom)

/-- The coordinate `T` of the torus pulls back to `1` along the unit. -/
private theorem appTop_counit_coord (k : Type u) [Field k] {Y' : Scheme.{u}}
    (q : Y' ⟶ Spec (.of k)) :
    (q ≫ Spec.map (CommRingCat.ofHom
      (Bialgebra.counitAlgHom k (AddMonoidAlgebra k (ULift.{u} ℤ))).toRingHom)).appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} ℤ)))).inv
        (AddMonoidAlgebra.of' k _ (ULift.up 1))) = 1 := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, appTop_spec_map_inv]
  have : (CommRingCat.ofHom (Bialgebra.counitAlgHom k (AddMonoidAlgebra k (ULift.{u} ℤ))).toRingHom)
      (AddMonoidAlgebra.of' k _ (ULift.up 1)) = 1 := by
    show Bialgebra.counitAlgHom k (AddMonoidAlgebra k (ULift.{u} ℤ)) _ = _
    simp [AddMonoidAlgebra.of']
  rw [this, map_one, map_one]

private theorem appTop_unit_coord (k : Type u) [Field k] {Y' : Scheme.{u}} (q : Y' ⟶ Spec (.of k)) :
    (q ≫ (η[tG k]).left).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} ℤ)))).inv
      (AddMonoidAlgebra.of' k _ (ULift.up 1))) = 1 :=
  (congrArg (fun f => (q ≫ f).appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k
    (ULift.{u} ℤ)))).inv (AddMonoidAlgebra.of' k _ (ULift.up 1)))) one_spec_asOver_spec_left).trans
    (appTop_counit_coord k q)

end TorusG

section FibreIso

open CategoryTheory.Limits

private theorem ofIdealTop_le_iff' {X : Scheme.{u}} [IsAffine X] (J : Ideal Γ(X, ⊤))
    (A : X.IdealSheafData) :
    Scheme.IdealSheafData.ofIdealTop J ≤ A ↔ J ≤ A.ideal ⟨⊤, isAffineOpen_top X⟩ := by
  constructor
  · intro h
    have := Scheme.IdealSheafData.le_def.1 h ⟨⊤, isAffineOpen_top X⟩
    rwa [Helpers_lem_tzn1_base_change_chart_base_units.ofIdealTop_ideal_top] at this
  · intro h
    apply Scheme.IdealSheafData.le_of_isAffine
    rwa [Helpers_lem_tzn1_base_change_chart_base_units.ofIdealTop_ideal_top]

variable (k : Type u) [Field k]

/-- The coordinate `T` of the torus `Spec k[ULift ℤ]`. -/
private noncomputable abbrev tCoord : Γ((tG k).left, ⊤) :=
  (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} ℤ)))).inv
    (AddMonoidAlgebra.of' k _ (ULift.up 1))

/-- The coordinate `T`, pulled back to `𝔾 × V`. -/
private noncomputable abbrev tU (V : Over (Spec (.of k))) : Γ((tG k ⊗ V).left, ⊤) :=
  (fst (tG k) V).left.appTop (tCoord k)

/-- The slice `V(T - 1)` of `𝔾 × V`. -/
private noncomputable abbrev tH (V : Over (Spec (.of k))) : (tG k ⊗ V).left.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range fun _ : Fin 1 => tU k V - 1))

/-- The section `v ↦ (1, v)` of `𝔾 × V → V`. -/
private noncomputable abbrev tS (V : Over (Spec (.of k))) : V ⟶ tG k ⊗ V :=
  lift (toUnit V ≫ η[tG k]) (𝟙 V)

private theorem toUnit_left {S : Scheme.{u}} (V : Over S) : (toUnit V).left = V.hom := by
  have := Over.w (toUnit V)
  simpa using this

private theorem tS_appTop (V : Over (Spec (.of k))) : (tS k V).left.appTop (tU k V) = 1 := by
  have h1 : (tS k V).left ≫ (fst (tG k) V).left = V.hom ≫ (η[tG k]).left := by
    rw [← Over.comp_left, lift_fst, Over.comp_left, toUnit_left]
  have h2 : (tS k V).left.appTop (tU k V) =
      ((tS k V).left ≫ (fst (tG k) V).left).appTop (tCoord k) := rfl
  rw [h2, h1]
  exact appTop_unit_coord k V.hom

private theorem tH_le_ker (V : Over (Spec (.of k))) [IsAffine V.left] :
    haveI : IsAffine (tG k ⊗ V).left := isAffine_tG_tensor V
    tH k V ≤ (tS k V).left.ker := by
  haveI : IsAffine (tG k ⊗ V).left := isAffine_tG_tensor V
  rw [ofIdealTop_le_iff', Scheme.Hom.ker_apply, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker]
  show (tS k V).left.appTop (tU k V - 1) = 0
  rw [map_sub, tS_appTop, map_one, sub_self]

private theorem tH_appTop (V : Over (Spec (.of k))) [IsAffine V.left] :
    haveI : IsAffine (tG k ⊗ V).left := isAffine_tG_tensor V
    (tH k V).subschemeι.appTop (tU k V) = 1 := by
  haveI : IsAffine (tG k ⊗ V).left := isAffine_tG_tensor V
  have hmem : tU k V - 1 ∈ (tH k V).ideal ⟨⊤, isAffineOpen_top _⟩ := by
    rw [Helpers_lem_tzn1_base_change_chart_base_units.ofIdealTop_ideal_top]
    exact Ideal.subset_span ⟨0, rfl⟩
  rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker] at hmem
  have h : (tH k V).subschemeι.appTop (tU k V - 1) = 0 := hmem
  rw [map_sub, map_one, sub_eq_zero] at h
  exact h

private theorem tH_fst (V : Over (Spec (.of k))) [IsAffine V.left] :
    haveI : IsAffine (tG k ⊗ V).left := isAffine_tG_tensor V
    (tH k V).subschemeι ≫ (fst (tG k) V).left =
      (tH k V).subschemeι ≫ (snd (tG k) V).left ≫ V.hom ≫ (η[tG k]).left := by
  haveI : IsAffine (tG k ⊗ V).left := isAffine_tG_tensor V
  refine ext_to_torus (k := k) _ _ ?_ ?_
  · have a1 := Over.w (fst (tG k) V)
    have a2 := Over.w (snd (tG k) V)
    have a3 := Over.w (η[tG k])
    have e1 : ((tH k V).subschemeι ≫ (fst (tG k) V).left) ≫ (tG k).hom =
        ((tH k V).subschemeι ≫ (snd (tG k) V).left ≫ V.hom ≫ (η[tG k]).left) ≫ (tG k).hom := by
      rw [Category.assoc, a1, Category.assoc, Category.assoc, Category.assoc, a3]
      have : (𝟙_ (Over (Spec (.of k)))).hom = 𝟙 _ := rfl
      have e5 : V.hom ≫ (𝟙_ (Over (Spec (.of k)))).hom = V.hom := Category.comp_id _
      rw [e5, a2]
    exact e1
  · have e2 : ((tH k V).subschemeι ≫ (snd (tG k) V).left ≫ V.hom ≫ (η[tG k]).left) =
        (((tH k V).subschemeι ≫ (snd (tG k) V).left ≫ V.hom) ≫ (η[tG k]).left) := by
      simp only [Category.assoc]
    have e3 := appTop_unit_coord k ((tH k V).subschemeι ≫ (snd (tG k) V).left ≫ V.hom)
    have e4 := tH_appTop k V
    rw [e2]
    refine Eq.trans ?_ e3.symm
    exact e4

/-- Morphisms into the underlying scheme of a product in `Over S` are determined by their
projections. -/
private theorem hom_ext_tensor_left {S : Scheme.{u}} {A B : Over S} {Y : Scheme.{u}}
    {f g : Y ⟶ (A ⊗ B).left} (h1 : f ≫ (fst A B).left = g ≫ (fst A B).left)
    (h2 : f ≫ (snd A B).left = g ≫ (snd A B).left) : f = g := by
  rw [Over.fst_left] at h1
  rw [Over.snd_left] at h2
  exact pullback.hom_ext h1 h2

private theorem isIso_tH_snd (V : Over (Spec (.of k))) [IsAffine V.left] :
    haveI : IsAffine (tG k ⊗ V).left := isAffine_tG_tensor V
    IsIso ((tH k V).subschemeι ≫ (snd (tG k) V).left) := by
  haveI : IsAffine (tG k ⊗ V).left := isAffine_tG_tensor V
  let s' : V.left ⟶ (tH k V).subscheme := IsClosedImmersion.lift (tH k V).subschemeι
    (tS k V).left (by rw [Scheme.IdealSheafData.ker_subschemeι]; exact tH_le_ker k V)
  have hs' : s' ≫ (tH k V).subschemeι = (tS k V).left := IsClosedImmersion.lift_fac _ _ _
  have hsnd : (tS k V).left ≫ (snd (tG k) V).left = 𝟙 _ := by
    rw [← Over.comp_left, lift_snd]; rfl
  have hfst : (tS k V).left ≫ (fst (tG k) V).left = V.hom ≫ (η[tG k]).left := by
    rw [← Over.comp_left, lift_fst, Over.comp_left, toUnit_left]
  refine ⟨⟨s', ?_, ?_⟩⟩
  · rw [← cancel_mono (tH k V).subschemeι, Category.assoc, Category.assoc, hs', Category.id_comp]
    apply hom_ext_tensor_left
    · rw [Category.assoc, Category.assoc, hfst, ← Category.assoc, ← Category.assoc]
      simp only [Category.assoc]
      exact (tH_fst k V).symm
    · simp only [Category.assoc, hsnd, Category.comp_id]
  · rw [← Category.assoc, hs', hsnd]

open Helpers_lem_tzn1_al_centre_descends_torus_reduction in
/-- **Local descent.** If `𝔾ₘ × V`, with boundary the preimage of a reduced boundary `D_V` of the
affine scheme `V`, is log smooth, then so is `V`. -/
private theorem isLogSmoothOver_of_tensor_affine [CharZero k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (V : Over (Spec (.of k))) [IsAffine V.left]
    (fV : V.left ⟶ B) {DV : V.left.IdealSheafData} (hDV : DV.radical = DV)
    (hW : IsLogSmoothOver sB DB ((snd (tG k) V).left ≫ fV) (DV.comap (snd (tG k) V).left)) :
    IsLogSmoothOver sB DB fV DV := by
  haveI : IsAffine (tG k ⊗ V).left := isAffine_tG_tensor V
  letI : ModObj (tG k) (tG k ⊗ V) := transModObj (tG k) V
  have hf : (ModObj.smul (M := tG k) (X := tG k ⊗ V)).left ≫ ((snd (tG k) V).left ≫ fV) =
      (snd (tG k) (tG k ⊗ V)).left ≫ ((snd (tG k) V).left ≫ fV) := by
    have h : (ModObj.smul (M := tG k) (X := tG k ⊗ V)).left ≫ (snd (tG k) V).left =
        (snd (tG k) (tG k ⊗ V)).left ≫ (snd (tG k) V).left := by
      rw [← Over.comp_left, ← Over.comp_left]
      exact congrArg Over.Hom.left (transSmul_snd (tG k) V)
    rw [← Category.assoc, h, Category.assoc]
  have hDW : (DV.comap (snd (tG k) V).left).comap
      (ModObj.smul (M := tG k) (X := tG k ⊗ V)).left =
      (DV.comap (snd (tG k) V).left).comap (snd (tG k) (tG k ⊗ V)).left := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    congr 1
    rw [← Over.comp_left, ← Over.comp_left]
    exact congrArg Over.Hom.left (transSmul_snd (tG k) V)
  have hunit : IsUnit (tU k V) := by
    have h0 : IsUnit (tCoord k) :=
      isUnit_single_up.map (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k (ULift.{u} ℤ)))).inv.hom
    exact h0.map (fst (tG k) V).left.appTop.hom
  have hu : ((hunit.unit : Γ((tG k ⊗ V).left, ⊤)ˣ) : Γ((tG k ⊗ V).left, ⊤)) ∈
      homogeneousSections (ULift.up (1 : ℤ)) (tG k ⊗ V) ⊤ :=
    mem_homogeneousSections_trans (k := k) (M := ULift.{u} ℤ) (ULift.up 1) V
  have hχ : LinearIndependent ℤ (fun _ : Fin 1 => (ULift.up (1 : ℤ) : ULift.{u} ℤ)) := by
    rw [linearIndependent_unique_iff]
    intro h
    exact absurd (congrArg ULift.down h) (by simp)
  classical
  have hsub := SliceAux.isSubmanifoldOverBase_of_euler (k := k) (M := ULift.{u} ℤ)
    (X := tG k ⊗ V) sB DB ((snd (tG k) V).left ≫ fV) (DV.comap (snd (tG k) V).left) hW hf hDW
    (n := 1) (fun _ => ULift.up 1) hχ (fun _ => hunit.unit) (fun _ => hu)
  have hLS := hW.subscheme_of_isSubmanifoldOverBase hsub
  have hLS' : IsLogSmoothOver sB DB ((tH k V).subschemeι ≫ ((snd (tG k) V).left ≫ fV))
      (((DV.comap (snd (tG k) V).left).comap (tH k V).subschemeι).radical) := hLS
  haveI hiso : IsIso ((tH k V).subschemeι ≫ (snd (tG k) V).left) := isIso_tH_snd k V
  have h2 := hLS'.comp_of_smooth (inv ((tH k V).subschemeι ≫ (snd (tG k) V).left))
  have e1 : inv ((tH k V).subschemeι ≫ (snd (tG k) V).left) ≫
      ((tH k V).subschemeι ≫ ((snd (tG k) V).left ≫ fV)) = fV := by
    rw [← Category.assoc (tH k V).subschemeι, IsIso.inv_hom_id_assoc]
  have e2 : ((((DV.comap (snd (tG k) V).left).comap (tH k V).subschemeι).radical).comap
      (inv ((tH k V).subschemeι ≫ (snd (tG k) V).left))).radical = DV := by
    rw [← Scheme.IdealSheafData.comap_comp, comap_rad_of_isIso, ← Scheme.IdealSheafData.comap_comp,
      IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id, rad_rad, hDV]
  rw [e1, e2] at h2
  exact h2

/-- A radical ideal sheaf cuts out a reduced closed subscheme. -/
private theorem isReduced_of_radical_eq {W : Scheme.{u}} {D : W.IdealSheafData}
    (h : D.radical = D) : IsReduced D.subscheme := by
  have := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal D.support
  rwa [Scheme.IdealSheafData.vanishingIdeal_support, h] at this

/-- A toroidal chart of an open subscheme gives one of the ambient scheme. -/
private theorem nonempty_chart_of_open {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} (f : Y ⟶ B) (DY : Y.IdealSheafData) (V : Y.Opens) (y : Y) (hy : y ∈ V)
    (c : ToroidalChartOverBase sB DB (V.ι ≫ f) (DY.comap V.ι) ⟨y, hy⟩) :
    Nonempty (ToroidalChartOverBase sB DB f DY y) := by
  haveI := c.etale_φ
  haveI : Etale (c.φ ≫ V.ι) := inferInstance
  letI := c.addCommMonoid
  letI := c.isToricAddMonoid
  refine ⟨@ToroidalChartOverBase.mk _ _ _ _ sB DB f DY y c.V c.r c.u c.isBaseChart c.Q _ _ c.θ
    c.injective_gp c.not_isAddUnit c.m c.U (c.φ ≫ V.ι) inferInstance ?_ ?_ c.ψ c.etale_ψ ?_ ?_⟩
  · obtain ⟨x, hx⟩ := c.mem_range
    exact ⟨x, by simp [Scheme.Hom.comp_apply, hx]⟩
  · simpa using c.range_subset
  · simpa using c.pr_comp_ψ
  · exact (Scheme.IdealSheafData.comap_comp DY c.φ V.ι).trans c.comap_eq

open Helpers_lem_tzn1_qt_normalized_blowup_action
  Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators in
/-- **Descent of log smoothness along `𝔾 ×`.** If `𝔾 × Z`, with the preimage of a reduced
boundary `D_Z` of `Z`, is log smooth over `B`, so is `Z`. -/
private theorem isLogSmoothOver_of_tensor [CharZero k] {B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} (Z : Over (Spec (.of k))) (f : Z.left ⟶ B)
    {DY : Z.left.IdealSheafData} (hDY : DY.radical = DY)
    (hW : IsLogSmoothOver sB DB ((snd (tG k) Z).left ≫ f) (DY.comap (snd (tG k) Z).left)) :
    IsLogSmoothOver sB DB f DY := by
  have hred := isReduced_of_radical_eq hDY
  refine ⟨hred, fun y => ?_⟩
  obtain ⟨V', hV'aff, hyV', -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := y) (U := (⊤ : Z.left.Opens)) trivial
  let V : Z.left.Opens := V'
  haveI : IsAffine V.toScheme := hV'aff
  let Vo : Over (Spec (.of k)) := Over.mk (V.ι ≫ Z.hom)
  haveI : IsAffine Vo.left := (inferInstance : IsAffine V.toScheme)
  let jj : Vo ⟶ Z := Over.homMk V.ι
  have hDV : (DY.comap V.ι).radical = DY.comap V.ι := radical_comap_eq hred V.ι
  haveI : Smooth (tG k).hom := smooth_tG k
  haveI hsm : Smooth (snd (tG k) Vo).left := smooth_snd_left_aux (tG k) Vo
  haveI hopen : IsOpenImmersion (tG k ◁ jj).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (isPullback_whiskerLeft_left_aux (tG k) jj).flip (inferInstance : IsOpenImmersion V.ι)
  have h1 := hW.comp_of_smooth (tG k ◁ jj).left
  have e0 : (tG k ◁ jj).left ≫ (snd (tG k) Z).left = (snd (tG k) Vo).left ≫ V.ι := by
    rw [← Over.comp_left, whiskerLeft_snd]; rfl
  have e1 : (tG k ◁ jj).left ≫ (snd (tG k) Z).left ≫ f = (snd (tG k) Vo).left ≫ (V.ι ≫ f) := by
    rw [← Category.assoc, e0, Category.assoc]
  have e2 : ((DY.comap (snd (tG k) Z).left).comap (tG k ◁ jj).left).radical =
      (DY.comap V.ι).comap (snd (tG k) Vo).left := by
    rw [← Scheme.IdealSheafData.comap_comp, e0, Scheme.IdealSheafData.comap_comp]
    exact radical_comap_eq (isReduced_of_radical_eq hDV) _
  rw [e1, e2] at h1
  have h2 := isLogSmoothOver_of_tensor_affine k Vo (V.ι ≫ f) hDV h1
  obtain ⟨c⟩ := h2.nonempty_toroidalChartOverBase ⟨y, hyV'⟩
  exact nonempty_chart_of_open k f DY V y hyV' c

/-- The torus `𝔾ₘⁿ`, the `n`-fold tensor power of `Spec k[T, T⁻¹]` as a monoid object of
`Over (Spec k)`. -/
private noncomputable abbrev torusN (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

private theorem assoc_snd_aux (X A Z : Over (Spec (.of k))) (e : A ≅ tG k) :
    (X ◁ (e.inv ▷ Z)) ≫ (α_ X A Z).inv ≫ snd (X ⊗ A) Z = snd X (tG k ⊗ Z) ≫ snd (tG k) Z := by
  simp

open Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators
  Helpers_lem_tzn1_qt_normalized_blowup_action in
/-- **Descent of log smoothness along `𝔾ₘʲ ×`.** If `Q ≅ 𝔾ₘʲ × Z` over `B`, with the boundary of
`Q` the preimage of the reduced boundary `D_Z`, and `Q` is log smooth, then so is `Z`. -/
private theorem isLogSmoothOver_of_torusN_tensor [CharZero k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (n : ℕ) :
    ∀ {Q Z : Over (Spec (.of k))} {fP : Q.left ⟶ B} {fY : Z.left ⟶ B}
      {DP : Q.left.IdealSheafData} {DY : Z.left.IdealSheafData},
      IsLogSmoothOver sB DB fP DP → DY.radical = DY →
      ∀ (a : (torusN k n).X ⊗ Z ⟶ Q) [IsIso a],
        DP.comap a.left = DY.comap (snd (torusN k n).X Z).left →
        a.left ≫ fP = (snd (torusN k n).X Z).left ≫ fY → IsLogSmoothOver sB DB fY DY := by
  induction n with
  | zero =>
    intro Q Z fP fY DP DY hP hrad a _ hD hf
    let a0 : 𝟙_ (Over (Spec (.of k))) ⊗ Z ⟶ Q := a
    haveI : IsIso a0.left := inferInstanceAs (IsIso ((Over.forget _).map a0))
    have hb := hP.comp_of_smooth ((λ_ Z).inv ≫ a0).left
    have e0 : (λ_ Z).inv.left ≫ (snd (𝟙_ (Over (Spec (.of k)))) Z).left = 𝟙 _ := by
      rw [← Over.comp_left, ← leftUnitor_hom, Iso.inv_hom_id]; rfl
    have e1 : ((λ_ Z).inv ≫ a0).left ≫ fP = fY := by
      rw [Over.comp_left, Category.assoc]
      have : a0.left ≫ fP = (snd (𝟙_ (Over (Spec (.of k)))) Z).left ≫ fY := hf
      rw [this, ← Category.assoc, e0, Category.id_comp]
    have e2 : (DP.comap ((λ_ Z).inv ≫ a0).left).radical = DY := by
      rw [Over.comp_left, Scheme.IdealSheafData.comap_comp]
      have : DP.comap a0.left = DY.comap (snd (𝟙_ (Over (Spec (.of k)))) Z).left := hD
      rw [this, ← Scheme.IdealSheafData.comap_comp, e0, Scheme.IdealSheafData.comap_id, hrad]
    rw [e1, e2] at hb
    exact hb
  | succ n ih =>
    intro Q Z fP fY DP DY hP hrad a _ hD hf
    let a1 : ((torusN k n).X ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ Z ⟶ Q := a
    haveI : Smooth (tG k).hom := smooth_tG k
    haveI : Smooth (snd (tG k) Z).left := smooth_snd_left_aux (tG k) Z
    have hrad' : (DY.comap (snd (tG k) Z).left).radical = DY.comap (snd (tG k) Z).left :=
      radical_comap_eq (isReduced_of_radical_eq hrad) _
    let ε : (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ≅ tG k := tIso k
    let a' : (torusN k n).X ⊗ (tG k ⊗ Z) ⟶ Q :=
      ((torusN k n).X ◁ (ε.inv ▷ Z)) ≫ (α_ (torusN k n).X _ Z).inv ≫ a1
    haveI : IsIso a' := by
      haveI : IsIso a1 := ‹IsIso a›
      infer_instance
    have hm := congrArg Over.Hom.left (assoc_snd_aux k (torusN k n).X
      ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Z ε)
    simp only [Over.comp_left] at hm
    have hD1 : DP.comap a1.left = DY.comap (snd ((torusN k n).X ⊗
        (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Z).left := hD
    have hf1 : a1.left ≫ fP = (snd ((torusN k n).X ⊗
        (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) Z).left ≫ fY := hf
    have hih := ih (Q := Q) (Z := tG k ⊗ Z) (fP := fP) (fY := (snd (tG k) Z).left ≫ fY)
      (DP := DP) (DY := DY.comap (snd (tG k) Z).left) hP hrad' a' ?_ ?_
    · exact isLogSmoothOver_of_tensor k Z fY hrad hih
    · show DP.comap ((((torusN k n).X ◁ (ε.inv ▷ Z)) ≫ (α_ (torusN k n).X _ Z).inv ≫ a1).left) = _
      rw [Over.comp_left, Over.comp_left, Scheme.IdealSheafData.comap_comp,
        Scheme.IdealSheafData.comap_comp, hD1, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
      have := congrArg (fun t => DY.comap t) hm
      simp only [Category.assoc] at this ⊢
      exact this
    · show ((((torusN k n).X ◁ (ε.inv ▷ Z)) ≫ (α_ (torusN k n).X _ Z).inv ≫ a1).left) ≫ fP = _
      rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, hf1]
      have := congrArg (fun t => t ≫ fY) hm
      simp only [Category.assoc] at this ⊢
      exact this

end FibreIso

section TorusGroup

attribute [local instance] Hom.group

private theorem grpObj_tensor_gm' {k : Type u} [Field k] (A : Over (Spec (.of k))) [m : MonObj A]
    (h : ∃ g : GrpObj A, g.toMonObj = m) :
    ∃ g : GrpObj (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))), g.toMonObj =
      (inferInstance : MonObj (A ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨inferInstance, rfl⟩

/-- The tori `𝔾ₘⁿ` are group objects, compatibly with their monoid structure. -/
private theorem exists_grpObj_torus (k : Type u) [Field k] :
    ∀ n : ℕ, ∃ g : GrpObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X,
      g.toMonObj = (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).mon := by
  intro n
  induction n with
  | zero => exact ⟨inferInstanceAs (GrpObj (𝟙_ (Over (Spec (.of k))))), rfl⟩
  | succ n ih => exact grpObj_tensor_gm' _ ih

end TorusGroup

section SchemeLevel

open Scheme.IdealSheafData Helpers_lem_tzn1_al_centre_descends_torus_reduction in
private theorem radical_comap_of_retract {X Y Z : Scheme.{u}} (I : Z.IdealSheafData)
    (hI : I.radical = I) (a : Y ⟶ Z) [IsIso a] (i : X ⟶ Z) (s : Y ⟶ X) (σ : X ⟶ Y)
    (hσ : σ ≫ s = 𝟙 X) (hcomm : I.comap a = (I.comap i).comap s) :
    (I.comap i).radical = I.comap i := by
  have hL : ((I.comap i).comap s).radical = (I.comap i).comap s := by
    rw [← hcomm, ← comap_rad_of_isIso, hI]
  refine le_antisymm ?_ (le_radical _)
  have h1 : (I.comap i).radical.comap s ≤ (I.comap i).comap s :=
    calc (I.comap i).radical.comap s ≤ ((I.comap i).radical.comap s).radical := le_radical _
      _ = ((I.comap i).comap s).radical := rad_comap_rad _ _
      _ = _ := hL
  calc (I.comap i).radical = (I.comap i).radical.comap (σ ≫ s) := by rw [hσ, comap_id]
    _ = ((I.comap i).radical.comap s).comap σ := comap_comp _ _ _
    _ ≤ ((I.comap i).comap s).comap σ := comap_mono _ h1
    _ = I.comap i := by rw [← comap_comp, hσ, comap_id]

private theorem radical_eq_of_isReduced {W : Scheme.{u}} {DW : W.IdealSheafData}
    (hred : IsReduced DW.subscheme) : DW.radical = DW := by
  have := Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq hred
    (𝟙 W)
  simpa using this

/-- The scheme-level half of the fibre theorem: the boundary and the morphism to `B` are
compatible with the splitting, and `H` acts on the fibre by an action on the log `B`-scheme. -/
private theorem scheme_part {k : Type u} [Field k] {B P P₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {fP : P ⟶ B} {fP₁ : P₁ ⟶ B} {DP : P.IdealSheafData} (hred : IsReduced DP.subscheme)
    (G H : Over (Spec (.of k))) [MonObj G] [MonObj H] [ModObj (G ⊗ H) (Over.mk (fP ≫ sB))]
    (hact : IsLogAction (G ⊗ H) sB fP DP)
    (i : Over.mk (fP₁ ≫ sB) ⟶ Over.mk (fP ≫ sB)) (hfP₁ : fP₁ = i.left ≫ fP)
    {DP₁ : P₁.IdealSheafData} (hDP₁ : DP₁ = (DP.comap i.left).radical)
    (a : G ⊗ Over.mk (fP₁ ≫ sB) ⟶ Over.mk (fP ≫ sB))
    (ha : a = lift (lift (fst _ _) (toUnit _ ≫ η[H])) (snd _ _ ≫ i) ≫
      γ[G ⊗ H, Over.mk (fP ≫ sB)])
    (hiso : IsIso a) (inst₁ : ModObj H (Over.mk (fP₁ ≫ sB)))
    (hγ₁ : γ[H, Over.mk (fP₁ ≫ sB)] ≫ i = lift (lift (toUnit _ ≫ η[G]) (fst _ _))
      (snd _ _ ≫ i) ≫ γ[G ⊗ H, Over.mk (fP ≫ sB)]) :
    DP.comap a.left = DP₁.comap (snd G (Over.mk (fP₁ ≫ sB))).left ∧
      a.left ≫ fP = (snd G (Over.mk (fP₁ ≫ sB))).left ≫ fP₁ ∧ DP₁.radical = DP₁ ∧
      IsLogAction H sB fP₁ DP₁ := by
  haveI : IsIso a.left := inferInstanceAs (IsIso ((Over.forget _).map a))
  subst ha
  have hls : lift (lift (fst G (Over.mk (fP₁ ≫ sB))) (toUnit _ ≫ η[H]))
      (snd G (Over.mk (fP₁ ≫ sB)) ≫ i) ≫ snd (G ⊗ H) (Over.mk (fP ≫ sB)) =
      snd G (Over.mk (fP₁ ≫ sB)) ≫ i := lift_snd _ _
  have hls' : lift (lift (toUnit _ ≫ η[G]) (fst H (Over.mk (fP₁ ≫ sB))))
      (snd H (Over.mk (fP₁ ≫ sB)) ≫ i) ≫ snd (G ⊗ H) (Over.mk (fP ≫ sB)) =
      snd H (Over.mk (fP₁ ≫ sB)) ≫ i := lift_snd _ _
  have hl_left := congrArg (·.left) hls
  have hl'_left := congrArg (·.left) hls'
  simp only [Over.comp_left] at hl_left hl'_left
  have hcomm : DP.comap (lift (lift (fst G (Over.mk (fP₁ ≫ sB))) (toUnit _ ≫ η[H]))
      (snd G (Over.mk (fP₁ ≫ sB)) ≫ i) ≫ γ[G ⊗ H, Over.mk (fP ≫ sB)]).left =
      (DP.comap i.left).comap (snd G (Over.mk (fP₁ ≫ sB))).left := by
    rw [Over.comp_left, Scheme.IdealSheafData.comap_comp, hact.comap_eq,
      ← Scheme.IdealSheafData.comap_comp, hl_left, Scheme.IdealSheafData.comap_comp]
  have hfP : (lift (lift (fst G (Over.mk (fP₁ ≫ sB))) (toUnit _ ≫ η[H]))
      (snd G (Over.mk (fP₁ ≫ sB)) ≫ i) ≫ γ[G ⊗ H, Over.mk (fP ≫ sB)]).left ≫ fP =
      (snd G (Over.mk (fP₁ ≫ sB))).left ≫ fP₁ := by
    rw [Over.comp_left, Category.assoc, hact.smul_comp, ← Category.assoc, hl_left,
      Category.assoc, ← hfP₁]
  have hσ : (lift (toUnit (Over.mk (fP₁ ≫ sB)) ≫ η[G]) (𝟙 (Over.mk (fP₁ ≫ sB)))).left ≫
      (snd G (Over.mk (fP₁ ≫ sB))).left = 𝟙 _ := by
    simpa using congrArg (·.left) (lift_snd (toUnit (Over.mk (fP₁ ≫ sB)) ≫ η[G])
      (𝟙 (Over.mk (fP₁ ≫ sB))))
  have hrad : (DP.comap i.left).radical = DP.comap i.left :=
    radical_comap_of_retract DP (radical_eq_of_isReduced hred) _ i.left _ _ hσ hcomm
  have hDP : DP₁ = DP.comap i.left := hDP₁.trans hrad
  have hγ₁_left := congrArg (·.left) hγ₁
  simp only [Over.comp_left] at hγ₁_left
  have hfP' : ∀ {Y : Scheme.{u}} (x : Y ⟶ P₁), x ≫ fP₁ = x ≫ i.left ≫ fP := fun x => by
    rw [← hfP₁]
  rw [hDP]
  refine ⟨hcomm, hfP, hrad, ?_, ?_⟩
  · show (ModObj.smul (M := H) (X := Over.mk (fP₁ ≫ sB))).left ≫ fP₁ =
      (snd H (Over.mk (fP₁ ≫ sB))).left ≫ fP₁
    rw [hfP', hfP', ← Category.assoc, hγ₁_left, Category.assoc, hact.smul_comp,
      ← Category.assoc, hl'_left, Category.assoc]
  · show (DP.comap i.left).comap (ModObj.smul (M := H) (X := Over.mk (fP₁ ≫ sB))).left =
      (DP.comap i.left).comap (snd H (Over.mk (fP₁ ≫ sB))).left
    rw [← Scheme.IdealSheafData.comap_comp, hγ₁_left, Scheme.IdealSheafData.comap_comp,
      hact.comap_eq, ← Scheme.IdealSheafData.comap_comp, hl'_left,
      Scheme.IdealSheafData.comap_comp]

end SchemeLevel

/-- **Descent of log smoothness along a torus factor.** If `P ≅ 𝔾ₘʲ × P₁` over `B`, with the
boundary of `P` the preimage of the reduced boundary `D_{P₁}` of `P₁`, and `(P, D_P, f_P)` is log
smooth, then so is `(P₁, D_{P₁}, f_{P₁})`. This is the part of the fibre theorem that uses the
Euler derivations `t_l ∂/∂t_l` and the relative parameter criterion. -/
private theorem isLogSmoothOver_of_torus_prod {k : Type u} [Field k] [CharZero k]
    {B P P₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fP : P ⟶ B}
    {DP : P.IdealSheafData} (hP : IsLogSmoothOver sB DB fP DP) (j : ℕ)
    {fP₁ : P₁ ⟶ B} {DP₁ : P₁.IdealSheafData} (hrad : DP₁.radical = DP₁)
    (a : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X ⊗
        Over.mk (fP₁ ≫ sB) ⟶ Over.mk (fP ≫ sB)) [IsIso a]
    (hD : DP.comap a.left = DP₁.comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
        (Over.mk (fP₁ ≫ sB))).left)
    (hf : a.left ≫ fP = (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
        (Over.mk (fP₁ ≫ sB))).left ≫ fP₁) :
    IsLogSmoothOver sB DB fP₁ DP₁ :=
  isLogSmoothOver_of_torusN_tensor k j hP hrad a hD hf

/-- **The fibre over `1` of a torus-equivariant map to the torus is log smooth.** Let
`T' = 𝔾ₘʲ` and a monoid `k`-scheme `T''` act, through `T' × T''`, on the log smooth `B`-scheme
`(P, D_P, f_P)`, and let `π : P → T'` satisfy `π((t, t'') · x) = t π(x)`. Let `i : P₁ → P` be the
fibre of `π` over `1`. Then `(P₁, (D_P ∩ P₁)_red, f_P ∘ i)` is a log smooth `B`-scheme, `T''` acts
on it compatibly with `i` by an action on the log smooth `B`-scheme, and
`a : T' × P₁ → P`, `(t, x) ↦ (t, 1) · x`, is a `T' × T''`-equivariant isomorphism with
`a⁻¹(D_P) = T' × D_{P₁}` and `f_P ∘ a = f_{P₁} ∘ pr_{P₁}`. -/
@[mmp "lem_tzn1_al_slices_exist_torus_fibre"]
public theorem IsLogSmoothOver.isLogSmoothOver_fibre_one_torus
    {k : Type u} [Field k] [CharZero k] {B P : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fP : P ⟶ B} {DP : P.IdealSheafData}
    (hP : IsLogSmoothOver sB DB fP DP) {j : ℕ} {T'' : Mon (Over (Spec (.of k)))}
    [ModObj ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j) ⊗ T'').X
      (Over.mk (fP ≫ sB))]
    (hact : IsLogAction ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j) ⊗ T'').X
      sB fP DP)
    (π : Over.mk (fP ≫ sB) ⟶ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X)
    (hπ : γ[((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j) ⊗ T'').X,
        Over.mk (fP ≫ sB)] ≫ π =
      lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ π) ≫ μ)
    {P₁ : Scheme.{u}} {fP₁ : P₁ ⟶ B} (i : Over.mk (fP₁ ≫ sB) ⟶ Over.mk (fP ≫ sB))
    (hi : IsPullback i (toUnit _) π η) (hfP₁ : fP₁ = i.left ≫ fP)
    {DP₁ : P₁.IdealSheafData} (hDP₁ : DP₁ = (DP.comap i.left).radical)
    (a : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X ⊗
        Over.mk (fP₁ ≫ sB) ⟶ Over.mk (fP ≫ sB))
    (ha : a = lift (lift (fst _ _) (toUnit _ ≫ η[T''.X])) (snd _ _ ≫ i) ≫
      γ[((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j) ⊗ T'').X,
          Over.mk (fP ≫ sB)]) :
    IsLogSmoothOver sB DB fP₁ DP₁ ∧ IsIso a ∧
      DP.comap a.left = DP₁.comap (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
        (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
          (Over.mk (fP₁ ≫ sB))).left ∧
      a.left ≫ fP = (snd (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
        (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
          (Over.mk (fP₁ ≫ sB))).left ≫ fP₁ ∧
      ∃ _ : ModObj T''.X (Over.mk (fP₁ ≫ sB)), IsLogAction T''.X sB fP₁ DP₁ ∧
        γ[T''.X, Over.mk (fP₁ ≫ sB)] ≫ i =
          lift (lift (toUnit _ ≫ η) (fst _ _)) (snd _ _ ≫ i) ≫
            γ[((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j) ⊗ T'').X,
                Over.mk (fP ≫ sB)] ∧
        _ ◁ a ≫
            γ[((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j) ⊗ T'').X,
                Over.mk (fP ≫ sB)] =
          lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ μ)
              (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ γ[T''.X, Over.mk (fP₁ ≫ sB)]) ≫
            a := by
  obtain ⟨hiso, inst₁, hγ₁, hequiv⟩ :=
    fibre_cat _ _ _ _ (exists_grpObj_torus k j) π hπ i hi a ha
  obtain ⟨hcomm, hfP, hrad, hlog⟩ :=
    scheme_part hP.isReduced _ _ hact i hfP₁ hDP₁ a ha hiso inst₁ hγ₁
  haveI := hiso
  exact ⟨isLogSmoothOver_of_torus_prod hP j hrad a hcomm hfP, hiso, hcomm, hfP, inst₁, hlog, hγ₁,
    hequiv⟩

end MMP

end
