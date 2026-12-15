module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageActions
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Compose
public import MMP.AlgebraicGeometry.Toroidal.TorifiedSlice.EquivariantRoofAux
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CentreDescent.EulerDerivationAux
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux

/-!
# The twisted pullback of a stable sequence

Let `σ` be a cobordant sequence of length `n` on a log smooth `B`-scheme `(W, D_W, f)` with last
stage `(W_n, T_n)`, `g : Y → W` a smooth morphism, `Y` carrying `(g⁻¹(D_W)_red, g ≫ f)`, and
`(Y^{(n)}, T^Y)` with `h : Y^{(n)} → W_n` the last stage of a reduced pullback `g^*σ`. Let
`P = Y ×_W W_n` with projections `q`, `p`, let `G = 𝔾ₘ^e` be the torus of the deleted factors,
with `δ : G → T_n`, and `α : Y^{(n)} × G ≅ P` an isomorphism over `Y` with
`q α (z, u) = δ(u) · h(z)` and `α⁻¹(D_P) = pr₁⁻¹(D_{Y^{(n)}})`, as given by
`CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth`. Put `μ = q ∘ α`.

Let `τ` be a cobordant sequence on `W_n` with stages `V_0 = W_n, …, V_r`, and let `T_n` act on
every `V_j`, by the given action on `V_0`, such that every `J_e(K_j, d_j)` is `T_n`-stable and the
action on `V_{j+1}` is the restriction of a lifted action of `(T_n × T^τ_j) × 𝔾ₘ` along the
blow-down map (so that the blow-down maps are `T_n`-equivariant and `T_n` fixes the exceptional
coordinates). Then `μ` and `pr₁ : Y^{(n)} × G → Y^{(n)}` are smooth and give `Y^{(n)} × G` the
same structure `(D, f)`, and for every reduced pullback `τ_Z` of `τ` along `h`, the reduced
pullbacks `μ^*τ` and `pr₁^*τ_Z` are equal labelled sequences.

## Main results

* `CobordantSequence.IsReducedPullback.exists_equalThrough_twisted`: the twisted pullback `μ^*τ`
  is equal to `pr₁^*(h^*τ)`.

## Implementation notes

* The torus `G = 𝔾ₘ^e`, the morphism `δ : G ⟶ T_n` and the isomorphism `α` are given as in
  `CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth`; the hypotheses `hαp`, `hαq`,
  `hαD` are its conjuncts for `α`. The equation `μ (z, u) = δ(u) · h(z)` is the hypothesis `hαq`,
  which records both the `T_n`-equivariance of `α` and `q α (z, 1) = h(z)`.
* The actions of `T_n` on the stages of `τ` are given by the recursive predicate of
  `CobordantSequence.exists_stage_actions_of_equivariantValue_eq_some` on the action `aT` on the
  last stage; the commutation with the action of the torus of `τ` on the last stage is not needed.
* "Equal" is the equality of labelled sequences of
  `CobordantSequence.IsReducedPullback.exists_equalThrough`, written by the recursor of
  `CobordantSequence`. Both reduced pullbacks `μ^*τ` and `pr₁^*τ_Z` are taken over a common,
  arbitrary structure `(B', D_{B'}, f_P, D_P)` on `Y^{(n)} × G`: the comparison does not depend on
  it, and the conclusion records that the structures induced by `μ` and `pr₁` coincide.
* The relation `IsReducedPullback` for `g^*σ` itself, the splitting `κ` of the torus and the
  labelling of `τ` do not enter the argument and are not assumed; `δ` is any morphism.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace TwistedPullbackAux

/-- The torus `T_n = 𝔾ₘⁿ` of a cobordant sequence. -/
private noncomputable abbrev TorK (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- The relation "`(S₂, l₂)` is equal to `(S₁, l₁)` through `φ`", written by the recursor. -/
private abbrev EqRel {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B} {D₀ : W₀.IdealSheafData}
    {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
    {act₁ : ModObj (TorK k n₁).X (Over.mk (fX₁ ≫ sB))} {t₁ : Fin n₁ → Γ(X₁, ⊤)}
    (S₁ : CobordantSequence sB DB f₀ D₀ n₁ X₁ fX₁ DX₁ act₁ t₁) (l₁ : Fin n₁ → Label)
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂) (l₂ : Fin n₂ → Label)
    (φ : X₂ ⟶ X₁) : Prop :=
  CobordantSequence.rec
    (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
      ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
        (act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB)))
        (t₂ : Fin n₂ → Γ(X₂, ⊤)),
        CobordantSequence sB DB f₀ D₀ n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
          (X₂ ⟶ X₁) → Prop)
    (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
      CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W₀) → Prop)
        (fun _ φ ↦ φ = 𝟙 W₀)
        (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
    (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
      CobordantSequence.rec
        (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ ↦ False)
        (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
          l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
          ∃ φ₀ : X₂₀ ⟶ X₁₀,
            ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
            (∀ e : ℤ,
              (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
            IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
        S₂ l₂ φ)
    S₁ l₁ n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ

/-- The composite `W_n ⟶ W` of the blow-down maps of a cobordant sequence. -/
private noncomputable abbrev down {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) : X ⟶ W :=
  CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
    (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S

/-- The structure morphism of the last stage factors through the blow-down maps. -/
private theorem fX_eq_down {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) : fX = down S ≫ f := by
  induction S with
  | nil hW => exact (Category.id_comp f).symm
  | snoc S₀ K d hK cK cJ σ s act' hCB hσ hs hX' hact' ih =>
    change σ ≫ _ = (σ ≫ down S₀) ≫ f
    exact (congrArg (σ ≫ ·) ih).trans (Category.assoc _ _ _).symm

/-- The actions of `T_n` on the stages of a sequence `τ` on `X`, obtained from `act` by lifting. -/
private abbrev StageAct {k : Type u} [Field k] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {fX : X ⟶ B} {DX : X.IdealSheafData} {n : ℕ}
    (act : ModObj (TorK k n).X (Over.mk (fX ≫ sB)))
    {r : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (TorK k r).X (Over.mk (fV ≫ sB))} {tV : Fin r → Γ(V, ⊤)}
    (τ : CobordantSequence sB DB fX DX r V fV DV actV tV)
    (aT : ModObj (TorK k n).X (Over.mk (fV ≫ sB))) : Prop :=
  CobordantSequence.rec
    (motive := fun _ Xj fXj _ _ _ _ ↦ ModObj (TorK k n).X (Over.mk (fXj ≫ sB)) → Prop)
    (fun _ aT' ↦ aT' = act)
    (fun {j Xj fXj _ actj _} _ K d _ _ _ {_} σ s act' _ _ _ _ _ ih aT' ↦
      ∃ aT₀ : ModObj (TorK k n).X (Over.mk (fXj ≫ sB)),
        ih aT₀ ∧
        (_ ◁ actj.smul) ≫ aT₀.smul =
          lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ aT₀.smul) ≫
            actj.smul ∧
        (∀ e : ℤ, (weightedSectionIdeal K d e).comap aT₀.smul.left =
          (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fXj ≫ sB))).left) ∧
        ∃ b : ModObj (((TorK k n).X ⊗ (TorK k j).X) ⊗
            (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk ((σ ≫ fXj) ≫ sB)),
          b.smul.left ≫ σ =
            ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
              (α_ _ _ _).hom ≫ (_ ◁ actj.smul) ≫ aT₀.smul).left ∧
          b.smul.left.appTop s =
            (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
                ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
              (snd _ (Over.mk ((σ ≫ fXj) ≫ sB))).left.appTop s ∧
          aT'.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷
            _) ≫ b.smul ∧
          act'.smul = ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ▷ _) ≫ b.smul)
    τ aT

private abbrev Packed {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :=
  Σ (n : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))) (s : Fin n → Γ(X, ⊤)),
    CobordantSequence sB DB f DW n X fX DX act s

private abbrev SnocData {k : Type u} [Field k] {B W : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B) (DW : W.IdealSheafData) :=
  Σ (n : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
    (act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))) (s₀ : Fin n → Γ(X, ⊤))
    (_ : CobordantSequence sB DB f DW n X fX DX act s₀) (K : X.IdealSheafData) (d : ℕ)
    (X' : Scheme.{u}) (σ : X' ⟶ X) (s : Γ(X', ⊤)),
    ModObj (TorK k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB))

/-- The data of the last step of a cobordant sequence, `none` for the empty sequence. -/
private noncomputable def snocData {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (P : Packed sB DB f DW) : Option (SnocData sB DB f DW) :=
  match P with
  | ⟨_, _, _, _, _, _, .nil _⟩ => none
  | ⟨_, _, _, _, _, _, .snoc S K d _ _ _ σ s act' _ _ _ _ _⟩ =>
      some ⟨_, _, _, _, _, _, S, K, d, _, σ, s, act'⟩

/-- The unit of a monoid acts trivially. -/
private theorem lift_one_smul {C : Type*} [Category C] [CartesianMonoidalCategory C] {M Y X : C}
    [MonObj M] (a : ModObj M X) (f : Y ⟶ X) :
    lift (toUnit Y ≫ (MonObj.one : 𝟙_ C ⟶ M)) f ≫ a.smul = f := by
  have h1 : lift (toUnit Y ≫ (MonObj.one : 𝟙_ C ⟶ M)) f =
      f ≫ lift (toUnit X) (𝟙 X) ≫ ((MonObj.one : 𝟙_ C ⟶ M) ▷ X) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have h2 := a.one_smul
  rw [h1]
  simp only [Category.assoc]
  change f ≫ lift (toUnit X) (𝟙 X) ≫ ((MonObj.one : 𝟙_ C ⟶ M) ▷ X ≫ a.smul) = f
  erw [h2]
  simp

/-- The restriction to `T_n` of a lifted action of `(T_n × T_j) × 𝔾ₘ` makes the blow-down map
`T_n`-equivariant. -/
private theorem smul_comp_of_lift {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C]
    {Tn Tj G V' V : C} [MonObj Tn] [MonObj Tj] [MonObj G] (actj : ModObj Tj V) (aT₀ : ModObj Tn V)
    (b : ModObj ((Tn ⊗ Tj) ⊗ G) V') (aT : ModObj Tn V') (σo : V' ⟶ V)
    (hb : b.smul ≫ σo = (fst (Tn ⊗ Tj) G ⊗ₘ σo) ≫ (α_ _ _ _).hom ≫ (Tn ◁ actj.smul) ≫ aT₀.smul)
    (haT : aT.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷ V') ≫
      b.smul) :
    aT.smul ≫ σo = (Tn ◁ σo) ≫ aT₀.smul := by
  rw [haT, Category.assoc, hb]
  have key : (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷ V') ≫
      (fst (Tn ⊗ Tj) G ⊗ₘ σo) ≫ (α_ _ _ _).hom =
      lift (fst Tn V') (lift (toUnit _ ≫ (MonObj.one : 𝟙_ C ⟶ Tj)) (snd Tn V' ≫ σo)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [reassoc_of% key, lift_whiskerLeft_assoc, lift_one_smul]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma appTop_specMap_inv {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
    (x : A) :
    (Spec.map (CommRingCat.ofHom Φ)).appTop ((Scheme.ΓSpecIso (.of A)).inv x) =
      (Scheme.ΓSpecIso (.of B)).inv (Φ x) := by
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom Φ)
  have h2 : (Spec.map (CommRingCat.ofHom Φ)).appTop =
      ((Scheme.ΓSpecIso (.of A)).hom ≫ CommRingCat.ofHom Φ) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
    (Iso.eq_comp_inv _).2 h
  rw [h2]
  simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  rfl

/-- The unit of `𝔾ₘ` pulls the coordinate `T⁻¹` back to `1`. -/
private lemma one_appTop_chi {k : Type u} [Field k] (W : Over (Spec (.of k))) :
    (toUnit W ≫ MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
  have h1 : (MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
    have : (MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left =
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom) :=
      one_spec_asOver_spec_left
    rw [this]
    erw [appTop_specMap_inv]
    simp
  have h2 : (toUnit W ≫ MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) =
     (toUnit W).left.appTop ((MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver
      (Spec (.of k)))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) := rfl
  rw [h2, h1, map_one]

/-- The restriction to `T_n` of a lifted action fixes the exceptional coordinate. -/
private theorem appTop_smul_s {k : Type u} [Field k] {Tn Tj V' : Over (Spec (.of k))}
    [MonObj Tn] [MonObj Tj]
    (b : ModObj ((Tn ⊗ Tj) ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) V')
    (aT : ModObj Tn V') (s : Γ(V'.left, ⊤))
    (hbs : b.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) * (snd _ V').left.appTop s)
    (haT : aT.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷ V') ≫
      b.smul) :
    aT.smul.left.appTop s = (snd Tn V').left.appTop s := by
  rw [haT]
  change (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷ V').left.appTop
    (b.smul.left.appTop s) = _
  rw [hbs, map_mul]
  set F := (lift (lift (𝟙 Tn) (toUnit _ ≫ (MonObj.one : 𝟙_ _ ⟶ Tj)))
      (toUnit _ ≫ MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) ▷ V') with hF
  have e1 : F ≫ fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) =
      toUnit _ ≫ MonObj.one := by
    rw [hF, whiskerRight_fst_assoc, lift_snd, ← Category.assoc]
    congr 1
  have e2 : F ≫ snd _ V' = snd Tn V' := by
    rw [hF, whiskerRight_snd]
  have e1' : F.left.appTop ((fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver
      (Spec (.of k)))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) = 1 := by
    have : F.left.appTop ((fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver
        (Spec (.of k)))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) =
        (F ≫ fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) := rfl
    rw [this, e1]
    exact one_appTop_chi _
  have e2' : F.left.appTop ((snd _ V').left.appTop s) = (snd Tn V').left.appTop s := by
    have : F.left.appTop ((snd _ V').left.appTop s) = (F ≫ snd _ V').left.appTop s := rfl
    rw [this, e2]
  rw [e1', e2', one_mul]

/-- The torus `𝔾ₘᵉ` is smooth over `Spec k`. -/
private theorem smooth_torus_hom {k : Type u} [Field k] (e : ℕ) : Smooth (TorK k e).X.hom := by
  induction e with
  | zero =>
    change Smooth (𝟙 (Spec (.of k)))
    infer_instance
  | succ e ih =>
    haveI := ih
    haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom :=
      Helpers_lem_tzn1_al_centre_descends_euler.smooth_spec_laurent k
    haveI : Smooth (snd (TorK k e).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left :=
      Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
    have h : ((TorK k e).X ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom =
        (snd (TorK k e).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left ≫
          ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := (Over.w (snd _ _)).symm
    change Smooth ((TorK k e).X ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom
    rw [h]
    infer_instance

/-- The torus `𝔾ₘⁿ` as a group object whose underlying monoid object is the one of `Nat.rec`. -/
@[instance_reducible]
private noncomputable def torusGrp (k : Type u) [Field k] (n : ℕ) : GrpObj (TorK k n).X := by
  let g := (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n).choose
  have hg := (Helpers_lem_tzn1_cb_simple_stabilizers.exists_grpObj_torus k n).choose_spec
  exact GrpObj.mk (X := (TorK k n).X) g.inv
    (by have := g.left_inv; rwa [hg] at this) (by have := g.right_inv; rwa [hg] at this)

/-- For a centre whose ideals of sections are `T_n`-stable, the ideals of sections of its
extensions along `u ≫ act` and `u ≫ pr` agree. -/
private theorem stable_comap {k : Type u} [Field k] {n : ℕ} {Vo : Over (Spec (.of k))}
    (aT₀ : ModObj (TorK k n).X Vo) {K : Vo.left.IdealSheafData} {d : ℕ} (hd : 0 < d)
    (hJ : ∀ e : ℤ, (weightedSectionIdeal K d e).comap aT₀.smul.left =
      (weightedSectionIdeal K d e).comap (snd (TorK k n).X Vo).left)
    {Y : Scheme.{u}} (u : Y ⟶ ((TorK k n).X ⊗ Vo).left) :
    (∀ e : ℤ, weightedSectionIdeal (K.comap (u ≫ aT₀.smul.left)) d e =
      weightedSectionIdeal (K.comap (u ≫ (snd (TorK k n).X Vo).left)) d e) ∧
    (K.comap (u ≫ aT₀.smul.left) = ⊤ ↔ K.comap (u ≫ (snd (TorK k n).X Vo).left) = ⊤) := by
  haveI : Smooth (TorK k n).X.hom := smooth_torus_hom n
  haveI : Smooth aT₀.smul.left :=
    @Helpers_lem_tzn1_qt_slice_torified_toroidal_roof.roof_smooth_smul _ _ _ (torusGrp k n) _ aT₀
  haveI : Smooth (snd (TorK k n).X Vo).left :=
    Helpers_lem_tzn1_qt_normalized_blowup_action.smooth_snd_left_aux _ _
  have h : ∀ e : ℤ, weightedSectionIdeal (K.comap aT₀.smul.left) d e =
      weightedSectionIdeal (K.comap (snd (TorK k n).X Vo).left) d e := by
    intro e
    rw [weightedSectionIdeal_comap_of_smooth _ _ hd, weightedSectionIdeal_comap_of_smooth _ _ hd,
      hJ e]
  have := weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq u hd hd h
  simpa only [Scheme.IdealSheafData.comap_comp] using this

/-- A cobordant blow-up depends only on the ideals of sections of its centre. -/
private theorem isCobordantBlowup_of_sections_eq {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) {K K' : W.IdealSheafData} {d d' : ℕ} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hJ : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d' e)
    (h : IsCobordantBlowup p K d σ s) : IsCobordantBlowup p K' d' σ s := by
  have hR : ∀ U : W.affineOpens, weightedReesAlgebra K d U = weightedReesAlgebra K' d' U := by
    intro U
    refine Submodule.ext fun g => ?_
    change (∀ e : ℤ, _ ∈ _) ↔ (∀ e : ℤ, _ ∈ _)
    simp only [hJ]
  refine ⟨h.smul_comp, fun U => ?_⟩
  have := h.exists_chart U
  have hV : weightedReesVertexIdeal K d U = weightedReesVertexIdeal K' d' U := by
    unfold weightedReesVertexIdeal
    rw [hR U]
  rw [hR U, hV] at this
  exact this

private theorem blowup_map_exists {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {h : Z ⟶ X} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hd : 0 < d) (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    (hJ : ∀ e : ℤ, weightedSectionIdeal L d' e = weightedSectionIdeal (K.comap h) d e) :
    ∃ h' : Z' ⟶ X', h' ≫ σ = σ' ≫ h ∧ h'.appTop s = s' :=
  (IsCobordantBlowup.existsUnique_map hd hσ
    (isCobordantBlowup_of_sections_eq pZ σ' s' hJ hσ')).1.exists

private theorem blowup_map_unique {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    {u v : Z' ⟶ X'} (huv : u ≫ σ = v ≫ σ) (hu : u.appTop s = s') (hv : v.appTop s = s') :
    u = v := by
  refine hσ.hom_ext huv (hu.trans hv.symm) fun O => ?_
  have h1 : u.appTop s = Scheme.Hom.appTop (𝟙 Z') s' := by rw [hu]; rfl
  rw [h1]
  exact hσ'.appLE_mem_nonZeroDivisors (𝟙 Z') O

private theorem blowup_map_unique_one {k : Type u} [Field k]
    {X X' Z : Scheme.{u}} {pX : X ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    (hσ : IsCobordantBlowup pX K d σ s)
    {u v : Z ⟶ X'} (huv : u ≫ σ = v ≫ σ) (hu : u.appTop s = 1) (hv : v.appTop s = 1) :
    u = v := by
  refine hσ.hom_ext huv (hu.trans hv.symm) fun O => ?_
  rw [hu]
  have h1 : ((1 : Γ(Z, ⊤)) |_ O) = 1 := map_one _
  rw [h1]
  exact one_mem _

private theorem blowup_isIso_of_maps {k : Type u} [Field k]
    {X X' Z Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {K : X.IdealSheafData} {L : Z.IdealSheafData} {d d' : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ : IsCobordantBlowup pX K d σ s) (hσ' : IsCobordantBlowup pZ L d' σ' s')
    (ψ₀ : Z ⟶ X) [IsIso ψ₀] (ψ : Z' ⟶ X') (ψ' : X' ⟶ Z')
    (h1 : ψ ≫ σ = σ' ≫ ψ₀) (h2 : ψ' ≫ σ' = σ ≫ inv ψ₀)
    (s1 : ψ.appTop s = s') (s2 : ψ'.appTop s' = s) : IsIso ψ := by
  refine ⟨ψ', ?_, ?_⟩
  · refine blowup_map_unique hσ' hσ' (u := ψ ≫ ψ') (v := 𝟙 Z') ?_ ?_ ?_
    · rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc]; simp
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, s2, s1]
    · simp
  · refine blowup_map_unique hσ hσ (u := ψ' ≫ ψ) (v := 𝟙 X') ?_ ?_ ?_
    · rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]; simp
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, s1, s2]
    · simp

private theorem comap_eq_top_iff_of_isIso {X Y : Scheme.{u}} (ψ : Y ⟶ X) [IsIso ψ]
    (I : X.IdealSheafData) : I.comap ψ = ⊤ ↔ I = ⊤ := by
  constructor
  · intro h
    have : (I.comap ψ).comap (inv ψ) = I := by
      rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
    rw [← this, h, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [h, Scheme.IdealSheafData.comap_top]

private theorem sec_inv {X Z : Scheme.{u}} {K : X.IdealSheafData} {L : Z.IdealSheafData}
    {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d') (ψ₀ : Z ⟶ X) [IsIso ψ₀]
    (hJ : ∀ e : ℤ, weightedSectionIdeal L d' e = weightedSectionIdeal (K.comap ψ₀) d e) :
    ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal (L.comap (inv ψ₀)) d' e := by
  intro e
  rw [weightedSectionIdeal_comap_of_smooth (inv ψ₀) L hd' e, hJ e,
    weightedSectionIdeal_comap_of_smooth ψ₀ K hd e, ← Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]

/-- The reduced preimage of the reduction of an ideal sheaf is the reduced preimage of the ideal
sheaf itself. -/
private theorem radical_comap_radical {X Y : Scheme.{u}} (J : Y.IdealSheafData) (g : X ⟶ Y) :
    (J.radical.comap g).radical = (J.comap g).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := J.radical.comap g),
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := J.comap g),
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap]
  congr 2

/-- The first projection `A × T ⟶ A` onto an object over `Spec k`, for a monoid object `T` with
smooth structure morphism, is smooth. -/
private lemma smooth_fst {k : Type u} [Field k] (A : Over (Spec (.of k)))
    (T : Over (Spec (.of k))) [Smooth T.hom] : Smooth (fst A T).left := by
  have hP : CategoryTheory.IsPullback (fst A T).left (snd A T).left A.hom T.hom :=
    CategoryTheory.IsPullback.of_hasPullback A.hom T.hom
  exact MorphismProperty.of_isPullback (P := @Smooth) hP.flip inferInstance

open CobordantSequence in
/-- The comparison of the reduced pullbacks of a stable sequence `τ` along `ν` and along the
twisted morphism `(γ, ν) ≫ act`: an isomorphism `ψ` of the last stages, through which the
second is equal to the first, and which twists the last morphisms by the action of `T_n`. -/
private theorem twist_aux {k : Type u} [Field k] {B X : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {fX : X ⟶ B} {DX : X.IdealSheafData} {n : ℕ}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))}
    {E : Over (Spec (.of k))} {B' : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)}
    {DB' : Mori.Divisor B'} {fP : E.left ⟶ B'} {DP : E.left.IdealSheafData}
    (γ : E ⟶ (TorK k n).X) (ν : E ⟶ Over.mk (fX ≫ sB))
    {r : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (TorK k r).X (Over.mk (fV ≫ sB))} {tV : Fin r → Γ(V, ⊤)}
    {τ : CobordantSequence sB DB fX DX r V fV DV actV tV} {lτ : Fin r → Label}
    {rA : ℕ} {VA : Scheme.{u}} {fVA : VA ⟶ B'} {DVA : VA.IdealSheafData}
    {actVA : ModObj (TorK k rA).X (Over.mk (fVA ≫ sB'))} {tVA : Fin rA → Γ(VA, ⊤)}
    {A : CobordantSequence sB' DB' fP DP rA VA fVA DVA actVA tVA} {lA : Fin rA → Label}
    {c : VA ⟶ V}
    (H₁ : IsReducedPullback ν.left τ lτ A lA c) :
    ∀ {aT : ModObj (TorK k n).X (Over.mk (fV ≫ sB))}, StageAct act τ aT →
    ∀ {r₂ : ℕ} {V₂ : Scheme.{u}} {fV₂ : V₂ ⟶ B} {DV₂ : V₂.IdealSheafData}
      {actV₂ : ModObj (TorK k r₂).X (Over.mk (fV₂ ≫ sB))} {tV₂ : Fin r₂ → Γ(V₂, ⊤)}
      {τ₂ : CobordantSequence sB DB fX DX r₂ V₂ fV₂ DV₂ actV₂ tV₂} {L₂ : Fin r₂ → Label}
      {rM : ℕ} {VM : Scheme.{u}} {fVM : VM ⟶ B'} {DVM : VM.IdealSheafData}
      {actVM : ModObj (TorK k rM).X (Over.mk (fVM ≫ sB'))} {tVM : Fin rM → Γ(VM, ⊤)}
      {M : CobordantSequence sB' DB' fP DP rM VM fVM DVM actVM tVM} {lM : Fin rM → Label}
      {hM : VM ⟶ V₂},
      (⟨_, _, _, _, _, _, τ₂⟩ : Packed sB DB fX DX) = ⟨_, _, _, _, _, _, τ⟩ → HEq L₂ lτ →
      IsReducedPullback (lift γ ν ≫ act.smul).left τ₂ L₂ M lM hM →
      ∃ ψ : VA ⟶ VM, IsIso ψ ∧ EqRel M lM A lA ψ ∧
        ∃ w : Over.mk (down A ≫ E.hom) ⟶ Over.mk (fV ≫ sB), w.left = c ∧
          ∀ κ : VM ⟶ V, HEq κ hM →
            ψ ≫ κ = (lift (Over.homMk (U := Over.mk (down A ≫ E.hom)) (V := E) (down A) ≫ γ)
              w ≫ aT.smul).left := by
  induction H₁ with
  | nil hW hY =>
    intro aT haT r₂ V₂ fV₂ DV₂ actV₂ tV₂ τ₂ L₂ rM VM fVM DVM actVM tVM M lM hM e hL H₂
    cases H₂ with
    | nil hW' hY' =>
      have haT' : aT = act := haT
      subst haT'
      refine ⟨𝟙 _, inferInstance, rfl, Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom))
        (V := Over.mk (fX ≫ sB)) ν.left ((Over.w ν).trans (Category.id_comp _).symm), rfl, ?_⟩
      intro κ hκ
      obtain rfl := eq_of_heq hκ
      have hl : lift (Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := E) (𝟙 E.left) ≫ γ)
          (Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := Over.mk (fX ≫ sB)) ν.left
            ((Over.w ν).trans (Category.id_comp _).symm)) =
          Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := E) (𝟙 E.left) ≫ lift γ ν := by
        rw [comp_lift]
        congr 1
      change 𝟙 E.left ≫ _ = (lift (Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := E)
        (𝟙 E.left) ≫ γ) (Over.homMk (U := Over.mk (𝟙 E.left ≫ E.hom)) (V := Over.mk (fX ≫ sB))
          ν.left ((Over.w ν).trans (Category.id_comp _).symm)) ≫ aT.smul).left
      rw [hl, Category.assoc, Over.comp_left]
      rfl
    | keep =>
      have := congrArg snocData e
      cases this
    | delete =>
      have := congrArg snocData e
      cases this
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ ih =>
    intro aT haT r₂ V₂ fV₂ DV₂ actV₂ tV₂ τ₂ L₂ rM VM fVM DVM actVM tVM M lM hM e hL H₂
    obtain ⟨aT₀, hS₁, -, hJst, b, hbσ, hbs, haTb, -⟩ := haT
    cases H₂ with
    | nil =>
      have := congrArg snocData e
      cases this
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain ⟨ψ₀, hψ₀, hE₀, w₀, hw₀, hc₀⟩ := ih hS₁ rfl HEq.rfl H₂
      have hc := hc₀ h₂ HEq.rfl
      haveI := hψ₀
      have hd := hK₁.pos
      obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E)
          (down A₁) ≫ γ) w₀).left := ⟨_, rfl⟩
      have hcu : ψ₀ ≫ h₂ = u₀ ≫ aT₀.smul.left := by rw [hu₀]; exact hc
      have hh₁ : h₁ = u₀ ≫ (snd (TorK k n).X (Over.mk (fX₁ ≫ sB))).left := by
        rw [hu₀, ← Over.comp_left, lift_snd, hw₀]
      obtain ⟨hF1, -⟩ := stable_comap aT₀ hd hJst u₀
      have hb : b.smul ≫ Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁ = _ :=
        Over.OverMorphism.ext hbσ
      have haσ := smul_comp_of_lift act₁ aT₀ b aT (Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁)
        hb haTb
      have hJ' : ∀ e : ℤ, weightedSectionIdeal (K₁.comap h₁) d₁ e =
          weightedSectionIdeal ((K₁.comap h₂).comap ψ₀) d₁ e := by
        intro e
        rw [← Scheme.IdealSheafData.comap_comp, hcu, hF1 e, ← hh₁]
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      obtain ⟨j₁, -, hbA₁⟩ := hCB₁'
      obtain ⟨j₂, -, hbA₂⟩ := hCB₂'
      obtain ⟨ψ, hψσ, hψs⟩ := blowup_map_exists hd hbA₂ hbA₁ hJ'
      obtain ⟨ψ', hψ'σ, hψ's⟩ := blowup_map_exists hd hbA₁ hbA₂ (sec_inv hd hd ψ₀ hJ')
      have hψiso : IsIso ψ := blowup_isIso_of_maps hbA₂ hbA₁ ψ₀ ψ ψ' hψσ hψ'σ hψs hψ's
      have hwp : h₁' ≫ (σ₁ ≫ fX₁) ≫ sB = (σ₁' ≫ down A₁) ≫ E.hom := by
        simp only [Category.assoc]
        rw [reassoc_of% comp₁, ← hw₀]
        congr 1
        exact Over.w w₀
      refine ⟨ψ, hψiso, ⟨?_, ψ₀, ?_, fun e => ?_, hψiso, hψσ, hψs⟩,
        Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom))
          (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp, rfl, ?_⟩
      · simp
      · rw [Fin.init_snoc, Fin.init_snoc]; exact hE₀
      · rw [← weightedSectionIdeal_comap_of_smooth ψ₀ _ hd e]
        exact (hJ' e).symm
      · intro κ hκ
        obtain rfl := eq_of_heq hκ
        have hlift : lift (Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom)) (V := E)
              (σ₁' ≫ down A₁) ≫ γ)
            (Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom))
              (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp ≫
              Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁) =
            Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom))
              (V := Over.mk (down A₁ ≫ E.hom)) σ₁' ≫
              lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E) (down A₁) ≫ γ) w₀ := by
          rw [comp_lift]
          congr 1
          apply Over.OverMorphism.ext
          change h₁' ≫ σ₁ = σ₁' ≫ w₀.left
          rw [comp₁, hw₀]
        change ψ ≫ κ = (lift (Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom)) (V := E)
              (σ₁' ≫ down A₁) ≫ γ)
            (Over.homMk (U := Over.mk ((σ₁' ≫ down A₁) ≫ E.hom))
              (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp) ≫ aT.smul).left
        have e1 : ∀ F : Over.mk ((σ₁' ≫ down A₁) ≫ E.hom) ⟶
            (TorK k n).X ⊗ Over.mk ((σ₁ ≫ fX₁) ≫ sB),
            (F ≫ aT.smul).left ≫ σ₁ = (F ≫ ((TorK k n).X ◁
              Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁) ≫ aT₀.smul).left := by
          intro F
          rw [← haσ, ← Category.assoc F, Over.comp_left (f := F ≫ aT.smul)]
          rfl
        refine blowup_map_unique hb₁ hbA₁ ?_ ?_ ?_
        · rw [Category.assoc, comp₂, ← Category.assoc, hψσ, Category.assoc, hcu, hu₀, e1,
            lift_whiskerLeft_assoc, hlift]
          simp only [Over.comp_left, Over.homMk_left, Category.assoc]
        · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₂, hψs]
        · rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            appTop_smul_s b aT s₁ hbs haTb, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            ← Over.comp_left, lift_snd]
          exact app₁
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain ⟨ψ₀, hψ₀, hE₀, w₀, hw₀, hc₀⟩ := ih hS₁ rfl HEq.rfl H₂
      have hc := hc₀ h₂ HEq.rfl
      haveI := hψ₀
      have hd := hK₁.pos
      obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E)
          (down A₁) ≫ γ) w₀).left := ⟨_, rfl⟩
      have hcu : ψ₀ ≫ h₂ = u₀ ≫ aT₀.smul.left := by rw [hu₀]; exact hc
      have hh₁ : h₁ = u₀ ≫ (snd (TorK k n).X (Over.mk (fX₁ ≫ sB))).left := by
        rw [hu₀, ← Over.comp_left, lift_snd, hw₀]
      obtain ⟨-, hF2⟩ := stable_comap aT₀ hd hJst u₀
      exfalso
      apply hne₁
      have h1 : K₁.comap (u₀ ≫ aT₀.smul.left) = ⊤ := by
        rw [← hcu, Scheme.IdealSheafData.comap_comp, htop₂, Scheme.IdealSheafData.comap_top]
      rw [hh₁]
      exact hF2.1 h1
  | @delete n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ H₁ htop₁ μ₁ h₁' comp₁ app₁ ih =>
    intro aT haT r₂ V₂ fV₂ DV₂ actV₂ tV₂ τ₂ L₂ rM VM fVM DVM actVM tVM M lM hM e hL H₂
    obtain ⟨aT₀, hS₁, -, hJst, b, hbσ, hbs, haTb, -⟩ := haT
    cases H₂ with
    | nil =>
      have := congrArg snocData e
      cases this
    | @keep n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ hK₂' cK₂' cJ₂' Z₂' σ₂' s₂' actZ₂' hCB₂' hσ₂'
        hs₂' hZ₂ hactZ₂ H₂ hne₂ μ₂ hh₂ comp₂ app₂ =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain ⟨ψ₀, hψ₀, hE₀, w₀, hw₀, hc₀⟩ := ih hS₁ rfl HEq.rfl H₂
      have hc := hc₀ h₂ HEq.rfl
      haveI := hψ₀
      have hd := hK₁.pos
      obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E)
          (down A₁) ≫ γ) w₀).left := ⟨_, rfl⟩
      have hcu : ψ₀ ≫ h₂ = u₀ ≫ aT₀.smul.left := by rw [hu₀]; exact hc
      have hh₁ : h₁ = u₀ ≫ (snd (TorK k n).X (Over.mk (fX₁ ≫ sB))).left := by
        rw [hu₀, ← Over.comp_left, lift_snd, hw₀]
      obtain ⟨-, hF2⟩ := stable_comap aT₀ hd hJst u₀
      exfalso
      apply hne₂
      have h1 : K₁.comap (u₀ ≫ aT₀.smul.left) = ⊤ := hF2.2 (hh₁ ▸ htop₁)
      rw [← hcu, Scheme.IdealSheafData.comap_comp] at h1
      exact (comap_eq_top_iff_of_isIso ψ₀ _).1 h1
    | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
        X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
      have := congrArg snocData e
      simp only [snocData, Option.some.injEq] at this
      cases this
      obtain ⟨rfl, rfl⟩ := Fin.snoc_inj.1 (eq_of_heq hL)
      obtain ⟨ψ₀, hψ₀, hE₀, w₀, hw₀, hc₀⟩ := ih hS₁ rfl HEq.rfl H₂
      have hc := hc₀ h₂ HEq.rfl
      obtain ⟨u₀, hu₀⟩ : ∃ u₀, u₀ = (lift (Over.homMk (U := Over.mk (down A₁ ≫ E.hom)) (V := E)
          (down A₁) ≫ γ) w₀).left := ⟨_, rfl⟩
      have hcu : ψ₀ ≫ h₂ = u₀ ≫ aT₀.smul.left := by rw [hu₀]; exact hc
      have hb : b.smul ≫ Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁ = _ :=
        Over.OverMorphism.ext hbσ
      have haσ := smul_comp_of_lift act₁ aT₀ b aT (Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁)
        hb haTb
      obtain ⟨i₁, -, hb₁⟩ := hCB₁
      have hwp : h₁' ≫ (σ₁ ≫ fX₁) ≫ sB = down A₁ ≫ E.hom := by
        simp only [Category.assoc]
        rw [reassoc_of% comp₁, ← hw₀]
        exact Over.w w₀
      refine ⟨ψ₀, hψ₀, hE₀, Over.homMk (U := Over.mk (down A₁ ≫ E.hom))
          (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp, rfl, ?_⟩
      intro κ hκ
      obtain rfl := eq_of_heq hκ
      have hw' : Over.homMk (U := Over.mk (down A₁ ≫ E.hom))
          (V := Over.mk ((σ₁ ≫ fX₁) ≫ sB)) h₁' hwp ≫
          Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁ = w₀ := by
        apply Over.OverMorphism.ext
        change h₁' ≫ σ₁ = w₀.left
        rw [comp₁, hw₀]
      have e1 : ∀ F : Over.mk (down A₁ ≫ E.hom) ⟶
          (TorK k n).X ⊗ Over.mk ((σ₁ ≫ fX₁) ≫ sB),
          (F ≫ aT.smul).left ≫ σ₁ = (F ≫ ((TorK k n).X ◁
            Over.homMk (V := Over.mk (fX₁ ≫ sB)) σ₁) ≫ aT₀.smul).left := by
        intro F
        rw [← haσ, ← Category.assoc F, Over.comp_left (f := F ≫ aT.smul)]
        rfl
      refine blowup_map_unique_one hb₁ ?_ ?_ ?_
      · rw [Category.assoc, comp₂, hcu, hu₀, e1, lift_whiskerLeft_assoc, hw']
        rfl
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, app₂, map_one]
      · rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          appTop_smul_s b aT s₁ hbs haTb, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          ← Over.comp_left, lift_snd]
        exact app₁

end TwistedPullbackAux

/-- **The twisted pullback of a stable sequence.** Let `S` be a cobordant sequence on `(W, D_W, f)`
with last stage `X = W_n` (action `act` of `T_n`), `g : Y ⟶ W` smooth, `S'` a cobordant sequence on
`(Y, g⁻¹(D_W)_red, g ≫ f)` with last stage `Z` and `h : Z ⟶ X` over `B`, `P = Y ×_W X` with
projections `q`, `p`, `δ : 𝔾ₘ^e ⟶ T_n` and `α : Z × 𝔾ₘ^e ≅ P` an isomorphism over `Y` with
`q α (z, u) = δ(u) · h(z)` and `α⁻¹(D_P) = pr₁⁻¹(D_Z)`; put `μ = α ≫ q`. Let `τ` be a cobordant
sequence on `X` with labels `lτ`, and `aT` an action of `T_n` on its last stage obtained along the
steps of `τ` from `act` by lifting, all ideals of sections of the centres being `T_n`-stable. Then
`μ` and `pr₁` are smooth, `μ ≫ f_X = pr₁ ≫ f_Z`, `μ⁻¹(D_X)_red = pr₁⁻¹(D_Z)_red`, and for every
reduced pullback `τZ` of `τ` along `h`, every reduced pullback `τμ` of `τ` along `μ` and every
reduced pullback `τpr` of `τZ` along `pr₁` (both on the same structure of `Z × 𝔾ₘ^e`), `τpr` is
equal to `τμ` through some `ψ`. -/
@[mmp "lem_tzn1_al_reduced_pullback_equivariant_twisted"]
public theorem CobordantSequence.IsReducedPullback.exists_equalThrough_twisted
    {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g]
    -- the cobordant sequence `σ = S` on `W`, with last stage `(X, T_n)`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    -- the last stage `Z` of the reduced pullback `g^*σ` on `Y`, and `h : Z ⟶ X`
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    (S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t)
    {h : Z ⟶ X} (hfZ : h ≫ fX = fZ)
    -- the fibre product `P = Y ×_W X`
    {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
    (hP : IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g)
    -- the deleted factors `δ : 𝔾ₘ^e ⟶ T_n` and the isomorphism `α : Z × 𝔾ₘ^e ≅ P`
    {e : ℕ}
    (δ : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⟶
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X)
    (α : (Over.mk (fZ ≫ sB) ⊗ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left ≅ P)
    (hαp : α.hom ≫ p = (fst (Over.mk (fZ ≫ sB)) (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left ≫
      CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Y)
        (fun _ ↦ 𝟙 Y) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S')
    (hαq : α.hom ≫ q = (lift (snd _ _ ≫ δ)
      (fst _ _ ≫ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫ act.smul).left)
    (hαD : (DX.comap q).radical.comap α.hom = DZ.comap (fst (Over.mk (fZ ≫ sB))
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left)
    -- the cobordant sequence `τ` on `X`, with labels `lτ`
    {r : ℕ} {V : Scheme.{u}} {fV : V ⟶ B} {DV : V.IdealSheafData}
    {actV : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
      (Over.mk (fV ≫ sB))}
    {tV : Fin r → Γ(V, ⊤)} {τ : CobordantSequence sB DB fX DX r V fV DV actV tV}
    {lτ : Fin r → Label}
    -- the actions of `T_n` on the stages of `τ`, ending with `aT` on the last stage
    {aT : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fV ≫ sB))}
    (haT : CobordantSequence.rec
        (motive := fun _ Xj fXj _ _ _ _ ↦
          ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
            (Over.mk (fXj ≫ sB)) → Prop)
        -- the stage `τ_0 = X`: the given action
        (fun _ aT' ↦ aT' = act)
        -- the step `σ : X' ⟶ Xj` of `τ` along `(K, d)`, with exceptional coordinate `s`
        (fun {j Xj fXj _ actj _} _ K d _ _ _ {_} σ s act' _ _ _ _ _ ih aT' ↦
          ∃ aT₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
              (Over.mk (fXj ≫ sB)),
            ih aT₀ ∧
            -- the action of `T_n` on `τ_j` commutes with that of `T^τ_j`
            (_ ◁ actj.smul) ≫ aT₀.smul =
              lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ aT₀.smul) ≫
                actj.smul ∧
            -- all `J_e(K, d)` are `T_n`-stable
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap aT₀.smul.left =
              (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fXj ≫ sB))).left) ∧
            -- the lifted action `b` of `(T_n × T^τ_j) × 𝔾ₘ` on `τ_{j+1}`
            ∃ b : ModObj (((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X ⊗
                (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X) ⊗
                (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
                (Over.mk ((σ ≫ fXj) ≫ sB)),
              b.smul.left ≫ σ =
                ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
                  (α_ _ _ _).hom ≫ (_ ◁ actj.smul) ≫ aT₀.smul).left ∧
              b.smul.left.appTop s =
                (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
                    ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
                  (snd _ (Over.mk ((σ ≫ fXj) ≫ sB))).left.appTop s ∧
              -- its restriction to `T_n` is the action of `T_n` on `τ_{j+1}`
              aT'.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷
                _) ≫ b.smul ∧
              -- its restriction to `T^τ_{j+1} = T^τ_j × 𝔾ₘ` is the action of `τ`
              act'.smul = ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ▷ _) ≫ b.smul)
        τ aT)
    -- a reduced pullback `τZ` of `(τ, lτ)` along `h`
    {rZ : ℕ} {VZ : Scheme.{u}} {fVZ : VZ ⟶ B} {DVZ : VZ.IdealSheafData}
    {actVZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) rZ).X
      (Over.mk (fVZ ≫ sB))}
    {tVZ : Fin rZ → Γ(VZ, ⊤)} {τZ : CobordantSequence sB DB fZ DZ rZ VZ fVZ DVZ actVZ tVZ}
    {lτZ : Fin rZ → Label} {hZ : VZ ⟶ V} (hτZ : τ.IsReducedPullback h lτ τZ lτZ hZ)
    -- a structure on `Z × 𝔾ₘ^e`, carrying the reduced pullbacks along `μ` and `pr₁`
    {B' : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {fP : (Over.mk (fZ ≫ sB) ⊗ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left ⟶ B'}
    {DP : (Over.mk (fZ ≫ sB) ⊗ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left.IdealSheafData}
    -- a reduced pullback `τμ` of `(τ, lτ)` along `μ = α ≫ q`
    {rμ : ℕ} {Vμ : Scheme.{u}} {fVμ : Vμ ⟶ B'} {DVμ : Vμ.IdealSheafData}
    {actVμ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) rμ).X
      (Over.mk (fVμ ≫ sB'))}
    {tVμ : Fin rμ → Γ(Vμ, ⊤)} {τμ : CobordantSequence sB' DB' fP DP rμ Vμ fVμ DVμ actVμ tVμ}
    {lτμ : Fin rμ → Label} {hμ : Vμ ⟶ V} (hτμ : τ.IsReducedPullback (α.hom ≫ q) lτ τμ lτμ hμ)
    -- a reduced pullback `τpr` of `(τZ, lτZ)` along `pr₁ : Z × 𝔾ₘ^e ⟶ Z`
    {rpr : ℕ} {Vpr : Scheme.{u}} {fVpr : Vpr ⟶ B'} {DVpr : Vpr.IdealSheafData}
    {actVpr : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) rpr).X
      (Over.mk (fVpr ≫ sB'))}
    {tVpr : Fin rpr → Γ(Vpr, ⊤)}
    {τpr : CobordantSequence sB' DB' fP DP rpr Vpr fVpr DVpr actVpr tVpr}
    {lτpr : Fin rpr → Label} {hpr : Vpr ⟶ VZ}
    (hτpr : τZ.IsReducedPullback (fst (Over.mk (fZ ≫ sB))
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left
      lτZ τpr lτpr hpr) :
    -- `μ` and `pr₁` are smooth
    Smooth (α.hom ≫ q) ∧
    Smooth (fst (Over.mk (fZ ≫ sB)) (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left ∧
    -- they give `Z × 𝔾ₘ^e` the same structure over `B`
    (α.hom ≫ q) ≫ fX = (fst (Over.mk (fZ ≫ sB)) (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
      (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left ≫ fZ ∧
    (DX.comap (α.hom ≫ q)).radical =
      (DZ.comap (fst (Over.mk (fZ ≫ sB)) (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
        (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left).radical ∧
    -- `(τpr, lτpr)` is equal to `(τμ, lτμ)` through some `ψ`
    ∃ ψ : Vpr ⟶ Vμ,
      CobordantSequence.rec
        (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
          ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B') (DX₂ : X₂.IdealSheafData)
            (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
              (Over.mk (fX₂ ≫ sB')))
            (t₂ : Fin n₂ → Γ(X₂, ⊤)),
            CobordantSequence sB' DB' fP DP n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
              (X₂ ⟶ X₁) → Prop)
        (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
          CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦
              (X₂ ⟶ (Over.mk (fZ ≫ sB) ⊗ (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k))))
                (𝟙_ _) (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                e).X).left) → Prop)
            (fun _ φ ↦ φ = 𝟙 _)
            (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ ↦ False) S₂ φ)
        (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂ φ ↦
          CobordantSequence.rec
            (motive := fun n₂ X₂ _ _ _ _ _ ↦ (Fin n₂ → Label) → (X₂ ⟶ X₁) → Prop)
            (fun _ _ _ ↦ False)
            (fun {m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {_} σ₂ s₂ _ _ _ _ _ _ _ l₂ φ ↦
              l₁ (Fin.last n₁) = l₂ (Fin.last m) ∧
              ∃ φ₀ : X₂₀ ⟶ X₁₀,
                ih (Fin.init l₁) m X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ (Fin.init l₂) φ₀ ∧
                (∀ e : ℤ,
                  (weightedSectionIdeal K₁ d₁ e).comap φ₀ = weightedSectionIdeal K₂ d₂ e) ∧
                IsIso φ ∧ φ ≫ σ₁ = σ₂ ≫ φ₀ ∧ φ.appTop s₁ = s₂)
            S₂ l₂ φ)
        τμ lτμ rpr Vpr fVpr DVpr actVpr tVpr τpr lτpr ψ := by
  open TwistedPullbackAux in
  haveI hq : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hP.flip inferInstance
  haveI := smooth_torus_hom (k := k) e
  haveI hsm : Smooth (fst (Over.mk (fZ ≫ sB)) (TorK k e).X).left := smooth_fst _ _
  refine ⟨inferInstance, hsm, ?_, ?_, ?_⟩
  · calc (α.hom ≫ q) ≫ fX = α.hom ≫ q ≫ down S ≫ f := by
          rw [Category.assoc, ← fX_eq_down S]
      _ = α.hom ≫ p ≫ g ≫ f := by rw [reassoc_of% hP.w]
      _ = _ ≫ down S' ≫ g ≫ f := by rw [reassoc_of% hαp]
      _ = _ := by rw [← fX_eq_down S']
  · rw [Scheme.IdealSheafData.comap_comp, ← radical_comap_radical, hαD]
  · rw [hαq] at hτμ
    have H₁ : CobordantSequence.IsReducedPullback
        (fst (Over.mk (fZ ≫ sB)) (TorK k e).X ≫
          Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])).left
        τ lτ τpr lτpr (hpr ≫ hZ) := hτZ.comp hτpr
    have haT' : StageAct act τ aT := haT
    have H₂ : CobordantSequence.IsReducedPullback
        (lift (snd (Over.mk (fZ ≫ sB)) (TorK k e).X ≫ δ)
          (fst (Over.mk (fZ ≫ sB)) (TorK k e).X ≫
            Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫ act.smul).left
        τ lτ τμ lτμ hμ := hτμ
    obtain ⟨ψ, -, hE, -⟩ := twist_aux _ _ H₁ haT' rfl HEq.rfl H₂
    exact ⟨ψ, hE⟩

end MMP

end
