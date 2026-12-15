module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageActions
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DependsOnlyOnSections
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ConcatenationLiftStep
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TorusActionLift
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists

/-!
# Concatenation with an equivariant value

Let `𝓕` be an order reduction functor on `𝒞 ∈ {𝒞_n, 𝒞_n^max}` (`IsLogOrderReductionFunctor`), let
`σ₀` be a cobordant sequence (`CobordantSequence`) of length `r` on a log smooth `B`-scheme `W₀`,
ending at the stage `(W_r, T_r)`, and let `(ℐ', b)` be a marked ideal on `W_r` with `b ≥ 1` and
`ℐ'` `T_r`-stable. Suppose that the equivariant value `τ = 𝓕^{T_r}(W_r, ℐ', b)`
(`equivariantValue`) is a sequence, with stages `τ_j` and centres `(K_j, d_j)`. Then every ideal of
sections `J_e(K_j, d_j)` (`weightedSectionIdeal`) is stable under the torus `T_r × T^τ_j` acting on
`τ_j` by the lifted actions, and `σ₀` followed by `τ`, the centre `(K_j, d_j)` of `τ` being
represented by `(J_{d_j}(K_j, d_j), d_j)`, is a cobordant sequence of length `r + m` on `W₀`.

## Main results

* `CobordantSequence.exists_append_of_equivariantValue_eq_some`: the concatenation of `σ₀` and the
  equivariant value `τ` is a cobordant sequence on `W₀`, and the ideals of sections of the steps of
  `τ` are stable under the tori of the concatenation.

## Implementation notes

* The concatenation is described along the steps of `τ`, by the recursor of `CobordantSequence`: to
  the prefix `τ_{≤ j}` of `τ` ending at `X_j` it assigns the predicate "`S` is `σ₀` followed by
  `τ_{≤ j}`" on cobordant sequences `S` of length `r + j` on `W₀` ending at `X_j`. For `j = 0` this
  says that `S` is `σ₀`, with its action and exceptional coordinates. For the step `X_{j+1} ⟶ X_j`
  of `τ` with centre `(K, d)` it says that `S` is obtained, by `CobordantSequence.snoc`, from a
  sequence `S₀` which is `σ₀` followed by `τ_{≤ j}`, with the centre `(J_d(K, d), d)`, the same
  morphism `X_{j+1} ⟶ X_j`, the same exceptional coordinate and the same boundary; and that all
  `J_e(K, d)` are stable under the action of `T_{r+j}` on `X_j` carried by `S₀`. Since
  `CobordantSequence.snoc` records the lifted action of `T_{r+j+1} = T_{r+j} × 𝔾ₘ` by its defining
  properties, the action of `T_{r+j} = T_r × T^τ_j` on `X_j` is the one in which `T_r` acts by the
  lifted actions.
* The torus `T_{r+j}` of the concatenation is `T_r ⊗ 𝔾ₘ ⊗ ⋯ ⊗ 𝔾ₘ`, the product of `T_r` and `j`
  copies of `𝔾ₘ`; it contains `T_r`, so stability under `T_{r+j}` implies stability under `T_r`.
* The centre `K_j` itself need not be `T_r`-stable, only its ideals of sections are; this is why
  the concatenation uses `J_{d_j}(K_j, d_j)`, which has the same ideals of sections.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section ConcatAux

open MonObj

private noncomputable abbrev TorC (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

private noncomputable abbrev GmC (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The splitting `T_{r+j} ≅ T_r ⊗ T_j` of tori, as monoid objects. -/
private noncomputable def torSplit (k : Type u) [Field k] (r : ℕ) :
    ∀ j : ℕ, TorC k (r + j) ≅ TorC k r ⊗ TorC k j
  | 0 => (ρ_ (TorC k r)).symm
  | j + 1 => whiskerRightIso (torSplit k r j) (Mon.mk (GmC k)) ≪≫ α_ _ _ _

private lemma torSplit_zero (k : Type u) [Field k] (r : ℕ) :
    (torSplit k r 0).hom.hom = (ρ_ (TorC k r).X).inv := by
  simp [torSplit]

private lemma torSplit_succ (k : Type u) [Field k] (r j : ℕ) :
    (torSplit k r (j + 1)).hom.hom =
      ((torSplit k r j).hom.hom ▷ GmC k) ≫ (α_ (TorC k r).X (TorC k j).X (GmC k)).hom := by
  simp [torSplit]

variable {S : Scheme.{u}}

private lemma sm_of_restrict {M N Y : Over S} [MonObj M] [MonObj N] (a : ModObj M Y)
    (b : ModObj N Y) (j : M ⟶ N) (h : a.smul = (j ▷ Y) ≫ b.smul) {W : Over S} (g : W ⟶ M)
    (y : W ⟶ Y) : sm g y = sm (g ≫ j) y := by
  show lift g y ≫ a.smul = lift (g ≫ j) y ≫ b.smul
  rw [h, ← Category.assoc, lift_whiskerRight]

/-- A `(G ⊗ H) ⊗ M`-action restricts to `G` and to `H ⊗ M`, and it is recovered from them. -/
private lemma prod_decomp {G H M Y : Over S} [MonObj G] [MonObj H] [MonObj M]
    (b : ModObj ((G ⊗ H) ⊗ M) Y) (a₁ : ModObj G Y) (a₂ : ModObj (H ⊗ M) Y)
    (h₁ : a₁.smul = (lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M]) ▷ Y) ≫ b.smul)
    (h₂ : a₂.smul = ((lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) ▷ Y) ≫ b.smul) :
    b.smul = ((α_ G H M).hom ▷ Y) ≫ prodSmul G (H ⊗ M) Y := by
  apply ext_elem
  intro W e
  have he : e = lift (lift (lift (e ≫ fst _ _ ≫ fst _ _ ≫ fst _ _)
      (e ≫ fst _ _ ≫ fst _ _ ≫ snd _ _)) (e ≫ fst _ _ ≫ snd _ _)) (e ≫ snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    · simp
  generalize e ≫ fst _ _ ≫ fst _ _ ≫ fst _ _ = g at he
  generalize e ≫ fst _ _ ≫ fst _ _ ≫ snd _ _ = h at he
  generalize e ≫ fst _ _ ≫ snd _ _ = m at he
  generalize e ≫ snd _ _ = y at he
  subst he
  have e1 : lift (lift (lift g h) m) y ≫ ((α_ G H M).hom ▷ Y ≫ prodSmul G (H ⊗ M) Y) =
      sm g (sm (lift h m) y) := by
    rw [← Category.assoc, lift_whiskerRight, lift_lift_assoc_hom]; exact elem_prodSmul _ _ _
  rw [e1, sm_of_restrict a₂ b _ h₂, sm_of_restrict a₁ b _ h₁, ← mul_sm]
  show sm _ y = sm _ y
  congr 1
  have hp : g ≫ lift (lift (𝟙 G) (toUnit G ≫ η[H])) (toUnit G ≫ η[M]) =
      lift (lift g (toUnit W ≫ η[H])) (toUnit W ≫ η[M]) := by simp
  have hq : lift h m ≫ (lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) =
      lift (lift (toUnit W ≫ η[G]) h) m := by simp
  rw [hp, hq, mul_tensor, mul_tensor, mul_one_elem, one_mul_elem, one_mul_elem]

/-- Restricting `b` along `e ▷ M` and then to `M` is restricting to `M` through `H ⊗ M`. -/
private lemma restrict_gm_eq {A G H M Y : Over S} [MonObj A] [MonObj G] [MonObj H] [MonObj M]
    (e : A ⟶ G ⊗ H) [IsMonHom e] (b : ModObj ((G ⊗ H) ⊗ M) Y) (a₂ : ModObj (H ⊗ M) Y)
    (h₂ : a₂.smul = ((lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) ▷ Y) ≫ b.smul) :
    (lift (toUnit M ≫ η[A]) (𝟙 M) ▷ Y) ≫ (((e ▷ M) ▷ Y) ≫ b.smul) =
      (lift (toUnit M ≫ η[H]) (𝟙 M) ▷ Y) ≫ a₂.smul := by
  have h1 : η[A] ≫ e = η[G ⊗ H] := IsMonHom.one_hom e
  have key : lift (toUnit M ≫ η[A]) (𝟙 M) ≫ e ▷ M =
      lift (toUnit M ≫ η[H]) (𝟙 M) ≫ (lift (toUnit H ≫ η[G]) (𝟙 H) ▷ M) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp [h1, one_tensor]
      · simp [h1, one_tensor]
    · simp
  rw [h₂, ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, key]

/-- Transport of the equivariance of `σ` along `e ▷ M`. -/
private lemma comp_transport {A G H M Y Y' : Over S} [MonObj A] [MonObj G] [MonObj H] [MonObj M]
    (e : A ⟶ G ⊗ H) (b : ModObj ((G ⊗ H) ⊗ M) Y') (act₁ : ModObj (A ⊗ M) Y')
    (h₁ : act₁.smul = ((e ▷ M) ▷ Y') ≫ b.smul) (σo : Y' ⟶ Y) (P : (G ⊗ H) ⊗ Y ⟶ Y)
    (hb : b.smul ≫ σo = (fst (G ⊗ H) M ⊗ₘ σo) ≫ P) :
    act₁.smul ≫ σo = (fst A M ⊗ₘ σo) ≫ (e ▷ Y) ≫ P := by
  rw [h₁, Category.assoc, hb, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

private lemma appTop_comp' {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    (f ≫ g).appTop x = f.appTop (g.appTop x) := by
  rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]

/-- Transport of the value of the coordinate `s` along `e ▷ M`. -/
private lemma appTop_transport {A G H M Y' : Over S} [MonObj A] [MonObj G] [MonObj H] [MonObj M]
    (e : A ⟶ G ⊗ H) (b : ModObj ((G ⊗ H) ⊗ M) Y') (act₁ : ModObj (A ⊗ M) Y')
    (h₁ : act₁.smul = ((e ▷ M) ▷ Y') ≫ b.smul) (c : Γ(M.left, ⊤)) (s : Γ(Y'.left, ⊤))
    (hb : b.smul.left.appTop s =
      (fst _ _ ≫ snd (G ⊗ H) M).left.appTop c * (snd _ Y').left.appTop s) :
    act₁.smul.left.appTop s =
      (fst _ _ ≫ snd A M).left.appTop c * (snd _ Y').left.appTop s := by
  have hx1 : ((e ▷ M) ▷ Y').left ≫ (fst _ _ ≫ snd (G ⊗ H) M).left =
      (fst _ _ ≫ snd A M).left := by
    rw [← Over.comp_left]; congr 1; simp
  have hx2 : ((e ▷ M) ▷ Y').left ≫ (snd ((G ⊗ H) ⊗ M) Y').left = (snd (A ⊗ M) Y').left := by
    rw [← Over.comp_left]; congr 1; simp
  rw [h₁, Over.comp_left, appTop_comp', hb, map_mul, ← appTop_comp', ← appTop_comp', hx1, hx2]

/-- Stability under a product action is stability under the two factors. -/
private lemma comap_of_prod {A G H Y : Over S} [MonObj A] [MonObj G] [MonObj H] [ModObj G Y]
    [ModObj H Y] (e : A ⟶ G ⊗ H) (a : ModObj A Y) (ha : a.smul = (e ▷ Y) ≫ prodSmul G H Y)
    (L : Y.left.IdealSheafData)
    (hG : L.comap (ModObj.smul (M := G) (X := Y)).left = L.comap (snd G Y).left)
    (hH : L.comap (ModObj.smul (M := H) (X := Y)).left = L.comap (snd H Y).left) :
    L.comap a.smul.left = L.comap (snd A Y).left := by
  rw [ha, Over.comp_left, Scheme.IdealSheafData.comap_comp, comap_prodSmul L hG hH,
    ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, whiskerRight_snd]

/-- The action of `G` is the product of itself with the trivial action. -/
private lemma base_prod {G X : Over S} [MonObj G] (a : ModObj G X) :
    a.smul = ((ρ_ G).inv ▷ X) ≫
      @prodSmul S G (𝟙_ (Over S)) X _ _ a (ModObj.instTensorUnit X) := by
  letI := a
  have h : @prodSmul S G (𝟙_ (Over S)) X _ _ a (ModObj.instTensorUnit X) =
      ((ρ_ G).hom ▷ X) ≫ a.smul := by
    show (α_ G (𝟙_ (Over S)) X).hom ≫ (G ◁ (λ_ X).hom) ≫ a.smul = _
    rw [← Category.assoc, triangle]
  rw [h, ← Category.assoc, ← comp_whiskerRight]
  simp

/-- The action of the last stage of a cobordant sequence is an action on a log scheme. -/
private theorem isLogAction_of_seq {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorC k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogAction (TorC k n).X sB fX DX := by
  cases S with
  | nil hW =>
    refine @IsLogAction.mk k _ B W (TorC k 0).X _ sB f (ModObj.instTensorUnit _) DW ?_ ?_
    · show (λ_ (Over.mk (f ≫ sB))).hom.left ≫ f = (snd (𝟙_ (Over (Spec (.of k))))
        (Over.mk (f ≫ sB))).left ≫ f
      rw [leftUnitor_hom]
    · show DW.comap (λ_ (Over.mk (f ≫ sB))).hom.left = DW.comap (snd (𝟙_ (Over (Spec (.of k))))
        (Over.mk (f ≫ sB))).left
      rw [leftUnitor_hom]
  | snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' hσ hsm hs hX' hact' => exact hact'

end ConcatAux

/-- The induction along `τ`: given the actions of `T_r` on the stages of `τ`, the concatenation of
`σ₀` with `τ` exists, its actions are the products of the actions of `T_r` and `T^τ_j`. -/
private theorem concat_ind {k : Type u} [Field k]
    {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B}
    {D₀ : W₀.IdealSheafData}
    {r : ℕ} {W : Scheme.{u}} {fW : W ⟶ B} {DW : W.IdealSheafData}
    {actW : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
      (Over.mk (fW ≫ sB))}
    {sW : Fin r → Γ(W, ⊤)} (σ₀ : CobordantSequence sB DB f₀ D₀ r W fW DW actW sW)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {sτ : Fin m → Γ(X, ⊤)} (τ : CobordantSequence sB DB fW DW m X fX DX actτ sτ) :
    ∀ (aT : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
        (Over.mk (fX ≫ sB))),
      (CobordantSequence.rec
        (motive := fun _ Xj fXj _ _ _ _ ↦
          ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
            (Over.mk (fXj ≫ sB)) → Prop)
        (fun _ aT' ↦ aT' = actW)
        (fun {j Xj fXj _ actj _} _ K d _ _ _ {_} σ s act' _ _ _ _ _ ih aT' ↦
          ∃ aT₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
              (Over.mk (fXj ≫ sB)),
            ih aT₀ ∧
            (_ ◁ actj.smul) ≫ aT₀.smul =
              lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ aT₀.smul) ≫
                actj.smul ∧
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap aT₀.smul.left =
              (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fXj ≫ sB))).left) ∧
            ∃ b : ModObj (((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X ⊗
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
              aT'.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷
                _) ≫ b.smul ∧
              act'.smul = ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ▷ _) ≫ b.smul) τ aT) →
      ∃ (act₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (r + m)).X
          (Over.mk (fX ≫ sB)))
        (t₀ : Fin (r + m) → Γ(X, ⊤))
        (S₀ : CobordantSequence sB DB f₀ D₀ (r + m) X fX DX act₀ t₀),
        CobordantSequence.rec
          (motive := fun j Xj fXj DXj _ _ _ ↦
            ∀ (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (r + j)).X
                (Over.mk (fXj ≫ sB)))
              (t' : Fin (r + j) → Γ(Xj, ⊤)),
              CobordantSequence sB DB f₀ D₀ (r + j) Xj fXj DXj act' t' → Prop)
          (fun _ act' t' S' ↦ act' = actW ∧ t' = sW ∧ HEq S' σ₀)
          (fun {j Xj fXj DXj _ _} _ K d _ _ _ {_} σ s _ _ _ _ hX' _ ih act' _ S' ↦
            ∃ (act₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (r + j)).X
                (Over.mk (fXj ≫ sB)))
              (t₀ : Fin (r + j) → Γ(Xj, ⊤))
              (S₀ : CobordantSequence sB DB f₀ D₀ (r + j) Xj fXj DXj act₀ t₀),
              ih act₀ t₀ S₀ ∧
              (∀ e : ℤ, (weightedSectionIdeal K d e).comap act₀.smul.left =
                (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fXj ≫ sB))).left) ∧
              ∃ hK cK cW hσ hsm hs hact,
                HEq S' (CobordantSequence.snoc S₀ (weightedSectionIdeal K d d) d hK cK cW σ s act'
                  hσ hsm hs hX' hact))
          τ act₀ t₀ S₀ ∧
        IsLogAction (TorC k (r + m)).X sB fX DX ∧
        act₀.smul = ((torSplit k r m).hom.hom ▷ Over.mk (fX ≫ sB)) ≫
          @prodSmul (Spec (.of k)) (TorC k r).X (TorC k m).X (Over.mk (fX ≫ sB)) _ _ aT actτ := by
  induction τ with
  | nil hW =>
    intro aT hrec
    obtain rfl : aT = actW := hrec
    refine ⟨aT, sW, σ₀, ⟨rfl, rfl, HEq.rfl⟩, isLogAction_of_seq σ₀, ?_⟩
    rw [torSplit_zero]
    exact base_prod aT
  | @snoc n X fX DX act s₀ S₁ K d hK comap_K comap_wSI X' σ s act' hσ hsm hs hX' hact' ih =>
    intro aT hrec
    obtain ⟨aT₀, hrec₀, hcomm₀, hstab₀, b, hb1, hb2, haT, hact'eq⟩ := hrec
    obtain ⟨act₀, t₀, S₀, hR₀, hlog₀, hprod₀⟩ := ih aT₀ hrec₀
    have hd : 0 < d := hK.pos
    obtain ⟨h1, hKc, -, -, h5⟩ :=
      weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff sB DB fX DX K hd
    have hstab : ∀ e : ℤ, (weightedSectionIdeal K d e).comap act₀.smul.left =
        (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left := fun e =>
      comap_of_prod _ act₀ hprod₀ _ (hstab₀ e) (comap_wSI e)
    let e : (TorC k (r + n)).X ⟶ (TorC k r).X ⊗ (TorC k n).X := (torSplit k r n).hom.hom
    let σo : Over.mk ((σ ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk σ
    letI act₁ : ModObj (TorC k (r + n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB)) :=
      Mod.scalarRestriction (e ▷ GmC k) (Over.mk ((σ ≫ fX) ≫ sB))
    have hact₁ : act₁.smul = ((e ▷ GmC k) ▷ Over.mk ((σ ≫ fX) ≫ sB)) ≫ b.smul := rfl
    have hsm₁ : act₁.smul.left ≫ σ =
        ((fst _ (GmC k) ⊗ₘ Over.homMk σ) ≫ act₀.smul).left := by
      have h := comp_transport e b act₁ hact₁ σo _ (Over.OverMorphism.ext hb1)
      have h' : act₁.smul ≫ σo = (fst _ (GmC k) ⊗ₘ σo) ≫ act₀.smul := by rw [h, hprod₀]
      exact congrArg Over.Hom.left h'
    have hs₁ := appTop_transport e b act₁ hact₁ _ s hb2
    obtain ⟨instG, hinstG, hcb⟩ := hσ
    have hσ₁ : ∃ _ : ModObj (GmC k) (Over.mk (σ ≫ fX ≫ sB)),
        ModObj.smul (M := GmC k) (X := Over.mk (σ ≫ fX ≫ sB)) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act₁.smul ∧
        IsCobordantBlowup (fX ≫ sB) (weightedSectionIdeal K d d) d σ s := by
      refine ⟨instG, ?_, (h5 (fX ≫ sB) σ s).2 hcb⟩
      rw [hinstG]
      exact (restrict_gm_eq e b act' hact'eq).symm
    have hlog₁ : IsLogAction (TorC k (r + n + 1)).X sB (σ ≫ fX)
        (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical := by
      letI : GrpObj (TorC k (r + n)).X := torusGrp k (r + n)
      haveI : Smooth (TorC k (r + n)).X.hom := smooth_torusMon k (r + n)
      exact isLogAction_lifted (G := (TorC k (r + n)).X) hlog₀ σo rfl hsm₁ hs₁
    have hK' := hKc.2 hK
    have cK' : (weightedSectionIdeal K d d).comap act₀.smul.left =
        (weightedSectionIdeal K d d).comap (snd _ (Over.mk (fX ≫ sB))).left := hstab d
    have cW' : ∀ e : ℤ, (weightedSectionIdeal (weightedSectionIdeal K d d) d e).comap
        act₀.smul.left = (weightedSectionIdeal (weightedSectionIdeal K d d) d e).comap
          (snd _ (Over.mk (fX ≫ sB))).left := fun e => by rw [h1 e]; exact hstab e
    refine ⟨act₁, _, CobordantSequence.snoc S₀ (weightedSectionIdeal K d d) d hK' cK' cW' σ s act₁
      hσ₁ hsm₁ hs₁ hX' hlog₁, ⟨act₀, t₀, S₀, hR₀, hstab, hK', cK', cW', hσ₁, hsm₁, hs₁, hlog₁,
        HEq.rfl⟩, hlog₁, ?_⟩
    have hdec := prod_decomp b aT act' haT hact'eq
    show ((e ▷ GmC k) ▷ Over.mk ((σ ≫ fX) ≫ sB)) ≫ b.smul = _
    rw [torSplit_succ, comp_whiskerRight]
    exact (congrArg (((e ▷ GmC k) ▷ Over.mk ((σ ≫ fX) ≫ sB)) ≫ ·) hdec).trans
      (Category.assoc _ _ _).symm

/-- **Concatenation with an equivariant value.** Let `F` be an order reduction functor on `𝒞_n`
(`maxOrder = false`) or `𝒞_n^max` (`maxOrder = true`), `σ₀` a cobordant sequence of length `r` on
`W₀` ending at `(W, T_r)`, and `𝔞 = (ℐ', b)` a marked ideal on `W` with `b ≥ 1` and `ℐ'`
`T_r`-stable. If the equivariant value `τ = F^{T_r}(W, ℐ', b)` is a sequence, of length `m` and
ending at `X`, then there is a cobordant sequence `S` of length `r + m` on `W₀` ending at `X` which
is `σ₀` followed by `τ`: its first `r` steps are `σ₀`, and its `(r + j)`-th step is the `j`-th step
`X_{j+1} ⟶ X_j` of `τ` with centre `(J_d(K, d), d)` in place of the centre `(K, d)` of `τ`.
Moreover every ideal of sections `J_e(K, d)` of every step of `τ` is stable under the torus
`T_{r+j} = T_r × T^τ_j` acting on `X_j` in this sequence. -/
@[mmp "lem_tzn1_al_equivariant_concatenation"]
public theorem CobordantSequence.exists_append_of_equivariantValue_eq_some {k : Type u} [Field k]
    [CharZero k] {n : ℤ} {maxOrder : Bool}
    {F : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hF : IsLogOrderReductionFunctor k n maxOrder F)
    {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f₀ : W₀ ⟶ B}
    {D₀ : W₀.IdealSheafData}
    {r : ℕ} {W : Scheme.{u}} {fW : W ⟶ B} {DW : W.IdealSheafData}
    {actW : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
      (Over.mk (fW ≫ sB))}
    {sW : Fin r → Γ(W, ⊤)} (σ₀ : CobordantSequence sB DB f₀ D₀ r W fW DW actW sW)
    (𝔞 : MarkedIdeal W) (h𝔞 : 1 ≤ 𝔞.m)
    (h𝔞T : 𝔞.I.comap actW.smul.left = 𝔞.I.comap (snd _ (Over.mk (fW ≫ sB))).left)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))}
    {sτ : Fin m → Γ(X, ⊤)} (τ : CobordantSequence sB DB fW DW m X fX DX actτ sτ)
    (l : Fin m → Label) (hl : τ.IsLabelling l)
    (hτ : @equivariantValue k _ n maxOrder F B W sB DB fW DW _ _ actW 𝔞 =
      some ⟨m, X, fX, DX, actτ, sτ, ⟨(τ, l), hl⟩⟩) :
    ∃ (actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (r + m)).X
        (Over.mk (fX ≫ sB)))
      (t : Fin (r + m) → Γ(X, ⊤)) (S : CobordantSequence sB DB f₀ D₀ (r + m) X fX DX actX t),
      CobordantSequence.rec
        (motive := fun j Xj fXj DXj _ _ _ ↦
          ∀ (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (r + j)).X
              (Over.mk (fXj ≫ sB)))
            (t' : Fin (r + j) → Γ(Xj, ⊤)),
            CobordantSequence sB DB f₀ D₀ (r + j) Xj fXj DXj act' t' → Prop)
        -- the empty prefix of `τ`: `S'` is `σ₀`
        (fun _ act' t' S' ↦ act' = actW ∧ t' = sW ∧ HEq S' σ₀)
        -- the prefix of `τ` ending with the step `σ : X' ⟶ Xj` along `(K, d)`
        (fun {j Xj fXj DXj _ _} _ K d _ _ _ {_} σ s _ _ _ _ hX' _ ih act' _ S' ↦
          ∃ (act₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (r + j)).X
              (Over.mk (fXj ≫ sB)))
            (t₀ : Fin (r + j) → Γ(Xj, ⊤))
            (S₀ : CobordantSequence sB DB f₀ D₀ (r + j) Xj fXj DXj act₀ t₀),
            ih act₀ t₀ S₀ ∧
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap act₀.smul.left =
              (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fXj ≫ sB))).left) ∧
            ∃ hK cK cW hσ hsm hs hact,
              HEq S' (CobordantSequence.snoc S₀ (weightedSectionIdeal K d d) d hK cK cW σ s act'
                hσ hsm hs hX' hact))
        τ actX t S := by
  obtain ⟨aT, -, hrec⟩ :=
    CobordantSequence.exists_stage_actions_of_equivariantValue_eq_some hF σ₀ 𝔞 h𝔞 h𝔞T τ l hl hτ
  obtain ⟨act₀, t₀, S₀, hR, -⟩ := concat_ind σ₀ τ aT hrec
  exact ⟨act₀, t₀, S₀, hR⟩

end MMP

end
