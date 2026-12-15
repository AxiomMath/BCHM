module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeComp
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentThree.DerivedChowFourierMukai
public import StacksFrontier.AlgebraicGeometry.Topologies.ExtendingFunctorsSheaf.OpenSubobjects

/-!
# Slice charts of the reduced stage give slice charts of the fibre product

Let `σ` be a cobordant sequence of length `n` on a log smooth `B`-scheme `(W, D_W, f)` with last
stage `(W_n, T_n)`, `g : Y → W` a morphism and `(Y^{(m)}, T^Y_m)` the last stage of a cobordant
sequence on `(Y, g⁻¹(D_W)_red, g ≫ f)`, with a morphism `h : Y^{(m)} → W_n`, as for the last stage
of a reduced pullback `g^*σ`. Let `P = Y ×_W W_n` be the fibre product, with projections `q` and
`p` and the action of `T_n` for which `q` is equivariant and `p` invariant, and let
`T^Y_m × 𝔾ₘ^e ≅ T_n`, `(t, u) ↦ κ(t) δ(u)`, be a splitting of the torus and
`α : Y^{(m)} × 𝔾ₘ^e ≅ P` an isomorphism over `Y` with `q α (z, u) = δ(u) · h(z)`,
`h(t · z) = κ(t) · h(z)` and `α⁻¹(D_P) = pr₁⁻¹(D_{Y^{(m)}})`, as produced by
`CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth`.

For a slice chart `ρ : T^Y_m × S → Y^{(m)}` (`SliceChart`), the morphism `ρ_P : T_n × S → P`,
`ρ_P (κ(t) δ(u), x) = α (ρ (t, x), u)`, is a slice chart of `(P, T_n)` with the same slice,
surjective if `ρ` is; it satisfies `q ρ_P ι = h ρ ι` for the unit sections `ι : x ↦ (1, x)`, hence
`ι^* ρ_P^* q^* L = ι^* ρ^* h^* L` for every ideal `L` on `W_n`, and `pr₁ α⁻¹ ρ_P = ρ ∘ (p × id_S)`
for the projection `p : T_n → T^Y_m` of the splitting.

## Main results

* `SliceChart.exists_chart_of_iso_pullback`: the slice chart `ρ_P` of the fibre product and its
  properties.

## Implementation notes

* The splitting of `T_n` is given, as in
  `CobordantSequence.IsReducedPullback.exists_iso_pullback_of_smooth`, by monoid morphisms
  `κ : T^Y_m ⟶ T_n` and `δ : 𝔾ₘ^e ⟶ T_n` with `Φ = (κ ⊗ δ) ≫ μ` an isomorphism, and `ρ_P` is
  determined by `ρ_P ∘ (Φ × id_S) = α ∘ (ρ ∘ (pr_{T^Y_m} × id_S), pr_{𝔾ₘ^e})`. The projection
  `p : T_n → T^Y_m` is `Φ⁻¹ ≫ pr₁`.
* The conclusion lists the conditions of `SliceChart` for `ρ_P`, with the slice `(S, D_S, f_S)`
  of `ρ`, for the log structure `(q ≫ f_{W_n}, q⁻¹(D_{W_n})_red)` of `P` and the given action of
  `T_n` on `P`; the action is characterized by the equivariance of `q` and the invariance of `p`.
* The equation `q ρ_P ι = h ρ ι` is recorded besides its consequence for ideals, which holds for
  every ideal sheaf on `W_n`, coherent or not.
* Of the reduced pullback, only its last stage, the morphism `h` and the isomorphism `α` with its
  properties enter, so the statement takes these as hypotheses.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  Limits

universe u

namespace MMP

section ChartAux

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- The unit acts trivially, in terms of generalised elements. -/
private theorem one_smul_aux {T X : C} [MonObj T] (a : ModObj T X) {Q : C} (x : Q ⟶ X) :
    lift (toUnit _ ≫ MonObj.one) x ≫ a.smul = x := by
  calc lift (toUnit _ ≫ MonObj.one) x ≫ a.smul
      = lift (toUnit _) x ≫ ((MonObj.one ▷ X) ≫ a.smul) := by
        rw [← Category.assoc, lift_whiskerRight]
    _ = lift (toUnit _) x ≫ (λ_ X).hom := congrArg _ a.one_smul
    _ = x := by simp

/-- Compatibility of the action with the multiplication, in terms of generalised elements. -/
private theorem smul_smul_aux {T X : C} [MonObj T] (a : ModObj T X) {Q : C} (t u : Q ⟶ T)
    (x : Q ⟶ X) :
    lift t (lift u x ≫ a.smul) ≫ a.smul = lift (lift t u ≫ MonObj.mul) x ≫ a.smul := by
  calc lift t (lift u x ≫ a.smul) ≫ a.smul
      = lift (lift t u) x ≫ ((α_ T T X).hom ≫ (T ◁ a.smul) ≫ a.smul) := by simp
    _ = lift (lift t u) x ≫ ((MonObj.mul ▷ X) ≫ a.smul) := congrArg _ a.mul_smul.symm
    _ = _ := by rw [← Category.assoc, lift_whiskerRight]

/-- The map `(t, x) ↦ t · c(x)` is equivariant for translation on the first factor. -/
private theorem assoc_aux {T S X : C} [MonObj T] (a : ModObj T X) (c : S ⟶ X) :
    (α_ T T S).inv ≫ (MonObj.mul ▷ S) ≫ (T ◁ c) ≫ a.smul =
      (T ◁ ((T ◁ c) ≫ a.smul)) ≫ a.smul := by
  rw [← whisker_exchange_assoc]
  erw [a.mul_smul]
  simp

/-- An equivariant chart is determined by its restriction to the unit section:
`ρ (t, x) = t · ρ (1, x)`. -/
private theorem rho_aux {T Z S : C} [MonObj T] (a : ModObj T Z) (ρ : T ⊗ S ⟶ Z)
    (hρ : (α_ T T S).inv ≫ (MonObj.mul ▷ S) ≫ ρ = (T ◁ ρ) ≫ a.smul) {Q : C} (t : Q ⟶ T)
    (x : Q ⟶ S) :
    lift t x ≫ ρ = lift t (lift (toUnit _ ≫ MonObj.one) x ≫ ρ) ≫ a.smul := by
  have := congrArg (fun φ => lift t (lift (toUnit _ ≫ MonObj.one) x) ≫ φ) hρ
  simp at this
  simpa using this

/-- Commutativity of a commutative monoid object, in terms of generalised elements. -/
private theorem mul_comm_aux {T : C} [MonObj T] [IsCommMonObj T] {Q : C} (a b : Q ⟶ T) :
    lift a b ≫ MonObj.mul = lift b a ≫ MonObj.mul := by
  conv_lhs => rw [← IsCommMonObj.mul_comm T, ← Category.assoc]
  congr 1
  ext <;> simp

/-- The composite `q ∘ α ∘ (ρ × id)` is `(Φ (t, u), x) ↦ Φ (t, u) · c(x)` for
`c = h ∘ ρ ∘ ι`. -/
private theorem core_aux {Tn Tm E Zv Xv Sv Pv : C} [MonObj Tn] [IsCommMonObj Tn] [MonObj Tm]
    [MonObj E] (aX : ModObj Tn Xv) (aZ : ModObj Tm Zv) (κ : Tm ⟶ Tn) (δ : E ⟶ Tn)
    (hO : Zv ⟶ Xv) (hκ : aZ.smul ≫ hO = (κ ⊗ₘ hO) ≫ aX.smul) (ρ : Tm ⊗ Sv ⟶ Zv)
    (hρ : (α_ Tm Tm Sv).inv ≫ (MonObj.mul ▷ Sv) ≫ ρ = (Tm ◁ ρ) ≫ aZ.smul)
    (αO : Zv ⊗ E ⟶ Pv) (qO : Pv ⟶ Xv)
    (hαq : αO ≫ qO = lift (snd _ _ ≫ δ) (fst _ _ ≫ hO) ≫ aX.smul) :
    lift ((fst _ _ ▷ Sv) ≫ ρ) (fst _ _ ≫ snd _ _) ≫ αO ≫ qO =
      (((κ ⊗ₘ δ) ≫ MonObj.mul) ▷ Sv) ≫
        (Tn ◁ (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ≫ ρ ≫ hO)) ≫ aX.smul := by
  have h1 : (fst Tm E ▷ Sv) ≫ ρ ≫ hO = lift (fst _ _ ≫ fst _ _ ≫ κ)
      (lift (toUnit _ ≫ MonObj.one) (snd _ _) ≫ ρ ≫ hO) ≫ aX.smul := by
    have : (fst Tm E ▷ Sv) = lift (fst _ _ ≫ fst _ _) (snd _ _) := by ext <;> simp
    rw [this, ← Category.assoc, rho_aux aZ ρ hρ, Category.assoc, hκ]
    simp
  have h2 : lift (fst (Tm ⊗ E) Sv ≫ fst Tm E ≫ κ) (fst (Tm ⊗ E) Sv ≫ snd Tm E ≫ δ) =
      fst (Tm ⊗ E) Sv ≫ (κ ⊗ₘ δ) := by ext <;> simp
  have h3 : lift (toUnit ((Tm ⊗ E) ⊗ Sv) ≫ (MonObj.one : 𝟙_ C ⟶ Tm)) (snd (Tm ⊗ E) Sv) =
      snd (Tm ⊗ E) Sv ≫ lift (toUnit Sv ≫ (MonObj.one : 𝟙_ C ⟶ Tm)) (𝟙 Sv) := by
    ext <;> simp
  rw [hαq]
  simp only [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]
  rw [h1, smul_smul_aux, mul_comm_aux, h2, ← Category.assoc (_ ▷ Sv)]
  congr 1
  ext
  · simp
  · simp
    rw [← Category.assoc (snd _ _), ← h3]

/-- The map `(t, u, x) ↦ (ρ (t, x), u)` is the base change of `ρ` along `pr`, up to the
isomorphism `(T × E) × S ≅ (T × S) × E`. -/
private theorem lift_eq_aux {T E S Z : C} (ρ : T ⊗ S ⟶ Z) :
    lift ((fst T E ▷ S) ≫ ρ) (fst _ _ ≫ snd _ _) =
      ((α_ T E S).hom ≫ (T ◁ (β_ E S).hom) ≫ (α_ T S E).inv) ≫ (ρ ▷ E) := by
  have : ((α_ T E S).hom ≫ (T ◁ (β_ E S).hom) ≫ (α_ T S E).inv) ≫ fst _ _ = fst T E ▷ S := by
    ext <;> simp
  ext
  · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, this]; simp
  · simp

end ChartAux

section SchemeAux

/-- The square exhibiting `(j ▷ G).left` as the base change of `j.left`. -/
private lemma isPullback_whiskerRight_left {S : Scheme.{u}} {Q X : Over S} (j : Q ⟶ X)
    (G : Over S) : IsPullback (j ▷ G).left (fst Q G).left (fst X G).left j.left := by
  refine IsPullback.of_right (h₁₂ := (snd X G).left) (v₁₃ := G.hom) (h₂₂ := X.hom) ?_ ?_
    (IsPullback.of_hasPullback X.hom G.hom).flip
  · have h1 : (j ▷ G).left ≫ (snd X G).left = (snd Q G).left :=
      congrArg Over.Hom.left (whiskerRight_snd j G)
    rw [h1, Over.w j]
    exact (IsPullback.of_hasPullback Q.hom G.hom).flip
  · exact congrArg Over.Hom.left (whiskerRight_fst j G)

/-- The tori `T_n = 𝔾ₘⁿ` are commutative. -/
private theorem isCommMonObj_torus {k : Type u} [Field k] (n : ℕ) :
    IsCommMonObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X := by
  induction n with
  | zero => exact (inferInstance : IsCommMonObj (𝟙_ (Over (Spec (.of k)))))
  | succ n ih =>
    show IsCommMonObj ((Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X ⊗
        ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
    infer_instance

/-- The structure morphism of the last scheme of a cobordant sequence is the structure morphism
of `W` composed with the composite of the blow-ups. -/
private theorem fX_eq_aux {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    fX = (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) ≫ f := by
  induction S with
  | nil _ => exact (Category.id_comp _).symm
  | @snoc n X fX DX act s₀ S K d hK cK cw X' σ s act' hc sc ss hX hA ih =>
    exact (congrArg (fun g => σ ≫ g) ih).trans (Category.assoc _ _ _).symm

/-- The composite of the blow-ups of a cobordant sequence is invariant under the action of the
torus on its last scheme. -/
private theorem smul_comp_rec_aux {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    act.smul.left ≫ (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) =
      (snd _ (Over.mk (fX ≫ sB))).left ≫
        (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) := by
  induction S with
  | nil _ => rfl
  | @snoc n X fX DX act s₀ S K d hK cK cw X' σ s act' hc sc ss hX hA ih =>
    show act'.smul.left ≫ σ ≫ _ = _ ≫ σ ≫ _
    rw [← Category.assoc act'.smul.left, sc, Over.comp_left,
      Category.assoc (Over.Hom.left _), ih, ← Category.assoc (Over.Hom.left _), ← Over.comp_left,
      tensorHom_snd]
    rfl

/-- The slice chart of the fibre product, for arbitrary monoid objects `T_n` (commutative), `T_m`
and `E`, a projection `π_X` invariant under `T_n` and a projection `π_Z` invariant under `T_m`. -/
private theorem exists_chart_aux {k : Type u} [Field k] {B W Y X Z P : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {g : Y ⟶ W}
    {fX : X ⟶ B} {DX : X.IdealSheafData} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {Tn Tm E : Over (Spec (.of k))} [MonObj Tn] [MonObj Tm] [MonObj E] (hTn : IsCommMonObj Tn)
    (act : ModObj Tn (Over.mk (fX ≫ sB))) (actZ : ModObj Tm (Over.mk (fZ ≫ sB)))
    (πX : X ⟶ W) (πZ : Z ⟶ Y)
    (hfX : act.smul.left ≫ fX = (snd Tn (Over.mk (fX ≫ sB))).left ≫ fX)
    (hπZ : actZ.smul.left ≫ πZ = (snd Tm (Over.mk (fZ ≫ sB))).left ≫ πZ)
    {h : Z ⟶ X} (hfZ : h ≫ fX = fZ) {q : P ⟶ X} {p : P ⟶ Y} (hP : IsPullback q p πX g)
    (actP : ModObj Tn (Over.mk ((q ≫ fX) ≫ sB)))
    (hactq : actP.smul.left ≫ q = (_ ◁ Over.homMk q ≫ act.smul).left)
    (hactp : actP.smul.left ≫ p = (snd _ (Over.mk ((q ≫ fX) ≫ sB))).left ≫ p)
    (κ : Tm ⟶ Tn) (δ : E ⟶ Tn) [IsIso ((κ ⊗ₘ δ) ≫ MonObj.mul)]
    (hκ : actZ.smul ≫ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ]) =
      (κ ⊗ₘ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫ act.smul)
    (α : (Over.mk (fZ ≫ sB) ⊗ E).left ≅ P)
    (hαp : α.hom ≫ p = (fst (Over.mk (fZ ≫ sB)) E).left ≫ πZ)
    (hαq : α.hom ≫ q = (lift (snd _ _ ≫ δ)
      (fst _ _ ≫ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫ act.smul).left)
    (hαD : (DX.comap q).radical.comap α.hom = DZ.comap (fst (Over.mk (fZ ≫ sB)) E).left)
    (ρ : @SliceChart k _ B Z Tm _ sB DB fZ actZ DZ) :
    ∃ ρP : Tn ⊗ Over.mk (ρ.fS ≫ sB) ⟶ Over.mk ((q ≫ fX) ≫ sB),
      (((κ ⊗ₘ δ) ≫ MonObj.mul) ▷ Over.mk (ρ.fS ≫ sB)).left ≫ ρP.left =
        (lift ((fst _ _ ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ) (fst _ _ ≫ snd _ _)).left ≫ α.hom ∧
      Etale ρP.left ∧
      (α_ _ _ (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρP =
        (_ ◁ ρP) ≫ actP.smul ∧
      ρP.left ≫ q ≫ fX = (snd _ (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS ∧
      (DX.comap q).radical.comap ρP.left = ρ.DS.comap (snd _ (Over.mk (ρ.fS ≫ sB))).left ∧
      (Surjective ρ.ρ.left → Surjective ρP.left) ∧
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (ρ.fS ≫ sB) ⟶ Tn ⊗ Over.mk (ρ.fS ≫ sB)).left ≫ ρP.left ≫ q =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)).left ≫ ρ.ρ.left ≫ h ∧
      (∀ L : X.IdealSheafData,
        ((L.comap q).comap ρP.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
              Over.mk (ρ.fS ≫ sB) ⟶ Tn ⊗ Over.mk (ρ.fS ≫ sB)).left =
          ((L.comap h).comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
              Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)).left) ∧
      ρP.left ≫ α.inv ≫ (fst (Over.mk (fZ ≫ sB)) E).left =
        (((inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ≫ fst _ _) ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ).left := by
  -- the morphisms `h`, `q` and `α` as morphisms of `k`-schemes
  let hO : Over.mk (fZ ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk h (by simp [← hfZ])
  let qO : Over.mk ((q ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk q (by simp)
  have hαw : α.hom ≫ (Over.mk ((q ≫ fX) ≫ sB)).hom = (Over.mk (fZ ≫ sB) ⊗ E).hom := by
    change α.hom ≫ (q ≫ fX) ≫ sB = _
    rw [Category.assoc q, ← Category.assoc α.hom, hαq]
    exact Over.w _
  let αO : Over.mk (fZ ≫ sB) ⊗ E ⟶ Over.mk ((q ≫ fX) ≫ sB) := Over.homMk α.hom hαw
  have hαqO : αO ≫ qO = lift (snd _ _ ≫ δ) (fst _ _ ≫ hO) ≫ act.smul :=
    Over.OverMorphism.ext hαq
  have hactqO : actP.smul ≫ qO = (_ ◁ qO) ≫ act.smul := Over.OverMorphism.ext hactq
  obtain ⟨Lm, hLm⟩ : ∃ Lm, Lm = lift ((fst Tm E ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ)
      (fst (Tm ⊗ E) (Over.mk (ρ.fS ≫ sB)) ≫ snd Tm E) := ⟨_, rfl⟩
  have hcore : Lm ≫ αO ≫ qO = (((κ ⊗ₘ δ) ≫ MonObj.mul) ▷ Over.mk (ρ.fS ≫ sB)) ≫
      (Tn ◁ (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ≫ ρ.ρ ≫ hO)) ≫ act.smul := by
    rw [hLm]
    haveI := hTn
    exact core_aux act actZ κ δ hO hκ ρ.ρ ρ.smul_comp αO qO hαqO
  obtain ⟨ρP, hρP⟩ : ∃ ρP, ρP =
      (inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ▷ Over.mk (ρ.fS ≫ sB)) ≫ Lm ≫ αO := ⟨_, rfl⟩
  -- `q ∘ ρ_P (t, x) = t · c(x)` for `c = h ∘ ρ ∘ ι`
  have hkey : ρP ≫ qO =
      (Tn ◁ (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ≫ ρ.ρ ≫ hO)) ≫ act.smul := by
    rw [hρP, Category.assoc, Category.assoc Lm, hcore, ← Category.assoc, ← comp_whiskerRight,
      IsIso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have hρPl : ρP.left = (inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ▷ Over.mk (ρ.fS ≫ sB)).left ≫
      Lm.left ≫ α.hom := by
    rw [hρP]; simp only [Over.comp_left, Over.homMk_left, αO]
  -- the first coordinate of `α⁻¹ ∘ ρ_P`
  have hfst' : (inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ▷ Over.mk (ρ.fS ≫ sB)) ≫ Lm ≫ fst _ E =
      ((inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ≫ fst Tm E) ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ := by
    rw [hLm, lift_fst, ← Category.assoc, ← comp_whiskerRight]
  have hfst : ρP.left ≫ α.inv ≫ (fst (Over.mk (fZ ≫ sB)) E).left =
      (((inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ≫ fst _ _) ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ).left := by
    rw [← hfst', hρPl]
    simp only [Over.comp_left, Category.assoc, Iso.hom_inv_id_assoc]
  -- `π_Z ∘ ρ (t, x) = π_Z ∘ ρ (1, x)`
  have hρπ : ρ.ρ.left ≫ πZ = (snd Tm (Over.mk (ρ.fS ≫ sB))).left ≫
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
        Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)).left ≫ ρ.ρ.left ≫ πZ := by
    have h1 := rho_aux actZ ρ.ρ ρ.smul_comp (fst _ _) (snd _ _)
    rw [lift_fst_snd, Category.id_comp] at h1
    have h2 : lift (toUnit _ ≫ MonObj.one) (snd Tm (Over.mk (ρ.fS ≫ sB))) =
        snd _ _ ≫ (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)) := by ext <;> simp
    rw [h2] at h1
    have h3 := congrArg (fun φ => φ.left ≫ πZ) (lift_snd (fst Tm (Over.mk (ρ.fS ≫ sB)))
      (snd _ _ ≫ (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ))
    simp only [Over.comp_left, Category.assoc] at h3
    conv_lhs => rw [h1]
    simp only [Over.comp_left, Category.assoc, hπZ]
    exact h3
  -- `p ∘ ρ_P (t, x) = π_Z ∘ ρ (1, x)`
  have hpP : ρP.left ≫ p = (snd Tn (Over.mk (ρ.fS ≫ sB))).left ≫
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
        Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)).left ≫ ρ.ρ.left ≫ πZ := by
    have h1 : ρP.left ≫ p = (ρP.left ≫ α.inv ≫ (fst (Over.mk (fZ ≫ sB)) E).left) ≫ πZ := by
      simp only [Category.assoc]
      rw [← hαp, Iso.inv_hom_id_assoc]
    have h2 := congrArg (fun φ => φ.left ≫
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
        Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)).left ≫ ρ.ρ.left ≫ πZ)
      (whiskerRight_snd (inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ≫ fst Tm E) (Over.mk (ρ.fS ≫ sB)))
    simp only [Over.comp_left, Category.assoc] at h2
    rw [h1, hfst]
    simp only [Over.comp_left, Category.assoc]
    conv_lhs => rw [hρπ]
    exact h2
  -- equivariance, checked after `q` and after `p`
  have hequiv : (α_ Tn Tn (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)) ≫
      ρP = (Tn ◁ ρP) ≫ actP.smul := by
    apply Over.OverMorphism.ext
    apply hP.hom_ext
    · have hq : ((α_ Tn Tn (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)) ≫
          ρP) ≫ qO = ((Tn ◁ ρP) ≫ actP.smul) ≫ qO := by
        simp only [Category.assoc]
        rw [hkey, hactqO, ← whiskerLeft_comp_assoc, hkey, assoc_aux]
      exact congrArg Over.Hom.left hq
    · have e1 : (α_ Tn Tn (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)) ≫
          snd Tn (Over.mk (ρ.fS ≫ sB)) = snd _ _ ≫ snd _ _ := by simp
      have e1' := congrArg (fun φ => φ.left ≫ (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
        Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)).left ≫ ρ.ρ.left ≫ πZ) e1
      have e2' := congrArg (fun φ => φ.left ≫ p) (whiskerLeft_snd Tn ρP)
      simp only [Over.comp_left, Category.assoc] at e1' e2' ⊢
      rw [hpP, hactp, e2', hpP]
      exact e1'
  -- the unit section: `q ∘ ρ_P ∘ ι = h ∘ ρ ∘ ι`
  have h7 : (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
      Over.mk (ρ.fS ≫ sB) ⟶ Tn ⊗ Over.mk (ρ.fS ≫ sB)) ≫ ρP ≫ qO =
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
        Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ ≫ hO := by
    rw [hkey, ← Category.assoc]
    rw [show (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
        Over.mk (ρ.fS ≫ sB) ⟶ Tn ⊗ Over.mk (ρ.fS ≫ sB)) ≫
          (Tn ◁ ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
            Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ ≫ hO)) =
        lift (toUnit _ ≫ MonObj.one) ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ ≫ hO) by ext <;> simp]
    exact one_smul_aux act _
  have h7l : (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (ρ.fS ≫ sB) ⟶ Tn ⊗ Over.mk (ρ.fS ≫ sB)).left ≫ ρP.left ≫ q =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
          Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)).left ≫ ρ.ρ.left ≫ h :=
    congrArg Over.Hom.left h7
  -- the chart lies over `B`
  have h4 : ρP.left ≫ q ≫ fX = (snd _ (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS := by
    have e := congrArg (fun φ => φ.left ≫ fX) hkey
    have e3 := congrArg (fun φ => φ.left ≫ fX) (whiskerLeft_snd Tn
      ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) :
        Over.mk (ρ.fS ≫ sB) ⟶ Tm ⊗ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ ≫ hO))
    have e4 := congrArg (fun φ => φ.left ≫ ρ.fS)
      (lift_snd (toUnit (Over.mk (ρ.fS ≫ sB)) ≫ (MonObj.one : _ ⟶ Tm)) (𝟙 (Over.mk (ρ.fS ≫ sB))))
    simp only [Over.comp_left, Category.assoc, Over.homMk_left, Over.id_left, Category.id_comp,
      qO, hO] at e e3 e4
    rw [e, hfX, e3, hfZ, ρ.comp_eq, e4]
  -- the boundary
  have h5 : (DX.comap q).radical.comap ρP.left =
      ρ.DS.comap (snd _ (Over.mk (ρ.fS ≫ sB))).left := by
    have e5 := congrArg Over.Hom.left hfst'
    have e6 := congrArg Over.Hom.left (whiskerRight_snd
      (inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ≫ fst Tm E) (Over.mk (ρ.fS ≫ sB)))
    simp only [Over.comp_left] at e5 e6
    rw [hρPl, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hαD,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc, e5,
      Scheme.IdealSheafData.comap_comp, ρ.comap_eq, ← Scheme.IdealSheafData.comap_comp, e6]
  -- `ρ_P` is, up to isomorphisms, the base change `ρ × id`
  have hLe : Lm.left = ((α_ Tm E (Over.mk (ρ.fS ≫ sB))).hom ≫
      (Tm ◁ (β_ E (Over.mk (ρ.fS ≫ sB))).hom) ≫ (α_ Tm (Over.mk (ρ.fS ≫ sB)) E).inv).left ≫
        (ρ.ρ ▷ E).left := by
    rw [hLm, lift_eq_aux]; rfl
  have hρPl' : ρP.left = (inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ▷ Over.mk (ρ.fS ≫ sB)).left ≫
      (((α_ Tm E (Over.mk (ρ.fS ≫ sB))).hom ≫
      (Tm ◁ (β_ E (Over.mk (ρ.fS ≫ sB))).hom) ≫ (α_ Tm (Over.mk (ρ.fS ≫ sB)) E).inv).left ≫
        (ρ.ρ ▷ E).left) ≫ α.hom := by
    rw [hρPl, hLe]
  haveI : IsIso (inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ▷ Over.mk (ρ.fS ≫ sB)) := inferInstance
  haveI : IsIso ((α_ Tm E (Over.mk (ρ.fS ≫ sB))).hom ≫
      (Tm ◁ (β_ E (Over.mk (ρ.fS ≫ sB))).hom) ≫ (α_ Tm (Over.mk (ρ.fS ≫ sB)) E).inv) :=
    inferInstance
  haveI hEt : Etale (ρ.ρ ▷ E).left := MorphismProperty.of_isPullback (P := @Etale)
    (isPullback_whiskerRight_left ρ.ρ E).flip ρ.etale
  refine ⟨ρP, ?_, ?_, hequiv, h4, h5, ?_, h7l, ?_, hfst⟩
  · rw [hρP, ← hLm, ← Over.comp_left, ← Category.assoc, ← comp_whiskerRight, IsIso.hom_inv_id,
      id_whiskerRight, Category.id_comp]
    rfl
  · rw [hρPl']; infer_instance
  · intro hs
    haveI : Surjective (ρ.ρ ▷ E).left := MorphismProperty.of_isPullback (P := @Surjective)
      (isPullback_whiskerRight_left ρ.ρ E).flip hs
    rw [hρPl']; infer_instance
  · intro L
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
    simp only [Category.assoc]
    rw [h7l]

end SchemeAux

/-- **Slice charts of the reduced stage give slice charts of the fibre product.** Let `S` be a
cobordant sequence on `(W, D_W, f)` with last stage `X` (torus `T_n`, action `act`), `S'` a
cobordant sequence on `(Y, g⁻¹(D_W)_red, g ≫ f)` with last stage `Z` (torus `T_m`, action `actZ`)
and `h : Z ⟶ X` over `B`, `P = Y ×_W X` with projections `q`, `p` and the action `actP` of `T_n`
for which `q` is equivariant and `p` invariant. Let `κ : T_m ⟶ T_n`, `δ : 𝔾ₘ^e ⟶ T_n` be monoid
morphisms with `Φ = (κ ⊗ δ) ≫ μ` an isomorphism, `h` `κ`-equivariant, and `α : Z × 𝔾ₘ^e ≅ P` an
isomorphism over `Y` with `q α (z, u) = δ(u) · h(z)` and `α⁻¹(D_P) = pr₁⁻¹(D_Z)`. Then for every
slice chart `ρ : T_m × S → Z` there is a slice chart `ρ_P : T_n × S → P` of `(P, T_n)` with the
same slice and `ρ_P (Φ (t, u), x) = α (ρ (t, x), u)`; it is surjective if `ρ` is, satisfies
`q ρ_P ι = h ρ ι` and `ι^* ρ_P^* q^* L = ι^* ρ^* h^* L` for the unit sections `ι` and every ideal
`L` on `X`, and `pr₁ α⁻¹ ρ_P = ρ ∘ ((Φ⁻¹ ≫ pr₁) × id_S)`. -/
@[mmp "lem_tzn1_al_reduced_pullback_equivariant_slice_chart"]
public theorem SliceChart.exists_chart_of_iso_pullback
    {k : Type u} [Field k] {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W}
    -- the cobordant sequence `S` on `W`, with last stage `X`
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    -- the cobordant sequence `S'` on `Y`, with last stage `Z`, and `h : Z ⟶ X`
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    (S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t)
    {h : Z ⟶ X} (hfZ : h ≫ fX = fZ)
    -- the fibre product `P = Y ×_W X` with its action of `T_n`
    {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
    (hP : IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g)
    (actP : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk ((q ≫ fX) ≫ sB)))
    (hactq : actP.smul.left ≫ q = (_ ◁ Over.homMk q ≫ act.smul).left)
    (hactp : actP.smul.left ≫ p = (snd _ (Over.mk ((q ≫ fX) ≫ sB))).left ≫ p)
    -- the splitting `T_m × 𝔾ₘ^e ≅ T_n` and the isomorphism `α : Z × 𝔾ₘ^e ≅ P`
    {e : ℕ}
    (κ : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X ⟶
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X)
    (δ : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X ⟶
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X)
    [IsMonHom κ] [IsMonHom δ] [IsIso ((κ ⊗ₘ δ) ≫ MonObj.mul)]
    (hκ : actZ.smul ≫ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ]) =
      (κ ⊗ₘ Over.homMk (V := Over.mk (fX ≫ sB)) h (by simp [← hfZ])) ≫ act.smul)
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
    -- a slice chart `ρ : T_m × S → Z`
    (ρ : @SliceChart k _ B Z (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X _ sB DB fZ
      actZ DZ) :
    ∃ ρP : (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X ⊗
          Over.mk (ρ.fS ≫ sB) ⟶ Over.mk ((q ≫ fX) ≫ sB),
      -- `ρ_P (Φ (t, u), x) = α (ρ (t, x), u)`
      (((κ ⊗ₘ δ) ≫ MonObj.mul) ▷ Over.mk (ρ.fS ≫ sB)).left ≫ ρP.left =
        (lift ((fst _ _ ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ) (fst _ _ ≫ snd _ _)).left ≫ α.hom ∧
      -- `ρ_P` is a slice chart of `(P, T_n)` with the slice of `ρ`
      Etale ρP.left ∧
      (α_ _ _ (Over.mk (ρ.fS ≫ sB))).inv ≫ (MonObj.mul ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρP =
        (_ ◁ ρP) ≫ actP.smul ∧
      ρP.left ≫ q ≫ fX = (snd _ (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS ∧
      (DX.comap q).radical.comap ρP.left = ρ.DS.comap (snd _ (Over.mk (ρ.fS ≫ sB))).left ∧
      -- surjective if `ρ` is
      (Surjective ρ.ρ.left → Surjective ρP.left) ∧
      -- the restricted ideals: `q ρ_P ι = h ρ ι`, so `ι^* ρ_P^* q^* L = ι^* ρ^* h^* L`
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X ⊗
            Over.mk (ρ.fS ≫ sB)).left ≫ ρP.left ≫ q =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X ⊗
            Over.mk (ρ.fS ≫ sB)).left ≫ ρ.ρ.left ≫ h ∧
      (∀ L : X.IdealSheafData,
        ((L.comap q).comap ρP.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶
              (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X ⊗
                Over.mk (ρ.fS ≫ sB)).left =
          ((L.comap h).comap ρ.ρ.left).comap
            (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶
              (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X ⊗
                Over.mk (ρ.fS ≫ sB)).left) ∧
      -- `pr₁ α⁻¹ ρ_P = ρ ∘ (p × id_S)` for the projection `p = Φ⁻¹ ≫ pr₁ : T_n ⟶ T_m`
      ρP.left ≫ α.inv ≫ (fst (Over.mk (fZ ≫ sB))
        (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left =
        (((inv ((κ ⊗ₘ δ) ≫ MonObj.mul) ≫ fst _ _) ▷ Over.mk (ρ.fS ≫ sB)) ≫ ρ.ρ).left := by
  have hfX : act.smul.left ≫ fX = (snd _ (Over.mk (fX ≫ sB))).left ≫ fX :=
    (congrArg (act.smul.left ≫ ·) (fX_eq_aux S)).trans <|
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (smul_comp_rec_aux S)).trans
        (Category.assoc _ _ _))).trans (congrArg (_ ≫ ·) (fX_eq_aux S).symm)
  exact exists_chart_aux (isCommMonObj_torus n) act actZ _ _ hfX (smul_comp_rec_aux S') hfZ hP
    actP hactq hactp κ δ hκ α hαp hαq hαD ρ

end MMP

end
