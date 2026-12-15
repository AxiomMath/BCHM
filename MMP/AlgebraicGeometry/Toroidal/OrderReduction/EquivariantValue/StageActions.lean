module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.Labelling
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Functor.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ConcatenationLiftStep
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ConcatenationStableStep
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealBaseChange
import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists

/-!
# The actions on the stages of an equivariant value

Let `𝓕` be an order reduction functor on `𝒞 ∈ {𝒞_n, 𝒞_n^max}` (`MMP.IsLogOrderReductionFunctor`),
let `σ₀` be a cobordant sequence (`MMP.CobordantSequence`) of length `r` on a log smooth `B`-scheme
`W₀`, ending at the stage `(W_r, T_r)`, and let `(ℐ', b)` be a marked ideal on `W_r` with `b ≥ 1`
and `ℐ'` `T_r`-stable. Suppose that the equivariant value `τ = 𝓕^{T_r}(W_r, ℐ', b)`
(`MMP.equivariantValue`) is a sequence, with stages `τ_0 = W_r, τ_1, …, τ_m`, centres `(K_j, d_j)`
and actions of the tori `T^τ_j`. Write `T = T_r`. Then there are actions of `T` on the stages `τ_j`
such that

* the action of `T` on `τ_0` is the action of `T` on `W_r` of `σ₀`;
* the action of `T` on `τ_j` commutes with the action of `T^τ_j`;
* for `j < m`, every ideal of sections `J_e(K_j, d_j)` (`MMP.weightedSectionIdeal`) is `T`-stable,
  and the action of `T` on `τ_{j+1}` is the restriction to `T` of the lifted action of
  `(T × T^τ_j) × 𝔾ₘ` along `J_{d_j}(K_j, d_j)^{1/d_j}`, whose restriction to
  `T^τ_{j+1} = T^τ_j × 𝔾ₘ` is the action of `T^τ_{j+1}` on `τ_{j+1}`.

## Main results

* `MMP.CobordantSequence.exists_stage_actions_of_equivariantValue_eq_some`: the actions of `T` on
  the stages of the equivariant value `τ`.

## Implementation notes

* Write `K = K_j` and `d = d_j`. The lifted action `β` of `(T × T^τ_j) × 𝔾ₘ` along
  `J_d(K, d)^{1/d}` is recorded, as in `MMP.CobordantSequence.snoc`, by its two defining
  properties: the step `σ : τ_{j+1} ⟶ τ_j` is equivariant for the projection
  `(T × T^τ_j) × 𝔾ₘ → T × T^τ_j`, with `T × T^τ_j` acting on `τ_j` by `(t, t') · x = t · (t' · x)`,
  and `β^*(s) = λ⁻¹ · pr^*(s)`, where `s` is the exceptional coordinate on `τ_{j+1}`, `λ` is the
  coordinate of `𝔾ₘ` and `pr` is the projection onto `τ_{j+1}`. The two properties do not
  involve the centre: `J_d(K, d)^{1/d}` and `K^{1/d}` have the same ideals of sections and hence
  the same cobordant blow-up `τ_{j+1}`.
* That two actions of `T` and `T'` on `X` commute, `t · (t' · x) = t' · (t · x)`, is the equality
  of the morphisms `T × (T' × X) ⟶ X` given by `(t, t', x) ↦ t · (t' · x)` and
  `(t, t', x) ↦ t' · (t · x)`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846][Wlodarczyk2023]
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- `A ≤ J_e(L, d)` as soon as `g^d ∈ L^e` for `g ∈ A`. -/
private lemma le_weightedSectionIdeal_of_pow_mem {X : Scheme.{u}} (A L : X.IdealSheafData) {d e : ℕ}
    (h : ∀ (U : X.affineOpens) (g : Γ(X, U)), g ∈ A.ideal U → g ^ d ∈ (L ^ e).ideal U) :
    A ≤ weightedSectionIdeal L d (e : ℤ) := by
  unfold weightedSectionIdeal
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U g hg
  refine Ideal.subset_span ⟨Polynomial.X - Polynomial.C (g ^ d), Polynomial.monic_X_sub_C _,
    by simp, ?_⟩
  intro i
  simp only [Int.toNat_natCast]
  rcases subsingleton_or_nontrivial Γ(X, U.1) with hs | hnt
  · rw [Subsingleton.elim (Polynomial.coeff _ i) 0]; exact Ideal.zero_mem _
  by_cases h' : 1 < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
    · exact Ideal.zero_mem _
    · rw [Polynomial.natDegree_X_sub_C]; exact h'
  · have h'' : i = 0 ∨ i = 1 := by omega
    rcases h'' with rfl | rfl
    · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
        zero_sub, Polynomial.natDegree_X_sub_C, tsub_zero, pow_one]
      exact (Ideal.neg_mem_iff _).2 (h U g hg)
    · rw [Polynomial.natDegree_X_sub_C, Nat.sub_self, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top

/-- `J_e(K^c, c d) = J_e(K, d)`. -/
private theorem weightedSectionIdeal_pow_mul {X : Scheme.{u}} (K : X.IdealSheafData) {c d : ℕ}
    (hc : 0 < c) (hd : 0 < d) (e : ℤ) :
    weightedSectionIdeal (K ^ c) (c * d) e = weightedSectionIdeal K d e := by
  refine le_antisymm ?_ ?_
  · refine weightedSectionIdeal_le_of_le_weightedSectionIdeal' (Nat.mul_pos hc hd) hd ?_ e
    refine le_weightedSectionIdeal_of_pow_mem (K ^ c) K (d := d) (e := c * d) ?_
    intro U g hg
    have : g ^ d ∈ ((K ^ c).ideal U) ^ d := Ideal.pow_mem_pow hg d
    simpa [Scheme.IdealSheafData.ideal_pow, pow_mul] using this
  · refine weightedSectionIdeal_le_of_le_weightedSectionIdeal' hd (Nat.mul_pos hc hd) ?_ e
    refine le_weightedSectionIdeal_of_pow_mem K (K ^ c) (d := c * d) (e := d) ?_
    intro U g hg
    have : g ^ (c * d) ∈ (K.ideal U) ^ (c * d) := Ideal.pow_mem_pow hg _
    simpa [Scheme.IdealSheafData.ideal_pow, pow_mul] using this

private noncomputable abbrev saGm (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- A cobordant blow-up depends only on the ideals of sections of its centre. -/
private theorem isCobordantBlowup_of_sections_eq {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (.of k)) {K K' : W.IdealSheafData} {d d' : ℕ} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    [ModObj (saGm k) (Over.mk (σ ≫ p))]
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

private theorem isPullback_whiskerLeft_left' {Y : Scheme.{u}} (V W W' : Over Y) (f : W ⟶ W') :
    IsPullback (snd V W).left (V ◁ f).left f.left (snd V W').left := by
  have h1 : IsPullback (Limits.pullback.fst V.hom W.hom) (Limits.pullback.snd V.hom W.hom)
      V.hom W.hom := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (Limits.pullback.fst V.hom W'.hom)
      (Limits.pullback.snd V.hom W'.hom) V.hom W'.hom := IsPullback.of_hasPullback _ _
  have e1 : (V ◁ f).left ≫ Limits.pullback.fst V.hom W'.hom = Limits.pullback.fst V.hom W.hom := by
    have := congrArg (·.left) (whiskerLeft_fst V f)
    simpa using this
  have e2 : (V ◁ f).left ≫ Limits.pullback.snd V.hom W'.hom =
      Limits.pullback.snd V.hom W.hom ≫ f.left := by
    have := congrArg (·.left) (whiskerLeft_snd V f)
    simpa using this
  have h3 : IsPullback ((V ◁ f).left ≫ Limits.pullback.fst V.hom W'.hom)
      (Limits.pullback.snd V.hom W.hom) V.hom (f.left ≫ W'.hom) := by
    rw [e1, Over.w f]; exact h1
  exact (IsPullback.of_right h3 e2 h2).flip

private theorem smooth_snd_left' {Y : Scheme.{u}} (V W : Over Y) [Smooth V.hom] :
    Smooth (snd V W).left := by
  change Smooth (Limits.pullback.snd V.hom W.hom)
  infer_instance

private theorem eqv_of_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G Q Q' Z Y : C} [MonObj G] (f : Q' ⟶ Q) (ι : Z ≅ G ⊗ Q') (r' : G ⊗ Q' ⟶ Y)
    (act : G ⊗ Y ⟶ Y)
    (h : ∀ τZ : G ⊗ Z ⟶ Z,
      τZ ≫ ι.hom ≫ (G ◁ f) = (G ◁ (ι.hom ≫ (G ◁ f))) ≫ ((α_ G G Q).inv ≫ (MonObj.mul ▷ Q)) →
      τZ ≫ ι.hom ≫ snd G Q' = snd G Z ≫ ι.hom ≫ snd G Q' →
      (G ◁ (ι.hom ≫ r')) ≫ act = τZ ≫ ι.hom ≫ r') :
    (α_ G G Q').inv ≫ (MonObj.mul ▷ Q') ≫ r' = (G ◁ r') ≫ act := by
  let τZ : G ⊗ Z ⟶ Z := (G ◁ ι.hom) ≫ ((α_ G G Q').inv ≫ (MonObj.mul ▷ Q')) ≫ ι.inv
  have hnat : (α_ G G Q').inv ≫ (MonObj.mul ▷ Q') ≫ (G ◁ f) =
      (G ◁ (G ◁ f)) ≫ (α_ G G Q).inv ≫ (MonObj.mul ▷ Q) := by
    rw [← whisker_exchange, ← Category.assoc, ← Category.assoc,
      associator_inv_naturality_right]
  have hsnd : (α_ G G Q').inv ≫ (MonObj.mul ▷ Q') ≫ snd G Q' = snd G (G ⊗ Q') ≫ snd G Q' := by
    simp
  have h1 : τZ ≫ ι.hom ≫ (G ◁ f) =
      (G ◁ (ι.hom ≫ (G ◁ f))) ≫ ((α_ G G Q).inv ≫ (MonObj.mul ▷ Q)) := by
    simp only [τZ, Category.assoc, Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [hnat]
  have h2 : τZ ≫ ι.hom ≫ snd G Q' = snd G Z ≫ ι.hom ≫ snd G Q' := by
    simp only [τZ, Category.assoc, Iso.inv_hom_id_assoc]
    rw [hsnd, ← Category.assoc, whiskerLeft_snd, Category.assoc]
  have h3 := h τZ h1 h2
  simp only [τZ, MonoidalCategory.whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc] at h3
  have : IsIso (G ◁ ι.hom) := inferInstance
  exact ((cancel_epi (G ◁ ι.hom)).1 h3).symm

/-- One step of the induction: stability of the ideals of sections, the lifted action, and the
equivariance of the next chart map. -/
private theorem stage_step {k : Type u} [Field k]
    {X X' Q Q' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pQ : Q ⟶ Spec (.of k)}
    {G G' : Over (Spec (.of k))} [GrpObj G] [GrpObj G'] [Smooth G.hom] [Smooth G'.hom]
    (actG : ModObj G (Over.mk pX)) (actG' : ModObj G' (Over.mk pX))
    (hcomm : (G ◁ actG'.smul) ≫ actG.smul =
      lift (snd G (G' ⊗ Over.mk pX) ≫ fst G' (Over.mk pX))
          (lift (fst G (G' ⊗ Over.mk pX)) (snd G (G' ⊗ Over.mk pX) ≫ snd G' (Over.mk pX))) ≫
        (G' ◁ actG.smul) ≫ actG'.smul)
    (r : G ⊗ Over.mk pQ ⟶ Over.mk pX) [Smooth r.left] (hr : Function.Surjective r.left)
    (hrG : (α_ G G (Over.mk pQ)).inv ≫ (MonObj.mul ▷ Over.mk pQ) ≫ r =
      (G ◁ r) ≫ ModObj.smul (M := G) (X := Over.mk pX))
    {K : X.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj (saGm k) (Over.mk (σ ≫ pX))] (hσ : IsCobordantBlowup pX K d σ s)
    (hJ' : ∀ e : ℤ, (weightedSectionIdeal K d e).comap actG'.smul.left =
      (weightedSectionIdeal K d e).comap (snd G' (Over.mk pX)).left)
    (actX'τ : ModObj (G' ⊗ saGm k) (Over.mk (σ ≫ pX)))
    (hστ : actX'τ.smul.left ≫ σ =
      ((fst G' (saGm k) ⊗ₘ Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ) ≫
        actG'.smul).left)
    (hsτ : actX'τ.smul.left.appTop s =
      (fst _ _ ≫ snd G' (saGm k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ pX))).left.appTop s)
    {Kρ : Q.IdealSheafData} {dρ : ℕ} (hdρ : 0 < dρ) {σρ : Q' ⟶ Q} {sρ : Γ(Q', ⊤)}
    [ModObj (saGm k) (Over.mk (σρ ≫ pQ))] (hσρ : IsCobordantBlowup pQ Kρ dρ σρ sρ)
    (hE : ∀ e : ℤ, weightedSectionIdeal (K.comap r.left) d e =
      weightedSectionIdeal (Kρ.comap (snd G (Over.mk pQ)).left) dρ e)
    (r' : G ⊗ Over.mk (σρ ≫ pQ) ⟶ Over.mk (σ ≫ pX))
    (hr'σ : r'.left ≫ σ =
      (G ◁ Over.homMk (U := Over.mk (σρ ≫ pQ)) (V := Over.mk pQ) σρ).left ≫ r.left)
    (hr's : r'.left.appTop s = (snd G (Over.mk (σρ ≫ pQ))).left.appTop sρ) :
    (∀ e : ℤ, (weightedSectionIdeal K d e).comap actG.smul.left =
      (weightedSectionIdeal K d e).comap (snd G (Over.mk pX)).left) ∧
    ∃ (b : ModObj ((G ⊗ G') ⊗ saGm k) (Over.mk (σ ≫ pX)))
      (actT : ModObj G (Over.mk (σ ≫ pX))),
      b.smul.left ≫ σ =
        ((fst (G ⊗ G') (saGm k) ⊗ₘ Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ) ≫
          (α_ G G' (Over.mk pX)).hom ≫ (G ◁ actG'.smul) ≫ actG.smul).left ∧
      b.smul.left.appTop s =
        (fst _ _ ≫ snd (G ⊗ G') (saGm k)).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
          (snd _ (Over.mk (σ ≫ pX))).left.appTop s ∧
      actT.smul = (lift (lift (𝟙 G) (toUnit G ≫ MonObj.one)) (toUnit G ≫ MonObj.one) ▷
          Over.mk (σ ≫ pX)) ≫ b.smul ∧
      actX'τ.smul = (((lift (toUnit G' ≫ MonObj.one) (𝟙 G')) ▷ saGm k) ▷
          Over.mk (σ ≫ pX)) ≫ b.smul ∧
      (G ◁ actX'τ.smul) ≫ actT.smul =
        lift (snd G _ ≫ fst (G' ⊗ saGm k) (Over.mk (σ ≫ pX)))
          (lift (fst G _) (snd G _ ≫ snd (G' ⊗ saGm k) (Over.mk (σ ≫ pX)))) ≫
          ((G' ⊗ saGm k) ◁ actT.smul) ≫ actX'τ.smul ∧
      (α_ G G (Over.mk (σρ ≫ pQ))).inv ≫ (MonObj.mul ▷ Over.mk (σρ ≫ pQ)) ≫ r' =
        (G ◁ r') ≫ actT.smul := by
  letI := actG
  letI := actG'
  haveI : Smooth (snd G (Over.mk pQ)).left := smooth_snd_left' G _
  have hD : 0 < dρ * d := Nat.mul_pos hdρ hd
  have hĴ : ∀ e : ℤ, weightedSectionIdeal (K ^ dρ) (dρ * d) e = weightedSectionIdeal K d e :=
    weightedSectionIdeal_pow_mul K hdρ hd
  have hĴρ : ∀ e : ℤ, weightedSectionIdeal (Kρ ^ d) (dρ * d) e = weightedSectionIdeal Kρ dρ e := by
    intro e
    rw [Nat.mul_comm dρ d]
    exact weightedSectionIdeal_pow_mul Kρ hd hdρ e
  have hstab : ∀ e : ℤ, (weightedSectionIdeal K d e).comap actG.smul.left =
      (weightedSectionIdeal K d e).comap (snd G (Over.mk pX)).left := by
    intro e
    have := comap_smul_weightedSectionIdeal_eq_comap_snd_of_chart G r hr hrG (K ^ dρ) (Kρ ^ d)
      hD (e := e) (by
        rw [weightedSectionIdeal_comap_of_smooth r.left (K ^ dρ) hD e, hĴ,
          ← weightedSectionIdeal_comap_of_smooth r.left K hd e, hE e,
          weightedSectionIdeal_comap_of_smooth (snd G (Over.mk pQ)).left Kρ hdρ e, ← hĴρ,
          ← weightedSectionIdeal_comap_of_smooth (snd G (Over.mk pQ)).left (Kρ ^ d) hD e])
    rwa [hĴ] at this
  refine ⟨hstab, ?_⟩
  have hσK : IsCobordantBlowup pX (K ^ dρ) (dρ * d) σ s :=
    isCobordantBlowup_of_sections_eq pX σ s (fun e => (hĴ e).symm) hσ
  have hσρK : IsCobordantBlowup pQ (Kρ ^ d) (dρ * d) σρ sρ :=
    isCobordantBlowup_of_sections_eq pQ σρ sρ (fun e => (hĴρ e).symm) hσρ
  have hJK : ∀ e : ℤ, (weightedSectionIdeal (K ^ dρ) (dρ * d) e).comap actG.smul.left =
      (weightedSectionIdeal (K ^ dρ) (dρ * d) e).comap (snd G (Over.mk pX)).left := by
    intro e; rw [hĴ]; exact hstab e
  have hJK' : ∀ e : ℤ, (weightedSectionIdeal (K ^ dρ) (dρ * d) e).comap actG'.smul.left =
      (weightedSectionIdeal (K ^ dρ) (dρ * d) e).comap (snd G' (Over.mk pX)).left := by
    intro e; rw [hĴ]; exact hJ' e
  let σρo : Over.mk (σρ ≫ pQ) ⟶ Over.mk pQ := Over.homMk σρ
  have hpb := isPullback_whiskerLeft_left' G (Over.mk (σρ ≫ pQ)) (Over.mk pQ) σρo
  let r'₁ : Over.mk ((G ◁ σρo).left ≫ (G ⊗ Over.mk pQ).hom) ⟶ Over.mk (σ ≫ pX) :=
    Over.homMk r'.left ((Over.w r').trans (Over.w (G ◁ σρo)).symm)
  obtain ⟨-, -, -, -, a, actT, ha1, ha2, ha3, hc4, hactT, hc6, hc7, hc8, hτ⟩ :=
    IsCobordantBlowup.exists_liftedAction_tensor_of_commute actG actG' hcomm hD hσK hJK hJK'
      actX'τ hστ hsτ hσρK hpb r hrG.symm r'₁ hr'σ hr's
  refine ⟨a, actT, ha2, ha3, hactT, hc4.symm, hc8, ?_⟩
  -- equivariance of `r'`
  let σ₁o : Over.mk ((G ◁ σρo).left ≫ (G ⊗ Over.mk pQ).hom) ⟶ G ⊗ Over.mk pQ :=
    Over.homMk (G ◁ σρo).left
  let ι : Over.mk ((G ◁ σρo).left ≫ (G ⊗ Over.mk pQ).hom) ≅ G ⊗ Over.mk (σρ ≫ pQ) :=
    Over.isoMk (Iso.refl _) (by simpa using (Over.w (G ◁ σρo)).symm)
  have hr1 : r'₁ = ι.hom ≫ r' := Over.OverMorphism.ext (by simp [r'₁, ι])
  have hσ1 : σ₁o = ι.hom ≫ (G ◁ σρo) := Over.OverMorphism.ext (by simp [σ₁o, ι])
  refine eqv_of_iso σρo ι r' actT.smul ?_
  intro τZ h1 h2
  have := hτ τZ (by rw [← hσ1] at h1; exact congrArg Over.Hom.left h1)
    (by simpa [ι] using congrArg Over.Hom.left h2)
  rw [hr1] at this
  exact this

/-- The torus `T_n = 𝔾ₘⁿ` of a cobordant sequence. -/
private noncomputable abbrev TorK (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

/-- No centre of `S` is the unit ideal. -/
private abbrev NeTop {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}}
    {fX : X ⟶ B} {DX : X.IdealSheafData} {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) : Prop :=
  CobordantSequence.rec (motive := fun _ _ _ _ _ _ _ ↦ Prop) (fun _ ↦ True)
    (fun {_ _ _ _ _ _} _ K _ _ _ _ {_} _ _ _ _ _ _ _ _ ih ↦ ih ∧ K ≠ ⊤) S

private theorem neTop_of_isLabelling {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    (h : S.IsLabelling l) : NeTop S := by
  induction h with
  | nil hW => trivial
  | snoc h hK_ne_top μ hμ ih => exact ⟨ih, hK_ne_top⟩

/-- The equality of labelled sequences of the definition of the equivariant value, with the
comparison isomorphism `φ` made explicit. -/
private abbrev Payload {k : Type u} [Field k] {B W₀ : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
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

/-- The data relating the stages of the reduced pullback `pr^* τ_ρ` of a sequence `Sρ` on the slice
`S` along the projection `T_r × S ⟶ S` to the stages `T_r × Sρ_j`: a map `h₂` to the stage of `Sρ`,
and an isomorphism `β` from the product, compatible with the steps. -/
private abbrev Desc₂ {k : Type u} [Field k] {B S0 : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {r : ℕ} {fS : S0 ⟶ B} {DS : S0.IdealSheafData}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    (S₂ : CobordantSequence sB DB ((snd (TorK k r).X (Over.mk (fS ≫ sB))).left ≫ fS)
      (DS.comap (snd (TorK k r).X (Over.mk (fS ≫ sB))).left) n₂ X₂ fX₂ DX₂ act₂ t₂)
    {m : ℕ} {Xρ : Scheme.{u}} {fρ : Xρ ⟶ B} {DXρ : Xρ.IdealSheafData}
    {actρ : ModObj (TorK k m).X (Over.mk (fρ ≫ sB))} {tρ : Fin m → Γ(Xρ, ⊤)}
    (Sρ : CobordantSequence sB DB fS DS m Xρ fρ DXρ actρ tρ)
    (h₂ : X₂ ⟶ Xρ) (β : ((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ X₂) : Prop :=
  CobordantSequence.rec
    (motive := fun _ X₂ _ _ _ _ _ ↦ ∀ (m : ℕ) (Xρ : Scheme.{u}) (fρ : Xρ ⟶ B)
      (DXρ : Xρ.IdealSheafData) (actρ : ModObj (TorK k m).X (Over.mk (fρ ≫ sB)))
      (tρ : Fin m → Γ(Xρ, ⊤)), CobordantSequence sB DB fS DS m Xρ fρ DXρ actρ tρ →
      (X₂ ⟶ Xρ) → (((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ X₂) → Prop)
    (fun _ m Xρ fρ DXρ actρ tρ Sρ h₂ β ↦
      CobordantSequence.rec
        (motive := fun _ Xρ fρ _ _ _ _ ↦
          (((TorK k r).X ⊗ Over.mk (fS ≫ sB)).left ⟶ Xρ) →
          (((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ ((TorK k r).X ⊗ Over.mk (fS ≫ sB)).left) →
          Prop)
        (fun _ h₂ β ↦ h₂ = (snd (TorK k r).X (Over.mk (fS ≫ sB))).left ∧ β = 𝟙 _)
        (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ _ _ _ _ _ _ ↦ False) Sρ h₂ β)
    (fun {n₂₀ X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀} S₂₀ K₂ d₂ _ _ _ {X₂} σ₂ s₂ _ _ _ _ _ _ ih
        m Xρ fρ DXρ actρ tρ Sρ h₂ β ↦
      CobordantSequence.rec
        (motive := fun _ Xρ fρ _ _ _ _ ↦
          (X₂ ⟶ Xρ) → (((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ X₂) → Prop)
        (fun _ _ _ ↦ False)
        (fun {m₀ Xρ₀ fρ₀ DXρ₀ actρ₀ tρ₀} Sρ₀ Kρ dρ _ _ _ {Xρ} σρ sρ _ _ _ _ _ _ _ h₂ β ↦
          ∃ (h₂₀ : X₂₀ ⟶ Xρ₀) (β₀ : ((TorK k r).X ⊗ Over.mk (fρ₀ ≫ sB)).left ⟶ X₂₀),
            ih m₀ Xρ₀ fρ₀ DXρ₀ actρ₀ tρ₀ Sρ₀ h₂₀ β₀ ∧
            IsIso β₀ ∧ β₀ ≫ h₂₀ = (snd (TorK k r).X (Over.mk (fρ₀ ≫ sB))).left ∧
            Smooth h₂₀ ∧ h₂₀ ≫ fρ₀ = fX₂₀ ∧
            K₂ = Kρ.comap h₂₀ ∧ d₂ = dρ ∧
            h₂ ≫ σρ = σ₂ ≫ h₂₀ ∧ h₂.appTop sρ = s₂ ∧
            IsIso β ∧
            β ≫ h₂ = (snd (TorK k r).X (Over.mk ((σρ ≫ fρ₀) ≫ sB))).left ∧
            β ≫ σ₂ = ((TorK k r).X ◁ Over.homMk (U := Over.mk ((σρ ≫ fρ₀) ≫ sB))
              (V := Over.mk (fρ₀ ≫ sB)) σρ).left ≫ β₀ ∧
            h₂ ≫ (σρ ≫ fρ₀) = σ₂ ≫ fX₂₀ ∧
            IsPullback h₂ σ₂ σρ h₂₀)
        Sρ h₂ β)
    S₂ m Xρ fρ DXρ actρ tρ Sρ h₂ β

private lemma eq_top_of_comap_eq_top {X Y : Scheme.{u}} (K : Y.IdealSheafData) (f : X ⟶ Y)
    (hf : Function.Surjective f) (h : K.comap f = ⊤) : K = ⊤ := by
  rw [← Scheme.IdealSheafData.support_eq_bot_iff]
  refine eq_bot_iff.2 fun y hy => ?_
  obtain ⟨x, rfl⟩ := hf y
  have h1 : x ∈ (K.comap f).support := by
    rw [Scheme.IdealSheafData.support_comap]; exact hy
  rw [h, Scheme.IdealSheafData.support_top] at h1
  exact h1

private lemma snd_surjective {S : Scheme.{u}} (G Q : Over S) [MonObj G] :
    Function.Surjective (snd G Q).left := by
  have h : (lift (toUnit Q ≫ MonObj.one) (𝟙 Q) : Q ⟶ G ⊗ Q).left ≫ (snd G Q).left = 𝟙 _ := by
    rw [← Over.comp_left]; simp
  intro y
  refine ⟨(lift (toUnit Q ≫ MonObj.one) (𝟙 Q) : Q ⟶ G ⊗ Q).left y, ?_⟩
  rw [← Scheme.Hom.comp_apply, h]
  rfl

/-- The square of a step of a reduced pullback along a smooth morphism is cartesian. -/
private theorem isPullback_of_keep {k : Type u} [Field k] {B X Z X' Z' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {fX : X ⟶ B} {K : X.IdealSheafData} {d : ℕ} (hd : 0 < d)
    {σ : X' ⟶ X} {s : Γ(X', ⊤)} [ModObj (saGm k) (Over.mk (σ ≫ fX ≫ sB))]
    (hσ : IsCobordantBlowup (fX ≫ sB) K d σ s) (h : Z ⟶ X) [Smooth h] {σ' : Z' ⟶ Z}
    {s' : Γ(Z', ⊤)} [ModObj (saGm k) (Over.mk (σ' ≫ (h ≫ fX) ≫ sB))]
    (hσ' : IsCobordantBlowup ((h ≫ fX) ≫ sB) (K.comap h) d σ' s') (h' : Z' ⟶ X')
    (comp_σ : h' ≫ σ = σ' ≫ h) (appTop_s : h'.appTop s = s') : IsPullback h' σ' σ h := by
  obtain ⟨instP, -, hσP, -⟩ := IsCobordantBlowup.of_isPullback_of_smooth (sB := sB) (f := fX)
    (DW := ⊤) hd hσ h (IsPullback.of_hasPullback σ h)
  let a : Z' ⟶ Limits.pullback σ h := Limits.pullback.lift h' σ' comp_σ
  have ha : a ≫ Limits.pullback.snd σ h = σ' := Limits.pullback.lift_snd _ _ _
  have haf : a ≫ Limits.pullback.fst σ h = h' := Limits.pullback.lift_fst _ _ _
  haveI : IsIso a := IsCobordantBlowup.isIso_of_comp hσ' hσP ha (by
    rw [← appTop_s, ← haf]; rfl)
  exact IsPullback.of_iso_pullback ⟨comp_σ⟩ (asIso a) haf ha

/-- The stage maps of the reduced pullback along a surjective étale morphism are étale and
surjective, over `B`, as long as no centre of the sequence is the unit ideal. -/
private theorem isReducedPullback_props {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : Y ⟶ W} [Etale g] [Surjective g] {fY : Y ⟶ B} (hfY : g ≫ f = fY)
    {DY : Y.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB fY DY m Z fZ DZ actZ t} {l' : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g S l S' l' h) :
    NeTop S → ∃ _ : h ≫ fX = fZ, Etale h ∧ Surjective h := by
  induction H with
  | nil hW hY => intro _; exact ⟨hfY, inferInstance, inferInstance⟩
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨hfZ, hEt, hSurj⟩ := ih hne.1
    subst hfZ
    obtain ⟨instG, -, hσ⟩ := isCobordantBlowup
    obtain ⟨instG', -, hσ'⟩ := isCobordantBlowup'
    have hd : 0 < d := hK.pos
    haveI := hEt
    have hsq : IsPullback h' σ' σ h := isPullback_of_keep hd hσ h hσ' h' comp_σ appTop_s
    refine ⟨?_, MorphismProperty.of_isPullback (P := @Etale) hsq.flip hEt,
      MorphismProperty.of_isPullback (P := @Surjective) hsq.flip hSurj⟩
    rw [← Category.assoc, comp_σ, Category.assoc]
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨hfZ, hEt, hSurj⟩ := ih hne.1
    exact absurd (eq_top_of_comap_eq_top K h hSurj.surj comap_eq_top) hne.2

private theorem beta_step {C : Type*} [Category C] {P P₀ Xρ' Xρ₀ Z Z' : C}
    {snd' : P ⟶ Xρ'} {gσ : P ⟶ P₀} {σ : Xρ' ⟶ Xρ₀} {snd₀ : P₀ ⟶ Xρ₀}
    (hW : IsPullback snd' gσ σ snd₀) {h' : Z' ⟶ Xρ'} {σ' : Z' ⟶ Z} {h : Z ⟶ Xρ₀}
    (hsq : IsPullback h' σ' σ h) (β₀ : P₀ ⟶ Z) [IsIso β₀] (hβh : β₀ ≫ h = snd₀) :
    ∃ β' : P ⟶ Z', IsIso β' ∧ β' ≫ h' = snd' ∧ β' ≫ σ' = gσ ≫ β₀ := by
  have hc : snd' ≫ σ = (gσ ≫ β₀) ≫ h := by
    rw [Category.assoc, hβh]; exact hW.w
  let β' := hsq.lift snd' (gσ ≫ β₀) hc
  have e1 : β' ≫ h' = snd' := hsq.lift_fst _ _ _
  have e2 : β' ≫ σ' = gσ ≫ β₀ := hsq.lift_snd _ _ _
  have hinv : inv β₀ ≫ snd₀ = h := by rw [← hβh]; simp
  let γ : Z' ⟶ P := hW.lift h' (σ' ≫ inv β₀) (by rw [Category.assoc, hinv]; exact hsq.w)
  have f1 : γ ≫ snd' = h' := hW.lift_fst _ _ _
  have f2 : γ ≫ gσ = σ' ≫ inv β₀ := hW.lift_snd _ _ _
  refine ⟨β', ⟨⟨γ, ?_, ?_⟩⟩, e1, e2⟩
  · refine hW.hom_ext ?_ ?_
    · simp only [Category.assoc, f1, e1, Category.id_comp]
    · simp only [Category.assoc, f2, reassoc_of% e2, IsIso.hom_inv_id, Category.comp_id,
        Category.id_comp]
  · refine hsq.hom_ext ?_ ?_
    · simp only [Category.assoc, e1, f1, Category.id_comp]
    · simp only [Category.assoc, e2, reassoc_of% f2, IsIso.inv_hom_id, Category.comp_id,
        Category.id_comp]

/-- The reduced pullback of a sequence along the projection `T_r × S ⟶ S` is described by the
product stages. -/
private theorem desc₂_of_isReducedPullback {k : Type u} [Field k] {B S0 : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {r : ℕ} {fS : S0 ⟶ B}
    {DS : S0.IdealSheafData} [Smooth (TorK k r).X.hom]
    {m : ℕ} {Xρ : Scheme.{u}} {fρ : Xρ ⟶ B} {DXρ : Xρ.IdealSheafData}
    {actρ : ModObj (TorK k m).X (Over.mk (fρ ≫ sB))} {tρ : Fin m → Γ(Xρ, ⊤)}
    {Sρ : CobordantSequence sB DB fS DS m Xρ fρ DXρ actρ tρ} {lρ : Fin m → Label}
    {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
    {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
    {S₂ : CobordantSequence sB DB ((snd (TorK k r).X (Over.mk (fS ≫ sB))).left ≫ fS)
      (DS.comap (snd (TorK k r).X (Over.mk (fS ≫ sB))).left) n₂ X₂ fX₂ DX₂ act₂ t₂}
    {l₂ : Fin n₂ → Label} {h₂ : X₂ ⟶ Xρ}
    (H : CobordantSequence.IsReducedPullback (snd (TorK k r).X (Over.mk (fS ≫ sB))).left Sρ lρ
      S₂ l₂ h₂) :
    NeTop Sρ → ∃ β, Desc₂ S₂ Sρ h₂ β ∧ IsIso β ∧
      β ≫ h₂ = (snd (TorK k r).X (Over.mk (fρ ≫ sB))).left ∧ Smooth h₂ ∧ h₂ ≫ fρ = fX₂ := by
  induction H with
  | nil hW hY =>
    intro _
    exact ⟨𝟙 _, ⟨rfl, rfl⟩, inferInstance, Category.id_comp _, smooth_snd_left' _ _, rfl⟩
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨β₀, hD, hiso, hβh, hsm, hfZ⟩ := ih hne.1
    subst hfZ
    obtain ⟨instG, -, hσ⟩ := isCobordantBlowup
    obtain ⟨instG', -, hσ'⟩ := isCobordantBlowup'
    have hd : 0 < d := hK.pos
    haveI := hsm
    have hsq : IsPullback h' σ' σ h := isPullback_of_keep hd hσ h hσ' h' comp_σ appTop_s
    haveI : Smooth h' := MorphismProperty.of_isPullback (P := @Smooth) hsq.flip hsm
    let σo : Over.mk ((σ ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB) := Over.homMk σ
    have hW := isPullback_whiskerLeft_left' (TorK k r).X (Over.mk ((σ ≫ fX) ≫ sB))
      (Over.mk (fX ≫ sB)) σo
    haveI := hiso
    obtain ⟨β', hβ'iso, hβ'h, hβ'σ⟩ := beta_step hW hsq β₀ hβh
    have hover : h' ≫ (σ ≫ fX) = σ' ≫ h ≫ fX := by
      rw [← Category.assoc, comp_σ, Category.assoc]
    exact ⟨β', ⟨h, β₀, hD, hiso, hβh, hsm, rfl, rfl, rfl, comp_σ, appTop_s, hβ'iso, hβ'h, hβ'σ,
      hover, hsq⟩, hβ'iso, hβ'h, inferInstance, hover⟩
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S' l' h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨β₀, hD, hiso, hβh, hsm, hfZ⟩ := ih hne.1
    exfalso
    have h1 : K.comap (snd (TorK k r).X (Over.mk (fX ≫ sB))).left = ⊤ := by
      rw [← hβh, Scheme.IdealSheafData.comap_comp, comap_eq_top, Scheme.IdealSheafData.comap_top]
    exact hne.2 (eq_top_of_comap_eq_top K _ (snd_surjective _ _) h1)

private theorem hE_gen {X Z Z₂ P Xρ : Scheme.{u}} (K : X.IdealSheafData) (Kρ : Xρ.IdealSheafData)
    {d dρ : ℕ} (hd : 0 < d) (hdρ : 0 < dρ)
    (h : Z ⟶ X) [Smooth h] (φ : Z₂ ⟶ Z) [IsIso φ] (β : P ⟶ Z₂) [IsIso β] (h₂ : Z₂ ⟶ Xρ)
    [Smooth h₂] (q : P ⟶ Xρ) [Smooth q] (hβh : β ≫ h₂ = q)
    (hP : ∀ e : ℤ, (weightedSectionIdeal (K.comap h) d e).comap φ =
      weightedSectionIdeal (Kρ.comap h₂) dρ e) (e : ℤ) :
    weightedSectionIdeal (K.comap (β ≫ φ ≫ h)) d e = weightedSectionIdeal (Kρ.comap q) dρ e := by
  have e1 : weightedSectionIdeal (K.comap (β ≫ φ ≫ h)) d e =
      (weightedSectionIdeal K d e).comap (β ≫ φ ≫ h) :=
    weightedSectionIdeal_comap_of_smooth _ K hd e
  have e2 : weightedSectionIdeal (Kρ.comap q) dρ e = (weightedSectionIdeal Kρ dρ e).comap q :=
    weightedSectionIdeal_comap_of_smooth _ Kρ hdρ e
  have e3 := hP e
  rw [weightedSectionIdeal_comap_of_smooth h K hd e,
    weightedSectionIdeal_comap_of_smooth h₂ Kρ hdρ e] at e3
  rw [e1, e2, ← hβh]
  calc (weightedSectionIdeal K d e).comap (β ≫ φ ≫ h)
      = (((weightedSectionIdeal K d e).comap h).comap φ).comap β := by
        simp only [Scheme.IdealSheafData.comap_comp]
    _ = ((weightedSectionIdeal Kρ dρ e).comap h₂).comap β := by rw [e3]
    _ = (weightedSectionIdeal Kρ dρ e).comap (β ≫ h₂) := by
        simp only [Scheme.IdealSheafData.comap_comp]

/-- The torus action of `T_r` commutes with the action of `T_n`. -/
private abbrev CommT {k : Type u} [Field k] {r n : ℕ} {Xo : Over (Spec (.of k))}
    (a : ModObj (TorK k r).X Xo) (act : ModObj (TorK k n).X Xo) : Prop :=
  ((TorK k r).X ◁ act.smul) ≫ a.smul =
    lift (snd (TorK k r).X ((TorK k n).X ⊗ Xo) ≫ fst (TorK k n).X Xo)
      (lift (fst (TorK k r).X ((TorK k n).X ⊗ Xo))
        (snd (TorK k r).X ((TorK k n).X ⊗ Xo) ≫ snd (TorK k n).X Xo) ≫ a.smul) ≫ act.smul

/-- The recursive description of the actions on the stages of a sequence on `W`. -/
private noncomputable abbrev StageRec {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {r : ℕ} {fW : W ⟶ B}
    {DW : W.IdealSheafData} (actW : ModObj (TorK k r).X (Over.mk (fW ≫ sB))) {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    (S : CobordantSequence sB DB fW DW n X fX DX act s) :
    ModObj (TorK k r).X (Over.mk (fX ≫ sB)) → Prop :=
  CobordantSequence.rec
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
          act'.smul = ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ▷ _) ≫ b.smul) S

private theorem unit_comm_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G Xo : C} [MonObj G] (a : ModObj G Xo) :
    (G ◁ (ModObj.instTensorUnit (C := C) Xo).smul) ≫ a.smul =
      lift (snd G (𝟙_ C ⊗ Xo) ≫ fst (𝟙_ C) Xo)
        (lift (fst G (𝟙_ C ⊗ Xo)) (snd G (𝟙_ C ⊗ Xo) ≫ snd (𝟙_ C) Xo) ≫ a.smul) ≫
        (ModObj.instTensorUnit (C := C) Xo).smul := by
  show (G ◁ (λ_ Xo).hom) ≫ a.smul = _ ≫ (λ_ Xo).hom
  rw [leftUnitor_hom, lift_snd]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem choose_eq_spec {α : Sort*} {p : α → Prop} (h : ∃ x, p x) (a : α)
    (ha : Classical.choose h = a) : p a := ha ▸ Classical.choose_spec h

private theorem commT_unit {k : Type u} [Field k] {r : ℕ} {Xo : Over (Spec (.of k))}
    (a : ModObj (TorK k r).X Xo) :
    CommT a (show ModObj (TorK k 0).X Xo from ModObj.instTensorUnit (C := Over (Spec (.of k))) Xo) := by
  exact unit_comm_aux a

private theorem commT_of_lift {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G G' Xo : C} [MonObj G] [MonObj G'] (a : ModObj G Xo) (b : ModObj G' Xo)
    (h : (G ◁ b.smul) ≫ a.smul =
      lift (snd G (G' ⊗ Xo) ≫ fst G' Xo)
          (lift (fst G (G' ⊗ Xo)) (snd G (G' ⊗ Xo) ≫ snd G' Xo)) ≫
        (G' ◁ a.smul) ≫ b.smul) :
    (G ◁ b.smul) ≫ a.smul =
      lift (snd G (G' ⊗ Xo) ≫ fst G' Xo)
        (lift (fst G (G' ⊗ Xo)) (snd G (G' ⊗ Xo) ≫ snd G' Xo) ≫ a.smul) ≫ b.smul := by
  rw [h, lift_whiskerLeft_assoc]

/-- The induction along the reduced pullback of `S` along the slice chart `ρ`. -/
private theorem main_ind {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {r : ℕ} {fW : W ⟶ B} {DW : W.IdealSheafData}
    {actW : ModObj (TorK k r).X (Over.mk (fW ≫ sB))}
    (ρ : @SliceChart k _ B W (TorK k r).X _ sB DB fW actW DW) [Surjective ρ.ρ.left]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (TorK k n).X (Over.mk (fX ≫ sB))} {s : Fin n → Γ(X, ⊤)}
    {S : CobordantSequence sB DB fW DW n X fX DX act s} {l : Fin n → Label}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (TorK k m).X (Over.mk (fZ ≫ sB))} {t : Fin m → Γ(Z, ⊤)}
    {S₁ : CobordantSequence sB DB ((snd (TorK k r).X (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
      (ρ.DS.comap (snd (TorK k r).X (Over.mk (ρ.fS ≫ sB))).left) m Z fZ DZ actZ t}
    {l₁ : Fin m → Label} {h₁ : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback ρ.ρ.left S l S₁ l₁ h₁) :
    NeTop S → ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
      {act₂ : ModObj (TorK k n₂).X (Over.mk (fX₂ ≫ sB))} {t₂ : Fin n₂ → Γ(X₂, ⊤)}
      (S₂ : CobordantSequence sB DB ((snd (TorK k r).X (Over.mk (ρ.fS ≫ sB))).left ≫ ρ.fS)
        (ρ.DS.comap (snd (TorK k r).X (Over.mk (ρ.fS ≫ sB))).left) n₂ X₂ fX₂ DX₂ act₂ t₂)
      (l₂ : Fin n₂ → Label) (φ : X₂ ⟶ Z)
      {m' : ℕ} {Xρ : Scheme.{u}} {fρ : Xρ ⟶ B} {DXρ : Xρ.IdealSheafData}
      {actρ : ModObj (TorK k m').X (Over.mk (fρ ≫ sB))} {tρ : Fin m' → Γ(Xρ, ⊤)}
      (Sρ : CobordantSequence sB DB ρ.fS ρ.DS m' Xρ fρ DXρ actρ tρ) (h₂ : X₂ ⟶ Xρ)
      (β : ((TorK k r).X ⊗ Over.mk (fρ ≫ sB)).left ⟶ X₂),
      Payload S₁ l₁ S₂ l₂ φ → Desc₂ S₂ Sρ h₂ β → IsIso β →
      β ≫ h₂ = (snd (TorK k r).X (Over.mk (fρ ≫ sB))).left → Smooth h₂ → h₂ ≫ fρ = fX₂ →
      ∃ aT : ModObj (TorK k r).X (Over.mk (fX ≫ sB)),
        StageRec actW S aT ∧ CommT aT act ∧ IsIso φ ∧ φ ≫ fZ = fX₂ ∧
        ∃ rr : (TorK k r).X ⊗ Over.mk (fρ ≫ sB) ⟶ Over.mk (fX ≫ sB),
          rr.left = β ≫ φ ≫ h₁ ∧
          (α_ (TorK k r).X (TorK k r).X (Over.mk (fρ ≫ sB))).inv ≫
              (MonObj.mul ▷ Over.mk (fρ ≫ sB)) ≫ rr = ((TorK k r).X ◁ rr) ≫ aT.smul := by
  haveI hG : Smooth (TorK k r).X.hom := smooth_torusMon k r
  induction H with
  | nil hW hY =>
    intro hne n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m' Xρ fρ DXρ actρ tρ Sρ h₂ β hp hd hβiso hβh hsm hov
    cases S₂ with
    | nil hW₂ =>
      cases Sρ with
      | nil hWρ =>
        obtain rfl : φ = 𝟙 _ := hp
        obtain ⟨rfl, rfl⟩ := hd
        exact ⟨actW, rfl, commT_unit actW, inferInstance, Category.id_comp _, ρ.ρ, by simp,
          ρ.smul_comp⟩
      | snoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact (hd : False).elim
    | snoc _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact (hp : False).elim
  | @keep n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S₁ l₁ h K d hK comap_K comap_weightedSectionIdeal
      X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' hK' comap_K'
      comap_weightedSectionIdeal' Z' σ' s' actZ' isCobordantBlowup' smul_comp_σ' smul_s' hZ'
      hactZ' H comap_ne_top μ h' comp_σ appTop_s ih =>
    intro hne n₂ X₂ fX₂ DX₂ act₂ t₂ S₂ l₂ φ m' Xρ fρ DXρ actρ tρ Sρ h₂ β hp hd hβiso hβh hsm hov
    obtain ⟨hfZ, hEt, hSurj⟩ := isReducedPullback_props ρ.comp_eq H hne.1
    subst hfZ
    cases S₂ with
    | nil hW₂ => exact (hp : False).elim
    | @snoc n₂₀ X₂₀ fX₂₀ DX₂₀ act₂₀ t₂₀ S₂₀ K₂ d₂ hK₂ cK₂ cW₂ X₂' σ₂ s₂ act₂' hcb₂ hsc₂ hs₂ hX₂
        hact₂ =>
      cases Sρ with
      | nil hWρ => exact (hd : False).elim
      | @snoc m₀ Xρ₀ fρ₀ DXρ₀ actρ₀ tρ₀ Sρ₀ Kρ dρ hKρ cKρ cWρ Xρ' σρ sρ actρ' hcbρ hscρ hsρ hXρ
          hactρ =>
        obtain ⟨-, φ₀, hp₀, hJe, hφiso, hφσ, hφs⟩ := hp
        obtain ⟨h₂₀, β₀, hd₀, hiso₀, hβh₀, hsm₀, hov₀, hK₂, hd₂, hcomp₂, happ₂, hβiso', hβh',
          hβσ', hover', hsq₂⟩ := hd
        subst hK₂
        subst hd₂
        simp only [Fin.init_snoc] at hp₀
        obtain ⟨aT₀, hrec₀, hcomm₀, hφ₀iso, hφ₀fZ, rr₀, hrr₀, heqv₀⟩ :=
          ih hne.1 S₂₀ (Fin.init l₂) φ₀ Sρ₀ h₂₀ β₀ hp₀ hd₀ hiso₀ hβh₀ hsm₀ hov₀
        obtain ⟨instG, -, hσ⟩ := isCobordantBlowup
        obtain ⟨instρ, -, hσρ⟩ := hcbρ
        have hd0 : 0 < d := hK.pos
        have hdρ : 0 < d₂ := hKρ.pos
        letI : GrpObj (TorK k r).X := torusGrp k r
        letI : GrpObj (TorK k n).X := torusGrp k n
        haveI : Smooth (TorK k n).X.hom := smooth_torusMon k n
        haveI := hiso₀
        haveI := hφ₀iso
        haveI := hEt
        haveI := hsm₀
        haveI := hSurj
        haveI : Smooth rr₀.left := by rw [hrr₀]; infer_instance
        have hrr₀s : Function.Surjective rr₀.left := by
          rw [hrr₀]; exact (inferInstance : Surjective (β₀ ≫ φ₀ ≫ h)).surj
        haveI : Smooth (snd (TorK k r).X (Over.mk (fρ₀ ≫ sB))).left := smooth_snd_left' _ _
        have hE : ∀ e : ℤ, weightedSectionIdeal (K.comap rr₀.left) d e =
            weightedSectionIdeal (Kρ.comap (snd (TorK k r).X (Over.mk (fρ₀ ≫ sB))).left) d₂ e := by
          intro e
          rw [hrr₀]
          exact hE_gen K Kρ hd0 hdρ h φ₀ β₀ h₂₀ _ hβh₀ hJe e
        -- the next chart map
        have hover1 : h' ≫ (σ ≫ fX) = σ' ≫ h ≫ fX := by
          rw [← Category.assoc, comp_σ, Category.assoc]
        have hover2 : φ ≫ (σ' ≫ h ≫ fX) = σ₂ ≫ fX₂₀ := by
          rw [← Category.assoc, hφσ, Category.assoc, hφ₀fZ]
        have hw : (β ≫ φ ≫ h') ≫ ((σ ≫ fX) ≫ sB) =
            ((TorK k r).X ⊗ Over.mk ((σρ ≫ fρ₀) ≫ sB)).hom := by
          have e1 : φ ≫ h' ≫ (σ ≫ fX) = h₂ ≫ (σρ ≫ fρ₀) := by
            rw [hover1, hover2, hover']
          calc (β ≫ φ ≫ h') ≫ ((σ ≫ fX) ≫ sB)
              = β ≫ (φ ≫ h' ≫ (σ ≫ fX)) ≫ sB := by simp only [Category.assoc]
            _ = β ≫ (h₂ ≫ (σρ ≫ fρ₀)) ≫ sB := by rw [e1]
            _ = (β ≫ h₂) ≫ ((σρ ≫ fρ₀) ≫ sB) := by simp only [Category.assoc]
            _ = _ := by
                rw [hβh']
                exact Over.w (snd (TorK k r).X (Over.mk ((σρ ≫ fρ₀) ≫ sB)))
        let rr' : (TorK k r).X ⊗ Over.mk ((σρ ≫ fρ₀) ≫ sB) ⟶ Over.mk ((σ ≫ fX) ≫ sB) :=
          Over.homMk (β ≫ φ ≫ h') hw
        have hcompApp : ∀ {A B' C : Scheme.{u}} (f : A ⟶ B') (g : B' ⟶ C) (x : Γ(C, ⊤)),
            (f ≫ g).appTop x = f.appTop (g.appTop x) := fun f g x => by
          rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
        have hr'σ : rr'.left ≫ σ =
            ((TorK k r).X ◁ Over.homMk (U := Over.mk ((σρ ≫ fρ₀) ≫ sB))
              (V := Over.mk (fρ₀ ≫ sB)) σρ).left ≫ rr₀.left := by
          rw [hrr₀]
          calc (β ≫ φ ≫ h') ≫ σ = β ≫ φ ≫ σ' ≫ h := by
                simp only [Category.assoc, comp_σ]
            _ = β ≫ (σ₂ ≫ φ₀) ≫ h := by rw [← hφσ]; simp only [Category.assoc]
            _ = (β ≫ σ₂) ≫ φ₀ ≫ h := by simp only [Category.assoc]
            _ = _ := by rw [hβσ']; simp only [Category.assoc]
        have hr's : rr'.left.appTop s =
            (snd (TorK k r).X (Over.mk ((σρ ≫ fρ₀) ≫ sB))).left.appTop sρ := by
          show (β ≫ φ ≫ h').appTop s = _
          rw [hcompApp, hcompApp, appTop_s, hφs, ← happ₂, ← hcompApp, hβh']
        have hcomm : ((TorK k r).X ◁ act.smul) ≫ aT₀.smul =
            lift (snd (TorK k r).X ((TorK k n).X ⊗ Over.mk (fX ≫ sB)) ≫
                fst (TorK k n).X (Over.mk (fX ≫ sB)))
              (lift (fst (TorK k r).X ((TorK k n).X ⊗ Over.mk (fX ≫ sB)))
                (snd (TorK k r).X ((TorK k n).X ⊗ Over.mk (fX ≫ sB)) ≫
                  snd (TorK k n).X (Over.mk (fX ≫ sB)))) ≫
              ((TorK k n).X ◁ aT₀.smul) ≫ act.smul := by
          rw [lift_whiskerLeft_assoc]; exact hcomm₀
        obtain ⟨hstab, b, actT, hb1, hb2, hactT, hact'T, hc8, heqv'⟩ :=
          stage_step aT₀ act hcomm rr₀ hrr₀s heqv₀ hd0 hσ comap_weightedSectionIdeal act'
            smul_comp_σ smul_s hdρ hσρ hE rr' hr'σ hr's
        refine ⟨actT, ⟨aT₀, hrec₀, hcomm₀, hstab, b, hb1, hb2, hactT, hact'T⟩, ?_, hφiso, hover2,
          rr', rfl, heqv'⟩
        exact commT_of_lift actT act' hc8
  | @delete n X fX DX act s₀ S l m Z fZ DZ actZ t₀ S₁ l₁ h K d hK comap_K
      comap_weightedSectionIdeal X' σ s act' isCobordantBlowup smul_comp_σ smul_s hX' hact' H
      comap_eq_top μ h' comp_σ appTop_s ih =>
    intro hne
    obtain ⟨hfZ, hEt, hSurj⟩ := isReducedPullback_props ρ.comp_eq H hne.1
    exact absurd (eq_top_of_comap_eq_top K h hSurj.surj comap_eq_top) hne.2

/-- **The actions on the stages of an equivariant value.** Let `F` be an order reduction functor
on `𝒞_n` (`maxOrder = false`) or `𝒞_n^max` (`maxOrder = true`), `σ₀` a cobordant sequence of
length `r` on `W₀` ending at `(W, T)`, `T = T_r` acting by `actW`, and `𝔞 = (ℐ', b)` a marked
ideal on `W` with `b ≥ 1` and `ℐ'` `T`-stable. If the equivariant value `τ = F^T(W, ℐ', b)` is a
sequence, of length `m` and ending at `X`, then there are actions of `T` on the stages `τ_j` of
`τ`: the given one on `τ_0 = W`, commuting with the actions of the tori `T^τ_j` of `τ`, such that
at every step `σ : τ_{j+1} ⟶ τ_j` of `τ` with centre `(K, d)` and exceptional coordinate `s`, all
`J_e(K, d)` are `T`-stable and the action on `τ_{j+1}` is the restriction to `T` of an action `b`
of `(T × T^τ_j) × 𝔾ₘ` on `τ_{j+1}` lifted along `σ` (`σ` equivariant over `T × T^τ_j` and
`b^* s = λ⁻¹ s`), whose restriction to `T^τ_{j+1} = T^τ_j × 𝔾ₘ` is the action of `τ`. -/
@[mmp "lem_tzn1_al_equivariant_concatenation_stage_actions"]
public theorem CobordantSequence.exists_stage_actions_of_equivariantValue_eq_some {k : Type u}
    [Field k] [CharZero k] {n : ℤ} {maxOrder : Bool}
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
    ∃ aT : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
        (Over.mk (fX ≫ sB)),
      -- the action of `T` on the last stage commutes with that of `T^τ_m`
      (_ ◁ actτ.smul) ≫ aT.smul =
        lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ aT.smul) ≫ actτ.smul ∧
      CobordantSequence.rec
        (motive := fun _ Xj fXj _ _ _ _ ↦
          ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
            (Over.mk (fXj ≫ sB)) → Prop)
        -- the stage `τ_0 = W`: the given action
        (fun _ aT' ↦ aT' = actW)
        -- the step `σ : X' ⟶ Xj` of `τ` along `(K, d)`, with exceptional coordinate `s`
        (fun {j Xj fXj _ actj _} _ K d _ _ _ {_} σ s act' _ _ _ _ _ ih aT' ↦
          ∃ aT₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) r).X
              (Over.mk (fXj ≫ sB)),
            ih aT₀ ∧
            -- the action of `T` on `τ_j` commutes with that of `T^τ_j`
            (_ ◁ actj.smul) ≫ aT₀.smul =
              lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ aT₀.smul) ≫
                actj.smul ∧
            -- all `J_e(K, d)` are `T`-stable
            (∀ e : ℤ, (weightedSectionIdeal K d e).comap aT₀.smul.left =
              (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fXj ≫ sB))).left) ∧
            -- the lifted action `b` of `(T × T^τ_j) × 𝔾ₘ` on `τ_{j+1}`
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
              -- its restriction to `T` is the action of `T` on `τ_{j+1}`
              aT'.smul = (lift (lift (𝟙 _) (toUnit _ ≫ MonObj.one)) (toUnit _ ≫ MonObj.one) ▷
                _) ≫ b.smul ∧
              -- its restriction to `T^τ_{j+1} = T^τ_j × 𝔾ₘ` is the action of `τ`
              act'.smul = ((lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ▷ _) ≫ b.smul)
        τ aT := by
  obtain ⟨ρ, hρ⟩ := σ₀.exists_sliceChart_surjective
  haveI : Surjective ρ.ρ.left := hρ
  unfold equivariantValue at hτ
  simp only [] at hτ
  split at hτ
  · rename_i hM
    obtain ⟨hC, hex⟩ := hM
    have h2 := (choose_eq_spec hex _ (Option.some.inj hτ)).1
    obtain ⟨⟨m', Xρ, fρ, DXρ, actρ, tρ, ⟨⟨τρ, lρ⟩, hlρ⟩⟩, hFρ⟩ :=
      Option.ne_none_iff_exists'.1 (hC ρ).2
    obtain ⟨m₁, Z₁, fZ₁, DZ₁, actZ₁, t₁, S₁, l₁, h₁, m₂, Z₂, fZ₂, DZ₂, actZ₂, t₂, S₂, l₂, h₂,
      H₁, H₂, φ, hφ⟩ := h2 ρ τρ lρ hlρ hFρ
    have H₁' : CobordantSequence.IsReducedPullback ρ.ρ.left τ l S₁ l₁ h₁ := H₁
    haveI : Smooth (TorK k r).X.hom := smooth_torusMon k r
    obtain ⟨β, hDesc, hiso, hβh, hsm, hov⟩ :=
      desc₂_of_isReducedPullback H₂ (neTop_of_isLabelling hlρ)
    obtain ⟨aT, hrec, hcomm, -⟩ :=
      main_ind ρ H₁' (neTop_of_isLabelling hl) S₂ l₂ φ τρ h₂ β hφ hDesc hiso hβh hsm hov
    refine ⟨aT, hcomm, ?_⟩
    show StageRec actW τ aT
    exact hrec
  · cases hτ

end MMP

end
