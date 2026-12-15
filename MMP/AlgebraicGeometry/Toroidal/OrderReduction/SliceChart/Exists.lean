module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Defs
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.ComposeGlue
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.GradedSlice
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.HomogeneousUnits
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.BlowupPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.TorusFibre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SimpleActionAux
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.BlowupPullback

/-!
# Stages of cobordant sequences have surjective slice charts

Let `(W_0, D_{W_0}, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero and let
`(W_n, T_n)` be the last stage of a cobordant sequence on `W_0` (`CobordantSequence`), with
`T_n = 𝔾ₘⁿ` acting on `W_n`. Then `(W_n, T_n)` has a slice chart `ρ : T_n × S → W_n`
(`SliceChart`) which is surjective.

The proof is by induction on `n`. For `n = 0` the torus is trivial and `ρ = id`. For the step, a
surjective slice chart `T' × S → W_{n-1}` pulls the cobordant blow-up `W_n → W_{n-1}` back to the
cobordant blow-up `P` of `T' × S`, étale and surjective over `W_n`; the fibre `P_1` of
`P → T' × S → T'` over `1` is log smooth and `T' × P_1 ≅ P` equivariantly. Locally on `P_1` there
are homogeneous units `h` of positive weight `e` for `𝔾ₘ`, and the slices `V(h - 1)` are log
smooth with `𝔾ₘ × V(h - 1)` étale and surjective over the corresponding open, since `λ ↦ λᵉ` is
finite étale in characteristic zero. The disjoint union of these slices is the required `S`.

## Main results

* `CobordantSequence.exists_sliceChart_surjective`: the last stage of a cobordant sequence has
  a slice chart whose underlying morphism of schemes is surjective.

## Implementation notes

* The `k`-th stage of a cobordant sequence is the last stage of its truncation to length `k`, so
  the statement is made for the last stage `(X, D_X, f_X)` of a sequence of length `n`, with the
  action `act` of `T_n` given by the index of `CobordantSequence`.
* The log smoothness of `W_0` is part of `CobordantSequence.nil`, so it is not a separate
  hypothesis.
* Characteristic zero is assumed: the proof uses that `λ ↦ λᵉ` is étale on `𝔾ₘ`, and the Euler
  derivation of the cobordant blow-up.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section SliceExistsAux

open Helpers_lem_tzn1_cb_simple_stabilizers

/-- The torus `𝔾ₘⁿ` as a group object whose underlying monoid object is the one of
`Nat.rec`. -/
@[instance_reducible]
private noncomputable def torusGrp (k : Type u) [Field k] (n : ℕ) : GrpObj (torusMon k n).X := by
  let g := (exists_grpObj_torus k n).choose
  have hg := (exists_grpObj_torus k n).choose_spec
  exact GrpObj.mk (X := (torusMon k n).X) g.inv
    (by have := g.left_inv; rwa [hg] at this) (by have := g.right_inv; rwa [hg] at this)

/-- The tori `𝔾ₘⁿ` are smooth over `Spec k`. -/
private lemma smooth_torusMon (k : Type u) [Field k] (n : ℕ) : Smooth (torusMon k n).X.hom := by
  induction n with
  | zero => exact inferInstanceAs (Smooth (𝟙 (Spec (.of k))))
  | succ n ih =>
    haveI : Smooth (torusMon k n).X.hom := ih
    haveI : Smooth ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := smooth_Gm
    exact smooth_tensor_hom (torusMon k n).X ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))

/-- The multiplicative group `𝔾ₘ` over `k`. -/
private noncomputable abbrev GmO (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

private theorem equiv_whisker_aux {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {G' G'' Z P : C} (μ : G' ⊗ G' ⟶ G') (γZ : G'' ⊗ Z ⟶ Z)
    (γP : G'' ⊗ P ⟶ P) (ε : Z ⟶ P) (hε : G'' ◁ ε ≫ γP = γZ ≫ ε) :
    tensorμ G' G'' G' Z ≫ (μ ⊗ₘ γZ) ≫ G' ◁ ε =
      (G' ⊗ G'') ◁ (G' ◁ ε) ≫ tensorμ G' G'' G' P ≫ (μ ⊗ₘ γP) := by
  have h1 : (μ ⊗ₘ γZ) ≫ G' ◁ ε = (G' ⊗ G') ◁ (G'' ◁ ε) ≫ (μ ⊗ₘ γP) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← hε]
    simp
  rw [h1, ← Category.assoc, ← Category.assoc]
  congr 1
  have h2 := tensorμ_natural (𝟙 G') (𝟙 G'') (𝟙 G') ε
  simp only [id_tensorHom_id] at h2
  simp only [id_tensorHom] at h2
  exact h2.symm

private theorem equiv_whisker_comp {C : Type*} [Category C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {G' G'' Z P W : C} (μ : G' ⊗ G' ⟶ G') (γZ : G'' ⊗ Z ⟶ Z)
    (γP : G'' ⊗ P ⟶ P) (γW : (G' ⊗ G'') ⊗ W ⟶ W) (ε : Z ⟶ P)
    (hε : G'' ◁ ε ≫ γP = γZ ≫ ε) (Ψ : G' ⊗ P ⟶ W)
    (hΨ : tensorμ G' G'' G' P ≫ (μ ⊗ₘ γP) ≫ Ψ = (G' ⊗ G'') ◁ Ψ ≫ γW) :
    tensorμ G' G'' G' Z ≫ (μ ⊗ₘ γZ) ≫ (G' ◁ ε ≫ Ψ) = (G' ⊗ G'') ◁ (G' ◁ ε ≫ Ψ) ≫ γW := by
  calc tensorμ G' G'' G' Z ≫ (μ ⊗ₘ γZ) ≫ (G' ◁ ε ≫ Ψ)
      = (tensorμ G' G'' G' Z ≫ (μ ⊗ₘ γZ) ≫ G' ◁ ε) ≫ Ψ := by simp only [Category.assoc]
    _ = ((G' ⊗ G'') ◁ (G' ◁ ε) ≫ tensorμ G' G'' G' P ≫ (μ ⊗ₘ γP)) ≫ Ψ := by
        rw [equiv_whisker_aux μ γZ γP ε hε]
    _ = (G' ⊗ G'') ◁ (G' ◁ ε) ≫ (tensorμ G' G'' G' P ≫ (μ ⊗ₘ γP) ≫ Ψ) := by
        simp only [Category.assoc]
    _ = (G' ⊗ G'') ◁ (G' ◁ ε) ≫ ((G' ⊗ G'') ◁ Ψ ≫ γW) := by rw [hΨ]
    _ = _ := by simp

private theorem isLogAction_comap_of_equivariant {k : Type u} [Field k] {B P₁ O : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {fP : P₁ ⟶ B} {DP : P₁.IdealSheafData}
    (G : Over (Spec (.of k))) [MonObj G] [actP : ModObj G (Over.mk (fP ≫ sB))]
    (hact : IsLogAction G sB fP DP)
    (ε : O ⟶ P₁) [actO : ModObj G (Over.mk ((ε ≫ fP) ≫ sB))]
    (hε : (G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε) ≫
        ModObj.smul (M := G) (X := Over.mk (fP ≫ sB)) =
      ModObj.smul (M := G) (X := Over.mk ((ε ≫ fP) ≫ sB)) ≫
        Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε) :
    IsLogAction G sB (ε ≫ fP) (DP.comap ε) := by
  have hl : (G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε).left ≫
      (ModObj.smul (M := G) (X := Over.mk (fP ≫ sB))).left =
      (ModObj.smul (M := G) (X := Over.mk ((ε ≫ fP) ≫ sB))).left ≫ ε := congrArg Over.Hom.left hε
  have hsnd : (G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε).left ≫
      (snd G (Over.mk (fP ≫ sB))).left = (snd G (Over.mk ((ε ≫ fP) ≫ sB))).left ≫ ε :=
    congrArg Over.Hom.left (whiskerLeft_snd G (Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB))
      (V := Over.mk (fP ≫ sB)) ε))
  refine ⟨?_, ?_⟩
  · calc (ModObj.smul (M := G) (X := Over.mk ((ε ≫ fP) ≫ sB))).left ≫ ε ≫ fP
        = ((ModObj.smul (M := G) (X := Over.mk ((ε ≫ fP) ≫ sB))).left ≫ ε) ≫ fP :=
          (Category.assoc _ _ _).symm
      _ = ((G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε).left ≫
          (ModObj.smul (M := G) (X := Over.mk (fP ≫ sB))).left) ≫ fP := by rw [hl]
      _ = (G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε).left ≫
          (ModObj.smul (M := G) (X := Over.mk (fP ≫ sB))).left ≫ fP := Category.assoc _ _ _
      _ = (G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε).left ≫
          (snd G (Over.mk (fP ≫ sB))).left ≫ fP := by rw [hact.smul_comp]
      _ = ((G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε).left ≫
          (snd G (Over.mk (fP ≫ sB))).left) ≫ fP := (Category.assoc _ _ _).symm
      _ = ((snd G (Over.mk ((ε ≫ fP) ≫ sB))).left ≫ ε) ≫ fP := by rw [hsnd]
      _ = _ := Category.assoc _ _ _
  · calc (DP.comap ε).comap (ModObj.smul (M := G) (X := Over.mk ((ε ≫ fP) ≫ sB))).left
        = DP.comap ((ModObj.smul (M := G) (X := Over.mk ((ε ≫ fP) ≫ sB))).left ≫ ε) :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = DP.comap ((G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB))
          ε).left ≫ (ModObj.smul (M := G) (X := Over.mk (fP ≫ sB))).left) := by rw [hl]
      _ = (DP.comap (ModObj.smul (M := G) (X := Over.mk (fP ≫ sB))).left).comap
          (G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε).left :=
          Scheme.IdealSheafData.comap_comp _ _ _
      _ = (DP.comap (snd G (Over.mk (fP ≫ sB))).left).comap
          (G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε).left := by
          rw [hact.comap_eq]
      _ = DP.comap ((G ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB))
          ε).left ≫ (snd G (Over.mk (fP ≫ sB))).left) :=
          (Scheme.IdealSheafData.comap_comp _ _ _).symm
      _ = DP.comap ((snd G (Over.mk ((ε ≫ fP) ≫ sB))).left ≫ ε) := by rw [hsnd]
      _ = _ := Scheme.IdealSheafData.comap_comp _ _ _

private theorem exists_sliceChart_of_homogeneous {k : Type u} [Field k] [CharZero k]
    {B P₁ O : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fP : P₁ ⟶ B}
    {DP : P₁.IdealSheafData} [actP : ModObj (GmO k) (Over.mk (fP ≫ sB))]
    (hP : IsLogSmoothOver sB DB fP DP) (hact : IsLogAction (GmO k) sB fP DP)
    (ε : O ⟶ P₁) [Etale ε] [actO : ModObj (GmO k) (Over.mk ((ε ≫ fP) ≫ sB))]
    (hε : (GmO k ◁ Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε) ≫
        ModObj.smul (M := GmO k) (X := Over.mk (fP ≫ sB)) =
      ModObj.smul (M := GmO k) (X := Over.mk ((ε ≫ fP) ≫ sB)) ≫
        Over.homMk (U := Over.mk ((ε ≫ fP) ≫ sB)) (V := Over.mk (fP ≫ sB)) ε)
    {e : ℤ} (he : e ≠ 0) (h : Γ(O, ⊤)ˣ)
    (hh : (ModObj.smul (M := GmO k) (X := Over.mk ((ε ≫ fP) ≫ sB))).left.appTop
        (h : Γ(O, ⊤)) =
      (fst (GmO k) (Over.mk ((ε ≫ fP) ≫ sB))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e)) *
        (snd (GmO k) (Over.mk ((ε ≫ fP) ≫ sB))).left.appTop (h : Γ(O, ⊤))) :
    ∃ c : SliceChart (GmO k) sB DB (ε ≫ fP) (DP.comap ε), Surjective c.ρ.left := by
  haveI := hP.isReduced
  have hrad : (DP.comap ε).radical = DP.comap ε := radical_comap_eq_comap_of_smooth' _ _
  have hO : IsLogSmoothOver sB DB (ε ≫ fP) (DP.comap ε) := by
    have := hP.comp_of_smooth ε
    rwa [hrad] at this
  have hactO := isLogAction_comap_of_equivariant (GmO k) hact ε hε
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    IsLogAction.sliceChart_ofIdealTop_span_sub_one hO hactO he h hh
  exact ⟨⟨_, _, _, h1, _, h2, h4, h5, h6⟩, h3⟩

private theorem range_subset_range_comp_of_surjective {X Y Z : Scheme.{u}} (A : X ⟶ Y)
    [Surjective A] (Φ : Y ⟶ Z) : Set.range Φ.base ⊆ Set.range (A ≫ Φ).base := by
  rintro w ⟨z, rfl⟩
  obtain ⟨y, rfl⟩ := (surjective_iff A).1 inferInstance z
  exact ⟨y, rfl⟩

/-- Last stage of the induction step: from a log smooth `P₁` with a log action of `𝔾ₘ` and an
étale surjective `G' × P₁ → X'` compatible with the actions, boundaries and morphisms to `B`,
cover `P₁` by the étale `𝔾ₘ`-schemes with homogeneous units, take the graded slices, compose each
with the chart and glue them. -/
private theorem chart_stage {k : Type u} [Field k] [CharZero k] {B X X' P₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {fX : X ⟶ B}
    (G' : Over (Spec (.of k))) [MonObj G']
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [actG : ModObj (GmO k) (Over.mk (σ ≫ fX ≫ sB))]
    (hσ : IsCobordantBlowup (fX ≫ sB) K d σ s)
    [act' : ModObj (G' ⊗ GmO k) (Over.mk ((σ ≫ fX) ≫ sB))]
    {DX' : X'.IdealSheafData}
    (ι : P₁ ⟶ X') {DP₁ : P₁.IdealSheafData}
    [actP₁ : ModObj (GmO k) (Over.mk ((ι ≫ σ ≫ fX) ≫ sB))]
    (hP₁ : IsLogSmoothOver sB DB (ι ≫ σ ≫ fX) DP₁)
    (hact₁ : IsLogAction (GmO k) sB (ι ≫ σ ≫ fX) DP₁)
    (Ψ : G' ⊗ Over.mk ((ι ≫ σ ≫ fX) ≫ sB) ⟶ Over.mk ((σ ≫ fX) ≫ sB))
    (hΨet : Etale Ψ.left) (hΨsurj : Surjective Ψ.left)
    (hΨeq : tensorμ G' (GmO k) G' (Over.mk ((ι ≫ σ ≫ fX) ≫ sB)) ≫
      (MonObj.mul (X := G') ⊗ₘ ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ σ ≫ fX) ≫ sB))) ≫
        Ψ = (G' ⊗ GmO k) ◁ Ψ ≫
          ModObj.smul (M := G' ⊗ GmO k) (X := Over.mk ((σ ≫ fX) ≫ sB)))
    (hΨD : DX'.comap Ψ.left = DP₁.comap (snd G' (Over.mk ((ι ≫ σ ≫ fX) ≫ sB))).left)
    (hΨf : Ψ.left ≫ σ ≫ fX = (snd G' (Over.mk ((ι ≫ σ ≫ fX) ≫ sB))).left ≫ ι ≫ σ ≫ fX)
    (hι : (GmO k ◁ Over.homMk (U := Over.mk ((ι ≫ σ ≫ fX) ≫ sB)) (V := Over.mk (σ ≫ fX ≫ sB)) ι) ≫
        ModObj.smul (M := GmO k) (X := Over.mk (σ ≫ fX ≫ sB)) =
      ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ σ ≫ fX) ≫ sB)) ≫
        Over.homMk (U := Over.mk ((ι ≫ σ ≫ fX) ≫ sB)) (V := Over.mk (σ ≫ fX ≫ sB)) ι) :
    ∃ c : SliceChart (G' ⊗ GmO k) sB DB (σ ≫ fX) DX', Surjective c.ρ.left := by
  obtain ⟨ℬ, O, ε, act, e, h, hεet, hεeq, he, hh, hcov⟩ :=
    @IsCobordantBlowup.exists_etale_cover_homogeneous_units _ _ _ _ _ _ _ _ _ actG hσ _ ι actP₁ hι
  letI act2 : ∀ β, ModObj (GmO k) (Over.mk ((ε β ≫ ι ≫ σ ≫ fX) ≫ sB)) := act
  have hβ : ∀ β, ∃ c : SliceChart (GmO k) sB DB (ε β ≫ ι ≫ σ ≫ fX) (DP₁.comap (ε β)),
      Surjective c.ρ.left := by
    intro β
    haveI := hεet β
    exact exists_sliceChart_of_homogeneous (actP := actP₁) (actO := act2 β) hP₁ hact₁ (ε β)
      (hεeq β) (e := (e β : ℤ)) (by exact_mod_cast (he β).ne') (h β) (hh β)
  choose ρβ hρβ using hβ
  let ε' : ∀ β, Over.mk ((ε β ≫ ι ≫ σ ≫ fX) ≫ sB) ⟶ Over.mk ((ι ≫ σ ≫ fX) ≫ sB) :=
    fun β => Over.homMk (ε β)
  let Φ : ∀ β, G' ⊗ Over.mk ((ε β ≫ ι ≫ σ ≫ fX) ≫ sB) ⟶ Over.mk ((σ ≫ fX) ≫ sB) :=
    fun β => G' ◁ ε' β ≫ Ψ
  have hpbβ : ∀ β, IsPullback (G' ◁ ε' β).left
      (snd G' (Over.mk ((ε β ≫ ι ≫ σ ≫ fX) ≫ sB))).left
      (snd G' (Over.mk ((ι ≫ σ ≫ fX) ≫ sB))).left (ε β) := fun β =>
    Helpers_lem_tzn1_qt_normalized_blowup_action.isPullback_whiskerLeft_left_aux G' (ε' β)
  have hΦet : ∀ β, Etale (Φ β).left := fun β => by
    haveI : Etale (G' ◁ ε' β).left :=
      MorphismProperty.of_isPullback (P := @Etale) (hpbβ β).flip (hεet β)
    show Etale ((G' ◁ ε' β).left ≫ Ψ.left)
    haveI := hΨet
    infer_instance
  have hΦeq : ∀ β, tensorμ G' (GmO k) G' (Over.mk ((ε β ≫ ι ≫ σ ≫ fX) ≫ sB)) ≫
      (MonObj.mul (X := G') ⊗ₘ
        ModObj.smul (M := GmO k) (X := Over.mk ((ε β ≫ ι ≫ σ ≫ fX) ≫ sB))) ≫ Φ β =
      (G' ⊗ GmO k) ◁ Φ β ≫ ModObj.smul (M := G' ⊗ GmO k) (X := Over.mk ((σ ≫ fX) ≫ sB)) :=
    fun β => equiv_whisker_comp (MonObj.mul (X := G')) _ _ _ (ε' β) (hεeq β) Ψ hΨeq
  have hΦD : ∀ β, DX'.comap (Φ β).left = (DP₁.comap (ε β)).comap
      (snd G' (Over.mk ((ε β ≫ ι ≫ σ ≫ fX) ≫ sB))).left := fun β => by
    show DX'.comap ((G' ◁ ε' β).left ≫ Ψ.left) = _
    rw [Scheme.IdealSheafData.comap_comp, hΨD, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, (hpbβ β).w]
  have hΦf : ∀ β, (Φ β).left ≫ σ ≫ fX =
      (snd G' (Over.mk ((ε β ≫ ι ≫ σ ≫ fX) ≫ sB))).left ≫ ε β ≫ ι ≫ σ ≫ fX := fun β => by
    calc ((G' ◁ ε' β).left ≫ Ψ.left) ≫ σ ≫ fX
        = (G' ◁ ε' β).left ≫ (Ψ.left ≫ σ ≫ fX) := Category.assoc _ _ _
      _ = (G' ◁ ε' β).left ≫ ((snd G' (Over.mk ((ι ≫ σ ≫ fX) ≫ sB))).left ≫ ι ≫ σ ≫ fX) := by
          rw [hΨf]
      _ = ((G' ◁ ε' β).left ≫ (snd G' (Over.mk ((ι ≫ σ ≫ fX) ≫ sB))).left) ≫ ι ≫ σ ≫ fX :=
          (Category.assoc _ _ _).symm
      _ = ((snd G' (Over.mk ((ε β ≫ ι ≫ σ ≫ fX) ≫ sB))).left ≫ ε β) ≫ ι ≫ σ ≫ fX := by
          rw [(hpbβ β).w]
      _ = _ := Category.assoc _ _ _
  have hσβ : ∀ β, ∃ σβ : SliceChart (G' ⊗ GmO k) sB DB (σ ≫ fX) DX',
      ∀ w, w ∈ Set.range (Φ β).left.base → w ∈ Set.range σβ.ρ.left.base := by
    intro β
    obtain ⟨σβ, e1, -, -, h3, -⟩ := (SliceChart.exists_comp_and_exists_sigma (k := k) sB DB).1
      (σ ≫ fX) DX' (ε β ≫ ι ≫ σ ≫ fX) (DP₁.comap (ε β)) G'
      (GmO k) (Φ β) (hΦet β) (hΦeq β) (hΦD β) (hΦf β) (ρβ β)
    refine ⟨σβ, ?_⟩
    have hpb := Helpers_lem_tzn1_qt_normalized_blowup_action.isPullback_whiskerLeft_left_aux G'
      (ρβ β).ρ
    haveI : Surjective (G' ◁ (ρβ β).ρ).left :=
      MorphismProperty.of_isPullback (P := @Surjective) hpb.flip (hρβ β)
    haveI : IsIso (α_ G' (GmO k) (Over.mk ((ρβ β).fS ≫ sB))).hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (α_ G' (GmO k) (Over.mk ((ρβ β).fS ≫ sB))).hom))
    haveI : IsIso ((G' ⊗ GmO k) ◁ e1.hom).left :=
      inferInstanceAs (IsIso ((Over.forget _).map ((G' ⊗ GmO k) ◁ e1.hom)))
    have hA : Surjective ((G' ⊗ GmO k) ◁ e1.hom ≫
        (α_ G' (GmO k) (Over.mk ((ρβ β).fS ≫ sB))).hom ≫ G' ◁ (ρβ β).ρ).left := by
      rw [Over.comp_left, Over.comp_left]
      infer_instance
    have hσρ : σβ.ρ.left = ((G' ⊗ GmO k) ◁ e1.hom ≫
        (α_ G' (GmO k) (Over.mk ((ρβ β).fS ≫ sB))).hom ≫ G' ◁ (ρβ β).ρ).left ≫ (Φ β).left := by
      rw [h3]
      rfl
    rw [hσρ]
    exact range_subset_range_comp_of_surjective _ _
  choose σβ hσβ using hσβ
  have hcover : ∀ w : X', ∃ β, w ∈ Set.range (σβ β).ρ.left.base := by
    intro w
    obtain ⟨z, hz⟩ := (surjective_iff Ψ.left).1 hΨsurj w
    obtain ⟨β, o, ho⟩ := hcov ((snd G' (Over.mk ((ι ≫ σ ≫ fX) ≫ sB))).left z)
    obtain ⟨a, ha1, ha2⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := (snd G' (Over.mk ((ι ≫ σ ≫ fX) ≫ sB))).left) (g := ε β) z o ho.symm
    refine ⟨β, hσβ β w ⟨(hpbβ β).isoPullback.inv a, ?_⟩⟩
    have h1 : (G' ◁ ε' β).left ((hpbβ β).isoPullback.inv a) = z := by
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
      exact ha1
    show Ψ.left ((G' ◁ ε' β).left ((hpbβ β).isoPullback.inv a)) = w
    rw [h1]
    exact hz
  obtain ⟨σ', -, -, -, -, -, hs⟩ :=
    (SliceChart.exists_comp_and_exists_sigma (k := k) sB DB).2 (σ ≫ fX) DX' (G' ⊗ GmO k) σβ hcover
  exact ⟨σ', hs⟩

private theorem assocO {S : Scheme.{u}} {W X Y Z : Over S} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ g ≫ h := Category.assoc f g h

private theorem pi_equivariant {k : Type u} [Field k] (n : ℕ)
    (P : Over (Spec (.of k))) [ModObj ((torusMon k n).X ⊗ GmO k) P]
    (Y : Over (Spec (.of k)))
    (σo : P ⟶ (torusMon k n).X ⊗ Y)
    (e4 : ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := P) ≫ σo =
      (fst (torusMon k n).X (GmO k) ⊗ₘ σo) ≫
        (α_ (torusMon k n).X (torusMon k n).X Y).inv ≫ MonObj.mul ▷ Y) :
    ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := P) ≫
        (σo ≫ fst (torusMon k n).X Y) =
      lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ (σo ≫ fst (torusMon k n).X Y)) ≫
        MonObj.mul (X := (torusMon k n).X) := by
  rw [← Category.assoc, e4]
  have key : (fst (torusMon k n).X (GmO k) ⊗ₘ σo) ≫
      (α_ (torusMon k n).X (torusMon k n).X Y).inv ≫ fst ((torusMon k n).X ⊗ (torusMon k n).X) Y =
      lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ σo ≫ fst (torusMon k n).X Y) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  calc _ = ((fst (torusMon k n).X (GmO k) ⊗ₘ σo) ≫
      (α_ (torusMon k n).X (torusMon k n).X Y).inv ≫ fst ((torusMon k n).X ⊗ (torusMon k n).X) Y) ≫
        MonObj.mul (X := (torusMon k n).X) := by simp
    _ = _ := by rw [key]

/-- Splitting stage: the fibre `P₁` over `1` of the equivariant map `P → T_n`, with the isomorphism
`T_n × P₁ ≅ P` composed with the étale surjective equivariant map `P → X'`. -/
private theorem psi_stage {k : Type u} [Field k] [CharZero k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (n : ℕ)
    {P X' : Scheme.{u}} {fP : P ⟶ B} {DP : P.IdealSheafData}
    [actP : ModObj ((torusMon k n).X ⊗ GmO k) (Over.mk (fP ≫ sB))]
    (hP : IsLogSmoothOver sB DB fP DP)
    (hact : IsLogAction ((torusMon k n).X ⊗ GmO k) sB fP DP)
    (Y : Over (Spec (.of k)))
    (σo : Over.mk (fP ≫ sB) ⟶ (torusMon k n).X ⊗ Y)
    (e4 : ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fP ≫ sB)) ≫ σo =
      (fst (torusMon k n).X (GmO k) ⊗ₘ σo) ≫
        (α_ (torusMon k n).X (torusMon k n).X Y).inv ≫ MonObj.mul ▷ Y)
    {fX' : X' ⟶ B} [actG : ModObj (GmO k) (Over.mk (fX' ≫ sB))]
    [act' : ModObj ((torusMon k n).X ⊗ GmO k) (Over.mk (fX' ≫ sB))]
    (hrestr : ModObj.smul (M := GmO k) (X := Over.mk (fX' ≫ sB)) =
      (lift (toUnit (GmO k) ≫ MonObj.one) (𝟙 (GmO k)) ▷ Over.mk (fX' ≫ sB)) ≫
        ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fX' ≫ sB)))
    {DX' : X'.IdealSheafData}
    (ρo : Over.mk (fP ≫ sB) ⟶ Over.mk (fX' ≫ sB)) (hρcomp : ρo.left ≫ fX' = fP)
    (hρD : DP = DX'.comap ρo.left) (hρet : Etale ρo.left) (hρsurj : Surjective ρo.left)
    (e3 : ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fP ≫ sB)) ≫ ρo =
      ((torusMon k n).X ⊗ GmO k) ◁ ρo ≫
        ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fX' ≫ sB))) :
    ∃ (P₁ : Scheme.{u}) (ι : P₁ ⟶ X') (DP₁ : P₁.IdealSheafData)
      (actP₁ : ModObj (GmO k) (Over.mk ((ι ≫ fX') ≫ sB)))
      (Ψ : (torusMon k n).X ⊗ Over.mk ((ι ≫ fX') ≫ sB) ⟶ Over.mk (fX' ≫ sB)),
      IsLogSmoothOver sB DB (ι ≫ fX') DP₁ ∧
      IsLogAction (GmO k) sB (ι ≫ fX') DP₁ ∧
      Etale Ψ.left ∧ Surjective Ψ.left ∧
      (tensorμ (torusMon k n).X (GmO k) (torusMon k n).X (Over.mk ((ι ≫ fX') ≫ sB)) ≫
        (MonObj.mul (X := (torusMon k n).X) ⊗ₘ
          ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ fX') ≫ sB))) ≫ Ψ =
        ((torusMon k n).X ⊗ GmO k) ◁ Ψ ≫
          ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fX' ≫ sB))) ∧
      DX'.comap Ψ.left =
        DP₁.comap (snd (torusMon k n).X (Over.mk ((ι ≫ fX') ≫ sB))).left ∧
      Ψ.left ≫ fX' = (snd (torusMon k n).X (Over.mk ((ι ≫ fX') ≫ sB))).left ≫ ι ≫ fX' ∧
      ((GmO k ◁ Over.homMk (U := Over.mk ((ι ≫ fX') ≫ sB)) (V := Over.mk (fX' ≫ sB)) ι) ≫
        ModObj.smul (M := GmO k) (X := Over.mk (fX' ≫ sB)) =
      ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ fX') ≫ sB)) ≫
        Over.homMk (U := Over.mk ((ι ≫ fX') ≫ sB)) (V := Over.mk (fX' ≫ sB)) ι) := by
  classical
  letI actP' : ModObj ((torusMon k n ⊗ Mon.mk (GmO k)).X) (Over.mk (fP ≫ sB)) := actP
  have hπ := pi_equivariant n (Over.mk (fP ≫ sB)) Y σo e4
  let π : Over.mk (fP ≫ sB) ⟶ (torusMon k n).X := σo ≫ fst (torusMon k n).X Y
  let Q : Over (Spec (.of k)) := Limits.pullback π (MonObj.one (X := (torusMon k n).X))
  let i₀ : Q ⟶ Over.mk (fP ≫ sB) := Limits.pullback.fst π (MonObj.one (X := (torusMon k n).X))
  let ι : Q.left ⟶ X' := i₀.left ≫ ρo.left
  have hQ : (ι ≫ fX') ≫ sB = Q.hom := by
    have h1 := Over.w i₀
    simp only [Over.mk_hom] at h1
    rw [← h1]
    simp only [ι, Category.assoc, hρcomp]
  let e : Over.mk ((ι ≫ fX') ≫ sB) ≅ Q := Over.isoMk (Iso.refl _) (by simpa using hQ.symm)
  let i : Over.mk ((ι ≫ fX') ≫ sB) ⟶ Over.mk (fP ≫ sB) := e.hom ≫ i₀
  have hi : IsPullback i (toUnit _) π (MonObj.one (X := (torusMon k n).X)) := by
    refine (IsPullback.of_hasPullback π (MonObj.one (X := (torusMon k n).X))).of_iso e.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp [i]; rfl
    · exact toUnit_unique _ _
    · simp
    · simp
  have hfP₁ : ι ≫ fX' = i.left ≫ fP := by
    simp [i, ι, hρcomp, e]
  let a : (torusMon k n).X ⊗ Over.mk ((ι ≫ fX') ≫ sB) ⟶ Over.mk (fP ≫ sB) :=
    lift (lift (fst _ _) (toUnit _ ≫ MonObj.one (X := GmO k))) (snd _ _ ≫ i) ≫
      ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fP ≫ sB))
  obtain ⟨hlogP₁, hiso, hD, hf, actP₁, hlog, hγ₁, hequiv⟩ :=
    IsLogSmoothOver.isLogSmoothOver_fibre_one_torus (T'' := Mon.mk (GmO k)) hP hact π hπ i hi
      hfP₁ rfl a rfl
  haveI := hiso
  have hμγ : tensorμ (torusMon k n).X (GmO k) (torusMon k n).X (Over.mk ((ι ≫ fX') ≫ sB)) ≫
      (MonObj.mul (X := (torusMon k n).X) ⊗ₘ
        ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ fX') ≫ sB))) =
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ MonObj.mul (X := (torusMon k n).X))
        (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫
          ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ fX') ≫ sB))) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hhm : Over.homMk (U := Over.mk ((ι ≫ fX') ≫ sB)) (V := Over.mk (fX' ≫ sB)) ι =
      i ≫ ρo := Over.OverMorphism.ext (by simp [i, ι, e])
  have hΨeq : tensorμ (torusMon k n).X (GmO k) (torusMon k n).X (Over.mk ((ι ≫ fX') ≫ sB)) ≫
      (MonObj.mul (X := (torusMon k n).X) ⊗ₘ
        ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ fX') ≫ sB))) ≫ (a ≫ ρo) =
      ((torusMon k n).X ⊗ GmO k) ◁ (a ≫ ρo) ≫
        ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fX' ≫ sB)) := by
    have h1 : tensorμ (torusMon k n).X (GmO k) (torusMon k n).X (Over.mk ((ι ≫ fX') ≫ sB)) ≫
        (MonObj.mul (X := (torusMon k n).X) ⊗ₘ
          ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ fX') ≫ sB))) ≫ a =
        ((torusMon k n).X ⊗ GmO k) ◁ a ≫
          ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fP ≫ sB)) := by
      rw [← assocO, hμγ]
      exact hequiv.symm
    calc _ = (tensorμ (torusMon k n).X (GmO k) (torusMon k n).X (Over.mk ((ι ≫ fX') ≫ sB)) ≫
        (MonObj.mul (X := (torusMon k n).X) ⊗ₘ
          ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ fX') ≫ sB))) ≫ a) ≫ ρo := by
          simp only [assocO]
      _ = (((torusMon k n).X ⊗ GmO k) ◁ a ≫
          ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fP ≫ sB))) ≫ ρo := by
          rw [h1]
      _ = _ := by
          rw [assocO, e3]
          simp only [MonoidalCategory.whiskerLeft_comp, assocO]
  have hΨD : DX'.comap (a ≫ ρo).left =
      (DP.comap i.left).radical.comap (snd (torusMon k n).X (Over.mk ((ι ≫ fX') ≫ sB))).left := by
    show DX'.comap (a.left ≫ ρo.left) = _
    rw [Scheme.IdealSheafData.comap_comp, ← hρD]
    exact hD
  have hΨf : (a ≫ ρo).left ≫ fX' =
      (snd (torusMon k n).X (Over.mk ((ι ≫ fX') ≫ sB))).left ≫ ι ≫ fX' := by
    calc (a.left ≫ ρo.left) ≫ fX' = a.left ≫ ρo.left ≫ fX' := Category.assoc _ _ _
      _ = a.left ≫ fP := by rw [hρcomp]
      _ = _ := hf
  have hι : (GmO k ◁ Over.homMk (U := Over.mk ((ι ≫ fX') ≫ sB)) (V := Over.mk (fX' ≫ sB)) ι) ≫
        ModObj.smul (M := GmO k) (X := Over.mk (fX' ≫ sB)) =
      ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ fX') ≫ sB)) ≫
        Over.homMk (U := Over.mk ((ι ≫ fX') ≫ sB)) (V := Over.mk (fX' ≫ sB)) ι := by
    have hw : (GmO k ◁ i) ≫ (lift (toUnit (GmO k) ≫ MonObj.one (X := (torusMon k n).X))
          (𝟙 (GmO k)) ▷ Over.mk (fP ≫ sB)) =
        lift (lift (toUnit _ ≫ MonObj.one (X := (torusMon k n).X))
          (fst (GmO k) (Over.mk ((ι ≫ fX') ≫ sB)))) (snd _ _ ≫ i) := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp
      · simp
    rw [hhm, MonoidalCategory.whiskerLeft_comp, assocO, hrestr]
    calc (GmO k ◁ i) ≫ (GmO k ◁ ρo) ≫ (lift (toUnit (GmO k) ≫ MonObj.one
            (X := (torusMon k n).X)) (𝟙 (GmO k)) ▷ Over.mk (fX' ≫ sB)) ≫
            ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fX' ≫ sB))
        = (GmO k ◁ i) ≫ (lift (toUnit (GmO k) ≫ MonObj.one (X := (torusMon k n).X))
            (𝟙 (GmO k)) ▷ Over.mk (fP ≫ sB)) ≫ ((torusMon k n).X ⊗ GmO k) ◁ ρo ≫
            ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fX' ≫ sB)) := by
          rw [← assocO (GmO k ◁ ρo), MonoidalCategory.whisker_exchange]
          simp only [assocO]
      _ = (GmO k ◁ i) ≫ (lift (toUnit (GmO k) ≫ MonObj.one (X := (torusMon k n).X))
            (𝟙 (GmO k)) ▷ Over.mk (fP ≫ sB)) ≫
            ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fP ≫ sB)) ≫ ρo := by
          rw [e3]
      _ = (lift (lift (toUnit _ ≫ MonObj.one (X := (torusMon k n).X))
          (fst (GmO k) (Over.mk ((ι ≫ fX') ≫ sB)))) (snd _ _ ≫ i) ≫
            ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk (fP ≫ sB))) ≫ ρo := by
          rw [← assocO, ← hw]
          simp only [assocO]
      _ = (ModObj.smul (M := GmO k) (X := Over.mk ((ι ≫ fX') ≫ sB)) ≫ i) ≫ ρo := by
          rw [hγ₁]
      _ = _ := by rw [assocO]
  clear hequiv hμγ hD hf hhm
  refine ⟨Q.left, ι, (DP.comap i.left).radical, actP₁, a ≫ ρo, hlogP₁, hlog, ?_, ?_, hΨeq, hΨD,
    hΨf, hι⟩
  · show Etale (a.left ≫ ρo.left)
    haveI := hρet
    infer_instance
  · show Surjective (a.left ≫ ρo.left)
    haveI := hρsurj
    infer_instance

/-- The induction step: pull the cobordant blow-up back along the surjective slice chart of the
previous stage, split off the torus, and apply the last stage. -/
private theorem step_aux {k : Type u} [Field k] [CharZero k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData} [act : ModObj (torusMon k n).X (Over.mk (fX ≫ sB))]
    (K : X.IdealSheafData) (d : ℕ) (hK : IsToroidalCentre sB DB fX DX K d)
    (comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (comap_wsi : ∀ e : ℤ, (weightedSectionIdeal K d e).comap act.smul.left =
      (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fX ≫ sB))).left)
    {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (act' : ModObj (torusMon k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB)))
    (hCB : ∃ _ : ModObj (GmO k) (Over.mk (σ ≫ fX ≫ sB)),
        ModObj.smul (M := GmO k) (X := Over.mk (σ ≫ fX ≫ sB)) =
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
        IsCobordantBlowup (fX ≫ sB) K d σ s)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ (GmO k) ⊗ₘ Over.homMk σ) ≫ act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ (GmO k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s)
    (hX' : IsLogSmoothOver sB DB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical)
    (hact' : IsLogAction (torusMon k (n + 1)).X sB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical)
    (ih : ∃ c : SliceChart (torusMon k n).X sB DB fX DX, Surjective c.ρ.left) :
    ∃ c : @SliceChart k _ B X' (torusMon k (n + 1)).X _ sB DB (σ ≫ fX) act'
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical,
      Surjective c.ρ.left := by
  classical
  letI : GrpObj (torusMon k n).X := torusGrp k n
  haveI : Smooth (torusMon k n).X.hom := smooth_torusMon k n
  obtain ⟨c, hcsurj⟩ := ih
  obtain ⟨actG, restrict_smul, hσ⟩ := hCB
  have hpb : IsPullback (Limits.pullback.fst σ c.ρ.left) (Limits.pullback.snd σ c.ρ.left) σ
      c.ρ.left := IsPullback.of_hasPullback _ _
  obtain ⟨instG, actP, -, -, -, -, -, -, hCBP, hrestr, e4l, hs3, hlogact, hbd', e3l, hρet, hρcomp,
    hρsurj⟩ := SliceChart.exists_cobordantBlowup_pullback (torusMon k n).X hK comap_K comap_wsi hσ
      act' restrict_smul smul_comp_σ smul_s c hpb
  clear hs3 hCBP
  haveI := hρet
  letI act'' : ModObj ((torusMon k n).X ⊗ GmO k) (Over.mk ((σ ≫ fX) ≫ sB)) := act'
  have hρD' : ((DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
      (Limits.pullback.fst σ c.ρ.left)).radical =
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
        (Limits.pullback.fst σ c.ρ.left) := by
    haveI := hX'.isReduced
    exact radical_comap_eq_comap_of_smooth' _ _
  have hP := hX'.comp_of_smooth (Limits.pullback.fst σ c.ρ.left)
  rw [hρD', hρcomp, ← hbd'] at hP
  let σo : Over.mk ((Limits.pullback.snd σ c.ρ.left ≫ (snd (torusMon k n).X
      (Over.mk (c.fS ≫ sB))).left ≫ c.fS) ≫ sB) ⟶ (torusMon k n).X ⊗ Over.mk (c.fS ≫ sB) :=
    Over.homMk (Limits.pullback.snd σ c.ρ.left) (by simp [Limits.pullback.condition])
  have e4 : ModObj.smul (M := (torusMon k n).X ⊗ GmO k) (X := Over.mk ((Limits.pullback.snd σ
      c.ρ.left ≫ (snd (torusMon k n).X (Over.mk (c.fS ≫ sB))).left ≫ c.fS) ≫ sB)) ≫ σo =
      (fst (torusMon k n).X (GmO k) ⊗ₘ σo) ≫
        (α_ (torusMon k n).X (torusMon k n).X (Over.mk (c.fS ≫ sB))).inv ≫
          MonObj.mul ▷ Over.mk (c.fS ≫ sB) := Over.OverMorphism.ext e4l
  letI actG' : ModObj (GmO k) (Over.mk ((σ ≫ fX) ≫ sB)) := actG
  let ρo : Over.mk ((Limits.pullback.snd σ c.ρ.left ≫ (snd (torusMon k n).X
      (Over.mk (c.fS ≫ sB))).left ≫ c.fS) ≫ sB) ⟶ Over.mk ((σ ≫ fX) ≫ sB) :=
    Over.homMk (Limits.pullback.fst σ c.ρ.left) (by
      have := congrArg (· ≫ sB) hρcomp
      simpa using this)
  obtain ⟨P₁, ι, DP₁, actP₁, Ψ, hP₁, hact₁, hΨet, hΨsurj, hΨeq, hΨD, hΨf, hι⟩ :=
    psi_stage n hP hlogact (Over.mk (c.fS ≫ sB)) σo e4 restrict_smul ρo hρcomp hbd' hρet
      (hρsurj hcsurj) (Over.OverMorphism.ext e3l)
  exact chart_stage (torusMon k n).X hσ ι hP₁ hact₁ Ψ hΨet hΨsurj hΨeq hΨD hΨf hι

end SliceExistsAux

/-- **Stages of cobordant sequences have surjective slice charts.** Let `S` be a cobordant
sequence of length `n` on the log smooth `B`-scheme `(W, D_W, f)`, over a field of characteristic
zero, ending at `(X, D_X, f_X)` with the action `act` of the torus `T_n = 𝔾ₘⁿ`. Then `(X, T_n)` has
a slice chart `c : T_n × c.S → X` whose underlying morphism of schemes is surjective. -/
@[mmp "lem_tzn1_al_slices_exist"]
public theorem CobordantSequence.exists_sliceChart_surjective
    {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    ∃ c : @SliceChart k _ B X
        (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
        _ sB DB fX act DX,
      Surjective c.ρ.left := by
  induction S with
  | nil hW =>
    refine ⟨@SliceChart.mk k _ B W _ _ sB DB f (ModObj.instTensorUnit _) DW W f DW hW
      (λ_ (Over.mk (f ≫ sB))).hom ?_ ?_ ?_ ?_, ?_⟩
    · haveI : IsIso (λ_ (Over.mk (f ≫ sB))).hom.left :=
        inferInstanceAs (IsIso ((Over.forget _).map (λ_ (Over.mk (f ≫ sB))).hom))
      infer_instance
    · simp [ModObj.instTensorUnit]
    · rw [← leftUnitor_hom]
    · rw [← leftUnitor_hom]
    · haveI : IsIso (λ_ (Over.mk (f ≫ sB))).hom.left :=
        inferInstanceAs (IsIso ((Over.forget _).map (λ_ (Over.mk (f ≫ sB))).hom))
      infer_instance
  | @snoc n X fX DX act s₀ S K d hK comap_K comap_wsi X' σ s act' hCB smul_comp_σ smul_s hX' hact' ih =>
    letI := act
    exact step_aux K d hK comap_K comap_wsi σ s act' hCB smul_comp_σ smul_s hX' hact' ih

end MMP

end
