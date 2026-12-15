module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.PullbackComparison
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.TorusDecompositionProduct
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.FullStableIdeal
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# The comparison of the reduced and the full pullback at a kept index

Let `S` be a cobordant sequence on a log smooth `B`-scheme `(W, D_W, f)` ending at `X = W_i`, let
`g : Y → W` be smooth, and let `S'` be a cobordant sequence on `(Y, g⁻¹(D_W)_red, g ≫ f)` ending at
`Z = Y^{(i)}` with a morphism `h : Z → X`. Let `P = Y ×_W X`. Suppose `(κ, δ, α)` is a comparison
with `e` free factors between `(S', h)` and `P` (`CobordantSequence.PullbackComparison`).

Extend `S` by the cobordant blow-up `σ : X' → X` along a `T_i`-stable centre `K^{1/d}`, with
exceptional coordinate `s`. Extend `S'` by the cobordant blow-up `σ' : Z' → Z` along
`(K 𝒪_Z)^{1/d}`, with exceptional coordinate `s'`; this is the step
`CobordantSequence.IsReducedPullback.keep` of a reduced pullback at a kept index `i`. Let
`h' : Z' → X'` lie over `h` and satisfy `h'^* s = s'`, and let `P' = Y ×_W X'`. Then there is a
comparison with the same number `e` of free factors between `(S'.snoc …, h')` and `P'`, namely
`(κ × id, (δ, 1), α')`, where `α' = (α ∘ (σ' × id), (z, u) ↦ (δ(u), 1) · h'(z))`.

## Main results

* `CobordantSequence.PullbackComparison.nonempty_snoc_snoc`: a comparison with `e` free factors at
  stage `i` gives one with `e` free factors at stage `i + 1` when `i` is kept.

## Implementation notes

* A kept index is described by the data of the two extensions `CobordantSequence.snoc`: the
  extension of `S` by the centre `(K, d)`, and the extension of `S'` by `(K.comap h, d)`. The
  conditions of `CobordantSequence.IsReducedPullback.keep` at `i` (centre, stability of `K 𝒪_Z` and
  of its ideals of sections, lifted action) are fields of the second extension. The next morphism
  `h'` is described by `h' ≫ σ = σ' ≫ h` and `h'^* s = s'`, as in that constructor.
* The proof does not use that the earlier stages come from a reduced pullback, nor that
  `K 𝒪_Z ≠ 𝒪_Z`. Neither is assumed, so the result applies to any comparison at stage `i`.
* The fibre product `P' = Y ×_W X'` is any pullback square of `σ ≫ (X ⟶ W)` and `g`. Here
  `X ⟶ W` is the composite of the blow-ups of `S`, so `σ ≫ (X ⟶ W)` is the composite of the
  blow-ups of the extended sequence.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The torus `𝔾ₘ = Spec k[T, T⁻¹]` over `Spec k`. -/
private noncomputable abbrev gmK (k : Type u) [Field k] : Over (Spec (.of k)) :=
  (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))

/-- The torus `T_n = 𝔾ₘ^n` of a cobordant sequence. -/
private noncomputable abbrev torK (k : Type u) [Field k] (n : ℕ) : Mon (Over (Spec (.of k))) :=
  Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
    (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n

private theorem smooth_laurent_keep (k : Type u) [Field k] : Algebra.Smooth k k[T;T⁻¹] := by
  haveI : Algebra.Smooth k (MvPolynomial PUnit.{u+1} k) := inferInstance
  haveI : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv k)
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) k[T;T⁻¹] := inferInstance
  haveI : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

private lemma smooth_gmK_keep {k : Type u} [Field k] : Smooth (gmK k).hom := by
  haveI := smooth_laurent_keep k
  show Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this

private lemma smooth_tensor_hom_keep {S : Scheme.{u}} (A B : Over S) [Smooth A.hom]
    [Smooth B.hom] : Smooth (A ⊗ B).hom := by
  have : (A ⊗ B).hom = (fst A B).left ≫ A.hom := (Over.w (fst A B)).symm
  rw [this, Over.fst_left]
  infer_instance

private lemma smooth_torus_keep {k : Type u} [Field k] (e : ℕ) : Smooth (torK k e).X.hom := by
  induction e with
  | zero =>
    show Smooth (𝟙 (Spec (.of k)))
    infer_instance
  | succ e ih =>
    haveI := ih
    haveI := smooth_gmK_keep (k := k)
    exact smooth_tensor_hom_keep (torK k e).X (gmK k)

private lemma smooth_fst_left_keep {S : Scheme.{u}} (A B : Over S) [Smooth B.hom] :
    Smooth (fst A B).left := by
  rw [Over.fst_left]
  infer_instance

private lemma isPullback_tensor_keep {S : Scheme.{u}} (A B : Over S) :
    IsPullback (fst A B).left (snd A B).left A.hom B.hom :=
  IsPullback.of_hasPullback A.hom B.hom

private lemma isPullback_whiskerRight_left_keep {S : Scheme.{u}} {Q X : Over S} (j : Q ⟶ X)
    (G : Over S) : IsPullback (j ▷ G).left (fst Q G).left (fst X G).left j.left := by
  refine IsPullback.of_right (h₁₂ := (snd X G).left) (v₁₃ := G.hom) (h₂₂ := X.hom) ?_ ?_
    (isPullback_tensor_keep X G).flip
  · have h1 : (j ▷ G).left ≫ (snd X G).left = (snd Q G).left :=
      congrArg Over.Hom.left (whiskerRight_snd j G)
    rw [h1, Over.w j]
    exact (isPullback_tensor_keep Q G).flip
  · exact congrArg Over.Hom.left (whiskerRight_fst j G)

/-- Being a cobordant blow-up is invariant under equalities of the structure morphism and of the
centre. -/
private lemma isCobordantBlowup_congr {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p p' : W ⟶ Spec (.of k)} (hp : p = p') {K K' : W.IdealSheafData} (hK : K = K') {d : ℕ}
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (h : IsCobordantBlowup p K d σ s) :
    ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p')),
      IsCobordantBlowup p' K' d σ s := by
  subst hp hK
  exact ⟨inferInstance, h⟩

/-- A morphism from a cobordant blow-up of `P` along `K 𝒪_P` to the base change of a cobordant
blow-up of `X` along `K`, compatible with the projections and the exceptional coordinates, is an
isomorphism. -/
private lemma isIso_of_isCobordantBlowup_of_isPullback {k : Type u} [Field k]
    {B X X' P P' N : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {fX : X ⟶ B} {K : X.IdealSheafData}
    {d : ℕ} (hd : 0 < d) {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ fX ≫ sB))]
    (hσ : IsCobordantBlowup (fX ≫ sB) K d σ s)
    (q : P ⟶ X) [Smooth q] {q' : P' ⟶ X'} {m : P' ⟶ P} (hpb : IsPullback q' m σ q)
    {τ : N ⟶ P} {s₁ : Γ(N, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (τ ≫ (q ≫ fX) ≫ sB))]
    (hτ : IsCobordantBlowup ((q ≫ fX) ≫ sB) (K.comap q) d τ s₁)
    (a : N ⟶ P') (ha : a ≫ m = τ) (has : a.appTop (q'.appTop s) = s₁) : IsIso a := by
  obtain ⟨inst, -, hblow, -⟩ := IsCobordantBlowup.of_isPullback_of_smooth (DW := K) hd hσ q hpb
  exact IsCobordantBlowup.isIso_of_comp hτ hblow ha has

/-- **The next stage map is equivariant** for the lifted actions on the cobordant blow-ups. -/
private theorem smul_comp_eq_keep {k : Type u} [Field k]
    {X Z X' Z' : Scheme.{u}} {pX : X ⟶ Spec (.of k)} {pZ : Z ⟶ Spec (.of k)}
    {G G' : Over (Spec (.of k))} [MonObj G] [MonObj G'] (κ : G' ⟶ G)
    (actX : ModObj G (Over.mk pX)) (actZ : ModObj G' (Over.mk pZ))
    (h : Over.mk pZ ⟶ Over.mk pX) (hh : actZ.smul ≫ h = (κ ⊗ₘ h) ≫ actX.smul)
    {K : X.IdealSheafData} {d : ℕ} {σ : X' ⟶ X} {s : Γ(X', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))]
    (hσ : IsCobordantBlowup pX K d σ s)
    (actX' : ModObj (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)))
    (hσX' : actX'.smul.left ≫ σ =
      ((fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        actX.smul).left)
    (hsX' : actX'.smul.left.appTop s =
      (fst _ _ ≫ snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ ≫ pX))).left.appTop s)
    {K' : Z.IdealSheafData} {d' : ℕ} {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))]
    (hσ' : IsCobordantBlowup pZ K' d' σ' s')
    (actZ' : ModObj (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)))
    (hσZ' : actZ'.smul.left ≫ σ' =
      ((fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
        actZ.smul).left)
    (hsZ' : actZ'.smul.left.appTop s' =
      (fst _ _ ≫ snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk (σ' ≫ pZ))).left.appTop s')
    (h' : Over.mk (σ' ≫ pZ) ⟶ Over.mk (σ ≫ pX)) (hσh : h'.left ≫ σ = σ' ≫ h.left)
    (hs : h'.left.appTop s = s') :
    actZ'.smul ≫ h' =
      (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫ actX'.smul := by
  have hmor : Over.homMk (U := Over.mk (σ' ≫ pZ)) (V := Over.mk pZ) σ' (by simp) ≫ h =
      h' ≫ Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp) := by
    ext
    simp [hσh]
  have hsq : (fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
        Over.homMk (U := Over.mk (σ' ≫ pZ)) (V := Over.mk pZ) σ' (by simp)) ≫ (κ ⊗ₘ h) =
      (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
        (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp)) := by
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hmor]
    simp
  have hσeq : (actZ'.smul ≫ h').left ≫ σ =
      ((κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫ actX'.smul).left ≫ σ := by
    have e1 : actZ'.smul.left ≫ h'.left ≫ σ =
        ((fst G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
          Over.homMk (U := Over.mk (σ' ≫ pZ)) (V := Over.mk pZ) σ' (by simp)) ≫
          (κ ⊗ₘ h) ≫ actX.smul).left := by
      rw [hσh, ← Category.assoc, hσZ', ← Over.comp_left, Category.assoc, hh]
    have e2 : (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left ≫
        actX'.smul.left ≫ σ =
        ((κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
          (fst G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ
            Over.homMk (U := Over.mk (σ ≫ pX)) (V := Over.mk pX) σ (by simp)) ≫
          actX.smul).left := by
      rw [hσX']
      simp only [Over.comp_left]
    rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc, e1, e2, ← Category.assoc,
      hsq, Category.assoc]
  have e3 : (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
      fst (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫
        snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) =
      fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) := by
    simp
  have e4 : (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h') ≫
      snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) =
      snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫ h' := by
    simp
  have a3 : ∀ x, (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left.appTop
      ((fst (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX)) ≫
        snd G ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop x) =
      (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop x := by
    intro x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, e3]
  have a4 : ∀ x, (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left.appTop
      ((snd (G ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ pX))).left.appTop x) =
      (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left.appTop
        (h'.left.appTop x) := by
    intro x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← Over.comp_left, e4,
      Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  have hf1 : (actZ'.smul.left ≫ h'.left).appTop s =
      (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left.appTop
          s' := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hs, hsZ']
  have hf2 : ((κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left ≫
      actX'.smul.left).appTop s =
      (fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left.appTop
          s' := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hsX', map_mul]
    refine congrArg₂ (· * ·) (a3 _) ?_
    rw [a4, hs]
  haveI : Flat (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
      (Over.mk (σ' ≫ pZ))).left := by
    rw [Over.snd_left]
    infer_instance
  have hreg : ∀ O : ((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
      Over.mk (σ' ≫ pZ)).left.Opens,
      ((actZ'.smul.left ≫ h'.left).appTop s |_ O) ∈ nonZeroDivisors _ := by
    intro O
    rw [hf1]
    have h1 := hσ'.appLE_mem_nonZeroDivisors
      (snd (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ' ≫ pZ))).left O
    have h2 : IsUnit ((fst (G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ pZ)) ≫
        snd G' ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) |_ O) := by
      refine IsUnit.map (((_ : Scheme).presheaf.map (homOfLE le_top).op).hom) ?_
      refine IsUnit.map _ (IsUnit.map _ (isUnit_T (-1)))
    have e : ∀ a b : Γ(((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
        Over.mk (σ' ≫ pZ)).left, ⊤), ((a * b) |_ O) = (a |_ O) * (b |_ O) := fun a b =>
      map_mul (((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
        Over.mk (σ' ≫ pZ)).left.presheaf.map (homOfLE le_top).op).hom a b
    rw [e]
    exact mul_mem (h2.mem_nonZeroDivisors) h1
  have hreg' : ∀ O : ((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
      Over.mk (σ' ≫ pZ)).left.Opens,
      IsSMulRegular Γ(((G' ⊗ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗
        Over.mk (σ' ≫ pZ)).left, O) ((actZ'.smul.left ≫ h'.left).appTop s |_ O) := by
    intro O x y hxy
    simp only [smul_eq_mul] at hxy
    have := (mem_nonZeroDivisors_iff.mp (hreg O)).1 (x - y)
      (by rw [mul_sub, hxy, sub_self])
    exact sub_eq_zero.mp this
  exact Over.OverMorphism.ext
    (hσ.hom_ext_of_isSMulRegular (f₁ := actZ'.smul.left ≫ h'.left)
      (f₂ := (κ ▷ (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)) ⊗ₘ h').left ≫ actX'.smul.left)
      hσeq (hf1.trans hf2.symm) hreg')

private lemma appTop_specMap_inv_keep {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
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
private lemma one_appTop_chi_keep {k : Type u} [Field k] (W : Over (Spec (.of k))) :
    (toUnit W ≫ MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
  have h1 : (MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) = 1 := by
    have : (MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left =
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k k[T;T⁻¹]).toRingHom) :=
      one_spec_asOver_spec_left
    rw [this]
    erw [appTop_specMap_inv_keep]
    simp
  have h2 : (toUnit W ≫ MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
      ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) =
     (toUnit W).left.appTop ((MonObj.one (X := (Spec (.of k[T;T⁻¹])).asOver
      (Spec (.of k)))).left.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1)))) := rfl
  rw [h2, h1, map_one]

private lemma lift_smul_comp_keep {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {T G Z' Z E X' X : C} (smul' : (T ⊗ G) ⊗ X' ⟶ X') (smul : T ⊗ X ⟶ X) (σO : X' ⟶ X)
    (hsm : smul' ≫ σO = (fst T G ⊗ₘ σO) ≫ smul) (δ : E ⟶ T) (ε : E ⟶ G)
    (h'O : Z' ⟶ X') (hO : Z ⟶ X) (σ'O : Z' ⟶ Z) (e_h : h'O ≫ σO = σ'O ≫ hO) :
    lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O) ≫ smul' ≫ σO =
      (σ'O ▷ E) ≫ lift (snd Z E ≫ δ) (fst Z E ≫ hO) ≫ smul := by
  rw [hsm, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp
    rw [e_h]

private lemma appTop_lift_smul_keep {S : Scheme.{u}} {T G Z' X' E : Over S}
    (smul' : (T ⊗ G) ⊗ X' ⟶ X') (χ : Γ(G.left, ⊤)) (s : Γ(X'.left, ⊤))
    (hsmul : smul'.left.appTop s =
      (fst (T ⊗ G) X' ≫ snd T G).left.appTop χ * (snd (T ⊗ G) X').left.appTop s)
    (δ : E ⟶ T) (ε : E ⟶ G) (hε : ε.left.appTop χ = 1) (h'O : Z' ⟶ X') :
    (lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O) ≫ smul').left.appTop s =
      (fst Z' E).left.appTop (h'O.left.appTop s) := by
  have h1 : (lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O) ≫ smul').left.appTop s =
      (lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O)).left.appTop (smul'.left.appTop s) := rfl
  rw [h1, hsmul, map_mul]
  have h2 : (lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O)).left.appTop
      ((fst (T ⊗ G) X' ≫ snd T G).left.appTop χ) = 1 := by
    have : (lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O)).left.appTop
      ((fst (T ⊗ G) X' ≫ snd T G).left.appTop χ) =
      (lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O) ≫ fst (T ⊗ G) X' ≫ snd T G).left.appTop χ := rfl
    rw [this, lift_fst_assoc, Category.assoc, lift_snd]
    have h3 : (snd Z' E ≫ ε).left.appTop χ = (snd Z' E).left.appTop (ε.left.appTop χ) := rfl
    rw [h3, hε, map_one]
  have h4 : (lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O)).left.appTop
      ((snd (T ⊗ G) X').left.appTop s) = (fst Z' E).left.appTop (h'O.left.appTop s) := by
    have : (lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O)).left.appTop
      ((snd (T ⊗ G) X').left.appTop s) =
      (lift (snd Z' E ≫ lift δ ε) (fst Z' E ≫ h'O) ≫ snd (T ⊗ G) X').left.appTop s := rfl
    rw [this, lift_snd]
    rfl
  rw [h2, h4, one_mul]

/-- The support of an intersection of ideal sheaves is the union of the supports. -/
private theorem mem_support_inf_iff_keep {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    x ∈ (I ⊓ J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  have h1 := fun K : X.IdealSheafData =>
    Scheme.IdealSheafData.mem_support_iff_of_mem (I := K) (U := ⟨U, hU⟩) hxU
  rw [h1, h1, h1, Scheme.IdealSheafData.ideal_inf]
  have := Scheme.zeroLocus_inf X (I.ideal ⟨U, hU⟩) (J.ideal ⟨U, hU⟩)
  rw [← Set.mem_union, ← this]
  rfl

private lemma mem_support_comap_keep {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)
    (x : X) : x ∈ (I.comap f).support ↔ f x ∈ I.support := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

private lemma mem_support_ofIdealTop_span_comap_keep {X Y : Scheme.{u}} (f : X ⟶ Y)
    (s : Γ(Y, ⊤)) (x : X) :
    x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop s})).support ↔
      f x ∈ (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).support := by
  have hs : f ⁻¹' Y.zeroLocus ((Ideal.span {s} : Ideal Γ(Y, ⊤)) : Set Γ(Y, ⊤)) =
      X.zeroLocus ((Ideal.span {f.appTop s} : Ideal Γ(X, ⊤)) : Set Γ(X, ⊤)) := by
    rw [Scheme.zeroLocus_span, Scheme.zeroLocus_span, Scheme.preimage_zeroLocus,
      Set.image_singleton]
    rfl
  rw [← SetLike.mem_coe (x := x)
      (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {f.appTop s})).support),
    Scheme.IdealSheafData.coe_support_ofIdealTop, ← hs]
  rw [← SetLike.mem_coe (x := f x)
      (p := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).support),
    Scheme.IdealSheafData.coe_support_ofIdealTop]
  rfl

/-- The inverse image of a reduced ideal sheaf under a smooth morphism is the vanishing ideal of
its support. -/
private lemma comap_eq_vanishingIdeal_support_keep {X Y : Scheme.{u}} (f : X ⟶ Y) [Smooth f]
    (I : Y.IdealSheafData) (T : TopologicalSpace.Closeds Y)
    (hI : I = Scheme.IdealSheafData.vanishingIdeal T) :
    I.comap f = Scheme.IdealSheafData.vanishingIdeal (I.comap f).support := by
  subst hI
  exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_vanishingIdeal_of_smooth f T _
    (by rw [Scheme.IdealSheafData.support_comap]; rfl)

/-- The boundary condition (C4) at the next stage, from the one at the previous stage. -/
private lemma boundary_eq_keep {X Z X' Z' P P' M N : Scheme.{u}} (DX : X.IdealSheafData)
    (DZ : Z.IdealSheafData)
    (σ : X' ⟶ X) (σ' : Z' ⟶ Z) (s : Γ(X', ⊤)) (s' : Γ(Z', ⊤)) (q : P ⟶ X) (q' : P' ⟶ X')
    (α : M ⟶ P) (ω : M ⟶ Z)
    (F : N ⟶ Z') (ψ : N ⟶ M) (x : N ⟶ X') (a : N ⟶ P') [Smooth a] [Smooth F]
    (ha1 : a ≫ q' = x) (F1 : x ≫ σ = ψ ≫ α ≫ q) (hwf : ψ ≫ ω = F ≫ σ')
    (F2 : x.appTop s = F.appTop s') (hbd : (DX.comap q).radical.comap α = DZ.comap ω) :
    ((DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
        q').radical.comap a =
      (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical.comap F := by
  rw [comap_eq_vanishingIdeal_support_keep a _ _ Scheme.IdealSheafData.vanishingIdeal_support.symm,
    comap_eq_vanishingIdeal_support_keep F _ _ Scheme.IdealSheafData.vanishingIdeal_support.symm]
  congr 1
  apply TopologicalSpace.Closeds.ext
  ext y
  have hxy : q' (a y) = x y := by
    rw [← ha1]; rfl
  have hσx : σ (x y) = q (α (ψ y)) := by
    have := congrArg (fun f : N ⟶ X => f y) F1
    exact this
  have hω : ω (ψ y) = σ' (F y) := by
    have := congrArg (fun f : N ⟶ Z => f y) hwf
    exact this
  have hb := congrArg (fun I : M.IdealSheafData => (ψ y) ∈ I.support) hbd
  simp only [mem_support_comap_keep, Scheme.IdealSheafData.support_radical] at hb
  have hV := mem_support_ofIdealTop_span_comap_keep x s y
  rw [F2] at hV
  have hV' := mem_support_ofIdealTop_span_comap_keep F s' y
  simp only [SetLike.mem_coe, mem_support_comap_keep, Scheme.IdealSheafData.support_radical,
    mem_support_inf_iff_keep, hxy]
  rw [hσx, hb, hω, ← hV, hV']

/-- The core of the comparison at a kept index: the isomorphism `α'`, with (C2), (C3), (C4). -/
private theorem keep_core {k : Type u} [Field k]
    {B W Y X Z X' Z' P P' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {fX : X ⟶ B} {fZ : Z ⟶ B}
    {DX : X.IdealSheafData} {DZ : Z.IdealSheafData} {g : Y ⟶ W} [Smooth g] {n e : ℕ}
    {act : ModObj (torK k n).X (Over.mk (fX ≫ sB))}
    {ρ : X ⟶ W} {πY : Z ⟶ Y} {h : Z ⟶ X} {q : P ⟶ X} {p : P ⟶ Y}
    (hPρ : IsPullback q p ρ g) (comp_fX : h ≫ fX = fZ) (δ : (torK k e).X ⟶ (torK k n).X)
    (α : (Over.mk (fZ ≫ sB) ⊗ (torK k e).X).left ≅ P)
    (hcp : α.hom ≫ p = (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left ≫ πY)
    (hq : α.hom ≫ q = (lift (snd (Over.mk (fZ ≫ sB)) (torK k e).X ≫ δ)
      (fst (Over.mk (fZ ≫ sB)) (torK k e).X ≫
        Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h
          (by simp [← comp_fX])) ≫ act.smul).left)
    (hbd : (DX.comap q).radical.comap α.hom =
      DZ.comap (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left)
    {K : X.IdealSheafData} {d : ℕ} (hd : 0 < d)
    (hstab : (K.comap q).comap α.hom =
      (K.comap h).comap (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left)
    {σ : X' ⟶ X} {s : Γ(X', ⊤)} (act' : ModObj (torK k (n + 1)).X (Over.mk ((σ ≫ fX) ≫ sB)))
    [ModObj (gmK k) (Over.mk (σ ≫ fX ≫ sB))] (hσ : IsCobordantBlowup (fX ≫ sB) K d σ s)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst (torK k n).X (gmK k) ⊗ₘ Over.homMk σ) ≫ act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd (torK k n).X (gmK k)).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s)
    {σ' : Z' ⟶ Z} {s' : Γ(Z', ⊤)} [ModObj (gmK k) (Over.mk (σ' ≫ fZ ≫ sB))]
    (hσ' : IsCobordantBlowup (fZ ≫ sB) (K.comap h) d σ' s')
    (h' : Z' ⟶ X') (hhX : h' ≫ σ ≫ fX = σ' ≫ fZ) (comp_σ : h' ≫ σ = σ' ≫ h)
    (appTop_s : h'.appTop s = s')
    {q' : P' ⟶ X'} {p' : P' ⟶ Y} (hP'ρ : IsPullback q' p' (σ ≫ ρ) g) :
    ∃ α' : (Over.mk ((σ' ≫ fZ) ≫ sB) ⊗ (torK k e).X).left ≅ P',
      α'.hom ≫ p' = (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left ≫ σ' ≫ πY ∧
      α'.hom ≫ q' = (lift (snd (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X ≫
          lift δ (toUnit _ ≫ MonObj.one (X := gmK k)))
        (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X ≫
          Over.homMk (U := Over.mk ((σ' ≫ fZ) ≫ sB)) (V := Over.mk ((σ ≫ fX) ≫ sB)) h'
            (by simp [reassoc_of% hhX])) ≫ act'.smul).left ∧
      ((DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical.comap
          q').radical.comap α'.hom =
        (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical.comap
          (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left := by
  obtain ⟨h'O, hh'O⟩ : ∃ h'O : Over.mk ((σ' ≫ fZ) ≫ sB) ⟶ Over.mk ((σ ≫ fX) ≫ sB),
      h'O = Over.homMk (U := Over.mk ((σ' ≫ fZ) ≫ sB)) (V := Over.mk ((σ ≫ fX) ≫ sB)) h'
        (by simp [reassoc_of% hhX]) := ⟨_, rfl⟩
  obtain ⟨hO, hhO⟩ : ∃ hO : Over.mk (fZ ≫ sB) ⟶ Over.mk (fX ≫ sB),
      hO = Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h
        (by simp [← comp_fX]) := ⟨_, rfl⟩
  obtain ⟨σO, hσO⟩ : ∃ σO : Over.mk ((σ ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB),
      σO = Over.homMk (U := Over.mk ((σ ≫ fX) ≫ sB)) (V := Over.mk (fX ≫ sB)) σ
        (by simp) := ⟨_, rfl⟩
  obtain ⟨σ'O, hσ'O⟩ : ∃ σ'O : Over.mk ((σ' ≫ fZ) ≫ sB) ⟶ Over.mk (fZ ≫ sB),
      σ'O = Over.homMk (U := Over.mk ((σ' ≫ fZ) ≫ sB)) (V := Over.mk (fZ ≫ sB)) σ'
        (by simp) := ⟨_, rfl⟩
  have hh'O' : h'O.left = h' := by rw [hh'O]; rfl
  have hhO' : hO.left = h := by rw [hhO]; rfl
  have hσO' : σO.left = σ := by rw [hσO]; rfl
  have hσ'O' : σ'O.left = σ' := by rw [hσ'O]; rfl
  have e_h : h'O ≫ σO = σ'O ≫ hO := by
    ext
    simp [hh'O', hσO', hσ'O', hhO', comp_σ]
  have c_q : α.hom ≫ q = (lift (snd (Over.mk (fZ ≫ sB)) (torK k e).X ≫ δ)
      (fst (Over.mk (fZ ≫ sB)) (torK k e).X ≫ hO) ≫ act.smul).left := by
    rw [hhO]; exact hq
  obtain ⟨x, hx⟩ : ∃ x : ((Over.mk ((σ' ≫ fZ) ≫ sB)) ⊗ (torK k e).X).left ⟶ X',
      x = (lift (snd (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X ≫
        lift δ (toUnit _ ≫ MonObj.one (X := gmK k)))
        (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X ≫ h'O) ≫ act'.smul).left := ⟨_, rfl⟩
  have hsm : act'.smul ≫ σO = (fst (torK k n).X (gmK k) ⊗ₘ σO) ≫ act.smul := by
    apply Over.OverMorphism.ext
    rw [hσO, Over.comp_left]
    exact smul_comp_σ
  have F1 : x ≫ σ = (σ'O ▷ (torK k e).X).left ≫ α.hom ≫ q := by
    have := congrArg Over.Hom.left (lift_smul_comp_keep act'.smul act.smul σO hsm δ
      (toUnit (torK k e).X ≫ MonObj.one (X := gmK k)) h'O hO σ'O e_h)
    have h2 : x ≫ σ = x ≫ σO.left := by rw [hσO']
    rw [h2, hx, c_q]
    simpa only [Over.comp_left, Category.assoc] using this
  have F2 : x.appTop s = (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left.appTop s' := by
    rw [hx, appTop_lift_smul_keep act'.smul _ s smul_s δ
      (toUnit (torK k e).X ≫ MonObj.one (X := gmK k)) (one_appTop_chi_keep _) h'O, hh'O]
    exact congrArg _ appTop_s
  have hwf : (σ'O ▷ (torK k e).X).left ≫ (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left =
      (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left ≫ σ' := by
    have := congrArg Over.Hom.left (whiskerRight_fst σ'O (torK k e).X)
    simpa only [Over.comp_left, hσ'O'] using this
  obtain ⟨mP, hm1, hm2⟩ : ∃ mP : P' ⟶ P, mP ≫ q = q' ≫ σ ∧ mP ≫ p = p' :=
    ⟨hPρ.lift (q' ≫ σ) p' (by rw [Category.assoc]; exact hP'ρ.w), hPρ.lift_fst _ _ _,
      hPρ.lift_snd _ _ _⟩
  have hαp : (σ'O ▷ (torK k e).X).left ≫ α.hom ≫ p =
      (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left ≫ σ' ≫ πY := by
    rw [hcp, ← Category.assoc ((σ'O ▷ (torK k e).X).left) _ πY, hwf,
      Category.assoc (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left σ' πY]
  have hw : x ≫ σ ≫ ρ = ((fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left ≫ σ' ≫ πY) ≫ g := by
    have e1 : x ≫ σ ≫ ρ = (σ'O ▷ (torK k e).X).left ≫ α.hom ≫ q ≫ ρ := by
      rw [← Category.assoc x σ ρ, F1]
      simp only [Category.assoc]
    rw [e1, hPρ.w]
    simpa only [Category.assoc] using congrArg (· ≫ g) hαp
  obtain ⟨a, ha1, ha2⟩ : ∃ a : ((Over.mk ((σ' ≫ fZ) ≫ sB)) ⊗ (torK k e).X).left ⟶ P',
      a ≫ q' = x ∧ a ≫ p' = (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left ≫ σ' ≫ πY :=
    ⟨hP'ρ.lift x _ hw, hP'ρ.lift_fst _ _ _, hP'ρ.lift_snd _ _ _⟩
  have ha_m : a ≫ mP = (σ'O ▷ (torK k e).X).left ≫ α.hom := by
    apply hPρ.hom_ext
    · rw [Category.assoc a mP q, hm1, ← Category.assoc a q' σ, ha1, F1,
        Category.assoc ((σ'O ▷ (torK k e).X).left) α.hom q]
    · rw [Category.assoc a mP p, hm2, ha2, Category.assoc ((σ'O ▷ (torK k e).X).left) α.hom p,
        hαp]
  haveI : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hPρ.flip inferInstance
  haveI : Smooth (torK k e).X.hom := smooth_torus_keep e
  haveI : Smooth (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left := smooth_fst_left_keep _ _
  have hpb : IsPullback q' mP σ q :=
    IsPullback.of_bot (by rw [hm2]; exact hP'ρ) hm1.symm hPρ
  have hqw : α.hom ≫ q ≫ fX ≫ sB = (Over.mk (fZ ≫ sB) ⊗ (torK k e).X).hom := by
    rw [← Category.assoc α.hom q (fX ≫ sB), c_q]
    exact Over.w _
  have hp : ((α.inv ≫ (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left) ≫ fZ) ≫ sB =
      (q ≫ fX) ≫ sB := by
    calc ((α.inv ≫ (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left) ≫ fZ) ≫ sB
        = α.inv ≫ ((fst (Over.mk (fZ ≫ sB)) (torK k e).X).left ≫ fZ ≫ sB) := by
          simp only [Category.assoc]
      _ = α.inv ≫ (Over.mk (fZ ≫ sB) ⊗ (torK k e).X).hom :=
          congrArg (α.inv ≫ ·) (Over.w (fst (Over.mk (fZ ≫ sB)) (torK k e).X))
      _ = α.inv ≫ α.hom ≫ q ≫ fX ≫ sB := by rw [hqw]
      _ = (q ≫ fX) ≫ sB := by simp
  have hKeq : (K.comap h).comap (α.inv ≫ (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left) =
      K.comap q := by
    rw [Scheme.IdealSheafData.comap_comp, ← hstab, ← Scheme.IdealSheafData.comap_comp,
      Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have hsq : IsPullback (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left
      ((σ'O ▷ (torK k e).X).left ≫ α.hom) σ'
      (α.inv ≫ (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left) := by
    have H₁ := isPullback_whiskerRight_left_keep σ'O (torK k e).X
    have H₂ : IsPullback α.hom (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left
        (α.inv ≫ (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left) (𝟙 Z) := by
      haveI : IsIso (𝟙 Z) := IsIso.id Z
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    have := (H₁.paste_horiz H₂).flip
    rw [hσ'O'] at this
    convert this using 1
    all_goals first | rfl | exact (Category.comp_id σ').symm
  obtain ⟨instN, -, hblowN, -⟩ := IsCobordantBlowup.of_isPullback_of_smooth (DW := K.comap h)
    hd hσ' (α.inv ≫ (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left) hsq
  obtain ⟨instN', hblowN'⟩ := isCobordantBlowup_congr hp hKeq hblowN
  have has : a.appTop (q'.appTop s) =
      (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left.appTop s' := by
    have : a.appTop (q'.appTop s) = (a ≫ q').appTop s := rfl
    rw [this, ha1, F2]
  haveI : IsIso a :=
    isIso_of_isCobordantBlowup_of_isPullback hd hσ q hpb hblowN' a ha_m has
  haveI : Smooth (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left := smooth_fst_left_keep _ _
  refine ⟨asIso a, ha2, ha1.trans (by rw [hx, hh'O]), ?_⟩
  exact boundary_eq_keep DX DZ σ σ' s s' q q' α.hom
    (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left (fst (Over.mk ((σ' ≫ fZ) ≫ sB)) (torK k e).X).left
    (σ'O ▷ (torK k e).X).left x a ha1 F1 hwf F2 hbd

/-- **The comparison at a kept index.** Let `c` be a comparison with `e` free factors between the
cobordant sequence `S'` on `(Y, g⁻¹(D_W)_red, g ≫ f)` with last morphism `h : Z ⟶ X`, and a fibre
product `P = Y ×_W X`, for a smooth `g`. Extend `S` by the cobordant blow-up `σ : X' ⟶ X` along the
centre `K^{1/d}`, and `S'` by the cobordant blow-up `σ' : Z' ⟶ Z` along `(K.comap h)^{1/d}`. Let
`h' : Z' ⟶ X'` satisfy `h' ≫ σ = σ' ≫ h` and `h'^* s = s'`, and let `P'` be a fibre product
`Y ×_W X'`. Then there is a comparison with `e` free factors between the extended sequences, with
last morphism `h'`, and `P'`. -/
@[mmp "lem_tzn1_al_full_pullback_keep"]
public theorem CobordantSequence.PullbackComparison.nonempty_snoc_snoc {k : Type u} [Field k]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W} [Smooth g]
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s₀ : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s₀}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t₀ : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t₀}
    {h : Z ⟶ X} {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
    {hP : IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g}
    {e : ℕ} (c : PullbackComparison g S S' h hP e)
    -- the step of `S`, along the centre `K^{1/d}` on `X`
    (K : X.IdealSheafData) (d : ℕ) (hK : IsToroidalCentre sB DB fX DX K d)
    (comap_K : K.comap act.smul.left = K.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (comap_weightedSectionIdeal : ∀ j : ℤ,
      (weightedSectionIdeal K d j).comap act.smul.left =
        (weightedSectionIdeal K d j).comap (snd _ (Over.mk (fX ≫ sB))).left)
    {X' : Scheme.{u}} (σ : X' ⟶ X) (s : Γ(X', ⊤))
    (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X
      (Over.mk ((σ ≫ fX) ≫ sB)))
    (isCobordantBlowup : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ ≫ fX ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ ≫ fX ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ act'.smul ∧
      IsCobordantBlowup (fX ≫ sB) K d σ s)
    (smul_comp_σ : act'.smul.left ≫ σ =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ) ≫
        act.smul).left)
    (smul_s : act'.smul.left.appTop s =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ ≫ fX) ≫ sB))).left.appTop s)
    (hX' : IsLogSmoothOver sB DB (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical)
    (hact' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (n + 1)).X sB
        (σ ≫ fX)
      (DX.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical)
    -- the step of `S'`, along the centre `(K.comap h)^{1/d}` on `Z`
    (hK' : IsToroidalCentre sB DB fZ DZ (K.comap h) d)
    (comap_K' : (K.comap h).comap actZ.smul.left =
      (K.comap h).comap (snd _ (Over.mk (fZ ≫ sB))).left)
    (comap_weightedSectionIdeal' : ∀ j : ℤ,
      (weightedSectionIdeal (K.comap h) d j).comap actZ.smul.left =
        (weightedSectionIdeal (K.comap h) d j).comap (snd _ (Over.mk (fZ ≫ sB))).left)
    {Z' : Scheme.{u}} (σ' : Z' ⟶ Z) (s' : Γ(Z', ⊤))
    (actZ' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X
      (Over.mk ((σ' ≫ fZ) ≫ sB)))
    (isCobordantBlowup' : ∃ _ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ' ≫ fZ ≫ sB)),
      ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ' ≫ fZ ≫ sB)) =
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) ▷ _) ≫ actZ'.smul ∧
      IsCobordantBlowup (fZ ≫ sB) (K.comap h) d σ' s')
    (smul_comp_σ' : actZ'.smul.left ≫ σ' =
      ((fst _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) ⊗ₘ Over.homMk σ') ≫
        actZ.smul).left)
    (smul_s' : actZ'.smul.left.appTop s' =
      (fst _ _ ≫ snd _ ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))).left.appTop
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) *
        (snd _ (Over.mk ((σ' ≫ fZ) ≫ sB))).left.appTop s')
    (hZ' : IsLogSmoothOver sB DB (σ' ≫ fZ)
      (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical)
    (hactZ' : IsLogAction (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X sB
        (σ' ≫ fZ)
      (DZ.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical)
    -- the next morphism `h'`, and the next fibre product `P' = Y ×_W X'`
    (h' : Z' ⟶ X') (comp_σ : h' ≫ σ = σ' ≫ h) (appTop_s : h'.appTop s = s')
    {P' : Scheme.{u}} (q' : P' ⟶ X') (p' : P' ⟶ Y)
    (hP' : IsPullback q' p'
      (σ ≫ CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g) :
    Nonempty (PullbackComparison g
      (.snoc S K d hK comap_K comap_weightedSectionIdeal σ s act' isCobordantBlowup
        smul_comp_σ smul_s hX' hact')
      (.snoc S' (K.comap h) d hK' comap_K' comap_weightedSectionIdeal' σ' s' actZ'
        isCobordantBlowup' smul_comp_σ' smul_s' hZ' hactZ')
      h' hP' e) := by
  classical
  obtain ⟨instG, hinstG, hσ⟩ := id isCobordantBlowup
  obtain ⟨instG', hinstG', hσ'⟩ := id isCobordantBlowup'
  obtain ⟨ρ, hρ⟩ : ∃ ρ : X ⟶ W, ρ = CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S :=
    ⟨_, rfl⟩
  obtain ⟨πY, hπY⟩ : ∃ πY : Z ⟶ Y, πY = CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦ X ⟶ Y)
      (fun _ ↦ 𝟙 Y) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S' :=
    ⟨_, rfl⟩
  have hPρ : IsPullback q p ρ g := by rw [hρ]; exact hP
  have hP'ρ : IsPullback q' p' (σ ≫ ρ) g := by rw [hρ]; exact hP'
  have hcp : c.α.hom ≫ p = (fst (Over.mk (fZ ≫ sB)) (torK k e).X).left ≫ πY := by
    rw [hπY]; exact c.hom_comp_p
  have hhX : h' ≫ σ ≫ fX = σ' ≫ fZ := by
    rw [← Category.assoc, comp_σ, Category.assoc, c.comp_fX]
  have hstab := c.comap_comap_eq_of_comap_smul_eq K comap_K
  obtain ⟨α', hα'p, hα'q, hα'b⟩ := keep_core hPρ c.comp_fX c.δ c.α hcp c.hom_comp_q
    c.comap_boundary hK.pos hstab act' hσ smul_comp_σ smul_s hσ' h' hhX comp_σ appTop_s hP'ρ
  haveI := c.isMonHom_κ
  haveI := c.isMonHom_δ
  refine ⟨{
    comp_fX := hhX
    κ := c.κ ⊗ₘ 𝟙 (gmK k)
    δ := lift c.δ (toUnit _ ≫ MonObj.one (X := gmK k))
    α := α'
    isMonHom_κ := inferInstance
    isMonHom_δ := inferInstance
    isIso_mul := (isIso_tensorHom_mul_tensorObj_of_isIso c.κ c.δ c.isIso_mul).1
    smul_comp_h := ?_
    hom_comp_p := by rw [hπY] at hα'p; exact hα'p
    hom_comp_q := hα'q
    comap_boundary := hα'b }⟩
  have key := smul_comp_eq_keep c.κ act actZ
    (Over.homMk (U := Over.mk (fZ ≫ sB)) (V := Over.mk (fX ≫ sB)) h (by simp [← c.comp_fX]))
    c.smul_comp_h hσ act' smul_comp_σ smul_s hσ' actZ' smul_comp_σ' smul_s'
    (Over.homMk (U := Over.mk ((σ' ≫ fZ) ≫ sB)) (V := Over.mk ((σ ≫ fX) ≫ sB)) h'
      (by simp [reassoc_of% hhX])) comp_σ appTop_s
  rw [MonoidalCategory.tensorHom_id]
  exact key

end MMP

end
