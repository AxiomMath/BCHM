module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Replace
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.NumbersDecrease
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.BlowupExists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.Concatenation
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DependsOnlyOnSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.TorusStable.MonomialSaturation
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.TorusStable.CleanPart
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.Descent.OrderReduction
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.NumbersDecrease

/-!
# Runs of the general construction exist

Let `𝓜'` be an order reduction functor on `𝒞_n^max` (`IsLogOrderReductionFunctor k n true`) and
`(W, ℐ, a) ∈ 𝒞_n` with `ℐ` logarithmically clean. The general construction `𝓖(𝓜')`
(`generalConstruction`) is described by its runs: chains `σ_0, …, σ_N` of labelled cobordant
sequences on `W`, where `σ_0` is `W` if `ℳ(ℐ) = 𝒪_W` and the blow-up of `𝒲(ℐ, a)` with label `(∞)`
otherwise, `σ_{i+1}` is `σ_i` followed by the block `τ_i = 𝓜'^{T_i}(W_i, ℐ_i^cln, b_i)` with the
labels `(b_i, λ)`, the *number* `b_i = sup_{W_i} logord(ℐ_i^cln)` being a natural number `≥ a`
for `i < N` and `< a` for `i = N`, and the outcome is `σ_N` if `ℳ(ℐ_N) = 𝒪` and `σ_N` followed by
the blow-up of `𝒲(ℐ_N, a)` with label `(0)` otherwise.

Suppose that the stage after `0` blocks of every initial part of a run has a finite number `b_0`,
and that at the stage `k` of every initial part up to a stage after `k` blocks whose number `b_k`
is finite with `b_k ≥ a`, the equivariant value `𝓜'^{T_k}(W_k, ℐ_k^cln, b_k)` is a sequence.
Then a run on `(W, ℐ, a)` exists, with at most `max(b_0 - a + 1, 0)` blocks; in particular the
value `𝓖(𝓜')(W, ℐ, a)` is a sequence.

## Main results

* `IsLogOrderReductionFunctor.exists_generalConstruction_run`: if the number `b_0` is finite
  and every equivariant value `𝓜'^{T_k}(W_k, ℐ_k^cln, b_k)` with `a ≤ b_k < ∞` is a sequence, then
  a run with at most `b_0 + 1 - a` blocks exists, and `𝓖(𝓜')(W, ℐ, a) ≠ fail`.

## Implementation notes

* The statement spells out its auxiliary notions as local predicates: the comparisons `LEqAt`,
  `Cat` and `Blow` of labelled sequences, the number of a stage, the predicate `Stage k σ` of an
  initial part of a run up to the stage after `k` blocks, and the predicate `Run N σ ρ` of a run
  with `N` blocks and outcome `ρ`.
* The number of a stage is a supremum in `ℕ∞`; "finite" is `≠ ⊤`. The bound `max(b_0 - a + 1, 0)`
  is the truncated difference `b_0 + 1 - a` of natural numbers.
* The hypothesis `n ≥ 0` of [ATW20] is not assumed. The base field is algebraically closed of
  characteristic zero, in place of the field `ℂ` of [ATW20].

## References

* [ATW20] [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section RunExistsAux

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- Every labelled cobordant sequence is equal to itself through the identity of its last
stage. -/
private theorem re_leq_refl {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label) :
    GSLEq S l S l (𝟙 X) := by
  induction S with
  | nil hW => exact rfl
  | snoc S K d hK cK cW σ s act' hσ hsm hs hX' hact' ih =>
    exact ⟨rfl, 𝟙 _, ih _, fun e => Scheme.IdealSheafData.comap_id _, inferInstance,
      by simp, by simp⟩

/-- A label `(c, ν)` is smaller than a label whose first entry is larger than `c`. -/
private theorem re_label_lt {c h : WithTop ℚ≥0} (hc : c < h) (ν : List (WithTop ℚ≥0))
    (μ : Label) {t : List (WithTop ℚ≥0)} (hμ : μ.1 = h :: t) :
    (⟨c :: ν, List.cons_ne_nil _ _⟩ : Label) < μ := by
  refine Subtype.coe_lt_coe.mp ?_
  show c :: ν < μ.1
  rw [hμ]
  exact List.cons_lt_cons_iff.mpr (Or.inl hc)

/-! ### Step 1 -/

/-- The cobordant blow-up of the weighted monomial part of `(ℐ, a)` on `W`, labelled `(∞)`. -/
private theorem re_blow0 [IsAlgClosed k] [CharZero k] (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hM : monomialSaturation sB f DW 𝔞.I ≠ ⊤) :
    ∃ (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
      (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) 1).X
        (Over.mk (fX' ≫ sB)))
      (t' : Fin 1 → Γ(X', ⊤))
      (S' : CobordantSequence sB DB f DW 1 X' fX' DX' act' t') (l' : Fin 1 → Label),
      S'.IsLabelling l' ∧
        GSBlow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ S' l' ∧
        ∀ i, l' i = ⟨[⊤], List.cons_ne_nil _ _⟩ := by
  obtain ⟨hK, cW, X', σ', s', act', icb, smc, sms, hX', hact', hlab⟩ :=
    (CobordantSequence.IsLabelling.nil hW).exists_snoc_weightedMonomialPart 𝔞 hM
      (by
        show (monomialSaturation sB f DW 𝔞.I).comap (λ_ (Over.mk (f ≫ sB))).hom.left =
          (monomialSaturation sB f DW 𝔞.I).comap
            (snd (𝟙_ (Over (Spec (.of k)))) (Over.mk (f ≫ sB))).left
        rw [leftUnitor_hom])
      ha ⟨[⊤], List.cons_ne_nil _ _⟩ (fun i => i.elim0)
  refine ⟨_, _, _, _, _, _, _, hlab, ⟨Fin.snoc_last _ _, 𝟙 W, rfl,
    fun e => Scheme.IdealSheafData.comap_id _⟩, fun i => ?_⟩
  obtain rfl : i = Fin.last 0 := Subsingleton.elim _ _
  exact Fin.snoc_last _ _

/-- The outcome of Step 1: `σ 0` is `W` if `ℳ(ℐ) = 𝒪_W` and the blow-up of `𝒲(ℐ, a)` with label
`(∞)` otherwise; every label of `σ 0` is larger than every label `(c, ν)` with `c` finite. -/
private abbrev ReStage0 (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W) : Prop :=
  ∃ σ0 : GSSigma sB DB f DW,
    (monomialSaturation sB f DW 𝔞.I = ⊤ →
      σ0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
        ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) ∧
    (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
      GSBlow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
        (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩
        σ0.2.2.2.2.2.2.1.1 σ0.2.2.2.2.2.2.1.2) ∧
    ∀ i (c : ℕ) (ν : List (WithTop ℚ≥0)),
      (⟨((c : ℚ≥0) : WithTop ℚ≥0) :: ν, List.cons_ne_nil _ _⟩ : Label) <
        σ0.2.2.2.2.2.2.1.2 i

private theorem re_stage0_ne (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W)
    (hM : monomialSaturation sB f DW 𝔞.I ≠ ⊤) (X' : Scheme.{u}) (fX' : X' ⟶ B)
    (DX' : X'.IdealSheafData)
    (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) 1).X
      (Over.mk (fX' ≫ sB)))
    (t' : Fin 1 → Γ(X', ⊤)) (S' : CobordantSequence sB DB f DW 1 X' fX' DX' act' t')
    (l' : Fin 1 → Label) (hl' : S'.IsLabelling l')
    (hB : GSBlow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
      (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ S' l')
    (hlab : ∀ i, l' i = ⟨[⊤], List.cons_ne_nil _ _⟩) : ReStage0 hW 𝔞 := by
  have key : ∀ x : GSSigma sB DB f DW, monomialSaturation sB f DW 𝔞.I = ⊤ →
      x = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
        ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩ := fun x h => (hM h).elim
  exact ⟨⟨1, X', fX', DX', act', t', ⟨(S', l'), hl'⟩⟩, key _, fun _ => hB,
    fun i c ν => re_label_lt (WithTop.coe_lt_top _) ν (l' i) (t := []) (by rw [hlab i])⟩

private theorem re_stage0_eq (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W)
    (hM : monomialSaturation sB f DW 𝔞.I = ⊤) : ReStage0 hW 𝔞 :=
  ⟨_, fun _ => rfl, fun h => (h hM).elim, fun i => i.elim0⟩

/-- Step 1 of the general construction can be carried out. -/
private theorem re_stage0 [IsAlgClosed k] [CharZero k] (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) : ReStage0 hW 𝔞 := by
  rcases em (monomialSaturation sB f DW 𝔞.I = ⊤) with hM | hM
  · exact re_stage0_eq hW 𝔞 hM
  · obtain ⟨X', fX', DX', act', t', S', l', hl', hB, hlab⟩ := re_blow0 hW ha hM
    exact re_stage0_ne hW 𝔞 hM X' fX' DX' act' t' S' l' hl' hB hlab

/-! ### Step 3 -/

/-- The outcome of Step 3 at the stage `σN`: `σN` itself if `ℳ(ℐ_N) = 𝒪`, the blow-up of
`𝒲(ℐ_N, a)` with label `(0)` otherwise. -/
private def ReFinal (𝔞 : MarkedIdeal W) (σN : GSSigma sB DB f DW) : Prop :=
  ∃ ρ : GSSigma sB DB f DW,
    (monomialSaturation sB σN.2.2.1 σN.2.2.2.1 (𝔞.transform σN.2.2.2.2.2.2.1.1).I = ⊤ →
      ρ = σN) ∧
    (monomialSaturation sB σN.2.2.1 σN.2.2.2.1 (𝔞.transform σN.2.2.2.2.2.2.1.1).I ≠ ⊤ →
      GSBlow σN.2.2.2.2.2.2.1.1 σN.2.2.2.2.2.2.1.2
        (MarkedIdeal.weightedMonomialPart sB σN.2.2.1 σN.2.2.2.1
          (𝔞.transform σN.2.2.2.2.2.2.1.1)).I
        (MarkedIdeal.weightedMonomialPart sB σN.2.2.1 σN.2.2.2.1
          (𝔞.transform σN.2.2.2.2.2.2.1.1)).m
        ⟨[0], List.cons_ne_nil _ _⟩ ρ.2.2.2.2.2.2.1.1 ρ.2.2.2.2.2.2.1.2)

/-- The cobordant blow-up of Step 3, labelled `(0)`. -/
private theorem re_final_blow [IsAlgClosed k] [CharZero k] {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) {l : Fin m → Label}
    (hl : S.IsLabelling l) (hA : StepsAdm S 𝔞.I 𝔞.m)
    (hbal : IsBalanced sB DB fX DX (𝔞.transform S).I)
    (hL : ∀ i, (⟨[0], List.cons_ne_nil _ _⟩ : Label) < l i)
    (hM : monomialSaturation sB fX DX (𝔞.transform S).I ≠ ⊤) :
    ∃ (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
      (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X
        (Over.mk (fX' ≫ sB)))
      (t' : Fin (m + 1) → Γ(X', ⊤))
      (S' : CobordantSequence sB DB f DW (m + 1) X' fX' DX' act' t')
      (l' : Fin (m + 1) → Label),
      S'.IsLabelling l' ∧
        GSBlow S l (MarkedIdeal.weightedMonomialPart sB fX DX (𝔞.transform S)).I
          (MarkedIdeal.weightedMonomialPart sB fX DX (𝔞.transform S)).m
          ⟨[0], List.cons_ne_nil _ _⟩ S' l' := by
  letI : GrpObj (GSTor k m).X := torusGrp k m
  haveI : Smooth (GSTor k m).X.hom := smooth_torusMon k m
  have hT := comap_smul_monomialSaturation_eq_comap_snd (gs_isLogSmoothOver S) (GSTor k m).X
    (gs_isLogAction S) hbal.1 (gs_stable S hA)
  obtain ⟨hK, cW, X', σ', s', act', icb, smc, sms, hX', hact', hlab⟩ :=
    hl.exists_snoc_weightedMonomialPart (𝔞.transform S) hM hT ha ⟨[0], List.cons_ne_nil _ _⟩ hL
  exact ⟨_, _, _, _, _, _, _, hlab, Fin.snoc_last _ _, 𝟙 X,
    by rw [Fin.init_snoc]; exact re_leq_refl S l, fun e => Scheme.IdealSheafData.comap_id _⟩

private theorem re_final_ne {𝔞 : MarkedIdeal W}
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label)
    (hl : S.IsLabelling l) (hM : monomialSaturation sB fX DX (𝔞.transform S).I ≠ ⊤)
    (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
    (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + 1)).X
      (Over.mk (fX' ≫ sB)))
    (t' : Fin (m + 1) → Γ(X', ⊤))
    (S' : CobordantSequence sB DB f DW (m + 1) X' fX' DX' act' t')
    (l' : Fin (m + 1) → Label) (hl' : S'.IsLabelling l')
    (hB : GSBlow S l (MarkedIdeal.weightedMonomialPart sB fX DX (𝔞.transform S)).I
      (MarkedIdeal.weightedMonomialPart sB fX DX (𝔞.transform S)).m
      ⟨[0], List.cons_ne_nil _ _⟩ S' l') :
    ReFinal 𝔞 (⟨m, X, fX, DX, act, t, ⟨(S, l), hl⟩⟩ : GSSigma sB DB f DW) := by
  have key : ∀ x y : GSSigma sB DB f DW,
      monomialSaturation sB fX DX (𝔞.transform S).I = ⊤ → x = y := fun _ _ h => (hM h).elim
  exact ⟨⟨m + 1, X', fX', DX', act', t', ⟨(S', l'), hl'⟩⟩, key _ _, fun _ => hB⟩

/-- Step 3 of the general construction can be carried out at an admissible stage with balanced
running transform whose labels are all larger than `(0)`. -/
private theorem re_final [IsAlgClosed k] [CharZero k] {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (σN : GSSigma sB DB f DW) (hA : StepsAdm σN.2.2.2.2.2.2.1.1 𝔞.I 𝔞.m)
    (hbal : IsBalanced sB DB σN.2.2.1 σN.2.2.2.1 (𝔞.transform σN.2.2.2.2.2.2.1.1).I)
    (hL : ∀ i, (⟨[0], List.cons_ne_nil _ _⟩ : Label) < σN.2.2.2.2.2.2.1.2 i) :
    ReFinal 𝔞 σN := by
  rcases σN with ⟨m, X, fX, DX, act, t, ⟨⟨S, l⟩, hl⟩⟩
  rcases em (monomialSaturation sB fX DX (𝔞.transform S).I = ⊤) with hM | hM
  · exact ⟨_, fun _ => rfl, fun h => (h hM).elim⟩
  · obtain ⟨X', fX', DX', act', t', S', l', hl', hB⟩ := re_final_blow ha S hl hA hbal hL hM
    exact re_final_ne S l hl hM X' fX' DX' act' t' S' l' hl' hB

/-! ### Step 2: appending a block -/

/-- `S'` is `S₁` followed by the block `τ` with the labels `(b, λ)`, through `φ`; this is
`GSCat` with the tori written out. -/
private def ReCat {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label) (b : ℕ)
    {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
    {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
      (Over.mk (fXτ ≫ sB))} {tτ : Fin j → Γ(Xτ, ⊤)}
    (τ : CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ) (lτ : Fin j → Label)
    {n' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
      (Over.mk (fX' ≫ sB))} {t' : Fin n' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW n' X' fX' DX' act' t') (l' : Fin n' → Label)
    (φ : X' ⟶ Xτ) : Prop :=
  CobordantSequence.rec
    (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
      ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
        (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
          (Over.mk (fX' ≫ sB)))
        (t' : Fin n' → Γ(X', ⊤)),
        CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
          (X' ⟶ Xτ) → Prop)
    (fun _ _ _ _ _ _ _ _ S' l' φ ↦ GSLEq S₁ l₁ S' l' φ)
    (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l' φ ↦
      CobordantSequence.rec
        (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
        (fun _ _ _ ↦ False)
        (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l' φ ↦
          l' (Fin.last m') =
              ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1, List.cons_ne_nil _ _⟩ ∧
          ∃ φ₀ : X'₀ ⟶ Xτ₀,
            ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
            (∀ e : ℤ,
              (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
            IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
        S' l' φ)
    τ lτ n' X' fX' DX' act' t' S' l' φ

/-- The relation "`S'` is `S₁` followed by the prefix of `τ`" of
`CobordantSequence.exists_append_of_equivariantValue_eq_some`. -/
private def ReRel {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S₁ : CobordantSequence sB DB f DW m X fX DX act t)
    {j : ℕ} {Xj : Scheme.{u}} {fXj : Xj ⟶ B} {DXj : Xj.IdealSheafData}
    {actj : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
      (Over.mk (fXj ≫ sB))} {tj : Fin j → Γ(Xj, ⊤)}
    (τ : CobordantSequence sB DB fX DX j Xj fXj DXj actj tj)
    (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + j)).X
      (Over.mk (fXj ≫ sB)))
    (t' : Fin (m + j) → Γ(Xj, ⊤))
    (S' : CobordantSequence sB DB f DW (m + j) Xj fXj DXj act' t') : Prop :=
  CobordantSequence.rec
    (motive := fun j Xj fXj DXj _ _ _ ↦
      ∀ (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + j)).X
          (Over.mk (fXj ≫ sB)))
        (t' : Fin (m + j) → Γ(Xj, ⊤)),
        CobordantSequence sB DB f DW (m + j) Xj fXj DXj act' t' → Prop)
    (fun _ act' t' S' ↦ act' = act ∧ t' = t ∧ HEq S' S₁)
    (fun {j Xj fXj DXj _ _} _ K d _ _ _ {_} σ s _ _ _ _ hX' _ ih act' _ S' ↦
      ∃ (act₀ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + j)).X
          (Over.mk (fXj ≫ sB)))
        (t₀ : Fin (m + j) → Γ(Xj, ⊤))
        (S₀ : CobordantSequence sB DB f DW (m + j) Xj fXj DXj act₀ t₀),
        ih act₀ t₀ S₀ ∧
        (∀ e : ℤ, (weightedSectionIdeal K d e).comap act₀.smul.left =
          (weightedSectionIdeal K d e).comap (snd _ (Over.mk (fXj ≫ sB))).left) ∧
        ∃ hK cK cW hσ hsm hs hact,
          HEq S' (CobordantSequence.snoc S₀ (weightedSectionIdeal K d d) d hK cK cW σ s act'
            hσ hsm hs hX' hact))
    τ act' t' S'

/-- A label of `S₁` followed by `τ` is either larger than every `(c, ν)` with `c ≤ b` (a label of
`S₁`) or of the form `(b, λ)` with `λ` a label of `τ`. -/
private abbrev ReOldNew (b : ℕ) {j : ℕ} (lτ : Fin j → Label) (μ : Label) : Prop :=
  (∀ (c : ℕ), c ≤ b → ∀ ν : List (WithTop ℚ≥0),
      (⟨((c : ℚ≥0) : WithTop ℚ≥0) :: ν, List.cons_ne_nil _ _⟩ : Label) < μ) ∨
    ∃ i', μ.1 = ((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ i').1

/-- Every label of `S₁` followed by `τ` is larger than every `(c, ν)` with `c < b`. -/
private theorem re_lab (b : ℕ) {n j : ℕ} (lτ : Fin j → Label) (l'' : Fin n → Label)
    (hinv : ∀ i, ReOldNew b lτ (l'' i)) :
    ∀ i (c : ℕ), c < b → ∀ ν : List (WithTop ℚ≥0),
      (⟨((c : ℚ≥0) : WithTop ℚ≥0) :: ν, List.cons_ne_nil _ _⟩ : Label) < l'' i := by
  intro i c hc ν
  rcases hinv i with h | ⟨i', h⟩
  · exact h c hc.le ν
  · refine Subtype.coe_lt_coe.mp ?_
    show _ < (l'' i).1
    rw [h]
    exact List.cons_lt_cons_iff.mpr (Or.inl (by exact_mod_cast hc))

/-- The concatenation of `S₁` and the labelled block `τ`, with the labels `(b, λ)`, is a labelled
cobordant sequence which is `S₁` followed by `τ` through the identity. -/
private theorem re_cat_ind {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S₁ : CobordantSequence sB DB f DW m X fX DX act t) (l₁ : Fin m → Label)
    (hl₁ : S₁.IsLabelling l₁) (b : ℕ)
    (hL : ∀ i (c : ℕ), c ≤ b → ∀ ν : List (WithTop ℚ≥0),
      (⟨((c : ℚ≥0) : WithTop ℚ≥0) :: ν, List.cons_ne_nil _ _⟩ : Label) < l₁ i)
    {j : ℕ} {Xj : Scheme.{u}} {fXj : Xj ⟶ B} {DXj : Xj.IdealSheafData}
    {actj : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
      (Over.mk (fXj ≫ sB))} {tj : Fin j → Γ(Xj, ⊤)}
    {τ : CobordantSequence sB DB fX DX j Xj fXj DXj actj tj} {lτ : Fin j → Label}
    (hlτ : τ.IsLabelling lτ) :
    ∀ (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (m + j)).X
        (Over.mk (fXj ≫ sB)))
      (t' : Fin (m + j) → Γ(Xj, ⊤))
      (S' : CobordantSequence sB DB f DW (m + j) Xj fXj DXj act' t'),
      ReRel S₁ τ act' t' S' →
      ∃ (t'' : Fin (m + j) → Γ(Xj, ⊤))
        (S'' : CobordantSequence sB DB f DW (m + j) Xj fXj DXj act' t'')
        (l'' : Fin (m + j) → Label),
        S''.IsLabelling l'' ∧ ReCat S₁ l₁ b τ lτ S'' l'' (𝟙 Xj) ∧
        ∀ i, ReOldNew b lτ (l'' i) := by
  induction hlτ with
  | nil hX =>
    intro act' t' S' hR
    obtain ⟨h1, h2, -⟩ := hR
    subst h1 h2
    exact ⟨_, S₁, l₁, hl₁, re_leq_refl S₁ l₁, fun i => Or.inl (hL i)⟩
  | @snoc j Xj fXj DXj actj tj τ₀ K d hK cK cW X' σ s actτ' icb smc sms hX' hact' l h hKne μ
      hμ ih =>
    intro act' t' S' hR
    obtain ⟨act₀, t₀, S₀, hR₀, -, hK', cK', cW', hσ', hsm', hs', hact'', -⟩ := hR
    obtain ⟨t₀'', S₀'', l₀'', hlab₀, hcat₀, hinv₀⟩ := ih act₀ t₀ S₀ hR₀
    have hd : 0 < d := hK.pos
    have h1 := (weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff
      sB DB fXj DXj K hd).1
    have hKne' : weightedSectionIdeal K d d ≠ ⊤ := by
      intro htop
      have h2 := (weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq (𝟙 Xj) hd hd h1).2
      rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id] at h2
      exact hKne (h2.1 htop)
    have hμ' : ∀ i, (⟨((b : ℚ≥0) : WithTop ℚ≥0) :: μ.1, List.cons_ne_nil _ _⟩ : Label) <
        l₀'' i := by
      intro i
      rcases hinv₀ i with h' | ⟨i', h'⟩
      · exact h' b le_rfl μ.1
      · refine Subtype.coe_lt_coe.mp ?_
        show _ < (l₀'' i).1
        rw [h']
        exact List.cons_lt_cons_self.mpr (Subtype.coe_lt_coe.mpr (hμ i'))
    refine ⟨_, CobordantSequence.snoc S₀'' (weightedSectionIdeal K d d) d hK' cK' cW' σ s act'
      hσ' hsm' hs' hX' hact'', Fin.snoc (α := fun _ ↦ Label) l₀''
        ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: μ.1, List.cons_ne_nil _ _⟩,
      CobordantSequence.IsLabelling.snoc hlab₀ hKne' _ hμ', ?_, ?_⟩
    · refine ⟨(Fin.snoc_last (α := fun _ ↦ Label) _ _).trans
        (Subtype.ext (congrArg (List.cons _)
          (congrArg Subtype.val (Fin.snoc_last (α := fun _ ↦ Label) μ l).symm))), 𝟙 _, ?_,
        fun e => ?_, inferInstance, by simp, by simp⟩
      · rw [Fin.init_snoc, Fin.init_snoc]
        exact hcat₀
      · rw [Scheme.IdealSheafData.comap_id, h1 e]
    · intro i
      refine Fin.lastCases (n := m + j) ?_ (fun i₀ => ?_) i
      · exact Or.inr ⟨Fin.last j, by simp⟩
      · rcases hinv₀ i₀ with h' | ⟨i', h'⟩
        · exact Or.inl (by simpa only [Fin.snoc_castSucc] using h')
        · exact Or.inr ⟨i'.castSucc, by simp only [Fin.snoc_castSucc]; exact h'⟩

/-- The stage after the block `τ` of Step 2 at the stage `σ0` with number `b`. -/
private def ReBlock (σ0 : GSSigma sB DB f DW) (b : ℕ)
    (τ : GSSigma sB DB σ0.2.2.1 σ0.2.2.2.1) : Prop :=
  ∃ σ1 : GSSigma sB DB f DW,
    (∃ φ, ReCat σ0.2.2.2.2.2.2.1.1 σ0.2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
      τ.2.2.2.2.2.2.1.2 σ1.2.2.2.2.2.2.1.1 σ1.2.2.2.2.2.2.1.2 φ) ∧
    ∀ i (c : ℕ), c < b → ∀ ν : List (WithTop ℚ≥0),
      (⟨((c : ℚ≥0) : WithTop ℚ≥0) :: ν, List.cons_ne_nil _ _⟩ : Label) <
        σ1.2.2.2.2.2.2.1.2 i

private theorem re_block_pack (σ0 : GSSigma sB DB f DW) (b : ℕ)
    (τ : GSSigma sB DB σ0.2.2.1 σ0.2.2.2.1) (n'' : ℕ)
    (actX : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n'').X
      (Over.mk (τ.2.2.1 ≫ sB)))
    (t'' : Fin n'' → Γ(τ.2.1, ⊤))
    (S'' : CobordantSequence sB DB f DW n'' τ.2.1 τ.2.2.1 τ.2.2.2.1 actX t'')
    (l'' : Fin n'' → Label) (hlab : S''.IsLabelling l'')
    (hcat : ReCat σ0.2.2.2.2.2.2.1.1 σ0.2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
      τ.2.2.2.2.2.2.1.2 S'' l'' (𝟙 τ.2.1))
    (hL : ∀ i (c : ℕ), c < b → ∀ ν : List (WithTop ℚ≥0),
      (⟨((c : ℚ≥0) : WithTop ℚ≥0) :: ν, List.cons_ne_nil _ _⟩ : Label) < l'' i) :
    ReBlock σ0 b τ :=
  ⟨⟨n'', τ.2.1, τ.2.2.1, τ.2.2.2.1, actX, t'', ⟨(S'', l''), hlab⟩⟩, ⟨𝟙 _, hcat⟩, hL⟩

/-- One block of Step 2 can be appended: if `σ0` is admissible with balanced running transform,
`b = b(σ0) ≥ a`, every label of `σ0` is larger than every `(c, ν)` with `c ≤ b`, and the
equivariant value `τ` of `(ℐ^cln, b)` is a sequence, then `σ0` followed by `τ` is a labelled
cobordant sequence all of whose labels are larger than every `(c, ν)` with `c < b`. -/
private theorem re_block [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M') {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (σ0 : GSSigma sB DB f DW) (hA : StepsAdm σ0.2.2.2.2.2.2.1.1 𝔞.I 𝔞.m)
    (hbal : IsBalanced sB DB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I)
    {b : ℕ} (hab : 𝔞.m ≤ b)
    (hL : ∀ i (c : ℕ), c ≤ b → ∀ ν : List (WithTop ℚ≥0),
      (⟨((c : ℚ≥0) : WithTop ℚ≥0) :: ν, List.cons_ne_nil _ _⟩ : Label) < σ0.2.2.2.2.2.2.1.2 i)
    (τ : GSSigma sB DB σ0.2.2.1 σ0.2.2.2.1)
    (hτ : @equivariantValue k _ n true M' B σ0.2.1 sB DB σ0.2.2.1 σ0.2.2.2.1
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) σ0.1).X _
      σ0.2.2.2.2.1
      ⟨cleanPart sB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I, b⟩ = some τ) :
    ReBlock σ0 b τ := by
  have hX := gs_isLogSmoothOver σ0.2.2.2.2.2.2.1.1
  have hactS := gs_isLogAction σ0.2.2.2.2.2.2.1.1
  have hstab := gs_stable σ0.2.2.2.2.2.2.1.1 hA
  letI : GrpObj (GSTor k σ0.1).X := torusGrp k σ0.1
  haveI : Smooth (GSTor k σ0.1).X.hom := smooth_torusMon k σ0.1
  letI : ModObj (GSTor k σ0.1).X (Over.mk (σ0.2.2.1 ≫ sB)) := σ0.2.2.2.2.1
  have hcln := comap_smul_cleanPart_eq_comap_snd hX (GSTor k σ0.1).X hactS hbal hstab
  obtain ⟨actX, tX, S, hR⟩ := CobordantSequence.exists_append_of_equivariantValue_eq_some hM'
    σ0.2.2.2.2.2.2.1.1 ⟨cleanPart sB σ0.2.2.1 σ0.2.2.2.1 (𝔞.transform σ0.2.2.2.2.2.2.1.1).I, b⟩
    (ha.trans hab) hcln τ.2.2.2.2.2.2.1.1 τ.2.2.2.2.2.2.1.2 τ.2.2.2.2.2.2.2 hτ
  obtain ⟨t'', S'', l'', hlab, hcat, hinv⟩ := re_cat_ind σ0.2.2.2.2.2.2.1.1
    σ0.2.2.2.2.2.2.1.2 σ0.2.2.2.2.2.2.2 b hL τ.2.2.2.2.2.2.2 actX tX S hR
  exact re_block_pack σ0 b τ (σ0.1 + τ.1) actX t'' S'' l'' hlab hcat (re_lab b _ l'' hinv)

/-! ### Runs -/

/-- The number `b = sup logord(ℐ^cln)` of a stage. -/
private noncomputable abbrev reNum (𝔞 : MarkedIdeal W) (S : GSSigma sB DB f DW) : ℕ∞ :=
  ⨆ w : S.2.1, logOrder S.2.2.1 S.2.2.2.1
    (cleanPart sB S.2.2.1 S.2.2.2.1 (𝔞.transform S.2.2.2.2.2.2.1.1).I) w

/-- Every label of `x` is larger than every label `(c, ν)` with `c ≤ b`. -/
private def ReLInv (b : ℕ) (x : GSSigma sB DB f DW) : Prop :=
  ∀ i (c : ℕ), c ≤ b → ∀ ν : List (WithTop ℚ≥0),
    (⟨((c : ℚ≥0) : WithTop ℚ≥0) :: ν, List.cons_ne_nil _ _⟩ : Label) < x.2.2.2.2.2.2.1.2 i

/-- The first clause of Step 1: `x` is `W` if `ℳ(ℐ) = 𝒪_W`. -/
private def RInit0 (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W)
    (x : GSSigma sB DB f DW) : Prop :=
  monomialSaturation sB f DW 𝔞.I = ⊤ →
    x = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0, ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩

/-- The second clause of Step 1: `x` is the blow-up of `𝒲(ℐ, a)` with label `(∞)` if
`ℳ(ℐ) ≠ 𝒪_W`. -/
private def RInit1 (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W)
    (x : GSSigma sB DB f DW) : Prop :=
  monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
    GSBlow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
      (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩
      x.2.2.2.2.2.2.1.1 x.2.2.2.2.2.2.1.2

/-- One block of Step 2: `y` is the stage `x` followed by its block. -/
private def RStep (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    (𝔞 : MarkedIdeal W) (x y : GSSigma sB DB f DW) : Prop :=
  IsBalanced sB DB x.2.2.1 x.2.2.2.1 (𝔞.transform x.2.2.2.2.2.2.1.1).I ∧
  ∃ b : ℕ, (⨆ w : x.2.1, logOrder x.2.2.1 x.2.2.2.1
      (cleanPart sB x.2.2.1 x.2.2.2.1 (𝔞.transform x.2.2.2.2.2.2.1.1).I) w) = b ∧ 𝔞.m ≤ b ∧
    ∃ τ, @equivariantValue k _ n true M' B x.2.1 sB DB x.2.2.1 x.2.2.2.1
        (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) x.1).X _
        x.2.2.2.2.1
        ⟨cleanPart sB x.2.2.1 x.2.2.2.1 (𝔞.transform x.2.2.2.2.2.2.1.1).I, b⟩ = some τ ∧
      ∃ φ, ReCat x.2.2.2.2.2.2.1.1 x.2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
        τ.2.2.2.2.2.2.1.2 y.2.2.2.2.2.2.1.1 y.2.2.2.2.2.2.1.2 φ

/-- `σ 0, …, σ N` is the initial part of a run of the general construction up to a stage after
`N` blocks. -/
private def RStage (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W) (N : ℕ)
    (σ : ℕ → GSSigma sB DB f DW) : Prop :=
  RInit0 hW 𝔞 (σ 0) ∧ RInit1 hW 𝔞 (σ 0) ∧ ∀ i < N, RStep n M' 𝔞 (σ i) (σ (i + 1))

/-- `σ 0, …, σ N` is a run with `N` blocks and outcome `ρ`. -/
private def RRun (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W) (N : ℕ)
    (σ : ℕ → GSSigma sB DB f DW) (ρ : GSSigma sB DB f DW) : Prop :=
  RStage n M' hW 𝔞 N σ ∧
  IsBalanced sB DB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ∧
  (∃ b : ℕ, (⨆ w : (σ N).2.1, logOrder (σ N).2.2.1 (σ N).2.2.2.1
      (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I)
      w) = b ∧ b < 𝔞.m) ∧
  (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
      (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I = ⊤ → ρ = σ N) ∧
  (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
      (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ≠ ⊤ →
    GSBlow (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
      (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).I
      (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).m
      ⟨[0], List.cons_ne_nil _ _⟩ ρ.2.2.2.2.2.2.1.1 ρ.2.2.2.2.2.2.1.2)

/-- Replacing the stage after `K` blocks by the stage `σ1` after one more block extends an
initial part after `K` blocks to one after `K + 1` blocks. -/
private theorem re_stage_succ {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    {hW : IsLogSmoothOver sB DB f DW} {𝔞 : MarkedIdeal W} {K : ℕ}
    {σ σ' : ℕ → GSSigma sB DB f DW} {σ1 : GSSigma sB DB f DW}
    (hS : RStage n M' hW 𝔞 K σ) (e0 : σ' 0 = σ 0) (eK : ∀ i ≤ K, σ' i = σ i)
    (eK1 : σ' (K + 1) = σ1)
    (hbal : IsBalanced sB DB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I)
    {b : ℕ} (hb : reNum 𝔞 (σ K) = b) (hab : 𝔞.m ≤ b)
    {τ : GSSigma sB DB (σ K).2.2.1 (σ K).2.2.2.1}
    (hτ : @equivariantValue k _ n true M' B (σ K).2.1 sB DB (σ K).2.2.1 (σ K).2.2.2.1
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (σ K).1).X _
      (σ K).2.2.2.2.1
      ⟨cleanPart sB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I, b⟩ =
        some τ)
    {φ : σ1.2.1 ⟶ τ.2.1}
    (hφ : ReCat (σ K).2.2.2.2.2.2.1.1 (σ K).2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
      τ.2.2.2.2.2.2.1.2 σ1.2.2.2.2.2.2.1.1 σ1.2.2.2.2.2.2.1.2 φ) :
    RStage n M' hW 𝔞 (K + 1) σ' := by
  obtain ⟨h0, h0', hst⟩ := hS
  have hK : RStep n M' 𝔞 (σ K) σ1 := ⟨hbal, b, hb, hab, τ, hτ, φ, hφ⟩
  refine ⟨e0 ▸ h0, e0 ▸ h0', fun i hi => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [eK i hi.le, eK (i + 1) hi]
    exact hst i hi
  · rw [eK i le_rfl, eK1]
    exact hK

/-- The recursion of Step 2: an initial part after `K` blocks with number `b_K` extends to a run,
with at most `b_0 + 1 - a` blocks. -/
private theorem re_key [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M') (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    (hBk : ∀ (K : ℕ) (σ : ℕ → GSSigma sB DB f DW) (b : ℕ), RStage n M' hW 𝔞 K σ →
      reNum 𝔞 (σ K) = b → 𝔞.m ≤ b →
      @equivariantValue k _ n true M' B (σ K).2.1 sB DB (σ K).2.2.1 (σ K).2.2.2.1
        (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (σ K).1).X _
        (σ K).2.2.2.2.1
        ⟨cleanPart sB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I, b⟩ ≠
          none)
    (b₀ bK : ℕ) :
    ∀ (K : ℕ) (σ : ℕ → GSSigma sB DB f DW), RStage n M' hW 𝔞 K σ → reNum 𝔞 (σ K) = bK →
      ReLInv bK (σ K) →
      reNum 𝔞 (σ 0) = b₀ → bK + K ≤ b₀ → (K = 0 ∨ 𝔞.m + K ≤ b₀ + 1) →
      ∃ (N : ℕ) (σ' : ℕ → GSSigma sB DB f DW) (ρ : GSSigma sB DB f DW),
        RRun n M' hW 𝔞 N σ' ρ ∧ reNum 𝔞 (σ' 0) = b₀ ∧ N ≤ b₀ + 1 - 𝔞.m := by
  induction bK using Nat.strong_induction_on with
  | _ bK IH =>
  intro K σ hS hbK hL h0 hle hK
  obtain ⟨hS0, hS0', hst⟩ := id hS
  have hKA := gs_key hM' hW ha hclean σ
    (fun {_ _ _ _ _ _} S₁ l₁ b {_ _ _ _ _ _} τ lτ σ' =>
      ∃ φ, ReCat S₁ l₁ b τ lτ σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2 φ)
    (fun {_ _ _ _ _ _} S l K d μ σ' => GSBlow S l K d μ σ'.2.2.2.2.2.2.1.1 σ'.2.2.2.2.2.2.1.2)
    (fun {_ _ _ _ _ _} _ _ _ {_ _ _ _ _ _} _ _ _ h => h)
    (fun {_ _ _ _ _ _} _ _ _ _ _ _ h => h) hS0 hS0' K
    (fun i hi => (hst i hi).2)
  by_cases hlt : bK < 𝔞.m
  · have hL0 : ∀ i, (⟨[0], List.cons_ne_nil _ _⟩ : Label) < (σ K).2.2.2.2.2.2.1.2 i :=
      fun i => by simpa using hL i 0 (Nat.zero_le _) []
    obtain ⟨ρ, hρ, hρ'⟩ := re_final ha (σ K) hKA.1 hKA.2 hL0
    exact ⟨K, σ, ρ, ⟨hS, hKA.2, ⟨bK, hbK, hlt⟩, hρ, hρ'⟩, h0, by omega⟩
  · replace hlt : 𝔞.m ≤ bK := not_lt.mp hlt
    obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp (hBk K σ bK hS hbK hlt)
    obtain ⟨σ1, ⟨φ, hφ⟩, hL1⟩ := re_block hM' ha (σ K) hKA.1 hKA.2 hlt hL τ hτ
    obtain ⟨σ', e0, eK, eK1⟩ : ∃ σ' : ℕ → GSSigma sB DB f DW,
        σ' 0 = σ 0 ∧ (∀ i ≤ K, σ' i = σ i) ∧ σ' (K + 1) = σ1 :=
      ⟨Function.update σ (K + 1) σ1, Function.update_of_ne (by omega) _ _,
        fun i hi => Function.update_of_ne (by omega) _ _, Function.update_self _ _ _⟩
    have hS' : RStage n M' hW 𝔞 (K + 1) σ' :=
      re_stage_succ hS e0 eK eK1 hKA.2 hbK hlt hτ hφ
    obtain ⟨hS'0, hS'0', hst'⟩ := id hS'
    have hbK' : reNum 𝔞 (σ' K) = bK := by rw [eK K le_rfl]; exact hbK
    obtain ⟨-, b', hb', hb'le⟩ := nd_key hM' hW ha hclean σ'
      (fun {_ _ _ _ _ _} S₁ l₁ b {_ _ _ _ _ _} τ lτ σ'' =>
        ∃ φ, ReCat S₁ l₁ b τ lτ σ''.2.2.2.2.2.2.1.1 σ''.2.2.2.2.2.2.1.2 φ)
      (fun {_ _ _ _ _ _} S l K d μ σ'' =>
        GSBlow S l K d μ σ''.2.2.2.2.2.2.1.1 σ''.2.2.2.2.2.2.1.2)
      (fun {_ _ _ _ _ _} _ _ _ {_ _ _ _ _ _} _ _ _ h => h)
      (fun {_ _ _ _ _ _} _ _ _ _ _ _ h => h) hS'0 hS'0' K
      (fun i hi => ⟨(hst' i hi).1, (hst' i hi).2⟩) bK hbK'
    have hb1 : 1 ≤ bK := ha.trans hlt
    have hL1' : ReLInv b' σ1 := fun i c hc ν => hL1 i c (by omega) ν
    have h0' : reNum 𝔞 (σ' 0) = b₀ := by rw [e0]; exact h0
    exact IH b' (by omega) (K + 1) σ' hS' hb' (eK1 ▸ hL1') h0' (by omega) (Or.inr (by omega))

/-- Runs exist, under the hypotheses (a) and (b) of
`IsLogOrderReductionFunctor.exists_generalConstruction_run`. -/
private theorem re_core [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M') (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    (hA0 : ∀ σ : ℕ → GSSigma sB DB f DW, RStage n M' hW 𝔞 0 σ → reNum 𝔞 (σ 0) ≠ ⊤)
    (hBk : ∀ (K : ℕ) (σ : ℕ → GSSigma sB DB f DW) (b : ℕ), RStage n M' hW 𝔞 K σ →
      reNum 𝔞 (σ K) = b → 𝔞.m ≤ b →
      @equivariantValue k _ n true M' B (σ K).2.1 sB DB (σ K).2.2.1 (σ K).2.2.2.1
        (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) (σ K).1).X _
        (σ K).2.2.2.2.1
        ⟨cleanPart sB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I, b⟩ ≠
          none) :
    ∃ (N : ℕ) (σ : ℕ → GSSigma sB DB f DW) (ρ : GSSigma sB DB f DW),
      RRun n M' hW 𝔞 N σ ρ ∧ ∃ b₀ : ℕ, reNum 𝔞 (σ 0) = b₀ ∧ N ≤ b₀ + 1 - 𝔞.m := by
  obtain ⟨σ0, h0, h0', hL0⟩ := re_stage0 (sB := sB) (DB := DB) hW ha
  have hS0 : RStage n M' hW 𝔞 0 (fun _ => σ0) :=
    ⟨h0, h0', fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  obtain ⟨b₀, hb₀⟩ := ENat.ne_top_iff_exists.mp (hA0 _ hS0)
  obtain ⟨N, σ, ρ, hR, h0'', hN⟩ := re_key hM' hW ha hclean hBk b₀ b₀ 0 (fun _ => σ0) hS0
    hb₀.symm (fun i c _ ν => hL0 i c ν) hb₀.symm (by simp) (Or.inl rfl)
  exact ⟨N, σ, ρ, hR, b₀, h0'', hN⟩

/-- A choice made under a hypothesis that holds is not `none`. -/
private theorem re_dite_ne {α : Type*} {p : Prop} (x : p → α) (hp : p) :
    @dite (Option α) p (Classical.propDecidable p) (fun h => some (x h)) (fun _ => none) ≠
      none := by
  rw [dif_pos hp]
  exact Option.some_ne_none _

/-- A run makes the general construction a sequence. -/
private theorem re_gc {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w),
      (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {N : ℕ} {σ : ℕ → GSSigma sB DB f DW} {ρ : GSSigma sB DB f DW}
    (hR : RRun n M' hW 𝔞 N σ ρ) :
    generalConstruction k n M' sB DB f DW 𝔞 ≠ none := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hR
  refine re_dite_ne _ ?_
  exact ⟨ρ, ⟨hB, hW, hdim, ha⟩, hclean, N, σ, h1, h2, h3, h4⟩

end RunExistsAux

/-- **Runs of the general construction exist.** Let `M'` be an order reduction functor on
`𝒞_n^max` over an algebraically closed field of characteristic zero and `(W, ℐ, a) ∈ 𝒞_n` with
`ℐ` log clean. Suppose that (a) the stage `0` of every initial part after `0` blocks has a finite
number `b_0`, and (b) for every initial part up to a stage after `k` blocks whose number `b_k` is
finite with `b_k ≥ a`, the equivariant value `M'^{T_k}(W_k, ℐ_k^cln, b_k)` is a sequence. Then a
run of `𝓖(M')` on `(W, ℐ, a)` exists, with at most `b_0 + 1 - a` blocks, and the value
`𝓖(M')(W, ℐ, a)` is a sequence. -/
@[mmp "prop_tzn1_al_general_case_run_exists"]
public theorem IsLogOrderReductionFunctor.exists_generalConstruction_run
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
    {M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})}
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I) :
    -- equality of the labelled sequences `(S₁, l₁)` and `(S₂, l₂)` on `W`, through the
    -- identification `φ` of their last stages
    let LEqAt : ∀ {n₁ : ℕ} {X₁ : Scheme.{u}} {fX₁ : X₁ ⟶ B} {DX₁ : X₁.IdealSheafData}
        {act₁ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₁).X
          (Over.mk (fX₁ ≫ sB))}
        {t₁ : Fin n₁ → Γ(X₁, ⊤)},
        CobordantSequence sB DB f DW n₁ X₁ fX₁ DX₁ act₁ t₁ → (Fin n₁ → Label) →
        ∀ {n₂ : ℕ} {X₂ : Scheme.{u}} {fX₂ : X₂ ⟶ B} {DX₂ : X₂.IdealSheafData}
          {act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
            (Over.mk (fX₂ ≫ sB))}
          {t₂ : Fin n₂ → Γ(X₂, ⊤)},
        CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
          (X₂ ⟶ X₁) → Prop :=
      fun {_ _ _ _ _ _} S₁ l₁ {n₂ X₂ fX₂ DX₂ act₂ t₂} S₂ l₂ φ ↦
        CobordantSequence.rec
          (motive := fun n₁ X₁ _ _ _ _ _ ↦ (Fin n₁ → Label) →
            ∀ (n₂ : ℕ) (X₂ : Scheme.{u}) (fX₂ : X₂ ⟶ B) (DX₂ : X₂.IdealSheafData)
              (act₂ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n₂).X
                (Over.mk (fX₂ ≫ sB)))
              (t₂ : Fin n₂ → Γ(X₂, ⊤)),
              CobordantSequence sB DB f DW n₂ X₂ fX₂ DX₂ act₂ t₂ → (Fin n₂ → Label) →
                (X₂ ⟶ X₁) → Prop)
          (fun _ _ _ _ _ _ _ _ S₂ _ φ ↦
            CobordantSequence.rec (motive := fun _ X₂ _ _ _ _ _ ↦ (X₂ ⟶ W) → Prop)
              (fun _ φ ↦ φ = 𝟙 W)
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
    -- `σ` is `(S₁, l₁)` followed by the block `(τ, lτ)` on its last stage, each label `λ` of `τ`
    -- being replaced by `(b, λ)`
    let Cat : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) → ℕ →
        ∀ {j : ℕ} {Xτ : Scheme.{u}} {fXτ : Xτ ⟶ B} {DXτ : Xτ.IdealSheafData}
          {actτ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) j).X
            (Over.mk (fXτ ≫ sB))}
          {tτ : Fin j → Γ(Xτ, ⊤)},
        CobordantSequence sB DB fX DX j Xτ fXτ DXτ actτ tτ → (Fin j → Label) →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {_ _ _ _ _ _} S₁ l₁ b {_ Xτ _ _ _ _} τ lτ σ ↦
        ∃ φ : σ.2.1 ⟶ Xτ,
          CobordantSequence.rec
            (motive := fun j Xτ _ _ _ _ _ ↦ (Fin j → Label) →
              ∀ (n' : ℕ) (X' : Scheme.{u}) (fX' : X' ⟶ B) (DX' : X'.IdealSheafData)
                (act' : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                  (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n').X
                  (Over.mk (fX' ≫ sB)))
                (t' : Fin n' → Γ(X', ⊤)),
                CobordantSequence sB DB f DW n' X' fX' DX' act' t' → (Fin n' → Label) →
                  (X' ⟶ Xτ) → Prop)
            (fun _ _ _ _ _ _ _ _ S' l' φ ↦ LEqAt S₁ l₁ S' l' φ)
            (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l' φ ↦
              CobordantSequence.rec
                (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
                (fun _ _ _ ↦ False)
                (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l' φ ↦
                  l' (Fin.last m') =
                      ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1, List.cons_ne_nil _ _⟩ ∧
                  ∃ φ₀ : X'₀ ⟶ Xτ₀,
                    ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
                    (∀ e : ℤ,
                      (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
                    IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
                S' l' φ)
            τ lτ σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2.1 σ.2.2.2.2.2.2.1.1
            σ.2.2.2.2.2.2.1.2 φ
    -- `σ` is `(S, l)` followed by one cobordant blow-up along the centre `K^{1/d}`, with label `μ`
    let Blow : ∀ {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
        {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB))}
        {t : Fin m → Γ(X, ⊤)},
        CobordantSequence sB DB f DW m X fX DX act t → (Fin m → Label) →
        X.IdealSheafData → ℕ → Label →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop :=
      fun {_ X _ _ _ _} S l K d μ σ ↦
        CobordantSequence.rec (motive := fun n' _ _ _ _ _ _ ↦ (Fin n' → Label) → Prop)
          (fun _ _ ↦ False)
          (fun {m' X'₀ _ _ _ _} S'₀ K' d' _ _ _ {_} _ _ _ _ _ _ _ _ _ l' ↦
            l' (Fin.last m') = μ ∧
            ∃ φ₀ : X'₀ ⟶ X, LEqAt S l S'₀ (Fin.init l') φ₀ ∧
              ∀ e : ℤ, (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e)
          σ.2.2.2.2.2.2.1.1 σ.2.2.2.2.2.2.1.2
    -- the number `b_i = sup logord(ℐ_i^cln)` of a stage, in `ℕ∞`
    let number : (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → ℕ∞ := fun S ↦
      ⨆ w : S.2.1, logOrder S.2.2.1 S.2.2.2.1
        (cleanPart sB S.2.2.1 S.2.2.2.1 (𝔞.transform S.2.2.2.2.2.2.1.1).I) w
    -- `σ 0, …, σ N` is the initial part of a run of the general construction on `(W, ℐ, a)`, up
    -- to a stage of Step 2 after Step 1 and `N` blocks
    let Stage : ℕ → (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) → Prop := fun N σ ↦
      -- Step 1
      (monomialSaturation sB f DW 𝔞.I = ⊤ →
        σ 0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
          ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) ∧
      (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
        Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
          (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩ (σ 0)) ∧
      -- Step 2, `N` blocks: `ℐ_i` balanced, `a ≤ b_i < ∞`, `τ_i` a sequence, appended
      (∀ i < N,
        IsBalanced sB DB (σ i).2.2.1 (σ i).2.2.2.1
          (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I ∧
        ∃ b : ℕ, (⨆ w : (σ i).2.1, logOrder (σ i).2.2.1 (σ i).2.2.2.1
            (cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1 (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I)
            w) = b ∧ 𝔞.m ≤ b ∧
          ∃ τ, @equivariantValue k _ n true M' B (σ i).2.1 sB DB (σ i).2.2.1 (σ i).2.2.2.1
              (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
                (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
                (σ i).1).X _ (σ i).2.2.2.2.1
              ⟨cleanPart sB (σ i).2.2.1 (σ i).2.2.2.1
                (𝔞.transform (σ i).2.2.2.2.2.2.1.1).I, b⟩ = some τ ∧
            Cat (σ i).2.2.2.2.2.2.1.1 (σ i).2.2.2.2.2.2.1.2 b τ.2.2.2.2.2.2.1.1
              τ.2.2.2.2.2.2.1.2 (σ (i + 1)))
    -- `σ 0, …, σ N` is a run with `N` blocks and outcome `ρ`
    let Run : ℕ → (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) →
        (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
          (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
            (Over.mk (fX ≫ sB)))
          (s : Fin m → Γ(X, ⊤)),
          {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
            p.1.IsLabelling p.2}) → Prop := fun N σ ρ ↦
      Stage N σ ∧
      -- Step 2, stopped: `ℐ_N` balanced, `b_N < a`
      IsBalanced sB DB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ∧
      (∃ b : ℕ, (⨆ w : (σ N).2.1, logOrder (σ N).2.2.1 (σ N).2.2.2.1
          (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I)
          w) = b ∧ b < 𝔞.m) ∧
      -- Step 3
      (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I = ⊤ → ρ = σ N) ∧
      (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
          (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ≠ ⊤ →
        Blow (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
          (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
            (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).I
          (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
            (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).m
          ⟨[0], List.cons_ne_nil _ _⟩ ρ)
    -- (a) the number `b_0` of the stage `0` of an initial part after `0` blocks is finite
    (∀ σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2},
      Stage 0 σ → number (σ 0) ≠ ⊤) →
    -- (b) at the stage `K` of an initial part after `K` blocks with finite number `b ≥ a`, the
    -- equivariant value `M'^{T_K}(W_K, ℐ_K^cln, b)` is a sequence
    (∀ (K : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) (b : ℕ),
      Stage K σ → number (σ K) = b → 𝔞.m ≤ b →
        @equivariantValue k _ n true M' B (σ K).2.1 sB DB (σ K).2.2.1 (σ K).2.2.2.1
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
            (σ K).1).X _ (σ K).2.2.2.2.1
          ⟨cleanPart sB (σ K).2.2.1 (σ K).2.2.2.1
            (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I, b⟩ ≠ none) →
    -- a run with at most `max(b₀ - a + 1, 0)` blocks exists, and `𝓖(M')(W, ℐ, a)` is a sequence
    (∃ (N : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2})
      (ρ : Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}),
      Run N σ ρ ∧ ∃ b₀ : ℕ, number (σ 0) = b₀ ∧ N ≤ b₀ + 1 - 𝔞.m) ∧
    MMP.generalConstruction k n M' sB DB f DW 𝔞 ≠ none := by
  intro LEqAt Cat Blow number Stage Run ha0 hblock
  obtain ⟨N, σ, ρ, hR, hb⟩ := re_core hM' hW ha hclean ha0 hblock
  exact ⟨⟨N, σ, ρ, hR, hb⟩, re_gc hB hW hdim ha hclean hR⟩

end MMP

end
