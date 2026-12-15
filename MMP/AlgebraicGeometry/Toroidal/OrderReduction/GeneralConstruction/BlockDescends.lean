module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Replace
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.BlocksPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.EmptyBlock
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.TransformPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.PullbackCleanPart
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.SliceCover
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.SliceValuesSpread
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.StageSequence
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.MarkedIdealRestriction
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Full
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackSliceChart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalOrderCriterion
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.LogOrder
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.SliceChart.Exists
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.EquivariantIso
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique

/-!
# Blocks of the general construction descend along étale covers

Let `n ≥ 0`, let `𝓜'` be an order reduction functor on `𝒞_n^max`
(`IsLogOrderReductionFunctor k n true`), let `(W, ℐ, a) ∈ 𝒞_n` with `ℐ` logarithmically clean,
and let `g_j : Y_j ⟶ W` (`j < r`) be étale and jointly surjective, each `Y_j` a `B`-scheme via
`f ∘ g_j` with boundary `g_j⁻¹(D_W)_red`, such that `(Y_j, g_j^*ℐ, a) ∈ 𝒞_n` and every value
`𝓖(𝓜')(Y_j, g_j^*ℐ, a)` of the general construction (`generalConstruction`) is a sequence. Let
`σ_0, …, σ_K` be an initial part of a run of `𝓖(𝓜')` on `(W, ℐ, a)` up to a stage of Step 2 after
`K` blocks whose number `b_K = sup_{W_K} logord(ℐ_K^cln)` is finite with `b_K ≥ a`. Then the
equivariant value `𝓜'^{T_K}(W_K, ℐ_K^cln, b_K)` (`equivariantValue`) is a sequence.

The proof computes the values on the reduced pullbacks of `σ_K` to the `Y_j`, which are stages of
runs on `(Y_j, g_j^*ℐ, a)` with the same number, spreads them to the slice charts of
`Y_j ×_W W_K`, and descends through the slice cover by condition (OR3) of `𝓜'`.

## Main results

* `IsLogOrderReductionFunctor.equivariantValue_ne_none_of_etale`: the block at a stage with finite
  number `b ≥ a` is a sequence.

## Implementation notes

* The comparisons `LEqAt`, `Cat` and `Blow` of labelled sequences, the number of a stage and the
  predicate `Stage K σ` of an initial part up to a stage after `K` blocks are written out verbatim
  as in `IsLogOrderReductionFunctor.generalConstruction_runs_unique`. The number is a supremum in
  `ℕ∞`; "finite with `b_K ≥ a`" is `number (σ K) = b` for some `b : ℕ` with `a ≤ b`.
* The class `𝒞_n` on `W` is written out as in `generalConstruction`; the étale cover and the
  structures on the `Y_j` are those of condition (OR3) in `IsLogOrderReductionFunctor`. "Is a
  sequence" is `≠ none`.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field is algebraically closed
  of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace BlockDescendsAux

variable {k : Type u} [Field k]

/-- Clause (i) of an equivariant value which is a sequence: the value of `F` at the restriction
to the slice of every slice chart is a sequence. -/
private theorem ne_none_of_equivariantValue_ne_none {n : ℤ} {maxOrder : Bool} {F : EvIso.FT k}
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {G : Over (Spec (.of k))} [MonObj G] [ModObj G (Over.mk (f ≫ sB))]
    {𝔞 : MarkedIdeal W} (h : equivariantValue k n maxOrder F sB DB f DW G 𝔞 ≠ none)
    (ρ : SliceChart G sB DB f DW) :
    F sB DB ρ.fS ρ.DS ⟨(𝔞.I.comap ρ.ρ.left).comap
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ G ⊗ _).left, 𝔞.m⟩ ≠ none := by
  obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp h
  obtain ⟨m, X, fX, DX, act, s, ⟨⟨S, l⟩, hl⟩⟩ := τ
  exact ((EvIso.value_spec hτ).1 ρ).2

/-- One piece of the cover: if `g : Y ⟶ W` is étale and the equivariant value at the pulled-back
ideal on the last stage `Z` of a reduced pullback `g^*S` is a sequence, then on the last stage
`P = Y ×_W X` of the full pullback, with its action of `T_i` and projection `q : P ⟶ X`, the
values of `F` at all slice restrictions of `q^*J` are sequences. -/
private theorem piece [IsAlgClosed k] [CharZero k] {n : ℤ} {M' : EvIso.FT k}
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {s : Fin i → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW i X fX DX act s) (l : Fin i → Label)
    {J : X.IdealSheafData} {b : ℕ} (hb : 1 ≤ b)
    (hJ : J.comap act.smul.left = J.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hmax : MarkedIdeal.HasMaximalLogOrder fX DX ⟨J, b⟩)
    {Y : Scheme.{u}} (g : Y ⟶ W) [Etale g]
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical y),
      (c.relativeLogDimension : ℤ) ≤ n)
    {mZ : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (GSTor k mZ).X (Over.mk (fZ ≫ sB))} {tZ : Fin mZ → Γ(Z, ⊤)}
    {SZ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical mZ Z fZ DZ actZ tZ}
    {lZ : Fin mZ → Label} {h : Z ⟶ X} (H : CobordantSequence.IsReducedPullback g S l SZ lZ h)
    (hV : @equivariantValue k _ n true M' B Z sB DB fZ DZ (GSTor k mZ).X _ actZ
      ⟨J.comap h, b⟩ ≠ none) :
    ∃ (P : Scheme.{u}) (q : P ⟶ X) (actP : ModObj (GSTor k i).X (Over.mk ((q ≫ fX) ≫ sB))),
      Etale q ∧ actP.smul.left ≫ q = (_ ◁ Over.homMk q ≫ act.smul).left ∧
      (∀ (x : X) (y : Y), (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S).base x =
          g.base y → ∃ p : P, q.base p = x) ∧
      ∀ ρ : @SliceChart k _ B P (GSTor k i).X _ sB DB (q ≫ fX) actP (DX.comap q).radical,
        (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB ρ.fS ρ.DS ∧
          (∀ (x : ρ.S) (c : ToroidalChartOverBase sB DB ρ.fS ρ.DS x),
            (c.relativeLogDimension : ℤ) ≤ n) ∧ 1 ≤ b ∧
          MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
            ⟨((J.comap q).comap ρ.ρ.left).comap
              (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, b⟩) ∧
        M' sB DB ρ.fS ρ.DS ⟨((J.comap q).comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, b⟩ ≠ none := by
  obtain ⟨P, q, π₁, actP, hpb, hq, hπ, ⟨SP⟩⟩ := S.exists_pullback_of_smooth g
  haveI : Etale q := MorphismProperty.of_isPullback (P := @Etale) hpb.flip ‹_›
  obtain ⟨hfZ, e, hme, κ, δ, α, hκm, hδm, hiso, hκ, hαp, hαq, -, hαD, -⟩ :=
    H.exists_iso_pullback_of_smooth q π₁ hpb
  obtain ⟨ρZ, hρZ⟩ := SZ.exists_sliceChart_surjective
  haveI := hκm
  haveI := hδm
  haveI := hiso
  obtain ⟨ρP, -, hEt, hsm, hcomp, hcomap, hsurjP, -, hL, -⟩ :=
    SliceChart.exists_chart_of_iso_pullback S SZ hfZ hpb actP hq hπ κ δ hκ α hαp hαq hαD ρZ
  let ρP' : @SliceChart k _ B P (GSTor k i).X _ sB DB (q ≫ fX) actP (DX.comap q).radical :=
    @SliceChart.mk k _ B P _ _ sB DB (q ≫ fX) actP _ ρZ.S ρZ.fS ρZ.DS ρZ.isLogSmoothOver ρP hEt
      hsm hcomp hcomap
  have hv₀ : M' sB DB ρP'.fS ρP'.DS ⟨((J.comap q).comap ρP'.ρ.left).comap
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρP'.fS ≫ sB) ⟶ _ ⊗ _).left, b⟩ ≠ none := by
    show M' sB DB ρZ.fS ρZ.DS ⟨((J.comap q).comap ρP.left).comap
      (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρZ.fS ≫ sB) ⟶ _ ⊗ _).left, b⟩ ≠ none
    rw [hL J]
    exact ne_none_of_equivariantValue_ne_none hV ρZ
  -- stability and maximal order of `q^* J`
  have hstab : (J.comap q).comap actP.smul.left =
      (J.comap q).comap (snd (GSTor k i).X (Over.mk ((q ≫ fX) ≫ sB))).left := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hq,
      Over.comp_left, Scheme.IdealSheafData.comap_comp, hJ, ← Scheme.IdealSheafData.comap_comp,
      ← Over.comp_left, whiskerLeft_snd, Over.comp_left]
    rfl
  have hX : IsLogSmoothOver sB DB fX DX := gs_isLogSmoothOver S
  have hmaxP : MarkedIdeal.HasMaximalLogOrder (q ≫ fX) (DX.comap q).radical
      ⟨J.comap q, b⟩ := by
    rw [MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top]
    have h0 := (MarkedIdeal.hasMaximalLogOrder_iff_logDerivativeIdeal_eq_top fX DX ⟨J, b⟩).1 hmax
    show logDerivativeIdeal (q ≫ fX) (DX.comap q).radical b (J.comap q) = ⊤
    rw [hX.logDerivativeIdeal_comap_of_smooth q J b]
    rw [show logDerivativeIdeal fX DX b J = ⊤ from h0]
    exact Scheme.IdealSheafData.comap_top _
  obtain ⟨hall, -⟩ := CobordantSequence.sliceValue_ne_none_of_sliceChart_surjective hM' SP hB hYn
    (𝔞 := ⟨J.comap q, b⟩) hmaxP hb hstab ρP' (hsurjP hρZ) hv₀
  refine ⟨P, q, actP, inferInstance, hq, fun x y hxy => ?_, hall⟩
  obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hpb x y hxy
  exact ⟨p, hp⟩

/-- A dependent if-then-else whose negative branch is `none` and whose value is not `none` has its
condition satisfied. -/
private theorem of_dite_ne_none {α : Type*} {P : Prop} {_ : Decidable P} {a : P → Option α}
    (h : dite P a (fun _ => none) ≠ none) : P := by
  by_contra hc
  exact h (dif_neg hc)

/-- The preimage of a reduced closed subscheme along a smooth morphism is reduced. -/
private theorem radical_comap_eq_comap_of_smooth {X Y : Scheme.{u}} (I : Y.IdealSheafData)
    [IsReduced I.subscheme] (g : X ⟶ Y) [Smooth g] : (I.comap g).radical = I.comap g := by
  haveI : IsReduced (Limits.pullback g I.subschemeι) :=
    isReduced_of_smooth (Limits.pullback.snd g I.subschemeι)
  haveI : IsReduced (I.comap g).subscheme := isReduced_of_isOpenImmersion (I.comapIso g).hom
  rw [← Scheme.IdealSheafData.vanishingIdeal_support]
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- Descent of the block through the étale cover: if over every piece `Y_j` of an étale cover the
equivariant value at the pulled-back ideal on the last stage of a reduced pullback is a
sequence, then so is the equivariant value `F^{T_i}(X, J, b)`. -/
private theorem descend [IsAlgClosed k] [CharZero k] {n : ℤ} {M' : EvIso.FT k}
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB)
    (hdim : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {s : Fin i → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW i X fX DX act s) (l : Fin i → Label)
    {J : X.IdealSheafData} {b : ℕ} (hb : 1 ≤ b)
    (hJ : J.comap act.smul.left = J.comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hmax : MarkedIdeal.HasMaximalLogOrder fX DX ⟨J, b⟩)
    (r : ℕ) (Y : Fin r → Scheme.{u}) (g : ∀ j, Y j ⟶ W) (hg : ∀ j, Etale (g j))
    (hsurj : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    (hYn : ∀ j (y : Y j) (c : ToroidalChartOverBase sB DB (g j ≫ f) (DW.comap (g j)).radical y),
      (c.relativeLogDimension : ℤ) ≤ n)
    (hV : ∀ j, ∃ (mZ : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B) (DZ : Z.IdealSheafData)
        (actZ : ModObj (GSTor k mZ).X (Over.mk (fZ ≫ sB))) (tZ : Fin mZ → Γ(Z, ⊤))
        (SZ : CobordantSequence sB DB (g j ≫ f) (DW.comap (g j)).radical mZ Z fZ DZ actZ tZ)
        (lZ : Fin mZ → Label) (h : Z ⟶ X),
        CobordantSequence.IsReducedPullback (g j) S l SZ lZ h ∧
        @equivariantValue k _ n true M' B Z sB DB fZ DZ (GSTor k mZ).X _ actZ
          ⟨J.comap h, b⟩ ≠ none) :
    @equivariantValue k _ n true M' B X sB DB fX DX (GSTor k i).X _ act ⟨J, b⟩ ≠ none := by
  have hpc : ∀ j, ∃ (P : Scheme.{u}) (q : P ⟶ X)
      (actP : ModObj (GSTor k i).X (Over.mk ((q ≫ fX) ≫ sB))),
      Etale q ∧ actP.smul.left ≫ q = (_ ◁ Over.homMk q ≫ act.smul).left ∧
      (∀ (x : X) (y : Y j), (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S).base x =
          (g j).base y → ∃ p : P, q.base p = x) ∧
      ∀ ρ : @SliceChart k _ B P (GSTor k i).X _ sB DB (q ≫ fX) actP (DX.comap q).radical,
        (IsSNCBase sB DB ∧ IsLogSmoothOver sB DB ρ.fS ρ.DS ∧
          (∀ (x : ρ.S) (c : ToroidalChartOverBase sB DB ρ.fS ρ.DS x),
            (c.relativeLogDimension : ℤ) ≤ n) ∧ 1 ≤ b ∧
          MarkedIdeal.HasMaximalLogOrder ρ.fS ρ.DS
            ⟨((J.comap q).comap ρ.ρ.left).comap
              (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, b⟩) ∧
        M' sB DB ρ.fS ρ.DS ⟨((J.comap q).comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left, b⟩ ≠ none :=
    fun j => by
      obtain ⟨mZ, Z, fZ, DZ, actZ, tZ, SZ, lZ, h, H, hVj⟩ := hV j
      haveI := hg j
      exact piece hM' hB S l hb hJ hmax (g j) (hYn j) H hVj
  choose P q actP hqet hq hqs hall using hpc
  letI : GrpObj (GSTor k i).X := torusGrp k i
  letI := act
  haveI : ∀ j, Etale (q j) := hqet
  letI : ∀ j, ModObj (GSTor k i).X (Over.mk ((q j ≫ fX) ≫ sB)) := actP
  have hX := gs_isLogSmoothOver S
  haveI := hX.isReduced
  have hrad : ∀ j, (DX.comap (q j)).radical = DX.comap (q j) := fun j =>
    radical_comap_eq_comap_of_smooth DX (q j)
  refine CobordantSequence.equivariantValue_ne_none hM' S ⟨J, b⟩ hJ (fun ρ => ?_)
  have hC := S.mem_maxOrderClass_of_sliceChart hB hdim hmax hb hJ ρ
  refine ⟨⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun _ => hC.2.2.2.2⟩, ?_⟩
  have hpe : ∀ j, ModObj.smul (M := (GSTor k i).X) (X := Over.mk ((q j ≫ fX) ≫ sB)) ≫
      (Over.homMk (q j) : Over.mk ((q j ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB)) =
      (GSTor k i).X ◁ (Over.homMk (q j) : Over.mk ((q j ≫ fX) ≫ sB) ⟶ Over.mk (fX ≫ sB)) ≫
        ModObj.smul (M := (GSTor k i).X) (X := Over.mk (fX ≫ sB)) := fun j =>
    Over.OverMorphism.ext (hq j)
  have hsq : ∀ x : X, ∃ j, ∃ y : P j, q j y = x := by
    intro x
    obtain ⟨j, y, hy⟩ := hsurj ((CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
      (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S).base x)
    obtain ⟨p, hp⟩ := hqs j x y hy.symm
    exact ⟨j, p, hp⟩
  obtain ⟨ρP, g', hg', hg's⟩ := ρ.exists_sliceChart_of_etale_cover q hpe hsq
  refine hM'.2.2.2 sB DB ρ.fS ρ.DS _ ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, fun _ => hC.2.2.2.2⟩
    r (fun j => (ρP j).S) (fun j => (g' j).left) (fun j => (hg' j).1)
    (fun x => (hg's x).elim fun j hj => hj.elim fun y hy => ⟨j, y, hy⟩) (fun j => ?_) (fun j => ?_)
  all_goals
    let ρQ : @SliceChart k _ B (P j) (GSTor k i).X _ sB DB (q j ≫ fX) (actP j)
        (DX.comap (q j)).radical :=
      { ρP j with comap_eq := by rw [hrad j]; exact (ρP j).comap_eq }
    obtain ⟨hCj, hFj⟩ := hall j ρQ
    have hI : ((J.comap (q j)).comap ρQ.ρ.left).comap
        (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρQ.fS ≫ sB) ⟶ _ ⊗ _).left =
        ((J.comap ρ.ρ.left).comap
          (lift (toUnit _ ≫ MonObj.one) (𝟙 _) : Over.mk (ρ.fS ≫ sB) ⟶ _ ⊗ _).left).comap
          (g' j).left := (hg' j).2.2.2.2 J
    rw [hI] at hCj hFj
    dsimp only
    rw [(hg' j).2.1, ← (hg' j).2.2.1]
  · exact ⟨hCj.1, hCj.2.1, hCj.2.2.1, hCj.2.2.2.1, fun _ => hCj.2.2.2.2⟩
  · exact hFj

/-- The equivariant value at the clean part of the running transform is transported along an
equality of labelled sequences: if it is a sequence at `S`, it is one at `S'`. -/
private theorem ne_none_of_equalThrough [IsAlgClosed k] [CharZero k] {n : ℤ} {M' : EvIso.FT k}
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W}
    {m : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k m).X (Over.mk (fX ≫ sB))} {t : Fin m → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW m X fX DX act t) (l : Fin m → Label)
    {m' : ℕ} {X' : Scheme.{u}} {fX' : X' ⟶ B} {DX' : X'.IdealSheafData}
    {act' : ModObj (GSTor k m').X (Over.mk (fX' ≫ sB))} {t' : Fin m' → Γ(X', ⊤)}
    (S' : CobordantSequence sB DB f DW m' X' fX' DX' act' t') (l' : Fin m' → Label)
    (φ : X' ⟶ X) (hφ : GSLEq S l S' l' φ) (hadm : 𝔞.IsAdmissible S)
    (hbal : IsBalanced sB DB fX DX (𝔞.transform S).I)
    (hst : (𝔞.transform S).I.comap act.smul.left =
      (𝔞.transform S).I.comap (snd _ (Over.mk (fX ≫ sB))).left)
    {b : ℕ} (hb : 1 ≤ b)
    (τ : Σ (m₀ : ℕ) (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ B) (D₀ : X₀.IdealSheafData)
      (a₀ : ModObj (GSTor k m₀).X (Over.mk (f₀ ≫ sB))) (s₀ : Fin m₀ → Γ(X₀, ⊤)),
      {p : CobordantSequence sB DB fX DX m₀ X₀ f₀ D₀ a₀ s₀ × (Fin m₀ → Label) //
        p.1.IsLabelling p.2})
    (hτ : @equivariantValue k _ n true M' B X sB DB fX DX (GSTor k m).X _ act
      ⟨cleanPart sB fX DX (𝔞.transform S).I, b⟩ = some τ) :
    @equivariantValue k _ n true M' B X' sB DB fX' DX' (GSTor k m').X _ act'
      ⟨cleanPart sB fX' DX' (𝔞.transform S').I, b⟩ ≠ none := by
  have hm := ru_length S l S' l' φ hφ
  subst hm
  have hinv := ru_invariants 𝔞 S l S' l' φ hφ hadm
  have hmh := CobordantSequence.exists_isModHom_of_equalThrough S l S' l' φ hφ
  refine hmh.2.2.2.2.elim fun α hαm => ?_
  have hf : α.left ≫ fX = fX' := hαm.1 ▸ hmh.2.1
  have hD : DX.comap α.left = DX' := hαm.1 ▸ hmh.2.2.1
  have hcl : cleanPart sB fX' DX' (𝔞.transform S').I =
      (cleanPart sB fX DX (𝔞.transform S).I).comap α.left := hαm.1 ▸ hinv.2.1
  have hiso : IsIso α.left := hαm.1 ▸ hmh.2.2.2.1
  haveI : IsIso ((Over.forget (Spec (.of k))).map α) := hiso
  haveI : IsIso α := isIso_of_reflects_iso α (Over.forget _)
  have hX := gs_isLogSmoothOver S
  have hX' := gs_isLogSmoothOver S'
  have hact := gs_isLogAction S
  have hact' := gs_isLogAction S'
  have hcln : (cleanPart sB fX DX (𝔞.transform S).I).comap
        (ModObj.smul (M := (GSTor k m).X) (X := Over.mk (fX ≫ sB))).left =
      (cleanPart sB fX DX (𝔞.transform S).I).comap
        (snd (GSTor k m).X (Over.mk (fX ≫ sB))).left := by
    letI : GrpObj (GSTor k m).X := torusGrp k m
    haveI : Smooth (GSTor k m).X.hom := smooth_torusMon k m
    exact comap_smul_cleanPart_eq_comap_snd hX (GSTor k m).X hact hbal hst
  have hval := @equivariantValue_comap_eq_some_of_isIso k _ _ n true M' hM' B X X' sB DB fX DX
    fX' DX' hX hX' (GSTor k m).X _ act act' hact hact' α _ hαm.2 hf hD
    ⟨cleanPart sB fX DX (𝔞.transform S).I, b⟩ hb hcln
    τ.1 τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2.1 τ.2.2.2.2.2.1 τ.2.2.2.2.2.2.1.1 τ.2.2.2.2.2.2.1.2
    τ.2.2.2.2.2.2.2 hτ
  obtain ⟨m₂, Z, fZ, DZ, actZ, tZ, S₂, l₂, hl₂, h, -⟩ := hval
  refine ne_of_eq_of_ne (b := some ⟨m₂, Z, fZ, DZ, actZ, tZ, ⟨(S₂, l₂), hl₂⟩⟩) ?_
    (Option.some_ne_none _)
  rewrite [hcl]
  exact h

/-- The value on one piece of the cover. Let `g : Y ⟶ W` be étale, `S` a stage on `W` admissible
for `𝔞` with balanced and `T`-stable transform, `J = ℐ^cln` with `(J, b)` of maximal order, and
`SZ` a reduced pullback of `S` to `Y` with last morphism `h` whose running transform is balanced
and stable. If the block on `SZ` is a sequence as soon as the number of `SZ` is `b`, then the
equivariant value at `(h^*J, b)` on the last stage of `SZ` is a sequence: it is that block when the
number is `b`, and it is empty when the number is `< b`. -/
private theorem value_on_piece [IsAlgClosed k] [CharZero k] {n : ℤ} {M' : EvIso.FT k}
    (hM' : IsLogOrderReductionFunctor k n true M')
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W}
    {i : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k i).X (Over.mk (fX ≫ sB))} {s : Fin i → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW i X fX DX act s) (l : Fin i → Label)
    (hl : S.IsLabelling l) (hadm : 𝔞.IsAdmissible S)
    (hbal : IsBalanced sB DB fX DX (𝔞.transform S).I)
    (hst : (𝔞.transform S).I.comap act.smul.left =
      (𝔞.transform S).I.comap (snd _ (Over.mk (fX ≫ sB))).left)
    {b : ℕ} (hb : 1 ≤ b)
    (hJ : (cleanPart sB fX DX (𝔞.transform S).I).comap act.smul.left =
      (cleanPart sB fX DX (𝔞.transform S).I).comap (snd _ (Over.mk (fX ≫ sB))).left)
    (hmax : MarkedIdeal.HasMaximalLogOrder fX DX ⟨cleanPart sB fX DX (𝔞.transform S).I, b⟩)
    {Y : Scheme.{u}} (g : Y ⟶ W) [Etale g]
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB DB (g ≫ f) (DW.comap g).radical y),
      (c.relativeLogDimension : ℤ) ≤ n)
    {mZ : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (GSTor k mZ).X (Over.mk (fZ ≫ sB))} {tZ : Fin mZ → Γ(Z, ⊤)}
    (SZ : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical mZ Z fZ DZ actZ tZ)
    (lZ : Fin mZ → Label) {h : Z ⟶ X} (H : CobordantSequence.IsReducedPullback g S l SZ lZ h)
    (hbalY : IsBalanced sB DB fZ DZ (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ SZ).I)
    (hstY : (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ SZ).I.comap actZ.smul.left =
      (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ SZ).I.comap
        (snd _ (Over.mk (fZ ≫ sB))).left)
    (hblock : (⨆ w : Z, logOrder fZ DZ
        (cleanPart sB fZ DZ (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ SZ).I) w) = b →
      @equivariantValue k _ n true M' B Z sB DB fZ DZ (GSTor k mZ).X _ actZ
        ⟨cleanPart sB fZ DZ (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ SZ).I, b⟩ ≠ none) :
    @equivariantValue k _ n true M' B Z sB DB fZ DZ (GSTor k mZ).X _ actZ
      ⟨(cleanPart sB fX DX (𝔞.transform S).I).comap h, b⟩ ≠ none := by
  have hgT : IsTestMorphism sB DB f DW sB DB (g ≫ f) (DW.comap g).radical g :=
    IsTestMorphism.of_smooth g
  have hLY : (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ SZ).I = (𝔞.transform S).I.comap h :=
    congrArg (fun 𝔟 : MarkedIdeal _ => 𝔟.I)
      (MarkedIdeal.IsAdmissible.transform_comap_of_isReducedPullback hadm H)
  have hbal' : IsBalanced sB DB fZ DZ ((𝔞.transform S).I.comap h) := hLY ▸ hbalY
  have hcl := CobordantSequence.IsReducedPullback.cleanPart_comap hW hgT hl H hst hbal hbal'
  have hA : cleanPart sB fZ DZ (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ SZ).I =
      (cleanPart sB fX DX (𝔞.transform S).I).comap h :=
    (congrArg (cleanPart sB fZ DZ) hLY).trans hcl
  have hXY := gs_isLogSmoothOver SZ
  have hactY := gs_isLogAction SZ
  have hJZ : (cleanPart sB fZ DZ (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ SZ).I).comap
        actZ.smul.left =
      (cleanPart sB fZ DZ (MarkedIdeal.transform ⟨𝔞.I.comap g, 𝔞.m⟩ SZ).I).comap
        (snd (GSTor k mZ).X (Over.mk (fZ ≫ sB))).left := by
    letI : GrpObj (GSTor k mZ).X := torusGrp k mZ
    haveI : Smooth (GSTor k mZ).X.hom := smooth_torusMon k mZ
    exact comap_smul_cleanPart_eq_comap_snd hXY (GSTor k mZ).X hactY hbalY hstY
  rw [hA] at hJZ
  have hlo := fun z => CobordantSequence.IsReducedPullback.logOrder_comap hgT hl H _ hJ z
  by_cases hlt : ∀ z, logOrder fZ DZ ((cleanPart sB fX DX (𝔞.transform S).I).comap h) z < b
  · -- the number on `Y` is `< b`: the block there is empty
    obtain ⟨τ, hτ, -⟩ := CobordantSequence.equivariantValue_length_eq_zero_of_logOrder_lt hM' hB
      hYn SZ (𝔞 := ⟨(cleanPart sB fX DX (𝔞.transform S).I).comap h, b⟩) hb hJZ hlt
    exact fun hc => Option.some_ne_none τ (hτ.symm.trans hc)
  · -- the number on `Y` is `b`
    push Not at hlt
    obtain ⟨z₀, hz₀⟩ := hlt
    have hnum' : (⨆ w : Z, logOrder fZ DZ
        ((cleanPart sB fX DX (𝔞.transform S).I).comap h) w) = (b : ℕ∞) :=
      le_antisymm (iSup_le fun z => (hlo z).trans_le (hmax _))
        (hz₀.trans (le_iSup (fun w => logOrder fZ DZ
          ((cleanPart sB fX DX (𝔞.transform S).I).comap h) w) z₀))
    have hv := hblock (by rw [hA]; exact hnum')
    rw [hA] at hv
    exact hv

set_option maxHeartbeats 400000 in
/-- If the general construction on `(W, ℐ, a)` is a sequence, then at every stage of Step 2 of an
initial part of a run whose number `b` is finite with `b ≥ a`, the equivariant value
`M'^{T}(W_N, ℐ_N^cln, b)` is a sequence: by the uniqueness of runs the stage is, up to
identification, a stage of the run before it stops, where the block is a sequence. -/
private theorem block_ne_none_of_generalConstruction_ne_none [IsAlgClosed k] [CharZero k]
    {n : ℤ}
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
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hY : generalConstruction k n M' sB DB f DW 𝔞 ≠ none) :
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
    ∀ (N : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}) (b : ℕ),
      Stage N σ → number (σ N) = b → 𝔞.m ≤ b →
        @equivariantValue k _ n true M' B (σ N).2.1 sB DB (σ N).2.2.1 (σ N).2.2.2.1
          (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
            (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))))
            (σ N).1).X _ (σ N).2.2.2.2.1
          ⟨cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1
            (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I, b⟩ ≠ none := by
  dsimp only
  intro N σY b hStY hnumY hab
  -- a run of the construction on `W`
  have hM := of_dite_ne_none hY
  refine hM.elim fun ρY hρY => hρY.elim fun _ hρY' => ?_
  have hcleanY := hρY'.1
  refine hρY'.2.elim fun NY hNY => hNY.elim fun σR hR => ?_
  have U := IsLogOrderReductionFunctor.generalConstruction_runs_unique hM' hW ha hcleanY
  have Ui := U.1
  have Uii := U.2.1
  -- the stage `N` comes before the end of the run
  have hN : N < NY := (Uii NY N σR σY ρY ⟨⟨hR.1, hR.2.1, hR.2.2.1⟩, hR.2.2.2.1, hR.2.2.2.2.1,
    hR.2.2.2.2.2.1, hR.2.2.2.2.2.2⟩ hStY).2 (le_of_le_of_eq (Nat.cast_le.mpr hab) hnumY.symm)
  -- and is equal to the stage `N` of the run
  have hUi := Ui N σR σY ⟨hR.1, hR.2.1, fun i hi => hR.2.2.1 i (hi.trans hN)⟩ hStY N le_rfl
  refine hUi.elim fun φ hφ => ?_
  refine (hR.2.2.1 N hN).2.elim fun bR hbR => hbR.2.2.elim fun τR hτR => ?_
  have hbRb : bR = b := by
    have e : ((bR : ℕ) : ℕ∞) = (b : ℕ∞) := hbR.1.symm.trans (hφ.2.2.symm.trans hnumY)
    exact_mod_cast e
  subst hbRb
  have hadmR := IsLogOrderReductionFunctor.isAdmissible_of_generalConstructionStage hM' hW ha
    hcleanY N σR hR.1 hR.2.1 (fun i hi ↦ (hR.2.2.1 i (hi.trans hN)).2)
  have hbsR := IsLogOrderReductionFunctor.isBalanced_transform_of_generalConstructionStage hM' hW
    ha hcleanY N σR hR.1 hR.2.1 (fun i hi ↦ (hR.2.2.1 i (hi.trans hN)).2)
  exact ne_none_of_equalThrough hM' (σR N).2.2.2.2.2.2.1.1 (σR N).2.2.2.2.2.2.1.2
    (σY N).2.2.2.2.2.2.1.1 (σY N).2.2.2.2.2.2.1.2 φ hφ.1 hadmR hbsR.1 hbsR.2 (ha.trans hab) τR
    hτR.1

end BlockDescendsAux

set_option maxHeartbeats 400000 in
/-- **Blocks of the general construction descend along étale covers.** Let `n ≥ 0`, `M'` an order
reduction functor on `𝒞_n^max`, `(W, ℐ, a) ∈ 𝒞_n` with `ℐ` log clean, and `g_j : Y_j ⟶ W`
(`j < r`) étale and jointly surjective with `(Y_j, g_j^*ℐ, a) ∈ 𝒞_n` such that every
`𝓖(M')(Y_j, g_j^*ℐ, a)` is a sequence. If `σ_0, …, σ_K` is an initial part of a run on
`(W, ℐ, a)` up to a stage after `K` blocks whose number `b_K` is finite with `b_K ≥ a`, then the
equivariant value `M'^{T_K}(W_K, ℐ_K^cln, b_K)` is a sequence. -/
@[mmp "prop_tzn1_al_general_case_block_descends"]
public theorem IsLogOrderReductionFunctor.equivariantValue_ne_none_of_etale
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ} (hn : 0 ≤ n)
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
    {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    (r : ℕ) (Y : Fin r → Scheme.{u}) (g : ∀ j, Y j ⟶ W) (hg : ∀ j, Etale (g j))
    (hsurj : ∀ w : W, ∃ j, ∃ y : Y j, (g j).base y = w)
    (hCY : ∀ j, IsLogSmoothOver sB DB (g j ≫ f) (DW.comap (g j)).radical ∧
      ∀ (y : Y j) (c : ToroidalChartOverBase sB DB (g j ≫ f) (DW.comap (g j)).radical y),
        (c.relativeLogDimension : ℤ) ≤ n)
    (hY : ∀ j, generalConstruction k n M' sB DB (g j ≫ f) (DW.comap (g j)).radical
      ⟨𝔞.I.comap (g j), 𝔞.m⟩ ≠ none) :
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
    -- at the stage `K` of an initial part after `K` blocks with finite number `b ≥ a`, the
    -- equivariant value `M'^{T_K}(W_K, ℐ_K^cln, b)` is a sequence
    ∀ (K : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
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
            (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I, b⟩ ≠ none := by
  dsimp only
  intro K σ b hSt hnum hab
  have hb : 1 ≤ b := ha.trans hab
  have hadm := IsLogOrderReductionFunctor.isAdmissible_of_generalConstructionStage hM' hW ha
    hclean K σ hSt.1 hSt.2.1 (fun i hi ↦ (hSt.2.2 i hi).2)
  have hbs := IsLogOrderReductionFunctor.isBalanced_transform_of_generalConstructionStage hM' hW
    ha hclean K σ hSt.1 hSt.2.1 (fun i hi ↦ (hSt.2.2 i hi).2)
  have hXK := gs_isLogSmoothOver (σ K).2.2.2.2.2.2.1.1
  have hactK := gs_isLogAction (σ K).2.2.2.2.2.2.1.1
  -- `J = ℐ_K^cln` is `T_K`-stable, and `(J, b)` has maximal order
  have hJ : (cleanPart sB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I).comap
        (σ K).2.2.2.2.1.smul.left =
      (cleanPart sB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I).comap
        (snd (GSTor k (σ K).1).X (Over.mk ((σ K).2.2.1 ≫ sB))).left := by
    letI : GrpObj (GSTor k (σ K).1).X := torusGrp k (σ K).1
    haveI : Smooth (GSTor k (σ K).1).X.hom := smooth_torusMon k (σ K).1
    letI := (σ K).2.2.2.2.1
    exact comap_smul_cleanPart_eq_comap_snd hXK (GSTor k (σ K).1).X hactK hbs.1 hbs.2
  have hmax : MarkedIdeal.HasMaximalLogOrder (σ K).2.2.1 (σ K).2.2.2.1
      ⟨cleanPart sB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I, b⟩ :=
    fun x => (le_iSup (fun w => logOrder (σ K).2.2.1 (σ K).2.2.2.1
      (cleanPart sB (σ K).2.2.1 (σ K).2.2.2.1 (𝔞.transform (σ K).2.2.2.2.2.2.1.1).I) w) x).trans
        hnum.le
  refine BlockDescendsAux.descend hM' hB hdim (σ K).2.2.2.2.2.2.1.1 (σ K).2.2.2.2.2.2.1.2 hb hJ
    hmax r Y g hg hsurj (fun j => (hCY j).2) (fun j => ?_)
  -- (1) the value on the last stage of the reduced pullback to `Y_j`
  haveI : Etale (g j) := hg j
  have hgT : IsTestMorphism sB DB f DW sB DB (g j ≫ f) (DW.comap (g j)).radical (g j) :=
    IsTestMorphism.of_smooth (g j)
  have key := IsTestMorphism.exists_isReducedPullback_generalConstruction_stage hn hM' hB hW hdim
    ha hclean hgT (hCY j).1 (hCY j).2
  have key3 := key K σ ⟨hSt.1, hSt.2.1, fun i hi => ⟨(hSt.2.2 i hi).1,
    (hSt.2.2 i hi).2.elim fun b' hb' => ⟨b', hb'.1, hb'.2.1, hb'.2.2.elim fun τ hτ => ⟨τ, hτ.1,
      hτ.2⟩⟩⟩⟩
  refine key3.elim fun N' hN' => hN'.elim fun σY hσY => hσY.elim fun h hh => ?_
  have hcleanY : IsLogClean sB (g j ≫ f) (DW.comap (g j)).radical (𝔞.I.comap (g j)) :=
    (BlockDescendsAux.of_dite_ne_none (hY j)).elim fun _ hρ => hρ.elim fun _ hρ' => hρ'.1
  have hbsY := IsLogOrderReductionFunctor.isBalanced_transform_of_generalConstructionStage hM'
    (hCY j).1 (𝔞 := ⟨𝔞.I.comap (g j), 𝔞.m⟩) ha hcleanY N' σY hh.1.1 hh.1.2.1
    (fun i hi ↦ (hh.1.2.2 i hi).2)
  exact ⟨_, _, _, _, _, _, (σY N').2.2.2.2.2.2.1.1, (σY N').2.2.2.2.2.2.1.2, h, hh.2,
    BlockDescendsAux.value_on_piece hM' hB hW (σ K).2.2.2.2.2.2.1.1 (σ K).2.2.2.2.2.2.1.2
      (σ K).2.2.2.2.2.2.2 hadm hbs.1 hbs.2 hb hJ hmax (g j) (hCY j).2 (σY N').2.2.2.2.2.2.1.1
      (σY N').2.2.2.2.2.2.1.2 hh.2 hbsY.1 hbsY.2
      (fun hnumY => BlockDescendsAux.block_ne_none_of_generalConstruction_ne_none hM' (hCY j).1
        (𝔞 := ⟨𝔞.I.comap (g j), 𝔞.m⟩) ha (hY j) N' σY b hh.1 hnumY hab)⟩

end MMP

end

