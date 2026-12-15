module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.BlocksPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.FinalStagePullback
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.BlocksPullback
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.Stage
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.GeneralConstruction.RunUnique
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackUnique
import all MMP.AlgebraicGeometry.Toroidal.OrderReduction.EquivariantValue.ReducedPullbackSmooth

/-!
# Runs of the general construction pull back along test morphisms

Let `n ≥ 0`, let `𝓜'` be an order reduction functor on `𝒞_n^max`
(`IsLogOrderReductionFunctor k n true`), let `(W, ℐ, a) ∈ 𝒞_n` with `ℐ` logarithmically clean
(`IsLogClean`), and let `g : Y ⟶ W` be a test morphism (`IsTestMorphism`) with
`(Y, g^*ℐ, a) ∈ 𝒞_n`. A *run with `N` blocks and outcome `ρ`* of the general construction
`𝓖(𝓜')` (`generalConstruction`) is a chain `σ_0, …, σ_N` of labelled cobordant sequences: `σ_0` is
the outcome of the first step of `𝓖(𝓜')`; for `i < N` the running transform `ℐ_i` is balanced, its
number `b_i = sup logord(ℐ_i^cln)` is a natural number `≥ a`, the equivariant value
`τ_i = 𝓜'^{T_i}(W_i, ℐ_i^cln, b_i)` is a sequence and `σ_{i+1}` is `σ_i` followed by `τ_i` with the
labels `(b_i, λ)`; `ℐ_N` is balanced with number `b_N < a`; and `ρ = σ_N` if `ℳ(ℐ_N) = 𝒪`, while
otherwise `ρ` is `σ_N` followed by a blow-up of `𝒲(ℐ_N, a)` with label `(0)`, up to sections.

If `ρ` is the outcome of a run on `(W, ℐ, a)`, then `ρ` has a reduced pullback along `g`
(`CobordantSequence.IsReducedPullback`), and every reduced pullback of `ρ` along `g` is a labelled
cobordant sequence on `Y` which is the outcome of a run on `(Y, g^*ℐ, a)`.

## Main results

* `IsTestMorphism.exists_isReducedPullback_generalConstruction_run`: the outcome of a run on
  `(W, ℐ, a)` has a reduced pullback along `g`, and each of its reduced pullbacks is the outcome of
  a run on `(Y, g^*ℐ, a)`.

## Implementation notes

* A run is the predicate `Run` of `IsLogOrderReductionFunctor.generalConstruction_runs_unique`,
  stated once for an arbitrary base (as the stage predicate of
  `IsTestMorphism.exists_isReducedPullback_generalConstruction_stage`) and applied to `W` and to
  `Y`; its comparisons `LEqAt`, `Cat`, `Blow` of labelled sequences are the ones of
  `generalConstruction`, written out verbatim. Its first conjunct is the initial part of the run up
  to the stage after `N` blocks.
* `(W, ℐ, a) ∈ 𝒞_n` and `(Y, g^*ℐ, a) ∈ 𝒞_n` are stated by their conjuncts; that the base of `Y` is
  an SNC base follows from `IsTestMorphism`, and `1 ≤ a` is the hypothesis on `W`. The pullback
  `g^*(ℐ, a)` is `⟨ℐ.comap g, a⟩`.
* A reduced pullback of a labelled sequence is labelled
  (`CobordantSequence.IsReducedPullback.isLabelling`); the conclusion records this, so that the
  reduced pullback is an element of the type of outcomes.
* The references work over `ℂ`; here the base field is algebraically closed of characteristic
  zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §7.3.4
* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §2.9, Case B
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

section RunPullbackAux

/-- A run of the general construction `𝓖(M')` on `(W, ℐ, a)` with `N` blocks and outcome `ρ`, for
an arbitrary base. -/
private noncomputable abbrev RPRun {k : Type u} [Field k] (n : ℤ)
    (M' : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
      (DW : W.IdealSheafData), MarkedIdeal W →
      Option (Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
        (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
          (Over.mk (fX ≫ sB)))
        (s : Fin m → Γ(X, ⊤)),
        {p : CobordantSequence sB DB f DW m X fX DX act s × (Fin m → Label) //
          p.1.IsLabelling p.2}))
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
    (DW : W.IdealSheafData) (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W) (N : ℕ)
    (σ : ℕ → GSSigma sB DB f DW) (ρ : GSSigma sB DB f DW) : Prop :=
  GBStage n M' sB DB f DW hW 𝔞 N σ ∧
  IsBalanced sB DB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ∧
  (∃ b : ℕ, (⨆ w : (σ N).2.1, logOrder (σ N).2.2.1 (σ N).2.2.2.1
      (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I)
      w) = b ∧ b < 𝔞.m) ∧
  (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
      (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I = ⊤ → ρ = σ N) ∧
  (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
      (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I ≠ ⊤ →
    GBBlow (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
      (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).I
      (MarkedIdeal.weightedMonomialPart sB (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1)).m
      ⟨[0], List.cons_ne_nil _ _⟩ ρ)

/-- An element of `ℕ∞` bounded by a natural number `b < a` is a natural number `< a`. -/
private theorem rp_exists_nat_lt {x : ℕ∞} {b a : ℕ} (hx : x ≤ b) (hb : b < a) :
    ∃ c : ℕ, x = c ∧ c < a := by
  induction x using ENat.recTopCoe with
  | top => exact absurd hx (by simp)
  | coe c => exact ⟨c, rfl, lt_of_le_of_lt (by exact_mod_cast hx) hb⟩

/-- A run is given by an initial part up to the stage `N`, together with the conditions at the last
stage `x = σ N`; the balancedness of the running transform at `x` follows from the initial part. -/
private theorem rp_run_mk {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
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
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W}
    (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I) (N : ℕ) (σ : ℕ → GSSigma sB DB f DW)
    (x ρ : GSSigma sB DB f DW) (hx : σ N = x) (hS : GBStage n M' sB DB f DW hW 𝔞 N σ)
    (hnum : ∃ b : ℕ, (⨆ w : x.2.1, logOrder x.2.2.1 x.2.2.2.1
        (cleanPart sB x.2.2.1 x.2.2.2.1 (𝔞.transform x.2.2.2.2.2.2.1.1).I) w) = b ∧ b < 𝔞.m)
    (h3 : monomialSaturation sB x.2.2.1 x.2.2.2.1 (𝔞.transform x.2.2.2.2.2.2.1.1).I = ⊤ →
      ρ = x)
    (h3' : monomialSaturation sB x.2.2.1 x.2.2.2.1 (𝔞.transform x.2.2.2.2.2.2.1.1).I ≠ ⊤ →
      GBBlow x.2.2.2.2.2.2.1.1 x.2.2.2.2.2.2.1.2
        (MarkedIdeal.weightedMonomialPart sB x.2.2.1 x.2.2.2.1
          (𝔞.transform x.2.2.2.2.2.2.1.1)).I
        (MarkedIdeal.weightedMonomialPart sB x.2.2.1 x.2.2.2.1
          (𝔞.transform x.2.2.2.2.2.2.1.1)).m
        ⟨[0], List.cons_ne_nil _ _⟩ ρ) :
    RPRun n M' sB DB f DW hW 𝔞 N σ ρ := by
  subst hx
  exact ⟨hS, (hM'.isBalanced_transform_of_generalConstructionStage hW ha hclean N σ hS.1 hS.2.1
    (fun i hi ↦ (hS.2.2 i hi).2)).1, hnum, h3, h3'⟩

/-- If the monomial part of the running transform at the stage `N` of an initial part `σ` is the
unit ideal and its number is `< a`, then replacing `σ N` by a sequence `T` equal to it gives a run
with outcome `T`. -/
private theorem rp_run_of_eq_top {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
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
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {𝔞 : MarkedIdeal W}
    (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I) (N : ℕ) (σ : ℕ → GSSigma sB DB f DW)
    (hS : GBStage n M' sB DB f DW hW 𝔞 N σ)
    (hnum : ∃ b : ℕ, (⨆ w : (σ N).2.1, logOrder (σ N).2.2.1 (σ N).2.2.2.1
        (cleanPart sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I) w) = b ∧
      b < 𝔞.m)
    (hM : monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
      (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I = ⊤)
    (T : GSSigma sB DB f DW) (ψ : T.2.1 ⟶ (σ N).2.1)
    (hψ : GSLEq (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2 T.2.2.2.2.2.2.1.1
      T.2.2.2.2.2.2.1.2 ψ) :
    RPRun n M' sB DB f DW hW 𝔞 N (Function.update σ N T) T := by
  have hS' := generalConstruction_stage_update_of_equalThrough (n := n) (M' := M') hW 𝔞 N σ T
    ψ hψ hS
  have hadm := hM'.isAdmissible_of_generalConstructionStage hW ha hclean N σ hS.1 hS.2.1
    (fun i hi ↦ (hS.2.2 i hi).2)
  have hinv := ru_invariants 𝔞 _ _ _ _ ψ hψ hadm
  refine rp_run_mk hM' hW ha hclean N _ T T (Function.update_self N T σ) hS' ?_ (fun _ ↦ rfl)
    (fun h ↦ absurd ?_ h)
  · obtain ⟨b, hb, hba⟩ := hnum
    exact ⟨b, hinv.2.2.1.trans hb, hba⟩
  · rw [hinv.2.2.2.1, hM, Scheme.IdealSheafData.comap_top]

/-- The case `ℳ(ℐ_N) ≠ 𝒪` of the pullback of a run. Let `ρ` be the sequence `S` followed by a
blow-up of `M^{1/a}` with label `(0)`, up to sections, and let `σY` be an initial part of a run on
`Y` up to the stage `N'` whose last sequence is a reduced pullback of `S` with last morphism `hN`,
with number `< a` and monomial part `hN^* M`. Then every reduced pullback `T` of `ρ` is the outcome
of a run on `Y`. -/
private theorem rp_run_of_blow {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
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
    {DW : W.IdealSheafData}
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hY : IsLogSmoothOver sB' DB' fY DY)
    {𝔞 : MarkedIdeal Y} (ha : 1 ≤ 𝔞.m) (hclean : IsLogClean sB' fY DY 𝔞.I)
    -- the sequence `S` on `W` and the ideal `M` on its last stage
    {r : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (GSTor k r).X (Over.mk (fX ≫ sB))} {s : Fin r → Γ(X, ⊤)}
    (S : CobordantSequence sB DB f DW r X fX DX act s) (l : Fin r → Label)
    (M : X.IdealSheafData)
    -- `ρ` is `S` followed by a blow-up of `M^{1/a}` with label `(0)`
    {mρ : ℕ} {Xρ : Scheme.{u}} {fρ : Xρ ⟶ B} {Dρ : Xρ.IdealSheafData}
    {actρ : ModObj (GSTor k mρ).X (Over.mk (fρ ≫ sB))} {tρ : Fin mρ → Γ(Xρ, ⊤)}
    (Sρ : CobordantSequence sB DB f DW mρ Xρ fρ Dρ actρ tρ) (lρ : Fin mρ → Label)
    (hlρ : Sρ.IsLabelling lρ)
    (hB : GBBlow S l M 𝔞.m ⟨[0], List.cons_ne_nil _ _⟩
      ⟨mρ, Xρ, fρ, Dρ, actρ, tρ, ⟨(Sρ, lρ), hlρ⟩⟩)
    -- the initial part `σY` on `Y`, whose last sequence is a reduced pullback of `S`
    (N' : ℕ) (σY : ℕ → GSSigma sB' DB' fY DY) (hSY : GBStage n M' sB' DB' fY DY hY 𝔞 N' σY)
    (hN : (σY N').2.1 ⟶ X)
    (hRPN : S.IsReducedPullback g l (σY N').2.2.2.2.2.2.1.1 (σY N').2.2.2.2.2.2.1.2 hN)
    (hnum : ∃ b : ℕ, (⨆ w : (σY N').2.1, logOrder (σY N').2.2.1 (σY N').2.2.2.1
        (cleanPart sB' (σY N').2.2.1 (σY N').2.2.2.1 (𝔞.transform (σY N').2.2.2.2.2.2.1.1).I)
        w) = b ∧ b < 𝔞.m)
    (hMY : monomialSaturation sB' (σY N').2.2.1 (σY N').2.2.2.1
      (𝔞.transform (σY N').2.2.2.2.2.2.1.1).I = M.comap hN)
    -- a reduced pullback `T` of `ρ`
    {mT : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (GSTor k mT).X (Over.mk (fZ ≫ sB'))} {t : Fin mT → Γ(Z, ⊤)}
    (T : CobordantSequence sB' DB' fY DY mT Z fZ DZ actZ t) (lT : Fin mT → Label)
    (hT : T.IsLabelling lT) (h : Z ⟶ Xρ) (hRP : Sρ.IsReducedPullback g lρ T lT h) :
    ∃ (N'' : ℕ) (σY' : ℕ → GSSigma sB' DB' fY DY),
      RPRun n M' sB' DB' fY DY hY 𝔞 N'' σY' ⟨mT, Z, fZ, DZ, actZ, t, ⟨(T, lT), hT⟩⟩ := by
  have ha0 : 0 < 𝔞.m := Nat.lt_of_lt_of_le Nat.zero_lt_one ha
  cases hRP with
  | nil => exact False.elim hB
  | @keep n₁ X₁ fX₁ DX₁ act₁ s₀₁ S₁ l₁ m₁ Z₁ fZ₁ DZ₁ actZ₁ t₀₁ A₁ lA₁ h₁ K₁ d₁ hK₁ cK₁ cJ₁
      X₁' σ₁ s₁ act₁' hCB₁ hσ₁ hs₁ hX₁ hact₁ hK₁' cK₁' cJ₁' Z₁' σ₁' s₁' actZ₁' hCB₁' hσ₁'
      hs₁' hZ₁ hactZ₁ H₁ hne₁ μ₁ h₁' comp₁ app₁ =>
    obtain ⟨hl, φ₀, hφ₀, hJ⟩ := hB
    rw [Fin.init_snoc] at hφ₀
    obtain ⟨ψ₀, hψ₀, hc⟩ := CobordantSequence.IsReducedPullback.exists_equalThrough hφ₀ hRPN H₁
    obtain ⟨hφiso, -⟩ := CobordantSequence.equalThrough_refl_symm_trans.2.1 _ _ _ _ φ₀ hφ₀
    obtain ⟨hψiso, -⟩ := CobordantSequence.equalThrough_refl_symm_trans.2.1 _ _ _ _ ψ₀ hψ₀
    haveI := hφiso
    haveI := hψiso
    obtain ⟨hsec, htop⟩ := ReducedPullbackUnique.sec_aux ha0 hK₁.pos φ₀ hJ hN h₁ ψ₀ hc
    have hμ : μ₁ = ⟨[0], List.cons_ne_nil _ _⟩ := by simpa only [Fin.snoc_last] using hl
    have hJY : ∀ e : ℤ, (weightedSectionIdeal (monomialSaturation sB' (σY N').2.2.1
        (σY N').2.2.2.1 (𝔞.transform (σY N').2.2.2.2.2.2.1.1).I) 𝔞.m e).comap ψ₀ =
        weightedSectionIdeal (K₁.comap h₁) d₁ e := by
      intro e
      rw [hMY, ← weightedSectionIdeal_comap_of_smooth ψ₀ _ ha0 e]
      exact (hsec e).symm
    have hne : monomialSaturation sB' (σY N').2.2.1 (σY N').2.2.2.1
        (𝔞.transform (σY N').2.2.2.2.2.2.1.1).I = ⊤ → False :=
      fun hM ↦ hne₁ (htop.mpr (hMY.symm.trans hM))
    refine ⟨N', σY, rp_run_mk (𝔞 := 𝔞) hM' hY ha hclean N' σY (σY N')
      ⟨_, _, _, _, _, _, ⟨(_, _), hT⟩⟩ rfl hSY hnum (fun hM ↦ (hne hM).elim) (fun _ ↦ ?_)⟩
    have hlast : Fin.snoc (α := fun _ ↦ Label) lA₁ μ₁ (Fin.last m₁) =
        ⟨[0], List.cons_ne_nil _ _⟩ := by
      rw [Fin.snoc_last]
      exact hμ
    have hψ₀' : GBLEqAt (σY N').2.2.2.2.2.2.1.1 (σY N').2.2.2.2.2.2.1.2 A₁
        (Fin.init (Fin.snoc (α := fun _ ↦ Label) lA₁ μ₁)) ψ₀ :=
      (congrArg (fun l' ↦ GBLEqAt (σY N').2.2.2.2.2.2.1.1 (σY N').2.2.2.2.2.2.1.2 A₁ l' ψ₀)
        (Fin.init_snoc (α := fun _ ↦ Label) (p := lA₁) (x := μ₁))).mpr hψ₀
    change _ ∧ _
    exact ⟨hlast, ψ₀, hψ₀', hJY⟩
  | @delete n₂ X₂ fX₂ DX₂ act₂ s₀₂ S₂ l₂ m₂ Z₂ fZ₂ DZ₂ actZ₂ t₀₂ A₂ lA₂ h₂ K₂ d₂ hK₂ cK₂ cJ₂
      X₂' σ₂ s₂ act₂' hCB₂ hσ₂ hs₂ hX₂ hact₂ H₂ htop₂ μ₂ hh₂ comp₂ app₂ =>
    obtain ⟨hl, φ₀, hφ₀, hJ⟩ := hB
    rw [Fin.init_snoc] at hφ₀
    obtain ⟨ψ₀, hψ₀, hc⟩ := CobordantSequence.IsReducedPullback.exists_equalThrough hφ₀ hRPN H₂
    obtain ⟨hφiso, -⟩ := CobordantSequence.equalThrough_refl_symm_trans.2.1 _ _ _ _ φ₀ hφ₀
    obtain ⟨hψiso, -⟩ := CobordantSequence.equalThrough_refl_symm_trans.2.1 _ _ _ _ ψ₀ hψ₀
    haveI := hφiso
    haveI := hψiso
    obtain ⟨-, htop⟩ := ReducedPullbackUnique.sec_aux ha0 hK₂.pos φ₀ hJ hN h₂ ψ₀ hc
    have hMt : monomialSaturation sB' (σY N').2.2.1 (σY N').2.2.2.1
        (𝔞.transform (σY N').2.2.2.2.2.2.1.1).I = ⊤ := hMY.trans (htop.mp htop₂)
    have key := rp_run_of_eq_top (𝔞 := 𝔞) hM' hY ha hclean N' σY hSY hnum hMt
      ⟨mT, Z, fZ, DZ, actZ, t, ⟨(T, lT), hT⟩⟩ ψ₀ hψ₀
    exact ⟨N', _, key⟩

/-- Runs of the general construction pull back along test morphisms, for the predicate `RPRun`. -/
private theorem rp_main {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℤ}
    (hn : 0 ≤ n)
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
    (hWn : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (h𝔞 : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hY : IsLogSmoothOver sB' DB' fY DY)
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y),
      (c.relativeLogDimension : ℤ) ≤ n)
    (N : ℕ) (σ : ℕ → GSSigma sB DB f DW) (ρ : GSSigma sB DB f DW)
    (hR : RPRun n M' sB DB f DW hW 𝔞 N σ ρ) :
    (∃ (mT : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mT).X
        (Over.mk (fZ ≫ sB')))
      (t : Fin mT → Γ(Z, ⊤)) (T : CobordantSequence sB' DB' fY DY mT Z fZ DZ actZ t)
      (lT : Fin mT → Label) (h : Z ⟶ ρ.2.1),
      ρ.2.2.2.2.2.2.1.1.IsReducedPullback g ρ.2.2.2.2.2.2.1.2 T lT h) ∧
    (∀ (mT : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
      (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mT).X
        (Over.mk (fZ ≫ sB')))
      (t : Fin mT → Γ(Z, ⊤)) (T : CobordantSequence sB' DB' fY DY mT Z fZ DZ actZ t)
      (lT : Fin mT → Label) (h : Z ⟶ ρ.2.1),
      ρ.2.2.2.2.2.2.1.1.IsReducedPullback g ρ.2.2.2.2.2.2.1.2 T lT h →
      ∃ (hT : T.IsLabelling lT) (N' : ℕ) (σY : ℕ → GSSigma sB' DB' fY DY),
        RPRun n M' sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩ N' σY
          ⟨mT, Z, fZ, DZ, actZ, t, ⟨(T, lT), hT⟩⟩) := by
  obtain ⟨hS, -, hnum, h3, h3'⟩ := hR
  refine ⟨exists_isReducedPullback_of_isTestMorphism hg ρ.2.2.2.2.2.2.2, ?_⟩
  intro mT Z fZ DZ actZ t T lT h hRP
  have hT : T.IsLabelling lT := hRP.isLabelling ρ.2.2.2.2.2.2.2
  refine ⟨hT, ?_⟩
  have ha0 : 0 < 𝔞.m := Nat.lt_of_lt_of_le Nat.zero_lt_one h𝔞
  have hcleanY : IsLogClean sB' fY DY (𝔞.I.comap g) := hg.isLogClean_comap hW hclean
  -- the stage `N` pulls back to a stage `N'` on `Y`
  obtain ⟨N', σY, hN, hSY, hRPN⟩ :=
    IsTestMorphism.exists_isReducedPullback_generalConstruction_stage hn hM' hB hW hWn h𝔞
      hclean hg hY hYn N σ hS
  obtain ⟨hTr, -, hMY, -, -, hnumY⟩ :=
    IsTestMorphism.generalConstructionStage_invariants_comap hM' hW h𝔞 hclean hg hY N σ N' σY
      hN hS hSY hRPN
  obtain ⟨bN, hbN, hbNa⟩ := hnum
  have hnumY' := rp_exists_nat_lt (hnumY.trans hbN.le) hbNa
  have hMYN : monomialSaturation sB' (σY N').2.2.1 (σY N').2.2.2.1
      (MarkedIdeal.transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y)
        (σY N').2.2.2.2.2.2.1.1).I =
      (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
        (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I).comap hN :=
    (congrArg (fun 𝔟 : MarkedIdeal (σY N').2.1 ↦
      monomialSaturation sB' (σY N').2.2.1 (σY N').2.2.2.1 𝔟.I) hTr).trans hMY
  by_cases hMt : monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1
      (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I = ⊤
  · -- `ρ = σ_N`
    have hρ := h3 hMt
    subst hρ
    obtain ⟨ψ, hψ, -⟩ := CobordantSequence.IsReducedPullback.exists_equalThrough
      (CobordantSequence.equalThrough_refl_symm_trans.1 (σ N).2.2.2.2.2.2.1.1
        (σ N).2.2.2.2.2.2.1.2) hRPN hRP
    have hSY' : GBStage n M' sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩ N' σY := hSY
    have hMt' : monomialSaturation sB' (σY N').2.2.1 (σY N').2.2.2.1
        (MarkedIdeal.transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y)
          (σY N').2.2.2.2.2.2.1.1).I = ⊤ := by
      rw [hMYN, hMt, Scheme.IdealSheafData.comap_top]
    have key := rp_run_of_eq_top (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) hM' hY h𝔞 hcleanY N' σY hSY'
      hnumY' hMt'
      ⟨mT, Z, fZ, DZ, actZ, t, ⟨(T, lT), hT⟩⟩ ψ hψ
    exact ⟨N', _, key⟩
  · -- `ρ` is `σ_N` followed by a blow-up of `𝒲(ℐ_N, a)`, up to sections
    have hB3 := h3' hMt
    clear h3 h3'
    have hSY' : GBStage n M' sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩ N' σY := hSY
    obtain ⟨mρ, Xρ, fρ, Dρ, actρ, tρ, ⟨⟨Sρ, lρ⟩, hlρ⟩⟩ := ρ
    exact rp_run_of_blow (𝔞 := ⟨𝔞.I.comap g, 𝔞.m⟩) hM' hY h𝔞 hcleanY
      (σ N).2.2.2.2.2.2.1.1 (σ N).2.2.2.2.2.2.1.2
      (monomialSaturation sB (σ N).2.2.1 (σ N).2.2.2.1 (𝔞.transform (σ N).2.2.2.2.2.2.1.1).I)
      Sρ lρ hlρ hB3 N' σY hSY' hN hRPN hnumY' hMYN T lT hT h hRP

end RunPullbackAux

/-- **Runs of the general construction pull back along test morphisms.** Let `n ≥ 0`, `M'` an
order reduction functor on `𝒞_n^max`, `(W, ℐ, a) ∈ 𝒞_n` with `ℐ` log clean, and `g : Y ⟶ W` a test
morphism with `(Y, g^*ℐ, a) ∈ 𝒞_n`. If `ρ` is the outcome of a run `σ_0, …, σ_N` of `𝓖(M')` on
`(W, ℐ, a)` (`Run`), then `ρ` has a reduced pullback `(T, lT)` along `g`, and every reduced
pullback `(T, lT)` of `ρ` along `g` is labelled and is the outcome of a run `σ^Y_0, …, σ^Y_{N'}` of
`𝓖(M')` on `(Y, g^*ℐ, a)`. -/
@[mmp "prop_tzn1_al_general_case_run_pullback"]
public theorem IsTestMorphism.exists_isReducedPullback_generalConstruction_run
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
    -- `(W, ℐ, a) ∈ 𝒞_n`, `ℐ` log clean
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hB : IsSNCBase sB DB) (hW : IsLogSmoothOver sB DB f DW)
    (hWn : ∀ (w : W) (c : ToroidalChartOverBase sB DB f DW w), (c.relativeLogDimension : ℤ) ≤ n)
    {𝔞 : MarkedIdeal W} (h𝔞 : 1 ≤ 𝔞.m) (hclean : IsLogClean sB f DW 𝔞.I)
    -- `g : Y ⟶ W` a test morphism with `(Y, g^*ℐ, a) ∈ 𝒞_n`
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W} (hg : IsTestMorphism sB DB f DW sB' DB' fY DY g)
    (hY : IsLogSmoothOver sB' DB' fY DY)
    (hYn : ∀ (y : Y) (c : ToroidalChartOverBase sB' DB' fY DY y),
      (c.relativeLogDimension : ℤ) ≤ n) :
    -- `σ_0, …, σ_N` is a run of the general construction on `(W, ℐ, a)` with `N` blocks and
    -- outcome `ρ`
    let Run : ∀ {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (DB : Mori.Divisor B) (f : W ⟶ B)
        (DW : W.IdealSheafData), IsLogSmoothOver sB DB f DW → MarkedIdeal W → ℕ →
        (ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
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
            p.1.IsLabelling p.2}) → Prop :=
      fun {B W} sB DB f DW hW 𝔞 N σ ρ ↦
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
            (fun {n₁ X₁₀ _ _ _ _} _ K₁ d₁ _ _ _ {X₁} σ₁ s₁ _ _ _ _ _ _ ih l₁ _ _ _ _ _ _ S₂ l₂
                φ ↦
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
      -- `σ` is `(S₁, l₁)` followed by the block `(τ, lτ)` on its last stage, each label `λ` of
      -- `τ` being replaced by `(b, λ)`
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
              (fun {j Xτ₀ _ _ _ _} _ K d _ _ _ {Xτ} στ sτ _ _ _ _ _ _ ih lτ _ _ _ _ _ _ S' l'
                  φ ↦
                CobordantSequence.rec
                  (motive := fun n' X' _ _ _ _ _ ↦ (Fin n' → Label) → (X' ⟶ Xτ) → Prop)
                  (fun _ _ _ ↦ False)
                  (fun {m' X'₀ fX'₀ DX'₀ act'₀ t'₀} S'₀ K' d' _ _ _ {_} σ' s' _ _ _ _ _ _ _ l'
                      φ ↦
                    l' (Fin.last m') =
                        ⟨((b : ℚ≥0) : WithTop ℚ≥0) :: (lτ (Fin.last j)).1,
                          List.cons_ne_nil _ _⟩ ∧
                    ∃ φ₀ : X'₀ ⟶ Xτ₀,
                      ih (Fin.init lτ) m' X'₀ fX'₀ DX'₀ act'₀ t'₀ S'₀ (Fin.init l') φ₀ ∧
                      (∀ e : ℤ,
                        (weightedSectionIdeal K d e).comap φ₀ = weightedSectionIdeal K' d' e) ∧
                      IsIso φ ∧ φ ≫ στ = σ' ≫ φ₀ ∧ φ.appTop sτ = s')
                  S' l' φ)
              τ lτ σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2.1 σ.2.2.2.2.2.1 σ.2.2.2.2.2.2.1.1
              σ.2.2.2.2.2.2.1.2 φ
      -- `σ` is `(S, l)` followed by one cobordant blow-up along the centre `K^{1/d}`, with
      -- label `μ`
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
      -- the initial part up to the stage after `N` blocks
      ( -- Step 1
        (monomialSaturation sB f DW 𝔞.I = ⊤ →
          σ 0 = ⟨0, W, f, DW, ModObj.instTensorUnit _, Fin.elim0,
            ⟨(.nil hW, Fin.elim0), .nil hW⟩⟩) ∧
        (monomialSaturation sB f DW 𝔞.I ≠ ⊤ →
          Blow (.nil hW) Fin.elim0 (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).I
            (MarkedIdeal.weightedMonomialPart sB f DW 𝔞).m ⟨[⊤], List.cons_ne_nil _ _⟩
            (σ 0)) ∧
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
                τ.2.2.2.2.2.2.1.2 (σ (i + 1)))) ∧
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
    ∀ (N : ℕ) (σ : ℕ → Σ (m : ℕ) (X : Scheme.{u}) (fX : X ⟶ B) (DX : X.IdealSheafData)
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
      Run sB DB f DW hW 𝔞 N σ ρ →
      -- a reduced pullback `(T, lT)` of `ρ` along `g` exists
      (∃ (mT : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
        (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mT).X
          (Over.mk (fZ ≫ sB')))
        (t : Fin mT → Γ(Z, ⊤)) (T : CobordantSequence sB' DB' fY DY mT Z fZ DZ actZ t)
        (lT : Fin mT → Label) (h : Z ⟶ ρ.2.1),
        ρ.2.2.2.2.2.2.1.1.IsReducedPullback g ρ.2.2.2.2.2.2.1.2 T lT h) ∧
      -- every reduced pullback `(T, lT)` of `ρ` along `g` is the outcome of a run on
      -- `(Y, g^*ℐ, a)`
      (∀ (mT : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
        (actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
          (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) mT).X
          (Over.mk (fZ ≫ sB')))
        (t : Fin mT → Γ(Z, ⊤)) (T : CobordantSequence sB' DB' fY DY mT Z fZ DZ actZ t)
        (lT : Fin mT → Label) (h : Z ⟶ ρ.2.1),
        ρ.2.2.2.2.2.2.1.1.IsReducedPullback g ρ.2.2.2.2.2.2.1.2 T lT h →
        ∃ (hT : T.IsLabelling lT) (N' : ℕ)
          (σY : ℕ → Σ (m : ℕ) (Z : Scheme.{u}) (fZ : Z ⟶ B') (DZ : Z.IdealSheafData)
            (act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
              (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
              (Over.mk (fZ ≫ sB')))
            (s : Fin m → Γ(Z, ⊤)),
            {p : CobordantSequence sB' DB' fY DY m Z fZ DZ act s × (Fin m → Label) //
              p.1.IsLabelling p.2}),
          Run sB' DB' fY DY hY ⟨𝔞.I.comap g, 𝔞.m⟩ N' σY
            ⟨mT, Z, fZ, DZ, actZ, t, ⟨(T, lT), hT⟩⟩) := by
  intro Run N σ ρ hR
  exact rp_main hn hM' hB hW hWn h𝔞 hclean hg hY hYn N σ ρ hR

end MMP

end
