module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Equivalence
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeAdmissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeSupport
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeTransform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.LogOrderPow
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.LogOrderMul
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.LogOrderSum
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ControlledTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContactTransform
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSumTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSumAdmissible
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSumSupport
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.DerivativeAdmissible

/-!
# Equivalence of a marked ideal and its homogenization

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero and let
`𝔞 = (ℐ, a)` be a marked ideal on `W`. The homogenization of `𝔞`,
`ℋ(ℐ, a) = (∑_{i=0}^{a-1} 𝒟^{(≤ i)}_{W/B}(ℐ) · 𝒯^i, a)` with `𝒯 = 𝒟^{(≤ a-1)}_{W/B}(ℐ)`
(`MarkedIdeal.homogenization`), is equivalent to `(ℐ, a)` (`MarkedIdeal.IsEquivalent`).

Write `ℋ(ℐ)` for the ideal of `ℋ(ℐ, a)`. Since derivative ideals commute with smooth pullback,
the equivalence reduces to comparing `ℋ(ℐ, a)` and `(ℐ, a)` along cobordant sequences on `W`. For
`a ≥ 1` the summand `𝒟^{(≤ 0)}_{W/B}(ℐ)` of `ℋ(ℐ)` contains `ℐ`, so an `ℋ(ℐ, a)`-admissible
sequence is `(ℐ, a)`-admissible. Conversely an `(ℐ, a)`-admissible sequence is
`(𝒟^{(≤ i)}(ℐ), a - i)`-admissible for all `i < a`, so at each of its steps, with centre `K` and
weight `d`, the transform of each summand `𝒟^{(≤ i)}(ℐ) · 𝒯^i` of `ℋ(ℐ)` lies in
`J_{a-i} J_1^i ⊆ J_a`, where `J_m = weightedSectionIdeal K d m`. Along an `(ℐ, a)`-admissible
sequence the supports of the transforms of `ℋ(ℐ, a)` and `(ℐ, a)` agree, by the behaviour of the
logarithmic order under sums and products.

## Main results

* `MarkedIdeal.homogenization_isEquivalent`: `ℋ(ℐ, a) ≈ (ℐ, a)`.

## Implementation notes

* The marking `a` is not assumed to be positive. For `a = 0` the equivalence `ℋ(ℐ, 0) ≈ (ℐ, 0)`
  holds trivially: `ℋ(ℐ, 0)` and `(ℐ, 0)` both have marking `0`, every cobordant sequence is
  admissible for marking `0` since `J_0 = 𝒪`, and the supports of the transforms of `ℋ(ℐ, 0)` and
  `(ℐ, 0)` along a cobordant sequence with final scheme `X` are both all of `X`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §5.3
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace HomogEquivAux

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData}

/-- `ℐ ≤ 𝒟^{(≤ a)}(ℐ)` on a log smooth scheme. -/
private theorem le_logDerivativeIdeal' (hW : IsLogSmoothOver sB DB f DW) (I : W.IdealSheafData)
    (a : ℕ) : I ≤ logDerivativeIdeal f DW a I := by
  obtain ⟨U, hU, hcover⟩ := DerivCompAux.exists_global_good_cover f
  refine Scheme.IdealSheafData.le_of_iSup_eq_top U hcover fun w => ?_
  rw [DerivCompAux.logDerivativeIdeal_eq_Qsheaf hW I a,
    DerivCompAux.Qsheaf_ideal_of_good hW I a (U w) (hU w)]
  exact DerivCompAux.ideal_le_Aid I a (U w)

private theorem sum_eq_sup' {X : Scheme.{u}} {ι : Type*} (s : Finset ι)
    (F : ι → X.IdealSheafData) : ∑ i ∈ s, F i = s.sup F := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sup_insert, ih]; rfl

/-- The family of marked ideals `(𝒟^{(≤ i)}(ℐ), a - i)`, `i < a`. -/
private noncomputable def derFam (f : W ⟶ B) (DW : W.IdealSheafData) (I : W.IdealSheafData)
    (a : ℕ) : Fin a → MarkedIdeal W :=
  fun i => ⟨logDerivativeIdeal f DW i I, a - i⟩

/-- The homogenization is contained in the homogenized sum of the `(𝒟^{(≤ i)}(ℐ), a - i)`. -/
private theorem homog_le_sum (f : W ⟶ B) (DW : W.IdealSheafData) (I : W.IdealSheafData) (a : ℕ) :
    ∑ i ∈ Finset.range a,
        logDerivativeIdeal f DW i I * logDerivativeIdeal f DW (a - 1) I ^ i ≤
      (MarkedIdeal.homogenizedSum a (derFam f DW I a)).I := by
  classical
  rw [sum_eq_sup']
  refine Finset.sup_le fun i hi => ?_
  have hi' : i < a := Finset.mem_range.1 hi
  let i' : Fin a := ⟨i, hi'⟩
  let t : Fin a := ⟨a - 1, by omega⟩
  let l : Fin a → ℕ := fun j => (if j = i' then 1 else 0) + (if j = t then i else 0)
  have hl : ∑ j, l j * (derFam f DW I a j).m = a := by
    simp only [l, derFam, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    show (a - i) + i * (a - (a - 1)) = a
    have h1 : a - (a - 1) = 1 := by omega
    rw [h1]
    omega
  refine le_iSup₂_of_le l hl (le_of_eq ?_)
  simp only [l, derFam, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
    Finset.prod_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- The term `i = 0` of the homogenization: `ℐ ≤ ℋ(ℐ, a)` for `a ≥ 1`. -/
private theorem le_homog (hW : IsLogSmoothOver sB DB f DW) (I : W.IdealSheafData) {a : ℕ}
    (ha : 1 ≤ a) :
    I ≤ ∑ i ∈ Finset.range a,
        logDerivativeIdeal f DW i I * logDerivativeIdeal f DW (a - 1) I ^ i := by
  rw [sum_eq_sup']
  refine le_trans ?_ (Finset.le_sup (f := fun i => logDerivativeIdeal f DW i I *
    logDerivativeIdeal f DW (a - 1) I ^ i) (Finset.mem_range.2 ha))
  simpa using le_logDerivativeIdeal' hW I 0

section Sequence

variable {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)}

/-- Every cobordant sequence is `0`-admissible. -/
private theorem stepsAdmissible_zero (S : CobordantSequence sB DB f DW n X fX DX act s)
    (I : W.IdealSheafData) : StepsAdmissible S I 0 := by
  induction S with
  | nil hW => trivial
  | snoc S K d hK cK cW σ t act' hb sσ st hX' hact' ih =>
    refine ⟨ih, ?_⟩
    have := DerivAdmissibleAux.one_le_weightedSectionIdeal_zero K d
    rw [Scheme.IdealSheafData.one_eq_top] at this
    exact le_top.trans this

variable [CharZero k]

/-- Step-wise admissibility for the marked ideal `(ℐ, a)` implies it for the homogenized sum of
the `(𝒟^{(≤ i)}(ℐ), a - i)`. -/
private theorem stepsAdmissible_sum (hW : IsLogSmoothOver sB DB f DW)
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    ∀ (I : W.IdealSheafData) (a : ℕ), StepsAdmissible S I a →
      StepsAdmissible S (MarkedIdeal.homogenizedSum a (derFam f DW I a)).I a := by
  have hFT : CbFlemAux.FT f DW (fun _ => Set.univ) := fun y =>
    MaxContactAux.exists_local_generators hW y
  induction S with
  | nil hW => exact fun _ _ _ => trivial
  | snoc S K d hK cK cW σ t act' hb sσ st hX' hact' ih =>
    intro I a hA
    obtain ⟨hA1, hA2⟩ := hA
    refine ⟨ih I a hA1, ?_⟩
    have hAi : ∀ i : Fin a, StepsAdmissible S (derFam f DW I a i).I (derFam f DW I a i).m :=
      fun i => DerivAdmissibleAux.derivative_steps hW S I a i hA1
    have hStep : ∀ i : Fin a, IsAdmissibleFor K d
        (S.transform (derFam f DW I a i).I (derFam f DW I a i).m) (derFam f DW I a i).m :=
      fun i => DerivAdmissibleAux.step_lemma hFT S hK I a i hA1
        (fun j _ => DerivAdmissibleAux.derivative_steps hW S I a j hA1) hA2
    show IsAdmissibleFor K d (S.transform
      (MarkedIdeal.homogenizedSum a (derFam f DW I a)).I a) a
    have := MarkedIdeal.homogenizedSum_transform_aux a (derFam f DW I a) S hAi
    refine le_trans (le_of_eq this) ?_
    refine iSup₂_le fun l hl => ?_
    refine (prod_pow_le_weightedSectionIdeal K d
      (fun i => S.transform (derFam f DW I a i).I (derFam f DW I a i).m)
      (fun i => (derFam f DW I a i).m) l hStep Finset.univ).trans ?_
    rw [hl]

/-- The transform of `(𝒟^{(≤ i)}(ℐ), a - i)` lies in the derivative ideal of the transform of
`(ℐ, a)`. -/
private theorem transform_le_derivative (hW : IsLogSmoothOver sB DB f DW)
    (S : CobordantSequence sB DB f DW n X fX DX act s) (I : W.IdealSheafData) {a : ℕ} (i : ℕ)
    (hia : i ≤ a) (hA : StepsAdmissible S I a) :
    S.transform (logDerivativeIdeal f DW i I) (a - i) ≤
      logDerivativeIdeal fX DX i (S.transform I a) := by
  have hFT : CbFlemAux.FT f DW (fun _ => Set.univ) := fun y =>
    MaxContactAux.exists_local_generators hW y
  have hAj : ∀ j ≤ i, StepsAdmissible S
      (logDerivativeIdeal f DW j I (fun _ => Set.univ)) (a - j) := fun j _ =>
    DerivAdmissibleAux.derivative_steps hW S I a j hA
  have E := DerivTransformAux.main_aux (fun _ => Set.univ) hFT S I a i hia hA hAj
  have h1 : S.transform (logDerivativeIdeal f DW i I) (a - i) ≤
      logDerivativeIdeal fX DX i (S.transform I a)
        (DerivTransformAux.famRec (fun _ => Set.univ) S) := by
    rw [E]
    exact le_iSup₂ (f := fun (j : ℕ) (_ : j ≤ i) =>
      S.transform (logDerivativeIdeal f DW j I (fun _ => Set.univ)) (a - j)) i le_rfl
  exact h1.trans (CbFlemAux.logDerivativeIdeal_mono _ _ _ le_rfl fun _ => Set.subset_univ _)

/-- If every `G i` has logarithmic order at least `a - i` at `w`, then the homogenized sum
`∑_{l, ∑ l_i (a - i) = a} ∏ G_i ^ l_i` has logarithmic order at least `a` at `w`. -/
private theorem le_logOrder_homogenized (hX : IsLogSmoothOver sB DB fX DX) {a : ℕ}
    (G : Fin a → X.IdealSheafData) (w : X)
    (hG : ∀ i : Fin a, ((a - (i : ℕ) : ℕ) : ℕ∞) ≤ logOrder fX DX (G i) w) :
    (a : ℕ∞) ≤ logOrder fX DX
      (⨆ (l : Fin a → ℕ) (_ : ∑ i, l i * (a - (i : ℕ)) = a), ∏ i, G i ^ l i) w := by
  classical
  set S : Finset (Fin a → ℕ) := (Fintype.piFinset fun _ : Fin a => Finset.range (a + 1)).filter
    (fun l => ∑ i, l i * (a - (i : ℕ)) = a) with hS
  have hsub : (⨆ (l : Fin a → ℕ) (_ : ∑ i, l i * (a - (i : ℕ)) = a), ∏ i, G i ^ l i) ≤
      S.sup (fun l => ∏ i, G i ^ l i) := by
    refine iSup₂_le fun l hl => ?_
    refine Finset.le_sup (f := fun l : Fin a → ℕ => ∏ i, G i ^ l i) ?_
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_, hl⟩
    have h1 : l i * (a - (i : ℕ)) ≤ ∑ j, l j * (a - (j : ℕ)) :=
      Finset.single_le_sum (f := fun j : Fin a => l j * (a - (j : ℕ))) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hpos : 0 < a - (i : ℕ) := by have := i.2; omega
    have h2 : l i ≤ l i * (a - (i : ℕ)) := Nat.le_mul_of_pos_right _ hpos
    omega
  refine le_trans ?_ (SumSupportAux.logOrder_anti hX hsub w)
  refine SumSupportAux.le_logOrder_sup hX S _ w a fun l hl => ?_
  have hsum : ∑ i, l i * (a - (i : ℕ)) = a := (Finset.mem_filter.1 hl).2
  calc (a : ℕ∞) = ((∑ i, l i * (a - (i : ℕ)) : ℕ) : ℕ∞) := by exact_mod_cast hsum.symm
    _ = ∑ i, (l i : ℕ∞) * ((a - (i : ℕ) : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ ∑ i, logOrder fX DX (G i ^ l i) w := Finset.sum_le_sum fun i _ => by
        rw [IsLogSmoothOver.logOrder_pow hX]
        exact mul_le_mul' le_rfl (hG i)
    _ ≤ logOrder fX DX (∏ i ∈ Finset.univ, G i ^ l i) w :=
        SumSupportAux.le_logOrder_prod hX Finset.univ (fun i => G i ^ l i) w

private theorem isAdmissible_iff (S : CobordantSequence sB DB f DW n X fX DX act s)
    (I : W.IdealSheafData) (a : ℕ) :
    MarkedIdeal.IsAdmissible (⟨I, a⟩ : MarkedIdeal W) S ↔ StepsAdmissible S I a := by
  constructor
  · rintro ⟨ℐ', h⟩
    exact (stepsAdmissible_of_isAdmissible h).2
  · intro h
    exact ⟨_, DerivAdmissibleAux.isAdmissible_of_stepsAdmissible S I a h⟩

/-- An `(ℐ, a)`-admissible sequence is `ℋ(ℐ, a)`-admissible. -/
private theorem stepsAdmissible_homog (hW : IsLogSmoothOver sB DB f DW)
    (S : CobordantSequence sB DB f DW n X fX DX act s) (I : W.IdealSheafData) (a : ℕ)
    (hS : StepsAdmissible S I a) :
    StepsAdmissible S (MarkedIdeal.homogenization f DW ⟨I, a⟩).I a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact stepsAdmissible_zero S _
  · exact DerivAdmissibleAux.stepsAdmissible_mono S (homog_le_sum f DW I a) a
      (stepsAdmissible_sum hW S I a hS)

/-- An `ℋ(ℐ, a)`-admissible sequence is `(ℐ, a)`-admissible. -/
private theorem stepsAdmissible_of_homog (hW : IsLogSmoothOver sB DB f DW)
    (S : CobordantSequence sB DB f DW n X fX DX act s) (I : W.IdealSheafData) (a : ℕ)
    (hS : StepsAdmissible S (MarkedIdeal.homogenization f DW ⟨I, a⟩).I a) :
    StepsAdmissible S I a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact stepsAdmissible_zero S _
  · exact DerivAdmissibleAux.stepsAdmissible_mono S (le_homog hW I ha) a hS

/-- The support of the transform of `ℋ(ℐ, a)` is contained in that of `(ℐ, a)`. -/
private theorem logSupport_homog_subset (hW : IsLogSmoothOver sB DB f DW)
    (S : CobordantSequence sB DB f DW n X fX DX act s) (I : W.IdealSheafData) (a : ℕ) :
    (MarkedIdeal.transform (MarkedIdeal.homogenization f DW ⟨I, a⟩) S).logSupport fX DX ⊆
      (MarkedIdeal.transform (⟨I, a⟩ : MarkedIdeal W) S).logSupport fX DX := by
  intro w hw
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact (by simp : ((0 : ℕ) : ℕ∞) ≤ _)
  · have hX := DerivTransformAux.logSmooth_of_seq S
    have hle : S.transform I a ≤ S.transform
        (MarkedIdeal.homogenization f DW ⟨I, a⟩).I a :=
      DerivAdmissibleAux.transform_mono S (le_homog hW I ha) a
    exact le_trans hw (SumSupportAux.logOrder_anti hX hle w)

/-- If `S` is `(ℐ, a)`-admissible, the support of the transform of `(ℐ, a)` is contained in
that of `ℋ(ℐ, a)`. -/
private theorem logSupport_subset_homog (hW : IsLogSmoothOver sB DB f DW)
    (S : CobordantSequence sB DB f DW n X fX DX act s) (I : W.IdealSheafData) (a : ℕ)
    (hS : StepsAdmissible S I a) :
    (MarkedIdeal.transform (⟨I, a⟩ : MarkedIdeal W) S).logSupport fX DX ⊆
      (MarkedIdeal.transform (MarkedIdeal.homogenization f DW ⟨I, a⟩) S).logSupport fX DX := by
  intro w hw
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact (by simp : ((0 : ℕ) : ℕ∞) ≤ _)
  · have hX := DerivTransformAux.logSmooth_of_seq S
    have hAi : ∀ i : Fin a, StepsAdmissible S (derFam f DW I a i).I (derFam f DW I a i).m :=
      fun i => DerivAdmissibleAux.derivative_steps hW S I a i hS
    have hsig := MarkedIdeal.homogenizedSum_transform_aux a (derFam f DW I a) S hAi
    have hle : S.transform (MarkedIdeal.homogenization f DW ⟨I, a⟩).I a ≤
        S.transform (MarkedIdeal.homogenizedSum a (derFam f DW I a)).I a :=
      DerivAdmissibleAux.transform_mono S (homog_le_sum f DW I a) a
    have hle' := hle.trans (le_of_eq hsig)
    refine le_trans ?_ (SumSupportAux.logOrder_anti hX hle' w)
    refine le_logOrder_homogenized hX
      (fun i : Fin a => S.transform (derFam f DW I a i).I (derFam f DW I a i).m) w
      fun i => ?_
    have hi : (i : ℕ) < a := i.2
    have h1 := transform_le_derivative hW S I (a := a) i hi.le hS
    have h2 : ((a - (i : ℕ) : ℕ) : ℕ∞) ≤
        logOrder fX DX (logDerivativeIdeal fX DX i (S.transform I a)) w := by
      have := MarkedIdeal.logSupport_logDerivativeIdeal hX
        (⟨S.transform I a, a⟩ : MarkedIdeal X) hi
      have hw' : w ∈ MarkedIdeal.logSupport fX DX (⟨S.transform I a, a⟩ : MarkedIdeal X) := hw
      rw [← this] at hw'
      exact hw'
    exact h2.trans (SumSupportAux.logOrder_anti hX h1 w)

end Sequence

private theorem comap_sum' {X Y : Scheme.{u}} (g : Y ⟶ X) {ι : Type*} (s : Finset ι)
    (F : ι → X.IdealSheafData) : (∑ i ∈ s, F i).comap g = ∑ i ∈ s, (F i).comap g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact Scheme.IdealSheafData.comap_bot g
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, Scheme.IdealSheafData.add_eq_sup,
      Scheme.IdealSheafData.add_eq_sup]
    exact (Scheme.IdealSheafData.map_gc g).l_sup

/-- The homogenization commutes with smooth pullback. -/
private theorem comap_homogenization [CharZero k] (hW : IsLogSmoothOver sB DB f DW)
    {W' : Scheme.{u}} (g : W' ⟶ W) [Smooth g] (𝔞 : MarkedIdeal W) :
    (⟨(MarkedIdeal.homogenization f DW 𝔞).I.comap g, (MarkedIdeal.homogenization f DW 𝔞).m⟩ :
        MarkedIdeal W') =
      MarkedIdeal.homogenization (g ≫ f) (DW.comap g).radical ⟨𝔞.I.comap g, 𝔞.m⟩ := by
  show (⟨(∑ i ∈ Finset.range 𝔞.m,
      logDerivativeIdeal f DW i 𝔞.I * logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I ^ i).comap g,
      𝔞.m⟩ : MarkedIdeal W') = ⟨∑ i ∈ Finset.range 𝔞.m,
      logDerivativeIdeal (g ≫ f) (DW.comap g).radical i (𝔞.I.comap g) *
      logDerivativeIdeal (g ≫ f) (DW.comap g).radical (𝔞.m - 1) (𝔞.I.comap g) ^ i, 𝔞.m⟩
  congr 1
  rw [comap_sum']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Stacks.IdealSheaf.comap_mul, comap_pow_sheaf,
    IsLogSmoothOver.logDerivativeIdeal_comap_of_smooth hW g 𝔞.I i,
    IsLogSmoothOver.logDerivativeIdeal_comap_of_smooth hW g 𝔞.I (𝔞.m - 1)]

end HomogEquivAux

namespace MarkedIdeal

/-- **The homogenization is equivalent.** On a log smooth `B`-scheme `(W, D_W, f)` over a field
of characteristic zero, the homogenization `ℋ(ℐ, a)` of a marked ideal `𝔞 = (ℐ, a)` is
equivalent to `(ℐ, a)`. -/
@[mmp "lem_tzn1_mk_homogenization_equivalent"]
public theorem homogenization_isEquivalent {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) (𝔞 : MarkedIdeal W) :
    IsEquivalent sB DB f DW (homogenization f DW 𝔞) 𝔞 := by
  refine ⟨?_, ?_⟩
  · intro W' g _ n X fX DX act s S hS
    rw [HomogEquivAux.comap_homogenization hW g 𝔞]
    have hW' := DerivAdmissibleAux.logSmooth_base S
    rw [HomogEquivAux.isAdmissible_iff] at hS
    exact ⟨(HomogEquivAux.isAdmissible_iff S _ _).2
      (HomogEquivAux.stepsAdmissible_homog hW' S _ _ hS),
      HomogEquivAux.logSupport_homog_subset hW' S _ _⟩
  · intro W' g _ n X fX DX act s S hS
    rw [HomogEquivAux.comap_homogenization hW g 𝔞] at hS ⊢
    have hW' := DerivAdmissibleAux.logSmooth_base S
    have hS' := (HomogEquivAux.isAdmissible_iff S _ _).1 hS
    have hS'' := HomogEquivAux.stepsAdmissible_of_homog hW' S _ _ hS'
    exact ⟨(HomogEquivAux.isAdmissible_iff S _ _).2 hS'',
      HomogEquivAux.logSupport_subset_homog hW' S _ _ hS''⟩

end MarkedIdeal

end MMP
