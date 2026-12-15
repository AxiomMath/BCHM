module
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSum
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.LogOrderPow
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.LogOrderSum

/-!
# The support of a homogenized sum of marked ideals

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero, let
`(ℐ_i, a_i)_{i ∈ ι}` be a finite family of marked ideals on `W`, and let `c ≥ 1` be an integer
divisible by every `a_i`. The support of the homogenized sum `Σ_c((ℐ_i, a_i)_i)` is the
intersection of the supports of the `(ℐ_i, a_i)`:
`supp(Σ_c((ℐ_i, a_i)_i)) = ⋂_i supp(ℐ_i, a_i)`.

At a point `w` with `ν_i = logord_{ℐ_i/B}(w) ≥ a_i` for all `i`, each product `∏_i ℐ_i ^ {l_i}`
with `∑_i l_i a_i = c` has log order at least `∑_i l_i ν_i ≥ c`, hence so does their sum. If
`ν_i < a_i` for some `i`, the sum contains `ℐ_i ^ {c / a_i}`, whose log order is
`(c / a_i) ν_i < c`.

## Main results

* `IsLogSmoothOver.logSupport_homogenizedSum`: the support of `Σ_c((ℐ_i, a_i)_i)` is
  `⋂ i, supp(ℐ_i, a_i)`.

## Implementation notes

* The condition `a_i ≥ 1` for all `i` is not a separate hypothesis: it follows from `c ≥ 1` and
  `a_i ∣ c`.
* The hypothesis `c ≥ 1` cannot be dropped: for `c = 0` the homogenized sum is `(𝒪_W, 0)`, whose
  support is all of `W`.
* Characteristic zero and log smoothness are the hypotheses under which the log order of a power
  is multiplicative, `IsLogSmoothOver.logOrder_pow`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.1
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP

namespace SumSupportAux

private theorem stalk_eq_top_iff {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk I x = ⊤ ↔ x ∉ I.support := by
  have : IdealSheafData.stalk I x = I.stalkIdeal x := by
    unfold IdealSheafData.stalk Scheme.IdealSheafData.stalkIdeal
    rw [iSup_subtype']
    rfl
  rw [this, I.stalkIdeal_eq_top_iff]

private theorem logDerivativeIdeal_bot_le {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (a : ℕ) : logDerivativeIdeal f DW a (⊥ : W.IdealSheafData) ≤ ⊥ := by
  unfold logDerivativeIdeal
  refine sInf_le ?_
  intro W₀ l hl hδ V g hg
  rw [Scheme.IdealSheafData.comap_bot] at hg ⊢
  have hg0 : g = 0 := by
    have hb : (⊥ : W₀.toScheme.IdealSheafData).ideal V = ⊥ := rfl
    rw [hb] at hg
    exact Ideal.mem_bot.1 hg
  have : l.foldr (fun δ h ↦ δ.d (X := Opposite.op V.1) h) g = 0 := by
    subst hg0
    clear hl hδ
    induction l with
    | nil => rfl
    | cons δ l ih =>
      exact (congrArg (fun x => δ.d (X := Opposite.op V.1) x) ih).trans (map_zero _)
  rw [this]
  exact Ideal.zero_mem _

private theorem logOrder_bot {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData) (w : W) :
    logOrder f DW (⊥ : W.IdealSheafData) w = ⊤ := by
  refine eq_top_iff.2 (le_iInf₂ fun a ha => ?_)
  exfalso
  rw [stalk_eq_top_iff] at ha
  apply ha
  rw [le_bot_iff.1 (logDerivativeIdeal_bot_le f DW a), Scheme.IdealSheafData.support_bot]
  trivial

private theorem logOrder_anti {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {X Y : W.IdealSheafData} (h : Y ≤ X) (w : W) :
    logOrder f DW X w ≤ logOrder f DW Y w := by
  have h1 := hW.logOrder_add X Y w
  rw [Scheme.IdealSheafData.add_eq_sup, sup_eq_left.2 h] at h1
  rw [h1]
  exact min_le_right _ _

private theorem le_logOrder_prod {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {ι : Type v} (s : Finset ι) (F : ι → W.IdealSheafData)
    (w : W) :
    ∑ i ∈ s, logOrder f DW (F i) w ≤ logOrder f DW (∏ i ∈ s, F i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (add_le_add_right ih _).trans (le_logOrder_mul hW _ _ w)

private theorem le_logOrder_sup {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {ι : Type v} (s : Finset ι) (F : ι → W.IdealSheafData)
    (w : W) (n : ℕ∞) (h : ∀ i ∈ s, n ≤ logOrder f DW (F i) w) :
    n ≤ logOrder f DW (s.sup F) w := by
  refine Finset.sup_induction (p := fun X : W.IdealSheafData => n ≤ logOrder f DW X w)
    (by simp [logOrder_bot]) (fun a ha b hb => ?_) h
  rw [← Scheme.IdealSheafData.add_eq_sup, hW.logOrder_add]
  exact le_min ha hb

private theorem le_logOrder_of_le_logOrder_homogenizedSum {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) {ι : Type v} [Fintype ι]
    {c : ℕ} (hc : 0 < c) {𝔞 : ι → MarkedIdeal W} (h𝔞 : ∀ i, (𝔞 i).m ∣ c) {w : W}
    (hw : (c : ℕ∞) ≤ logOrder f DW (MarkedIdeal.homogenizedSum c 𝔞).I w) (i : ι) :
    (𝔞 i).m ≤ logOrder f DW (𝔞 i).I w := by
  classical
  obtain ⟨q, hq⟩ := h𝔞 i
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · omega
    · exact hq0
  have hsum : ∑ j, (Pi.single i q : ι → ℕ) j * (𝔞 j).m = c := by
    rw [Finset.sum_eq_single i]
    · simp [hq, mul_comm]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hle : (𝔞 i).I ^ q ≤ (MarkedIdeal.homogenizedSum c 𝔞).I := by
    refine le_iSup₂_of_le (f := fun (l : ι → ℕ) (_ : ∑ j, l j * (𝔞 j).m = c) =>
      ∏ j, (𝔞 j).I ^ l j) (Pi.single i q) hsum (le_of_eq ?_)
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have h1 := logOrder_anti h hle w
  rw [IsLogSmoothOver.logOrder_pow h] at h1
  have h2 := hw.trans h1
  cases hν : logOrder f DW (𝔞 i).I w with
  | top => exact le_top
  | coe n =>
    rw [hν] at h2
    have h3 : c ≤ q * n := by exact_mod_cast h2
    have h4 : (𝔞 i).m * q ≤ n * q := by
      rw [← hq, mul_comm n]
      exact h3
    exact_mod_cast Nat.le_of_mul_le_mul_right h4 hq0

private theorem le_logOrder_homogenizedSum_of_forall_le {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) {ι : Type v} [Fintype ι]
    {c : ℕ} (hc : 0 < c) {𝔞 : ι → MarkedIdeal W} (h𝔞 : ∀ i, (𝔞 i).m ∣ c) {w : W}
    (hw : ∀ i, (𝔞 i).m ≤ logOrder f DW (𝔞 i).I w) :
    (c : ℕ∞) ≤ logOrder f DW (MarkedIdeal.homogenizedSum c 𝔞).I w := by
  classical
  have hpos : ∀ i, 0 < (𝔞 i).m := fun i => Nat.pos_of_dvd_of_pos (h𝔞 i) hc
  set S : Finset (ι → ℕ) := (Fintype.piFinset fun _ : ι => Finset.range (c + 1)).filter
    (fun l => ∑ i, l i * (𝔞 i).m = c)
  have hsub : (MarkedIdeal.homogenizedSum c 𝔞).I ≤ S.sup (fun l => ∏ i, (𝔞 i).I ^ l i) := by
    refine iSup₂_le fun l hl => ?_
    refine Finset.le_sup (f := fun l : ι → ℕ => ∏ i, (𝔞 i).I ^ l i) ?_
    refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 ?_, hl⟩
    have h1 : l i * (𝔞 i).m ≤ ∑ j, l j * (𝔞 j).m :=
      Finset.single_le_sum (f := fun j => l j * (𝔞 j).m) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 : l i ≤ l i * (𝔞 i).m := Nat.le_mul_of_pos_right _ (hpos i)
    omega
  refine le_trans ?_ (logOrder_anti h hsub w)
  refine le_logOrder_sup h S _ w c fun l hl => ?_
  calc (c : ℕ∞) = ∑ i, (l i : ℕ∞) * ((𝔞 i).m : ℕ∞) := by
        rw [← (Finset.mem_filter.1 hl).2]
        push_cast
        rfl
    _ ≤ ∑ i, logOrder f DW ((𝔞 i).I ^ l i) w := Finset.sum_le_sum fun i _ => by
        rw [IsLogSmoothOver.logOrder_pow h]
        exact mul_le_mul' le_rfl (hw i)
    _ ≤ logOrder f DW (∏ i ∈ Finset.univ, (𝔞 i).I ^ l i) w :=
        le_logOrder_prod h Finset.univ (fun i => (𝔞 i).I ^ l i) w

end SumSupportAux

/-- *Support of a homogenized sum*: on a log smooth `B`-scheme `(W, D_W, f)` over a field of
characteristic zero, if `c ≥ 1` is divisible by every marking `a_i` of a finite family of marked
ideals `(ℐ_i, a_i)_i`, then the support of the homogenized sum `Σ_c((ℐ_i, a_i)_i)` is the
intersection of the supports of the `(ℐ_i, a_i)`. -/
@[mmp "lem_tzn1_mk_sum_support"]
public theorem IsLogSmoothOver.logSupport_homogenizedSum {k : Type u} [Field k] [CharZero k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (h : IsLogSmoothOver sB DB f DW) {ι : Type v} [Fintype ι]
    {c : ℕ} (hc : 0 < c) {𝔞 : ι → MarkedIdeal W} (h𝔞 : ∀ i, (𝔞 i).m ∣ c) :
    (MarkedIdeal.homogenizedSum c 𝔞).logSupport f DW = ⋂ i, (𝔞 i).logSupport f DW := by
  ext w
  simp only [Set.mem_iInter]
  change (c : ℕ∞) ≤ logOrder f DW (MarkedIdeal.homogenizedSum c 𝔞).I w ↔
    ∀ i, (𝔞 i).m ≤ logOrder f DW (𝔞 i).I w
  exact ⟨fun hw i => SumSupportAux.le_logOrder_of_le_logOrder_homogenizedSum h hc h𝔞 hw i,
    SumSupportAux.le_logOrder_homogenizedSum_of_forall_le h hc h𝔞⟩

end MMP

end
