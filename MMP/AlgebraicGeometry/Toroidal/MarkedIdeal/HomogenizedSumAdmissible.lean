module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSum
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Transform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealRoot
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizedSumTransform

/-!
# Admissibility for a homogenized sum

Let `(ℐ_i, a_i)_{i ∈ ι}` be a finite family of marked ideals on a log smooth `B`-scheme `W`, and
let `c ≥ 1` be divisible by every `a_i`. A cobordant sequence `W_n → ⋯ → W_0 = W` is admissible
for the homogenized sum `Σ_c((ℐ_i, a_i)_i)` (`MarkedIdeal.homogenizedSum`) if and only if it is
`(ℐ_i, a_i)`-admissible for every `i` (`MarkedIdeal.IsAdmissible`).

For a single centre `J = K^{1/d}` and ideals `𝒳_i`, the sum `∑_{l ∈ Λ} ∏_i 𝒳_i^{l_i}` lies in
`J_c` if and only if every `𝒳_i` lies in `J_{a_i}`: one direction is multiplicativity of the
filtration `J_•`, the other uses `(c / a_i) e_i ∈ Λ` and that `J_•` is closed under roots. The
transforms of the sum along the first `k` steps are the homogenized sums of the transforms, so the
equivalence propagates along the sequence by induction on its length.

## Main results

* `MarkedIdeal.isAdmissible_homogenizedSum_iff`: for `0 < c` and `a_i ∣ c` for all `i`, a
  cobordant sequence is `Σ_c((ℐ_i, a_i)_i)`-admissible iff it is `(ℐ_i, a_i)`-admissible for
  every `i`.

## Implementation notes

* [ATW20] assumes `a_i ≥ 1`, `c ≥ 1` and `a_i ∣ c`. The first follows from the other two,
  since `0 ∣ c` forces `c = 0`, so only `0 < c` and `a_i ∣ c` are assumed. Both are needed: for
  `c = 0` the sum is `(𝒪_W, 0)`, for which every sequence is admissible.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20], §5.1
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u v

namespace MMP

section IdealLevel

variable {X : Scheme.{u}}

private lemma one_le_weightedSectionIdeal_zero (K : X.IdealSheafData) (d : ℕ) :
    1 ≤ weightedSectionIdeal K d 0 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  show _ ≤ Scheme.IdealSheafData.ofIdeals _
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro U
  rw [Scheme.IdealSheafData.ideal_top]
  intro g _
  refine Ideal.subset_span ⟨Polynomial.X - Polynomial.C (g ^ d), Polynomial.monic_X_sub_C _,
    by simp, fun i => ?_⟩
  have : (K ^ (0 : ℤ).toNat).ideal U = ⊤ := by
    rw [Int.toNat_zero, pow_zero, Scheme.IdealSheafData.one_eq_top,
      Scheme.IdealSheafData.ideal_top]
    rfl
  rw [this, Ideal.top_pow]
  exact Submodule.mem_top

private lemma pow_le_weightedSectionIdeal (K : X.IdealSheafData) (d : ℕ) {ℐ : X.IdealSheafData}
    {a : ℕ} (h : ℐ ≤ weightedSectionIdeal K d a) (m : ℕ) :
    ℐ ^ m ≤ weightedSectionIdeal K d ((m * a : ℕ) : ℤ) := by
  induction m with
  | zero =>
    simpa using one_le_weightedSectionIdeal_zero K d
  | succ m ih =>
    calc ℐ ^ (m + 1) = ℐ ^ m * ℐ := pow_succ _ _
      _ ≤ weightedSectionIdeal K d ((m * a : ℕ) : ℤ) * weightedSectionIdeal K d a :=
        mul_le_mul' ih h
      _ ≤ weightedSectionIdeal K d (((m * a : ℕ) : ℤ) + a) :=
        (weightedSectionIdeal_mul_le_and_antitone K d).1 _ _
      _ = weightedSectionIdeal K d (((m + 1) * a : ℕ) : ℤ) := by
        congr 1; push_cast; ring

private lemma prod_pow_le_weightedSectionIdeal {ι : Type v} [Fintype ι] (K : X.IdealSheafData)
    (d : ℕ) (ℐ : ι → X.IdealSheafData) (a l : ι → ℕ)
    (h : ∀ i, ℐ i ≤ weightedSectionIdeal K d (a i)) (t : Finset ι) :
    ∏ i ∈ t, ℐ i ^ l i ≤ weightedSectionIdeal K d ((∑ i ∈ t, l i * a i : ℕ) : ℤ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one_le_weightedSectionIdeal_zero K d
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    calc ℐ i ^ l i * ∏ j ∈ t, ℐ j ^ l j
        ≤ weightedSectionIdeal K d ((l i * a i : ℕ) : ℤ) *
          weightedSectionIdeal K d ((∑ i ∈ t, l i * a i : ℕ) : ℤ) :=
        mul_le_mul' (pow_le_weightedSectionIdeal K d (h i) _) ih
      _ ≤ _ := by
        refine (weightedSectionIdeal_mul_le_and_antitone K d).1 _ _ |>.trans ?_
        push_cast
        exact le_rfl

/-- For `0 < d`, `0 < c` and `a i ∣ c`, the sum `∑_{l ∈ Λ} ∏_i ℐ_i ^ l_i` lies in `J_c` if and
only if every `ℐ_i` lies in `J_{a_i}`. -/
private lemma isAdmissibleFor_iSup_iff {ι : Type v} [Fintype ι] (K : X.IdealSheafData) {d : ℕ}
    (hd : 0 < d) {c : ℕ} (hc : 0 < c) (ℐ : ι → X.IdealSheafData) (a : ι → ℕ)
    (hdvd : ∀ i, a i ∣ c) :
    IsAdmissibleFor K d (⨆ (l : ι → ℕ) (_ : ∑ i, l i * a i = c), ∏ i, ℐ i ^ l i) c ↔
      ∀ i, IsAdmissibleFor K d (ℐ i) (a i) := by
  classical
  constructor
  · intro h i
    have ha : 0 < a i := Nat.pos_of_ne_zero fun h0 => by
      have := hdvd i; rw [h0, zero_dvd_iff] at this; omega
    obtain ⟨q, hq⟩ := hdvd i
    have hqpos : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hq; omega
    have hl : ∑ j, (Pi.single i q : ι → ℕ) j * a j = c := by
      rw [Finset.sum_eq_single i]
      · simp [hq, mul_comm]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    have h1 : ∏ j, ℐ j ^ (Pi.single i q : ι → ℕ) j ≤ weightedSectionIdeal K d c :=
      le_trans (le_iSup₂_of_le (Pi.single i q) hl le_rfl) h
    have h2 : ℐ i ^ q ≤ weightedSectionIdeal K d c := by
      refine le_trans (le_of_eq ?_) h1
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
    show ℐ i ≤ weightedSectionIdeal K d (a i)
    rw [Scheme.IdealSheafData.le_def]
    intro U g hg
    refine mem_weightedSectionIdeal_of_pow_mem K hd hqpos (e := a i) ?_
    have hg' : g ^ q ∈ (ℐ i ^ q).ideal U := by
      rw [Scheme.IdealSheafData.ideal_pow]
      exact Ideal.pow_mem_pow hg q
    have := (Scheme.IdealSheafData.le_def.1 h2) U hg'
    have e : ((q : ℤ) * (a i : ℤ)) = (c : ℤ) := by rw [hq]; push_cast; ring
    rw [e]
    exact this
  · intro h
    refine iSup_le fun l => iSup_le fun hl => ?_
    refine (prod_pow_le_weightedSectionIdeal K d ℐ a l h Finset.univ).trans ?_
    rw [hl]

end IdealLevel

section Sequence

/-- Every step of `S` is admissible for the running ideals of `(ℐ, a)`. -/
private def StepsAdm {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} :
    CobordantSequence sB DB f DW n X fX DX act s → W.IdealSheafData → ℕ → Prop
  | .nil _, _, _ => True
  | .snoc S K d _ _ _ _ _ _ _ _ _ _ _, ℐ, a =>
      StepsAdm S ℐ a ∧ IsAdmissibleFor K d (S.transform ℐ a) a

private theorem steps_of_isAdmissible {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ℐ : W.IdealSheafData} {a : ℕ}
    {S : CobordantSequence sB DB f DW n X fX DX act s} {ℐ' : X.IdealSheafData}
    (h : S.IsAdmissible ℐ a ℐ') : ℐ' = S.transform ℐ a ∧ StepsAdm S ℐ a := by
  induction h with
  | nil hW => exact ⟨rfl, trivial⟩
  | snoc h hadm ih =>
    obtain ⟨rfl, h2⟩ := ih
    exact ⟨rfl, h2, hadm⟩

private theorem steps_iff_isAdmissible {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (ℐ : W.IdealSheafData) (a : ℕ)
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    StepsAdm S ℐ a ↔ ∃ ℐ' : X.IdealSheafData, S.IsAdmissible ℐ a ℐ' := by
  constructor
  · intro h
    induction S with
    | nil hW => exact ⟨ℐ, .nil hW⟩
    | snoc S K d hK cK cW σ t act' hb sσ st hX' hact' ih =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨ℐ', h3⟩ := ih h1
      obtain ⟨rfl, -⟩ := steps_of_isAdmissible h3
      exact ⟨_, .snoc h3 h2⟩
  · rintro ⟨ℐ', h⟩
    exact (steps_of_isAdmissible h).2

private theorem steps_homogenizedSum_iff {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ι : Type v} [Fintype ι] {c : ℕ} {𝔞 : ι → MarkedIdeal W}
    (hc : 0 < c) (hdvd : ∀ i, (𝔞 i).m ∣ c) (S : CobordantSequence sB DB f DW n X fX DX act s) :
    StepsAdm S (MarkedIdeal.homogenizedSum c 𝔞).I c ↔ ∀ i, StepsAdm S (𝔞 i).I (𝔞 i).m := by
  induction S with
  | nil hW => exact ⟨fun _ _ => trivial, fun _ => trivial⟩
  | snoc S K d hK cK cW σ t act' hb sσ st hX' hact' ih =>
    have key : (∀ i, StepsAdm S (𝔞 i).I (𝔞 i).m) →
        S.transform (MarkedIdeal.homogenizedSum c 𝔞).I c =
          ⨆ (l : ι → ℕ) (_ : ∑ i, l i * (𝔞 i).m = c),
            ∏ i, S.transform (𝔞 i).I (𝔞 i).m ^ l i := by
      intro hS
      have hsum : (MarkedIdeal.homogenizedSum c 𝔞).IsAdmissible S :=
        (steps_iff_isAdmissible _ _ S).1 (ih.2 hS)
      have h𝔞 : ∀ i, (𝔞 i).IsAdmissible S := fun i => (steps_iff_isAdmissible _ _ S).1 (hS i)
      exact congrArg (fun 𝔟 : MarkedIdeal _ => 𝔟.I) (MarkedIdeal.homogenizedSum_transform c 𝔞 S h𝔞 hsum)
    show (StepsAdm S _ c ∧ IsAdmissibleFor K d (S.transform (MarkedIdeal.homogenizedSum c 𝔞).I c) c) ↔
      ∀ i, (StepsAdm S (𝔞 i).I (𝔞 i).m ∧
        IsAdmissibleFor K d (S.transform (𝔞 i).I (𝔞 i).m) (𝔞 i).m)
    constructor
    · rintro ⟨h1, h2⟩
      have hS := ih.1 h1
      rw [key hS] at h2
      have := (isAdmissibleFor_iSup_iff K hK.pos hc
        (fun i => S.transform (𝔞 i).I (𝔞 i).m) (fun i => (𝔞 i).m) hdvd).1 h2
      exact fun i => ⟨hS i, this i⟩
    · intro h
      have hS := fun i => (h i).1
      refine ⟨ih.2 hS, ?_⟩
      rw [key hS]
      exact (isAdmissibleFor_iSup_iff K hK.pos hc
        (fun i => S.transform (𝔞 i).I (𝔞 i).m) (fun i => (𝔞 i).m) hdvd).2 fun i => (h i).2

end Sequence

/-- **Admissibility for a homogenized sum.** If `c ≥ 1` is divisible by every marking `a_i`, a
cobordant sequence `S` on `W` is `Σ_c((ℐ_i, a_i)_i)`-admissible if and only if it is
`(ℐ_i, a_i)`-admissible for every `i`. -/
@[mmp "lem_tzn1_mk_sum_admissible"]
public theorem MarkedIdeal.isAdmissible_homogenizedSum_iff {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {ι : Type v} [Fintype ι] {c : ℕ} {𝔞 : ι → MarkedIdeal W}
    (hc : 0 < c) (hdvd : ∀ i, (𝔞 i).m ∣ c) (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (homogenizedSum c 𝔞).IsAdmissible S ↔ ∀ i, (𝔞 i).IsAdmissible S := by
  have h : ∀ 𝔟 : MarkedIdeal W, 𝔟.IsAdmissible S ↔ StepsAdm S 𝔟.I 𝔟.m :=
    fun 𝔟 => (steps_iff_isAdmissible _ _ S).symm
  rw [h]
  simp only [h]
  exact steps_homogenizedSum_iff hc hdvd S

end MMP
