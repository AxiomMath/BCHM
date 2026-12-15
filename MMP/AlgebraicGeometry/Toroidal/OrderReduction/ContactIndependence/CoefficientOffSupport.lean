module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.CoefficientIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Homogenization
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderUpperSemicontinuous
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.HomogenizationEquivalent

/-!
# The coefficient ideal is trivial off the support

Let `(Y, D_Y, f)` be a log smooth `B`-scheme and `(ℐ, a)` a marked ideal on `Y` with `a ≥ 1`. Let
`𝒳` be the ideal of the homogenization `ℋ(ℐ, a)` (`MarkedIdeal.homogenization`) and `𝒞 = 𝒞(𝒳, a)`
its coefficient ideal (`MarkedIdeal.coefficientIdeal`). The complement `V = Y ∖ supp(ℐ, a)` of the
support (`MarkedIdeal.logSupport`) is open, and `𝒞` is the unit ideal on `V`. Consequently, for
every closed subscheme `H ⊆ Y`, the restriction `𝒞 𝒪_{H ∩ V}` is the unit ideal and the marked
ideal `(𝒞 𝒪_{H ∩ V}, a!)` on `H ∩ V` has empty support.

## Main results

* `MarkedIdeal.coefficientIdeal_homogenization_eq_top_off_logSupport`: the complement of
  `supp(ℐ, a)` is open, and on every open `V` disjoint from `supp(ℐ, a)` the ideal `𝒞` restricts
  to `𝒪_V`, as does its restriction to `H ∩ V` for any closed subscheme `H`, where moreover
  `(𝒞 𝒪_{H ∩ V}, a!)` has empty support.

## Implementation notes

* The statement is made for every open `V` disjoint from `supp(ℐ, a)`, which contains the case
  `V = Y ∖ supp(ℐ, a)`.
* The restriction of an ideal sheaf to an open `V` is its pullback along the inclusion `V.ι`, and
  the unit ideal is `⊤`.
* A closed subscheme `H` is given by its ideal sheaf; `H ∩ V` is the open `H.subschemeι ⁻¹ᵁ V` of
  `H.subscheme`. As a `B`-scheme it carries the structure morphism through `H.subschemeι ≫ f` and
  the boundary `((D_Y ∩ H)_red ∩ V)_red`, written with radicals of pullbacks of ideal sheaves.

## References

* [Wło23] J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*
* [ATW19] D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal
  orbifolds*, arXiv:1709.03185
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace MarkedIdeal

private theorem support_pow_le {X : Scheme.{u}} (T : X.IdealSheafData) (j : ℕ) :
    (T ^ j).support ≤ T.support := by
  induction j with
  | zero =>
    rw [pow_zero, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
    exact bot_le
  | succ j ih =>
    rw [pow_succ, Scheme.IdealSheafData.support_mul]
    exact sup_le ih le_rfl

/-- The support of the coefficient ideal of the homogenization lies in the support of `(ℐ, a)`. -/
private theorem support_coefficientIdeal_subset {k : Type u} [Field k]
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} {𝔞 : MarkedIdeal Y} (hY : IsLogSmoothOver sB DB f DY)
    (ha : 1 ≤ 𝔞.m) :
    ((coefficientIdeal f DY (homogenization f DY 𝔞)).I.support : Set Y) ⊆
      𝔞.logSupport f DY := by
  classical
  rw [show 𝔞.logSupport f DY = ((logDerivativeIdeal f DY (𝔞.m - 1) 𝔞.I).support : Set Y) from
    setOf_le_logOrder_eq_support f DY 𝔞.I ha]
  set T := logDerivativeIdeal f DY (𝔞.m - 1) 𝔞.I with hT
  set 𝒳 := (homogenization f DY 𝔞).I with h𝒳
  have h1 : 𝒳.support ≤ T.support := by
    have hle : T * T ^ (𝔞.m - 1) ≤ 𝒳 := by
      have := Finset.single_le_sum (f := fun i => logDerivativeIdeal f DY i 𝔞.I *
        logDerivativeIdeal f DY (𝔞.m - 1) 𝔞.I ^ i) (s := Finset.range 𝔞.m)
        (fun _ _ => bot_le) (Finset.mem_range.2 (by omega : 𝔞.m - 1 < 𝔞.m))
      exact this
    refine (Scheme.IdealSheafData.support_antitone hle).trans ?_
    rw [Scheme.IdealSheafData.support_mul]
    exact sup_le le_rfl (support_pow_le T _)
  have h2 : (coefficientIdeal f DY (homogenization f DY 𝔞)).I.support ≤ 𝒳.support := by
    let i0 : Fin 𝔞.m := ⟨0, by omega⟩
    let l : Fin 𝔞.m → ℕ := Pi.single i0 (𝔞.m - 1).factorial
    have hl : ∑ i, l i * (𝔞.m - (i : ℕ)) = 𝔞.m.factorial := by
      rw [Finset.sum_eq_single i0]
      · simp only [l, Pi.single_eq_same, i0]
        obtain ⟨c, hc⟩ : ∃ c, 𝔞.m = c + 1 := ⟨𝔞.m - 1, by omega⟩
        rw [hc]
        simp [Nat.factorial_succ, mul_comm]
      · intro i _ hi
        simp [l, Pi.single_eq_of_ne hi]
      · simp
    have hterm : (logDerivativeIdeal f DY 0 𝒳) ^ (𝔞.m - 1).factorial ≤
        (coefficientIdeal f DY (homogenization f DY 𝔞)).I := by
      show _ ≤ ⨆ (l : Fin 𝔞.m → ℕ) (_ : ∑ i, l i * (𝔞.m - (i : ℕ)) = 𝔞.m.factorial),
        ∏ i : Fin 𝔞.m, (logDerivativeIdeal f DY i 𝒳) ^ l i
      refine le_iSup₂_of_le l hl (le_of_eq ?_)
      rw [Fintype.prod_eq_single i0]
      · simp [l, i0]
      · intro i hi
        simp [l, Pi.single_eq_of_ne hi]
    refine (Scheme.IdealSheafData.support_antitone hterm).trans ?_
    refine (support_pow_le _ _).trans ?_
    exact Scheme.IdealSheafData.support_antitone (HomogEquivAux.le_logDerivativeIdeal' hY 𝒳 0)
  exact fun w hw => h1 (h2 hw)

/-- The derivative ideal of the unit ideal is the unit ideal, on any `B`-scheme. -/
private theorem logDerivativeIdeal_top {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (a : ℕ) : logDerivativeIdeal f DW a ⊤ = ⊤ := by
  refine eq_top_iff.2 (le_sInf fun J hJ => ?_)
  have h := hJ ⊤ [] (by simp) (fun δ hδ => absurd hδ List.not_mem_nil)
  have hle : (⊤ : W.IdealSheafData).comap (⊤ : W.Opens).ι ≤ J.comap (⊤ : W.Opens).ι :=
    fun V g hg => h V g hg
  rw [Scheme.IdealSheafData.comap_top, top_le_iff,
    ← Scheme.IdealSheafData.support_eq_bot_iff] at hle
  rw [top_le_iff, ← Scheme.IdealSheafData.support_eq_bot_iff]
  ext w
  simp only [TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false, iff_false,
    SetLike.mem_coe]
  intro hw
  have : (⟨w, trivial⟩ : (⊤ : W.Opens)) ∈
      ((J.comap (⊤ : W.Opens).ι).support : Set (⊤ : W.Opens)) := by
    rw [Scheme.IdealSheafData.support_comap]
    show (⊤ : W.Opens).ι _ ∈ J.support
    rw [Scheme.Opens.ι_apply]
    exact hw
  rw [hle] at this
  exact this

/-- **The coefficient ideal is trivial off the support.** Let `(Y, D_Y, f)` be log smooth,
`𝔞 = (ℐ, a)` a marked ideal with `a ≥ 1` and `𝒞 = 𝒞(𝒳, a)` the coefficient ideal of the
homogenization `ℋ(ℐ, a)`. Then the complement of `supp(ℐ, a)` is open, and for every open `V`
disjoint from `supp(ℐ, a)`: `𝒞|_V = 𝒪_V`, and for every closed subscheme `H ⊆ Y`,
`𝒞 𝒪_{H ∩ V} = 𝒪_{H ∩ V}` and the marked ideal `(𝒞 𝒪_{H ∩ V}, a!)` on `H ∩ V` has empty support. -/
@[mmp "lem_tzn1_al_contact_independence_coefficient_off_support"]
public theorem coefficientIdeal_homogenization_eq_top_off_logSupport {k : Type u} [Field k]
    {B Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : Y ⟶ B}
    {DY : Y.IdealSheafData} (hY : IsLogSmoothOver sB DB f DY) {𝔞 : MarkedIdeal Y}
    (ha : 1 ≤ 𝔞.m) :
    IsOpen (𝔞.logSupport f DY)ᶜ ∧
      ∀ V : Y.Opens, Disjoint (V : Set Y) (𝔞.logSupport f DY) →
        (coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap V.ι = ⊤ ∧
        ∀ H : Y.IdealSheafData,
          ((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H.subschemeι).comap
              (H.subschemeι ⁻¹ᵁ V).ι = ⊤ ∧
          MarkedIdeal.logSupport ((H.subschemeι ⁻¹ᵁ V).ι ≫ H.subschemeι ≫ f)
            ((DY.comap H.subschemeι).radical.comap (H.subschemeι ⁻¹ᵁ V).ι).radical
            ⟨((coefficientIdeal f DY (homogenization f DY 𝔞)).I.comap H.subschemeι).comap
              (H.subschemeι ⁻¹ᵁ V).ι, 𝔞.m.factorial⟩ = ∅ := by
  classical
  set 𝒞 := (coefficientIdeal f DY (homogenization f DY 𝔞)).I with h𝒞
  have hsub := support_coefficientIdeal_subset hY ha
  rw [← h𝒞] at hsub
  have hS : 𝔞.logSupport f DY = ((logDerivativeIdeal f DY (𝔞.m - 1) 𝔞.I).support : Set Y) :=
    setOf_le_logOrder_eq_support f DY 𝔞.I ha
  refine ⟨hS ▸ (logDerivativeIdeal f DY (𝔞.m - 1) 𝔞.I).support.isClosed.isOpen_compl,
    fun V hV => ⟨?_, fun H => ?_⟩⟩
  · rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext u
    simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Set.mem_preimage, SetLike.mem_coe, TopologicalSpace.Closeds.coe_bot, Set.mem_empty_iff_false,
      iff_false]
    intro hu
    have hu2 : V.ι u ∈ (V : Set Y) := by
      have e := Scheme.Opens.ι_apply V (show ↥V from u)
      rw [e]
      exact (show ↥V from u).2
    exact Set.disjoint_left.1 hV hu2 (hsub hu)
  · have htop : (𝒞.comap H.subschemeι).comap (H.subschemeι ⁻¹ᵁ V).ι = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff]
      ext u
      simp only [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
        Set.mem_preimage, SetLike.mem_coe, TopologicalSpace.Closeds.coe_bot,
        Set.mem_empty_iff_false, iff_false]
      intro hu
      have hu2 : H.subschemeι ((H.subschemeι ⁻¹ᵁ V).ι u) ∈ (V : Set Y) := by
        have e := Scheme.Opens.ι_apply (H.subschemeι ⁻¹ᵁ V)
          (show ↥(H.subschemeι ⁻¹ᵁ V) from u)
        rw [e]
        exact (show ↥(H.subschemeι ⁻¹ᵁ V) from u).2
      exact Set.disjoint_left.1 hV hu2 (hsub hu)
    refine ⟨htop, ?_⟩
    rw [htop]
    refine (setOf_le_logOrder_eq_support _ _ _ (Nat.factorial_pos _)).trans ?_
    rw [logDerivativeIdeal_top, Scheme.IdealSheafData.support_top]
    rfl

end MarkedIdeal

end MMP

end
