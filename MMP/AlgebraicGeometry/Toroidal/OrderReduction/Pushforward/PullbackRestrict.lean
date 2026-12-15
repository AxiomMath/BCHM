module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforward
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealBaseChange
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SectionsPullbackEqual

/-!
# Pulling back a pushforward of a centre and restricting it to `H_Y`

Let `(W, D_W, f)` be a scheme over `(B, D_B)`, `H ⊆ W` a closed subscheme with ideal sheaf `𝓘_H`,
and `(K, d)` a pushforward to `W` of a pair `(K_H, d)` on `H` (`IsCentrePushforward`). Let
`h : Y ⟶ W` be a morphism of schemes, `H_Y = V(𝓘_H 𝒪_Y)` and `h_H : H_Y ⟶ H` the restriction of
`h`. Then the pulled-back pair `(K 𝒪_Y, d)` behaves like a pushforward of `(K_H 𝒪_{H_Y}, d)`:

* `𝓘_{H_Y} ⊆ J_1(K 𝒪_Y, d)`;
* `J_e((K 𝒪_Y) 𝒪_{H_Y}, d) = J_e(K_H 𝒪_{H_Y}, d)` for all `e ∈ ℤ`, where `K_H 𝒪_{H_Y}` is the
  extension along `h_H`;
* `K 𝒪_Y = 𝒪_Y` if and only if `K_H 𝒪_{H_Y} = 𝒪_{H_Y}`.

The first claim pulls back `𝓘_H ⊆ J_1(K, d)`. For the second, `(K 𝒪_Y) 𝒪_{H_Y} = (K 𝒪_H) 𝒪_{H_Y}`
since `h ∘ ι_{H_Y} = ι_H ∘ h_H`, and equal ideals of sections stay equal under pullback along
`h_H`. For the third, `V(K) = V(J_1(K, d)) ⊆ H`, so `V(K 𝒪_Y) ⊆ H_Y` and `K 𝒪_Y` is the unit
ideal exactly when its restriction to `H_Y` is.

## Main results

* `IsCentrePushforward.restrict_comap`: the three claims above.

## Implementation notes

* `K 𝒪_Y` is `AlgebraicGeometry.Scheme.IdealSheafData.comap`, the closed subscheme `H_Y` is the
  ideal sheaf `H.comap h`, and the restriction `h_H` is
  `AlgebraicGeometry.Scheme.IdealSheafData.subschemeMap` applied to
  `AlgebraicGeometry.Scheme.IdealSheafData.le_map_comap`.
* In [Włodarczyk] the result is stated for a `B`-submanifold `H` of codimension `1` of a log
  smooth `B`-scheme `W`, a centre `(K_H, d)` on `H` and a morphism `h` of noetherian `ℂ`-schemes.
  None of this is used: the argument only involves the two defining properties of a pushforward and
  `d ≥ 1`, and integral closure of ideals behaves well over any commutative ring. The statement is
  made for an arbitrary closed subscheme `H`, ground field `k` and morphism of schemes `h`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [Włodarczyk] J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace MMP

private lemma weightedSectionIdeal_one_le_radical_aux {X : Scheme.{u}} (L : X.IdealSheafData)
    {d : ℕ} (hd : 0 < d) : weightedSectionIdeal L d 1 ≤ L.radical := by
  unfold weightedSectionIdeal
  intro U
  refine (Scheme.IdealSheafData.ideal_ofIdeals_le _ U).trans ?_
  rw [Ideal.span_le]
  rintro g ⟨p, hp, hev, hco⟩
  show g ∈ (L.ideal U).radical
  simp only [Int.toNat_one, pow_one, Scheme.IdealSheafData.ideal_pow] at hco
  have hmem : (g ^ d) ^ p.natDegree ∈ L.ideal U := by
    have h2 := hev
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at h2
    have hl : p.coeff p.natDegree = 1 := hp
    rw [hl, one_mul] at h2
    have : (g ^ d) ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * (g ^ d) ^ i := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
    rw [this]
    refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun i hi => ?_)
    refine Ideal.mul_mem_right _ _ ?_
    have hi' := Finset.mem_range.1 hi
    exact Ideal.pow_le_self (by omega) (hco i)
  exact ⟨d * p.natDegree, by rw [pow_mul]; exact hmem⟩

/-- Let `(K, d)` be a pushforward to `W` of `(K_H, d)` on the closed subscheme cut out by `H`, and
let `h : Y ⟶ W` be a morphism, with `H_Y = V(𝓘_H 𝒪_Y)` and restriction `h_H : H_Y ⟶ H`. Then
`𝓘_{H_Y} ⊆ J_1(K 𝒪_Y, d)`, `J_e((K 𝒪_Y) 𝒪_{H_Y}, d) = J_e(K_H 𝒪_{H_Y}, d)` for all `e ∈ ℤ`, and
`K 𝒪_Y = 𝒪_Y` if and only if `K_H 𝒪_{H_Y} = 𝒪_{H_Y}`. -/
@[mmp "lem_tzn1_al_pushforward_pullback_restrict"]
public theorem IsCentrePushforward.restrict_comap {k : Type u} [Field k] {B W Y : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW H : W.IdealSheafData}
    {KH : H.subscheme.IdealSheafData} {K : W.IdealSheafData} {d : ℕ}
    (hK : IsCentrePushforward sB DB f DW H KH K d) (h : Y ⟶ W) :
    H.comap h ≤ weightedSectionIdeal (K.comap h) d 1 ∧
      (∀ e : ℤ, weightedSectionIdeal ((K.comap h).comap (H.comap h).subschemeι) d e =
        weightedSectionIdeal (KH.comap ((H.comap h).subschemeMap H h (H.le_map_comap h))) d e) ∧
      (K.comap h = ⊤ ↔ KH.comap ((H.comap h).subschemeMap H h (H.le_map_comap h)) = ⊤) := by
  have hd : 0 < d := hK.isToroidalCentre.pos
  have h1 : H.comap h ≤ weightedSectionIdeal (K.comap h) d 1 :=
    (Scheme.IdealSheafData.comap_mono h hK.le_weightedSectionIdeal_one).trans
      (comap_weightedSectionIdeal_le h K hd 1)
  have hcomm : CategoryTheory.CategoryStruct.comp
      ((H.comap h).subschemeMap H h (H.le_map_comap h)) H.subschemeι =
      CategoryTheory.CategoryStruct.comp (H.comap h).subschemeι h :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have hA : (K.comap h).comap (H.comap h).subschemeι =
      (K.comap H.subschemeι).comap ((H.comap h).subschemeMap H h (H.le_map_comap h)) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomm]
  obtain ⟨h2, h3⟩ := weightedSectionIdeal_comap_eq_of_weightedSectionIdeal_eq
    ((H.comap h).subschemeMap H h (H.le_map_comap h)) hd hd hK.weightedSectionIdeal_comap
  refine ⟨h1, fun e => ?_, ?_⟩
  · rw [hA]; exact h2 e
  · rw [← h3, ← hA]
    refine ⟨fun hT => by rw [hT, Scheme.IdealSheafData.comap_top], fun hT => ?_⟩
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    have hsub : (K.comap h).support ≤ (H.comap h).support := by
      calc (K.comap h).support = (K.comap h).radical.support :=
            (Scheme.IdealSheafData.support_radical _).symm
        _ ≤ (weightedSectionIdeal (K.comap h) d 1).support :=
            Scheme.IdealSheafData.support_antitone (weightedSectionIdeal_one_le_radical_aux _ hd)
        _ ≤ (H.comap h).support := Scheme.IdealSheafData.support_antitone h1
    have hE : ((K.comap h).comap (H.comap h).subschemeι).support = ⊥ :=
      (Scheme.IdealSheafData.support_eq_bot_iff _).2 hT
    rw [Scheme.IdealSheafData.support_comap] at hE
    refine eq_bot_iff.2 fun x hx => ?_
    have hx' : x ∈ Set.range (H.comap h).subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι]; exact hsub hx
    obtain ⟨y, rfl⟩ := hx'
    have : y ∈ (⊥ : TopologicalSpace.Closeds (H.comap h).subscheme) := by
      rw [← hE]; exact hx
    exact absurd (TopologicalSpace.Closeds.coe_bot (α := (H.comap h).subscheme) ▸ this)
      (Set.notMem_empty y)

end MMP

end
