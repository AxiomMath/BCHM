module
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp

/-!
# The logarithmic order of a product of ideals

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) and `𝒳, 𝒴 ⊆ 𝒪_W` ideal sheaves.
At every point `w ∈ W` the relative logarithmic order is superadditive on products:
`logord_{𝒳𝒴/B}(w) ≥ logord_{𝒳/B}(w) + logord_{𝒴/B}(w)`.
By the Leibniz rule, a composite of `j` logarithmic derivations applied to a product `x y` is a
sum of products `P(x) Q(y)` of composites of orders `j₁ + j₂ = j`; if
`j < logord_{𝒳/B}(w) + logord_{𝒴/B}(w)`, then in each term either `j₁ < logord_{𝒳/B}(w)` or
`j₂ < logord_{𝒴/B}(w)`, so the term vanishes at `w`.

## Main results

* `le_logOrder_mul`: `logord_{𝒳/B}(w) + logord_{𝒴/B}(w) ≤ logord_{𝒳𝒴/B}(w)`.

## Implementation notes

* The order is `logOrder`, valued in `ℕ∞`, so the inequality also covers points of infinite order;
  the product `𝒳𝒴` is the product of ideal sheaves in `W.IdealSheafData`.
* Abramovich, Temkin and Włodarczyk take `𝒳, 𝒴` coherent; only quasi-coherence is used, and
  ideal sheaves in `W.IdealSheafData` are quasi-coherent by construction, so no finiteness is
  assumed.
* Log smoothness is needed. The derivative ideal `logDerivativeIdeal` is an infimum in
  `W.IdealSheafData`: the largest quasi-coherent ideal sheaf inside the intersection of the ideal
  sheaves containing the local generators `δ₁ ⋯ δⱼ(g)`. The Leibniz argument needs the
  generators for `𝒳` and `𝒴` to lie in ideal sheaves that are proper at `w`, i.e. it needs the
  derivative ideals to contain their own generators. This holds because the sheaf of logarithmic
  derivations of a log smooth scheme is coherent; for an arbitrary family of ideal sheaves an
  infimum can be proper at `w` while every member is the unit ideal near `w`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], §3.7
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace LogOrderProductAux

open DerivCompAux

variable {B W : Scheme.{u}}

private theorem foldr_add' {V : W.affineOpens}
    (l : List (Derivation ℤ Γ(W, V.1) Γ(W, V.1))) (x y : Γ(W, V.1)) :
    l.foldr (fun d h => d h) (x + y) = l.foldr (fun d h => d h) x + l.foldr (fun d h => d h) y := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [List.foldr_cons]; rw [ih, map_add]

/-- The ideal spanned by the products `p q`, `p ∈ 𝒟^{(≤ s)}(𝒳)(V)`, `q ∈ 𝒟^{(≤ n - s)}(𝒴)(V)`. -/
private def Tid (f : W ⟶ B) (DW : W.IdealSheafData) (X Y : W.IdealSheafData) (n : ℕ)
    (V : W.affineOpens) : Ideal Γ(W, V.1) :=
  Ideal.span {z | ∃ s ≤ n, ∃ p ∈ Aid f DW X s V, ∃ q ∈ Aid f DW Y (n - s) V, z = p * q}

private theorem Tid_le_succ (f : W ⟶ B) (DW : W.IdealSheafData) (X Y : W.IdealSheafData) (n : ℕ)
    (V : W.affineOpens) : Tid f DW X Y n V ≤ Tid f DW X Y (n + 1) V := by
  refine Ideal.span_le.2 ?_
  rintro z ⟨s, hs, p, hp, q, hq, rfl⟩
  refine Ideal.subset_span ⟨s, by omega, p, hp, q, ?_, rfl⟩
  exact Aid_mono (f := f) (DW := DW) Y (show n - s ≤ n + 1 - s by omega) V hq

private theorem Tid_apply_mem {f : W ⟶ B} {DW : W.IdealSheafData} {X Y : W.IdealSheafData} {n : ℕ}
    {V : W.affineOpens} {d : Derivation ℤ Γ(W, V.1) Γ(W, V.1)} (hd : d ∈ Mmod f DW V)
    {z : Γ(W, V.1)} (hz : z ∈ Tid f DW X Y n V) : d z ∈ Tid f DW X Y (n + 1) V := by
  unfold Tid at hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, hs, p, hp, q, hq, rfl⟩ := hz
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    refine Ideal.add_mem _ (Ideal.subset_span ⟨s, by omega, p, hp, d q, ?_, rfl⟩)
      (Ideal.subset_span ⟨s + 1, by omega, d p, Mmod_apply_mem_Aid hd hp, q, ?_, mul_comm _ _⟩)
    · have : n + 1 - s = n - s + 1 := by omega
      rw [this]
      exact Mmod_apply_mem_Aid hd hq
    · have : n + 1 - (s + 1) = n - s := by omega
      rw [this]
      exact hq
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul c x hxm hx =>
    rw [smul_eq_mul, Derivation.leibniz]
    refine Ideal.add_mem _ ?_ ?_
    · simp only [smul_eq_mul]
      exact Ideal.mul_mem_left _ _ hx
    · simp only [smul_eq_mul]
      exact Ideal.mul_mem_right _ _ (Tid_le_succ f DW X Y n V hxm)

private theorem foldr_mul_mem {f : W ⟶ B} {DW : W.IdealSheafData} {X Y : W.IdealSheafData}
    {V : W.affineOpens} {x y : Γ(W, V.1)} (hx : x ∈ X.ideal V) (hy : y ∈ Y.ideal V)
    (l : List (Derivation ℤ Γ(W, V.1) Γ(W, V.1))) (hl : ∀ d ∈ l, d ∈ Gset f DW V) :
    l.foldr (fun d h => d h) (x * y) ∈ Tid f DW X Y l.length V := by
  induction l with
  | nil =>
    exact Ideal.subset_span ⟨0, le_refl _, x, ideal_le_Aid (f := f) (DW := DW) X 0 V hx, y,
      ideal_le_Aid (f := f) (DW := DW) Y 0 V hy, rfl⟩
  | cons d l ih =>
    simp only [List.foldr_cons, List.length_cons]
    exact Tid_apply_mem (Submodule.subset_span (hl d (by simp)))
      (ih fun e he => hl e (by simp [he]))

private theorem Aid_mul_le (f : W ⟶ B) (DW : W.IdealSheafData) (X Y : W.IdealSheafData) (j : ℕ)
    (V : W.affineOpens) : Aid f DW (X * Y) j V ≤ Tid f DW X Y j V := by
  refine Ideal.span_le.2 ?_
  rintro z ⟨l, hl, hd, g, hg, rfl⟩
  have hg' : g ∈ X.ideal V * Y.ideal V := by
    rwa [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] at hg
  have key : ∀ g ∈ X.ideal V * Y.ideal V,
      l.foldr (fun d h => d h) g ∈ Tid f DW X Y l.length V := by
    intro g hg
    refine Submodule.mul_induction_on hg (fun x hx y hy => foldr_mul_mem hx hy l hd)
      (fun a b ha hb => ?_)
    rw [foldr_add']
    exact Ideal.add_mem _ ha hb
  exact (monotone_nat_of_le_succ (fun n => Tid_le_succ f DW X Y n V)) hl (key g hg')

private theorem map_Tid_le (f : W ⟶ B) (DW : W.IdealSheafData) (X Y : W.IdealSheafData) {w : W}
    (V : W.affineOpens) (hw : w ∈ V.1) (j : ℕ)
    (h : ∀ s ≤ j, Ideal.map (W.presheaf.germ V.1 w hw).hom (Aid f DW X s V) ≠ ⊤ ∨
      Ideal.map (W.presheaf.germ V.1 w hw).hom (Aid f DW Y (j - s) V) ≠ ⊤) :
    Ideal.map (W.presheaf.germ V.1 w hw).hom (Tid f DW X Y j V) ≤
      IsLocalRing.maximalIdeal (W.presheaf.stalk w) := by
  rw [Ideal.map_le_iff_le_comap]
  refine Ideal.span_le.2 ?_
  rintro z ⟨s, hs, p, hp, q, hq, rfl⟩
  simp only [SetLike.mem_coe, Ideal.mem_comap, map_mul]
  rcases h s hs with h1 | h2
  · exact Ideal.mul_mem_right _ _
      (IsLocalRing.le_maximalIdeal h1 (Ideal.mem_map_of_mem _ hp))
  · exact Ideal.mul_mem_left _ _
      (IsLocalRing.le_maximalIdeal h2 (Ideal.mem_map_of_mem _ hq))

private theorem stalk_mul_ne_top {k : Type u} [Field k] {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (X Y : W.IdealSheafData) (w : W) (j : ℕ)
    (h : ∀ s ≤ j, IdealSheafData.stalk (logDerivativeIdeal f DW s X) w ≠ ⊤ ∨
      IdealSheafData.stalk (logDerivativeIdeal f DW (j - s) Y) w ≠ ⊤) :
    IdealSheafData.stalk (logDerivativeIdeal f DW j (X * Y)) w ≠ ⊤ := by
  obtain ⟨U, hU, hcover⟩ := exists_global_good_cover f
  have hw : w ∈ ⨆ x, (U x).1 := by rw [hcover]; trivial
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.mem_iSup.1 hw
  have hA : ∀ (I : W.IdealSheafData) (a : ℕ),
      IdealSheafData.stalk (logDerivativeIdeal f DW a I) w =
        Ideal.map (W.presheaf.germ (U x).1 w hx).hom (Aid f DW I a (U x)) := by
    intro I a
    rw [logDerivativeIdeal_eq_Qsheaf hW I a, IdealSheafData.stalk_eq_map_germ _ w (U x) hx]
    show Ideal.map _ ((Qsheaf hW I a).ideal (U x)) = _
    rw [Qsheaf_ideal_of_good hW I a (U x) (hU x)]
  rw [hA]
  intro htop
  have h1 := (Ideal.map_mono (f := (W.presheaf.germ (U x).1 w hx).hom)
    (Aid_mul_le f DW X Y j (U x))).trans
      (map_Tid_le f DW X Y (U x) hx j (by simpa only [hA] using h))
  rw [htop] at h1
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 h1)

end LogOrderProductAux

/-- *Logarithmic order of a product*: on a log smooth `B`-scheme `(W, D_W, f)`, the relative
logarithmic order of a product of ideal sheaves `𝒳𝒴` at a point `w` is at least the sum of the
logarithmic orders of `𝒳` and `𝒴` at `w`. -/
@[mmp "lem_tzn1_mk_log_order_product"]
public theorem le_logOrder_mul {k : Type u} [Field k] {W B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (X Y : W.IdealSheafData) (w : W) :
    logOrder f DW X w + logOrder f DW Y w ≤ logOrder f DW (X * Y) w := by
  unfold logOrder
  refine le_iInf₂ fun a ha => ?_
  by_contra hlt
  push Not at hlt
  refine LogOrderProductAux.stalk_mul_ne_top hW X Y w a (fun s hs => ?_) ha
  by_contra hc
  push Not at hc
  have h1 : logOrder f DW X w ≤ (s : ℕ∞) := iInf₂_le s hc.1
  have h2 : logOrder f DW Y w ≤ ((a - s : ℕ) : ℕ∞) := iInf₂_le (a - s) hc.2
  have h3 := add_le_add h1 h2
  have h4 : (s : ℕ∞) + ((a - s : ℕ) : ℕ∞) = (a : ℕ∞) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  rw [h4] at h3
  exact absurd hlt (not_lt.2 h3)

end MMP

end
