module
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp

/-!
# The logarithmic order of a sum of ideal sheaves

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), and let `𝒳, 𝒴 ⊆ 𝒪_W` be ideal
sheaves. At every point `w ∈ W` the relative logarithmic order of the sum is the minimum of the
orders: `logord_{(𝒳+𝒴)/B}(w) = min (logord_{𝒳/B}(w), logord_{𝒴/B}(w))`.

On an affine open `V ∋ w` over an affine open of `B`, `logord_{ℐ/B}(w) ≤ a` holds exactly when
some composite `δ₁ ⋯ δⱼ(g)` with `j ≤ a`, `δᵢ` logarithmic derivations over `V` and `g ∈ ℐ(V)`
is nonzero in the residue field `κ(w)`. Sections of `𝒳 + 𝒴` over `V` are sums `x + y`, and a
composite of derivations is additive, so such a witness exists for `𝒳 + 𝒴` exactly when one
exists for `𝒳` or for `𝒴`.

## Main results

* `IsLogSmoothOver.logOrder_add`:
  `logOrder f D_W (𝒳 + 𝒴) w = min (logOrder f D_W 𝒳 w) (logOrder f D_W 𝒴 w)`.

## Implementation notes

* The sum `𝒳 + 𝒴` is the addition of the semiring `W.IdealSheafData`
  (`AlgebraicGeometry.Scheme.IdealSheafData.instIdemCommSemiring`), which is the supremum
  `𝒳 ⊔ 𝒴` (`add_eq_sup`).
* Abramovich–Temkin–Włodarczyk take `𝒳, 𝒴` coherent; only quasi-coherence is used, and ideal
  sheaves in `W.IdealSheafData` are quasi-coherent by construction, so no finiteness is assumed.
* Log smoothness is needed. The derivative ideal `logDerivativeIdeal` is an infimum in
  `W.IdealSheafData`, the largest quasi-coherent ideal sheaf inside the pointwise intersection of
  the ideal sheaves containing the local generators `δ₁ ⋯ δⱼ(g)`. It contains those generators
  because the sheaf of logarithmic derivations is quasi-coherent, which follows from the toroidal
  charts of a log smooth scheme. For an arbitrary family of ideal sheaves the infimum can be
  strictly smaller: on `𝔸¹` the families `{J | J(D(t)) = ⊤}` and `{J | J(D(t - 1)) = ⊤}` both have
  infimum `0`, while their intersection is `{⊤}`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

namespace LogOrderSumAux

open DerivCompAux

variable {B W : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData}

private theorem foldr_add' {V : W.affineOpens}
    (l : List (Derivation ℤ Γ(W, V.1) Γ(W, V.1))) (x y : Γ(W, V.1)) :
    l.foldr (fun d h => d h) (x + y) = l.foldr (fun d h => d h) x + l.foldr (fun d h => d h) y := by
  induction l with
  | nil => rfl
  | cons d l ih => simp only [List.foldr_cons, ih, map_add]

private theorem Aid_add (X Y : W.IdealSheafData) (a : ℕ) (V : W.affineOpens) :
    Aid f DW (X + Y) a V = Aid f DW X a V ⊔ Aid f DW Y a V := by
  have hV : (X + Y).ideal V = X.ideal V ⊔ Y.ideal V := by
    rw [Scheme.IdealSheafData.add_eq_sup, Scheme.IdealSheafData.ideal_sup]
    rfl
  apply le_antisymm
  · unfold Aid
    refine Ideal.span_le.2 ?_
    rintro x ⟨l, hl, hd, g, hg, rfl⟩
    rw [hV] at hg
    obtain ⟨gx, hgx, gy, hgy, rfl⟩ := Submodule.mem_sup.1 hg
    rw [foldr_add']
    exact Ideal.add_mem _
      (Submodule.mem_sup_left (Ideal.subset_span ⟨l, hl, hd, gx, hgx, rfl⟩))
      (Submodule.mem_sup_right (Ideal.subset_span ⟨l, hl, hd, gy, hgy, rfl⟩))
  · refine sup_le ?_ ?_
    · unfold Aid
      refine Ideal.span_mono ?_
      rintro x ⟨l, hl, hd, g, hg, rfl⟩
      exact ⟨l, hl, hd, g, by rw [hV]; exact Submodule.mem_sup_left hg, rfl⟩
    · unfold Aid
      refine Ideal.span_mono ?_
      rintro x ⟨l, hl, hd, g, hg, rfl⟩
      exact ⟨l, hl, hd, g, by rw [hV]; exact Submodule.mem_sup_right hg, rfl⟩

/-- The derivative ideal of a sum is the sum of the derivative ideals. -/
private theorem logDerivativeIdeal_add {k : Type u} [Field k] {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} (hW : IsLogSmoothOver sB DB f DW) (X Y : W.IdealSheafData) (a : ℕ) :
    logDerivativeIdeal f DW a (X + Y) =
      logDerivativeIdeal f DW a X ⊔ logDerivativeIdeal f DW a Y := by
  rw [logDerivativeIdeal_eq_Qsheaf hW X a, logDerivativeIdeal_eq_Qsheaf hW Y a,
    logDerivativeIdeal_eq_Qsheaf hW (X + Y) a]
  obtain ⟨U, hU, hcover⟩ := exists_global_good_cover f
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U hcover fun w => ?_
  rw [Scheme.IdealSheafData.ideal_sup]
  show _ = (Qsheaf hW X a).ideal (U w) ⊔ (Qsheaf hW Y a).ideal (U w)
  rw [Qsheaf_ideal_of_good hW _ a (U w) (hU w),
    Qsheaf_ideal_of_good hW X a (U w) (hU w), Qsheaf_ideal_of_good hW Y a (U w) (hU w),
    Aid_add]

private theorem sup_eq_top_iff_of_isLocalRing {R : Type*} [CommRing R] [IsLocalRing R]
    (P Q : Ideal R) : P ⊔ Q = ⊤ ↔ P = ⊤ ∨ Q = ⊤ := by
  constructor
  · intro h
    by_contra hc
    have h1 := IsLocalRing.le_maximalIdeal (not_or.1 hc).1
    have h2 := IsLocalRing.le_maximalIdeal (not_or.1 hc).2
    have := sup_le h1 h2
    rw [h] at this
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.1 this)
  · rintro (h | h) <;> simp [h]

private theorem stalk_sup_eq_top_iff {X : Scheme.{u}} (I J : X.IdealSheafData) (x : X) :
    IdealSheafData.stalk (I ⊔ J) x = ⊤ ↔
      IdealSheafData.stalk I x = ⊤ ∨ IdealSheafData.stalk J x = ⊤ := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
  let V : X.affineOpens := ⟨U, hU⟩
  have hsup : (I ⊔ J).ideal V = I.ideal V ⊔ J.ideal V := by
    rw [Scheme.IdealSheafData.ideal_sup]
    rfl
  rw [IdealSheafData.stalk_eq_map_germ (I ⊔ J) x V hxU,
    IdealSheafData.stalk_eq_map_germ I x V hxU,
    IdealSheafData.stalk_eq_map_germ J x V hxU, hsup, Ideal.map_sup]
  exact sup_eq_top_iff_of_isLocalRing _ _

end LogOrderSumAux

/-- *The log order of a sum*: on a log smooth `B`-scheme `(W, D_W, f)`, the relative logarithmic
order of the sum `𝒳 + 𝒴` of two ideal sheaves at a point `w` is the minimum of their relative
logarithmic orders at `w`. -/
@[mmp "lem_tzn1_mk_log_order_sum"]
public theorem IsLogSmoothOver.logOrder_add {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (X Y : W.IdealSheafData) (w : W) :
    logOrder f DW (X + Y) w = min (logOrder f DW X w) (logOrder f DW Y w) := by
  have hP : ∀ a : ℕ, IdealSheafData.stalk (logDerivativeIdeal f DW a (X + Y)) w = ⊤ ↔
      IdealSheafData.stalk (logDerivativeIdeal f DW a X) w = ⊤ ∨
        IdealSheafData.stalk (logDerivativeIdeal f DW a Y) w = ⊤ := fun a => by
    rw [LogOrderSumAux.logDerivativeIdeal_add hW X Y a, LogOrderSumAux.stalk_sup_eq_top_iff]
  unfold logOrder
  simp only [hP, iInf_or, iInf_inf_eq]

end MMP

end
