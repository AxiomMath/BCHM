module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.DerivativeIdealAffineSections

/-!
# A pointwise criterion for the logarithmic order

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), `ℐ ⊆ 𝒪_W` an ideal sheaf,
`a ≥ 0` and `w ∈ W`. Let `V ⊆ W` be an affine open containing `w` and lying over an affine open
`Spec R ⊆ B`. Then `logord_{ℐ/B}(w) ≤ a` holds if and only if some composite
`δ₁ ⋯ δⱼ(g)`, with `j ≤ a`, `δᵢ` logarithmic derivations of `𝒪_V` relative to `B` and
`g ∈ ℐ(V)`, has nonzero image in the residue field `κ(w)`.

## Main results

* `IsLogSmoothOver.logOrder_le_iff_exists_evaluation_ne_zero`: the pointwise criterion.

## Implementation notes

* A section of `𝒟_{W/B}` over `V` is a derivation `δ` of the structure presheaf of the open
  subscheme `V`, relative to `V ↪ W ⟶ B`, with `IsLogDerivation (D_W.comap V.ι) δ`. It acts on
  `Γ(W, V)` through the identification `Γ(V, ⊤) ≅ Γ(W, V)` (`Scheme.Opens.topIso`), so the
  composite `δ₁ ⋯ δⱼ(g)` is `topIso.hom (δ₁.d (⋯ (δⱼ.d (topIso.inv g))))`, written as a fold over
  the list `[δ₁, …, δⱼ]`; the empty list gives `g` itself.
* The image of a section `s ∈ Γ(W, V)` in `κ(w)` is `W.evaluation V w hw s`.
* Ideal sheaves in `W.IdealSheafData` are quasi-coherent by construction, so no separate
  quasi-coherence hypothesis on `ℐ` is needed.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace LogOrderPointwiseAux

private theorem stalk_eq_top_iff_exists {X : Scheme.{u}} (J : X.IdealSheafData) (V : X.affineOpens)
    {w : X} (hw : w ∈ V.1) :
    IdealSheafData.stalk J w = ⊤ ↔ ∃ s ∈ J.ideal V, X.evaluation V.1 w hw s ≠ 0 := by
  rw [IdealSheafData.stalk_eq_map_germ J w V hw]
  have hev : ∀ s, X.evaluation V.1 w hw s =
      IsLocalRing.residue (X.presheaf.stalk w) (X.presheaf.germ V.1 w hw s) := fun s => rfl
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have hle : Ideal.map (X.presheaf.germ V.1 w hw).hom (J.ideal V) ≤
        IsLocalRing.maximalIdeal (X.presheaf.stalk w) := by
      rw [Ideal.map_le_iff_le_comap]
      intro s hs
      rw [Ideal.mem_comap, ← IsLocalRing.residue_eq_zero_iff]
      have := hcon s hs
      rw [hev] at this
      exact this
    rw [h] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 hle)
  · rintro ⟨s, hs, hne⟩
    rw [hev] at hne
    have hu : IsUnit (X.presheaf.germ V.1 w hw s) := by
      by_contra hnu
      exact hne ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu))
    exact (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hs) hu)

private theorem exists_mem_span_ne_zero_iff {X : Scheme.{u}} {V : X.Opens} {w : X} (hw : w ∈ V)
    (S : Set Γ(X, V)) :
    (∃ s ∈ Ideal.span S, X.evaluation V w hw s ≠ 0) ↔ ∃ s ∈ S, X.evaluation V w hw s ≠ 0 := by
  constructor
  · rintro ⟨s, hs, hne⟩
    by_contra hcon
    push Not at hcon
    have : Ideal.span S ≤ RingHom.ker (X.evaluation V w hw).hom := by
      rw [Ideal.span_le]
      intro t ht
      exact hcon t ht
    exact hne (RingHom.mem_ker.1 (this hs))
  · rintro ⟨s, hs, hne⟩
    exact ⟨s, Ideal.subset_span hs, hne⟩

end LogOrderPointwiseAux

/-- *Pointwise criterion for the log order*: on a log smooth `B`-scheme `(W, D_W, f)`, for an
affine open `V ∋ w` lying over an affine open `R` of `B`, `logord_{ℐ/B}(w) ≤ a` if and only if
some composite `δ₁ ⋯ δⱼ(g)` with `j ≤ a`, the `δᵢ` logarithmic derivations over `V` and
`g ∈ ℐ(V)`, has nonzero image in the residue field `κ(w)`. -/
@[mmp "lem_tzn1_mk_log_order_sum_pointwise"]
public theorem IsLogSmoothOver.logOrder_le_iff_exists_evaluation_ne_zero {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) (I : W.IdealSheafData) (a : ℕ)
    (R : B.affineOpens) (V : W.affineOpens) (hV : V.1 ≤ f ⁻¹ᵁ R.1) {w : W} (hw : w ∈ V.1) :
    logOrder f DW I w ≤ a ↔
      ∃ l : List ((PresheafOfModulesOfCommRing.unit V.1.toScheme.presheaf).Derivation
          (V.1.ι ≫ f).c),
        l.length ≤ a ∧ (∀ δ ∈ l, IsLogDerivation (DW.comap V.1.ι) δ) ∧
          ∃ g ∈ I.ideal V, W.evaluation V.1 w hw
            (V.1.topIso.hom (l.foldr (fun δ h ↦ δ.d (X := op ⊤) h) (V.1.topIso.inv g))) ≠ 0 := by
  have key : ∀ b : ℕ, IdealSheafData.stalk (logDerivativeIdeal f DW b I) w = ⊤ ↔
      ∃ l : List ((PresheafOfModulesOfCommRing.unit V.1.toScheme.presheaf).Derivation
          (V.1.ι ≫ f).c),
        l.length ≤ b ∧ (∀ δ ∈ l, IsLogDerivation (DW.comap V.1.ι) δ) ∧
          ∃ g ∈ I.ideal V, W.evaluation V.1 w hw
            (V.1.topIso.hom (l.foldr (fun δ h ↦ δ.d (X := op ⊤) h) (V.1.topIso.inv g))) ≠ 0 := by
    intro b
    rw [LogOrderPointwiseAux.stalk_eq_top_iff_exists _ V hw,
      IsLogSmoothOver.ideal_logDerivativeIdeal_eq_span_of_le_preimage hW I b R V hV,
      LogOrderPointwiseAux.exists_mem_span_ne_zero_iff hw]
    constructor
    · rintro ⟨s, ⟨l, hl, hlog, g, hg, rfl⟩, hne⟩
      exact ⟨l, hl, hlog, g, hg, hne⟩
    · rintro ⟨l, hl, hlog, g, hg, hne⟩
      exact ⟨_, ⟨l, hl, hlog, g, hg, rfl⟩, hne⟩
  constructor
  · intro h
    by_contra hcon
    have hlt : ∀ b : ℕ, IdealSheafData.stalk (logDerivativeIdeal f DW b I) w = ⊤ →
        a < b := by
      intro b hb
      by_contra hba
      push Not at hba
      obtain ⟨l, hl, hrest⟩ := (key b).1 hb
      exact hcon ⟨l, hl.trans hba, hrest⟩
    have : ((a + 1 : ℕ) : ℕ∞) ≤ logOrder f DW I w :=
      le_iInf₂ fun b hb => by exact_mod_cast hlt b hb
    have h2 := this.trans h
    exact absurd (by exact_mod_cast h2 : a + 1 ≤ a) (by omega)
  · rintro ⟨l, hl, hrest⟩
    have hb := (key l.length).2 ⟨l, le_rfl, hrest⟩
    have h1 : logOrder f DW I w ≤ (l.length : ℕ∞) := iInf₂_le l.length hb
    exact h1.trans (by exact_mod_cast hl)

end MMP

end
