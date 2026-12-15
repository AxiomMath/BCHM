module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.SncBase.BaseModification
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Chart
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.SmoothPullback
import all MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
import all MMP.AlgebraicGeometry.Toroidal.RelativeParameters

/-!
# Base change of a `B`-submanifold

Let `(W, D_W, f)` be a log smooth scheme over an SNC base `(B, D_B)`, `H ⊆ W` a `B`-submanifold of
codimension `n` (`IsSubmanifoldOverBase`), `β : (B'', D'') ⟶ (B, D_B)` a base modification
(`IsBaseModification`) and `(W'', D_W'', f'')` with `g : W'' ⟶ W` the base change of `(W, D_W, f)`
along `β` (`IsNormalizedBaseChange`). Then the closed subscheme `H_{W''} = V(𝓘_H 𝒪_{W''})` is a
`B''`-submanifold of `(W'', D_W'', f'')` of codimension `n`: relative parameters `t_1, …, t_n` at
`g(w'')` generating `𝓘_H` pull back to relative parameters `g^* t_1, …, g^* t_n` at `w''`
generating `𝓘_H 𝒪_{W''}`, for the toroidal chart of `W''` at `w''` induced by a chart of `W` at
`g(w'')`.

## Main results

* `IsSubmanifoldOverBase.comap_of_isNormalizedBaseChange`: the preimage of a `B`-submanifold of
  codimension `n` in the base change along a base modification is a `B''`-submanifold of
  codimension `n`.

## Implementation notes

* The closed subscheme `H_{W''} = V(𝓘_H 𝒪_{W''})` is the ideal sheaf `H.comap g`.
* Abramovich and Karu work over `ℂ`. The charts of the base change are constructed by extracting
  roots of units and splitting the group algebra of a finite abelian group into copies of the
  ground field, so the ground field is taken algebraically closed of characteristic zero.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

/-- Étale morphisms are locally quasi-finite. -/
private theorem etale_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h := HasRingHomProperty.appLE @Etale f ‹_› U V e
  show RingHom.QuasiFinite _
  letI := (CommRingCat.Hom.hom (Scheme.Hom.appLE f (↑U) (↑V) e)).toAlgebra
  have : Algebra.Etale _ _ := (RingHom.etale_algebraMap).1 h
  show Algebra.QuasiFinite _ _
  infer_instance

/-- A point of the source of an étale morphism has an open neighbourhood meeting its fibre only in
the point. -/
private theorem exists_open_fibre_eq {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] (x : X) :
    ∃ O : X.Opens, x ∈ O ∧ ∀ x' ∈ O, f.base x' = f.base x → x' = x := by
  haveI := etale_locallyQuasiFinite f
  have hd := f.isDiscrete_preimage_singleton (f.base x)
  haveI := hd.to_subtype
  have h1 : IsOpen ({⟨x, rfl⟩} : Set (f.base ⁻¹' {f.base x})) := isOpen_discrete _
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 h1
  refine ⟨⟨O, hO⟩, ?_, ?_⟩
  · have : (⟨x, rfl⟩ : f.base ⁻¹' {f.base x}) ∈ Subtype.val ⁻¹' O := by rw [hOe]; rfl
    exact this
  · intro x' hx' hfx
    have : (⟨x', hfx⟩ : f.base ⁻¹' {f.base x}) ∈ Subtype.val ⁻¹' O := hx'
    rw [hOe] at this
    exact congrArg Subtype.val this

/-- The restriction of a toroidal chart to an open subset of its source meeting the fibre over
`w`. -/
private noncomputable def restrictChart {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}
    (c : ToroidalChartOverBase sB DB f DW w) (O : c.U.Opens)
    (hO : ∃ x ∈ O, c.φ.base x = w) : ToroidalChartOverBase sB DB f DW w :=
  haveI := c.etale_φ
  haveI := c.etale_ψ
  { c with
    U := O.toScheme
    φ := O.ι ≫ c.φ
    etale_φ := inferInstance
    mem_range := by
      obtain ⟨x, hx, hxw⟩ := hO
      exact ⟨⟨x, hx⟩, hxw⟩
    range_subset := by
      rintro _ ⟨x, rfl⟩
      exact c.range_subset ⟨O.ι x, by simp⟩
    ψ := O.ι ≫ c.ψ
    etale_ψ := inferInstance
    pr_comp_ψ := by rw [Category.assoc, c.pr_comp_ψ, Category.assoc]
    comap_eq := by
      rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, c.comap_eq] }

/-- **Submanifolds stay submanifolds under base change.** Let `(W, D_W, f)` be log smooth over
`(B, D_B)`, `β : (B'', D'') ⟶ (B, D_B)` a base modification over an algebraically closed field of
characteristic `0`, and `(W'', D_W'', f'')` with `g : W'' ⟶ W` the base change of `(W, D_W, f)`
along `β`. If `H` is a `B`-submanifold of `W` of codimension `n`, then `V(𝓘_H 𝒪_{W''})` is a
`B''`-submanifold of `(W'', D_W'', f'')` of codimension `n`. -/
@[mmp "lem_tzn1_al_submanifold_base_change_codim"]
public theorem IsSubmanifoldOverBase.comap_of_isNormalizedBaseChange {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''}
    {DW'' : W''.IdealSheafData} {H : W.IdealSheafData} {n : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H n) (hW : IsLogSmoothOver sB DB f DW)
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') :
    IsSubmanifoldOverBase sB'' D'' f'' DW'' (H.comap g) n := by
  intro w hw
  have hgw : g.base w ∈ H.support := by
    rw [Scheme.IdealSheafData.support_comap] at hw
    exact hw
  obtain ⟨U, hgwU, s, hrel, hI⟩ := hH (g.base w) hgw
  obtain ⟨c0, x0, hx0, hn, hc⟩ := hrel
  haveI := c0.etale_φ
  obtain ⟨O, hxO, hO⟩ := exists_open_fibre_eq c0.φ x0
  have hmem : ∃ x ∈ O, c0.φ.base x = g.base w := ⟨x0, hxO, hx0⟩
  obtain ⟨c'', hV, hm, ϑ, ε, ι, γ, -, -, -, -, -, hγet, hγφ, -, hψ⟩ :=
    ToroidalChartOverBase.exists_chart_of_isNormalizedBaseChange hW hβ hbc w
      (restrictChart c0 O hmem)
  obtain ⟨z, hz⟩ := c''.mem_range
  let q : c''.U ⟶ c0.U := γ ≫ pullback.fst (restrictChart c0 O hmem).φ g ≫ O.ι
  have hq : q ≫ c0.φ = c''.φ ≫ g := by
    have h1 := pullback.condition (f := (restrictChart c0 O hmem).φ) (g := g)
    calc q ≫ c0.φ = γ ≫ pullback.fst _ _ ≫ (restrictChart c0 O hmem).φ := by
          simp only [q, Category.assoc]; rfl
      _ = c''.φ ≫ g := by rw [h1, ← Category.assoc, hγφ]
  have hqO : q.base z ∈ O := by
    have h : O.ι.base ((γ ≫ pullback.fst (restrictChart c0 O hmem).φ g).base z) ∈
        Set.range O.ι.base := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at h
    exact h
  have hqz : q.base z = x0 := by
    refine hO _ hqO ?_
    have := congrArg (fun φ => φ.base z) hq
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, hz, hx0]
  have hψ' : ∀ (j : Fin c0.m) (j'' : Fin c''.m), (j'' : ℕ) = j →
      c''.ψ.appTop (AffineSpace.coord _ ⟨j''⟩) =
        q.appTop (c0.ψ.appTop (AffineSpace.coord _ ⟨j⟩)) := by
    intro j j'' hj
    obtain rfl : j'' = Fin.cast hm.symm j := Fin.ext hj
    have := hψ j
    simp only [q, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at this ⊢
    exact this.symm
  subst hqz
  obtain ⟨U', hU'aff, hwU', hU'le⟩ := exists_isAffineOpen_mem_and_subset
    (X := W'') (x := w) (U := g ⁻¹ᵁ U.1) hgwU
  refine ⟨⟨U', hU'aff⟩, hwU', fun i => g.appLE U.1 U' hU'le (s i), ?_, ?_⟩
  · refine ⟨c'', z, hz, hn.trans hm.ge, fun i => ?_⟩
    have ha := hψ' (Fin.castLE hn i) (Fin.castLE (hn.trans hm.ge) i) rfl
    exact germ_and_evaluation_of_square g c0.φ c0.ψ q c''.φ c''.ψ hq _ _ ha U.1 U' hU'le (s i)
      z w hz hwU' hgwU hx0 (hc i)
  · rw [Stacks.IdealSheaf.ideal_comap_appLE H g U ⟨U', hU'aff⟩ hU'le, hI, Ideal.map_span,
      ← Set.range_comp]
    rfl

end MMP
