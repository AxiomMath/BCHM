module
public import Mathlib
public import MMP.Attr

/-!
# The boundary of a cobordant blow-up under base change

Let `σ : W' ⟶ W`, `g : W'' ⟶ W`, `g' : Y'' ⟶ W'`, `σ'' : Y'' ⟶ W''`, `f'' : W'' ⟶ B''` and
`f_Y : Y'' ⟶ B''` be morphisms of schemes with `g ∘ σ'' = σ ∘ g'` and `f'' ∘ σ'' = f_Y`. Let
`s ∈ 𝒪(W')`, let `D_W ⊆ W` be a closed subscheme and `D'' ⊆ B''` a closed subset, and put
`D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red` and `D_{W''} = (g⁻¹(D_W) ∪ f''⁻¹(D''))_red`. Then the two
natural boundaries on `Y''` agree:
`(g'⁻¹(D_{W'}) ∪ f_Y⁻¹(D''))_red = (σ''⁻¹(D_{W''}) ∪ V(g'^* s))_red`.
Both sides are reduced, with support
`g'⁻¹(σ⁻¹(D_W)) ∪ g'⁻¹(V(s)) ∪ f_Y⁻¹(D'')`.

This is the equality of boundaries in the comparison of the base change of a cobordant blow-up
with the cobordant blow-up of the base change.

## Main results

* `vanishingIdeal_preimage_sup_eq_radical_comap_inf`: the equality of the two boundaries.

## Implementation notes

* A reduced closed subscheme is written either as the vanishing ideal
  `AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal` of a closed set or as the radical of an
  ideal sheaf; `(I ∪ J)_red` for closed subschemes `I`, `J` is `(I ⊓ J).radical`, preimages of
  closed subschemes are `AlgebraicGeometry.Scheme.IdealSheafData.comap`, and `V(s)` is the ideal
  sheaf `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop` of `Ideal.span {s}`. The boundary
  `D_{W''}` and the left-hand side are vanishing ideals of closed sets; `D_{W'}` and the right-hand
  side are radicals.
* The closed subscheme `D''` of `B''` enters only through its support, so it is a closed set
  `Z'' : TopologicalSpace.Closeds B''`, and `D_W` need not be reduced.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

private lemma mem_zeroLocus_span_singleton {X : Scheme.{u}} (s : Γ(X, ⊤)) (x : X) :
    x ∈ X.zeroLocus (Ideal.span {s} : Set Γ(X, ⊤)) ↔ x ∉ X.basicOpen s := by
  rw [Scheme.mem_zeroLocus_iff]
  constructor
  · intro h; exact h s (Ideal.subset_span rfl)
  · intro h f hf
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
    rw [mul_comm, Scheme.basicOpen_mul]
    exact fun hx => h hx.1

private lemma support_inf_eq_sup {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I ⊓ J).support = I.support ⊔ J.support := by
  have h1 := Scheme.IdealSheafData.radical_inf (I := I) (J := J)
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := I),
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := J),
    ← Scheme.IdealSheafData.vanishingIdeal_sup] at h1
  have := congrArg (fun K => (K.support : Set X)) h1
  simp only [Scheme.IdealSheafData.coe_support_vanishingIdeal] at this
  exact TopologicalSpace.Closeds.ext (by simpa using this)

private lemma radical_inf_eq_vanishingIdeal_sup {X : Scheme.{u}} (I J : X.IdealSheafData) :
    (I ⊓ J).radical = Scheme.IdealSheafData.vanishingIdeal (I.support ⊔ J.support) := by
  rw [Scheme.IdealSheafData.radical_inf, Scheme.IdealSheafData.vanishingIdeal_sup,
    Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.vanishingIdeal_support]

private lemma coe_support_ofIdealTop_span {X : Scheme.{u}} (s : Γ(X, ⊤)) :
    ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).support : Set X) =
      {x | x ∉ X.basicOpen s} := by
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop]
  ext x
  exact mem_zeroLocus_span_singleton s x

/-- **Boundary of a cobordant blow-up under base change.** Given `g ∘ σ'' = σ ∘ g'` and
`f'' ∘ σ'' = f_Y`, with `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red` and
`D_{W''} = (g⁻¹(D_W) ∪ f''⁻¹(Z''))_red`, the reduced closed subschemes
`(g'⁻¹(D_{W'}) ∪ f_Y⁻¹(Z''))_red` and `(σ''⁻¹(D_{W''}) ∪ V(g'^* s))_red` of `Y''` coincide. -/
@[mmp "lem_tzn1_cb_blowup_base_change_boundary"]
public theorem vanishingIdeal_preimage_sup_eq_radical_comap_inf
    {W W' W'' Y'' B'' : Scheme.{u}} {σ : W' ⟶ W} {g : W'' ⟶ W} {g' : Y'' ⟶ W'}
    {σ'' : Y'' ⟶ W''} {f'' : W'' ⟶ B''} {fY : Y'' ⟶ B''}
    (hσ'' : σ'' ≫ g = g' ≫ σ) (hf : σ'' ≫ f'' = fY) (s : Γ(W', ⊤))
    (DW : W.IdealSheafData) (Z'' : TopologicalSpace.Closeds B'')
    {DW' : W'.IdealSheafData} {DW'' : W''.IdealSheafData}
    (hDW' : DW' = (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical)
    (hDW'' : DW'' = Scheme.IdealSheafData.vanishingIdeal
      (DW.support.preimage g.continuous ⊔ Z''.preimage f''.continuous)) :
    Scheme.IdealSheafData.vanishingIdeal
        (DW'.support.preimage g'.continuous ⊔ Z''.preimage fY.continuous) =
      (DW''.comap σ'' ⊓
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s})).radical := by
  rw [radical_inf_eq_vanishingIdeal_sup (DW''.comap σ'')]
  subst hDW' hDW''
  congr 1
  apply TopologicalSpace.Closeds.ext
  ext x
  have hx : ∀ y : Y'', g (σ'' y) = σ (g' y) := fun y => by
    have := congrArg (fun h => h y) (congrArg (fun h => (h : Y'' ⟶ W).base) hσ'')
    simpa using this
  have hy : ∀ y : Y'', f'' (σ'' y) = fY y := fun y => by
    have := congrArg (fun h => h y) (congrArg (fun h => (h : Y'' ⟶ B'').base) hf)
    simpa using this
  simp only [Scheme.IdealSheafData.radical_inf, Scheme.IdealSheafData.support_radical,
    support_inf_eq_sup, Scheme.IdealSheafData.support_comap,
    TopologicalSpace.Closeds.coe_sup, TopologicalSpace.Closeds.coe_preimage, Set.mem_union,
    Set.mem_preimage, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    coe_support_ofIdealTop_span, Set.mem_setOf_eq]
  have hb : x ∈ Y''.basicOpen (g'.appTop s) ↔ g' x ∈ W'.basicOpen s := by
    rw [← Scheme.Hom.preimage_basicOpen_top]
    exact Iff.rfl
  rw [hb, hx, hy]
  tauto

end MMP
