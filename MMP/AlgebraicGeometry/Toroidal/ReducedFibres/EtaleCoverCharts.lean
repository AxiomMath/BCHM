module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Normalization.NormalConnectedComponents
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdealAux

/-!
# Pulling the charts of a cover back along an étale map

Let `(q' : V' → B', b''', z', i')` be an snc chart of `(B', D')` at `b'` with `n` coordinates, and
let `β : B' → B`, `q : V → B`, `z = (z_1, …, z_n)` coordinates on `V` and `r : V' → V` satisfy
`q ∘ r = β ∘ q'` and `z ∘ r = [m] ∘ z'`, where `[m] : 𝔸^n → 𝔸^n` is `(t_l)_l ↦ (t_l ^ {m_l})_l`.
Given an étale morphism `e : V₂ → V` and a point `b₂ ∈ V₂` with `e(b₂) = r(b''')`, there are an snc
chart `(q'₂ : V'₂ → B', v', z'₂, i')` of `(B', D')` at `b'`, with the same labelling, and a
morphism `r₂ : V'₂ → V₂` with `q ∘ e ∘ r₂ = β ∘ q'₂`, `r₂(v') = b₂` and `z ∘ e ∘ r₂ = [m] ∘ z'₂`.
The chart is an affine open neighbourhood of a point over `b'''` and `b₂` in `V' ×_V V₂`, inside
the irreducible component through it.

## Main results

* `IsSNCChart.exists_isSNCChart_lift_etale`: an snc chart of a cover pulls back along an étale
  morphism to an snc chart with the same labelling.

## Implementation notes

* The equations `z ∘ r = [m] ∘ z'` and `z ∘ e ∘ r₂ = [m] ∘ z'₂` are stated on coordinates:
  `r^*` (resp. `(e ∘ r₂)^*`) sends the `j`-th coordinate `z_j` of `V` to `z'_j ^ {m_j}` (resp.
  `z'_{2,j} ^ {m_j}`).
* Abramovich and Karu work over `ℂ` with `B` and `V` varieties, `(B', D')` an snc pair, `b'` and
  `b₂` closed points, `V₂` an affine variety and the `m_l` positive. None of this is needed: the
  chart is obtained by base change along the étale morphism `e`, and `V'` is already a smooth
  affine variety over `k` because `q'` is étale and `z'` is smooth. The statement is therefore made
  over any field `k`, for arbitrary schemes `B`, `V`, `V₂`, arbitrary morphisms `β`, `q`, `r`, an
  arbitrary point `b₂` and arbitrary exponents `m`; only `e` is required to be étale.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], proof of
  Proposition 5.1
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

open Scheme in
/-- Pulling back an snc chart along an étale morphism from an affine variety. -/
private lemma isSNCChart_comp_etale {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b' : V}
    {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (h : IsSNCChart sB D b q b' z i) {V₂ : Scheme.{u}} (ε : V₂ ⟶ V) [Etale ε] [IsAffine V₂]
    (hvar : AlgebraicGeometry.IsVariety k ((ε ≫ q) ≫ sB)) (b₂ : V₂) (hb₂ : ε.base b₂ = b') :
    IsSNCChart sB D b (ε ≫ q) b₂ (fun j => ε.appTop (z j)) i := by
  haveI := h.isAffine
  haveI := h.etale
  have hcomp : AffineSpace.homOfVector ((ε ≫ q) ≫ sB)
      (fun j : ULift.{u} (Fin n) => ε.appTop (z j.down)) =
      ε ≫ AffineSpace.homOfVector (q ≫ sB) (fun j : ULift.{u} (Fin n) => z j.down) := by
    rw [AffineSpace.comp_homOfVector, Category.assoc]
    rfl
  have hzl : ∀ s : Set Γ(V, ⊤), ε.base ⁻¹' (V.zeroLocus s : Set V) =
      V₂.zeroLocus (ε.appTop '' s) := fun s => Scheme.preimage_zeroLocus ε s
  refine ⟨inferInstance, hvar, inferInstance, ?_, ?_, ?_, h.injective, ?_, ?_⟩
  · show q.base (ε.base b₂) = b
    rw [hb₂]; exact h.base_apply
  · rw [hcomp]
    haveI := h.smooth
    infer_instance
  · have : b₂ ∈ ε.base ⁻¹' (V.zeroLocus (Set.range z) : Set V) := by
      show ε.base b₂ ∈ V.zeroLocus (Set.range z)
      rw [hb₂]; exact h.mem_zeroLocus
    rw [hzl] at this
    convert this using 2
    rw [← Set.range_comp]
    rfl
  · intro j
    rw [Scheme.IdealSheafData.comap_comp, h.comap_idealSheaf j]
    exact Helpers_lem_tsr_res2_chart_boundary_ideal.comap_ofIdealTop_span ε (z j)
  · have h1 : (ε ≫ q).base ⁻¹' (D.supp : Set B) = ε.base ⁻¹' (q.base ⁻¹' (D.supp : Set B)) := rfl
    rw [h1, h.preimage_supp, hzl, Set.image_singleton, map_prod]

/-- Every point of a normal locally noetherian scheme has an affine integral open neighbourhood,
given as an open immersion from an affine integral scheme. -/
private lemma exists_integral_affine_openImmersion {P : Scheme.{u}} [IsNormal P]
    [IsLocallyNoetherian P] (b : P) :
    ∃ (V : Scheme.{u}) (j : V ⟶ P) (v : V), IsOpenImmersion j ∧ IsAffine V ∧ IsIntegral V ∧
      j.base v = b := by
  obtain ⟨⟨U, hU, hUi, -⟩, -⟩ := exists_opens_connectedComponents_isIntegral_of_isNormal (X := P)
  set c := ConnectedComponents.mk b with hc
  have hbU : b ∈ (U c : Set P) := by rw [hU]; rfl
  haveI : IsIntegral (U c) := (hUi c).1
  let b' : (U c).toScheme := ⟨b, hbU⟩
  obtain ⟨W, hW, hbW, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := (U c).toScheme) (x := b') (U := ⊤) trivial
  haveI : Nonempty W := ⟨⟨b', hbW⟩⟩
  haveI : IsAffine W.toScheme := hW
  refine ⟨W.toScheme, W.ι ≫ (U c).ι, ⟨b', hbW⟩, inferInstance, inferInstance, inferInstance, rfl⟩

private lemma isVariety_of_isAffine {k : Type u} [Field k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) [IsAffine X] [IsIntegral X] [LocallyOfFiniteType s] :
    AlgebraicGeometry.IsVariety k s :=
  (Mori.isVariety_iff k s).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **Pulling an snc chart of a cover back along an étale map.** Let `(q', b''', z', i')` be an snc
chart of `(B', D')` at `b'` and `r : V' ⟶ V` a morphism with `r ≫ q = q' ≫ β` and
`r^* z_j = z'_j ^ {m_j}` for every `j`. For an étale `e : V₂ ⟶ V` and a point `b₂` with
`e(b₂) = r(b''')`, there are an snc chart `(q'₂, v', z'₂, i')` of `(B', D')` at `b'`, with the same
labelling, and `r₂ : V'₂ ⟶ V₂` with `r₂ ≫ e ≫ q = q'₂ ≫ β`, `r₂(v') = b₂` and
`(r₂ ≫ e)^* z_j = z'_{2,j} ^ {m_j}` for every `j`. -/
@[mmp "lem_tsr_ak_reduced_fibres_given_cover_cover_chart"]
public theorem IsSNCChart.exists_isSNCChart_lift_etale {k : Type u} [Field k]
    {B B' V V' V₂ : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {D' : Divisor B'} {b' : B'}
    {q' : V' ⟶ B'} {b''' : V'} {n : ℕ} {z' : Fin n → Γ(V', ⊤)}
    {i' : Fin n → {E : Mori.PrimeDivisor B' // E ∈ D'.support ∧ b' ∈ E.support}}
    (hc : IsSNCChart sB' D' b' q' b''' z' i')
    (β : B' ⟶ B) (q : V ⟶ B) (z : Fin n → Γ(V, ⊤)) (r : V' ⟶ V) (m : Fin n → ℕ)
    (hqr : r ≫ q = q' ≫ β) (hzr : ∀ j, r.appTop (z j) = z' j ^ m j)
    (e : V₂ ⟶ V) [Etale e] (b₂ : V₂) (hb₂ : e.base b₂ = r.base b''') :
    ∃ (V'₂ : Scheme.{u}) (q'₂ : V'₂ ⟶ B') (v' : V'₂) (z'₂ : Fin n → Γ(V'₂, ⊤))
      (r₂ : V'₂ ⟶ V₂),
      IsSNCChart sB' D' b' q'₂ v' z'₂ i' ∧ r₂ ≫ e ≫ q = q'₂ ≫ β ∧ r₂.base v' = b₂ ∧
        ∀ j, (r₂ ≫ e).appTop (z j) = z'₂ j ^ m j := by
  haveI := hc.isAffine
  haveI := hc.etale
  have hvar := hc.isVariety
  haveI : LocallyOfFiniteType (q' ≫ sB') := hvar.toLocallyOfFiniteType
  haveI hsm' : Smooth (q' ≫ sB') := by
    have h1 := hc.smooth
    have h2 : Smooth (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) := inferInstance
    rw [← AffineSpace.homOfVector_over (q' ≫ sB') (fun j : ULift.{u} (Fin n) => z' j.down)]
    infer_instance
  haveI : IsNormal (Spec (.of k)) := isNormal_spec_of_isIntegrallyClosed k
  haveI : IsNormal V' := isNormal_of_smooth (q' ≫ sB')
  haveI : Etale (pullback.fst r e) := inferInstance
  haveI : IsNormal (pullback r e) := isNormal_of_etale (pullback.fst r e)
  haveI : LocallyOfFiniteType (pullback.fst r e ≫ q' ≫ sB') := inferInstance
  haveI : IsLocallyNoetherian (pullback r e) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst r e ≫ q' ≫ sB')
  obtain ⟨v₃, hv₁, hv₂⟩ := Scheme.Pullback.exists_preimage_pullback b''' b₂ hb₂.symm
  obtain ⟨V'₂, j, v', hj, hV'₂aff, hV'₂int, hjv⟩ := exists_integral_affine_openImmersion v₃
  haveI := hj
  haveI := hV'₂aff
  haveI := hV'₂int
  set G : V'₂ ⟶ V' := j ≫ pullback.fst r e with hG
  haveI : Etale G := inferInstance
  have hGv : G.base v' = b''' := by
    show (pullback.fst r e).base (j.base v') = _
    rw [hjv]; exact hv₁
  have hvar₂ : AlgebraicGeometry.IsVariety k ((G ≫ q') ≫ sB') := by
    haveI : LocallyOfFiniteType ((G ≫ q') ≫ sB') := by
      rw [Category.assoc]; infer_instance
    exact isVariety_of_isAffine _
  have hchart := isSNCChart_comp_etale hc G hvar₂ v' hGv
  refine ⟨V'₂, G ≫ q', v', fun l => G.appTop (z' l), j ≫ pullback.snd r e, hchart, ?_, ?_, ?_⟩
  · have hcond : pullback.fst r e ≫ r = pullback.snd r e ≫ e := pullback.condition
    rw [hG]
    simp only [Category.assoc]
    rw [← reassoc_of% hcond, hqr]
  · show (pullback.snd r e).base (j.base v') = b₂
    rw [hjv]; exact hv₂
  · intro l
    have hcond : pullback.fst r e ≫ r = pullback.snd r e ≫ e := pullback.condition
    have : (j ≫ pullback.snd r e) ≫ e = G ≫ r := by
      rw [hG]; simp only [Category.assoc]; rw [← hcond]
    rw [this, Scheme.Hom.comp_appTop]
    change G.appTop (r.appTop (z l)) = _
    rw [hzr, map_pow]

end MMP
