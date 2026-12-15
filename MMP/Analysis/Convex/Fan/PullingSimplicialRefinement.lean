module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.Fan.Defs
public import MMP.Analysis.Convex.Fan.ProjectiveSubdivision
public import MMP.Analysis.Convex.Fan.StarSubdivision
public import MMP.Analysis.Convex.RationalCone.GeneratedByRays
public import MMP.Analysis.Convex.RationalCone.PrimitiveRayGenerator
public import MMP.Analysis.Convex.Fan.FanFaceSpan
public import MMP.Analysis.Convex.Fan.StarSubdivisionIsSubdivision
public import MMP.Analysis.Convex.Fan.StarSubdivisionRefines

/-!
# Simplicial refinements of projective subdivisions

Let `σ` be a salient rational polyhedral cone and `S` a projective subdivision of `σ`. Pulling
the primitive generators `v₁, …, v_s` of the rays of `S` one after the other, that is forming the
iterated star subdivisions `S_k = starSubdivision S_{k-1} v_k`, produces a projective subdivision
`S_s` of `σ` that refines `S`, has the same rays as `S`, and all of whose cones are simplicial.

## Main results

* `IsProjectiveSubdivision.exists_isSimplicial_refinement`: a projective subdivision `S` of a
  salient rational polyhedral cone `σ` is refined by a projective subdivision `S'` of `σ` all of
  whose cones are simplicial.

## Implementation notes

The lattice `N` is a finite free `ℤ`-module paired perfectly with `M` by
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`, and `N_ℝ` is generalized to the base change `𝕜 ⊗[ℤ] N` for a linearly
ordered field `𝕜`. A cone `τ` is simplicial in the sense of Mathlib's `PointedCone.IsSimplicial`
(the conic hull of a finite linearly independent set), and `S'` refines `S` when every cone of
`S'` is contained in a cone of `S`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
-/

open TensorProduct

public section

namespace MMP

section Pulling

variable {𝕜 N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup N]

/-- The iterated star subdivision of `S`: the points of the list are pulled one after the other,
the last point of the list first. -/
private def pull (S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))) :
    List N → Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
  | [] => S
  | w :: l => starSubdivision (pull S l) ((1 : 𝕜) ⊗ₜ[ℤ] w)

/-- The shape of a cone of the iterated star subdivision: a cone `F` of `S` containing none of
the pulled points, joined with finitely many lattice points that are linearly independent modulo
the span of `F`. -/
private def PullShape (S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))) (l : List N)
    (κ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) : Prop :=
  ∃ F ∈ S, ∃ J : Finset N, (∀ w ∈ l, (1 : 𝕜) ⊗ₜ[ℤ] w ∉ F) ∧
    κ = F ⊔ _root_.PointedCone.hull 𝕜 ((fun w : N => (1 : 𝕜) ⊗ₜ[ℤ] w) '' (J : Set N)) ∧
    LinearIndepOn 𝕜 (fun w : N => Submodule.mkQ (Submodule.span 𝕜 (F : Set (𝕜 ⊗[ℤ] N)))
      ((1 : 𝕜) ⊗ₜ[ℤ] w)) (J : Set N)

private lemma pullShape_step {M : Type*} [AddCommGroup M] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    {S T : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))} (hT : IsFan p T) {l : List N} {w : N}
    (hshape : ∀ κ ∈ T, PullShape S l κ) {κ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hκ : κ ∈ starSubdivision T ((1 : 𝕜) ⊗ₜ[ℤ] w)) : PullShape S (w :: l) κ := by
  classical
  rcases hκ with ⟨hκT, hwκ⟩ | ⟨G, hG, hwG, ⟨τ, hτ, hwτ, hGτ⟩, rfl⟩
  · obtain ⟨F, hF, J, hFl, rfl, hli⟩ := hshape κ hκT
    refine ⟨F, hF, J, ?_, rfl, hli⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact fun h => hwκ ((le_sup_left : F ≤ _) h)
    · exact hFl u hu
  · obtain ⟨F, hF, J, hFl, hGeq, hli⟩ := hshape G hG
    have hFG : F ≤ G := hGeq ▸ le_sup_left
    have hspan := hT.notMem_span_of_mem_of_notMem hG hτ hGτ hwτ hwG
    have hJG : ∀ u ∈ (J : Set N), (1 : 𝕜) ⊗ₜ[ℤ] u ∈ G := by
      intro u hu
      rw [hGeq]
      exact (le_sup_right : _ ≤ F ⊔ _) (_root_.PointedCone.subset_hull ⟨u, hu, rfl⟩)
    have hwJ : w ∉ (J : Set N) := fun h => hwG (hJG w h)
    refine ⟨F, hF, insert w J, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact fun h => hwG (hFG h)
      · exact hFl u hu
    · rw [Finset.coe_insert, Set.image_insert_eq]
      unfold _root_.PointedCone.hull
      rw [Submodule.span_insert, Submodule.span_insert, Submodule.span_eq, hGeq]
      unfold _root_.PointedCone.hull
      rw [sup_left_comm]
    · rw [Finset.coe_insert, linearIndepOn_insert hwJ]
      refine ⟨hli, fun h => hspan ?_⟩
      rw [← Set.image_image, ← Submodule.map_span] at h
      obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.mp h
      have hyG : y ∈ Submodule.span 𝕜 (G : Set (𝕜 ⊗[ℤ] N)) :=
        Submodule.span_mono (by rintro _ ⟨u, hu, rfl⟩; exact hJG u hu) hy
      have hFspan : Submodule.span 𝕜 (F : Set (𝕜 ⊗[ℤ] N)) ≤
          Submodule.span 𝕜 (G : Set (𝕜 ⊗[ℤ] N)) :=
        Submodule.span_mono (fun x hx => hFG hx)
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hyw
      simpa using Submodule.sub_mem _ hyG (hFspan hyw)

private lemma pull_spec {M : Type*} [AddCommGroup M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))} (hS : IsProjectiveSubdivision p σ S)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (l : List N) (hl : ∀ w ∈ l, w ≠ 0 ∧ (1 : 𝕜) ⊗ₜ[ℤ] w ∈ σ) :
    IsProjectiveSubdivision p σ (pull S l) ∧ (∀ κ ∈ pull S l, ∃ τ ∈ S, κ ≤ τ) ∧
      ∀ κ ∈ pull S l, PullShape S l κ := by
  induction l with
  | nil =>
    refine ⟨hS, fun κ hκ => ⟨κ, hκ, le_rfl⟩, fun κ hκ => ⟨κ, hκ, ∅, by simp, ?_, ?_⟩⟩
    · simp
    · simp
  | cons w l ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
    obtain ⟨hw0, hwσ⟩ := hl w List.mem_cons_self
    refine ⟨ih1.starSubdivision hσ hσs hw0 hwσ, ?_, ?_⟩
    · intro κ hκ
      obtain ⟨τ, hτ, hκτ⟩ := exists_le_of_mem_starSubdivision hκ
      obtain ⟨τ', hτ', hττ'⟩ := ih2 τ hτ
      exact ⟨τ', hτ', hκτ.trans hττ'⟩
    · intro κ hκ
      exact pullShape_step ih1.isFan ih3 hκ

end Pulling

/-- Let `S` be a projective subdivision of a salient rational polyhedral cone
`σ ⊆ 𝕜 ⊗[ℤ] N`. Then there is a projective subdivision `S'` of `σ`, all of whose cones are
simplicial, refining `S`: every cone of `S'` is contained in some cone of `S`. -/
@[mmp "lem_tsr_pulling_simplicial"]
public theorem IsProjectiveSubdivision.exists_isSimplicial_refinement
    {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M]
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    {S : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))} (hS : IsProjectiveSubdivision p σ S)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    ∃ S' : Set (_root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)), IsProjectiveSubdivision p σ S' ∧
      (∀ τ ∈ S', τ.IsSimplicial) ∧ ∀ τ' ∈ S', ∃ τ ∈ S, τ' ≤ τ := by
  classical
  have hray : ∀ ρ ∈ S, Module.finrank 𝕜 (Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N))) = 1 →
      ∃ w : N, w ≠ 0 ∧ (1 : 𝕜) ⊗ₜ[ℤ] w ∈ ρ := by
    intro ρ hρ hrk
    have hρρ : PointedCone.IsRayOf p ρ ρ :=
      ⟨⟨0, by simp [PointedCone.mem_dual], by ext u; simp⟩, hrk⟩
    obtain ⟨v, ⟨-, hv⟩, -⟩ := PointedCone.IsRayOf.existsUnique_primitive_generator
      (hS.isFan.isRationalPolyhedral ρ hρ) (hS.isFan.salient ρ hρ) hρρ
    refine ⟨v, ?_, by rw [hv]; exact _root_.PointedCone.subset_hull rfl⟩
    rintro rfl
    have hzero : Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      intro x hx
      rw [SetLike.mem_coe, hv, TensorProduct.tmul_zero] at hx
      unfold _root_.PointedCone.hull at hx
      rw [Submodule.span_zero_singleton] at hx
      simpa using hx
    rw [hzero, finrank_bot] at hrk
    omega
  have hRfin : {ρ | ρ ∈ S ∧ Module.finrank 𝕜 (Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N))) = 1}.Finite :=
    hS.isFan.finite.subset fun ρ h => h.1
  choose! f hf using hray
  have hσmem : ∀ ρ ∈ S, ∀ x ∈ ρ, x ∈ σ := by
    intro ρ hρ x hx
    have : x ∈ ⋃ τ ∈ S, (τ : Set (𝕜 ⊗[ℤ] N)) := Set.mem_biUnion hρ hx
    rw [hS.iUnion_eq] at this
    exact this
  obtain ⟨l, hl, hlray⟩ : ∃ l : List N, (∀ w ∈ l, w ≠ 0 ∧ (1 : 𝕜) ⊗ₜ[ℤ] w ∈ σ) ∧
      ∀ ρ ∈ S, Module.finrank 𝕜 (Submodule.span 𝕜 (ρ : Set (𝕜 ⊗[ℤ] N))) = 1 →
        ∃ w ∈ l, (1 : 𝕜) ⊗ₜ[ℤ] w ∈ ρ := by
    refine ⟨hRfin.toFinset.toList.map f, ?_, ?_⟩
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hw
      have hρ' := hRfin.mem_toFinset.mp (Finset.mem_toList.mp hρ)
      obtain ⟨h0, h1⟩ := hf ρ hρ'.1 hρ'.2
      exact ⟨h0, hσmem ρ hρ'.1 _ h1⟩
    · intro ρ hρ hrk
      exact ⟨f ρ, List.mem_map.mpr ⟨ρ, Finset.mem_toList.mpr
        (hRfin.mem_toFinset.mpr ⟨hρ, hrk⟩), rfl⟩, (hf ρ hρ hrk).2⟩
  obtain ⟨h1, h2, h3⟩ := pull_spec hS hσ hσs l hl
  refine ⟨pull S l, h1, ?_, h2⟩
  intro κ hκ
  obtain ⟨F, hF, J, hFl, rfl, hli⟩ := h3 κ hκ
  have hF0 : F = ⊥ := by
    rw [PointedCone.IsRationalPolyhedral.eq_hull_primitive_generators p
      (hS.isFan.isRationalPolyhedral F hF) (hS.isFan.salient F hF)]
    have : {v : N | ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ F ∧
        TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) ∧
        ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v}} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro v ⟨ρ, hρ, -, -⟩
      have hρS : ρ ∈ S := hS.isFan.mem_of_isExposedFaceOf F hF ρ hρ.1
      obtain ⟨w, hwl, hwρ⟩ := hlray ρ hρS hρ.2
      obtain ⟨m, -, hm⟩ := hρ.1
      have : (1 : 𝕜) ⊗ₜ[ℤ] w ∈ (ρ : Set (𝕜 ⊗[ℤ] N)) := hwρ
      rw [hm] at this
      exact hFl w hwl this.1
    rw [this]
    simp
  subst hF0
  have hli' : LinearIndepOn 𝕜 (fun w : N => (1 : 𝕜) ⊗ₜ[ℤ] w) (J : Set N) :=
    LinearIndepOn.of_comp (Submodule.mkQ (Submodule.span 𝕜 ((⊥ : _root_.PointedCone 𝕜
      (𝕜 ⊗[ℤ] N)) : Set (𝕜 ⊗[ℤ] N)))) hli
  rw [bot_sup_eq]
  exact _root_.PointedCone.IsSimplicial.hull (J.finite_toSet.image _) hli'.id_image

end MMP

end
