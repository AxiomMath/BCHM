module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.RegularEmbedding.ConesBlowups
public import MMP.AlgebraicGeometry.ProjectiveSpectrum.ConeAlgebraGeneration
import all MMP.AlgebraicGeometry.ProjectiveSpectrum.RelativeProjDegreeOne

/-!
# The pieces of a locally finitely generated graded algebra are of finite type

Let `Y` be a scheme and `𝒜 = ⨁_{e ≥ 0} 𝒜_e` a quasi-coherent graded `𝒪_Y`-algebra with
`𝒜_0 = 𝒪_Y`, such that every point of `Y` has an affine open neighbourhood `W` over which
`𝒜(W) = ⨁_e 𝒜_e(W)` is a finitely generated `Γ(W, 𝒪_Y)`-algebra. Then every homogeneous piece
`𝒜_e` is an `𝒪_Y`-module of finite type.

Over such a `W`, the graded ring `𝒜(W)` is generated over `𝒜_0(W) = Γ(W, 𝒪_Y)` by finitely many
homogeneous elements of positive degree, so `𝒜_e(W)` is spanned by the finitely many monomials
of degree `e` in them. As `𝒜_e` is quasi-coherent and `W` is affine, `𝒜_e|_W` is then generated
by finitely many sections, and these `W` cover `Y`.

## Main results

* `isFiniteType_piece_of_finiteType_sectionRingBaseMap`: every piece `𝒜_e` of a locally finitely
  generated quasi-coherent graded `𝒪_Y`-algebra with `𝒜_0 = 𝒪_Y` is of finite type.

## Implementation notes

The graded algebra is a relative `Proj` situation `Stacks.RelativeProj.Situation` (a commutative,
nonnegatively graded `𝒪_Y`-algebra with quasi-coherent homogeneous pieces, indexed by `ℤ`), with
pieces `R.algebra.piece`. The condition `𝒜_0 = 𝒪_Y` is that `r ↦ r • 1` is bijective from
`𝒪_Y(U)` onto `𝒜_0(U)` for every open `U`, and finite generation of `𝒜(W)` is finite type of
the ring map `Stacks.RelativeProj.Situation.sectionRingBaseMap` from `Γ(W, 𝒪_Y)`. Finite type of
a sheaf of modules is `SheafOfModules.IsFiniteType`.
-/

open CategoryTheory AlgebraicGeometry Opposite Stacks.RelativeProj

universe u

namespace MMP

/-- If `S` is generated as an `A`-algebra by a finite set `s`, every element of `S` is a constant
from `A` plus an `S`-linear combination of `s`. -/
public theorem exists_eq_algebraMap_add_sum_mul_of_adjoin_eq_top {A S : Type*} [CommRing A]
    [CommRing S] [Algebra A S] (s : Finset S) (hs : Algebra.adjoin A (s : Set S) = ⊤) (z : S) :
    ∃ (c : A) (w : S → S), z = algebraMap A S c + ∑ x ∈ s, w x * x := by
  let I : Ideal S := Ideal.span (s : Set S)
  let T : Subalgebra A S :=
    { carrier := {z | ∃ c : A, z - algebraMap A S c ∈ I}
      mul_mem' := by
        rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
        refine ⟨c * c', ?_⟩
        have : a * b - algebraMap A S (c * c') =
            a * (b - algebraMap A S c') + algebraMap A S c' *
              (a - algebraMap A S c) := by
          rw [map_mul]; ring
        rw [this]
        exact I.add_mem (I.mul_mem_left _ hc') (I.mul_mem_left _ hc)
      add_mem' := by
        rintro a b ⟨c, hc⟩ ⟨c', hc'⟩
        refine ⟨c + c', ?_⟩
        have : a + b - algebraMap A S (c + c') =
            (a - algebraMap A S c) + (b - algebraMap A S c') := by
          rw [map_add]; ring
        rw [this]; exact I.add_mem hc hc'
      one_mem' := ⟨1, by simp⟩
      zero_mem' := ⟨0, by simp⟩
      algebraMap_mem' := fun c => ⟨c, by simp⟩ }
  have hT : (⊤ : Subalgebra A S) ≤ T := by
    rw [← hs, Algebra.adjoin_le_iff]
    intro x hx
    exact ⟨0, by simpa using Ideal.subset_span hx⟩
  obtain ⟨c, hc⟩ := hT (Algebra.mem_top : z ∈ (⊤ : Subalgebra A S))
  obtain ⟨w, -, hw⟩ := Submodule.mem_span_finset.1 (show z - algebraMap A S c ∈
    Submodule.span S (s : Set S) from hc)
  refine ⟨c, w, ?_⟩
  simp only [smul_eq_mul] at hw
  rw [hw]; ring

/-- In a graded commutative ring that is a finitely generated algebra over its degree-zero part,
every homogeneous piece is spanned over the degree-zero part by finitely many elements. -/
private theorem exists_finset_span_piece {S σ : Type*} [CommRing S] [SetLike σ S]
    [AddSubgroupClass σ S] (𝒜 : ℕ → σ) [GradedRing 𝒜] [Algebra.FiniteType (𝒜 0) S] (e : ℕ) :
    ∃ F : Finset S, (∀ f ∈ F, f ∈ 𝒜 e) ∧
      ∀ z ∈ 𝒜 e, z ∈ Submodule.span (𝒜 0) (F : Set S) := by
  classical
  obtain ⟨s, hs, hdeg⟩ := GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero 𝒜
  choose! n hn0 hnmem using hdeg
  have key := exists_eq_algebraMap_add_sum_mul_of_adjoin_eq_top s hs
  induction e using Nat.strong_induction_on with
  | _ e ih =>
  rcases Nat.eq_zero_or_pos e with rfl | he
  · refine ⟨{1}, by simpa using SetLike.one_mem_graded 𝒜, fun z hz => ?_⟩
    have : z = (⟨z, hz⟩ : 𝒜 0) • (1 : S) := by simp [Algebra.smul_def]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · have IH : ∀ x ∈ s, ∃ F : Finset S, (∀ f ∈ F, f ∈ 𝒜 (e - n x)) ∧
        ∀ z ∈ 𝒜 (e - n x), z ∈ Submodule.span (𝒜 0) (F : Set S) :=
      fun x hx => ih (e - n x) (Nat.sub_lt he (Nat.pos_of_ne_zero (hn0 x hx)))
    choose! F hF1 hF2 using IH
    refine ⟨(s.filter (fun x => n x ≤ e)).biUnion (fun x => (F x).image (fun f => x * f)),
      ?_, ?_⟩
    · intro f hf
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hf
      obtain ⟨x, ⟨hxs, hxe⟩, g, hg, rfl⟩ := hf
      have := SetLike.mul_mem_graded (hnmem x hxs) (hF1 x hxs g hg)
      rwa [Nat.add_sub_cancel' hxe] at this
    · intro z hz
      obtain ⟨c, w, hcw⟩ := key z
      have h2 := congrArg (GradedRing.proj 𝒜 e) hcw
      rw [map_add, map_sum] at h2
      have hz' : (GradedRing.proj 𝒜 e) z = z := by
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hz]
      have hc' : (GradedRing.proj 𝒜 e) (algebraMap (𝒜 0) S c) = 0 := by
        rw [GradedRing.proj_apply]
        exact DirectSum.decompose_of_mem_ne 𝒜 (i := 0) c.2 (Nat.pos_iff_ne_zero.mp he).symm
      have hterm : ∀ x ∈ s, (GradedRing.proj 𝒜 e) (w x * x) =
          if n x ≤ e then x * ((DirectSum.decompose 𝒜 (w x) (e - n x) : 𝒜 (e - n x)) : S)
            else 0 := by
        intro x hx
        rw [mul_comm, GradedRing.proj_apply]
        by_cases h : n x ≤ e
        · rw [if_pos h]
          exact DirectSum.coe_decompose_mul_of_left_mem_of_le 𝒜 (hnmem x hx) h
        · rw [if_neg h]
          exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le 𝒜 (hnmem x hx) h
      rw [hz', hc', zero_add, Finset.sum_congr rfl hterm] at h2
      rw [h2]
      refine Submodule.sum_mem _ fun x hx => ?_
      split_ifs with h
      · have hy := hF2 x hx _ (SetLike.coe_mem (DirectSum.decompose 𝒜 (w x) (e - n x)))
        have hm : x * ((DirectSum.decompose 𝒜 (w x) (e - n x) : 𝒜 (e - n x)) : S) ∈
            Submodule.map (LinearMap.mulLeft (𝒜 0) x) (Submodule.span (𝒜 0) (F x : Set S)) :=
          Submodule.mem_map_of_mem hy
        rw [Submodule.map_span] at hm
        refine Submodule.span_mono ?_ hm
        rintro _ ⟨g, hg, rfl⟩
        simp only [Finset.coe_biUnion, Finset.coe_filter, Finset.coe_image, Set.mem_iUnion,
          Set.mem_image, Finset.mem_coe, Set.mem_setOf_eq]
        exact ⟨x, ⟨hx, h⟩, g, hg, rfl⟩
      · exact Submodule.zero_mem _

/-- The homogeneous piece `𝒜_e`, read as an `𝒪_Y`-module on the scheme `Y`. -/
private abbrev pieceModules (R : Situation.{u}) (e : ℕ) : R.base.Modules :=
  R.algebra.piece (e : ℤ)

/-- Over an open `W` on which `𝒜(W)` is a finitely generated `Γ(W, 𝒪_Y)`-algebra, with
`𝒜_0 = 𝒪_Y`, the sections of each piece `𝒜_e` form a finite `Γ(W, 𝒪_Y)`-module. -/
private theorem moduleFinite_sections_piece (R : Situation.{u})
    (h0 : ∀ U : R.base.Opens, Function.Bijective
      (fun r : R.base.ringCatSheaf.obj.obj (op U) ↦ r • R.algebra.one.eval (op U)))
    (W : R.base.Opens) (hW : (R.sectionRingBaseMap W).FiniteType) (e : ℕ) :
    Module.Finite Γ(R.base, W) Γ(pieceModules R e, W) := by
  classical
  letI := R.sectionRingGradingGradedRing W
  haveI : IsIso (R.sectionRingZeroMap W) := R.isIso_sectionRingZeroMap W (h0 W)
  have hr : ∀ r : R.base.ringCatSheaf.obj.obj (op W),
      (((R.sectionRingZeroMap W r : R.sectionRingGrading W 0)) : R.sectionRing W) =
        R.sectionRingBaseMap W r := fun r =>
    congrArg Subtype.val
      (GradedRing.projZeroRingHom'_apply_coe _ ⟨_, R.sectionRingBaseMap_mem_zero W r⟩)
  have hft : Algebra.FiniteType (R.sectionRingGrading W 0) (R.sectionRing W) := by
    rw [← RingHom.finiteType_algebraMap]
    refine RingHom.FiniteType.of_comp_finiteType (f := (R.sectionRingZeroMap W).hom) ?_
    have : (algebraMap (R.sectionRingGrading W 0) (R.sectionRing W)).comp
        (R.sectionRingZeroMap W).hom = R.sectionRingBaseMap W :=
      RingHom.ext hr
    rw [this]
    exact hW
  obtain ⟨F, hFmem, hFspan⟩ := exists_finset_span_piece (R.sectionRingGrading W) e
  have hex : ∀ f ∈ F, ∃ a : Γ(pieceModules R e, W), DirectSum.of (R.sectionPieces W) e a = f :=
    fun f hf => AddMonoidHom.mem_range.mp (hFmem f hf)
  choose! a ha using hex
  have hsurj : Function.Surjective (R.sectionRingZeroMap W) :=
    (ConcreteCategory.bijective_of_isIso (R.sectionRingZeroMap W)).2
  have claim : ∀ z ∈ Submodule.span (R.sectionRingGrading W 0) (F : Set (R.sectionRing W)),
      ∃ b ∈ Submodule.span Γ(R.base, W) ((F.image a : Finset Γ(pieceModules R e, W)) :
        Set Γ(pieceModules R e, W)), DirectSum.of (R.sectionPieces W) e b = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      exact ⟨a x, Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem a hx)),
        ha x hx⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨b1, h1, e1⟩ := hx
      obtain ⟨b2, h2, e2⟩ := hy
      exact ⟨b1 + b2, add_mem h1 h2, (map_add (DirectSum.of (R.sectionPieces W) e) b1 b2).trans
        (congrArg₂ _ e1 e2)⟩
    | smul c x _ hx =>
      obtain ⟨b1, h1, e1⟩ := hx
      obtain ⟨r, hrc⟩ := hsurj c
      refine ⟨r • b1, Submodule.smul_mem _ _ h1, ?_⟩
      refine (R.sectionRingBaseMap_mul_of W e r b1).symm.trans ?_
      rw [e1, Algebra.smul_def, ← hr r, hrc]
      rfl
  refine Module.finite_def.2 ⟨F.image a, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨b', hb', hbb⟩ := claim (DirectSum.of (R.sectionPieces W) e b)
    (hFspan _ (AddMonoidHom.mem_range.mpr ⟨b, rfl⟩))
  rwa [← DirectSum.of_injective (β := R.sectionPieces W) e hbb]

/-- **The pieces of a locally finitely generated graded algebra are of finite type.** Let `𝒜` be
a quasi-coherent graded `𝒪_Y`-algebra with `𝒜_0 = 𝒪_Y`, such that every point of `Y` has an
affine open neighbourhood `W` over which `𝒜(W)` is a finitely generated `Γ(W, 𝒪_Y)`-algebra.
Then every homogeneous piece `𝒜_e`, `e ≥ 0`, is an `𝒪_Y`-module of finite type. -/
@[mmp "lem_tzn1_qt_proj_projective_pieces_finite"]
public theorem isFiniteType_piece_of_finiteType_sectionRingBaseMap (R : Situation.{u})
    (h0 : ∀ U : R.base.Opens, Function.Bijective
      (fun r : R.base.ringCatSheaf.obj.obj (op U) ↦ r • R.algebra.one.eval (op U)))
    (hfg : ∀ y : R.base, ∃ W : R.base.Opens, y ∈ W ∧ IsAffineOpen W ∧
      @RingHom.FiniteType Γ(R.base, W) (R.sectionRing W) _ _ (R.sectionRingBaseMap W))
    (e : ℕ) :
    (R.algebra.piece (e : ℤ)).IsFiniteType := by
  haveI : SheafOfModules.IsQuasicoherent (pieceModules R e) := R.isQuasicoherent (e : ℤ)
  choose W hyW hWaff hWfg using hfg
  refine Stacks.AlgebraicGeometry.CoherentTFAE.isFiniteType_of_cover_isFiniteTildeOn
    (pieceModules R e) W (TopologicalSpace.IsOpenCover.mk (eq_top_iff.2 fun y _ =>
      TopologicalSpace.Opens.mem_iSup.2 ⟨y, hyW y⟩)) hWaff fun y => ?_
  exact Stacks.AlgebraicGeometry.FiniteDirectImageCoherent.isFiniteTildeOn_of_moduleFinite_sections
    (pieceModules R e) ⟨W y, hWaff y⟩ (moduleFinite_sections_piece R h0 (W y) (hWfg y) e)

end MMP
