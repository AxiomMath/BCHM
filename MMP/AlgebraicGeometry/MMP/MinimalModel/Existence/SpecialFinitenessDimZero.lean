module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.SpecialFiniteness
public import MMP.AlgebraicGeometry.ProjectiveSpace.GeneralLinearSections
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Special finiteness in dimension zero

Special finiteness, `BCHM.SpecialFiniteness`, holds in dimension $0$. A variety $X$ of dimension
$0$ has no prime divisors, since a prime divisor is an integral closed subscheme of codimension
one. A finite set $S$ of prime divisors of $X$ is thus empty, and no weak log canonical model
$φ : X ⤏ Y$ has $φ_* P ≠ 0$ for some $P ∈ S$. Hence for every $ℚ$-divisor $A$ on $X$, in
particular every general ample one, the empty family of birational contractions $φᵢ : X ⤏ Yᵢ$
satisfies the condition of `BCHM.SpecialFiniteness` vacuously.

## Main results

* `BCHM.specialFiniteness_zero`: special finiteness holds in dimension $0$.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §9
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open TopologicalSpace MMP.Mori

/-- A scheme of topological Krull dimension `0` has no prime divisors. -/
private theorem isEmpty_primeDivisor_of_topologicalKrullDim_eq_zero {X : Scheme.{0}}
    (h : topologicalKrullDim X = 0) : IsEmpty (MMP.Mori.PrimeDivisor X) := by
  refine ⟨fun P => ?_⟩
  have h1 := P.codimension_closureSingleton_genericPoint
  rw [codimension_eq_coheight] at h1
  have h2 := Order.coheight_le_krullDim (α := IrreducibleCloseds X)
    (IrreducibleCloseds.closureSingleton P.genericPoint)
  rw [topologicalKrullDim] at h
  rw [h1, h] at h2
  have h3 : (1 : ℕ∞) ≤ 0 := by exact_mod_cast h2
  simp at h3

/-- The ring of rational functions on an integral scheme is nontrivial. -/
private theorem nontrivial_rationalFunctions_top {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] :
    Nontrivial ((rationalFunctionsPresheaf X).obj (Opposite.op (⊤ : X.Opens))) := by
  have : Nonempty {Z : irreducibleComponents X // componentGenericPoint X Z ∈ (⊤ : X.Opens)} := by
    have : (Set.univ : Set X) ∈ irreducibleComponents X := by
      rw [irreducibleComponents_eq_singleton]; rfl
    exact ⟨⟨⟨Set.univ, this⟩, trivial⟩⟩
  obtain ⟨i⟩ := this
  change Nontrivial ((Z : {Z : irreducibleComponents X //
    componentGenericPoint X Z ∈ (⊤ : X.Opens)}) → X.presheaf.stalk (componentGenericPoint X Z.1))
  exact Pi.nontrivial_at i

private theorem containsGeneralAmple_mono {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral X] {𝒜 𝒜' : Set (QDivisor X)} (hle : 𝒜 ⊆ 𝒜') (h : ContainsGeneralAmple sX 𝒜) :
    ContainsGeneralAmple sX 𝒜' := by
  intro m hm H hH hva hfin
  obtain ⟨Z, hZ, hsub⟩ := h m hm H hH hva hfin
  exact ⟨Z, hZ, hsub.trans (fun p hp hc σ hσ he => hle (hp hc σ hσ he))⟩

/-- On a variety without prime divisors, the set of all `ℚ`-divisors contains every general
ample `ℚ`-divisor. -/
private theorem containsGeneralAmple_univ_of_isEmpty {X : Scheme.{0}}
    (sX : X ⟶ Spec (.of ℂ)) [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral X] (hE : IsEmpty (MMP.Mori.PrimeDivisor X)) :
    ContainsGeneralAmple sX Set.univ := by
  intro m hm H hH hva
  letI : Module ℂ (H.divisorialSubmodule ⊤) := Module.compHom _ (scalarsToGlobalSections ℂ sX)
  intro hfin
  have hnt : Nontrivial (H.divisorialSubmodule ⊤) := by
    haveI := @nontrivial_rationalFunctions_top X _ _ _
    refine ⟨⟨0, ⟨1, fun E _ => (hE.false E).elim⟩, ?_⟩⟩
    intro h
    have := congrArg Subtype.val h
    exact zero_ne_one this
  have hne : Nonempty (projectiveSpaceOfModule ℂ (Module.Dual ℂ (H.divisorialSubmodule ⊤))) := by
    haveI : Nontrivial (Module.Dual ℂ (Module.Dual ℂ (H.divisorialSubmodule ⊤))) := inferInstance
    obtain ⟨q⟩ : Nonempty (Projectivization ℂ
      (Module.Dual ℂ (Module.Dual ℂ (H.divisorialSubmodule ⊤)))) := inferInstance
    exact ⟨(ProjectiveSpaceOfModule.closedPointsEquivDual ℂ _ q).1⟩
  refine ⟨fun _ => ∅, fun _ => ⟨_root_.isClosed_empty, ?_⟩, ?_⟩
  · obtain ⟨p⟩ := hne
    intro h
    have h' : (∅ : Set (projectiveSpaceOfModule ℂ
      (Module.Dual ℂ (H.divisorialSubmodule ⊤)))) = Set.univ := h
    exact (h' ▸ Set.mem_univ p : p ∈ (∅ : Set _))
  · intro p hp
    simp

/-- Special finiteness (`SpecialFiniteness`) holds in dimension `0`: a variety of dimension `0`
has no prime divisors, so the condition on weak log canonical models is vacuous. -/
@[mmp "lem_bmn_b_zero"]
public theorem specialFiniteness_zero : SpecialFiniteness 0 := by
  intro U sU hU hUn X sX _ _ _ _ _ hQ hdim π hπ hπU V hV S Δ₀ hΔ hS 𝔈
  have hE := isEmpty_primeDivisor_of_topologicalKrullDim_eq_zero (X := X) (by simpa using hdim)
  refine containsGeneralAmple_mono sX ?_ (containsGeneralAmple_univ_of_isEmpty sX hE)
  intro A _
  refine ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
  intro Y' sY _ _ πY' ψ K B _ _ _ _ _ _ hex
  obtain ⟨P, _, _⟩ := hex
  exact (hE.false P).elim

end MMP.BCHM
