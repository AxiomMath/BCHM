module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.EffectiveIdealSheaf
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Locality

/-!
Helpers of card `lem_ami_asymptotic_computed`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_ami_asymptotic_computed` is a card.
-/

@[expose] public section

namespace Helpers_lem_ami_asymptotic_computed

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

theorem genericPoint_mem_of_nonempty {X : Scheme.{u}} [IsIntegral X] (W : X.Opens)
    [Nonempty W] : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.2).mpr
    (by simpa using (Set.nonempty_coe_sort.mp ‹Nonempty W›))

/-- Rational functions that are locally sections of `𝒪_X` are sections over the union. -/
theorem exists_section_of_locally {X : Scheme.{u}} [IsIntegral X] (U : X.Opens)
    [Nonempty U] (g : X.functionField)
    (h : ∀ x ∈ U, ∃ (V : X.Opens) (_ : x ∈ V), V ≤ U ∧
      ∃ a : Γ(X, V), ∀ hg : genericPoint X ∈ V, X.presheaf.germ V (genericPoint X) hg a = g) :
    ∃ s : Γ(X, U), ∀ hg : genericPoint X ∈ U, X.presheaf.germ U (genericPoint X) hg s = g := by
  have hgU : genericPoint X ∈ U := genericPoint_mem_of_nonempty U
  choose V hxV hVU a ha using fun i : U => h i i.2
  have hcov : U ≤ iSup V := fun y hy => by
    exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  have hc : TopCat.Presheaf.IsCompatible X.sheaf.obj V a := by
    intro i j
    have key : (X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op) (a i) =
        (X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op) (a j) := by
      by_cases hn : Nonempty (V i ⊓ V j : X.Opens)
      · have hg : genericPoint X ∈ (V i ⊓ V j : X.Opens) := genericPoint_mem_of_nonempty _
        apply germ_injective_of_isIntegral X (genericPoint X) hg
        have h1 := TopCat.Presheaf.germ_res_apply X.presheaf
          (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)) (genericPoint X) hg (a i)
        have h2 := TopCat.Presheaf.germ_res_apply X.presheaf
          (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)) (genericPoint X) hg (a j)
        rw [h1, h2, ha i ((inf_le_left : V i ⊓ V j ≤ V i) hg),
          ha j ((inf_le_right : V i ⊓ V j ≤ V j) hg)]
      · apply TopCat.Presheaf.section_ext X.sheaf
        intro y hy
        exact absurd ⟨⟨y, hy⟩⟩ hn
    exact key
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf V U
    (fun i => homOfLE (hVU i)) hcov a hc
  refine ⟨s, fun hg => ?_⟩
  have i : U := ⟨genericPoint X, hgU⟩
  have hi := hs i
  haveI : Nonempty (V i) := ⟨⟨i, hxV i⟩⟩
  have hgi : genericPoint X ∈ V i := genericPoint_mem_of_nonempty _
  have := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (hVU i)) (genericPoint X) hgi s
  rw [← ha i hgi, ← this]
  exact congrArg _ hi

/-- A section over an affine open that is locally (on basic opens) the restriction of a section
of an ideal sheaf lies in the ideal. -/
theorem mem_ideal_of_locally {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData)
    (U : X.affineOpens) (b : Γ(X, (U : X.Opens)))
    (h : ∀ x (_ : x ∈ (U : X.Opens)), ∃ f : Γ(X, (U : X.Opens)), ∃ _ : x ∈ X.basicOpen f,
      ∃ a ∈ I.ideal (X.affineBasicOpen f), ∀ (hg : genericPoint X ∈ X.basicOpen f)
        (hgU : genericPoint X ∈ (U : X.Opens)),
        X.presheaf.germ (X.basicOpen f) (genericPoint X) hg a =
          X.presheaf.germ (U : X.Opens) (genericPoint X) hgU b) :
    b ∈ I.ideal U := by
  rw [U.2.mem_ideal_iff]
  intro x hx
  obtain ⟨f, hxf, a, ha, hga⟩ := h x hx
  haveI : Nonempty (X.basicOpen f) := ⟨⟨x, hxf⟩⟩
  have hg : genericPoint X ∈ X.basicOpen f := genericPoint_mem_of_nonempty _
  have hgU : genericPoint X ∈ (U : X.Opens) := (X.basicOpen_le f) hg
  have hres : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op) b = a := by
    apply germ_injective_of_isIntegral X (genericPoint X) hg
    rw [TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (X.basicOpen_le f))
      (genericPoint X) hg b]
    exact (hga hg hgU).symm
  have hmem : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op) b ∈
      (I.ideal U).map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := by
    rw [hres, I.map_ideal_basicOpen U f]; exact ha
  have := Ideal.mem_map_of_mem (X.presheaf.germ (X.basicOpen f) x hxf).hom hmem
  rw [Ideal.map_map] at this
  have e : ((X.presheaf.germ (X.basicOpen f) x hxf).hom.comp
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom) =
        (X.presheaf.germ (U : X.Opens) x hx).hom := by
    ext s
    exact (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (X.basicOpen_le f)) x hxf s)
  rw [e] at this
  have e2 := TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (X.basicOpen_le f)) x hxf b
  rw [e2] at this
  exact this

end Helpers_lem_ami_asymptotic_computed
