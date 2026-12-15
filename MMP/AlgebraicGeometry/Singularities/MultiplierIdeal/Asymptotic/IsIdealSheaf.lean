module
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Asymptotic.Defs
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Restriction

/-!
# The asymptotic multiplier ideal is an ideal sheaf

Let `X` be a non-singular variety over a field `k` and `L` an `ℝ`-divisor on `X`. The
asymptotic multiplier ideal `𝒥(‖L‖)`, a priori an `𝒪_X`-submodule of the sheaf of rational
functions `K(X)`, is a coherent ideal sheaf of `𝒪_X`: its sections are regular functions, and
on affine opens they are the sections of an ideal sheaf of `X`.

## Main results

* `Mori.RDivisor.asymptoticMultiplierIdeal_exists_idealSheafData`: over every non-empty open `U`
  the sections of `𝒥(‖L‖)` are regular functions on `U`, and there is an ideal sheaf `I` of `X`
  whose ideal on every non-empty affine open `U` is the set of sections of `𝒥(‖L‖)` over `U`.

## Implementation notes

* As for `Intersection.IsMultiplierIdealOn.exists_idealSheafData`, an ideal sheaf of `𝒪_X` is an
  `AlgebraicGeometry.Scheme.IdealSheafData`, quasi-coherent by construction; on the locally
  Noetherian `X` it is coherent, so coherence is not restated.
* [lazarsfeld2004] assumes `𝔈(L) ≠ ∅`. When `𝔈(L) = ∅` the asymptotic multiplier ideal is the
  zero ideal, which is an ideal sheaf as well, so the hypothesis is dropped.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*, §11.1][lazarsfeld2004]
-/

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

private theorem genericPoint_mem_of_nonempty {X : Scheme.{u}} [IsIntegral X] (W : X.Opens)
    [Nonempty W] : genericPoint X ∈ W :=
  ((genericPoint_spec X).mem_open_set_iff W.2).mpr
    (by simpa using (Set.nonempty_coe_sort.mp ‹Nonempty W›))

/-- Rational functions that are locally sections of `𝒪_X` are sections over the union. -/
private theorem exists_section_of_locally {X : Scheme.{u}} [IsIntegral X] (U : X.Opens)
    [Nonempty U] (g : X.functionField)
    (h : ∀ x ∈ U, ∃ (V : X.Opens) (_ : x ∈ V), V ≤ U ∧
      ∃ a : Γ(X, V), ∀ hg : genericPoint X ∈ V, X.presheaf.germ V (genericPoint X) hg a = g) :
    ∃ s : Γ(X, U), ∀ hg : genericPoint X ∈ U, X.presheaf.germ U (genericPoint X) hg s = g := by
  have hgU : genericPoint X ∈ U := genericPoint_mem_of_nonempty U
  choose V hxV hVU a ha using fun i : U => h i i.2
  have hcov : U ≤ iSup V := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
  have hc : TopCat.Presheaf.IsCompatible X.sheaf.obj V a := by
    intro i j
    change (X.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op) (a i) =
      (X.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op) (a j)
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
private theorem mem_ideal_of_locally {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData)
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
    rw [hres, I.map_ideal_basicOpen U f]
    exact ha
  have e : ((X.presheaf.germ (X.basicOpen f) x hxf).hom.comp
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom) =
        (X.presheaf.germ (U : X.Opens) x hx).hom := by
    ext s
    exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (X.basicOpen_le f)) x hxf s
  have := Ideal.mem_map_of_mem (X.presheaf.germ (X.basicOpen f) x hxf).hom hmem
  rwa [Ideal.map_map, e,
    TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE (X.basicOpen_le f)) x hxf b] at this

private theorem mem_range_germToFunctionField_of_mem_closure {X : Scheme.{u}} [IsIntegral X]
    (V : X.Opens) [Nonempty V] {S : Set X.functionField} {g : X.functionField}
    (hg : g ∈ AddSubmonoid.closure S) (hS : ∀ h ∈ S, h ∈ Set.range (X.germToFunctionField V)) :
    g ∈ Set.range (X.germToFunctionField V) := by
  refine AddSubmonoid.closure_induction
    (motive := fun y _ => y ∈ Set.range (X.germToFunctionField V)) hS ?_ ?_ hg
  · exact ⟨0, map_zero _⟩
  · rintro x y _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩

private theorem exists_mem_ideal_germToFunctionField_eq_of_mem_closure {X : Scheme.{u}}
    [IsIntegral X] (W : X.Opens) [Nonempty W] (J : Ideal Γ(X, W)) {S : Set X.functionField}
    {g : X.functionField} (hg : g ∈ AddSubmonoid.closure S)
    (hS : ∀ h ∈ S, ∃ a ∈ J, X.germToFunctionField W a = h) :
    ∃ a ∈ J, X.germToFunctionField W a = g := by
  refine AddSubmonoid.closure_induction
    (motive := fun y _ => ∃ a ∈ J, X.germToFunctionField W a = y) hS ?_ ?_ hg
  · exact ⟨0, Ideal.zero_mem _, map_zero _⟩
  · rintro x y _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, Ideal.add_mem _ ha hb, map_add _ _ _⟩

private theorem germToFunctionField_mem_closure_of_mem_iSup {X : Scheme.{u}} [IsIntegral X]
    {ι : Type*} (I : ι → X.IdealSheafData) (U : X.affineOpens) [Nonempty (U : X.Opens)]
    {S : Set X.functionField} {b : Γ(X, (U : X.Opens))} (hb : b ∈ (⨆ t, I t).ideal U)
    (hS : ∀ t, ∀ c ∈ (I t).ideal U, X.germToFunctionField (U : X.Opens) c ∈ S) :
    X.germToFunctionField (U : X.Opens) b ∈ AddSubmonoid.closure S := by
  rw [Scheme.IdealSheafData.ideal_iSup, iSup_apply] at hb
  refine Submodule.iSup_induction (p := fun t => (I t).ideal U)
    (motive := fun a => X.germToFunctionField (U : X.Opens) a ∈ AddSubmonoid.closure S)
    hb (fun t c hc => AddSubmonoid.subset_closure (hS t c hc)) ?_ ?_
  · rw [map_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

private theorem asymptoticMultiplierIdeal_subset_range_of_generators {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (sX : X ⟶ Spec (.of k)) (L : RDivisor X)
    (hgen : ∀ (V : X.Opens) [Nonempty V], ∀ h : X.functionField,
      (∃ D ∈ rationalLinearSystemOver sX L, ∃ Dc : MMP.Intersection.RCartierDivisor X,
        MMP.Intersection.IsWeilRDivisorOf Dc D ∧ ∃ J : X.Opens → Set X.functionField,
          MMP.Intersection.IsMultiplierIdeal sX Dc J ∧ h ∈ J V) →
        h ∈ Set.range (X.germToFunctionField V))
    (U : X.Opens) [Nonempty U] :
    L.asymptoticMultiplierIdeal sX U ⊆ Set.range (X.germToFunctionField U) := by
  rintro g ⟨-, hloc⟩
  obtain ⟨s, hs⟩ := exists_section_of_locally U g (fun x hx => by
    obtain ⟨V, hxV, hVU, hgV⟩ := hloc x hx
    haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
    obtain ⟨a, ha⟩ := mem_range_germToFunctionField_of_mem_closure V hgV (hgen V)
    exact ⟨V, hxV, hVU, a, fun _ => ha⟩)
  exact ⟨s, hs _⟩

/-- **The asymptotic multiplier ideal is an ideal sheaf** (Lazarsfeld §11.1). Let `X` be a
non-singular variety over `k` with structure morphism `sX` and `L` an `ℝ`-divisor on `X`. Over
every non-empty open `U` the sections of `𝒥(‖L‖)` are regular functions on `U`, and there is an
ideal sheaf `I` of `X` whose ideal on each non-empty affine open `U` is exactly the set of
sections of `𝒥(‖L‖)` over `U`. -/
@[mmp "lem_ami_asymptotic_computed"]
public theorem asymptoticMultiplierIdeal_exists_idealSheafData {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} (hX : IsVariety k sX) (hsm : IsSmoothScheme sX) (L : RDivisor X) :
    (∀ (U : X.Opens) [Nonempty U],
      L.asymptoticMultiplierIdeal sX U ⊆ Set.range (X.germToFunctionField U)) ∧
    ∃ I : X.IdealSheafData, ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
      L.asymptoticMultiplierIdeal sX U =
        X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)) := by
  classical
  let T : Type u := {t : RDivisor X × MMP.Intersection.RCartierDivisor X ×
      (X.Opens → Set X.functionField) //
    t.1 ∈ rationalLinearSystemOver sX L ∧ MMP.Intersection.IsWeilRDivisorOf t.2.1 t.1 ∧
      MMP.Intersection.IsMultiplierIdeal sX t.2.1 t.2.2}
  have hIex : ∀ t : T,
      (∀ (U : X.Opens) [Nonempty U], t.1.2.2 U ⊆ Set.range (X.germToFunctionField U)) ∧
      ∃ I : X.IdealSheafData, ∀ (U : X.affineOpens) [Nonempty (U : X.Opens)],
        t.1.2.2 U = X.germToFunctionField (U : X.Opens) '' (I.ideal U : Set Γ(X, U)) := by
    intro t
    obtain ⟨X', μ, hμ⟩ := t.2.2.2
    exact MMP.Intersection.IsMultiplierIdealOn.exists_idealSheafData hX hsm t.2.2.1
      t.2.1.1 hμ
  choose I hI using fun t => (hIex t).2
  have hreg := fun t => (hIex t).1
  have hS : ∀ (V : X.Opens) (h : X.functionField),
      (∃ D ∈ rationalLinearSystemOver sX L, ∃ Dc : MMP.Intersection.RCartierDivisor X,
        MMP.Intersection.IsWeilRDivisorOf Dc D ∧ ∃ J : X.Opens → Set X.functionField,
          MMP.Intersection.IsMultiplierIdeal sX Dc J ∧ h ∈ J V) ↔ ∃ t : T, h ∈ t.1.2.2 V := by
    intro V h
    exact ⟨fun ⟨D, hD, Dc, hw, J, hJ, hh⟩ => ⟨⟨(D, Dc, J), hD, hw, hJ⟩, hh⟩,
      fun ⟨t, hh⟩ => ⟨t.1.1, t.2.1, t.1.2.1, t.2.2.1, t.1.2.2, t.2.2.2, hh⟩⟩
  refine ⟨asymptoticMultiplierIdeal_subset_range_of_generators sX L fun V _ h hh => ?_,
    ⨆ t : T, I t, ?_⟩
  · obtain ⟨t, ht⟩ := (hS V h).mp hh
    exact hreg t V ht
  · intro U _
    ext g
    constructor
    · rintro ⟨-, hloc⟩
      have hloc2 : ∀ x (hx : x ∈ (U : X.Opens)), ∃ f : Γ(X, (U : X.Opens)),
          ∃ _ : x ∈ X.basicOpen f, ∃ a ∈ (⨆ t : T, I t).ideal (X.affineBasicOpen f),
            ∀ hg : genericPoint X ∈ X.basicOpen f,
              X.presheaf.germ (X.basicOpen f) (genericPoint X) hg a = g := by
        intro x hx
        obtain ⟨V, hxV, hVU, hgV⟩ := hloc x hx
        obtain ⟨f, hfV, hxf⟩ := U.2.exists_basicOpen_le (V := V) ⟨x, hxV⟩ hx
        haveI : Nonempty (X.basicOpen f) := ⟨⟨x, hxf⟩⟩
        haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
        have hne : X.basicOpen f ≠ ⊥ := fun h => by
          rw [h] at hxf
          exact hxf
        obtain ⟨a, ha, hga⟩ := exists_mem_ideal_germToFunctionField_eq_of_mem_closure
          (X.basicOpen f) ((⨆ t : T, I t).ideal (X.affineBasicOpen f)) hgV fun h hh => by
          obtain ⟨t, ht⟩ := (hS V h).mp hh
          have ht' := t.2.2.2.subset_of_le_of_ne_bot hfV hne ht
          have hIt := @hI t (X.affineBasicOpen f) ⟨⟨x, hxf⟩⟩
          have ht'' : h ∈ (↑t : RDivisor X × MMP.Intersection.RCartierDivisor X ×
              (X.Opens → Set X.functionField)).2.2 ((X.affineBasicOpen f : X.affineOpens) :
                X.Opens) := ht'
          rw [hIt] at ht''
          obtain ⟨a, ha, hah⟩ := ht''
          exact ⟨a, Scheme.IdealSheafData.ideal_mono (le_iSup I t) _ ha, hah⟩
        exact ⟨f, hxf, a, ha, fun _ => hga⟩
      choose f hxf a ha hga using hloc2
      obtain ⟨s, hs⟩ := exists_section_of_locally (U : X.Opens) g (fun x hx =>
        ⟨X.basicOpen (f x hx), hxf x hx, X.basicOpen_le _, a x hx, hga x hx⟩)
      refine ⟨s, mem_ideal_of_locally _ U s fun x hx =>
        ⟨f x hx, hxf x hx, a x hx, ha x hx, fun hg hgU => ?_⟩, hs _⟩
      rw [hga x hx hg, hs hgU]
    · rintro ⟨b, hb, rfl⟩
      have hcl := germToFunctionField_mem_closure_of_mem_iSup (fun t : T => I t) U
        (S := {h | ∃ D ∈ rationalLinearSystemOver sX L, ∃ Dc : MMP.Intersection.RCartierDivisor X,
          MMP.Intersection.IsWeilRDivisorOf Dc D ∧ ∃ J : X.Opens → Set X.functionField,
            MMP.Intersection.IsMultiplierIdeal sX Dc J ∧ h ∈ J (U : X.Opens)}) hb
        fun t c hc => (hS _ _).mpr ⟨t, by rw [hI t U]; exact ⟨c, hc, rfl⟩⟩
      refine ⟨fun hU => ?_, fun x hx => ⟨U, hx, le_rfl, hcl⟩⟩
      obtain ⟨⟨y, hy⟩⟩ := ‹Nonempty (U : X.Opens)›
      rw [hU] at hy
      exact absurd hy (by simp)

end RDivisor

end MMP.Mori
