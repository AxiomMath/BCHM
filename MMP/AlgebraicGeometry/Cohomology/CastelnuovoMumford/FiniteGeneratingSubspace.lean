module
public import MMP.AlgebraicGeometry.Divisor.LinearSeries

/-!
# A finite-dimensional generating space of sections

Let `k` be a field and `X` a quasi-compact, non-empty `k`-scheme. If `B` is an invertible
`𝒪_X`-module that is globally generated, then finitely many global sections already generate `B`:
there is a finite-dimensional subspace `V ⊆ H⁰(X, B)` whose evaluation map `V ⊗_k 𝒪_X ⟶ B` is
surjective. Each point `x` has a global section generating the stalk `B_x`, hence generating `B` on
a neighbourhood of `x`, and by quasi-compactness finitely many such neighbourhoods cover `X`.

## Main results

* `IsGloballyGenerated.exists_linearSeries_epi_eval`: a globally generated invertible module on a
  non-empty quasi-compact `k`-scheme has a linear series `V` with `V ⊗_k 𝒪_X ⟶ B` an epimorphism.

## Implementation notes

A subspace `V` is encoded as a `LinearSeries`, a non-zero finite-dimensional subspace of
`H⁰(X, B)`, and surjectivity of the evaluation map `LinearSeries.eval` is `Epi` in the abelian
category `X.Modules`. Since a linear series is non-zero, `X` is assumed non-empty; on the empty
scheme the zero subspace has a surjective evaluation map. The proof of Theorem 1.8.5 of
[lazarsfeld2004] gives this argument for `X` of finite type over `ℂ`; it uses only the
quasi-compactness of `X`, and works over an arbitrary field `k`.

## References

* [R. Lazarsfeld, *Positivity in Algebraic Geometry I*][lazarsfeld2004], proof of Thm. 1.8.5
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Intersection

open scoped Stacks.ModuleStalk

/-- A morphism of `𝒪_X`-modules which lifts sections locally is an epimorphism. -/
private theorem epi_of_local_lifts {X : Scheme.{u}} {M N : X.Modules} (φ : M ⟶ N)
    (H : ∀ (W : X.Opens) (s : Γ(N, W)) (x : X), x ∈ W → ∃ (W' : X.Opens) (hW' : W' ≤ W),
      x ∈ W' ∧ ∃ z : Γ(M, W'), (Scheme.Modules.Hom.app φ W') z =
        N.val.map (homOfLE hW').op s) : Epi φ := by
  have : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((SheafOfModules.toSheaf X.ringCatSheaf).map φ).hom := by
    refine (TopCat.Presheaf.isLocallySurjective_iff _).2 fun W s x hx => ?_
    obtain ⟨W', hW', hxW', z, hz⟩ := H W s x hx
    exact ⟨W', hW', ⟨z, hz⟩, hxW'⟩
  exact (SheafOfModules.toSheaf X.ringCatSheaf).epi_of_epi_map (Sheaf.epi_of_isLocallySurjective _)

/-- A globally generated invertible `𝒪_X`-module `L` has, for every point `x`, a global section
whose nonvanishing locus contains `x`. -/
private theorem exists_mem_nonvanishingLocus {X : Scheme.{u}}
    {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] (hL : IsGloballyGenerated L) (x : X) :
    ∃ σ : Γ(L, ⊤), x ∈ Stacks.Ample.nonvanishingLocus L σ := by
  by_contra hx
  push Not at hx
  have hm (σ : Γ(L, ⊤)) : (L.presheaf.Γgerm x).hom σ ∈ Stacks.ModuleStalk.maximalSmul L x := by
    simpa [Stacks.Ample.mem_nonvanishingLocus_iff] using hx σ
  obtain ⟨w, hw⟩ := Stacks.SectionProduct.exists_notMem_maximalSmul L x
  obtain ⟨U, hU, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (C := Ab.{u}) L.presheaf w
  obtain ⟨W, hWU, hxW, n, s, r, heq⟩ := hL x trivial U hU t
  apply hw
  rw [← TopCat.Presheaf.germ_res_apply (C := Ab.{u}) L.presheaf (homOfLE hWU) x hxW t, heq,
    map_sum]
  refine Submodule.sum_mem _ fun i _ => Stacks.ModuleStalk.germ_smul L x W hxW _ _ ▸
    Submodule.smul_mem _ _ ?_
  rw [TopCat.Presheaf.germ_res_apply (C := Ab.{u}) L.presheaf (homOfLE (le_top : W ≤ ⊤)) x hxW]
  exact hm (s i)

/-- The value over `W` of a section of `M`, as an element of `Γ(M, W)`. -/
private abbrev secOver {X : Scheme.{u}} {M : X.Modules} (e : M.sections) (W : X.Opens) :
    Γ(M, W) :=
  e.1 (Opposite.op W)

/-- A morphism `φ : M ⟶ B` is an epimorphism as soon as, near every point, every section of `B`
is a combination of the images of finitely many given sections of `M`. -/
private theorem epi_of_local_combination {X : Scheme.{u}} {M B : X.Modules} (φ : M ⟶ B)
    {I : Type u} [Fintype I] (e : I → M.sections)
    (H : ∀ (W : X.Opens) (s : Γ(B, W)) (x : X), x ∈ W → ∃ (W' : X.Opens) (hW' : W' ≤ W),
      x ∈ W' ∧ ∃ c : I → Γ(X, W'),
        B.val.map (homOfLE hW').op s =
          ∑ i, c i • Scheme.Modules.Hom.app φ W' (secOver (e i) W')) :
    Epi φ := by
  refine epi_of_local_lifts _ fun W s x hx => ?_
  obtain ⟨W', hW', hxW', c, hc⟩ := H W s x hx
  refine ⟨W', hW', hxW', ∑ i, c i • secOver (e i) W', ?_⟩
  rw [hc, map_sum]
  exact Finset.sum_congr rfl fun i _ => Scheme.Modules.Hom.app_smul φ _ _

/-- The morphism from a free module given by sections is an epimorphism as soon as, near every
point, every section is a linear combination of the given sections. -/
private theorem epi_freeHomEquiv_symm_of_local_combination {X : Scheme.{u}} {B : X.Modules}
    {I : Type u} [Fintype I] (t : I → B.sections)
    (H : ∀ (W : X.Opens) (s : Γ(B, W)) (x : X), x ∈ W → ∃ (W' : X.Opens) (hW' : W' ≤ W),
      x ∈ W' ∧ ∃ c : I → Γ(X, W'),
        B.val.map (homOfLE hW').op s = ∑ i, c i • secOver (t i) W') :
    Epi (B.freeHomEquiv.symm t) := by
  refine epi_of_local_combination (B.freeHomEquiv.symm t) SheafOfModules.freeSection
    fun W s x hx => ?_
  obtain ⟨W', hW', hxW', c, hc⟩ := H W s x hx
  refine ⟨W', hW', hxW', c, ?_⟩
  rw [hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact (congrArg (fun s : B.sections => secOver s W')
    (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection t i)).symm

/-- Restriction of a `k`-linear combination of global sections to an open `W`: the coefficients
act through `k ⟶ Γ(X, 𝒪_X) ⟶ Γ(W, 𝒪_X)`. -/
private theorem res_sum_smul {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {B : X.Modules} {J : Type*} (s : Finset J) (c : J → k) (v : J → H0 k B) (W : X.Opens) :
    H0.res (∑ j ∈ s, c j • v j) W =
      ∑ j ∈ s, (X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (structureRingHom k (c j)) •
        H0.res (v j) W := by
  let r : H0 k B →+ Γ(B, W) :=
    { toFun := fun v => H0.res v W
      map_zero' := map_zero (B.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
      map_add' := fun x y => map_add (B.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom
        (x : Γ(B, ⊤)) y }
  have hr : ∀ v, r v = H0.res v W := fun _ => rfl
  rw [← hr, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr]
  exact Scheme.Modules.map_smul B (homOfLE (le_top : W ≤ ⊤)) (structureRingHom k (c j)) (v j)

/-- **A finite-dimensional generating space of sections.** On a non-empty quasi-compact `k`-scheme
`X`, a globally generated invertible `𝒪_X`-module `B` admits a finite-dimensional non-zero subspace
`V ⊆ H⁰(X, B)` whose evaluation map `V ⊗_k 𝒪_X ⟶ B` is surjective. -/
@[mmp "lem_wpos_finite_generating_subspace"]
public theorem IsGloballyGenerated.exists_linearSeries_epi_eval (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [CompactSpace X] [Nonempty X]
    {B : X.Modules} [Stacks.Ample.IsInvertibleModule X B] (hB : IsGloballyGenerated B) :
    ∃ V : LinearSeries k B, Epi V.eval := by
  classical
  choose σ hσ using fun x : X => exists_mem_nonvanishingLocus hB x
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X => (Stacks.NonvanishingOpen.nonvanishingOpen X B (σ x) : Set X))
    (fun x => (Stacks.NonvanishingOpen.nonvanishingOpen X B (σ x)).isOpen)
    (fun x _ => Set.mem_iUnion.2 ⟨x,
      (Stacks.NonvanishingOpen.mem_nonvanishingOpen X B (σ x) x).2 (hσ x)⟩)
  have hcov : ∀ x : X, ∃ i ∈ T, x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X B (σ i) := by
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hT (Set.mem_univ x))
    obtain ⟨hiT, hxi⟩ := Set.mem_iUnion.1 hi
    exact ⟨i, hiT, hxi⟩
  let S : Submodule k (H0 k B) :=
    Submodule.span k ((fun x : X => (show H0 k B from σ x)) '' (T : Set X))
  haveI : FiniteDimensional k S :=
    FiniteDimensional.span_of_finite k ((T.finite_toSet).image _)
  have hσS : ∀ i ∈ T, (show H0 k B from σ i) ∈ S := fun i hi =>
    Submodule.subset_span ⟨i, hi, rfl⟩
  have hne : S ≠ ⊥ := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨i, hiT, hxi⟩ := hcov x₀
    intro hbot
    have h0 : σ i = 0 := by
      have := hσS i hiT
      rw [hbot] at this
      exact (Submodule.mem_bot (R := k) (M := H0 k B)).1 this
    exact Stacks.Ample.Γgerm_ne_zero_of_mem_nonvanishingLocus
      ((Stacks.NonvanishingOpen.mem_nonvanishingOpen X B (σ i) x₀).1 hxi)
      (by rw [h0]; exact map_zero _)
  refine ⟨⟨S, inferInstance, hne⟩, ?_⟩
  refine epi_freeHomEquiv_symm_of_local_combination _ fun W s x hx => ?_
  obtain ⟨i, hiT, hxi⟩ := hcov x
  obtain ⟨a, ha, -⟩ := Stacks.NonvanishingSpelling.existsUnique_smul_eq X B (σ i)
    (inf_le_right : W ⊓ Stacks.NonvanishingOpen.nonvanishingOpen X B (σ i) ≤ _)
    (B.val.map (homOfLE (inf_le_left : W ⊓ Stacks.NonvanishingOpen.nonvanishingOpen X B (σ i) ≤
      W)).op s)
  let b := Module.Free.chooseBasis k S
  let v : S := ⟨show H0 k B from σ i, hσS i hiT⟩
  have hv : (show H0 k B from σ i) = ∑ j, b.repr v j • (b j : H0 k B) := by
    have := congrArg (Subtype.val : S → H0 k B) (b.sum_repr v)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  refine ⟨W ⊓ Stacks.NonvanishingOpen.nonvanishingOpen X B (σ i), inf_le_left, ⟨hx, hxi⟩,
    fun j => a * (X.presheaf.map (homOfLE (le_top : W ⊓
      Stacks.NonvanishingOpen.nonvanishingOpen X B (σ i) ≤ ⊤)).op).hom
        (structureRingHom k (b.repr v j)), ?_⟩
  refine ha.symm.trans ?_
  have hres := res_sum_smul (Finset.univ : Finset (Module.Free.ChooseBasisIndex k S))
    (fun j => b.repr v j) (fun j => (b j : H0 k B))
    (W ⊓ Stacks.NonvanishingOpen.nonvanishingOpen X B (σ i))
  rw [← hv] at hres
  change a • H0.res (show H0 k B from σ i) _ = _
  rw [hres, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_smul _ _ _).symm

end MMP.Intersection
