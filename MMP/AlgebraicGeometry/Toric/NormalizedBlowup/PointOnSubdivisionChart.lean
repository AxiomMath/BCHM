module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.Fan.LinearitySubdivision
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.Charts
public import MMP.Analysis.Convex.Fan.LinearityCone
public import MMP.AlgebraicGeometry.Toric.PointClosedOrbit
public import MMP.AlgebraicGeometry.Toric.FaceOpen

/-!
# Every point of a toric normalized blow-up lies on the closed orbit of a subdivision chart

Let `σ ⊆ N_ℝ` be a cone, `A ⊆ P_σ` a finite nonempty set of lattice points and
`π : X_{σ,A} → X_σ` the normalized blow-up of `X_σ` along the monomial ideal `I_A`. Every point
`s ∈ X_{σ,A}` lies in the image of an open immersion `j : X_τ → X_{σ,A}`, for a cone `τ` of the
linearity subdivision `Σ_A`, with `π ∘ j` the toric morphism `X_τ → X_σ` of the identity of `N`,
and `s = j(t)` for a point `t` of the closed orbit `V(𝔪_τ) ⊆ X_τ`.

The point `s` lies in a chart `U_a ≅ X_{σ_a}` of `X_{σ,A}`; its preimage in `X_{σ_a}` lies on the
closed orbit of a face `τ = σ_a ∩ m^⊥`, which belongs to `Σ_A`, and `X_τ → X_{σ_a}` is an open
immersion.

## Main results

* `exists_mem_linearitySubdivision_isOpenImmersion_of_normalizedBlowUp`: the cone `τ ∈ Σ_A`,
  the open immersion `j` and the point `t ∈ V(𝔪_τ)` with `j(t) = s`.

## Implementation notes

The setting is that of
`PointedCone.IsRationalPolyhedral.exists_opens_iso_affineToricVariety_of_normalizedBlowUp`:
`N` is a free `ℤ`-module of finite rank perfectly paired with `M` by `p`, the reals are replaced
by a linearly ordered field `𝕜`, a cone is a salient rational polyhedral pointed cone, the base
field `k` is arbitrary, and the ideal sheaf `I_A` is `Scheme.IdealSheafData.ofIdealTop` of the
monomial ideal `monomialIdeal k P_σ A`, transported along `Scheme.ΓSpecIso`. The normalized
blow-up needs the finiteness condition `hI`, a proposition.

The toric morphism `X_τ → X_σ` of the identity needs `τ ⊆ σ`; this is part of the conclusion
(it holds for every member of `Σ_A`). The closed orbit `V(𝔪_τ)` is the zero locus of
`orbitIdeal k 𝕜 p τ τ` in `X_τ = Spec k[P_τ]`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73], §I.2
* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry TensorProduct

public section

namespace MMP

/-- The face `σ ∩ m^⊥` of a pointed cone `σ`, as a pointed cone. -/
private def faceConeAux {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup N] [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (m : M) :
    _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N) where
  carrier := (σ : Set (𝕜 ⊗[ℤ] N)) ∩
    {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0}
  add_mem' := fun {a b} ha hb => ⟨σ.add_mem ha.1 hb.1, by
    have h1 : pairingBaseChange 𝕜 p.flip a ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0 := ha.2
    have h2 : pairingBaseChange 𝕜 p.flip b ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0 := hb.2
    change pairingBaseChange 𝕜 p.flip (a + b) ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0
    rw [map_add, LinearMap.add_apply, h1, h2, add_zero]⟩
  zero_mem' := ⟨σ.zero_mem, by
    change pairingBaseChange 𝕜 p.flip 0 ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0
    rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := fun r a ha => ⟨Submodule.smul_mem σ r ha.1, by
    have h1 : pairingBaseChange 𝕜 p.flip a ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0 := ha.2
    change pairingBaseChange 𝕜 p.flip ((r : 𝕜) • a) ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0
    rw [map_smul, LinearMap.smul_apply, h1, smul_zero]⟩

private theorem moduleFiniteOfPerfPair {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] : Module.Finite ℤ M :=
  Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm

/-- The composite of the toric morphisms of the identity along `τ ⊆ σ' ⊆ σ` is the toric morphism
of the identity along `τ ⊆ σ`. -/
private theorem toricMorphism_id_comp_id {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (k : Type*) [CommRing k] {τ σ' σ : Set (𝕜 ⊗[ℤ] N)}
    (h1 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) τ σ')
    (h2 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) σ' σ)
    (h3 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) τ σ) :
    toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) h1 ≫
      toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) h2 =
    toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) h3 := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 2
  ext x
  simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_id]

private theorem exists_aux {k 𝕜 M N : Type*} [Field k] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (A : Finset M) (hA : A.Nonempty) {a : M} (ha : a ∈ A)
    (S : Set (𝕜 ⊗[ℤ] N)) (σc : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N))
    (hσc : PointedCone.IsRationalPolyhedral σc) (hc : (σc : Set (𝕜 ⊗[ℤ] N)) = S)
    (hcar : S = {u | u ∈ σ ∧
      pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] a) u = orderFunction 𝕜 p A hA u})
    (hSσ : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) S (σ : Set (𝕜 ⊗[ℤ] N)))
    {Z : Scheme} (π : Z ⟶ affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (g : affineToricVariety k 𝕜 p S ⟶ Z) [IsOpenImmersion g]
    (hg : g ≫ π = toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
      (fun _ _ ↦ rfl) hSσ)
    (s : Z) (hs : s ∈ Set.range g.base) :
    ∃ τ ∈ linearitySubdivision 𝕜 p σ A hA,
      ∃ (hτσ : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜)
          (τ : Set (𝕜 ⊗[ℤ] N)) (σ : Set (𝕜 ⊗[ℤ] N)))
        (j : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) ⟶ Z),
        IsOpenImmersion j ∧
        j ≫ π =
          toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) hτσ ∧
        ∃ t : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)),
          t ∈ PrimeSpectrum.zeroLocus (orbitIdeal k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))
            (τ : Set (𝕜 ⊗[ℤ] N)) : Set (supportedSubalgebra k
              (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))) ∧
          j.base t = s := by
  subst hc
  obtain ⟨s', rfl⟩ := hs
  obtain ⟨m, hm, t, ht, hteq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_zeroLocus_orbitIdeal_toricMorphism_base_eq
      (k := k) p hσc s'
  have hopen := (PointedCone.IsRationalPolyhedral.isOpenImmersion_toricMorphism_and_range_eq_basicOpen
    (k := k) p hσc hm).1
  let τ := faceConeAux p σc m
  have hτ : (τ : Set (𝕜 ⊗[ℤ] N)) = (σc : Set (𝕜 ⊗[ℤ] N)) ∩
      {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0} := rfl
  have hface : PointedCone.IsExposedFaceOf p τ σc := ⟨(1 : 𝕜) ⊗ₜ[ℤ] m, hm, hτ⟩
  have h1 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) (τ : Set (𝕜 ⊗[ℤ] N))
      (σc : Set (𝕜 ⊗[ℤ] N)) := fun u hu => by rw [LinearMap.baseChange_id]; exact hu.1
  have h3 : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜) (τ : Set (𝕜 ⊗[ℤ] N))
      (σ : Set (𝕜 ⊗[ℤ] N)) := fun u hu => by
    rw [LinearMap.baseChange_id]
    have := hSσ (h1 hu)
    simpa using this
  let j1 := toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) h1
  haveI : IsOpenImmersion j1 := hopen
  refine ⟨τ, ⟨a, ha, σc, ?_, hface⟩, h3, j1 ≫ g, inferInstance, ?_, t, ht, ?_⟩
  · rw [← hcar]
  · rw [Category.assoc, hg]
    exact toricMorphism_id_comp_id p k h1 hSσ h3
  · show g.base (j1.base t) = g.base s'
    rw [show j1.base t = s' from hteq]

private theorem mem_range_iso_comp_ι {X Z : Scheme} (V : Z.Opens) (e : X ≅ V.toScheme)
    {s : Z} (hs : s ∈ V) : s ∈ Set.range ((e.hom ≫ V.ι).base) := by
  refine ⟨e.inv.base ⟨s, hs⟩, ?_⟩
  have h1 : e.hom.base (e.inv.base ⟨s, hs⟩) = ⟨s, hs⟩ := by
    have := congrArg (fun f => f.base ⟨s, hs⟩) e.inv_hom_id
    exact this
  show V.ι.base (e.hom.base (e.inv.base ⟨s, hs⟩)) = s
  rw [h1]; rfl

private theorem exists_aux₂ {k 𝕜 M N : Type*} [Field k] [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    {Z : Scheme} (π : Z ⟶ affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (U : A → Z.Opens)
    (ι : ∀ a : A, affineToricVariety k 𝕜 p
      {u | u ∈ σ ∧ pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] (a : M)) u = orderFunction 𝕜 p A hA u} ≅
        (U a).toScheme)
    (hcov : ⨆ a, U a = ⊤)
    (hπ : ∀ a : A, (ι a).hom ≫ (U a).ι ≫ π =
        toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl)
          (σ := {u | u ∈ σ ∧
            pairingBaseChange 𝕜 p ((1 : 𝕜) ⊗ₜ[ℤ] (a : M)) u = orderFunction 𝕜 p A hA u})
          (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
          (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1))
    (s : Z) :
    ∃ τ ∈ linearitySubdivision 𝕜 p σ A hA,
      ∃ (hτσ : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜)
          (τ : Set (𝕜 ⊗[ℤ] N)) (σ : Set (𝕜 ⊗[ℤ] N)))
        (j : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) ⟶ Z),
        IsOpenImmersion j ∧
        j ≫ π =
          toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) hτσ ∧
        ∃ t : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)),
          t ∈ PrimeSpectrum.zeroLocus (orbitIdeal k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))
            (τ : Set (𝕜 ⊗[ℤ] N)) : Set (supportedSubalgebra k
              (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))) ∧
          j.base t = s := by
  have hs : s ∈ (⨆ a, U a : Z.Opens) := by
    rw [hcov]; trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 hs
  obtain ⟨σc, hc, hσc, -⟩ := PointedCone.IsRationalPolyhedral.exists_linearityCone (R := ℤ)
    (𝕜 := 𝕜) (M := M) (N := N) p hσ hσs A hA (a := (a : M)) a.2
  exact exists_aux (σ := σ) p A hA a.2 _ σc hσc hc rfl
    (fun u hu ↦ by rw [LinearMap.baseChange_id]; exact hu.1)
    π ((ι a).hom ≫ (U a).ι) (by rw [Category.assoc]; exact hπ a)
    s (mem_range_iso_comp_ι (U a) (ι a) ha)

/-- **Every point of a toric normalized blow-up lies on the closed orbit of a subdivision
chart.** Let `k` be a field, `σ ⊆ 𝕜 ⊗[ℤ] N` a salient rational polyhedral cone, `A ⊆ P_σ` finite
and nonempty, and `π : X_{σ,A} ⟶ X_σ` the normalized blow-up along the monomial ideal `I_A`. For
every point `s ∈ X_{σ,A}` there are a cone `τ ⊆ σ` of the linearity subdivision `Σ_A`, an open
immersion `j : X_τ ⟶ X_{σ,A}` with `j ≫ π` the toric morphism of `id_N`, and a point
`t ∈ V(𝔪_τ)` with `j t = s`. -/
@[mmp "lem_tsr_ak_upstairs_chart_point_cone"]
public theorem
    PointedCone.IsRationalPolyhedral.exists_mem_linearitySubdivision_isOpenImmersion_of_normalizedBlowUp
    {k 𝕜 M N : Type*} [Field k] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (A : Finset M) (hA : A.Nonempty)
    (hAσ : (A : Set M) ⊆ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hI : ∀ U : (blowUp (Scheme.IdealSheafData.ofIdealTop
        (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
          (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv.hom
          (monomialIdeal k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) (A : Set M))))).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    (s : Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI) :
    ∃ τ ∈ linearitySubdivision 𝕜 p σ A hA,
      ∃ (hτσ : Set.MapsTo ((LinearMap.id : N →ₗ[ℤ] N).baseChange 𝕜)
          (τ : Set (𝕜 ⊗[ℤ] N)) (σ : Set (𝕜 ⊗[ℤ] N)))
        (j : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) ⟶
          Stacks.AlgebraicGeometry.Normalization.normalizationScheme _ hI),
        IsOpenImmersion j ∧
        j ≫ normalizedBlowUp _ hI =
          toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ ↦ rfl) hτσ ∧
        ∃ t : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)),
          t ∈ PrimeSpectrum.zeroLocus (orbitIdeal k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))
            (τ : Set (𝕜 ⊗[ℤ] N)) : Set (supportedSubalgebra k
              (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N))))) ∧
          j.base t = s := by
  haveI : Module.Finite ℤ M := moduleFiniteOfPerfPair p
  obtain ⟨U, ι, hcov, hπ, -, -⟩ :=
    PointedCone.IsRationalPolyhedral.exists_opens_iso_affineToricVariety_of_normalizedBlowUp
      p hσ hσs A hA hAσ hI
  exact exists_aux₂ p hσ hσs A hA (normalizedBlowUp _ hI) U ι hcov hπ s

end MMP

end
