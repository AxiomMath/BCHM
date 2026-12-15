module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Geometrically.ReducedPerfectField

/-!
# Geometric integrality is a birational property

Let `K` be a perfect field (for instance a field of characteristic zero), `Y` an integral scheme
over `K`, `Z` a geometrically integral scheme over `K`, and `h : Y ⟶ Z` a morphism over `K`
which restricts to an isomorphism `h ⁻¹ᵁ O ≅ O` over a non-empty open subset `O ⊆ Z`. Then `Y`
is geometrically integral over `K`.

For a field extension `K' / K` the base change `Y_{K'}` is reduced, as `Y` is reduced and `K` is
perfect. The projection `Y_{K'} ⟶ Y` is flat, so generalizations lift along it and every
generic point of an irreducible component of `Y_{K'}` lies over the generic point of `Y`, hence
in the open `(h ⁻¹ᵁ O)_{K'} ≅ O_{K'}`. The latter is a non-empty open subscheme of the integral
scheme `Z_{K'}`, hence irreducible, and therefore `Y_{K'}` has a single irreducible component.

## Main results

* `AlgebraicGeometry.geometricallyIntegral_of_isIso_morphismRestrict`: the statement above.

## Implementation notes

The source assumes `K` of characteristic zero and `Y`, `Z` integral of finite type over `K`.
Characteristic zero is used only through the reducedness of `Y_{K'}`, which holds over any
perfect field, so the statement is made under `[PerfectField K]`; a field of characteristic
zero is perfect. Neither finiteness hypothesis is used by the argument, and the integrality of
`Z` follows from its geometric integrality (base change along the identity of `Spec K`), so
these hypotheses are omitted. Geometric integrality over `K` is Mathlib's
`AlgebraicGeometry.GeometricallyIntegral` of the structure morphism to `Spec K`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

open Topology

/-- The preimage of a nonempty open set under a generalizing map to a space with a generic point
is dense. -/
private theorem dense_preimage_of_generalizing {P Y : Type*} [TopologicalSpace P]
    [TopologicalSpace Y] {f : P → Y} (hf : GeneralizingMap f) {ξ : Y}
    (hξ : IsGenericPoint ξ Set.univ) {U : Set Y} (hU : IsOpen U) (hne : U.Nonempty) :
    Dense (f ⁻¹' U) := by
  intro x
  rw [mem_closure_iff]
  intro V hV hxV
  have hξU : ξ ∈ U := (hξ.mem_open_set_iff hU).2 (by simpa using hne)
  obtain ⟨x', hx', hfx'⟩ := hf (hξ.specializes (Set.mem_univ (f x)))
  exact ⟨x', hx'.mem_open hV hxV, by simpa [hfx'] using hξU⟩

/-- Over a base change square `P = Y ×_Z Q`, where `h` is an isomorphism over a nonempty open
`O ⊆ Z`, the open `fst ⁻¹ (h ⁻¹ O)` of `P` is the image of a section over `π ⁻¹ O ⊆ Q`. -/
private theorem exists_section_range_eq {P Q Y Z : Scheme.{u}} {fst : P ⟶ Y} {h' : P ⟶ Q}
    {h : Y ⟶ Z} {π : Q ⟶ Z} (hP : IsPullback fst h' h π) (O : Z.Opens) [IsIso (h ∣_ O)] :
    ∃ g : (π ⁻¹ᵁ O).toScheme ⟶ P, Set.range g = (h' ⁻¹ᵁ (π ⁻¹ᵁ O) : P.Opens) := by
  have hw : (h ∣_ O) ≫ O.ι = (h ⁻¹ᵁ O).ι ≫ h := (isPullback_morphismRestrict h O).w
  have hw' : (π ∣_ O) ≫ O.ι = (π ⁻¹ᵁ O).ι ≫ π := (isPullback_morphismRestrict π O).w
  let σ : (π ⁻¹ᵁ O).toScheme ⟶ P :=
    hP.lift ((π ∣_ O) ≫ inv (h ∣_ O) ≫ (h ⁻¹ᵁ O).ι) (π ⁻¹ᵁ O).ι (by
      rw [Category.assoc, Category.assoc, ← hw, IsIso.inv_hom_id_assoc]
      exact hw')
  have hσ₁ : σ ≫ fst = (π ∣_ O) ≫ inv (h ∣_ O) ≫ (h ⁻¹ᵁ O).ι := hP.lift_fst _ _ _
  have hσ₂ : σ ≫ h' = (π ⁻¹ᵁ O).ι := hP.lift_snd _ _ _
  refine ⟨σ, ?_⟩
  have hmem : ∀ x : P, h'.base x ∈ (π ⁻¹ᵁ O : Q.Opens) ↔ fst.base x ∈ (h ⁻¹ᵁ O : Y.Opens) := by
    intro x
    have := congrArg (fun f => f.base x) hP.w
    simp only [Scheme.Hom.comp_apply] at this
    simp [Scheme.Hom.comp_apply, this]
  apply Set.Subset.antisymm
  · rintro _ ⟨v, rfl⟩
    show h'.base (σ.base v) ∈ ((π ⁻¹ᵁ O : Q.Opens) : Set Q)
    rw [← Scheme.Hom.comp_apply, hσ₂]
    exact v.2
  · intro x hx
    have hx' : h'.base x ∈ (π ⁻¹ᵁ O : Q.Opens) := hx
    have hrange : Set.range ((h' ⁻¹ᵁ (π ⁻¹ᵁ O)).ι ≫ fst) ⊆ Set.range (h ⁻¹ᵁ O).ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact (hmem y.1).1 y.2
    let kU : (h' ⁻¹ᵁ (π ⁻¹ᵁ O)).toScheme ⟶ (h ⁻¹ᵁ O).toScheme :=
      IsOpenImmersion.lift (h ⁻¹ᵁ O).ι ((h' ⁻¹ᵁ (π ⁻¹ᵁ O)).ι ≫ fst) hrange
    have hkU : kU ≫ (h ⁻¹ᵁ O).ι = (h' ⁻¹ᵁ (π ⁻¹ᵁ O)).ι ≫ fst := IsOpenImmersion.lift_fac _ _ _
    have hr : (h' ∣_ (π ⁻¹ᵁ O)) ≫ (π ⁻¹ᵁ O).ι = (h' ⁻¹ᵁ (π ⁻¹ᵁ O)).ι ≫ h' :=
      (isPullback_morphismRestrict h' (π ⁻¹ᵁ O)).w
    have hrr : (h' ∣_ (π ⁻¹ᵁ O)) ≫ (π ∣_ O) = kU ≫ (h ∣_ O) := by
      rw [← cancel_mono O.ι, Category.assoc, Category.assoc, hw', hw, ← Category.assoc,
        ← Category.assoc, hr, hkU]
      simp [hP.w]
    have hrσ : (h' ∣_ (π ⁻¹ᵁ O)) ≫ σ = (h' ⁻¹ᵁ (π ⁻¹ᵁ O)).ι := by
      apply hP.hom_ext
      · rw [Category.assoc, hσ₁, ← Category.assoc (h' ∣_ (π ⁻¹ᵁ O)), hrr]
        simp [hkU]
      · rw [Category.assoc, hσ₂, hr]
    refine ⟨(h' ∣_ (π ⁻¹ᵁ O)).base ⟨x, hx'⟩, ?_⟩
    have := congrArg (fun f => f.base ⟨x, hx'⟩) hrσ
    exact this

/-- A morphism between spectra of fields is flat. -/
private theorem flat_of_fields {K L : Type u} [Field K] [Field L]
    (y : Spec (.of L) ⟶ Spec (.of K)) : Flat y := by
  obtain ⟨φ, rfl⟩ : ∃ φ : CommRingCat.of K ⟶ .of L, Spec.map φ = y :=
    ⟨Spec.preimage y, by simp⟩
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  letI := φ.hom.toAlgebra
  show Module.Flat K L
  infer_instance

/-- If `P = Y ×_Z Q` with `Y` integral, `Q` integral, `fst : P ⟶ Y` flat and surjective, and `h`
an isomorphism over a nonempty open `O ⊆ Z`, then `P` is irreducible. -/
private theorem irreducibleSpace_of_isPullback {P Q Y Z : Scheme.{u}} {fst : P ⟶ Y}
    {h' : P ⟶ Q} {h : Y ⟶ Z} {π : Q ⟶ Z} (hP : IsPullback fst h' h π) [Flat fst]
    [Surjective fst] [IsIntegral Y] [IsIntegral Q] (O : Z.Opens) (hO : (O : Set Z).Nonempty)
    [IsIso (h ∣_ O)] : IrreducibleSpace P := by
  obtain ⟨σ, hσ⟩ := exists_section_range_eq hP O
  have hUne : ((h ⁻¹ᵁ O : Y.Opens) : Set Y).Nonempty := by
    obtain ⟨z, hz⟩ := hO
    exact ⟨((inv (h ∣_ O)).base ⟨z, hz⟩).1, ((inv (h ∣_ O)).base ⟨z, hz⟩).2⟩
  have hdense : Dense (fst ⁻¹' ((h ⁻¹ᵁ O : Y.Opens) : Set Y)) :=
    dense_preimage_of_generalizing (Flat.generalizingMap fst) (genericPoint_spec Y)
      (h ⁻¹ᵁ O).isOpen hUne
  have hset : (((h' ⁻¹ᵁ (π ⁻¹ᵁ O) : P.Opens)) : Set P) = fst ⁻¹' ((h ⁻¹ᵁ O : Y.Opens) : Set Y) := by
    ext x
    have := congrArg (fun f => f.base x) hP.w
    simp only [Scheme.Hom.comp_apply] at this
    simp [Scheme.Hom.comp_apply, this]
  have hPne : Nonempty P := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    obtain ⟨x, -⟩ := Surjective.surj (f := fst) y
    exact ⟨x⟩
  have hne : (Set.range σ).Nonempty := by
    rw [hσ, hset]
    exact hdense.nonempty_iff.2 hPne
  haveI : Nonempty (π ⁻¹ᵁ O).toScheme := by
    obtain ⟨_, v, -⟩ := hne
    exact ⟨v⟩
  haveI : IsIntegral (π ⁻¹ᵁ O).toScheme := isIntegral_of_isOpenImmersion (π ⁻¹ᵁ O).ι
  have hirr : IsIrreducible (Set.range σ) := by
    simpa using (IrreducibleSpace.isIrreducible_univ (π ⁻¹ᵁ O).toScheme).image σ
      σ.continuous.continuousOn
  have hclosure : closure (Set.range σ) = Set.univ := by
    rw [hσ, hset]
    exact hdense.closure_eq
  have huniv : IsIrreducible (Set.univ : Set P) := by
    rw [← hclosure]
    exact hirr.closure
  exact (irreducibleSpace_def P).2 huniv

/-- **Geometric integrality is a birational property.** Let `K` be a perfect field, `Y` an
integral scheme over `K` and `Z` a geometrically integral scheme over `K`. If a morphism
`h : Y ⟶ Z` over `K` restricts to an isomorphism `h ⁻¹ᵁ O ⟶ O` over a non-empty open
`O ⊆ Z`, then `Y` is geometrically integral over `K`. -/
@[mmp "lem_tzn2_geometric_integrality_birational"]
public theorem geometricallyIntegral_of_isIso_morphismRestrict {K : Type u} [Field K]
    [PerfectField K] {Y Z : Scheme.{u}} (sY : Y ⟶ Spec (.of K)) (sZ : Z ⟶ Spec (.of K))
    [IsIntegral Y] [GeometricallyIntegral sZ] (h : Y ⟶ Z) (hh : h ≫ sZ = sY)
    (O : Z.Opens) (hO : (O : Set Z).Nonempty) [IsIso (h ∣_ O)] :
    GeometricallyIntegral sY := by
  haveI : GeometricallyReduced sY := geometricallyReduced_of_isReduced sY
  haveI : GeometricallyIrreducible sY := by
    refine ⟨?_⟩
    intro L _ y P fst snd hP
    haveI : Flat y := flat_of_fields y
    haveI : Flat fst := MorphismProperty.of_isPullback hP.flip (inferInstance : Flat y)
    haveI : Surjective y := inferInstance
    haveI : Surjective fst :=
      MorphismProperty.of_isPullback hP.flip (inferInstance : Surjective y)
    have hQ : IsPullback (pullback.snd sZ y) (pullback.fst sZ y) y sZ :=
      (IsPullback.of_hasPullback sZ y).flip
    haveI : IsIntegral (pullback sZ y) :=
      GeometricallyIntegral.geometrically_isIntegral y _ _ (IsPullback.of_hasPullback sZ y)
    let h' : P ⟶ pullback sZ y := pullback.lift (fst ≫ h) snd (by rw [Category.assoc, hh, hP.w])
    have hh'₂ : h' ≫ pullback.snd sZ y = snd := pullback.lift_snd _ _ _
    have hsq : IsPullback fst h' h (pullback.fst sZ y) := by
      refine (IsPullback.of_right (h₁₁ := h') (h₁₂ := pullback.snd sZ y) (h₂₁ := h)
        (h₂₂ := sZ) (v₁₁ := fst) (v₁₂ := pullback.fst sZ y) (v₁₃ := y) ?_ ?_ hQ).flip
      · rw [hh'₂, hh]
        exact hP.flip
      · exact pullback.lift_fst _ _ _
    exact irreducibleSpace_of_isPullback hsq O hO
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible sY

end AlgebraicGeometry
