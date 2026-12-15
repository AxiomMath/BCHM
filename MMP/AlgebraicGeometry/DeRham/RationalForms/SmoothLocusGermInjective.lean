module
public import MMP.AlgebraicGeometry.Resolution.Blowup.SmoothCanonical

/-!
# Top forms on the smooth locus embed in the rational forms

Let `X` be an integral scheme over a field `k` with function field `K = k(X)` and smooth locus
`X_sm`, and let `U ⊆ X_sm` be a nonempty open. The map `ε_U : Ω^n_{X_sm/k}(U) → Ω^n_{K/k}`, the
germ at a point `y ∈ U` followed by the canonical map `Positivity.formsGermFF` from the stalk to
`Ω^n_{K/k}`, is injective: `Ω^n_{X_sm/k}` is locally free, so a section is determined by its germ
at any point, and the stalk, a free module over the domain `𝒪_{X,y}`, embeds in its base change to
`K`.

## Main results

* `formsGermFF_germ_injective`: `ε_U` is injective.

## Implementation notes

Classically `k = ℂ` and `X` is a normal variety of dimension `n`. Here only integrality of `X` is
assumed, and `n` is any degree: for `n ≠ dim X` the sheaf `Ω^n_{X_sm/k}` is still locally free, of
rank `binom(dim X, n)`. The map `ε_U` is taken at an arbitrary point `y ∈ U` rather than only at
the point of `U` lying over the generic point `η` of `X`, which is a special case; the value of
`ε_U` does not depend on `y`. Nonemptiness of `U` is witnessed by `y`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

universe u

namespace MMP.Mori

section Algebra

variable {k A K : Type*} [CommRing k] [CommRing A] [CommRing K] [Algebra k A] [Algebra k K]
  [Algebra A K] [IsScalarTower k A K]

/-- If `Ω_{A/k}` is free and `K` is a localization of `A` at a submonoid on which `A → K` is
injective, then `Ω^d_{A/k} → Ω^d_{K/k}` is injective: it sends the standard basis of the exterior
power to the standard basis of the base change. -/
private theorem topFormsMap_injective_of_free (S : Submonoid A) [IsLocalization S K]
    (hK : Function.Injective (algebraMap A K)) [Module.Free A Ω[A⁄k]] (d : ℕ) :
    Function.Injective (topFormsMap k A K d) := by
  classical
  let b := Module.Free.chooseBasis A Ω[A⁄k]
  letI : LinearOrder (Module.Free.ChooseBasisIndex A Ω[A⁄k]) :=
    linearOrderOfSTO WellOrderingRel
  have := KaehlerDifferential.isLocalizedModule_map k A K S
  let b' := b.ofIsLocalizedModule K S (KaehlerDifferential.map k k A K)
  have hb : ∀ s, topFormsMap k A K d ((b.exteriorPower d) s) = (b'.exteriorPower d) s := by
    intro s
    rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
    simp only [exteriorPower.ιMulti_family, LinearMap.coe_comp, Function.comp_apply,
      topFormsMap_ιMulti]
    congr 1
    funext i
    simp [b', Module.Basis.ofIsLocalizedModule_apply]
  have key : ∀ c, topFormsMap k A K d (Finsupp.linearCombination A (b.exteriorPower d) c) =
      Finsupp.linearCombination K (b'.exteriorPower d)
        (c.mapRange (algebraMap A K) (map_zero _)) := by
    intro c
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
    refine Finsupp.sum_congr fun s _ => ?_
    rw [map_smul, hb, algebraMap_smul]
  intro x y hxy
  have hx := (b.exteriorPower d).linearCombination_repr x
  have hy := (b.exteriorPower d).linearCombination_repr y
  rw [← hx, ← hy, key, key] at hxy
  have h2 := (b'.exteriorPower d).linearIndependent hxy
  rw [← hx, ← hy]
  congr 1
  ext s
  exact hK (congrArg (fun f => f s) h2)

end Algebra

section Algebra'

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]

/-- A bijective algebra map `R → S` makes `S` a localization of `R` at the trivial submonoid. -/
private theorem isLocalization_bot_of_bijective (h : Function.Bijective (algebraMap R S)) :
    IsLocalization (⊥ : Submonoid R) S :=
  (IsLocalization.isLocalization_iff_of_algEquiv (⊥ : Submonoid R)
    (AlgEquiv.ofBijective (Algebra.ofId R S) h)).mp
    (IsLocalization.self fun x hx => by rw [Submonoid.mem_bot.mp hx]; exact isUnit_one)

/-- Along a bijective algebra map `R → S`, `Ω_{R/k} → Ω_{S/k}` is bijective. -/
private theorem bijective_kaehler_map_of_bijective (h : Function.Bijective (algebraMap R S)) :
    Function.Bijective (KaehlerDifferential.map k k R S) := by
  haveI := isLocalization_bot_of_bijective h
  haveI := KaehlerDifferential.isLocalizedModule_map k R S (⊥ : Submonoid R)
  constructor
  · intro m m' hm
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (⊥ : Submonoid R)
      (KaehlerDifferential.map k k R S)).1 hm
    rwa [Submonoid.smul_def, Submonoid.smul_def, Submonoid.mem_bot.mp c.2, one_smul,
      one_smul] at hc
  · intro y
    obtain ⟨⟨m, c⟩, hc⟩ :=
      IsLocalizedModule.surj (⊥ : Submonoid R) (KaehlerDifferential.map k k R S) y
    refine ⟨m, ?_⟩
    rw [Submonoid.smul_def, Submonoid.mem_bot.mp c.2, one_smul] at hc
    exact hc.symm

/-- If `R → S` is a bijective algebra map and `Ω_{S/k}` is free, so is `Ω_{R/k}`. -/
private theorem free_kaehler_of_bijective (h : Function.Bijective (algebraMap R S))
    [Module.Free S Ω[S⁄k]] : Module.Free R Ω[R⁄k] := by
  let e : R ≃+* S := RingEquiv.ofBijective (algebraMap R S) h
  let b := Module.Free.chooseBasis S Ω[S⁄k]
  let b' : Module.Basis _ R Ω[S⁄k] := b.mapCoeffs e.symm (fun c x => by
    rw [← algebraMap_smul S (e.symm c) x]
    congr 1
    exact e.apply_symm_apply c)
  haveI : Module.Free R Ω[S⁄k] := Module.Free.of_basis b'
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (KaehlerDifferential.map k k R S)
    (bijective_kaehler_map_of_bijective h)).symm

end Algebra'

section Stalk

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

/-- At a point of the smooth locus, `Ω_{𝒪_{X,z}/k}` is free. -/
private theorem free_kaehler_stalk {z : X} (hz : z ∈ smoothLocus sX) :
    letI := stalkAlgebra sX z
    Module.Free (X.presheaf.stalk z) Ω[X.presheaf.stalk z⁄k] := by
  obtain ⟨W, hzW, hW⟩ := mem_smoothLocus_iff.1 hz
  let x : W := ⟨z, hzW⟩
  have hsm : Smooth (W.ι ≫ sX) := hW
  obtain ⟨n, ⟨b⟩, -⟩ := MMP.Threefold.Resolution.exists_basis_kaehler_stalk (W.ι ≫ sX) x
  let := stalkAlgebra sX z
  let := stalkAlgebra (W.ι ≫ sX) x
  let : Algebra (X.presheaf.stalk z) (W.toScheme.presheaf.stalk x) :=
    (W.ι.stalkMap x).hom.toAlgebra
  have : IsScalarTower k (X.presheaf.stalk z) (W.toScheme.presheaf.stalk x) :=
    MMP.Threefold.Resolution.isScalarTower_stalkMap sX W.ι x
  have hbij : Function.Bijective
      (algebraMap (X.presheaf.stalk z) (W.toScheme.presheaf.stalk x)) :=
    (ConcreteCategory.isIso_iff_bijective (W.ι.stalkMap x)).1
      (IsOpenImmersion.instIsIsoCommRingCatStalkMap W.ι x)
  haveI : Module.Free (W.toScheme.presheaf.stalk x) Ω[W.toScheme.presheaf.stalk x⁄k] :=
    Module.Free.of_basis b
  exact free_kaehler_of_bijective hbij

variable [IsIntegral X]

/-- The map `ε` from the stalk of `Ω^n_{X_sm/k}` at a point of `X_sm` to `Ω^n_{k(X)/k}` is
injective. -/
private theorem formsGermFF_injective_stalk (n : ℕ) (y : (smoothLocus sX).toScheme) :
    Function.Injective (MMP.Positivity.formsGermFF sX (smoothLocus sX) n y) := by
  let U := smoothLocus sX
  let := Stacks.RelativeDifferentialStalkMap.algebraStalkMap (U.ι ≫ sX) y
  let := MMP.Positivity.specStalkAlgebra ((U.ι ≫ sX) y)
  let := MMP.Positivity.opensStalkAlgebra sX U y
  let := MMP.Positivity.opensStalkIsoAlgebra U y
  let := stalkAlgebra sX y.1
  let := functionFieldAlgebra sX
  have := MMP.Positivity.isScalarTower_opensStalk_base sX U y
  have := MMP.Positivity.isScalarTower_opensStalk sX U y
  have := isScalarTower_stalk_functionField sX y.1
  have hbij : Function.Bijective (algebraMap
      (ToType (U.toScheme.sheaf.presheaf.stalk y)) (X.presheaf.stalk y.1)) :=
    (ConcreteCategory.isIso_iff_bijective (U.stalkIso y).hom).1 inferInstance
  have hfreeB : Module.Free (X.presheaf.stalk y.1) Ω[X.presheaf.stalk y.1⁄k] :=
    free_kaehler_stalk y.2
  have hfreeA : Module.Free (ToType (U.toScheme.sheaf.presheaf.stalk y))
      Ω[ToType (U.toScheme.sheaf.presheaf.stalk y)⁄k] := free_kaehler_of_bijective hbij
  have hg : Function.Injective (topFormsMap k (X.presheaf.stalk y.1) X.functionField n) :=
    topFormsMap_injective_of_free (nonZeroDivisors _) (IsFractionRing.injective _ _) n
  haveI := isLocalization_bot_of_bijective hbij
  have hf : Function.Injective (topFormsMap k (ToType (U.toScheme.sheaf.presheaf.stalk y))
      (X.presheaf.stalk y.1) n) :=
    topFormsMap_injective_of_free ⊥ hbij.1 n
  have hbc : Function.Injective (MMP.Positivity.formsBaseChange k
      (ToType ((Spec (.of k)).presheaf.stalk ((U.ι ≫ sX) y)))
      (ToType (U.toScheme.sheaf.presheaf.stalk y)) (X.presheaf.stalk y.1)
      (MMP.Positivity.surjective_algebraMap_stalk_Spec _) n) := by
    unfold MMP.Positivity.formsBaseChange
    exact hf.comp (LinearEquiv.injective _)
  exact hg.comp (hbc.comp (AlgebraicGeometry.formsStalkEquiv (U.ι ≫ sX) n y).injective)

end Stalk

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {sX : X ⟶ Spec (.of k)} {n : ℕ}

/-- **Top forms on the smooth locus embed in the rational forms.** For an open `U` of the smooth
locus `X_sm` and `y ∈ U`, the map `ε_U : Ω^n_{X_sm/k}(U) → Ω^n_{k(X)/k}`, the germ at `y`
followed by the canonical map to `Ω^n_{k(X)/k}`, is injective. -/
@[mmp "lem_tsr_toric_form_injective"]
public theorem formsGermFF_germ_injective (U : (smoothLocus sX).toScheme.Opens)
    {y : (smoothLocus sX).toScheme} (hy : y ∈ U) :
    Function.Injective fun ω : Γ(canonicalSheaf sX n, U) =>
      (MMP.Positivity.formsGermFF sX (smoothLocus sX) n y
        (TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf
          U y hy ω) : RationalTopForms sX n) := by
  intro ω ω' h
  have hpt : ∀ (z : (smoothLocus sX).toScheme) (hz : z ∈ U),
      TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf U z hz ω =
      TopCat.Presheaf.germ ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf U z hz ω' := by
    intro z hz
    refine formsGermFF_injective_stalk (sX := sX) n z ?_
    rwa [MMP.Positivity.formsGermFF_eq_of_mem sX (smoothLocus sX) n ω hz hy,
      MMP.Positivity.formsGermFF_eq_of_mem sX (smoothLocus sX) n ω' hz hy]
  let F : TopCat.Sheaf Ab (smoothLocus sX).toScheme :=
    ⟨((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).val.presheaf,
      ((Scheme.Hom.relativeDifferentials
          ((smoothLocus sX).ι ≫ sX)).exteriorAlgebra.piece (n : ℤ)).isSheaf⟩
  exact TopCat.Presheaf.section_ext F U ω ω' hpt

end MMP.Mori
