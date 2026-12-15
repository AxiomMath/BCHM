module
public import MMP.AlgebraicGeometry.Divisor.Canonical.HasDivisorIsCanonical
public import MMP.AlgebraicGeometry.DeRham.RationalForms.SmoothLocusStalks
public import MMP.RingTheory.Kaehler.MapBijective

/-!
# The divisor of a rational top form is canonical

Let `X` be a normal variety of dimension `n` over a field `k`, and let `ω ≠ 0` be a rational
`1`-canonical form on `X`, an element of `Ω^n_{k(X)/k}`. Its divisor
`div(ω) = ∑_Γ ord_Γ(ω) Γ` is a canonical divisor of `X`: on the smooth locus `X_sm`, the map
`φ ↦ φ ω` is an isomorphism of `𝒪_{X_sm}`-modules `𝒪_X(div ω)|_{X_sm} ≅ Ω^n_{X_sm/k}`. Indeed,
on an open `U ⊆ X_sm` where `Ω^n_{X_sm/k}` has a generator `σ`, a rational form `τ` is a section
over `U` if and only if `τ / σ` is regular on `U`, if and only if (`X` being normal)
`ord_Γ(τ) ≥ 0` for every prime divisor `Γ` meeting `U`; for `τ = φ ω` this is the condition
`φ ∈ 𝒪_X(div ω)(U)`.

## Main results

* `Mori.isCanonicalDivisor_divisorOfForm`: if `dim X = n` and `ω` is a nonzero rational
  `1`-canonical form, then `div(ω)` is a canonical divisor of `X`.

## Implementation notes

[KollarMori] states this for a normal variety over `ℂ`. Here the statement is made over any field
`k`, for an integral, locally Noetherian, normal, quasi-compact scheme `X` locally of finite type
over `k` (the hypotheses under which `Mori.divisorOfForm` is defined), with the dimension recorded
as `topologicalKrullDim X = n`. Separatedness plays no role, and neither does perfectness of `k`:
the argument takes place on the smooth locus, which is either empty (and then both sheaves vanish)
or contains the generic point.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], Notation 0.4
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

section Aux

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}

/-- A nonempty open subscheme of an integral scheme has the same dimension. -/
private theorem topologicalKrullDim_opens_eq' [IsIntegral X] [LocallyOfFiniteType sX]
    (U : X.Opens) [Nonempty U] : topologicalKrullDim U = topologicalKrullDim X := by
  haveI : IsDominant U.ι := Opens.isDominant_ι (U.isOpen.dense ⟨_, (Classical.arbitrary U).2⟩)
  have hbij : Function.Bijective (functionFieldMap U.ι) :=
    functionFieldMap_bijective_of_isOpenImmersion U.ι ⊤ ⟨Classical.arbitrary U, trivial⟩
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (U.ι ≫ sX)
  rw [← toENat_trdeg_functionField (sX := U.ι ≫ sX),
    ← trdeg_functionField_eq_of_bijective sX U.ι hbij, toENat_trdeg_functionField (sX := sX)]

/-- The smooth locus of a scheme locally of finite type over a field is smooth. -/
private theorem smooth_smoothLocus_ι' [LocallyOfFiniteType sX] :
    Smooth ((smoothLocus sX).ι ≫ sX) := by
  have : LocallyOfFinitePresentation sX :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  rw [smoothLocus_eq_smoothLocus, ← Scheme.Hom.smoothLocus_eq_top_iff,
    ← Scheme.Hom.preimage_smoothLocus_eq, Scheme.Opens.ι_preimage_self]

/-- At a point of the smooth locus of an integral scheme `X` of dimension `n`,
`Ω_{𝒪_{X,x}/k}` has a basis indexed by `Fin n`. -/
private theorem exists_basis_stalk_fin [IsIntegral X] [LocallyOfFiniteType sX] {n : ℕ}
    (hn : topologicalKrullDim X = n) {x : X} (hx : x ∈ smoothLocus sX) :
    letI := stalkAlgebra sX x
    Nonempty (Module.Basis (Fin n) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k]) := by
  set W := smoothLocus sX with hW
  let y : W := ⟨x, hx⟩
  haveI : Nonempty W := ⟨y⟩
  haveI := smooth_smoothLocus_ι' (sX := sX)
  obtain ⟨m, ⟨b⟩, hdim⟩ := MMP.Threefold.Resolution.exists_basis_kaehler_stalk (W.ι ≫ sX) y
  have hnm : m = n := by
    have h1 := (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k W (W.ι ≫ sX)
      y).trans hdim
    rw [topologicalKrullDim_opens_eq' (sX := sX) W, hn] at h1
    exact_mod_cast h1.symm
  subst hnm
  let := stalkAlgebra sX x
  let := stalkAlgebra (W.ι ≫ sX) y
  let : Algebra (X.presheaf.stalk x) (W.toScheme.presheaf.stalk y) :=
    (W.ι.stalkMap y).hom.toAlgebra
  have : IsScalarTower k (X.presheaf.stalk x) (W.toScheme.presheaf.stalk y) :=
    MMP.Threefold.Resolution.isScalarTower_stalkMap sX W.ι y
  have hbij : Function.Bijective
      (algebraMap (X.presheaf.stalk x) (W.toScheme.presheaf.stalk y)) := by
    have : IsIso (W.ι.stalkMap y) := IsOpenImmersion.instIsIsoCommRingCatStalkMap W.ι y
    exact (ConcreteCategory.isIso_iff_bijective (W.ι.stalkMap y)).1 this
  let e := RingEquiv.ofBijective _ hbij
  let b' : Module.Basis (Fin m) (X.presheaf.stalk x) Ω[W.toScheme.presheaf.stalk y⁄k] :=
    b.mapCoeffs e.symm (fun c z => by
      rw [← algebraMap_smul (W.toScheme.presheaf.stalk y) (e.symm c) z]
      congr 1
      exact e.apply_symm_apply c)
  exact ⟨b'.map (LinearEquiv.ofBijective (KaehlerDifferential.map k k (X.presheaf.stalk x)
    (W.toScheme.presheaf.stalk y)) (KaehlerDifferential.map_bijective_of_bijective hbij)).symm⟩

/-- **Generators of the top forms at a point of the smooth locus.** If `x` lies in the smooth locus
of an integral scheme `X` of dimension `n`, then `Ω^n_{𝒪_{X,x}/k}` has a generator with nonzero
image in `Ω^n_{k(X)/k}`. -/
private theorem exists_generator_of_mem_smoothLocus [IsIntegral X] [LocallyOfFiniteType sX]
    {n : ℕ} (hn : topologicalKrullDim X = n) {x : X} (hx : x ∈ smoothLocus sX) :
    letI := stalkAlgebra sX x
    letI := functionFieldAlgebra sX
    haveI := isScalarTower_stalk_functionField sX x
    ∃ σ : ⋀[X.presheaf.stalk x]^n Ω[X.presheaf.stalk x⁄k],
      Submodule.span (X.presheaf.stalk x) {σ} = ⊤ ∧
      topFormsMap k (X.presheaf.stalk x) X.functionField n σ ≠ 0 := by
  let := stalkAlgebra sX x
  let := functionFieldAlgebra sX
  have := isScalarTower_stalk_functionField sX x
  obtain ⟨b⟩ := exists_basis_stalk_fin hn hx
  have : Module.Free (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] := .of_basis b
  have : Module.Finite (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄k] := .of_basis b
  exact exists_topForms_generator_of_free
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin])

/-- The map induced on top forms by an algebra map is `KaehlerDifferential.mapExteriorPower`. -/
private theorem topFormsMap_eq_mapExteriorPower' {k A B : Type u} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] (d : ℕ)
    (x : ⋀[A]^d Ω[A⁄k]) :
    topFormsMap k A B d x = KaehlerDifferential.mapExteriorPower k A B d x := by
  have hx : x ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A d (M := Ω[A⁄k]))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    rw [KaehlerDifferential.mapExteriorPower_ιMulti, topFormsMap_ιMulti]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, hx]

variable [IsIntegral X] {n : ℕ}

/-- The germ map from the stalk of `Ω^n_{U/k}` to `Ω^n_{𝒪_{X,y}/k}` is surjective. -/
private theorem formsGerm_surjective' (U : X.Opens) (n : ℕ) (y : U.toScheme) :
    Function.Surjective (MMP.Positivity.formsGerm sX U n y) := by
  let := Stacks.RelativeDifferentialStalkMap.algebraStalkMap (U.ι ≫ sX) y
  let := MMP.Positivity.specStalkAlgebra ((U.ι ≫ sX) y)
  let := MMP.Positivity.opensStalkAlgebra sX U y
  let := MMP.Positivity.opensStalkIsoAlgebra U y
  let := stalkAlgebra sX y.1
  have := MMP.Positivity.isScalarTower_opensStalk_base sX U y
  have := MMP.Positivity.isScalarTower_opensStalk sX U y
  have hbij : Function.Bijective (algebraMap
      (ToType (U.toScheme.sheaf.presheaf.stalk y)) (X.presheaf.stalk y.1)) :=
    (ConcreteCategory.isIso_iff_bijective (U.stalkIso y).hom).1 inferInstance
  have hsurj : Function.Surjective (topFormsMap k (ToType (U.toScheme.sheaf.presheaf.stalk y))
      (X.presheaf.stalk y.1) n) := by
    intro α
    obtain ⟨β, hβ⟩ := (MMP.FourfoldProofs.FractionalLogComplexProof.mapExteriorPower_bijective k
      _ _ hbij n).2 α
    exact ⟨β, (topFormsMap_eq_mapExteriorPower' n β).trans hβ⟩
  have hbc : Function.Surjective (MMP.Positivity.formsBaseChange k
      (ToType ((Spec (.of k)).presheaf.stalk ((U.ι ≫ sX) y)))
      (ToType (U.toScheme.sheaf.presheaf.stalk y)) (X.presheaf.stalk y.1)
      (MMP.Positivity.surjective_algebraMap_stalk_Spec _) n) := by
    unfold MMP.Positivity.formsBaseChange
    exact hsurj.comp (LinearEquiv.surjective _)
  exact hbc.comp (AlgebraicGeometry.formsStalkEquiv (U.ι ≫ sX) n y).surjective

/-- The image of the germ map to `Ω^n_{k(X)/k}` is the image of `Ω^n_{𝒪_{X,y}/k}`. -/
private theorem range_formsGermFF_eq (U : X.Opens) (y : U.toScheme) :
    letI := stalkAlgebra sX y.1
    letI := functionFieldAlgebra sX
    haveI := isScalarTower_stalk_functionField sX y.1
    (MMP.Positivity.formsGermFF sX U n y).range =
      (topFormsMap k (X.presheaf.stalk y.1) X.functionField n).toAddMonoidHom.range := by
  letI := stalkAlgebra sX y.1
  letI := functionFieldAlgebra sX
  haveI := isScalarTower_stalk_functionField sX y.1
  ext z
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨MMP.Positivity.formsGerm sX U n y m, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨m, rfl⟩ := formsGerm_surjective' (sX := sX) U n y a
    exact ⟨m, rfl⟩

/-- A top form which is a multiple `c • b ()` of a basis vector has `toPluriForms` the same
multiple of the basis vector of `b^{⊗1}`. -/
private theorem toPluriForms_eq_smul_basis
    {θ : RationalTopForms sX n} {c : X.functionField}
    (b : letI := functionFieldAlgebra sX
      Module.Basis Unit X.functionField (⋀[X.functionField]^n Ω[X.functionField⁄k]))
    (h : (θ : letI := functionFieldAlgebra sX; ⋀[X.functionField]^n Ω[X.functionField⁄k]) =
      c • b ()) :
    θ.toPluriForms sX = c • (ZTensorPower.basis b 1 () : RationalPluriForms sX n 1) := by
  letI := functionFieldAlgebra sX
  have e := ZTensorPower.basis_ofNat b 1
  have h2 := tprod_const_smul (K := X.functionField) (n := 1) c (b ())
  rw [pow_one, ← h] at h2
  change PiTensorProduct.tprod X.functionField
      (fun _ : Fin 1 => (θ : ⋀[X.functionField]^n Ω[X.functionField⁄k])) =
    c • (ZTensorPower.basis b (.ofNat 1) () :
      PiTensorProduct X.functionField (fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k]))
  rw [e]
  exact h2

/-- Every rational `1`-canonical form is the `1`-canonical form of a rational top form. -/
private theorem exists_toPluriForms_eq (ω : RationalPluriForms sX n 1) :
    ∃ θ : RationalTopForms sX n, θ.toPluriForms sX = ω := by
  letI := functionFieldAlgebra sX
  let e := PiTensorProduct.subsingletonEquiv (R := X.functionField) (0 : Fin 1)
    (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
  have key : ∀ ω' : PiTensorProduct X.functionField
      (fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k]),
      PiTensorProduct.tprod X.functionField (fun _ : Fin 1 => e ω') = ω' := by
    intro ω'
    calc PiTensorProduct.tprod X.functionField (fun _ : Fin 1 => e ω') = e.symm (e ω') := by
          show _ = (PiTensorProduct.subsingletonEquiv (R := X.functionField) (0 : Fin 1)
            (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])).symm (e ω')
          rw [PiTensorProduct.subsingletonEquiv_symm_apply]
          congr 1
          funext i
          fin_cases i
          simp
      _ = ω' := e.symm_apply_apply _
  exact ⟨e (ω : PiTensorProduct X.functionField
    (fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])), key ω⟩

/-- The `1`-canonical form of the zero top form is zero. -/
private theorem toPluriForms_zero : (0 : RationalTopForms sX n).toPluriForms sX = 0 := by
  letI := functionFieldAlgebra sX
  exact (PiTensorProduct.tprod X.functionField
    (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])).map_coord_zero
      (0 : Fin 1) rfl

/-- If the generic point lies in the smooth locus and `dim X = n`, then `Ω^n_{k(X)/k}` is a
line. -/
private theorem exists_smul_eq_of_ne_zero [LocallyOfFiniteType sX]
    (hn : topologicalKrullDim X = n) (hη : genericPoint X ∈ smoothLocus sX)
    {θ : RationalTopForms sX n} (hθ : θ ≠ 0) (σ : RationalTopForms sX n) :
    ∃ f : X.functionField, σ = f • θ := by
  letI := functionFieldAlgebra sX
  obtain ⟨b⟩ := exists_basis_stalk_fin hn hη
  have hfin : Module.finrank X.functionField (⋀[X.functionField]^n Ω[X.functionField⁄k]) = 1 := by
    have : Module.Finite X.functionField Ω[X.functionField⁄k] := Module.Finite.of_basis b
    rw [exteriorPower.finrank_eq]
    have : Module.finrank X.functionField Ω[X.functionField⁄k] = n := by
      rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    rw [this, Nat.choose_self]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
    (θ : ⋀[X.functionField]^n Ω[X.functionField⁄k]) hθ).1 hfin
      (σ : ⋀[X.functionField]^n Ω[X.functionField⁄k])
  exact ⟨c, hc.symm⟩

section Divisorial

variable [IsLocallyNoetherian X] [IsNormal X]

/-- Membership in the local ring of a prime divisor, read off the order. -/
private theorem mem_range_algebraMap_iff (E : PrimeDivisor X) (g : X.functionField) :
    g ∈ (algebraMap E.localRing X.functionField).range ↔
      g = 0 ∨ 0 ≤ X.ord g E.genericPoint := by
  by_cases hg : g = 0
  · subst hg
    exact ⟨fun _ => Or.inl rfl, fun _ => ⟨0, map_zero _⟩⟩
  rw [← E.divisorialValuation_le_one_iff, E.divisorialValuation_eq_exp_neg_ord hg,
    ← WithZero.exp_zero, WithZero.exp_le_exp]
  constructor
  · intro h
    exact Or.inr (by omega)
  · rintro (h | h)
    · exact absurd h hg
    · omega

/-- For a generator `σ` of the top forms over `A` with nonzero image in `K`, a multiple `g • σ`
lies in the image of `Ω^n_{A/k}` exactly when `g` lies in the image of `A`. -/
public theorem smul_topFormsMap_mem_range_iff {k A K : Type*} [CommRing k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] {n : ℕ}
    {σ : ⋀[A]^n Ω[A⁄k]} (hσ : Submodule.span A {σ} = ⊤) (h0 : topFormsMap k A K n σ ≠ 0)
    (g : K) :
    g • topFormsMap k A K n σ ∈ (topFormsMap k A K n).toAddMonoidHom.range ↔
      g ∈ (algebraMap A K).range := by
  constructor
  · rintro ⟨τ, hτ⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hσ ▸ Submodule.mem_top (x := τ))
    refine ⟨a, ?_⟩
    have hτ' : a • topFormsMap k A K n σ = g • topFormsMap k A K n σ := by
      rwa [← map_smul]
    rw [← algebraMap_smul K a] at hτ'
    exact smul_left_injective K h0 hτ'
  · rintro ⟨a, rfl⟩
    refine ⟨a • σ, ?_⟩
    show topFormsMap k A K n (a • σ) = _
    rw [map_smul, algebraMap_smul]

/-- **The local comparison.** For a prime divisor `E` meeting the smooth locus of a normal variety
of dimension `n`, a multiple `f θ` of a nonzero top form lies in `S_E` exactly when
`ord_E(f) + ord_E(θ) ≥ 0`. -/
private theorem smul_mem_stalkFormsImage_iff [LocallyOfFiniteType sX]
    (hn : topologicalKrullDim X = n)
    {θ : RationalTopForms sX n} (hθ : θ ≠ 0) (E : PrimeDivisor X)
    (hE : E.genericPoint ∈ smoothLocus sX) (f : X.functionField) :
    f • θ ∈ E.stalkFormsImage sX n hE ↔
      f = 0 ∨ -(E.ordForm (θ.toPluriForms sX)) ≤ X.ord f E.genericPoint := by
  letI := stalkAlgebra sX E.genericPoint
  letI := functionFieldAlgebra sX
  haveI := isScalarTower_stalk_functionField sX E.genericPoint
  obtain ⟨σ, hσ, h0⟩ := exists_generator_of_mem_smoothLocus (sX := sX) hn hE
  have hrange := range_formsGermFF_eq (sX := sX) (n := n) (smoothLocus sX) ⟨E.genericPoint, hE⟩
  let b := topFormsBasis E.localRing hσ h0
  set c := b.repr (θ : ⋀[X.functionField]^n Ω[X.functionField⁄k]) () with hc_def
  have hθc : θ = c • topFormsMap k E.localRing X.functionField n σ := by
    have := basis_unit_repr_smul b (θ : ⋀[X.functionField]^n Ω[X.functionField⁄k])
    rw [topFormsBasis_apply] at this
    exact this.symm
  have hc : c ≠ 0 := by
    intro h
    apply hθ
    rw [hθc, h, zero_smul]
    rfl
  have hord : E.ordForm (θ.toPluriForms sX) = X.ord c E.genericPoint := by
    rw [PrimeDivisor.ordForm_eq E _ hσ h0]
    congr 1
    have h1 := toPluriForms_eq_smul_basis (θ := θ) (c := c) b (by
      rwa [topFormsBasis_apply])
    show (ZTensorPower.basis b 1).repr (θ.toPluriForms sX) () = c
    rw [h1, LinearEquiv.map_smul, Module.Basis.repr_self]
    simp
  have hmem : ∀ g : X.functionField,
      g • topFormsMap k E.localRing X.functionField n σ ∈ E.stalkFormsImage sX n hE ↔
        g ∈ (algebraMap E.localRing X.functionField).range := fun g => by
    have hrange' : E.stalkFormsImage sX n hE =
        (topFormsMap k E.localRing X.functionField n).toAddMonoidHom.range := hrange
    rw [hrange']
    exact smul_topFormsMap_mem_range_iff hσ h0 g
  have hfθ : f • θ = (f * c) • topFormsMap k E.localRing X.functionField n σ := by
    rw [hθc]
    exact smul_smul f c _
  rw [hord]
  have e1 : f • θ ∈ E.stalkFormsImage sX n hE ↔
      (f * c) ∈ (algebraMap E.localRing X.functionField).range := by
    rw [← hmem]
    exact ⟨fun h => hfθ ▸ h, fun h => hfθ ▸ h⟩
  rw [e1, mem_range_algebraMap_iff]
  by_cases hf : f = 0
  · simp [hf]
  · have hfc : f * c ≠ 0 := mul_ne_zero hf hc
    simp only [hf, hfc, false_or]
    rw [Scheme.ord_mul hf hc]
    omega

/-- A rational function is a section of `𝒪_Y(D)` over `W` exactly when `ord_E g ≥ -d_E` for every
prime divisor whose generic point lies in `W`. -/
private theorem mem_divisorialSubmodule_iff_genericPoint {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (D : Divisor Y) (W : Y.Opens) (g : Y.functionField) :
    (rationalFunctionsPresheaf Y).map (homOfLE le_top : W ⟶ ⊤).op
        ((rationalFunctionsPresheafTopEquiv Y).symm
          ((rationalFunctionsEquivFunctionField Y).symm g)) ∈ D.divisorialSubmodule W ↔
      ∀ E : PrimeDivisor Y, E.genericPoint ∈ W → g = 0 ∨ -D.coeff E ≤ Y.ord g E.genericPoint := by
  rw [Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff']
  exact forall_congr' fun E => by rw [PrimeDivisor.genericPoint_mem_iff]

/-- **The divisor of a nonzero rational top form is its valuative divisor.** -/
private theorem hasDivisor_topFormDivisor [CompactSpace X] [LocallyOfFiniteType sX]
    (hn : topologicalKrullDim X = n) {θ : RationalTopForms sX n}
    (hθ : θ ≠ 0) : θ.HasDivisor (topFormDivisor sX θ) := by
  refine ⟨hθ, fun U y hy hyη => ?_⟩
  have hη : genericPoint X ∈ smoothLocus sX := hyη ▸ y.2
  rw [range_formsGermFF_germ_eq U hy]
  ext σ
  simp only [Set.mem_setOf_eq, mem_divisorialSubmodule_iff_genericPoint]
  constructor
  · rintro ⟨f, hf, rfl⟩ E hE hEU
    rw [smul_mem_stalkFormsImage_iff hn hθ E hE f]
    have := hf E ⟨⟨E.genericPoint, hE⟩, hEU, rfl⟩
    simpa using this
  · intro h
    obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hn hη hθ σ
    refine ⟨f, fun E hEU => ?_, rfl⟩
    obtain ⟨w, hwU, hw⟩ := hEU
    have hE : E.genericPoint ∈ smoothLocus sX := hw ▸ w.2
    have hwe : w = ⟨E.genericPoint, hE⟩ := Subtype.ext hw
    have := h E hE (hwe ▸ hwU)
    rw [smul_mem_stalkFormsImage_iff hn hθ E hE f] at this
    simpa using this

end Divisorial

end Aux

/-- **The divisor of a rational top form is canonical.** On a normal integral scheme `X` of
dimension `n`, locally of finite type over a field `k`, the divisor `div(ω)` of a nonzero rational
`1`-canonical form `ω ∈ Ω^n_{k(X)/k}` is a canonical divisor of `X`. -/
@[mmp "lem_tsr_tor_form_divisor_canonical"]
public theorem isCanonicalDivisor_divisorOfForm {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sX : X ⟶ Spec (.of k)} [LocallyOfFiniteType sX] {n : ℕ}
    (hn : topologicalKrullDim X = n) {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0) :
    (divisorOfForm ω).IsCanonicalDivisor sX n := by
  obtain ⟨θ, rfl⟩ := exists_toPluriForms_eq ω
  have hθ : θ ≠ 0 := by
    rintro rfl
    exact hω toPluriForms_zero
  exact (hasDivisor_topFormDivisor hn hθ).isCanonicalDivisor hn

end MMP.Mori
