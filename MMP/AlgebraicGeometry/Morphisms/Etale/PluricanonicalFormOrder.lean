module
public import MMP.AlgebraicGeometry.MMP.Threefold.DiscrepancyComparison
public import MMP.AlgebraicGeometry.Morphisms.Etale.DominantSameDimension

/-!
# Étale pull-backs preserve the order of rational pluricanonical forms

Let `g : W ⟶ X` be an étale morphism of normal varieties over a perfect field `k`, of dimension
`d`, and let `τ` be a rational `m`-canonical form on `X`. If `Γ'` is a prime divisor of `W` and
`Γ` a prime divisor of `X` with `g(η_{Γ'}) = η_Γ`, then `ord_{Γ'}(g^*τ) = ord_Γ(τ)`. Indeed the
local homomorphism `𝒪_{X,Γ} → 𝒪_{W,Γ'}` is an unramified flat extension of discrete valuation
rings, so a uniformizer of `𝒪_{X,Γ}` stays a uniformizer of `𝒪_{W,Γ'}`, and since `g` is étale
`Ω^d_{𝒪_{W,Γ'}/k} = Ω^d_{𝒪_{X,Γ}/k} ⊗ 𝒪_{W,Γ'}`, so a local generator of the top forms pulls back
to a local generator.

## Main results

* `Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale`: the order along `Γ'` of the
  pull-back of a rational `m`-canonical form along an étale morphism is its order along `Γ`.

## Implementation notes

[KollarMori] work over `ℂ`; the statement is made over a perfect field, as for
`Mori.pullbackRationalPluriForms_ne_zero_of_etale`, so that `Ω^d_{k(X)/k}` is a line and the
pull-back of forms is the geometric one. Varieties are replaced by the instances used: `X` and `W`
integral, normal and locally Noetherian, `X` locally of finite type over `k`, and `W` with
structure morphism `g ≫ s_X`. The dominance of `g` needed to form `g^*τ` is supplied by
`isDominant_and_topologicalKrullDim_eq_of_etale`. The hypothesis `τ ≠ 0` of [KollarMori] is
dropped: for `τ = 0` both sides are the order of the zero form.

## References

* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.2
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace MMP.Mori.PrimeDivisor

open IsLocalRing TopologicalSpace

/-- Along a local homomorphism of discrete valuation rings with `𝔪_R R' = 𝔪_{R'}`, the order of
vanishing is preserved: a uniformizer maps to a uniformizer. -/
private theorem ordFrac_map_eq {R R' K K' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K] [Field K'] [Algebra R K] [IsFractionRing R K] [Algebra R' K'] [IsFractionRing R' K']
    (φ : R →+* R') (hφ : (maximalIdeal R).map φ = maximalIdeal R') (ψ : K →+* K')
    (hψ : ∀ a, ψ (algebraMap R K a) = algebraMap R' K' (φ a)) (x : K) :
    Ring.ordFrac R' (ψ x) = Ring.ordFrac R x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖ' : Irreducible (φ ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer, ← hφ,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, Ideal.map_span,
      Set.image_singleton]
  have key : ∀ a : R, a ≠ 0 → Ring.ordFrac R' (algebraMap R' K' (φ a)) =
      Ring.ordFrac R (algebraMap R K a) := by
    intro a ha
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    simp only [map_mul, map_pow, Ring.ordFrac_irreducible hϖ, Ring.ordFrac_irreducible hϖ',
      Ring.ordFrac_of_isUnit (u.isUnit), Ring.ordFrac_of_isUnit (u.isUnit.map φ)]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) x
  by_cases ha : a = 0
  · simp [ha]
  rw [map_div₀, map_div₀, map_div₀, hψ, hψ, key a ha, key b (nonZeroDivisors.ne_zero hb)]

/-- The local ring at a point of codimension one of a normal locally Noetherian integral scheme is
a discrete valuation ring. -/
private theorem isDiscreteValuationRing_stalk_of_coheight {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {z : X} (hz : Order.coheight z = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk z) := by
  have h5 : IsNoetherianRing (X.presheaf.stalk z) ∧ IsLocalRing (X.presheaf.stalk z) ∧
      IsDomain (X.presheaf.stalk z) ∧ IsIntegrallyClosed (X.presheaf.stalk z) ∧
      ringKrullDim (X.presheaf.stalk z) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance, IsNormal.stalk_normal z, by
      rw [ringKrullDim_stalk_eq_coheight, hz]; rfl⟩
  obtain ⟨_, h⟩ := ((isDiscreteValuationRing_tfae (X.presheaf.stalk z)).out 5 1).mp h5
  exact h

/-- Orders of rational functions are preserved by an étale morphism at a point of codimension
one: `v_y(f^* g) = v_{f y}(g)`. -/
private theorem ord_functionFieldMap_of_etale {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : Y ⟶ X) [Etale f] [IsDominant f] {y : Y} (hy : Order.coheight y = 1)
    (hfy : Order.coheight (f y) = 1) (g : X.functionField) :
    Y.ord (functionFieldMap f g) y = X.ord g (f y) := by
  by_cases hg : g = 0
  · simp [hg]
  have := isDiscreteValuationRing_stalk_of_coheight hy
  have := isDiscreteValuationRing_stalk_of_coheight hfy
  have h := ordFrac_map_eq (K := X.functionField) (K' := Y.functionField) (f.stalkMap y).hom
    (MMP.Etale.stalkMap_structure f y).2.2.1 (functionFieldMap f)
    (functionFieldMap_algebraMap_stalk f y) g
  rw [Scheme.ord_eq_iff hy ((map_ne_zero _).mpr hg), Scheme.ordHom]
  have h2 := (Scheme.ord_eq_iff hfy hg (n := X.ord g (f y))).mp rfl
  rw [Scheme.ordHom] at h2
  exact h.trans h2

/-- The extension of function fields `k(X) → k(W)` induced by an étale morphism of integral schemes
is formally étale. -/
private theorem formallyEtale_functionFieldMapAlgebra {W X : Scheme.{u}} [IsIntegral X]
    [IsIntegral W] (g : W ⟶ X) [Etale g] [IsDominant g] :
    letI := functionFieldMapAlgebra g
    Algebra.FormallyEtale X.functionField W.functionField := by
  set c := (X.presheaf.stalkCongr
    (Inseparable.of_eq (map_genericPoint_of_isDominant g).symm)).hom.hom
  have hb : Function.Bijective c := ConcreteCategory.bijective_of_isIso _
  have e : functionFieldMap g = (g.stalkMap (_root_.genericPoint W)).hom.comp c := rfl
  have hu : (functionFieldMap g).FormallyUnramified := by
    rw [e]
    exact RingHom.FormallyUnramified.comp (RingHom.FormallyUnramified.of_surjective hb.2)
      (FormallyUnramified.stalkMap g _)
  have hf : (functionFieldMap g).EssFiniteType := by
    rw [e]
    exact RingHom.EssFiniteType.comp (RingHom.FiniteType.of_surjective _ hb.2).essFiniteType
      (LocallyOfFiniteType.stalkMap g _)
  letI := functionFieldMapAlgebra g
  have : Algebra.FormallyUnramified X.functionField W.functionField := hu
  have : Algebra.EssFiniteType X.functionField W.functionField := hf
  exact Algebra.FormallyEtale.of_formallyUnramified_of_field _ _

section TopForms

variable {k A A' : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing A'] [Algebra k A']
  [Algebra A A'] [IsScalarTower k A A']

/-- For a formally unramified `A → A'`, the image of `Ω_{A/k}` spans `Ω_{A'/k}` over `A'`. -/
private theorem span_range_kaehlerDifferential_map_eq_top [Algebra.FormallyUnramified A A'] :
    Submodule.span A' (Set.range (KaehlerDifferential.map k k A A')) = ⊤ := by
  have hsurj : Function.Surjective (KaehlerDifferential.mapBaseChange k A A') := by
    rw [← LinearMap.range_eq_top, KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hsurj (KaehlerDifferential.D k A' x)
  rw [← hy]
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a ω =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ω, rfl⟩)
  | add y z hy hz =>
    rw [map_add]
    exact add_mem hy hz

/-- For a formally unramified `A → A'`, the image of a generator of `Ω^d_{A/k}` generates
`Ω^d_{A'/k}`. -/
private theorem span_singleton_topFormsMap_eq_top [Algebra.FormallyUnramified A A'] {d : ℕ}
    {σ : ⋀[A]^d Ω[A⁄k]} (hσ : Submodule.span A {σ} = ⊤) :
    Submodule.span A' {topFormsMap k A A' d σ} = ⊤ := by
  rw [eq_top_iff, ← exteriorPower.ιMulti_span_of_span A' d _
    (span_range_kaehlerDifferential_map_eq_top (k := k) (A := A)), Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  choose b hb using fun i => ha ⟨i, rfl⟩
  have hab : a = fun i => KaehlerDifferential.map k k A A' (b i) := funext fun i => (hb i).symm
  subst hab
  rw [← topFormsMap_ιMulti]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hσ ▸ Submodule.mem_top
    (x := exteriorPower.ιMulti A d b))
  rw [← hc, map_smul, ← algebraMap_smul A' c]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end TopForms

section Transport

variable {k : Type*} [CommRing k] {d : ℕ} {m : ℤ}
  {K K' : Type*} [Field K] [Field K'] [Algebra k K] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
  {A A' : Type*} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A'] [Algebra A K]
  [IsScalarTower k A K] [IsFractionRing A K] [Algebra A' K'] [IsScalarTower k A' K']
  [IsFractionRing A' K'] [Algebra A A'] [IsScalarTower k A A'] [Algebra A K']
  [IsScalarTower A A' K'] [IsScalarTower A K K'] [IsScalarTower k A K']

/-- Let `A → A'` be a homomorphism of local rings with fraction fields `K → K'`, carrying a
generator `σ` of `Ω^d_{A/k}` to a generator of `Ω^d_{A'/k}`, and `v, v'` orders on `K, K'` with
`v' ∘ (K → K') = v`. Then `ord_{A'}(u^* τ) = ord_A(τ)`. -/
private theorem ordAt_pullbackForms_eq_of_span {σ : ⋀[A]^d Ω[A⁄k]}
    (hσ : Submodule.span A {σ} = ⊤) (hσ' : Submodule.span A' {topFormsMap k A A' d σ} = ⊤)
    {v : K → ℤ} {v' : K' → ℤ}
    (hmul : ∀ x y : K, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (hunit : ∀ a : A, IsUnit a → v (algebraMap A K a) = 0)
    (hmul' : ∀ x y : K', x ≠ 0 → y ≠ 0 → v' (x * y) = v' x + v' y)
    (hunit' : ∀ a : A', IsUnit a → v' (algebraMap A' K' a) = 0)
    (hvv : ∀ x, v' (algebraMap K K' x) = v x)
    (hω : IsPullbackGenerator K' (topFormsMap k A K d σ)) (τ : PluriForms k K d m) :
    ordAt A' v' (pullbackForms (K' := K') m τ) = ordAt A v τ := by
  have h0 : topFormsMap k A K d σ ≠ 0 := hω.ne_zero
  have h0'' : topFormsMap k A' K' d (topFormsMap k A A' d σ) ≠ 0 := by
    rw [MMP.Threefold.Mori.Helpers.topFormsMap_comp,
      ← MMP.Threefold.Mori.Helpers.topFormsMap_comp (B := K) (C := K')]
    exact hω.2.2
  rw [ordAt_eq hmul' hunit' hσ' h0'', ordAt_eq hmul hunit hσ h0, pullbackForms_eq hω]
  have hb1 : topFormsBasis A' hσ' h0'' () =
      (1 : K') • basisOfSpanSingleton hω.2.1 hω.2.2 () := by
    rw [topFormsBasis_apply, basisOfSpanSingleton_apply, one_smul,
      MMP.Threefold.Mori.Helpers.topFormsMap_comp,
      ← MMP.Threefold.Mori.Helpers.topFormsMap_comp (B := K) (C := K')]
  have hb2 : topFormsBasis A hσ h0 () = (1 : K) • basisOfSpanSingleton hω.1 hω.ne_zero () := by
    simp
  have hbas : ZTensorPower.basis (topFormsBasis A' hσ' h0'') m () =
      ZTensorPower.basis (basisOfSpanSingleton hω.2.1 hω.2.2) m () := by
    rw [ZTensorPower.basis_apply_of_eq_smul hb1, one_zpow, one_smul]
  have : formCoeff A' hσ' h0'' (pullbackFormsAlong hω m τ) =
      algebraMap K K' (formCoeff A hσ h0 τ) := by
    unfold formCoeff pullbackFormsAlong
    rw [← hbas, ZTensorPower.basis_repr_of_eq_smul hb2]
    simp [Algebra.smul_def]
  rw [this, hvv]

end Transport

/-- For an étale `g : W ⟶ X` and an isomorphism of stalks `X_x → X_{g w}`, the composite
`X_x → X_{g w} → W_w` is formally unramified. -/
theorem formallyUnramified_stalkSpecializes_comp_stalkMap {W X : Scheme.{u}} (g : W ⟶ X)
    [Etale g] {w : W} {x : X} (hsp : g w ⤳ x) [IsIso (X.presheaf.stalkSpecializes hsp)] :
    (X.presheaf.stalkSpecializes hsp ≫ g.stalkMap w).hom.FormallyUnramified :=
  (RingHom.FormallyUnramified.of_surjective
    (ConcreteCategory.bijective_of_isIso (X.presheaf.stalkSpecializes hsp)).2).comp
    (FormallyUnramified.stalkMap g w)

/-- **Étale pull-backs preserve orders of forms.** Let `g : W ⟶ X` be an étale morphism of
normal integral schemes, with `X` locally of finite type over a perfect field `k` and of
dimension `d`, and let `Γ'`, `Γ` be prime divisors of `W`, `X` with `g(η_{Γ'}) = η_Γ`. Then
`ord_{Γ'}(g^*τ) = ord_Γ(τ)` for every rational `m`-canonical form `τ` on `X`. -/
@[mmp "lem_tsr_etale_canonical"]
public theorem ordForm_pullbackRationalPluriForms_of_etale {k : Type u} [Field k]
    [PerfectField k] {W X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [LocallyOfFiniteType sX] [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] (g : W ⟶ X) [Etale g] {d : ℕ}
    (hd : topologicalKrullDim X = d) {m : ℤ} (τ : RationalPluriForms sX d m)
    {Γ' : PrimeDivisor W} {Γ : PrimeDivisor X} (hΓ : g Γ'.genericPoint = Γ.genericPoint) :
    haveI := (isDominant_and_topologicalKrullDim_eq_of_etale sX g).1
    Γ'.ordForm (pullbackRationalPluriForms sX g τ) = Γ.ordForm τ := by
  haveI := (isDominant_and_topologicalKrullDim_eq_of_etale sX g).1
  have : LocallyOfFiniteType (g ≫ sX) := inferInstance
  have hd' := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hd
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (g ≫ sX)
  let := functionFieldMapAlgebra g
  have := isScalarTower_functionFieldMap sX g
  have := formallyEtale_functionFieldMapAlgebra g
  have := essFiniteType_functionField (sX := sX)
  have hfd : FiniteDimensional X.functionField Ω[X.functionField⁄k] :=
    (trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent k X.functionField).1
  have hrank : Module.finrank X.functionField Ω[X.functionField⁄k] = d :=
    (finrank_kaehlerDifferential_eq_trdeg k X.functionField).trans hd'
  let := stalkAlgebra sX Γ.genericPoint
  have := isScalarTower_stalk_functionField sX Γ.genericPoint
  let := stalkAlgebra (g ≫ sX) Γ'.genericPoint
  have := isScalarTower_stalk_functionField (g ≫ sX) Γ'.genericPoint
  have hsp : g Γ'.genericPoint ⤳ Γ.genericPoint := hΓ ▸ specializes_rfl
  let φ : X.presheaf.stalk Γ.genericPoint ⟶ W.presheaf.stalk Γ'.genericPoint :=
    X.presheaf.stalkSpecializes hsp ≫ g.stalkMap Γ'.genericPoint
  have hφiso : IsIso (X.presheaf.stalkSpecializes hsp) := by
    rw [show X.presheaf.stalkSpecializes hsp =
      (X.presheaf.stalkCongr (Inseparable.of_eq hΓ)).inv from rfl]
    infer_instance
  let : Algebra Γ.localRing Γ'.localRing := φ.hom.toAlgebra
  let : Algebra Γ.localRing W.functionField :=
    ((algebraMap X.functionField W.functionField).comp
      (algebraMap Γ.localRing X.functionField)).toAlgebra
  have : IsScalarTower Γ.localRing X.functionField W.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hφK : ∀ r : Γ.localRing, algebraMap Γ.localRing W.functionField r =
      algebraMap Γ'.localRing W.functionField (φ.hom r) := fun r => by
    change functionFieldMap g _ = algebraMap _ W.functionField ((g.stalkMap Γ'.genericPoint).hom
        ((X.presheaf.stalkSpecializes hsp).hom r))
    rw [← functionFieldMap_algebraMap_stalk, algebraMap_stalkSpecializes]
  have : IsScalarTower Γ.localRing Γ'.localRing W.functionField :=
    IsScalarTower.of_algebraMap_eq hφK
  have : IsScalarTower k Γ.localRing Γ'.localRing := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    have h : (Scheme.ΓSpecIso (.of k)).inv ≫ (g ≫ sX).appTop ≫
          W.presheaf.germ ⊤ Γ'.genericPoint (Opens.mem_top _) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫
          X.presheaf.germ ⊤ Γ.genericPoint (Opens.mem_top _)) ≫ φ := by
      simp only [φ, Scheme.Hom.comp_appTop, Category.assoc,
        TopCat.Presheaf.germ_stalkSpecializes_assoc, Scheme.Hom.germ_stalkMap]
      rfl
    exact congrArg CommRingCat.Hom.hom h
  have : IsScalarTower k Γ.localRing W.functionField := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [IsScalarTower.algebraMap_apply k X.functionField W.functionField,
      IsScalarTower.algebraMap_apply k Γ.localRing X.functionField]
    rfl
  have hunr : Algebra.FormallyUnramified Γ.localRing Γ'.localRing :=
    formallyUnramified_stalkSpecializes_comp_stalkMap g hsp
  have := Γ.isDiscreteValuationRing_localRing
  obtain ⟨σ, hσ, h0⟩ := Γ.exists_topForms_generator hd'
  have hspan : Submodule.span X.functionField
      {topFormsMap k Γ.localRing X.functionField d σ} = ⊤ :=
    span_singleton_topFormsMap (nonZeroDivisors Γ.localRing) hσ
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_formallyEtale (k := k)
    (K' := W.functionField) hrank
  have hgen := MMP.Threefold.Mori.Helpers.IsPullbackGenerator.of_span hω hspan h0
  have hord : ∀ x : X.functionField, W.ord (algebraMap X.functionField W.functionField x)
      Γ'.genericPoint = X.ord x Γ.genericPoint := fun x => by
    rw [← hΓ]
    exact ord_functionFieldMap_of_etale g Γ'.coheight_genericPoint
      (hΓ ▸ Γ.coheight_genericPoint) x
  exact ordAt_pullbackForms_eq_of_span (k := k) hσ (span_singleton_topFormsMap_eq_top hσ)
    Γ.ord_mul_of_ne_zero (fun _ ha => Γ.ord_algebraMap_of_isUnit ha)
    Γ'.ord_mul_of_ne_zero (fun _ ha => Γ'.ord_algebraMap_of_isUnit ha) hord hgen τ

end MMP.Mori.PrimeDivisor
