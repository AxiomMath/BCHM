module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Defs
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import MMP.AlgebraicGeometry.Toric.MonoidChart
public import MMP.Analysis.Convex.RationalCone.InteriorLatticePoint
public import MMP.Analysis.Convex.RationalCone.ToricMonoidGenerates
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.CentreNonzero
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.MonoidCharts
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Smooth
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.Varieties
public import MMP.RingTheory.MonoidAlgebra.ToricMonoidOfNormal
public import MMP.AlgebraicGeometry.Resolution.ResolutionFunctor.TorusStableCentres
public import MMP.Analysis.Convex.RationalCone.SubmonoidDualCone
public import MMP.AlgebraicGeometry.Toric.Smooth.SmoothOfSmoothCone
public import MMP.Analysis.Convex.RationalCone.ToricMonoidDualPresentation
public import MMP.AlgebraicGeometry.Toric.OrbitIdealPrime
public import MMP.AlgebraicGeometry.Toric.Smooth.SmoothnessCriterion
public import MMP.AlgebraicGeometry.Toric.IsVariety
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.RingTheory.MonoidAlgebra.LatticeLaurentPolynomial
public import MMP.AlgebraicGeometry.Toroidal.Chart.ExistsSmoothChartAux

/-!
# The resolution of an affine toric variety is covered by smooth toric charts

Let `𝓑𝓡` be a resolution functor over a field `k`, `σ ⊆ N_ℝ` a cone, `X_σ` its affine toric
variety and `Π : X' → X_σ` the composite of the blow-up sequence `𝓑𝓡(X_σ)`. Then `X'` is covered
by the images of open immersions `ι : X_τ → X'` with `τ ⊆ σ` a smooth cone and
`Π ∘ ι = X_{id_N}`, the toric morphism of the identity of `N`.

The centres of `𝓑𝓡(X_σ)` are torus stable, so `X'` is covered by monoid charts `Spec k[S] → X'`
over `X_σ`. Each `Spec k[S]` is open in the smooth `X'`, hence normal, so `S = P_τ` for the cone
`τ = S^∨` (`AddSubmonoid.eq_toricMonoid_of_isNormal`); `τ ⊆ σ` because `P_σ ⊆ S`, and `τ` is smooth
by the smoothness criterion
`PointedCone.IsRationalPolyhedral.isSmooth_of_mem_zeroLocus_orbitIdeal_mem_smoothLocus`.

## Main results

* `Resolution.ResolutionFunctor.exists_isSmooth_isOpenImmersion_mem_range`: every point of the last
  scheme of `𝓑𝓡(X_σ)` lies in the image of an open immersion `ι : X_τ → X'` with `τ ≤ σ` smooth and
  `ι ≫ Π = X_{id_N}`.

## Implementation notes

Kollár works over `ℂ` with `N_ℝ = ℝ ⊗ N`; the statement is made over an arbitrary field `k` and
for `N_𝕜 = 𝕜 ⊗[ℤ] N` with `𝕜` a linearly ordered field. The lattices are a finite free
`ℤ`-module `N` and a group `M` perfectly paired with it by `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`. A cone is a
salient rational polyhedral pointed cone. The scheme `X_σ` is a `k`-scheme by `Spec` of the
algebra map `k → k[P_σ]`; that it is a disjoint union of varieties is passed explicitly, since
`𝓑𝓡` is only defined on such schemes. The toric morphism `X_{id_N}` is `toricMorphism` for
`φ = id_N` and its dual `ψ = id_M` for the pairing `p`.

## References

* [J. Kollár, *Lectures on resolution of singularities*, Thm. 3.36]
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §11.1
-/

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace MMP.Resolution.ResolutionFunctor

section Torus

open MMP MMP.Mori

private theorem algebraSmooth_addMonoidAlgebra {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Algebra.Smooth k (AddMonoidAlgebra k M) := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  obtain ⟨hloc, -⟩ :=
    MMP.isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k) b
  letI : Algebra (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) (AddMonoidAlgebra k M) :=
    (MvPolynomial.aeval (R := k) fun i ↦ AddMonoidAlgebra.of' k M (b i)).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) := IsScalarTower.of_algebraMap_eq (fun r => by
    simp [RingHom.algebraMap_toAlgebra])
  haveI : Algebra.Smooth (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
      (AddMonoidAlgebra k M) :=
    Algebra.Smooth.of_isLocalization_Away
      (∏ i, MvPolynomial.X i : MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k)
  exact Algebra.Smooth.comp k (MvPolynomial (Module.Free.ChooseBasisIndex ℤ M) k) _

private theorem smooth_spec_addMonoidAlgebra {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) :
      Spec (.of (AddMonoidAlgebra k M)) ⟶ Spec (.of k)) := by
  haveI := algebraSmooth_addMonoidAlgebra (k := k) (M := M)
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.2 inferInstance

/-- The smooth locus of an affine toric variety is nonempty: it contains the torus. -/
private theorem smoothLocus_nonempty {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M : Type u} [AddCommGroup M] {N : Type*} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] [Module.Free ℤ M] [Module.Finite ℤ M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) :
    (smoothLocus (Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))  :
      affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of k)) :
      Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).Nonempty := by
  classical
  obtain ⟨m₀, hm₀, hm⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_toricMonoid_one_le_ray_generator p hσ hσs
  have hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf p ρ σ →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → 1 ≤ p m₀ v :=
    fun ρ v hρ _ h => hm ρ hρ v h
  set ι : Spec (.of (AddMonoidAlgebra k M)) ⟶
      affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) :=
    Spec.map (CommRingCat.ofHom (supportedSubalgebra k (toricMonoid 𝕜 p
      (σ : Set (𝕜 ⊗[ℤ] N)))).val.toRingHom) with hι
  haveI : IsOpenImmersion ι :=
    (PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen (k := k)
      p hσ hσs hm₀ hray).1
  have hιcomp : ι ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) :=
    MMP.ExistsSmoothToroidalChart.spec_map_algHom_comp_structure k _ _
      (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))).val
  haveI : Smooth (ι ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))) := by
    rw [hιcomp]; exact smooth_spec_addMonoidAlgebra
  obtain ⟨s⟩ : Nonempty (Spec (.of (AddMonoidAlgebra k M))) := inferInstance
  exact ⟨ι.base s, MMP.ExistsSmoothToroidalChart.smoothLocus_base_of_mem_comp _ ι s
    (mem_smoothLocus_iff.2 ⟨⊤, trivial, inferInstance⟩)⟩

end Torus

section Chart

open MMP MMP.Mori

/-- Once the monoid of a chart is `P_τ`, the chart is the affine toric variety of `τ`. -/
private theorem exists_of_monoidChart_aux {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {M : Type u} [AddCommGroup M] [IsAddTorsionFree M]
    {N : Type*}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (hτ : PointedCone.IsRationalPolyhedral τ)
    (hτs : (τ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient) (hτσ : τ ≤ σ) {S : AddSubmonoid M}
    (hS : S = toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))
    (hle : toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ≤ S) {Y : Scheme.{u}}
    (ρ : Y ⟶ affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (ι : Spec (.of (supportedSubalgebra k S)) ⟶ Y) (hι : IsOpenImmersion ι)
    (hcomp : ι ≫ ρ = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
      (fun _ hx => AddMonoidAlgebra.supported_mono (R := k) (S := k) hle hx :
        supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) ≤
          supportedSubalgebra k S)).toRingHom))
    (hsm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))) :
    PointedCone.IsSmooth τ ∧
      ∃ ι' : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) ⟶ Y, IsOpenImmersion ι' ∧
        ι' ≫ ρ = toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl)
            (fun v hv => by rw [LinearMap.baseChange_id]; exact hτσ hv) ∧
        Set.range ι'.base = Set.range ι.base := by
  subst hS
  refine ⟨?_, ι, hι, ?_, rfl⟩
  · let s : PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)))) :=
      ⟨orbitIdeal k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) (τ : Set (𝕜 ⊗[ℤ] N)),
        isPrime_orbitIdeal k 𝕜 p (subset_refl _)⟩
    refine PointedCone.IsRationalPolyhedral.isSmooth_of_mem_zeroLocus_orbitIdeal_mem_smoothLocus
      p hτ hτs s ((PrimeSpectrum.mem_zeroLocus _ _).2 le_rfl) ?_
    haveI := hsm
    exact mem_smoothLocus_iff.2 ⟨⊤, trivial, inferInstance⟩
  · rw [hcomp]
    unfold toricMorphism
    congr 3
    ext x
    simp
    rfl

/-- A monoid chart of a morphism `ρ` to `X_σ` which is smooth over `k` is an affine toric variety
`X_τ` of a smooth cone `τ ≤ σ`, with the toric morphism of the identity as structure map. -/
private theorem exists_of_monoidChart {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {N : Type*} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    {Y : Scheme.{u}} (ρ : Y ⟶ affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    [Smooth (ρ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))))]
    (c : MonoidChart ρ) :
    ∃ (τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (hτ : τ ≤ σ), PointedCone.IsSmooth τ ∧
      ∃ ι : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) ⟶ Y, IsOpenImmersion ι ∧
        ι ≫ ρ = toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl)
            (fun v hv => by rw [LinearMap.baseChange_id]; exact hτ hv) ∧
        Set.range ι.base = Set.range c.ι.base := by
  classical
  obtain ⟨S, hfg, hle, ι, hι, hcomp⟩ := c
  haveI := hι
  have hSM : ∀ m : M, ∃ s ∈ S, ∃ s' ∈ S, m = s - s' := fun m => by
    obtain ⟨a, ha, b, hb, h⟩ := exists_mem_toricMonoid_sub_eq p hσ hσs m
    exact ⟨a, hle ha, b, hle hb, h.symm⟩
  have hstr : ι ≫ ρ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) =
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))) := by
    rw [← Category.assoc, hcomp]
    exact MMP.ExistsSmoothToroidalChart.spec_map_algHom_comp_structure k _ _ _
  haveI hsm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S)))) := by
    rw [← hstr]; infer_instance
  haveI : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  haveI : IsNormal (Spec (.of k)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed k)
  haveI : IsNormal (Spec (.of (supportedSubalgebra k S))) :=
    isNormal_of_smooth (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k S))))
  have heq := AddSubmonoid.eq_toricMonoid_of_isNormal (k := k) (𝕜 := 𝕜) p hfg hSM
  obtain ⟨hτ, hτs⟩ := AddSubmonoid.isRationalPolyhedral_dualConeBaseChange_and_salient
    (𝕜 := 𝕜) p hfg hSM
  have hτσ : (dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (S : Set M)) :
      _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) ≤ σ := by
    obtain ⟨F, hF, -, hσF⟩ :=
      PointedCone.IsRationalPolyhedral.exists_finset_subset_toricMonoid_dual_eq_hull p hσ
    intro u hu
    rw [hσF]
    rw [PointedCone.mem_dual] at hu ⊢
    rintro _ ⟨m, hm, rfl⟩
    exact hu ⟨m, hle (hF hm), rfl⟩
  obtain ⟨hsmτ, ι', hι', hc', hr'⟩ := exists_of_monoidChart_aux (k := k) p
    (dualConeBaseChange 𝕜 p (TensorProduct.mk ℤ 𝕜 M 1 '' (S : Set M)) :
      _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) hτ hτs hτσ heq hle ρ ι hι hcomp hsm
  exact ⟨_, hτσ, hsmτ, ι', hι', hc', hr'⟩

end Chart

section Induction

open CategoryTheory.Limits MMP

/-- The family of morphisms `a_i : T × X_i → X_i` along a blow-up sequence, as in
`exists_coaction_toFun_spec`. -/
private def GoodSeq {k : Type u} [Field k] {T : Scheme.{u}} (tN : T ⟶ Spec (.of k))
    {Y : Scheme.{u}} (B : ClosedBlowupSequence Y) :
    ∀ s : Y ⟶ Spec (.of k), (pullback tN s ⟶ Y) → Prop :=
  ClosedBlowupSequence.rec
    (motive := fun (Y : Scheme.{u}) (_ : ClosedBlowupSequence Y) =>
      ∀ s : Y ⟶ Spec (.of k), (pullback tN s ⟶ Y) → Prop)
    (fun _ _ _ => True)
    (fun {Y} Z _ ih s a =>
      Z.comap a = Z.comap (pullback.snd tN s) ∧
        ∃ a' : pullback tN (blowUpToBase Z ≫ s) ⟶ blowUp Z,
          a' ≫ blowUpToBase Z =
              pullback.map _ _ _ _ (𝟙 _) (blowUpToBase Z) (𝟙 _) (by simp) (by simp) ≫ a ∧
            ih (blowUpToBase Z ≫ s) a')
    B

/-- The covering statement along a blow-up sequence, as in `exists_monoidChart_coaction_comm`. -/
private def ChartSeq {k : Type u} [Field k] {T X : Scheme.{u}} (tN : T ⟶ Spec (.of k))
    (sX : X ⟶ Spec (.of k))
    (Charts : ∀ {Y : Scheme.{u}} (ρ : Y ⟶ X), (pullback tN (ρ ≫ sX) ⟶ Y) → Prop)
    {Y : Scheme.{u}} (B : ClosedBlowupSequence Y) :
    ∀ ρ : Y ⟶ X, (pullback tN (ρ ≫ sX) ⟶ Y) → Prop :=
  ClosedBlowupSequence.rec
    (motive := fun Y _ => ∀ ρ : Y ⟶ X, (pullback tN (ρ ≫ sX) ⟶ Y) → Prop)
    (fun _ ρ a => Charts ρ a)
    (fun {Y} Z _ ih ρ a => Charts ρ a ∧ (IsIntegral Y → Z ≠ ⊥ →
      Z.comap a = Z.comap (pullback.snd _ _) →
      ∀ a' : pullback tN ((blowUpToBase Z ≫ ρ) ≫ sX) ⟶ blowUp Z,
        a' ≫ blowUpToBase Z = pullback.map _ _ _ _ (𝟙 _) (blowUpToBase Z) (𝟙 _)
          (by simp) (by simp) ≫ a →
        ih (blowUpToBase Z ≫ ρ) a'))
    B

/-- Combining the two recursive descriptions along a sequence all of whose centres are nonzero. -/
private theorem exists_charts_of_seq {k : Type u} [Field k] {T X : Scheme.{u}}
    (tN : T ⟶ Spec (.of k)) (sX : X ⟶ Spec (.of k))
    (Charts : ∀ {Y : Scheme.{u}} (ρ : Y ⟶ X), (pullback tN (ρ ≫ sX) ⟶ Y) → Prop) :
    ∀ {Y : Scheme.{u}} (B : ClosedBlowupSequence Y) (ρ : Y ⟶ X)
      (a : pullback tN (ρ ≫ sX) ⟶ Y), GoodSeq tN B (ρ ≫ sX) a → ChartSeq tN sX Charts B ρ a →
      AlgebraicGeometry.IsVariety k (ρ ≫ sX) →
      (∀ (P : ClosedBlowupSequence Y) (Z : P.target.IdealSheafData)
        (C : ClosedBlowupSequence (blowUp Z)), B = P.append (.cons Z C) → Z ≠ ⊥) →
      ∃ a' : pullback tN ((B.toBase ≫ ρ) ≫ sX) ⟶ B.target, Charts (B.toBase ≫ ρ) a' := by
  intro Y B
  induction B with
  | nil Y => intro ρ a _ h _ _; exact ⟨a, h⟩
  | cons Z B ih =>
    intro ρ a hG hC hv hne
    obtain ⟨hcomap, a', ha', hG'⟩ := hG
    obtain ⟨hc, hC'⟩ := hC
    haveI := hv
    have hZ : Z ≠ ⊥ := hne (.nil _) Z B rfl
    obtain ⟨hv', -⟩ :=
      MMP.Blowup.isVariety_blowUp_and_isProjective_and_isEffectiveCartierDivisor_and_isIso
        (ρ ≫ sX) Z hZ
    exact ih (blowUpToBase Z ≫ ρ) a' hG' (hC' inferInstance hZ hcomap a' ha') hv'
      (fun P Z' C h => hne (.cons Z P) Z' C (congrArg (ClosedBlowupSequence.cons Z) h))

/-- The covering statement of `exists_monoidChart_coaction_comm` at one stage. -/
private def MCharts {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {M : Type u} [AddCommGroup M] {N : Type*} [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (𝕜 ⊗[ℤ] N)) {Y : Scheme.{u}}
    (ρ : Y ⟶ affineToricVariety k 𝕜 p σ)
    (a : pullback (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
      (ρ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid 𝕜 p σ))))) ⟶ Y) : Prop :=
  ∀ y : Y, ∃ c : MonoidChart ρ, y ∈ Set.range c.ι.base ∧
    pullback.map (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k c.monoid))))
        (Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))))
        (ρ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
          (toricMonoid 𝕜 p σ))))) (𝟙 _) c.ι (𝟙 _) (by simp)
        (by rw [Category.comp_id, reassoc_of% c.ι_comp, ← Spec.map_comp]; rfl) ≫ a =
      coaction k c.monoid ≫ c.ι

end Induction

/-- **The resolution of an affine toric variety is covered by smooth toric charts.** Let `𝓑𝓡` be
a resolution functor over `k`, `σ ⊆ 𝕜 ⊗[ℤ] N` a salient rational polyhedral cone, and
`Π : X' → X_σ` the composite of `𝓑𝓡(X_σ)`. Then every point of `X'` lies in the image of an open
immersion `ι : X_τ → X'` with `τ ≤ σ` a smooth cone and `ι ≫ Π = X_{id_N}`. -/
@[mmp "lem_tsr_res2_toric_br_charts"]
public theorem exists_isSmooth_isOpenImmersion_mem_range {k : Type u} [Field k]
    (BR : ResolutionFunctor k) {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type u} [AddCommGroup M] {N : Type*} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (hX : IsDisjointUnionOfVarieties (Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))) :
      affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of k)))
    (x : (BR.toFun _ hX).target) :
    ∃ (τ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (hτ : τ ≤ σ), PointedCone.IsSmooth τ ∧
      ∃ ι : affineToricVariety k 𝕜 p (τ : Set (𝕜 ⊗[ℤ] N)) ⟶ (BR.toFun _ hX).target,
        IsOpenImmersion ι ∧
        ι ≫ (BR.toFun _ hX).toBase =
          toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl)
            (fun v hv => by rw [LinearMap.baseChange_id]; exact hτ hv) ∧
        x ∈ Set.range ι.base := by
  classical
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : IsAddTorsionFree M := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  let X := affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))
  let sX : X ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom
    (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
  let tN : Spec (.of (AddMonoidAlgebra k M)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)))
  have hvar : AlgebraicGeometry.IsVariety k sX := isVariety_affineToricVariety p hσ
  have hsm : (MMP.Mori.smoothLocus sX : Set X).Nonempty := smoothLocus_nonempty p hσ hσs
  have hbot : MMP.Mori.smoothLocus sX ≠ ⊥ := by
    intro h0
    obtain ⟨x, hx⟩ := hsm
    have : x ∈ (⊥ : X.Opens) := h0 ▸ hx
    exact this
  have hsv := BR.isSmoothVariety_toBase_comp sX hX hsm
  have hG : GoodSeq tN (BR.toFun sX hX) sX (coaction k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    exists_coaction_toFun_spec BR (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) hX
  have hQ : ChartSeq tN sX (fun {Y} ρ a => MCharts p (σ : Set (𝕜 ⊗[ℤ] N)) ρ a)
      (BR.toFun sX hX) (𝟙 X) (coaction k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :=
    ClosedBlowupSequence.exists_monoidChart_coaction_comm p hσ hσs (BR.toFun sX hX)
  have hne : ∀ (P : ClosedBlowupSequence X) (Z : P.target.IdealSheafData)
      (C : ClosedBlowupSequence (blowUp Z)), BR.toFun sX hX = P.append (.cons Z C) → Z ≠ ⊥ :=
    fun P Z C h => ne_bot_of_toFun_eq_append_cons BR sX hX hbot P Z C h
  obtain ⟨a', ha'⟩ := exists_charts_of_seq tN sX (fun {Y} ρ a => MCharts p (σ : Set (𝕜 ⊗[ℤ] N)) ρ a)
    (BR.toFun sX hX) (𝟙 X) (coaction k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) hG hQ hvar hne
  obtain ⟨c, hxc, -⟩ := ha' x
  haveI : Smooth (((BR.toFun sX hX).toBase ≫ 𝟙 X) ≫ sX) := by
    rw [Category.comp_id]; exact hsv.toSmooth
  obtain ⟨τ, hτ, hsmτ, ι, hι, hcomp, hrange⟩ := exists_of_monoidChart p hσ hσs _ c
  refine ⟨τ, hτ, hsmτ, ι, hι, ?_, ?_⟩
  · rw [Category.comp_id] at hcomp; exact hcomp
  · rw [hrange]; exact hxc

end MMP.Resolution.ResolutionFunctor
