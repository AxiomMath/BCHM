module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.Defs
public import MMP.AlgebraicGeometry.Morphisms.Smooth.PullbackGenericPointDimension
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.AlgebraicGeometry.Toric.Boundary.Subcone
public import MMP.AlgebraicGeometry.Morphisms.Etale.PureCodimOneDescent
public import MMP.AlgebraicGeometry.Toric.Boundary.UnionToricDivisors
public import MMP.AlgebraicGeometry.Toric.Divisor.IsPrimeDivisor

/-!
# Components of the preimage of a divisor under a chartwise toric morphism

Let `X`, `Y`, `B` be schemes, `f : Y → B` a morphism, `D_Y` a divisor on `Y`, `D_B` a divisor on
`B`, and `ρ : X → Y` a morphism that is chartwise toric over `(f, D_Y, D_B)` (`IsChartwiseToric`).
Then every irreducible component `C` of `ρ⁻¹(Supp D_Y)` is a prime divisor of `X`.

Codimension one is checked locally at a closed point `x ∈ C`. Chartwise toricity at `x` provides an
étale morphism `W → Y`, a smooth morphism from `W` to the affine toric variety `X_σ` of a cone `σ`,
a scheme `X'` over `X_σ` with `X ×_Y W ≅ X' ×_{X_σ} W`, and an open immersion `X_τ → X'` of the
affine toric variety of a smooth cone `τ ⊆ σ`. Write `∂X_τ` for the toric boundary of `X_τ`. On the
open subscheme `O` of `X ×_Y W` lying over `X_τ`, the projection `ζ : O → X_τ` is smooth, and the
preimage of `ρ⁻¹(Supp D_Y)` in `O` is `ζ⁻¹(∂X_τ)`, since the toric morphism `X_τ → X_σ` pulls the
toric boundary of `X_σ` back to `∂X_τ`. As `∂X_τ` is the finite union of the prime toric divisors
of `X_τ`, every irreducible component of `ζ⁻¹(∂X_τ)` has codimension one, and this descends along
the étale projection `O → X` to `C`, which meets the image of `O` at `x`.

## Main results

* `IsChartwiseToric.exists_primeDivisor_support_eq`: every irreducible component of
  `ρ⁻¹(Supp D_Y)` is the support of a prime divisor of `X`.

## Implementation notes

* An irreducible component of the closed set `ρ⁻¹(Supp D_Y)` is a maximal irreducible subset of
  it, as in `Etale.coheight_eq_one_of_components_preimage`. A prime divisor of `X` is recorded by
  its ideal sheaf (`Mori.PrimeDivisor`), so "`C` is a prime divisor" is the statement that `C` is
  the support of some prime divisor; the prime divisor is then `C` with its reduced structure.
* In [AK00], `X` and `Y` are normal varieties, `(B, D_B)` is an snc pair and `D_Y` is a reduced
  divisor. None of these is needed beyond what the charts of `IsChartwiseToric` carry, except that
  `X` is noetherian: local noetherianity makes the étale projection `O → X` preserve the dimension
  of local rings, and quasi-compactness provides a closed point on `C`. So only `IsNoetherian X` is
  assumed.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

section Aux

open TopologicalSpace

/-- Let `g : W ⟶ Y` be étale and `h : W ⟶ S` smooth, with an isomorphism `θ : X ×_Y W ≅ X' ×_S W`
over `W` and an open immersion `ι : X_τ ⟶ X'`. If the preimage in `W` of `Z ⊆ Y` under `g` is the
preimage of `B_σ ⊆ S` under `h`, the preimage of `B_σ` in `X_τ` is `B_τ`, and every point of `B_τ`
lies on a prime divisor of `X_τ` contained in `B_τ`, then every component `C` of `ρ⁻¹(Z)` through
the image of a point of `X ×_Y W` landing in `ι(X_τ)` has codimension one. -/
private lemma coheight_eq_one_core {X Y S X' Xτ W : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Xτ]
    (ρ : X ⟶ Y) (g : W ⟶ Y) [Etale g] (h : W ⟶ S) [Smooth h] (ρ' : X' ⟶ S)
    (θ : pullback ρ g ≅ pullback ρ' h) (hθ : θ.hom ≫ pullback.snd ρ' h = pullback.snd ρ g)
    (ι : Xτ ⟶ X') [IsOpenImmersion ι]
    (Zs : Closeds Y) (Bσ : Set S) (Bτ : Set Xτ)
    (hg : g.base ⁻¹' (Zs : Set Y) = h.base ⁻¹' Bσ) (hB : (ι ≫ ρ').base ⁻¹' Bσ = Bτ)
    (hBτ : ∀ z ∈ Bτ, ∃ E : Mori.PrimeDivisor Xτ, z ∈ (E.support : Set Xτ) ∧
      (E.support : Set Xτ) ⊆ Bτ)
    (C : IrreducibleCloseds X)
    (hC : Maximal (fun T : Set X => IsIrreducible T ∧ T ⊆ ρ.base ⁻¹' (Zs : Set Y)) (C : Set X))
    (x : ↥(pullback ρ g)) (hxC : (pullback.fst ρ g).base x ∈ (C : Set X))
    (hx : (θ.hom ≫ pullback.fst ρ' h).base x ∈ Set.range ι.base) :
    Order.coheight C = 1 := by
  classical
  let Z := pullback (ι ≫ ρ') h
  let ζ : Z ⟶ Xτ := pullback.fst (ι ≫ ρ') h
  let m : Z ⟶ pullback ρ' h :=
    pullback.lift (pullback.fst _ _ ≫ ι) (pullback.snd _ _) (by
      rw [Category.assoc, pullback.condition])
  have hm1 : m ≫ pullback.fst ρ' h = ζ ≫ ι := pullback.lift_fst _ _ _
  have hm2 : m ≫ pullback.snd ρ' h = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hpb : IsPullback ζ m ι (pullback.fst ρ' h) := by
    refine (IsPullback.of_right (h₁₁ := m) (h₁₂ := pullback.snd ρ' h)
      (v₁₁ := pullback.fst (ι ≫ ρ') h) (v₁₂ := pullback.fst ρ' h) (v₁₃ := h)
      (h₂₁ := ι) (h₂₂ := ρ') ?_ ?_ ?_).flip
    · rw [hm2]
      exact (IsPullback.of_hasPullback (ι ≫ ρ') h).flip
    · rw [hm1]
    · exact (IsPullback.of_hasPullback ρ' h).flip
  haveI : IsOpenImmersion m := MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb ‹_›
  let e : Z ⟶ X := m ≫ θ.inv ≫ pullback.fst ρ g
  haveI : Etale e := inferInstance
  haveI : Smooth ζ :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback (ι ≫ ρ') h).flip ‹_›
  have hex : ∃ z : Z, e.base z = (pullback.fst ρ g).base x := by
    obtain ⟨a, ha⟩ := hx
    obtain ⟨z, hz1, hz2⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := ι) (g := pullback.fst ρ' h) a (θ.hom.base x) ha
    let ei := hpb.isoPullback
    have h1 : ei.inv ≫ m = pullback.snd ι (pullback.fst ρ' h) := by
      rw [Iso.inv_comp_eq, ← hpb.isoPullback_hom_snd]
    refine ⟨ei.inv.base z, ?_⟩
    have h3 : m.base (ei.inv.base z) = θ.hom.base x :=
      (congrArg (fun f => f.base z) h1).trans hz2
    show (pullback.fst ρ g).base (θ.inv.base (m.base (ei.inv.base z))) = _
    rw [h3]
    have : θ.hom ≫ θ.inv = 𝟙 _ := θ.hom_inv_id
    exact congrArg (fun f => (pullback.fst ρ g).base (f.base x)) this
  have hinv : θ.inv ≫ pullback.snd ρ g = pullback.snd ρ' h := by
    rw [Iso.inv_comp_eq, hθ]
  have he_rho : e ≫ ρ = pullback.snd (ι ≫ ρ') h ≫ g := by
    calc e ≫ ρ = m ≫ θ.inv ≫ (pullback.fst ρ g ≫ ρ) := by simp [e]
      _ = m ≫ θ.inv ≫ (pullback.snd ρ g ≫ g) := by rw [pullback.condition]
      _ = (m ≫ (θ.inv ≫ pullback.snd ρ g)) ≫ g := by simp
      _ = pullback.snd (ι ≫ ρ') h ≫ g := by rw [hinv, hm2]
  have hkey : ∀ z : Z, e.base z ∈ ρ.base ⁻¹' (Zs : Set Y) ↔ ζ.base z ∈ Bτ := by
    intro z
    rw [← hB]
    have h1 : ρ.base (e.base z) = g.base ((pullback.snd (ι ≫ ρ') h).base z) :=
      congrArg (fun φ => φ.base z) he_rho
    have h2 : h.base ((pullback.snd (ι ≫ ρ') h).base z) = (ι ≫ ρ').base (ζ.base z) :=
      congrArg (fun φ => φ.base z) (pullback.condition (f := ι ≫ ρ') (g := h)).symm
    show ρ.base (e.base z) ∈ (Zs : Set Y) ↔ ζ.base z ∈ (ι ≫ ρ').base ⁻¹' Bσ
    rw [h1, ← Set.mem_preimage, hg, Set.mem_preimage, h2]
    rfl
  let Zc : Closeds X := ⟨ρ.base ⁻¹' (Zs : Set Y), Zs.isClosed.preimage ρ.continuous⟩
  refine MMP.Etale.coheight_eq_one_of_components_preimage e Zc ?_ C hC ?_
  · intro C' hC'
    set e0 := irreducibleSetEquivPoints (α := Z) with he0
    set η : Z := e0 C' with hη
    have hCe : e0.symm η = C' := e0.symm_apply_apply C'
    have hC'η : (C' : Set Z) = closure {η} := by rw [← hCe]; rfl
    have hgen : IsGenericPoint η (C' : Set Z) := hC'η.symm
    have hηmem : η ∈ (C' : Set Z) := hC'η ▸ subset_closure rfl
    have hηZ : ζ.base η ∈ Bτ := (hkey η).mp (hC'.1.2 hηmem)
    obtain ⟨E, hE1, hE2⟩ := hBτ _ hηZ
    have hEcl : IsClosed (E.support : Set Xτ) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
    have hmax : Maximal (fun T : Set Z => IsIrreducible T ∧ T ⊆ ζ.base ⁻¹' (E.support : Set Xτ))
        (C' : Set Z) := by
      refine ⟨⟨hC'.1.1, ?_⟩, ?_⟩
      · rw [hC'η]
        exact closure_minimal (Set.singleton_subset_iff.mpr hE1) (hEcl.preimage ζ.continuous)
      · rintro T ⟨hT1, hT2⟩ hle
        exact hC'.2 ⟨hT1, fun z hz => (hkey z).mpr (hE2 (hT2 hz))⟩ hle
    have hFη : IsGenericPoint E.genericPoint (E.support : Set Xτ) :=
      (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
    have hdim := Smooth.ringKrullDim_stalk_eq_of_isGenericPoint_of_maximal ζ hFη hmax hgen
    have h1 : ringKrullDim (Xτ.presheaf.stalk E.genericPoint) = 1 := by
      rw [ringKrullDim_stalk_eq_coheight, E.coheight_genericPoint]
      rfl
    have h2 := ringKrullDim_stalk_eq_coheight η
    rw [h1] at hdim
    rw [hdim] at h2
    have h3 : Order.coheight η = 1 := by exact_mod_cast h2.symm
    rw [← h3, ← hCe]
    exact Order.coheight_orderIso e0.symm η
  · obtain ⟨z, hz⟩ := hex
    exact ⟨_, hxC, z, hz⟩

/-- A smooth cone is rational polyhedral. -/
private lemma isRationalPolyhedral_of_isSmooth {N : Type*} [AddCommGroup N]
    {τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hτ : PointedCone.IsSmooth τ) :
    PointedCone.IsRationalPolyhedral τ := by
  classical
  obtain ⟨n, b, r, -, rfl⟩ := hτ
  refine ⟨(Finset.univ.filter (fun i : Fin n => (i : ℕ) < r)).image b, ?_⟩
  congr 1
  ext v
  simp only [Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
    Set.mem_setOf_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨b i, ⟨i, hi, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Every point of the toric boundary of a rational polyhedral cone lies on a prime divisor
contained in the boundary. -/
private lemma exists_primeDivisor_support_subset_toricBoundary {k : Type u} [Field k] {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    {τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hτ : PointedCone.IsRationalPolyhedral τ)
    (hτs : (τ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (z : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (τ : Set (ℝ ⊗[ℤ] N)))
    (hz : z ∈ ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) τ).support :
      Set (affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (τ : Set (ℝ ⊗[ℤ] N))))) :
    ∃ E : Mori.PrimeDivisor (affineToricVariety k ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (τ : Set (ℝ ⊗[ℤ] N))),
      z ∈ (E.support : Set _) ∧
      (E.support : Set _) ⊆ ((toricBoundary k ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) τ).support : Set _) := by
  rw [PointedCone.IsRationalPolyhedral.coe_support_toricBoundary k hτ] at hz ⊢
  obtain ⟨ρ, hρ, hzρ⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨E, hE⟩ := PointedCone.IsRayOf.exists_primeDivisor_idealSheaf_eq_toricDivisor
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hτ hτs hρ k
  have hEs : (E.support : Set _) = ((toricDivisor k ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (τ : Set (ℝ ⊗[ℤ] N))
      (ρ : Set (ℝ ⊗[ℤ] N))).support : Set _) := by
    rw [← hE]
  refine ⟨E, hEs ▸ hzρ, ?_⟩
  rw [hEs]
  exact Set.subset_iUnion₂ (s := fun (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N))
    (_ : PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ τ) =>
      ((toricDivisor k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (τ : Set (ℝ ⊗[ℤ] N)) (ρ : Set (ℝ ⊗[ℤ] N))).support :
        Set (affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          (τ : Set (ℝ ⊗[ℤ] N))))) ρ hρ

/-- A coheight-one irreducible closed subset is the support of a prime divisor. -/
private lemma exists_primeDivisor_support_eq_of_coheight {X : Scheme.{u}} (C : IrreducibleCloseds X)
    (hC : Order.coheight C = 1) : ∃ E : Mori.PrimeDivisor X, E.support = (C : Set X) := by
  set e := irreducibleSetEquivPoints (α := X) with he
  have hCe : e.symm (e C) = C := e.symm_apply_apply C
  have hCη : (C : Set X) = closure {e C} := by
    have : ((e.symm (e C) : IrreducibleCloseds X) : Set X) = C := by rw [hCe]
    rw [← this]; rfl
  have hco : Order.coheight (e C) = 1 := by rw [Order.coheight_orderIso]; exact hC
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco, ?_⟩
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]

/-- The affine toric variety of a rational polyhedral cone is locally Noetherian. -/
private lemma isLocallyNoetherian_affineToricVariety {k : Type u} [Field k] {M N : Type}
    [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) :
    IsLocallyNoetherian (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))) := by
  classical
  haveI : Module.Free ℤ M :=
    Module.Free.of_equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  haveI : Module.Finite ℤ M :=
    Module.Finite.equiv (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm
  set P := toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)) with hP
  have hfg : P.FG := fg_toricMonoid p hσ
  haveI : Algebra.FiniteType k (supportedSubalgebra k P) := by
    obtain ⟨G, hG, hGfin⟩ := (AddSubmonoid.fg_iff P).mp hfg
    rw [← Subalgebra.fg_iff_finiteType]
    refine ⟨hGfin.toFinset.image (fun m => AddMonoidAlgebra.of' k M m), ?_⟩
    apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro f hf
      simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hf
      obtain ⟨m, hmG, rfl⟩ := hf
      have hmP : m ∈ P := hG ▸ AddSubmonoid.subset_closure hmG
      rw [AddMonoidAlgebra.of'_apply]
      show _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
      rw [AddMonoidAlgebra.supported_eq_span_single]
      exact Submodule.subset_span ⟨m, hmP, rfl⟩
    · intro f hf
      have hf' : f ∈ AddMonoidAlgebra.supported k k (P : Set M) := hf
      rw [AddMonoidAlgebra.supported_eq_span_single] at hf'
      have hle : Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) ≤
          (Algebra.adjoin k (↑(hGfin.toFinset.image
            (fun m => AddMonoidAlgebra.of' k M m)) : Set (AddMonoidAlgebra k M))).toSubmodule := by
        rw [Submodule.span_le]
        rintro _ ⟨m, hm, rfl⟩
        rw [← hG] at hm
        induction hm using AddSubmonoid.closure_induction with
        | mem x hx =>
          refine Algebra.subset_adjoin ?_
          simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image]
          exact ⟨x, hx, rfl⟩
        | zero =>
          have : (AddMonoidAlgebra.single (0 : M) (1 : k)) = 1 := rfl
          simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, this]
          exact Subalgebra.one_mem _
        | add x y hx hy ihx ihy =>
          have : (AddMonoidAlgebra.single (x + y) (1 : k)) =
              AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
            rw [AddMonoidAlgebra.single_mul_single, mul_one]
          simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule] at ihx ihy ⊢
          rw [this]
          exact Subalgebra.mul_mem _ ihx ihy
      exact hle hf'
  haveI : IsNoetherianRing (supportedSubalgebra k P) := Algebra.FiniteType.isNoetherianRing k _
  exact isLocallyNoetherian_Spec.mpr inferInstance

end Aux

/-- Let `ρ : X ⟶ Y` be chartwise toric over `(f, D_Y, D_B)`, with `X` noetherian. Then every
irreducible component `C` of `ρ⁻¹(Supp D_Y)` is a prime divisor of `X`: it is the support of some
prime divisor `E` of `X`. -/
@[mmp "lem_tsr_res2_chartwise_codim_one"]
public theorem IsChartwiseToric.exists_primeDivisor_support_eq {k : Type u} [Field k]
    {X Y B : Scheme.{u}} [IsNoetherian X] {sB : B ⟶ Spec (.of k)} {DB : Divisor B}
    {f : Y ⟶ B} {DY : Divisor Y} {ρ : X ⟶ Y} (hρ : IsChartwiseToric sB DB f DY ρ)
    {C : Set X}
    (hC : Maximal (fun T : Set X => IsIrreducible T ∧ T ⊆ ρ.base ⁻¹' (DY.supp : Set Y)) C) :
    ∃ E : Mori.PrimeDivisor X, E.support = C := by
  classical
  haveI : IsLocallyNoetherian X := AlgebraicGeometry.IsNoetherian.toIsLocallyNoetherian
  haveI : CompactSpace X := AlgebraicGeometry.IsNoetherian.toCompactSpace
  have hCcl : IsClosed C := by
    have : closure C ⊆ C := hC.2 ⟨hC.1.1.closure, closure_minimal hC.1.2
      (DY.supp.isClosed.preimage ρ.continuous)⟩ subset_closure
    exact closure_subset_iff_isClosed.mp this
  obtain ⟨x, hxC, hxcl⟩ := hCcl.exists_closed_singleton hC.1.1.nonempty
  have hxc : x ∈ closedPoints X := hxcl
  obtain ⟨Ch, hCh⟩ := hρ x hxc
  letI := Ch.addCommGroup
  haveI := Ch.free
  haveI := Ch.finite
  obtain ⟨X', ρ', θ, hθ, τ, hτσ, hτsm, ι, hι, hιρ, x', -, hx'1, -, hx'3⟩ := hCh
  haveI := hι
  haveI := Ch.etale_p
  haveI : Etale Ch.q := Ch.isSNCChart.etale
  haveI := Ch.etale_c
  haveI hzs := Ch.isSNCChart.smooth
  haveI : Etale (Ch.p ≫ pullback.fst f Ch.q) := inferInstance
  haveI : Smooth (Ch.c ≫ pullback.fst _ _) := inferInstance
  have hτrp := isRationalPolyhedral_of_isSmooth hτsm
  have hτs : (τ : ConvexCone ℝ (ℝ ⊗[ℤ] Ch.N)).Salient :=
    fun v hv hv0 hnv => Ch.salient v (hτσ hv) hv0 (hτσ hnv)
  haveI : IsLocallyNoetherian (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ Ch.N →ₗ[ℤ] Module.Dual ℤ Ch.N) (τ : Set (ℝ ⊗[ℤ] Ch.N))) :=
    isLocallyNoetherian_affineToricVariety (k := k) LinearMap.id hτrp
  have hB := PointedCone.IsRationalPolyhedral.preimage_toricMorphism_id_support_toricBoundary
    (k := k) (𝕜 := ℝ) (LinearMap.id : Module.Dual ℤ Ch.N →ₗ[ℤ] Module.Dual ℤ Ch.N)
    Ch.isRationalPolyhedral Ch.salient hτrp hτσ
  have hcoh := coheight_eq_one_core ρ (Ch.p ≫ pullback.fst f Ch.q) (Ch.c ≫ pullback.fst _ _) ρ'
    θ hθ ι DY.supp _ _ Ch.preimage_supp (by rw [hιρ]; exact hB)
    (fun z hz => exists_primeDivisor_support_subset_toricBoundary hτrp hτs z hz)
    ⟨C, hC.1.1, hCcl⟩ hC x' (by rw [hx'1]; exact hxC) hx'3
  exact exists_primeDivisor_support_eq_of_coheight ⟨C, hC.1.1, hCcl⟩ hcoh

end MMP
