module
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Morphisms.Etale.DominantSameDimension
public import MMP.AlgebraicGeometry.Toric.Dimension
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DifferentialsRank
public import StacksFrontier.AlgebraicGeometry.Picard.HilbertSchemeSmoothness

/-!
# The relative dimension of a toroidal chart

Let `f : X ⟶ B` be a morphism of integral schemes locally of finite type over a field `k`, and
suppose `f` has a toroidal chart `c` with respect to divisors `D_X` on `X` and `D_B` on `B` at
some point. The chart consists of étale morphisms `W → X` and `V → B`, a smooth coordinate
morphism `V → 𝔸^{k'}`, a rational polyhedral cone `σ` in `N_ℝ` for a lattice `N` of rank `n`, and
an étale morphism `W → X_σ ×_{𝔸^{k'}} V`, where `X_σ` is the affine toric variety of `σ`. Then
`dim X - dim B = n - k'`.

The smooth morphism `V → 𝔸^{k'}` has constant fibre dimension `d`, and so does the smooth
morphism `W → X_σ`, the composite of the étale `W → X_σ ×_{𝔸^{k'}} V` with a base change of
`V → 𝔸^{k'}`. Both morphisms are dominant, so `dim W = dim X_σ + d` and
`dim V = dim 𝔸^{k'} + d`, where `X_σ` and `𝔸^{k'}` have dimensions `n` and `k'`. The étale
morphisms `W → X` and `V → B` of integral schemes preserve dimension.

## Main results

* `ToroidalChart.topologicalKrullDim_add_n_eq_add_finrank`: for a toroidal chart `c`,
  `dim X + c.n = dim B + rank c.N`.

## Implementation notes

* Dimensions are `topologicalKrullDim`, valued in `WithBot ℕ∞`, and the rank of the lattice is
  `Module.finrank ℤ c.N`. The identity `dim X - dim B = n - k'` is written
  `dim X + k' = dim B + n`, which is equivalent because all dimensions involved are finite.
* Abramovich and Karu [AK00] assume that `(B, D_B)` is an snc pair, that `X` is a normal
  variety, that `D_X` is reduced and that the chart is at a closed point. The proof uses only
  that `X` and `B` are integral and locally of finite type over `k`, so these are the hypotheses.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

section Dimension

open TopologicalSpace

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

/-- A dominant morphism sends a generic point of an irreducible source to the generic point of
the target. -/
private lemma isGenericPoint_apply_of_isDominant' {X Y : Scheme.{u}} (f : X ⟶ Y) [IsDominant f]
    {η : X} (hη : IsGenericPoint η Set.univ) : IsGenericPoint (f η) Set.univ := by
  simpa [Set.image_univ, f.denseRange.closure_range] using hη.image f.continuous

/-- For a dominant morphism of irreducible schemes locally of finite type over a field, both
dimensions are natural numbers and the target has the smaller one. -/
private lemma exists_topologicalKrullDim_eq_natCast' (k : Type u) [Field k] {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY] [IrreducibleSpace X] [IrreducibleSpace Y]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) [IsDominant f] :
    ∃ n m : ℕ, topologicalKrullDim X = n ∧ topologicalKrullDim Y = m ∧ m ≤ n := by
  let η : X := genericPoint X
  have hη : IsGenericPoint η Set.univ := genericPoint_spec X
  let ξ : Y := f η
  have hξ : IsGenericPoint ξ Set.univ := isGenericPoint_apply_of_isDominant' f hη
  let : Algebra k (X.residueField η) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop ≫ X.Γevaluation η).hom.toAlgebra
  let : Algebra k (Y.residueField ξ) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ pY.appTop ≫ Y.Γevaluation ξ).hom.toAlgebra
  have hηtrdeg : Algebra.trdeg k (X.residueField η) < Cardinal.aleph0 := by
    let : FinTrdeg k (X.residueField η) := residueField_finTrdeg k pX η
    exact trdeg_lt_aleph0 k _
  let : Algebra (Y.residueField ξ) (X.residueField η) := (f.residueFieldMap η).hom.toAlgebra
  have : IsScalarTower k (Y.residueField ξ) (X.residueField η) := by
    apply IsScalarTower.of_algebraMap_eq'
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop ≫ X.Γevaluation η).hom =
      (f.residueFieldMap η).hom.comp
        ((Scheme.ΓSpecIso (.of k)).inv ≫ pY.appTop ≫ Y.Γevaluation ξ).hom
    have hcat : (Scheme.ΓSpecIso (.of k)).inv ≫ pX.appTop ≫ X.Γevaluation η =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ pY.appTop ≫ Y.Γevaluation ξ) ≫
          f.residueFieldMap η := by
      rw [← hf, Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, Category.assoc,
        Scheme.Γevaluation_naturality f η]
    simpa [CommRingCat.hom_comp, RingHom.comp_assoc] using congrArg CommRingCat.Hom.hom hcat
  have htower : Algebra.trdeg k (Y.residueField ξ) +
      Algebra.trdeg (Y.residueField ξ) (X.residueField η) = Algebra.trdeg k (X.residueField η) :=
    trdeg_add_eq k (Y.residueField ξ)
  have hle : Algebra.trdeg k (Y.residueField ξ) ≤ Algebra.trdeg k (X.residueField η) :=
    htower ▸ le_self_add
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hηtrdeg
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp (hle.trans_lt hηtrdeg)
  refine ⟨n, m, ?_, ?_, by exact_mod_cast hn ▸ hm ▸ hle⟩
  · rw [topologicalKrullDim_eq_trdeg_residueField k X pX η hη, hn, Cardinal.toENat_nat]
    rfl
  · rw [topologicalKrullDim_eq_trdeg_residueField k Y pY ξ hξ, hm, Cardinal.toENat_nat]
    rfl

/-- The reduced closed subscheme on the closure of the image of a dominant morphism is
homeomorphic to the target, so it has the dimension of the target. -/
private lemma topologicalKrullDim_subscheme_closure_range' {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsDominant f] :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal
      (Closeds.closure (Set.range (fun x : X => f x)))).subscheme = topologicalKrullDim Y := by
  set I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range (fun x : X => f x)))
  have hsurj : Function.Surjective I.subschemeι := by
    rw [← Set.range_eq_univ, I.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_closure]
    exact f.denseRange.closure_range
  exact (isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨I.subschemeι.isEmbedding, hsurj⟩).topologicalKrullDim_eq

/-- **Dimension of the source of a dominant morphism with constant fibre dimension.** If
`f : Y ⟶ S` is a dominant morphism of irreducible schemes locally of finite type over `k` whose
fibres have dimension `d` at every point of `Y`, then `dim Y = dim S + d`. -/
private theorem topologicalKrullDim_eq_add_of_forall_fiberDimensionAt_eq (k : Type u) [Field k]
    {Y S : Scheme.{u}} (pY : Y ⟶ Spec (.of k)) (pS : S ⟶ Spec (.of k))
    [LocallyOfFiniteType pY] [LocallyOfFiniteType pS] [IrreducibleSpace Y] [IrreducibleSpace S]
    (f : Y ⟶ S) (hf : f ≫ pS = pY) [IsDominant f] (d : ℕ)
    (h : ∀ y : Y, topologicalKrullDimAt (f.fiber (f y)) (f.asFiber y) = d) :
    topologicalKrullDim Y = topologicalKrullDim S + d := by
  obtain ⟨n, m, hn, hm, hmn⟩ := exists_topologicalKrullDim_eq_natCast' k pY pS f hf
  have hI := topologicalKrullDim_subscheme_closure_range' f
  let η : Y := genericPoint Y
  have hη : IsGenericPoint η Set.univ := genericPoint_spec Y
  have hup := topologicalKrullDim_le_fiber_add_imageClosure k pY pS f hf η
  rw [hI, h] at hup
  have hgen := topologicalKrullDim_fiber_genericPoint_eq_imageClosure_sub k pY pS f hf η hη
  rw [hn, show Set.range f.base = Set.range (fun x : Y => f x) from rfl, hI, hm] at hgen
  have e : ∀ a : ℕ, (WithBot.unbotD 0 (a : WithBot ℕ∞)).toNat = a := fun a => rfl
  rw [e n, e m] at hgen
  have hlow : ((d : ℕ) : WithBot ℕ∞) ≤ ((n - m : ℕ) : WithBot ℕ∞) := by
    rw [← hgen, ← h η]
    exact topologicalKrullDimAt_le_topologicalKrullDim _
  rw [hn, hm] at hup ⊢
  have h1 : d ≤ n - m := by exact_mod_cast hlow
  have h2 : n ≤ d + m := by exact_mod_cast hup
  have h3 : n = m + d := by omega
  rw [h3]
  push_cast
  rfl

/-- **Dimension count for an étale neighbourhood in a fibre product with a smooth morphism.** Let
`h : Xs ⟶ A` be a morphism, `z : V ⟶ A` a smooth morphism and `c : W ⟶ Xs ×_A V` an étale
morphism, all schemes integral and `Xs`, `A` locally of finite type over `k`. Then
`dim W + dim A = dim V + dim Xs`: the smooth morphisms `z` and `W ⟶ Xs` have the same relative
dimension `d`. -/
private theorem topologicalKrullDim_add_eq_of_etale_pullback (k : Type u) [Field k]
    {Xs A V W : Scheme.{u}} (pXs : Xs ⟶ Spec (.of k)) (pA : A ⟶ Spec (.of k))
    [IsIntegral Xs] [IsIntegral A] [IsIntegral V] [IsIntegral W]
    [LocallyOfFiniteType pXs] [LocallyOfFiniteType pA]
    (h : Xs ⟶ A) (z : V ⟶ A) [Smooth z] (c : W ⟶ pullback h z) [Etale c] :
    topologicalKrullDim W + topologicalKrullDim A =
      topologicalKrullDim V + topologicalKrullDim Xs := by
  have hc : IsLocallyConstant fun v : V =>
      topologicalKrullDimAt (z.fiber (z v)) (z.asFiber v) :=
    isLocallyConstant_fiberDimensionAt z (syntomic_of_smooth z)
  let v₀ : V := Classical.choice inferInstance
  set d : ℕ := Module.finrank (ToType (V.sheaf.presheaf.stalk v₀))
    (ToType (TopCat.Presheaf.stalk (Scheme.Hom.relativeDifferentials z).val.presheaf v₀))
  have hz : ∀ v : V, topologicalKrullDimAt (z.fiber (z v)) (z.asFiber v) = d := fun v =>
    (hc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ v) (Set.mem_univ v₀)).trans
      (finrank_stalk_relativeDifferentials_eq_fiberDimensionAt z v₀).symm
  haveI : SmoothOfRelativeDimension d z :=
    Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq z d hz
  haveI : SmoothOfRelativeDimension (0 + d) (c ≫ pullback.fst h z) :=
    smoothOfRelativeDimension_comp 0 d c (pullback.fst h z)
  haveI : Smooth (c ≫ pullback.fst h z) := SmoothOfRelativeDimension.smooth (0 + d) _
  have hdomz : IsDominant z := ⟨z.isOpenMap.isOpen_range.dense (Set.range_nonempty z)⟩
  have hdomg : IsDominant (c ≫ pullback.fst h z) :=
    ⟨(c ≫ pullback.fst h z).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have h1 := topologicalKrullDim_eq_add_of_forall_fiberDimensionAt_eq k (z ≫ pA) pA z rfl d hz
  have h2 := topologicalKrullDim_eq_add_of_forall_fiberDimensionAt_eq k
    ((c ≫ pullback.fst h z) ≫ pXs) pXs (c ≫ pullback.fst h z) rfl d (fun w => by
      rw [fiberDimensionAt_eq_of_smoothOfRelativeDimension (c ≫ pullback.fst h z) (0 + d) w]
      simp)
  rw [h1, h2]
  ac_rfl

/-- The affine space `𝔸^n` over a field has dimension `n`. -/
private theorem topologicalKrullDim_affineSpace (k : Type u) [Field k] (n : ℕ) :
    topologicalKrullDim 𝔸(ULift.{u} (Fin n); Spec (.of k)) = n := by
  rw [(Scheme.homeoOfIso (AffineSpace.SpecIso _ (.of k))).isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum _) = _
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

open TensorProduct in
/-- An affine toric variety, with the character lattice in a smaller universe than the base field,
is integral and its structure morphism is locally of finite type. -/
private theorem isIntegral_and_locallyOfFiniteType_affineToricVariety {k : Type u} [Field k]
    {A : Type*} [Field A] [LinearOrder A] [IsStrictOrderedRing A] {M : Type}
    [AddCommGroup M] [Module.Finite ℤ M] [IsAddTorsionFree M] {N : Type*} [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : _root_.PointedCone A (A ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) :
    IsIntegral (affineToricVariety k A p (σ : Set (A ⊗[ℤ] N))) ∧
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid A p (σ : Set (A ⊗[ℤ] N))))))) := by
  classical
  set P := toricMonoid A p (σ : Set (A ⊗[ℤ] N)) with hP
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
  haveI : IsDomain (AddMonoidAlgebra k M) := by
    haveI : Module.IsTorsionFree ℤ M :=
      ⟨fun r hr a b hab => by
        have : r • (a - b) = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hab
        exact sub_eq_zero.1 ((IsAddTorsionFree.zsmul_eq_zero_iff_right hr.ne_zero).1 this)⟩
    haveI : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
    exact (isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra
      (k := k) (Module.Free.chooseBasis ℤ M)).2.2.1
  haveI : IsDomain (supportedSubalgebra k P) := inferInstance
  refine ⟨inferInstance, ?_⟩
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

end Dimension

/-- **The relative dimension of a toroidal chart.** Let `X` and `B` be integral schemes locally
of finite type over a field `k`, and `c` a toroidal chart of `f : X ⟶ B` with respect to
`(D_X, D_B)` at `x`, with `c.n` coordinates and lattice `c.N`. Then
`dim X + c.n = dim B + rank c.N`, i.e. `dim X - dim B = rank c.N - c.n`. -/
@[mmp "lem_tsr_wsc_dimension"]
public theorem ToroidalChart.topologicalKrullDim_add_n_eq_add_finrank {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X}
    {x : X} [IsIntegral X] [IsIntegral B] [LocallyOfFiniteType sB]
    [LocallyOfFiniteType (f ≫ sB)] (c : ToroidalChart sB DB f DX x) :
    letI := c.addCommGroup
    topologicalKrullDim X + (c.n : WithBot ℕ∞) =
      topologicalKrullDim B + (Module.finrank ℤ c.N : WithBot ℕ∞) := by
  letI := c.addCommGroup
  haveI := c.free
  haveI := c.finite
  haveI := c.isSNCChart.isVariety
  haveI := c.isVariety
  haveI : Module.Free ℤ (Module.Dual ℤ c.N) := inferInstance
  haveI : IsAddTorsionFree (Module.Dual ℤ c.N) := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  haveI : IsIntegral c.V := IsVariety.toIsIntegral (k := k) (c.q ≫ sB)
  haveI : IsIntegral c.W := IsVariety.toIsIntegral (k := k) (c.p ≫ pullback.snd f c.q ≫ c.q ≫ sB)
  haveI : Etale c.q := c.isSNCChart.etale
  haveI : Etale c.p := c.etale_p
  haveI : Etale c.c := c.etale_c
  haveI : Smooth (AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) ↦ c.z j.down) :=
    c.isSNCChart.smooth
  have hX := isIntegral_and_locallyOfFiniteType_affineToricVariety (k := k)
    (M := Module.Dual ℤ c.N)
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.isRationalPolyhedral
  haveI := hX.1
  haveI := hX.2
  have key := topologicalKrullDim_add_eq_of_etale_pullback k
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (TensorProduct ℤ ℝ c.N)))))))
    (𝔸(ULift.{u} (Fin c.n); Spec (.of k)) ↘ Spec (.of k)) _
    (AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) ↦ c.z j.down) c.c
  have hdimXs := PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety k
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) c.isRationalPolyhedral c.salient
  have hWX := (isDominant_and_topologicalKrullDim_eq_of_etale (f ≫ sB)
    (c.p ≫ pullback.fst f c.q)).2
  have hVB := (isDominant_and_topologicalKrullDim_eq_of_etale sB c.q).2
  rwa [hdimXs, topologicalKrullDim_affineSpace, hWX, hVB] at key

end MMP
