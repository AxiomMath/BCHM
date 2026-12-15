module
public import MMP.AlgebraicGeometry.Toroidal.Embedding.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Flat
public import MMP.AlgebraicGeometry.Singularities.Snc.BoundaryPreimageDivisor
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.AbsoluteToricChart
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.BoundaryZeroLocus

/-!
# Weakly semistable morphisms give toroidal embeddings

Let `(T, Σ_T)` be an snc pair (`IsSNCPair`) and `h : V → T` a morphism from a normal variety
which is weakly semistable over `(T, Σ_T)` (`IsWeaklySemistable`). Then the open subset
`h⁻¹(T ∖ Supp Σ_T) ⊆ V` is a toroidal embedding (`IsToroidalEmbedding`), and its boundary divisor
(`Mori.boundaryDivisor`) is `h⁻¹(Supp Σ_T)_red` (`Mori.preimageDivisor`).

## Main results

* `IsWeaklySemistable.isToroidalEmbedding`: `h⁻¹(T ∖ Supp Σ_T)` is a toroidal embedding of `V`
  with boundary `h⁻¹(Supp Σ_T)_red`.

## Implementation notes

* The divisor `Σ_T` is written `DT`. The open subset `T ∖ Supp Σ_T` is `DT.supp.compl`, the
  complement of the closed subset `Supp Σ_T`, and its preimage is `h ⁻¹ᵁ DT.supp.compl`.
* `V` is a `k`-scheme through `h ≫ sT`, the composite of `h` with the structure morphism of `T`.
* A weakly semistable morphism is flat, hence open, hence dominant; so every irreducible component
  of `h⁻¹(Supp Σ_T)` is a prime divisor. A chart of the toroidal embedding at a closed point is
  obtained from an absolute toric chart of `h` by taking the snc chart of `(Spec k, 0)` without
  coordinates.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.Limits TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- In a Noetherian space, a closed set is covered by finitely many maximal irreducible subsets. -/
theorem exists_finite_forall_maximal_isIrreducible_mem {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {Z' : Set X} (hZ'c : IsClosed Z') :
    ∃ S : Set (Set X), S.Finite ∧
      (∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S) ∧
      ∀ y ∈ Z', ∃ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T ∧
        y ∈ T := by
  classical
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  refine ⟨S, hSfin, hmaxS, ?_⟩
  intro y hy
  have hy' : y ∈ ⋃₀ S := hSeq ▸ hy
  obtain ⟨t₀, ht₀, hyt₀⟩ := hy'
  have hfin : {t | t ∈ S ∧ y ∈ t}.Finite := hSfin.subset fun t ht => ht.1
  obtain ⟨t, ht⟩ := hfin.exists_maximal ⟨t₀, ht₀, hyt₀⟩
  refine ⟨t, ⟨⟨hSirr t ht.1.1, hSeq ▸ Set.subset_sUnion_of_mem ht.1.1⟩, ?_⟩, ht.1.2⟩
  rintro T' ⟨hT'i, hT'Z⟩ htT'
  obtain ⟨t', ht'S, hT't'⟩ := hsub T' hT'i hT'Z
  have := ht.2 (y := t') ⟨ht'S, hT't' (htT' ht.1.2)⟩ (htT'.trans hT't')
  exact hT't'.trans this

/-- If every irreducible component of `f⁻¹(Z)` has codimension one, then `f⁻¹(Z)` is the support
of its divisorial part `f⁻¹(Z)_red`. -/
private theorem supp_preimageDivisor_eq_ws {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B)
    (hcod : ∀ T : IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) (T : Set X) →
        Order.coheight T = 1) :
    ((preimageDivisor f Z).supp : Set X) = f.base ⁻¹' (Z : Set B) := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B)
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hmaxS, hcover⟩ := exists_finite_forall_maximal_isIrreducible_mem hZ'c
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  have hcoeff : ∀ E : AlgebraicGeometry.PrimeDivisor X,
      (preimageDivisor f Z).coeff E ≠ 0 ↔ Pr E := by
    intro E
    rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hfin.mem_toFinset]
  ext y
  rw [SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨E, hE, hyE⟩
    exact ((hcoeff E).mp hE).1.2 hyE
  · intro hy
    obtain ⟨T, hT, hyT⟩ := hcover y hy
    have hTc : IsClosed T := closure_subset_iff_isClosed.mp
      (hT.2 ⟨hT.1.1.closure, closure_minimal hT.1.2 hZ'c⟩ subset_closure)
    let C : IrreducibleCloseds X := ⟨T, hT.1.1, hTc⟩
    have hC : Order.coheight C = 1 := hcod C hT
    set e := irreducibleSetEquivPoints (α := X)
    have hCe : e.symm (e C) = C := e.symm_apply_apply C
    have hCη : (T : Set X) = closure {e C} := by
      have : ((e.symm (e C) : IrreducibleCloseds X) : Set X) = T := by rw [hCe]; rfl
      rw [← this]; rfl
    have hco : Order.coheight (e C) = 1 := by rwa [Order.coheight_orderIso]
    have hsupE : (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco).support = T := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
    refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco, ?_, ?_⟩
    · rw [hcoeff]
      change Maximal _ (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco).support
      rw [hsupE]
      exact hT
    · rw [hsupE]
      exact hyT

/-- The support of the divisorial part of the preimage of the boundary of an snc pair under a
dominant morphism from a variety is the preimage of the boundary. -/
private theorem supp_preimageDivisor_eq_preimage_ws {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} (hB : IsSNCPair sB DB) {f : X ⟶ B} [IsDominant f]
    (hX : AlgebraicGeometry.IsVariety k (f ≫ sB)) :
    ((preimageDivisor f DB.supp).supp : Set X) = f.base ⁻¹' (DB.supp : Set B) := by
  classical
  haveI := hX
  haveI : IsLocallyNoetherian X := by
    haveI := hX.toLocallyOfFiniteType
    exact LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  haveI : LocallyOfFiniteType (f ≫ sB) := hX.toLocallyOfFiniteType
  haveI : QuasiCompact (f ≫ sB) := hX.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : IsIntegral X := hX.toIsIntegral
  refine supp_preimageDivisor_eq_ws f DB.supp ?_
  intro T hT
  obtain ⟨E, hE⟩ := hB.exists_primeDivisor_support_eq_of_maximal f hT
  set e := irreducibleSetEquivPoints (α := X)
  have hTE : T = e.symm E.genericPoint := by
    apply TopologicalSpace.IrreducibleCloseds.ext
    rw [← hE, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    rfl
  rw [hTE, Order.coheight_orderIso]
  exact E.coheight_genericPoint

/-- A flat morphism of finite presentation from an integral scheme to an integral scheme is
dominant. -/
private theorem isDominant_of_flat_ws {X B : Scheme.{u}} [IsIntegral X] [IsIntegral B]
    (f : X ⟶ B) [Flat f] [LocallyOfFinitePresentation f] : IsDominant f := by
  refine ⟨?_⟩
  exact (Scheme.Hom.isOpenMap_of_flat f).isOpen_range.dense ⟨_, ⟨genericPoint X, rfl⟩⟩

/-- The snc chart of `(Spec k, 0)` with no coordinates. -/
private theorem isSNCChart_spec_zero {k : Type u} [Field k] (b : Spec (.of k))
    (z : Fin 0 → Γ(Spec (.of k), ⊤))
    (i : Fin 0 → {E : Mori.PrimeDivisor (Spec (.of k)) //
      E ∈ (0 : Divisor (Spec (.of k))).support ∧ b ∈ E.support}) :
    IsSNCChart (𝟙 (Spec (.of k))) (0 : Divisor (Spec (.of k))) b (𝟙 (Spec (.of k))) b z i where
  isAffine := inferInstance
  isVariety := by
    haveI : IsIntegral (Spec (.of k)) := inferInstance
    exact @AlgebraicGeometry.IsVariety.mk k _ _ _ inferInstance inferInstance inferInstance
      inferInstance
  etale := inferInstance
  base_apply := rfl
  smooth := by
    haveI : IsEmpty (ULift.{u} (Fin 0)) := inferInstance
    haveI : Etale (AffineSpace.homOfVector ((𝟙 (Spec (.of k))) ≫ 𝟙 (Spec (.of k)))
        (fun j : ULift.{u} (Fin 0) ↦ z j.down)) := by
      haveI : Etale (AffineSpace.homOfVector ((𝟙 (Spec (.of k))) ≫ 𝟙 (Spec (.of k)))
          (fun j : ULift.{u} (Fin 0) ↦ z j.down) ≫
          (𝔸(ULift.{u} (Fin 0); Spec (.of k)) ↘ Spec (.of k))) := by
        rw [AffineSpace.homOfVector_over]
        infer_instance
      exact Etale.of_comp _ (𝔸(ULift.{u} (Fin 0); Spec (.of k)) ↘ Spec (.of k))
    infer_instance
  mem_zeroLocus := by
    simp
  injective := fun a => a.elim0
  comap_idealSheaf := fun j => j.elim0
  preimage_supp := by
    haveI : Nontrivial Γ(Spec (.of k), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
    ext x
    simp [Scheme.mem_zeroLocus_iff]
    trivial

private theorem notMem_basicOpen_iff_ws {R : Type*} [CommRing R] (p : PrimeSpectrum R) (χ : R) :
    p ∉ PrimeSpectrum.basicOpen χ ↔ p ∈ PrimeSpectrum.zeroLocus {χ} := by
  rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  simp

/-- On the source of an absolute toric chart, the preimage of `Supp Σ_T` is the preimage of the
toric boundary. -/
private theorem preimage_supp_key {k : Type u} [Field k] {V T : Scheme.{u}} {DT : Divisor T}
    {h : V ⟶ T} {Ñ : Type} [AddCommGroup Ñ] [Module.Free ℤ Ñ] [Module.Finite ℤ Ñ] {n : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] Ñ)} {φ : Ñ →ₗ[ℤ] (Fin n → ℤ)}
    (hσr : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] Ñ)).Salient)
    (hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) σ φ)
    {W : Scheme.{u}} (g : W ⟶ V)
    (c : W ⟶ affineToricVariety k ℝ
          (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ)))
    (U : V.Opens) (hgU : ⊤ ≤ g ⁻¹ᵁ U) (h' : Γ(V, U))
    (hh' : (U : Set V) \ (V.basicOpen h' : Set V) = h.base ⁻¹' (DT.supp : Set T) ∩ U)
    (χ : supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ))))
    (hχ : (χ : AddMonoidAlgebra k (Module.Dual ℤ Ñ)) =
              AddMonoidAlgebra.single (boundaryMonomialExponent φ) 1)
    (u : Γ(W, ⊤)) (hu : IsUnit u)
    (hgh : g.appLE U ⊤ hgU h' = u * c.appTop ((Scheme.ΓSpecIso _).inv χ)) :
    (g.base) ⁻¹' (h.base ⁻¹' (DT.supp : Set T)) =
      c.base ⁻¹' ((toricBoundary k ℝ
        (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) σ).support : Set _) := by
  classical
  obtain ⟨hχ', hbd⟩ := PointedCone.IsWeaklySemistable.support_toricBoundary_eq_zeroLocus
    (k := k) (p := (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)) hws hσr hσs
    (ψ := boundaryMonomialExponent φ) rfl
  rw [hbd]
  have hχeq : (⟨AddMonoidAlgebra.of' k _ (boundaryMonomialExponent φ), hχ'⟩ :
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ) (σ : Set (ℝ ⊗[ℤ] Ñ)))) = χ := by
    apply Subtype.ext
    rw [hχ]
    simp [AddMonoidAlgebra.of'_apply]
  rw [hχeq]
  ext w
  simp only [Set.mem_preimage]
  have hwU : h.base (g.base w) ∈ DT.supp ↔ w ∉ W.basicOpen (g.appLE U ⊤ hgU h') := by
    have hgw : g.base w ∈ U := hgU (show w ∈ (⊤ : W.Opens) from trivial)
    have e1 : W.basicOpen (g.appLE U ⊤ hgU h') = g ⁻¹ᵁ V.basicOpen h' := by
      rw [Scheme.preimage_basicOpen]
      have e0 : g.appLE U ⊤ hgU h' =
          (W.presheaf.map (homOfLE hgU).op).hom (g.app U h') := rfl
      rw [e0, Scheme.basicOpen_res]
      exact top_inf_eq _
    have e2 : h.base (g.base w) ∈ DT.supp ↔ g.base w ∉ V.basicOpen h' := by
      have := Set.ext_iff.1 hh' (g.base w)
      simp only [Set.mem_diff, SetLike.mem_coe, Set.mem_inter_iff, Set.mem_preimage] at this
      simp only [hgw, true_and, and_true] at this
      exact this.symm
    rw [e1]
    exact e2
  have hbo : W.basicOpen (g.appLE U ⊤ hgU h') = c ⁻¹ᵁ (Spec (CommRingCat.of (supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)
        (σ : Set (ℝ ⊗[ℤ] Ñ)))))).basicOpen ((Scheme.ΓSpecIso _).inv χ) := by
    rw [hgh, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit W hu, top_inf_eq,
      Scheme.preimage_basicOpen]
    rfl
  rw [SetLike.mem_coe, hwU, hbo]
  rw [basicOpen_eq_of_affine (R := CommRingCat.of (supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ)
        (σ : Set (ℝ ⊗[ℤ] Ñ))))) χ]
  exact notMem_basicOpen_iff_ws (c.base w) χ

private theorem ofHom_algebraMap_comp_ws {k : Type u} [CommRing k] {S S' : Type u} [CommRing S]
    [CommRing S'] [Algebra k S] [Algebra k S'] (f : S' →ₐ[k] S) :
    CommRingCat.ofHom (algebraMap k S') ≫ CommRingCat.ofHom f.toRingHom =
      CommRingCat.ofHom (algebraMap k S) := by
  ext x
  exact f.commutes x

/-- A toric morphism is a morphism over `k`. -/
private theorem toricMorphism_comp_algebraMap_ws {R N N' : Type*} {M M' : Type}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
    [Module R N] [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']
    (k : Type u) [CommRing k] (A : Type*) [CommSemiring A]
    [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N') (ψ : M' →ₗ[R] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (A ⊗[R] N)} {σ' : Set (A ⊗[R] N')}
    (hσ : Set.MapsTo (φ.baseChange A) σ σ') :
    toricMorphism k A φ ψ hφψ hσ ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid A p' σ')))) =
    Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid A p σ)))) := by
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 1
  exact ofHom_algebraMap_comp_ws _

private theorem etale_lift_of_isIso_ws {X Y Z W : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) [IsIso g]
    (a : W ⟶ X) (b : W ⟶ Y) (hab : a ≫ f = b ≫ g) [Etale a] :
    Etale (pullback.lift a b hab) := by
  have : pullback.lift a b hab = a ≫ inv (pullback.fst f g) := by
    rw [← cancel_mono (pullback.fst f g)]
    simp
  rw [this]
  infer_instance

/-- Every closed point of `V` has a toroidal chart of `V → Spec k` with respect to
`(h⁻¹(Supp Σ_T)_red, 0)`. -/
private theorem exists_toroidalChart_ws {k : Type u} [Field k] {V T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T} (hT : IsSNCPair sT DT)
    (hh : IsWeaklySemistable sT DT h)
    (hsupp : ((preimageDivisor h DT.supp).supp : Set V) = h.base ⁻¹' (DT.supp : Set T))
    {x : V} (hx : x ∈ closedPoints V) :
    Nonempty (ToroidalChart (𝟙 (Spec (.of k))) (0 : Divisor (Spec (.of k))) (h ≫ sT)
      (preimageDivisor h DT.supp) x) := by
  obtain ⟨Ñ, i1, i2, i3, n, σ, φ, hσr, hσs, hws, W, g, c, hWaff, hWnv, hg, hc, hcs, hxg, U, hgU,
    h', hh', χ, hχ, u, hu, hgh⟩ := hh.exists_etale_affineToricVariety hT hx
  letI := i1
  haveI := i2
  haveI := i3
  obtain ⟨w, hw⟩ := hxg
  haveI := hg
  haveI := hc
  have hmaps : Set.MapsTo ((0 : Ñ →ₗ[ℤ] (Fin 0 → ℤ)).baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] Ñ))
      {u | ∀ j : Fin 0, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin 0 → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin 0 → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} := fun _ _ j => j.elim0
  have hsurj : Function.Surjective ((0 : Ñ →ₗ[ℤ] (Fin 0 → ℤ)).baseChange ℚ) :=
    fun _ => ⟨0, Subsingleton.elim _ _⟩
  refine ⟨{
    V := Spec (.of k)
    q := 𝟙 _
    b' := (h ≫ sT).base x
    n := 0
    z := fun j => j.elim0
    i := fun j => j.elim0
    isSNCChart := isSNCChart_spec_zero _ _ _
    N := Ñ
    σ := σ
    isRationalPolyhedral := hσr
    salient := hσs
    φ := 0
    mapsTo := hmaps
    surjective := hsurj
    W := W
    p := pullback.lift g (g ≫ h ≫ sT) (by simp)
    etale_p := ?_
    w := w
    fst_apply := ?_
    snd_apply := ?_
    isVariety := ?_
    c := pullback.lift c (g ≫ h ≫ sT) ?_
    etale_c := ?_
    c_snd := ?_
    preimage_supp := ?_ }⟩
  · exact etale_lift_of_isIso_ws _ _ _ _ _
  · rw [pullback.lift_fst]; exact hw
  · rw [pullback.lift_snd]
    simp [hw]
  · simpa using hWnv.1
  · rw [← cancel_mono (𝔸(ULift.{u} (Fin 0); Spec (.of k)) ↘ Spec (.of k))]
    simp only [Category.assoc, AffineSpace.homOfVector_over]
    have key := toricMorphism_comp_algebraMap_ws
      (p := (LinearMap.id : Module.Dual ℤ Ñ →ₗ[ℤ] Module.Dual ℤ Ñ))
      (p' := (LinearMap.id : Module.Dual ℤ (Fin 0 → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin 0 → ℤ)))
      k ℝ (0 : Ñ →ₗ[ℤ] (Fin 0 → ℤ)) (LinearMap.dualMap 0) (fun _ _ => rfl) hmaps
    rw [key, hcs]
    simp
  · haveI : IsIso (AffineSpace.homOfVector (𝟙 (Spec (.of k)) ≫ 𝟙 (Spec (.of k)))
        (fun j : ULift.{u} (Fin 0) => (j.down.elim0 : Γ(Spec (.of k), ⊤)))) := by
      haveI : IsIso (AffineSpace.homOfVector (𝟙 (Spec (.of k)) ≫ 𝟙 (Spec (.of k)))
          (fun j : ULift.{u} (Fin 0) => (j.down.elim0 : Γ(Spec (.of k), ⊤))) ≫
          (𝔸(ULift.{u} (Fin 0); Spec (.of k)) ↘ Spec (.of k))) := by
        rw [AffineSpace.homOfVector_over]
        simp only [Category.comp_id]
        infer_instance
      exact IsIso.of_isIso_comp_right _ (𝔸(ULift.{u} (Fin 0); Spec (.of k)) ↘ Spec (.of k))
    exact etale_lift_of_isIso_ws _ _ _ _ _
  · simp
  · simp only [pullback.lift_fst]
    rw [hsupp]
    exact preimage_supp_key hσr hσs hws g c U hgU h' hh' χ hχ u hu hgh

/-- If `h : V ⟶ T` is a weakly semistable morphism from a normal variety to an snc pair
`(T, Σ_T)`, then `h⁻¹(T ∖ Supp Σ_T) ⊆ V` is a toroidal embedding with boundary
`h⁻¹(Supp Σ_T)_red`. -/
@[mmp "lem_tzn2_ws_toroidal_embedding"]
public theorem IsWeaklySemistable.isToroidalEmbedding {k : Type u} [Field k] {V T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T} (hT : IsSNCPair sT DT)
    (hV : IsNormalVariety k (h ≫ sT)) (hh : IsWeaklySemistable sT DT h) :
    IsToroidalEmbedding (h ≫ sT) (h ⁻¹ᵁ DT.supp.compl) ∧
      boundaryDivisor (h ⁻¹ᵁ DT.supp.compl) = preimageDivisor h DT.supp := by
  classical
  obtain ⟨hVvar, hVnormal⟩ := hV
  haveI := hVvar
  haveI : LocallyOfFiniteType (h ≫ sT) := hVvar.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType h := locallyOfFiniteType_of_comp h sT
  haveI : IsLocallyNoetherian T := by
    haveI := hT.isVariety.toLocallyOfFiniteType
    exact LocallyOfFiniteType.isLocallyNoetherian sT
  haveI : LocallyOfFinitePresentation h := inferInstance
  haveI : Flat h := hh.flat
  haveI : IsIntegral V := hVvar.toIsIntegral
  haveI : IsIntegral T := hT.isVariety.toIsIntegral
  haveI : IsDominant h := isDominant_of_flat_ws h
  have hsupp := supp_preimageDivisor_eq_preimage_ws hT hVvar
  have hset : (𝟙 V : V ⟶ V).base ⁻¹' ((h ⁻¹ᵁ DT.supp.compl).compl : Set V) =
      h.base ⁻¹' (DT.supp : Set T) := by
    ext x
    simp
  have hbd : boundaryDivisor (h ⁻¹ᵁ DT.supp.compl) = preimageDivisor h DT.supp := by
    unfold boundaryDivisor preimageDivisor
    simp only [hset]
  refine ⟨⟨?_, ?_⟩, hbd⟩
  · rw [hbd]
    refine SetLike.ext' ?_
    rw [hsupp]
    ext x
    simp
  · intro x hx
    rw [hbd]
    exact exists_toroidalChart_ws hT hh hsupp hx

end MMP
