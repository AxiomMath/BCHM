module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdeal
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.VarietyAndNormal
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdealOffBoundary
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChart
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.Analysis.Convex.Fan.Barycentric.DualConeMembership
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.Smooth
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChartwiseToric
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBasePoints
public import MMP.AlgebraicGeometry.Morphisms.SmoothStalkDimension
import all MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChartwiseToric
import all MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.Smooth
import all MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBasePoints

/-!
# The normalized blow-up of the normal crossing ideal is smooth

Let `Y` be a smooth variety of dimension `d` over a field `k`, `f : Y → B` a morphism to a
`k`-scheme `B` with a divisor `D_B`, and `D` a divisor on `Y` such that every closed point of `Y`
has a toroidal chart of `f` with respect to `(D, D_B)` (`ToroidalChart`) whose cone is smooth
(`PointedCone.IsSmooth`). Let `r : X → Y` be the normalized blow-up (`normalizedBlowUp`) of the
normal crossing ideal `𝒥_D` (`Mori.DivisorWithCoeffs.normalCrossingIdeal`). Then `X` is a smooth
variety.

Since `Supp D` is a proper closed subset of `Y`, `𝒥_D ≠ 0`, so `X` is a variety; in each chart
the normalized blow-up is étale locally the toric normalized blow-up of the barycentric monomial
ideal, so `r` is chartwise toric, and a chartwise toric morphism has a smooth source.

## Main results

* `isVariety_normalizedBlowUp_normalCrossingIdeal_and_smooth`: `X`, with structure morphism
  `r ≫ f ≫ s_B`, is a variety over `k` and is smooth over `k`.

## Implementation notes

* "`Y` is a smooth variety of dimension `d`" is `AlgebraicGeometry.IsVariety k (f ≫ s_B)`
  together with `AlgebraicGeometry.SmoothOfRelativeDimension d (f ≫ s_B)`; for a variety the
  relative dimension is the dimension of `Y`.
* "`X` is smooth" is Mathlib's `AlgebraicGeometry.Smooth` of `r ≫ f ≫ s_B`, which is equivalent
  to the smooth locus being all of `X` (`Mori.IsSmoothScheme`).
* The normalization of the blow-up needs every quasi-compact open of `Bl_{𝒥_D} Y` to have finitely
  many irreducible components; this is the argument `hI` of `normalizedBlowUp`, and holds
  automatically because the blow-up is noetherian.
* [AK00] assume `(B, D_B)` an snc pair, `D` reduced and `d ≥ 1`. These are not hypotheses
  here: every toroidal chart contains an snc chart of `(B, D_B)`, which supplies all that is used
  of the base; `𝒥_D` and the charts depend only on `Supp D`; and for `d = 0` the variety `Y`
  carries no prime divisor, so `𝒥_D = 𝒪_Y` and `X = Y`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

section Aux

/-- The generic point of an integral scheme lies on no prime divisor. -/
private theorem genericPoint_notMem_support_primeDivisor_k {X : Scheme.{u}} [IsIntegral X]
    (E : AlgebraicGeometry.PrimeDivisor X) : genericPoint X ∉ E.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr h)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)

/-- The normal crossing ideal of a divisor on a smooth variety is nonzero. -/
private theorem normalCrossingIdeal_ne_bot_k {k : Type u} [Field k] {Y B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {f : Y ⟶ B} {D : Divisor Y} {d : ℕ}
    [AlgebraicGeometry.IsVariety k (f ≫ sB)] [SmoothOfRelativeDimension d (f ≫ sB)] :
    DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d ≠ ⊥ := by
  haveI : IsIntegral Y := IsVariety.toIsIntegral (k := k) (f ≫ sB)
  intro h
  have h1 := DivisorWithCoeffs.normalCrossingIdeal_comap_compl_supp (f ≫ sB) d D
  rw [h, Scheme.IdealSheafData.comap_bot] at h1
  have hη : genericPoint Y ∈ (D.supp.compl : Set Y) := by
    intro hmem
    obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact genericPoint_notMem_support_primeDivisor_k E hE
  have h2 := congrArg Scheme.IdealSheafData.support h1
  rw [Scheme.IdealSheafData.support_bot, Scheme.IdealSheafData.support_top] at h2
  exact (SetLike.ext_iff.mp h2 ⟨genericPoint Y, hη⟩).1 trivial

/-- The ideal sheaf on `X_σ` of the monomial ideal of a set `S₀` of lattice points. -/
private noncomputable abbrev monomialIdealSheaf_k (k : Type u) [Field k] {N : Type}
    [AddCommGroup N] (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (S0 : Set (Module.Dual ℤ N)) :
    (Spec (CommRingCat.of (supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N)))))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
    (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))))).inv.hom
    (monomialIdeal k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (ℝ ⊗[ℤ] N))) S0))

/-- Every point of the normalized blow-up of the monomial ideal of the barycentric set of
`cone(b i : i < r)` lies in the image of a toric chart `X_τ ⟶ X_{σ,A}` with smooth cone `τ ≤ σ`,
over an arbitrary field. -/
private theorem cover_k {k : Type u} [Field k] {N : Type} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] {m r : ℕ} (hr : r ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσrp : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (hσ : σ = _root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
      ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) : Finset (Fin m)) : Set (Fin m))))
    (S0 : Set (Module.Dual ℤ N))
    (hS0 : ((barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := ℝ) b
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r))).1.toFinset :
        Set (Module.Dual ℤ N)) = S0)
    (hI0 : ∀ U : (blowUp (monomialIdealSheaf_k k σ S0)).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite) :
    ∀ z : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp (monomialIdealSheaf_k k σ S0)) hI0,
      ∃ (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (hτ : τ ≤ σ), PointedCone.IsSmooth τ ∧
        ∃ (hle : supportedSubalgebra k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))) ≤
            supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (τ : Set (ℝ ⊗[ℤ] N))))
          (ι : Spec (.of (supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (τ : Set (ℝ ⊗[ℤ] N))))) ⟶
              Stacks.AlgebraicGeometry.Normalization.normalizationScheme
                (blowUp (monomialIdealSheaf_k k σ S0)) hI0),
          IsOpenImmersion ι ∧
          ι ≫ normalizedBlowUp (monomialIdealSheaf_k k σ S0) hI0 =
            Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ∧
          z ∈ Set.range ι.base := by
  intro z
  subst hS0
  subst hσ
  have hbar := barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := ℝ) b
    (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r))
  have hAne := hbar.1.toFinset_nonempty.2 hbar.2.1
  have hAσ : ((hbar.1.toFinset : Finset (Module.Dual ℤ N)) : Set (Module.Dual ℤ N)) ⊆
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((_root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
          ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) : Finset (Fin m)) :
            Set (Fin m))) : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)) :
        Set (Module.Dual ℤ N)) := by
    intro a ha
    exact hbar.2.2 (by simpa using ha)
  obtain ⟨a, ha, τ, hτS, -, hle, j, hj, hjπ, hz⟩ := exists_chart_aux' (k := k) (𝕜 := ℝ)
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) rfl hσrp hσs hbar.1.toFinset hAne
    (As := ((hbar.1.toFinset : Finset (Module.Dual ℤ N)) : Set (Module.Dual ℤ N))) rfl hAσ hI0 z
  have hτσ : τ ≤ _root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
      ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) : Finset (Fin m)) : Set (Fin m))) :=
    fun u hu => by
      have hu' : u ∈ (τ : Set (ℝ ⊗[ℤ] N)) := hu
      rw [hτS] at hu'
      exact hu'.1
  have hrefl : PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) τ τ :=
    ⟨0, by simp [_root_.PointedCone.mem_dual], by ext u; simp⟩
  have hκ := (⟨a, ha, τ, hτS, hrefl⟩ : τ ∈ linearitySubdivision ℝ
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) _ hbar.1.toFinset hAne)
  have hsm := isSmooth_of_mem_linearitySubdivision_aux hr b hκ
  exact ⟨τ, hτσ, hsm, hle, j, hj, hjπ, hz⟩

/-- A morphism `r : X ⟶ Y` locally of finite type over a field `k` whose base change along a
toroidal chart with smooth cone at every closed point of `Y` is a base change of a morphism `ρ'`
to `X_σ`, with the source of `ρ'` covered by smooth toric charts over `X_σ`, has a smooth
source. -/
private theorem smooth_of_local_data_k {k : Type u} [Field k] {X Y B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y} (r : X ⟶ Y)
    [LocallyOfFiniteType (r ≫ f ≫ sB)] [LocallyOfFiniteType (f ≫ sB)]
    (h : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      ∃ (X' : Scheme.{u})
        (ρ' : X' ⟶ affineToricVariety k ℝ
          (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))
        (θ : pullback r (C.p ≫ pullback.fst f C.q) ≅ pullback ρ' (C.c ≫ pullback.fst _ _)),
        θ.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        ∀ z : X', ∃ (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] C.N)),
          PointedCone.IsSmooth τ ∧
          ∃ (hle : supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
              (C.σ : Set (ℝ ⊗[ℤ] C.N))) ≤ supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
              (τ : Set (ℝ ⊗[ℤ] C.N))))
            (ι : Spec (.of (supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
              (τ : Set (ℝ ⊗[ℤ] C.N))))) ⟶ X'),
            IsOpenImmersion ι ∧
            ι ≫ ρ' = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ∧
            z ∈ Set.range ι.base) :
    Smooth (r ≫ f ≫ sB) := by
  haveI : LocallyOfFiniteType r := locallyOfFiniteType_of_comp r (f ≫ sB)
  refine smooth_of_closedPoints_mem_smoothLocus _ fun x hx => ?_
  have hy : r.base x ∈ closedPoints Y :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (r ≫ f ≫ sB) (f ≫ sB) r rfl x hx
  obtain ⟨C, hC⟩ := h _ hy
  letI := C.addCommGroup
  haveI := C.free
  haveI := C.finite
  obtain ⟨X', ρ', θ, hθ, hcover⟩ := hC
  haveI : Etale C.q := C.isSNCChart.etale
  haveI : Etale C.p := C.etale_p
  haveI : Etale C.c := C.etale_c
  haveI : Smooth (AffineSpace.homOfVector (C.q ≫ sB)
      fun j : ULift.{u} (Fin C.n) ↦ C.z j.down) := C.isSNCChart.smooth
  haveI : Smooth (C.c ≫ pullback.fst _ _) := inferInstance
  haveI : Etale (C.p ≫ pullback.fst f C.q) := inferInstance
  obtain ⟨t, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := r) (g := C.p ≫ pullback.fst f C.q) x C.w C.fst_apply.symm
  obtain ⟨τ, hτs, hle, ι, hι, hιρ, hzι⟩ :=
    hcover ((θ.hom ≫ pullback.fst ρ' (C.c ≫ pullback.fst _ _)).base t)
  haveI : IsOpenImmersion ι := hι
  haveI := smooth_structure_affineToricVariety (k := k) hτs
  have hsc := comp_fst_structure C.c
    (𝔸(ULift.{u} (Fin C.n); Spec (.of k)) ↘ Spec (.of k))
    (C.q ≫ sB) (AffineSpace.homOfVector_over _ _)
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))))))
    (by
      rw [Category.assoc, AffineSpace.homOfVector_over]
      exact toricMorphism_comp_structure k ℝ _ _ _ _)
  have hsX : pullback.fst r (C.p ≫ pullback.fst f C.q) ≫ r ≫ f ≫ sB =
      pullback.snd r (C.p ≫ pullback.fst f C.q) ≫ (C.c ≫ pullback.fst _ _) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
          (C.σ : Set (ℝ ⊗[ℤ] C.N)))))) := by
    have h1 := pullback.condition (f := r) (g := C.p ≫ pullback.fst f C.q)
    have h2 := pullback.condition (f := f) (g := C.q)
    calc pullback.fst r (C.p ≫ pullback.fst f C.q) ≫ r ≫ f ≫ sB
        = pullback.snd r (C.p ≫ pullback.fst f C.q) ≫ C.p ≫ pullback.fst f C.q ≫ f ≫ sB := by
          rw [← Category.assoc, h1]; simp only [Category.assoc]
      _ = pullback.snd r (C.p ≫ pullback.fst f C.q) ≫ C.p ≫ pullback.snd f C.q ≫ C.q ≫ sB := by
          rw [← Category.assoc (pullback.fst f C.q), h2]; simp only [Category.assoc]
      _ = pullback.snd r (C.p ≫ pullback.fst f C.q) ≫ C.c ≫ pullback.snd _ _ ≫ C.q ≫ sB := by
          rw [← Category.assoc C.c, C.c_snd]; simp only [Category.assoc]
      _ = pullback.snd r (C.p ≫ pullback.fst f C.q) ≫ C.c ≫ pullback.fst _ _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
          (C.σ : Set (ℝ ⊗[ℤ] C.N)))))) := by
          exact congrArg (pullback.snd r (C.p ≫ pullback.fst f C.q) ≫ ·) hsc.symm
      _ = _ := by simp only [Category.assoc]
  have := fst_mem_smoothLocus_of_iso_pullback (r ≫ f ≫ sB) r (C.p ≫ pullback.fst f C.q) ρ'
    (C.c ≫ pullback.fst _ _) θ hθ
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))))))
    hsX ι
    (Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (τ : Set (ℝ ⊗[ℤ] C.N)))))))
    (by
      rw [← Category.assoc, hιρ, ← Spec.map_comp]
      congr 1)
    t hzι
  rwa [ht1] at this

end Aux

/-- **The normalized blow-up of the normal crossing ideal is smooth.** Let `Y` be a smooth
variety of dimension `d` over `k` (through `f ≫ s_B`), and `D` a divisor on `Y` such that every
closed point of `Y` has a toroidal chart of `f : Y ⟶ B` with respect to `(D, D_B)` whose cone is
smooth. Then the source `X` of the normalized blow-up `r : X ⟶ Y` of the normal crossing ideal
`𝒥_D`, with structure morphism `r ≫ f ≫ s_B`, is a variety over `k` and is smooth over `k`. -/
@[mmp "lem_tsr_res2_snc_blowup_smooth"]
public theorem isVariety_normalizedBlowUp_normalCrossingIdeal_and_smooth {k : Type u} [Field k]
    {Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    {d : ℕ} [AlgebraicGeometry.IsVariety k (f ≫ sB)] [SmoothOfRelativeDimension d (f ≫ sB)]
    (hD : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      PointedCone.IsSmooth C.σ)
    (hI : ∀ U : (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d)).Opens,
      IsCompact (U : Set (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d))) →
      (irreducibleComponents U).Finite) :
    AlgebraicGeometry.IsVariety k (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI ≫
        f ≫ sB) ∧
      Smooth (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI ≫
        f ≫ sB) := by
  classical
  haveI hY : AlgebraicGeometry.IsVariety k (f ≫ sB) := inferInstance
  haveI : Smooth (f ≫ sB) := SmoothOfRelativeDimension.smooth d (f ≫ sB)
  haveI : LocallyOfFiniteType (f ≫ sB) := hY.toLocallyOfFiniteType
  haveI : IsIntegral Y := IsVariety.toIsIntegral (k := k) (f ≫ sB)
  have hd : topologicalKrullDim Y = d :=
    AlgebraicGeometry.topologicalKrullDim_eq_of_relativeDimension (f ≫ sB)
      (SmoothOfRelativeDimension.relativeDimension d (f ≫ sB))
  have hJ0 : DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d ≠ ⊥ :=
    normalCrossingIdeal_ne_bot_k
  obtain ⟨hXvar, -⟩ := isVariety_normalizedBlowUp_and_isNormal (f ≫ sB) _ hJ0 hI
  refine ⟨hXvar, ?_⟩
  haveI : LocallyOfFiniteType (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal
      (f ≫ sB) D d) hI ≫ f ≫ sB) := hXvar.toLocallyOfFiniteType
  refine smooth_of_local_data_k (DB := DB) (D := D) _ fun y hy => ?_
  refine (hD y hy).elim fun C hC => ?_
  refine ⟨C, ?_⟩
  letI := C.addCommGroup
  haveI := C.free
  haveI := C.finite
  refine hC.elim fun m h1 => h1.elim fun b h2 => h2.elim fun r h3 => ?_
  have hr : r ≤ m := h3.1
  have hσ := h3.2
  have hσF : C.σ = _root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
      ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) : Finset (Fin m)) : Set (Fin m))) := by
    rw [hσ]
    congr 2
    ext i
    simp
  have hsm := smooth_structure_affineToricVariety (k := k) hC
  haveI hlfp := hsm
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of (supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
        (C.σ : Set (ℝ ⊗[ℤ] C.N)))))) :=
    LocallyOfFiniteType.isLocallyNoetherian (Spec.map (CommRingCat.ofHom (algebraMap k
      (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))))))
  have hA := finite_irreducibleComponents_blowUp_aux
    (monomialIdealSheaf_k k C.σ (barycentricSet b.dualBasis
      ({i : Fin m | (i : ℕ) < r} : Finset (Fin m))))
  refine (ToroidalChart.exists_iso_pullback_normalizedBlowUp_normalCrossingIdeal hY hd hI C b r hσ
    hA).elim fun e he => ?_
  refine ⟨_, normalizedBlowUp _ hA, e, he, fun z => ?_⟩
  obtain ⟨τ, -, hτs, hrest⟩ := cover_k hr b C.isRationalPolyhedral C.salient hσF _
    (Set.Finite.coe_toFinset _) hA z
  exact ⟨τ, hτs, hrest⟩

end MMP
