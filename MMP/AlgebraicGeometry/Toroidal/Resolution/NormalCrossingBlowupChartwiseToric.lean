module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.Defs
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdeal
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.VarietyAndNormal
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toric.NormalizedBlowup.Charts
public import MMP.Analysis.Convex.Fan.Barycentric.Unimodular
public import MMP.Analysis.Convex.Fan.Barycentric.Subdivision
public import MMP.Analysis.Convex.Fan.Barycentric.DualConeMembership
public import MMP.AlgebraicGeometry.Toroidal.Chart.BasePointRational
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChart
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdealOffBoundary
public import MMP.Analysis.Convex.Fan.LinearityCone
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic

/-!
# The normalized blow-up of the normal crossing ideal is chartwise toric

Let `B` be a scheme over `ℂ` with structure morphism `s_B : B → Spec ℂ` and a divisor `D_B`, let
`Y` be a smooth variety of dimension `d`, `f : Y → B` a morphism and `D` a divisor on `Y` such
that every closed point of `Y` has a toroidal chart of `f` with respect to `(D, D_B)`
(`ToroidalChart`) whose cone is smooth (`PointedCone.IsSmooth`). Let `r : X → Y` be the
normalized blow-up (`normalizedBlowUp`) of the normal crossing ideal `𝒥_D = ∏_{j=1}^{d} D^j(I_D)`
(`Mori.DivisorWithCoeffs.normalCrossingIdeal`), where `I_D` is the ideal sheaf of `Supp D` and
`D^j` is the `j`-th higher derivative ideal over `ℂ`. Then `r` is chartwise toric over
`(f, D, D_B)` (`IsChartwiseToric`).

## Main results

* `isChartwiseToric_normalizedBlowUp_normalCrossingIdeal`: the normalized blow-up of `𝒥_D` is
  chartwise toric over `(f, D, D_B)`.

## Implementation notes

* The base field is `ℂ`, as in Abramovich–Karu [AK00]; the scheme `Y` is a `ℂ`-scheme through
  `f ≫ s_B`.
* "`Y` is a smooth variety of dimension `d`" is `AlgebraicGeometry.IsVariety ℂ (f ≫ s_B)`,
  `Smooth (f ≫ s_B)` and `topologicalKrullDim Y = d`. Abramovich–Karu also assume `d ≥ 1`; for
  `d = 0` the ideal `𝒥_D` is the unit ideal and the result still holds, so this is not
  assumed.
* The further standing assumptions of Abramovich–Karu — `(B, D_B)` an snc pair and `D`
  reduced — are not hypotheses: the snc chart is part of every `ToroidalChart`, and `𝒥_D` depends
  only on the support of `D`.
* The normalized blow-up needs every quasi-compact open of the blow-up `Bl_{𝒥_D} Y` to have
  finitely many irreducible components, so the main theorem takes this finiteness as a
  hypothesis.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

namespace MMP

open MMP.Mori

/-- The generic point of an integral scheme lies on no prime divisor. -/
private theorem genericPoint_notMem_support_primeDivisor_aux {X : Scheme.{0}} [IsIntegral X]
    (E : AlgebraicGeometry.PrimeDivisor X) : genericPoint X ∉ E.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr h)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)

/-- The normal crossing ideal of a divisor on a smooth variety is nonzero. -/
private theorem normalCrossingIdeal_ne_bot_aux {Y B : Scheme.{0}}
    {sB : B ⟶ Spec (.of ℂ)} {f : Y ⟶ B} {D : Divisor Y} {d : ℕ}
    (hY : AlgebraicGeometry.IsVariety ℂ (f ≫ sB)) [Smooth (f ≫ sB)]
    (hd : topologicalKrullDim Y = d) :
    DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d ≠ ⊥ := by
  haveI := hY
  haveI : SmoothOfRelativeDimension d (f ≫ sB) :=
    MMP.Intersection.smoothOfRelativeDimension_of_isVariety (f ≫ sB) d hd
  haveI : IsIntegral Y := IsVariety.toIsIntegral (k := ℂ) (f ≫ sB)
  intro h
  have h1 := DivisorWithCoeffs.normalCrossingIdeal_comap_compl_supp (f ≫ sB) d D
  rw [h, Scheme.IdealSheafData.comap_bot] at h1
  have hη : genericPoint Y ∈ (D.supp.compl : Set Y) := by
    intro hmem
    obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact genericPoint_notMem_support_primeDivisor_aux E hE
  have h2 := congrArg Scheme.IdealSheafData.support h1
  rw [Scheme.IdealSheafData.support_bot, Scheme.IdealSheafData.support_top] at h2
  exact (SetLike.ext_iff.mp h2 ⟨genericPoint Y, hη⟩).1 trivial

section Lattice

open TensorProduct Finset

private theorem card_filter_lt_aux (m r : ℕ) (hr : r ≤ m) :
    (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card = r := by
  have := (Fin.card_filter_val_lt :
    (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card = min m r)
  simpa [Nat.min_eq_right hr] using this

/-- The cone generated by a subset of a basis of a lattice is smooth. -/
private theorem isSmooth_hull_image_aux {N : Type} [AddCommGroup N] {m : ℕ}
    (e : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) :
    PointedCone.IsSmooth (_root_.PointedCone.hull ℝ
      ((fun i => (1 : ℝ) ⊗ₜ[ℤ] e i) '' (L : Set (Fin m)))) := by
  classical
  have hLm : L.card ≤ m := by simpa using Finset.card_le_univ L
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq
    (Finset.univ.filter (fun i : Fin m => (i : ℕ) < L.card)) L
    (by rw [card_filter_lt_aux m _ hLm])
  refine ⟨m, e.reindex σ.symm, L.card, hLm, ?_⟩
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_setOf_eq, Module.Basis.reindex_apply, Equiv.symm_symm]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨σ.symm i, ?_, by simp⟩
    rw [← hσ] at hi
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simpa using hj
  · rintro ⟨i, hi, rfl⟩
    refine ⟨σ i, ?_, rfl⟩
    rw [← hσ]
    simp [hi]

/-- Every cone of the linearity subdivision of the barycentric set of `cone(b i : i < r)` is
smooth: it is generated by part of a basis of the lattice. -/
private theorem isSmooth_of_mem_linearitySubdivision_aux {N : Type} [AddCommGroup N] {m r : ℕ}
    (hr : r ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {κ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hκ : κ ∈ linearitySubdivision ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (_root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
        ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) : Finset (Fin m)) : Set (Fin m))))
      (barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := ℝ) b
        (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r))).1.toFinset
      ((barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := ℝ) b
        (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r))).1.toFinset_nonempty.2
        (barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := ℝ) b
          (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r))).2.1)) :
    PointedCone.IsSmooth κ := by
  obtain ⟨π, hπ, L, hL⟩ := exists_eq_hull_of_mem_linearitySubdivision_barycentricSet b _ hκ
  have hcard := card_filter_lt_aux m r hr
  have hπlt : ∀ k, ((π k : Fin m) : ℕ) <
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card := by
    intro k
    have : π k ∈ Finset.map π Finset.univ := Finset.mem_map_of_mem _ (Finset.mem_univ k)
    rw [hπ] at this
    have h2 : ((π k : Fin m) : ℕ) < r := by simpa using this
    omega
  have hc : (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card ≤ m := by omega
  let π'f : Fin (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card →
      Fin (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card :=
    fun k => ⟨(π k : ℕ), hπlt k⟩
  have hinj : Function.Injective π'f := by
    intro a b' h
    apply π.injective
    apply Fin.ext
    simpa [π'f] using congrArg Fin.val h
  let π' := Equiv.ofBijective π'f (Finite.injective_iff_bijective.1 hinj)
  obtain ⟨b', hb'⟩ := Module.Basis.exists_barycentric_basis b hc π'
  have key : ∀ l : Fin (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card,
      ∑ j : Fin (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card with l ≤ j, b (π j) =
        b' (Fin.castLE hc l) := by
    intro l
    rw [hb']
    simp only [Fin.coe_castLE, l.isLt, dif_pos]
    rw [Finset.filter_le_eq_Ici]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Fin.castLE hc (π' k) = π k := Fin.ext (by simp [π', π'f])
    rw [this]
  rw [hL]
  have : (fun l : Fin (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card =>
      (1 : ℝ) ⊗ₜ[ℤ] ∑ j : Fin (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card
        with l ≤ j, b (π j)) = fun l => (1 : ℝ) ⊗ₜ[ℤ] b' (Fin.castLE hc l) := by
    funext l; rw [key]
  rw [this]
  have h2 := isSmooth_hull_image_aux b' (L.map (Fin.castLEEmb hc))
  simpa [Set.image_image] using h2

end Lattice

section LocalData

open CategoryTheory.Limits TensorProduct

/-- The ideal sheaf on `X_σ` of the monomial ideal of a set `S₀` of lattice points. -/
private noncomputable abbrev monomialIdealSheaf_aux {N : Type} [AddCommGroup N]
    (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (S0 : Set (Module.Dual ℤ N)) :
    (Spec (CommRingCat.of (supportedSubalgebra ℂ
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N)))))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of
    (supportedSubalgebra ℂ (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))))).inv.hom
    (monomialIdeal ℂ (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (ℝ ⊗[ℤ] N))) S0))

/-- Replacing the cone `τ` by a cone with the same underlying set. -/
private theorem transport_cone_aux {N : Type} [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {X' : Scheme.{0}}
    (ρ' : X' ⟶ affineToricVariety ℂ ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N)))
    (S : Set (ℝ ⊗[ℤ] N)) (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (hτS : (τ : Set (ℝ ⊗[ℤ] N)) = S)
    (hτ : τ ≤ σ) (hSσ : S ⊆ (σ : Set (ℝ ⊗[ℤ] N)))
    (ι : affineToricVariety ℂ ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) S ⟶ X')
    (hι : IsOpenImmersion ι)
    (heq : ι ≫ ρ' = toricMorphism ℂ ℝ
      (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      (p' := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      LinearMap.id LinearMap.id (fun _ _ => rfl)
      (fun v hv => by rw [LinearMap.baseChange_id]; exact hSσ hv))
    (z : X') (hz : z ∈ Set.range ι.base) :
    ∃ ι' : affineToricVariety ℂ ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (τ : Set (ℝ ⊗[ℤ] N)) ⟶ X',
      IsOpenImmersion ι' ∧
      ι' ≫ ρ' = toricMorphism ℂ ℝ
        (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        LinearMap.id LinearMap.id (fun _ _ => rfl)
        (fun v hv => by rw [LinearMap.baseChange_id]; exact hτ hv) ∧
      z ∈ Set.range ι'.base := by
  subst hτS
  exact ⟨ι, hι, heq, hz⟩

/-- Every quasi-compact open of the blow-up of a locally noetherian scheme has finitely many
irreducible components. -/
private theorem finite_irreducibleComponents_blowUp_aux_aux {X : Scheme.{0}}
    [IsLocallyNoetherian X] (I : X.IdealSheafData) :
    ∀ U : (blowUp I).Opens, IsCompact (U : Set (blowUp I)) →
      (irreducibleComponents U).Finite := by
  haveI : IsLocallyNoetherian (blowUp I) :=
    LocallyOfFiniteType.isLocallyNoetherian (blowUpToBase I)
  intro U hU
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hU
  haveI : IsNoetherian U.toScheme := {}
  haveI : TopologicalSpace.NoetherianSpace U := inferInstance
  exact TopologicalSpace.NoetherianSpace.finite_irreducibleComponents

/-- A smooth morphism is locally of finite type. -/
private theorem locallyOfFiniteType_of_smooth_aux {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] :
    LocallyOfFiniteType f := inferInstance

/-- A scheme smooth over a locally noetherian scheme is locally noetherian. -/
private theorem isLocallyNoetherian_of_smooth_aux {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    [IsLocallyNoetherian Y] : IsLocallyNoetherian X := by
  haveI := locallyOfFiniteType_of_smooth_aux f
  exact LocallyOfFiniteType.isLocallyNoetherian f

/-- A point of an open `U` lies in the image of `U` under any isomorphism onto `U`. -/
private theorem mem_range_iso_comp_aux {X S : Scheme.{0}} (U : X.Opens) (e : S ≅ U.toScheme)
    (z : X) (hz : z ∈ U) : z ∈ Set.range (e.hom ≫ U.ι).base := by
  have : z ∈ Set.range U.ι.base := by rw [Scheme.Opens.range_ι]; exact hz
  obtain ⟨y, hy⟩ := this
  refine ⟨e.inv.base y, ?_⟩
  rw [← hy]
  simp

/-- Every point of the normalized blow-up of the monomial ideal of the barycentric set of
`cone(b i : i < r)` lies in the image of a toric chart `X_τ ⟶ X_{σ,A}` with smooth cone `τ ≤ σ`. -/
private theorem cover_aux {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    {m r : ℕ} (hr : r ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσrp : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (hσ : σ = _root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
      ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) : Finset (Fin m)) : Set (Fin m))))
    (S0 : Set (Module.Dual ℤ N))
    (hS0 : ((barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := ℝ) b
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r))).1.toFinset :
        Set (Module.Dual ℤ N)) = S0)
    (hI0 : ∀ U : (blowUp (monomialIdealSheaf_aux σ S0)).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite) :
    ∀ z : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp (monomialIdealSheaf_aux σ S0)) hI0,
      ∃ (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (hτ : τ ≤ σ), PointedCone.IsSmooth τ ∧
        ∃ ι : affineToricVariety ℂ ℝ
            (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (τ : Set (ℝ ⊗[ℤ] N)) ⟶
              Stacks.AlgebraicGeometry.Normalization.normalizationScheme
                (blowUp (monomialIdealSheaf_aux σ S0)) hI0,
          IsOpenImmersion ι ∧
          ι ≫ normalizedBlowUp (monomialIdealSheaf_aux σ S0) hI0 = toricMorphism ℂ ℝ
            (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
            (p' := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
            LinearMap.id LinearMap.id (fun _ _ => rfl)
            (fun v hv => by rw [LinearMap.baseChange_id]; exact hτ hv) ∧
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
  have hcharts := PointedCone.IsRationalPolyhedral.exists_opens_iso_affineToricVariety_of_normalizedBlowUp
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσrp hσs hbar.1.toFinset hAne hAσ hI0
  refine hcharts.elim fun U h1 => h1.elim fun ιU h2 => ?_
  have hcov := h2.1
  have hcomp := h2.2.1
  have hz : z ∈ (⨆ a, U a : TopologicalSpace.Opens _) := by rw [hcov]; trivial
  obtain ⟨a, hza⟩ := TopologicalSpace.Opens.mem_iSup.1 hz
  refine (PointedCone.IsRationalPolyhedral.exists_linearityCone
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσrp hσs hbar.1.toFinset hAne
    a.2).elim fun τ hτ => ?_
  have hτS := hτ.1
  have hτσ : τ ≤ _root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
      ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) : Finset (Fin m)) : Set (Fin m))) :=
    fun u hu => by
      have hu' : u ∈ (τ : Set (ℝ ⊗[ℤ] N)) := hu
      rw [hτS] at hu'
      exact hu'.1
  have hrefl : PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) τ τ :=
    ⟨0, by simp [_root_.PointedCone.mem_dual], by ext u; simp⟩
  have hκ := (⟨a, a.2, τ, hτS, hrefl⟩ : τ ∈ linearitySubdivision ℝ
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) _ hbar.1.toFinset hAne)
  have hsm := isSmooth_of_mem_linearitySubdivision_aux hr b hκ
  have hzr := mem_range_iso_comp_aux (U a) (ιU a) z hza
  have hSσ : (τ : Set (ℝ ⊗[ℤ] N)) ⊆ ((_root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
      ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) : Finset (Fin m)) : Set (Fin m))) :
        _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)) := hτσ
  refine (transport_cone_aux (normalizedBlowUp (monomialIdealSheaf_aux _ _) hI0) _ τ hτS hτσ
    (hτS ▸ hSσ) ((ιU a).hom ≫ (U a).ι) inferInstance (by rw [Category.assoc]; exact hcomp a)
    z hzr).elim fun ι' h => ?_
  exact ⟨τ, hτσ, hsm, ι', h.1, h.2.1, h.2.2⟩

/-- The local data of a chart with smooth cone: the normalized blow-up is, over the chart, the
base change of the normalized blow-up `ρ'` of the barycentric monomial ideal, and every point of
the source `X'` of `ρ'` lies in the image of a smooth toric chart. -/
private theorem local_data_aux {Y B : Scheme.{0}}
    {sB : B ⟶ Spec (.of ℂ)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y} {d : ℕ} {y : Y}
    (hY : AlgebraicGeometry.IsVariety ℂ (f ≫ sB)) [Smooth (f ≫ sB)]
    (hd : topologicalKrullDim Y = d)
    (hI : ∀ U : (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d)).Opens,
      IsCompact (U : Set (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d))) →
        (irreducibleComponents U).Finite)
    (C : ToroidalChart sB DB f D y)
    (hC : letI := C.addCommGroup
      PointedCone.IsSmooth C.σ) :
    letI := C.addCommGroup
    ∃ (X' : Scheme.{0})
      (ρ' : X' ⟶ affineToricVariety ℂ ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))
      (θ : pullback (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI)
        (C.p ≫ pullback.fst f C.q) ≅ pullback ρ' (C.c ≫ pullback.fst _ _)),
      θ.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∀ z : X', ∃ (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] C.N)) (hτ : τ ≤ C.σ), PointedCone.IsSmooth τ ∧
        ∃ ι : affineToricVariety ℂ ℝ
            (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
            (τ : Set (ℝ ⊗[ℤ] C.N)) ⟶ X',
          IsOpenImmersion ι ∧
          ι ≫ ρ' = toricMorphism ℂ ℝ
            (p := (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N))
            (p' := (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N))
            LinearMap.id LinearMap.id (fun _ _ => rfl)
            (fun v hv => by rw [LinearMap.baseChange_id]; exact hτ hv) ∧
          z ∈ Set.range ι.base := by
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
  have hsm := PointedCone.IsSmooth.smooth_affineToricVariety (k := ℂ)
    (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) hC
  haveI hlfp := hsm
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of (supportedSubalgebra ℂ
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
        (C.σ : Set (ℝ ⊗[ℤ] C.N)))))) :=
    isLocallyNoetherian_of_smooth_aux (Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (supportedSubalgebra ℂ (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))))))
  have hA := finite_irreducibleComponents_blowUp_aux_aux
    (monomialIdealSheaf_aux C.σ (barycentricSet b.dualBasis
      ({i : Fin m | (i : ℕ) < r} : Finset (Fin m))))
  refine (ToroidalChart.exists_iso_pullback_normalizedBlowUp_normalCrossingIdeal hY hd hI C b r hσ
    hA).elim fun e he => ?_
  exact ⟨_, normalizedBlowUp _ hA, e, he, cover_aux hr b C.isRationalPolyhedral C.salient hσF _
    (Set.Finite.coe_toFinset _) hA⟩

/-- Over a closed point `x` of `X` and the closed base point of a toroidal chart at `r x` there is
a closed point of the fibre product `X ×_Y W`. -/
private theorem exists_closed_point_over_aux {X Y B : Scheme.{0}}
    {sB : B ⟶ Spec (.of ℂ)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y} (r : X ⟶ Y)
    [LocallyOfFiniteType (f ≫ sB)] [LocallyOfFiniteType r] (x : X)
    (C : ToroidalChart sB DB f D (r.base x)) (hxc : IsClosed ({x} : Set X))
    (hy : r.base x ∈ closedPoints Y) :
    ∃ t' : ↑(pullback r (C.p ≫ pullback.fst f C.q)), IsClosed ({t'} : Set _) ∧
      (pullback.fst r (C.p ≫ pullback.fst f C.q)).base t' = x ∧
      (pullback.snd r (C.p ≫ pullback.fst f C.q)).base t' = C.w := by
  haveI : LocallyOfFiniteType (C.p ≫ pullback.snd f C.q ≫ C.q ≫ sB) :=
    C.isVariety.toLocallyOfFiniteType
  have hwc : IsClosed ({C.w} : Set C.W) :=
    ((closedPoints_of_locallyOfFiniteType_field ℂ).1 _ C.w).2
      (ToroidalChart.bijective_residueFieldMap_w hy C)
  have hcomm : r.base x = (C.p ≫ pullback.fst f C.q).base C.w := C.fst_apply.symm
  obtain ⟨t, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := r) (g := C.p ≫ pullback.fst f C.q) x C.w hcomm
  haveI : LocallyOfFiniteType (pullback.snd r (C.p ≫ pullback.fst f C.q) ≫
      C.p ≫ pullback.snd f C.q ≫ C.q ≫ sB) := inferInstance
  have hZ : IsClosed ((pullback.fst r (C.p ≫ pullback.fst f C.q)).base ⁻¹' {x} ∩
      (pullback.snd r (C.p ≫ pullback.fst f C.q)).base ⁻¹' {C.w}) :=
    (hxc.preimage (pullback.fst r (C.p ≫ pullback.fst f C.q)).continuous).inter
      (hwc.preimage (pullback.snd r (C.p ≫ pullback.fst f C.q)).continuous)
  obtain ⟨t', ht'Z, ht'c⟩ := (closedPoints_of_locallyOfFiniteType_field ℂ).2.1
    (pullback.snd r (C.p ≫ pullback.fst f C.q) ≫ C.p ≫ pullback.snd f C.q ≫ C.q ≫ sB) _ hZ
    ⟨t, ht1, ht2⟩
  exact ⟨t', ht'c, ht'Z.1, ht'Z.2⟩

/-- A morphism of `ℂ`-schemes locally of finite type, whose base change along every toroidal chart
with smooth cone at a closed point is, with `X'` covered by smooth toric charts, a base change of
a morphism `ρ'` to `X_σ`, is chartwise toric. -/
private theorem isChartwiseToric_of_local_aux {X Y B : Scheme.{0}}
    {sB : B ⟶ Spec (.of ℂ)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y} (r : X ⟶ Y)
    [LocallyOfFiniteType (f ≫ sB)] [LocallyOfFiniteType (r ≫ f ≫ sB)]
    (h : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      ∃ (X' : Scheme.{0})
        (ρ' : X' ⟶ affineToricVariety ℂ ℝ
          (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))
        (θ : pullback r (C.p ≫ pullback.fst f C.q) ≅ pullback ρ' (C.c ≫ pullback.fst _ _)),
        θ.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        ∀ z : X', ∃ (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] C.N)) (hτ : τ ≤ C.σ),
          PointedCone.IsSmooth τ ∧
          ∃ ι : affineToricVariety ℂ ℝ
              (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
              (τ : Set (ℝ ⊗[ℤ] C.N)) ⟶ X',
            IsOpenImmersion ι ∧
            ι ≫ ρ' = toricMorphism ℂ ℝ
              (p := (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N))
              (p' := (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N))
              LinearMap.id LinearMap.id (fun _ _ => rfl)
              (fun v hv => by rw [LinearMap.baseChange_id]; exact hτ hv) ∧
            z ∈ Set.range ι.base) :
    IsChartwiseToric sB DB f D r := by
  haveI : LocallyOfFiniteType r := locallyOfFiniteType_of_comp r (f ≫ sB)
  intro x hx
  have hxc : IsClosed ({x} : Set X) := hx
  have hy : r.base x ∈ closedPoints Y :=
    (closedPoints_of_locallyOfFiniteType_field ℂ).2.2 (r ≫ f ≫ sB) (f ≫ sB) r rfl x hxc
  have hh := h (r.base x) hy
  refine hh.elim fun C hC => ?_
  letI := C.addCommGroup
  obtain ⟨X', ρ', θ, hθ, hcover⟩ := hC
  refine ⟨C, X', ρ', θ, ⟨hθ, ?_⟩⟩
  refine (exists_closed_point_over_aux r x C hxc hy).elim fun t' ht' => ?_
  refine (hcover ((θ.hom ≫ pullback.fst ρ' (C.c ≫ pullback.fst _ _)).base t')).elim
    fun τ h1 => h1.elim fun hτ h2 => ?_
  refine h2.2.elim fun ι h3 => ?_
  exact ⟨τ, hτ, h2.1, ι, h3.1, h3.2.1, t', ht'.1, ht'.2.1, ht'.2.2, h3.2.2⟩

end LocalData

/-- **The normalized blow-up of the normal crossing ideal is chartwise toric.** Let `Y` be a
smooth complex variety of dimension `d` (a `ℂ`-scheme through `f ≫ s_B`), `f : Y ⟶ B` a morphism
and `D` a divisor on `Y` such that every closed point of `Y` has a toroidal chart of `f` with
respect to `(D, D_B)` whose cone is smooth. Then the normalized blow-up of `Y` along the normal
crossing ideal `𝒥_D = ∏_{j=1}^{d} D^j(I_D)` is chartwise toric over `(f, D, D_B)`. -/
@[mmp "lem_tsr_res2_snc_chartwise"]
public theorem isChartwiseToric_normalizedBlowUp_normalCrossingIdeal {Y B : Scheme.{0}}
    {sB : B ⟶ Spec (.of ℂ)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y} {d : ℕ}
    (hY : AlgebraicGeometry.IsVariety ℂ (f ≫ sB)) [Smooth (f ≫ sB)]
    (hd : topologicalKrullDim Y = d)
    (hD : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      PointedCone.IsSmooth C.σ)
    (hI : ∀ U : (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d)).Opens,
      IsCompact (U : Set (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d))) →
        (irreducibleComponents U).Finite) :
    IsChartwiseToric sB DB f D
      (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI) := by
  classical
  haveI := hY
  have hJ0 := normalCrossingIdeal_ne_bot_aux (D := D) hY hd
  obtain ⟨hXvar, -⟩ := isVariety_normalizedBlowUp_and_isNormal (f ≫ sB) _ hJ0 hI
  haveI : LocallyOfFiniteType (f ≫ sB) := hY.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal
      (f ≫ sB) D d) hI ≫ f ≫ sB) := hXvar.toLocallyOfFiniteType
  refine isChartwiseToric_of_local_aux _ fun y hy => ?_
  refine (hD y hy).elim fun C hC => ?_
  exact ⟨C, local_data_aux hY hd hI C hC⟩

end MMP
