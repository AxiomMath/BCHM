module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Resolution.NormalizedBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingIdeal
public import MMP.Analysis.Convex.RationalCone.SmoothCone
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Divisor.PreimageDivisor
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupSmooth
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChart
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.PreimageComponents
public import MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.SmoothToroidalChart
public import MMP.AlgebraicGeometry.Toroidal.Chart.BasePointRational
public import MMP.AlgebraicGeometry.Singularities.Snc.EtaleLocalCriterion
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSnc
public import MMP.AlgebraicGeometry.Toroidal.ToricChartEtaleCoordinates
public import MMP.AlgebraicGeometry.Toroidal.ToricChartBoundaryPullback
public import MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdeal
public import MMP.AlgebraicGeometry.Toroidal.BoundaryIdealInvertible
public import MMP.AlgebraicGeometry.Divisor.SuppIdealLocalEquation
public import MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChartwiseToric
public import MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBasePoints
public import MMP.Analysis.Convex.Fan.Barycentric.Subdivision
public import MMP.Analysis.Convex.Fan.Barycentric.Unimodular
import all MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupSmooth
import all MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChart
import all MMP.AlgebraicGeometry.Toroidal.ChartwiseToric.SmoothToroidalChart
import all MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBaseSnc
import all MMP.AlgebraicGeometry.Toroidal.ToricChartEtaleCoordinates
import all MMP.AlgebraicGeometry.Toroidal.ToricChartBoundaryPullback
import all MMP.AlgebraicGeometry.Toroidal.Chart.BoundaryIdeal
import all MMP.AlgebraicGeometry.Toroidal.BoundaryIdealInvertible
import all MMP.AlgebraicGeometry.Toroidal.Resolution.NormalCrossingBlowupChartwiseToric
import all MMP.AlgebraicGeometry.Toroidal.EquidimensionalModification.NormalizedBlowupBasePoints

/-!
# The boundary of the normalized blow-up of the normal crossing ideal is snc

Let `Y` be a smooth variety of dimension `d` over an algebraically closed field `k`, `f : Y → B` a
morphism to a `k`-scheme `B` with a divisor `D_B`, and `D` a divisor on `Y` such that every closed
point of `Y` has a toroidal chart of `f` with respect to `(D, D_B)` (`ToroidalChart`) whose cone is
smooth (`PointedCone.IsSmooth`). Let `r : X → Y` be the normalized blow-up (`normalizedBlowUp`) of
the normal crossing ideal `𝒥_D` (`Mori.DivisorWithCoeffs.normalCrossingIdeal`); `X` is a smooth
variety (`isVariety_normalizedBlowUp_normalCrossingIdeal_and_smooth`). Then `r⁻¹(Supp D)` is a
divisor on `X`, and with its reduced structure it is an snc divisor.

Étale locally at a closed point of `r⁻¹(Supp D)`, the pull-back `r^*D` of the Cartier divisor `D`
is `∑_{l ∈ L} (c - l + 1) div(w_l)` for part `(w_l)` of an étale coordinate system, with pairwise
distinct positive multiplicities; these multiplicities separate the local branches, and the
étale-local snc criterion applies.

## Main results

* `isSNCDivisor_preimageDivisor_normalizedBlowUp_normalCrossingIdeal`: the reduced divisor
  `r⁻¹(Supp D)_red` is an snc divisor on `X`, and its support is all of `r⁻¹(Supp D)`.

## Implementation notes

* "`Y` is a smooth variety of dimension `d`" is `AlgebraicGeometry.IsVariety k (f ≫ s_B)`
  together with `AlgebraicGeometry.SmoothOfRelativeDimension d (f ≫ s_B)`; `X` is a `k`-scheme
  through `r ≫ f ≫ s_B`.
* Abramovich and Karu work over `ℂ`; the statement is made over an algebraically closed field `k`.
* "The reduced closed subscheme `r⁻¹(Supp D)` is a reduced divisor" is the pair of statements that
  the reduced divisor `Mori.preimageDivisor r (Supp D)`, the sum of the components of `r⁻¹(Supp D)`
  which are prime divisors, is snc (`Flips.IsSNCDivisor`), and that its support is the whole of
  `r⁻¹(Supp D)`, so that no component of `r⁻¹(Supp D)` is of higher codimension.
* Abramovich and Karu assume `(B, D_B)` an snc pair, `D` reduced and `d ≥ 1`. These are not
  hypotheses: every toroidal chart contains an snc chart of `(B, D_B)`; `𝒥_D`, the charts and the
  conclusion depend only on `Supp D`; and for `d = 0` the variety `Y` carries no prime divisor, so
  `D = 0` and the conclusion is about the empty divisor.
* The normalization of the blow-up takes the finiteness of the irreducible components of every
  quasi-compact open of `Bl_{𝒥_D} Y` as the argument `hI` of `normalizedBlowUp`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

section Aux

open TensorProduct TopologicalSpace

/-- The toric morphism of the identity of the lattice is the `Spec` of an inclusion of algebras of
monoid algebras. -/
private theorem toricMorphism_id_eq_inclusion_aux {k : Type u} [CommRing k] {N : Type}
    [AddCommGroup N] {τ σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hτ : τ ≤ σ)
    (hle : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))) ≤
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (τ : Set (ℝ ⊗[ℤ] N)))) :
    toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        LinearMap.id LinearMap.id (fun _ _ => rfl)
        (fun v hv => by rw [LinearMap.baseChange_id]; exact hτ hv) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) := by
  unfold toricMorphism
  congr 2
  ext x
  simp [Subalgebra.inclusion]

/-- Over a closed point `x` of `X` and the closed base point of a toroidal chart at `r x` there is
a closed point of the fibre product `X ×_Y W`. -/
private theorem exists_closed_point_over_k {k : Type u} [Field k] [IsAlgClosed k]
    {X Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    (r : X ⟶ Y) [LocallyOfFiniteType (f ≫ sB)] [LocallyOfFiniteType r] (x : X)
    (C : ToroidalChart sB DB f D (r.base x)) (hxc : IsClosed ({x} : Set X))
    (hy : r.base x ∈ closedPoints Y) :
    ∃ t' : ↑(pullback r (C.p ≫ pullback.fst f C.q)), IsClosed ({t'} : Set _) ∧
      (pullback.fst r (C.p ≫ pullback.fst f C.q)).base t' = x ∧
      (pullback.snd r (C.p ≫ pullback.fst f C.q)).base t' = C.w := by
  haveI : LocallyOfFiniteType (C.p ≫ pullback.snd f C.q ≫ C.q ≫ sB) :=
    C.isVariety.toLocallyOfFiniteType
  have hwc : IsClosed ({C.w} : Set C.W) :=
    ((closedPoints_of_locallyOfFiniteType_field k).1 _ C.w).2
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
  obtain ⟨t', ht'Z, ht'c⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1
    (pullback.snd r (C.p ≫ pullback.fst f C.q) ≫ C.p ≫ pullback.snd f C.q ≫ C.q ≫ sB) _ hZ
    ⟨t, ht1, ht2⟩
  exact ⟨t', ht'c, ht'Z.1, ht'Z.2⟩

/-- A morphism of `k`-schemes locally of finite type, whose base change along every toroidal chart
with smooth cone at a closed point is, with `X'` covered by smooth toric charts, a base change of
a morphism `ρ'` to `X_σ`, is chartwise toric. -/
private theorem isChartwiseToric_of_local_k {k : Type u} [Field k] [IsAlgClosed k]
    {X Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    (r : X ⟶ Y) [LocallyOfFiniteType (f ≫ sB)] [LocallyOfFiniteType (r ≫ f ≫ sB)]
    (h : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      ∃ (X' : Scheme.{u})
        (ρ' : X' ⟶ affineToricVariety k ℝ
          (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))
        (θ : pullback r (C.p ≫ pullback.fst f C.q) ≅ pullback ρ' (C.c ≫ pullback.fst _ _)),
        θ.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
        ∀ z : X', ∃ (τ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] C.N)) (hτ : τ ≤ C.σ),
          PointedCone.IsSmooth τ ∧
          ∃ ι : affineToricVariety k ℝ
              (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
              (τ : Set (ℝ ⊗[ℤ] C.N)) ⟶ X',
            IsOpenImmersion ι ∧
            ι ≫ ρ' = toricMorphism k ℝ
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
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (r ≫ f ≫ sB) (f ≫ sB) r rfl x hxc
  have hh := h (r.base x) hy
  refine hh.elim fun C hC => ?_
  letI := C.addCommGroup
  obtain ⟨X', ρ', θ, hθ, hcover⟩ := hC
  refine ⟨C, X', ρ', θ, ⟨hθ, ?_⟩⟩
  refine (exists_closed_point_over_k r x C hxc hy).elim fun t' ht' => ?_
  refine (hcover ((θ.hom ≫ pullback.fst ρ' (C.c ≫ pullback.fst _ _)).base t')).elim
    fun τ h1 => h1.elim fun hτ h2 => ?_
  refine h2.2.elim fun ι h3 => ?_
  exact ⟨τ, hτ, h2.1, ι, h3.1, h3.2.1, t', ht'.1, ht'.2.1, ht'.2.2, h3.2.2⟩

/-- The normalized blow-up of the normal crossing ideal is chartwise toric, over any
algebraically closed field. -/
private theorem isChartwiseToric_normalizedBlowUp_k {k : Type u} [Field k] [IsAlgClosed k]
    {Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    {d : ℕ} [AlgebraicGeometry.IsVariety k (f ≫ sB)] [SmoothOfRelativeDimension d (f ≫ sB)]
    (hD : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      PointedCone.IsSmooth C.σ)
    (hI : ∀ U : (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d)).Opens,
      IsCompact (U : Set (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d))) →
      (irreducibleComponents U).Finite) :
    IsChartwiseToric sB DB f D
      (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI) := by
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
  haveI : LocallyOfFiniteType (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal
      (f ≫ sB) D d) hI ≫ f ≫ sB) := hXvar.toLocallyOfFiniteType
  refine isChartwiseToric_of_local_k (DB := DB) (D := D) _ fun y hy => ?_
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
  obtain ⟨τ, hτ, hτs, hle, ι, hι, hιπ, hz⟩ := cover_k hr b C.isRationalPolyhedral C.salient hσF _
    (Set.Finite.coe_toFinset _) hA z
  refine ⟨τ, hτ, hτs, ι, hι, ?_, hz⟩
  rw [hιπ, toricMorphism_id_eq_inclusion_aux hτ hle]

/-- If `r : X ⟶ Y` is chartwise toric and `X` is a variety, the divisorial part of `r⁻¹(Supp D)`
has support all of `r⁻¹(Supp D)`. -/
private theorem supp_preimageDivisor_of_isChartwiseToric {k : Type u} [Field k]
    {X Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    (r : X ⟶ Y) (hX : AlgebraicGeometry.IsVariety k (r ≫ f ≫ sB))
    (hcw : IsChartwiseToric sB DB f D r) :
    ((preimageDivisor r D.supp).supp : Set X) = r.base ⁻¹' (D.supp : Set Y) := by
  classical
  haveI := hX
  haveI : LocallyOfFiniteType (r ≫ f ≫ sB) := hX.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (r ≫ f ≫ sB)
  haveI : QuasiCompact (r ≫ f ≫ sB) := hX.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (r ≫ f ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  refine supp_preimageDivisor_eq r D.supp ?_
  intro T hT
  obtain ⟨E, hE⟩ := hcw.exists_primeDivisor_support_eq hT
  set e := irreducibleSetEquivPoints (α := X) with he
  have hTE : T = e.symm E.genericPoint := by
    apply TopologicalSpace.IrreducibleCloseds.ext
    rw [← hE, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    rfl
  rw [hTE, Order.coheight_orderIso]
  exact E.coheight_genericPoint

/-- The barycentric basis attached to an enumeration of `{i < r}`, and the expansion of
`∑_{i < r} e_i^*` in its dual basis. -/
private theorem bary_basis_data {N : Type} [AddCommGroup N] {m r : ℕ} (hr : r ≤ m)
    (b : Module.Basis (Fin m) ℤ N)
    (π : Fin (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card ↪ Fin m)
    (hπ : Finset.univ.map π = Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)) :
    ∃ (hc : (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card ≤ m)
      (b' : Module.Basis (Fin m) ℤ N),
      (∀ l : Fin (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card,
        ∑ j : Fin (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card with l ≤ j, b (π j) =
          b' (Fin.castLE hc l)) ∧
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), b.dualBasis i =
        ∑ l : Fin m, (((if (l : ℕ) <
          (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card then
            (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card - (l : ℕ) else 0 : ℕ) : ℤ)) •
          b'.dualBasis l := by
  classical
  generalize hs_def : Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) = s at π hπ ⊢
  have hcard : s.card = r := by rw [← hs_def]; exact card_filter_lt_aux m r hr
  have hmemS : ∀ i : Fin m, i ∈ s ↔ (i : ℕ) < r := by
    intro i; rw [← hs_def]; simp
  have hπlt : ∀ k, ((π k : Fin m) : ℕ) < s.card := by
    intro k
    have : π k ∈ Finset.map π Finset.univ := Finset.mem_map_of_mem _ (Finset.mem_univ k)
    rw [hπ] at this
    have h2 := (hmemS _).1 this
    omega
  have hc : s.card ≤ m := by omega
  let π'f : Fin s.card → Fin s.card := fun k => ⟨(π k : ℕ), hπlt k⟩
  have hinj : Function.Injective π'f := by
    intro a b' h
    apply π.injective
    apply Fin.ext
    simpa [π'f] using congrArg Fin.val h
  let π' := Equiv.ofBijective π'f (Finite.injective_iff_bijective.1 hinj)
  obtain ⟨b', hb'⟩ := Module.Basis.exists_barycentric_basis b hc π'
  have key : ∀ l : Fin s.card,
      ∑ j : Fin s.card with l ≤ j, b (π j) = b' (Fin.castLE hc l) := by
    intro l
    rw [hb']
    simp only [Fin.coe_castLE, l.isLt, dif_pos]
    rw [Finset.filter_le_eq_Ici]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : Fin.castLE hc (π' k) = π k := Fin.ext (by simp [π', π'f])
    rw [this]
  refine ⟨hc, b', key, ?_⟩
  refine b'.ext fun l => ?_
  have hev : ∀ p : Fin m, (∑ i ∈ s, b.dualBasis i) (b p) = if p ∈ s then 1 else 0 := by
    intro p
    simp only [LinearMap.sum_apply, Module.Basis.dualBasis_apply_self]
    rw [Finset.sum_ite_eq]
  have hR : ∀ (ν : Fin m → ℕ) (l : Fin m),
      (∑ l' : Fin m, (ν l' : ℤ) • b'.dualBasis l') (b' l) = (ν l : ℤ) := by
    intro ν l
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.dualBasis_apply_self,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  rw [hR]
  by_cases hl : (l : ℕ) < s.card
  · rw [if_pos hl]
    have hbl : b' l = ∑ j : Fin s.card with (⟨l, hl⟩ : Fin s.card) ≤ j, b (π j) := by
      rw [key]; rfl
    rw [hbl, map_sum]
    have : ∀ j : Fin s.card, (∑ i ∈ s, b.dualBasis i) (b (π j)) = 1 := by
      intro j
      have hj : π j ∈ Finset.map π Finset.univ := Finset.mem_map_of_mem _ (Finset.mem_univ j)
      rw [hπ] at hj
      rw [hev, if_pos hj]
    simp only [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [Finset.filter_le_eq_Ici, Fin.card_Ici]
  · rw [if_neg hl]
    have hbl : b' l = b l := by
      rw [hb' l, dif_neg hl]
    rw [hbl, hev, if_neg (by rw [hmemS]; omega)]
    simp

/-- **The toric charts of the barycentric blow-up, with their cones.** Every point of the
normalized blow-up of the monomial ideal of the barycentric set of `cone(b i : i < r)` lies in the
image of an open immersion from `X_τ`, for a smooth cone `τ = cone(b' l : l ∈ L)` of the
linearity subdivision, and is the image of a point of the closed orbit of `X_τ`. -/
private theorem toric_part_bary {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {m r : ℕ} (hr : r ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσrp : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    (hσ : σ = _root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
      ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r) : Finset (Fin m)) : Set (Fin m))))
    (S0 : Set (Module.Dual ℤ N))
    (hS0 : ((barycentricSet_dualBasis_finite_nonempty_subset_toricMonoid (𝕜 := ℝ) b
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r))).1.toFinset :
        Set (Module.Dual ℤ N)) = S0)
    (hI0 : ∀ U : (blowUp (monomialIdealSheaf_k k σ S0)).Opens,
      IsCompact (SetLike.coe U) → (irreducibleComponents U).Finite)
    (z : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp (monomialIdealSheaf_k k σ S0)) hI0) :
    ∃ (b' : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) (ν : Fin m → ℕ),
      (∀ l ∈ L, ν l ≠ 0) ∧ Set.InjOn ν (L : Set (Fin m)) ∧
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), b.dualBasis i =
        ∑ l, (ν l : ℤ) • b'.dualBasis l) ∧
      ∃ (hle : supportedSubalgebra k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))) ≤
          supportedSubalgebra k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
            (_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b' l) '' (L : Set (Fin m))) :
              Set (ℝ ⊗[ℤ] N))))
        (j' : Spec (.of (supportedSubalgebra k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
            (_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b' l) '' (L : Set (Fin m))) :
              Set (ℝ ⊗[ℤ] N))))) ⟶
          Stacks.AlgebraicGeometry.Normalization.normalizationScheme
            (blowUp (monomialIdealSheaf_k k σ S0)) hI0)
        (s' : Spec (.of (supportedSubalgebra k (toricMonoid ℝ
            (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
            (_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b' l) '' (L : Set (Fin m))) :
              Set (ℝ ⊗[ℤ] N)))))),
        IsOpenImmersion j' ∧
        j' ≫ normalizedBlowUp (monomialIdealSheaf_k k σ S0) hI0 =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ∧
        j'.base s' = z ∧
        s' ∈ PrimeSpectrum.zeroLocus
          (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
            (_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b' l) '' (L : Set (Fin m))) :
              Set (ℝ ⊗[ℤ] N))
            (_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b' l) '' (L : Set (Fin m))) :
              Set (ℝ ⊗[ℤ] N)) : Set _) := by
  classical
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
  obtain ⟨a, ha, τa, hτa, hτar, hle0, j, hj, hjπ, htj⟩ := exists_chart_aux' (k := k) (𝕜 := ℝ)
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) rfl hσrp hσs hbar.1.toFinset hAne
    (As := ((hbar.1.toFinset : Finset (Module.Dual ℤ N)) : Set (Module.Dual ℤ N))) rfl hAσ hI0 z
  obtain ⟨s0, hs0⟩ := htj
  obtain ⟨mm, hm, H⟩ := point_face_aux (k := k)
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hτar s0
  obtain ⟨τf, hτf, hface⟩ := exists_face_cone_aux
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) τa hm
  obtain ⟨s', hs', hle, hmap⟩ := H (τf : Set (ℝ ⊗[ℤ] N)) hτf
  have hopen := isOpenImmersion_face_aux (k := k)
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hτar hm
    (τf : Set (ℝ ⊗[ℤ] N)) hτf hle
  have hmem : τf ∈ linearitySubdivision ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) _ hbar.1.toFinset hAne :=
    ⟨a, ha, τa, hτa, hface⟩
  obtain ⟨π, hπ, L, hL⟩ := exists_eq_hull_of_mem_linearitySubdivision_barycentricSet b _ hmem
  obtain ⟨hc, b', key, hdual⟩ := bary_basis_data hr b π hπ
  have hτ : τf = _root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b' l) ''
      ((L.map (Fin.castLEEmb hc) : Finset (Fin m)) : Set (Fin m))) := by
    rw [hL, Finset.coe_map, Set.image_image]
    congr 2
    funext l
    rw [key]
    rfl
  subst hτ
  refine ⟨b', L.map (Fin.castLEEmb hc), fun l => if (l : ℕ) <
    (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card then
      (Finset.univ.filter (fun i : Fin m => (i : ℕ) < r)).card - (l : ℕ) else 0, ?_, ?_, hdual,
    hle0.trans hle, Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) ≫ j, s',
    ?_, ?_, ?_, hs'⟩
  · intro l hl
    obtain ⟨l0, -, rfl⟩ := Finset.mem_map.1 hl
    have := l0.isLt
    simp only [Fin.castLEEmb_apply, Fin.coe_castLE, this, if_true]
    omega
  · intro l1 hl1 l2 hl2 h
    obtain ⟨l0, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hl1)
    obtain ⟨l0', -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hl2)
    have h1 := l0.isLt
    have h2 := l0'.isLt
    simp only [Fin.castLEEmb_apply, Fin.coe_castLE, h1, h2, if_true] at h
    have : l0 = l0' := Fin.ext (by omega)
    rw [this]
  · haveI := hopen
    haveI := hj
    infer_instance
  · rw [Category.assoc, hjπ, ← Spec.map_comp]
    rfl
  · rw [Scheme.Hom.comp_base, TopCat.comp_app]
    show j.base ((Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)).base s') = z
    rw [hmap]
    exact hs0

/-- The affine toric variety of the cone `cone(b l : l ∈ L)`. -/
private noncomputable abbrev Xcone (k : Type u) [Field k] {N : Type} [AddCommGroup N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) : Scheme.{u} :=
  affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N))

/-- The characters `χ^{b_i^*}` lie in the monoid of the cone `cone(b l : l ∈ L)`. -/
private theorem of'_dualBasis_mem {k : Type u} [Field k] {N : Type} [AddCommGroup N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) (i : Fin m) :
    AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis i) ∈ supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
          _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N))) := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  intro m hm
  obtain ⟨rfl, -⟩ : m = b.dualBasis i ∧ ¬(0 : k) = 1 := by
    simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
  show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
  rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
  simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
  intro j _
  split_ifs <;> simp

/-- The characters `χ^{-b_i^*}` lie in the monoid of the cone `cone(b l : l ∈ L)` when `i ∉ L`. -/
private theorem of'_neg_dualBasis_mem {k : Type u} [Field k] {N : Type} [AddCommGroup N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) {i : Fin m} (hi : i ∉ L) :
    AddMonoidAlgebra.of' k (Module.Dual ℤ N) (-b.dualBasis i) ∈ supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
          _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N))) := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  intro m hm
  obtain ⟨rfl, -⟩ : m = -b.dualBasis i ∧ ¬(0 : k) = 1 := by
    simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm
  show (1 : ℝ) ⊗ₜ _ ∈ _root_.PointedCone.dual _ _
  rw [_root_.PointedCone.dual_hull, _root_.PointedCone.mem_dual]
  simp [Module.Basis.dualBasis_apply_self, Finsupp.single_apply]
  intro j hj
  have : j ≠ i := fun h => hi (h ▸ hj)
  simp [this]

/-- The coordinate `χ^{b_i^*}` as a global section of `X_τ`, `τ = cone(b l : l ∈ L)`. -/
private noncomputable def charSection (k : Type u) [Field k] {N : Type} [AddCommGroup N]
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) (i : Fin m) :
    Γ(Xcone k b L, ⊤) :=
  (Scheme.ΓSpecIso (.of (supportedSubalgebra k (toricMonoid ℝ
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))))).inv
    ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis i), of'_dualBasis_mem b L i⟩

private theorem charSection_ne_zero (k : Type u) [Field k] {N : Type} [AddCommGroup N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) (i : Fin m) :
    charSection k b L i ≠ 0 := by
  intro h0
  have hinj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (supportedSubalgebra k
    (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))))).inv).1
  have := hinj (h0.trans (map_zero _).symm)
  have h2 := congrArg Subtype.val this
  simp [AddMonoidAlgebra.of'_apply] at h2

private theorem isUnit_charSection (k : Type u) [Field k] {N : Type} [AddCommGroup N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) {i : Fin m} (hi : i ∉ L) :
    IsUnit (charSection k b L i) := by
  have : IsUnit (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis i),
      of'_dualBasis_mem b L i⟩ : supportedSubalgebra k (toricMonoid ℝ
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (-b.dualBasis i),
      of'_neg_dualBasis_mem b L hi⟩, ?_⟩
    apply Subtype.ext
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.one_def]
  exact this.map _

/-- A global section of `X_τ` whose character is `∑ ν_l b_l^*` is `∏ s_l ^ ν_l`. -/
private theorem eq_prod_charSection (k : Type u) [Field k] {N : Type} [AddCommGroup N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) (ν : Fin m → ℕ)
    (a : Γ(Xcone k b L, ⊤))
    (ha : (((Scheme.ΓSpecIso (.of (supportedSubalgebra k
    (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))))).hom a : supportedSubalgebra k
    (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))) :
        AddMonoidAlgebra k (Module.Dual ℤ N)) =
      AddMonoidAlgebra.of' k (Module.Dual ℤ N) (∑ l, (ν l : ℤ) • b.dualBasis l)) :
    a = ∏ l, charSection k b L l ^ ν l := by
  classical
  have hinj := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (supportedSubalgebra k
    (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))))).hom).1
  apply hinj
  apply Subtype.ext
  rw [ha, map_prod]
  have h1 : ∀ x : Fin m, (Scheme.ΓSpecIso (.of (supportedSubalgebra k
    (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))))).hom (charSection k b L x ^ ν x) =
      (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis x), of'_dualBasis_mem b L x⟩ :
        supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))) ^ ν x := by
    intro x
    rw [map_pow]
    congr 1
    simp [charSection]
  simp only [h1]
  rw [← Subalgebra.coe_val, map_prod]
  simp only [Subalgebra.coe_val, SubmonoidClass.coe_pow]
  have := of'_prod_mul_of' (k := k) (Finset.univ : Finset (Fin m))
    (fun l => b.dualBasis l) ν 0
  have h0 : AddMonoidAlgebra.of' k (Module.Dual ℤ N) 0 = 1 := by
    simp [AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.one_def]
  rw [h0, mul_one, add_zero] at this
  simp only [natCast_zsmul]
  exact this.symm

/-- `k[x_1, …, x_m] → k[P_τ]`, `x_l ↦ χ^{b_l^*}`, is étale. -/
private theorem etale_aeval_charSection (k : Type u) [Field k] {N : Type} [AddCommGroup N]
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) :
    ((MvPolynomial.aeval (R := k) (fun i : Fin m =>
      (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis i), of'_dualBasis_mem b L i⟩ :
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
            _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))))).toRingHom).Etale := by
  classical
  have key := isLocalization_away_prod_X_toricMonoid_hull_basis (k := k) (𝕜 := ℝ) b L
  letI : Algebra (MvPolynomial (Fin m) k) (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
        _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))) :=
    (MvPolynomial.aeval (R := k) (fun i : Fin m =>
      (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis i), of'_dualBasis_mem b L i⟩ :
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
            _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))))).toRingHom.toAlgebra
  have hloc : IsLocalization.Away (∏ i ∈ Lᶜ, MvPolynomial.X i : MvPolynomial (Fin m) k)
      (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
        _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))) := key
  haveI : Algebra.Etale (MvPolynomial (Fin m) k) (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
        _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))) :=
    Algebra.Etale.of_isLocalizationAway (∏ i ∈ Lᶜ, MvPolynomial.X i : MvPolynomial (Fin m) k)
  exact RingHom.etale_algebraMap.2 this

/-- The structure morphism of `X_τ` over `k`. -/
private noncomputable def xstr (k : Type u) [Field k] {N : Type} [AddCommGroup N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) : Xcone k b L ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (toricMonoid ℝ
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N))))))

private theorem smooth_xstr (k : Type u) [Field k] {N : Type} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) : Smooth (xstr k b L) :=
  smooth_structure_affineToricVariety (k := k) (isSmooth_hull_image_aux b L)

/-- **Étale coordinates on a smooth toric chart.** If `ζ : Y₁ ⟶ X_τ` is smooth, where
`τ = cone(b l : l ∈ L)`, then every point of `Y₁` has an affine open neighbourhood `Y'`, integral
and smooth over `k`, with an étale map to affine space whose first `m` coordinates are the
pull-backs of the characters `χ^{b_l^*}`. -/
private theorem exists_etale_coord_of_smooth_toric (k : Type u) [Field k] {N : Type}
    [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m))
    {Y1 : Scheme.{u}} (ζ : Y1 ⟶ Xcone k b L) [Smooth ζ] (v : Y1) :
    ∃ (Y' : Y1.Opens) (_ : IsAffineOpen Y') (_ : v ∈ Y') (_ : IsIntegral Y'.toScheme)
      (_ : Smooth (Y'.ι ≫ ζ ≫ xstr k b L)) (d : ℕ)
      (e : Y'.toScheme ⟶ 𝔸(ULift.{u} (Fin (m + d)); Spec (.of k))), Etale e ∧
      ∀ l : Fin m, e.appTop (AffineSpace.coord (Spec (.of k)) ⟨Fin.castAdd d l⟩) =
        (Y'.ι ≫ ζ).appTop (charSection k b L l) := by
  classical
  haveI hsm : Smooth (xstr k b L) := smooth_xstr k b L
  have hσ : Etale (AffineSpace.homOfVector (xstr k b L)
      (fun l : ULift.{u} (Fin m) => charSection k b L l.down)) :=
    etale_homOfVector_of_aeval (k := k) (n := m) (A := supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
        _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N))))
      (fun i : Fin m => (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis i),
        of'_dualBasis_mem b L i⟩ : supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
          ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
            _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))))
      (etale_aeval_charSection k b L) (fun l => charSection k b L l) (fun l => rfl)
  set σX : Xcone k b L ⟶ 𝔸(ULift.{u} (Fin m); Spec (.of k)) :=
    AffineSpace.homOfVector (xstr k b L) (fun l : ULift.{u} (Fin m) => charSection k b L l.down)
    with hσX
  have hσXcoord : ∀ l : Fin m, σX.appTop (AffineSpace.coord (Spec (.of k)) ⟨l⟩) =
      charSection k b L l := fun l => AffineSpace.homOfVector_appTop_coord _ _ _
  have hσXover : σX ≫ 𝔸(ULift.{u} (Fin m); Spec (.of k)) ↘ Spec (.of k) = xstr k b L :=
    AffineSpace.homOfVector_over _ _
  haveI : Smooth ((⊤ : Y1.Opens).ι ≫ ζ) := inferInstance
  obtain ⟨d, U, hU, hv₀U, -, hUV, g, hg, hgo⟩ := exists_etale_affineSpace_of_smooth ζ
    (W := ⊤) (y' := v) trivial (V := ⊤) (isAffineOpen_top (Xcone k b L)) trivial
  haveI : Etale ((⊤ : (Xcone k b L).Opens).ι ≫ σX) := by
    haveI : Etale σX := hσ
    infer_instance
  obtain ⟨eU, heU, heUo, heUc⟩ := etale_affineSpace_pullback m d
    ((⊤ : (Xcone k b L).Opens).ι ≫ xstr k b L)
    ((⊤ : (Xcone k b L).Opens).ι ≫ σX) (by rw [Category.assoc, hσXover]) g
  have hgι : g ≫ 𝔸(ULift.{u} (Fin d); ((⊤ : (Xcone k b L).Opens) : Scheme)) ↘
      ((⊤ : (Xcone k b L).Opens) : Scheme) ≫ (⊤ : (Xcone k b L).Opens).ι = U.ι ≫ ζ := by
    rw [← Category.assoc, hgo, Scheme.Hom.resLE_comp_ι]
  have hover' : eU ≫ 𝔸(ULift.{u} (Fin (m + d)); Spec (.of k)) ↘ Spec (.of k) =
      U.ι ≫ ζ ≫ xstr k b L := by
    rw [heUo]
    have := congrArg (· ≫ xstr k b L) hgι
    simpa only [Category.assoc] using this
  have hcoord : ∀ l : Fin m, eU.appTop (AffineSpace.coord (Spec (.of k)) ⟨Fin.castAdd d l⟩) =
      (U.ι ≫ ζ).appTop (charSection k b L l) := by
    intro l
    rw [heUc l, ← hgι]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, hσXcoord]
  have hopen := Stacks.Chow.isOpen_connectedComponent_of_smooth (ζ ≫ xstr k b L) v
  let C : Y1.Opens := ⟨connectedComponent v, hopen⟩
  haveI hCint : IsIntegral C.toScheme :=
    Stacks.Chow.isIntegral_connectedComponent_of_smooth (ζ ≫ xstr k b L) v hopen
  obtain ⟨Y', hY'aff, hv₀Y', hY'sub⟩ := exists_isAffineOpen_mem_and_subset (x := v)
    (U := U ⊓ C) ⟨hv₀U, mem_connectedComponent⟩
  have hY'U : Y' ≤ U := fun x hx => (hY'sub hx).1
  have hY'C : Y' ≤ C := fun x hx => (hY'sub hx).2
  haveI : Nonempty Y' := ⟨⟨v, hv₀Y'⟩⟩
  haveI : IsIntegral Y'.toScheme := isIntegral_of_isOpenImmersion (Scheme.homOfLE Y1 hY'C)
  haveI : IsAffine Y'.toScheme := hY'aff
  have hι : Scheme.homOfLE Y1 hY'U ≫ U.ι = Y'.ι := Scheme.homOfLE_ι _ _
  refine ⟨Y', hY'aff, hv₀Y', inferInstance, inferInstance, d,
    Scheme.homOfLE Y1 hY'U ≫ eU, ?_, ?_⟩
  · haveI := heU
    infer_instance
  · intro l
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    rw [hcoord, ← hι]
    simp only [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

/-- **The inverse image of a divisor with principal local equations is its pull-back.** Let `G₀`
be a divisor on `X` with ideal sheaf `I` such that `I` has the support of `G₀` and is locally
generated by local equations of `G₀`. If the coefficient of `E` at `Q` is the length of
`𝒪_{Y,Q} / (g⁻¹ I)_Q`, then `E` is the pull-back of `G₀` along `g`. -/
private theorem isPullback_of_comap_localEquation {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (G0 : Divisor X) (I : X.IdealSheafData) (hsupp : (I.support : Set X) = (G0.supp : Set X))
    (hsm : ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
      ∃ (g : Γ(X, U)) (φ : (RationalFunctions X)ˣ),
        (∀ (Z : irreducibleComponents X) (hZ : componentGenericPoint X Z ∈ (U : X.Opens)),
          (φ : RationalFunctions X) Z = X.presheaf.germ U _ hZ g) ∧
        Divisor.IsLocalEquation G0 U φ ∧ I.ideal U = Ideal.span {g})
    (g : Y ⟶ X) (hgen : ∀ C : irreducibleComponents Y, g (componentGenericPoint Y C) ∉ G0.supp)
    (E : Divisor Y)
    (hE : ∀ Q : MMP.Mori.PrimeDivisor Y, E Q = ((Module.length (Y.presheaf.stalk Q.genericPoint)
      (Y.presheaf.stalk Q.genericPoint ⧸
        IdealSheafData.stalk (I.comap g) Q.genericPoint)).toNat : ℤ)) :
    Divisor.IsPullback g G0 hgen E := by
  haveI : IsNoetherian Y := ⟨⟩
  refine Divisor.IsPullback.of_forall_exists fun Q => ?_
  obtain ⟨U, hyU, s, φ, hgerm, hloc, hideal⟩ := hsm (g Q.genericPoint)
  have hQU : Q.genericPoint ∈ g ⁻¹ᵁ (U : X.Opens) := hyU
  have hE' : (Q.support ∩ g ⁻¹ᵁ (U : X.Opens)).Nonempty := (Q.genericPoint_mem_iff _).mp hQU
  refine ⟨U, φ, hloc, hE', ?_⟩
  have hst : ∀ (x : X) (hx : x ∈ (U : X.Opens)),
      I.stalkIdeal x = Ideal.span {(X.presheaf.germ U x hx).hom s} := by
    intro x hx
    rw [Scheme.IdealSheafData.stalkIdeal_eq_stalk,
      AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ _ x U hx, hideal, Ideal.map_span,
      Set.image_singleton]
  set t : Q.localRing := (g.stalkMap Q.genericPoint).hom ((X.presheaf.germ U _ hyU).hom s)
    with ht
  have hcomap : IdealSheafData.stalk (I.comap g) Q.genericPoint = Ideal.span {t} := by
    rw [MMP.stalk_comap_eq_span I g U hideal hQU,
      ht, Scheme.Hom.germ_stalkMap_apply]
  change E Q = _
  rw [hE Q, hcomap]
  change (((Module.length Q.localRing (Q.localRing ⧸ Ideal.span {t})).toNat : ℕ) : ℤ) = _
  set z := componentGenericPoint Y Q.component with hz
  have hZ : g z ∈ (U : X.Opens) := Q.map_componentGenericPoint_mem g hE'
  have hzP : g z ∉ I.support := by
    intro hmem
    exact hgen Q.component (show g z ∈ ((DivisorWithCoeffs.supp G0 : Closeds X) : Set X) from by
      rw [← hsupp]; exact hmem)
  have hunit : IsUnit ((X.presheaf.germ U (g z) hZ).hom s) := by
    rw [← Ideal.span_singleton_eq_top, ← hst _ hZ]
    exact I.stalkIdeal_eq_top_of_notMem_support hzP
  set W := MMP.Mori.pointComponent (g z)
  have hW : g z ∈ W.1 := MMP.Mori.mem_pointComponent _
  have hWU : componentGenericPoint X W ∈ (U : X.Opens) :=
    ((isGenericPoint_componentGenericPoint X W).specializes hW).mem_open U.1.isOpen hZ
  have ha : (MMP.Mori.stalkToRationalFunctions X hW).hom hunit.unit =
      (φ : RationalFunctions X) W := by
    rw [hgerm W hWU, IsUnit.unit_spec]
    exact TopCat.Presheaf.germ_stalkSpecializes_apply ..
  rw [MMP.Mori.pullbackComponent_eq _ hloc _ hW hunit.unit ha]
  set v := Units.map (g.stalkMap z).hom.toMonoidHom hunit.unit
  have hu : (v : Y.presheaf.stalk z) = Q.toComponent.hom t := by
    change (g.stalkMap z).hom ((X.presheaf.germ U (g z) hZ).hom s) =
      (Y.presheaf.stalkSpecializes _).hom
        ((g.stalkMap Q.genericPoint).hom ((X.presheaf.germ U _ hyU).hom s))
    rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply]
    exact (TopCat.Presheaf.germ_stalkSpecializes_apply ..).symm
  have ht0 : t ≠ 0 := by
    intro h0
    have : (v : Y.presheaf.stalk z) = 0 := by rw [hu, h0, map_zero]
    exact v.ne_zero this
  have h1 := Q.valuation_eq_exp_ordUnit v
  rw [hu, valuation_toComponent_eq_length Q ht0] at h1
  rw [← WithZero.exp_injective h1]

private theorem isDomain_supportedSubalgebra_gen (k : Type u) [Field k] {N : Type}
    [AddCommGroup N] {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (P : AddSubmonoid (Module.Dual ℤ N)) : IsDomain (supportedSubalgebra k P) := by
  haveI : IsDomain (AddMonoidAlgebra k (Module.Dual ℤ N)) :=
    (isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k)
      b.dualBasis).2.2.1
  infer_instance

private theorem isIntegral_Xcone (k : Type u) [Field k] {N : Type} [AddCommGroup N] {m : ℕ}
    (b : Module.Basis (Fin m) ℤ N) (L : Finset (Fin m)) : IsIntegral (Xcone k b L) := by
  haveI := isDomain_supportedSubalgebra_gen k b (toricMonoid ℝ
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))
  infer_instance

/-- Étale monomial data at a point `x` of `X` for a morphism `r : X ⟶ Y` and a divisor `G₀` on
`Y`: an étale chart `g : Y' ⟶ X` through `x` and an étale map `e : Y' ⟶ 𝔸^n_k` such that the
pull-back of `G₀` to `Y'` is a monomial, with distinct nonzero exponents, in distinct coordinates
vanishing at a point over `x`. -/
private def MonChartAt (k : Type u) [Field k] {X Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormal Y] (G0 : Divisor Y) (r : X ⟶ Y) (x : X) : Prop :=
  ∃ (Y' : Scheme.{u}) (_ : IsLocallyNoetherian Y') (_ : IsNormal Y') (_ : CompactSpace Y')
    (g : Y' ⟶ X) (_ : Etale g) (f' : Y' ⟶ Y) (_ : g ≫ r = f') (y' : Y') (_ : g.base y' = x)
    (n : Type u) (_ : Finite n) (e : Y' ⟶ 𝔸(n; Spec (.of k))) (_ : Etale e) (ρ : ℕ)
    (ι : Fin ρ → n) (_ : Function.Injective ι) (w : Fin ρ → Γ(Y', ⊤))
    (_ : ∀ l, w l = e.appTop (AffineSpace.coord (Spec (.of k)) (ι l)))
    (_ : ∀ l, y' ∈ Y'.zeroLocus {w l}) (c : Fin ρ → ℕ) (_ : ∀ l, c l ≠ 0)
    (_ : Function.Injective c)
    (hf : ∀ Z : irreducibleComponents Y', f' (componentGenericPoint Y' Z) ∉ G0.supp)
    (G'' : Divisor Y') (_ : G0.IsPullback f' hf G'')
    (ψ : Fin ρ → (RationalFunctions Y')ˣ)
    (_ : ∀ l (Z : irreducibleComponents Y'), (ψ l : RationalFunctions Y') Z =
      (Y'.presheaf.germ ⊤ (componentGenericPoint Y' Z) trivial).hom (w l)),
    G''.IsLocalEquation ⊤ (∏ l, ψ l ^ c l)

/-- **Monomial charts from a smooth toric chart.** -/
private theorem monChartAt_of_smooth_toric (k : Type u) [Field k] {N : Type} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (L : Finset (Fin m)) (ν : Fin m → ℕ) (hν0 : ∀ l ∈ L, ν l ≠ 0)
    (hνinj : Set.InjOn ν (L : Set (Fin m)))
    {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    (r : X ⟶ Y) (G0 : Divisor Y) (I : Y.IdealSheafData)
    (hsupp : (I.support : Set Y) = (G0.supp : Set Y))
    (hsm : ∀ y : Y, ∃ U : Y.affineOpens, y ∈ (U : Y.Opens) ∧
      ∃ (g : Γ(Y, U)) (φ : (RationalFunctions Y)ˣ),
        (∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ (U : Y.Opens)),
          (φ : RationalFunctions Y) Z = Y.presheaf.germ U _ hZ g) ∧
        Divisor.IsLocalEquation G0 U φ ∧ I.ideal U = Ideal.span {g})
    (x : X) {Y1 : Scheme.{u}} (ζ : Y1 ⟶ Xcone k b L) [Smooth ζ] (q1 : Y1 ⟶ X) [Etale q1]
    (aτ : Γ(Xcone k b L, ⊤))
    (haτ : (((Scheme.ΓSpecIso (.of (supportedSubalgebra k
    (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))))).hom aτ : supportedSubalgebra k
    (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
      _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)))) :
        AddMonoidAlgebra k (Module.Dual ℤ N)) =
      AddMonoidAlgebra.of' k (Module.Dual ℤ N) (∑ l, (ν l : ℤ) • b.dualBasis l))
    (hcomap : I.comap (q1 ≫ r) =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {aτ})).comap ζ)
    (v : Y1) (hv : q1.base v = x)
    (hvan : ζ.base v ∈ PrimeSpectrum.zeroLocus
      (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
          _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N))
        ((_root_.PointedCone.hull ℝ ((fun l => (1 : ℝ) ⊗ₜ[ℤ] b l) '' (L : Set (Fin m))) :
          _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Set (ℝ ⊗[ℤ] N)) : Set _)) :
    MonChartAt k G0 r x := by
  classical
  obtain ⟨Y', hY'aff, hvY', hint, hsmY', d, e, het, hecoord⟩ :=
    exists_etale_coord_of_smooth_toric k b L ζ v
  haveI : IsAffine Y'.toScheme := hY'aff
  haveI := hint
  haveI hnoeth : IsLocallyNoetherian Y'.toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian (Y'.ι ≫ ζ ≫ xstr k b L)
  haveI hnorm : IsNormal Y'.toScheme := isNormal_of_smooth_over_field (Y'.ι ≫ ζ ≫ xstr k b L)
  haveI : Etale e := het
  haveI := isIntegral_Xcone k b L
  haveI : Flat (Y'.ι ≫ ζ) := inferInstance
  haveI hred : AlgebraicGeometry.IsReduced Y'.toScheme :=
    AlgebraicGeometry.isReduced_of_isIntegral (X := Y'.toScheme)
  let lj : Fin L.card → Fin m := fun j => ((L.equivFin.symm j : L) : Fin m)
  have hlj : ∀ j, lj j ∈ L := fun j => (L.equivFin.symm j).2
  have hljinj : Function.Injective lj := by
    intro j j' h
    have : (L.equivFin.symm j : L) = L.equivFin.symm j' := Subtype.ext h
    exact L.equivFin.symm.injective this
  set fstr : Y'.toScheme ⟶ Xcone k b L := Y'.ι ≫ ζ with hfstr
  let a : Fin L.card → Γ(Y'.toScheme, ⊤) := fun j => fstr.appTop (charSection k b L (lj j))
  have ha : ∀ j (Z : irreducibleComponents Y'.toScheme),
      (Y'.toScheme.presheaf.germ ⊤ (componentGenericPoint Y'.toScheme Z) trivial).hom (a j) ≠ 0 :=
    fun j Z => germ_appTop_ne_zero fstr (charSection_ne_zero k b L (lj j)) Z
  choose φ hφ using fun j => exists_unit_rationalFunctions (a j) (ha j)
  have hunit : IsUnit (∏ l ∈ Lᶜ, (fstr.appTop (charSection k b L l)) ^ ν l) := by
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one ?_
    intro l hl
    have hl' : l ∉ L := by simpa using hl
    exact ((isUnit_charSection k b L hl').map _).pow _
  obtain ⟨u, hu⟩ := hunit
  have hw : fstr.appTop aτ = (u : Γ(Y'.toScheme, ⊤)) * ∏ j, a j ^ (ν (lj j)) := by
    rw [eq_prod_charSection k b L ν aτ haτ]
    simp only [map_prod, map_pow]
    rw [← Finset.prod_mul_prod_compl L, mul_comm, ← hu]
    congr 1
    rw [← Finset.prod_coe_sort L]
    exact Fintype.prod_equiv L.equivFin _ _ (fun l => by simp [a, lj])
  have hstalk : ∀ x' : Y'.toScheme,
      IdealSheafData.stalk (I.comap (Y'.ι ≫ q1 ≫ r)) x' =
        Ideal.span {Y'.toScheme.presheaf.germ ⊤ x' trivial (fstr.appTop aτ)} := by
    intro x'
    rw [Scheme.IdealSheafData.comap_comp, hcomap, ← Scheme.IdealSheafData.comap_comp]
    exact stalk_comap_ofIdealTop_span fstr aτ x'
  have hne : ∀ Z : irreducibleComponents Y'.toScheme,
      (Y'.toScheme.presheaf.germ ⊤ (componentGenericPoint Y'.toScheme Z) trivial).hom
        (fstr.appTop aτ) ≠ 0 := by
    intro Z
    haveI := (RationalFunctions.isField_stalk Y'.toScheme Z).isDomain
    rw [hw]
    simp only [map_mul, map_prod, map_pow]
    exact mul_ne_zero ((u.isUnit.map _).ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j Z))
  have hgen : ∀ Z : irreducibleComponents Y'.toScheme,
      (Y'.ι ≫ q1 ≫ r) (componentGenericPoint Y'.toScheme Z) ∉ G0.supp := by
    intro Z hmem
    have hsupp' : componentGenericPoint Y'.toScheme Z ∈ (I.comap (Y'.ι ≫ q1 ≫ r)).support := by
      rw [Scheme.IdealSheafData.support_comap]
      show (Y'.ι ≫ q1 ≫ r) (componentGenericPoint Y'.toScheme Z) ∈ (I.support : Set Y)
      rw [hsupp]; exact hmem
    have htop : IdealSheafData.stalk (I.comap (Y'.ι ≫ q1 ≫ r))
        (componentGenericPoint Y'.toScheme Z) = ⊤ := by
      rw [hstalk, Ideal.span_singleton_eq_top]
      obtain ⟨b0, hb0⟩ := (RationalFunctions.isField_stalk Y'.toScheme Z).mul_inv_cancel (hne Z)
      exact IsUnit.of_mul_eq_one b0 hb0
    exact (IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mp htop hsupp'
  refine ⟨Y'.toScheme, hnoeth, hnorm, inferInstance, Y'.ι ≫ q1, inferInstance,
    Y'.ι ≫ q1 ≫ r, by rw [Category.assoc], ⟨v, hvY'⟩, hv, ULift.{u} (Fin (m + d)),
    inferInstance, e, het, L.card, fun j => ⟨Fin.castAdd d (lj j)⟩, ?_, a, ?_, ?_,
    fun j => ν (lj j), ?_, ?_, hgen, ∑ j, ((ν (lj j) : ℕ) : ℤ) • principalDivisor (φ j), ?_,
    φ, hφ, ?_⟩
  · intro j j' h
    exact hljinj (Fin.castAdd_injective _ _ (congrArg ULift.down h))
  · intro j
    exact (hecoord (lj j)).symm
  · intro j
    refine BaseSNCAux.mem_zeroLocus_appTop fstr _ ⟨v, hvY'⟩ ?_
    have := mem_zeroLocus_of_mem_zeroLocus_orbitIdeal_hull_basis (k := k) (𝕜 := ℝ) b
      (L : Set (Fin m)) (ζ.base v) hvan (hlj j)
      ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) (b.dualBasis (lj j)),
        of'_dualBasis_mem b L (lj j)⟩ (by simp [Module.Basis.coe_dualBasis])
    exact this
  · intro j
    exact hν0 _ (hlj j)
  · intro j j' h
    exact hljinj (hνinj (hlj j) (hlj j') h)
  · refine isPullback_of_comap_localEquation G0 I hsupp hsm (Y'.ι ≫ q1 ≫ r) hgen _ ?_
    intro Q
    rw [hstalk]
    exact coeff_sum_principalDivisor_eq_length a φ hφ (fun j => ν (lj j)) u (fstr.appTop aτ) hw Q
  · exact BaseSNCAux.isLocalEquation_sum_smul_principalDivisor φ (fun j => ν (lj j))

private theorem iso_pullback_aux {X Y W P' : Scheme.{u}} (r : X ⟶ Y) (g0 : W ⟶ Y)
    (e : pullback r g0 ≅ P') (snd' : P' ⟶ W) (he : e.hom ≫ snd' = pullback.snd r g0)
    (t' : ↑(pullback r g0)) (x : X) (ht : (pullback.fst r g0).base t' = x) :
    (e.inv ≫ pullback.fst r g0) ≫ r = snd' ≫ g0 ∧
      (e.inv ≫ pullback.fst r g0).base (e.hom.base t') = x ∧
      (IsClosed ({t'} : Set ↑(pullback r g0)) → IsClosed ({e.hom.base t'} : Set ↑P')) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (e.inv ≫ pullback.fst r g0) ≫ r = e.inv ≫ pullback.snd r g0 ≫ g0 := by
      rw [Category.assoc, pullback.condition]
    have hsndinv : e.inv ≫ pullback.snd r g0 = snd' := by
      rw [Iso.inv_comp_eq]; exact he.symm
    rw [h1, ← Category.assoc, hsndinv]
  · have h1 : e.inv.base (e.hom.base t') = t' := by
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl
    show (pullback.fst r g0).base (e.inv.base (e.hom.base t')) = x
    rw [h1]; exact ht
  · intro ht'c
    have := (e.hom).isClosedEmbedding.isClosedMap {t'} ht'c
    rwa [Set.image_singleton] at this

private theorem comap_comp_aux {X Y W Xσ Xτ : Scheme.{u}} [IsAffine Xσ] (I : Y.IdealSheafData)
    (q : W ⟶ Y) (gc : W ⟶ Xσ) (aσ : Γ(Xσ, ⊤))
    (hbd : I.comap q = Scheme.IdealSheafData.ofIdealTop (Ideal.span {gc.appTop aσ}))
    (h : Xτ ⟶ Xσ) (Q' : pullback h gc ⟶ X) (r : X ⟶ Y)
    (hQ' : Q' ≫ r = pullback.snd h gc ≫ q) :
    I.comap (Q' ≫ r) =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {h.appTop aσ})).comap (pullback.fst h gc) := by
  calc I.comap (Q' ≫ r) = I.comap (pullback.snd h gc ≫ q) := by rw [hQ']
    _ = (I.comap q).comap (pullback.snd h gc) := by rw [Scheme.IdealSheafData.comap_comp]
    _ = ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {aσ})).comap gc).comap
          (pullback.snd h gc) := by rw [hbd, ← comap_ofIdealTop_span gc aσ]
    _ = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {aσ})).comap (pullback.snd h gc ≫ gc) := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = (Scheme.IdealSheafData.ofIdealTop (Ideal.span {aσ})).comap (pullback.fst h gc ≫ h) := by
        rw [pullback.condition]
    _ = ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {aσ})).comap h).comap (pullback.fst h gc) := by
        rw [Scheme.IdealSheafData.comap_comp]
    _ = _ := by rw [comap_ofIdealTop_span h aσ]

private theorem appTop_inv_hom_aux {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : R) :
    (Scheme.ΓSpecIso S).hom ((Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv x)) = φ x := by
  have := Scheme.ΓSpecIso_inv_naturality φ
  have h2 := congrArg (fun F => F.hom x) this
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  erw [← h2]
  simp

set_option maxHeartbeats 1600000 in
/-- **The normalized blow-up of the normal crossing ideal has étale monomial charts at its closed
points.** -/
private theorem monChartAt_normalizedBlowUp {k : Type u} [Field k] [IsAlgClosed k]
    {Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    {d : ℕ} [AlgebraicGeometry.IsVariety k (f ≫ sB)] [SmoothOfRelativeDimension d (f ≫ sB)]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hD : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      PointedCone.IsSmooth C.σ)
    (hI : ∀ U : (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d)).Opens,
      IsCompact (U : Set (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d))) →
      (irreducibleComponents U).Finite)
    (G0 : Divisor Y) (hsupp : (D.suppIdeal.support : Set Y) = (G0.supp : Set Y))
    (hsm : ∀ y : Y, ∃ U : Y.affineOpens, y ∈ (U : Y.Opens) ∧
      ∃ (g : Γ(Y, U)) (φ : (RationalFunctions Y)ˣ),
        (∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ (U : Y.Opens)),
          (φ : RationalFunctions Y) Z = Y.presheaf.germ U _ hZ g) ∧
        Divisor.IsLocalEquation G0 U φ ∧ D.suppIdeal.ideal U = Ideal.span {g})
    (x : Stacks.AlgebraicGeometry.Normalization.normalizationScheme
      (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d)) hI)
    (hx : IsClosed ({x} : Set _)) :
    MonChartAt k G0 (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI)
      x := by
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
  obtain ⟨hXvar, hXnormal⟩ := isVariety_normalizedBlowUp_and_isNormal (f ≫ sB) _ hJ0 hI
  haveI := hXnormal
  set r := normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI with hr
  haveI : LocallyOfFiniteType (r ≫ f ≫ sB) := hXvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian
      (Stacks.AlgebraicGeometry.Normalization.normalizationScheme
        (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d)) hI) :=
    LocallyOfFiniteType.isLocallyNoetherian (r ≫ f ≫ sB)
  haveI : LocallyOfFiniteType r := locallyOfFiniteType_of_comp r (f ≫ sB)
  have hy : r.base x ∈ closedPoints Y :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (r ≫ f ≫ sB) (f ≫ sB) r rfl x hx
  obtain ⟨C, hC⟩ := hD _ hy
  letI := C.addCommGroup
  haveI := C.free
  haveI := C.finite
  have hsmσ := smooth_structure_affineToricVariety (k := k) hC
  obtain ⟨m, b, r0, hr0, hσ⟩ := hC
  have hσF : C.σ = _root_.PointedCone.hull ℝ ((fun k => (1 : ℝ) ⊗ₜ[ℤ] b k) ''
      ((Finset.univ.filter (fun i : Fin m => (i : ℕ) < r0) : Finset (Fin m)) : Set (Fin m))) := by
    rw [hσ]
    congr 2
    ext i
    simp
  haveI hlfp := hsmσ
  haveI : IsLocallyNoetherian (Spec (CommRingCat.of (supportedSubalgebra k
      (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N)
        (C.σ : Set (ℝ ⊗[ℤ] C.N)))))) :=
    LocallyOfFiniteType.isLocallyNoetherian (Spec.map (CommRingCat.ofHom (algebraMap k
      (supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N)))))))
  have hA := finite_irreducibleComponents_blowUp_aux
    (monomialIdealSheaf_k k C.σ (barycentricSet b.dualBasis
      ({i : Fin m | (i : ℕ) < r0} : Finset (Fin m))))
  obtain ⟨e, he⟩ := ToroidalChart.exists_iso_pullback_normalizedBlowUp_normalCrossingIdeal hY hd
    hI C b r0 hσ hA
  obtain ⟨t', ht'c, ht'fst, -⟩ := exists_closed_point_over_k r x C hx hy
  obtain ⟨b', L, ν, hν0, hνinj, hdual, hle, j', s', hj'open, hj'π, hj's, hs'van⟩ :=
    toric_part_bary hr0 b C.isRationalPolyhedral C.salient hσF _ (Set.Finite.coe_toFinset _) hA
      ((e.hom ≫ pullback.fst _ _).base t')
  haveI := hj'open
  haveI : Etale C.q := C.isSNCChart.etale
  haveI := C.etale_p
  haveI := C.etale_c
  haveI : Smooth (AffineSpace.homOfVector (C.q ≫ sB) fun j : ULift.{u} (Fin C.n) ↦ C.z j.down) :=
    C.isSNCChart.smooth
  haveI hg : Smooth (C.c ≫ pullback.fst _ _) := inferInstance
  haveI : Etale (C.p ≫ pullback.fst f C.q) := inferInstance
  haveI : Etale (pullback.fst r (C.p ≫ pullback.fst f C.q)) := inferInstance
  obtain ⟨hQ, hQw, hwcl⟩ := iso_pullback_aux r (C.p ≫ pullback.fst f C.q) e _ he t' x ht'fst
  obtain ⟨Q', hQ'et, hQ'r, v₀, hv₀cl, hv₀Q, hv₀fst⟩ := restrict_chart_aux j' _
    (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)) hj'π
    (C.c ≫ pullback.fst _ _) (e.inv ≫ pullback.fst r (C.p ≫ pullback.fst f C.q)) r
    (C.p ≫ pullback.fst f C.q) hQ (e.hom.base t') (hwcl ht'c) s' hj's
  let s : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (i : ℕ) < r0)
  have hmem : AddMonoidAlgebra.of' k (Module.Dual ℤ C.N) (∑ i ∈ s, b.dualBasis i) ∈
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N))) := by
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    intro m' hm'
    obtain ⟨rfl, -⟩ : m' = ∑ i ∈ s, b.dualBasis i ∧ ¬(0 : k) = 1 := by
      simpa [AddMonoidAlgebra.of'_apply, Finsupp.single_apply, eq_comm] using hm'
    rw [hσF]
    exact sum_dualBasis_mem_toricMonoid b s
  let χ : supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ C.N →ₗ[ℤ] Module.Dual ℤ C.N) (C.σ : Set (ℝ ⊗[ℤ] C.N))) :=
    ⟨_, hmem⟩
  have hbd := C.comap_suppIdeal_eq_ofIdealTop_span b s hσF χ rfl
  have hcomap := comap_comp_aux D.suppIdeal (C.p ≫ pullback.fst f C.q) (C.c ≫ pullback.fst _ _)
    ((Scheme.ΓSpecIso _).inv χ) hbd
    (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)) Q' r hQ'r
  refine monChartAt_of_smooth_toric k b' L ν hν0 hνinj r G0 D.suppIdeal hsupp hsm x
    (pullback.fst (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom))
      (C.c ≫ pullback.fst _ _)) Q'
    ((Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)).appTop
      ((Scheme.ΓSpecIso _).inv χ)) ?_ hcomap v₀ (hv₀Q.trans hQw) ?_
  · rw [appTop_inv_hom_aux]
    change (χ : AddMonoidAlgebra k (Module.Dual ℤ C.N)) = _
    exact congrArg (AddMonoidAlgebra.of' k (Module.Dual ℤ C.N)) hdual
  · rw [hv₀fst]
    exact hs'van

open Classical in
/-- If `r : X ⟶ Y` is chartwise toric and `G` is a divisor on `X` whose prime components are the
prime divisors lying over `Supp D`, then the divisorial part `r⁻¹(Supp D)_red` is the reduced
divisor on `Supp G`. -/
private theorem preimageDivisor_eq_reducedDivisor_of_chartwise {k : Type u} [Field k]
    {X Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    [IsLocallyNoetherian X] [NoetherianSpace X] [AlgebraicGeometry.IsNoetherian X]
    (r : X ⟶ Y) (hcw : IsChartwiseToric sB DB f D r) (G : Divisor X)
    (hG : ∀ Q : Mori.PrimeDivisor X, G Q ≠ 0 ↔ r Q.genericPoint ∈ (D.supp : Set Y)) :
    preimageDivisor r D.supp = MMP.Intersection.reducedDivisor G := by
  ext Q
  rw [BaseSNCAux.coeff_preimageDivisor]
  have h2 : DivisorWithCoeffs.coeff (MMP.Intersection.reducedDivisor G) Q =
      if Q ∈ G.support then 1 else 0 :=
    MMP.Intersection.coeff_reducedDivisorOf _ _
  rw [h2]
  have hmax : Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ r.base ⁻¹' (D.supp : Set Y))
      Q.support ↔ r Q.genericPoint ∈ (D.supp : Set Y) := by
    have hgenQ : Q.genericPoint ∈ Q.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
    constructor
    · intro h
      exact h.1.2 hgenQ
    · intro h
      have hcl : IsClosed (r.base ⁻¹' (D.supp : Set Y)) := D.supp.isClosed.preimage r.continuous
      have hirr : IsIrreducible Q.support := by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isIrreducible_singleton.closure
      have hsub : Q.support ⊆ r.base ⁻¹' (D.supp : Set Y) := by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact closure_minimal (Set.singleton_subset_iff.2 h) hcl
      obtain ⟨C, hC, hQC⟩ := BaseSNCAux.exists_maximal_isIrreducible_superset hirr hsub
      obtain ⟨E, hE⟩ := hcw.exists_primeDivisor_support_eq hC
      have hQE : Q.genericPoint ∈ E.support := by rw [hE]; exact hQC hgenQ
      obtain rfl := MMP.Threefold.Resolution.eq_of_genericPoint_mem_support hQE
      rw [hE]
      exact hC
  have hmem : Q ∈ G.support ↔ G Q ≠ 0 := Finsupp.mem_support_iff
  by_cases h : r Q.genericPoint ∈ (D.supp : Set Y)
  · rw [if_pos (hmax.2 h), if_pos (hmem.2 ((hG Q).2 h))]
  · rw [if_neg (fun h' => h (hmax.1 h')), if_neg (fun h' => h ((hG Q).1 (hmem.1 h')))]

open Classical in
set_option maxHeartbeats 1600000 in
/-- **The snc criterion from étale monomial charts.** Let `r : X ⟶ Y` be a dominant morphism of
smooth varieties which is chartwise toric over `(f, D, D_B)`. If every closed point of `X` carries
étale monomial charts for the reduced divisor on `Supp D`, then `r⁻¹(Supp D)_red` is an snc
divisor. -/
private theorem isSNC_of_monCharts {k : Type u} [Field k] [IsAlgClosed k]
    {X Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    [IsLocallyNoetherian Y] [IsNormal Y] (r : X ⟶ Y) [IsDominant r]
    (hXvar : AlgebraicGeometry.IsVariety k (r ≫ f ≫ sB)) (hsmX : Smooth (r ≫ f ≫ sB))
    (hcartY : ∀ G : Divisor Y, G.IsCartier) (hcw : IsChartwiseToric sB DB f D r)
    (hchart : ∀ x : X, IsClosed ({x} : Set X) →
      MonChartAt k (MMP.Intersection.reducedDivisor D) r x) :
    MMP.Flips.IsSNCDivisor (r ≫ f ≫ sB) (preimageDivisor r D.supp) := by
  haveI := hXvar
  haveI := hsmX
  haveI : LocallyOfFiniteType (r ≫ f ≫ sB) := hXvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (r ≫ f ≫ sB)
  haveI : IsNormal X := isNormal_of_smooth_over_field (r ≫ f ≫ sB)
  haveI : IsIntegral X := hXvar.toIsIntegral
  haveI : QuasiCompact (r ≫ f ≫ sB) := hXvar.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (r ≫ f ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : NoetherianSpace X := inferInstance
  haveI : IsSmoothVariety k (r ≫ f ≫ sB) := (isSmoothVariety_iff k _).2 ⟨hXvar, hsmX⟩
  have hcartX := (Divisor.cartier_weil_dictionary_of_isSmoothVariety k (r ≫ f ≫ sB)).1
  set G0 : Divisor Y := MMP.Intersection.reducedDivisor D with hG0def
  have hG0c : G0.IsCartier := hcartY G0
  have hgen : ∀ Z : irreducibleComponents X, r (componentGenericPoint X Z) ∉ G0.supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant r G0 Z
  obtain ⟨G, hG⟩ := hG0c.exists_isPullback (f := r) hgen
  have hG0coeff : ∀ E : Mori.PrimeDivisor Y, G0.coeff E = if E ∈ D.support then 1 else 0 :=
    fun E => MMP.Intersection.coeff_reducedDivisorOf _ _
  have hG0nn : 0 ≤ G0 := by
    intro E
    change 0 ≤ G0.coeff E
    rw [hG0coeff]
    split_ifs <;> simp
  have hGnn : 0 ≤ G := BaseSNCAux.nonneg_of_isPullback hG0c hG0nn hG
  have hG0supp : (G0.supp : Set Y) = D.supp := by
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff,
      DivisorWithCoeffs.mem_supp_iff]
    constructor
    · rintro ⟨E, hE, hx⟩
      refine ⟨E, ?_, hx⟩
      rw [hG0coeff] at hE
      split_ifs at hE with h
      · exact Finsupp.mem_support_iff.mp h
      · exact absurd rfl hE
    · rintro ⟨E, hE, hx⟩
      refine ⟨E, ?_, hx⟩
      rw [hG0coeff, if_pos (Finsupp.mem_support_iff.mpr hE)]
      exact one_ne_zero
  have hGsupp : (G.supp : Set X) = r.base ⁻¹' (D.supp : Set Y) := by
    rw [MMP.Flips.supp_eq_preimage_supp_of_isPullback hG0c
      (DivisorWithCoeffs.isEffective_iff_nonneg.mpr hG0nn) hG, hG0supp]
  have hGQ : ∀ Q : Mori.PrimeDivisor X, G Q ≠ 0 ↔ r Q.genericPoint ∈ (D.supp : Set Y) := by
    intro Q
    have hgenQ : Q.genericPoint ∈ Q.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
    have hsupp' : Q.genericPoint ∈ (G.supp : Set X) ↔ r Q.genericPoint ∈ (D.supp : Set Y) := by
      rw [hGsupp]; rfl
    rw [← hsupp']
    constructor
    · intro h
      exact DivisorWithCoeffs.support_subset_supp (D := G) (E := Q) h hgenQ
    · intro h
      obtain ⟨P, hP, hPQ⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
      obtain rfl := MMP.Threefold.Resolution.eq_of_genericPoint_mem_support hPQ
      exact hP
  rw [preimageDivisor_eq_reducedDivisor_of_chartwise r hcw G hGQ]
  have key := MMP.Mori.isSNCDivisor_reducedDivisor_of_etale_local_monomial (r ≫ f ≫ sB)
    (fun _ : Fin 1 => G) (fun _ => hcartX G) (fun _ => hGnn) ?_
  · simpa using key
  intro x hx _
  obtain ⟨Y', _, _, _, g, _, f', hgf, y', hy', n, _, ee, _, ρ, ι, hι, w, hwe, hw, c, hc0, hc,
    hf, G'', hG'', ψ, hψ, hloc⟩ := hchart x hx
  subst hgf
  have hG_ : ∀ α : Fin 1, ∀ Z : irreducibleComponents Y',
      g (componentGenericPoint Y' Z) ∉ ((fun _ : Fin 1 => G) α).supp := by
    intro _ Z hmem
    have h1 : g (componentGenericPoint Y' Z) ∈ ((G.supp : TopologicalSpace.Closeds X) : Set X) :=
      hmem
    rw [hGsupp] at h1
    apply hf Z
    show r (g (componentGenericPoint Y' Z)) ∈ ((G0.supp : TopologicalSpace.Closeds Y) : Set Y)
    rw [hG0supp]
    exact h1
  obtain ⟨G', hG'p⟩ := (hcartX G).exists_isPullback (hG_ 0)
  have hG'eq : G' = G'' := by
    have h1 := Divisor.IsPullback.comp hG0c hG hG'p hf
    exact Divisor.IsPullback.eq hG0c h1 hG''
  refine ⟨Y', inferInstance, inferInstance, g, inferInstance, y', hy', n, inferInstance, ee,
    inferInstance, ρ, ι, hι, w, hwe, hw, fun _ l => c l, ?_, ?_, hG_, fun _ => G',
    fun α => ?_, ψ, hψ, ?_⟩
  · intro l h
    apply hc0 l
    exact congrFun h 0
  · intro l l' h
    apply hc
    exact congrFun h 0
  · have : α = 0 := Subsingleton.elim _ _
    subst this
    exact hG'p
  · intro α
    rw [hG'eq]
    exact hloc

/-- The reduced divisor on the support of `D` has the support of `D`. -/
private theorem supp_reducedDivisor_eq {Y : Scheme.{u}} (D : Divisor Y) :
    ((MMP.Intersection.reducedDivisor D).supp : Set Y) = D.supp := by
  classical
  have hG0coeff : ∀ E : Mori.PrimeDivisor Y,
      (MMP.Intersection.reducedDivisor D).coeff E = if E ∈ D.support then 1 else 0 :=
    fun E => MMP.Intersection.coeff_reducedDivisorOf _ _
  ext x
  rw [SetLike.mem_coe, SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff,
    DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨E, hE, hx⟩
    refine ⟨E, ?_, hx⟩
    rw [hG0coeff] at hE
    split_ifs at hE with h
    · exact Finsupp.mem_support_iff.mp h
    · exact absurd rfl hE
  · rintro ⟨E, hE, hx⟩
    refine ⟨E, ?_, hx⟩
    rw [hG0coeff, if_pos (Finsupp.mem_support_iff.mpr hE)]
    exact one_ne_zero

/-- The ideal sheaf of `Supp D` is locally generated by local equations of the reduced divisor on
`Supp D`. -/
private theorem exists_localEquation_data {k : Type u} [Field k] {Y B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : Y ⟶ B} {D : Divisor Y}
    [LocallyOfFiniteType (f ≫ sB)] [IsLocallyNoetherian Y] [IsNormal Y]
    (hD : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      PointedCone.IsSmooth C.σ) :
    ∀ y : Y, ∃ U : Y.affineOpens, y ∈ (U : Y.Opens) ∧
      ∃ (g : Γ(Y, U)) (φ : (RationalFunctions Y)ˣ),
        (∀ (Z : irreducibleComponents Y) (hZ : componentGenericPoint Y Z ∈ (U : Y.Opens)),
          (φ : RationalFunctions Y) Z = Y.presheaf.germ U _ hZ g) ∧
        Divisor.IsLocalEquation (MMP.Intersection.reducedDivisor D) U φ ∧
          D.suppIdeal.ideal U = Ideal.span {g} := by
  classical
  intro x
  obtain ⟨y, hyx, hy⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 (f ≫ sB)
    (closure {x}) isClosed_closure ⟨x, subset_closure rfl⟩
  obtain ⟨C, hC⟩ := hD y hy
  obtain ⟨rr, -, hrr⟩ := exists_regular_stalk_of_toroidalChart C hC
    (specializes_iff_mem_closure.2 hyx)
  obtain ⟨U, hU, hxU, g, -, hgU, hgW⟩ :=
    MMP.IdealSheafData.exists_isAffineOpen_germ_eq_and_ideal_eq_span_singleton D.suppIdeal hrr
  have hG0red : ∀ E : Mori.PrimeDivisor Y,
      (MMP.Intersection.reducedDivisor D).coeff E = 0 ∨
        (MMP.Intersection.reducedDivisor D).coeff E = 1 := by
    intro E
    have hh : (MMP.Intersection.reducedDivisor D).coeff E = if E ∈ D.support then 1 else 0 :=
      MMP.Intersection.coeff_reducedDivisorOf _ _
    rw [hh]
    split_ifs <;> simp
  have hsuppIdeal : (MMP.Intersection.reducedDivisor D).suppIdeal = D.suppIdeal := by
    have : (MMP.Intersection.reducedDivisor D).supp = D.supp :=
      TopologicalSpace.Closeds.ext (supp_reducedDivisor_eq D)
    simp only [DivisorWithCoeffs.suppIdeal, this]
  obtain ⟨⟨ψ, hψ⟩, hψloc⟩ := Divisor.isLocalEquation_of_suppIdeal_eq_span
    (MMP.Intersection.reducedDivisor D) hG0red U g (by rw [hsuppIdeal]; exact hgW)
  exact ⟨⟨U, hU⟩, hxU, g, ψ, hψ, hψloc ψ hψ, hgU⟩

end Aux

/-- **The boundary becomes snc.** Let `Y` be a smooth variety of dimension `d` over an
algebraically closed field `k` (through `f ≫ s_B`), and `D` a divisor on `Y` such that every
closed point of `Y` has a toroidal chart of `f : Y ⟶ B` with respect to `(D, D_B)` whose cone is
smooth. Let `r : X ⟶ Y` be the normalized blow-up of the normal crossing ideal `𝒥_D`. Then the
reduced divisor `r⁻¹(Supp D)_red` is an snc divisor on the `k`-scheme `X` (through
`r ≫ f ≫ s_B`), and its support is the whole preimage `r⁻¹(Supp D)`. -/
@[mmp "lem_tsr_res2_snc_conclusion"]
public theorem isSNCDivisor_preimageDivisor_normalizedBlowUp_normalCrossingIdeal {k : Type u}
    [Field k] [IsAlgClosed k] {Y B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B}
    {f : Y ⟶ B} {D : Divisor Y} {d : ℕ} [AlgebraicGeometry.IsVariety k (f ≫ sB)]
    [SmoothOfRelativeDimension d (f ≫ sB)]
    (hD : ∀ y ∈ closedPoints Y, ∃ C : ToroidalChart sB DB f D y,
      letI := C.addCommGroup
      PointedCone.IsSmooth C.σ)
    (hI : ∀ U : (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d)).Opens,
      IsCompact (U : Set (blowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d))) →
      (irreducibleComponents U).Finite) :
    MMP.Flips.IsSNCDivisor
        (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI ≫ f ≫ sB)
        (preimageDivisor (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI)
          D.supp) ∧
      ((preimageDivisor (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI)
          D.supp).supp : Set _) =
        (normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI).base ⁻¹'
          (D.supp : Set Y) := by
  classical
  haveI hY : AlgebraicGeometry.IsVariety k (f ≫ sB) := inferInstance
  haveI : Smooth (f ≫ sB) := SmoothOfRelativeDimension.smooth d (f ≫ sB)
  haveI : LocallyOfFiniteType (f ≫ sB) := hY.toLocallyOfFiniteType
  haveI : IsIntegral Y := IsVariety.toIsIntegral (k := k) (f ≫ sB)
  have hJ0 : DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d ≠ ⊥ :=
    normalCrossingIdeal_ne_bot_k
  obtain ⟨hXvar, hXnormal⟩ := isVariety_normalizedBlowUp_and_isNormal (f ≫ sB) _ hJ0 hI
  set r := normalizedBlowUp (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d) hI with hr
  have hcw : IsChartwiseToric sB DB f D r := isChartwiseToric_normalizedBlowUp_k hD hI
  refine ⟨?_, supp_preimageDivisor_of_isChartwiseToric r hXvar hcw⟩
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sB)
  haveI : IsNormal Y := isNormal_of_smooth_over_field (f ≫ sB)
  obtain ⟨-, hsmX⟩ := isVariety_normalizedBlowUp_normalCrossingIdeal_and_smooth hD hI
  haveI : IsSmoothVariety k (f ≫ sB) := (isSmoothVariety_iff k _).2 ⟨hY, inferInstance⟩
  have hcartY := (Divisor.cartier_weil_dictionary_of_isSmoothVariety k (f ≫ sB)).1
  haveI hiso : IsIso (r ∣_ (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d).support.compl) :=
    isIso_normalizedBlowUp_restrict_compl_support _ hI
  have hUne := (Scheme.IdealSheafData.compl_support_nonempty_and_comap_eq_top _ hJ0).1
  haveI : IsDominant r :=
    ⟨BaseSNCAux.denseRange_of_isIso_restrict _
      (DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d).support.compl
      (((DivisorWithCoeffs.normalCrossingIdeal (f ≫ sB) D d).support.isClosed.isOpen_compl).dense
        hUne)⟩
  have hsupp : (D.suppIdeal.support : Set Y) =
      ((MMP.Intersection.reducedDivisor D).supp : Set Y) :=
    (DivisorWithCoeffs.coe_support_suppIdeal D).trans (supp_reducedDivisor_eq D).symm
  exact isSNC_of_monCharts r hXvar hsmX hcartY hcw fun x hx =>
    monChartAt_normalizedBlowUp hD hI (MMP.Intersection.reducedDivisor D) hsupp
      (exists_localEquation_data hD) x hx

end MMP
