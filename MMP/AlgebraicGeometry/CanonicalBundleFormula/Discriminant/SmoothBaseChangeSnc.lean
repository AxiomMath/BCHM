module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.SmoothBaseChangeResolution
public import MMP.AlgebraicGeometry.Resolution.SNCPullback
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Morphisms.Smooth.ClosedFibreParameters
public import MMP.AlgebraicGeometry.Singularities.Snc.LocalEquations
public import MMP.AlgebraicGeometry.Divisor.PullbackExistence
public import MMP.AlgebraicGeometry.Singularities.DivisorOverPrimePullback
public import MMP.AlgebraicGeometry.Morphisms.DominantMorphismRestrict
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.ComputingResolutionExists
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.SmoothBaseChangeResolution
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.LogResolution
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.QDivisor
import all MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier

/-!
# The snc computation on the smooth base change of a resolution

Let `f : X ⟶ Y` be a dominant morphism of integral schemes over a field `k` of characteristic
zero, `μ : X̃ ⟶ X` a birational morphism from a smooth variety with `p = μ ≫ f` a contraction,
`G` an snc divisor on `X̃` containing the support of an `ℝ`-divisor `B̃`, and `T° ⊆ Y_sm` an open
over which `p` is smooth and `G` is relatively snc, every component `E` of `G` meeting `p⁻¹(T°)`
dominating `Y` and having `coeff_E(B̃) < 1`. Let `α : Y' ⟶ Y` be a proper, dominant, generically
finite morphism from a normal variety, `U' ⊆ α⁻¹(T°) ∩ Y'_sm` a nonempty open subset,
`W'' = X̃ ×_Y U'` with projections `pr` and `g''`, and `B''` the `ℝ`-divisor on `W''` with
`K_{W''} + B'' = pr^*(K_{X̃} + B̃)`, where `K_{X̃} = div(μ^*Ω)` and `K_{W''} = div(pr^*μ^*Ω)`.

If `P` is a smooth prime divisor of `U'` and the ramification divisor
`R' = div_{U'}(α^*ω) - α^* div_Y(ω)|_{U'}` equals `r P` for an integer `r ≥ 0`, then `1 + r`
belongs to the threshold set `S_P(g'', B'')` whose supremum is the threshold `lcThresholdOver`:
with the open `U'` itself and `P_{U'} = P`, the pair `(W'', B'' + (1 + r) g''^*P)` is sub-lc
over `U'`. Indeed `B'' + (1 + r) g''^*P = pr^*B̃ + g''^*P` has snc support on the smooth variety
`W''`, with coefficients `< 1` along the horizontal components `pr^*E` and `1` along the reduced
divisor `g''^*P`.

## Main results

* `IsContraction.one_add_mem_lcThresholdSet_pullback`: `1 + r ∈ S_P(g'', B'')`.

## Implementation notes

* `W''` is `pullback (μ ≫ f) (U'.ι ≫ α)`, with `pr = pullback.fst`, `g'' = pullback.snd` and
  `k`-structure `pr ≫ μ ≫ s_X`, as in
  `IsContraction.exists_isSmoothScheme_pullback_isRCartierPullback`. The instances on `W''`
  (integrality, local Noetherianity, normality, quasi-compactness, finite type over `k`) and the
  dominance of `pr` are instance arguments, all supplied by that theorem.
* The prime divisor `P' ∩ U'` of `U'` is a prime divisor `P` of the open subscheme `U'`; its
  smoothness is that of the closed subscheme `P ⊆ U'` over `k`. On the smooth `U'` every Weil
  divisor is Cartier, so the local equation `u'` of `P' ∩ U'` in [Ambro2004] is not an argument:
  the hypothesis `R' = r div_{U'}(u')` is `R' = r P`, and `R'` enters through the pull-back
  relation `α^* div_Y(ω)|_{U'} = div_{U'}(α^*ω) - r P` for one non-zero rational top form `ω`
  on `Y`.
* The threshold set is written out with the data of `lcThresholdOver`, as in
  `mem_lcThresholdSet_iff_le`. The boundary `B''` is given by the `ℝ`-Cartier pull-back relation
  `div(pr^*μ^*Ω) + B'' = pr^*(div(μ^*Ω) + B̃)` (`IsRCartierPullback`).
* The data `(μ, G, T°, B̃)` are required to have the properties returned by
  `IsKltTrivialFibration.exists_resolution_relativeSNC`, with `B̃` an `ℝ`-divisor.
  [Ambro2004] works over `ℂ`; here `k` is any field of characteristic zero.
* The proof computes the prime divisors of `W''` over the components of `G` and over `P`: at a
  closed point `x''` of `W''` the fibre of `g''` over `y' = g''(x'')` is étale over the fibre of
  `p` over `p(pr x'')` (a base change by the finite separable extension `κ(y')/κ(p(pr x''))`),
  so a regular system of parameters of the latter containing the local equations of the
  components of `G` gives one of the former; together with a regular system of parameters of
  `𝒪_{U',y'}` containing a local equation of `P` (smooth over `k`), and the flatness of `g''`,
  one obtains a regular system of parameters of `𝒪_{W'',x''}` (a flat local homomorphism with
  regular closed fibre and regular base has regular source, [Stacks, Tag 00NR]). The divisor
  `B''` equals `pr^*B̃ - r g''^*P`, and its coefficients are read off from the base change
  formula; the conclusion is the criterion `exists_isSubLcOver_add_smul_iff_of_isSNCDivisor`
  applied to the identity of `W''`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace MMP.Flips

open MMP.Mori

section FibreEtale

open MMP.Flips.ResolutionInputs

private theorem rsp_comp_of_unramified_flat {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing A] [IsNoetherianRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B]
    [Algebra.FormallyUnramified A B] [Algebra.EssFiniteType A B]
    {n : ℕ} {w : Fin n → A} (hw : IsRegularSystemOfParameters w) :
    IsRegularSystemOfParameters (algebraMap A B ∘ w) := by
  have hmax : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B :=
    Algebra.FormallyUnramified.map_maximalIdeal
  have hfield : IsField (ClosedFibre A B) :=
    Algebra.FormallyUnramified.isField_quotient_map_maximalIdeal
  have hdim : ringKrullDim B = ringKrullDim A := by
    rw [ringKrullDim_eq_add_ringKrullDim_closedFibre A B ‹_›, ringKrullDim_eq_zero_of_isField hfield,
      add_zero]
  exact ⟨by rw [Set.range_comp, ← Ideal.map_span, hw.1, hmax], hdim.trans hw.2⟩

private theorem rsp_stalkMap_of_etale {X Y : Scheme.{u}} (φ : X ⟶ Y) [Etale φ]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (x : X) {n : ℕ}
    {w : Fin n → Y.presheaf.stalk (φ x)} (hw : IsRegularSystemOfParameters w) :
    IsRegularSystemOfParameters (fun i => (φ.stalkMap x).hom (w i)) := by
  letI := (φ.stalkMap x).hom.toAlgebra
  haveI : Module.Flat (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x) := Flat.stalkMap φ x
  haveI : Algebra.FormallyUnramified (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x) :=
    FormallyUnramified.stalkMap φ x
  haveI : Algebra.EssFiniteType (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x) :=
    LocallyOfFiniteType.stalkMap φ x
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap x).hom)
  exact rsp_comp_of_unramified_flat hw

private theorem stalkMap_apply_congr {F V : Scheme.{u}} (m₁ m₂ : F ⟶ V) (hm : m₁ = m₂) (a : F)
    (u : V.presheaf.stalk (m₁ a)) (u' : V.presheaf.stalk (m₂ a))
    (hu : (V.presheaf.stalkCongr (Inseparable.of_eq (by rw [hm]))).hom u = u') :
    (m₁.stalkMap a).hom u = (m₂.stalkMap a).hom u' := by
  subst hm
  have : u = u' := by simpa using hu
  rw [this]

private theorem stalkCongr_cancel {V : Scheme.{u}} {x x' : V} (h : x = x') (h₁ : Inseparable x' x)
    (b : V.presheaf.stalk x) :
    (V.presheaf.stalkCongr h₁).hom ((V.presheaf.stalkCongr (Inseparable.of_eq h)).hom b) = b := by
  subst h
  simp

section

variable {V Y U : Scheme.{u}} (p : V ⟶ Y) (β : U ⟶ Y)

/-- The map from the fibre of `snd` over `y'` to the fibre of `p` over `β y'`. -/
private noncomputable def fibreMap (y' : U) :
    (pullback.snd p β).fiber y' ⟶ p.fiber (β y') :=
  pullback.lift ((pullback.snd p β).fiberι y' ≫ pullback.fst p β)
    ((pullback.snd p β).fiberToSpecResidueField y' ≫ Spec.map (β.residueFieldMap y')) (by
      have h1 := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField β y'
      have h2 : (pullback.snd p β).fiberι y' ≫ (pullback.snd p β) =
          (pullback.snd p β).fiberToSpecResidueField y' ≫ U.fromSpecResidueField y' :=
        pullback.condition
      simp only [Category.assoc, h1]
      rw [pullback.condition (f := p) (g := β), ← Category.assoc, h2, Category.assoc])

private theorem fibreMap_fst (y' : U) :
    fibreMap p β y' ≫ p.fiberι (β y') =
      (pullback.snd p β).fiberι y' ≫ pullback.fst p β := pullback.lift_fst _ _ _

private theorem fibreMap_snd (y' : U) :
    fibreMap p β y' ≫ p.fiberToSpecResidueField (β y') =
      (pullback.snd p β).fiberToSpecResidueField y' ≫ Spec.map (β.residueFieldMap y') :=
  pullback.lift_snd _ _ _

private theorem fibreMap_point (y' : U) (z'' : (pullback.snd p β).fiber y') :
    p.fiberι (β y') (fibreMap p β y' z'') =
      pullback.fst p β ((pullback.snd p β).fiberι y' z'') :=
  congrArg (fun m => m z'') (fibreMap_fst p β y')

private theorem fibreMap_stalk_compat (y' : U) (z'' : (pullback.snd p β).fiber y')
    (b : V.presheaf.stalk (pullback.fst p β ((pullback.snd p β).fiberι y' z''))) :
    ((pullback.snd p β).fiberι y').stalkMap z''
        ((pullback.fst p β).stalkMap ((pullback.snd p β).fiberι y' z'') b) =
      (fibreMap p β y').stalkMap z''
        ((p.fiberι (β y')).stalkMap (fibreMap p β y' z'')
          ((V.presheaf.stalkCongr (Inseparable.of_eq (fibreMap_point p β y' z'').symm)).hom b)) := by
  have := stalkMap_apply_congr (fibreMap p β y' ≫ p.fiberι (β y'))
    ((pullback.snd p β).fiberι y' ≫ pullback.fst p β) (fibreMap_fst p β y') z''
    ((V.presheaf.stalkCongr (Inseparable.of_eq (fibreMap_point p β y' z'').symm)).hom b) b
    (stalkCongr_cancel (fibreMap_point p β y' z'').symm _ b)
  rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at this
  exact this.symm

private theorem isPullback_fibreMap (y' : U) :
    IsPullback (fibreMap p β y') ((pullback.snd p β).fiberToSpecResidueField y')
      (p.fiberToSpecResidueField (β y')) (Spec.map (β.residueFieldMap y')) := by
  have hout : IsPullback ((pullback.snd p β).fiberι y' ≫ pullback.fst p β)
      ((pullback.snd p β).fiberToSpecResidueField y') p (U.fromSpecResidueField y' ≫ β) :=
    (IsPullback.of_hasPullback (pullback.snd p β) (U.fromSpecResidueField y')).paste_horiz
      (IsPullback.of_hasPullback p β)
  have h1 := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField β y'
  rw [← h1, ← fibreMap_fst] at hout
  exact IsPullback.of_right hout (fibreMap_snd p β y')
    (IsPullback.of_hasPullback p (Y.fromSpecResidueField (β y')))

private theorem etale_residueFieldMap [JacobsonSpace U] [LocallyOfFiniteType β] {y' : U}
    (hy : IsClosed ({y'} : Set U)) [CharZero (Y.residueField (β y'))] :
    Etale (Spec.map (β.residueFieldMap y')) := by
  have hι : LocallyOfFiniteType (U.fromSpecResidueField y') :=
    isClosed_singleton_iff_locallyOfFiniteType.mp hy
  have hcomp : LocallyOfFiniteType (Spec.map (β.residueFieldMap y') ≫
      Y.fromSpecResidueField (β y')) := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]; infer_instance
  have hψ : LocallyOfFiniteType (Spec.map (β.residueFieldMap y')) :=
    LocallyOfFiniteType.of_comp (f := Spec.map (β.residueFieldMap y'))
      (g := Y.fromSpecResidueField (β y')) hcomp
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)] at hψ
  letI := (β.residueFieldMap y').hom.toAlgebra
  have hft : Algebra.FiniteType (Y.residueField (β y')) (U.residueField y') := hψ
  have : Module.Finite (Y.residueField (β y')) (U.residueField y') :=
    finite_of_finite_type_of_isJacobsonRing _ _
  have : Algebra.IsSeparable (Y.residueField (β y')) (U.residueField y') :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.Etale (Y.residueField (β y')) (U.residueField y') :=
    ⟨Algebra.FormallyEtale.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.mp hft⟩
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr this)

private theorem etale_fibreMap [JacobsonSpace U] [LocallyOfFiniteType β] {y' : U}
    (hy : IsClosed ({y'} : Set U)) [CharZero (Y.residueField (β y'))] :
    Etale (fibreMap p β y') := by
  haveI := etale_residueFieldMap β hy
  exact MorphismProperty.of_isPullback (P := @Etale) (isPullback_fibreMap p β y').flip ‹_›

end

/-- Transport of the relative regular-parameter hypothesis to an arbitrary point `x` of the
fibre. -/
private theorem hrsp_transport {V Y : Scheme.{u}} (p : V ⟶ Y) (G : Divisor V) (T₀ : Y.Opens)
    (hrsp : ∀ t ∈ T₀, ∀ z : p.fiber t, IsClosed ({p.fiberι t z} : Set V) →
      ∀ g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} →
          V.presheaf.stalk (p.fiberι t z),
        (∀ E, IdealSheafData.stalk E.1.idealSheaf (p.fiberι t z) = Ideal.span {g E}) →
        ∃ (m : ℕ) (w : Fin m → (p.fiber t).presheaf.stalk z)
          (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} → Fin m),
          IsRegularSystemOfParameters w ∧ Function.Injective j ∧
            ∀ E, (p.fiberι t).stalkMap z (g E) = w (j E))
    (t : Y) (ht : t ∈ T₀) (z : p.fiber t) (x : V) (hz : p.fiberι t z = x)
    (hcl : IsClosed ({x} : Set V))
    (g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ x ∈ E.support} → V.presheaf.stalk x)
    (hg : ∀ E, IdealSheafData.stalk E.1.idealSheaf x = Ideal.span {g E}) :
    ∃ (m : ℕ) (w : Fin m → (p.fiber t).presheaf.stalk z)
      (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ x ∈ E.support} → Fin m),
      IsRegularSystemOfParameters w ∧ Function.Injective j ∧
        ∀ E, (p.fiberι t).stalkMap z
          ((V.presheaf.stalkCongr (Inseparable.of_eq hz.symm)).hom (g E)) = w (j E) := by
  subst hz
  obtain ⟨m, w, j, hw, hj, hwg⟩ := hrsp t ht z hcl g hg
  refine ⟨m, w, j, hw, hj, fun E => ?_⟩
  simpa using hwg E

/-- **Regular parameters of the fibre of the base change.** The local equations of the components
of `G` through `x = pr(x'')`, pulled back to the fibre of `g''` over `y' = g''(x'')`, are part of
a regular system of parameters of the local ring of that fibre at `x''`. -/
private theorem exists_fibre_rsp {V Y U : Scheme.{u}} (p : V ⟶ Y) (β : U ⟶ Y)
    [JacobsonSpace U] [LocallyOfFiniteType β] (G : Divisor V) (T₀ : Y.Opens)
    (hrsp : ∀ t ∈ T₀, ∀ z : p.fiber t, IsClosed ({p.fiberι t z} : Set V) →
      ∀ g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} →
          V.presheaf.stalk (p.fiberι t z),
        (∀ E, IdealSheafData.stalk E.1.idealSheaf (p.fiberι t z) = Ideal.span {g E}) →
        ∃ (m : ℕ) (w : Fin m → (p.fiber t).presheaf.stalk z)
          (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} → Fin m),
          IsRegularSystemOfParameters w ∧ Function.Injective j ∧
            ∀ E, (p.fiberι t).stalkMap z (g E) = w (j E))
    (y' : U) [IsLocallyNoetherian (p.fiber (β y'))]
    [IsLocallyNoetherian ((pullback.snd p β).fiber y')]
    (z'' : (pullback.snd p β).fiber y') (hy : IsClosed ({y'} : Set U))
    [CharZero (Y.residueField (β y'))]
    (hcl : IsClosed ({pullback.fst p β ((pullback.snd p β).fiberι y' z'')} : Set V))
    (hT : β y' ∈ T₀)
    (g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧
      pullback.fst p β ((pullback.snd p β).fiberι y' z'') ∈ E.support} →
        V.presheaf.stalk (pullback.fst p β ((pullback.snd p β).fiberι y' z'')))
    (hg : ∀ E, IdealSheafData.stalk E.1.idealSheaf
      (pullback.fst p β ((pullback.snd p β).fiberι y' z'')) = Ideal.span {g E}) :
    ∃ (n : ℕ) (w : Fin n → ((pullback.snd p β).fiber y').presheaf.stalk z'')
      (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧
        pullback.fst p β ((pullback.snd p β).fiberι y' z'') ∈ E.support} → Fin n),
      IsRegularSystemOfParameters w ∧ Function.Injective j ∧
        ∀ E, w (j E) = ((pullback.snd p β).fiberι y').stalkMap z''
          ((pullback.fst p β).stalkMap ((pullback.snd p β).fiberι y' z'') (g E)) := by
  haveI := etale_fibreMap p β hy
  obtain ⟨m, w, j, hw, hj, hwg⟩ := hrsp_transport p G T₀ hrsp (β y') hT (fibreMap p β y' z'')
    (pullback.fst p β ((pullback.snd p β).fiberι y' z'')) (fibreMap_point p β y' z'') hcl g hg
  refine ⟨m, fun i => (fibreMap p β y').stalkMap z'' (w i), j,
    rsp_stalkMap_of_etale (fibreMap p β y') z'' hw, hj, fun E => ?_⟩
  rw [fibreMap_stalk_compat, hwg E]

end FibreEtale

section LocalData

private theorem mem_smoothLocus_of_smooth {X S : Scheme.{u}} (g : X ⟶ S) (hg : Smooth g) (x : X) :
    x ∈ smoothLocus g := by
  haveI := hg
  rw [smoothLocus_eq_smoothLocus, Scheme.Hom.smoothLocus_eq_top_iff.mpr hg]
  trivial

private theorem isLocallyNoetherian_fiber {V Y : Scheme.{u}} (p : V ⟶ Y) [LocallyOfFiniteType p]
    (t : Y) : IsLocallyNoetherian (p.fiber t) := by
  haveI : LocallyOfFiniteType (p.fiberToSpecResidueField t) :=
    (inferInstance : LocallyOfFiniteType (pullback.snd p (Y.fromSpecResidueField t)))
  exact LocallyOfFiniteType.isLocallyNoetherian (p.fiberToSpecResidueField t)

/-- **Local data at a closed point of the base change.** Let `x''` be a closed point of
`W = V ×_Y U`, `x = pr(x'')`, `y' = g(x'')` over `T₀`, with `g` smooth. The local equations at `x`
of the components of `G` through `x` pull back to members of a regular system of parameters of
`𝒪_{W,x''}`, and so does a local equation of `P` at `y'`, if `y' ∈ P`, all at distinct places. -/
private theorem exists_localData {k : Type u} [Field k] [CharZero k] {V Y U : Scheme.{u}}
    {sV : V ⟶ Spec (.of k)} (p : V ⟶ Y) (β : U ⟶ Y) [LocallyOfFiniteType p]
    [JacobsonSpace V] [JacobsonSpace U] [LocallyOfFiniteType β]
    [IsLocallyNoetherian V] [IsLocallyNoetherian U] [IsLocallyNoetherian (pullback p β)]
    (hsmg : Smooth (pullback.snd p β))
    (hUreg : ∀ y : U, IsRegularLocalRing (U.presheaf.stalk y))
    (hYchar : ∀ t : Y, CharZero (Y.residueField t))
    (G : Divisor V) (hG : IsSNCDivisor sV G) (T₀ : Y.Opens)
    (hrsp : ∀ t ∈ T₀, ∀ z : p.fiber t, IsClosed ({p.fiberι t z} : Set V) →
      ∀ g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} →
          V.presheaf.stalk (p.fiberι t z),
        (∀ E, IdealSheafData.stalk E.1.idealSheaf (p.fiberι t z) = Ideal.span {g E}) →
        ∃ (m : ℕ) (w : Fin m → (p.fiber t).presheaf.stalk z)
          (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} → Fin m),
          IsRegularSystemOfParameters w ∧ Function.Injective j ∧
            ∀ E, (p.fiberι t).stalkMap z (g E) = w (j E))
    (P : Mori.PrimeDivisor U)
    (hgood : ∀ y ∈ P.support, ∃ (m : ℕ) (a : Fin m → U.presheaf.stalk y) (j₀ : Fin m),
      IsRegularSystemOfParameters a ∧ IdealSheafData.stalk P.idealSheaf y = Ideal.span {a j₀})
    (x'' : (pullback p β : Scheme.{u})) (hx : IsClosed ({x''} : Set (pullback p β : Scheme.{u})))
    (hT : β (pullback.snd p β x'') ∈ T₀) :
    ∃ (n : ℕ) (w : Fin n → (pullback p β : Scheme.{u}).presheaf.stalk x'')
      (cF : {F : Mori.PrimeDivisor V // F ∈ G.support ∧
        pullback.fst p β x'' ∈ F.support} → Fin n)
      (gF : {F : Mori.PrimeDivisor V // F ∈ G.support ∧
        pullback.fst p β x'' ∈ F.support} → V.presheaf.stalk (pullback.fst p β x'')),
      IsRegularSystemOfParameters w ∧ Function.Injective cF ∧
      (∀ F, IdealSheafData.stalk F.1.idealSheaf (pullback.fst p β x'') = Ideal.span {gF F}) ∧
      (∀ F, w (cF F) = (pullback.fst p β).stalkMap x'' (gF F)) ∧
      (pullback.snd p β x'' ∈ P.support →
        ∃ (cP : Fin n) (a : U.presheaf.stalk (pullback.snd p β x'')),
          IdealSheafData.stalk P.idealSheaf (pullback.snd p β x'') = Ideal.span {a} ∧
            w cP = (pullback.snd p β).stalkMap x'' a ∧ ∀ F, cP ≠ cF F) := by
  classical
  have hyc : IsClosed ({pullback.snd p β x''} : Set U) :=
    mem_closedPoints_iff.1 ((pullback.snd p β).closedPoints_subset_preimage_closedPoints
      (mem_closedPoints_iff.2 hx))
  have hxc : IsClosed ({pullback.fst p β x''} : Set V) :=
    mem_closedPoints_iff.1 ((pullback.fst p β).closedPoints_subset_preimage_closedPoints
      (mem_closedPoints_iff.2 hx))
  obtain ⟨y', z'', rfl⟩ : ∃ (y' : U) (z'' : (pullback.snd p β).fiber y'),
      (pullback.snd p β).fiberι y' z'' = x'' :=
    ⟨_, (pullback.snd p β).asFiber x'', Scheme.Hom.fiberι_asFiber _ _⟩
  have hgy : pullback.snd p β ((pullback.snd p β).fiberι y' z'') = y' :=
    (Set.ext_iff.mp (Scheme.Hom.range_fiberι (pullback.snd p β) y') _).mp ⟨z'', rfl⟩
  rw [hgy] at hyc hT
  haveI : IsLocallyNoetherian (p.fiber (β y')) := isLocallyNoetherian_fiber p (β y')
  haveI : IsLocallyNoetherian ((pullback.snd p β).fiber y') :=
    isLocallyNoetherian_fiber (pullback.snd p β) y'
  haveI : CharZero (Y.residueField (β y')) := hYchar _
  obtain ⟨n₀, z₀, j₀', hz₀, hj₀', hst₀⟩ := hG.2.2 _ hxc
  let gF : {F : Mori.PrimeDivisor V // F ∈ G.support ∧
      pullback.fst p β ((pullback.snd p β).fiberι y' z'') ∈ F.support} →
        V.presheaf.stalk (pullback.fst p β ((pullback.snd p β).fiberι y' z'')) :=
    fun F => z₀ (j₀' F)
  have hg : ∀ F, IdealSheafData.stalk F.1.idealSheaf
      (pullback.fst p β ((pullback.snd p β).fiberι y' z'')) = Ideal.span {gF F} := hst₀
  obtain ⟨nf, w, jf, hw, hjf, hwg⟩ := exists_fibre_rsp p β G T₀ hrsp y' z'' hyc hxc hT gF hg
  obtain ⟨ε, hε⟩ := MMP.exists_quotient_ringEquiv_fiber_stalk (pullback.snd p β) y' z''
  have hsm : (pullback.snd p β).fiberι y' z'' ∈ smoothLocus (pullback.snd p β) := by
    exact mem_smoothLocus_of_smooth (pullback.snd p β) hsmg _
  obtain ⟨hflat, -⟩ :=
    MMP.flat_and_isRegularLocalRing_closedFibre_of_mem_smoothLocus (pullback.snd p β) hsm
  letI algB : Algebra
      (U.presheaf.stalk (pullback.snd p β ((pullback.snd p β).fiberι y' z'')))
      ((pullback p β : Scheme.{u}).presheaf.stalk ((pullback.snd p β).fiberι y' z'')) :=
    ((pullback.snd p β).stalkMap _).hom.toAlgebra
  haveI : Module.Flat (U.presheaf.stalk (pullback.snd p β ((pullback.snd p β).fiberι y' z'')))
      ((pullback p β : Scheme.{u}).presheaf.stalk ((pullback.snd p β).fiberι y' z'')) := hflat
  haveI : IsLocalHom (algebraMap
      (U.presheaf.stalk (pullback.snd p β ((pullback.snd p β).fiberι y' z'')))
      ((pullback p β : Scheme.{u}).presheaf.stalk ((pullback.snd p β).fiberι y' z''))) :=
    inferInstanceAs (IsLocalHom ((pullback.snd p β).stalkMap _).hom)
  letI hlocQ : IsLocalRing
      (((pullback p β : Scheme.{u}).presheaf.stalk ((pullback.snd p β).fiberι y' z'')) ⧸
        Ideal.map ((pullback.snd p β).stalkMap ((pullback.snd p β).fiberι y' z'')).hom
          (IsLocalRing.maximalIdeal
            (U.presheaf.stalk (pullback.snd p β ((pullback.snd p β).fiberι y' z''))))) :=
    inferInstanceAs (IsLocalRing (ClosedFibre
      (U.presheaf.stalk (pullback.snd p β ((pullback.snd p β).fiberι y' z'')))
      ((pullback p β : Scheme.{u}).presheaf.stalk ((pullback.snd p β).fiberι y' z''))))
  obtain ⟨m, a, ha, hPa⟩ : ∃ (m : ℕ) (a : Fin m → U.presheaf.stalk
      (pullback.snd p β ((pullback.snd p β).fiberι y' z''))),
      IsRegularSystemOfParameters a ∧
        (pullback.snd p β ((pullback.snd p β).fiberι y' z'') ∈ P.support →
          ∃ (jP : Fin m) (a₀ : U.presheaf.stalk
            (pullback.snd p β ((pullback.snd p β).fiberι y' z''))),
            IdealSheafData.stalk P.idealSheaf
              (pullback.snd p β ((pullback.snd p β).fiberι y' z'')) = Ideal.span {a₀} ∧
              a jP = a₀) := by
    by_cases hyP : pullback.snd p β ((pullback.snd p β).fiberι y' z'') ∈ P.support
    · obtain ⟨m, a, j₀, ha, haP⟩ := hgood _ hyP
      exact ⟨m, a, ha, fun _ => ⟨j₀, a j₀, haP, rfl⟩⟩
    · haveI := hUreg (pullback.snd p β ((pullback.snd p β).fiberι y' z''))
      obtain ⟨m, a, ha⟩ := exists_isRegularSystemOfParameters
        (U.presheaf.stalk (pullback.snd p β ((pullback.snd p β).fiberι y' z'')))
      exact ⟨m, a, ha, fun h => absurd h hyP⟩
  have hwb : IsRegularSystemOfParameters (fun i => ε.symm (w i)) :=
    MMP.Resolution.isRegularSystemOfParameters_map_ringEquiv ε.symm hw
  choose b0 hb0 using fun i => Ideal.Quotient.mk_surjective (ε.symm (w i))
  let b : Fin nf → (pullback p β : Scheme.{u}).presheaf.stalk ((pullback.snd p β).fiberι y' z'') :=
    fun i => if h : ∃ E, jf E = i then
      (pullback.fst p β).stalkMap ((pullback.snd p β).fiberι y' z'') (gF h.choose) else b0 i
  have hbj : ∀ E, b (jf E) =
      (pullback.fst p β).stalkMap ((pullback.snd p β).fiberι y' z'') (gF E) := by
    intro E
    have h : ∃ E', jf E' = jf E := ⟨E, rfl⟩
    simp only [b, dif_pos h]
    rw [hjf h.choose_spec]
  have hbb : (Ideal.Quotient.mk (Ideal.map (algebraMap
      (U.presheaf.stalk (pullback.snd p β ((pullback.snd p β).fiberι y' z'')))
      ((pullback p β : Scheme.{u}).presheaf.stalk ((pullback.snd p β).fiberι y' z'')))
      (IsLocalRing.maximalIdeal
        (U.presheaf.stalk (pullback.snd p β ((pullback.snd p β).fiberι y' z'')))))) ∘ b =
      fun i => ε.symm (w i) := by
    funext i
    by_cases h : ∃ E, jf E = i
    · obtain ⟨E, rfl⟩ := h
      rw [Function.comp_apply, hbj E]
      exact (ε.symm_apply_eq.2 ((hwg E).trans (hε _).symm)).symm
    · simp only [b, dif_neg h, Function.comp_apply]
      exact hb0 i
  have hrsop := MMP.Flips.ResolutionInputs.isRegularSystemOfParameters_append_of_flat ha hwb hbb
  refine ⟨m + nf, Fin.append (algebraMap
      (U.presheaf.stalk (pullback.snd p β ((pullback.snd p β).fiberι y' z'')))
      ((pullback p β : Scheme.{u}).presheaf.stalk ((pullback.snd p β).fiberι y' z'')) ∘ a) b,
    fun F => Fin.natAdd m (jf F), gF, hrsop, ?_, hg, ?_, ?_⟩
  · intro F1 F2 h12
    exact hjf (Fin.ext (by simpa using congrArg Fin.val h12))
  · intro F
    rw [Fin.append_right, hbj]
  · intro hyP
    obtain ⟨jP, a₀, haP, hjP⟩ := hPa hyP
    refine ⟨Fin.castAdd nf jP, a₀, haP, ?_, ?_⟩
    · rw [Fin.append_left, Function.comp_apply, hjP]
      rfl
    · intro F h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := jP.2
      omega

/-- Adding a member of a regular system of parameters strictly enlarges the ideal. -/
private theorem span_image_lt_span_image_insert {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {n : ℕ} {z : Fin n → R} (hz : IsRegularSystemOfParameters z)
    {J : Finset (Fin n)} {b : Fin n} (hb : b ∉ J) :
    Ideal.span (z '' (J : Set (Fin n))) <
      Ideal.span (z '' ((insert b J : Finset _) : Set (Fin n))) := by
  have := isRegularLocalRing_of_isRegularSystemOfParameters hz
  refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (by simp))) fun h => ?_
  obtain ⟨_, h1, -⟩ := MMP.Flips.ResolutionInputs.isRegularSystemOfParameters_quotient_image hz J
  obtain ⟨_, h2, -⟩ :=
    MMP.Flips.ResolutionInputs.isRegularSystemOfParameters_quotient_image hz (insert b J)
  rw [← h] at h2
  rw [h1, Finset.card_insert_of_notMem hb] at h2
  have hle : (insert b J).card ≤ n := by
    simpa using Finset.card_le_univ (insert b J)
  rw [Finset.card_insert_of_notMem hb] at hle
  have : n - J.card = n - (J.card + 1) := by exact_mod_cast h2
  omega

/-- Two members of a regular system of parameters generating the same ideal coincide. -/
private theorem rsp_span_inj {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} {z : Fin n → R} (hz : IsRegularSystemOfParameters z) {i j : Fin n}
    (h : Ideal.span ({z i} : Set R) = Ideal.span {z j}) : i = j := by
  by_contra hne
  have hlt := span_image_lt_span_image_insert hz (J := {j}) (b := i) (by simpa using hne)
  have h1 : z '' (({j} : Finset (Fin n)) : Set (Fin n)) = {z j} := by simp
  have h2 : z '' ((insert i ({j} : Finset (Fin n)) : Finset (Fin n)) : Set (Fin n)) =
      {z i, z j} := by simp [Set.image_insert_eq]
  rw [h1, h2] at hlt
  have : Ideal.span ({z i, z j} : Set R) = Ideal.span {z j} := by
    rw [Ideal.span_insert, h, sup_idem]
  exact hlt.ne this.symm

/-- A prime divisor through `x` with support over a prime divisor `P` of the target, at a point
where `p^♯(a)` is a prime element generating the ideal of `P`, has stalk ideal generated by
`p^♯(a)`. -/
private theorem stalk_eq_span_of_preimage {V T : Scheme.{u}} [IsLocallyNoetherian V] (p : V ⟶ T)
    (P : Mori.PrimeDivisor T) (E : Mori.PrimeDivisor V) {x : V} [IsDomain (V.presheaf.stalk x)]
    (hxE : x ∈ E.support) (hE : (E.support : Set V) ⊆ p ⁻¹' (P.support : Set T))
    {a : T.presheaf.stalk (p x)} (ha : IdealSheafData.stalk P.idealSheaf (p x) = Ideal.span {a})
    (hprime : Prime ((p.stalkMap x).hom a)) :
    IdealSheafData.stalk E.idealSheaf x = Ideal.span {(p.stalkMap x).hom a} := by
  obtain ⟨q, hqx, hqE, hq1⟩ := MMP.Intersection.exists_stalk_idealSheaf_eq_of_mem_support E hxE
  set J := P.idealSheaf.comap p with hJ
  have hxJ : V.fromSpecStalk x q ∈ J.support := by
    rw [MMP.Resolution.mem_support_comap_iff, hqx]
    have : E.genericPoint ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
    exact hE this
  have hle : IdealSheafData.stalk J x ≤ q.asIdeal := by
    have h1 := (MMP.Resolution.mem_support_iff_stalk_le_primeOfSpecializes J
      (MMP.Intersection.fromSpecStalk_specializes x q)).mp hxJ
    have h2 : MMP.Intersection.primeOfSpecializes (MMP.Intersection.fromSpecStalk_specializes x q)
        = q.asIdeal :=
      MMP.Intersection.comap_maximalIdeal_stalkSpecializes_fromSpecStalk x q
    rwa [h2] at h1
  have hπ : (p.stalkMap x).hom a ∈ q.asIdeal := by
    apply hle
    rw [hJ, IdealSheafData.stalk_comap, ha, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton_self _
  rw [hqE]
  exact Ideal.eq_span_singleton_of_height_eq_one hq1 hπ hprime

/-- **Local coordinates at a closed point of the base change.** At a closed point `x''` of
`W = V ×_Y U`, the stalk ideals of the prime divisors of a finite set `S`, each of which lies over
a component of `G` or over `P`, are generated by distinct members of one regular system of
parameters of `𝒪_{W,x''}`; a prime divisor through `x''` over a component `F` of `G` has stalk
ideal generated by the pull-back of a local equation of `F`, and no prime divisor lies over two
components of `G`, or over a component of `G` and over `P`. -/
private theorem exists_localCoordsW {k : Type u} [Field k] [CharZero k] {V Y U : Scheme.{u}}
    {sV : V ⟶ Spec (.of k)} (p : V ⟶ Y) (β : U ⟶ Y) [LocallyOfFiniteType p]
    [JacobsonSpace V] [JacobsonSpace U] [LocallyOfFiniteType β]
    [IsLocallyNoetherian V] [IsLocallyNoetherian U] [IsLocallyNoetherian (pullback p β)]
    (hsmg : Smooth (pullback.snd p β))
    (hUreg : ∀ y : U, IsRegularLocalRing (U.presheaf.stalk y))
    (hYchar : ∀ t : Y, CharZero (Y.residueField t))
    (G : Divisor V) (hG : IsSNCDivisor sV G) (T₀ : Y.Opens)
    (hrsp : ∀ t ∈ T₀, ∀ z : p.fiber t, IsClosed ({p.fiberι t z} : Set V) →
      ∀ g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} →
          V.presheaf.stalk (p.fiberι t z),
        (∀ E, IdealSheafData.stalk E.1.idealSheaf (p.fiberι t z) = Ideal.span {g E}) →
        ∃ (m : ℕ) (w : Fin m → (p.fiber t).presheaf.stalk z)
          (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} → Fin m),
          IsRegularSystemOfParameters w ∧ Function.Injective j ∧
            ∀ E, (p.fiberι t).stalkMap z (g E) = w (j E))
    (P : Mori.PrimeDivisor U)
    (hgood : ∀ y ∈ P.support, ∃ (m : ℕ) (a : Fin m → U.presheaf.stalk y) (j₀ : Fin m),
      IsRegularSystemOfParameters a ∧ IdealSheafData.stalk P.idealSheaf y = Ideal.span {a j₀})
    (x'' : (pullback p β : Scheme.{u})) (hx : IsClosed ({x''} : Set (pullback p β : Scheme.{u})))
    (hT : β (pullback.snd p β x'') ∈ T₀)
    (S : Finset (Mori.PrimeDivisor (pullback p β : Scheme.{u})))
    (hS : ∀ E ∈ S, (∃ F ∈ G.support, (E.support : Set (pullback p β : Scheme.{u})) ⊆
        pullback.fst p β ⁻¹' (F.support : Set V)) ∨
      (E.support : Set (pullback p β : Scheme.{u})) ⊆ pullback.snd p β ⁻¹' (P.support : Set U)) :
    ∃ (n : ℕ) (w : Fin n → (pullback p β : Scheme.{u}).presheaf.stalk x'')
      (σ : {E : Mori.PrimeDivisor (pullback p β : Scheme.{u}) // E ∈ S ∧ x'' ∈ E.support} →
        Fin n),
      IsRegularSystemOfParameters w ∧ Function.Injective σ ∧
      (∀ E, IdealSheafData.stalk E.1.idealSheaf x'' = Ideal.span {w (σ E)}) ∧
      (∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}), x'' ∈ E.support →
        ∀ F ∈ G.support, (E.support : Set (pullback p β : Scheme.{u})) ⊆
          pullback.fst p β ⁻¹' (F.support : Set V) →
        ∃ gF : V.presheaf.stalk (pullback.fst p β x''),
          IdealSheafData.stalk F.idealSheaf (pullback.fst p β x'') = Ideal.span {gF} ∧
          IdealSheafData.stalk E.idealSheaf x'' =
            Ideal.span {(pullback.fst p β).stalkMap x'' gF}) ∧
      (∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}), x'' ∈ E.support →
        ∀ F ∈ G.support, (E.support : Set (pullback p β : Scheme.{u})) ⊆
          pullback.fst p β ⁻¹' (F.support : Set V) →
        (E.support : Set (pullback p β : Scheme.{u})) ⊆
          pullback.snd p β ⁻¹' (P.support : Set U) → False) ∧
      (∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}), x'' ∈ E.support →
        ∀ F₁ ∈ G.support, ∀ F₂ ∈ G.support,
        (E.support : Set (pullback p β : Scheme.{u})) ⊆
          pullback.fst p β ⁻¹' (F₁.support : Set V) →
        (E.support : Set (pullback p β : Scheme.{u})) ⊆
          pullback.fst p β ⁻¹' (F₂.support : Set V) → F₁ = F₂) := by
  classical
  obtain ⟨n, w, cF, gF, hw, hcF, hg, hwF, hP⟩ := exists_localData p β hsmg hUreg hYchar G hG T₀
    hrsp P hgood x'' hx hT
  haveI := isRegularLocalRing_of_isRegularSystemOfParameters hw
  haveI : IsDomain ((pullback p β : Scheme.{u}).presheaf.stalk x'') :=
    IsRegularLocalRing.isDomain _
  have hprime : ∀ i, Prime (w i) := MMP.Intersection.prime_of_isRegularSystemOfParameters hw
  -- the components over `G`
  have hF : ∀ (E : Mori.PrimeDivisor (pullback p β : Scheme.{u})), x'' ∈ E.support →
      ∀ (F : Mori.PrimeDivisor V) (hFG : F ∈ G.support),
      (E.support : Set (pullback p β : Scheme.{u})) ⊆ pullback.fst p β ⁻¹' (F.support : Set V) →
      ∃ hxF : pullback.fst p β x'' ∈ F.support,
        IdealSheafData.stalk E.idealSheaf x'' = Ideal.span {w (cF ⟨F, hFG, hxF⟩)} := by
    intro E hxE F hFG hEF
    have hxF : pullback.fst p β x'' ∈ F.support := hEF hxE
    refine ⟨hxF, ?_⟩
    have := stalk_eq_span_of_preimage (pullback.fst p β) F E hxE hEF
      (hg ⟨F, hFG, hxF⟩) (by rw [← hwF]; exact hprime _)
    rw [this, ← hwF]
  -- the components over `P`
  have hPP : ∀ (E : Mori.PrimeDivisor (pullback p β : Scheme.{u})), x'' ∈ E.support →
      (E.support : Set (pullback p β : Scheme.{u})) ⊆ pullback.snd p β ⁻¹' (P.support : Set U) →
      ∃ (cP : Fin n) (a : U.presheaf.stalk (pullback.snd p β x'')),
        IdealSheafData.stalk E.idealSheaf x'' = Ideal.span {w cP} ∧ ∀ F, cP ≠ cF F := by
    intro E hxE hEP
    obtain ⟨cP, a, ha, hwa, hne⟩ := hP (hEP hxE)
    refine ⟨cP, a, ?_, hne⟩
    have := stalk_eq_span_of_preimage (pullback.snd p β) P E hxE hEP ha
      (by rw [← hwa]; exact hprime _)
    rw [this, ← hwa]
  have key : ∀ E : {E : Mori.PrimeDivisor (pullback p β : Scheme.{u}) // E ∈ S ∧ x'' ∈ E.support},
      ∃ i : Fin n, IdealSheafData.stalk E.1.idealSheaf x'' = Ideal.span {w i} := by
    intro E
    rcases hS E.1 E.2.1 with ⟨F, hFG, hEF⟩ | hEP
    · obtain ⟨hxF, h⟩ := hF E.1 E.2.2 F hFG hEF
      exact ⟨_, h⟩
    · obtain ⟨cP, a, h, -⟩ := hPP E.1 E.2.2 hEP
      exact ⟨cP, h⟩
  choose σ hσ using key
  refine ⟨n, w, σ, hw, ?_, hσ, ?_, ?_, ?_⟩
  · intro E1 E2 h
    exact Subtype.ext (MMP.Intersection.eq_of_stalk_idealSheaf_eq E1.2.2 E2.2.2
      (by rw [hσ E1, hσ E2, h]))
  · intro E hxE F hFG hEF
    obtain ⟨hxF, h⟩ := hF E hxE F hFG hEF
    refine ⟨gF ⟨F, hFG, hxF⟩, hg ⟨F, hFG, hxF⟩, ?_⟩
    rw [h, hwF ⟨F, hFG, hxF⟩]
  · intro E hxE F hFG hEF hEP
    obtain ⟨hxF, h1⟩ := hF E hxE F hFG hEF
    obtain ⟨cP, a, h2, hne⟩ := hPP E hxE hEP
    exact hne _ (rsp_span_inj hw (h1.symm.trans h2)).symm
  · intro E hxE F₁ hF₁ F₂ hF₂ h1 h2
    obtain ⟨hx1, e1⟩ := hF E hxE F₁ hF₁ h1
    obtain ⟨hx2, e2⟩ := hF E hxE F₂ hF₂ h2
    exact congrArg Subtype.val (hcF (rsp_span_inj hw (e1.symm.trans e2)))

end LocalData

section Coefficients

/-- **A smooth prime divisor is cut out by a regular parameter.** If all the local rings of `T`
are regular and `P` is a prime divisor which is smooth over the perfect field, then at every point
of `P` the ideal of `P` is generated by a member of a regular system of parameters. -/
private theorem exists_regularParameter_of_isSmoothScheme {k : Type u} [Field k] [PerfectField k]
    {T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] [IsLocallyNoetherian T]
    (hT : ∀ y : T, IsRegularLocalRing (T.presheaf.stalk y)) (P : Mori.PrimeDivisor T)
    (hP : IsSmoothScheme (P.idealSheaf.subschemeι ≫ sT)) :
    ∀ y ∈ P.support, ∃ (m : ℕ) (w : Fin m → T.presheaf.stalk y) (j : Fin m),
      IsRegularSystemOfParameters w ∧ IdealSheafData.stalk P.idealSheaf y = Ideal.span {w j} := by
  classical
  intro y hyP
  haveI hint : IsIntegral P.idealSheaf.subscheme := P.integral
  set I := P.idealSheaf with hI
  set ι := I.subschemeι with hι
  obtain ⟨z, rfl⟩ : y ∈ Set.range ι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hyP
  haveI : Smooth (ι ≫ sT) := (Mori.isSmoothScheme_iff _).1 hP
  haveI hRz := isRegularLocalRing_stalk_of_smooth_over_field (ι ≫ sT) z
  haveI hRy := hT (ι z)
  haveI hQ : IsRegularLocalRing (T.presheaf.stalk (ι z) ⧸ IdealSheafData.stalk I (ι z)) :=
    IsRegularLocalRing.of_ringEquiv (MMP.Flips.ResolutionInputs.stalkQuotientEquiv I z).symm
  obtain ⟨q, -, hqI, hq1⟩ := MMP.Intersection.exists_stalk_idealSheaf_eq_of_mem_support P hyP
  haveI : (IdealSheafData.stalk I (ι z)).IsPrime := hqI ▸ q.isPrime
  have hht : (IdealSheafData.stalk I (ι z)).height = 1 := by rw [hqI]; exact hq1
  have hdim := MMP.Flips.ResolutionInputs.ringKrullDim_quotient_add_one_of_height_eq_one
    (IdealSheafData.stalk I (ι z)) hht
  obtain ⟨s, ubar, hu⟩ := exists_isRegularSystemOfParameters
    (T.presheaf.stalk (ι z) ⧸ IdealSheafData.stalk I (ι z))
  have hdimQ : ringKrullDim (T.presheaf.stalk (ι z) ⧸ IdealSheafData.stalk I (ι z)) = s :=
    hu.2
  have hR : ringKrullDim (T.presheaf.stalk (ι z)) = ((1 + s : ℕ) : WithBot ℕ∞) := by
    rw [← hdim, hdimQ]; push_cast; rw [add_comm]
  obtain ⟨x, y', hxy, -, hIx⟩ :=
    MMP.Flips.ResolutionInputs.exists_flag_isRegularSystemOfParameters
    (I := IdealSheafData.stalk I (ι z)) (J := IdealSheafData.stalk I (ι z)) le_rfl hQ hdim hQ
    (r := 1) (m := s) le_rfl hR hdimQ
  exact ⟨1 + s, Fin.append x y', Fin.castAdd s ⟨0, Nat.one_pos⟩, hxy, by
    rw [Fin.append_left]; exact hIx⟩

/-- Two pull-backs of a divisor along a morphism into the smooth locus of a variety agree. -/
private theorem eq_of_isPullback_of_forall_mem_smoothLocus {k : Type u} [Field k] {Y Z : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] (β : Z ⟶ Y) (T : Y.Opens)
    (hT : T ≤ Mori.smoothLocus sY) (hβ : ∀ z : Z, β z ∈ T) (D : Divisor Y)
    {hB : ∀ W : irreducibleComponents Z, β (componentGenericPoint Z W) ∉ D.supp}
    {D₁ D₂ : Divisor Z} (h₁ : D.IsPullback β hB D₁) (h₂ : D.IsPullback β hB D₂) : D₁ = D₂ := by
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  ext E
  obtain ⟨U, hU, φ, hφ⟩ := Mori.exists_isLocalEquation_of_uniqueFactorizationMonoid
    (P := β E.genericPoint)
    (Mori.uniqueFactorizationMonoid_stalk_of_mem_smoothLocus (hT (hβ _))) D
  have hE : (E.support ∩ β ⁻¹ᵁ U).Nonempty := (E.genericPoint_mem_iff (β ⁻¹ᵁ U)).mp hU
  rw [h₁ U φ hφ E hE, h₂ U φ hφ E hE]

/-- The coefficients of the pull-back of a prime divisor `F` are supported over `F`. -/
private theorem subset_preimage_of_coeff_ne_zero_single {A B : Scheme.{u}} [IsIntegral A]
    [IsLocallyNoetherian A] [IsNormal A] [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B]
    (g : A ⟶ B) [IsDominant g] (F : Mori.PrimeDivisor B)
    {hB : ∀ Z : irreducibleComponents A,
      g (componentGenericPoint A Z) ∉ DivisorWithCoeffs.supp (Finsupp.single F (1 : ℤ) : Divisor B)}
    {L' : Divisor A}
    (h : Divisor.IsPullback g (Finsupp.single F (1 : ℤ) : Divisor B) hB L')
    (E : Mori.PrimeDivisor A) (hE : L'.coeff E ≠ 0) :
    (E.support : Set A) ⊆ g ⁻¹' (F.support : Set B) := by
  have h1 := IsSubLcOverGenericPoint.coe_supp_subset_preimage_of_isPullback' g h
  have hη : E.genericPoint ∈ (L'.supp : Set A) :=
    DivisorWithCoeffs.support_subset_supp hE (MMP.Flips.primeDivisor_genericPoint_mem_support E)
  have h2 := h1 hη
  rw [Set.mem_preimage, Mori.DivisorWithCoeffs.coe_supp] at h2
  simp only [Set.mem_iUnion, exists_prop] at h2
  obtain ⟨Q, hQ, hgQ⟩ := h2
  have hQF : Q = F := by
    have := Finsupp.support_single_subset hQ
    simpa using this
  subst hQF
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact closure_minimal (Set.singleton_subset_iff.2 hgQ)
    ((AlgebraicGeometry.PrimeDivisor.support_eq_closure Q ▸ isClosed_closure :
      IsClosed (Q.support : Set B)).preimage g.continuous)

/-- **The pull-back of a prime divisor is reduced along the components over the smooth locus of
`β`.** Let `W = V ×_Y U`, and `E` a prime divisor of `W` whose generic point lies over the smooth
locus of `β`, with support inside `pr⁻¹(F)`. The coefficient of `E` in the pull-back of `F` along
`pr` is `1`: over the smooth locus of `β` the morphism `pr` is smooth, being the base change of
`β`. -/
private theorem coeff_pullback_single_eq_one {V Y U : Scheme.{u}} (p : V ⟶ Y) (β : U ⟶ Y)
    [LocallyOfFinitePresentation β]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [IsIntegral (pullback p β : Scheme.{u})] [IsLocallyNoetherian (pullback p β : Scheme.{u})]
    [IsNormal (pullback p β : Scheme.{u})] [CompactSpace (pullback p β : Scheme.{u})]
    [IsDominant (pullback.fst p β)]
    (F : Mori.PrimeDivisor V) (hFc : Divisor.IsCartier (Finsupp.single F (1 : ℤ) : Divisor V))
    {hB : ∀ Z : irreducibleComponents (pullback p β : Scheme.{u}),
      pullback.fst p β (componentGenericPoint _ Z) ∉
        DivisorWithCoeffs.supp (Finsupp.single F (1 : ℤ) : Divisor V)}
    {L' : Divisor (pullback p β : Scheme.{u})}
    (h : Divisor.IsPullback (pullback.fst p β) (Finsupp.single F (1 : ℤ) : Divisor V) hB L')
    (E : Mori.PrimeDivisor (pullback p β : Scheme.{u}))
    (hEg : pullback.snd p β E.genericPoint ∈ (β.smoothLocus : Set U))
    (hEF : (E.support : Set (pullback p β : Scheme.{u})) ⊆
      pullback.fst p β ⁻¹' (F.support : Set V)) :
    L'.coeff E = 1 := by
  classical
  set O : U.Opens := β.smoothLocus with hO
  set Wo : (pullback p β : Scheme.{u}).Opens := pullback.snd p β ⁻¹ᵁ O with hWo
  haveI : Nonempty Wo := ⟨⟨E.genericPoint, hEg⟩⟩
  haveI : IsNoetherian (pullback p β : Scheme.{u}) := {}
  haveI : CompactSpace Wo :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI hdι : IsDominant Wo.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty Wo
  have hsmO : Smooth (O.ι ≫ β) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact eq_top_iff.2 fun x _ => x.2
  have hsq : IsPullback (Wo.ι ≫ pullback.fst p β) (pullback.snd p β ∣_ O) p (O.ι ≫ β) :=
    (isPullback_morphismRestrict (pullback.snd p β) O).flip.paste_horiz
      (IsPullback.of_hasPullback p β)
  haveI hsm : Smooth (Wo.ι ≫ pullback.fst p β) :=
    MorphismProperty.of_isPullback (P := @Smooth) hsq.flip hsmO
  haveI : IsDominant (Wo.ι ≫ pullback.fst p β) := inferInstance
  have hPc : Divisor.IsCartier L' := h.isCartier hFc
  have hres := Helpers_lem_bcv_model_dlt_lc.isPullback_ι_restrictOpen Wo hPc
  have hcomp := Divisor.IsPullback.comp hFc h hres
    (fun Z => Flips.map_componentGenericPoint_notMem_supp_of_isDominant
      (Wo.ι ≫ pullback.fst p β) _ Z)
  obtain ⟨E', hE'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff Wo.ι E).2 (by
    rw [Scheme.Opens.range_ι]; exact hEg)
  have hsub : (E'.support : Set Wo) ⊆ (Wo.ι ≫ pullback.fst p β) ⁻¹' (F.support : Set V) := by
    intro y hy
    have h1 := (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff Wo.ι E' y).2 hy
    rw [hE'] at h1
    exact hEF h1
  have hmax := IsSubLcOverGenericPoint.maximal_of_subset_preimage (Wo.ι ≫ pullback.fst p β) F E'
    hsub
  have := Divisor.IsPullback.coeff_eq_of_smooth_of_maximal hFc hcomp hmax
  rw [DivisorWithCoeffs.coeff_restrictOpen, hE'] at this
  rw [this, DivisorWithCoeffs.coeff_apply, Finsupp.single_eq_same]

end Coefficients

section Dtot

/-- **The snc divisor of the horizontal components over `G` and the vertical components over
`P`.** The prime divisors of `W = V ×_Y U` contained in `pr⁻¹(Supp G) ∪ g⁻¹(P)` are finitely many;
their sum is a reduced divisor whose local equations at every closed point are part of a regular
system of parameters. -/
private theorem exists_Dtot {k : Type u} [Field k] [CharZero k] {V Y U : Scheme.{u}}
    {sV : V ⟶ Spec (.of k)} (p : V ⟶ Y) (β : U ⟶ Y) [LocallyOfFiniteType p]
    [JacobsonSpace V] [JacobsonSpace U] [LocallyOfFiniteType β]
    [IsIntegral V] [IsIntegral U]
    [IsLocallyNoetherian V] [IsLocallyNoetherian U]
    [IsIntegral (pullback p β : Scheme.{u})] [IsLocallyNoetherian (pullback p β : Scheme.{u})]
    [CompactSpace (pullback p β : Scheme.{u})]
    [IsDominant (pullback.fst p β)] [IsDominant (pullback.snd p β)]
    (hsmg : Smooth (pullback.snd p β))
    (hUreg : ∀ y : U, IsRegularLocalRing (U.presheaf.stalk y))
    (hYchar : ∀ t : Y, CharZero (Y.residueField t))
    (G : Divisor V) (hG : IsSNCDivisor sV G) (T₀ : Y.Opens) (hTall : ∀ y : U, β y ∈ T₀)
    (hrsp : ∀ t ∈ T₀, ∀ z : p.fiber t, IsClosed ({p.fiberι t z} : Set V) →
      ∀ g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} →
          V.presheaf.stalk (p.fiberι t z),
        (∀ E, IdealSheafData.stalk E.1.idealSheaf (p.fiberι t z) = Ideal.span {g E}) →
        ∃ (m : ℕ) (w : Fin m → (p.fiber t).presheaf.stalk z)
          (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} → Fin m),
          IsRegularSystemOfParameters w ∧ Function.Injective j ∧
            ∀ E, (p.fiberι t).stalkMap z (g E) = w (j E))
    (P : Mori.PrimeDivisor U)
    (hgood : ∀ y ∈ P.support, ∃ (m : ℕ) (a : Fin m → U.presheaf.stalk y) (j₀ : Fin m),
      IsRegularSystemOfParameters a ∧ IdealSheafData.stalk P.idealSheaf y = Ideal.span {a j₀}) :
    ∃ D : Divisor (pullback p β : Scheme.{u}),
      (∀ E, D.coeff E = 0 ∨ D.coeff E = 1) ∧
      (∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}), E ∈ D.support ↔
        ((∃ F ∈ G.support, (E.support : Set (pullback p β : Scheme.{u})) ⊆
          pullback.fst p β ⁻¹' (F.support : Set V)) ∨
        (E.support : Set (pullback p β : Scheme.{u})) ⊆
          pullback.snd p β ⁻¹' (P.support : Set U))) ∧
      (∀ x : (pullback p β : Scheme.{u}), IsClosed ({x} : Set (pullback p β : Scheme.{u})) →
        ∃ (n : ℕ) (z : Fin n → (pullback p β : Scheme.{u}).presheaf.stalk x)
          (jj : {E : Mori.PrimeDivisor (pullback p β : Scheme.{u}) // E ∈ D.support ∧
            x ∈ E.support} → Fin n),
          IsRegularSystemOfParameters z ∧ Function.Injective jj ∧
            ∀ E, IdealSheafData.stalk E.1.idealSheaf x = Ideal.span {z (jj E)}) := by
  classical
  let Z : Set (pullback p β : Scheme.{u}) :=
    pullback.fst p β ⁻¹' (G.supp : Set V) ∪ pullback.snd p β ⁻¹' (P.support : Set U)
  have hPcl : IsClosed (P.support : Set U) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  have hZcl : IsClosed Z :=
    (G.supp.isClosed.preimage (pullback.fst p β).continuous).union
      (hPcl.preimage (pullback.snd p β).continuous)
  have hηZ : genericPoint (pullback p β : Scheme.{u}) ∉ Z := by
    rintro (h | h)
    · rw [Set.mem_preimage, map_genericPoint_of_isDominant (pullback.fst p β),
        Mori.DivisorWithCoeffs.coe_supp] at h
      simp only [Set.mem_iUnion, exists_prop] at h
      obtain ⟨F, -, hF⟩ := h
      exact IsSubLcOverGenericPoint.genericPoint_notMem_primeDivisor_support F hF
    · rw [Set.mem_preimage, map_genericPoint_of_isDominant (pullback.snd p β)] at h
      exact IsSubLcOverGenericPoint.genericPoint_notMem_primeDivisor_support P h
  have hfin : {E : Mori.PrimeDivisor (pullback p β : Scheme.{u}) |
      E.genericPoint ∈ Z}.Finite := by
    have := IsSubLcOverGenericPoint.finite_primeDivisor_genericPoint_notMem
      (⟨Zᶜ, hZcl.isOpen_compl⟩ : (pullback p β : Scheme.{u}).Opens)
      ((hZcl.isOpen_compl).dense ⟨genericPoint _, hηZ⟩)
    refine this.subset ?_
    intro E hE
    exact fun h => h hE
  set S : Finset (Mori.PrimeDivisor (pullback p β : Scheme.{u})) := hfin.toFinset with hSdef
  have hmemS : ∀ E, E ∈ S ↔ E.genericPoint ∈ Z := fun E => by simp [hSdef]
  have hchar : ∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}), E ∈ S ↔
      ((∃ F ∈ G.support, (E.support : Set (pullback p β : Scheme.{u})) ⊆
          pullback.fst p β ⁻¹' (F.support : Set V)) ∨
        (E.support : Set (pullback p β : Scheme.{u})) ⊆
          pullback.snd p β ⁻¹' (P.support : Set U)) := by
    intro E
    rw [hmemS]
    have hFcl : ∀ F : Mori.PrimeDivisor V, IsClosed (F.support : Set V) := fun F => by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
    constructor
    · rintro (h | h)
      · rw [Set.mem_preimage, Mori.DivisorWithCoeffs.coe_supp] at h
        simp only [Set.mem_iUnion, exists_prop] at h
        obtain ⟨F, hF, hF'⟩ := h
        refine Or.inl ⟨F, hF, ?_⟩
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact closure_minimal (Set.singleton_subset_iff.2 hF')
          ((hFcl F).preimage (pullback.fst p β).continuous)
      · refine Or.inr ?_
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact closure_minimal (Set.singleton_subset_iff.2 h)
          (hPcl.preimage (pullback.snd p β).continuous)
    · rintro (⟨F, hF, h⟩ | h)
      · refine Or.inl ?_
        have := h (MMP.Flips.primeDivisor_genericPoint_mem_support E)
        rw [Set.mem_preimage, Mori.DivisorWithCoeffs.coe_supp]
        simp only [Set.mem_iUnion, exists_prop]
        exact ⟨F, hF, this⟩
      · exact Or.inr (h (MMP.Flips.primeDivisor_genericPoint_mem_support E))
  have hDsupp : (MMP.Intersection.reducedDivisorOf S).support = S :=
    MMP.Intersection.support_reducedDivisorOf S
  refine ⟨MMP.Intersection.reducedDivisorOf S,
    MMP.Intersection.isReducedEffective_reducedDivisorOf S,
    fun E => by rw [hDsupp]; exact hchar E, ?_⟩
  intro x hx
  have hloc := exists_localCoordsW (sV := sV) p β hsmg hUreg hYchar G hG T₀ hrsp P
    hgood x hx (hTall _) S (fun E hE => (hchar E).1 hE)
  obtain ⟨n, w, σ, hw, hσ, hst, -⟩ := hloc
  have hmemD : ∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}),
      E ∈ (MMP.Intersection.reducedDivisorOf S).support → E ∈ S := fun E h =>
    (Finset.ext_iff.mp hDsupp E).1 h
  refine ⟨n, w, fun E => σ ⟨E.1, hmemD E.1 E.2.1, E.2.2⟩, hw, ?_, ?_⟩
  · intro E1 E2 h
    exact Subtype.ext (Subtype.mk.inj (hσ h))
  · intro E
    exact hst ⟨E.1, hmemD E.1 E.2.1, E.2.2⟩

end Dtot

section Boundary

/-- The `ℝ`-Cartier pull-back of an `ℝ`-divisor on a scheme on which every divisor is Cartier is
the combination of the pull-backs of its prime components. -/
private theorem exists_eq_sum_pullback {V W : Scheme.{u}} [IsLocallyNoetherian V] [IsNormal V]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [IsIntegral V]
    (f : W ⟶ V) [IsDominant f] (hcart : ∀ D : Divisor V, D.IsCartier) (B' : RDivisor V)
    {B₁ : RDivisor W} (h : IsRCartierPullback f B' B₁) :
    ∃ L : B'.support → Divisor W,
      (∀ F : B'.support, ∃ hB : ∀ Z : irreducibleComponents W,
          f (componentGenericPoint W Z) ∉ DivisorWithCoeffs.supp
            (Finsupp.single F.1 (1 : ℤ) : Divisor V),
        Divisor.IsPullback f (Finsupp.single F.1 (1 : ℤ) : Divisor V) hB (L F)) ∧
      B₁ = ∑ F : B'.support, B'.coeff F.1 • Divisor.toRDivisor (L F) := by
  classical
  have hex : ∀ F : B'.support, ∃ L' : Divisor W, ∃ hB : ∀ Z : irreducibleComponents W,
      f (componentGenericPoint W Z) ∉ DivisorWithCoeffs.supp
        (Finsupp.single F.1 (1 : ℤ) : Divisor V),
      Divisor.IsPullback f (Finsupp.single F.1 (1 : ℤ) : Divisor V) hB L' := fun F => by
    obtain ⟨L', hL'⟩ := (hcart (Finsupp.single F.1 (1 : ℤ) : Divisor V)).exists_isPullback
      (f := f) (Flips.map_componentGenericPoint_notMem_supp_of_isDominant f _)
    exact ⟨L', _, hL'⟩
  choose L hB hL using hex
  refine ⟨L, fun F => ⟨hB F, hL F⟩, ?_⟩
  have e := B'.support.equivFin
  have hD := MMP.Mori.RDivisor.eq_sum_smul_toRDivisor B' e
  refine IsRCartierPullback.eq f h ?_
  refine ⟨B'.support.card, fun j => B'.coeff (e.symm j).1,
    fun j => (Finsupp.single (e.symm j).1 (1 : ℤ) : Divisor V), fun j => L (e.symm j),
    fun j => hcart _, hD, fun j => ⟨hB (e.symm j), hL (e.symm j)⟩, ?_⟩
  exact (Equiv.sum_comp e.symm (fun F : B'.support => B'.coeff F.1 •
    Divisor.toRDivisor (L F))).symm

/-- **The coefficients of the boundary `B'' = pr^*B̃ - r g''^*P`.** -/
private theorem coeff_boundary {V Y U : Scheme.{u}} (p : V ⟶ Y) (β : U ⟶ Y)
    [LocallyOfFinitePresentation β]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [IsIntegral U] [IsLocallyNoetherian U] [IsNormal U]
    [IsIntegral (pullback p β : Scheme.{u})] [IsLocallyNoetherian (pullback p β : Scheme.{u})]
    [IsNormal (pullback p β : Scheme.{u})] [CompactSpace (pullback p β : Scheme.{u})]
    [IsDominant (pullback.fst p β)] [IsDominant (pullback.snd p β)]
    (hsmg : Smooth (pullback.snd p β)) (hOη : genericPoint U ∈ (β.smoothLocus : Set U))
    (hcartV : ∀ D : Divisor V, D.IsCartier) (hcartU : ∀ D : Divisor U, D.IsCartier)
    (G : Divisor V) (T₀ : Y.Opens) (hηβ : β (genericPoint U) ∈ T₀)
    (B' : RDivisor V) (hBG : ∀ F, B'.coeff F ≠ 0 → F ∈ G.support)
    (hb : ∀ F ∈ G.support, (∃ x ∈ F.support, p x ∈ T₀) → B'.coeff F < 1)
    (P : Mori.PrimeDivisor U) (r : ℕ)
    (hdisj : ∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}), ∀ F ∈ G.support,
      (E.support : Set (pullback p β : Scheme.{u})) ⊆ pullback.fst p β ⁻¹' (F.support : Set V) →
      (E.support : Set (pullback p β : Scheme.{u})) ⊆ pullback.snd p β ⁻¹' (P.support : Set U) →
      False)
    (huniq : ∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}), ∀ F₁ ∈ G.support,
      ∀ F₂ ∈ G.support,
      (E.support : Set (pullback p β : Scheme.{u})) ⊆ pullback.fst p β ⁻¹' (F₁.support : Set V) →
      (E.support : Set (pullback p β : Scheme.{u})) ⊆ pullback.fst p β ⁻¹' (F₂.support : Set V) →
      F₁ = F₂)
    {B₁ GR B'' : RDivisor (pullback p β : Scheme.{u})}
    (hB₁ : IsRCartierPullback (pullback.fst p β) B' B₁)
    {PW : Divisor (pullback p β : Scheme.{u})}
    {hBg : ∀ Z : irreducibleComponents (pullback p β : Scheme.{u}),
      pullback.snd p β (componentGenericPoint _ Z) ∉
        DivisorWithCoeffs.supp (Finsupp.single P (1 : ℤ) : Divisor U)}
    (hPW : Divisor.IsPullback (pullback.snd p β) (Finsupp.single P (1 : ℤ) : Divisor U) hBg PW)
    (hGR : GR = (r : ℝ) • Divisor.toRDivisor PW) (hB'' : B'' = B₁ - GR) :
    (∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}), B''.coeff E ≠ 0 →
      (∃ F ∈ G.support, (E.support : Set (pullback p β : Scheme.{u})) ⊆
        pullback.fst p β ⁻¹' (F.support : Set V)) ∨
      (E.support : Set (pullback p β : Scheme.{u})) ⊆
        pullback.snd p β ⁻¹' (P.support : Set U)) ∧
    (∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}),
      (E.support : Set (pullback p β : Scheme.{u})) ⊆
        pullback.snd p β ⁻¹' (P.support : Set U) → B''.coeff E = -(r : ℝ)) ∧
    (∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}),
      pullback.snd p β E.genericPoint = genericPoint U → B''.coeff E ≤ 1) := by
  classical
  haveI := hsmg
  have hFG : ∀ F : B'.support, F.1 ∈ G.support := fun F => hBG F.1 (by
    have := Finsupp.mem_support_iff.mp F.2
    rwa [DivisorWithCoeffs.coeff_apply])
  obtain ⟨L, hL, hsum⟩ := exists_eq_sum_pullback (pullback.fst p β) hcartV B' hB₁
  have hB₁c : ∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}),
      B₁.coeff E = ∑ F : B'.support, B'.coeff F.1 * ((L F).coeff E : ℝ) := by
    intro E
    rw [DivisorWithCoeffs.coeff_apply, hsum, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [Finsupp.smul_apply, smul_eq_mul]
    rfl
  have hGRc : ∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}),
      GR.coeff E = r * (PW.coeff E : ℝ) := by
    intro E
    rw [hGR, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, smul_eq_mul]
  have hB''c : ∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}),
      B''.coeff E = B₁.coeff E - GR.coeff E := by
    intro E
    rw [hB'', DivisorWithCoeffs.coeff_apply, Finsupp.sub_apply]
    rfl
  -- support of the pieces
  have hLsub : ∀ (F : B'.support) (E : Mori.PrimeDivisor (pullback p β : Scheme.{u})),
      (L F).coeff E ≠ 0 → (E.support : Set (pullback p β : Scheme.{u})) ⊆
        pullback.fst p β ⁻¹' (F.1.support : Set V) := fun F E hE =>
    subset_preimage_of_coeff_ne_zero_single (pullback.fst p β) F.1 (hL F).choose_spec E hE
  have hPWsub : ∀ E : Mori.PrimeDivisor (pullback p β : Scheme.{u}), PW.coeff E ≠ 0 →
      (E.support : Set (pullback p β : Scheme.{u})) ⊆
        pullback.snd p β ⁻¹' (P.support : Set U) := fun E hE =>
    subset_preimage_of_coeff_ne_zero_single (pullback.snd p β) P hPW E hE
  refine ⟨?_, ?_, ?_⟩
  · intro E hE
    rw [hB''c] at hE
    by_cases h1 : B₁.coeff E = 0
    · right
      rw [h1, zero_sub, neg_ne_zero, hGRc] at hE
      have : PW.coeff E ≠ 0 := fun h => hE (by rw [h]; simp)
      exact hPWsub E this
    · left
      rw [hB₁c] at h1
      obtain ⟨F, -, hF⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      have hc : (L F).coeff E ≠ 0 := fun h => hF (by rw [h]; simp)
      have hb0 : B'.coeff F.1 ≠ 0 := fun h => hF (by rw [h]; simp)
      exact ⟨F.1, hBG _ hb0, hLsub F E hc⟩
  · intro E hE
    have hB1 : B₁.coeff E = 0 := by
      rw [hB₁c]
      refine Finset.sum_eq_zero fun F _ => ?_
      by_cases hc : (L F).coeff E = 0
      · rw [hc]; simp
      · exact (hdisj E F.1 (hFG F) (hLsub F E hc) hE).elim
    have hPW1 : PW.coeff E = 1 := by
      have hmax := IsSubLcOverGenericPoint.maximal_of_subset_preimage (pullback.snd p β) P E hE
      rw [Divisor.IsPullback.coeff_eq_of_smooth_of_maximal (hcartU _) hPW hmax,
        DivisorWithCoeffs.coeff_apply, Finsupp.single_eq_same]
    rw [hB''c, hB1, hGRc, hPW1]
    simp
  · intro E hE
    have hPW0 : PW.coeff E = 0 := by
      by_contra h
      have := hPWsub E h (MMP.Flips.primeDivisor_genericPoint_mem_support E)
      rw [Set.mem_preimage, hE] at this
      exact IsSubLcOverGenericPoint.genericPoint_notMem_primeDivisor_support P this
    have hB1 : B₁.coeff E ≤ 1 := by
      rw [hB₁c]
      by_cases hex : ∃ F₀ : B'.support, (L F₀).coeff E ≠ 0
      · obtain ⟨F₀, hF₀⟩ := hex
        have hsub0 := hLsub F₀ E hF₀
        have hone : (L F₀).coeff E = 1 := by
          obtain ⟨hBF, hLF⟩ := hL F₀
          exact coeff_pullback_single_eq_one p β F₀.1 (hcartV _) hLF E
            (by rw [hE]; exact hOη) hsub0
        have hpt : p (pullback.fst p β E.genericPoint) = β (pullback.snd p β E.genericPoint) :=
          congrArg (fun m => m E.genericPoint) (pullback.condition (f := p) (g := β))
        have hlt : B'.coeff F₀.1 < 1 := by
          refine hb F₀.1 (hFG F₀) ⟨pullback.fst p β E.genericPoint,
            hsub0 (MMP.Flips.primeDivisor_genericPoint_mem_support E), ?_⟩
          rw [hpt, hE]; exact hηβ
        rw [Finset.sum_eq_single F₀]
        · rw [hone]; simp only [Int.cast_one, mul_one]; exact hlt.le
        · intro F _ hF
          by_cases hc : (L F).coeff E = 0
          · rw [hc]; simp
          · exact absurd (huniq E F.1 (hFG F) F₀.1 (hFG F₀) (hLsub F E hc) hsub0)
              (fun h => hF (Subtype.ext h))
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hex0 : ∀ F : B'.support, (L F).coeff E = 0 := fun F => by
          by_contra h
          exact hex ⟨F, h⟩
        rw [Finset.sum_eq_zero (fun F _ => by rw [hex0 F]; simp)]
        norm_num
    rw [hB''c, hGRc, hPW0]
    simpa using hB1

end Boundary

section Core

/-- **The data of the black box over the open `⊤` of the base.** -/
private theorem core_step {k : Type u} [Field k] [PerfectField k] {W U : Scheme.{u}}
    {sW : W ⟶ Spec (.of k)} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    [LocallyOfFiniteType sW] [IsIntegral U] [IsLocallyNoetherian U] [IsNormal U]
    (g : W ⟶ U) [IsDominant g] (hsmg : Smooth g)
    (P : Mori.PrimeDivisor U) (r : ℕ)
    (hcart : Divisor.IsCartier
      (DivisorWithCoeffs.restrictOpen (⊤ : U.Opens) (Finsupp.single P 1 : Divisor U)))
    (B'' : RDivisor W) (D : Divisor W) (hD01 : ∀ E, D.coeff E = 0 ∨ D.coeff E = 1)
    (hDP : ∀ E : Mori.PrimeDivisor W, (E.support : Set W) ⊆ g ⁻¹' (P.support : Set U) →
      E ∈ D.support)
    (hDB : ∀ E : Mori.PrimeDivisor W, B''.coeff E ≠ 0 → E ∈ D.support)
    (hloc : ∀ x : W, IsClosed ({x} : Set W) →
      ∃ (n : ℕ) (z : Fin n → W.presheaf.stalk x)
        (jj : {E : Mori.PrimeDivisor W // E ∈ D.support ∧ x ∈ E.support} → Fin n),
        IsRegularSystemOfParameters z ∧ Function.Injective jj ∧
          ∀ E, IdealSheafData.stalk E.1.idealSheaf x = Ideal.span {z (jj E)})
    (hii : ∀ E : Mori.PrimeDivisor W, (E.support : Set W) ⊆ g ⁻¹' (P.support : Set U) →
      B''.coeff E = -(r : ℝ))
    (hiii : ∀ E : Mori.PrimeDivisor W, g E.genericPoint = genericPoint U → B''.coeff E ≤ 1)
    (h : W ⟶ U) (hh : h = g) :
    ∃ (P₀' G' : Divisor (h ⁻¹ᵁ (⊤ : U.Opens))),
      (∃ hP₀' : ∀ Z : irreducibleComponents (h ⁻¹ᵁ (⊤ : U.Opens)),
          (h ∣_ (⊤ : U.Opens)) (componentGenericPoint _ Z) ∉ DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen (⊤ : U.Opens) (Finsupp.single P 1 : Divisor U)),
        Divisor.IsPullback (h ∣_ (⊤ : U.Opens))
          (DivisorWithCoeffs.restrictOpen (⊤ : U.Opens) (Finsupp.single P 1 : Divisor U))
          hP₀' P₀') ∧
      IsSNCDivisor ((h ⁻¹ᵁ (⊤ : U.Opens)).ι ≫ sW) G' ∧
      (∀ E, (B''.restrictOpen (h ⁻¹ᵁ (⊤ : U.Opens))).coeff E ≠ 0 → E ∈ G'.support) ∧
      (∀ E, P₀'.coeff E ≠ 0 → E ∈ G'.support) ∧
      ∀ E ∈ G'.support,
        (g ((h ⁻¹ᵁ (⊤ : U.Opens)).ι E.genericPoint) = genericPoint U ∨
          g ((h ⁻¹ᵁ (⊤ : U.Opens)).ι E.genericPoint) = P.genericPoint) →
        (B''.restrictOpen (h ⁻¹ᵁ (⊤ : U.Opens))).coeff E + (1 + (r : ℝ)) * (P₀'.coeff E : ℝ) ≤ 1 := by
  classical
  subst h
  set T : U.Opens := ⊤ with hT
  haveI : Nonempty (g ⁻¹ᵁ T) := ⟨⟨(genericPoint W), trivial⟩⟩
  haveI : IsNoetherian W := {}
  haveI : CompactSpace (g ⁻¹ᵁ T) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI hsm : Smooth (g ∣_ T) := inferInstance
  have hB0 : ∀ Z : irreducibleComponents (g ⁻¹ᵁ T), (g ∣_ T) (componentGenericPoint _ Z) ∉
      (DivisorWithCoeffs.restrictOpen T (Finsupp.single P 1 : Divisor U)).supp :=
    Flips.map_componentGenericPoint_notMem_supp_of_isDominant (g ∣_ T) _
  obtain ⟨P₀', hP₀'⟩ := hcart.exists_isPullback hB0
  -- the prime divisor `Q` of `T` over `P`
  obtain ⟨Q, hQ⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff T.ι P).2
    (by rw [Scheme.Opens.range_ι]; trivial)
  have hP₀coeff :
      (DivisorWithCoeffs.restrictOpen T (Finsupp.single P 1 : Divisor U)).coeff Q = 1 := by
    rw [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_apply, hQ,
      Finsupp.single_apply, if_pos rfl]
  have hPclosed : IsClosed (P.support : Set U) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  -- components of the pull-back lie over `P`
  have hGP : ∀ E : Mori.PrimeDivisor (g ⁻¹ᵁ T), P₀'.coeff E ≠ 0 →
      g ((g ⁻¹ᵁ T).ι E.genericPoint) ∈ (P.support : Set U) := by
    intro E hE
    have hEs : E.genericPoint ∈ (P₀'.supp : Set _) :=
      DivisorWithCoeffs.support_subset_supp hE (MMP.Flips.primeDivisor_genericPoint_mem_support E)
    have hpre := IsSubLcOverGenericPoint.coe_supp_subset_preimage_of_isPullback' (g ∣_ T) hP₀' hEs
    rw [Set.mem_preimage, IsSubLcOverGenericPoint.coe_supp_eq_biUnion'] at hpre
    obtain ⟨Q', hQ', hQs⟩ := Set.mem_iUnion₂.mp hpre
    have hQP : OpenWeilRestriction.primeDivisorMap T.ι Q' = P := by
      by_contra hne
      have h0 : (Finsupp.single P (1 : ℤ)) (OpenWeilRestriction.primeDivisorMap T.ι Q') ≠ 0 := by
        have h := Finsupp.mem_support_iff.mp hQ'
        exact h
      exact h0 (by rw [Finsupp.single_apply, if_neg (fun h => hne h.symm)])
    have hcomm : T.ι ((g ∣_ T) E.genericPoint) = g ((g ⁻¹ᵁ T).ι E.genericPoint) :=
      congrArg (fun φ => φ E.genericPoint) (morphismRestrict_ι g T)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hQs
    have h2 : T.ι ((g ∣_ T) E.genericPoint) ∈
        closure {T.ι (AlgebraicGeometry.PrimeDivisor.genericPoint Q')} := by
      refine map_mem_closure T.ι.base.hom.continuous hQs ?_
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact Set.mem_singleton _
    rw [← hcomm, ← hQP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      OpenWeilRestriction.genericPoint_primeDivisorMap]
    exact h2
  -- the multiplicity of a component over `P` is one
  have hcoeff1 : ∀ E : Mori.PrimeDivisor (g ⁻¹ᵁ T),
      g ((g ⁻¹ᵁ T).ι E.genericPoint) ∈ (P.support : Set U) → P₀'.coeff E = 1 := by
    intro E hE
    have hsubX : ((OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ T).ι E).support : Set W) ⊆
        g ⁻¹' (P.support : Set U) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact closure_minimal (Set.singleton_subset_iff.2 hE) (hPclosed.preimage g.continuous)
    have hsubW : (E.support : Set (g ⁻¹ᵁ T)) ⊆ (g ∣_ T) ⁻¹' (Q.support : Set T) := by
      intro y hy
      have h1 := hsubX ((MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff
        (g ⁻¹ᵁ T).ι E y).2 hy)
      have hcomm : T.ι ((g ∣_ T) y) = g ((g ⁻¹ᵁ T).ι y) :=
        congrArg (fun φ => φ y) (morphismRestrict_ι g T)
      show (g ∣_ T) y ∈ Q.support
      rw [← MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff T.ι Q, hQ, hcomm]
      exact h1
    have hmax := IsSubLcOverGenericPoint.maximal_of_subset_preimage (g ∣_ T) Q E hsubW
    have := Divisor.IsPullback.coeff_eq_of_smooth_of_maximal hcart hP₀' hmax
    rw [this, hP₀coeff]
  -- the snc divisor on the open
  let G' : Divisor (g ⁻¹ᵁ T) := Finsupp.comapDomain
    (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ T).ι) D
    (OpenWeilRestriction.primeDivisorMap_injective _).injOn
  have hG'supp : ∀ E, E ∈ G'.support ↔
      OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ T).ι E ∈ D.support := by
    intro E; rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]; rfl
  have hsnc : IsSNCDivisor ((g ⁻¹ᵁ T).ι ≫ sW) G' :=
    IsSubLcOverGenericPoint.isSNCDivisor_comapDomain_of_localCoords sW (g ⁻¹ᵁ T).ι D hD01
      (fun x hx => hloc ((g ⁻¹ᵁ T).ι x) (isClosed_singleton_of_isOpenImmersion sW _ hx))
  refine ⟨P₀', G', ⟨hB0, hP₀'⟩, hsnc, ?_, ?_, ?_⟩
  · intro E hE
    rw [DivisorWithCoeffs.coeff_restrictOpen] at hE
    exact (hG'supp E).2 (hDB _ hE)
  · intro E hE
    refine (hG'supp E).2 (hDP _ ?_)
    have hgp := hGP E hE
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      OpenWeilRestriction.genericPoint_primeDivisorMap]
    exact closure_minimal (Set.singleton_subset_iff.2 hgp) (hPclosed.preimage g.continuous)
  · intro E hEG hcond
    have hgpE : (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ T).ι E).genericPoint =
        (g ⁻¹ᵁ T).ι E.genericPoint := OpenWeilRestriction.genericPoint_primeDivisorMap _ _
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    rcases hcond with h1 | h1
    · have hm0 : P₀'.coeff E = 0 := by
        by_contra hne
        have := hGP E hne
        rw [h1] at this
        exact IsSubLcOverGenericPoint.genericPoint_notMem_primeDivisor_support P this
      rw [hm0]
      have := hiii (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ T).ι E)
        ((congrArg g hgpE).trans h1)
      simpa using this
    · have hPmem : g ((g ⁻¹ᵁ T).ι E.genericPoint) ∈ (P.support : Set U) := by
        rw [h1]; exact MMP.Flips.primeDivisor_genericPoint_mem_support P
      have hm1 : P₀'.coeff E = 1 := hcoeff1 E hPmem
      have hEsub : ((OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ T).ι E).support : Set W) ⊆
          g ⁻¹' (P.support : Set U) := by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure, hgpE]
        exact closure_minimal (Set.singleton_subset_iff.2 hPmem) (hPclosed.preimage g.continuous)
      rw [hii (OpenWeilRestriction.primeDivisorMap (g ⁻¹ᵁ T).ι E) hEsub, hm1]
      simp

/-- An `ℝ`-Cartier divisor is its own pull-back along the identity. -/
private theorem isRCartierPullback_id_of_isCartierCombination {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {D : RDivisor X} (hD : IsCartierCombination D) :
    IsRCartierPullback (𝟙 X) D D := by
  obtain ⟨m, r, L, hL, rfl⟩ := hD
  exact ⟨m, r, L, L, hL, rfl, fun j => ⟨_, MMP.Mori.divisor_isPullback_id (L j)
    (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp (𝟙 X) (L j))⟩, rfl⟩

end Core

/-- Let `f : X ⟶ Y` be a dominant morphism of integral schemes over a field `k` of characteristic
zero, `μ : X̃ ⟶ X` a birational morphism from a smooth scheme with `p = μ ≫ f` a contraction,
`α : Y' ⟶ Y` a proper dominant generically finite morphism from a normal scheme, and
`U' ⊆ α⁻¹(T°) ∩ Y'_sm` a nonempty open subset, and let the data `(μ, G, T°, B̃)` have the
properties of a log resolution relatively snc over `T°` (`G` snc, `Supp B̃ ⊆ Supp G`, every
component of `G` meeting `p⁻¹(T°)` horizontal with coefficient `< 1` in `B̃`, and local equations
of `G` restricting to part of a regular system of parameters on the fibres over `T°`). Let `P` be
a smooth prime divisor of `U'` such that the ramification divisor
`R' = div_{U'}(α^*ω) - α^* div_Y(ω)|_{U'}` is `r P`, `r : ℕ`, and let `B''` be the `ℝ`-divisor on
`W'' = X̃ ×_Y U'` with `div(pr^*μ^*Ω) + B'' = pr^*(div(μ^*Ω) + B̃)`. Then `1 + r` lies in the
threshold set `S_P(g'', B'')` of `g'' : W'' ⟶ U'`. -/
@[mmp "lem_cbf_discriminant_bad_locus_snc_threshold"]
public theorem IsContraction.one_add_mem_lcThresholdSet_pullback {k : Type u}
    [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [CompactSpace Y] [LocallyOfFiniteType sY] {f : X ⟶ Y} [IsDominant f]
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    {μ : X' ⟶ X} [IsDominant μ] [LocallyOfFiniteType (μ ≫ sX)] (hμ : IsBirationalMorphism μ)
    (hp : IsContraction k sY (μ ≫ sX) (μ ≫ f)) (hsm : IsSmoothScheme (μ ≫ sX))
    {T₀ : Y.Opens} (hT₀ : T₀ ≤ Mori.smoothLocus sY)
    (hpT : ∀ x : X', (μ ≫ f) x ∈ T₀ → x ∈ Mori.smoothLocus (μ ≫ f))
    {n : ℕ} (hn : topologicalKrullDim X = n) {Ω : RationalPluriForms sX n 1} (hΩ : Ω ≠ 0)
    (B' : RDivisor X') {G : Divisor X'} (hG : IsSNCDivisor (μ ≫ sX) G)
    (hBG : ∀ E, B'.coeff E ≠ 0 → E ∈ G.support)
    (hGT : ∀ E ∈ G.support, (∃ x ∈ E.support, (μ ≫ f) x ∈ T₀) →
      (μ ≫ f) E.genericPoint = genericPoint Y ∧ B'.coeff E < 1)
    (hrsp : ∀ t ∈ T₀, ∀ z : (μ ≫ f).fiber t, IsClosed ({(μ ≫ f).fiberι t z} : Set X') →
      ∀ g : {E : Mori.PrimeDivisor X' // E ∈ G.support ∧ (μ ≫ f).fiberι t z ∈ E.support} →
          X'.presheaf.stalk ((μ ≫ f).fiberι t z),
        (∀ E, IdealSheafData.stalk E.1.idealSheaf ((μ ≫ f).fiberι t z) = Ideal.span {g E}) →
        ∃ (m : ℕ) (w : Fin m → ((μ ≫ f).fiber t).presheaf.stalk z)
          (j : {E : Mori.PrimeDivisor X' // E ∈ G.support ∧
            (μ ≫ f).fiberι t z ∈ E.support} → Fin m),
          IsRegularSystemOfParameters w ∧ Function.Injective j ∧
            ∀ E, ((μ ≫ f).fiberι t).stalkMap z (g E) = w (j E))
    {Y' : Scheme.{u}} {sY' : Y' ⟶ Spec (.of k)} [IsIntegral Y'] [IsLocallyNoetherian Y']
    [IsNormal Y'] (hY' : Mori.IsVariety k sY') {α : Y' ⟶ Y} [IsProper α] [IsDominant α]
    (hαs : α ≫ sY = sY')
    (hα : letI := functionFieldMapAlgebra α; Module.Finite Y.functionField Y'.functionField)
    {U' : Y'.Opens} [Nonempty U'] [CompactSpace U']
    (hU' : U' ≤ α ⁻¹ᵁ T₀ ⊓ Mori.smoothLocus sY')
    (P : Mori.PrimeDivisor U') (hPs : IsSmoothScheme (P.idealSheaf.subschemeι ≫ U'.ι ≫ sY'))
    {l : ℕ} (hl : topologicalKrullDim Y = l) {ω : RationalPluriForms sY l 1} (hω : ω ≠ 0)
    (r : ℕ)
    (hR : haveI : IsDominant U'.ι :=
        Opens.isDominant_ι (U'.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
      (divisorOfForm ω).IsPullback (U'.ι ≫ α)
      (Flips.map_componentGenericPoint_notMem_supp_of_isDominant (U'.ι ≫ α) _)
      (divisorOfForm (pullbackRationalPluriForms sY (U'.ι ≫ α) ω) - Finsupp.single P (r : ℤ)))
    [IsIntegral (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})]
    [IsLocallyNoetherian (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})]
    [IsNormal (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})]
    [CompactSpace (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})]
    [LocallyOfFiniteType (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX)]
    [IsDominant (pullback.fst (μ ≫ f) (U'.ι ≫ α))]
    (B'' : RDivisor (pullback (μ ≫ f) (U'.ι ≫ α)))
    (hB'' : IsRCartierPullback (pullback.fst (μ ≫ f) (U'.ι ≫ α))
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B')
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (μ ≫ sX)
        (pullback.fst (μ ≫ f) (U'.ι ≫ α)) (pullbackRationalPluriForms sX μ Ω))) + B'')) :
    (1 + (r : ℝ)) ∈ {t : ℝ | ∃ (U : U'.toScheme.Opens) (_ : P.genericPoint ∈ U)
      (_ : Nonempty (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U))
      (_ : Divisor.IsCartier
        (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor U'.toScheme)))
      (hP : ∀ Z : irreducibleComponents (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U),
        (pullback.snd (μ ≫ f) (U'.ι ≫ α) ∣_ U)
            (componentGenericPoint (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor U'.toScheme)))
      (P'' : Divisor (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U)),
        Divisor.IsPullback (pullback.snd (μ ≫ f) (U'.ι ≫ α) ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor U'.toScheme)) hP P'' ∧
          IsSubLcOver (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX)
            (pullback.snd (μ ≫ f) (U'.ι ≫ α)) U n
            (divisorOfForm (pullbackRationalPluriForms (μ ≫ sX)
              (pullback.fst (μ ≫ f) (U'.ι ≫ α)) (pullbackRationalPluriForms sX μ Ω)))
            (B''.restrictOpen (pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹ᵁ U) +
              t • Divisor.toRDivisor P'')} := by
  classical
  haveI hUd : IsDominant U'.ι :=
    Opens.isDominant_ι (U'.isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  haveI hUI : IsIntegral U' := inferInstance
  haveI hUN : IsNormal U' := inferInstance
  haveI hUL : IsLocallyNoetherian U' := inferInstance
  have hbc := IsContraction.exists_isSmoothScheme_pullback_isRCartierPullback hμ hp hsm hT₀ hpT hn
    hΩ B' hY' hαs hα hU'
  obtain ⟨hWv, h2, h3, h4, h5, hgd, hbc2⟩ := hbc
  obtain ⟨hsmW, hsmooth, hproper, hsurj, hbc3⟩ := hbc2
  obtain ⟨-, hforms⟩ := hbc3
  have hfs : (μ ≫ f) ≫ sY = μ ≫ sX := hp.comp_eq
  haveI : LocallyOfFiniteType ((μ ≫ f) ≫ sY) := by rw [hfs]; infer_instance
  haveI hlftp : LocallyOfFiniteType (μ ≫ f) := locallyOfFiniteType_of_comp (μ ≫ f) sY
  haveI hlftβ : LocallyOfFiniteType (U'.ι ≫ α) := inferInstance
  haveI hlfpβ : LocallyOfFinitePresentation (U'.ι ≫ α) :=
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType _
  haveI : IsDominant (U'.ι ≫ α) := inferInstance
  have hlftY' : LocallyOfFiniteType sY' := ((Mori.isVariety_iff k sY').mp hY').2.2.1
  haveI : LocallyOfFiniteType (U'.ι ≫ sY') := inferInstance
  haveI : JacobsonSpace X' := LocallyOfFiniteType.jacobsonSpace (μ ≫ sX)
  haveI : JacobsonSpace U' := LocallyOfFiniteType.jacobsonSpace (U'.ι ≫ sY')
  have hU'sm : IsSmoothScheme (U'.ι ≫ sY') :=
    isSmoothScheme_of_le_smoothLocus (s := sY') U' (hU'.trans inf_le_right)
  have hUreg : ∀ y : U', IsRegularLocalRing (U'.toScheme.presheaf.stalk y) := fun y => by
    haveI : Smooth (U'.ι ≫ sY') := (Mori.isSmoothScheme_iff _).1 hU'sm
    exact isRegularLocalRing_stalk_of_smooth_over_field (U'.ι ≫ sY') y
  have hYchar : ∀ t : Y, CharZero (Y.residueField t) := fun t => by
    let φ : k →+* Y.residueField t :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ sY.appTop ≫ Y.presheaf.germ ⊤ t trivial ≫
        Y.residue t).hom
    exact charZero_of_injective_ringHom φ.injective
  have hβT : ∀ y : U', (U'.ι ≫ α) y ∈ T₀ := fun y => (hU' y.2).1
  have hηY : genericPoint Y ∈ T₀ := by
    obtain ⟨y⟩ := ‹Nonempty U'›
    exact ((genericPoint_spec Y).specializes trivial).mem_open T₀.isOpen (hβT y)
  have hgood := exists_regularParameter_of_isSmoothScheme (sT := U'.ι ≫ sY') hUreg P hPs
  have hOη : genericPoint U' ∈ (Scheme.Hom.smoothLocus (U'.ι ≫ α) : Set U') :=
    MMP.mem_smoothLocus_of_eq_genericPoint sY (U'.ι ≫ α) _
      (map_genericPoint_of_isDominant _) (hUreg _)
  have hcartV : ∀ D : Divisor X', D.IsCartier := fun D =>
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hsm D
  have hcartU : ∀ D : Divisor U', D.IsCartier := fun D =>
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme hU'sm D
  obtain ⟨R', hR'pos, hR'pb, B₁, GR, hB₁, hGRpb, hmain⟩ := hforms l hl ω hω
  have hRR' : R' = Finsupp.single P (r : ℤ) := by
    have h := eq_of_isPullback_of_forall_mem_smoothLocus (sY := sY) (U'.ι ≫ α) T₀ hT₀ hβT
      (divisorOfForm ω) hR'pb hR
    exact sub_right_injective h
  subst hRR'
  obtain ⟨PW, hPW⟩ := (hcartU (Finsupp.single P (1 : ℤ) : Divisor U')).exists_isPullback
    (f := pullback.snd (μ ≫ f) (U'.ι ≫ α))
    (Flips.map_componentGenericPoint_notMem_supp_of_isDominant _ _)
  have hGR : GR = (r : ℝ) • Divisor.toRDivisor PW := by
    refine IsRCartierPullback.eq (pullback.snd (μ ≫ f) (U'.ι ≫ α)) hGRpb ?_
    refine ⟨1, fun _ => (r : ℝ), fun _ => Finsupp.single P 1, fun _ => PW,
      fun _ => hcartU _, ?_, fun _ => ⟨_, hPW⟩, ?_⟩
    · rw [Fin.sum_univ_one]
      ext E
      change DivisorWithCoeffs.coeff (Divisor.toRDivisor (Finsupp.single P (r : ℤ))) E =
        DivisorWithCoeffs.coeff ((r : ℝ) • Divisor.toRDivisor (Finsupp.single P (1 : ℤ))) E
      rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor, Divisor.coeff_toRDivisor,
        smul_eq_mul]
      by_cases h : P = E <;> simp [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, h]
    · rw [Fin.sum_univ_one]
  have hBeq : B'' = B₁ - GR := by
    have := IsRCartierPullback.eq (pullback.fst (μ ≫ f) (U'.ι ≫ α)) hB'' hmain
    exact add_left_cancel this
  have hex : ∀ E : Mori.PrimeDivisor (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}),
      ∃ x, IsClosed ({x} : Set (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})) ∧ x ∈ E.support :=
    fun E => by
      have hcl : IsClosed (E.support : Set (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})) := by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
      obtain ⟨x, hx, hxc⟩ := hcl.exists_closed_singleton
        ⟨E.genericPoint, MMP.Flips.primeDivisor_genericPoint_mem_support E⟩
      exact ⟨x, hxc, hx⟩
  have hdisj : ∀ E : Mori.PrimeDivisor (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}),
      ∀ F ∈ G.support, (E.support : Set (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})) ⊆
        pullback.fst (μ ≫ f) (U'.ι ≫ α) ⁻¹' (F.support : Set X') →
      (E.support : Set (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})) ⊆
        pullback.snd (μ ≫ f) (U'.ι ≫ α) ⁻¹' (P.support : Set U') → False := by
    intro E F hF h1 h2
    obtain ⟨x, hx, hxE⟩ := hex E
    obtain ⟨-, -, -, -, -, -, -, h3, -⟩ := exists_localCoordsW (sV := μ ≫ sX) (μ ≫ f)
      (U'.ι ≫ α) hsmooth hUreg hYchar G hG T₀ hrsp P hgood x hx (hβT _) ∅ (by simp)
    exact h3 E hxE F hF h1 h2
  have huniq : ∀ E : Mori.PrimeDivisor (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}),
      ∀ F₁ ∈ G.support, ∀ F₂ ∈ G.support,
      (E.support : Set (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})) ⊆
        pullback.fst (μ ≫ f) (U'.ι ≫ α) ⁻¹' (F₁.support : Set X') →
      (E.support : Set (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})) ⊆
        pullback.fst (μ ≫ f) (U'.ι ≫ α) ⁻¹' (F₂.support : Set X') → F₁ = F₂ := by
    intro E F₁ hF₁ F₂ hF₂ h1 h2
    obtain ⟨x, hx, hxE⟩ := hex E
    obtain ⟨-, -, -, -, -, -, -, -, h4⟩ := exists_localCoordsW (sV := μ ≫ sX) (μ ≫ f)
      (U'.ι ≫ α) hsmooth hUreg hYchar G hG T₀ hrsp P hgood x hx (hβT _) ∅ (by simp)
    exact h4 E hxE F₁ hF₁ F₂ hF₂ h1 h2
  obtain ⟨D, hD01, hDchar, hDloc⟩ := exists_Dtot (sV := μ ≫ sX) (μ ≫ f) (U'.ι ≫ α) hsmooth hUreg
    hYchar G hG T₀ hβT hrsp P hgood
  obtain ⟨hcb1, hcb2, hcb3⟩ := coeff_boundary (μ ≫ f) (U'.ι ≫ α) hsmooth hOη hcartV hcartU G T₀
    (by rw [map_genericPoint_of_isDominant]; exact hηY) B' hBG
    (fun F hF hx => (hGT F hF hx).2) P r hdisj huniq hB₁ hPW hGR hBeq
  -- dimensions and forms on `W''`
  have hbij := hμ.functionFieldMap_bijective
  obtain ⟨d, hd⟩ := AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast (μ ≫ sX)
  have hdn : d = n := by
    haveI : Nonempty X' := inferInstance
    apply le_antisymm
    · obtain ⟨Wo, hWne, hWo⟩ := hμ.exists_isOpenImmersion
      have h1 := AlgebraicGeometry.topologicalKrullDim_eq_of_isOpen k X' (μ ≫ sX) (Wo : Set X')
        Wo.isOpen hWne
      have h2 := ((Wo.ι ≫ μ).isOpenEmbedding.isInducing).topologicalKrullDim_le
      rw [hd] at h1
      have h3 : ((d : ℕ) : WithBot ℕ∞) ≤ (n : ℕ) := by
        rw [← hn]; exact h1.le.trans h2
      exact_mod_cast h3
    · have h := le_trdeg_of_ne_zero (sX := sX) μ hbij Ω hΩ
      rw [toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := μ ≫ sX) hd] at h
      exact h
  have hn' : topologicalKrullDim X' = n := by rw [hd, hdn]
  have hdX' : letI := functionFieldAlgebra (μ ≫ sX)
      (Algebra.trdeg k X'.functionField).toNat = n := by
    rw [toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := μ ≫ sX) hn']
  have hτ : pullbackRationalPluriForms sX μ Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_birational μ hbij hdX' hΩ
  haveI : PerfectField Y.functionField := by
    letI := functionFieldAlgebra sY
    haveI : CharZero Y.functionField :=
      charZero_of_injective_algebraMap (algebraMap k Y.functionField).injective
    infer_instance
  have hWn : topologicalKrullDim (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}) = n :=
    (dim_pullback_eq (sX' := μ ≫ sX) (p := μ ≫ f) hα U').trans hn'
  have hΩW := IsSubLcOverGenericPoint.pullbackRationalPluriForms_ne_zero_of_dim_eq'
    (pullback.fst (μ ≫ f) (U'.ι ≫ α)) hn' hWn hτ
  have hXW : IsNormalVariety k (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX) := ⟨hWv, inferInstance⟩
  have hKW := IsSubLcOverGenericPoint.isCanonicalDivisor_divisorOfForm' hXW hWn hΩW
  have hKB : IsCartierCombination (Divisor.toRDivisor (divisorOfForm
      (pullbackRationalPluriForms (μ ≫ sX) (pullback.fst (μ ≫ f) (U'.ι ≫ α))
        (pullbackRationalPluriForms sX μ Ω))) + B'') :=
    (Helpers_lem_bqp_exceptional_contracted.isCartierCombination_of_isRCartierPullback' hB'').2
  have hPcart : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen (⊤ : U'.toScheme.Opens)
      (Finsupp.single P 1 : Divisor U'.toScheme)) :=
    MMP.Threefold.Resolution.isCartier_of_isSmoothScheme
      (MMP.Threefold.Resolution.isSmoothScheme_ι k hU'sm (⊤ : U'.toScheme.Opens)) _
  haveI hdW : IsDominant (𝟙 (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})) := inferInstance
  have hμ1 : IsBirationalMorphism (𝟙 (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u})) :=
    isBirationalMorphism_of_isIso _
  have key := exists_isSubLcOver_add_smul_iff_of_isSNCDivisor (k := k) hXW
    (pullback.snd (μ ≫ f) (U'.ι ≫ α)) hΩW hKW hKB P (U₀ := (⊤ : U'.toScheme.Opens))
    (by trivial) hPcart rfl (𝟙 _) hμ1 (by rw [Category.id_comp]; exact hWv)
    (by rw [Category.id_comp]; exact hsmW)
  obtain ⟨P₀', G', hP₀', hsnc, hBG', hPG', hall⟩ := core_step
    (sW := pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX) (pullback.snd (μ ≫ f) (U'.ι ≫ α)) hsmooth P r
    hPcart B'' D hD01 (fun E h => (hDchar E).2 (Or.inr h)) (fun E h => (hDchar E).2 (hcb1 E h))
    hDloc hcb2 hcb3 (𝟙 _ ≫ pullback.snd (μ ≫ f) (U'.ι ≫ α)) (Category.id_comp _)
  have hdWn : letI := functionFieldAlgebra (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX)
      (Algebra.trdeg k (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}).functionField).toNat = n :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq
      (sX := pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX) hWn
  have hRC : IsRCartierPullback (𝟙 (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}))
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms (μ ≫ sX)
        (pullback.fst (μ ≫ f) (U'.ι ≫ α)) (pullbackRationalPluriForms sX μ Ω))) + B'')
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms
        (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX) (𝟙 (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}))
        (pullbackRationalPluriForms (μ ≫ sX) (pullback.fst (μ ≫ f) (U'.ι ≫ α))
          (pullbackRationalPluriForms sX μ Ω)))) + B'') := by
    rw [pullbackRationalPluriForms_id hdWn]
    exact isRCartierPullback_id_of_isCartierCombination hKB
  have eid : (𝟙 (pullback (μ ≫ f) (U'.ι ≫ α) : Scheme.{u}) ≫
      (pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX)) =
      pullback.fst (μ ≫ f) (U'.ι ≫ α) ≫ μ ≫ sX := Category.id_comp _
  exact (key B'' P₀' G' hRC hP₀' (by rw [eid]; exact hsnc) hBG' hPG' (1 + (r : ℝ))).2 hall

end MMP.Flips
