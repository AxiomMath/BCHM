module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMap
public import MMP.AlgebraicGeometry.Divisor.Principal
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.LogSmoothReduction
public import MMP.AlgebraicGeometry.MMP.MinimalModel.KltBigBoundaryLogResolution
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModelFromLogResolution
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverProjective
public import MMP.AlgebraicGeometry.Divisor.Birational.PullbackLinearEquivalence
public import MMP.AlgebraicGeometry.Singularities.CrepantBoundary.LogPullbackPushforward
public import MMP.Analysis.Complex.CauchyTransformRungeMontel
public import MMP.AlgebraicGeometry.MMP.SpecialFiniteness.AntiAmpleContainsExceptional
public import MMP.AlgebraicGeometry.Positivity.RelativeAmpleOperations
import all MMP.AlgebraicGeometry.Morphisms.Birational.ExceptionalAntiampleDivisor

/-!
# A smooth model with an ample divisor inside the boundary

Let `U` be a normal projective variety, `π : X ⟶ U` a projective morphism from a normal variety
`X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor and `B ≥ 0` an `ℝ`-divisor on `X` such that
`(X, Δ = A + B)` is klt and `Δ` is big over `U`, and `D ≥ 0` an `ℝ`-divisor with
`K_X + Δ ∼_{ℝ,U} D`. Then there are a smooth variety `Z` and a projective birational morphism
`f : Z ⟶ X`, `ℝ`-divisors `Φ` and `D_Z ≥ 0` and a `ℚ`-divisor `H` on `Z` such that, for
`π_Z = π ∘ f`, the pair `(Z, Φ)` is klt with `Φ` big over `U`, `K_Z + Φ ∼_{ℝ,U} D_Z`, `H` is
`π_Z`-ample with `Φ - H ≥ 0` and `Supp H ⊆ Supp Φ`, and a log terminal model of `K_Z + Φ` over `U`
yields a log terminal model of `K_X + Δ` over `U`.

The model `Z` is a log resolution of `(X, Supp Δ)` carrying an effective exceptional divisor
`F` with `-F` relatively ample; `Φ` is the log pull-back of `Δ` plus a small multiple of `F`, and
`H` is a small rational multiple of `f^* A - t F` for a small rational `t > 0`.

## Main results

* `exists_smooth_model_isRelativelyAmple_le_boundary`: a klt pair `(X, A + B)` with `A` relatively
  ample and `K_X + A + B` effective up to `ℝ`-linear equivalence over `U` admits a smooth
  birational model `(Z, Φ)` with a relatively ample `ℚ`-divisor `H ≤ Φ`, whose log terminal models
  over `U` yield log terminal models of `(X, A + B)` over `U`.

## Implementation notes

Varieties are over `ℂ` in `Scheme.{0}`, as in `ExistenceOfLogTerminalModels`. The structure
morphism of `Z` is `f ≫ sX`, where `sX : X ⟶ Spec ℂ` is that of `X`, and `π_Z` is `f ≫ π`. The
scheme-theoretic properties of `Z` under which the notions on `Z` are stated (integral, locally
Noetherian, normal, quasi-compact, locally of finite type over `ℂ`) are part of the conclusion; a
smooth variety is `Mori.IsVariety` together with `Mori.IsSmoothScheme`.

The canonical divisors `K` of `X` and `K_Z` of `Z` are explicit, of the same dimension `n`, as in
`Flips.IsKawamataLogTerminal`; that predicate contains that `X` and `Z` are normal varieties of
dimension `n`, that the boundaries are boundaries and that the log canonical divisors are
`ℝ`-Cartier. Bigness over `U` (`Mori.RDivisor.IsBigOver`) contains the projectivity of `π` and of
`π_Z`. Supports are compared as closed subsets (`Mori.DivisorWithCoeffs.supp`).

The transfer of log terminal models is stated as an implication: for every normal variety `Y` over
`ℂ` with a morphism `π_Y : Y ⟶ U` over `ℂ` and every log terminal model `φ : Z ⤏ Y` of `K_Z + Φ`
over `U`, there is a log terminal model of `K_X + Δ` over `U`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 4.3.1, second and sixth steps
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

section Aux

open TopologicalSpace MMP.Resolution

/-- The set of points of `Y` with no open neighbourhood on which `f` is an open immersion is
contained in the complement of the preimage of the union of the opens of `X` over which `f` is an
isomorphism. -/
private theorem flipsExceptionalSet_subset_exceptionalSet {X Y : Scheme.{0}} (f : Y ⟶ X) :
    MMP.Flips.exceptionalSet f ⊆ (Mori.exceptionalSet f : Set Y) := by
  intro y hy
  by_contra hmem
  apply hy
  haveI : IsIso (f ∣_ Mori.biregularLocus f) := Mori.isBiregular_biregularLocus f
  refine ⟨f ⁻¹ᵁ Mori.biregularLocus f, not_not.mp hmem, ?_⟩
  rw [← morphismRestrict_ι]
  infer_instance

open Proof_lem_km2c_exceptional_set_pure_codim_one in
/-- **The support of an anti-ample exceptional divisor.** Let `f : Z ⟶ X` be a proper birational
morphism of normal varieties and `F ≥ 0` a Cartier divisor on `Z` with `-F` `f`-ample whose
components are exactly the `f`-exceptional prime divisors. Then `Supp F = Ex(f)`: off `Supp F` the
fibres of `f` are finite, so `f` is biregular there. -/
private theorem supp_eq_flipsExceptionalSet {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (hX : IsNormalVariety ℂ sX) {f : Z ⟶ X} [IsProper f] (hZ : IsNormalVariety ℂ (f ≫ sX))
    (hf : IsBirationalMorphism f) {F : Divisor Z} (hFc : F.IsCartier) (hF0 : 0 ≤ F)
    (hFamp : IsRelativelyAmpleCartier f (-F))
    (hF : ∀ P : MMP.Mori.PrimeDivisor Z, F.coeff P ≠ 0 ↔ IsExceptionalPrimeDivisor sX f P) :
    ((Divisor.toRDivisor F).supp : Set Z) = Flips.exceptionalSet f := by
  haveI : IsNormal X := hX.2
  haveI : IsIntegral Z := hZ.1.toIsIntegral
  rw [Helpers_lem_bcv_add_divisor_avoiding_centres_same.supp_toRDivisor]
  ext y
  constructor
  · intro hy
    obtain ⟨E, hE, hyE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hy
    have hex := (hF E).1 hE
    obtain ⟨hZ', hf', hp', hex'⟩ := hex
    exact (ProperDivisorOver.support_subset_exceptionalSet_iff hX
      (ProperDivisorOver.mk ⟨Z, f, hZ', hf', E⟩ hp')).mpr hex' hyE
  · intro hy
    by_contra hyD
    have hXv : AlgebraicGeometry.IsVariety ℂ sX := hX.1
    have hYv : AlgebraicGeometry.IsVariety ℂ (f ≫ sX) := hZ.1
    have hΓ := (MMP.Resolution.Bridges.isIso_app_and_isConnected_of_isBirationalMorphism (f ≫ sX)
      sX hYv ⟨hXv, inferInstance⟩ f hf).1
    have hamp : (-F).IsRelativelyAmple f hFc.neg := hFamp.isRelativelyAmple
    obtain ⟨B, hB, hfB, hyB, -⟩ :=
      exists_isAffineOpen_preimage_of_notMem_supp f hΓ hF0 hFc hamp hyD
    have hfin := finite_preimage_singleton_of_isAffineOpen f hB hfB hyB
    have hmem := (mem_biregularLocus_iff_finite ℂ hYv hXv f rfl
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hf) (f y)).mpr hfin
    exact (Mori.mem_exceptionalSet.mp (flipsExceptionalSet_subset_exceptionalSet f hy)) hmem

/-- A log resolution of `(X, Δ)` is a log resolution of `(X, D)` for every boundary `D` with the
same components as `Δ`. -/
private theorem isLogResolution_of_forall_coeff_ne_zero_iff {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [LocallyOfFiniteType sX] [CompactSpace X]
    (hX : IsNormalVariety ℂ sX) {n : ℕ} (hn : topologicalKrullDim X = n) {Δ D : RDivisor X}
    {Y : Scheme.{0}} {f : Y ⟶ X} (hres : MMP.Flips.IsLogResolution sX Δ f)
    (hD : IsBoundary D) (hsupp : ∀ P, D.coeff P ≠ 0 ↔ Δ.coeff P ≠ 0) :
    MMP.Flips.IsLogResolution sX D f := by
  obtain ⟨hlv, hYvar, hYsm, hfp, hf, G, h01, hGiff, hGsnc⟩ := id hres
  haveI := hfp
  haveI : IsNormal Y :=
    isNormal_of_isRegular Y (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hYsm)
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (f ≫ sX)
  have hY : IsNormalVariety ℂ (f ≫ sX) := ⟨hYvar, inferInstance⟩
  refine ⟨⟨hlv.isNormalVariety, hD⟩, hYvar, hYsm, hfp, hf, G, h01, fun P => ?_, hGsnc⟩
  rw [hGiff P]
  by_cases hE : IsExceptionalPrimeDivisor sX f P
  · simp [hE]
  · have : IsSeparated sX := hX.1.toIsSeparated
    have : IsSeparated (f ≫ sX) := hY.1.toIsSeparated
    have : IsSeparated (X ↘ ⊤_ Scheme) := by
      rw [show (X ↘ ⊤_ Scheme) = sX ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
        Limits.terminal.hom_ext _ _]
      infer_instance
    have : IsSeparated (Y ↘ ⊤_ Scheme) := by
      rw [show (Y ↘ ⊤_ Scheme) = (f ≫ sX) ≫ (Spec (.of ℂ) ↘ ⊤_ Scheme) from
        Limits.terminal.hom_ext _ _]
      infer_instance
    obtain ⟨Q, hQ, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hY hf hE
    have hQ' : ∀ D : RDivisor X, birationalInverseTransform f hf D P = D Q := fun D =>
      MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
        (transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hY.1 hf hQ)
        (fun P' hP' => AlgebraicGeometry.PrimeDivisor.genericPoint_injective
          ((map_genericPoint_eq_of_transformPrimeDivisor_inverse hf hP').symm.trans hQ)) D
    simp only [hE, or_false, DivisorWithCoeffs.coeff_apply, hQ']
    exact (hsupp Q).symm

/-- Every nonzero rational `1`-canonical form is a nonzero rational top form. -/
private theorem exists_toPluriForms_eq_aux {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {τ : RationalPluriForms sX n 1} (hτ : τ ≠ 0) :
    ∃ ω : RationalTopForms sX n, ω ≠ 0 ∧ ω.toPluriForms sX = τ := by
  letI := functionFieldAlgebra sX
  have hω : RationalTopForms.toPluriForms sX (PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0 τ : RationalTopForms sX n) = τ := by
    change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 => PiTensorProduct.subsingletonEquiv
      (R := X.functionField) (s := fun _ : Fin 1 => ⋀[X.functionField]^n Ω[X.functionField⁄k])
      0 τ) = τ
    rw [← PiTensorProduct.subsingletonEquiv_symm_apply' (i₀ := (0 : Fin 1))]
    exact LinearEquiv.symm_apply_apply _ _
  refine ⟨_, fun h0 => hτ ?_, hω⟩
  rw [← hω, h0]
  change PiTensorProduct.tprod X.functionField (fun _ : Fin 1 =>
    (0 : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0
  exact MultilinearMap.map_coord_zero _ (0 : Fin 1) rfl

/-- A crepant boundary exists as soon as `div_X(σ) + Δ` is `ℝ`-Cartier. -/
private theorem exists_isCrepantBoundaryWith_aux {k : Type} [Field k] {X Y : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {n : ℕ}
    {σ : RationalTopForms sX n} (hn : topologicalKrullDim X = n) (hσ : σ ≠ 0) {Δ : RDivisor X}
    (hΔ : IsCartierCombination (Divisor.toRDivisor (formDivisor sX σ) + Δ)) :
    ∃ ΔY : RDivisor Y, IsCrepantBoundaryWith sX f σ Δ ΔY := by
  classical
  obtain ⟨m, r, L, hL, hD⟩ := hΔ
  have hgen : ∀ i (Z : irreducibleComponents Y), f (componentGenericPoint Y Z) ∉ (L i).supp :=
    fun i Z => map_componentGenericPoint_notMem_supp_of_isDominant f (L i) Z
  choose L' hL' using fun i => (hL i).exists_isPullback (f := f) (hgen i)
  refine ⟨∑ i, r i • Divisor.toRDivisor (L' i) -
    Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))),
    hn, hσ, ?_⟩
  rw [add_sub_cancel]
  exact ⟨m, r, L, L', hL, hD, fun i => ⟨hgen i, hL' i⟩, rfl⟩

open scoped Classical in
/-- The coefficient of `P` in the reduced divisor on `Supp E` is `1` if `P` is a component of `E`
and `0` otherwise. -/
private theorem coeff_reducedDivisor_eq_aux {R : Type*} [Zero R] {X : Scheme.{0}}
    (E : DivisorWithCoeffs R X) (P : MMP.Mori.PrimeDivisor X) :
    (MMP.Intersection.reducedDivisor E).coeff P = if E P ≠ 0 then 1 else 0 := by
  classical
  unfold MMP.Intersection.reducedDivisor
  rw [MMP.Intersection.coeff_reducedDivisorOf]
  by_cases h : E P = 0
  · have : P ∉ E.support := by simpa using h
    simp [this, h]
  · have : P ∈ E.support := by simpa using h
    simp [this, h]

private theorem coeff_inv_smul_toQDivisor_aux {Y : Scheme.{0}} (c : ℕ) (D : Divisor Y)
    (Q : MMP.Mori.PrimeDivisor Y) :
    ((c : ℚ)⁻¹ • Divisor.toQDivisor D).coeff Q = (c : ℚ)⁻¹ * (D.coeff Q : ℚ) := by
  change ((c : ℚ)⁻¹ • Divisor.toQDivisor D) Q = _
  simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff]

/-- The pull-back along a dominant morphism of a divisor which is a difference of `ℝ`-linearly
equivalent divisors exists. -/
private theorem exists_isRCartierPullback_of_rLinearlyEquivalentOver {X T U : Scheme.{0}}
    [IsIntegral X] [CompactSpace X] [IsLocallyNoetherian X] [IsNormal X] [IsIntegral T]
    [CompactSpace T] [IsLocallyNoetherian T] [IsNormal T] {π : X ⟶ U} (f : T ⟶ X) [IsDominant f]
    {D D' : RDivisor X} (h : RDivisor.RLinearlyEquivalentOver π D D') :
    ∃ G : RDivisor T, IsRCartierPullback f (D - D') G := by
  obtain ⟨k₀, l, r, φ, s, L, hL, e⟩ := h
  have hgen : ∀ j, ∀ Z : irreducibleComponents T,
      f (componentGenericPoint T Z) ∉ (L j).supp := fun j =>
    MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant f _
  have hpb : IsRCartierPullback f (∑ j, s j • Divisor.toRDivisor (L j))
      (∑ j, s j • Divisor.toRDivisor ((L j).pullback (hL j).1 (hgen j))) :=
    MMP.Fourfold.isRCartierPullback_sum _ _ _ fun j _ =>
      MMP.Fourfold.isRCartierPullback_smul _ (MMP.Fourfold.isRCartierPullback_toRDivisor
        (hL j).1 (hgen j) (Divisor.isPullback_pullback (hL j).1 (hgen j)))
  rw [e, add_comm]
  exact ⟨_, MMP.Fourfold.isRCartierPullback_add_sum_principal f hpb r φ⟩

/-- A positive multiple of a relatively ample `ℝ`-divisor is relatively ample. -/
private theorem isRelativelyAmple_smul_aux {Y U : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsNormal Y] [CompactSpace Y] {f : Y ⟶ U} {A : RDivisor Y} (hA : IsRelativelyAmple f A)
    {c : ℝ} (hc : 0 < c) : IsRelativelyAmple f (c • A) := by
  obtain ⟨m, r, L, hm, hr, hL, rfl⟩ := hA
  refine ⟨m, fun j => c * r j, L, hm, fun j => mul_pos hc (hr j), hL, ?_⟩
  simp [Finset.smul_sum, mul_smul]

/-- Positive scalars below one that make a multiple of `g` small against `η F` on the support
of `F`. -/
private theorem exists_pos_le_one_forall_mul_le {α : Type*} (g F : α →₀ ℝ) {η : ℝ} (hη : 0 < η)
    (hF : ∀ a, 0 ≤ F a) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ a, 0 < F a → t * g a ≤ η * F a := by
  classical
  have key : ∀ (s : Finset α) (r : α → ℝ), (∀ a ∈ s, 0 < r a) →
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ a ∈ s, t ≤ r a := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro r _; exact ⟨1, one_pos, le_rfl, fun a ha => absurd ha (by simp)⟩
    | insert a s ha ih =>
      intro r hr
      obtain ⟨t, ht0, ht1, htr⟩ := ih r (fun b hb => hr b (Finset.mem_insert_of_mem hb))
      refine ⟨min t (r a), lt_min ht0 (hr a (Finset.mem_insert_self _ _)),
        (min_le_left _ _).trans ht1, fun b hb => ?_⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (htr b hb)
  obtain ⟨t, ht0, ht1, htr⟩ := key g.support
    (fun a => if 0 < F a ∧ 0 < g a then η * F a / g a else 1) (fun a _ => by
      by_cases h : 0 < F a ∧ 0 < g a
      · rw [if_pos h]; exact div_pos (mul_pos hη h.1) h.2
      · rw [if_neg h]; exact one_pos)
  refine ⟨t, ht0, ht1, fun a hFa => ?_⟩
  by_cases hga : 0 < g a
  · have hmem : a ∈ g.support := Finsupp.mem_support_iff.2 hga.ne'
    have := htr a hmem
    rw [if_pos ⟨hFa, hga⟩, le_div_iff₀ hga] at this
    exact this
  · have : g a ≤ 0 := not_lt.1 hga
    have h1 : t * g a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le this
    have h2 : 0 ≤ η * F a := mul_nonneg hη.le (hF a)
    linarith

end Aux

section Birational

variable {X Y Z : Scheme.{0}}

/-- The partial map given by the inclusion of a dense open `U`, composed with `q`, represents
`q`. -/
private theorem toRationalMap_ι_comp {U : X.Opens} (hU : Dense (U : Set X))
    (q : X ⟶ Z) : (⟨U, hU, U.ι ≫ q⟩ : X.PartialMap Z).toRationalMap = q.toRationalMap := by
  change _ = q.toPartialMap.toRationalMap
  rw [← Scheme.PartialMap.restrict_toRationalMap q.toPartialMap U hU le_top]
  congr 1
  refine Scheme.PartialMap.ext _ _ rfl ?_
  change U.ι ≫ q = (X.isoOfEq rfl).hom ≫ (X.homOfLE (le_top : U ≤ ⊤) ≫ X.topIso.hom ≫ q)
  simp [Scheme.topIso_hom]

/-- The partial map underlying a partial isomorphism is dominant. -/
private theorem isDominant_toPartialMap_hom (e : X.PartialIso Y) :
    IsDominant e.toPartialMap.hom := by
  change IsDominant (e.iso.hom ≫ e.target.ι)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  infer_instance

/-- A birational rational map is dominant. -/
private theorem isDominant_of_isBirational {φ : X.RationalMap Y}
    (hφ : Mori.RationalMap.IsBirational φ) : φ.IsDominant := by
  obtain ⟨e, rfl⟩ := hφ
  exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr (isDominant_toPartialMap_hom e)

/-- A representative of a composite: if `f` maps a dense open `O ⊆ dom f` into `dom g` through
`β`, then `g ∘ f` is represented on `O` by `β` followed by `g`. -/
private theorem comp_toRationalMap_eq [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) {O : X.Opens}
    (hO : Dense (O : Set X)) (hOf : O ≤ f.domain) (β : O.toScheme ⟶ g.domain.toScheme)
    (hβ : β ≫ g.domain.ι = X.homOfLE hOf ≫ f.hom) :
    f.toRationalMap.comp g.toRationalMap =
      (⟨O, hO, β ≫ g.hom⟩ : X.PartialMap Z).toRationalMap := by
  rw [Scheme.RationalMap.toRationalMap_comp, Scheme.PartialMap.toRationalMap_eq_iff]
  have hOc : O ≤ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain := by
    intro x hx
    let y : O.toScheme := ⟨x, hx⟩
    have h1 : f.hom (X.homOfLE hOf y) = g.domain.ι (β y) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hβ]
    refine ⟨X.homOfLE hOf y, ?_, ?_⟩
    · show f.hom (X.homOfLE hOf y) ∈ g.domain
      rw [h1]; exact (β y).2
    · show f.domain.ι (X.homOfLE hOf y) = x
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl
  have key2 : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      (f.hom ⁻¹ᵁ g.domain).ι = X.homOfLE hOf := by
    rw [← cancel_mono f.domain.ι]
    simp only [Category.assoc]
    rw [← Scheme.Hom.isoImage_hom_ι, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have key : X.homOfLE hOc ≫ (Scheme.Hom.isoImage f.domain.ι (f.hom ⁻¹ᵁ g.domain)).inv ≫
      f.hom ∣_ g.domain = β := by
    rw [← cancel_mono g.domain.ι, hβ, ← key2]
    simp only [Category.assoc, morphismRestrict_ι]
  refine ⟨O, hO, hOc, le_rfl, ?_⟩
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.comp_hom, Scheme.homOfLE_rfl,
    Category.id_comp]
  rw [← key]
  rfl

/-- A birational map followed by its inverse is the identity. -/
private theorem comp_eq_id_of_isInverse [IsIntegral X] [Nonempty Y]
    {f : X.RationalMap Y} [f.IsDominant] {h : Y.RationalMap X}
    (H : Mori.RationalMap.IsInverse f h) : f.comp h = Scheme.RationalMap.id X := by
  obtain ⟨e, rfl, rfl⟩ := H
  have := isDominant_toPartialMap_hom e
  rw [comp_toRationalMap_eq e.toPartialMap e.symm.toPartialMap (O := e.source) e.dense_source le_rfl
    e.iso.hom (by
      change e.iso.hom ≫ e.target.ι = X.homOfLE le_rfl ≫ e.iso.hom ≫ e.target.ι
      rw [Scheme.homOfLE_rfl, Category.id_comp])]
  have : (⟨e.source, e.dense_source, e.iso.hom ≫ e.symm.toPartialMap.hom⟩ : X.PartialMap X) =
      ⟨e.source, e.dense_source, e.source.ι ≫ 𝟙 X⟩ := by
    congr 1
    change e.iso.hom ≫ e.iso.inv ≫ e.source.ι = _
    simp
  exact (congrArg Scheme.PartialMap.toRationalMap this).trans (toRationalMap_ι_comp _ (𝟙 X))

/-- The target of a birational map from an irreducible scheme is irreducible. -/
private theorem irreducibleSpace_of_isBirational [IrreducibleSpace X] [Nonempty Y]
    {φ : X.RationalMap Y} (hφ : Mori.RationalMap.IsBirational φ) : IrreducibleSpace Y := by
  obtain ⟨e, -⟩ := hφ
  obtain ⟨y, hy⟩ := e.dense_target.nonempty
  haveI : Nonempty e.target.toScheme := ⟨⟨y, hy⟩⟩
  haveI : Nonempty e.source.toScheme := ⟨e.iso.inv ⟨y, hy⟩⟩
  haveI : IrreducibleSpace e.source.toScheme :=
    e.source.ι.isOpenEmbedding.irreducibleSpace
  haveI : IrreducibleSpace e.target.toScheme :=
    Function.Surjective.irreducibleSpace (f := e.iso.hom) e.iso.hom.continuous (by
      intro b
      exact ⟨e.iso.inv b, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩)
  haveI : IsDominant e.target.ι := Opens.isDominant_ι e.dense_target
  have h1 : IsIrreducible (Set.range e.target.ι) := by
    have := (IrreducibleSpace.isIrreducible_univ e.target.toScheme).image e.target.ι
      e.target.ι.continuous.continuousOn
    rwa [Set.image_univ] at this
  have h2 : IsIrreducible (Set.univ : Set Y) := by
    have := h1.closure
    rwa [(e.target.ι.denseRange).closure_range] at this
  exact (irreducibleSpace_def Y).mpr h2

/-- Composition on the left respects equality of the first map. -/
private theorem comp_eq_comp_of_eq [PreirreducibleSpace X] [Nonempty Y]
    {f f' : X.RationalMap Y} [f.IsDominant] [f'.IsDominant] (h : f = f') (g : Y.RationalMap Z) :
    f.comp g = f'.comp g := by
  subst h; rfl

/-- If `φ` is birational, every rational map out of its source factors through `φ`. -/
private theorem exists_comp_eq [IsIntegral X] [Nonempty Y] {φ : X.RationalMap Y} [φ.IsDominant]
    (hφ : Mori.RationalMap.IsBirational φ) (ψ : X.RationalMap Z) :
    ∃ χ : Y.RationalMap Z, φ.comp χ = ψ := by
  haveI : IrreducibleSpace Y := irreducibleSpace_of_isBirational hφ
  haveI : hφ.inverse.IsDominant := isDominant_of_isBirational hφ.isBirational_inverse
  haveI : Nonempty X := inferInstance
  refine ⟨hφ.inverse.comp ψ, ?_⟩
  have h1 := comp_eq_id_of_isInverse hφ.isInverse_inverse
  calc φ.comp (hφ.inverse.comp ψ) = (φ.comp hφ.inverse).comp ψ :=
        (Scheme.RationalMap.comp_assoc _ _ _).symm
    _ = (Scheme.RationalMap.id X).comp ψ := comp_eq_comp_of_eq h1 ψ
    _ = ψ := Scheme.RationalMap.id_comp ψ

end Birational

/-- **A smooth model with an ample divisor inside the boundary.** Let `U` be a normal projective
variety over `ℂ`, `π : X ⟶ U` a morphism over `ℂ` from a normal variety `X` with canonical
divisor `K` of dimension `n`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor and `B ≥ 0` an
`ℝ`-divisor on `X` such that `(X, A + B)` is klt and `A + B` is big over `U` (so `π` is
projective), and `D ≥ 0` an `ℝ`-divisor with `K + A + B ∼_{ℝ,U} D`. Then there are a smooth
variety `Z`, a projective birational morphism `f : Z ⟶ X`, a canonical divisor `K_Z` of `Z`,
`ℝ`-divisors `Φ` and `D_Z ≥ 0` and a `ℚ`-divisor `H` on `Z` such that, for `π_Z = π ∘ f`,
`(Z, Φ)` is klt, `Φ` is big over `U`, `K_Z + Φ ∼_{ℝ,U} D_Z`, `H` is `π_Z`-ample, `Φ - H ≥ 0`,
`Supp H ⊆ Supp Φ`, and every log terminal model of `K_Z + Φ` over `U` gives a log terminal model
of `K + A + B` over `U`. -/
@[mmp "lem_bsl_b_to_c_smooth_model"]
public theorem exists_smooth_model_isRelativelyAmple_le_boundary
    {U : Scheme.{0}} {sU : U ⟶ Spec (.of ℂ)} [IsNormal U] (hU : Mori.IsProjectiveVariety ℂ sU)
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} {A : QDivisor X} {B : RDivisor X} (hA : 0 ≤ A)
    (hAamp : IsRelativelyAmple π A.toRDivisor) (hAQ : A.IsQCartier) (hB : 0 ≤ B)
    (hklt : IsKawamataLogTerminal sX n K (A.toRDivisor + B))
    (hbig : (A.toRDivisor + B).IsBigOver π) {D : RDivisor X} (hD : 0 ≤ D)
    (hKD : (Divisor.toRDivisor K + (A.toRDivisor + B)).RLinearlyEquivalentOver π D) :
    ∃ (Z : Scheme.{0}) (f : Z ⟶ X) (_ : IsIntegral Z) (_ : IsLocallyNoetherian Z)
      (_ : IsNormal Z) (_ : CompactSpace Z) (_ : LocallyOfFiniteType (f ≫ sX)),
      Mori.IsVariety ℂ (f ≫ sX) ∧ IsSmoothScheme (f ≫ sX) ∧ IsGrothendieckProjective f ∧
      IsBirationalMorphism f ∧
      ∃ (KZ : Divisor Z) (Φ DZ : RDivisor Z) (H : QDivisor Z),
        IsKawamataLogTerminal (f ≫ sX) n KZ Φ ∧ Φ.IsBigOver (f ≫ π) ∧ 0 ≤ DZ ∧
        (Divisor.toRDivisor KZ + Φ).RLinearlyEquivalentOver (f ≫ π) DZ ∧
        IsRelativelyAmple (f ≫ π) H.toRDivisor ∧ 0 ≤ Φ - H.toRDivisor ∧ H.supp ≤ Φ.supp ∧
        ∀ (Y : Scheme.{0}) [IsLocallyNoetherian Y] [IsNormal Y] (sY : Y ⟶ Spec (.of ℂ))
          (πY : Y ⟶ U) (φ : Z.RationalMap Y), πY ≫ sU = sY →
          RationalMap.IsLogTerminalModel (f ≫ sX) sY (f ≫ π) πY n KZ Φ φ →
          ∃ (W : Scheme.{0}) (_ : IsLocallyNoetherian W) (_ : IsNormal W)
            (sW : W ⟶ Spec (.of ℂ)) (πW : W ⟶ U) (ψ : X.RationalMap W),
            πW ≫ sU = sW ∧
              RationalMap.IsLogTerminalModel sX sW π πW n K (A.toRDivisor + B) ψ := by
  classical
  have hX : IsNormalVariety ℂ sX := hklt.1.isNormalVariety
  haveI hXv : Mori.IsVariety ℂ sX := hX.1
  have hn : topologicalKrullDim X = n := hklt.2.1.topologicalKrullDim_eq
  haveI hUv : Mori.IsVariety ℂ sU := hU.toIsVariety
  have hUn : IsNormalVariety ℂ sU := ⟨hUv, inferInstance⟩
  haveI : QuasiCompact sU := hUv.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI : QuasiSeparatedSpace U := quasiSeparatedSpace_of_quasiSeparated sU
  have hπproj : IsGrothendieckProjective π := hbig.1
  have hXproj : Mori.IsProjectiveVariety ℂ sX :=
    Mori.IsProjectiveVariety.of_isProjective hU hπproj hπ
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX := by
    haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sX := hXproj
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hUq : Mori.IsQuasiProjectiveVariety ℂ sU := by
    haveI : AlgebraicGeometry.IsProjectiveVariety ℂ sU := hU
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sU
  set Δ : RDivisor X := A.toRDivisor + B with hΔdef
  have hA0 : (0 : RDivisor X) ≤ A.toRDivisor :=
    Finsupp.le_def.2 fun P => Rat.cast_nonneg.2 (hA P)
  have hΔ0 : 0 ≤ Δ := add_nonneg hA0 hB
  have hCC : IsCartierCombination (Divisor.toRDivisor K + Δ) := hklt.2.2.1
  -- the log resolution
  obtain ⟨Z, f, hlog0, hfproj, hLN, hNZ, hCZ, F, hFc, hF0, hFexc, hFamp⟩ :=
    exists_isLogResolution_isRelativelyAmpleCartier_neg hX hXq Δ
  haveI := hLN
  haveI := hNZ
  haveI := hCZ
  haveI hZv : Mori.IsVariety ℂ (f ≫ sX) := hlog0.2.1
  haveI hprop : IsProper f := hlog0.2.2.2.1
  have hbir : IsBirationalMorphism f := hlog0.2.2.2.2.1
  haveI hdom : IsDominant f := hbir.isDominant
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : LocallyOfFiniteType (f ≫ sX) := hZv.toLocallyOfFiniteType
  have hZsm : IsSmoothScheme (f ≫ sX) := hlog0.2.2.1
  have hZn : IsNormalVariety ℂ (f ≫ sX) := ⟨hZv, inferInstance⟩
  have hZproj : IsGrothendieckProjective (f ≫ π) := MMP.isProjective_comp hfproj hπproj
  have hlog : MMP.Flips.IsLogResolution sX Δ f := by
    refine isLogResolution_of_forall_coeff_ne_zero_iff hX hn hlog0 hklt.1.isBoundary
      fun P => ?_
    rw [Divisor.coeff_toRDivisor, coeff_reducedDivisor_eq_aux]
    by_cases h : Δ P = 0 <;> simp [DivisorWithCoeffs.coeff_apply, h]
  -- the canonical divisor of `Z` and the log pull-back
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hklt.2.1
  obtain ⟨σ, hσ0, hσω⟩ := exists_toPluriForms_eq_aux hω0
  have hσω0 : σ.toPluriForms sX ≠ 0 := hσω ▸ hω0
  have hσK : formDivisor sX σ = K := by
    refine Finsupp.ext fun P => ?_
    have : (formDivisor sX σ) P = P.ordForm (σ.toPluriForms sX) := rfl
    rw [this, hσω]; exact hω P
  subst hσK
  have hK' : (divisorOfForm (σ.toPluriForms sX)).IsCanonicalDivisor sX n := hklt.2.1
  obtain ⟨hKZc, hpush⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres_same.isCanonicalDivisor_divisorOfForm_pullback_and_transformDivisor_eq
      hX hσω0 hK' f hZn hbir
  obtain ⟨ΔY, hΔY⟩ := exists_isCrepantBoundaryWith_aux (sX := sX) f hn hσ0 hCC
  obtain ⟨pK, hpK⟩ := (existsUnique_isRCartierPullback f hCC).exists
  have hdec := hΔY.add_posPart_eq_add_negPart hpK
  set KZ : Divisor Z := divisorOfForm (pullbackRationalPluriForms sX f (σ.toPluriForms sX))
    with hKZdef
  have hΦ₀E : ∀ G : Mori.PrimeDivisor Z, (ΔY⁺).coeff G = 0 ∨ (ΔY⁻).coeff G = 0 := by
    intro G
    have h1 : (ΔY⁺) G = max (ΔY G) 0 := by simp [posPart_def, Finsupp.sup_apply]
    have h2 : (ΔY⁻) G = max (-ΔY G) 0 := by simp [negPart_def, Finsupp.sup_apply]
    simp only [DivisorWithCoeffs.coeff_apply, h1, h2]
    rcases le_total (ΔY G) 0 with h | h
    · left; exact max_eq_right h
    · right; exact max_eq_right (by linarith)
  have hEex : ∀ G : Mori.PrimeDivisor Z, (ΔY⁻).coeff G ≠ 0 → IsExceptionalPrimeDivisor sX f G :=
    fun G hG => IsCrepantBoundaryWith.isExceptionalPrimeDivisor_of_coeff_negPart_ne_zero hX hZn
      hbir hΔY hΔ0 hG
  have hΦ₀push : RationalMap.transformDivisor (X := Z) f.toRationalMap ΔY⁺ = Δ :=
    IsCrepantBoundaryWith.transformDivisor_posPart hX hZn hbir hΔY hΔ0
  -- the exceptional divisor
  set FR : RDivisor Z := Divisor.toRDivisor F with hFRdef
  have hFR0 : 0 ≤ FR := by
    intro P
    have h0 : 0 ≤ F P := hF0 P
    show 0 ≤ (Divisor.toRDivisor F) P
    rw [← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor]
    exact_mod_cast h0
  have hFRcoeff : ∀ P : Mori.PrimeDivisor Z, FR.coeff P ≠ 0 ↔ F.coeff P ≠ 0 := by
    intro P
    rw [hFRdef, Divisor.coeff_toRDivisor]
    exact_mod_cast Iff.rfl
  have hFRamp : IsRelativelyAntiAmple f FR := by
    refine ⟨1, fun _ => 1, fun _ => -F, le_rfl, fun _ => one_pos, fun _ => hFamp, ?_⟩
    simp [hFRdef]
  have hFRexc : ∀ P : Mori.PrimeDivisor Z, FR.coeff P ≠ 0 ↔ IsExceptionalPrimeDivisor sX f P := by
    intro P
    refine ⟨fun h => hFexc P ((hFRcoeff P).1 h), fun h => ?_⟩
    exact IsRelativelyAntiAmple.coeff_ne_zero_of_isExceptionalPrimeDivisor hXv hFR0 hFRamp h
  have hFsupp : (FR.supp : Set Z) = Flips.exceptionalSet f :=
    supp_eq_flipsExceptionalSet hX hZn hbir hFc hF0 hFamp fun P => (hFRcoeff P).symm.trans (hFRexc P)
  -- the klt boundary and its bigness
  obtain ⟨η, hη0, hηkb⟩ := MMP.BCHM.IsLogResolution.exists_forall_isKawamataLogTerminal_isBigOver_add_smul
    hXq hUq hπ hklt hΔ0 hbig hlog hfproj hKZc (Φ₀ := ΔY⁺) (E := ΔY⁻) (G := pK)
    (posPart_nonneg ΔY) (negPart_nonneg ΔY) hΦ₀E hpK hdec hΦ₀push hEex hFR0 hFsupp
  obtain ⟨hkltΦ, hbigΦ⟩ := hηkb η hη0 le_rfl
  -- the pull-back of `D` and the linear equivalence
  obtain ⟨P₀, hP₀⟩ := exists_isRCartierPullback_of_rLinearlyEquivalentOver (π := π) f hKD
  have hfD : IsRCartierPullback f D (pK + (-1 : ℝ) • P₀) := by
    have h := MMP.Fourfold.isRCartierPullback_add hpK
      (MMP.Fourfold.isRCartierPullback_smul (-1) hP₀)
    have e : Divisor.toRDivisor (formDivisor sX σ) + Δ +
        (-1 : ℝ) • (Divisor.toRDivisor (formDivisor sX σ) + Δ - D) = D := by module
    exact e ▸ h
  have hDc : MMP.Fourfold.RDivisor.IsRCartier D := by
    have h := hfD
    obtain ⟨m₁, r₁, L₁, L₁', hL₁, hD₁, hpb₁, hG₁⟩ := h
    exact ⟨m₁, r₁, L₁, hL₁, fun Γ => by rw [hD₁, MMP.Flips.coeff_sum_smul_toRDivisor]⟩
  have hfD0 : 0 ≤ pK + (-1 : ℝ) • P₀ :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback f hDc hD).2 _ hfD
  have hDZ0 : 0 ≤ (pK + (-1 : ℝ) • P₀) + (ΔY⁻ + η • FR) :=
    add_nonneg hfD0 (add_nonneg (negPart_nonneg ΔY) (smul_nonneg hη0.le hFR0))
  have hrle : (Divisor.toRDivisor KZ + (ΔY⁺ + η • FR)).RLinearlyEquivalentOver (f ≫ π)
      ((pK + (-1 : ℝ) • P₀) + (ΔY⁻ + η • FR)) := by
    have hlin := RDivisor.RLinearlyEquivalentOver.pullback hKD hpK hfD
    obtain ⟨k, l, r, φ, s, L, hL, heq⟩ := hlin
    refine ⟨k, l, r, φ, s, L, hL, ?_⟩
    have e : Divisor.toRDivisor KZ + (ΔY⁺ + η • FR) = pK + (ΔY⁻ + η • FR) := by
      rw [← add_assoc, hdec]; abel
    rw [e, add_sub_add_right_eq_sub]
    exact heq
  -- the pull-back of `A`
  obtain ⟨m, hm, L, hLeq, hLc⟩ := hAQ.exists_pos
  have hgen : ∀ Zc : irreducibleComponents Z, f (componentGenericPoint Z Zc) ∉ L.supp :=
    map_componentGenericPoint_notMem_supp_of_isDominant f L
  obtain ⟨L', hL'⟩ := hLc.exists_isPullback (f := f) hgen
  have hg : IsRCartierPullback f A.toRDivisor ((1 / (m : ℝ)) • Divisor.toRDivisor L') :=
    isRCartierPullback_of_zsmul_eq f hm hLc hLeq.symm ⟨hgen, hL'⟩
  set g : RDivisor Z := (1 / (m : ℝ)) • Divisor.toRDivisor L' with hgdef
  have hAc : MMP.Fourfold.RDivisor.IsRCartier A.toRDivisor := by
    have h := hg
    obtain ⟨m₁, r₁, L₁, L₁', hL₁, hD₁, hpb₁, hG₁⟩ := h
    exact ⟨m₁, r₁, L₁, hL₁, fun Γ => by rw [hD₁, MMP.Flips.coeff_sum_smul_toRDivisor]⟩
  have hg0 : 0 ≤ g := (MMP.Fourfold.isEffective_of_isRCartierPullback f hAc hA0).2 _ hg
  -- an ample divisor `g - t F`
  obtain ⟨ε₀, hε₀, hamp₀⟩ := IsRCartierPullback.exists_isRelativelyAmple_sub_smul
    sU sX (f ≫ sX) hπ rfl hπproj hfproj hAamp hg (F := Divisor.toQDivisor F) (e := 1) le_rfl
    (D := F) (one_nsmul _).symm hFamp
  rw [QDivisor.toRDivisor_toQDivisor] at hamp₀
  have hcartZ : ∀ D' : Divisor Z, D'.IsCartier := MMP.Fourfold.isCartier_of_isSmoothScheme hZsm
  have hCCZ : ∀ D' : RDivisor Z, IsCartierCombination D' :=
    Helpers_lem_bsl_snc_terminal.isCartierCombination_of_forall_isCartier hcartZ
  haveI : IsProper (f ≫ π) := hZproj.isProper
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_isRelativelyAmple_add_sum_smul ℂ (f ≫ sX) sU hZn hUn
    (f ≫ π) (by rw [Category.assoc, hπ]) hamp₀ (fun _ : Unit => FR) (fun _ => hCCZ FR)
  obtain ⟨t, htlo, hthi⟩ := exists_rat_btwn (show ε₀ - δ < ε₀ by linarith)
  have hamp1 : IsRelativelyAmple (f ≫ π) (g - (t : ℝ) • FR) := by
    have h := hδ (fun _ => ε₀ - (t : ℝ)) (fun _ => by rw [abs_lt]; constructor <;> linarith)
    have e : g - (t : ℝ) • FR = (g - ε₀ • FR) + ∑ i : Unit, (ε₀ - (t : ℝ)) • FR := by
      simp only [Finset.univ_unique, Finset.sum_singleton]
      module
    rw [e]
    exact h
  obtain ⟨s₀, hs₀0, hs₀1, hs₀⟩ :=
    exists_pos_le_one_forall_mul_le (g - (t : ℝ) • FR) FR hη0 (fun a => hFR0 a)
  obtain ⟨s, hs0, hs1⟩ := exists_rat_btwn hs₀0
  have hs0' : (0 : ℝ) < s := hs0
  have hs1' : (s : ℝ) ≤ 1 := (hs1.trans_le hs₀1).le
  -- the divisor `H`
  let gQ : QDivisor Z := ((m : ℚ)⁻¹) • Divisor.toQDivisor L'
  let H : QDivisor Z := (s : ℚ) • (gQ - (t : ℚ) • Divisor.toQDivisor F)
  have hFR : ∀ Q, FR Q = ((F Q : ℤ) : ℝ) := fun Q => rfl
  have hHR : QDivisor.toRDivisor H = (s : ℝ) • (g - (t : ℝ) • FR) := by
    refine Finsupp.ext fun Q => ?_
    have h1 := coeff_inv_smul_toQDivisor_aux m L' Q
    have h2 : (Divisor.toRDivisor L') Q = ((L' Q : ℤ) : ℝ) := rfl
    have h4 : (Divisor.toQDivisor F).coeff Q = (F.coeff Q : ℚ) := Divisor.coeff_toQDivisor F Q
    change (((H Q : ℚ)) : ℝ) = _
    have h5 : H Q = (s : ℚ) * (((m : ℚ)⁻¹ * (L' Q : ℚ)) - (t : ℚ) * (F Q : ℚ)) := by
      change (s : ℚ) * ((gQ Q) - (t : ℚ) * ((Divisor.toQDivisor F) Q)) = _
      have h6 : gQ Q = (m : ℚ)⁻¹ * (L' Q : ℚ) := h1
      rw [h6]
      have h7 : (Divisor.toQDivisor F) Q = (F Q : ℚ) := h4
      rw [h7]
    rw [h5]
    simp only [hgdef, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, h2, hFR]
    push_cast
    ring
  have hHamp : IsRelativelyAmple (f ≫ π) (QDivisor.toRDivisor H) := by
    rw [hHR]
    exact isRelativelyAmple_smul_aux hamp1 hs0'
  -- coefficients at non-exceptional prime divisors
  have hnon : ∀ Q : Mori.PrimeDivisor Z, ¬ IsExceptionalPrimeDivisor sX f Q →
      ∃ P : Mori.PrimeDivisor X, (ΔY⁺) Q = Δ P ∧ g Q = A.toRDivisor P := by
    intro Q hQ
    obtain ⟨P, hPeq, -⟩ := exists_primeDivisor_of_not_isExceptionalPrimeDivisor hX hn f hZn hbir hQ
    have hinv := transformPrimeDivisor_inverse_of_map_genericPoint_eq hX f hZn.1 hbir hPeq
    have h1 := IsCrepantBoundaryWith.coeff_of_transformPrimeDivisor_inverse_eq_some hX hZn hbir
      hΔY hinv
    have h2 := IsRCartierPullback.coeff_of_transformPrimeDivisor_inverse_eq_some hX hZn hbir hg
      hinv
    refine ⟨P, ?_, h2⟩
    have h3 : (ΔY⁺) Q = max (ΔY Q) 0 := by simp [posPart_def, Finsupp.sup_apply]
    have h1' : ΔY Q = Δ P := h1
    rw [h3, h1']
    exact max_eq_left (hΔ0 P)
  have hΦH : 0 ≤ (ΔY⁺ + η • FR) - QDivisor.toRDivisor H := by
    rw [hHR]
    intro Q
    show 0 ≤ ((ΔY⁺ + η • FR) - (s : ℝ) • (g - (t : ℝ) • FR)) Q
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hΓQ : 0 ≤ (ΔY⁺) Q := posPart_nonneg ΔY Q
    by_cases hQ : IsExceptionalPrimeDivisor sX f Q
    · have hFQ : 0 < FR Q := lt_of_le_of_ne (hFR0 Q) (Ne.symm ((hFRexc Q).2 hQ))
      have h1 := hs₀ Q hFQ
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at h1
      have hηF : 0 ≤ η * FR Q := mul_nonneg hη0.le hFQ.le
      rcases le_total 0 (g Q - (t : ℝ) * FR Q) with hx | hx
      · have := mul_le_mul_of_nonneg_right hs1.le hx
        nlinarith
      · have := mul_nonpos_of_nonneg_of_nonpos hs0'.le hx
        nlinarith
    · have hF0Q : FR Q = 0 := by
        by_contra h
        exact hQ ((hFRexc Q).1 h)
      obtain ⟨P, hΦP, hgP⟩ := hnon Q hQ
      rw [hF0Q, hΦP, hgP]
      have h3 := hA0 P
      have h4 : 0 ≤ B P := hB P
      have h5 : Δ P = A.toRDivisor P + B P := rfl
      rw [h5]
      have h6 : 0 ≤ (1 - (s : ℝ)) * A.toRDivisor P := mul_nonneg (sub_nonneg.2 hs1') h3
      simp only [mul_zero, sub_zero, add_zero]
      nlinarith
  have hHΦ : H.supp ≤ (ΔY⁺ + η • FR).supp := by
    intro x hx
    obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hx
    refine DivisorWithCoeffs.mem_supp_iff.mpr ⟨E, ?_, hxE⟩
    have hHE : (QDivisor.toRDivisor H) E ≠ 0 := by
      intro h0
      apply hE
      have : (((H E : ℚ)) : ℝ) = 0 := h0
      exact_mod_cast this
    rw [hHR] at hHE
    show (ΔY⁺ + η • FR) E ≠ 0
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hΓQ : 0 ≤ (ΔY⁺) E := posPart_nonneg ΔY E
    by_cases hQ : IsExceptionalPrimeDivisor sX f E
    · have hFQ : 0 < FR E := lt_of_le_of_ne (hFR0 E) (Ne.symm ((hFRexc E).2 hQ))
      have := mul_pos hη0 hFQ
      intro h0
      linarith
    · have hF0Q : FR E = 0 := by
        by_contra h
        exact hQ ((hFRexc E).1 h)
      obtain ⟨P, hΦP, hgP⟩ := hnon E hQ
      rw [hF0Q, mul_zero, add_zero, hΦP]
      simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, hF0Q, hgP, mul_zero,
        sub_zero] at hHE
      have hAP : A.toRDivisor P ≠ 0 := fun h0 => hHE (by rw [h0, mul_zero])
      have hAP' : 0 < A.toRDivisor P := lt_of_le_of_ne (hA0 P) (Ne.symm hAP)
      have h4 : 0 ≤ B P := hB P
      have h5 : Δ P = A.toRDivisor P + B P := rfl
      rw [h5]
      intro h0
      linarith
  refine ⟨Z, f, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hZv,
    hZsm, hfproj, hbir, KZ, ΔY⁺ + η • FR, (pK + (-1 : ℝ) • P₀) + (ΔY⁻ + η • FR), H, hkltΦ,
    hbigΦ, hDZ0, hrle, hHamp, hΦH, hHΦ, ?_⟩
  intro Y _ _ sY πY φ hπY hφ
  obtain ⟨ψ, hψ⟩ := exists_comp_eq (φ := f.toRationalMap) hbir φ
  refine ⟨Y, inferInstance, inferInstance, sY, πY, ψ, hπY, ?_⟩
  exact RationalMap.IsLogTerminalModel.of_isLogResolution hXq hUq hπproj hπ hπY hklt hΔ0 hlog
    hfproj (posPart_nonneg ΔY) (negPart_nonneg ΔY) hΦ₀E hpK hdec hΦ₀push hEex hFR0 hFsupp hη0 hφ
    hψ

end MMP.BCHM
