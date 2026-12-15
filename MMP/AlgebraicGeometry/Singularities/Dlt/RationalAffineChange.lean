module
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleDivisor
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresDlt
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.BoundedInRationalSimplex
public import MMP.AlgebraicGeometry.Singularities.Dlt.LcDltCombination
public import MMP.AlgebraicGeometry.Singularities.Dlt.RationalApproximation
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleDlt
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamilyExists
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleRoundDown
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.LcBoundaryLowering
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalPolytopeTranslate
public import MMP.Analysis.Convex.Polyhedron.Vertices
public import MMP.AlgebraicGeometry.Singularities.BoundaryComparison
public import MMP.AlgebraicGeometry.Singularities.SurfaceNodalBoundary
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux

/-!
# Changing a dlt family by a rational affine map

For an `ℝ`-divisor `D` on a normal variety `X` and a set `V` of `ℝ`-divisors on `X`, write `V_D`
for the translate `D + V` and `𝓛_D(V)` for the set of divisors `Δ = D + B` with `B ∈ V` effective
and `(X, Δ)` log canonical.

Let `π : X ⟶ U` be a morphism of normal projective varieties, `V` a rational affine subspace of
the `ℝ`-divisors on `X`, `A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `(X, Δ₀)` a dlt pair
with `⌊Δ₀⌋ = S`, `G ≥ 0` an `ℝ`-divisor whose support contains no non-klt centre of `(X, Δ₀)` and
`T` finitely many triples on `X`. Then there are an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor
`A'`, general over `U` with respect to `T`, a rational affine subspace `V'` and an injective
rational affine map `L : V_{S+A} → V'_{S+A'}` such that

1. `L Δ ∼_{ℝ,U} Δ` for every `Δ ∈ V_{S+A}`, and `L Δ ∼_{ℚ,U} Δ` when `Δ` is a `ℚ`-divisor;
2. for `Δ ∈ 𝓛_{S+A}(V)`, `L Δ ∈ 𝓛_{S+A'}(V')`, `(X, L Δ)` is dlt and `⌊L Δ⌋ = S`;
3. for `Δ ∈ 𝓛_{S+A}(V)` there is `ε > 0` such that every `Θ` in the affine hull of
   `𝓛_{S+A'}(V')` with `‖Θ - L Δ‖ < ε` and `Supp Θ ⊆ Supp L Δ` lies in `𝓛_{S+A'}(V')`;
4. `Supp G ⊆ Supp L Δ` for `Δ ∈ 𝓛_{S+A}(V)`;
5. some `Δ'₀ ∈ 𝓛_{S+A'}(V')` has `(X, Δ'₀)` dlt with `⌊Δ'₀⌋ = S`.

## Main results

* `BCHM.IsDivisoriallyLogTerminal.exists_injOn_affineMap_logCanonicalBoundaries`: the divisor
  `A'`, the subspace `V'` and the map `L`.

## Implementation notes

The varieties are normal projective varieties over an algebraically closed field `k` of
characteristic zero, through their structure morphisms `sX`, `sU`, and `π` is a morphism over `k`;
[BCHM] works over `ℂ`. The sets `𝓛_{S+A}(V)` are `BCHM.logCanonicalBoundaries`, taken with a
fixed canonical divisor `K` of `X` of dimension `n`, and the translates `V_{S+A}` are the pointwise
translates `(S + A) +ᵥ V`.

The map `L` is an `ℝ`-affine endomorphism of the space of `ℝ`-divisors; only its restriction to
`V_{S+A}` matters, and every affine map on `V_{S+A}` extends to the whole space. That `L` is
*rational* is stated as: it maps the `ℚ`-divisors of `V_{S+A}` to `ℚ`-divisors. The norm
`‖Θ - L Δ‖` is the maximum of the absolute values of the coefficients; on the finite-dimensional
affine hull of `𝓛_{S+A'}(V')` all norms are equivalent. Supports are `Mori.DivisorWithCoeffs.supp`.

The divisor `S` is given as `⌊Δ₀⌋`; that it is a sum of distinct prime divisors follows from `Δ₀`
being a boundary. The rationality of `L` also follows from `L Δ ∼_{ℚ,U} Δ` for `ℚ`-divisors `Δ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], Lemma 3.7.4
-/

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

universe u

section LogResolutionAux

open TopologicalSpace

namespace MMP.Intersection

open MMP.Mori MMP.Resolution

/-- A partial isomorphism representing the rational map of `f` agrees with `f` on its source. -/
private theorem source_ι_comp_eq_of_toRationalMap_eq' {X Y : Scheme.{u}} [IsReduced Y]
    [IsSeparated (X ↘ ⊤_ Scheme)] (f : Y ⟶ X) (e : Y.PartialIso X)
    (he : e.toRationalMap = f.toRationalMap) : e.source.ι ≫ f = e.iso.hom ≫ e.target.ι :=
  ((Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)).mp
    (Scheme.PartialMap.toRationalMap_eq_iff.mp he)).symm

/-- A representative `g` of the inverse of a birational morphism `f` is a section of `f` on its
domain. -/
private theorem apply_hom_eq_of_isInverse' {X Y : Scheme.{u}} [IsReduced Y] [IsReduced X]
    [IsSeparated (X ↘ ⊤_ Scheme)] (f : Y ⟶ X) (e : Y.PartialIso X)
    (he : e.toRationalMap = f.toRationalMap) (g' : X.PartialMap Y)
    (hg' : g'.toRationalMap = e.symm.toRationalMap) {x : X} (hx : x ∈ g'.domain) :
    f (g'.hom ⟨x, hx⟩) = x := by
  have h1 : (g'.compHom f).toRationalMap = (Scheme.PartialMap.id X).toRationalMap := by
    rw [Scheme.RationalMap.compHom_toRationalMap, hg', ← Scheme.RationalMap.compHom_toRationalMap,
      Scheme.PartialMap.toRationalMap_eq_iff,
      Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated (S := ⊤_ Scheme)]
    change e.iso.inv ≫ e.source.ι ≫ f = e.target.ι ≫ 𝟙 X
    rw [source_ι_comp_eq_of_toRationalMap_eq' f e he, Iso.inv_hom_id_assoc, Category.comp_id]
  have h2 := MMP.Positivity.PartialMap.hom_apply_eq_of_toRationalMap_eq
    (g := g'.compHom f) (g' := Scheme.PartialMap.id X) h1 hx trivial
  change (g'.hom ≫ f) ⟨x, hx⟩ = (X.topIso.hom ≫ 𝟙 X) ⟨x, trivial⟩ at h2
  refine (Scheme.Hom.comp_apply _ _ _).symm.trans (h2.trans ?_)
  rw [Category.comp_id, Scheme.topIso_hom]
  rfl

/-- A prime divisor with a nonzero coefficient in the linear extension of a partial map `φ` is the
image of a prime divisor in the support. -/
private theorem exists_mem_support_of_mapPrimeDivisors_ne_zero' {X Y : Scheme.{u}} {R : Type*}
    [AddCommMonoid R] {φ : MMP.Mori.PrimeDivisor X → Option (MMP.Mori.PrimeDivisor Y)}
    {D : DivisorWithCoeffs R X} {P : MMP.Mori.PrimeDivisor Y}
    (h : DivisorWithCoeffs.mapPrimeDivisors φ D P ≠ 0) : ∃ Γ ∈ D.support, φ Γ = some P := by
  classical
  by_contra hne
  push Not at hne
  refine h ?_
  conv_lhs => rw [← Finsupp.sum_single D]
  rw [Finsupp.sum, map_sum, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun Γ hΓ => ?_
  rw [DivisorWithCoeffs.mapPrimeDivisors_single]
  rcases hφ : φ Γ with _ | P'
  · rfl
  · have hP' : P' ≠ P := fun he => hne Γ hΓ (by rw [hφ, he])
    exact Finsupp.single_eq_of_ne' hP'

/-- The strict transform of a component `Γ` of `D` under a birational morphism `f` lies over
`Γ`: a prime divisor in the support of `f⁻¹_* D` lies in `f⁻¹(Supp D)`. -/
private theorem support_subset_preimage_of_birationalInverseTransform_ne_zero' {X Y : Scheme.{u}}
    [IsReduced Y] [IsReduced X] [IsSeparated (X ↘ ⊤_ Scheme)] [IsSeparated (Y ↘ ⊤_ Scheme)]
    {R : Type*} [AddCommMonoid R] (f : Y ⟶ X) (hf : IsBirationalMorphism f)
    {D : DivisorWithCoeffs R X} {P : MMP.Mori.PrimeDivisor Y}
    (h : (MMP.Flips.birationalInverseTransform f hf D).coeff P ≠ 0) :
    ∃ Γ ∈ D.support, (P.support : Set Y) ⊆ f ⁻¹' (Γ.support : Set X) := by
  obtain ⟨Γ, hΓ, hΓP⟩ := exists_mem_support_of_mapPrimeDivisors_ne_zero' h
  refine ⟨Γ, hΓ, ?_⟩
  obtain ⟨e, he, he'⟩ := hf.isInverse_inverse
  have hle : RationalMap.transform (RationalMap.IsBirational.inverse hf) Γ.idealSheaf.support ≤
      ⟨f ⁻¹' (Γ.idealSheaf.support : Set X),
        Γ.idealSheaf.support.isClosed.preimage f.continuous⟩ := by
    refine RationalMap.transform_le_iff.mpr fun g hg => ?_
    rintro _ ⟨q, hq, rfl⟩
    change f (g.hom ⟨q.1, q.2⟩) ∈ (Γ.idealSheaf.support : Set X)
    rw [apply_hom_eq_of_isInverse' f e he g (hg.trans he'.symm) q.2]
    exact hq
  rwa [RationalMap.support_transformPrimeDivisor hΓP]

/-- A scheme separated over a separated scheme is separated. -/
private lemma isSeparated_terminal_from_of_isSeparated' {X S : Scheme.{u}} (s : X ⟶ S)
    [IsSeparated s] [IsSeparated (S ↘ ⊤_ Scheme)] : IsSeparated (X ↘ ⊤_ Scheme) := by
  rw [show (X ↘ ⊤_ Scheme) = s ≫ (S ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
  infer_instance

/-- A resolution which is snc along `Ex(f) ∪ f⁻¹(⋃_{Γ ∈ S} Γ)` is a log resolution of every
boundary `D` supported on the components `S`. -/
private theorem isLogResolution_of_isSNCClosedSubset_rdivisor {k : Type u} [Field k]
    [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [LocallyOfFiniteType sX] {n : ℕ} (hn : topologicalKrullDim X = n) {D : RDivisor X}
    (S : Finset (MMP.Mori.PrimeDivisor X)) (hDS : D.support ⊆ S)
    (hlv : MMP.Flips.IsLogVariety k sX D) {Y : Scheme.{u}} {f : Y ⟶ X}
    (hres : IsResolutionOfVariety sX f)
    (hsnc : IsSNCClosedSubset (f ≫ sX) ((exceptionalSet f : Set Y) ∪
      f ⁻¹' (S.sup fun E => (E.idealSheaf.support : Set X)))) :
    MMP.Flips.IsLogResolution sX D f := by
  classical
  have hf : IsBirationalMorphism f := hres.isBirationalMorphism
  have : IsSeparated sX := hres.isVariety.toIsSeparated
  have := isSeparated_terminal_from_of_isSeparated' sX
  have := hres.isVariety_source
  have : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (k := k) (f := f ≫ sX)
  have := isSeparated_terminal_from_of_isSeparated' (f ≫ sX)
  set T := MMP.Flips.birationalInverseTransform f hf D
  have hsub : ∀ P, T.coeff P ≠ 0 ∨ MMP.Flips.IsExceptionalPrimeDivisor sX f P →
      (P.support : Set Y) ⊆ (exceptionalSet f : Set Y) ∪
        f ⁻¹' (S.sup fun E => (E.idealSheaf.support : Set X)) := by
    rintro P (hP | ⟨hY, hf', hp, hEx⟩)
    · obtain ⟨Γ, hΓ, hPΓ⟩ :=
        support_subset_preimage_of_birationalInverseTransform_ne_zero' f hf hP
      exact hPΓ.trans fun y hy => Or.inr <|
        (Finset.le_sup (f := fun E : MMP.Mori.PrimeDivisor X => (E.idealSheaf.support : Set X))
          (hDS hΓ)) hy
    · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      refine closure_minimal (Set.singleton_subset_iff.mpr (Or.inl ?_)) hsnc.1
      rw [SetLike.mem_coe, mem_exceptionalSet]
      exact fun hV => not_isExceptional_of_mem_biregularLocus hn
        (MMP.Flips.ProperDivisorOver.mk ⟨Y, f, hY, hf', P⟩ hp) hV hEx
  have hSfin : {P | T.coeff P ≠ 0 ∨ MMP.Flips.IsExceptionalPrimeDivisor sX f P}.Finite :=
    (finite_setOf_support_subset hsnc).subset hsub
  have : Smooth (f ≫ sX) := MMP.Threefold.Resolution.smooth_of_isSmoothScheme hres.isSmoothScheme
  have hGsnc := isSNC_reducedDivisorOf_of_mem_componentsOf
    (exists_isRegularSystemOfParameters_of_smooth (f ≫ sX)) hsnc hSfin.toFinset
    fun P hP => support_mem_componentsOf hsnc P (hsub P (hSfin.mem_toFinset.mp hP))
  refine ⟨hlv, hres.isVariety_source, hres.isSmoothScheme, hres.isProjective.isProper, hf,
    reducedDivisorOf hSfin.toFinset, fun P => ?_, fun P => ?_, fun P => ?_, hGsnc.1,
    fun p _ => hGsnc.2 p⟩
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs with h
    · exact iff_of_true rfl (hSfin.mem_toFinset.mp h)
    · exact iff_of_false (by decide) (h ∘ hSfin.mem_toFinset.mpr)
  · rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp

/-- If the reduced divisor on the components of the restriction `Δ|_U` is snc, the preimage of
`Supp Δ` in `U` is an snc closed subset of `U`. -/
private theorem isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf' {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (U : X.Opens) (Δ : RDivisor X)
    (h : (reducedDivisorOf (Δ.restrictOpen U).support).IsSNC (U.ι ≫ sX)) :
    IsSNCClosedSubset (U.ι ≫ sX)
      (U.ι ⁻¹' (Δ.support.sup fun E => (E.idealSheaf.support : Set X))) := by
  classical
  have hS := MMP.Fourfold.SNCWeight.PrimeDivisorUnion.isSNCClosedSubset_of_isSNC _ h
  rw [MMP.Intersection.support_reducedDivisorOf] at hS
  convert hS using 1
  ext x
  simp only [Set.mem_preimage, Finset.sup_set_eq_biUnion, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨E, hE, hxE⟩
    obtain ⟨F, rfl⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι E x hxE
    refine ⟨F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mp hxE⟩
    rwa [Finsupp.mem_support_iff] at hE ⊢
  · rintro ⟨F, hF, hxF⟩
    refine ⟨OpenWeilRestriction.primeDivisorMap U.ι F, ?_,
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι F x).mpr hxF⟩
    rwa [Finsupp.mem_support_iff] at hF ⊢

end MMP.Intersection

end LogResolutionAux

namespace MMP.BCHM

open MMP.Mori MMP.Flips

namespace LinDlt

variable {X : Scheme.{u}}

private theorem toR_smul (q : ℚ) (D : QDivisor X) :
    QDivisor.toRDivisor (q • D) = (q : ℝ) • QDivisor.toRDivisor D := by
  ext P
  show (((q • D) P : ℚ) : ℝ) = (q : ℝ) * ((D P : ℚ) : ℝ)
  simp

private theorem toR_apply (D : QDivisor X) (P : Mori.PrimeDivisor X) :
    (QDivisor.toRDivisor D) P = ((D P : ℚ) : ℝ) := QDivisor.coeff_toRDivisor _ _

/-- Dual functionals for rational points of a finite coordinate space. -/
private theorem exists_dual_rat {d : ℕ} (𝒬 : Finset (Mori.PrimeDivisor X))
    (Δ : Fin (d + 1) → QDivisor X)
    (hsupp : ∀ j P, P ∉ 𝒬 → Δ j P = 0)
    (hind : AffineIndependent ℝ (fun j => QDivisor.toRDivisor (Δ j))) :
    ∃ (a : Fin (d + 1) → 𝒬 → ℚ) (b : Fin (d + 1) → ℚ), ∀ i j,
      ∑ P : 𝒬, a i P * Δ j P.1 + b i = if i = j then 1 else 0 := by
  classical
  let v : Fin (d + 1) → ((𝒬 → ℚ) × ℚ) := fun j => (fun P => Δ j P.1, 1)
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∀ P : 𝒬, ∑ j, c j * Δ j P.1 = 0 := by
      intro P
      simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, v, Prod.fst_zero, Pi.zero_apply] using
        congrArg (fun x => x.1 P) hc
    have h2 : ∑ j, c j = 0 := by
      simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, v,
        mul_one, Prod.snd_zero] using congrArg (fun x => x.2) hc
    rw [affineIndependent_iff_of_fintype] at hind
    have := hind (fun j => (c j : ℝ)) (by exact_mod_cast h2) (by
      rw [Finset.weightedVSub_eq_linear_combination _ (by exact_mod_cast h2)]
      refine Finsupp.ext fun P => ?_
      simp only [Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero,
        Pi.zero_apply, toR_apply]
      by_cases hP : P ∈ 𝒬
      · have := h1 ⟨P, hP⟩
        exact_mod_cast this
      · simp [hsupp _ _ hP])
    intro j
    exact_mod_cast this j
  let T : (Fin (d + 1) → ℚ) →ₗ[ℚ] ((𝒬 → ℚ) × ℚ) := Fintype.linearCombination ℚ v
  have hT : Function.Injective T := hli.fintypeLinearCombination_injective
  obtain ⟨Lq, hLq⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.2 hT)
  refine ⟨fun i P => Lq (Pi.single P 1, 0) i, fun i => Lq (0, 1) i, fun i j => ?_⟩
  have hj : Lq (T (Pi.single j 1)) = Pi.single j 1 := by
    have := congrArg (fun f => f (Pi.single j 1)) hLq
    simpa using this
  have hTj : T (Pi.single j 1) = v j := by simp [T]
  rw [hTj] at hj
  have := congrArg (fun f => f i) hj
  simp only [Pi.single_apply] at this
  rw [← this]
  have hv : v j = ∑ P : 𝒬, Δ j P.1 • ((Pi.single P 1 : 𝒬 → ℚ), (0 : ℚ)) +
      (1 : ℚ) • ((0 : 𝒬 → ℚ), (1 : ℚ)) := by
    refine Prod.ext ?_ ?_
    · ext P
      simp [v, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [v, Prod.snd_sum]
  rw [hv, map_add, map_sum, map_smul]
  simp only [map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul]
  have e : ∀ x : 𝒬, Δ j x.1 * Lq (Pi.single x 1, 0) i = Lq (Pi.single x 1, 0) i * Δ j x.1 :=
    fun x => mul_comm _ _
  rw [Finset.sum_congr rfl (fun x _ => e x)]

/-- Dual functionals which in addition sum to the constant function `1`. -/
private theorem exists_dual_rat' {d : ℕ} (𝒬 : Finset (Mori.PrimeDivisor X))
    (Δ : Fin (d + 1) → QDivisor X)
    (hsupp : ∀ j P, P ∉ 𝒬 → Δ j P = 0)
    (hind : AffineIndependent ℝ (fun j => QDivisor.toRDivisor (Δ j))) :
    ∃ (a : Fin (d + 1) → 𝒬 → ℚ) (b : Fin (d + 1) → ℚ),
      (∀ i j, ∑ P : 𝒬, a i P * Δ j P.1 + b i = if i = j then 1 else 0) ∧
      (∀ P, ∑ i, a i P = 0) ∧ ∑ i, b i = 1 := by
  classical
  obtain ⟨a0, b0, h0⟩ := exists_dual_rat 𝒬 Δ hsupp hind
  refine ⟨Fin.cons (fun P => -∑ l : Fin d, a0 l.succ P) (fun l => a0 l.succ),
    Fin.cons (1 - ∑ l : Fin d, b0 l.succ) (fun l => b0 l.succ), ?_, ?_, ?_⟩
  · intro i j
    refine Fin.cases ?_ (fun l => ?_) i
    · simp only [Fin.cons_zero]
      have h1 : ∀ l : Fin d, ∑ P : 𝒬, a0 l.succ P * Δ j P.1 + b0 l.succ =
          if l.succ = j then 1 else 0 := fun l => h0 l.succ j
      have h2 : ∑ P : 𝒬, (-∑ l : Fin d, a0 l.succ P) * Δ j P.1 + (1 - ∑ l : Fin d, b0 l.succ) =
          1 - ∑ l : Fin d, (∑ P : 𝒬, a0 l.succ P * Δ j P.1 + b0 l.succ) := by
        simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        ring
      rw [h2, Finset.sum_congr rfl (fun l _ => h1 l)]
      refine Fin.cases ?_ (fun l' => ?_) j
      · simp
      · simp [Fin.succ_ne_zero, Finset.sum_ite_eq, Fin.succ_inj, (Fin.succ_ne_zero l').symm]
    · simpa using h0 l.succ j
  · intro P
    rw [Fin.sum_univ_succ]
    simp
  · rw [Fin.sum_univ_succ]
    simp

/-- The real affine function on `ℝ`-divisors with rational coefficients `a` on `𝒬`. -/
private noncomputable def affFun (𝒬 : Finset (Mori.PrimeDivisor X)) (a : 𝒬 → ℚ) (b : ℚ) :
    RDivisor X →ᵃ[ℝ] ℝ where
  toFun D := ∑ P : 𝒬, (a P : ℝ) * D P.1 + b
  linear := ∑ P : 𝒬, (a P : ℝ) • Finsupp.lapply P.1
  map_vadd' := by
    intro D v
    simp [Finset.sum_add_distrib, mul_add, add_assoc, add_left_comm, add_comm]

private theorem affFun_apply (𝒬 : Finset (Mori.PrimeDivisor X)) (a : 𝒬 → ℚ) (b : ℚ)
    (D : RDivisor X) : affFun 𝒬 a b D = ∑ P : 𝒬, (a P : ℝ) * D P.1 + b := rfl

private theorem affFun_rat (𝒬 : Finset (Mori.PrimeDivisor X)) (a : 𝒬 → ℚ) (b : ℚ)
    (Q : QDivisor X) : ∃ q : ℚ, affFun 𝒬 a b (QDivisor.toRDivisor Q) = q := by
  refine ⟨∑ P : 𝒬, a P * Q P.1 + b, ?_⟩
  rw [affFun_apply]
  push_cast
  simp [toR_apply]

private theorem affFun_bary {m : ℕ} (𝒬 : Finset (Mori.PrimeDivisor X)) (a : Fin m → 𝒬 → ℚ)
    (b : Fin m → ℚ) (c : Fin m → QDivisor X)
    (hdual : ∀ i j, ∑ P : 𝒬, a i P * c j P.1 + b i = if i = j then 1 else 0)
    (w : Fin m → ℝ) (hw : ∑ j, w j = 1) (i : Fin m) :
    affFun 𝒬 (a i) (b i) (∑ j, w j • QDivisor.toRDivisor (c j)) = w i := by
  classical
  rw [affFun_apply]
  have h1 : ∀ P : 𝒬, (∑ j, w j • QDivisor.toRDivisor (c j)) P.1 =
      ∑ j, w j * ((c j P.1 : ℚ) : ℝ) := fun P => by
    simp [Finsupp.finset_sum_apply, toR_apply]
  simp only [h1]
  have h2 : ∀ j, ∑ P : 𝒬, (a i P : ℝ) * ((c j P.1 : ℚ) : ℝ) + (b i : ℝ) =
      if i = j then 1 else 0 := fun j => by
    by_cases hij : i = j
    · rw [if_pos hij]
      have h0 := hdual i j
      rw [if_pos hij] at h0
      have h3 : ((∑ P : 𝒬, a i P * c j P.1 + b i : ℚ) : ℝ) = ((1 : ℚ) : ℝ) := by rw [h0]
      push_cast at h3
      exact h3
    · rw [if_neg hij]
      have h0 := hdual i j
      rw [if_neg hij] at h0
      have h3 : ((∑ P : 𝒬, a i P * c j P.1 + b i : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by rw [h0]
      push_cast at h3
      exact h3
  have h4 : ∑ P : 𝒬, (a i P : ℝ) * ∑ j, w j * ((c j P.1 : ℚ) : ℝ) =
      ∑ j, w j * ∑ P : 𝒬, (a i P : ℝ) * ((c j P.1 : ℚ) : ℝ) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P _ => by ring
  rw [h4]
  have h5 : ∀ j, ∑ P : 𝒬, (a i P : ℝ) * ((c j P.1 : ℚ) : ℝ) =
      (if i = j then 1 else 0) - (b i : ℝ) := fun j => by linarith [h2 j]
  simp only [h5, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

/-- The affine map `Δ ↦ Δ + ∑ mᵢ(Δ) αᵢ + γ`. -/
private noncomputable def mkL {ι : Type*} [Fintype ι] (m : ι → (RDivisor X →ᵃ[ℝ] ℝ))
    (α : ι → RDivisor X) (γ : RDivisor X) : RDivisor X →ᵃ[ℝ] RDivisor X where
  toFun D := D + ∑ i, m i D • α i + γ
  linear := LinearMap.id + ∑ i, (m i).linear.smulRight (α i)
  map_vadd' := by
    intro D v
    have h1 : ∀ i, m i (v +ᵥ D) = (m i).linear v + m i D := fun i => by
      rw [AffineMap.map_vadd]; rfl
    show (v +ᵥ D) + ∑ i, m i (v +ᵥ D) • α i + γ = _
    simp only [h1]
    simp only [vadd_eq_add, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.sum_apply, LinearMap.smulRight_apply, add_smul, Finset.sum_add_distrib]
    abel

private theorem mkL_apply {ι : Type*} [Fintype ι] (m : ι → (RDivisor X →ᵃ[ℝ] ℝ))
    (α : ι → RDivisor X) (γ : RDivisor X) (D : RDivisor X) :
    mkL m α γ D = D + ∑ i, m i D • α i + γ := rfl

private theorem mkL_sub {ι : Type*} [Fintype ι] (m : ι → (RDivisor X →ᵃ[ℝ] ℝ))
    (α : ι → RDivisor X) (γ : RDivisor X) (D : RDivisor X) :
    mkL m α γ D - D = ∑ i, m i D • α i + γ := by
  rw [mkL_apply]; abel

private theorem mkL_rat {ι : Type*} [Fintype ι] (m : ι → (RDivisor X →ᵃ[ℝ] ℝ))
    (α : ι → QDivisor X) (γ : QDivisor X)
    (hm : ∀ i (Q : QDivisor X), ∃ q : ℚ, m i (QDivisor.toRDivisor Q) = q) (Q : QDivisor X) :
    ∃ Q' : QDivisor X, mkL m (fun i => QDivisor.toRDivisor (α i)) (QDivisor.toRDivisor γ)
      (QDivisor.toRDivisor Q) = QDivisor.toRDivisor Q' := by
  choose q hq using fun i => hm i Q
  refine ⟨Q + ∑ i, q i • α i + γ, ?_⟩
  rw [mkL_apply]
  simp only [hq, map_add, map_sum, toR_smul]

/-- **Injectivity of the affine map.** If `μ` are affine functions with `∑ μᵢ = 1` and
`μᵢ(cⱼ) = δᵢⱼ`, and the divisors `Aᵢ` have no components in the finite set outside of which all
the other divisors vanish, then `Δ ↦ Δ + ∑ μᵢ(Δ)(Aᵢ − Mᵢ) + γ`, `Mᵢ = a Ar + ε (cᵢ − Δr)`, `ε ≠ 1`,
is injective on divisors supported in that set. -/
private theorem inj_aux {m : ℕ} (cR : Fin m → RDivisor X) (μ : Fin m → (RDivisor X →ᵃ[ℝ] ℝ))
    (hsum : ∀ D, ∑ i, μ i D = 1) (hdual : ∀ i j, μ i (cR j) = if i = j then 1 else 0)
    (AA M : Fin m → RDivisor X) (a ε : ℝ) (Ar Δr γ : RDivisor X)
    (hM : ∀ i, M i = a • Ar + ε • (cR i - Δr)) (Q : Set (Mori.PrimeDivisor X))
    (hAQ : ∀ i, ∀ P ∈ Q, AA i P = 0) (hcQ : ∀ i, ∀ P ∉ Q, cR i P = 0)
    (hArQ : ∀ P ∉ Q, Ar P = 0) (hΔrQ : ∀ P ∉ Q, Δr P = 0) (hε : ε ≠ 1)
    {Δ Δ' : RDivisor X} (hΔ : ∀ P ∉ Q, Δ P = 0) (hΔ' : ∀ P ∉ Q, Δ' P = 0)
    (h : mkL μ (fun i => AA i - M i) γ Δ = mkL μ (fun i => AA i - M i) γ Δ') : Δ = Δ' := by
  classical
  set t : Fin m → ℝ := fun i => μ i Δ - μ i Δ' with ht
  have h1 : (Δ - Δ') + ∑ i, t i • (AA i - M i) = 0 := by
    rw [mkL_apply, mkL_apply] at h
    have : ∑ i, μ i Δ • (AA i - M i) - ∑ i, μ i Δ' • (AA i - M i) =
        ∑ i, t i • (AA i - M i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ - _ = (μ i Δ - μ i Δ') • _
      rw [sub_smul]
    rw [← this]
    have h2 := sub_eq_zero.2 h
    rw [← h2]
    abel
  have hts : ∑ i, t i = 0 := by
    simp only [ht, Finset.sum_sub_distrib, hsum, sub_self]
  have hMsum : ∑ i, t i • M i = ε • ∑ i, t i • cR i := by
    have e : ∀ i, t i • M i = (t i * a) • Ar + ((t i * ε) • cR i - (t i * ε) • Δr) := fun i => by
      rw [hM]; simp only [smul_add, smul_sub, smul_smul]
    have h1' : ∑ i, (t i * a) • Ar = 0 := by
      rw [← Finset.sum_smul, ← Finset.sum_mul, hts, zero_mul, zero_smul]
    have h2' : ∑ i, (t i * ε) • Δr = 0 := by
      rw [← Finset.sum_smul, ← Finset.sum_mul, hts, zero_mul, zero_smul]
    have h3' : ∑ i, (t i * ε) • cR i = ε • ∑ i, t i • cR i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_comm]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1', h2', h3', zero_add,
      sub_zero]
  have hAA : ∑ i, t i • AA i = 0 := by
    refine Finsupp.ext fun P => ?_
    by_cases hP : P ∈ Q
    · simp [Finsupp.finset_sum_apply, hAQ _ P hP]
    · have h0 := congrArg (fun D : RDivisor X => D P) h1
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finset_sum_apply,
        Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply, hΔ P hP, hΔ' P hP,
        sub_self, zero_add, mul_sub, Finset.sum_sub_distrib] at h0
      have hMP : ∀ i, M i P = 0 := fun i => by
        rw [hM, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.sub_apply,
          hArQ P hP, hcQ i P hP, hΔrQ P hP]; simp
      simp only [hMP, mul_zero, Finset.sum_const_zero, sub_zero] at h0
      simpa [Finsupp.finset_sum_apply] using h0
  have hv : Δ - Δ' = ε • ∑ i, t i • cR i := by
    have : Δ - Δ' = ∑ i, t i • M i - ∑ i, t i • AA i := by
      have h3 := h1
      simp only [smul_sub, Finset.sum_sub_distrib] at h3
      have h4 := eq_neg_of_add_eq_zero_left h3
      rw [h4]
      abel
    rw [this, hAA, hMsum, sub_zero]
  have hlin : ∀ (f : RDivisor X →ᵃ[ℝ] ℝ) (x : RDivisor X), f x = f.linear x + f 0 := fun f x => by
    simpa using f.map_vadd 0 x
  have hq : ∀ i, (μ i).linear (∑ j, t j • cR j) = t i := by
    intro i
    have h2 : ∑ j, t j * μ i (cR j) = (μ i).linear (∑ j, t j • cR j) + (∑ j, t j) * μ i 0 := by
      have e : ∀ j, μ i (cR j) = (μ i).linear (cR j) + μ i 0 := fun j => hlin _ _
      simp only [e, map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
    rw [hts, zero_mul, add_zero] at h2
    rw [← h2]
    simp [hdual, Finset.sum_ite_eq]
  have hti : ∀ i, t i = ε * t i := by
    intro i
    have : t i = (μ i).linear (Δ - Δ') := by
      have := (μ i).linearMap_vsub Δ Δ'
      simpa [ht] using this.symm
    exact this.trans (by rw [hv, map_smul, hq, smul_eq_mul])
  have ht0 : ∀ i, t i = 0 := fun i => by
    have := hti i
    have h3 : (1 - ε) * t i = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (sub_eq_zero.1 h4).symm hε
    · exact h4
  have : Δ - Δ' = 0 := by
    have := h1
    simp only [ht0, zero_smul, Finset.sum_const_zero, add_zero] at this
    exact this
  exact sub_eq_zero.1 this

/-- A rational affine subspace is (the carrier of) an affine subspace. -/
private theorem exists_affineSubspace_of_isRational {V : Set (RDivisor X)}
    (hV : RDivisor.IsRationalAffineSubspace V) :
    ∃ W : AffineSubspace ℝ (RDivisor X), (W : Set (RDivisor X)) = V := by
  obtain ⟨p, D₀, D, rfl⟩ := hV
  refine ⟨AffineSubspace.mk' (QDivisor.toRDivisor D₀)
    (Submodule.span ℝ (Set.range fun i => QDivisor.toRDivisor (D i))), ?_⟩
  ext x
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_range,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by rw [hc]; abel⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

/-- The image of a rational affine subspace under an affine map preserving rational divisors,
together with one more rational point, lies in a rational affine subspace. -/
private theorem exists_rational_image {V : Set (RDivisor X)}
    (hV : RDivisor.IsRationalAffineSubspace V) (L : RDivisor X →ᵃ[ℝ] RDivisor X)
    (hL : ∀ Q : QDivisor X, ∃ Q' : QDivisor X,
      L (QDivisor.toRDivisor Q) = QDivisor.toRDivisor Q')
    (P0 c q : QDivisor X) (Zs : Set (Mori.PrimeDivisor X))
    (hZsV : ∀ P ∈ Zs, ∀ B ∈ V, B P = 0) (hZs0 : ∀ P ∈ Zs, P0 P = 0)
    (hZsq : ∀ P ∈ Zs, q P = 0)
    (hLP : ∀ P ∈ Zs, ∀ Q : QDivisor X, Q P = 0 →
      L (QDivisor.toRDivisor Q) P = (QDivisor.toRDivisor c) P) :
    ∃ V' : Set (RDivisor X), RDivisor.IsRationalAffineSubspace V' ∧
      (∀ Δ ∈ QDivisor.toRDivisor P0 +ᵥ V, L Δ - QDivisor.toRDivisor c ∈ V') ∧
      QDivisor.toRDivisor q ∈ V' ∧ ∀ P ∈ Zs, ∀ B ∈ V', B P = 0 := by
  classical
  obtain ⟨p, D₀, D, rfl⟩ := hV
  have hlin : ∀ x, L.linear x = L x - L 0 := fun x => by
    simpa using L.linearMap_vsub x 0
  obtain ⟨z, hz⟩ := hL 0
  have hz' : L 0 = QDivisor.toRDivisor z := by simpa using hz
  choose e he using fun Q : QDivisor X => hL Q
  have hlinQ : ∀ Q : QDivisor X,
      L.linear (QDivisor.toRDivisor Q) = QDivisor.toRDivisor (e Q - z) := by
    intro Q
    rw [hlin, he, hz', map_sub]
  set b : QDivisor X := e (P0 + D₀) - c with hb
  refine ⟨Set.range fun t : Fin (p + 1) → ℝ =>
      QDivisor.toRDivisor b + ∑ i, t i • QDivisor.toRDivisor
        (Fin.snoc (α := fun _ => QDivisor X) (fun i => e (D i) - z) (q - b) i),
    ⟨p + 1, b, Fin.snoc (α := fun _ => QDivisor X) (fun i => e (D i) - z) (q - b), rfl⟩, ?_, ?_,
    ?_⟩
  rotate_left 2
  · rintro P hP B ⟨t, rfl⟩
    have hD₀P : QDivisor.toRDivisor D₀ P = 0 := hZsV P hP _ ⟨0, by simp⟩
    have hDiP : ∀ i, QDivisor.toRDivisor (D i) P = 0 := fun i => by
      have h1 := hZsV P hP _ ⟨Pi.single i 1, rfl⟩
      simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
        Pi.single_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h1
      rw [hD₀P, zero_add] at h1
      exact h1
    have hQ0 : ∀ Q : QDivisor X, Q P = 0 → (QDivisor.toRDivisor (e Q)) P =
        (QDivisor.toRDivisor c) P := fun Q hQ => by rw [← he]; exact hLP P hP Q hQ
    have hbP : (QDivisor.toRDivisor b) P = 0 := by
      rw [hb, map_sub, Finsupp.sub_apply, hQ0 (P0 + D₀) (by
        have := hZs0 P hP
        have h2 : D₀ P = 0 := by
          have := hD₀P
          rw [LinDlt.toR_apply] at this
          exact_mod_cast this
        simp [this, h2]), sub_self]
    have hzP : (QDivisor.toRDivisor z) P = (QDivisor.toRDivisor c) P := by
      have := hLP P hP 0 (by simp)
      rw [map_zero] at this
      rw [← hz']
      simpa using this
    show (QDivisor.toRDivisor b + ∑ i, t i • QDivisor.toRDivisor
      (Fin.snoc (α := fun _ => QDivisor X) (fun i => e (D i) - z) (q - b) i)) P = 0
    rw [Fin.sum_univ_castSucc]
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      Fin.snoc_castSucc, Fin.snoc_last, map_sub, Finsupp.sub_apply, smul_eq_mul]
    rw [hbP]
    have h3 : ∀ i : Fin p, (QDivisor.toRDivisor (e (D i))) P - (QDivisor.toRDivisor z) P = 0 :=
      fun i => by
        rw [hQ0 (D i) (by
          have := hDiP i
          rw [LinDlt.toR_apply] at this
          exact_mod_cast this), hzP, sub_self]
    have h4 : (QDivisor.toRDivisor q) P = 0 := by
      rw [LinDlt.toR_apply, hZsq P hP]; simp
    simp [h3, h4, hbP]
  · rintro Δ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨Fin.snoc (α := fun _ => ℝ) t 0, ?_⟩
    beta_reduce
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero, vadd_eq_add]
    have h1 : QDivisor.toRDivisor P0 + (QDivisor.toRDivisor D₀ +
        ∑ i, t i • QDivisor.toRDivisor (D i)) =
        (∑ i, t i • QDivisor.toRDivisor (D i)) + QDivisor.toRDivisor (P0 + D₀) := by
      rw [map_add]; abel
    rw [h1]
    have h2 : L ((∑ i, t i • QDivisor.toRDivisor (D i)) + QDivisor.toRDivisor (P0 + D₀)) =
        L.linear (∑ i, t i • QDivisor.toRDivisor (D i)) + L (QDivisor.toRDivisor (P0 + D₀)) := by
      have := L.map_vadd (QDivisor.toRDivisor (P0 + D₀)) (∑ i, t i • QDivisor.toRDivisor (D i))
      simpa using this
    rw [h2, map_sum, he, hb]
    simp only [map_smul, hlinQ, map_sub]
    abel
  · refine ⟨Pi.single (Fin.last p) 1, ?_⟩
    beta_reduce
    rw [Fin.sum_univ_castSucc]
    simp [Fin.snoc_last, Pi.single_apply, Fin.castSucc_ne_last, map_sub]

/-- A general family consists of effective `ℚ`-Cartier relatively ample `ℚ`-divisors, vanishing
along `G_j`. -/
private theorem IsGeneralAmpleFamily.basic {k : Type u} [Field k] {U : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] {sX : X ⟶ Spec (.of k)} {π : X ⟶ U}
    {J : Type*} {T : J → LogResolutionTriple sX} {ι : Type*} [Fintype ι] {A : ι → QDivisor X}
    (h : IsGeneralAmpleFamily sX π T A) :
    (∀ i, (∀ P, 0 ≤ A i P) ∧ (A i).IsQCartier ∧ IsRelativelyAmple π (A i).toRDivisor ∧
      IsCartierCombination (QDivisor.toRDivisor (A i))) ∧
    ∀ j i P, (T j).G.coeff P ≠ 0 → A i P = 0 := by
  obtain ⟨n, H, hn, heff, hamp, hAeq, hj⟩ := h
  refine ⟨fun i => ?_, fun j i P hP => ?_⟩
  · have hq : (n i : ℚ) ≠ 0 := by
      have := hn i
      positivity
    have hcart : (H i).IsCartier := (hamp i).1
    refine ⟨fun P => ?_, ?_, ?_, ?_⟩
    · rw [hAeq i]
      have h0 : 0 ≤ (H i).coeff P := DivisorWithCoeffs.isEffective_iff_nonneg.1 (heff i) P
      simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor] at *
      change 0 ≤ ((n i : ℚ)⁻¹) * ((H i).coeff P : ℚ)
      positivity
    · rw [hAeq i]
      exact QDivisor.IsQCartier.qsmul (QDivisor.isQCartier_toQDivisor hcart) _
    · refine ⟨1, fun _ => ((n i : ℝ))⁻¹, fun _ => H i, le_rfl, fun _ => ?_, fun _ => hamp i, ?_⟩
      · have := hn i
        have : (0 : ℝ) < n i := by exact_mod_cast (by omega : 0 < n i)
        positivity
      · ext P
        rw [hAeq i]
        simp [QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor]
    · refine ⟨1, fun _ => ((n i : ℝ))⁻¹, fun _ => H i, fun _ => hcart, ?_⟩
      ext P
      rw [hAeq i]
      simp [QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor]
  · obtain ⟨hHG, -⟩ := hj j
    rw [hAeq i]
    have := hHG i P
    by_cases h : (H i).coeff P = 0
    · have h' : (Divisor.toQDivisor (H i)) P = 0 := by
        have := Divisor.coeff_toQDivisor (H i) P
        rw [h] at this
        exact this.trans (by simp)
      simp [h']
    · exact absurd (this h) hP

/-- A convex set which contains `Λ + s b` for small `s > 0`, for every admissible direction `b`,
contains a neighbourhood of `Λ` in the affine hull, among divisors supported in the support
of `Λ`. -/
private theorem exists_nhds_of_directions {Q : Set (RDivisor X)} (hQ : Convex ℝ Q)
    {Λ : RDivisor X} (hΛ : Λ ∈ Q)
    (hdir : ∀ b ∈ (affineSpan ℝ Q).direction, (∀ P, b P ≠ 0 → Λ P ≠ 0) →
      ∃ s : ℝ, 0 < s ∧ Λ + s • b ∈ Q) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Θ ∈ affineSpan ℝ Q, (∀ P, |Θ P - Λ P| < ε) →
      (∀ P, Θ P ≠ 0 → Λ P ≠ 0) → Θ ∈ Q := by
  classical
  set F : Finset (Mori.PrimeDivisor X) := Λ.support with hF
  let W : Submodule ℝ (RDivisor X) :=
    (affineSpan ℝ Q).direction ⊓ Finsupp.supported ℝ ℝ (F : Set (Mori.PrimeDivisor X))
  let ρ : RDivisor X →ₗ[ℝ] (F → ℝ) := LinearMap.pi fun P => Finsupp.lapply P.1
  have hρ : ∀ x ∈ Finsupp.supported ℝ ℝ (F : Set (Mori.PrimeDivisor X)), ρ x = 0 → x = 0 := by
    intro x hx h0
    refine Finsupp.ext fun P => ?_
    by_cases hP : P ∈ F
    · have := congrFun h0 ⟨P, hP⟩
      simpa [ρ] using this
    · by_contra hne
      exact hP (hx (Finsupp.mem_support_iff.2 hne))
  have hinj : Function.Injective (ρ ∘ₗ W.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun w hw => Subtype.ext (hρ w.1 w.2.2 hw)
  haveI : FiniteDimensional ℝ W := Module.Finite.of_injective (ρ ∘ₗ W.subtype) hinj
  let bs := Module.finBasis ℝ W
  let r := Module.finrank ℝ W
  have hsupp : ∀ j, ∀ P, (bs j : RDivisor X) P ≠ 0 → Λ P ≠ 0 := by
    intro j P hP
    have h := (bs j).2.2 (Finsupp.mem_support_iff.2 hP)
    simpa [hF] using h
  have hstep : ∀ (j : Fin r) (σ : ℝ), σ = 1 ∨ σ = -1 → ∃ s : ℝ, 0 < s ∧ ∀ t, 0 ≤ t → t ≤ s →
      Λ + t • (σ • (bs j : RDivisor X)) ∈ Q := by
    intro j σ hσ
    have hmem : σ • (bs j : RDivisor X) ∈ (affineSpan ℝ Q).direction :=
      Submodule.smul_mem _ _ (bs j).2.1
    obtain ⟨s, hs, hsQ⟩ := hdir _ hmem (fun P hP => hsupp j P (by
      intro h0
      apply hP
      simp [h0]))
    refine ⟨s, hs, fun t ht0 hts => ?_⟩
    have hu0 : 0 ≤ t / s := div_nonneg ht0 hs.le
    have hu1 : t / s ≤ 1 := (div_le_one hs).2 hts
    have ht : t = (t / s) * s := (div_mul_cancel₀ t hs.ne').symm
    have := hQ hΛ hsQ (sub_nonneg.2 hu1) hu0 (by ring)
    convert this using 1
    generalize t / s = u at ht ⊢
    subst ht
    module
  choose s hs hsQ using fun (p : Fin r × Bool) => hstep p.1 (if p.2 then 1 else -1)
    (by cases p.2 <;> simp)
  obtain ⟨s₀, hs₀, hs₀le⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ p, s₀ ≤ s p := by
    have : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ ∀ p : Fin r × Bool, t ≤ s p := by
      refine (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ?_
      rw [Filter.eventually_all]
      intro p
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hs p))] with t ht using le_of_lt ht
    exact this.exists
  let T : (Fin r → ℝ) →ₗ[ℝ] (F → ℝ) := ρ ∘ₗ W.subtype ∘ₗ bs.equivFun.symm.toLinearMap
  have hT : Function.Injective T := hinj.comp (bs.equivFun.symm.injective)
  obtain ⟨Lq, hLq⟩ := LinearMap.exists_leftInverse_of_injective T (LinearMap.ker_eq_bot.2 hT)
  let Lc : (F → ℝ) →L[ℝ] (Fin r → ℝ) := LinearMap.toContinuousLinearMap Lq
  refine ⟨s₀ / ((‖Lc‖ + 1) * (r + 1)), by positivity, fun Θ hΘ hclose hsub => ?_⟩
  set ε := s₀ / ((‖Lc‖ + 1) * (r + 1)) with hε
  have hy : Θ - Λ ∈ W := by
    refine ⟨?_, ?_⟩
    · have := AffineSubspace.vsub_mem_direction hΘ (mem_affineSpan ℝ hΛ)
      simpa using this
    · intro P hP
      by_contra hPF
      have hΛP : Λ P = 0 := by
        by_contra h
        exact hPF (by simpa [hF] using h)
      have hΘP : Θ P = 0 := by
        by_contra h
        exact (hsub P h) hΛP
      apply (Finsupp.mem_support_iff.1 hP)
      simp [hΛP, hΘP]
  set c : Fin r → ℝ := bs.equivFun ⟨Θ - Λ, hy⟩ with hc
  have hTc : T c = ρ (Θ - Λ) := by
    simp [T, hc]
  have hcL : c = Lq (ρ (Θ - Λ)) := by
    have := congrArg (fun f => f c) hLq
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [hTc] at this
    exact this.symm
  have hρnorm : ‖ρ (Θ - Λ)‖ ≤ ε := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun P => ?_
    have := hclose P.1
    rw [Real.norm_eq_abs]
    simpa [ρ] using this.le
  have hcnorm : ∀ j, |c j| ≤ ‖Lc‖ * ε := by
    intro j
    have h1 : ‖c‖ ≤ ‖Lc‖ * ‖ρ (Θ - Λ)‖ := by
      rw [hcL]
      exact Lc.le_opNorm _
    have h2 := norm_le_pi_norm c j
    rw [Real.norm_eq_abs] at h2
    calc |c j| ≤ ‖c‖ := h2
      _ ≤ ‖Lc‖ * ‖ρ (Θ - Λ)‖ := h1
      _ ≤ ‖Lc‖ * ε := mul_le_mul_of_nonneg_left hρnorm (norm_nonneg _)
  have hsum : ∑ j, |c j| ≤ s₀ := by
    calc ∑ j, |c j| ≤ ∑ _j : Fin r, ‖Lc‖ * ε := Finset.sum_le_sum fun j _ => hcnorm j
      _ = r * (‖Lc‖ * ε) := by simp
      _ ≤ s₀ := by
        rw [hε]
        have h1 : (0 : ℝ) < (‖Lc‖ + 1) * (r + 1) := by positivity
        rw [← mul_div_assoc, mul_div_assoc', div_le_iff₀ h1]
        have : (r : ℝ) * ‖Lc‖ ≤ (‖Lc‖ + 1) * (r + 1) := by
          have := norm_nonneg Lc
          have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
          nlinarith
        nlinarith
  have hΘeq : Θ = Λ + ∑ j, c j • (bs j : RDivisor X) := by
    have h1 : (⟨Θ - Λ, hy⟩ : W) = ∑ j, c j • bs j := by
      rw [hc, bs.sum_equivFun]
    have h2 : Θ - Λ = ∑ j, c j • (bs j : RDivisor X) := by
      have := congrArg (fun w : W => (w : RDivisor X)) h1
      simpa using this
    rw [← h2]; abel
  let w : Option (Fin r) → ℝ := fun o => match o with
    | none => 1 - (∑ j, |c j|) / s₀
    | some j => |c j| / s₀
  let z : Option (Fin r) → RDivisor X := fun o => match o with
    | none => Λ
    | some j => Λ + s₀ • ((if 0 ≤ c j then (1 : ℝ) else -1) • (bs j : RDivisor X))
  have hw0 : ∀ o ∈ (Finset.univ : Finset (Option (Fin r))), 0 ≤ w o := by
    intro o _
    cases o with
    | none =>
      show 0 ≤ 1 - (∑ j, |c j|) / s₀
      have : (∑ j, |c j|) / s₀ ≤ 1 := (div_le_one hs₀).2 hsum
      linarith
    | some j => exact div_nonneg (abs_nonneg _) hs₀.le
  have hw1 : ∑ o ∈ (Finset.univ : Finset (Option (Fin r))), w o = 1 := by
    rw [Fintype.sum_option]
    simp only [w, Finset.sum_div]
    ring
  have hz : ∀ o ∈ (Finset.univ : Finset (Option (Fin r))), z o ∈ Q := by
    intro o _
    cases o with
    | none => exact hΛ
    | some j =>
      show Λ + s₀ • ((if 0 ≤ c j then (1 : ℝ) else -1) • (bs j : RDivisor X)) ∈ Q
      split_ifs with h
      · exact hsQ (j, true) s₀ hs₀.le (hs₀le _)
      · exact hsQ (j, false) s₀ hs₀.le (hs₀le _)
  have key := hQ.sum_mem hw0 hw1 hz
  convert key using 1
  rw [hΘeq, Fintype.sum_option]
  simp only [w, z, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  have e1 : ∀ x : Fin r, (|c x| / s₀) • s₀ • (if 0 ≤ c x then (1 : ℝ) else -1) •
      (bs x : RDivisor X) = c x • (bs x : RDivisor X) := by
    intro x
    split_ifs with h
    · rw [abs_of_nonneg h]
      have : c x / s₀ * s₀ = c x := div_mul_cancel₀ _ hs₀.ne'
      rw [smul_smul, smul_smul, this]; simp
    · rw [abs_of_neg (not_le.1 h)]
      have : -c x / s₀ * s₀ = -c x := div_mul_cancel₀ _ hs₀.ne'
      rw [smul_smul, smul_smul, this]; module
  rw [Finset.sum_congr rfl (fun x _ => e1 x), ← Finset.sum_div]
  module

section LinEquiv

variable {U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]

/-- The divisors `∑ rᵢ div φᵢ + ∑ sⱼ Lⱼ` of `ℚ`-linear triviality over `U`. -/
private def QZero (π : X ⟶ U) (E : RDivisor X) : Prop :=
  ∃ (k l : ℕ) (r : Fin k → ℚ) (φ : Fin k → (RationalFunctions X)ˣ) (s : Fin l → ℚ)
    (L : Fin l → Divisor X),
    (∀ j, (L j).IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty ((L j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
    E = ∑ i, (r i : ℝ) • Divisor.toRDivisor (principalDivisor (φ i)) +
      ∑ j, (s j : ℝ) • Divisor.toRDivisor (L j)

private theorem qLin_iff_qZero {π : X ⟶ U} {D D' : RDivisor X} :
    RDivisor.QLinearlyEquivalentOver π D D' ↔ QZero π (D - D') := Iff.rfl

private theorem QZero.zero (π : X ⟶ U) : QZero π (0 : RDivisor X) :=
  ⟨0, 0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, by simp⟩

private theorem QZero.add {π : X ⟶ U} {E E' : RDivisor X} (h : QZero π E) (h' : QZero π E') :
    QZero π (E + E') := by
  obtain ⟨k, l, r, φ, s, L, hL, rfl⟩ := h
  obtain ⟨k', l', r', φ', s', L', hL', rfl⟩ := h'
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

private theorem QZero.smul {π : X ⟶ U} {E : RDivisor X} (h : QZero π E) (q : ℚ) :
    QZero π ((q : ℝ) • E) := by
  obtain ⟨k, l, r, φ, s, L, hL, rfl⟩ := h
  refine ⟨k, l, fun i => q * r i, φ, fun j => q * s j, L, hL, ?_⟩
  simp only [Finset.smul_sum, smul_add, smul_smul, Rat.cast_mul]

private theorem QZero.neg {π : X ⟶ U} {E : RDivisor X} (h : QZero π E) : QZero π (-E) := by
  have := h.smul (-1)
  simpa using this

private theorem QZero.sub {π : X ⟶ U} {E E' : RDivisor X} (h : QZero π E) (h' : QZero π E') :
    QZero π (E - E') := by
  rw [sub_eq_add_neg]; exact h.add h'.neg

private theorem QZero.sum {π : X ⟶ U} {ι : Type*} (s : Finset ι) (f : ι → RDivisor X)
    (h : ∀ i ∈ s, QZero π (f i)) : QZero π (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using QZero.zero π
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The divisors of `ℝ`-linear triviality over `U`. -/
private def RZero (π : X ⟶ U) (E : RDivisor X) : Prop :=
  ∃ (k l : ℕ) (r : Fin k → ℝ) (φ : Fin k → (RationalFunctions X)ˣ) (s : Fin l → ℝ)
    (L : Fin l → Divisor X),
    (∀ j, (L j).IsCartier ∧ ∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
      Nonempty ((L j).divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
    E = ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) +
      ∑ j, s j • Divisor.toRDivisor (L j)

private theorem rLin_iff_rZero {π : X ⟶ U} {D D' : RDivisor X} :
    RDivisor.RLinearlyEquivalentOver π D D' ↔ RZero π (D - D') := Iff.rfl

private theorem RZero.of_qZero {π : X ⟶ U} {E : RDivisor X} (h : QZero π E) : RZero π E := by
  obtain ⟨k, l, r, φ, s, L, hL, rfl⟩ := h
  exact ⟨k, l, fun i => (r i : ℝ), φ, fun j => (s j : ℝ), L, hL, rfl⟩

private theorem RZero.zero (π : X ⟶ U) : RZero π (0 : RDivisor X) :=
  RZero.of_qZero (QZero.zero π)

private theorem RZero.add {π : X ⟶ U} {E E' : RDivisor X} (h : RZero π E) (h' : RZero π E') :
    RZero π (E + E') := by
  obtain ⟨k, l, r, φ, s, L, hL, rfl⟩ := h
  obtain ⟨k', l', r', φ', s', L', hL', rfl⟩ := h'
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    abel

private theorem RZero.smul {π : X ⟶ U} {E : RDivisor X} (h : RZero π E) (c : ℝ) :
    RZero π (c • E) := by
  obtain ⟨k, l, r, φ, s, L, hL, rfl⟩ := h
  refine ⟨k, l, fun i => c * r i, φ, fun j => c * s j, L, hL, ?_⟩
  simp only [Finset.smul_sum, smul_add, smul_smul]

private theorem RZero.neg {π : X ⟶ U} {E : RDivisor X} (h : RZero π E) : RZero π (-E) := by
  have := h.smul (-1)
  simpa using this

private theorem RZero.sum {π : X ⟶ U} {ι : Type*} (s : Finset ι) (f : ι → RDivisor X)
    (h : ∀ i ∈ s, RZero π (f i)) : RZero π (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RZero.zero π
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end LinEquiv

/-- The boundary `(1 - ε)(Δ - A) + ε Δr + η H`. -/
private noncomputable def psi (A : RDivisor X) (Δr : QDivisor X) (H : Divisor X) (ε η : ℚ)
    (Δ : RDivisor X) : RDivisor X :=
  (1 - (ε : ℝ)) • (Δ - A) + (ε : ℝ) • QDivisor.toRDivisor Δr + (η : ℝ) • Divisor.toRDivisor H

/-- The divisor `(1 - 2ε) A + ε (c - Δr)`. -/
private noncomputable def mDiv (A : QDivisor X) (Δr c : QDivisor X) (ε : ℚ) : QDivisor X :=
  (1 - 2 * ε) • A + ε • (c - Δr)

/-- The divisor `ε A - η H`. -/
private noncomputable def nDiv (A : QDivisor X) (H : Divisor X) (ε η : ℚ) : QDivisor X :=
  ε • A - η • Divisor.toQDivisor H

section Geo

variable {k : Type u} [Field k] [PerfectField k] {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- For a canonical divisor `K` with `K + D` `ℝ`-Cartier, every divisor over `X` has a log
discrepancy computed with `K`. -/
private theorem exists_isLogDiscrepancy_of_canonical' {n : ℕ} {K : Divisor X} {D : RDivisor X}
    (hX : IsNormalVariety k sX) (hK : K.IsCanonicalDivisor sX n)
    (hKD : IsCartierCombination (Divisor.toRDivisor K + D))
    (E : ProperDivisorOver k sX) : ∃ b, IsLogDiscrepancy sX n K D E.valuation b := by
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hDiv : divisorOfForm ω = K :=
    MMP.Mori.DivisorWithCoeffs.ext' fun Γ => by rw [MMP.Mori.coeff_divisorOfForm, hω]
  obtain ⟨m₂, r₂, L₂, hLc₂, hsum₂⟩ := id hKD
  rw [← hDiv] at hsum₂
  obtain ⟨a₀, ha₀⟩ :=
    Helpers_lem_bcv_non_klt_centres_strata.exists_isDiscrepancyWith_of_presentation_aux hX hn hω0
      hLc₂ hsum₂ E
  exact ⟨1 + a₀, a₀, ⟨hK, hKD, Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' E,
    E, ω, m₂, r₂, L₂, rfl, hDiv, ha₀⟩, rfl⟩

/-- Log canonicity is preserved by convex combinations (with `ℝ`-Cartier combination). -/
private theorem isLogCanonical_segment {n : ℕ} {K : Divisor X} {Θ₁ Θ₂ : RDivisor X}
    (h₁ : IsLogCanonical sX n K Θ₁) (h₂ : IsLogCanonical sX n K Θ₂) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) : IsLogCanonical sX n K ((1 - t) • Θ₁ + t • Θ₂) := by
  obtain ⟨hlv₁, hK, hKD₁, hpos₁⟩ := (isLogCanonical_iff_logDiscrepancy sX n K Θ₁).1 h₁
  obtain ⟨hlv₂, -, hKD₂, hpos₂⟩ := (isLogCanonical_iff_logDiscrepancy sX n K Θ₂).1 h₂
  have hX := hlv₂.isNormalVariety
  have hKt : IsCartierCombination
      (Divisor.toRDivisor K + ((1 - t) • Θ₁ + t • Θ₂)) :=
    MMP.Flips.IsCartierCombination.toRDivisor_add_segment hKD₁ hKD₂ t
  rw [isLogCanonical_iff_logDiscrepancy]
  refine ⟨⟨hX, fun P => ?_⟩, hK, hKt, fun F hF b hb => ?_⟩
  · have a1 := hlv₁.isBoundary P
    have a2 := hlv₂.isBoundary P
    have hc : ((1 - t) • Θ₁ + t • Θ₂) P = (1 - t) * Θ₁ P + t * Θ₂ P := by
      simp [Finsupp.add_apply, Finsupp.smul_apply]
    change 0 ≤ ((1 - t) • Θ₁ + t • Θ₂) P ∧ ((1 - t) • Θ₁ + t • Θ₂) P ≤ 1
    rw [hc]
    obtain ⟨a10, a11⟩ := a1
    obtain ⟨a20, a21⟩ := a2
    change 0 ≤ Θ₁ P at a10
    change Θ₁ P ≤ 1 at a11
    change 0 ≤ Θ₂ P at a20
    change Θ₂ P ≤ 1 at a21
    constructor <;> nlinarith
  · have hb' := hb
    obtain ⟨a, ha, rfl⟩ := hb
    obtain ⟨-, -, -, E, ω, m, r, L, hEv, -, -⟩ := id ha
    subst hEv
    obtain ⟨b₁, hb₁⟩ := exists_isLogDiscrepancy_of_canonical' hX hK hKD₁ E
    obtain ⟨b₂, hb₂⟩ := exists_isLogDiscrepancy_of_canonical' hX hK hKD₂ E
    have hseg := IsLogDiscrepancy.one_sub_smul_add_smul hb₁ hb₂ t
    have hbeq : 1 + a = (1 - t) * b₁ + t * b₂ := by
      obtain ⟨a', ha', h'⟩ := hseg
      rw [h', ha.eq ha']
    have hc := Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' E
    have h1 := hpos₁ _ hc b₁ hb₁
    have h2 := hpos₂ _ hc b₂ hb₂
    rw [hbeq]
    nlinarith [mul_nonneg (sub_nonneg.2 ht1) h1, mul_nonneg ht0 h2]

/-- **Small perturbations of a dlt boundary in `ℝ`-Cartier directions stay lc.** Let `(X, Δ)` be
dlt and `B'` an `ℝ`-Cartier divisor whose components have coefficients strictly between `0` and
`1` in `Δ`; if `K + Δ` is `ℝ`-Cartier then `(X, Δ + s B')` is lc for small `s ≥ 0`. -/
private theorem exists_pos_isLogCanonical_add_smul_of_isCartierCombination [CharZero k]
    {Δ : RDivisor X} (hΔ : IsDivisoriallyLogTerminal sX Δ) {B' : RDivisor X}
    (hBC : IsCartierCombination B')
    (hsupp : ∀ P, B'.coeff P ≠ 0 → Δ.coeff P ≠ 0 ∧ Δ.coeff P ≠ 1)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    (hKΔ : IsCartierCombination (Divisor.toRDivisor K + Δ)) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → IsLogCanonical sX n K (Δ + s • B') := by
  classical
  have hXn : IsNormalVariety k sX := hΔ.toIsLogPair.isNormalVariety
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨Z, hZls, hZpos⟩ := hΔ.exists_closeds
  obtain ⟨s₁, hs₁, hs₁'⟩ :=
    Helpers_lem_bcv_model_dlt_perturbation.exists_pos_forall_isBoundary_add_smul hΔ.isBoundary
      hsupp
  obtain ⟨Y, f, hres, -, hsnc, hiso⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hXn Δ.support
  have hsmU := hZls.isSmoothScheme
  have hvarU : AlgebraicGeometry.IsVariety k (Scheme.Opens.ι (Z.compl : X.Opens) ≫ sX) :=
    hZls.isLogPair.isNormalVariety.1
  haveI : CompactSpace (Z.compl : X.Opens) := hvarU.toQuasiCompact.compactSpace_of_compactSpace
  have hsncU := MMP.Flips.IsSNCDivisor.isSNC hvarU hsmU hZls.isSNCDivisor
  have hZV : (Z.compl : X.Opens) ≤ biregularLocus f :=
    le_biregularLocus (hiso _ hsmU
      (MMP.Intersection.isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf' sX _ Δ hsncU))
  have hlr : ∀ s : ℝ, 0 ≤ s → s ≤ s₁ → MMP.Flips.IsLogResolution sX (Δ + s • B') f := by
    intro s hs0 hs1
    obtain ⟨hbd, hsupp'⟩ := hs₁' s hs0 hs1
    refine MMP.Intersection.isLogResolution_of_isSNCClosedSubset_rdivisor hn Δ.support ?_
      ⟨hXn, hbd⟩ hres hsnc
    intro P hP
    exact Finsupp.mem_support_iff.mpr ((hsupp' P).1 (Finsupp.mem_support_iff.mp hP))
  have hP_key : ∀ P : MMP.Mori.PrimeDivisor Y, ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, 0 ≤ s → s ≤ ε →
      ∀ (hY : IsNormalVariety k (f ≫ sX)) (hb : IsBirationalMorphism f) (hp : IsProper f),
        (ProperDivisorOver.mk ⟨Y, f, hY, hb, P⟩ hp).IsExceptional →
        ∀ a : ℝ, IsDiscrepancy sX n K (Δ + s • B')
          (ProperDivisorOver.mk ⟨Y, f, hY, hb, P⟩ hp).valuation a → -1 ≤ a := by
    intro P
    by_cases hP : ∃ (hY : IsNormalVariety k (f ≫ sX)) (hb : IsBirationalMorphism f)
        (hp : IsProper f), (ProperDivisorOver.mk ⟨Y, f, hY, hb, P⟩ hp).IsExceptional
    · obtain ⟨hY, hb, hp, hEx⟩ := hP
      set DE := ProperDivisorOver.mk ⟨Y, f, hY, hb, P⟩ hp with hDE
      have hcenter : (DE.center : Set X) ⊆ Z := by
        rw [DE.center_eq_toDivisorOver_center, DE.toDivisorOver.center_eq_closure_genericPoint]
        refine closure_minimal (Set.singleton_subset_iff.mpr ?_) Z.isClosed
        by_contra hZ
        exact MMP.Intersection.not_isExceptional_of_mem_biregularLocus hn DE (hZV hZ) hEx
      obtain ⟨ε, hε, hε'⟩ :=
        Helpers_lem_bcv_model_dlt_perturbation.exists_pos_forall_isDiscrepancy_add_smul hXn hBC DE
          (fun b hb => hZpos n K DE hcenter b hb)
      exact ⟨ε, hε, fun s hs0 hs1 hY' hb' hp' _ a ha => hε' s hs0 hs1 a ha⟩
    · exact ⟨1, one_pos, fun s _ _ hY hb hp hEx => absurd ⟨hY, hb, hp, hEx⟩ hP⟩
  obtain ⟨-, -, -, -, hb0, G, -, hGiff, -⟩ := hlr 0 le_rfl hs₁.le
  choose ε hε hε' using hP_key
  obtain ⟨ε₂, hε₂, hle₂⟩ :=
    Helpers_lem_bcv_model_dlt_perturbation.exists_pos_forall_le_real G.support ε
      (fun P _ => hε P)
  refine ⟨min s₁ ε₂, lt_min hs₁ hε₂, fun s hs0 hs1 => ?_⟩
  have hs1' : s ≤ s₁ := hs1.trans (min_le_left _ _)
  have hs2' : s ≤ ε₂ := hs1.trans (min_le_right _ _)
  have hKD : IsCartierCombination (Divisor.toRDivisor K + (Δ + s • B')) := by
    have := Helpers_lem_bcv_model_dlt_perturbation.isCartierCombination_smul_add hKΔ hBC 1 s
    simpa [add_assoc] using this
  exact isLogCanonical_of_isLogResolution sX hK hKD f (hlr s hs0 hs1')
    fun hY hb hp E hE a ha => by
      have h1 : G.coeff E = 1 := (hGiff E).mpr (Or.inr ⟨hY, hb, hp, hE⟩)
      have hEG : E ∈ G.support := Finsupp.mem_support_iff.mpr fun h0 => by
        rw [DivisorWithCoeffs.coeff_apply, h0] at h1
        exact absurd h1 (by norm_num)
      exact hε' E s hs0 (hs2'.trans (hle₂ E hEG)) hY hb hp hE a ha

/-- The birational transform of a divisor commutes with regarding it as an `ℝ`-divisor. -/
private theorem transformDivisor_toRDivisor_apply {Y₀ Y : Scheme.{u}} (φ : Y₀.RationalMap Y)
    (D : Divisor Y₀) (P : Mori.PrimeDivisor Y) :
    (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D)) P =
      ((Mori.RationalMap.transformDivisor φ D P : ℤ) : ℝ) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h h' => simp only [map_add, Finsupp.add_apply, h, h', Int.cast_add]
  | single Q r =>
    have e : Divisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := by
      simp [Divisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom,
        DivisorWithCoeffs.mapCoeffs, Finsupp.mapRange_single]
    rw [e]
    cases hQ : Mori.RationalMap.transformPrimeDivisor φ Q with
    | none =>
      rw [Mori.RationalMap.transformDivisor_single_of_eq_none hQ,
        Mori.RationalMap.transformDivisor_single_of_eq_none hQ]
      simp
    | some E =>
      rw [Mori.RationalMap.transformDivisor_single_of_eq_some hQ,
        Mori.RationalMap.transformDivisor_single_of_eq_some hQ]
      by_cases h : E = P
      · subst h; simp
      · simp [Finsupp.single_apply, h]

/-- **Triples with an isomorphism over the log smooth locus.** For a reduced divisor `G` on a
normal variety `X` over a field of characteristic zero there is a triple `(f, Σ, G)` such that `f`
is an isomorphism over every open set on which `(V, G|_V)` is log smooth. -/
private theorem exists_triple [CharZero k] {n : ℕ} (hn : topologicalKrullDim X = n)
    (hX : IsNormalVariety k sX) {G : Divisor X} (hG : MMP.Intersection.IsReducedEffective G) :
    ∃ t : LogResolutionTriple sX, t.G = G ∧ ∀ V : X.Opens,
      IsLogSmooth (V.ι ≫ sX) (DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor t.G)) →
        IsIso (t.f ∣_ V) := by
  classical
  have hbd : IsBoundary (Divisor.toRDivisor G) := fun P => by
    rcases hG P with h | h <;> simp [Divisor.coeff_toRDivisor, h]
  obtain ⟨Y, f, hres, -, hsnc, hiso⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hX
      (Divisor.toRDivisor G).support
  have hres' := MMP.Intersection.isLogResolution_of_isSNCClosedSubset_rdivisor hn
    (D := Divisor.toRDivisor G) (Divisor.toRDivisor G).support subset_rfl ⟨hX, hbd⟩ hres hsnc
  obtain ⟨-, -, -, -, hf, G', h01, hiff, hsnc'⟩ := id hres'
  let t : LogResolutionTriple sX :=
    { Y := Y, f := f, sigma := G', G := G, isReducedEffective_G := hG,
      isLogResolution := hres', isSNCDivisor_sigma := hsnc',
      coeff_sigma_eq_one_of_isExceptional := fun P hP => by
        rcases h01 P with h | h
        · exact absurd ((hiff P).2 (Or.inr hP)) (by rw [h]; norm_num)
        · exact h
      coeff_sigma_eq_one_of_birationalInverseTransform := fun hf' P hP => by
        have hP' : (birationalInverseTransform f hf' (Divisor.toRDivisor G)).coeff P ≠ 0 := by
          change (Mori.RationalMap.transformDivisor _ (Divisor.toRDivisor G)) P ≠ 0
          rw [transformDivisor_toRDivisor_apply]
          exact_mod_cast hP
        rcases h01 P with h | h
        · exact absurd ((hiff P).2 (Or.inl hP')) (by rw [h]; norm_num)
        · exact h }
  refine ⟨t, rfl, fun V hV => ?_⟩
  have hsmU := hV.isSmoothScheme
  have hvarU : AlgebraicGeometry.IsVariety k (V.ι ≫ sX) := hV.isLogPair.isNormalVariety.1
  haveI : CompactSpace V := hvarU.toQuasiCompact.compactSpace_of_compactSpace
  have hsncU := MMP.Flips.IsSNCDivisor.isSNC hvarU hsmU hV.isSNCDivisor
  exact hiso V hsmU
    (MMP.Intersection.isSNCClosedSubset_preimage_of_isSNC_reducedDivisorOf' sX V _ hsncU)

/-- The centre of the restriction of a divisor over `X` to an open `U` is the preimage in `U` of
its centre. -/
private theorem coe_center_restrict' (D : ProperDivisorOver k sX) (U : X.Opens)
    (hY : Mori.IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : Mori.IsBirationalMorphism (D.f ∣_ U)) (hp : IsProper (D.f ∣_ U))
    (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    ((ProperDivisorOver.mk ⟨_, D.f ∣_ U, hY, hf, E'⟩ hp :
        ProperDivisorOver k (U.ι ≫ sX)).center : Set U) = U.ι ⁻¹' (D.center : Set X) := by
  have h1 : (D.center : Set X) = closure {D.f D.E.genericPoint} := by
    rw [D.center_eq_toDivisorOver_center]
    exact D.toDivisorOver.center_eq_closure_genericPoint
  have h2 : ((ProperDivisorOver.mk ⟨_, D.f ∣_ U, hY, hf, E'⟩ hp :
        ProperDivisorOver k (U.ι ≫ sX)).center : Set U) =
      closure {(D.f ∣_ U) E'.genericPoint} := by
    rw [ProperDivisorOver.center_eq_toDivisorOver_center]
    exact DivisorOver.center_eq_closure_genericPoint
      (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))
  have h3 : U.ι ((D.f ∣_ U) E'.genericPoint) = D.f D.E.genericPoint := by
    have : U.ι ((D.f ∣_ U) E'.genericPoint) = D.f ((D.f ⁻¹ᵁ U).ι E'.genericPoint) :=
      congrArg (fun g : (D.f ⁻¹ᵁ U).toScheme ⟶ X => g E'.genericPoint)
        (morphismRestrict_ι D.f U)
    rw [this, Helpers_lem_bcv_model_dlt_lc.ι_genericPoint_eq D.toDivisorOver U E' hE']
  rw [h2, h1, U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton, h3]

open Classical in
/-- **The centre of a non-klt place is a maximal irreducible subset of the strata through it.**
Let `(U, Θ|_U)` be log smooth, `W` the centre of a divisor `F` of non-positive log discrepancy
whose generic point `η` lies in `U`. Then `W ∩ U` is a maximal irreducible subset of
`U ∩ ⋂ {P : W ⊆ P}` over the components `P` of `Θ`. -/
private theorem maximal_centre_inter {Θ : RDivisor X} (hX : IsNormalVariety k sX)
    (hbd : IsBoundary Θ) (U : X.Opens)
    (hUls : IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Θ))
    {W : Set X} {η : X} (hη : IsGenericPoint η W) (hηU : η ∈ U)
    (F : ProperDivisorOver k sX) (hFW : (F.center : Set X) = W) {n' : ℕ} {K' : Divisor X}
    {b : ℝ} (hlb : IsLogDiscrepancy sX n' K' Θ F.valuation b) (hb0 : b ≤ 0) :
    Maximal (fun T : Set X => IsIrreducible T ∧
      T ⊆ (U : Set X) ∩ ⋂ Q ∈ Θ.support.filter (fun Q => W ⊆ Q.support), (Q.support : Set X))
      (W ∩ (U : Set X)) := by
  classical
  have hU : ((F.center : Set X) ∩ U).Nonempty := ⟨η, hFW ▸ hη.mem, hηU⟩
  haveI hNe : Nonempty U := ⟨⟨η, hηU⟩⟩
  have hXU : IsNormalVariety k (U.ι ≫ sX) := hUls.isLogPair.isNormalVariety
  haveI : IsIntegral U := hXU.1.toIsIntegral
  haveI : IsLocallyNoetherian U := hXU.1.toLocallyOfFiniteType.isLocallyNoetherian
  haveI : IsNormal U := hXU.2
  haveI : LocallyOfFiniteType (U.ι ≫ sX) := hXU.1.toLocallyOfFiniteType
  haveI : CompactSpace U := by
    haveI : AlgebraicGeometry.IsVariety k (U.ι ≫ sX) := hXU.1
    exact QuasiCompact.compactSpace_of_compactSpace (U.ι ≫ sX)
  obtain ⟨a, ha, -⟩ := id hlb
  obtain ⟨hK', hKD', -⟩ := id ha
  obtain ⟨hY, hf, hp, E', hE'⟩ := ProperDivisorOver.exists_restrictOpen F U hU
  have hres := (ProperDivisorOver.isLogDiscrepancy_restrict_iff hX hK' hKD' F U hU hY hf E' hE'
    b).2 hlb
  set ν : ProperDivisorOver k (U.ι ≫ sX) :=
    ProperDivisorOver.mk ⟨_, F.f ∣_ U, hY, hf, E'⟩ hp with hν
  have hbd1 : ∀ P' : Mori.PrimeDivisor U.toScheme,
      (DivisorWithCoeffs.restrictOpen U Θ).coeff P' ≤ 1 := fun P' => by
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact (hbd _).2
  have hM := hUls.maximal_center_subset_iInter_of_isLogDiscrepancy_nonpos hbd1 ν hres hb0
  have hcen : (ν.center : Set U) = U.ι ⁻¹' W := by
    rw [← hFW]
    exact coe_center_restrict' F U hY hf hp E' hE'
  have hsupp : ∀ G : Mori.PrimeDivisor U.toScheme,
      (G.support : Set U.toScheme) =
        U.ι ⁻¹' (OpenWeilRestriction.primeDivisorMap U.ι G).support := fun G => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      OpenWeilRestriction.genericPoint_primeDivisorMap,
      U.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image, Set.image_singleton]
  have hlift : ∀ (Q : Mori.PrimeDivisor X) (y : X), y ∈ U → y ∈ Q.support →
      ∃ G, OpenWeilRestriction.primeDivisorMap U.ι G = Q := by
    intro Q y hyU hyQ
    refine (OpenWeilRestriction.mem_range_primeDivisorMap_iff U.ι Q).2 ?_
    rw [Scheme.Opens.range_ι]
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hyQ
    exact (specializes_iff_mem_closure.mpr hyQ).mem_open U.isOpen hyU
  have hηsupp : ∀ Q : Mori.PrimeDivisor X, W ⊆ Q.support ↔ η ∈ Q.support := fun Q => by
    refine ⟨fun h => h hη.mem, fun h => ?_⟩
    rw [← hη.def]
    refine closure_minimal (Set.singleton_subset_iff.2 h) ?_
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isClosed_closure
  have hηcen : (⟨η, hηU⟩ : U) ∈ (ν.center : Set U) := by
    rw [hcen]
    exact hη.mem
  have hcenG : ∀ G : Mori.PrimeDivisor U.toScheme, (ν.center : Set U) ⊆ G.support ↔
      W ⊆ (OpenWeilRestriction.primeDivisorMap U.ι G).support := fun G => by
    constructor
    · intro h
      rw [hηsupp]
      have := h hηcen
      rw [hsupp] at this
      exact this
    · intro h z hz
      rw [hsupp]
      rw [hcen] at hz
      exact h hz
  set S : Finset (Mori.PrimeDivisor X) := Θ.support.filter (fun Q => W ⊆ Q.support) with hSdef
  have hSmem : ∀ Q, Q ∈ S ↔ Θ.coeff Q ≠ 0 ∧ W ⊆ Q.support := fun Q => by
    rw [hSdef, Finset.mem_filter, Finsupp.mem_support_iff]
    rfl
  have hWU : W ∩ (U : Set X) = U.ι '' (ν.center : Set U) := by
    rw [hcen, Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  have hirrWU : IsIrreducible (W ∩ (U : Set X)) := by
    rw [hWU]
    exact ν.center.isIrreducible.image _ U.ι.continuous.continuousOn
  refine ⟨⟨hirrWU, ?_⟩, ?_⟩
  · rintro y ⟨hyW, hyU⟩
    refine ⟨hyU, Set.mem_iInter₂.2 fun Q hQ => ?_⟩
    exact ((hSmem Q).1 hQ).2 hyW
  · rintro T' ⟨hT'irr, hT'sub⟩ hle y' hy'
    have hTirr : IsIrreducible (U.ι ⁻¹' T') :=
      ⟨⟨⟨η, hηU⟩, hle ⟨hη.mem, hηU⟩⟩, hT'irr.2.preimage U.ι.isOpenEmbedding⟩
    have hTsub : U.ι ⁻¹' T' ⊆ ⋂ P' ∈ {P' : Mori.PrimeDivisor U.toScheme |
        (DivisorWithCoeffs.restrictOpen U Θ).coeff P' ≠ 0 ∧
          (ν.center : Set U) ⊆ P'.support}, (P'.support : Set U.toScheme) := by
      intro y hy
      refine Set.mem_iInter₂.2 fun P' hP' => ?_
      obtain ⟨hc0, hcP⟩ := hP'
      rw [DivisorWithCoeffs.coeff_restrictOpen] at hc0
      have hmemS : OpenWeilRestriction.primeDivisorMap U.ι P' ∈ S :=
        (hSmem _).2 ⟨hc0, (hcenG P').1 hcP⟩
      have := Set.mem_iInter₂.1 (hT'sub hy).2 _ hmemS
      rw [hsupp]
      exact this
    have hcT : (ν.center : Set U) ⊆ U.ι ⁻¹' T' := fun z hz => by
      rw [hcen] at hz
      exact hle ⟨hz, z.2⟩
    have hy'U : y' ∈ U := (hT'sub hy').1
    have h3 := hM.2 ⟨hTirr, hTsub⟩ hcT (show (⟨y', hy'U⟩ : U) ∈ U.ι ⁻¹' T' from hy')
    rw [hcen] at h3
    exact ⟨h3, hy'U⟩

private theorem isIrreducible_inter_open' {α : Type*} [TopologicalSpace α] {S O : Set α}
    (hS : IsIrreducible S) (hO : IsOpen O) (h : (S ∩ O).Nonempty) : IsIrreducible (S ∩ O) := by
  obtain ⟨x, hxS, hxO⟩ := h
  have hpre : IsIrreducible ((Subtype.val : O → α) ⁻¹' S) :=
    ⟨⟨⟨x, hxO⟩, hxS⟩, hS.2.preimage hO.isOpenEmbedding_subtypeVal⟩
  have := hpre.image (Subtype.val : O → α) continuous_subtype_val.continuousOn
  rwa [Set.image_preimage_eq_inter_range, Subtype.range_coe] at this

/-- A closed subset of a Noetherian quasi-sober space has only finitely many points with no proper
generalization inside it. -/
private theorem finite_setOf_forall_specializes_eq' {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] [QuasiSober α] {Z : Set α} (hZ : IsClosed Z) :
    {y | y ∈ Z ∧ ∀ z ∈ Z, z ⤳ y → z = y}.Finite := by
  classical
  obtain ⟨S, hS, hZS⟩ := TopologicalSpace.NoetherianSpace.exists_finset_irreducible
    (⟨Z, hZ⟩ : TopologicalSpace.Closeds α)
  refine (S.attach.image fun C => (hS C).genericPoint).finite_toSet.subset ?_
  rintro y ⟨hyZ, hy⟩
  have hy' : y ∈ ((S.sup id : TopologicalSpace.Closeds α) : Set α) := by rw [← hZS]; exact hyZ
  rw [TopologicalSpace.Closeds.coe_finset_sup, Finset.sup_eq_iSup] at hy'
  simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Function.comp_apply, id] at hy'
  obtain ⟨C, hC, hyC⟩ := hy'
  have hgen := (hS ⟨C, hC⟩).isGenericPoint_genericPoint_closure
  rw [C.isClosed.closure_eq] at hgen
  have hCZ : (C : Set α) ⊆ Z := by
    have : C ≤ S.sup id := Finset.le_sup (f := id) hC
    rw [← hZS] at this
    exact this
  have := hy _ (hCZ hgen.mem) (hgen.specializes hyC)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and]
  exact ⟨⟨C, hC⟩, this⟩

/-- **The non-klt centres of a dlt pair have finitely many generic points.** -/
private theorem exists_finite_genericPoints {Θ : RDivisor X}
    (hΘ : IsDivisoriallyLogTerminal sX Θ) :
    ∃ Sall : Set X, Sall.Finite ∧
      ∀ W : Set X, IsNonKltCentre sX Θ W → ∃ η ∈ Sall, IsGenericPoint η W := by
  classical
  have hX := hΘ.toIsLogPair.isNormalVariety
  haveI : IsNoetherian X := {}
  have hcl : ∀ Q : Mori.PrimeDivisor X, IsClosed (Q.support : Set X) := fun Q => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  obtain ⟨Z, hZls, hZpos⟩ := hΘ.exists_closeds
  refine ⟨⋃ S ∈ Θ.support.powerset, {y | y ∈ (⋂ Q ∈ S, (Q.support : Set X)) ∧
      ∀ z ∈ (⋂ Q ∈ S, (Q.support : Set X)), z ⤳ y → z = y}, ?_, ?_⟩
  · exact (Finset.finite_toSet _).biUnion fun S _ =>
      finite_setOf_forall_specializes_eq' (isClosed_biInter fun Q _ => hcl Q)
  · rintro W ⟨-, F, n', K', b, hFW, hlb, hb0⟩
    have hcen : (F.center : Set X) = closure {F.f F.E.genericPoint} := by
      rw [F.center_eq_toDivisorOver_center]
      exact F.toDivisorOver.center_eq_closure_genericPoint
    set η := F.f F.E.genericPoint with hηdef
    have hη : IsGenericPoint η W := by
      show closure {η} = W
      rw [← hFW, hcen]
    have hηU : η ∈ (Z.compl : X.Opens) := by
      by_contra hηZ
      have hηZ' : η ∈ (Z : Set X) := by
        by_contra h
        exact hηZ (show η ∈ (Z : Set X)ᶜ from h)
      have hsub : (F.center : Set X) ⊆ Z := by
        rw [hcen]; exact closure_minimal (Set.singleton_subset_iff.2 hηZ') Z.isClosed
      exact absurd (hZpos n' K' F hsub b hlb) (not_lt.2 hb0)
    have hWmax := maximal_centre_inter hX hΘ.isBoundary (Z.compl) hZls hη hηU F hFW hlb hb0
    refine ⟨η, ?_, hη⟩
    simp only [Set.mem_iUnion, Finset.mem_powerset]
    refine ⟨Θ.support.filter (fun Q => W ⊆ Q.support), Finset.filter_subset _ _, ?_, ?_⟩
    · exact Set.mem_iInter₂.2 fun Q hQ => (Finset.mem_filter.1 hQ).2 hη.mem
    · intro z hz hzη
      have hzU : z ∈ (Z.compl : X.Opens) := hzη.mem_open (Z.compl).isOpen hηU
      have hηcl : η ∈ closure ({z} : Set X) := specializes_iff_mem_closure.1 hzη
      have hT'irr : IsIrreducible (closure ({z} : Set X) ∩ (Z.compl : Set X)) :=
        isIrreducible_inter_open' isIrreducible_singleton.closure (Z.compl).isOpen
          ⟨z, subset_closure rfl, hzU⟩
      have hT'sub : closure ({z} : Set X) ∩ (Z.compl : Set X) ⊆ (Z.compl : Set X) ∩
          ⋂ Q ∈ Θ.support.filter (fun Q => W ⊆ Q.support), (Q.support : Set X) := fun y hy =>
        ⟨hy.2, Set.mem_iInter₂.2 fun Q hQ =>
          closure_minimal (Set.singleton_subset_iff.2 (Set.mem_iInter₂.1 hz Q hQ)) (hcl Q) hy.1⟩
      have hle : W ∩ (Z.compl : Set X) ⊆ closure ({z} : Set X) ∩ (Z.compl : Set X) := by
        rintro y ⟨hyW, hyU⟩
        refine ⟨?_, hyU⟩
        rw [← hη.def] at hyW
        exact closure_minimal (Set.singleton_subset_iff.2 hηcl) isClosed_closure hyW
      have h2 := hWmax.2 ⟨hT'irr, hT'sub⟩ hle ⟨subset_closure rfl, hzU⟩
      have hzW : z ∈ closure ({η} : Set X) := by rw [hη.def]; exact h2.1
      exact (hzη.antisymm (specializes_iff_mem_closure.2 hzW)).eq

/-- The generic point of an integral scheme lies on no prime divisor. -/
private theorem genericPoint_notMem_support_primeDivisor' (E : Mori.PrimeDivisor X) :
    genericPoint X ∉ E.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr h)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)

/-- **A reduced Cartier divisor containing `Supp G` and no non-klt centre.** -/
private theorem exists_H [IsAlgClosed k] [CharZero k] [AlgebraicGeometry.IsQuasiProjectiveVariety k sX]
    {Θ : RDivisor X} (hΘ : IsDivisoriallyLogTerminal sX Θ) {G : RDivisor X}
    (hGW : ∀ W : Set X, IsNonKltCentre sX Θ W → ¬ W ⊆ (G.supp : Set X)) :
    ∃ H : Divisor X, H.IsCartier ∧ (∀ P, H.coeff P = 0 ∨ H.coeff P = 1) ∧ G.supp ≤ H.supp ∧
      ∀ W : Set X, IsNonKltCentre sX Θ W → ¬ W ⊆ (H.supp : Set X) := by
  classical
  obtain ⟨Sall, hSall, hcentres⟩ := exists_finite_genericPoints hΘ
  have hne : (G.supp : Set X) ≠ Set.univ := by
    intro h
    have : genericPoint X ∈ (G.supp : Set X) := h ▸ Set.mem_univ _
    obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.1 this
    exact genericPoint_notMem_support_primeDivisor' E hE
  obtain ⟨H, hHc, hH01, hT, hSH, -, -⟩ := exists_isCartier_reduced_supp_superset sX
    (G.supp : Set X) G.isClosed_supp hne {η | η ∈ Sall ∧ η ∉ (G.supp : Set X)}
    (hSall.subset fun _ h => h.1) (Set.disjoint_left.2 fun x hx hx' => hx.2 hx')
  refine ⟨H, hHc, hH01, fun x hx => hT hx, fun W hW hsub => ?_⟩
  obtain ⟨η, hηS, hηW⟩ := hcentres W hW
  have hηG : η ∉ (G.supp : Set X) := fun h => hGW W hW (by
    rw [← hηW.def]
    exact closure_minimal (Set.singleton_subset_iff.2 h) G.supp.isClosed)
  exact (Set.disjoint_left.1 hSH ⟨hηS, hηG⟩) (hsub hηW.mem)

private theorem mem_lcb_iff {n : ℕ} {K : Divisor X} {A : RDivisor X} {V : Set (RDivisor X)}
    {Θ : RDivisor X} :
    Θ ∈ logCanonicalBoundaries sX n K A V ↔
      (Θ - A ∈ V ∧ (Θ - A).IsEffective) ∧ IsLogPair sX Θ ∧ IsLogCanonical sX n K Θ := by
  unfold logCanonicalBoundaries
  simp only [Set.mem_setOf_eq, Set.mem_vadd_set, Set.mem_setOf_eq, vadd_eq_add]
  constructor
  · rintro ⟨⟨B, ⟨hBV, hBe⟩, rfl⟩, hp, hl⟩
    exact ⟨⟨by simpa using hBV, by simpa using hBe⟩, hp, hl⟩
  · rintro ⟨⟨hV, he⟩, hp, hl⟩
    exact ⟨⟨Θ - A, ⟨hV, he⟩, by abel⟩, hp, hl⟩

private theorem isLogPair_of_isLogCanonical {n : ℕ} {K : Divisor X} {Θ : RDivisor X}
    (h : IsLogCanonical sX n K Θ) : IsLogPair sX Θ :=
  ⟨h.1.isNormalVariety, fun E => (h.1.isBoundary E).1, n, K, h.2.1, h.2.2.1⟩

/-- Log canonical boundaries in a translated affine subspace form a convex set. -/
private theorem convex_lcb {n : ℕ} {K : Divisor X} {A : RDivisor X} {V : Set (RDivisor X)}
    (W : AffineSubspace ℝ (RDivisor X)) (hW : (W : Set (RDivisor X)) = V) :
    Convex ℝ (logCanonicalBoundaries sX n K A V) := by
  intro x hx y hy a b ha hb hab
  rw [mem_lcb_iff] at hx hy ⊢
  obtain ⟨⟨hxV, hxe⟩, -, hxl⟩ := hx
  obtain ⟨⟨hyV, hye⟩, -, hyl⟩ := hy
  have hb1 : b ≤ 1 := by linarith
  have ha' : a = 1 - b := by linarith
  subst ha'
  have hlc := isLogCanonical_segment hxl hyl hb hb1
  refine ⟨⟨?_, ?_⟩, isLogPair_of_isLogCanonical hlc, hlc⟩
  · rw [← hW] at hxV hyV ⊢
    have := AffineSubspace.smul_vsub_vadd_mem W b hyV hxV hxV
    have e : (1 - b) • x + b • y - A = b • ((y - A) -ᵥ (x - A)) +ᵥ (x - A) := by
      simp only [vsub_eq_sub, vadd_eq_add]
      module
    rw [e]
    exact this
  · have h1 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hxe
    have h2 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hye
    refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
    have e : ((1 - b) • x + b • y - A) P = (1 - b) * (x - A) P + b * (y - A) P := by
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      ring
    have h1P : 0 ≤ (x - A) P := h1 P
    have h2P : 0 ≤ (y - A) P := h2 P
    show 0 ≤ ((1 - b) • x + b • y - A) P
    rw [e]
    have := sub_nonneg.2 hb1
    positivity

private theorem vectorSpan_le_of_forall {Q : Set (RDivisor X)} {N : Submodule ℝ (RDivisor X)}
    (h : ∀ x ∈ Q, ∀ y ∈ Q, x - y ∈ N) : vectorSpan ℝ Q ≤ N := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

/-- **Openness of the lc boundaries around a dlt point** among divisors with the same support. -/
private theorem openness_aux [CharZero k] {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) {S : Divisor X} {Ar : RDivisor X}
    (hAr0 : ∀ P, 0 ≤ Ar P) (hSA : ∀ P, Ar P ≠ 0 → (Divisor.toRDivisor S) P = 0)
    {V' : Set (RDivisor X)} (W' : AffineSubspace ℝ (RDivisor X))
    (hW' : (W' : Set (RDivisor X)) = V')
    (hV'zero : ∀ B ∈ V', ∀ P, Ar P ≠ 0 → B P = 0) {Λ : RDivisor X}
    (hΛ : Λ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + Ar) V')
    (hΛdlt : IsDivisoriallyLogTerminal sX Λ) (hΛS : DivisorWithCoeffs.roundDown Λ = S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ Θ ∈ affineSpan ℝ
        (logCanonicalBoundaries sX n K (Divisor.toRDivisor S + Ar) V'),
      (∀ P, |Θ P - Λ P| < ε) → (∀ P, Θ P ≠ 0 → Λ P ≠ 0) →
        Θ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + Ar) V' := by
  classical
  set base := Divisor.toRDivisor S + Ar with hbase
  set Q := logCanonicalBoundaries sX n K base V' with hQ
  have hconv : Convex ℝ Q := convex_lcb W' hW'
  have hSP : ∀ P, (Divisor.toRDivisor S) P = ((S.coeff P : ℤ) : ℝ) := fun P =>
    Divisor.coeff_toRDivisor S P
  have hS1 : ∀ Θ ∈ Q, ∀ P, (Divisor.toRDivisor S) P = 1 → Θ P = 1 := by
    intro Θ hΘ P hP
    rw [hQ, mem_lcb_iff] at hΘ
    obtain ⟨⟨-, he⟩, -, hl⟩ := hΘ
    have h1 := DivisorWithCoeffs.isEffective_iff_nonneg.1 he P
    have h2 := (hl.1.isBoundary P).2
    have h1' : 0 ≤ Θ P - (Divisor.toRDivisor S P + Ar P) := by simpa [hbase] using h1
    have := hAr0 P
    change Θ P ≤ 1 at h2
    linarith
  have hA1 : ∀ Θ ∈ Q, ∀ P, Ar P ≠ 0 → Θ P = Ar P := by
    intro Θ hΘ P hP
    rw [hQ, mem_lcb_iff] at hΘ
    obtain ⟨⟨hV, -⟩, -, -⟩ := hΘ
    have h0 := hV'zero _ hV P hP
    have h1 := hSA P hP
    have : (Θ - base) P = 0 := h0
    simp only [hbase, Finsupp.sub_apply, Finsupp.add_apply] at this
    linarith
  have hQC : ∀ Θ ∈ Q, IsCartierCombination (Divisor.toRDivisor K + Θ) := by
    intro Θ hΘ
    rw [hQ, mem_lcb_iff] at hΘ
    obtain ⟨-, -, hl⟩ := hΘ
    exact hl.2.2.1
  have hΛQ := hΛ
  rw [hQ, mem_lcb_iff] at hΛ
  obtain ⟨⟨hΛV, hΛe⟩, -, hΛl⟩ := hΛ
  refine exists_nhds_of_directions hconv hΛQ ?_
  intro b hb hbsupp
  rw [direction_affineSpan] at hb
  have hb_cart : IsCartierCombination b := by
    have hle : vectorSpan ℝ Q ≤ Helpers_lem_bcv_add_divisor_avoiding_centres.cartierSubmodule X :=
      vectorSpan_le_of_forall fun x hx y hy => by
        rw [Helpers_lem_bcv_add_divisor_avoiding_centres.mem_cartierSubmodule]
        have := Helpers_lem_bcv_model_dlt_perturbation.isCartierCombination_smul_add (hQC x hx)
          (hQC y hy) 1 (-1)
        convert this using 1
        simp only [one_smul, neg_smul]
        abel
    exact Helpers_lem_bcv_add_divisor_avoiding_centres.mem_cartierSubmodule.1 (hle hb)
  have hb_lvl : ∀ P (c : ℝ), (∀ Θ ∈ Q, Θ P = c) → b P = 0 := by
    intro P c hc
    have hle : vectorSpan ℝ Q ≤ LinearMap.ker (Finsupp.lapply P : RDivisor X →ₗ[ℝ] ℝ) :=
      vectorSpan_le_of_forall fun x hx y hy => by
        rw [LinearMap.mem_ker]
        simp [hc x hx, hc y hy]
    have := hle hb
    simpa using this
  have hb_S : ∀ P, (Divisor.toRDivisor S) P = 1 → b P = 0 := fun P hP =>
    hb_lvl P 1 fun Θ hΘ => hS1 Θ hΘ P hP
  have hb_A : ∀ P, Ar P ≠ 0 → b P = 0 := fun P hP =>
    hb_lvl P (Ar P) fun Θ hΘ => hA1 Θ hΘ P hP
  have hb_V : b ∈ W'.direction := by
    have hle : vectorSpan ℝ Q ≤ W'.direction :=
      vectorSpan_le_of_forall fun x hx y hy => by
        rw [hQ, mem_lcb_iff] at hx hy
        have hx' : x - base ∈ W' := by
          have h := hx.1.1
          rw [← hW'] at h
          exact h
        have hy' : y - base ∈ W' := by
          have h := hy.1.1
          rw [← hW'] at h
          exact h
        have := AffineSubspace.vsub_mem_direction hx' hy'
        simpa using this
    exact hle hb
  have hΛ01 : ∀ P, 0 ≤ Λ P ∧ Λ P ≤ 1 := hΛdlt.isBoundary
  have hSfl : ∀ P, (S.coeff P : ℤ) = ⌊Λ P⌋ := fun P => by
    have := DivisorWithCoeffs.coeff_roundDown Λ P
    rw [hΛS] at this
    exact this
  have hΛ1 : ∀ P, Λ P = 1 → (Divisor.toRDivisor S) P = 1 := fun P hP => by
    rw [hSP, hSfl, hP]; simp
  have hsupp : ∀ P, b P ≠ 0 → Λ P ≠ 0 ∧ Λ P ≠ 1 := fun P hP =>
    ⟨hbsupp P hP, fun h1 => hP (hb_S P (hΛ1 P h1))⟩
  obtain ⟨s₀, hs₀, hs₀'⟩ := exists_pos_isLogCanonical_add_smul_of_isCartierCombination hΛdlt hb_cart
    (fun P hP => hsupp P hP) hK hΛl.2.2.1
  obtain ⟨s₁, hs₁, hs₁'⟩ :=
    Helpers_lem_bcv_model_dlt_perturbation.exists_pos_forall_isBoundary_add_smul hΛdlt.isBoundary
      (fun P hP => hsupp P hP)
  refine ⟨min s₀ s₁, lt_min hs₀ hs₁, ?_⟩
  have hs0 : 0 ≤ min s₀ s₁ := (lt_min hs₀ hs₁).le
  have hlc := hs₀' (min s₀ s₁) hs0 (min_le_left _ _)
  obtain ⟨hbd, -⟩ := hs₁' (min s₀ s₁) hs0 (min_le_right _ _)
  rw [hQ, mem_lcb_iff]
  refine ⟨⟨?_, ?_⟩, isLogPair_of_isLogCanonical hlc, hlc⟩
  · rw [← hW']
    have hΛW : Λ - base ∈ W' := by
      rw [← hW'] at hΛV
      exact hΛV
    have := AffineSubspace.vadd_mem_of_mem_direction (W'.direction.smul_mem (min s₀ s₁) hb_V) hΛW
    have e : Λ + (min s₀ s₁) • b - base = (min s₀ s₁) • b +ᵥ (Λ - base) := by
      simp only [vadd_eq_add]
      abel
    rw [e]
    exact this
  · refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
    have h1 : ((Λ + (min s₀ s₁) • b) - base) P = Λ P + (min s₀ s₁) * b P - (Divisor.toRDivisor S P + Ar P) := by
      simp [hbase, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply]
    show 0 ≤ ((Λ + (min s₀ s₁) • b) - base) P
    rw [h1]
    by_cases hSP1 : (Divisor.toRDivisor S) P = 1
    · have hAP : Ar P = 0 := by
        by_contra h
        rw [hSA P h] at hSP1
        norm_num at hSP1
      rw [hS1 Λ hΛQ P hSP1, hb_S P hSP1, hSP1, hAP]
      norm_num
    · by_cases hAP : Ar P ≠ 0
      · rw [hA1 Λ hΛQ P hAP, hb_A P hAP, hSA P hAP]
        simp
      · push Not at hAP
        have hS0 : (Divisor.toRDivisor S) P = 0 := by
          rw [hSP, hSfl]
          have h0 := hΛ01 P
          have : ⌊Λ P⌋ = 0 ∨ ⌊Λ P⌋ = 1 := by
            have h2 : 0 ≤ ⌊Λ P⌋ := Int.floor_nonneg.2 h0.1
            have h3 : ⌊Λ P⌋ ≤ 1 := by
              have := Int.floor_le_floor (hΛ01 P).2
              simpa using this
            omega
          rcases this with h | h
          · rw [h]; simp
          · exfalso; apply hSP1; rw [hSP, hSfl, h]; simp
        have := (hbd P).1
        have h2 : (Λ + (min s₀ s₁) • b) P = Λ P + (min s₀ s₁) * b P := by
          simp [Finsupp.add_apply, Finsupp.smul_apply]
        rw [hS0, hAP]
        change 0 ≤ (Λ + (min s₀ s₁) • b) P at this
        linarith

private theorem cart_zero : IsCartierCombination (0 : RDivisor X) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

private theorem cart_add {D D' : RDivisor X} (h : IsCartierCombination D)
    (h' : IsCartierCombination D') : IsCartierCombination (D + D') := by
  simpa using Helpers_lem_bcv_model_dlt_perturbation.isCartierCombination_smul_add h h' 1 1

private theorem cart_smul {D : RDivisor X} (h : IsCartierCombination D) (a : ℝ) :
    IsCartierCombination (a • D) := by
  simpa using Helpers_lem_bcv_model_dlt_perturbation.isCartierCombination_smul_add h cart_zero a 0

private theorem cart_sub {D D' : RDivisor X} (h : IsCartierCombination D)
    (h' : IsCartierCombination D') : IsCartierCombination (D - D') := by
  simpa [sub_eq_add_neg] using cart_add h (by simpa using cart_smul h' (-1))

private theorem cart_sum {ι : Type*} (s : Finset ι) (f : ι → RDivisor X)
    (h : ∀ i ∈ s, IsCartierCombination (f i)) : IsCartierCombination (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cart_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact cart_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem cart_toR_divisor {D : Divisor X} (h : D.IsCartier) :
    IsCartierCombination (Divisor.toRDivisor D) :=
  ⟨1, fun _ => 1, fun _ => D, fun _ => h, by simp [← toRDivisor_eq_mapCoeffs]⟩

/-- A `ℚ`-Cartier `ℚ`-divisor is `ℝ`-Cartier. -/
private theorem isCartierCombination_toRDivisor_of_isQCartier' {D : QDivisor X}
    (hD : D.IsQCartier) : IsCartierCombination (QDivisor.toRDivisor D) := by
  obtain ⟨m, hm, D', hD', hD'c⟩ := hD.exists_pos
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨1, fun _ => (m : ℝ)⁻¹, fun _ => D', fun _ => hD'c, ?_⟩
  rw [Fin.sum_univ_one]
  ext P
  have hP := congrArg (fun F : QDivisor X => F P) hD'
  change ((D' P : ℤ) : ℚ) = ((m : ℤ) : ℚ) * D P at hP
  change ((D P : ℚ) : ℝ) = (m : ℝ)⁻¹ * ((D' P : ℤ) : ℝ)
  have h2 : ((D' P : ℤ) : ℝ) = (m : ℝ) * ((D P : ℚ) : ℝ) := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hP
    simpa using this
  rw [h2, ← mul_assoc, inv_mul_cancel₀ hm', one_mul]

/-- **The dlt core.** If `(X, Δ)` is lc, `Δ - A - S ≥ 0`, `⌊Δr⌋ = S` and `Δr` is dlt, then
`(1 - ε)(Δ - A) + ε Δr` is dlt, and its non-klt centres are non-klt centres of `Δr`. -/
private theorem dlt_comb_aux [CharZero k] {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) {S : Divisor X} (Δr : QDivisor X)
    (hΔr : IsDivisoriallyLogTerminal sX (QDivisor.toRDivisor Δr))
    (hΔrS : DivisorWithCoeffs.roundDown (QDivisor.toRDivisor Δr) = S)
    (hΔrK : IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor Δr))
    (A : QDivisor X) (hA0 : ∀ P, 0 ≤ A P) (hAC : IsCartierCombination (QDivisor.toRDivisor A))
    (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) {Δ : RDivisor X}
    (hΔe : DivisorWithCoeffs.IsEffective (Δ - (Divisor.toRDivisor S + QDivisor.toRDivisor A)))
    (hΔlc : IsLogCanonical sX n K Δ) :
    IsDivisoriallyLogTerminal sX ((1 - (ε : ℝ)) • (Δ - QDivisor.toRDivisor A) +
        (ε : ℝ) • QDivisor.toRDivisor Δr) ∧
      (∀ W : Set X, IsNonKltCentre sX ((1 - (ε : ℝ)) • (Δ - QDivisor.toRDivisor A) +
        (ε : ℝ) • QDivisor.toRDivisor Δr) W → IsNonKltCentre sX (QDivisor.toRDivisor Δr) W) ∧
      (∀ P, 0 ≤ (Δ - QDivisor.toRDivisor A) P ∧ (Δ - QDivisor.toRDivisor A) P ≤ 1) ∧
      (∀ P : Mori.PrimeDivisor X, (QDivisor.toRDivisor Δr).coeff P = 1 →
        (Δ - QDivisor.toRDivisor A).coeff P = 1) := by
  have hSP : ∀ P, 0 ≤ (Divisor.toRDivisor S) P := fun P => by
    have h1 := DivisorWithCoeffs.coeff_roundDown (QDivisor.toRDivisor Δr) P
    rw [hΔrS] at h1
    have h2 : (Divisor.toRDivisor S) P = ((S.coeff P : ℤ) : ℝ) := Divisor.coeff_toRDivisor S P
    have h3 : ((S.coeff P : ℤ) : ℝ) = ((⌊(QDivisor.toRDivisor Δr) P⌋ : ℤ) : ℝ) := by
      exact_mod_cast h1
    rw [h2, h3]
    exact_mod_cast Int.floor_nonneg.2 (hΔr.isBoundary P).1
  have hΘ0 : 0 ≤ Δ - QDivisor.toRDivisor A := fun P => by
    have h1 := DivisorWithCoeffs.isEffective_iff_nonneg.1 hΔe P
    have h2 : (Δ - (Divisor.toRDivisor S + QDivisor.toRDivisor A)) P =
        Δ P - ((Divisor.toRDivisor S) P + (QDivisor.toRDivisor A) P) := by
      simp [Finsupp.sub_apply, Finsupp.add_apply]
    have h3 : (Δ - QDivisor.toRDivisor A) P = Δ P - (QDivisor.toRDivisor A) P := by
      simp [Finsupp.sub_apply]
    have := hSP P
    show 0 ≤ (Δ - QDivisor.toRDivisor A) P
    rw [h3]
    have h4 : 0 ≤ Δ P - ((Divisor.toRDivisor S) P + (QDivisor.toRDivisor A) P) := h2 ▸ h1
    linarith
  have hΘle : Δ - QDivisor.toRDivisor A ≤ Δ := fun P => by
    have : (Δ - QDivisor.toRDivisor A) P = Δ P - (QDivisor.toRDivisor A) P := by
      simp [Finsupp.sub_apply]
    rw [this, LinDlt.toR_apply]
    have := hA0 P
    have h5 : (0 : ℝ) ≤ ((A P : ℚ) : ℝ) := by exact_mod_cast this
    linarith
  have hΘC : IsCartierCombination (Divisor.toRDivisor K + (Δ - QDivisor.toRDivisor A)) := by
    have e : Divisor.toRDivisor K + (Δ - QDivisor.toRDivisor A) =
        (Divisor.toRDivisor K + Δ) - QDivisor.toRDivisor A := by abel
    rw [e]
    exact cart_sub hΔlc.2.2.1 hAC
  have hlc₁ := IsLogCanonical.of_le hΔlc hΘ0 hΘle hΘC
  have hlc₂ := hΔr.isLogCanonical hK hΔrK
  have hfloor : ∀ P : Mori.PrimeDivisor X, (QDivisor.toRDivisor Δr).coeff P = 1 →
      (Δ - QDivisor.toRDivisor A).coeff P = 1 := fun P hP => by
    have h1 := DivisorWithCoeffs.coeff_roundDown (QDivisor.toRDivisor Δr) P
    rw [hΔrS, show (QDivisor.toRDivisor Δr).coeff P = 1 from hP] at h1
    have hS1 : (Divisor.toRDivisor S) P = 1 := by
      have h2 : (Divisor.toRDivisor S) P = ((S.coeff P : ℤ) : ℝ) := Divisor.coeff_toRDivisor S P
      rw [h2, h1]; simp
    have h1' := DivisorWithCoeffs.isEffective_iff_nonneg.1 hΔe P
    have h2 : (Δ - (Divisor.toRDivisor S + QDivisor.toRDivisor A)) P =
        Δ P - ((Divisor.toRDivisor S) P + (QDivisor.toRDivisor A) P) := by
      simp [Finsupp.sub_apply, Finsupp.add_apply]
    have h2' : 0 ≤ Δ P - ((Divisor.toRDivisor S) P + (QDivisor.toRDivisor A) P) := h2 ▸ h1'
    have hΔ1 := (hΔlc.1.isBoundary P).2
    have hA : 0 ≤ (QDivisor.toRDivisor A) P := by
      rw [LinDlt.toR_apply]; exact_mod_cast hA0 P
    have h3 : (Δ - QDivisor.toRDivisor A).coeff P = Δ P - (QDivisor.toRDivisor A) P :=
      Finsupp.sub_apply _ _ _
    rw [h3]
    change Δ P ≤ 1 at hΔ1
    linarith
  have ht0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  have ht1 : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  exact ⟨IsDivisoriallyLogTerminal.one_sub_smul_add_smul hlc₁ hΔr hΔrK hfloor ht0 ht1,
    fun W hW => IsNonKltCentre.of_smul_add_smul hlc₁ hlc₂ ht0 ht1 hW,
    fun P => ⟨hΘ0 P, (hΘle P).trans (hΔlc.1.isBoundary P).2⟩, hfloor⟩

/-- **The round-down of `Ψ`.** For `η ≤ ε δ / 2` the round-down of
`(1 - ε)(Δ - A) + ε Δr + η H` is `⌊Δr⌋`. -/
private theorem roundDown_psi_eq {S : Divisor X} (Δr : QDivisor X)
    (hΔrb : ∀ P, 0 ≤ (QDivisor.toRDivisor Δr) P ∧ (QDivisor.toRDivisor Δr) P ≤ 1)
    (hΔrS : DivisorWithCoeffs.roundDown (QDivisor.toRDivisor Δr) = S) (A : RDivisor X)
    (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (H : Divisor X)
    (hH01 : ∀ P, H.coeff P = 0 ∨ H.coeff P = 1) (η : ℝ) (hη0 : 0 ≤ η) {δ : ℝ} (hδ : 0 < δ)
    (hδle : ∀ P, (QDivisor.toRDivisor Δr) P < 1 → δ ≤ 1 - (QDivisor.toRDivisor Δr) P)
    (hηδ : η ≤ (ε : ℝ) * δ / 2) {Δ : RDivisor X}
    (hΘ : ∀ P, 0 ≤ (Δ - A) P ∧ (Δ - A) P ≤ 1)
    (hΘeq : ∀ P, (QDivisor.toRDivisor Δr) P = 1 → (Δ - A) P = 1)
    (hΨ1 : ∀ P, ((1 - (ε : ℝ)) • (Δ - A) + (ε : ℝ) • QDivisor.toRDivisor Δr +
      η • Divisor.toRDivisor H) P ≤ 1) :
    DivisorWithCoeffs.roundDown ((1 - (ε : ℝ)) • (Δ - A) + (ε : ℝ) • QDivisor.toRDivisor Δr +
      η • Divisor.toRDivisor H) = S := by
  refine Finsupp.ext fun P => ?_
  have h1 : ((DivisorWithCoeffs.roundDown ((1 - (ε : ℝ)) • (Δ - A) +
      (ε : ℝ) • QDivisor.toRDivisor Δr + η • Divisor.toRDivisor H)).coeff P : ℤ) =
      ⌊((1 - (ε : ℝ)) • (Δ - A) + (ε : ℝ) • QDivisor.toRDivisor Δr +
        η • Divisor.toRDivisor H) P⌋ := DivisorWithCoeffs.coeff_roundDown _ P
  have hHP : (Divisor.toRDivisor H) P = ((H.coeff P : ℤ) : ℝ) := Divisor.coeff_toRDivisor H P
  have hH0 : 0 ≤ (Divisor.toRDivisor H) P ∧ (Divisor.toRDivisor H) P ≤ 1 := by
    rw [hHP]; rcases hH01 P with h | h <;> simp [h]
  have hexp : ((1 - (ε : ℝ)) • (Δ - A) + (ε : ℝ) • QDivisor.toRDivisor Δr +
      η • Divisor.toRDivisor H) P = (1 - (ε : ℝ)) * (Δ - A) P +
        (ε : ℝ) * (QDivisor.toRDivisor Δr) P + η * (Divisor.toRDivisor H) P := by
    simp [Finsupp.add_apply, Finsupp.smul_apply]
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hε1' : (ε : ℝ) ≤ 1 := by exact_mod_cast hε1
  have hS : (S.coeff P : ℤ) = ⌊(QDivisor.toRDivisor Δr) P⌋ := by
    have h2 : ((DivisorWithCoeffs.roundDown (QDivisor.toRDivisor Δr)).coeff P : ℤ) =
        ⌊(QDivisor.toRDivisor Δr) P⌋ := DivisorWithCoeffs.coeff_roundDown _ P
    rw [hΔrS] at h2
    exact h2
  change (DivisorWithCoeffs.roundDown _).coeff P = S.coeff P
  rw [h1, hS]
  have hb := hΔrb P
  have hΘP := hΘ P
  have hΨ := hΨ1 P
  rw [hexp] at hΨ ⊢
  by_cases hP1 : (QDivisor.toRDivisor Δr) P = 1
  · have hT := hΘeq P hP1
    rw [hP1, hT] at hΨ ⊢
    have : (1 - (ε : ℝ)) * 1 + (ε : ℝ) * 1 + η * (Divisor.toRDivisor H) P = 1 := by
      have : 0 ≤ η * (Divisor.toRDivisor H) P := mul_nonneg hη0 hH0.1
      linarith
    rw [this]
  · have hlt : (QDivisor.toRDivisor Δr) P < 1 := lt_of_le_of_ne hb.2 hP1
    have hd := hδle P hlt
    have hfl : ⌊(QDivisor.toRDivisor Δr) P⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hb.1, by simpa using hlt⟩
    rw [hfl]
    refine Int.floor_eq_zero_iff.2 ⟨?_, ?_⟩
    · have := mul_nonneg (sub_nonneg.2 hε1') hΘP.1
      have := mul_nonneg hε0'.le hb.1
      have := mul_nonneg hη0 hH0.1
      linarith
    · have h3 : (1 - (ε : ℝ)) * (Δ - A) P ≤ 1 - (ε : ℝ) :=
        calc (1 - (ε : ℝ)) * (Δ - A) P ≤ (1 - (ε : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hΘP.2 (sub_nonneg.2 hε1')
          _ = 1 - (ε : ℝ) := mul_one _
      have h4 : (ε : ℝ) * (QDivisor.toRDivisor Δr) P ≤ (ε : ℝ) * (1 - δ) := by
        apply mul_le_mul_of_nonneg_left _ hε0'.le
        linarith
      have h5 : η * (Divisor.toRDivisor H) P ≤ η := by
        calc η * (Divisor.toRDivisor H) P ≤ η * 1 := mul_le_mul_of_nonneg_left hH0.2 hη0
          _ = η := mul_one _
      have h6 : 0 < (ε : ℝ) * δ := mul_pos hε0' hδ
      linarith

/-- The divisor with coefficients `x i` along the distinct prime divisors `E i`. -/
private noncomputable def embCoeff {r : ℕ} (E : Fin r → Mori.PrimeDivisor X) :
    (Fin r → ℝ) →ₗ[ℝ] RDivisor X :=
  Fintype.linearCombination ℝ (fun i => Finsupp.single (E i) (1 : ℝ))

private theorem embCoeff_coeffs {r : ℕ} {E : Fin r → Mori.PrimeDivisor X}
    (hE : Function.Injective E) {Δ : RDivisor X}
    (hcov : ∀ Γ, Δ.coeff Γ ≠ 0 → Γ ∈ Set.range E) :
    embCoeff E (fun i => Δ.coeff (E i)) = Δ := by
  classical
  refine Finsupp.ext fun Γ => ?_
  rw [embCoeff, Fintype.linearCombination_apply, Finsupp.finset_sum_apply]
  simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hΓ : Γ ∈ Set.range E
  · obtain ⟨i₀, rfl⟩ := hΓ
    rw [Finset.sum_eq_single i₀]
    · simp [DivisorWithCoeffs.coeff_apply]
    · intro j _ hj
      simp [hE.ne hj]
    · simp
  · have h0 : Δ Γ = 0 := by
      by_contra h
      exact hΓ (hcov Γ h)
    rw [h0]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : E j ≠ Γ := fun h => hΓ ⟨j, h⟩
    simp [this]

/-- **Uniform dlt for `Ψ`.** There is `η₀ > 0` such that for `0 ≤ η ≤ η₀` all the boundaries
`(1 - ε)(Δ - A) + ε Δr + η H` with `Δ` an lc boundary of the family are dlt. -/
private theorem exists_eta_dlt [CharZero k] {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) (hXq : Mori.IsQuasiProjectiveVariety k sX)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V) {S : Divisor X}
    (Δr : QDivisor X) (hΔr : IsDivisoriallyLogTerminal sX (QDivisor.toRDivisor Δr))
    (hΔrS : DivisorWithCoeffs.roundDown (QDivisor.toRDivisor Δr) = S)
    (hΔrK : IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor Δr))
    (A : QDivisor X) (hA0 : ∀ P, 0 ≤ A P) (hAC : IsCartierCombination (QDivisor.toRDivisor A))
    (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (H : Divisor X) (hHc : H.IsCartier)
    (hH01 : ∀ P, H.coeff P = 0 ∨ H.coeff P = 1)
    (hHW : ∀ W : Set X, IsNonKltCentre sX (QDivisor.toRDivisor Δr) W →
      ¬ W ⊆ (H.supp : Set X)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 ≤ η → η ≤ η₀ →
      ∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + QDivisor.toRDivisor A) V,
        IsDivisoriallyLogTerminal sX ((1 - (ε : ℝ)) • (Δ - QDivisor.toRDivisor A) +
          (ε : ℝ) • QDivisor.toRDivisor Δr + η • Divisor.toRDivisor H) := by
  classical
  have e : Divisor.toRDivisor S + QDivisor.toRDivisor A =
      QDivisor.toRDivisor (Divisor.toQDivisor S + A) := by
    rw [map_add, QDivisor.toRDivisor_toQDivisor]
  obtain ⟨r, E, hEinj, hcov, hpoly⟩ :=
    RDivisor.IsRationalAffineSubspace.isRationalPolytope_logCanonicalBoundaries hXq hV n K
      (Divisor.toQDivisor S + A)
  rw [← e] at hcov hpoly
  obtain ⟨Vf, hVf⟩ := MMP.IsRationalPolytope.exists_finset_eq_convexHull hpoly
  have hC : IsCompact ((fun D : RDivisor X => fun i => D.coeff (E i)) ''
      logCanonicalBoundaries sX n K (Divisor.toRDivisor S + QDivisor.toRDivisor A) V) := by
    rw [hVf]
    exact (Set.toFinite _).isCompact_convexHull (𝕜 := ℝ)
  let f : (Fin r → ℝ) →ᵃ[ℝ] RDivisor X :=
    { toFun := fun x => (1 - (ε : ℝ)) • embCoeff E x +
        ((ε : ℝ) • QDivisor.toRDivisor Δr - (1 - (ε : ℝ)) • QDivisor.toRDivisor A)
      linear := (1 - (ε : ℝ)) • embCoeff E
      map_vadd' := by
        intro p v
        simp only [vadd_eq_add, map_add, smul_add, LinearMap.smul_apply]
        abel }
  have hf : ∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + QDivisor.toRDivisor A) V,
      f (fun i => Δ.coeff (E i)) = (1 - (ε : ℝ)) • (Δ - QDivisor.toRDivisor A) +
        (ε : ℝ) • QDivisor.toRDivisor Δr := by
    intro Δ hΔ
    have hc := hcov Δ hΔ
    have h1 := embCoeff_coeffs hEinj hc
    show (1 - (ε : ℝ)) • embCoeff E (fun i => Δ.coeff (E i)) +
        ((ε : ℝ) • QDivisor.toRDivisor Δr - (1 - (ε : ℝ)) • QDivisor.toRDivisor A) = _
    rw [h1]
    module
  have hmem : ∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + QDivisor.toRDivisor A) V,
      IsDivisoriallyLogTerminal sX (f (fun i => Δ.coeff (E i))) ∧
        ∀ W : Set X, IsNonKltCentre sX (f (fun i => Δ.coeff (E i))) W →
          IsNonKltCentre sX (QDivisor.toRDivisor Δr) W := by
    intro Δ hΔ
    rw [hf Δ hΔ]
    have hΔ' := hΔ
    rw [mem_lcb_iff] at hΔ'
    obtain ⟨h1, h2, -⟩ := dlt_comb_aux hK Δr hΔr hΔrS hΔrK A hA0 hAC ε hε0 hε1 hΔ'.1.2 hΔ'.2.2
    exact ⟨h1, h2⟩
  have hHeff : (Divisor.toRDivisor H).IsEffective :=
    DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => by
      have h0 : (Divisor.toRDivisor H) P = ((H.coeff P : ℤ) : ℝ) := Divisor.coeff_toRDivisor H P
      show 0 ≤ (Divisor.toRDivisor H) P
      rw [h0]
      rcases hH01 P with h | h <;> simp [h]
  have hsupp : ((Divisor.toRDivisor H).supp : Set X) = (H.supp : Set X) := by
    rw [Divisor.supp_toRDivisor]
  obtain ⟨η₀, hη₀, hη⟩ := exists_pos_forall_isDivisoriallyLogTerminal_add_smul_of_isCompact sX f
    (C := (fun D : RDivisor X => fun i => D.coeff (E i)) ''
      logCanonicalBoundaries sX n K (Divisor.toRDivisor S + QDivisor.toRDivisor A) V) hC
    (n := n) (K := K)
    (by
      rintro x ⟨Δ, hΔ, rfl⟩
      have hΔ' := hΔ
      rw [mem_lcb_iff] at hΔ'
      obtain ⟨-, -, hlc⟩ := hΔ'
      have hΘC : IsCartierCombination (Divisor.toRDivisor K + (Δ - QDivisor.toRDivisor A)) := by
        have e2 : Divisor.toRDivisor K + (Δ - QDivisor.toRDivisor A) =
            (Divisor.toRDivisor K + Δ) - QDivisor.toRDivisor A := by abel
        rw [e2]
        exact cart_sub hlc.2.2.1 hAC
      have hC : IsCartierCombination (Divisor.toRDivisor K + ((1 - (ε : ℝ)) •
          (Δ - QDivisor.toRDivisor A) + (ε : ℝ) • QDivisor.toRDivisor Δr)) := by
        have := Helpers_lem_bcv_model_dlt_perturbation.isCartierCombination_smul_add hΘC hΔrK
          (1 - (ε : ℝ)) (ε : ℝ)
        convert this using 1
        module
      exact (hmem Δ hΔ).1.isLogCanonical hK (by rw [hf Δ hΔ]; exact hC))
    hHeff (cart_toR_divisor hHc)
    (by
      rintro x ⟨Δ, hΔ, rfl⟩ W hW
      rw [hsupp]
      exact hHW W ((hmem Δ hΔ).2 W hW))
  refine ⟨η₀, hη₀, fun η hη0 hηle Δ hΔ => ?_⟩
  have := hη _ ⟨Δ, hΔ, rfl⟩ (hmem Δ hΔ).1 η ⟨hη0, hηle⟩
  rwa [hf Δ hΔ] at this

/-- Positive multiples of relatively ample `ℝ`-divisors are relatively ample. -/
private theorem isRelativelyAmple_smul'' {U : Scheme.{u}} {π : X ⟶ U} {D : RDivisor X}
    (h : IsRelativelyAmple π D) {c : ℝ} (hc : 0 < c) : IsRelativelyAmple π (c • D) := by
  obtain ⟨m, a, H, hm, ha, hH, rfl⟩ := h
  refine ⟨m, fun i => c * a i, H, hm, fun i => mul_pos hc (ha i), hH, ?_⟩
  simp [Finset.smul_sum, smul_smul]

/-- **Choice of `ε`.** The divisors `(1 - 2ε) A + ε Nᵢ` are `π`-ample for small `ε`. -/
private theorem exists_eps_ample {U : Scheme.{u}} {sU : U ⟶ Spec (.of k)}
    (hXn : IsNormalVariety k sX) (hUn : IsNormalVariety k sU) (π : X ⟶ U) [IsProper π]
    (hπ : π ≫ sU = sX) {A : QDivisor X} (hAπ : IsRelativelyAmple π (QDivisor.toRDivisor A))
    {m : ℕ} (N : Fin m → QDivisor X) (hN : ∀ i, IsCartierCombination (QDivisor.toRDivisor (N i))) :
    ∃ ε : ℚ, 0 < ε ∧ ε ≤ 1 / 4 ∧ ∀ i, IsRelativelyAmple π
      (QDivisor.toRDivisor ((1 - 2 * ε) • A + ε • N i)) := by
  classical
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_isRelativelyAmple_add_sum_smul k sX sU hXn hUn π hπ hAπ
    (fun i => QDivisor.toRDivisor (N i)) hN
  obtain ⟨ε, hε0, hε1⟩ := exists_rat_btwn (show (0 : ℝ) < min (1 / 4) (δ / 2) by positivity)
  have hε14 : (ε : ℝ) < 1 / 4 := lt_of_lt_of_le hε1 (min_le_left _ _)
  have hεδ : (ε : ℝ) < δ / 2 := lt_of_lt_of_le hε1 (min_le_right _ _)
  refine ⟨ε, by exact_mod_cast hε0, ?_, fun i => ?_⟩
  · have : (ε : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := by push_cast; exact hε14.le
    exact_mod_cast this
  · set s : ℝ := (ε : ℝ) / (1 - 2 * (ε : ℝ)) with hs
    have h12 : 0 < 1 - 2 * (ε : ℝ) := by linarith
    have hsδ : |s| < δ := by
      rw [abs_of_nonneg (by positivity)]
      rw [hs, div_lt_iff₀ h12]
      nlinarith
    have hamp := hδ' (Pi.single i s) (fun j => by
      by_cases hj : j = i
      · subst hj; simpa using hsδ
      · simp [hj, hδ])
    have hsum : ∑ j, (Pi.single i s : Fin m → ℝ) j • QDivisor.toRDivisor (N j) =
        s • QDivisor.toRDivisor (N i) := by
      simp [Pi.single_apply]
    rw [hsum] at hamp
    have := isRelativelyAmple_smul'' hamp h12
    have hε_eq : (1 - 2 * (ε : ℝ)) * s = (ε : ℝ) := by
      rw [hs]; field_simp
    have e : QDivisor.toRDivisor ((1 - 2 * ε) • A + ε • N i) =
        (1 - 2 * (ε : ℝ)) • (QDivisor.toRDivisor A + s • QDivisor.toRDivisor (N i)) := by
      simp only [map_add, LinDlt.toR_smul, smul_add, smul_smul, hε_eq]
      push_cast
      rfl
    rw [e]
    exact this

/-- **Choice of `η`.** The divisor `ε A - η H` is `π`-ample for small `η ≥ 0`. -/
private theorem exists_eta_ample {U : Scheme.{u}} {sU : U ⟶ Spec (.of k)}
    (hXn : IsNormalVariety k sX) (hUn : IsNormalVariety k sU) (π : X ⟶ U) [IsProper π]
    (hπ : π ≫ sU = sX) {A : QDivisor X} (hAπ : IsRelativelyAmple π (QDivisor.toRDivisor A))
    (ε : ℚ) (hε0 : 0 < ε) (H : Divisor X) (hHc : H.IsCartier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ η : ℚ, 0 ≤ η → (η : ℝ) < δ →
      IsRelativelyAmple π (QDivisor.toRDivisor (nDiv A H ε η)) := by
  classical
  have hεA : IsRelativelyAmple π ((ε : ℝ) • QDivisor.toRDivisor A) :=
    isRelativelyAmple_smul'' hAπ (by exact_mod_cast hε0)
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_isRelativelyAmple_add_sum_smul k sX sU hXn hUn π hπ hεA
    (fun _ : Unit => Divisor.toRDivisor H) (fun _ => cart_toR_divisor hHc)
  refine ⟨δ, hδ, fun η hη0 hηδ => ?_⟩
  have := hδ' (fun _ => -(η : ℝ)) (fun _ => by
    rw [abs_neg, abs_of_nonneg (by exact_mod_cast hη0)]; exact hηδ)
  simp only [Finset.univ_unique, Finset.sum_singleton] at this
  convert this using 1
  simp only [nDiv, map_sub, LinDlt.toR_smul, QDivisor.toRDivisor_toQDivisor]
  module

/-- **A rational simplex containing the log canonical boundaries.** -/
private theorem exists_simplex_data [CharZero k] {n : ℕ} {K : Divisor X}
    (hXn : IsNormalVariety k sX) (hK : K.IsCanonicalDivisor sX n)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V) (B : QDivisor X)
    (Δr : QDivisor X)
    (hΔrK : IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor Δr)) :
    ∃ (m : ℕ) (c : Fin m → QDivisor X) (μ : Fin m → (RDivisor X →ᵃ[ℝ] ℝ)),
      (∀ i, IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor (c i))) ∧
      (∀ i (Q : QDivisor X), ∃ q : ℚ, μ i (QDivisor.toRDivisor Q) = q) ∧
      (∀ D, ∑ i, μ i D = 1) ∧
      (∀ i j, μ i (QDivisor.toRDivisor (c j)) = if i = j then 1 else 0) ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (QDivisor.toRDivisor B) V,
        (∀ i, 0 < μ i Δ) ∧ Δ = ∑ j, μ j Δ • QDivisor.toRDivisor (c j)) := by
  classical
  by_cases hne : (logCanonicalBoundaries sX n K (QDivisor.toRDivisor B) V).Nonempty
  swap
  · refine ⟨1, fun _ => Δr, fun _ => affFun ∅ (fun _ => 0) 1, fun _ => hΔrK,
      fun _ Q => affFun_rat _ _ _ Q, fun D => ?_, fun i j => ?_, fun Δ hΔ => ?_⟩
    · simp [affFun_apply]
    · have : i = j := Subsingleton.elim _ _
      simp [affFun_apply, this]
    · exact absurd ⟨Δ, hΔ⟩ hne
  have hVt : RDivisor.IsRationalAffineSubspace (QDivisor.toRDivisor B +ᵥ V) := by
    obtain ⟨p, D₀, D, hVeq⟩ := hV
    refine ⟨p, B + D₀, D, ?_⟩
    rw [hVeq]
    ext Δ
    simp only [Set.mem_vadd_set, Set.mem_range, vadd_eq_add, map_add]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, by rw [add_assoc]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨t, rfl⟩, by rw [add_assoc]⟩
  have hsub : logCanonicalBoundaries sX n K (QDivisor.toRDivisor B) V ⊆
      {Θ ∈ QDivisor.toRDivisor B +ᵥ V | IsCartierCombination (Divisor.toRDivisor K + Θ)} := by
    intro Θ hΘ
    rw [mem_lcb_iff] at hΘ
    exact ⟨⟨Θ - QDivisor.toRDivisor B, hΘ.1.1, by simp⟩, hΘ.2.2.2.2.1⟩
  rcases RDivisor.IsRationalAffineSubspace.eq_empty_or_isRationalAffineSubspace_sep hXn hK hVt with
    hemp | hC
  · obtain ⟨Θ, hΘ⟩ := hne
    have := hsub hΘ
    rw [hemp] at this
    exact this.elim
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℝ (vectorSpan ℝ
      {Θ ∈ QDivisor.toRDivisor B +ᵥ V | IsCartierCombination (Divisor.toRDivisor K + Θ)}) = d :=
    ⟨_, rfl⟩
  obtain ⟨c, hcC, hind, hbary⟩ :=
    RDivisor.IsRationalAffineSubspace.exists_rational_simplex_of_bounded hC hd hsub
      ⟨1, fun Θ hΘ P => by
        rw [mem_lcb_iff] at hΘ
        have := hΘ.2.2.1.isBoundary P
        rw [abs_le]
        exact ⟨by linarith [this.1], this.2⟩⟩
  obtain ⟨𝒬, h𝒬⟩ : ∃ 𝒬 : Finset (Mori.PrimeDivisor X),
      𝒬 = Finset.univ.biUnion (fun i => (c i).support) := ⟨_, rfl⟩
  have hsupp : ∀ j P, P ∉ 𝒬 → c j P = 0 := fun j P hP => by
    by_contra h
    exact hP (h𝒬 ▸ Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
  obtain ⟨a, b, hdual, hsumA, hsumb⟩ := exists_dual_rat' 𝒬 c hsupp hind
  refine ⟨d + 1, c, fun i => affFun 𝒬 (a i) (b i), fun i => (hcC i).2,
    fun i Q => affFun_rat _ _ _ Q, fun D => ?_, fun i j => ?_, fun Δ hΔ => ?_⟩
  · simp only [affFun_apply]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have h1 : ∀ P : 𝒬, ∑ i, (a i P : ℝ) * D P.1 = 0 := fun P => by
      rw [← Finset.sum_mul]
      have : ∑ i, (a i P : ℝ) = 0 := by exact_mod_cast hsumA P
      rw [this, zero_mul]
    rw [Finset.sum_congr rfl (fun P _ => h1 P)]
    have : ∑ i, (b i : ℝ) = 1 := by exact_mod_cast hsumb
    simp [this]
  · have := affFun_bary 𝒬 a b c hdual (Pi.single j 1) (by simp) i
    simpa [Pi.single_apply, eq_comm] using this
  · obtain ⟨w, hw0, hw1, hΔw⟩ := hbary Δ hΔ
    have hμ : ∀ i, affFun 𝒬 (a i) (b i) Δ = w i := fun i => by
      rw [hΔw]; exact affFun_bary 𝒬 a b c hdual w hw1 i
    refine ⟨fun i => by rw [hμ]; exact hw0 i, ?_⟩
    simp only [hμ]
    exact hΔw

/-- A positive uniform gap to `1` of the coefficients of `Δr` which are less than `1`. -/
private theorem exists_gap (Δr : QDivisor X)
    (hΔrb : ∀ P, 0 ≤ (QDivisor.toRDivisor Δr) P ∧ (QDivisor.toRDivisor Δr) P ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P, (QDivisor.toRDivisor Δr) P < 1 → δ ≤ 1 - (QDivisor.toRDivisor Δr) P := by
  classical
  set s : Finset (Mori.PrimeDivisor X) := Δr.support.filter (fun P => (QDivisor.toRDivisor Δr) P < 1)
    with hs
  by_cases hne : s.Nonempty
  · obtain ⟨P₀, hP₀, hmin⟩ := Finset.exists_min_image s (fun P => 1 - (QDivisor.toRDivisor Δr) P) hne
    have hP₀' : (QDivisor.toRDivisor Δr) P₀ < 1 := (Finset.mem_filter.1 hP₀).2
    refine ⟨1 - (QDivisor.toRDivisor Δr) P₀, by linarith, fun P hP => ?_⟩
    by_cases hPs : P ∈ s
    · exact hmin P hPs
    · have : P ∉ Δr.support := fun h => hPs (Finset.mem_filter.2 ⟨h, hP⟩)
      have h0 : Δr P = 0 := Finsupp.notMem_support_iff.1 this
      have : (QDivisor.toRDivisor Δr) P = 0 := by rw [LinDlt.toR_apply, h0]; simp
      rw [this]
      linarith [(hΔrb P₀).1]
  · refine ⟨1, one_pos, fun P hP => ?_⟩
    have : P ∉ Δr.support := fun h => hne ⟨P, Finset.mem_filter.2 ⟨h, hP⟩⟩
    have h0 : Δr P = 0 := Finsupp.notMem_support_iff.1 this
    have : (QDivisor.toRDivisor Δr) P = 0 := by rw [LinDlt.toR_apply, h0]; simp
    rw [this]; norm_num

/-- **Choice of `ε` and `η`.** -/
private theorem exists_eps_eta [CharZero k] {U : Scheme.{u}} {sU : U ⟶ Spec (.of k)}
    (hXn : IsNormalVariety k sX) (hUn : IsNormalVariety k sU) (π : X ⟶ U) [IsProper π]
    (hπ : π ≫ sU = sX) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) (hXq : Mori.IsQuasiProjectiveVariety k sX)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V) {S : Divisor X}
    (Δr : QDivisor X) (hΔr : IsDivisoriallyLogTerminal sX (QDivisor.toRDivisor Δr))
    (hΔrS : DivisorWithCoeffs.roundDown (QDivisor.toRDivisor Δr) = S)
    (hΔrK : IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor Δr))
    (A : QDivisor X) (hA0 : ∀ P, 0 ≤ A P) (hAq : A.IsQCartier)
    (hAπ : IsRelativelyAmple π (QDivisor.toRDivisor A))
    (H : Divisor X) (hHc : H.IsCartier)
    (hH01 : ∀ P, H.coeff P = 0 ∨ H.coeff P = 1)
    (hHW : ∀ W : Set X, IsNonKltCentre sX (QDivisor.toRDivisor Δr) W →
      ¬ W ⊆ (H.supp : Set X))
    {m : ℕ} (c : Fin m → QDivisor X)
    (hcK : ∀ i, IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor (c i))) :
    ∃ ε η : ℚ, 0 < ε ∧ ε ≤ 1 / 4 ∧ 0 < η ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + QDivisor.toRDivisor A) V,
        IsDivisoriallyLogTerminal sX (LinDlt.psi (QDivisor.toRDivisor A) Δr H ε η Δ) ∧
          DivisorWithCoeffs.roundDown (LinDlt.psi (QDivisor.toRDivisor A) Δr H ε η Δ) = S) ∧
      (∀ i, IsRelativelyAmple π (QDivisor.toRDivisor (mDiv A Δr (c i) ε)) ∧
        (mDiv A Δr (c i) ε).IsQCartier) ∧
      IsRelativelyAmple π (QDivisor.toRDivisor (nDiv A H ε η)) ∧ (nDiv A H ε η).IsQCartier := by
  classical
  have hAC : IsCartierCombination (QDivisor.toRDivisor A) :=
    isCartierCombination_toRDivisor_of_isQCartier' hAq
  have hN : ∀ i, IsCartierCombination (QDivisor.toRDivisor (c i - Δr)) := fun i => by
    have e : QDivisor.toRDivisor (c i - Δr) = (Divisor.toRDivisor K + QDivisor.toRDivisor (c i)) -
        (Divisor.toRDivisor K + QDivisor.toRDivisor Δr) := by
      rw [map_sub]; abel
    rw [e]; exact cart_sub (hcK i) hΔrK
  obtain ⟨ε, hε0, hε14, hεamp⟩ := exists_eps_ample hXn hUn π hπ hAπ (fun i => c i - Δr) hN
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  obtain ⟨η₀, hη₀, hdlt⟩ := exists_eta_dlt hK hXq hV Δr hΔr hΔrS hΔrK A hA0 hAC ε hε0
    (by linarith) H hHc hH01 hHW
  obtain ⟨δg, hδg, hgap⟩ := exists_gap Δr (fun P => by
    have := hΔr.isBoundary P
    exact this)
  obtain ⟨δa, hδa, hamp⟩ := exists_eta_ample hXn hUn π hπ hAπ ε hε0 H hHc
  obtain ⟨η, hη0, hη1⟩ := exists_rat_btwn (show (0 : ℝ) < min (min η₀ ((ε : ℝ) * δg / 2)) δa by
    positivity)
  have hη1a : (η : ℝ) < η₀ := lt_of_lt_of_le hη1 ((min_le_left _ _).trans (min_le_left _ _))
  have hη1b : (η : ℝ) < (ε : ℝ) * δg / 2 :=
    lt_of_lt_of_le hη1 ((min_le_left _ _).trans (min_le_right _ _))
  have hη1c : (η : ℝ) < δa := lt_of_lt_of_le hη1 (min_le_right _ _)
  have hη0' : (0 : ℝ) < η := hη0 |>.trans_le' le_rfl |> fun h => by
    simpa using h
  refine ⟨ε, η, hε0, hε14, by exact_mod_cast hη0', ?_, fun i => ⟨hεamp i, ?_⟩,
    hamp η (by exact_mod_cast hη0'.le) hη1c, ?_⟩
  · intro Δ hΔ
    have hd := hdlt (η : ℝ) hη0'.le hη1a.le Δ hΔ
    refine ⟨hd, ?_⟩
    have hΔ' := hΔ
    rw [mem_lcb_iff] at hΔ'
    obtain ⟨-, -, hb, hfl⟩ := dlt_comb_aux hK Δr hΔr hΔrS hΔrK A hA0 hAC ε hε0
      (by linarith) hΔ'.1.2 hΔ'.2.2
    exact roundDown_psi_eq Δr hΔr.isBoundary hΔrS _ ε hε0 (by linarith) H hH01 η
      hη0'.le hδg hgap hη1b.le hb hfl (fun P => (hd.isBoundary P).2)
  · refine QDivisor.isQCartier_of_isCartierCombination ?_
    have e : QDivisor.toRDivisor (mDiv A Δr (c i) ε) = (1 - 2 * (ε : ℝ)) •
        QDivisor.toRDivisor A + (ε : ℝ) • QDivisor.toRDivisor (c i - Δr) := by
      simp only [mDiv, map_add, LinDlt.toR_smul]; push_cast; rfl
    rw [e]
    exact cart_add (cart_smul hAC _) (cart_smul (hN i) _)
  · refine QDivisor.isQCartier_of_isCartierCombination ?_
    have e : QDivisor.toRDivisor (nDiv A H ε η) = (ε : ℝ) • QDivisor.toRDivisor A -
        (η : ℝ) • Divisor.toRDivisor H := by
      simp only [nDiv, map_sub, LinDlt.toR_smul, QDivisor.toRDivisor_toQDivisor]
    rw [e]
    exact cart_sub (cart_smul hAC _) (cart_smul (cart_toR_divisor hHc) _)

private theorem isRelativelyAmple_smul' {U : Scheme.{u}} {π : X ⟶ U} {D : RDivisor X}
    (h : IsRelativelyAmple π D) {c : ℝ} (hc : 0 < c) : IsRelativelyAmple π (c • D) := by
  obtain ⟨m, a, H, hm, ha, hH, rfl⟩ := h
  refine ⟨m, fun i => c * a i, H, hm, fun i => mul_pos hc (ha i), hH, ?_⟩
  simp [Finset.smul_sum, smul_smul]

/-- The `ℝ`-Cartier property of `K + Δ₀` does not depend on the canonical divisor. -/
private theorem isCartierCombination_of_dlt {Δ₀ : RDivisor X}
    (hΔ₀ : IsDivisoriallyLogTerminal sX Δ₀) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) : IsCartierCombination (Divisor.toRDivisor K + Δ₀) := by
  obtain ⟨⟨hX, -, n₀, K₀, hK₀, hc₀⟩, -⟩ := hΔ₀
  exact (MMP.Threefold.Mori.linearlyEquivalent_of_isCanonicalDivisor sX hX hK₀
    hK).isCartierCombination_toRDivisor_add hc₀

/-- **A rational dlt boundary.** -/
private theorem exists_rat_dlt [CharZero k] {Δ₀ : RDivisor X}
    (hΔ₀ : IsDivisoriallyLogTerminal sX Δ₀) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) {S : Divisor X}
    (hS : DivisorWithCoeffs.roundDown Δ₀ = S) :
    ∃ Δr : QDivisor X, IsDivisoriallyLogTerminal sX (QDivisor.toRDivisor Δr) ∧
      DivisorWithCoeffs.roundDown (QDivisor.toRDivisor Δr) = S ∧
      IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor Δr) ∧
      ∀ W : Set X, IsNonKltCentre sX (QDivisor.toRDivisor Δr) W → IsNonKltCentre sX Δ₀ W := by
  obtain ⟨Δ', -, hfl, hQ, hdlt, hcen⟩ :=
    hΔ₀.exists_rat_approximation hK (isCartierCombination_of_dlt hΔ₀ hK)
  refine ⟨Δ', hdlt, ?_, ?_, hcen⟩
  · rw [← hS, ← hfl]
    refine Finsupp.ext fun P => ?_
    have e1 := DivisorWithCoeffs.coeff_roundDown (QDivisor.toRDivisor Δ') P
    have e2 := DivisorWithCoeffs.coeff_roundDown Δ' P
    simp only [DivisorWithCoeffs.coeff_apply] at e1 e2
    rw [e1, e2, toR_apply, Rat.floor_cast]
  · have := isCartierCombination_toRDivisor_of_isQCartier' hQ
    have e : QDivisor.toRDivisor (Divisor.toQDivisor K + Δ') =
        Divisor.toRDivisor K + QDivisor.toRDivisor Δ' := by
      rw [map_add, QDivisor.toRDivisor_toQDivisor]
    rw [← e]
    exact this

end Geo

end LinDlt

open LinDlt

/-- **Changing a dlt family by a rational affine map** (BCHM Lemma 3.7.4). Let `π : X ⟶ U` be a
morphism of normal projective varieties over an algebraically closed field of characteristic zero,
`K` a canonical divisor of `X` of dimension `n`, `V` a rational affine subspace of `ℝ`-divisors,
`A` an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor, `(X, Δ₀)` dlt with `⌊Δ₀⌋ = S`, `G ≥ 0` whose
support contains no non-klt centre of `(X, Δ₀)`, and `T` finitely many triples on `X`. Then there
are an effective `π`-ample `ℚ`-Cartier `ℚ`-divisor `A'`, general over `U` with respect to `T`, a
rational affine subspace `V'` and an affine map `L`, injective and rational on `V_{S+A}` and
mapping it into `V'_{S+A'}`, with `L Δ ∼_{ℝ,U} Δ` (`∼_{ℚ,U}` for `ℚ`-divisors), such that on
`𝓛_{S+A}(V)` the map `L` lands in `𝓛_{S+A'}(V')` with dlt pairs of round-down `S`, the image is
open in `𝓛_{S+A'}(V')` among divisors with smaller support, contains `Supp G` in its support, and
`𝓛_{S+A'}(V')` contains a dlt boundary with round-down `S`. -/
@[mmp "lem_bcv_linear_dlt"]
public theorem IsDivisoriallyLogTerminal.exists_injOn_affineMap_logCanonicalBoundaries
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsNormal U] (hX : Mori.IsProjectiveVariety k sX) (hU : Mori.IsProjectiveVariety k sU)
    {π : X ⟶ U} (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {V : Set (RDivisor X)} (hV : RDivisor.IsRationalAffineSubspace V)
    {A : QDivisor X} (hA : A.IsEffective) (hAq : A.IsQCartier)
    (hAπ : IsRelativelyAmple π A.toRDivisor)
    {Δ₀ : RDivisor X} (hΔ₀ : IsDivisoriallyLogTerminal sX Δ₀)
    {S : Divisor X} (hS : DivisorWithCoeffs.roundDown Δ₀ = S)
    {G : RDivisor X} (hG : G.IsEffective)
    (hGW : ∀ W : Set X, IsNonKltCentre sX Δ₀ W → ¬ W ⊆ (G.supp : Set X))
    {J : Type*} [Finite J] (T : J → LogResolutionTriple sX) :
    ∃ (A' : QDivisor X) (V' : Set (RDivisor X)) (L : RDivisor X →ᵃ[ℝ] RDivisor X),
      A'.IsEffective ∧ A'.IsQCartier ∧ IsRelativelyAmple π A'.toRDivisor ∧
      IsGeneralAmpleDivisor sX π T A' ∧ RDivisor.IsRationalAffineSubspace V' ∧
      Set.MapsTo L ((Divisor.toRDivisor S + A.toRDivisor) +ᵥ V)
        ((Divisor.toRDivisor S + A'.toRDivisor) +ᵥ V') ∧
      Set.InjOn L ((Divisor.toRDivisor S + A.toRDivisor) +ᵥ V) ∧
      (∀ D : QDivisor X, D.toRDivisor ∈ (Divisor.toRDivisor S + A.toRDivisor) +ᵥ V →
        ∃ D' : QDivisor X, L D.toRDivisor = D'.toRDivisor) ∧
      (∀ Δ ∈ (Divisor.toRDivisor S + A.toRDivisor) +ᵥ V,
        RDivisor.RLinearlyEquivalentOver π (L Δ) Δ) ∧
      (∀ D : QDivisor X, D.toRDivisor ∈ (Divisor.toRDivisor S + A.toRDivisor) +ᵥ V →
        RDivisor.QLinearlyEquivalentOver π (L D.toRDivisor) D.toRDivisor) ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A.toRDivisor) V,
        L Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A'.toRDivisor) V' ∧
          IsDivisoriallyLogTerminal sX (L Δ) ∧ DivisorWithCoeffs.roundDown (L Δ) = S) ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A.toRDivisor) V,
        ∃ ε > (0 : ℝ), ∀ Θ ∈ affineSpan ℝ
            (logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A'.toRDivisor) V'),
          (∀ P, |Θ.coeff P - (L Δ).coeff P| < ε) → Θ.supp ≤ (L Δ).supp →
            Θ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A'.toRDivisor) V') ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A.toRDivisor) V,
        G.supp ≤ (L Δ).supp) ∧
      ∃ Δ₀' ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A'.toRDivisor) V',
        IsDivisoriallyLogTerminal sX Δ₀' ∧ DivisorWithCoeffs.roundDown Δ₀' = S := by
  classical
  have hXn : IsNormalVariety k sX := ⟨inferInstance, inferInstance⟩
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  haveI : AlgebraicGeometry.IsQuasiProjectiveVariety k sX :=
    AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sX
  obtain ⟨Δr, hΔr, hΔrS, hΔrK, hΔrcen⟩ := LinDlt.exists_rat_dlt hΔ₀ hK hS
  obtain ⟨H, hHc, hH01, hGH, hHW⟩ := LinDlt.exists_H hΔr (G := G)
    (fun W hW => hGW W (hΔrcen W hW))
  set Sq : QDivisor X := Divisor.toQDivisor S with hSq
  have hSAr : Divisor.toRDivisor S + A.toRDivisor = QDivisor.toRDivisor (Sq + A) := by
    rw [map_add, QDivisor.toRDivisor_toQDivisor]
  have key : ∃ (ε η : ℚ) (m : ℕ) (c : Fin m → QDivisor X) (μ : Fin m → (RDivisor X →ᵃ[ℝ] ℝ)),
      0 < ε ∧ ε ≤ 1 / 4 ∧ 0 ≤ η ∧
      ((logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A.toRDivisor) V).Nonempty →
        0 < η) ∧
      (∀ i, IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor (c i))) ∧
      (∀ i (Q : QDivisor X), ∃ q : ℚ, μ i (QDivisor.toRDivisor Q) = q) ∧
      (∀ D, ∑ i, μ i D = 1) ∧
      (∀ i j, μ i (QDivisor.toRDivisor (c j)) = if i = j then 1 else 0) ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A.toRDivisor) V,
        (∀ i, 0 < μ i Δ) ∧ Δ = ∑ j, μ j Δ • QDivisor.toRDivisor (c j)) ∧
      (∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A.toRDivisor) V,
        IsDivisoriallyLogTerminal sX (psi A.toRDivisor Δr H ε η Δ) ∧
          DivisorWithCoeffs.roundDown (psi A.toRDivisor Δr H ε η Δ) = S) ∧
      (∀ i, IsRelativelyAmple π (QDivisor.toRDivisor (mDiv A Δr (c i) ε)) ∧
        (mDiv A Δr (c i) ε).IsQCartier) ∧
      IsRelativelyAmple π (QDivisor.toRDivisor (nDiv A H ε η)) ∧ (nDiv A H ε η).IsQCartier := by
    haveI : IsProper sX := isProper_of_isProjectiveMorphism _ hX.isProjective
    haveI hπp : IsProper π := by
      have : IsProper (π ≫ sU) := by rw [hπ]; infer_instance
      exact IsProper.of_comp π sU
    have hUn : IsNormalVariety k sU := ⟨hU.toIsVariety, inferInstance⟩
    obtain ⟨m, c, μ, hcK, hμrat, hμsum, hμdual, hμbary⟩ :=
      exists_simplex_data hXn hK hV (Sq + A) Δr hΔrK
    rw [← hSAr] at hμbary
    obtain ⟨ε, η, hε0, hε14, hη0, hΨ, hM, hNa, hNq⟩ := exists_eps_eta hXn hUn π hπ hK
      inferInstance hV Δr hΔr hΔrS hΔrK A hA hAq hAπ H hHc hH01 hHW c hcK
    exact ⟨ε, η, m, c, μ, hε0, hε14, hη0.le, fun _ => hη0, hcK, hμrat, hμsum, hμdual, hμbary,
      hΨ, hM, hNa, hNq⟩
  obtain ⟨ε, η, m, c, μ, hε0, hε1, hη0, hηpos, hcK, hμrat, hμsum, hμdual, hμbary, hΨ, hM, hN⟩ :=
    key
  obtain ⟨p, D₀, D, hVeq⟩ := id hV
  obtain ⟨𝒬, h𝒬⟩ : ∃ 𝒬 : Finset (Mori.PrimeDivisor X), 𝒬 = Sq.support ∪ A.support ∪
      Δr.support ∪ H.support ∪ D₀.support ∪ Finset.univ.biUnion (fun i => (D i).support) ∪
      Finset.univ.biUnion (fun j => (c j).support) := ⟨_, rfl⟩
  have hred : ∀ ℛ : Finset (Mori.PrimeDivisor X),
      MMP.Intersection.IsReducedEffective (MMP.Intersection.reducedDivisorOf ℛ) := fun ℛ P => by
    rw [MMP.Intersection.coeff_reducedDivisorOf]
    split_ifs <;> simp
  choose Tr hTrG hTrIso using fun ℛ : Finset (Mori.PrimeDivisor X) =>
    LinDlt.exists_triple hn hXn (hred ℛ)
  let T₁ : J ⊕ ↥𝒬.powerset → LogResolutionTriple sX := Sum.elim T (fun ℛ => Tr ℛ.1)
  obtain ⟨Ai, hAi, hAilin⟩ := exists_isGeneralAmpleFamily_qLinearlyEquivalentOver hX hU hπ T₁
    (fun i : Fin m => mDiv A Δr (c i) ε) (fun i => (hM i).2) (fun i => (hM i).1)
  set 𝒜 : Finset (Mori.PrimeDivisor X) := Finset.univ.biUnion (fun i : Fin m => (Ai i).support)
    with h𝒜
  let T₂ : J ⊕ (↥𝒬.powerset ⊕ ↥𝒬.powerset) → LogResolutionTriple sX :=
    Sum.elim T (Sum.elim (fun ℛ => Tr ℛ.1) (fun ℛ => Tr (ℛ.1 ∪ 𝒜)))
  obtain ⟨A'f, hA'f, hA'lin⟩ := exists_isGeneralAmpleFamily_qLinearlyEquivalentOver hX hU hπ T₂
    (fun _ : Unit => nDiv A H ε η) (fun _ => hN.2) (fun _ => hN.1)
  set A' : QDivisor X := A'f () with hA'
  obtain ⟨hAi_b, hAi_G⟩ := IsGeneralAmpleFamily.basic hAi
  obtain ⟨hA'_b, hA'_G⟩ := IsGeneralAmpleFamily.basic hA'f
  have hAi_𝒬 : ∀ i, ∀ P ∈ 𝒬, Ai i P = 0 := fun i P hP =>
    hAi_G (Sum.inr ⟨{P}, by simpa using hP⟩) i P (by
      change ((Tr {P}).G).coeff P ≠ 0
      rw [hTrG, MMP.Intersection.coeff_reducedDivisorOf]
      simp)
  have hA'_𝒬 : ∀ P ∈ 𝒬, A' P = 0 := fun P hP =>
    hA'_G (Sum.inr (Sum.inl ⟨{P}, by simpa using hP⟩)) () P (by
      change ((Tr {P}).G).coeff P ≠ 0
      rw [hTrG, MMP.Intersection.coeff_reducedDivisorOf]
      simp)
  have hA'_𝒜 : ∀ P ∈ 𝒜, A' P = 0 := fun P hP =>
    hA'_G (Sum.inr (Sum.inr ⟨∅, by simp⟩)) () P (by
      change ((Tr (∅ ∪ 𝒜)).G).coeff P ≠ 0
      rw [hTrG, MMP.Intersection.coeff_reducedDivisorOf]
      simp [hP])
  have hA'_gen : IsGeneralAmpleDivisor sX π T A' := by
    obtain ⟨n', H', h2, heff, hamp, hAeq, hj⟩ := hA'f
    exact ⟨n', H', h2, heff, hamp, hAeq, fun j => hj (Sum.inl j)⟩
  let L : RDivisor X →ᵃ[ℝ] RDivisor X := mkL μ
    (fun i => QDivisor.toRDivisor (Ai i - mDiv A Δr (c i) ε))
    (QDivisor.toRDivisor (A' - nDiv A H ε η))
  have hLrat : ∀ Q : QDivisor X, ∃ Q' : QDivisor X,
      L (QDivisor.toRDivisor Q) = QDivisor.toRDivisor Q' := fun Q =>
    mkL_rat μ (fun i => Ai i - mDiv A Δr (c i) ε) (A' - nDiv A H ε η) hμrat Q
  have hSA'r : Divisor.toRDivisor S + A'.toRDivisor = QDivisor.toRDivisor (Sq + A') := by
    rw [map_add, QDivisor.toRDivisor_toQDivisor]
  have hLsub : ∀ D, L D - D = ∑ i, μ i D • QDivisor.toRDivisor (Ai i - mDiv A Δr (c i) ε) +
      QDivisor.toRDivisor (A' - nDiv A H ε η) := fun D => mkL_sub _ _ _ D
  have hQZ : ∀ i, QZero π (QDivisor.toRDivisor (Ai i - mDiv A Δr (c i) ε)) := fun i => by
    have := hAilin i
    rw [qLin_iff_qZero] at this
    simpa [map_sub] using this
  have hQZ' : QZero π (QDivisor.toRDivisor (A' - nDiv A H ε η)) := by
    have := hA'lin ()
    rw [qLin_iff_qZero] at this
    simpa [map_sub] using this
  have hz : ∀ Q : QDivisor X, Q.support ⊆ 𝒬 → ∀ P ∉ 𝒬, (QDivisor.toRDivisor Q) P = 0 :=
    fun Q hQ P hP => by
      rw [LinDlt.toR_apply]
      have : Q P = 0 := by
        by_contra h
        exact hP (hQ (Finsupp.mem_support_iff.2 h))
      simp [this]
  have hsub_Sq : Sq.support ⊆ 𝒬 := by
    intro P hP; rw [h𝒬]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hP)))))
  have hsub_A : A.support ⊆ 𝒬 := by
    intro P hP; rw [h𝒬]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP)))))
  have hsub_Δr : Δr.support ⊆ 𝒬 := by
    intro P hP; rw [h𝒬]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP))))
  have hsub_H : H.support ⊆ 𝒬 := by
    intro P hP; rw [h𝒬]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr hP)))
  have hsub_D₀ : D₀.support ⊆ 𝒬 := by
    intro P hP; rw [h𝒬]; simp only [Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr hP))
  have hsub_D : ∀ i, (D i).support ⊆ 𝒬 := fun i P hP => by
    rw [h𝒬]; simp only [Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hP⟩))
  have hsub_c : ∀ j, (c j).support ⊆ 𝒬 := fun j P hP => by
    rw [h𝒬]; simp only [Finset.mem_union]
    exact Or.inr (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hP⟩)
  have hmem_supp : ∀ Δ ∈ (Divisor.toRDivisor S + A.toRDivisor) +ᵥ V, ∀ P ∉ 𝒬, Δ P = 0 := by
    rintro Δ ⟨B, hB, rfl⟩ P hP
    have hB' : B ∈ Set.range (fun t : Fin p → ℝ => QDivisor.toRDivisor D₀ +
        ∑ i, t i • QDivisor.toRDivisor (D i)) := hVeq ▸ hB
    obtain ⟨t, rfl⟩ := hB'
    show ((Divisor.toRDivisor S + A.toRDivisor) + (QDivisor.toRDivisor D₀ +
        ∑ i, t i • QDivisor.toRDivisor (D i))) P = 0
    rw [hSAr]
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply, map_add]
    rw [hz Sq hsub_Sq P hP, hz A hsub_A P hP, hz D₀ hsub_D₀ P hP]
    simp [hz _ (hsub_D _) P hP]
  have hzQ : ∀ Q : QDivisor X, Q.support ⊆ 𝒬 → ∀ P ∉ 𝒬, Q P = 0 := fun Q hQ P hP => by
    by_contra h
    exact hP (hQ (Finsupp.mem_support_iff.2 h))
  have hHP : ∀ P ∉ 𝒬, H.coeff P = 0 := fun P hP => by
    by_contra h
    exact hP (hsub_H (Finsupp.mem_support_iff.2 h))
  have hM0 : ∀ i, ∀ P ∉ 𝒬, (mDiv A Δr (c i) ε) P = 0 := fun i P hP => by
    simp [mDiv, hzQ A hsub_A P hP, hzQ (c i) (hsub_c i) P hP, hzQ Δr hsub_Δr P hP]
  have hN0 : ∀ P ∉ 𝒬, (nDiv A H ε η) P = 0 := fun P hP => by
    have h1 : (Divisor.toQDivisor H) P = 0 := by
      have := Divisor.coeff_toQDivisor H P
      rw [hHP P hP] at this
      exact this.trans (by simp)
    simp [nDiv, hzQ A hsub_A P hP, h1]
  have hAi_Z : ∀ i, ∀ P, P ∉ 𝒜 → Ai i P = 0 := fun i P hP => by
    by_contra h
    exact hP (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
  obtain ⟨V', hV'rat, hV'img, hV'q, hV'zero⟩ := exists_rational_image hV L hLrat (Sq + A)
    (Sq + A') (Δr - Sq) {P | P ∉ 𝒬 ∧ P ∉ 𝒜}
    (fun P hP B hB => by
      have hB' : B ∈ Set.range (fun t : Fin p → ℝ => QDivisor.toRDivisor D₀ +
          ∑ i, t i • QDivisor.toRDivisor (D i)) := hVeq ▸ hB
      obtain ⟨t, rfl⟩ := hB'
      simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply]
      rw [hz D₀ hsub_D₀ P hP.1]
      simp [hz _ (hsub_D _) P hP.1])
    (fun P hP => by
      simp [hzQ Sq hsub_Sq P hP.1, hzQ A hsub_A P hP.1])
    (fun P hP => by
      simp [hzQ Δr hsub_Δr P hP.1, hzQ Sq hsub_Sq P hP.1])
    (fun P hP Q hQ => by
      have h1 : ∀ i, ((Ai i - mDiv A Δr (c i) ε) P : ℚ) = 0 := fun i => by
        rw [Finsupp.sub_apply, hAi_Z i P hP.2, hM0 i P hP.1]; simp
      have h2 : (A' - nDiv A H ε η) P = A' P := by
        rw [Finsupp.sub_apply, hN0 P hP.1]; simp
      show (QDivisor.toRDivisor Q + ∑ i, μ i (QDivisor.toRDivisor Q) •
          QDivisor.toRDivisor (Ai i - mDiv A Δr (c i) ε) +
          QDivisor.toRDivisor (A' - nDiv A H ε η)) P = (QDivisor.toRDivisor (Sq + A')) P
      simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul,
        LinDlt.toR_apply, h1, h2, hQ, hzQ Sq hsub_Sq P hP.1]
      simp)
  have hmaps : Set.MapsTo L ((Divisor.toRDivisor S + A.toRDivisor) +ᵥ V)
      ((Divisor.toRDivisor S + A'.toRDivisor) +ᵥ V') := by
    intro Δ hΔ
    rw [hSAr] at hΔ
    have h1 := hV'img Δ hΔ
    refine ⟨L Δ - QDivisor.toRDivisor (Sq + A'), h1, ?_⟩
    change (Divisor.toRDivisor S + QDivisor.toRDivisor A') +
      (L Δ - QDivisor.toRDivisor (Sq + A')) = L Δ
    rw [hSA'r]
    abel
  have hinj : Set.InjOn L ((Divisor.toRDivisor S + A.toRDivisor) +ᵥ V) := by
    intro Δ hΔ Δ' hΔ' h
    have hLeq : L = mkL μ (fun i => QDivisor.toRDivisor (Ai i) -
        QDivisor.toRDivisor (mDiv A Δr (c i) ε))
        (QDivisor.toRDivisor (A' - nDiv A H ε η)) := by
      simp only [L, map_sub]
    rw [hLeq] at h
    refine LinDlt.inj_aux (fun i => QDivisor.toRDivisor (c i)) μ hμsum hμdual
      (fun i => QDivisor.toRDivisor (Ai i)) (fun i => QDivisor.toRDivisor (mDiv A Δr (c i) ε))
      ((1 - 2 * ε : ℚ) : ℝ) (ε : ℝ) A.toRDivisor (QDivisor.toRDivisor Δr)
      (QDivisor.toRDivisor (A' - nDiv A H ε η)) ?_ (↑𝒬 : Set (Mori.PrimeDivisor X))
      ?_ ?_ ?_ ?_ ?_ (fun P hP => hmem_supp Δ hΔ P hP) (fun P hP => hmem_supp Δ' hΔ' P hP) h
    · intro i
      simp only [mDiv, map_add, LinDlt.toR_smul, map_sub]
    · intro i P hP
      rw [LinDlt.toR_apply, hAi_𝒬 i P hP]; simp
    · intro i P hP
      exact hz (c i) (hsub_c i) P hP
    · intro P hP
      exact hz A hsub_A P hP
    · intro P hP
      exact hz Δr hsub_Δr P hP
    · have h4 : (ε : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 hε1
      push_cast at h4
      linarith
  have hLeq : ∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A.toRDivisor) V,
      L Δ = psi A.toRDivisor Δr H ε η Δ + ∑ i, μ i Δ • QDivisor.toRDivisor (Ai i) +
        QDivisor.toRDivisor A' := by
    intro Δ hΔ
    obtain ⟨-, hΔeq⟩ := hμbary Δ hΔ
    have h1 := hLsub Δ
    have e1 : ∀ i, μ i Δ • QDivisor.toRDivisor (mDiv A Δr (c i) ε) =
        (μ i Δ * ((1 - 2 * ε : ℚ) : ℝ)) • A.toRDivisor +
          ((μ i Δ * (ε : ℝ)) • QDivisor.toRDivisor (c i) -
            (μ i Δ * (ε : ℝ)) • QDivisor.toRDivisor Δr) := fun i => by
      simp only [mDiv, map_add, LinDlt.toR_smul, map_sub, smul_add, smul_sub, smul_smul]
    have e2 : ∑ i, μ i Δ • QDivisor.toRDivisor (mDiv A Δr (c i) ε) =
        ((1 - 2 * ε : ℚ) : ℝ) • A.toRDivisor + ((ε : ℝ) • Δ - (ε : ℝ) • QDivisor.toRDivisor Δr) := by
      simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← Finset.sum_smul, ← Finset.sum_mul, hμsum, one_mul]
      have h3 : ∑ i, (μ i Δ * (ε : ℝ)) • QDivisor.toRDivisor (c i) = (ε : ℝ) • Δ := by
        conv_rhs => rw [hΔeq]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, mul_comm]
      have h4 : ∑ i, (μ i Δ * (ε : ℝ)) • QDivisor.toRDivisor Δr = (ε : ℝ) • QDivisor.toRDivisor Δr := by
        rw [← Finset.sum_smul, ← Finset.sum_mul, hμsum, one_mul]
      rw [h3, h4]
    have e3 : ∑ i, μ i Δ • QDivisor.toRDivisor (Ai i - mDiv A Δr (c i) ε) =
        ∑ i, μ i Δ • QDivisor.toRDivisor (Ai i) -
          ∑ i, μ i Δ • QDivisor.toRDivisor (mDiv A Δr (c i) ε) := by
      simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
    have e4 : QDivisor.toRDivisor (A' - nDiv A H ε η) = QDivisor.toRDivisor A' -
        ((ε : ℝ) • A.toRDivisor - (η : ℝ) • Divisor.toRDivisor H) := by
      simp only [nDiv, map_sub, LinDlt.toR_smul, QDivisor.toRDivisor_toQDivisor]
    have : L Δ = (L Δ - Δ) + Δ := by abel
    rw [this, h1, e3, e2, e4]
    unfold LinDlt.psi
    have h5 : ((1 - 2 * ε : ℚ) : ℝ) = 1 - 2 * (ε : ℝ) := by push_cast; ring
    rw [h5]
    module
  refine ⟨A', V', L, DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => (hA'_b ()).1 P,
    (hA'_b ()).2.1, (hA'_b ()).2.2.1, hA'_gen, hV'rat, hmaps, hinj,
    fun D _ => hLrat D, ?_, ?_, ?_⟩
  · intro Δ _
    rw [rLin_iff_rZero, hLsub]
    exact RZero.add (RZero.sum _ _ fun i _ => (RZero.of_qZero (hQZ i)).smul _)
      (RZero.of_qZero hQZ')
  · intro D _
    rw [qLin_iff_qZero, hLsub]
    choose q hq using fun i => hμrat i D
    have e : ∑ i, μ i (QDivisor.toRDivisor D) • QDivisor.toRDivisor (Ai i - mDiv A Δr (c i) ε) =
        ∑ i, ((q i : ℚ) : ℝ) • QDivisor.toRDivisor (Ai i - mDiv A Δr (c i) ε) := by
      simp only [hq]
    rw [e]
    exact QZero.add (QZero.sum _ _ fun i _ => (hQZ i).smul (q i)) hQZ'
  have h2 : ∀ Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A.toRDivisor) V,
      L Δ ∈ logCanonicalBoundaries sX n K (Divisor.toRDivisor S + A'.toRDivisor) V' ∧
        IsDivisoriallyLogTerminal sX (L Δ) ∧ DivisorWithCoeffs.roundDown (L Δ) = S := by
    intro Δ hΔ
    have hΔ' := hΔ
    rw [mem_lcb_iff] at hΔ'
    obtain ⟨⟨hΔV, hΔe⟩, -, hΔlc⟩ := hΔ'
    have hΔmem : Δ ∈ (Divisor.toRDivisor S + A.toRDivisor) +ᵥ V :=
      ⟨Δ - (Divisor.toRDivisor S + A.toRDivisor), hΔV, by
        show (Divisor.toRDivisor S + A.toRDivisor) +
          (Δ - (Divisor.toRDivisor S + A.toRDivisor)) = Δ
        abel⟩
    obtain ⟨hΨdlt, hΨfl⟩ := hΨ Δ hΔ
    obtain ⟨hpos, hΔeq⟩ := hμbary Δ hΔ
    set Ψ := LinDlt.psi A.toRDivisor Δr H ε η Δ with hΨ_def
    have hΨsub : Ψ.support ⊆ 𝒬 := fun P hP => by
      by_contra hPQ
      have h0 := Finsupp.mem_support_iff.1 hP
      apply h0
      have hH : (Divisor.toRDivisor H) P = 0 := by
        have := Divisor.coeff_toRDivisor H P
        rw [hHP P hPQ] at this
        exact this.trans (by simp)
      simp only [hΨ_def, LinDlt.psi, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply,
        smul_eq_mul, hmem_supp Δ hΔmem P hPQ, hz A hsub_A P hPQ, hz Δr hsub_Δr P hPQ, hH]
      simp
    have hs0 : ∀ i, 0 ≤ μ i Δ := fun i => (hpos i).le
    have hs1 : ∀ i, μ i Δ ≤ 1 := fun i => by
      have := Finset.single_le_sum (f := fun i => μ i Δ) (fun i _ => hs0 i) (Finset.mem_univ i)
      simpa [hμsum Δ] using this
    let j₁ : J ⊕ ↥𝒬.powerset := Sum.inr ⟨Ψ.support, Finset.mem_powerset.2 hΨsub⟩
    have hG₁ : (T₁ j₁).G = MMP.Intersection.reducedDivisor Ψ := by
      change (Tr Ψ.support).G = _
      rw [hTrG]
      rfl
    have hiso₁ : ∀ V : X.Opens,
        IsLogSmooth (V.ι ≫ sX) (DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor (T₁ j₁).G)) →
          IsIso ((T₁ j₁).f ∣_ V) := hTrIso Ψ.support
    have hd1 := IsGeneralAmpleFamily.isDivisoriallyLogTerminal_add_sum_smul hAi hΨdlt j₁ hG₁ hiso₁
      (s := fun i => μ i Δ) hs0 hs1
    have hf1 := IsGeneralAmpleFamily.roundDown_add_sum_smul hAi j₁ (Θ := Ψ)
      (fun P hP => by
        rw [hG₁]
        unfold MMP.Intersection.reducedDivisor
        rw [MMP.Intersection.coeff_reducedDivisorOf]
        have : P ∈ Ψ.support := Finsupp.mem_support_iff.2 hP
        simp [this]) (s := fun i => μ i Δ) hs0 hs1
    set Θ₁ := Ψ + ∑ i, μ i Δ • QDivisor.toRDivisor (Ai i) with hΘ₁
    have hΘ₁supp : Θ₁.support = Ψ.support ∪ 𝒜 := by
      ext P
      simp only [Finset.mem_union, Finsupp.mem_support_iff, h𝒜, Finset.mem_biUnion,
        Finset.mem_univ, true_and]
      have hΨ0 : 0 ≤ Ψ P := (hΨdlt.isBoundary P).1
      have hΘP : Θ₁ P = Ψ P + ∑ i, μ i Δ * (Ai i P : ℝ) := by
        simp only [hΘ₁, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
          smul_eq_mul, LinDlt.toR_apply]
      have hAi0 : ∀ i, 0 ≤ (Ai i P : ℝ) := fun i => by exact_mod_cast (hAi_b i).1 P
      have hterm : ∀ i, 0 ≤ μ i Δ * (Ai i P : ℝ) := fun i => mul_nonneg (hs0 i) (hAi0 i)
      have hsum0 : 0 ≤ ∑ i, μ i Δ * (Ai i P : ℝ) := Finset.sum_nonneg fun i _ => hterm i
      rw [hΘP]
      constructor
      · intro h
        by_cases hΨP : Ψ P = 0
        · right
          have hs : ∑ i, μ i Δ * (Ai i P : ℝ) ≠ 0 := fun h0 => h (by rw [hΨP, h0, add_zero])
          obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
          refine ⟨i, fun h0 => hi ?_⟩
          simp [h0]
        · exact Or.inl hΨP
      · rintro (h | ⟨i, hi⟩)
        · intro h0
          have : Ψ P = 0 := by linarith
          exact h this
        · intro h0
          have h1 : μ i Δ * (Ai i P : ℝ) = 0 := by
            have := Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i) |>.1
              (by linarith : ∑ i, μ i Δ * (Ai i P : ℝ) = 0) i (Finset.mem_univ i)
            exact this
          have h2 : (Ai i P : ℝ) = 0 := by
            rcases mul_eq_zero.1 h1 with h | h
            · exact absurd h (hpos i).ne'
            · exact h
          exact hi (by exact_mod_cast h2)
    let j₂ : J ⊕ (↥𝒬.powerset ⊕ ↥𝒬.powerset) :=
      Sum.inr (Sum.inr ⟨Ψ.support, Finset.mem_powerset.2 hΨsub⟩)
    have hG₂ : (T₂ j₂).G = MMP.Intersection.reducedDivisor Θ₁ := by
      change (Tr (Ψ.support ∪ 𝒜)).G = _
      rw [hTrG]
      unfold MMP.Intersection.reducedDivisor
      rw [hΘ₁supp]
    have hiso₂ : ∀ V : X.Opens,
        IsLogSmooth (V.ι ≫ sX) (DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor (T₂ j₂).G)) →
          IsIso ((T₂ j₂).f ∣_ V) := hTrIso (Ψ.support ∪ 𝒜)
    have hd2 := IsGeneralAmpleFamily.isDivisoriallyLogTerminal_add_sum_smul hA'f hd1 j₂ hG₂ hiso₂
      (s := fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl)
    have hf2 := IsGeneralAmpleFamily.roundDown_add_sum_smul hA'f j₂ (Θ := Θ₁)
      (fun P hP => by
        rw [hG₂]
        unfold MMP.Intersection.reducedDivisor
        rw [MMP.Intersection.coeff_reducedDivisorOf]
        have : P ∈ Θ₁.support := Finsupp.mem_support_iff.2 hP
        simp [this]) (s := fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl)
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hd2 hf2
    have hLΔ : L Δ = Θ₁ + QDivisor.toRDivisor (A'f ()) := hLeq Δ hΔ
    have hKd : IsCartierCombination (Divisor.toRDivisor K + L Δ) := by
      have e : Divisor.toRDivisor K + L Δ = (Divisor.toRDivisor K + Δ) +
          (∑ i, μ i Δ • QDivisor.toRDivisor (Ai i - mDiv A Δr (c i) ε) +
            QDivisor.toRDivisor (A' - nDiv A H ε η)) := by
        rw [← hLsub Δ]; abel
      rw [e]
      refine cart_add hΔlc.2.2.1 (cart_add (cart_sum _ _ fun i _ => cart_smul ?_ _) ?_)
      · rw [map_sub]
        exact cart_sub (hAi_b i).2.2.2 (isCartierCombination_toRDivisor_of_isQCartier' (hM i).2)
      · rw [map_sub]
        exact cart_sub (hA'_b ()).2.2.2 (isCartierCombination_toRDivisor_of_isQCartier' hN.2)
    have hlc := hd2.isLogCanonical hK (hLΔ ▸ hKd)
    rw [hLΔ]
    refine ⟨?_, hd2, hf2.trans (hf1.trans hΨfl)⟩
    rw [mem_lcb_iff]
    refine ⟨⟨?_, ?_⟩, isLogPair_of_isLogCanonical hlc, hlc⟩
    · rw [← hLΔ, hSA'r]
      exact hV'img Δ (by rw [← hSAr]; exact hΔmem)
    · refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
      have hΨS : ((S.coeff P : ℤ) : ℝ) ≤ Ψ P := by
        have := DivisorWithCoeffs.coeff_roundDown Ψ P
        rw [hΨfl] at this
        have h2 : ((⌊Ψ P⌋ : ℤ) : ℝ) ≤ Ψ P := Int.floor_le _
        have h3 : ((S.coeff P : ℤ) : ℝ) = ((⌊Ψ P⌋ : ℤ) : ℝ) := by exact_mod_cast this
        rw [h3]; exact h2
      have h1 : (Divisor.toRDivisor S) P = ((S.coeff P : ℤ) : ℝ) := Divisor.coeff_toRDivisor S P
      have e : Θ₁ + QDivisor.toRDivisor (A'f ()) - (Divisor.toRDivisor S + A'.toRDivisor) =
          (Ψ - Divisor.toRDivisor S) + ∑ i, μ i Δ • QDivisor.toRDivisor (Ai i) := by
        rw [hΘ₁]; abel
      show 0 ≤ (Θ₁ + QDivisor.toRDivisor (A'f ()) - (Divisor.toRDivisor S +
        A'.toRDivisor)) P
      rw [e]
      simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.finset_sum_apply,
        Finsupp.smul_apply, smul_eq_mul, LinDlt.toR_apply]
      have hsum : 0 ≤ ∑ i, μ i Δ * ((Ai i P : ℚ) : ℝ) := Finset.sum_nonneg fun i _ =>
        mul_nonneg (hs0 i) (by exact_mod_cast (hAi_b i).1 P)
      rw [h1]
      linarith
  refine ⟨h2, ?_, ?_, ?_⟩
  · intro Δ hΔ
    obtain ⟨hmem, hdlt, hfl⟩ := h2 Δ hΔ
    obtain ⟨W', hW'⟩ := exists_affineSubspace_of_isRational hV'rat
    have hSA : ∀ P, A'.toRDivisor P ≠ 0 → (Divisor.toRDivisor S) P = 0 := by
      intro P hP
      have hPQ : P ∉ 𝒬 := fun h => hP (by rw [LinDlt.toR_apply, hA'_𝒬 P h]; simp)
      have h1 : (Divisor.toQDivisor S) P = 0 := hzQ Sq hsub_Sq P hPQ
      have h2' := Divisor.coeff_toQDivisor S P
      have h3 : (S.coeff P : ℚ) = 0 := h2'.symm.trans h1
      have h4 : S.coeff P = 0 := by exact_mod_cast h3
      have := Divisor.coeff_toRDivisor S P
      rw [h4] at this
      exact this.trans (by simp)
    obtain ⟨ε', hε', hε''⟩ := openness_aux hK (S := S) (Ar := A'.toRDivisor)
      (fun P => by rw [LinDlt.toR_apply]; exact_mod_cast (hA'_b ()).1 P) hSA W' hW'
      (fun B hB P hP => hV'zero P ⟨fun h => hP (by rw [LinDlt.toR_apply, hA'_𝒬 P h]; simp),
        fun h => hP (by rw [LinDlt.toR_apply, hA'_𝒜 P h]; simp)⟩ B hB) hmem hdlt hfl
    refine ⟨ε', hε', fun Θ hΘ hclose hsupp => hε'' Θ hΘ hclose (fun P hP => ?_)⟩
    have h1 : P.genericPoint ∈ (Θ.supp : Set X) :=
      DivisorWithCoeffs.support_subset_supp hP (MMP.Flips.primeDivisor_genericPoint_mem_support P)
    have h2' := hsupp h1
    obtain ⟨E, hE, hEP⟩ := DivisorWithCoeffs.mem_supp_iff.1 h2'
    have hEP' := MMP.Threefold.Resolution.eq_of_genericPoint_mem_support hEP
    rw [← hEP']
    exact hE
  · intro Δ hΔ x hx
    have hΔ' := hΔ
    rw [mem_lcb_iff] at hΔ'
    obtain ⟨⟨hΔV, hΔe⟩, -, hΔlc⟩ := hΔ'
    obtain ⟨hpos, -⟩ := hμbary Δ hΔ
    obtain ⟨E, hE, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.1 (hGH hx)
    have hηP : 0 < η := hηpos ⟨Δ, hΔ⟩
    have hHE : H.coeff E = 1 := by
      rcases hH01 E with h | h
      · exact absurd h hE
      · exact h
    have hLE : η ≤ L Δ E := by
      rw [hLeq Δ hΔ]
      have hΔE : 0 ≤ (Δ - (Divisor.toRDivisor S + A.toRDivisor)) E :=
        DivisorWithCoeffs.isEffective_iff_nonneg.1 hΔe E
      have hSE : 0 ≤ (Divisor.toRDivisor S) E := by
        have h1 := DivisorWithCoeffs.coeff_roundDown (QDivisor.toRDivisor Δr) E
        rw [hΔrS] at h1
        have h2 : (Divisor.toRDivisor S) E = ((S.coeff E : ℤ) : ℝ) := Divisor.coeff_toRDivisor S E
        have h3 : (0 : ℝ) ≤ ((⌊(QDivisor.toRDivisor Δr) E⌋ : ℤ) : ℝ) := by
          have := Int.floor_nonneg.2 (hΔr.isBoundary E).1
          exact_mod_cast this
        rw [h2]
        have h4 : ((S.coeff E : ℤ) : ℝ) = ((⌊(QDivisor.toRDivisor Δr) E⌋ : ℤ) : ℝ) := by
          exact_mod_cast h1
        rw [h4]; exact h3
      have hΔr0 : 0 ≤ (QDivisor.toRDivisor Δr) E := (hΔr.isBoundary E).1
      have hε' : (ε : ℝ) ≤ 1 / 4 := by
        have h4 : (ε : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.2 hε1
        push_cast at h4
        exact h4
      have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
      have hsum : 0 ≤ ∑ i, μ i Δ * ((Ai i E : ℚ) : ℝ) := Finset.sum_nonneg fun i _ =>
        mul_nonneg (hpos i).le (by exact_mod_cast (hAi_b i).1 E)
      have hA'E : (0 : ℝ) ≤ ((A' E : ℚ) : ℝ) := by exact_mod_cast (hA'_b ()).1 E
      have hHR : (Divisor.toRDivisor H) E = 1 := by
        have := Divisor.coeff_toRDivisor H E
        rw [hHE] at this
        exact this.trans (by simp)
      simp only [LinDlt.psi, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply,
        Finsupp.finset_sum_apply, smul_eq_mul, LinDlt.toR_apply, hHR] at hΔE hΔr0 ⊢
      have h5 : (0 : ℝ) ≤ (1 - (ε : ℝ)) * (Δ E - ((A E : ℚ) : ℝ)) := by
        have : 0 ≤ Δ E - ((A E : ℚ) : ℝ) := by linarith
        exact mul_nonneg (by linarith) this
      have h6 : 0 ≤ (ε : ℝ) * ((Δr E : ℚ) : ℝ) := mul_nonneg hε0'.le hΔr0
      nlinarith
    have hLE0 : L Δ E ≠ 0 := by
      have : 0 < L Δ E := lt_of_lt_of_le (by exact_mod_cast hηP) hLE
      exact this.ne'
    exact DivisorWithCoeffs.mem_supp_iff.2 ⟨E, hLE0, hxE⟩
  · set ℛ : Finset (Mori.PrimeDivisor X) := (QDivisor.toRDivisor Δr).support with hℛ
    have hℛsub : ℛ ⊆ 𝒬 := fun P hP => by
      have h0 : (QDivisor.toRDivisor Δr) P ≠ 0 := Finsupp.mem_support_iff.1 hP
      rw [LinDlt.toR_apply] at h0
      exact hsub_Δr (Finsupp.mem_support_iff.2 (fun h => h0 (by simp [h])))
    let j : J ⊕ (↥𝒬.powerset ⊕ ↥𝒬.powerset) :=
      Sum.inr (Sum.inl ⟨ℛ, Finset.mem_powerset.2 hℛsub⟩)
    have hG : (T₂ j).G = MMP.Intersection.reducedDivisor (QDivisor.toRDivisor Δr) := by
      change (Tr ℛ).G = _
      rw [hTrG]
      rfl
    have hiso : ∀ V : X.Opens,
        IsLogSmooth (V.ι ≫ sX) (DivisorWithCoeffs.restrictOpen V (Divisor.toRDivisor (T₂ j).G)) →
          IsIso ((T₂ j).f ∣_ V) := hTrIso ℛ
    have hdlt := IsGeneralAmpleFamily.isDivisoriallyLogTerminal_add_sum_smul hA'f hΔr j hG hiso
      (s := fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl)
    have hfl := IsGeneralAmpleFamily.roundDown_add_sum_smul hA'f j (Θ := QDivisor.toRDivisor Δr)
      (fun P hP => by
        rw [hG]
        unfold MMP.Intersection.reducedDivisor
        rw [MMP.Intersection.coeff_reducedDivisorOf]
        have : P ∈ (QDivisor.toRDivisor Δr).support := Finsupp.mem_support_iff.2 hP
        simp [this]) (s := fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one) (fun _ => le_rfl)
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hdlt hfl
    have hKd : IsCartierCombination (Divisor.toRDivisor K + (QDivisor.toRDivisor Δr +
        QDivisor.toRDivisor (A'f ()))) := by
      have := cart_add hΔrK (hA'_b ()).2.2.2
      simpa [add_assoc] using this
    refine ⟨QDivisor.toRDivisor Δr + QDivisor.toRDivisor A', ?_, hdlt, hfl.trans hΔrS⟩
    have hlc := hdlt.isLogCanonical hK hKd
    rw [mem_lcb_iff]
    refine ⟨⟨?_, ?_⟩, isLogPair_of_isLogCanonical hlc, hlc⟩
    · have e : QDivisor.toRDivisor Δr + QDivisor.toRDivisor A' - (Divisor.toRDivisor S +
          A'.toRDivisor) = QDivisor.toRDivisor (Δr - Sq) := by
        rw [map_sub, hSq, QDivisor.toRDivisor_toQDivisor]
        abel
      rw [e]
      exact hV'q
    · refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
      have hS := DivisorWithCoeffs.coeff_roundDown (QDivisor.toRDivisor Δr) P
      rw [hΔrS] at hS
      have h1 : (Divisor.toRDivisor S) P = ((S.coeff P : ℤ) : ℝ) := Divisor.coeff_toRDivisor S P
      have h2 : ((⌊(QDivisor.toRDivisor Δr) P⌋ : ℤ) : ℝ) ≤ (QDivisor.toRDivisor Δr) P :=
        Int.floor_le _
      show 0 ≤ (QDivisor.toRDivisor Δr + QDivisor.toRDivisor A' - (Divisor.toRDivisor S +
        A'.toRDivisor)) P
      simp only [Finsupp.sub_apply, Finsupp.add_apply]
      have hS' : ((S.coeff P : ℤ) : ℝ) = ((⌊(QDivisor.toRDivisor Δr) P⌋ : ℤ) : ℝ) := by
        exact_mod_cast hS
      rw [h1, hS']
      linarith

end MMP.BCHM
