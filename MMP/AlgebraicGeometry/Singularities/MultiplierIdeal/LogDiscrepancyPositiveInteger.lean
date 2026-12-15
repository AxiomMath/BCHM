module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.SmoothProperDivisorOver
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancy
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.LogDiscrepancySmooth
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.TopFormDivisors
public import MMP.AlgebraicGeometry.Positivity.RelativeEffectiveAdjoint
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.Basic
public import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.LinEquiv
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Divisor.LinearSystem

/-!
# Log discrepancies over a smooth variety are positive integers

Let `X` be a smooth variety over a field `k` and `(Y, φ, E)` a divisor over `X`, with `Y` a
smooth variety and `φ : Y ⟶ X` proper and birational. The log discrepancy of `E` with respect to
the pair `(X, 0)` is `a(E, X, 0) = 1 + coeff_E(K_{Y/X})`, and the relative canonical divisor
`K_{Y/X}` is an effective integral divisor, its local equations being the Jacobian determinants of
`φ`, which are regular functions. Hence `a(E, X, 0)` is an integer `≥ 1`.

## Main results

* `Intersection.IsLogDiscrepancy.exists_one_le_int_of_smooth`: every log discrepancy
  `a(E, X, 0)` of a divisor `E` over a smooth variety `X` is an integer `≥ 1`.

## Implementation notes

The log discrepancy is the predicate `Intersection.IsLogDiscrepancy` ("`a` is the log
discrepancy"), applied to the underlying `Mori.DivisorOver` of a `Flips.SmoothProperDivisorOver`;
the result says that every value it admits is an integer `≥ 1`. The base field is an arbitrary
field `k` rather than `ℂ`. No characteristic assumption is needed: the pull-back of regular top
forms along a morphism of smooth varieties is regular in any characteristic.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], §9.1.B
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Intersection

section Aux

variable {X : Scheme.{u}} {L M : X.Modules}

/-- Two trivializations of `L` and `M` near `p` represent a homomorphism `φ : L ⟶ M` by
functions whose germs at `p` differ by a unit of `𝒪_{X,p}`. -/
private theorem exists_germ_eq_mul_units_aux (φ : L ⟶ M) {U U' : X.Opens} {e : Γ(L, U)}
    {e' : Γ(M, U)} {f : Γ(L, U')} {f' : Γ(M, U')}
    (he : IsTrivializingGenerator L U e) (he' : IsTrivializingGenerator M U e')
    (hf : IsTrivializingGenerator L U' f) (hf' : IsTrivializingGenerator M U' f')
    {r : Γ(X, U)} {s : Γ(X, U')} (hr : φ.app U e = r • e') (hs : φ.app U' f = s • f')
    {p : X} (hp : p ∈ U) (hp' : p ∈ U') :
    ∃ w : (X.presheaf.stalk p)ˣ, X.presheaf.germ U' p hp' s = X.presheaf.germ U p hp r * w := by
  let W : X.Opens := U ⊓ U'
  have hpW : p ∈ W := ⟨hp, hp'⟩
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ U' := homOfLE inf_le_right
  have heW := he.res (inf_le_left : W ≤ U)
  have he'W := he'.res (inf_le_left : W ≤ U)
  have hfW := hf.res (inf_le_right : W ≤ U')
  have hf'W := hf'.res (inf_le_right : W ≤ U')
  obtain ⟨a, ha⟩ := heW.bijective.2 (L.presheaf.map j.op f)
  obtain ⟨b, hb⟩ := hfW.bijective.2 (L.presheaf.map i.op e)
  obtain ⟨a', ha'⟩ := he'W.bijective.2 (M.presheaf.map j.op f')
  obtain ⟨b', hb'⟩ := hf'W.bijective.2 (M.presheaf.map i.op e')
  simp only at ha hb ha' hb'
  have hab' : a' * b' = 1 := by
    apply hf'W.bijective.1
    simp only
    rw [← smul_smul, hb', ha', one_smul]
  have hab : b * a = 1 := by
    apply heW.bijective.1
    simp only
    rw [← smul_smul, ha, hb, one_smul]
  have hnat : ∀ {Y Z : X.Opens} (k : Y ⟶ Z) (m : Γ(L, Z)),
      φ.app Y (L.presheaf.map k.op m) = M.presheaf.map k.op (φ.app Z m) := fun k m =>
    ConcreteCategory.congr_hom (φ.mapPresheaf.naturality k.op) m
  have key : a * X.presheaf.map i.op r = X.presheaf.map j.op s * a' := by
    apply he'W.bijective.1
    simp only
    rw [← smul_smul, ← smul_smul, ha', ← Scheme.Modules.map_smul, ← Scheme.Modules.map_smul,
      ← hr, ← hs, ← hnat, ← hnat, ← Scheme.Modules.Hom.app_smul, ha]
  have hu : IsUnit (X.presheaf.germ W p hpW (a * b')) := by
    refine IsUnit.of_mul_eq_one (X.presheaf.germ W p hpW (b * a')) ?_
    rw [← map_mul, show a * b' * (b * a') = (b * a) * (a' * b') by ring, hab, hab', mul_one,
      map_one]
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, ← TopCat.Presheaf.germ_res_apply X.presheaf j p hpW,
    ← TopCat.Presheaf.germ_res_apply X.presheaf i p hpW, ← map_mul]
  congr 1
  calc X.presheaf.map j.op s = X.presheaf.map j.op s * (a' * b') := by rw [hab', mul_one]
    _ = _ := by rw [← mul_assoc, ← key]; ring

/-- A homomorphism `φ` of line bundles is represented near every point by a function. -/
private theorem exists_isTrivializingGenerator_app_eq_smul_aux
    [Stacks.Ample.IsInvertibleModule X L]
    [Stacks.Ample.IsInvertibleModule X M] (φ : L ⟶ M) (x : X) :
    ∃ (U : X.Opens) (e : Γ(L, U)) (e' : Γ(M, U)) (r : Γ(X, U)), x ∈ U ∧
      IsTrivializingGenerator L U e ∧ IsTrivializingGenerator M U e' ∧ φ.app U e = r • e' := by
  obtain ⟨U₁, -, e₁, hx₁, he₁⟩ := exists_isTrivializingGenerator L (V := ⊤) (x := x) trivial
  obtain ⟨U, hU, e', hx, he'⟩ := exists_isTrivializingGenerator M hx₁
  obtain ⟨r, hr⟩ := he'.bijective.2 (φ.app U (L.presheaf.map (homOfLE hU).op e₁))
  exact ⟨U, _, e', r, hx, he₁.res hU, he', hr.symm⟩

/-- The divisor of a regular homomorphism of line bundles exists: a regular `φ : L ⟶ M`
between invertible modules on a locally Noetherian scheme has a divisor `div(φ)`. -/
private theorem exists_isDivisorOfHom_aux [IsLocallyNoetherian X]
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule X M] {φ : L ⟶ M}
    (hφ : IsRegularHom φ) : ∃ D : X.CartierDivisor, IsDivisorOfHom φ D := by
  have hunit : ∀ (U : X.Opens) (e : Γ(L, U)) (e' : Γ(M, U)), IsTrivializingGenerator L U e →
      IsTrivializingGenerator M U e' → ∀ r : Γ(X, U), φ.app U e = r • e' →
        IsUnit (toTotalQuotient U r) := fun U e e' he he' r hr =>
    isUnit_toTotalQuotientSheaf_app X.sheaf U r (hφ U e e' he he' r hr)
  choose U e e' r hx he he' hr using exists_isTrivializingGenerator_app_eq_smul_aux φ
  have hu := fun x => hunit (U x) (e x) (e' x) (he x) (he' x) (r x) (hr x)
  obtain ⟨D, hD⟩ := exists_isLocalEquationOn_of_germ_eq_mul U
    (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
    (fun x => (hu x).unit) (fun i j p hi hj => by
      obtain ⟨w, hw⟩ := exists_germ_eq_mul_units_aux φ (he i) (he' i) (he j) (he' j) (hr i) (hr j)
        hi hj
      refine ⟨w, ?_⟩
      simp only [IsUnit.unit_spec, germ_toTotalQuotient, hw, map_mul])
  refine ⟨D, hφ, fun x => ⟨U x, hx x, r x, hu x, hD x⟩, fun V f f' hf hf' s hs => ?_⟩
  have hsu := hunit V f f' hf hf' s hs
  refine ⟨hsu, isLocalEquationOn_of_forall_isLocalEquationAt fun p hp => ?_⟩
  obtain ⟨w, hw⟩ := exists_germ_eq_mul_units_aux φ (he p) (he' p) hf hf' (hr p) hs (hx p) hp
  have := (show IsLocalEquationAt D p _ from ⟨U p, hx p, (hu p).unit, hD p, rfl⟩).mul_units w
  simpa only [IsUnit.unit_spec, germ_toTotalQuotient, hw, map_mul] using this

end Aux

/-- An integral scheme locally of finite type over a field has finite Krull dimension. -/
private theorem exists_topologicalKrullDim_eq_aux {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsIntegral Y] [LocallyOfFiniteType f] :
    ∃ n : ℕ, topologicalKrullDim Y = n := by
  have h := Stacks.Chow.topologicalKrullDim_closure_singleton_eq k f (genericPoint Y)
  rw [(genericPoint_spec Y).def,
    (Homeomorph.Set.univ Y).isHomeomorph.topologicalKrullDim_eq] at h
  exact ⟨_, h⟩

/-- The relative canonical divisor `K_{X'/X}` of a birational morphism of non-singular
varieties exists. -/
private theorem exists_isRelativeCanonicalDivisor_aux {k : Type u} [Field k] {X V : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral V] [MMP.Mori.IsVariety k sX]
    (hX : MMP.Mori.IsSmoothScheme sX) {g : V ⟶ X} [MMP.Mori.IsVariety k (g ≫ sX)]
    (hV : MMP.Mori.IsSmoothScheme (g ≫ sX)) (hg : MMP.Mori.IsBirationalMorphism g) :
    ∃ K : V.CartierDivisor, IsRelativeCanonicalDivisor sX g K := by
  haveI : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (g ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFinitePresentation sX :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : LocallyOfFinitePresentation (g ≫ sX) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : Smooth sX := (MMP.Mori.isSmoothScheme_iff _).mp hX
  haveI : Smooth (g ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hV
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_eq_aux (g ≫ sX)
  have hdX : topologicalKrullDim X = topologicalKrullDim V :=
    topologicalKrullDim_eq_of_isBirationalMorphism sX (g ≫ sX) hg
  have := smoothOfRelativeDimension_of_isVariety sX n (hdX.trans hn)
  have := smoothOfRelativeDimension_of_isVariety (g ≫ sX) n hn
  have hiX := Stacks.Discriminant.isInvertible_relativeDifferentialForms sX n
  haveI : Stacks.Ample.IsInvertibleModule V (Scheme.Hom.relativeDifferentialForms (g ≫ sX) n) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms (g ≫ sX) n
  haveI : Stacks.Ample.IsInvertibleModule V ((Scheme.Modules.pullback g).obj
      (Scheme.Hom.relativeDifferentialForms sX n)) :=
    @Stacks.RingedSpace.algebraicGeometryIsInvertible_modulePullback _ _
      g.toLRSHom.toShHom _ hiX
  have hreg := isRegularHom_jacobianSection sX hg n
  obtain ⟨K, hK⟩ := exists_isDivisorOfHom_aux hreg
  exact ⟨K, n, hn, Or.inl ⟨hreg, hK⟩⟩

/-- A dominant morphism of integral locally Noetherian schemes satisfies the pull-back condition
for every Cartier divisor. -/
private theorem pullbackCondition_of_isDominant_aux {X X' : Scheme.{u}} [IsIntegral X]
    [IsIntegral X'] [IsLocallyNoetherian X'] (μ : X' ⟶ X) [IsDominant μ]
    (A : X.CartierDivisor) : PullbackCondition μ A := by
  intro η hη hμη
  rw [AlgebraicGeometry.schemeAssociatedPoints_eq_singleton_genericPoint] at hη
  rw [Set.mem_singleton_iff.mp hη] at hμη
  have hsub : (Set.univ : Set X') ⊆ μ ⁻¹' cartierSupport A := by
    rw [← genericPoint_spec X']
    exact closure_minimal (Set.singleton_subset_iff.mpr hμη)
      ((isClosed_cartierSupport A).preimage μ.continuous)
  have hdense : closure (Set.range μ) ⊆ cartierSupport A :=
    closure_minimal (by rintro _ ⟨y, rfl⟩; exact hsub (Set.mem_univ y))
      (isClosed_cartierSupport A)
  rw [μ.denseRange.closure_range] at hdense
  have : IsArtinianRing (X.presheaf.stalk (genericPoint X)) :=
    (inferInstance : IsArtinianRing X.functionField)
  exact notMem_cartierSupport_of_isArtinianRing A (genericPoint X) (hdense (Set.mem_univ _))

private theorem sum_mul_neg_eq_neg_sum {ι : Type*} [Fintype ι] (c r : ι → ℝ) :
    ∑ i, c i * -r i = -∑ i, r i * c i := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Log discrepancies over a smooth variety are positive integers.** Let `X` be a smooth variety
over `k` and `E = (Y, φ, E)` a divisor over `X` with `Y` smooth and `φ` proper birational. Then
the log discrepancy `a(E, X, 0)` is an integer `≥ 1`. -/
@[mmp "lem_ami_log_discrepancy_relative_canonical"]
public theorem IsLogDiscrepancy.exists_one_le_int_of_smooth {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X]
    [IsNormal X] {E : MMP.Flips.SmoothProperDivisorOver k sX} {n : ℕ} {a : ℝ}
    (ha : IsLogDiscrepancy sX n 0 E.toDivisorOver a) :
    ∃ m : ℤ, 1 ≤ m ∧ a = m := by
  classical
  haveI hYs := E.isSmoothVariety
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral sX
  haveI : IsIntegral E.Y := AlgebraicGeometry.IsVariety.toIsIntegral (E.f ≫ sX)
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hXv : MMP.Mori.IsVariety k sX := inferInstance
  have hYv : MMP.Mori.IsVariety k (E.f ≫ sX) := inferInstance
  have hXsm : MMP.Mori.IsSmoothScheme sX := (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  have hYsm : MMP.Mori.IsSmoothScheme (E.f ≫ sX) :=
    (MMP.Mori.isSmoothScheme_iff _).mpr inferInstance
  haveI : LocallyOfFiniteType (E.f ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian E.Y := LocallyOfFiniteType.isLocallyNoetherian (E.f ≫ sX)
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  haveI : IsNormal E.Y := isNormal_of_smooth_over_field (E.f ≫ sX)
  haveI : IsNoetherian E.Y := ⟨⟩
  haveI : IsDominant E.f := E.isBirationalMorphism.isDominant
  obtain ⟨-, -, ω, hω0, ⟨K₁, hK₁, hK₁c⟩, m, r, C, C', hCc, hsum, hpb, haeq⟩ := ha
  have hn : topologicalKrullDim X = n := hK₁.topologicalKrullDim_eq
  have hXn : MMP.Mori.IsNormalVariety k sX := ⟨hXv, inferInstance⟩
  have hDiv : MMP.Mori.divisorOfForm ω = K₁ :=
    MMP.Mori.DivisorWithCoeffs.ext' fun Γ => by rw [MMP.Mori.coeff_divisorOfForm, hK₁c]
  have hK₁cart : K₁.IsCartier :=
    (MMP.Mori.Divisor.cartier_weil_dictionary_of_isSmoothVariety k sX).1 K₁
  obtain ⟨D, hD⟩ := hK₁cart.exists_isWeilDivisorOfCartier
  obtain ⟨D', hD'⟩ := MMP.Intersection.exists_isPullback
    (pullbackCondition_of_isDominant_aux E.f D)
  obtain ⟨wD', hwD'⟩ := MMP.Intersection.exists_isWeilDivisorOfCartier D'
  have hB := MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp E.f K₁
  obtain ⟨K, hK⟩ := exists_isRelativeCanonicalDivisor_aux hXsm hYsm E.isBirationalMorphism
  obtain ⟨wK, hwK⟩ := exists_isWeilDivisorOfCartier K
  have hform := MMP.Intersection.IsRelativeCanonicalDivisor.divisorOfForm_pullbackRationalPluriForms
    hXsm hYsm E.isBirationalMorphism hn hω0 (hDiv ▸ hD) hD' hwD' hK hwK
  have hbridge := MMP.Fourfold.isPullback_of_isWeilDivisorOfCartier E.f hD hD' hwD' hB
  have hcoeff := congrArg (fun G => MMP.Mori.DivisorWithCoeffs.coeff G E.E) hform
  simp only [MMP.Mori.coeff_divisorOfForm, MMP.Mori.DivisorWithCoeffs.coeff_add,
    one_smul] at hcoeff
  have h1 : (E.toDivisorOver.ordPullback ω : ℝ) = (wD'.coeff E.E : ℝ) + (wK.coeff E.E : ℝ) := by
    exact_mod_cast hcoeff
  set x := E.f E.E.genericPoint with hx
  obtain ⟨V₀, hV₀, φ₀, hφ₀⟩ := hK₁cart x
  choose V hV φ hφ using fun i => hCc i x
  let Z0 := MMP.Mori.pointComponent x
  let g : Fin m → X.functionField := fun i =>
    MMP.Threefold.Mori.Helpers.evalFF Z0 ((φ i : MMP.Mori.RationalFunctions X))
  let g₀ : X.functionField :=
    MMP.Threefold.Mori.Helpers.evalFF Z0 ((φ₀ : MMP.Mori.RationalFunctions X))
  have hg : ∀ i, g i ≠ 0 := fun i => ((φ i).isUnit.map _).ne_zero
  have hg₀ : g₀ ≠ 0 := (φ₀.isUnit.map _).ne_zero
  have hZ : ∀ Γ : MMP.Mori.PrimeDivisor X, Γ.component = Z0 := fun Γ => Subsingleton.elim
    (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := X)) _ _
  have hgΓ : ∀ (Γ : MMP.Mori.PrimeDivisor X) (i : Fin m), x ∈ Γ.support →
      X.ord (g i) Γ.genericPoint = (C i).coeff Γ := by
    intro Γ i hΓ
    rw [hφ i Γ ⟨x, hΓ, hV i⟩, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ]
  have hgΓ₀ : ∀ Γ : MMP.Mori.PrimeDivisor X, x ∈ Γ.support →
      X.ord g₀ Γ.genericPoint = K₁.coeff Γ := by
    intro Γ hΓ
    rw [hφ₀ Γ ⟨x, hΓ, hV₀⟩, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ]
  let G : Option (Fin m) → X.functionField := fun j => Option.elim j g₀ g
  let w : Option (Fin m) → ℝ := fun j => Option.elim j 1 fun i => -r i
  have hG : ∀ j, G j ≠ 0 := by
    rintro (_ | i)
    exacts [hg₀, hg i]
  have key := MMP.Threefold.Bridges.sum_ord_functionFieldMap_eq_zero (f := E.f) E.E G hG w
    fun Γ hΓ => by
      have e1 := hsum Γ
      have e2 := hK₁c Γ
      simp only [Fintype.sum_option, G, w, Option.elim]
      simp_rw [hgΓ Γ _ hΓ, hgΓ₀ Γ hΓ]
      have e5 : ∑ i, ((C i).coeff Γ : ℝ) * -r i = -∑ i, r i * ((C i).coeff Γ : ℝ) :=
        sum_mul_neg_eq_neg_sum _ _
      rw [e5]
      have e3 : ((0 : MMP.Mori.RDivisor X).coeff Γ) = 0 := rfl
      rw [e3, add_zero] at e1
      have e4 : ((K₁.coeff Γ : ℤ) : ℝ) = (Γ.ordForm ω : ℝ) := by exact_mod_cast e2
      linear_combination e4 + e1
  have hcoeff₀ : (wD'.coeff E.E : ℝ) =
      E.Y.ord (functionFieldMap E.f g₀) E.E.genericPoint := by
    exact_mod_cast MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hbridge hφ₀ E.E hV₀ Z0
  have hcoeffi : ∀ i, ((C' i).coeff E.E : ℝ) =
      E.Y.ord (functionFieldMap E.f (g i)) E.E.genericPoint := by
    intro i
    obtain ⟨hC, hCp⟩ := hpb i
    exact_mod_cast MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hCp (hφ i) E.E (hV i) Z0
  simp only [Fintype.sum_option, G, w, Option.elim] at key
  simp_rw [hcoeffi] at haeq
  have e5 : ∑ i, (E.Y.ord (functionFieldMap E.f (g i)) E.E.genericPoint : ℝ) * -r i =
      -∑ i, r i * (E.Y.ord (functionFieldMap E.f (g i)) E.E.genericPoint : ℝ) :=
    sum_mul_neg_eq_neg_sum _ _
  rw [e5] at key
  have heq : a = 1 + (wK.coeff E.E : ℝ) := by
    linear_combination haeq + h1 + hcoeff₀ + key
  have hnn : 0 ≤ wK.coeff E.E :=
    (hwK E.E).nonneg_of_isEffective (IsRelativeCanonicalDivisor.isEffective sX
      E.isBirationalMorphism hK)
  refine ⟨1 + wK.coeff E.E, by omega, ?_⟩
  rw [heq]
  push_cast
  rfl

end MMP.Intersection
