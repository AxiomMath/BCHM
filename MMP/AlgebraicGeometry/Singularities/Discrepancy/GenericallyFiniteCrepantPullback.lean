module
public import MMP.AlgebraicGeometry.Singularities.FiniteLogPullback
public import MMP.AlgebraicGeometry.Singularities.PltTerminalRestriction
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyExistence
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Singularities.DivisorialValuationFiniteRestriction
public import MMP.AlgebraicGeometry.FunctionField.DivisorialValuationModel
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.RestrictOpenDivisorOver

/-!
# Log discrepancies along generically finite crepant pull-backs

Let `ν : X' ⟶ X` be a proper, generically finite, surjective morphism of normal varieties over a
field `k` of characteristic zero, `V ⊆ X` an open subset with preimage `V' = ν⁻¹(V)`, `Ω` a
nonzero rational top form on `X` and `D` a `ℚ`-divisor on `V` with `div_V(Ω) + D` `ℚ`-Cartier.
Put `D' = ν^*(div_V(Ω) + D) - div_{V'}(ν^*Ω)`, so that `div_{V'}(ν^*Ω) + D'` is the crepant
pull-back of `div_V(Ω) + D`. For every divisor `(Z', g', E')` over `X'` with `g'(η_{E'}) ∈ V'`
there are a divisor `(Z, g, E)` over `X` with `g(η_E) = ν(g'(η_{E'}))` and an integer `e ≥ 1`
with `ord_{E'}|_{k(X)} = e · ord_E` and `a_ℓ(ord_{E'}, V', D') = e · a_ℓ(ord_E, V, D)`.

The proof Stein-factorizes `ν|_{V'}` into a proper birational morphism followed by a finite one;
log discrepancies are unchanged along the first and multiplied by the ramification index along
the second (`Intersection.isLogDiscrepancy_natCast_mul_of_isFinite`), and the restricted
valuation is realized by a divisor over `X` (`Flips.ProperDivisorOver.exists_valuation_eq_comap`).

## Main results

* `Flips.ProperDivisorOver.exists_isLogDiscrepancy_natCast_mul_iff`: the divisor `(Z, g, E)` over
  `X` and the index `e`.

## Implementation notes

* *Generically finite* is the finiteness of `k(X')` over `k(X)`.
* The open sets are `V : X.Opens` with `k`-structure `V.ι ≫ s_X` and `ν⁻¹ᵁ V` with `k`-structure
  `(ν ∣_ V) ≫ V.ι ≫ s_X`. The divisor `div_V(Ω)` is the divisor of the pull-back of `Ω` to `V`,
  and `div_{V'}(ν^*Ω)` that of its further pull-back along `ν ∣_ V`. The defining equation of
  `D'` is the `ℚ`-Cartier pull-back `div_{V'}(ν^*Ω) + D' = (ν ∣_ V)^*(div_V(Ω) + D)`
  (`Mori.QDivisor.IsPullback`).
* `ord_{E'}|_{k(X)} = e · ord_E` reads `ord_{E'}(ν^* g) = ord_E(g)^e` in the multiplicative
  value group `ℤᵐ⁰`.
* The valuations `ord_E` and `ord_{E'}` are valuations of `k(X)` and `k(X')`; the log
  discrepancies over `V` and `V'` are taken for the valuations `F` of `k(V)` and `F'` of `k(V')`
  that restrict to them along the isomorphisms `k(X) ≅ k(V)` and `k(X') ≅ k(V')`.
* The log discrepancy is the relation `Flips.IsLogDiscrepancy` between a valuation and a real
  number, so the equation of log discrepancies is stated as: `b` is `a_ℓ(ord_E, V, D)` if and only
  if `e · b` is `a_ℓ(ord_{E'}, V', D')`.
* [KollarFlips] works over `ℂ`; here `k` is any field of characteristic zero.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips]
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

open scoped WithZero

namespace MMP.Flips.ProperDivisorOver

open MMP.Mori

/-! ### Stein factorization of a generically finite morphism -/

/-- Surjectivity of the function field map of the first Stein factor. -/
private theorem functionFieldMap_surjective_of_stein {W W' W'' : Scheme.{u}} [IsIntegral W]
    [IsIntegral W'] [IsIntegral W''] (p : W' ⟶ W'') (h : W'' ⟶ W) [IsProper p] [IsDominant p]
    [IsDominant h] (hp : ∀ U : W''.Opens, IsIso (p.app U))
    (hgen : ∀ x : W', (p ≫ h) x = genericPoint W → x = genericPoint W') :
    Function.Surjective (functionFieldMap p) := by
  intro s
  obtain ⟨U', hη', t, rfl⟩ := TopCat.Presheaf.germ_exist W'.presheaf (x := genericPoint W') s
  have hpη : p (genericPoint W') = genericPoint W'' := map_genericPoint_of_isDominant p
  have hhη : h (genericPoint W'') = genericPoint W := map_genericPoint_of_isDominant h
  have hcl : IsClosed (p '' (U'ᶜ : Set W')) :=
    p.isClosedMap _ (U'.isOpen.isClosed_compl)
  let U'' : W''.Opens := ⟨(p '' (U'ᶜ : Set W'))ᶜ, hcl.isOpen_compl⟩
  have hη'' : genericPoint W'' ∈ U'' := by
    rintro ⟨z, hz, hzp⟩
    have : (p ≫ h) z = genericPoint W := by
      rw [Scheme.Hom.comp_apply, hzp, hhη]
    exact hz (hgen z this ▸ hη')
  have hle : p ⁻¹ᵁ U'' ≤ U' := by
    intro z hz
    by_contra hzU
    exact hz ⟨z, hzU, rfl⟩
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (p.app U'')).2
    (W'.presheaf.map (homOfLE hle).op t)
  refine ⟨W''.presheaf.germ U'' (genericPoint W'') hη'' a, ?_⟩
  have hmem : genericPoint W' ∈ p ⁻¹ᵁ U'' := by
    change p (genericPoint W') ∈ U''
    rw [hpη]; exact hη''
  have h1 : (functionFieldMap p) (W''.presheaf.germ U'' (genericPoint W'') hη'' a) =
      W'.presheaf.germ (p ⁻¹ᵁ U'') (genericPoint W') hmem (p.app U'' a) := by
    have h2 := Scheme.Hom.germ_stalkMap_apply p U'' (genericPoint W') (by
      change p (genericPoint W') ∈ U''
      rw [hpη]; exact hη'') a
    rw [← h2]
    unfold functionFieldMap
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    congr 1
    exact TopCat.Presheaf.germ_stalkSpecializes_apply (F := W''.presheaf) hη''
      (specializes_of_eq hpη) a
  rw [h1, ha, ← TopCat.Presheaf.germ_res_apply W'.presheaf (homOfLE hle) (genericPoint W') hmem]

/-- A dominant proper morphism of integral schemes inducing a bijection of function fields is
birational. -/
private theorem isBirationalMorphism_of_functionFieldMap_bijective' {Y Z : Scheme.{u}}
    [IsIntegral Y] [IsIntegral Z] (g : Y ⟶ Z) [LocallyOfFiniteType g] [IsProper g]
    [IsDominant g] (hbij : Function.Bijective (functionFieldMap g)) :
    MMP.Mori.IsBirationalMorphism g := by
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : Finite (irreducibleComponents Z) := by
    rw [irreducibleComponents_eq_singleton]
    exact Set.finite_singleton _
  haveI : IsIso (g.stalkMap (genericPoint Y)) := by
    haveI : ValuationRing (Z.presheaf.stalk (g (genericPoint Y))) := by
      rw [map_genericPoint_of_isDominant]
      infer_instance
    exact MMP.Positivity.isIso_stalkMap_of_valuationRing g hbij _
  have hb : IsBirational g := by
    refine isBirational_of_bijOn_of_isIso_stalkMap g ?_ fun x hx => ?_
    · rw [genericPoints_eq_singleton, genericPoints_eq_singleton]
      exact Set.bijOn_singleton.mpr (map_genericPoint_of_isDominant g)
    · rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact inferInstance
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ := exists_dense_opens_isIso_resLE_of_isBirational g hb
    (Or.inl ⟨inferInstance, inferInstance⟩)
  exact MMP.Flips.isBirationalMorphism_of_isIso_resLE g U V hU.nonempty hV.nonempty hUV hiso

/-- The dimension of the source of a generically finite dominant morphism of varieties. -/
private theorem topologicalKrullDim_eq_of_finite_functionField {k : Type u} [Field k]
    {W W' : Scheme.{u}} {sW : W ⟶ Spec (.of k)} [IsIntegral W] [IsIntegral W']
    [LocallyOfFiniteType sW] (φ : W' ⟶ W) [IsDominant φ] [LocallyOfFiniteType (φ ≫ sW)]
    (hfin : letI := functionFieldMapAlgebra φ; Module.Finite W.functionField W'.functionField) :
    topologicalKrullDim W' = topologicalKrullDim W := by
  letI := functionFieldAlgebra sW
  letI := functionFieldAlgebra (φ ≫ sW)
  letI := functionFieldMapAlgebra φ
  haveI := isScalarTower_functionFieldMap sW φ
  haveI : Algebra.IsAlgebraic W.functionField W'.functionField := Algebra.IsAlgebraic.of_finite _ _
  have h1 := trdeg_add_eq k W.functionField (A := W'.functionField)
  rw [(trdeg_eq_zero_iff (R := W.functionField) (A := W'.functionField)).mpr inferInstance,
    add_zero] at h1
  rw [← toENat_trdeg_functionField (sX := φ ≫ sW), ← h1, toENat_trdeg_functionField (sX := sW)]

/-- **Stein factorization of a generically finite proper surjection of normal varieties.** The
first factor is proper and birational, the second finite surjective, and the middle scheme a
normal variety. -/
private theorem exists_stein_birational_finite {k : Type u} [Field k]
    {W W' : Scheme.{u}} {sW : W ⟶ Spec (.of k)} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW] [IsIntegral W']
    [IsLocallyNoetherian W'] [IsNormal W'] (hW : IsNormalVariety k sW) (φ : W' ⟶ W)
    [IsProper φ] [Surjective φ] (hW' : IsNormalVariety k (φ ≫ sW))
    (hfin : letI := functionFieldMapAlgebra φ; Module.Finite W.functionField W'.functionField) :
    ∃ (W'' : Scheme.{u}) (p : W' ⟶ W'') (h : W'' ⟶ W), p ≫ h = φ ∧ IsProper p ∧
      IsBirationalMorphism p ∧ IsFinite h ∧ Surjective h ∧ IsNormalVariety k (h ≫ sW) := by
  haveI : AlgebraicGeometry.IsVariety k (φ ≫ sW) := hW'.1
  obtain ⟨W'', p, h, ⟨hS⟩, hP, hSurj, hiso, -, hFin, hvar, -, hnorm, -, -⟩ :=
    MMP.Resolution.Bridges.exists_steinFactorization_of_isVariety (φ ≫ sW) sW φ rfl
  have hcomp : p ≫ h = φ := hS.comp
  subst hcomp
  haveI : IsIntegral W'' := hvar.toIsIntegral
  haveI : IsNormal W'' := hnorm inferInstance
  haveI : LocallyOfFiniteType (h ≫ sW) := hvar.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType p := by
    haveI : LocallyOfFiniteType (p ≫ h ≫ sW) := by
      rw [← Category.assoc]; infer_instance
    exact locallyOfFiniteType_of_comp p (h ≫ sW)
  haveI : IsDominant p := inferInstance
  haveI hhs : Surjective h := ⟨fun w => by
    obtain ⟨x, rfl⟩ := Surjective.surj (f := p ≫ h) w
    exact ⟨p x, rfl⟩⟩
  haveI : IsDominant h := inferInstance
  haveI : IsDominant (p ≫ h) := inferInstance
  have hdim := topologicalKrullDim_eq_of_finite_functionField (sW := sW) (p ≫ h) hfin
  letI : W.Over (Spec (.of k)) := ⟨sW⟩
  letI : W'.Over (Spec (.of k)) := ⟨(p ≫ h) ≫ sW⟩
  haveI : (p ≫ h).IsOver (Spec (.of k)) := ⟨rfl⟩
  haveI : LocallyOfFiniteType (W ↘ Spec (.of k)) := hW.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (W' ↘ Spec (.of k)) := hW'.1.toLocallyOfFiniteType
  haveI : QuasiCompact (W ↘ Spec (.of k)) := hW.1.toQuasiCompact
  haveI : QuasiCompact (W' ↘ Spec (.of k)) := hW'.1.toQuasiCompact
  have hgen : ∀ x : W', (p ≫ h) x = genericPoint W → x = genericPoint W' := fun x hx =>
    MMP.GenericCovering.eq_genericPoint_of_apply_eq_genericPoint (K := k) (p ≫ h) hdim hx
  have hbij : Function.Bijective (functionFieldMap p) :=
    ⟨RingHom.injective _, functionFieldMap_surjective_of_stein p h hiso hgen⟩
  exact ⟨W'', p, h, rfl, hP, isBirationalMorphism_of_functionFieldMap_bijective' p hbij,
    hFin, hhs, hvar, hnorm inferInstance⟩

/-! ### Forms and divisors along a composite -/

/-- Pull-back of rational forms along `f` (generically finite, equal dimension) and then a
birational `g` is the pull-back along the composite. -/
private theorem pullbackRationalPluriForms_comp_of_dim_eq {k : Type u} [Field k] [CharZero k]
    {X Y Z : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral Z] {sX : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType sX] (f : Y ⟶ X) (g : Z ⟶ Y) [IsDominant f] [IsDominant g]
    [LocallyOfFiniteType (f ≫ sX)] {d : ℕ} (hX : topologicalKrullDim X = d)
    (hY : topologicalKrullDim Y = d) (hg : Function.Bijective (functionFieldMap g)) {m : ℤ}
    (τ : RationalPluriForms sX d m) :
    pullbackRationalPluriForms (f ≫ sX) g (pullbackRationalPluriForms sX f τ) =
      (pullbackRationalPluriForms sX (g ≫ f) τ : RationalPluriForms (g ≫ f ≫ sX) d m) := by
  let := functionFieldAlgebra sX
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldAlgebra (g ≫ f ≫ sX)
  let := functionFieldMapAlgebra f
  let := functionFieldMapAlgebra g
  let := functionFieldMapAlgebra (g ≫ f)
  have := isScalarTower_functionFieldMap sX f
  have := isScalarTower_functionFieldMap (f ≫ sX) g
  have : IsScalarTower k X.functionField Z.functionField :=
    isScalarTower_functionFieldMap sX (g ≫ f)
  have : IsScalarTower X.functionField Y.functionField Z.functionField :=
    IsScalarTower.of_algebraMap_eq fun a =>
      (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply g f a).symm
  obtain ⟨ω0, hω0⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq sX f hX hY
  have hd' : (Algebra.trdeg k Y.functionField).toNat = d :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := f ≫ sX) hY
  obtain ⟨ω1, hω1⟩ := exists_isPullbackGenerator_of_bijective (f ≫ sX) g hg hd'
  have hω' : IsPullbackGenerator Z.functionField
      (topFormsMap k X.functionField Y.functionField d ω0) :=
    MMP.Threefold.Mori.Helpers.IsPullbackGenerator.of_span hω1 hω0.2.1 hω0.2.2
  exact MMP.Threefold.Mori.Helpers.pullbackForms_comp hω0 hω' τ

/-- The pull-back of a nonzero form along a dominant morphism of varieties of the same dimension
is nonzero (characteristic zero). -/
private theorem pullbackRationalPluriForms_ne_zero_of_dim_eq {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] {sX : X ⟶ Spec (.of k)}
    [LocallyOfFiniteType sX] (f : Y ⟶ X) [IsDominant f] [LocallyOfFiniteType (f ≫ sX)] {d : ℕ}
    (hX : topologicalKrullDim X = d) (hY : topologicalKrullDim Y = d) {m : ℤ}
    {τ : RationalPluriForms sX d m} (hτ : τ ≠ 0) : pullbackRationalPluriForms sX f τ ≠ 0 := by
  let := functionFieldAlgebra sX
  obtain ⟨ω, hω⟩ := exists_isPullbackGenerator_of_topologicalKrullDim_eq sX f hX hY
  let := functionFieldAlgebra (f ≫ sX)
  let := functionFieldMapAlgebra f
  have := isScalarTower_functionFieldMap sX f
  intro h0
  have h0' : pullbackFormsAlong hω m τ = 0 := pullbackForms_eq hω m τ ▸ h0
  have h1 : algebraMap X.functionField Y.functionField
      ((ZTensorPower.basis (basisOfSpanSingleton hω.1 hω.ne_zero) m).repr τ ()) = 0 := by
    rw [← repr_pullbackFormsAlong hω m τ, h0']
    simp
  exact repr_ne_zero_of_ne_zero _ hτ ((map_eq_zero_iff _ (algebraMap _ _).injective).mp h1)

/-- The coefficients of an integral divisor `N` with `N = m G` as `ℚ`-divisors. -/
private theorem coeff_eq_of_toQDivisor_eq_smul' {X : Scheme.{u}} {N : Divisor X} {G : QDivisor X}
    {m : ℕ} (hN : Divisor.toQDivisor N = (m : ℤ) • G) (Γ : MMP.Mori.PrimeDivisor X) :
    (N.coeff Γ : ℝ) = m * (G.coeff Γ : ℝ) := by
  have h1 := congrArg (fun G : QDivisor X => G.coeff Γ) hN
  simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
    Int.cast_natCast] at h1
  exact_mod_cast h1

/-- **A boundary on an intermediate cover.** If `K + D` is `ℚ`-Cartier with pull-back `K' + D'`
along `p ≫ h`, then for every divisor `K''` on the intermediate cover there is `D''` with
`K'' + D''` the pull-back of `K + D` along `h`, and `p^*(K'' + D'') = K' + D'`. -/
private theorem exists_boundary_on_cover {W W'' W' : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] [IsIntegral W''] [IsLocallyNoetherian W'']
    [IsNormal W''] [CompactSpace W''] [IsIntegral W'] [IsLocallyNoetherian W'] [IsNormal W']
    [CompactSpace W'] (p : W' ⟶ W'') (h : W'' ⟶ W) [IsDominant p] [IsDominant h]
    {K : Divisor W} {D : QDivisor W} (hq : (Divisor.toQDivisor K + D).IsQCartier)
    (K'' : Divisor W'') {K' : Divisor W'} {D' : QDivisor W'}
    (hpull : ∃ hB, (Divisor.toQDivisor K + D).IsPullback (p ≫ h) hB
      (Divisor.toQDivisor K' + D')) :
    ∃ D'' : QDivisor W'',
      (∃ hB, (Divisor.toQDivisor K + D).IsPullback h hB (Divisor.toQDivisor K'' + D'')) ∧
      IsRCartierPullback p (Divisor.toRDivisor K'' + QDivisor.toRDivisor D'')
        (Divisor.toRDivisor K' + QDivisor.toRDivisor D') ∧
      IsCartierCombination (Divisor.toRDivisor K'' + QDivisor.toRDivisor D'') := by
  classical
  obtain ⟨hB, hP⟩ := hpull
  obtain ⟨m₀, hm₀, M, hM, hMc⟩ := hq.exists_pos
  have hm₀' : (m₀ : ℤ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hm₀r : (m₀ : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have hBh : ∀ Z : irreducibleComponents W'',
      h (componentGenericPoint W'' Z) ∉ (Divisor.toQDivisor K + D).supp := fun Z hZ =>
    MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp h M Z
      (by rwa [← QDivisor.supp_eq_of_toQDivisor_eq hm₀' hM] at hZ)
  obtain ⟨B'', hB''⟩ := (hq.existsUnique_isPullback hBh).exists
  obtain ⟨M'', hM'', hMpb''⟩ := hB'' m₀ hm₀ M hM hMc
  obtain ⟨M', hM', hMpb'⟩ := hP m₀ hm₀ M hM hMc
  have hM''c : M''.IsCartier := hMpb''.isCartier hMc
  obtain ⟨X'', hX''⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant p hM''c
  have hcomp := Divisor.IsPullback.comp hMc hMpb'' hX'' (fun Z =>
    MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp (p ≫ h) M Z)
  have hXeq : X'' = M' := Divisor.IsPullback.eq hMc hcomp hMpb'
  subst hXeq
  have hco := fun {Z : Scheme.{u}} {G : QDivisor Z} {N : Divisor Z}
    (hN : Divisor.toQDivisor N = (m₀ : ℤ) • G) => coeff_eq_of_toQDivisor_eq_smul' hN
  set D'' : QDivisor W'' := B'' - Divisor.toQDivisor K'' with hD''
  have e : Divisor.toQDivisor K'' + D'' = B'' := by rw [hD'']; abel
  have eq1 : Divisor.toRDivisor K'' + QDivisor.toRDivisor D'' =
      ∑ j : Fin 1, (m₀ : ℝ)⁻¹ • Divisor.toRDivisor M'' := by
    ext Γ
    have h2 := hco hM'' Γ
    have h3 : (B''.coeff Γ : ℝ) = (K''.coeff Γ : ℝ) + (D''.coeff Γ : ℝ) := by
      have := congrArg (fun G : QDivisor W'' => G.coeff Γ) e
      simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor] at this
      rw [← this]; push_cast; ring
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor,
      Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    rw [h2]
    field_simp
    linarith
  have eq2 : Divisor.toRDivisor K' + QDivisor.toRDivisor D' =
      ∑ j : Fin 1, (m₀ : ℝ)⁻¹ • Divisor.toRDivisor X'' := by
    ext Γ
    have h2 := hco hM' Γ
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor,
      Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toQDivisor]
    push_cast
    field_simp
  refine ⟨D'', ⟨hBh, e ▸ hB''⟩, ⟨1, fun _ => (m₀ : ℝ)⁻¹, fun _ => M'', fun _ => X'',
    fun _ => hM''c, eq1, fun _ => ⟨_, hX''⟩, eq2⟩, 1, fun _ => (m₀ : ℝ)⁻¹, fun _ => M'',
    fun _ => hM''c, ?_⟩
  simpa only [toRDivisor_eq_mapCoeffs] using eq1

/-! ### The dictionary between the two log discrepancies -/

section Dictionary

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- A datum computing the discrepancy `a_ω(E, B)`, with `div(ω)` a canonical divisor, computes
the log discrepancy `1 + a_ω(E, B)`. -/
private theorem isLogDiscrepancy_one_add_of_isDiscrepancyWith' {n : ℕ} {B : RDivisor X}
    {ω : RationalPluriForms sX n 1} {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X}
    {E : ProperDivisorOver k sX} {a : ℝ} (hK : (divisorOfForm ω).IsCanonicalDivisor sX n)
    (h : IsDiscrepancyWith sX n B ω r L E a) :
    MMP.Intersection.IsLogDiscrepancy sX n B E.toDivisorOver (1 + a) := by
  obtain ⟨hX, -, hω0, hLc, hsum, L', hpb, rfl⟩ := h
  refine ⟨hX, E.isProper, ω, hω0, ⟨divisorOfForm ω, hK, fun Γ => rfl⟩, m, r, L, L', hLc,
    fun Γ => ?_, hpb, by ring⟩
  simpa only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_divisorOfForm,
    coeff_sum_smul_toRDivisor] using congrArg (fun D : RDivisor X => D.coeff Γ) hsum

/-- Every presentation of `div(ω) + B` by Cartier divisors computes a discrepancy on every
proper model. -/
private theorem exists_isDiscrepancyWith' (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {B : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω0 : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + B = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver k sX) : ∃ a, IsDiscrepancyWith sX n B ω r L E a := by
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : CompactSpace E.Y := by
    have := E.isNormalVariety.1
    exact QuasiCompact.compactSpace_of_compactSpace (E.f ≫ sX)
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨(E.toDivisorOver.ordPullback ω : ℝ) - ∑ j, r j * ((L' j).coeff E.E : ℝ), hX, hn, hω0,
    hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- A discrepancy computed with a fixed canonical divisor `K` gives the log discrepancy of any
proper model of the valuation. -/
private theorem isLogDiscrepancy_of_isDiscrepancy' [PerfectField k] {n : ℕ} {K : Divisor X}
    {B : RDivisor X} {E : ProperDivisorOver k sX} {a : ℝ}
    (h : IsDiscrepancy sX n K B E.valuation a) :
    MMP.Intersection.IsLogDiscrepancy sX n B E.toDivisorOver (1 + a) := by
  obtain ⟨hK, -, -, E', ω, m, r, L, hv, rfl, hw⟩ := h
  obtain ⟨hX, hn, hω0, hLc, hsum, -⟩ := id hw
  obtain ⟨c, hc⟩ := exists_isDiscrepancyWith' hX hn hω0 hLc hsum E
  obtain rfl := hc.eq hw hv.symm
  exact isLogDiscrepancy_one_add_of_isDiscrepancyWith' hK hc

/-- `Flips.IsLogDiscrepancy` of the valuation of a proper model gives the log discrepancy
of that model. -/
private theorem isLogDiscrepancy_intersection_of_flips [PerfectField k] {n : ℕ} {K : Divisor X}
    {B : RDivisor X} {E : ProperDivisorOver k sX} {b : ℝ}
    (h : IsLogDiscrepancy sX n K B E.valuation b) :
    MMP.Intersection.IsLogDiscrepancy sX n B E.toDivisorOver b := by
  obtain ⟨a, ha, rfl⟩ := h
  exact isLogDiscrepancy_of_isDiscrepancy' ha

end Dictionary

/-! ### Comparison of log discrepancies along the Stein factorization -/

/-- A nonzero rational top form on a normal variety of dimension `n` has a canonical divisor. -/
private theorem isCanonicalDivisor_divisorOfForm {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {ω : RationalPluriForms sX n 1} (hω : ω ≠ 0) :
    (divisorOfForm ω).IsCanonicalDivisor sX n := by
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor sX hX hn
  exact hK₀.of_linearlyEquivalent (by
    simpa using MMP.Positivity.linearlyEquivalent_divisorOfForm_zsmul hX hK₀ hω)

section Comp

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
  (hf : IsBirationalMorphism f) [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]

/-- The divisor `(Y', f ∘ g, E)` over `X` of a divisor `(Y', g, E)` over `Y`. -/
private def compDivisorOver' (E : ProperDivisorOver k (f ≫ sX)) :
    ProperDivisorOver k sX where
  Y := E.Y
  f := E.f ≫ f
  isNormalVariety := by
    have h := E.isNormalVariety
    rwa [← Category.assoc] at h
  isBirationalMorphism := by
    haveI := E.isIntegral
    haveI := E.isProper
    exact isBirationalMorphism_comp_of_isBirational f E.f
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hf)
      (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism E.isBirationalMorphism)
  E := E.E
  isProper := by
    haveI := E.isProper
    infer_instance

/-- The valuation of the composite divisor over `X` is `ord_E ∘ f^*`. -/
private theorem compDivisorOver'_valuation (E : ProperDivisorOver k (f ≫ sX)) :
    haveI : IsDominant f := hf.isDominant
    (compDivisorOver' f hf E).valuation = E.valuation.comap (functionFieldMap f) := by
  haveI : IsDominant f := hf.isDominant
  haveI := E.isIntegral
  haveI := E.isDominant
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  ext a
  change E.E.divisorialValuation _ = E.E.divisorialValuation _
  congr 1
  exact (MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply E.f f a).symm

end Comp

/-- **Forward direction of the log discrepancy comparison.** -/
private theorem isLogDiscrepancy_forward {k : Type u} [Field k] [CharZero k]
    {W W'' W' : Scheme.{u}} {sW : W ⟶ Spec (.of k)} (h : W'' ⟶ W) (p : W' ⟶ W'')
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    [IsIntegral W''] [IsLocallyNoetherian W''] [IsNormal W''] [CompactSpace W'']
    [LocallyOfFiniteType (h ≫ sW)] [IsIntegral W'] [IsLocallyNoetherian W'] [IsNormal W']
    [CompactSpace W'] [LocallyOfFiniteType ((p ≫ h) ≫ sW)] [IsProper p] [IsFinite h]
    [Surjective h] [IsDominant p] [IsDominant h]
    (hW : IsNormalVariety k sW) (hW'' : IsNormalVariety k (h ≫ sW))
    (hW' : IsNormalVariety k ((p ≫ h) ≫ sW)) (hpb : IsBirationalMorphism p)
    {n : ℕ} (hn : topologicalKrullDim W = n) (hn'' : topologicalKrullDim W'' = n)
    (hn' : topologicalKrullDim W' = n) {Ω : RationalPluriForms sW n 1} (hΩ : Ω ≠ 0)
    {D : QDivisor W} {D' : QDivisor W'}
    (hq : (Divisor.toQDivisor (divisorOfForm Ω) + D).IsQCartier)
    (hpull : ∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + D).IsPullback (p ≫ h) hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sW (p ≫ h) Ω)) + D'))
    (E' : ProperDivisorOver k ((p ≫ h) ≫ sW)) {v : Valuation W.functionField ℤᵐ⁰}
    (hv : MMP.Intersection.IsNormalizedDivisorialValuation k sW v) {e : ℕ}
    (he : ∀ g : W.functionField, E'.valuation (functionFieldMap (p ≫ h) g) = v g ^ e) {b : ℝ}
    (hb : IsLogDiscrepancy sW n (divisorOfForm Ω) (QDivisor.toRDivisor D) v b) :
    IsLogDiscrepancy ((p ≫ h) ≫ sW) n (divisorOfForm (pullbackRationalPluriForms sW (p ≫ h) Ω))
      (QDivisor.toRDivisor D') E'.valuation (e * b) := by
  classical
  haveI : IsDominant (p ≫ h) := inferInstance
  have hΩ'' : pullbackRationalPluriForms sW h Ω ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_dim_eq h hn hn'' hΩ
  have hbij := hpb.functionFieldMap_bijective
  have hd'' : (letI := functionFieldAlgebra (h ≫ sW)
      (Algebra.trdeg k W''.functionField).toNat = n) :=
    toNat_trdeg_functionField_of_topologicalKrullDim_eq hn''
  have hΩ' : pullbackRationalPluriForms (h ≫ sW) p (pullbackRationalPluriForms sW h Ω) ≠ 0 :=
    Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero p hbij hd'' hΩ''
  have hC1 := pullbackRationalPluriForms_comp_of_dim_eq (sX := sW) h p hn hn'' hbij Ω
  have hKeq : divisorOfForm (pullbackRationalPluriForms (h ≫ sW) p
      (pullbackRationalPluriForms sW h Ω)) =
      divisorOfForm (pullbackRationalPluriForms sW (p ≫ h) Ω) := by
    rw [hC1]; rfl
  have hK'' : (divisorOfForm (pullbackRationalPluriForms sW h Ω)).IsCanonicalDivisor
      (h ≫ sW) n := isCanonicalDivisor_divisorOfForm hW'' hn'' hΩ''
  have hW'a : IsNormalVariety k (p ≫ h ≫ sW) := hW'
  have hK' : (divisorOfForm (pullbackRationalPluriForms (h ≫ sW) p
      (pullbackRationalPluriForms sW h Ω))).IsCanonicalDivisor (p ≫ h ≫ sW) n :=
    isCanonicalDivisor_divisorOfForm hW'a hn' hΩ'
  obtain ⟨D'', ⟨hB'', hpullh⟩, hRC, hKD''⟩ :=
    exists_boundary_on_cover p h hq (divisorOfForm (pullbackRationalPluriForms sW h Ω)) hpull
  rw [← hKeq] at hRC
  obtain ⟨Dv, hDv, rfl⟩ := hv
  let Ev : ProperDivisorOver k sW := ⟨Dv, hDv⟩
  have hInt : MMP.Intersection.IsLogDiscrepancy sW n (QDivisor.toRDivisor D)
      Ev.toDivisorOver b := isLogDiscrepancy_intersection_of_flips (E := Ev) hb
  let E'' : ProperDivisorOver k (p ≫ h ≫ sW) := E'
  let F := compDivisorOver' p hpb E''
  have hFval : F.valuation = E'.valuation.comap (functionFieldMap p) :=
    compDivisorOver'_valuation p hpb E''
  have he'' : ∀ g : W.functionField, F.valuation (functionFieldMap h g) = Dv.valuation g ^ e := by
    intro g
    rw [hFval]
    change E'.valuation (functionFieldMap p (functionFieldMap h g)) = _
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply p h g]
    exact he g
  have hfin := MMP.Intersection.isLogDiscrepancy_natCast_mul_of_isFinite sW h hW'' hΩ
    (KX := divisorOfForm Ω) (fun Γ => coeff_divisorOfForm Ω Γ)
    (KY := divisorOfForm (pullbackRationalPluriForms sW h Ω))
    (fun Γ => coeff_divisorOfForm _ Γ) hq ⟨hB'', hpullh⟩ (D := Ev.toDivisorOver)
    (D' := F.toDivisorOver) F.isProper he'' hInt
  have hdisc := MMP.Fourfold.isDiscrepancy_of_isLogDiscrepancy hW'' hK'' hKD''
    (E := F) hfin
  rw [hFval] at hdisc
  have hcrep := (isDiscrepancy_comap_functionFieldMap_iff hW'' hΩ'' hK'' hKD'' p hW'a hpb hRC
    hK' E'' (e * b - 1)).mp hdisc
  refine ⟨e * b - 1, ?_, by ring⟩
  rw [← hKeq]
  exact hcrep

/-- A `ℚ`-Cartier `ℚ`-divisor is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_of_isQCartier' {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {B : QDivisor X} (hB : B.IsQCartier) :
    IsCartierCombination (QDivisor.toRDivisor B) := by
  obtain ⟨m₀, hm₀, M, hM, hMc⟩ := hB.exists_pos
  have hm₀r : (m₀ : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have key : QDivisor.toRDivisor B = ∑ j : Fin 1, (m₀ : ℝ)⁻¹ • Divisor.toRDivisor M := by
    ext Γ
    have h1 := congrArg (fun G : QDivisor X => G.coeff Γ) hM
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
      Int.cast_natCast] at h1
    have h2 : (M.coeff Γ : ℝ) = m₀ * (B.coeff Γ : ℝ) := by exact_mod_cast h1
    simp only [QDivisor.coeff_toRDivisor, Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul]
    rw [h2]
    field_simp
  exact ⟨1, fun _ => (m₀ : ℝ)⁻¹, fun _ => M, fun _ => hMc, by
    simpa only [toRDivisor_eq_mapCoeffs] using key⟩

/-- **Core comparison of log discrepancies.** For a proper generically finite surjection
`φ : W' ⟶ W` of normal varieties and a divisor `E'` over `W'`, there are `e ≥ 1` and a
divisorial valuation `v` of `k(W)` with `ord_{E'} ∘ φ^* = v ^ e`, and `b` is the log discrepancy
of `v` over `W` if and only if `e b` is that of `ord_{E'}` over `W'`. -/
private theorem core_comparison {k : Type u} [Field k] [CharZero k]
    {W W' : Scheme.{u}} {sW : W ⟶ Spec (.of k)} (φ : W' ⟶ W)
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    [IsIntegral W'] [IsLocallyNoetherian W'] [IsNormal W'] [CompactSpace W']
    [LocallyOfFiniteType (φ ≫ sW)] [IsProper φ] [Surjective φ] [IsDominant φ]
    (hW : IsNormalVariety k sW) (hW' : IsNormalVariety k (φ ≫ sW))
    (hfin : letI := functionFieldMapAlgebra φ; Module.Finite W.functionField W'.functionField)
    {n : ℕ} {Ω : RationalPluriForms sW n 1} (hΩ : topologicalKrullDim W = n → Ω ≠ 0)
    {D : QDivisor W} {D' : QDivisor W'}
    (hq : (Divisor.toQDivisor (divisorOfForm Ω) + D).IsQCartier)
    (hpull : ∃ hB, (Divisor.toQDivisor (divisorOfForm Ω) + D).IsPullback φ hB
      (Divisor.toQDivisor (divisorOfForm (pullbackRationalPluriForms sW φ Ω)) + D'))
    (E' : ProperDivisorOver k (φ ≫ sW)) :
    ∃ (v : Valuation W.functionField ℤᵐ⁰) (e : ℕ), 0 < e ∧
      MMP.Intersection.IsNormalizedDivisorialValuation k sW v ∧
      (∀ g : W.functionField, E'.valuation (functionFieldMap φ g) = v g ^ e) ∧
      ∀ b : ℝ, IsLogDiscrepancy sW n (divisorOfForm Ω) (QDivisor.toRDivisor D) v b ↔
        IsLogDiscrepancy (φ ≫ sW) n (divisorOfForm (pullbackRationalPluriForms sW φ Ω))
          (QDivisor.toRDivisor D') E'.valuation (e * b) := by
  classical
  obtain ⟨W'', p, h, hph, hP, hpb, hFin, hSurj, hvar⟩ :=
    exists_stein_birational_finite hW φ hW' hfin
  subst hph
  haveI := hP
  haveI := hFin
  haveI := hSurj
  haveI : IsIntegral W'' := hvar.1.toIsIntegral
  haveI : IsNormal W'' := hvar.2
  haveI : LocallyOfFiniteType (h ≫ sW) := hvar.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W'' := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sW)
  haveI : CompactSpace W'' := by
    haveI := hvar.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (h ≫ sW)
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant h := inferInstance
  have hdim' : topologicalKrullDim W' = topologicalKrullDim W :=
    topologicalKrullDim_eq_of_finite_functionField (sW := sW) (p ≫ h) hfin
  have hW'a : IsNormalVariety k (p ≫ h ≫ sW) := hW'
  have hdim'' : topologicalKrullDim W'' = topologicalKrullDim W' := by
    haveI : AlgebraicGeometry.IsVariety k (h ≫ sW) := hvar.1
    haveI : AlgebraicGeometry.IsVariety k ((p ≫ h) ≫ sW) := hW'.1
    haveI : MMP.Mori.IsVariety k (p ≫ h ≫ sW) := hW'a.1
    exact MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism (h ≫ sW) (p ≫ h ≫ sW)
      hpb
  -- the valuation
  let E'' : ProperDivisorOver k (p ≫ h ≫ sW) := E'
  let F := compDivisorOver' p hpb E''
  have hFval : F.valuation = E'.valuation.comap (functionFieldMap p) :=
    compDivisorOver'_valuation p hpb E''
  obtain ⟨v, hv, e, he0, hev⟩ := MMP.Fourfold.exists_isNormalizedDivisorialValuation_comap_eq_pow
    k sW h hW.1 hvar.1 F.valuation ⟨F.toDivisorOver, F.isProper, rfl⟩
  have hvφ : ∀ g : W.functionField, E'.valuation (functionFieldMap (p ≫ h) g) = v g ^ e := by
    intro g
    rw [← hev g, hFval]
    change _ = E'.valuation (functionFieldMap p (functionFieldMap h g))
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply p h g]
  refine ⟨v, e, he0, hv, hvφ, fun b => ⟨fun hb => ?_, fun hb' => ?_⟩⟩
  · obtain ⟨a, ⟨hK, -⟩, -⟩ := id hb
    have hn := hK.topologicalKrullDim_eq
    have hn' : topologicalKrullDim W' = n := hdim'.trans hn
    exact isLogDiscrepancy_forward h p hW hvar hW' hpb hn (hdim''.trans hn') hn' (hΩ hn) hq
      hpull E' hv hvφ hb
  · obtain ⟨a', ⟨hK', -⟩, -⟩ := id hb'
    have hn' : topologicalKrullDim W' = n := hK'.topologicalKrullDim_eq
    have hn : topologicalKrullDim W = n := hdim'.symm.trans hn'
    have hn'' : topologicalKrullDim W'' = n := hdim''.trans hn'
    have hK : (divisorOfForm Ω).IsCanonicalDivisor sW n :=
      isCanonicalDivisor_divisorOfForm hW hn (hΩ hn)
    have hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm Ω) +
        QDivisor.toRDivisor D) := by
      have := isCartierCombination_of_isQCartier' hq
      simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using this
    obtain ⟨Dv, hDv, hvD⟩ := id hv
    obtain ⟨b₀, hb₀⟩ :=
      MMP.Flips.exists_isLogDiscrepancy_of_isCanonicalDivisor
        hW hK hKD (⟨Dv, hDv⟩ : ProperDivisorOver k sW)
    have hb₀' : IsLogDiscrepancy sW n (divisorOfForm Ω) (QDivisor.toRDivisor D) v b₀ := by
      rw [hvD]; exact hb₀
    have hf := isLogDiscrepancy_forward h p hW hvar hW' hpb hn hn'' hn' (hΩ hn) hq hpull E' hv
      hvφ hb₀'
    obtain ⟨a₁, ha₁, hb₁⟩ := hf
    obtain ⟨a₂, ha₂, hb₂⟩ := hb'
    have hae := MMP.Flips.IsDiscrepancy.eq ha₁ ha₂
    have he0' : (e : ℝ) ≠ 0 := by exact_mod_cast he0.ne'
    have : (e : ℝ) * b = e * b₀ := by linarith
    have hbb : b = b₀ := mul_left_cancel₀ he0' this
    rw [hbb]; exact hb₀'

/-! ### Passing between the variety and its open subset -/

/-- Finiteness of a field extension is transported along a commutative square of field maps
whose vertical maps are `ψ` and a bijection `ψ'`. -/
private theorem moduleFinite_of_square {K K' L L' : Type*} [Field K] [Field K'] [Field L]
    [Field L'] (ν : K →+* K') (φ : L →+* L') (ψ : K →+* L) (ψ' : K' →+* L')
    (hψ' : Function.Bijective ψ') (hsq : ∀ x, φ (ψ x) = ψ' (ν x))
    (h : letI := ν.toAlgebra; Module.Finite K K') : letI := φ.toAlgebra; Module.Finite L L' := by
  letI := ν.toAlgebra
  letI := φ.toAlgebra
  letI : Algebra K L := ψ.toAlgebra
  letI : Algebra K L' := (φ.comp ψ).toAlgebra
  haveI : IsScalarTower K L L' := IsScalarTower.of_algebraMap_eq fun x => rfl
  let e : K' ≃ₗ[K] L' :=
    { (RingEquiv.ofBijective ψ' hψ').toAddEquiv with
      map_smul' := fun r x => by
        change ψ' (ν r * x) = φ (ψ r) * ψ' x
        rw [map_mul, hsq] }
  haveI : Module.Finite K L' := Module.Finite.equiv e
  exact Module.Finite.of_restrictScalars_finite K L L'

/-- A valuation of a field is determined by its comap along a surjective ring map. -/
private theorem valuation_eq_of_comap_eq {K L Γ : Type*} [Field K] [Field L]
    [LinearOrderedCommGroupWithZero Γ] (ψ : K →+* L) (hψ : Function.Surjective ψ)
    {F G : Valuation L Γ} (h : F.comap ψ = G.comap ψ) : F = G := by
  ext y
  obtain ⟨x, rfl⟩ := hψ y
  exact congrArg (fun w : Valuation K Γ => w x) h

/-- The divisorial valuation of a prime divisor `E'` of an open subscheme `V ⊆ Y` is that of its
closure `E` in `Y`, through the identification `k(Y) ≅ k(V)`. -/
private theorem divisorialValuation_primeDivisorMap' {Y V : Scheme.{u}} [IsIntegral Y]
    [IsIntegral V] [IsLocallyNoetherian Y] [IsLocallyNoetherian V] [IsNormal Y] [IsNormal V]
    (j : V ⟶ Y) [IsOpenImmersion j] [IsDominant j] (E' : Mori.PrimeDivisor V) :
    Mori.PrimeDivisor.divisorialValuation (OpenWeilRestriction.primeDivisorMap j E') =
      E'.divisorialValuation.comap (functionFieldMap j) := by
  ext g
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [Valuation.comap_apply, Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ hg,
    Mori.PrimeDivisor.divisorialValuation_eq_exp_neg_ord _ ((map_ne_zero _).2 hg),
    MMP.Positivity.ord_functionFieldMap_of_isIso j E' _
      (OpenWeilRestriction.genericPoint_primeDivisorMap j E').symm]

/-- `E` and `E ∩ f⁻¹(U)` have the same valuation. -/
private theorem valuation_eq_comap' {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] (D : ProperDivisorOver k sX) (U : X.Opens)
    [Nonempty U] [IsDominant U.ι] (hY : IsNormalVariety k ((D.f ∣_ U) ≫ U.ι ≫ sX))
    (hf : IsBirationalMorphism (D.f ∣_ U)) (E' : Mori.PrimeDivisor (D.f ⁻¹ᵁ U).toScheme)
    (hE' : OpenWeilRestriction.primeDivisorMap (D.f ⁻¹ᵁ U).ι E' = D.E) :
    D.valuation =
      (DivisorOver.valuation (⟨_, D.f ∣_ U, hY, hf, E'⟩ : DivisorOver k (U.ι ≫ sX))).comap
        (functionFieldMap U.ι) := by
  have := D.isIntegral
  have := D.isNormal
  have := D.isLocallyNoetherian
  have := D.isDominant
  have := hY.1.toIsIntegral
  have := hY.2
  haveI : LocallyOfFiniteType ((D.f ∣_ U) ≫ U.ι ≫ sX) := hY.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (D.f ⁻¹ᵁ U).toScheme :=
    LocallyOfFiniteType.isLocallyNoetherian ((D.f ∣_ U) ≫ U.ι ≫ sX)
  have : IsDominant (D.f ∣_ U) := hf.isDominant
  haveI : Nonempty (D.f ⁻¹ᵁ U) := ⟨E'.genericPoint⟩
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty (D.f ⁻¹ᵁ U)
  ext g
  change D.E.divisorialValuation (functionFieldMap D.f g) =
    E'.divisorialValuation (functionFieldMap (D.f ∣_ U) (functionFieldMap U.ι g))
  rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
    MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι D.f U),
    ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply, ← hE',
    divisorialValuation_primeDivisorMap']
  rfl

/-- The centre of `w = ord_E` on `Y_e` maps to a centre on `Y₀` of every `v` with
`v ^ e = w|_{k(Y₀)}`: the local ring `𝒪_{Y₀, q(f(η_E))}` is dominated by the valuation ring
of `v`. -/
private theorem exists_dominates_of_pow_eq' {k : Type u} [Field k] {Y₀ Yₑ : Scheme.{u}}
    [IsIntegral Y₀] [IsIntegral Yₑ] (s₀ : Y₀ ⟶ Spec (.of k)) (q : Yₑ ⟶ Y₀) [IsDominant q]
    (D : MMP.Mori.DivisorOver k (q ≫ s₀)) (v : Valuation Y₀.functionField ℤᵐ⁰) (e : ℕ)
    (he : 0 < e) (hv : ∀ g, D.valuation (functionFieldMap q g) = v g ^ e) :
    (∀ a : Y₀.presheaf.stalk ((D.f ≫ q) D.E.genericPoint),
      v (algebraMap _ Y₀.functionField a) ≤ 1) ∧
      ∀ a ∈ IsLocalRing.maximalIdeal (Y₀.presheaf.stalk ((D.f ≫ q) D.E.genericPoint)),
        v (algebraMap _ Y₀.functionField a) < 1 := by
  haveI := D.isIntegral
  haveI := D.isNormal
  haveI := D.isLocallyNoetherian
  haveI := D.isDominant
  have hval : ∀ a : Y₀.presheaf.stalk ((D.f ≫ q) D.E.genericPoint),
      v (algebraMap _ Y₀.functionField a) ^ e = D.E.divisorialValuation
        (algebraMap D.E.localRing D.Y.functionField (((D.f ≫ q).stalkMap _).hom a)) := by
    intro a
    rw [← hv]
    change D.E.divisorialValuation (functionFieldMap D.f (functionFieldMap q _)) = _
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
      MMP.Mori.functionFieldMap_algebraMap_stalk]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · refine le_of_not_gt fun h₁ => (one_lt_pow' h₁ he.ne').not_ge ?_
    rw [hval]
    exact (D.E.divisorialValuation_le_one_iff _).mpr ⟨_, rfl⟩
  · refine lt_of_pow_lt_pow_left' e ?_
    rw [hval, one_pow, D.E.divisorialValuation_algebraMap_lt_one_iff]
    exact (IsLocalRing.mem_maximalIdeal _).mpr fun hu =>
      (IsLocalRing.mem_maximalIdeal _).mp ha (isUnit_of_map_unit _ _ hu)

/-- Transport of a divisor over `X` along an equality of structure morphisms. -/
private def castStructure {k : Type u} [Field k] {X : Scheme.{u}} {s s' : X ⟶ Spec (.of k)}
    (e : s = s') (E : ProperDivisorOver k s) : ProperDivisorOver k s' := e ▸ E

private theorem castStructure_valuation {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {s s' : X ⟶ Spec (.of k)} (e : s = s') (E : ProperDivisorOver k s) :
    (castStructure e E).valuation = E.valuation := by
  subst e; rfl

/-- **Log discrepancies along generically finite crepant pull-backs.** Let `ν : X' ⟶ X` be a
proper, generically finite, surjective morphism of normal varieties over a field of
characteristic zero, `V ⊆ X` open with `V' = ν⁻¹(V)` nonempty, `Ω ≠ 0` a rational top form on
`X`, `D` a `ℚ`-divisor on `V` with `div_V(Ω) + D` `ℚ`-Cartier and `D'` the `ℚ`-divisor on `V'`
with `div_{V'}(ν^*Ω) + D' = ν^*(div_V(Ω) + D)`. For every divisor `(Z', g', E')` over `X'` with
`g'(η_{E'}) ∈ V'` there are a divisor `(Z, g, E)` over `X` with `g(η_E) = ν(g'(η_{E'}))` and
`e ≥ 1` with `ord_{E'}(ν^* g) = ord_E(g)^e` on `k(X)`, such that `b = a_ℓ(ord_E, V, D)` if and
only if `e · b = a_ℓ(ord_{E'}, V', D')`. -/
@[mmp "lem_cbf_generically_finite_log_discrepancy"]
public theorem exists_isLogDiscrepancy_natCast_mul_iff {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] [IsIntegral X']
    [IsLocallyNoetherian X'] [IsNormal X'] (hX : IsNormalVariety k sX) (ν : X' ⟶ X)
    [IsProper ν] [Surjective ν] (hX' : IsNormalVariety k (ν ≫ sX))
    (hν : letI := functionFieldMapAlgebra ν
      Module.Finite X.functionField X'.functionField)
    (V : X.Opens) [Nonempty (ν ⁻¹ᵁ V)] {n : ℕ} (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) :
    haveI : Nonempty V := ⟨⟨_, (Classical.arbitrary (ν ⁻¹ᵁ V)).2⟩⟩
    haveI : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense
      ⟨_, (Classical.arbitrary V).2⟩)
    haveI : IsDominant (ν ⁻¹ᵁ V).ι := Opens.isDominant_ι ((ν ⁻¹ᵁ V).isOpen.dense
      ⟨_, (Classical.arbitrary (ν ⁻¹ᵁ V)).2⟩)
    haveI : IsDominant ((ν ∣_ V) ≫ V.ι) := by rw [morphismRestrict_ι]; infer_instance
    haveI : IsDominant (ν ∣_ V) := IsDominant.of_comp_of_isOpenImmersion (ν ∣_ V) V.ι
    haveI : IsNoetherian X := {}
    haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace ν
    haveI : IsNoetherian X' := {}
    haveI : CompactSpace V :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    haveI : CompactSpace (ν ⁻¹ᵁ V) :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    let ΩV := pullbackRationalPluriForms sX V.ι Ω
    let ΩV' := pullbackRationalPluriForms (V.ι ≫ sX) (ν ∣_ V) ΩV
    ∀ (D : QDivisor V) (D' : QDivisor (ν ⁻¹ᵁ V)),
      (Divisor.toQDivisor (divisorOfForm ΩV) + D).IsQCartier →
      (∃ hB, (Divisor.toQDivisor (divisorOfForm ΩV) + D).IsPullback (ν ∣_ V) hB
        (Divisor.toQDivisor (divisorOfForm ΩV') + D')) →
      ∀ E' : ProperDivisorOver k (ν ≫ sX), E'.f E'.E.genericPoint ∈ ν ⁻¹ᵁ V →
        ∃ (E : ProperDivisorOver k sX) (e : ℕ), 0 < e ∧
          E.f E.E.genericPoint = ν (E'.f E'.E.genericPoint) ∧
          (∀ g : X.functionField, E'.valuation (functionFieldMap ν g) = E.valuation g ^ e) ∧
          ∀ (F : Valuation (V : Scheme.{u}).functionField ℤᵐ⁰)
            (F' : Valuation (ν ⁻¹ᵁ V : Scheme.{u}).functionField ℤᵐ⁰),
            F.comap (functionFieldMap V.ι) = E.valuation →
            F'.comap (functionFieldMap (ν ⁻¹ᵁ V).ι) = E'.valuation →
            ∀ b : ℝ, IsLogDiscrepancy (V.ι ≫ sX) n (divisorOfForm ΩV) (QDivisor.toRDivisor D) F b ↔
              IsLogDiscrepancy ((ν ∣_ V) ≫ V.ι ≫ sX) n (divisorOfForm ΩV')
                (QDivisor.toRDivisor D') F' (e * b) := by
  intro ΩV ΩV' D D' hq hpull E' hE'V
  haveI hNV : Nonempty V := ⟨⟨_, (Classical.arbitrary (ν ⁻¹ᵁ V)).2⟩⟩
  haveI hdV : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense
    ⟨_, (Classical.arbitrary V).2⟩)
  haveI hdV' : IsDominant (ν ⁻¹ᵁ V).ι := Opens.isDominant_ι ((ν ⁻¹ᵁ V).isOpen.dense
    ⟨_, (Classical.arbitrary (ν ⁻¹ᵁ V)).2⟩)
  haveI : IsDominant ((ν ∣_ V) ≫ V.ι) := by rw [morphismRestrict_ι]; infer_instance
  haveI hdφ : IsDominant (ν ∣_ V) := IsDominant.of_comp_of_isOpenImmersion (ν ∣_ V) V.ι
  haveI : IsNoetherian X := {}
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace ν
  haveI : IsNoetherian X' := {}
  haveI : CompactSpace V :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : CompactSpace (ν ⁻¹ᵁ V) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hW : IsNormalVariety k (V.ι ≫ sX) := hX.restrictOpen V
  have hW' : IsNormalVariety k ((ν ∣_ V) ≫ V.ι ≫ sX) := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
    exact hX'.restrictOpen _
  haveI : LocallyOfFiniteType (V.ι ≫ sX) := hW.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType ((ν ∣_ V) ≫ V.ι ≫ sX) := hW'.1.toLocallyOfFiniteType
  haveI : IsProper (ν ∣_ V) := inferInstance
  haveI : Surjective (ν ∣_ V) := inferInstance
  have hsq : ∀ x, functionFieldMap (ν ∣_ V) (functionFieldMap V.ι x) =
      functionFieldMap (ν ⁻¹ᵁ V).ι (functionFieldMap ν x) := fun x => by
    rw [MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply,
      MMP.Positivity.DivisorOver.functionFieldMap_congr (morphismRestrict_ι ν V),
      ← MMP.Positivity.DivisorOver.functionFieldMap_functionFieldMap_apply]
  have hbijV : Function.Bijective (functionFieldMap V.ι) :=
    Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective V
  have hbijV' : Function.Bijective (functionFieldMap (ν ⁻¹ᵁ V).ι) :=
    Helpers_lem_bcv_model_dlt_lc.functionFieldMap_ι_bijective (ν ⁻¹ᵁ V)
  have hfinV : letI := functionFieldMapAlgebra (ν ∣_ V)
      Module.Finite (V : Scheme.{u}).functionField (ν ⁻¹ᵁ V : Scheme.{u}).functionField :=
    moduleFinite_of_square (functionFieldMap ν) (functionFieldMap (ν ∣_ V))
      (functionFieldMap V.ι) (functionFieldMap (ν ⁻¹ᵁ V).ι) hbijV' hsq hν
  have hΩ' : topologicalKrullDim V = n → ΩV ≠ 0 := fun hn => by
    have hd : (letI := functionFieldAlgebra sX
        (Algebra.trdeg k X.functionField).toNat = n) := by
      letI := functionFieldAlgebra sX
      letI := functionFieldAlgebra (V.ι ≫ sX)
      rw [trdeg_functionField_eq_of_bijective sX V.ι hbijV]
      exact toNat_trdeg_functionField_of_topologicalKrullDim_eq hn
    exact Helpers_lem_bcv_model_dlt_lc.pullbackRationalPluriForms_ne_zero V.ι hbijV hd hΩ
  -- the restriction of `E'` to `ν⁻¹(V)`
  have hU : ((E'.center : Set X') ∩ (ν ⁻¹ᵁ V)).Nonempty := by
    refine ⟨E'.f E'.E.genericPoint, ?_, hE'V⟩
    rw [E'.center_eq_toDivisorOver_center, DivisorOver.center_eq_closure_genericPoint]
    exact subset_closure rfl
  obtain ⟨hY, hf, hp, E₀, hE₀⟩ := exists_restrictOpen E' (ν ⁻¹ᵁ V) hU
  let E'V0 : ProperDivisorOver k ((ν ⁻¹ᵁ V).ι ≫ ν ≫ sX) :=
    ⟨⟨_, E'.f ∣_ (ν ⁻¹ᵁ V), hY, hf, E₀⟩, hp⟩
  have heq1 : (ν ⁻¹ᵁ V).ι ≫ ν ≫ sX = (ν ∣_ V) ≫ V.ι ≫ sX := by
    rw [← Category.assoc, ← morphismRestrict_ι, Category.assoc]
  let E'V := castStructure heq1 E'V0
  have hE'Vval : E'V.valuation.comap (functionFieldMap (ν ⁻¹ᵁ V).ι) = E'.valuation := by
    rw [castStructure_valuation]
    exact (valuation_eq_comap' E' (ν ⁻¹ᵁ V) hY hf E₀ hE₀).symm
  obtain ⟨v, e, he0, hv, hvφ, hiff⟩ :=
    core_comparison (ν ∣_ V) hW hW' hfinV hΩ' hq hpull E'V
  obtain ⟨Dv, hDv, hvD⟩ := id hv
  have hvX : ∀ g : X.functionField,
      E'.valuation (functionFieldMap ν g) = (v.comap (functionFieldMap V.ι)) g ^ e := by
    intro g
    rw [← hE'Vval]
    change E'V.valuation (functionFieldMap (ν ⁻¹ᵁ V).ι (functionFieldMap ν g)) =
      v (functionFieldMap V.ι g) ^ e
    rw [← hsq g]
    exact hvφ _
  set x : X := ν (E'.f E'.E.genericPoint) with hx
  have hdom : (∀ a : X.presheaf.stalk x,
      (v.comap (functionFieldMap V.ι)) (algebraMap _ X.functionField a) ≤ 1) ∧
      ∀ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x),
        (v.comap (functionFieldMap V.ι)) (algebraMap _ X.functionField a) < 1 :=
    exists_dominates_of_pow_eq' sX ν E'.toDivisorOver (v.comap (functionFieldMap V.ι)) e he0 hvX
  haveI := Dv.isIntegral
  haveI := Dv.isDominant
  haveI := Dv.isNormal
  haveI := Dv.isLocallyNoetherian
  have hbijDv := Dv.isBirationalMorphism.functionFieldMap_bijective
  letI := functionFieldAlgebra sX
  letI := functionFieldAlgebra (V.ι ≫ sX)
  letI := functionFieldAlgebra (Dv.f ≫ V.ι ≫ sX)
  let ι : X.functionField ≃ₐ[k] Dv.Y.functionField :=
    (functionFieldAlgEquiv sX V.ι hbijV).trans (functionFieldAlgEquiv (V.ι ≫ sX) Dv.f hbijDv)
  have hιu : ∀ z : X.functionField,
      Dv.E.divisorialValuation (ι z) = (v.comap (functionFieldMap V.ι)) z := fun z => by
    rw [hvD]; rfl
  obtain ⟨E, hEval, hEf⟩ := exists_valuation_eq_comap (sX := sX) (sY := Dv.f ≫ V.ι ≫ sX) hX.1
    Dv.isNormalVariety Dv.E x ι (fun a => by rw [hιu]; exact hdom.1 a)
    (fun a ha => by rw [hιu]; exact hdom.2 a ha)
  have hEval' : E.valuation = v.comap (functionFieldMap V.ι) := by
    rw [hEval]; ext z; exact hιu z
  refine ⟨E, e, he0, hEf, ?_, ?_⟩
  · intro g; rw [hEval']; exact hvX g
  · intro F F' hF hF' b
    have hFv : F = v := valuation_eq_of_comap_eq _ hbijV.2 (hF.trans hEval')
    have hF'v : F' = E'V.valuation :=
      valuation_eq_of_comap_eq _ hbijV'.2 (hF'.trans hE'Vval.symm)
    rw [hFv, hF'v]
    exact hiff b

end MMP.Flips.ProperDivisorOver
