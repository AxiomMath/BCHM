module

public import Mathlib
public import MMP.AlgebraicGeometry.MMP.Models
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.LogResolution.ReducedUnion
public import MMP.AlgebraicGeometry.Singularities.Snc.LocalEquations

/-!
# Snc divisors, log resolutions and divisors of regular homomorphisms

The library carries two conventions for simple normal crossing divisors and log resolutions: the
one of Kollár–Mori (`MMP.Mori.DivisorWithCoeffs.IsSNC`, `MMP.Mori.IsLogResolution`, for Weil
`ℝ`-divisors) and the one of Lazarsfeld (`MMP.Intersection.IsSNCDivisor`,
`MMP.Intersection.IsLogResolution`, for `ℝ`-Cartier divisors). This file compares them.

A reduced effective divisor whose components are among those of a Kollár–Mori snc divisor is
snc in Lazarsfeld's sense: at a point, the local equations of the components through it are
distinct members of a regular system of parameters, so their product generates the ideal of the
reduced divisor. Consequently a projective Kollár–Mori log resolution of `D` is a log resolution
in Lazarsfeld's sense of every `ℝ`-Cartier divisor whose Weil divisor is supported in `Supp D`:
the exceptional prime divisors and the components of the pull-back all lie in
`Ex(μ) ∪ μ⁻¹(Supp D)`, which is the support of an snc divisor.

Finally, a regular homomorphism `φ : L ⟶ M` of invertible modules has a divisor `div(φ)`: the
functions representing `φ` in local trivializations differ by units on overlaps, so they are local
equations of one Cartier divisor.

## Main results

* `MMP.Mori.DivisorWithCoeffs.IsSNC.isSNCDivisor_of_support_subset`: a reduced effective divisor
  with components among those of a Kollár–Mori snc divisor is snc in Lazarsfeld's sense.
* `MMP.Intersection.exceptionalLocus_subset_exceptionalSet`: the exceptional locus of a morphism
  lies in its exceptional set.
* `MMP.Mori.IsLogResolution.isLogResolution_of_supp_le`: a projective Kollár–Mori log resolution
  of `D` is a log resolution of every `ℝ`-Cartier divisor with Weil divisor supported in `Supp D`.
* `MMP.Intersection.IsRegularHom.exists_isDivisorOfHom`: a regular homomorphism of invertible
  modules on a locally Noetherian scheme has a divisor.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace MMP.Mori MMP.Intersection

/-- A reduced effective divisor whose components are among those of a divisor which is snc in the
sense of `MMP.Mori.DivisorWithCoeffs.IsSNC` is an snc divisor in the sense of
`MMP.Intersection.IsSNCDivisor`. -/
theorem MMP.Mori.DivisorWithCoeffs.IsSNC.isSNCDivisor_of_support_subset {R : Type*} [Zero R]
    {X Y : Scheme.{u}} {f : X ⟶ Y} [IsLocallyNoetherian X] {D : DivisorWithCoeffs R X}
    {D' : Divisor X} (hD : D.IsSNC f) (hD' : IsReducedEffective D') (h : D'.support ⊆ D.support) :
    IsSNCDivisor f D' := by
  classical
  refine ⟨hD', fun E hE => hD.1 E (h hE), fun x _ => ?_⟩
  obtain ⟨n, w, σ, hw, hσ, hloc⟩ := hD.2 x
  have := isRegularLocalRing_of_isRegularSystemOfParameters hw
  have := IsRegularLocalRing.isDomain (X.presheaf.stalk x)
  set T := D'.support.filter fun E => x ∈ E.support with hT
  have hTD : ∀ E ∈ T, E ∈ D.support ∧ x ∈ E.support := fun E hE =>
    ⟨h (Finset.mem_filter.mp hE).1, (Finset.mem_filter.mp hE).2⟩
  let σ' : T → Fin n := fun E => σ ⟨E.1, hTD E.1 E.2⟩
  have hσ' : Function.Injective σ' := fun E E' hEE' => by
    have h' := congrArg Subtype.val (hσ hEE')
    exact Subtype.ext h'
  let g : Fin T.card → Fin n := σ' ∘ T.equivFin.symm
  have hg : Function.Injective g := hσ'.comp T.equivFin.symm.injective
  have hk : T.card ≤ n := by simpa using Fintype.card_le_of_injective g hg
  let e : {j : Fin n // j ∈ Set.range (Fin.castLE hk)} ≃ {j : Fin n // j ∈ Set.range g} :=
    (Equiv.ofInjective _ (Fin.castLE_injective hk)).symm.trans (Equiv.ofInjective g hg)
  let π : Equiv.Perm (Fin n) := e.extendSubtype
  have hπ : ∀ i, π (Fin.castLE hk i) = g i := fun i => by
    rw [Equiv.extendSubtype_apply_of_mem e _ ⟨i, rfl⟩]
    simp [e]
  refine ⟨n, w ∘ π, T.card, hk, ⟨?_, hw.2⟩, ?_⟩
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
    exact hw.1
  · rw [stalk_suppIdeal, ← hT]
    let p : PrimeDivisor X → X.presheaf.stalk x := fun E =>
      if hE : E ∈ T then w (σ' ⟨E, hE⟩) else 1
    have hpT : ∀ E (hE : E ∈ T), p E = w (σ' ⟨E, hE⟩) := fun E hE => by simp [p, hE]
    have hspan : ∀ E ∈ T, IdealSheafData.stalk E.idealSheaf x = Ideal.span {p E} :=
      fun E hE => hpT E hE ▸ hloc ⟨E, hTD E hE⟩
    rw [Finset.inf_congr rfl hspan, finsetInf_span_singleton_eq_span_prod]
    · refine congrArg (fun r => Ideal.span {r}) ?_
      rw [← Finset.prod_coe_sort T]
      refine (Fintype.prod_equiv T.equivFin.symm (fun i => (w ∘ π) (Fin.castLE hk i))
        (fun E : T => p E) fun i => ?_).symm
      rw [Function.comp_apply, hπ i, hpT _ (T.equivFin.symm i).2]
      rfl
    · intro E hE
      rw [hpT E hE]
      exact prime_of_isRegularSystemOfParameters hw _
    · intro E hE E' hE' hass
      refine eq_of_stalk_idealSheaf_eq (hTD E hE).2 (hTD E' hE').2 ?_
      rw [hspan E hE, hspan E' hE']
      exact Ideal.span_singleton_eq_span_singleton.mpr hass

/-- The exceptional locus of a morphism lies in its exceptional set. -/
theorem MMP.Intersection.exceptionalLocus_subset_exceptionalSet {X Y : Scheme.{u}} (f : X ⟶ Y) :
    exceptionalLocus f ⊆ (exceptionalSet f : Set X) := by
  intro x hx
  by_contra h
  have hU : x ∈ f ⁻¹ᵁ biregularLocus f := by simpa [exceptionalSet] using h
  have : IsIso (f ∣_ biregularLocus f) := isBiregular_biregularLocus f
  refine mem_exceptionalLocus_iff.mp hx _ hU ?_
  rw [← morphismRestrict_ι]
  infer_instance

/-- A projective Kollár–Mori log resolution `μ` of an `ℝ`-divisor `Dr` is a log resolution, in
the sense of `MMP.Intersection.IsLogResolution`, of every `ℝ`-Cartier divisor `D'` whose Weil
divisor has support in that of `Dr`: the reduced exceptional divisor and the components of the
pull-back `F` of `D'` lie in `Ex(μ) ∪ μ⁻¹(Supp Dr)`, the support of an snc divisor. -/
theorem MMP.Mori.IsLogResolution.isLogResolution_of_supp_le {k : Type u} [Field k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    {μ : Y ⟶ X} {Dr : RDivisor X} (hlog : MMP.Mori.IsLogResolution sX Dr μ)
    (hproj : IsProjectiveMorphism μ) (hv : IsVariety k (μ ≫ sX)) {D' : RCartierDivisor X}
    {w : RDivisor X} (hw : IsWeilRDivisorOf D' w) (hwD : w.supp ≤ Dr.supp) {F : RDivisor Y}
    (hF : IsWeilPullback μ D' F) : MMP.Intersection.IsLogResolution sX D' μ := by
  classical
  have hS := hlog.isSNCSubset
  generalize hSdef : (exceptionalSet μ ⊔ Dr.supp.preimage μ.continuous) = S at hS
  have hmem : ∀ x : Y, x ∈ (exceptionalSet μ : Set Y) ∨ μ x ∈ Dr.supp → x ∈ (S : Set Y) :=
    fun x hx => hSdef ▸ hx
  obtain ⟨s, hs, hsnc⟩ : ∃ s : Finset (PrimeDivisor Y),
      (⋃ E ∈ s, E.support) = (S : Set Y) ∧
        (∑ E ∈ s, Finsupp.single E (1 : ℤ) : Divisor Y).IsSNC (μ ≫ sX) := by
    rcases hS with h0 | h
    · refine ⟨∅, by simp [h0], ?_⟩
      haveI : Smooth (μ ≫ sX) := (isSmoothScheme_iff _).mp hlog.isSmoothScheme
      simpa using DivisorWithCoeffs.isSNC_zero (R := ℤ) (μ ≫ sX)
    · exact h
  have hPP : ∀ {Z : Scheme.{u}} (P : PrimeDivisor Z), P.genericPoint ∈ P.support := fun P => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl
  have hkey : ∀ P : PrimeDivisor Y, P.genericPoint ∈ (S : Set Y) → P ∈ s := by
    intro P hP
    rw [← hs] at hP
    obtain ⟨E, hE, hPE⟩ := Set.mem_iUnion₂.mp hP
    rwa [primeDivisor_eq_of_genericPoint_mem_support hPE] at hE
  have hex : ∀ P : PrimeDivisor Y, P.support ⊆ exceptionalLocus μ → P ∈ s :=
    fun P hP => hkey P (hmem _ (Or.inl (exceptionalLocus_subset_exceptionalSet μ (hP (hPP P)))))
  set Es : Finset (PrimeDivisor Y) := s.filter fun P => P.support ⊆ exceptionalLocus μ
  set Eμ : Divisor Y := reducedDivisorOf Es with hEμ
  have hE : IsExceptionalDivisorSum μ Eμ := by
    intro P
    rw [hEμ, coeff_reducedDivisorOf]
    by_cases hP : P.support ⊆ exceptionalLocus μ
    · rw [if_pos (show P ∈ Es from Finset.mem_filter.mpr ⟨hex P hP, hP⟩), if_pos hP]
    · rw [if_neg (show P ∉ Es from fun h => hP (Finset.mem_filter.mp h).2), if_neg hP]
  refine ⟨hproj, hlog.isBirationalMorphism, hv, hlog.isSmoothScheme, F, Eμ, hF, hE, ?_⟩
  refine hsnc.isSNCDivisor_of_support_subset (isReducedEffective_reducedDivisorOf _) ?_
  rw [show (∑ E ∈ s, Finsupp.single E (1 : ℤ) : Divisor Y).support = s from
    support_reducedDivisorOf s, reducedUnion, support_reducedDivisorOf]
  intro P hP
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finsupp.mem_support_iff] at hP
  obtain ⟨j, hj⟩ := hP
  fin_cases j
  · by_cases hPE : P.support ⊆ exceptionalLocus μ
    · exact hex P hPE
    · obtain ⟨Q, hQ, _⟩ := exists_primeDivisor_genericPoint_eq_of_not_subset hPE
      have hFj := hF.coeff_eq_of_genericPoint_eq hw hQ
      refine hkey P (hmem _ (Or.inr ?_))
      rw [← hQ]
      exact hwD (DivisorWithCoeffs.mem_supp_iff.mpr ⟨Q, hFj ▸ hj, hPP Q⟩)
  · change (Divisor.toRDivisor Eμ).coeff P ≠ 0 at hj
    rw [Divisor.coeff_toRDivisor] at hj
    by_contra hPs
    apply hj
    have : Eμ.coeff P = 0 := by
      rw [hEμ, coeff_reducedDivisorOf, if_neg (fun h => hPs (Finset.mem_filter.mp h).1)]
    exact_mod_cast this

namespace MMP.Intersection

variable {X : Scheme.{u}} {L M : X.Modules}

/-- Two trivializations of `L` and `M` near `p` represent a homomorphism `φ : L ⟶ M` by
functions whose germs at `p` differ by a unit of `𝒪_{X,p}`. -/
private theorem exists_germ_eq_germ_mul_unit (φ : L ⟶ M) {U U' : X.Opens} {e : Γ(L, U)}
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

/-- A homomorphism `φ` of invertible modules is represented near every point by a function, in
trivializations of its source and target. -/
private theorem exists_isTrivializingGenerator_app_eq_smul
    [Stacks.Ample.IsInvertibleModule X L]
    [Stacks.Ample.IsInvertibleModule X M] (φ : L ⟶ M) (x : X) :
    ∃ (U : X.Opens) (e : Γ(L, U)) (e' : Γ(M, U)) (r : Γ(X, U)), x ∈ U ∧
      IsTrivializingGenerator L U e ∧ IsTrivializingGenerator M U e' ∧ φ.app U e = r • e' := by
  obtain ⟨U₁, -, e₁, hx₁, he₁⟩ := exists_isTrivializingGenerator L (V := ⊤) (x := x) trivial
  obtain ⟨U, hU, e', hx, he'⟩ := exists_isTrivializingGenerator M hx₁
  obtain ⟨r, hr⟩ := he'.bijective.2 (φ.app U (L.presheaf.map (homOfLE hU).op e₁))
  exact ⟨U, _, e', r, hx, he₁.res hU, he', hr.symm⟩

/-- A regular homomorphism `φ : L ⟶ M` of invertible modules on a locally Noetherian scheme has
a divisor `div(φ)`: the functions representing `φ` in local trivializations differ by units on
overlaps, so they are the local equations of one Cartier divisor. -/
theorem IsRegularHom.exists_isDivisorOfHom [IsLocallyNoetherian X]
    [Stacks.Ample.IsInvertibleModule X L] [Stacks.Ample.IsInvertibleModule X M] {φ : L ⟶ M}
    (hφ : IsRegularHom φ) : ∃ D : X.CartierDivisor, IsDivisorOfHom φ D := by
  have hunit : ∀ (U : X.Opens) (e : Γ(L, U)) (e' : Γ(M, U)), IsTrivializingGenerator L U e →
      IsTrivializingGenerator M U e' → ∀ r : Γ(X, U), φ.app U e = r • e' →
        IsUnit (toTotalQuotient U r) := fun U e e' he he' r hr =>
    isUnit_toTotalQuotientSheaf_app X.sheaf U r (hφ U e e' he he' r hr)
  choose U e e' r hx he he' hr using exists_isTrivializingGenerator_app_eq_smul φ
  have hu := fun x => hunit (U x) (e x) (e' x) (he x) (he' x) (r x) (hr x)
  obtain ⟨D, hD⟩ := exists_isLocalEquationOn_of_germ_eq_mul U
    (eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩)
    (fun x => (hu x).unit) (fun i j p hi hj => by
      obtain ⟨w, hw⟩ :=
        exists_germ_eq_germ_mul_unit φ (he i) (he' i) (he j) (he' j) (hr i) (hr j) hi hj
      exact ⟨w, by simp only [IsUnit.unit_spec, germ_toTotalQuotient, hw, map_mul]⟩)
  refine ⟨D, hφ, fun x => ⟨U x, hx x, r x, hu x, hD x⟩, fun V f f' hf hf' s hs => ?_⟩
  refine ⟨hunit V f f' hf hf' s hs, isLocalEquationOn_of_forall_isLocalEquationAt fun p hp => ?_⟩
  obtain ⟨w, hw⟩ := exists_germ_eq_germ_mul_unit φ (he p) (he' p) hf hf' (hr p) hs (hx p) hp
  have := (show IsLocalEquationAt D p _ from ⟨U p, hx p, (hu p).unit, hD p, rfl⟩).mul_units w
  simpa only [IsUnit.unit_spec, germ_toTotalQuotient, hw, map_mul] using this

end MMP.Intersection
