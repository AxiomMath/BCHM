module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection
public import MMP.AlgebraicGeometry.Singularities.SncStrata.ZeroPlaceExtraction
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.Singularities.MultiplicityLinearForm
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation

/-!
# Shifting a klt-trivial fibration by a pull-back

Let `f : (X, B) → Y` be a klt-trivial fibration with data `(r, φ, D)` and `N` a `ℚ`-Cartier
`ℚ`-divisor on `Y`. Then `f : (X, B + f^*N) → Y` is a klt-trivial fibration with data
`(r, φ, D + N)`: the defining relation `K_X + B + (1/r) div(φ) = f^*D` becomes
`K_X + B + f^*N + (1/r) div(φ) = f^*(D + N)`, and for a divisor `E` over `X` dominating `Y` the
generic point of `E` maps to the generic point of `Y`, which is not in `Supp N`, so
`a(E, X, B + f^*N) = a(E, X, B)`. The conditions of `Flips.IsKltTrivialFibration` on divisors over
`X` dominating `Y` involve only the discrepancies `a(E, X, B)`, so they are unchanged.

## Main results

* `Flips.IsKltTrivialFibration.add_pullback`: `f : (X, B + f^*N) → Y` with data `(r, φ, D + N)`
  is a klt-trivial fibration.

## Implementation notes

The pull-back `f^*N` is a `ℚ`-divisor `N'` on `X` with `Mori.QDivisor.IsPullback`, which is
stated under the condition that `f` maps no generic point of a component of `X` into `Supp N`; that
condition is taken as a hypothesis (for dominant `f` it always holds).

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

section Aux

variable {V W : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
  [IsLocallyNoetherian W] [IsNormal W]

omit [IsLocallyNoetherian V] [IsNormal V] [IsLocallyNoetherian W] [IsNormal W] in
/-- A dominant morphism of integral schemes maps the generic point of the source outside the
support of every `ℚ`-divisor. -/
private theorem map_componentGenericPoint_notMem_qSupp (g : V ⟶ W) [IsDominant g]
    (D : QDivisor W) (C : irreducibleComponents V) : g (componentGenericPoint V C) ∉ D.supp := by
  intro hmem
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  have hZ : (C.1 : Set V) = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using C.2
  have hgen : IsGenericPoint (componentGenericPoint V C) Set.univ := by
    have := isGenericPoint_componentGenericPoint V C
    rwa [hZ] at this
  have hfgen : closure {g (componentGenericPoint V C)} = Set.univ := by
    have := (hgen.image g.continuous).def
    rwa [Set.image_univ, g.denseRange.closure_range] at this
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have hall : ∀ y : W, y ≤ E.genericPoint := fun y => by
    refine specializes_iff_mem_closure.mpr ?_
    have hcl : closure {g (componentGenericPoint V C)} ⊆ closure {E.genericPoint} :=
      closure_minimal (Set.singleton_subset_iff.mpr hE) isClosed_closure
    refine hcl ?_
    rw [hfgen]
    trivial
  have hmax : IsMax E.genericPoint := fun y _ => hall y
  have h0 := Order.coheight_eq_zero.mpr hmax
  rw [E.coheight_genericPoint] at h0
  exact one_ne_zero h0

/-- `B'` is the pull-back of `B` as soon as one positive multiple `N B` is a Cartier divisor whose
pull-back is `N B'`. -/
private theorem qPullback_of_exists [CompactSpace V] {g : V ⟶ W} [IsDominant g] {B : QDivisor W}
    (hB : ∀ C : irreducibleComponents V, g (componentGenericPoint V C) ∉ B.supp)
    {B' : QDivisor V} {N : ℕ} (hN : 0 < N) {E : Divisor W}
    (hE : Divisor.toQDivisor E = (N : ℤ) • B) (hEc : E.IsCartier) {E' : Divisor V}
    (hE' : Divisor.toQDivisor E' = (N : ℤ) • B')
    (hp : E.IsPullback g (map_componentGenericPoint_notMem_supp_of_isDominant g E) E') :
    B.IsPullback g hB B' := by
  intro m hm D hD hDc
  have key : (N : ℤ) • D = (m : ℤ) • E := Divisor.toQDivisor_injective (by
    rw [map_zsmul, map_zsmul, hD, hE, smul_smul, smul_smul, mul_comm])
  have hDB := map_componentGenericPoint_notMem_supp_of_isDominant g D
  have hD' := Divisor.isPullback_pullback hDc hDB
  refine ⟨D.pullback hDc hDB, ?_, hD'⟩
  have h1 := hD'.zsmul hDc (N : ℤ) (map_componentGenericPoint_notMem_supp_of_isDominant g _)
  have h2 := (hp.zsmul hEc (m : ℤ) (map_componentGenericPoint_notMem_supp_of_isDominant g _)).of_eq
    key.symm (hB₂ := map_componentGenericPoint_notMem_supp_of_isDominant g _)
  have h3 : (N : ℤ) • D.pullback hDc hDB = (m : ℤ) • E' := h1.eq (hDc.zsmul _) h2
  have h4 := congrArg Divisor.toQDivisor h3
  rw [map_zsmul, map_zsmul, hE', smul_smul, mul_comm, ← smul_smul] at h4
  exact smul_right_injective _ (by exact_mod_cast hN.ne') h4

omit [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] in
/-- The sum of two `ℚ`-Cartier `ℚ`-divisors is `ℚ`-Cartier. -/
private theorem isQCartier_add' {A T : QDivisor W} (hA : A.IsQCartier) (hT : T.IsQCartier) :
    (A + T).IsQCartier := by
  obtain ⟨NA, hNA, DA, hDA, hDAc⟩ := hA.exists_pos
  obtain ⟨NT, hNT, DT, hDT, hDTc⟩ := hT.exists_pos
  refine QDivisor.isQCartier_iff_exists_pos.mpr ⟨NA * NT, by positivity,
    ((NT : ℤ) • DA + (NA : ℤ) • DT), ?_, (hDAc.zsmul _).add (hDTc.zsmul _)⟩
  rw [map_add, map_zsmul, map_zsmul, hDA, hDT]
  ext P
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul,
    zsmul_eq_mul]
  push_cast
  ring

/-- **Additivity of the pull-back** of `ℚ`-Cartier `ℚ`-divisors. -/
private theorem qPullback_add [CompactSpace V] {g : V ⟶ W} [IsDominant g] {A T : QDivisor W}
    (hA : A.IsQCartier) (hT : T.IsQCartier)
    {hAB : ∀ C : irreducibleComponents V, g (componentGenericPoint V C) ∉ A.supp}
    {hTB : ∀ C : irreducibleComponents V, g (componentGenericPoint V C) ∉ T.supp}
    {A' T' : QDivisor V} (h₁ : A.IsPullback g hAB A') (h₂ : T.IsPullback g hTB T')
    (hB : ∀ C : irreducibleComponents V, g (componentGenericPoint V C) ∉ (A + T).supp) :
    (A + T).IsPullback g hB (A' + T') := by
  obtain ⟨NA, hNA, DA, hDA, hDAc⟩ := hA.exists_pos
  obtain ⟨NT, hNT, DT, hDT, hDTc⟩ := hT.exists_pos
  obtain ⟨DA', hDA', hpA⟩ := h₁ NA hNA DA hDA hDAc
  obtain ⟨DT', hDT', hpT⟩ := h₂ NT hNT DT hDT hDTc
  have hcomb : ∀ (U : Scheme.{u}) [IsLocallyNoetherian U] [IsNormal U] (A₀ T₀ : QDivisor U)
      (DA₀ DT₀ : Divisor U), Divisor.toQDivisor DA₀ = (NA : ℤ) • A₀ →
      Divisor.toQDivisor DT₀ = (NT : ℤ) • T₀ →
      Divisor.toQDivisor (((NT : ℤ)) • DA₀ + ((NA : ℤ)) • DT₀) =
        ((NA * NT : ℕ) : ℤ) • (A₀ + T₀) := by
    intro U _ _ A₀ T₀ DA₀ DT₀ h1 h2
    rw [map_add, map_zsmul, map_zsmul, h1, h2]
    ext P
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul,
      zsmul_eq_mul]
    push_cast
    ring
  refine qPullback_of_exists hB (by positivity : 0 < NA * NT)
    (hcomb W A T DA DT hDA hDT) ((hDAc.zsmul _).add (hDTc.zsmul _))
    (hcomb V A' T' DA' DT' hDA' hDT') ?_
  exact Divisor.IsPullback.add (hDAc.zsmul _) (hDTc.zsmul _) _
    (hpA.zsmul hDAc _ (map_componentGenericPoint_notMem_supp_of_isDominant g _))
    (hpT.zsmul hDTc _ (map_componentGenericPoint_notMem_supp_of_isDominant g _))

end Aux

section Disc

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
  {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} [IsDominant f]

/-- The support of the pull-back `f^*N` does not contain a point mapping to the generic point
of `Y`. -/
private theorem notMem_supp_pullback {N : QDivisor Y} (hNq : N.IsQCartier)
    (hN : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ N.supp)
    {N' : QDivisor X} (hN' : N.IsPullback f hN N') {x : X} (hx : f x = genericPoint Y) :
    x ∉ N'.supp := by
  intro hmem
  obtain ⟨Γ, hΓ, hxΓ⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  have h1 : f Γ.genericPoint ∈ (N.supp : Set Y) := by
    by_contra hc
    exact hΓ (QDivisor.IsPullback.coeff_eq_zero_of_notMem hNq hN' Γ hc)
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hxΓ
  have h2 : f Γ.genericPoint ⤳ f x := (specializes_iff_mem_closure.mpr hxΓ).map f.continuous
  have h3 : f x ∈ (N.supp : Set Y) := h2.mem_closed N.supp.isClosed h1
  rw [hx] at h3
  have h4 : ∀ y, y ∈ (N.supp : Set Y) := fun y =>
    ((genericPoint_spec Y).specializes trivial : genericPoint Y ⤳ y).mem_closed
      N.supp.isClosed h3
  exact hN (pointComponent x) (h4 _)

/-- The multiplicity of `c • f^*N` along a divisor over `X` dominating `Y` is `0`. -/
private theorem exists_isMultiplicityAlong_pullback_zero {N : QDivisor Y} (hNq : N.IsQCartier)
    (hN : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ N.supp)
    {N' : QDivisor X} (hN' : N.IsPullback f hN N') (hX : IsNormalVariety k sX)
    {E : ProperDivisorOver k sX} (hE : f (E.f E.E.genericPoint) = genericPoint Y)
    {F : Valuation X.functionField ℤᵐ⁰} (hF : HasNonemptyCenter k sX F) (hEF : E.valuation = F)
    (c : ℝ) {G : RDivisor X} (hG : G = c • QDivisor.toRDivisor N') :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X), IsMultiplicityAlong sX G r L F E 0 := by
  obtain ⟨m, hm, M, hM, hMc⟩ := (hN'.isQCartier hNq).exists_pos
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hGeq : G = ∑ _ : Fin 1, (c / m) • Divisor.toRDivisor M := by
    rw [hG, Fin.sum_univ_one]
    ext P
    have h1 := congrArg (fun A => DivisorWithCoeffs.coeff A P) hM
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul] at h1
    have h2 : ((M.coeff P : ℤ) : ℝ) = (m : ℝ) * (N'.coeff P : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h1
      simpa using this
    simp only [DivisorWithCoeffs.coeff_smul, QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor,
      smul_eq_mul, h2]
    field_simp
  obtain ⟨μ, hμ⟩ :=
    MMP.Flips.exists_isMultiplicityAlong_of_eq_sum (fun _ => hMc) hGeq hX hF hEF
  have hx : E.f E.E.genericPoint ∉ (G.supp : Set X) := by
    intro hmem
    obtain ⟨Γ, hΓ, hxΓ⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    refine notMem_supp_pullback hNq hN hN' hE (DivisorWithCoeffs.mem_supp_iff.mpr ⟨Γ, ?_, hxΓ⟩)
    intro h0
    apply hΓ
    rw [hG]
    simp [h0]
  have h0 := hμ.eq_zero_of_notMem_supp hx
  subst h0
  exact ⟨1, _, _, hμ⟩

/-- Discrepancies are unchanged along a divisor dominating `Y` when `f^*N` is added to the
boundary. -/
private theorem isDiscrepancy_add_pullback_iff {N : QDivisor Y} (hNq : N.IsQCartier)
    (hN : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ N.supp)
    {N' : QDivisor X} (hN' : N.IsPullback f hN N') (hX : IsNormalVariety k sX) {n : ℕ}
    {K : Divisor X} {B : QDivisor X} {E : ProperDivisorOver k sX}
    (hE : f (E.f E.E.genericPoint) = genericPoint Y) {a : ℝ} :
    IsDiscrepancy sX n K (QDivisor.toRDivisor (B + N')) E.valuation a ↔
      IsDiscrepancy sX n K (QDivisor.toRDivisor B) E.valuation a := by
  have key : ∀ {D D' : RDivisor X} (c : ℝ), D' - D = c • QDivisor.toRDivisor N' →
      IsDiscrepancy sX n K D E.valuation a → IsDiscrepancy sX n K D' E.valuation a :=
    fun {D D'} c hc h => by
      obtain ⟨m, r, L, hμ⟩ := exists_isMultiplicityAlong_pullback_zero hNq hN hN' hX hE h.2.2.1
        rfl c hc
      simpa using IsDiscrepancy.sub_of_isMultiplicityAlong h hμ
  constructor
  · exact key (-1) (by rw [map_add]; module)
  · exact key 1 (by rw [map_add]; module)

end Disc

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- If `f : (X, B) → Y` is a klt-trivial fibration with data `(r, φ, D)` and `N` is a `ℚ`-Cartier
`ℚ`-divisor on `Y` with pull-back `N' = f^*N`, then `f : (X, B + N') → Y` is a klt-trivial
fibration with data `(r, φ, D + N)`. -/
@[mmp "lem_cbf_klt_trivial_shift"]
public theorem IsKltTrivialFibration.add_pullback {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] {f : X ⟶ Y} [IsDominant f] {n : ℕ}
    {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {r : ℕ} {φ : (RationalFunctions X)ˣ}
    {D : QDivisor Y} (h : IsKltTrivialFibration sX sY f n Ω B r φ D) {N : QDivisor Y}
    (hNq : N.IsQCartier)
    (hN : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉ N.supp) {N' : QDivisor X} (hN' : N.IsPullback f hN N') :
    IsKltTrivialFibration sX sY f n Ω (B + N') r φ (D + N) := by
  obtain ⟨hC, hXv, hYv, hΩ, hK, hKB, hr, hDq, ⟨hD, hDp⟩, h1, h2⟩ := h
  have hN'q := hN'.isQCartier hNq
  refine ⟨hC, hXv, hYv, hΩ, hK, ?_, hr, isQCartier_add' hDq hNq, ?_, ?_, ?_⟩
  · have e : Divisor.toQDivisor (divisorOfForm Ω) + (B + N') =
        (Divisor.toQDivisor (divisorOfForm Ω) + B) + N' := by abel
    rw [e]
    exact isQCartier_add' hKB hN'q
  · refine ⟨fun Z => map_componentGenericPoint_notMem_qSupp f _ Z, ?_⟩
    have e : Divisor.toQDivisor (divisorOfForm Ω) + (B + N') +
        (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor φ) =
        (Divisor.toQDivisor (divisorOfForm Ω) + B +
          (r : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor φ)) + N' := by abel
    rw [e]
    exact qPullback_add hDq hNq hDp hN' _
  · intro E hE a ha
    exact h1 E hE a ((isDiscrepancy_add_pullback_iff hNq hN hN' hXv hE).mp ha)
  · have hset : {c : X.functionField | ∀ E : ProperDivisorOver k sX,
        f (E.f E.E.genericPoint) = genericPoint Y → ∀ a : ℝ,
          IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor (B + N')) E.valuation a →
            E.valuation c ≤ WithZero.exp ⌈a⌉} =
        {c : X.functionField | ∀ E : ProperDivisorOver k sX,
        f (E.f E.E.genericPoint) = genericPoint Y → ∀ a : ℝ,
          IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) E.valuation a →
            E.valuation c ≤ WithZero.exp ⌈a⌉} := by
      ext c
      simp only [Set.mem_setOf_eq]
      exact forall_congr' fun E => forall_congr' fun hE => forall_congr' fun a =>
        imp_congr_left (isDiscrepancy_add_pullback_iff hNq hN hN' hXv hE)
    rw [hset]
    exact h2

end MMP.Flips
