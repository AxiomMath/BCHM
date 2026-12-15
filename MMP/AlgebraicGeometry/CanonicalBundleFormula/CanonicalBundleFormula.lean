module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.HorizontalSections
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.SectionRing
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriModel
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.VerticalMinimum
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialShift
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriModelExists
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriSectionRing
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriVerticalEnlargement
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriDiscriminant
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.FujinoMoriLogDiscrepancy
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts

/-!
# The canonical bundle formula

Let `f : X ⟶ Y` be a contraction of normal projective varieties over a field `k` of characteristic
zero, `K_X = div_X(Ω)` for a nonzero rational top form `Ω`, `Δ` a `ℚ`-divisor with `(X, Δ)` klt,
and `b ≥ 1` an integer with `bΔ` integral, such that the horizontal sections `V(f, b(K_X + Δ))` are
non-zero and `V(f, ib(K_X + Δ))` has dimension at most one over `k(Y)` for every `i ≥ 1`. Then
there are

* a smooth projective variety `C'` with a projective birational morphism `σ : C' ⟶ Y`;
* a normal projective variety `X'` with a birational morphism `ν : X' ⟶ X` and a morphism
  `f' : X' ⟶ C'` with `f ∘ ν = σ ∘ f'`;
* a `ℚ`-divisor `B'` on `X'`, a unit `φ'` of `K(X')` and a `ℚ`-divisor `D'` on `C'` such that
  `f' : (X', B') → C'`, with `K_{X'} = div(ν^*Ω)`, is a klt-trivial fibration with data
  `(b, φ', D')`;
* an effective `ℚ`-divisor `N` on `C'`,

such that, with `D'' = bD'` and `B_{C'}` the discriminant of `f' : (X', B') → C'`,

1. `a_ℓ(F, X', B') > 0` for every divisor `F` of `k(X')` with non-empty centre on `X'`;
2. the section rings `R(X, b(K_X + Δ))` and `R(C', D'')` are isomorphic graded `k`-algebras;
3. `B_{C'} + N ≥ 0`;
4. `H⁰(C', 𝒪_{C'}(⌊i(D'' + bN)⌋)) = H⁰(C', 𝒪_{C'}(⌊iD''⌋))` inside `K(C')` for every `i ≥ 0`.

## Main results

* `Flips.exists_isKltTrivialFibration_of_horizontalSections`: the canonical bundle formula.

## Implementation notes

* Fujino and Mori work over `ℂ`; here `k` is any field of characteristic zero, where resolutions of
  singularities exist. Effectivity of `Δ` and normality of `X` are part of `(X, Δ)` being klt
  (`Flips.IsKawamataLogTerminal`: `Δ` is a boundary).
* "`dim_{k(Y)} V ≤ 1`" is `Module.rank k(Y) V ≤ 1`, which, unlike `Module.finrank`, excludes
  infinite-dimensional `V`. The multiple `ib(K_X + Δ)` is written `(ib : ℚ) • (K_X + Δ)`.
* The model `X'` is birational to `X` through a birational morphism `ν : X' ⟶ X`; it is a
  `k`-scheme through `ν ≫ s_X`, and its canonical divisor is `div(ν^*Ω)`, the divisor of the
  pull-back `Mori.pullbackRationalPluriForms` of `Ω`. The klt-trivial fibration, the log
  discrepancies of conclusion (1) and the discriminant of conclusion (3) are computed with this
  form. The square `ν ≫ f = f' ≫ σ` commutes.
* The section rings are `Γ(X, 𝒪_X)`- and `Γ(C', 𝒪_{C'})`-subalgebras of the polynomial rings
  `K(X)[t]` and `K(C')[t]` (`Mori.DivisorWithCoeffs.sectionRing`). An isomorphism of graded
  `k`-algebras is a ring isomorphism `e` sending the constant `c ∈ k` (through
  `Mori.scalarsToGlobalSections`) to the constant `c`, and preserving homogeneity: `p` is
  homogeneous of degree `m` (its support is contained in `{m}`) if and only if `e p` is.
* The discriminant is a function on the prime divisors of `C'`, so `B_{C'} + N ≥ 0` is stated
  coefficientwise. The spaces `H⁰(C', 𝒪_{C'}(⌊L⌋))` are the global sections
  `Mori.Divisor.divisorialSubmodule ⌊L⌋ ⊤`, subspaces of `𝒦_{C'}(C') = K(C')`.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Proposition 4.2,
  Theorem 4.5 (i)–(iii)
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

/-- A dominant morphism of integral schemes maps the generic point of the source outside the
support of every `ℚ`-divisor. -/
private theorem map_componentGenericPoint_notMem_qSupp_cbf {V W : Scheme.{u}} [IsIntegral V]
    (g : V ⟶ W) [IsDominant g]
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
private theorem qPullback_of_exists_cbf {V W : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V]
    [IsNormal V] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace V] {g : V ⟶ W} [IsDominant g]
    {B : QDivisor W}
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

/-- The pull-back of `m⁻¹ B` is `m⁻¹` times the pull-back of `B`. -/
private theorem isPullback_inv_nat_smul_cbf {V W : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace V]
    {g : V ⟶ W} [IsDominant g] {B : QDivisor W} (hBq : B.IsQCartier)
    {hB : ∀ Z : irreducibleComponents V, g (componentGenericPoint V Z) ∉ B.supp}
    {B' : QDivisor V} (h : B.IsPullback g hB B') {m : ℕ} (hm : 0 < m)
    (hB₂ : ∀ Z : irreducibleComponents V,
      g (componentGenericPoint V Z) ∉ ((m : ℚ)⁻¹ • B).supp) :
    ((m : ℚ)⁻¹ • B).IsPullback g hB₂ ((m : ℚ)⁻¹ • B') := by
  obtain ⟨m₀, hm₀, D₀, hD₀, hD₀c⟩ := hBq.exists_pos
  obtain ⟨D₀', hD₀', hp⟩ := h m₀ hm₀ D₀ hD₀ hD₀c
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hE : Divisor.toQDivisor D₀ = ((m₀ * m : ℕ) : ℤ) • ((m : ℚ)⁻¹ • B) := by
    rw [hD₀]; ext P
    simp only [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, smul_eq_mul]
    push_cast; field_simp
  have hE' : Divisor.toQDivisor D₀' = ((m₀ * m : ℕ) : ℤ) • ((m : ℚ)⁻¹ • B') := by
    rw [hD₀']; ext P
    simp only [DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, smul_eq_mul]
    push_cast; field_simp
  exact qPullback_of_exists_cbf hB₂ (by positivity) hE hD₀c hE' hp

/-- The horizontal sections of `i • (b • L)` are spanned by `ψ^i` as soon as `ψ` is a non-zero
horizontal section of `b • L` and the horizontal sections of `(i b) • L` have rank at most one. -/
private theorem exists_unit_horizontalSections_eq_span_cbf {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (L : QDivisor X) (b : ℕ)
    (hV : letI := functionFieldMapAlgebra f
      horizontalSections f ((b : ℚ) • L) ≠ ⊥)
    (hrank : ∀ i : ℕ, 1 ≤ i → letI := functionFieldMapAlgebra f
      Module.rank Y.functionField (horizontalSections f (((i * b : ℕ) : ℚ) • L)) ≤ 1) :
    ∃ φ : (RationalFunctions X)ˣ, letI := functionFieldMapAlgebra f
      ∀ i : ℕ, 1 ≤ i → horizontalSections f (i • ((b : ℚ) • L)) =
        Submodule.span Y.functionField
          {rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ^ i} := by
  classical
  letI := functionFieldMapAlgebra f
  obtain ⟨ψ, hψV, hψ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  refine ⟨Units.map (rationalFunctionsEquivFunctionField X).symm.toRingHom.toMonoidHom
    (Units.mk0 ψ hψ0), ?_⟩
  intro i hi
  have hφ : rationalFunctionsEquivFunctionField X
      ((Units.map (rationalFunctionsEquivFunctionField X).symm.toRingHom.toMonoidHom
        (Units.mk0 ψ hψ0) : (RationalFunctions X)ˣ) : RationalFunctions X) = ψ := by
    simp
  rw [hφ]
  have hmem : ψ ^ i ∈ horizontalSections f (i • ((b : ℚ) • L)) := by
    intro Q hQ
    have h1 := hψV Q hQ
    rw [map_pow]
    calc Q.divisorialValuation ψ ^ i ≤ (WithZero.exp ⌊((b : ℚ) • L).coeff Q⌋) ^ i :=
          pow_le_pow_left' h1 i
      _ = WithZero.exp (i • ⌊((b : ℚ) • L).coeff Q⌋) := by rw [WithZero.exp_nsmul]
      _ ≤ WithZero.exp ⌊(i • ((b : ℚ) • L)).coeff Q⌋ := by
        rw [WithZero.exp_le_exp]
        have hc : (i • ((b : ℚ) • L)).coeff Q = i * ((b : ℚ) • L).coeff Q := by
          simp [DivisorWithCoeffs.coeff]
        rw [hc]
        refine Int.le_floor.2 ?_
        have := Int.floor_le (((b : ℚ) • L).coeff Q)
        have h2 : (0 : ℚ) ≤ i := Nat.cast_nonneg i
        simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
        nlinarith
  have hrk := hrank i hi
  have hcast : (((i * b : ℕ) : ℚ) • L) = i • ((b : ℚ) • L) := by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]
  rw [hcast] at hrk
  obtain ⟨v₀, hv₀, hle⟩ := (rank_submodule_le_one_iff _).1 hrk
  have hψi0 : ψ ^ i ≠ 0 := pow_ne_zero _ hψ0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hmem)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hψi0 (by rw [← hc, zero_smul])
  apply le_antisymm
  · intro x hx
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hle hx)
    refine Submodule.mem_span_singleton.2 ⟨d * c⁻¹, ?_⟩
    rw [← hd, ← hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hmem)

/-- **The canonical bundle formula.** Let `f : X ⟶ Y` be a contraction of normal projective
varieties over a field of characteristic zero, `K_X = div_X(Ω)` with `Ω ≠ 0`, `(X, Δ)` klt, and
`b ≥ 1` with `bΔ` integral, `V(f, b(K_X + Δ)) ≠ 0` and `dim_{k(Y)} V(f, ib(K_X + Δ)) ≤ 1` for
`i ≥ 1`. Then there are a smooth projective variety `C'`, a projective birational
`σ : C' ⟶ Y`, a normal projective variety `X'` with a birational `ν : X' ⟶ X`, a klt-trivial
fibration `f' : (X', B') → C'` with `K_{X'} = div(ν^*Ω)` and data `(b, φ', D')`, `ν ≫ f = f' ≫ σ`,
and an effective `ℚ`-divisor `N` on `C'`, such that `a_ℓ(F, X', B') > 0` for every divisor `F`
with non-empty centre on `X'`, `R(X, b(K_X + Δ)) ≅ R(C', bD')` as graded `k`-algebras,
`B_{C'} + N ≥ 0`, and `H⁰(C', ⌊i(bD' + bN)⌋) = H⁰(C', ⌊ibD'⌋)` for every `i ≥ 0`. -/
@[mmp "thm_cbf_canonical_bundle_formula"]
public theorem exists_isKltTrivialFibration_of_horizontalSections {k : Type u} [Field k]
    [CharZero k] {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : Mori.IsProjectiveVariety k sX) (hY : Mori.IsProjectiveVariety k sY)
    (f : X ⟶ Y) [IsDominant f] (hf : IsContraction k sY sX f)
    (n : ℕ) (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (Δ : QDivisor X)
    (hklt : IsKawamataLogTerminal sX n (divisorOfForm Ω) (QDivisor.toRDivisor Δ))
    (b : ℕ) (hb : 1 ≤ b) (hbΔ : ∀ P, ∃ m : ℤ, (b : ℚ) * Δ.coeff P = m)
    (hV : letI := functionFieldMapAlgebra f
      horizontalSections f ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) ≠ ⊥)
    (hrank : ∀ i : ℕ, 1 ≤ i → letI := functionFieldMapAlgebra f
      Module.rank Y.functionField
        (horizontalSections f
          (((i * b : ℕ) : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ))) ≤ 1) :
    ∃ (C' : Scheme.{u}) (sC : C' ⟶ Spec (.of k)) (_ : IsIntegral C')
      (_ : IsLocallyNoetherian C') (_ : IsNormal C') (σ : C' ⟶ Y),
      Mori.IsProjectiveVariety k sC ∧ IsSmoothScheme sC ∧ σ ≫ sY = sC ∧ IsProjective σ ∧
        IsBirationalMorphism σ ∧
      ∃ (X' : Scheme.{u}) (ν : X' ⟶ X) (_ : IsIntegral X') (_ : IsLocallyNoetherian X')
        (_ : IsNormal X') (_ : CompactSpace X') (_ : LocallyOfFiniteType (ν ≫ sX))
        (_ : IsDominant ν) (f' : X' ⟶ C') (_ : IsDominant f') (B' : QDivisor X')
        (φ' : (RationalFunctions X')ˣ) (D' : QDivisor C') (N : QDivisor C'),
        Mori.IsProjectiveVariety k (ν ≫ sX) ∧ IsBirationalMorphism ν ∧ ν ≫ f = f' ≫ σ ∧
        IsKltTrivialFibration (ν ≫ sX) sC f' n (pullbackRationalPluriForms sX ν Ω) B' b φ' D' ∧
        0 ≤ N ∧
        -- (i) `a_ℓ(F, X', B') > 0` for every divisor `F` with non-empty centre on `X'`
        (∀ F : Valuation X'.functionField ℤᵐ⁰, HasNonemptyCenter k (ν ≫ sX) F →
          ∀ a : ℝ, IsLogDiscrepancy (ν ≫ sX) n (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
            (QDivisor.toRDivisor B') F a → 0 < a) ∧
        -- (ii) `R(X, b(K_X + Δ)) ≅ R(C', bD')` as graded `k`-algebras
        (∃ e : ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).sectionRing ≃+*
            ((b : ℚ) • D').sectionRing,
          (∀ c : k, e (algebraMap _ _ (scalarsToGlobalSections k sX c)) =
            algebraMap _ _ (scalarsToGlobalSections k sC c)) ∧
          ∀ (p : ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).sectionRing) (m : ℕ),
            ((p : Polynomial ((rationalFunctionsPresheaf X).obj (.op ⊤))).support ⊆ {m} ↔
            (e p : Polynomial ((rationalFunctionsPresheaf C').obj (.op ⊤))).support ⊆ {m})) ∧
        -- (iii) `B_{C'} + N ≥ 0`
        (∀ P, 0 ≤ discriminant (ν ≫ sX) f' n (divisorOfForm (pullbackRationalPluriForms sX ν Ω))
          (QDivisor.toRDivisor B') P + (N.coeff P : ℝ)) ∧
        -- (iv) `H⁰(C', ⌊i(D'' + bN)⌋) = H⁰(C', ⌊iD''⌋)` with `D'' = bD'`
        ∀ i : ℕ, (i • ((b : ℚ) • D' + (b : ℚ) • N)).roundDown.divisorialSubmodule ⊤ =
          (i • ((b : ℚ) • D')).roundDown.divisorialSubmodule ⊤ := by
  classical
  have hb0 : (b : ℚ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  obtain ⟨φ, hφ⟩ := exists_unit_horizontalSections_eq_span_cbf f
    (Divisor.toQDivisor (divisorOfForm Ω) + Δ) b hV hrank
  obtain ⟨C', sC, hCi, hCln, hCn, σ, X', hXi, hXln, hXn, hXc, ν, hνd, hνl, f', hf'd, Θ', φ', G',
    hM⟩ := exists_isFujinoMoriModel sX sY hX hY f hf n Ω hΩ Δ hklt b hb hbΔ φ hφ
  have hM' := hM
  obtain ⟨-, -, -, -, -, -, -, hpC, hsm, hσs, hσp, hσb, hpX', hνpr, hνb, hf'c, hcomm, -, -, -, -,
    -, -, hd⟩ := hM'
  have hΔ : 0 ≤ Δ := by
    refine Finsupp.le_def.2 fun P => ?_
    have h1 := (hklt.1.isBoundary P).1
    have h2 : ((Δ.coeff P : ℚ) : ℝ) = (QDivisor.toRDivisor Δ).coeff P :=
      (QDivisor.coeff_toRDivisor Δ P).symm
    have h3 : (0 : ℝ) ≤ ((Δ.coeff P : ℚ) : ℝ) := by rw [h2]; exact h1
    exact_mod_cast h3
  set Dm := verticalMinimum f' G' with hDm
  have hqDm : Dm.IsQCartier := MMP.Fourfold.isQCartier_of_isSmoothScheme hsm _
  have hD : ∀ Z : irreducibleComponents X', f' (componentGenericPoint X' Z) ∉ Dm.supp :=
    fun Z => map_componentGenericPoint_notMem_qSupp_cbf f' _ Z
  obtain ⟨D₀, hD₀⟩ := (hqDm.existsUnique_isPullback hD).exists
  have hqA : ((b : ℚ)⁻¹ • Dm).IsQCartier := MMP.Fourfold.isQCartier_of_isSmoothScheme hsm _
  have hAs : ∀ Z : irreducibleComponents X',
      f' (componentGenericPoint X' Z) ∉ ((b : ℚ)⁻¹ • Dm).supp :=
    fun Z => map_componentGenericPoint_notMem_qSupp_cbf f' _ Z
  have hA' : ((b : ℚ)⁻¹ • Dm).IsPullback f' hAs ((b : ℚ)⁻¹ • D₀) :=
    isPullback_inv_nat_smul_cbf hqDm hD₀ (by omega) hAs
  have hkt := hd.add_pullback hqA hAs hA'
  have e1 : Θ' - (b : ℚ)⁻¹ • (G' - D₀) = Θ' - (b : ℚ)⁻¹ • G' + (b : ℚ)⁻¹ • D₀ := by module
  rw [zero_add] at hkt
  have hbD : (b : ℚ) • ((b : ℚ)⁻¹ • Dm) = Dm := smul_inv_smul₀ hb0 Dm
  have hxi := IsFujinoMoriModel.divisorialSubmodule_verticalMinimum_add_negPart hM hΔ
  refine ⟨C', sC, hCi, hCln, hCn, σ, hpC, hsm, hσs, hσp, hσb, X', ν, hXi, hXln, hXn, hXc, hνl,
    hνd, f', hf'd, Θ' - (b : ℚ)⁻¹ • (G' - D₀), φ', (b : ℚ)⁻¹ • Dm,
    (b : ℚ)⁻¹ • (verticalMinimum f' (G' + (b : ℚ) • Θ'⁻) - verticalMinimum f' G'),
    hpX', hνb, hcomm, ?_, hxi.1, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact hkt
  · intro F hF a ha
    exact IsFujinoMoriModel.pos_of_isLogDiscrepancy hM hklt hD₀ F hF a ha
  · obtain ⟨e, he1, he2, -⟩ := (IsFujinoMoriModel.bijOn_and_sectionRing_ringEquiv hM).2
    rw [hbD]
    refine ⟨e.symm, fun c => ?_, fun p m => ?_⟩
    · exact e.symm_apply_eq.2 (he1 c).symm
    · have := he2 (e.symm p) m
      rw [e.apply_symm_apply] at this
      exact this.symm
  · intro P
    exact IsFujinoMoriModel.discriminant_add_coeff_nonneg hM hD hD₀ P
  · intro i
    rw [hbD]
    exact hxi.2 i

end MMP.Flips
