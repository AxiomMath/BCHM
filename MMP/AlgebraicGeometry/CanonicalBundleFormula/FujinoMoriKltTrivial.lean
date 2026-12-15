module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.HorizontalSections
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.KltTrivialFibration
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackEffectiveOnOpen
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.Singularities.AdjointIdeal.GeneralMember
public import MMP.AlgebraicGeometry.MMP.BasepointFree.RelativelyFreeTwist
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorLiftAux

/-!
# The Fujino–Mori fibration is klt-trivial

Let `f : X ⟶ Y` be a contraction of normal varieties, `K_X = div_X(Ω)` for a nonzero rational top
form `Ω`, and `Δ` a `ℚ`-divisor with `(X, Δ)` klt. Let `b ≥ 1` be an integer with `bΔ` integral
and `φ ≠ 0` a rational function on `X` spanning the horizontal sections of `b(K_X + Δ)` over
`k(Y)`: `V(f, b(K_X + Δ)) = k(Y) φ` (`horizontalSections`). Put `G = div(φ) + b(K_X + Δ)`. Then
`f : (X, Δ - (1/b) G) → Y` is a klt-trivial fibration with data `(b, φ, 0)`
(`IsKltTrivialFibration`).

Indeed `K_X + Δ - (1/b) G + (1/b) div(φ) = 0 = f^*0`. The divisor `G` is integral and
nonnegative along the horizontal prime divisors, hence effective over a nonempty open subset of
`Y`, which makes the discrepancies of divisors dominating `Y` at least those of `(X, Δ)`; and a
rational function `c` with `ord_E(c) + ⌈a_E⌉ ≥ 0` for every divisor `E` over `X` dominating `Y`,
where `a_E` is its discrepancy with respect to `(X, Δ - (1/b) G)`, has
`cφ ∈ V(f, b(K_X + Δ)) = k(Y) φ`, so that these rational functions form `k(Y)`.

## Main results

* `isKltTrivialFibration_of_horizontalSections_eq_span`: `f : (X, Δ - (1/b) G) → Y` is a
  klt-trivial fibration with data `(b, φ, 0)`.

## Implementation notes

The rational function `φ` is a unit of the ring of rational functions `K(X)`, as
`IsKltTrivialFibration` takes it; the hypothesis on the horizontal sections is stated for its
image in the function field `k(X)` under `rationalFunctionsEquivFunctionField`. Being a unit, `φ`
is nonzero. The membership `φ ∈ V(f, b(K_X + Δ))` required by Fujino and Mori follows from
`V(f, b(K_X + Δ)) = k(Y) φ` and is not assumed separately; nor is effectivity of `Δ`, which is
part of `(X, Δ)` being klt (`Δ` is a boundary). Integrality of `bΔ` is stated coefficientwise.
Fujino and Mori work over `ℂ`; the statement is over an arbitrary field.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], Proposition 4.2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

namespace MMP.Flips

open MMP.Mori

/-- A prime divisor is horizontal over an integral scheme `U` exactly when its generic point lies
over the generic point of `U`. -/
private theorem isHorizontal_iff_map_genericPoint' {X U : Scheme.{u}} (π : X ⟶ U) [IsIntegral U]
    (P : MMP.Mori.PrimeDivisor X) :
    P.IsHorizontal π ↔ π P.genericPoint = _root_.genericPoint U := by
  have hs : (P.support : Set X) = closure {P.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure P
  unfold MMP.Mori.PrimeDivisor.IsHorizontal
  rw [hs]
  constructor
  · intro h
    have h1 : Dense (closure {π P.genericPoint} : Set U) :=
      h.mono ((image_closure_subset_closure_image π.continuous).trans (by simp))
    have h2 : IsGenericPoint (π P.genericPoint) (Set.univ : Set U) := by
      simpa [IsGenericPoint, dense_iff_closure_eq] using h1.closure_eq
    exact ((genericPoint_spec U).eq h2).symm
  · intro h
    refine (dense_iff_closure_eq.mpr (genericPoint_spec U)).mono ?_
    rintro _ rfl
    exact ⟨P.genericPoint, subset_closure rfl, h⟩

/-- If `ψ` lies in the horizontal sections of `M`, then `div(φ) + M` is nonnegative along every
horizontal prime divisor, for `ψ` the image of `φ`. -/
private theorem coeff_nonneg_of_mem_horizontalSections {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (M : QDivisor X) (φ : (RationalFunctions X)ˣ)
    (h : letI := functionFieldMapAlgebra f
      rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ∈ horizontalSections f M)
    (Q : MMP.Mori.PrimeDivisor X) (hQ : Q.IsHorizontal f) :
    (0 : ℚ) ≤ ((Q.ord φ : ℤ) : ℚ) + M.coeff Q := by
  have h1 : Q.divisorialValuation (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X))
      ≤ WithZero.exp ⌊M.coeff Q⌋ := h Q hQ
  have hψ : rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ≠ 0 :=
    (φ.isUnit.map (rationalFunctionsEquivFunctionField X)).ne_zero
  rw [Q.divisorialValuation_eq_exp_neg_ord hψ, WithZero.exp_le_exp,
    ← Q.ord_eq_ord_rationalFunctionsEquivFunctionField] at h1
  have h2 : ((⌊M.coeff Q⌋ : ℤ) : ℚ) ≤ M.coeff Q := Int.floor_le _
  have h3 : (-(Q.ord φ : ℤ) : ℚ) ≤ ((⌊M.coeff Q⌋ : ℤ) : ℚ) := by exact_mod_cast h1
  push_cast at h3
  linarith

/-- A `ℚ`-divisor that is nonnegative along the horizontal prime divisors is nonnegative along
every prime divisor meeting some open set `O` containing the fibre over the generic point. -/
private theorem exists_opens_nonneg_of_horizontal {X Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian X] (f : X ⟶ Y) (G : QDivisor X)
    (hG : ∀ Q : MMP.Mori.PrimeDivisor X, Q.IsHorizontal f → 0 ≤ G.coeff Q) :
    ∃ O : X.Opens, (∀ x : X, f x = _root_.genericPoint Y → x ∈ O) ∧
      ∀ P : MMP.Mori.PrimeDivisor X, ((P.support : Set X) ∩ (O : Set X)).Nonempty →
        0 ≤ G.coeff P := by
  classical
  set S : Finset (MMP.Mori.PrimeDivisor X) := G.support.filter fun P => G.coeff P < 0 with hS
  let T : Set Y := ⋃ P ∈ S, closure {f P.genericPoint}
  have hTc : IsClosed T := S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  refine ⟨⟨f ⁻¹' Tᶜ, hTc.isOpen_compl.preimage f.continuous⟩, ?_, ?_⟩
  · intro x hx hmem
    obtain ⟨P, hP, hmem'⟩ := Set.mem_iUnion₂.1 hmem
    have h1 : f P.genericPoint ⤳ f x := specializes_iff_mem_closure.mpr hmem'
    rw [hx] at h1
    have h2 : _root_.genericPoint Y ⤳ f P.genericPoint :=
      (genericPoint_spec Y).specializes (Set.mem_univ _)
    have h3 : f P.genericPoint = _root_.genericPoint Y := (h1.antisymm h2).eq
    have := hG P ((isHorizontal_iff_map_genericPoint' f P).2 h3)
    exact absurd (Finset.mem_filter.1 hP).2 (not_lt.2 this)
  · rintro P ⟨x, hxP, hxO⟩
    by_contra hneg
    have hlt : G.coeff P < 0 := not_le.1 hneg
    have hPS : P ∈ S := Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hlt.ne, hlt⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hxP
    have h1 : f P.genericPoint ⤳ f x := (specializes_iff_mem_closure.mpr hxP).map f.continuous
    exact hxO (Set.mem_iUnion₂.2 ⟨P, hPS, specializes_iff_mem_closure.1 h1⟩)

/-- The multiplicity of a divisor which is effective over an open set containing the centre of
`E` is nonnegative. -/
private theorem isMultiplicityAlong_nonneg_of_effective_on_open {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] {G : RDivisor X} {m : ℕ}
    {r : Fin m → ℝ} {L : Fin m → Divisor X} {F : Valuation X.functionField ℤᵐ⁰}
    {E : ProperDivisorOver k sX} {μ : ℝ} (h : IsMultiplicityAlong sX G r L F E μ)
    (O : X.Opens) (hO : E.f E.E.genericPoint ∈ O)
    (hG : ∀ P : MMP.Mori.PrimeDivisor X, ((P.support : Set X) ∩ (O : Set X)).Nonempty →
      0 ≤ G.coeff P) : 0 ≤ μ := by
  obtain ⟨-, -, -, hLc, hGeq, hrest⟩ := h
  haveI := E.isIntegral
  haveI := E.isLocallyNoetherian
  haveI := E.isNormal
  haveI := E.isDominant
  haveI : IsProper E.f := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  obtain ⟨L', hL', hμ⟩ := hrest
  have hpb : IsRCartierPullback E.f G (∑ j, r j • Divisor.toRDivisor (L' j)) :=
    ⟨m, r, L, L', hLc, hGeq, hL', rfl⟩
  have hE : ((E.E.support : Set E.Y) ∩ ((E.f ⁻¹ᵁ O : E.Y.Opens) : Set E.Y)).Nonempty :=
    ⟨E.E.genericPoint, by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl, hO⟩
  have := hpb.coeff_nonneg_of_preimage hG E.E hE
  rw [coeff_sum_smul_toRDivisor] at this
  rw [hμ]
  exact this

/-- If `D₁ - D₀` is a real combination of Cartier divisors which is effective over an open set
containing the centre of `E`, the discrepancy of `D₁` along `E` exists and is at most that of
`D₀`. -/
private theorem exists_isDiscrepancy_le_of_effective_on_open {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    {K : Divisor X} {D₀ D₁ : RDivisor X} {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X}
    (hLc : ∀ j, (L j).IsCartier) (hGeq : D₁ - D₀ = ∑ j, r j • Divisor.toRDivisor (L j))
    {E : ProperDivisorOver k sX} (O : X.Opens) (hO : E.f E.E.genericPoint ∈ O)
    (hG : ∀ P : MMP.Mori.PrimeDivisor X, ((P.support : Set X) ∩ (O : Set X)).Nonempty →
      0 ≤ (D₁ - D₀).coeff P) {a : ℝ} (ha : IsDiscrepancy sX n K D₀ E.valuation a) :
    ∃ a' : ℝ, IsDiscrepancy sX n K D₁ E.valuation a' ∧ a' ≤ a := by
  obtain ⟨μ, hμ⟩ :=
    MMP.Flips.exists_isMultiplicityAlong_of_eq_sum hLc hGeq hX ha.2.2.1 rfl
  have hμ0 : 0 ≤ μ := isMultiplicityAlong_nonneg_of_effective_on_open hμ O hO hG
  exact ⟨a - μ, IsDiscrepancy.sub_of_isMultiplicityAlong ha hμ, by linarith⟩

/-- Over an arbitrary base field, the discrepancy of `(X, D_X)` along the divisorial valuation of
a prime divisor `P` is `-D_X(P)`. -/
private theorem isDiscrepancy_divisorialValuation' {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] (hX : IsNormalVariety k sX) {n : ℕ}
    {D_X : RDivisor X} (ω : RationalPluriForms sX n 1) (hω : ω ≠ 0)
    (hK : (divisorOfForm ω).IsCanonicalDivisor sX n)
    (hKD : IsCartierCombination (Divisor.toRDivisor (divisorOfForm ω) + D_X))
    (P : MMP.Mori.PrimeDivisor X) :
    IsDiscrepancy sX n (divisorOfForm ω) D_X P.divisorialValuation (-D_X.coeff P) := by
  have hn := hK.topologicalKrullDim_eq
  let E : ProperDivisorOver k sX :=
    ⟨DivisorOver.ofPrimeDivisor k hX P, (inferInstance : IsProper (𝟙 X))⟩
  have hval : E.valuation = P.divisorialValuation := Valuation.ext fun g => by
    change P.divisorialValuation (functionFieldMap (𝟙 X) g) = _
    rw [functionFieldMap_id_apply]
  obtain ⟨m, r, L, hLc, hsum⟩ := hKD
  have hsum' : Divisor.toRDivisor (divisorOfForm ω) + D_X =
      ∑ j, r j • Divisor.toRDivisor (L j) := hsum
  refine ⟨hK, ⟨m, r, L, hLc, hsum⟩,
    ⟨⟨X, sX, hX, P, letI := functionFieldAlgebra sX; AlgEquiv.refl, Valuation.ext fun g => rfl⟩,
    E, hval⟩, E, ω, m, r, L, hval, rfl, hX, hn, hω, hLc, hsum', ?_⟩
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  have : CompactSpace E.Y := inferInstanceAs (CompactSpace X)
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  refine ⟨L', fun j => ⟨_, hL' j⟩, ?_⟩
  have hco : ∀ j, ((L' j).coeff E.E : ℝ) = (L j).coeff P := by
    intro j
    obtain ⟨U, hU, φ, hφ⟩ := hLc j P.genericPoint
    have h1 := MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF (hL' j) hφ E.E hU
      (MMP.Mori.pointComponent P.genericPoint)
    have h2 := hφ P ((P.genericPoint_mem_iff U).mp hU)
    rw [MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord] at h2
    have hZ : P.component = MMP.Mori.pointComponent P.genericPoint := Subsingleton.elim
      (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := X)) _ _
    rw [hZ] at h2
    change (L' j).coeff P = X.ord (functionFieldMap (𝟙 X) _) P.genericPoint at h1
    rw [functionFieldMap_id_apply] at h1
    exact_mod_cast h1.trans h2.symm
  have hord : E.toDivisorOver.ordPullback ω = P.ordForm ω :=
    DivisorOver.ordPullback_eq_ordForm_of_valuation_eq E.toDivisorOver P
      (fun g => DFunLike.congr_fun hval g) ω
  have hP := congrArg (fun D : RDivisor X => D.coeff P) hsum'
  simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_divisorOfForm,
    coeff_sum_smul_toRDivisor] at hP
  simp_rw [hco, hord]
  linarith

/-- The coefficients of `Δ - (1/b)(div φ + b(K + Δ))` are those of `-K - (1/b) div φ`. -/
private theorem coeff_boundary_eq {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] (K : Divisor X) (Δ : QDivisor X) (b : ℕ) (hb : 1 ≤ b)
    (φ : (RationalFunctions X)ˣ) (Q : MMP.Mori.PrimeDivisor X) :
    (Δ - (b : ℚ)⁻¹ • (Divisor.toQDivisor (principalDivisor φ) +
        (b : ℚ) • (Divisor.toQDivisor K + Δ))).coeff Q =
      -(K.coeff Q : ℚ) - (b : ℚ)⁻¹ * (Q.ord φ : ℚ) := by
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_sub,
    DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul]
  field_simp
  ring

/-- `K + B` is a multiple of a principal divisor, hence a real combination of Cartier divisors. -/
private theorem isCartierCombination_add_boundary {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] (K : Divisor X) (B : QDivisor X) (b : ℕ)
    (φ : (RationalFunctions X)ˣ)
    (hBc : ∀ Q : MMP.Mori.PrimeDivisor X, B.coeff Q =
      -(K.coeff Q : ℚ) - (b : ℚ)⁻¹ * (Q.ord φ : ℚ)) :
    IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor B) := by
  refine ⟨1, fun _ => -(b : ℝ)⁻¹, fun _ => principalDivisor φ,
    fun _ => Divisor.isCartier_principalDivisor φ, ?_⟩
  change _ = ∑ _ : Fin 1, (-(b : ℝ)⁻¹) • Divisor.toRDivisor (principalDivisor φ)
  ext Q
  simp only [Fin.sum_univ_one, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
    Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor, hBc, coeff_principalDivisor,
    smul_eq_mul]
  push_cast
  ring

/-- `Δ - B` is a real combination of Cartier divisors when `K + Δ` is. -/
private theorem exists_presentation_sub {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] (K : Divisor X) (Δ B : QDivisor X) (b : ℕ)
    (φ : (RationalFunctions X)ˣ)
    (hBc : ∀ Q : MMP.Mori.PrimeDivisor X, B.coeff Q =
      -(K.coeff Q : ℚ) - (b : ℚ)⁻¹ * (Q.ord φ : ℚ))
    (hKD : IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor Δ)) :
    ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X), (∀ j, (L j).IsCartier) ∧
      QDivisor.toRDivisor Δ - QDivisor.toRDivisor B = ∑ j, r j • Divisor.toRDivisor (L j) := by
  obtain ⟨m, r, L, hLc, hsum⟩ := hKD
  have hsum' : Divisor.toRDivisor K + QDivisor.toRDivisor Δ =
      ∑ j, r j • Divisor.toRDivisor (L j) := hsum
  refine ⟨m + 1, Fin.cons (b : ℝ)⁻¹ r, Fin.cons (principalDivisor φ) L, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using Divisor.isCartier_principalDivisor φ
    · simpa using hLc j
  · ext Q
    have h1 := congrArg (fun D : RDivisor X => D.coeff Q) hsum'
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor,
      coeff_sum_smul_toRDivisor] at h1
    simp only [DivisorWithCoeffs.coeff_sub, QDivisor.coeff_toRDivisor, hBc,
      coeff_sum_smul_toRDivisor, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      coeff_principalDivisor, smul_eq_mul]
    push_cast
    linarith

/-- A rational function pulled back from `Y` is regular along every prime divisor over the generic
point of `Y`. -/
private theorem divisorialValuation_functionFieldMap_le_one {V Y : Scheme.{u}} [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [IsIntegral Y] (h : V ⟶ Y) [IsDominant h]
    (Q : MMP.Mori.PrimeDivisor V) (hQ : h Q.genericPoint = _root_.genericPoint Y)
    (c : Y.functionField) : Q.divisorialValuation (functionFieldMap h c) ≤ 1 := by
  have key : ∀ (y : Y), y = _root_.genericPoint Y → ∀ c : Y.functionField,
      ∃ a : Y.presheaf.stalk y, algebraMap _ Y.functionField a = c := by
    rintro y rfl c
    refine ⟨c, ?_⟩
    change (Y.presheaf.stalkSpecializes _).hom c = c
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  obtain ⟨a, rfl⟩ := key _ hQ c
  rw [functionFieldMap_algebraMap_stalk]
  exact (Q.divisorialValuation_le_one_iff _).2 ⟨_, rfl⟩

/-- **The Fujino–Mori fibration is klt-trivial.** Let `f : X ⟶ Y` be a contraction of normal
varieties, `K_X = div_X(Ω)` with `Ω ≠ 0`, `(X, Δ)` klt, `b ≥ 1` with `bΔ` integral, and `φ` a
rational function with `V(f, b(K_X + Δ)) = k(Y) φ`. With `G = div(φ) + b(K_X + Δ)`, the fibration
`f : (X, Δ - (1/b) G) → Y` with data `(b, φ, 0)` is klt-trivial. -/
@[mmp "lem_cbf_fm_klt_trivial"]
public theorem isKltTrivialFibration_of_horizontalSections_eq_span {k : Type u} [Field k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (sY : Y ⟶ Spec (.of k))
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (f : X ⟶ Y) [IsDominant f] (hf : IsContraction k sY sX f) (hY : IsNormalVariety k sY)
    (n : ℕ) (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (Δ : QDivisor X)
    (hklt : IsKawamataLogTerminal sX n (divisorOfForm Ω) (QDivisor.toRDivisor Δ))
    (b : ℕ) (hb : 1 ≤ b) (hbΔ : ∀ P, ∃ m : ℤ, (b : ℚ) * Δ.coeff P = m)
    (φ : (RationalFunctions X)ˣ)
    (hV : letI := functionFieldMapAlgebra f
      horizontalSections f ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) =
        Submodule.span Y.functionField
          {rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)}) :
    IsKltTrivialFibration sX sY f n Ω
      (Δ - (b : ℚ)⁻¹ • (Divisor.toQDivisor (principalDivisor φ) +
        (b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ))) b φ 0 := by
  classical
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hX : IsNormalVariety k sX := hklt.1.isNormalVariety
  have hK : (divisorOfForm Ω).IsCanonicalDivisor sX n := hklt.2.1
  generalize hBdef : (Δ - (b : ℚ)⁻¹ • (Divisor.toQDivisor (principalDivisor φ) +
        (b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ))) = B
  have hBc : ∀ Q : MMP.Mori.PrimeDivisor X, B.coeff Q =
      -((divisorOfForm Ω).coeff Q : ℚ) - (b : ℚ)⁻¹ * (Q.ord φ : ℚ) := fun Q => by
    rw [← hBdef]
    exact coeff_boundary_eq _ _ b hb φ Q
  have hKD : IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor Δ) := hklt.2.2.1
  have hKDB := isCartierCombination_add_boundary (divisorOfForm Ω) B b φ hBc
  obtain ⟨m, r, L, hLc, hpres⟩ := exists_presentation_sub (divisorOfForm Ω) Δ B b φ hBc hKD
  have hψ0 : rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ≠ 0 :=
    (φ.isUnit.map (rationalFunctionsEquivFunctionField X)).ne_zero
  letI := functionFieldMapAlgebra f
  have hV' : horizontalSections f ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) =
      Submodule.span Y.functionField
        {rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)} := hV
  have hψV : rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ∈
      horizontalSections f ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) := by
    rw [hV']
    exact Submodule.mem_span_singleton_self _
  have hG : ∀ Q : MMP.Mori.PrimeDivisor X, Q.IsHorizontal f →
      (0 : ℚ) ≤ (Q.ord φ : ℚ) + (b : ℚ) * (((divisorOfForm Ω).coeff Q : ℚ) + Δ.coeff Q) :=
    fun Q hQ => by
    have := coeff_nonneg_of_mem_horizontalSections f _ φ hψV Q hQ
    simpa only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toQDivisor, smul_eq_mul] using this
  obtain ⟨O, hO1, hO2⟩ := exists_opens_nonneg_of_horizontal f
    (Divisor.toQDivisor (principalDivisor φ) +
      (b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) (fun Q hQ => by
    simpa only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul] using hG Q hQ)
  have key1 : ∀ E : ProperDivisorOver k sX, f (E.f E.E.genericPoint) = genericPoint Y →
      ∀ a : ℝ, IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) E.valuation a →
        -1 < a := by
    intro E hE a ha
    obtain ⟨a', ha', hle⟩ := exists_isDiscrepancy_le_of_effective_on_open hX hLc hpres O
      (hO1 _ hE) (fun P hP => by
        have h0 := hO2 P hP
        simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
          Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul] at h0
        have h1 : (0 : ℝ) ≤ (P.ord φ : ℝ) +
            (b : ℝ) * (((divisorOfForm Ω).coeff P : ℝ) + (Δ.coeff P : ℝ)) := by
          exact_mod_cast h0
        have h2 : (QDivisor.toRDivisor Δ - QDivisor.toRDivisor B).coeff P =
            (b : ℝ)⁻¹ * ((P.ord φ : ℝ) +
              (b : ℝ) * (((divisorOfForm Ω).coeff P : ℝ) + (Δ.coeff P : ℝ))) := by
          have hb0' : (b : ℝ) ≠ 0 := by positivity
          simp only [DivisorWithCoeffs.coeff_sub, QDivisor.coeff_toRDivisor, hBc]
          push_cast
          field_simp
          ring
        rw [h2]
        exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg b)) h1) ha
    have := hklt.2.2.2 E.valuation ha'.2.2.1 (1 + a') ⟨a', ha', rfl⟩
    linarith
  have hSeq : {c : X.functionField | ∀ E : ProperDivisorOver k sX,
        f (E.f E.E.genericPoint) = genericPoint Y → ∀ a : ℝ,
          IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) E.valuation a →
            E.valuation c ≤ WithZero.exp ⌈a⌉} =
      ((Submodule.span Y.functionField {(1 : X.functionField)} :
        Submodule Y.functionField X.functionField) : Set X.functionField) := by
    ext c
    constructor
    · intro hc
      have hcψ : c * rationalFunctionsEquivFunctionField X (φ : RationalFunctions X) ∈
          horizontalSections f ((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)) := by
        refine fun Q hQ => ?_
        let EQ : ProperDivisorOver k sX :=
          ⟨DivisorOver.ofPrimeDivisor k hX Q, (inferInstance : IsProper (𝟙 X))⟩
        have hvalEQ : EQ.valuation = Q.divisorialValuation := Valuation.ext fun g => by
          change Q.divisorialValuation (functionFieldMap (𝟙 X) g) = _
          rw [functionFieldMap_id_apply]
        have hEQ : f (EQ.f EQ.E.genericPoint) = genericPoint Y :=
          (isHorizontal_iff_map_genericPoint' f Q).1 hQ
        have hdisc : IsDiscrepancy sX n (divisorOfForm Ω) (QDivisor.toRDivisor B) EQ.valuation
            (-(QDivisor.toRDivisor B).coeff Q) := by
          rw [hvalEQ]
          exact isDiscrepancy_divisorialValuation' hX Ω hΩ hK hKDB Q
        have hcQ := hc EQ hEQ _ hdisc
        rw [hvalEQ] at hcQ
        obtain ⟨mm, hmm⟩ := hbΔ Q
        set z : ℤ := (b : ℤ) * (divisorOfForm Ω).coeff Q + mm with hz
        have hzq : (b : ℚ) * (((divisorOfForm Ω).coeff Q : ℚ) + Δ.coeff Q) = (z : ℚ) := by
          rw [hz]
          push_cast
          rw [mul_add, hmm]
        have hg := hG Q hQ
        rw [hzq] at hg
        have hceil : ⌈-(QDivisor.toRDivisor B).coeff Q⌉ ≤ (Q.ord φ : ℤ) + z := by
          rw [Int.ceil_le]
          have hΔ0 : (0 : ℝ) ≤ (Δ.coeff Q : ℝ) := by
            have := (hklt.1.isBoundary Q).1
            simpa [QDivisor.coeff_toRDivisor] using this
          have hg' : (0 : ℝ) ≤ (Q.ord φ : ℝ) + (z : ℝ) := by exact_mod_cast hg
          have hz' : (b : ℝ) * (((divisorOfForm Ω).coeff Q : ℝ) + (Δ.coeff Q : ℝ)) = (z : ℝ) := by
            exact_mod_cast hzq
          have hb0' : (b : ℝ) ≠ 0 := by positivity
          have e : (((divisorOfForm Ω).coeff Q : ℤ) : ℝ) + (b : ℝ)⁻¹ * (Q.ord φ : ℝ) =
              (b : ℝ)⁻¹ * ((Q.ord φ : ℝ) + (z : ℝ)) - (Δ.coeff Q : ℝ) := by
            rw [← hz']
            field_simp
            ring
          have h2 : (b : ℝ)⁻¹ * ((Q.ord φ : ℝ) + (z : ℝ)) ≤ (Q.ord φ : ℝ) + (z : ℝ) :=
            mul_le_of_le_one_left hg' (inv_le_one_of_one_le₀ (by exact_mod_cast hb))
          simp only [QDivisor.coeff_toRDivisor, hBc]
          push_cast
          linarith
        have hvψ : Q.divisorialValuation
            (rationalFunctionsEquivFunctionField X (φ : RationalFunctions X)) =
            WithZero.exp (-(Q.ord φ : ℤ)) := by
          rw [Q.divisorialValuation_eq_exp_neg_ord hψ0,
            ← Q.ord_eq_ord_rationalFunctionsEquivFunctionField]
        have hfl : ⌊((b : ℚ) • (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff Q⌋ = z := by
          simp only [DivisorWithCoeffs.coeff_smul, DivisorWithCoeffs.coeff_add,
            Divisor.coeff_toQDivisor, smul_eq_mul]
          rw [hzq]
          exact Int.floor_intCast z
        show Q.divisorialValuation _ ≤ WithZero.exp ⌊((b : ℚ) •
          (Divisor.toQDivisor (divisorOfForm Ω) + Δ)).coeff Q⌋
        rw [hfl, map_mul, hvψ]
        calc Q.divisorialValuation c * WithZero.exp (-(Q.ord φ : ℤ))
            ≤ WithZero.exp ((Q.ord φ : ℤ) + z) * WithZero.exp (-(Q.ord φ : ℤ)) :=
              mul_le_mul_left (hcQ.trans (WithZero.exp_le_exp.2 hceil)) _
          _ = WithZero.exp z := by
              rw [← WithZero.exp_add]
              congr 1
              ring
      rw [hV'] at hcψ
      obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 hcψ
      refine Submodule.mem_span_singleton.2 ⟨l, ?_⟩
      rw [Algebra.smul_def] at hl ⊢
      rw [mul_one]
      exact mul_right_cancel₀ hψ0 hl
    · intro hc E hE a ha
      obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.1 hc
      subst hl
      have hnn : (0 : ℤ) ≤ ⌈a⌉ := by
        have := key1 E hE a ha
        have h1 : (-1 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using this)
        omega
      haveI := E.isIntegral
      haveI := E.isLocallyNoetherian
      haveI := E.isNormal
      haveI := E.isDominant
      have hle : E.valuation (l • (1 : X.functionField)) ≤ 1 := by
        have e1 : l • (1 : X.functionField) = functionFieldMap f l := by
          rw [Algebra.smul_def, mul_one]
          rfl
        rw [e1]
        change E.E.divisorialValuation (functionFieldMap E.f (functionFieldMap f l)) ≤ 1
        rw [← Helpers_lem_tsr_etale_divisor_lift.functionFieldMap_comp_apply E.f f l]
        exact divisorialValuation_functionFieldMap_le_one (E.f ≫ f) E.E hE l
      calc E.valuation (l • (1 : X.functionField)) ≤ 1 := hle
        _ = WithZero.exp 0 := WithZero.exp_zero.symm
        _ ≤ WithZero.exp ⌈a⌉ := WithZero.exp_le_exp.2 hnn
  refine ⟨hf, hX, hY, hΩ, hK, ?_, hb, ?_, ?_, key1, ?_⟩
  · refine (QDivisor.isCartierCombination_iff_isQCartier _).1
      ⟨1, fun _ => -(b : ℚ)⁻¹, fun _ => principalDivisor φ,
        fun _ => Divisor.isCartier_principalDivisor φ, ?_⟩
    change _ = ∑ _ : Fin 1, (-(b : ℚ)⁻¹) • Divisor.toQDivisor (principalDivisor φ)
    ext Q
    simp only [Fin.sum_univ_one, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toQDivisor, hBc, coeff_principalDivisor, smul_eq_mul]
    ring
  · refine (QDivisor.isCartierCombination_iff_isQCartier _).1
      ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
    simp
  · have hz : Divisor.toQDivisor (divisorOfForm Ω) + B +
        (b : ℚ)⁻¹ • Divisor.toQDivisor (principalDivisor φ) = 0 := by
      ext Q
      simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
        Divisor.coeff_toQDivisor, hBc, coeff_principalDivisor, smul_eq_mul,
        DivisorWithCoeffs.coeff_zero]
      ring
    rw [hz]
    refine ⟨fun Z hZ => ?_, ?_⟩
    · rw [DivisorWithCoeffs.supp_zero] at hZ
      exact (show _ ∈ ((⊥ : TopologicalSpace.Closeds Y) : Set Y) from hZ)
    · intro N hN D hD hDc
      have hD0 : D = 0 := Divisor.toQDivisor_injective (by rw [hD, smul_zero, map_zero])
      subst hD0
      exact ⟨0, by simp, Divisor.isPullback_zero _⟩
  · exact (congrArg (fun S : Set X.functionField =>
      Module.finrank Y.functionField (Submodule.span Y.functionField S)) hSeq).trans
      (by rw [Submodule.span_eq]; exact finrank_span_singleton one_ne_zero)

end MMP.Flips
