module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.Polyhedron.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Recurrent
public import MMP.AlgebraicGeometry.Singularities.Adjunction.FormIndependentDifferent
public import MMP.AlgebraicGeometry.MMP.MinimalModel.LogTerminalModel
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.RationalPolytope
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.LogCanonicalBoundaries
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.NefBoundaries
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.KltOpen
public import MMP.AlgebraicGeometry.Singularities.KltSmallerBoundary
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinear
public import MMP.AlgebraicGeometry.MMP.BoundaryPolytope.NefBoundariesPolytope
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.KltLimit
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.NefLimit
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.RestrictionBig
public import MMP.AlgebraicGeometry.Singularities.Adjunction.RestrictionNonneg
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentEffective
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentAdditive
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentChoiceFree
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResidueExists
public import MMP.AlgebraicGeometry.Singularities.Adjunction.TopFormResiduePoleOrder
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Intersection.LinearEquivalenceNumerical
public import MMP.AlgebraicGeometry.MMP.MinimalModel.NegativeOfLogDiscrepancy
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.Positivity.RelativeNefSum
public import MMP.AlgebraicGeometry.Positivity.NumericallyTrivialNef
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyCanonicalChoice
public import MMP.AlgebraicGeometry.MMP.MinimalModel.BigBoundaryToAmpleLinearAux
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.FiberSpace.VerticalFibreDivisor
public import MMP.AlgebraicGeometry.SpreadingOut.CanonicalDivisor

/-!
# A rational polytope of klt boundaries with nef adjoint divisor on a plt centre

Let `X` be a smooth projective complex variety of dimension `n + 1` with canonical divisor `K`, let
`S` be a prime divisor of `X`, `B` an effective `ℝ`-divisor and `A₀` an ample `ℚ`-divisor. Fix a
plt datum `D = (σ, ρ, H, α, A, φ₁, …, φ_l)` for `(X, S, B, A₀)`, a term of
`BCHM.NonvanishingPltDatum`: `σ` is a rational top form on `X` with residue `ρ` along `S`, `H` and
`A ∼_ℚ A₀` are ample `ℚ`-divisors, `α > 0`, and `φᵢ : X ⤏ Yᵢ` are birational contractions. Write
`Δ(B', t) = S + A + B' + t H`. Let `P₁, …, P_r` be the components of `B`, so that the space `V₀` of
`ℝ`-divisors supported on them is `ℝ^r`. Let `i` be a recurrent index of `D` and `ψ : X ⤏ Z` a log
terminal model of `K_X + Δ(B', t)`, for some `B'` supported on the components of `B` and `t ≤ 1`
with `‖B' - B‖ < α t`, which agrees with `φᵢ` near `S`; let `T = ψ_* S`, a normal prime divisor of
`Z`, and for `B'' ∈ V₀` let `Ψ(B'') = Diff_T(ψ_*(A + B''))`, so that
`(K_Z + T + ψ_*(A + B''))|_T = K_T + Ψ(B'')`.

Then there is a rational polytope `𝒞 ⊆ ℝ^r` containing `B` such that every `B'' ∈ 𝒞` satisfies
`‖B'' - B‖ < α`, `(T, Ψ(B''))` is Kawamata log terminal and `K_T + Ψ(B'')` is nef.

## Main results

* `BCHM.NonvanishingPltDatum.exists_isRationalPolytope_isKawamataLogTerminal_isRelativelyNef`:
  there is a rational polytope `𝒞 ∋ B` on which `(T, Ψ(B''))` is klt and `K_T + Ψ(B'')` is nef.

## Implementation notes

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, and `ψ` is a
log terminal model over `Spec ℂ`, of dimension `n + 1`. The conditions on `(B', t)` are those of
`BCHM.NonvanishingPltDatum.IsRecurrent`: `B'.support ⊆ B.support`, `t ≤ 1` and
`supNorm (B' - B) < α * t`. The agreement of `ψ` with `φᵢ` near `S` is
`BCHM.RationalMap.AgreesNear (φ i) ψ S`, stated together with the nonemptiness of `Yᵢ` and the
dominance of `φᵢ`.

The identification `V₀ = ℝ^r` is an injective enumeration `P : Fin r → PrimeDivisor X` of the
components of `B`; a point `x ∈ ℝ^r` is the divisor `∑ₖ xₖ Pₖ`, and `B` is the point
`(coeff_{P₁} B, …, coeff_{P_r} B)`. The prime divisor `T` with `ψ_* S = T` is given together with
the normality of its reduced subscheme `T.idealSheaf.subscheme`.

In [BCHM], `Ψ(B'')` is the different of `ψ_*(A + B'')` with respect to the forms `(σ, ρ)`
transported to `Z` and `T`. Since `ρ` is the residue of `σ` along `T` and `Z` is `ℚ`-factorial,
the form-dependent different equals the form-independent different `Diff_T(ψ_*(A + B''))`
(`Mori.RDivisor.IsFormIndependentDifferent`), whose existence for every `B'' ∈ 𝒞` is part of the
conclusion of `exists_isRationalPolytope_isKawamataLogTerminal_isRelativelyNef`. [BCHM] also takes
`K_T = div_T(ρ)`, whereas Kawamata log terminality and nefness are asserted for every canonical
divisor `K_T` of `T`, since canonical divisors of a complex variety are linearly equivalent and
neither property sees a principal divisor.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing), proof of Lemma 5.2,
  with Lemma 3.7.4 and Theorem 3.11.1
-/

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

section Euclid

open MMP.Fourfold (ratAffineForm)

private theorem ratAffineForm_single {r : ℕ} (k : Fin r) (q c : ℚ) (x : Fin r → ℝ) :
    ratAffineForm ((Pi.single k q : Fin r → ℚ), c) x = (q : ℝ) * x k + c := by
  classical
  unfold ratAffineForm
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ k) h

private theorem isRationalPolyhedron_inter {r : ℕ} {A B : Set (Fin r → ℝ)}
    (hA : MMP.IsRationalPolyhedron A) (hB : MMP.IsRationalPolyhedron B) :
    MMP.IsRationalPolyhedron (A ∩ B) := by
  classical
  obtain ⟨E₁, I₁, rfl⟩ := hA
  obtain ⟨E₂, I₂, rfl⟩ := hB
  refine ⟨E₁ ∪ E₂, I₁ ∪ I₂, ?_⟩
  ext x
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_union]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun f hf => hf.elim (h1 f) (h3 f), fun f hf => hf.elim (h2 f) (h4 f)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun f hf => h1 f (Or.inl hf), fun f hf => h2 f (Or.inl hf)⟩,
      fun f hf => h1 f (Or.inr hf), fun f hf => h2 f (Or.inr hf)⟩

/-- A box with rational corners is a rational polyhedron. -/
private theorem isRationalPolyhedron_box {r : ℕ} (a c : Fin r → ℚ) :
    MMP.IsRationalPolyhedron {x : Fin r → ℝ | ∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)} := by
  classical
  refine ⟨∅, Finset.univ.image
    (fun k => (((Pi.single k 1 : Fin r → ℚ), -a k) : (Fin r → ℚ) × ℚ)) ∪
    Finset.univ.image (fun k => (((Pi.single k (-1) : Fin r → ℚ), c k) : (Fin r → ℚ) × ℚ)), ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Finset.notMem_empty, false_imp_iff, implies_true, true_and,
    Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h f hf
    rcases hf with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have := (h k).1
      rw [ratAffineForm_single]
      push_cast
      linarith
    · have := (h k).2
      rw [ratAffineForm_single]
      push_cast
      linarith
  · intro h k
    constructor
    · have := h _ (Or.inl ⟨k, rfl⟩)
      rw [ratAffineForm_single] at this
      push_cast at this
      linarith
    · have := h _ (Or.inr ⟨k, rfl⟩)
      rw [ratAffineForm_single] at this
      push_cast at this
      linarith

/-- Pre-image of a rational polyhedron under a rational affine map. -/
private theorem isRationalPolyhedron_preimage {r s : ℕ} (u : Fin s → ℚ) (v : Fin s → Fin r → ℚ)
    {N : Set (Fin s → ℝ)} (hN : MMP.IsRationalPolyhedron N) :
    MMP.IsRationalPolyhedron
      {x : Fin r → ℝ | (fun j => (u j : ℝ) + ∑ k, (v j k : ℝ) * x k) ∈ N} := by
  classical
  obtain ⟨E, I, rfl⟩ := hN
  let comp : (Fin s → ℚ) × ℚ → (Fin r → ℚ) × ℚ := fun f =>
    (fun k => ∑ j, f.1 j * v j k, ∑ j, f.1 j * u j + f.2)
  have hcomp : ∀ f x, ratAffineForm (comp f) x =
      ratAffineForm f (fun j => (u j : ℝ) + ∑ k, (v j k : ℝ) * x k) := by
    intro f x
    simp only [ratAffineForm, comp]
    push_cast
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul, mul_assoc]
    ring
  refine ⟨E.image comp, I.image comp, ?_⟩
  ext x
  simp only [Set.mem_setOf_eq, Finset.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rintro _ ⟨f, hf, rfl⟩; rw [hcomp]; exact h1 f hf,
      by rintro _ ⟨f, hf, rfl⟩; rw [hcomp]; exact h2 f hf⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf => by rw [← hcomp]; exact h1 _ ⟨f, hf, rfl⟩,
      fun f hf => by rw [← hcomp]; exact h2 _ ⟨f, hf, rfl⟩⟩

/-- The pre-image of a rational polytope of divisors under a rational affine map into the divisors
is a rational polyhedron. -/
private theorem isRationalPolyhedron_preimage_divisor {r : ℕ} {P : Type*} (u : P →₀ ℝ)
    (hu : ∀ Γ, ∃ q : ℚ, u Γ = q) (l : Fin r → P →₀ ℝ) (hl : ∀ k Γ, ∃ q : ℚ, l k Γ = q)
    {N : Set (P →₀ ℝ)}
    (hN : ∃ (s : ℕ) (E : Fin s → P), Function.Injective E ∧
      (∀ D ∈ N, ∀ Γ, D Γ ≠ 0 → Γ ∈ Set.range E) ∧
      MMP.IsRationalPolytope ((fun D : P →₀ ℝ => fun i => D (E i)) '' N)) :
    MMP.IsRationalPolyhedron {x : Fin r → ℝ | u + ∑ k, x k • l k ∈ N} := by
  classical
  obtain ⟨s, E, hEinj, hsupp, ⟨E', I', hpoly⟩, -⟩ := hN
  choose qu hqu using hu
  choose ql hql using hl
  set F : Finset P := u.support ∪ Finset.univ.biUnion (fun k => (l k).support) with hF
  set Fx : Finset P := F.filter (fun Γ => Γ ∉ Set.range E) with hFx
  have hβ : ∀ (x : Fin r → ℝ) Γ, (u + ∑ k, x k • l k) Γ = (qu Γ : ℝ) + ∑ k, (ql k Γ : ℝ) * x k := by
    intro x Γ
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul,
      hqu, hql]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hP1 : MMP.IsRationalPolyhedron {x : Fin r → ℝ | (fun j : Fin s => ((qu (E j) : ℚ) : ℝ) +
      ∑ k, ((ql k (E j) : ℚ) : ℝ) * x k) ∈
      ((fun D : P →₀ ℝ => fun i => D (E i)) '' N)} :=
    isRationalPolyhedron_preimage (fun j => qu (E j)) (fun j k => ql k (E j)) ⟨E', I', hpoly⟩
  have hP2 : MMP.IsRationalPolyhedron {x : Fin r → ℝ | ∀ Γ ∈ Fx,
      ratAffineForm (((fun k => ql k Γ : Fin r → ℚ), qu Γ) : (Fin r → ℚ) × ℚ) x = 0} := by
    refine ⟨Fx.image (fun Γ => (((fun k => ql k Γ : Fin r → ℚ), qu Γ) : (Fin r → ℚ) × ℚ)), ∅, ?_⟩
    ext x
    simp [Finset.mem_image]
  have hset : {x : Fin r → ℝ | u + ∑ k, x k • l k ∈ N} =
      {x : Fin r → ℝ | (fun j : Fin s => ((qu (E j) : ℚ) : ℝ) +
        ∑ k, ((ql k (E j) : ℚ) : ℝ) * x k) ∈
        ((fun D : P →₀ ℝ => fun i => D (E i)) '' N)} ∩
      {x : Fin r → ℝ | ∀ Γ ∈ Fx,
        ratAffineForm (((fun k => ql k Γ : Fin r → ℚ), qu Γ) : (Fin r → ℚ) × ℚ) x = 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    have hform : ∀ Γ, ratAffineForm (((fun k => ql k Γ : Fin r → ℚ), qu Γ) : (Fin r → ℚ) × ℚ) x =
        (u + ∑ k, x k • l k) Γ := by
      intro Γ
      rw [hβ]
      simp only [ratAffineForm]
      ring
    constructor
    · intro h
      refine ⟨⟨_, h, ?_⟩, fun Γ hΓ => ?_⟩
      · funext j
        simp [hβ]
      · rw [hform]
        by_contra hne
        exact (Finset.mem_filter.1 hΓ).2 (hsupp _ h Γ hne)
    · rintro ⟨⟨D, hD, hDy⟩, h2⟩
      have : u + ∑ k, x k • l k = D := by
        ext Γ
        by_cases hΓ : Γ ∈ Set.range E
        · obtain ⟨j, rfl⟩ := hΓ
          have := congrFun hDy j
          simp only at this
          rw [this, hβ]
        · have hD0 : D Γ = 0 := by
            by_contra hne
            exact hΓ (hsupp D hD Γ hne)
          rw [hD0]
          by_cases hΓF : Γ ∈ F
          · rw [← hform]
            exact h2 Γ (Finset.mem_filter.2 ⟨hΓF, hΓ⟩)
          · have hu0 : u Γ = 0 := by
              by_contra hne
              exact hΓF (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hne))
            have hl0 : ∀ k, l k Γ = 0 := by
              intro k
              by_contra hne
              exact hΓF (Finset.mem_union_right _ (Finset.mem_biUnion.2
                ⟨k, Finset.mem_univ _, Finsupp.mem_support_iff.2 hne⟩))
            simp [hu0, hl0]
      rw [this]
      exact hD
  rw [hset]
  exact isRationalPolyhedron_inter hP1 hP2

/-- The points of a box are convex combinations of its corners. -/
private theorem box_subset_convexHull_corners {r : ℕ} (a c : Fin r → ℝ) (hac : ∀ k, a k ≤ c k) :
    {x : Fin r → ℝ | ∀ k, a k ≤ x k ∧ x k ≤ c k} ⊆
      convexHull ℝ (Set.range (fun ε : Fin r → Bool => fun k => if ε k then c k else a k)) := by
  classical
  intro x hx
  have h1 : x ∈ convexHull ℝ ((Set.univ : Set (Fin r)).pi (fun k => ({a k, c k} : Set ℝ))) := by
    refine mem_convexHull_pi fun k _ => ?_
    rw [convexHull_pair, segment_eq_Icc (hac k)]
    exact hx k
  refine convexHull_mono ?_ h1
  intro y hy
  refine ⟨fun k => decide (y k = c k), funext fun k => ?_⟩
  have h := hy k (Set.mem_univ k)
  rw [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  by_cases hc : y k = c k
  · simp [hc]
  · have : y k = a k := h.resolve_right hc
    show (if decide (y k = c k) = true then c k else a k) = y k
    rw [if_neg (by simpa using hc)]
    exact this.symm

end Euclid

section Pencil

variable {T : Scheme.{0}} {sT : T ⟶ Spec (.of ℂ)} [IsIntegral T] [IsLocallyNoetherian T]
  [IsNormal T] [CompactSpace T] [LocallyOfFiniteType sT]

/-- The affine family `x ↦ Λ + C + ∑ xₖ Lₖ`. -/
private noncomputable abbrev pencil {r : ℕ} (Λ C : QDivisor T) (L : Fin r → QDivisor T)
    (x : Fin r → ℝ) : RDivisor T :=
  QDivisor.toRDivisor Λ + QDivisor.toRDivisor C + ∑ k, x k • QDivisor.toRDivisor (L k)

private theorem isCartierCombination_add_aux {D D' : RDivisor T} (h : IsCartierCombination D)
    (h' : IsCartierCombination D') : IsCartierCombination (D + D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r r', Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]
    simp

private theorem isCartierCombination_zero_aux : IsCartierCombination (0 : RDivisor T) :=
  ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp⟩

private theorem isCartierCombination_sum_aux {ι : Type*} (s : Finset ι) (D : ι → RDivisor T)
    (h : ∀ i ∈ s, IsCartierCombination (D i)) : IsCartierCombination (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCartierCombination_zero_aux
  | insert u s hu ih =>
    rw [Finset.sum_insert hu]
    exact isCartierCombination_add_aux (h u (Finset.mem_insert_self u s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem exists_rat_box {r : ℕ} (x₀ : Fin r → ℝ) (hx₀ : ∀ k, 0 < x₀ k) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ a c : Fin r → ℚ, ∀ k, max 0 (x₀ k - δ) < a k ∧ (a k : ℝ) < x₀ k ∧ x₀ k < c k ∧
      (c k : ℝ) < x₀ k + δ := by
  have h1 : ∀ k, ∃ q : ℚ, max 0 (x₀ k - δ) < q ∧ (q : ℝ) < x₀ k := fun k =>
    exists_rat_btwn (max_lt (hx₀ k) (by linarith))
  have h2 : ∀ k, ∃ q : ℚ, x₀ k < q ∧ (q : ℝ) < x₀ k + δ := fun k => exists_rat_btwn (by linarith)
  choose a ha using h1
  choose c hc using h2
  exact ⟨a, c, fun k => ⟨(ha k).1, (ha k).2, (hc k).1, (hc k).2⟩⟩

/-- Klt-ness on a box around `x₀`. -/
private theorem pencil_klt_of_box {n : ℕ} {K : Divisor T} {r : ℕ} (Λ C : QDivisor T)
    (L : Fin r → QDivisor T) (hΛ : 0 ≤ QDivisor.toRDivisor Λ) (hC : 0 ≤ QDivisor.toRDivisor C)
    (hL : ∀ k, 0 ≤ QDivisor.toRDivisor (L k))
    (hcart : ∀ x : Fin r → ℝ, IsCartierCombination (Divisor.toRDivisor K + pencil Λ C L x))
    (hLc : ∀ k, IsCartierCombination (QDivisor.toRDivisor (L k)))
    {x₀ : Fin r → ℝ} (hklt : IsKawamataLogTerminal sT n K (pencil Λ C L x₀)) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ x : Fin r → ℝ, (∀ k, 0 ≤ x k) → (∀ k, x k - x₀ k ≤ t₀) →
      IsKawamataLogTerminal sT n K (pencil Λ C L x) := by
  classical
  have hG0 : 0 ≤ ∑ k, QDivisor.toRDivisor (L k) := Finset.sum_nonneg fun k _ => hL k
  have hGc : IsCartierCombination (∑ k, QDivisor.toRDivisor (L k)) :=
    isCartierCombination_sum_aux _ _ fun k _ => hLc k
  obtain ⟨t₀, ht₀, hkltt⟩ :=
    IsKawamataLogTerminal.exists_pos_forall_isKawamataLogTerminal_add_smul hklt
      (DivisorWithCoeffs.isEffective_iff_nonneg.2 hG0) hGc
  refine ⟨t₀, ht₀, fun x hx hxt => ?_⟩
  refine IsKawamataLogTerminal.of_le (hkltt t₀ ⟨ht₀.le, le_rfl⟩) ?_ ?_ (hcart x)
  · intro Γ
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
    have h1 := hΛ Γ
    have h2 := hC Γ
    have h3 : 0 ≤ ∑ k, x k * (QDivisor.toRDivisor (L k)) Γ :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hx k) (hL k Γ)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h1 h2
    simpa using add_nonneg (add_nonneg h1 h2) h3
  · intro Γ
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply, smul_eq_mul]
    have : ∑ k, x k * (QDivisor.toRDivisor (L k)) Γ ≤
        ∑ k, x₀ k * (QDivisor.toRDivisor (L k)) Γ +
          t₀ * ∑ k, (QDivisor.toRDivisor (L k)) Γ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have := mul_le_mul_of_nonneg_right (hxt k) (hL k Γ)
      nlinarith [this, hL k Γ]
    linarith

private noncomputable def pencilLin {r : ℕ} (L : Fin r → QDivisor T) :
    (Fin r → ℝ) →ₗ[ℝ] RDivisor T where
  toFun x := ∑ k, x k • QDivisor.toRDivisor (L k)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [smul_smul, Finset.smul_sum]

private noncomputable def pencilAff {r : ℕ} (Λ C : QDivisor T) (L : Fin r → QDivisor T) :
    (Fin r → ℝ) →ᵃ[ℝ] RDivisor T where
  toFun := pencil Λ C L
  linear := pencilLin L
  map_vadd' p v := by
    simp only [pencil, pencilLin, LinearMap.coe_mk, AddHom.coe_mk, vadd_eq_add, Pi.add_apply,
      add_smul, Finset.sum_add_distrib]
    abel

private theorem pencilLin_apply {r : ℕ} (L : Fin r → QDivisor T) (x : Fin r → ℝ) :
    pencilLin L x = ∑ k, x k • QDivisor.toRDivisor (L k) := rfl

/-- A klt pair has no non-klt centre. -/
private theorem not_isNonKltCentre_of_klt {n : ℕ} {K : Divisor T} {D : RDivisor T}
    (h : IsKawamataLogTerminal sT n K D) (Z : Set T) : ¬ IsNonKltCentre sT D Z := by
  rintro ⟨-, F, n', K', b, -, hb, hb0⟩
  have hb' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor
    h.2.1 h.2.2.1 hb
  exact absurd (h.2.2.2 F.valuation
    (MMP.Flips.ProperDivisorOver.hasNonemptyCenter F) b hb')
    (not_lt.2 hb0)

private theorem isLogCanonical_of_klt {n : ℕ} {K : Divisor T} {D : RDivisor T}
    (h : IsKawamataLogTerminal sT n K D) : IsLogCanonical sT n K D :=
  ⟨h.1, h.2.1, h.2.2.1, fun F hF a ha => by
    have := h.2.2.2 F hF (1 + a) ⟨a, ha, rfl⟩
    linarith⟩

private theorem toRDivisor_smul_toQDivisor' (c : ℚ) (H : Divisor T) :
    QDivisor.toRDivisor (c • Divisor.toQDivisor H) = (c : ℝ) • Divisor.toRDivisor H := by
  ext P
  change (((c • Divisor.toQDivisor H).coeff P : ℚ) : ℝ) = (c : ℝ) * ((H.coeff P : ℤ) : ℝ)
  rw [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, smul_eq_mul]
  push_cast
  ring

private theorem nonneg_smul_toQDivisor' {c : ℚ} (hc : 0 ≤ c) {H : Divisor T}
    (hH : H.IsEffective) : 0 ≤ c • Divisor.toQDivisor H := by
  have := DivisorWithCoeffs.isEffective_iff_nonneg.1 hH
  intro P
  have h1 : (0 : ℤ) ≤ H P := this P
  change (0 : ℚ) ≤ c * ((H P : ℤ) : ℚ)
  have : (0 : ℚ) ≤ ((H P : ℤ) : ℚ) := by exact_mod_cast h1
  positivity

private theorem isRelativelyAmple_smul_toQDivisor' {U : Scheme.{0}} {π : T ⟶ U} {c : ℚ}
    (hc : 0 < c) {H : Divisor T} (h : IsRelativelyAmpleCartier π H) :
    IsRelativelyAmple π (QDivisor.toRDivisor (c • Divisor.toQDivisor H)) := by
  refine ⟨1, fun _ => (c : ℝ), fun _ => H, le_rfl, fun _ => Rat.cast_pos.2 hc,
    fun _ => h, ?_⟩
  rw [toRDivisor_smul_toQDivisor']
  simp

private theorem exists_qDivisor_of_rat {R : RDivisor T} (h : ∀ Γ, ∃ q : ℚ, R Γ = q) :
    ∃ Q : QDivisor T, QDivisor.toRDivisor Q = R := by
  classical
  choose q hq using h
  refine ⟨Finsupp.onFinset R.support q fun Γ hΓ => ?_, ?_⟩
  · refine Finsupp.mem_support_iff.2 ?_
    rw [hq Γ]
    exact_mod_cast hΓ
  · ext Γ
    rw [QDivisor.coeff_toRDivisor]
    show (((Finsupp.onFinset R.support q _) Γ : ℚ) : ℝ) = R Γ
    rw [Finsupp.onFinset_apply, hq]

private theorem isProjectiveVariety_spec :
    Mori.IsProjectiveVariety ℂ (𝟙 (Spec (.of ℂ))) := by
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed ℂ
  rw [Mori.isProjectiveVariety_iff]
  refine ⟨{ }, ?_⟩
  exact isProjectiveMorphism_of_isProjective _ (Stacks.Ample.unitModule (Spec (.of ℂ)))
    (Stacks.Ample.isAmple_unitModule_of_isAffine (Spec (.of ℂ)))
    (Stacks.FiniteMorphismProjective.isProjective_of_isFinite_of_isAffine
      (𝟙 (Spec (.of ℂ))))

/-- The ample part of the pencil. -/
private theorem exists_ample_pencil
    (hT : Mori.IsProjectiveVariety ℂ sT) {n : ℕ} {K : Divisor T} {r : ℕ}
    (Λ C : QDivisor T) (L : Fin r → QDivisor T)
    (hΛ : 0 ≤ QDivisor.toRDivisor Λ) (hC : 0 ≤ QDivisor.toRDivisor C)
    (hL : ∀ k, 0 ≤ QDivisor.toRDivisor (L k))
    (hCbig : RDivisor.IsBigOver sT (QDivisor.toRDivisor C))
    (a c : Fin r → ℚ) (ha : ∀ k, 0 ≤ (a k : ℝ)) (hac : ∀ k, a k ≤ c k)
    (hklt : ∀ x : Fin r → ℝ, (∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)) →
      IsKawamataLogTerminal sT n K (pencil Λ C L x)) :
    ∃ (A' Θq : QDivisor T), A'.IsEffective ∧ A'.IsQCartier ∧
      IsRelativelyAmple sT (QDivisor.toRDivisor A') ∧
      RDivisor.RLinearlyEquivalentOver sT (QDivisor.toRDivisor Θq) 0 ∧
      ∀ x : Fin r → ℝ, (∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)) →
        pencil Λ C L x + QDivisor.toRDivisor Θq ∈
          logCanonicalBoundaries sT n K (QDivisor.toRDivisor A')
            (Set.range fun t : Fin r → ℝ =>
              QDivisor.toRDivisor (Λ + C + Θq - A') + ∑ k, t k • QDivisor.toRDivisor (L k)) := by
  classical
  have hTv : Mori.IsVariety ℂ sT := hT.toIsVariety
  haveI : QuasiCompact sT := hTv.toQuasiCompact
  let v : (Fin r → Bool) → (Fin r → ℝ) := fun ε k => if ε k then (c k : ℝ) else (a k : ℝ)
  have hv : ∀ ε k, (a k : ℝ) ≤ v ε k ∧ v ε k ≤ (c k : ℝ) := by
    intro ε k
    have := hac k
    have h' : (a k : ℝ) ≤ c k := by exact_mod_cast this
    by_cases h : ε k <;> simp [v, h, h']
  let Δ : (Fin r → Bool) → RDivisor T := fun ε => pencil Λ C L (v ε)
  let V : AffineSubspace ℝ (RDivisor T) :=
    AffineSubspace.mk' (QDivisor.toRDivisor Λ) (LinearMap.range (pencilLin L))
  haveI : FiniteDimensional ℝ V.direction := by
    rw [AffineSubspace.direction_mk']
    infer_instance
  have hΔmem : ∀ ε, Δ ε ∈ logCanonicalBoundaries sT n K (QDivisor.toRDivisor C)
      (V : Set (RDivisor T)) := by
    intro ε
    have hk := hklt (v ε) (hv ε)
    refine ⟨Set.mem_vadd_set.2 ⟨QDivisor.toRDivisor Λ + pencilLin L (v ε), ⟨?_, ?_⟩, ?_⟩,
      ⟨hk.1.isNormalVariety, fun E => (hk.1.isBoundary E).1, n, K, hk.2.1, hk.2.2.1⟩,
      isLogCanonical_of_klt hk⟩
    · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
      exact ⟨v ε, rfl⟩
    · refine DivisorWithCoeffs.isEffective_iff_nonneg.2 (add_nonneg hΛ ?_)
      rw [pencilLin_apply]
      refine Finset.sum_nonneg fun k _ => ?_
      have : 0 ≤ v ε k := (ha k).trans (hv ε k).1
      intro Γ
      simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
      exact mul_nonneg this (hL k Γ)
    · rw [vadd_eq_add, pencilLin_apply]
      simp only [Δ, pencil]
      abel
  have himg : (pencilAff Λ C L) '' convexHull ℝ (Set.range v) = convexHull ℝ (Set.range Δ) := by
    rw [AffineMap.image_convexHull, ← Set.range_comp]
    rfl
  have hhull : ∀ x : Fin r → ℝ, (∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)) →
      pencil Λ C L x ∈ convexHull ℝ (Set.range Δ) := by
    intro x hx
    have h1 : x ∈ convexHull ℝ (Set.range v) :=
      box_subset_convexHull_corners (fun k => (a k : ℝ)) (fun k => (c k : ℝ))
        (fun k => by exact_mod_cast hac k) hx
    have h3 : pencilAff Λ C L x ∈ (pencilAff Λ C L) '' convexHull ℝ (Set.range v) :=
      ⟨x, h1, rfl⟩
    rw [himg] at h3
    exact h3
  have hhull' : ∀ Θ ∈ convexHull ℝ (Set.range Δ), ∃ x : Fin r → ℝ,
      (∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)) ∧ Θ = pencil Λ C L x := by
    intro Θ hΘ
    rw [← himg] at hΘ
    obtain ⟨x, hx, rfl⟩ := hΘ
    refine ⟨x, ?_, rfl⟩
    have hconv : Convex ℝ {x : Fin r → ℝ | ∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)} := by
      have : {x : Fin r → ℝ | ∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)} =
          (Set.univ : Set (Fin r)).pi (fun k => Set.Icc (a k : ℝ) (c k : ℝ)) := by
        ext y; simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc]
      rw [this]
      exact convex_pi fun k _ => convex_Icc _ _
    exact convexHull_min (by rintro y ⟨ε, rfl⟩; exact hv ε) hconv hx
  have hZ : ∀ Θ ∈ convexHull ℝ (Set.range Δ), ∀ Z : Set T, IsNonKltCentre sT Θ Z →
      ¬ Z ⊆ (RDivisor.augmentedBaseLocusOver sT (QDivisor.toRDivisor C) : Set T) := by
    intro Θ hΘ Z hZ'
    obtain ⟨x, hx, rfl⟩ := hhull' Θ hΘ
    exact absurd hZ' (not_isNonKltCentre_of_klt (hklt x hx) Z)
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed ℂ
  obtain ⟨A'', V', Θ, hgen, -, hΘR, hΘQ, hmain⟩ :=
    exists_isGeneralAmpleDivisor_add_mem_logCanonicalBoundaries hT isProjectiveVariety_spec
      (π := sT) (Category.comp_id _) V (A := QDivisor.toRDivisor C) hC hCbig Δ hΔmem hZ
      (J := Empty) (fun e => e.elim)
  obtain ⟨n₁, H₁, h2₁, heff₁, hamp₁, hAH₁, -⟩ := hgen
  have hA''form : A'' = ((n₁ () : ℚ)⁻¹) • Divisor.toQDivisor (H₁ ()) := hAH₁ ()
  have hn₁ : (0 : ℚ) < ((n₁ () : ℚ)⁻¹) := by
    have := h2₁ ()
    positivity
  have hA''eff : A''.IsEffective := by
    rw [hA''form]
    exact DivisorWithCoeffs.isEffective_iff_nonneg.2 (nonneg_smul_toQDivisor' hn₁.le (heff₁ ()))
  have hA''q : A''.IsQCartier := by
    rw [hA''form]
    exact MMP.Flips.QDivisor.IsQCartier.qsmul (QDivisor.isQCartier_toQDivisor (hamp₁ ()).1) _
  have hA''amp : IsRelativelyAmple sT (QDivisor.toRDivisor A'') := by
    rw [hA''form]
    exact isRelativelyAmple_smul_toQDivisor' hn₁ (hamp₁ ())
  have hΘrat : ∀ Γ, ∃ q : ℚ, Θ Γ = q := by
    obtain ⟨k, l, rr, φ, s, LL, hLL, e⟩ := hΘQ ⟨C, rfl⟩
    intro Γ
    have := congrArg (fun E : RDivisor T => E Γ) e
    simp only [sub_zero, Finsupp.add_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      smul_eq_mul] at this
    refine ⟨∑ i, rr i * (principalDivisor (φ i)).coeff Γ + ∑ j, s j * (LL j).coeff Γ, ?_⟩
    rw [this]
    push_cast
    rfl
  obtain ⟨Θq, hΘq⟩ := exists_qDivisor_of_rat hΘrat
  refine ⟨A'', Θq, hA''eff, hA''q, hA''amp, ?_, fun x hx => ?_⟩
  · rw [hΘq]; exact hΘR
  · have hmain' := hmain _ (hhull x hx)
    rw [← hΘq] at hmain'
    obtain ⟨⟨hmem, hlp, hlc⟩, -⟩ := hmain'
    obtain ⟨B, ⟨-, hBe⟩, hBeq⟩ := Set.mem_vadd_set.1 hmem
    refine ⟨Set.mem_vadd_set.2 ⟨B, ⟨?_, hBe⟩, hBeq⟩, hlp, hlc⟩
    refine ⟨x, ?_⟩
    rw [vadd_eq_add] at hBeq
    have : B = pencil Λ C L x + QDivisor.toRDivisor Θq - QDivisor.toRDivisor A'' := by
      rw [← hBeq]; abel
    rw [this]
    simp only [pencil, map_sub, map_add]
    abel

private theorem isRelativelyNef_of_rle {U : Scheme.{0}} {π : T ⟶ U} {D D' : RDivisor T}
    (h : RDivisor.RLinearlyEquivalentOver π D' D) (hD : IsRelativelyNef ℂ sT π D) :
    IsRelativelyNef ℂ sT π D' := by
  haveI : QuasiCompact sT := quasiCompact_of_compactSpace sT
  have hN := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ)
    (sX := sT) h
  have := hD.add (IsNumericallyTrivialOver.isRelativelyNef hN)
  rwa [add_sub_cancel] at this

private theorem rle_add_of_rle_zero {U : Scheme.{0}} {π : T ⟶ U} {D E : RDivisor T}
    (hE : RDivisor.RLinearlyEquivalentOver π E 0) :
    RDivisor.RLinearlyEquivalentOver π (D + E) D := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := hE
  exact ⟨k, l, r, φ, s, L, hL, by rw [add_sub_cancel_left]; simpa using e⟩

private theorem rle_of_rle_zero_add {U : Scheme.{0}} {π : T ⟶ U} {D E : RDivisor T}
    (hE : RDivisor.RLinearlyEquivalentOver π E 0) :
    RDivisor.RLinearlyEquivalentOver π D (D + E) := by
  obtain ⟨k, l, r, φ, s, L, hL, e⟩ := hE
  refine ⟨k, l, -r, φ, -s, L, hL, ?_⟩
  have e' : E = ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) +
      ∑ j, s j • Divisor.toRDivisor (L j) := by simpa using e
  rw [sub_add_cancel_left, e']
  simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

/-- **The rational polytope on the pencil.** For a pencil `x ↦ Λ + C + ∑ xₖ Lₖ` of `ℚ`-divisors
on a projective variety with `C` big, klt with nef adjoint at a positive point `x₀`, there is a
rational polytope around `x₀` of klt points with nef adjoint. -/
private theorem exists_isRationalPolytope_pencil
    (hT : Mori.IsProjectiveVariety ℂ sT) {n : ℕ} {K : Divisor T} {r : ℕ}
    (Λ C : QDivisor T) (L : Fin r → QDivisor T)
    (hΛ : 0 ≤ QDivisor.toRDivisor Λ) (hC : 0 ≤ QDivisor.toRDivisor C)
    (hL : ∀ k, 0 ≤ QDivisor.toRDivisor (L k))
    (hCbig : RDivisor.IsBigOver sT (QDivisor.toRDivisor C))
    (hcart : ∀ x : Fin r → ℝ, IsCartierCombination (Divisor.toRDivisor K + pencil Λ C L x))
    (hLc : ∀ k, IsCartierCombination (QDivisor.toRDivisor (L k)))
    {x₀ : Fin r → ℝ} (hx₀ : ∀ k, 0 < x₀ k)
    (hklt : IsKawamataLogTerminal sT n K (pencil Λ C L x₀))
    (hnef : IsRelativelyNef ℂ sT sT (Divisor.toRDivisor K + pencil Λ C L x₀))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒞 : Set (Fin r → ℝ), MMP.IsRationalPolytope 𝒞 ∧ x₀ ∈ 𝒞 ∧ ∀ x ∈ 𝒞,
      (∀ k, |x k - x₀ k| < ε) ∧ IsKawamataLogTerminal sT n K (pencil Λ C L x) ∧
        IsRelativelyNef ℂ sT sT (Divisor.toRDivisor K + pencil Λ C L x) := by
  classical
  obtain ⟨t₀, ht₀, hbox⟩ := pencil_klt_of_box Λ C L hΛ hC hL hcart hLc hklt
  obtain ⟨a, c, hac⟩ := exists_rat_box x₀ hx₀ (δ := min t₀ ε) (lt_min ht₀ hε)
  have hδt : min t₀ ε ≤ t₀ := min_le_left _ _
  have hδε : min t₀ ε ≤ ε := min_le_right _ _
  have hbox' : ∀ x : Fin r → ℝ, (∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)) →
      (∀ k, |x k - x₀ k| < ε) ∧ IsKawamataLogTerminal sT n K (pencil Λ C L x) := by
    intro x hx
    refine ⟨fun k => ?_, hbox x (fun k => ?_) (fun k => ?_)⟩
    · have h1 := (hac k).1
      have h2 := (hac k).2.2.2
      have h3 := (hx k).1
      have h4 := (hx k).2
      have h5 : x₀ k - min t₀ ε < a k := lt_of_le_of_lt (le_max_right _ _) h1
      rw [abs_lt]
      constructor <;> linarith
    · have h1 : 0 < (a k : ℝ) := lt_of_le_of_lt (le_max_left _ _) (hac k).1
      linarith [(hx k).1]
    · have := (hac k).2.2.2
      linarith [(hx k).2]
  have hx₀box : ∀ k, (a k : ℝ) ≤ x₀ k ∧ x₀ k ≤ (c k : ℝ) := fun k =>
    ⟨(hac k).2.1.le, (hac k).2.2.1.le⟩
  have hacle : ∀ k, a k ≤ c k := fun k => by
    have := (hac k).2.1
    have := (hac k).2.2.1
    exact_mod_cast (by linarith : (a k : ℝ) ≤ c k)
  obtain ⟨A', Θq, hAeff, hAq, hAamp, hΘR, hmem⟩ := exists_ample_pencil hT Λ C L hΛ hC hL hCbig
    a c (fun k => (lt_of_le_of_lt (le_max_left _ _) (hac k).1).le) hacle
    (fun x hx => (hbox' x hx).2)
  set V'' : Set (RDivisor T) := Set.range fun t : Fin r → ℝ =>
    QDivisor.toRDivisor (Λ + C + Θq - A') + ∑ k, t k • QDivisor.toRDivisor (L k) with hV''
  have hV''rat : RDivisor.IsRationalAffineSubspace V'' := ⟨r, Λ + C + Θq - A', L, rfl⟩
  haveI : IsNormal (Spec (.of ℂ)) := isNormal_spec_of_isIntegrallyClosed ℂ
  have hN := isRationalPolytope_nefBoundaries hT isProjectiveVariety_spec (π := sT)
    (Category.comp_id _) hV''rat hAeff hAq hAamp hklt
  set N := nefBoundaries sT n K sT (QDivisor.toRDivisor A') V'' with hNdef
  have hβ : ∀ x : Fin r → ℝ, QDivisor.toRDivisor (Λ + C + Θq) +
      ∑ k, x k • QDivisor.toRDivisor (L k) = pencil Λ C L x + QDivisor.toRDivisor Θq := by
    intro x
    simp only [pencil, map_add]
    abel
  have hpre : MMP.IsRationalPolyhedron {x : Fin r → ℝ | QDivisor.toRDivisor (Λ + C + Θq) +
      ∑ k, x k • QDivisor.toRDivisor (L k) ∈ N} := by
    refine isRationalPolyhedron_preimage_divisor _ (fun Γ => ⟨(Λ + C + Θq) Γ, rfl⟩) _
      (fun k Γ => ⟨(L k) Γ, rfl⟩) ?_
    obtain ⟨s, E, hEinj, hsupp, hpoly⟩ := hN
    exact ⟨s, E, hEinj, hsupp, hpoly⟩
  have hbd : Bornology.IsBounded {x : Fin r → ℝ | (∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)) ∧
      QDivisor.toRDivisor (Λ + C + Θq) + ∑ k, x k • QDivisor.toRDivisor (L k) ∈ N} := by
    refine (Metric.isBounded_Icc (fun k => (a k : ℝ)) (fun k => (c k : ℝ))).subset ?_
    intro x hx
    exact ⟨fun k => (hx.1 k).1, fun k => (hx.1 k).2⟩
  have hset : {x : Fin r → ℝ | (∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)) ∧
      QDivisor.toRDivisor (Λ + C + Θq) + ∑ k, x k • QDivisor.toRDivisor (L k) ∈ N} =
      {x : Fin r → ℝ | ∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)} ∩
      {x : Fin r → ℝ | QDivisor.toRDivisor (Λ + C + Θq) +
        ∑ k, x k • QDivisor.toRDivisor (L k) ∈ N} := rfl
  have hmemN : ∀ x : Fin r → ℝ, (∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)) →
      IsRelativelyNef ℂ sT sT (Divisor.toRDivisor K + pencil Λ C L x) →
      QDivisor.toRDivisor (Λ + C + Θq) + ∑ k, x k • QDivisor.toRDivisor (L k) ∈ N := by
    intro x hx hn
    rw [hβ]
    refine ⟨hmem x hx, ?_⟩
    have := isRelativelyNef_of_rle (π := sT)
      (rle_add_of_rle_zero (D := Divisor.toRDivisor K + pencil Λ C L x) hΘR) hn
    simpa only [add_assoc] using this
  refine ⟨_, ⟨?_, hbd⟩, ⟨hx₀box, hmemN x₀ hx₀box hnef⟩, ?_⟩
  · rw [hset]
    exact isRationalPolyhedron_inter (isRationalPolyhedron_box a c) hpre
  · rintro x ⟨hx, hxN⟩
    refine ⟨(hbox' x hx).1, (hbox' x hx).2, ?_⟩
    rw [hβ] at hxN
    have hn := hxN.2
    have := isRelativelyNef_of_rle (π := sT)
      (rle_of_rle_zero_add (D := Divisor.toRDivisor K + pencil Λ C L x) hΘR)
      (by simpa only [add_assoc] using hn)
    exact this

end Pencil

section Restr

private theorem toRDivisor_eq_mapCoeffs_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] (L : Divisor X) :
    Divisor.toRDivisor L = L.mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero := by
  ext E
  rw [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_mapCoeffs]

/-- A restriction is a real combination of Cartier divisors on the target. -/
private theorem isCartierCombination_of_isRestriction_target_aux {X S : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    {j : S ⟶ X} {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S}
    (h : D.IsRestriction j P G) : IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, -, hpb, hG⟩ := h
  exact ⟨m, r, L', fun j => (hpb j).snd.isCartier (hL j),
    by rw [hG]; simp only [toRDivisor_eq_mapCoeffs_aux]⟩

private theorem coeff_eq_zero_of_isRestriction_aux {X S : Scheme.{0}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian S] [IsNormal S]
    {j : S ⟶ X} {P : Mori.PrimeDivisor X} {D : RDivisor X} {G : RDivisor S}
    (h : D.IsRestriction j P G) : D.coeff P = 0 := by
  obtain ⟨m, r, L, L', -, h0, hD, -, -⟩ := h
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor,
    h0 i]
  simp

private theorem isRestriction_zero_aux {X S : Scheme.{0}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X} :
    (0 : RDivisor X).IsRestriction j P (0 : RDivisor S) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp,
    fun i => i.elim0, by simp⟩

/-- Restrictions are compatible with finite real linear combinations. -/
private theorem isRestriction_sum_smul_aux {X S : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X}
    {ι : Type*} (s : Finset ι) (E : ι → RDivisor X) (G : ι → RDivisor S) (a : ι → ℝ)
    (h : ∀ i ∈ s, (E i).IsRestriction j P (G i)) :
    (∑ i ∈ s, a i • E i).IsRestriction j P (∑ i ∈ s, a i • G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRestriction_zero_aux (j := j) (P := P)
  | insert u s hu ih =>
    rw [Finset.sum_insert hu, Finset.sum_insert hu]
    have := RDivisor.IsRestriction.smul_add_smul (h u (Finset.mem_insert_self u s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (a u) 1
    simpa using this

/-- A divisor with coefficient zero along `P` does not contain the image of a generic point of
`S` in its support. -/
private theorem map_componentGenericPoint_notMem_supp_aux {X S : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] {R : Type*} [Zero R] (j : S ⟶ X)
    {P : Mori.PrimeDivisor X} (hP' : j (genericPoint S) = P.genericPoint)
    {G : DivisorWithCoeffs R X} (hG : G.coeff P = 0) (Z : irreducibleComponents S) :
    j (componentGenericPoint S Z) ∉ G.supp := by
  rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint, hP']
  intro h
  obtain ⟨E, hE, hmem⟩ := DivisorWithCoeffs.mem_supp_iff.mp h
  obtain rfl := MMP.Intersection.primeDivisor_eq_of_genericPoint_mem_support hmem
  exact hE hG

/-- The pull-back of a `ℚ`-Cartier divisor with coefficient zero along `P` is its restriction. -/
private theorem isRestriction_toRDivisor_of_isPullback_aux {X S : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] (j : S ⟶ X) (P : Mori.PrimeDivisor X)
    {C : QDivisor X} (hC : C.IsQCartier) (hCP : C.coeff P = 0)
    {hB : ∀ Z : irreducibleComponents S, j (componentGenericPoint S Z) ∉ C.supp}
    {C' : QDivisor S} (h : C.IsPullback j hB C') :
    (QDivisor.toRDivisor C).IsRestriction j P (QDivisor.toRDivisor C') := by
  obtain ⟨m, hm, D, hD, hDc⟩ := hC.exists_pos
  obtain ⟨D', hD', hp⟩ := h m hm D hD hDc
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hDP : D.coeff P = 0 := by
    have := congrArg (fun G : QDivisor X => G.coeff P) hD
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul, hCP,
      mul_zero] at this
    exact_mod_cast this
  refine ⟨1, fun _ => 1 / (m : ℝ), fun _ => D, fun _ => D', fun _ => hDc, fun _ => hDP, ?_,
    fun _ => ⟨_, hp⟩, ?_⟩ <;> rw [Fin.sum_univ_one] <;> ext E
  · have := congrArg (fun G : QDivisor X => G.coeff E) hD
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D.coeff E : ℤ) : ℝ) = ((D.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp
  · have := congrArg (fun G : QDivisor S => G.coeff E) hD'
    simp only [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, zsmul_eq_mul,
      Int.cast_natCast] at this
    simp only [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toRDivisor,
      smul_eq_mul]
    rw [show ((D'.coeff E : ℤ) : ℝ) = ((D'.coeff E : ℚ) : ℝ) by push_cast; rfl, this]
    push_cast; field_simp

/-- A closed immersion from an integral scheme with image the prime divisor `P` sends the
generic point to that of `P`. -/
private theorem map_genericPoint_eq_of_range_aux {Z S : Scheme.{0}}
    [IsIntegral Z] [IsIntegral S] (j : S ⟶ Z) [IsClosedImmersion j] {P : Mori.PrimeDivisor Z}
    (hP : Set.range j.base = (P.support : Set Z)) : j (genericPoint S) = P.genericPoint := by
  have h1 := (genericPoint_spec S).image j.base.hom.continuous
  rw [Set.image_univ, j.isClosedEmbedding.isClosed_range.closure_eq, hP] at h1
  have h2 : IsGenericPoint P.genericPoint (P.support : Set Z) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isGenericPoint_closure
  exact h1.eq h2

/-- **A restriction of a `ℚ`-divisor is a `ℚ`-divisor.** On a `ℚ`-factorial variety `Z`, every
restriction to a normal prime divisor of the `ℝ`-divisor of a `ℚ`-divisor has rational
coefficients. -/
private theorem exists_qDivisor_of_isRestriction {Z S : Scheme.{0}}
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    {sZ : Z ⟶ Spec (.of ℂ)} (hQ : Fourfold.IsQFactorial sZ) (j : S ⟶ Z) [IsClosedImmersion j]
    {P : Mori.PrimeDivisor Z} (hP : Set.range j.base = (P.support : Set Z))
    {Dq : QDivisor Z} {G : RDivisor S} (hG : (QDivisor.toRDivisor Dq).IsRestriction j P G) :
    ∃ Gq : QDivisor S, QDivisor.toRDivisor Gq = G := by
  classical
  have hDP' : (QDivisor.toRDivisor Dq).coeff P = 0 := coeff_eq_zero_of_isRestriction_aux hG
  have hDP : Dq.coeff P = 0 := by
    rw [QDivisor.coeff_toRDivisor] at hDP'
    exact_mod_cast hDP'
  have hP' : j (genericPoint S) = P.genericPoint := map_genericPoint_eq_of_range_aux j hP
  have hgen := map_componentGenericPoint_notMem_supp_aux j hP' hDP
  have hCq := Fourfold.isQCartier_of_isQFactorial sZ hQ Dq
  have hpb := QDivisor.isPullback_pullback (f := j) hCq hgen
  have h1 := isRestriction_toRDivisor_of_isPullback_aux j P hCq hDP hpb
  have := (RDivisor.existsUnique_isRestriction j P hP _ (hQ.isCartierCombination _) hDP').unique
    hG h1
  exact ⟨_, this.symm⟩

section Package

variable {Z : Scheme.{0}} {sZ : Z ⟶ Spec (.of ℂ)} [IsIntegral Z] [IsLocallyNoetherian Z]
  [IsNormal Z] [CompactSpace Z] [LocallyOfFiniteType sZ] {T : Mori.PrimeDivisor Z}
  [IsNormal T.idealSheaf.subscheme] [IsLocallyNoetherian T.idealSheaf.subscheme]
  [CompactSpace T.idealSheaf.subscheme]

/-- **The restrictions to `T` on a `ℚ`-factorial `Z`.** For a residue pair `(σ, ρ)` along `T`,
the restrictions of `div σ + T`, of `P_A` and of finitely many `P_k` to `T` are `ℚ`-divisors, and
`Λ + C + ∑ xₖ Lₖ` is the different of `P_A + ∑ xₖ P_k`. -/
private theorem exists_restriction_package (hQ : Fourfold.IsQFactorial sZ)
    (hZn : IsNormalVariety ℂ sZ) {n : ℕ} (hnZ : topologicalKrullDim Z = ((n + 1 : ℕ) : WithBot ℕ∞))
    {σ : RationalTopForms sZ (n + 1)} {ρ : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n}
    (hσ : σ ≠ 0) (hρ : ρ ≠ 0) (hres : IsTopFormResidue sZ T.idealSheaf.subschemeι σ ρ)
    {r : ℕ} (PA : QDivisor Z) (Pk : Fin r → QDivisor Z)
    (hPA : (QDivisor.toRDivisor PA).coeff T = 0)
    (hPk : ∀ k, (QDivisor.toRDivisor (Pk k)).coeff T = 0) :
    ∃ (Λ C : QDivisor T.idealSheaf.subscheme) (L : Fin r → QDivisor T.idealSheaf.subscheme),
      (Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T 1).IsRestriction
        T.idealSheaf.subschemeι T (QDivisor.toRDivisor Λ +
          Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ)) ∧
      (QDivisor.toRDivisor PA).IsRestriction T.idealSheaf.subschemeι T (QDivisor.toRDivisor C) ∧
      (∀ k, (QDivisor.toRDivisor (Pk k)).IsRestriction T.idealSheaf.subschemeι T
        (QDivisor.toRDivisor (L k))) ∧
      (0 ≤ QDivisor.toRDivisor PA → 0 ≤ QDivisor.toRDivisor C) ∧
      (∀ k, 0 ≤ QDivisor.toRDivisor (Pk k) → 0 ≤ QDivisor.toRDivisor (L k)) ∧
      0 ≤ QDivisor.toRDivisor Λ ∧
      ∀ x : Fin r → ℝ, RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
        (QDivisor.toRDivisor PA + ∑ k, x k • QDivisor.toRDivisor (Pk k))
        (QDivisor.toRDivisor Λ + QDivisor.toRDivisor C +
          ∑ k, x k • QDivisor.toRDivisor (L k)) := by
  classical
  have hP : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Z) :=
    T.idealSheaf.range_subschemeι
  have hP' : T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme) = T.genericPoint :=
    map_genericPoint_eq_of_range_aux _ hP
  have hCC : ∀ E : RDivisor Z, IsCartierCombination E := fun E => hQ.isCartierCombination E
  have hneg1 := hres.coeff_formDivisor_eq_neg_one hP'
  have hΔ₀c : (Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T (1 : ℝ)).coeff T = 0 := by
    have hsingle : DivisorWithCoeffs.coeff (Finsupp.single T (1 : ℝ) : RDivisor Z) T = 1 := by
      rw [DivisorWithCoeffs.coeff_apply, Finsupp.single_eq_same]
    rw [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, hneg1, hsingle]
    norm_num
  obtain ⟨G₀, hG₀, -⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hP _
    (hCC _) hΔ₀c
  have hsingq : QDivisor.toRDivisor (Finsupp.single T (1 : ℚ)) = Finsupp.single T (1 : ℝ) := by
    refine DivisorWithCoeffs.ext' fun E => ?_
    rw [QDivisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_apply, DivisorWithCoeffs.coeff_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  have hΔ₀q : Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T (1 : ℝ) =
      QDivisor.toRDivisor (Divisor.toQDivisor (formDivisor sZ σ) +
        (Finsupp.single T (1 : ℚ) : QDivisor Z)) := by
    rw [map_add, QDivisor.toRDivisor_toQDivisor, hsingq]
  rw [hΔ₀q] at hG₀
  obtain ⟨Gq, hGq⟩ := exists_qDivisor_of_isRestriction hQ T.idealSheaf.subschemeι hP hG₀
  rw [← hΔ₀q] at hG₀
  set Λ : QDivisor T.idealSheaf.subscheme :=
    Gq - Divisor.toQDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ) with hΛdef
  have hΛ : QDivisor.toRDivisor Λ +
      Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ) = G₀ := by
    rw [hΛdef, map_sub, hGq, QDivisor.toRDivisor_toQDivisor, sub_add_cancel]
  rw [← hΛ] at hG₀
  have hΛdiff0 : RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n 0
      (QDivisor.toRDivisor Λ) := by
    have hD : RDivisor.IsDifferent sZ T.idealSheaf.subschemeι T σ ρ 0 (QDivisor.toRDivisor Λ) := by
      unfold RDivisor.IsDifferent
      rw [add_zero]
      exact hG₀
    refine (RDivisor.isDifferent_iff_isFormIndependentDifferent hZn hP hnZ hσ hρ hres
      (by simp) (hCC _) _).1 hD
  have hΛ0 : 0 ≤ QDivisor.toRDivisor Λ :=
    RDivisor.IsFormIndependentDifferent.nonneg hZn hP hnZ le_rfl (by simp) hΛdiff0
  obtain ⟨C₀, hC₀, -⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hP _
    (hCC (QDivisor.toRDivisor PA)) hPA
  obtain ⟨C, hC⟩ := exists_qDivisor_of_isRestriction hQ T.idealSheaf.subschemeι hP hC₀
  rw [← hC] at hC₀
  have hL := fun k => (RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hP _
    (hCC (QDivisor.toRDivisor (Pk k))) (hPk k)).exists
  choose L₀ hL₀ using hL
  have hLq := fun k => exists_qDivisor_of_isRestriction hQ T.idealSheaf.subschemeι hP (hL₀ k)
  choose L hL using hLq
  have hL₀' : ∀ k, (QDivisor.toRDivisor (Pk k)).IsRestriction T.idealSheaf.subschemeι T
      (QDivisor.toRDivisor (L k)) := fun k => by rw [hL k]; exact hL₀ k
  refine ⟨Λ, C, L, hG₀, hC₀, hL₀', fun h => ?_, fun k h => ?_, hΛ0, fun x => ?_⟩
  · exact RDivisor.IsRestriction.nonneg hQ hP h hC₀
  · exact RDivisor.IsRestriction.nonneg hQ hP h (hL₀' k)
  · have hsum := isRestriction_sum_smul_aux (j := T.idealSheaf.subschemeι) (P := T) Finset.univ
      (fun k => QDivisor.toRDivisor (Pk k)) (fun k => QDivisor.toRDivisor (L k)) x
      (fun k _ => hL₀' k)
    have hres_x := RDivisor.IsRestriction.smul_add_smul hC₀ hsum 1 1
    simp only [one_smul] at hres_x
    have := (RDivisor.IsFormIndependentDifferent.isFormIndependentDifferent_add_iff hP hΛdiff0
      hres_x (QDivisor.toRDivisor Λ + QDivisor.toRDivisor C +
        ∑ k, x k • QDivisor.toRDivisor (L k))).2 (by abel)
    rwa [zero_add] at this

/-- **Nefness of a restriction is insensitive to a principal divisor.** If `D_σ - D_nl` is a
principal divisor with coefficient `0` along `T`, and the restriction of `D_nl` is nef, then so is
the restriction of `D_σ`. -/
private theorem isRelativelyNef_of_isRestriction_of_sub_principal [IsSeparated sZ]
    [QuasiCompact sZ] (hQ : Fourfold.IsQFactorial sZ)
    {Dσ Dnl : RDivisor Z} (χ : (RationalFunctions Z)ˣ)
    (hD : Dσ = Dnl + Divisor.toRDivisor (principalDivisor χ))
    (hDσ : Dσ.coeff T = 0) (hDnl : Dnl.coeff T = 0)
    {Gσ Gnl : RDivisor T.idealSheaf.subscheme}
    (hGσ : Dσ.IsRestriction T.idealSheaf.subschemeι T Gσ)
    (hGnl : Dnl.IsRestriction T.idealSheaf.subschemeι T Gnl)
    (hnef : IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ) Gnl) :
    IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ) Gσ := by
  classical
  have hP : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Z) :=
    T.idealSheaf.range_subschemeι
  have hCC : ∀ E : RDivisor Z, IsCartierCombination E := fun E => hQ.isCartierCombination E
  set E : RDivisor Z := Divisor.toRDivisor (principalDivisor χ) with hE
  have hEc : E.coeff T = 0 := by
    have : Dσ.coeff T = Dnl.coeff T + E.coeff T := by
      rw [hD, DivisorWithCoeffs.coeff_add]
    rw [hDσ, hDnl] at this
    linarith
  obtain ⟨GE, hGE, huniq⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hP E
    (hCC _) hEc
  have hsum := RDivisor.IsRestriction.smul_add_smul hGnl hGE 1 1
  simp only [one_smul] at hsum
  rw [← hD] at hsum
  have hGσeq : Gσ = Gnl + GE := by
    obtain ⟨G', -, hu⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T hP Dσ
      (hCC _) hDσ
    exact (hu _ hGσ).trans (hu _ hsum).symm
  have hEnef : IsRelativelyNef ℂ sZ sZ E := by
    have hrle : RDivisor.RLinearlyEquivalentOver sZ E 0 :=
      ⟨1, 0, fun _ => 1, fun _ => χ, Fin.elim0, Fin.elim0, fun j => j.elim0, by simp [hE]⟩
    have hN := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := ℂ)
      (sX := sZ) hrle
    simpa using IsNumericallyTrivialOver.isRelativelyNef hN
  have hGEnef : IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ)
      (T.idealSheaf.subschemeι ≫ sZ) GE := by
    obtain ⟨m, r, L, L', hLc, -, hDe, hpb, hGe⟩ := hGE
    exact IsRCartierPullback.isRelativelyNef_of_isRelativelyNef rfl rfl
      ⟨m, r, L, L', hLc, hDe, hpb, hGe⟩ hEnef
  rw [hGσeq]
  haveI : QuasiCompact (T.idealSheaf.subschemeι ≫ sZ) := inferInstance
  exact hnef.add hGEnef

end Package

end Restr

section Psi

/-- The push-forward of divisors commutes with the change of coefficients. -/
private theorem transformDivisor_mapCoeffs_aux {X' Y' : Scheme.{0}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    Mori.RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Mori.RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{0}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single]
    rcases Mori.RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_q_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : QDivisor X') :
    Mori.RationalMap.transformDivisor φ (QDivisor.toRDivisor D) =
      QDivisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux _ φ D

private theorem transformDivisor_toRDivisor_z_aux {X' Y' : Scheme.{0}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (Mori.RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux _ φ D

private theorem toRDivisor_single_q_aux {Z : Scheme.{0}} (Q : Mori.PrimeDivisor Z) (r : ℚ) :
    QDivisor.toRDivisor (Finsupp.single Q r) = Finsupp.single Q (r : ℝ) := by
  rw [QDivisor.toRDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
  exact Finsupp.mapRange_single

/-- From `ψ_* (single S 1) = single T 1` one reads off `ψ_* S = T`. -/
private theorem transformPrimeDivisor_eq_some_of_single_aux {X Z : Scheme.{0}}
    {ψ : X.RationalMap Z} {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1) :
    Mori.RationalMap.transformPrimeDivisor ψ S = some T := by
  rcases h : Mori.RationalMap.transformPrimeDivisor ψ S with _ | T3
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_none h] at hT
    have := congrArg (fun F => F T) hT
    simp at this
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_some h] at hT
    have := Finsupp.single_left_injective (one_ne_zero (α := ℝ)) hT
    rw [this]

/-- The push-forward of divisors is linear: the boundary `ψ_*(A + ∑ xₖ Pₖ)`. -/
private theorem transformDivisor_pencil_aux {X Z : Scheme.{0}} (ψ : X.RationalMap Z)
    (A : QDivisor X) {r : ℕ} (P : Fin r → Mori.PrimeDivisor X) (x : Fin r → ℝ) :
    Mori.RationalMap.transformDivisor ψ (A.toRDivisor + ∑ k, Finsupp.single (P k) (x k)) =
      QDivisor.toRDivisor (Mori.RationalMap.transformDivisor ψ A) +
        ∑ k, x k • QDivisor.toRDivisor
          (Mori.RationalMap.transformDivisor ψ (Finsupp.single (P k) (1 : ℚ))) := by
  classical
  have hsm : ∀ (c : ℝ) (D : RDivisor X), Mori.RationalMap.transformDivisor ψ (c • D) =
      c • Mori.RationalMap.transformDivisor ψ D := fun c D =>
    (Mori.RationalMap.transformDivisorₗ ℝ ψ).map_smul c D
  have hsing : ∀ k, (Finsupp.single (P k) (x k) : RDivisor X) =
      x k • QDivisor.toRDivisor (Finsupp.single (P k) (1 : ℚ)) := by
    intro k
    rw [toRDivisor_single_q_aux, Finsupp.smul_single]
    simp
  rw [map_add, map_sum, transformDivisor_toRDivisor_q_aux]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsing, hsm, transformDivisor_toRDivisor_q_aux]

/-- `toRDivisor` is injective. -/
private theorem toRDivisor_injective_z_aux {X' : Scheme.{0}} {D D' : Divisor X'}
    (h : Divisor.toRDivisor D = Divisor.toRDivisor D') : D = D' := by
  refine Finsupp.ext fun P => ?_
  have h2 : ((D.coeff P : ℤ) : ℝ) = ((D'.coeff P : ℤ) : ℝ) := by
    have := congrArg (fun E : RDivisor X' => E.coeff P) h
    simpa only [Divisor.coeff_toRDivisor] using this
  exact Int.cast_injective h2

/-- **The push-forward of a canonical divisor.** For a common resolution `(W, p, q)` of a
birational contraction `φ : X ⤏ Y` of normal varieties, `φ_* K` is a canonical divisor of `Y` for
every canonical divisor `K` of `X`. -/
private theorem isCanonicalDivisor_transformDivisor_aux {X Y W U : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W]
    (hX : IsNormalVariety ℂ sX) (hY : IsNormalVariety ℂ sY) {π : X ⟶ U} {πY : Y ⟶ U}
    {φ : X.RationalMap Y} (hφ : BCHM.RationalMap.IsBirationalContractionOver π πY φ)
    {p : W ⟶ X} {q : W ⟶ Y}
    (hpq : IsCommonResolution sX sY φ p q) {n : ℕ} {K : Divisor X}
    (hK : K.IsCanonicalDivisor sX n) :
    Divisor.IsCanonicalDivisor sY n (Mori.RationalMap.transformDivisor φ K) := by
  haveI : IsProper p := hpq.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hpq.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hpq.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hpq.isBirationalMorphism_snd.isDominant
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hpq.isNormalVariety
  have hss : q ≫ sY = p ≫ sX := hpq.comp_eq_comp
  have hWq : IsNormalVariety ℂ (q ≫ sY) := by rw [hss]; exact hWp
  haveI : LocallyOfFiniteType (p ≫ sX) := hWp.1.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (q ≫ sY) := hWq.1.toLocallyOfFiniteType
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hdW : topologicalKrullDim W = n := by
    haveI := hX.1
    haveI := hWp.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
      hpq.isBirationalMorphism_fst).symm.trans hn
  have hnY : topologicalKrullDim Y = n := by
    haveI := hY.1
    haveI := hWq.1
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sY (q ≫ sY)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨K₀, hK₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety (p ≫ sX) hWp hdW
  obtain ⟨KY₀, hKY₀⟩ := MMP.Mori.exists_isCanonicalDivisor_of_isNormalVariety sY hY hnY
  obtain ⟨KW, hKW, hpKW⟩ := MMP.Fourfold.TerminalChainComparison.Main.exists_isCanonicalDivisor_transformDivisor_eq
    hX hWp hpq.isBirationalMorphism_fst hK hK₀
  have hKWq : KW.IsCanonicalDivisor (q ≫ sY) n := by rw [hss]; exact hKW
  have hcan := MMP.Fourfold.TerminalChainComparison.Main.isCanonicalDivisor_transformDivisor hY hWq
    hpq.isBirationalMorphism_snd hKY₀ hKWq
  have heq : Mori.RationalMap.transformDivisor φ K =
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap KW := by
    apply toRDivisor_injective_z_aux
    have h1 := hpq.transformDivisor_snd_eq hX hY hφ (Divisor.toRDivisor KW)
    rw [transformDivisor_toRDivisor_z_aux, transformDivisor_toRDivisor_z_aux, hpKW] at h1
    rw [h1, transformDivisor_toRDivisor_z_aux]
  rw [heq]
  exact hcan

/-- A divisor is the sum of its components. -/
private theorem eq_sum_single_of_range {X : Scheme.{0}} {r : ℕ} (B : RDivisor X)
    (P : Fin r → Mori.PrimeDivisor X) (hP : Function.Injective P)
    (hPB : Set.range P = (B.support : Set (Mori.PrimeDivisor X))) :
    B = ∑ k, Finsupp.single (P k) (B.coeff (P k)) := by
  classical
  refine Finsupp.ext fun Q => ?_
  rw [Finsupp.finset_sum_apply]
  by_cases hQ : Q ∈ Set.range P
  · obtain ⟨k, rfl⟩ := hQ
    rw [Finset.sum_eq_single k]
    · simp [DivisorWithCoeffs.coeff_apply]
    · intro j _ hj
      rw [Finsupp.single_apply, if_neg (fun h => hj (hP h))]
    · intro h; exact absurd (Finset.mem_univ k) h
  · have h0 : B Q = 0 := by
      by_contra hne
      exact hQ (hPB ▸ (Finsupp.mem_support_iff.2 hne : Q ∈ B.support))
    rw [h0]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finsupp.single_apply, if_neg]
    rintro rfl
    exact hQ ⟨j, rfl⟩

private theorem supNorm_lt_of_forall {X : Scheme.{0}} (v : RDivisor X) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ Q, |v.coeff Q| < ε) : DivisorWithCoeffs.supNorm v < ε := by
  unfold DivisorWithCoeffs.supNorm
  have h1 : (v.support.sup fun P => ‖v.coeff P‖₊) < ε.toNNReal := by
    rw [Finset.sup_lt_iff (by simpa using hε)]
    intro Q _
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hε.le]
    simpa using h Q
  have := NNReal.coe_lt_coe.2 h1
  rwa [Real.coe_toNNReal _ hε.le] at this

/-- The coefficients of `∑ yₖ Pₖ` are bounded by those of `y`. -/
private theorem abs_coeff_sum_single_lt {X : Scheme.{0}} {r : ℕ}
    (P : Fin r → Mori.PrimeDivisor X) (hP : Function.Injective P) (y : Fin r → ℝ) {ε : ℝ}
    (hε : 0 < ε) (hy : ∀ k, |y k| < ε) (Q : Mori.PrimeDivisor X) :
    |(∑ k, Finsupp.single (P k) (y k) : RDivisor X).coeff Q| < ε := by
  classical
  rw [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  by_cases hQ : Q ∈ Set.range P
  · obtain ⟨j, rfl⟩ := hQ
    rw [Finset.sum_eq_single j]
    · simpa using hy j
    · intro i _ hi
      rw [Finsupp.single_apply, if_neg (fun h => hi (hP h))]
    · intro h; exact absurd (Finset.mem_univ j) h
  · rw [Finset.sum_eq_zero]
    · simpa using hε
    · intro j _
      rw [Finsupp.single_apply, if_neg]
      rintro rfl
      exact hQ ⟨j, rfl⟩

end Psi

/-- **A rational polytope of nef klt boundaries on `T = ψ_* S`.** Let `D` be a plt datum for
`(X, S, B, A₀)` on a smooth projective complex variety `X` of dimension `n + 1` with canonical
divisor `K`, and `P₁, …, P_r` the components of `B`. Let `i` be a recurrent index and
`ψ : X ⤏ Z` a log terminal model of `K + S + A + B' + t H`, for `B'` supported on the components
of `B`, `t ≤ 1` and `‖B' - B‖ < α t`, which agrees with `φᵢ` near `S`; let `T = ψ_* S`, normal.
Then there is a rational polytope `𝒞 ⊆ ℝ^r` containing `B` such that for every `x ∈ 𝒞` the
divisor `B'' = ∑ₖ xₖ Pₖ` satisfies `‖B'' - B‖ < α`, the different `Θ = Diff_T(ψ_*(A + B''))`
exists, and for every canonical divisor `K_T` of `T` the pair `(T, Θ)` is klt and `K_T + Θ` is
nef. -/
@[mmp "lem_bnv_plt_polytope"]
public theorem exists_isRationalPolytope_isKawamataLogTerminal_isRelativelyNef
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X}
    {B : RDivisor X} {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀)
    {r : ℕ} {P : Fin r → Mori.PrimeDivisor X} (hP : Function.Injective P)
    (hPB : Set.range P = (B.support : Set (Mori.PrimeDivisor X)))
    {i : Fin D.l} (hi : D.IsRecurrent i) {B' : RDivisor X} {t : ℝ}
    (hB' : B'.support ⊆ B.support) (ht₁ : t ≤ 1)
    (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ)
    (hagree : ∃ (_ : Nonempty (D.Y i)) (_ : (D.φ i).IsDominant),
      RationalMap.AgreesNear (D.φ i) ψ (Finsupp.single S (1 : ℝ)))
    {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    [IsNormal T.idealSheaf.subscheme] :
    haveI := hψ.isQuasiProjectiveVariety_target.toIsVariety
    haveI := QuasiCompact.compactSpace_of_compactSpace sZ
    haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
    haveI : CompactSpace T.idealSheaf.subscheme :=
      T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
    ∃ 𝒞 : Set (Fin r → ℝ), MMP.IsRationalPolytope 𝒞 ∧ (fun k => B.coeff (P k)) ∈ 𝒞 ∧
      ∀ x ∈ 𝒞,
        DivisorWithCoeffs.supNorm ((∑ k, Finsupp.single (P k) (x k)) - B) < D.α ∧
        ∃ Θ : RDivisor T.idealSheaf.subscheme,
          RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
            (Mori.RationalMap.transformDivisor ψ
              (D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x k))) Θ ∧
          ∀ K_T : Divisor T.idealSheaf.subscheme,
            K_T.IsCanonicalDivisor (T.idealSheaf.subschemeι ≫ sZ) n →
            IsKawamataLogTerminal (T.idealSheaf.subschemeι ≫ sZ) n K_T Θ ∧
              IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ)
                (Divisor.toRDivisor K_T + Θ) := by
  classical
  have hZq := hψ.isQuasiProjectiveVariety_target
  have hZv : Mori.IsVariety ℂ sZ := hZq.toIsVariety
  haveI : IsIntegral Z := hZv.toIsIntegral
  haveI : QuasiCompact sZ := hZv.toQuasiCompact
  haveI : LocallyOfFiniteType sZ := hZv.toLocallyOfFiniteType
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI hlnT : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
  haveI hcT : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  have hψb : RationalMap.IsBirationalContractionOver sX sZ ψ :=
    hψ.isNegative.isBirationalContractionOver
  have hQ : Fourfold.IsQFactorial sZ := hψ.isQFactorial_target
  have hZn : IsNormalVariety ℂ sZ := ⟨hZv, inferInstance⟩
  haveI hXn : Mori.IsNormalVariety ℂ sX := ⟨inferInstance, inferInstance⟩
  have hrangeT : Set.range T.idealSheaf.subschemeι.base = (T.support : Set Z) :=
    T.idealSheaf.range_subschemeι
  have hgenT : T.idealSheaf.subschemeι (genericPoint T.idealSheaf.subscheme) = T.genericPoint :=
    map_genericPoint_eq_of_range_aux _ hrangeT
  have hTS := transformPrimeDivisor_eq_some_of_single_aux hT
  have hnX : topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) :=
    D.isCanonicalDivisor.topologicalKrullDim_eq
  have hnZ : topologicalKrullDim Z = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    obtain ⟨W, p, q, hpq, -⟩ := hψ.isNegative.exists_commonResolution
    haveI := hXn.1
    haveI := hpq.isNormalVariety.1
    have hWq : Mori.IsVariety ℂ (q ≫ sZ) := by
      rw [hpq.comp_eq_comp]; exact hpq.isNormalVariety.1
    haveI := hWq
    have hdW : topologicalKrullDim W = ((n + 1 : ℕ) : WithBot ℕ∞) :=
      (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sX (p ≫ sX)
        hpq.isBirationalMorphism_fst).symm.trans hnX
    haveI : Mori.IsVariety ℂ sZ := hZv
    exact (MMP.Intersection.topologicalKrullDim_eq_of_isBirationalMorphism sZ (q ≫ sZ)
      hpq.isBirationalMorphism_snd).trans hdW
  obtain ⟨σ, ρ, hσ, hρ, hres⟩ :=
    exists_isTopFormResidue sZ T.idealSheaf.subschemeι T hgenT hnZ
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin r → ℝ, ∀ k, x₀ k = B.coeff (P k) := ⟨_, fun _ => rfl⟩
  have hBeq : B = ∑ k, Finsupp.single (P k) (x₀ k) := by
    have := eq_sum_single_of_range B P hP hPB
    simp only [hx₀]
    exact this
  have hPmem : ∀ k, P k ∈ B.support := fun k => by
    have : P k ∈ Set.range P := Set.mem_range_self k
    rw [hPB] at this
    exact_mod_cast this
  have hx₀pos : ∀ k, 0 < x₀ k := fun k => by
    have h1 : B.coeff (P k) ≠ 0 := Finsupp.mem_support_iff.1 (hPmem k)
    have h2 : 0 ≤ B.coeff (P k) := D.nonneg (P k)
    rw [hx₀]
    exact lt_of_le_of_ne h2 (Ne.symm h1)
  have hPS : ∀ k, P k ≠ S := fun k h => by
    have h1 : B.coeff (P k) ≠ 0 := Finsupp.mem_support_iff.1 (hPmem k)
    rw [h] at h1
    exact h1 D.coeff_self
  have hA'S : D.A'.coeff S = 0 := by
    by_contra h
    exact (D.ne_and_coeff_eq_zero_of_coeff_A' S h).1 rfl
  have hAS : D.A.coeff S = 0 := by
    rw [D.A_eq, DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor, hA'S]
    simp
  have hcoeffT : ∀ M : RDivisor X, (Mori.RationalMap.transformDivisor ψ M).coeff T = M.coeff S :=
    fun M => BCHM.RationalMap.IsBirationalContractionOver.coeff_transformDivisor hXn.1 hZn hψb
      hTS M
  set PA : QDivisor Z := Mori.RationalMap.transformDivisor ψ D.A with hPAdef
  set Pk : Fin r → QDivisor Z := fun k =>
    Mori.RationalMap.transformDivisor ψ (Finsupp.single (P k) (1 : ℚ)) with hPkdef
  have hPA : (QDivisor.toRDivisor PA).coeff T = 0 := by
    rw [hPAdef, ← transformDivisor_toRDivisor_q_aux, hcoeffT, QDivisor.coeff_toRDivisor, hAS]
    simp
  have hPk : ∀ k, (QDivisor.toRDivisor (Pk k)).coeff T = 0 := fun k => by
    rw [hPkdef]
    simp only
    rw [← transformDivisor_toRDivisor_q_aux, hcoeffT, QDivisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, if_neg (hPS k)]
    simp
  have hA0 : 0 ≤ D.A := by
    intro Γ
    have h := D.coeff_A' Γ
    rw [D.A_eq]
    change (0 : ℚ) ≤ ((D.a : ℚ)⁻¹) * ((D.A'.coeff Γ : ℤ) : ℚ)
    rcases h with h | h <;> rw [h] <;> simp
  have hPAnn : 0 ≤ QDivisor.toRDivisor PA := by
    have h1 : 0 ≤ PA := Mori.RationalMap.transformDivisor_nonneg ψ hA0
    intro Γ
    have := h1 Γ
    change (0 : ℝ) ≤ ((PA Γ : ℚ) : ℝ)
    exact_mod_cast this
  have hPknn : ∀ k, 0 ≤ QDivisor.toRDivisor (Pk k) := fun k Γ => by
    have h1 : 0 ≤ Pk k := Mori.RationalMap.transformDivisor_nonneg ψ
      (Finsupp.single_nonneg.2 zero_le_one)
    have := h1 Γ
    change (0 : ℝ) ≤ ((Pk k Γ : ℚ) : ℝ)
    exact_mod_cast this
  obtain ⟨Λ, C, L, hG₀, hC, hL, hCnn, hLnn, hΛnn, hdiff⟩ :=
    exists_restriction_package hQ hZn hnZ hσ hρ hres PA Pk hPA hPk
  have hCnn' := hCnn hPAnn
  have hLnn' := fun k => hLnn k (hPknn k)
  have hPx : ∀ x : Fin r → ℝ, Mori.RationalMap.transformDivisor ψ
      (D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x k)) =
      QDivisor.toRDivisor PA + ∑ k, x k • QDivisor.toRDivisor (Pk k) := fun x =>
    transformDivisor_pencil_aux ψ D.A P x
  have hdiffx : ∀ x : Fin r → ℝ, RDivisor.IsFormIndependentDifferent sZ
      T.idealSheaf.subschemeι T n (Mori.RationalMap.transformDivisor ψ
        (D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x k))) (pencil Λ C L x) := fun x => by
    rw [hPx]; exact hdiff x
  have hres_x : ∀ x : Fin r → ℝ, ((Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T 1) +
      (QDivisor.toRDivisor PA + ∑ k, x k • QDivisor.toRDivisor (Pk k))).IsRestriction
        T.idealSheaf.subschemeι T ((QDivisor.toRDivisor Λ +
          Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ)) +
          (QDivisor.toRDivisor C + ∑ k, x k • QDivisor.toRDivisor (L k))) := by
    intro x
    have hsum := isRestriction_sum_smul_aux (j := T.idealSheaf.subschemeι) (P := T) Finset.univ
      (fun k => QDivisor.toRDivisor (Pk k)) (fun k => QDivisor.toRDivisor (L k)) x
      (fun k _ => hL k)
    have h2 := RDivisor.IsRestriction.smul_add_smul hC hsum 1 1
    have h3 := RDivisor.IsRestriction.smul_add_smul hG₀ h2 1 1
    simpa only [one_smul] using h3
  have hcartx : ∀ x : Fin r → ℝ, IsCartierCombination
      (Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ) + pencil Λ C L x) :=
    fun x => by
    have := isCartierCombination_of_isRestriction_target_aux (hres_x x)
    have e : Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ) +
        pencil Λ C L x = (QDivisor.toRDivisor Λ +
          Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ)) +
          (QDivisor.toRDivisor C + ∑ k, x k • QDivisor.toRDivisor (L k)) := by
      simp only [pencil]; abel
    rw [e]; exact this
  have hLc : ∀ k, IsCartierCombination (QDivisor.toRDivisor (L k)) := fun k =>
    isCartierCombination_of_isRestriction_target_aux (hL k)
  have hCbig : RDivisor.IsBigOver (T.idealSheaf.subschemeι ≫ sZ) (QDivisor.toRDivisor C) :=
    isBigOver_of_isRestriction_transformDivisor_A D hB' hB'B hψ hT (C := QDivisor.toRDivisor C)
      (by rw [transformDivisor_toRDivisor_q_aux]; exact hC)
  have hΘx₀ : RDivisor.IsFormIndependentDifferent sZ T.idealSheaf.subschemeι T n
      (Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B)) (pencil Λ C L x₀) := by
    have := hdiffx x₀
    rw [← hBeq] at this
    exact this
  have hkltx₀ : ∀ K_T : Divisor T.idealSheaf.subscheme,
      K_T.IsCanonicalDivisor (T.idealSheaf.subschemeι ≫ sZ) n →
      IsKawamataLogTerminal (T.idealSheaf.subschemeι ≫ sZ) n K_T (pencil Λ C L x₀) :=
    fun K_T hK_T => isKawamataLogTerminal_of_isLogTerminalModel D hB' hB'B hψ hT hΘx₀ K_T hK_T
  have hnefx₀ : IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ)
      (Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ) +
        pencil Λ C L x₀) := by
    obtain ⟨hne, hdom, hag⟩ := hagree
    haveI := hne
    haveI := hdom
    have hCC : ∀ E : RDivisor Z, IsCartierCombination E := fun E => hQ.isCartierCombination E
    obtain ⟨W, p, q, hpq, -⟩ := hψ.isNegative.exists_commonResolution
    haveI hWn := hpq.isNormalVariety
    haveI : IsIntegral W := hWn.1.toIsIntegral
    haveI : IsNormal W := hWn.2
    haveI : LocallyOfFiniteType (p ≫ sX) := hWn.1.toLocallyOfFiniteType
    haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (p ≫ sX)
    haveI : QuasiCompact (p ≫ sX) := hWn.1.toQuasiCompact
    haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
    haveI : LocallyOfFiniteType sX := hXn.1.toLocallyOfFiniteType
    have hKZ := isCanonicalDivisor_transformDivisor_aux hXn hZn hψb hpq D.isCanonicalDivisor
    obtain ⟨χ, hχ⟩ := MMP.Spreading.CanonExist.linearlyEquivalent_topFormDivisor hZn hnZ hσ hKZ
    set KZ : Divisor Z := Mori.RationalMap.transformDivisor ψ K with hKZdef
    have hKZeq : formDivisor sZ σ = KZ + principalDivisor χ := by
      rw [← hχ]; abel
    have hSgen : S.idealSheaf.subschemeι (genericPoint S.idealSheaf.subscheme) =
        S.genericPoint := map_genericPoint_eq_of_range_aux _ S.idealSheaf.range_subschemeι
    have hKS : K.coeff S = -1 := by
      rw [← D.formDivisor_eq]
      exact D.isTopFormResidue.coeff_formDivisor_eq_neg_one hSgen
    have hKZT : KZ.coeff T = -1 := by
      have h1 : ((KZ.coeff T : ℤ) : ℝ) = -1 := by
        rw [← Divisor.coeff_toRDivisor, hKZdef, ← transformDivisor_toRDivisor_z_aux, hcoeffT,
          Divisor.coeff_toRDivisor, hKS]
        norm_num
      exact_mod_cast h1
    have hneg1 := hres.coeff_formDivisor_eq_neg_one hgenT
    have hχc : (principalDivisor χ).coeff T = 0 := by
      have := congrArg (fun E : Divisor Z => E.coeff T) hKZeq
      simp only [DivisorWithCoeffs.coeff_add] at this
      rw [hneg1, hKZT] at this
      omega
    set Pxx : RDivisor Z := QDivisor.toRDivisor PA +
      ∑ k, x₀ k • QDivisor.toRDivisor (Pk k) with hPxx
    have hDnl_eq : Mori.RationalMap.transformDivisor ψ
        (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B) =
        Divisor.toRDivisor KZ + Finsupp.single T 1 + Pxx := by
      have h1 : Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B =
          (Divisor.toRDivisor K + Finsupp.single S 1) +
            (D.A.toRDivisor + ∑ k, Finsupp.single (P k) (x₀ k)) := by
        rw [← hBeq]; abel
      rw [h1, map_add, map_add, hPx, hT, hKZdef, transformDivisor_toRDivisor_z_aux]
    have hD : (Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T 1) + Pxx =
        (Divisor.toRDivisor KZ + Finsupp.single T 1 + Pxx) +
          Divisor.toRDivisor (principalDivisor χ) := by
      rw [hKZeq, map_add]; abel
    have hDσc : ((Divisor.toRDivisor (formDivisor sZ σ) + Finsupp.single T 1) + Pxx).coeff T =
        0 := coeff_eq_zero_of_isRestriction_aux (hres_x x₀)
    have hDnlc : (Divisor.toRDivisor KZ + Finsupp.single T 1 + Pxx).coeff T = 0 := by
      have h1 := hDσc
      rw [hD, DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, hχc] at h1
      simpa using h1
    obtain ⟨Gnl, hGnl, -⟩ := RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T
      hrangeT (Divisor.toRDivisor KZ + Finsupp.single T 1 + Pxx) (hCC _) hDnlc
    have hGnl' : RDivisor.IsRestriction T.idealSheaf.subschemeι T
        (Mori.RationalMap.transformDivisor ψ
          (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B)) Gnl := by
      rw [hDnl_eq]; exact hGnl
    have hnefnl := isRelativelyNef_of_isRestriction_of_isRecurrent D hi hB' ht₁ hB'B hψ hag hT
      hGnl'
    have := isRelativelyNef_of_isRestriction_of_sub_principal hQ χ hD hDσc hDnlc (hres_x x₀)
      hGnl hnefnl
    have e : Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ) +
        pencil Λ C L x₀ = (QDivisor.toRDivisor Λ +
          Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ)) +
          (QDivisor.toRDivisor C + ∑ k, x₀ k • QDivisor.toRDivisor (L k)) := by
      simp only [pencil]; abel
    rw [e]
    exact this
  have hsupNorm : ∀ x : Fin r → ℝ, (∀ k, |x k - x₀ k| < D.α) →
      DivisorWithCoeffs.supNorm ((∑ k, Finsupp.single (P k) (x k)) - B) < D.α := by
    intro x hx
    have e : (∑ k, Finsupp.single (P k) (x k)) - B =
        ∑ k, Finsupp.single (P k) (x k - x₀ k) := by
      conv_lhs => rw [hBeq]
      simp [Finsupp.single_sub, Finset.sum_sub_distrib]
    rw [e]
    exact supNorm_lt_of_forall _ D.α_pos (abs_coeff_sum_single_lt P hP _ D.α_pos hx)
  by_cases hex : ∃ K_T : Divisor T.idealSheaf.subscheme,
      K_T.IsCanonicalDivisor (T.idealSheaf.subschemeι ≫ sZ) n
  · obtain ⟨K_T₀, hK_T₀⟩ := hex
    have hdimT : topologicalKrullDim T.idealSheaf.subscheme = n :=
      hK_T₀.topologicalKrullDim_eq
    have hTv : Mori.IsVariety ℂ (T.idealSheaf.subschemeι ≫ sZ) :=
      (Mori.isVariety_iff _ _).mpr ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
    have hTn : IsNormalVariety ℂ (T.idealSheaf.subschemeι ≫ sZ) := ⟨hTv, inferInstance⟩
    have hK₀ : (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ).IsCanonicalDivisor
        (T.idealSheaf.subschemeι ≫ sZ) n :=
      MMP.Spreading.CanonExist.isCanonicalDivisor_topFormDivisor hTn hdimT hρ
    have hprojT : IsProjective (T.idealSheaf.subschemeι ≫ sZ) :=
      IsProjective.comp (Stacks.FiniteMorphismProjective.isProjective_of_isFinite _)
        hψb.isGrothendieckProjective_target
    have hTproj : Mori.IsProjectiveVariety ℂ (T.idealSheaf.subschemeι ≫ sZ) :=
      (isProjectiveVariety_iff_isProjective' ℂ _).2 ⟨hTv, hprojT⟩
    obtain ⟨𝒞, hpoly, hx₀mem, hall⟩ := exists_isRationalPolytope_pencil hTproj Λ C L hΛnn
      hCnn' hLnn' hCbig hcartx hLc hx₀pos (hkltx₀ _ hK₀) hnefx₀ D.α_pos
    refine ⟨𝒞, hpoly, ?_, fun x hx => ?_⟩
    · have : x₀ = fun k => B.coeff (P k) := funext hx₀
      rw [← this]; exact hx₀mem
    · obtain ⟨hxα, hkltx, hnefx⟩ := hall x hx
      refine ⟨hsupNorm x hxα, pencil Λ C L x, hdiffx x, fun K_T hK_T => ⟨?_, ?_⟩⟩
      · exact MMP.KltCompactificationExistence.isKawamataLogTerminal_of_isCanonicalDivisor
          hTn hK₀ hK_T hkltx
      · obtain ⟨φ, hφ⟩ := MMP.Spreading.CanonExist.linearlyEquivalent_topFormDivisor hTn hdimT
          hρ hK_T
        have h2 : Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ) -
            Divisor.toRDivisor K_T = Divisor.toRDivisor (principalDivisor φ) := by
          rw [← map_sub]
          exact congrArg Divisor.toRDivisor hφ
        have hrle : RDivisor.RLinearlyEquivalentOver (T.idealSheaf.subschemeι ≫ sZ)
            (Divisor.toRDivisor K_T + pencil Λ C L x)
            (Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρ) +
              pencil Λ C L x) :=
          ⟨1, 0, fun _ => -1, fun _ => φ, Fin.elim0, Fin.elim0, fun j => j.elim0, by
            simp only [Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
              neg_smul, one_smul]
            rw [← h2]; abel⟩
        exact isRelativelyNef_of_rle hrle hnefx
  · obtain ⟨a, c, hac⟩ := exists_rat_box x₀ hx₀pos (δ := D.α) D.α_pos
    have hbox : ∀ x : Fin r → ℝ, (∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)) →
        ∀ k, |x k - x₀ k| < D.α := by
      intro x hx k
      have h1 := (hac k).1
      have h2 := (hac k).2.2.2
      have h3 := (hx k).1
      have h4 := (hx k).2
      have h5 : x₀ k - D.α < a k := lt_of_le_of_lt (le_max_right _ _) h1
      rw [abs_lt]
      constructor <;> linarith
    refine ⟨{x : Fin r → ℝ | ∀ k, (a k : ℝ) ≤ x k ∧ x k ≤ (c k : ℝ)},
      ⟨isRationalPolyhedron_box a c, ?_⟩, ?_, fun x hx => ?_⟩
    · exact (Metric.isBounded_Icc (fun k => (a k : ℝ)) (fun k => (c k : ℝ))).subset
        (fun x hx => ⟨fun k => (hx k).1, fun k => (hx k).2⟩)
    · intro k
      have : x₀ k = B.coeff (P k) := hx₀ k
      show (a k : ℝ) ≤ B.coeff (P k) ∧ B.coeff (P k) ≤ (c k : ℝ)
      rw [← this]
      exact ⟨(hac k).2.1.le, (hac k).2.2.1.le⟩
    · exact ⟨hsupNorm x (hbox x hx), pencil Λ C L x, hdiffx x,
        fun K_T hK_T => absurd ⟨K_T, hK_T⟩ hex⟩

end MMP.BCHM.NonvanishingPltDatum
