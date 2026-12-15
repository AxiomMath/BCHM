module

public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.NonKltCentresStrataAux

/-!
# The multiplicity along a divisor over `X` is linear on `ℝ`-Cartier divisors

Let `X` be a normal variety and `E` a divisor over `X`, realized on `f : Y ⟶ X`. An `ℝ`-Cartier
divisor with a presentation `D = ∑ⱼ rⱼ Lⱼ` by Cartier divisors has the multiplicity
`mult_E D = ∑ⱼ rⱼ mult_E (f^* Lⱼ)` along `E`, and this number does not depend on the
presentation. Concatenating presentations shows that `mult_E` is an `ℝ`-linear form on the
subspace of `ℝ`-Cartier divisors. It vanishes on a divisor `G` whose support does not contain
the generic point `x` of the centre of `E`: for local equations `φⱼ` of the `Lⱼ` at `x`, the
combination `∑ⱼ rⱼ ord_Γ φⱼ = coeff_Γ G` vanishes along every prime divisor `Γ` through `x`, and
then so does `∑ⱼ rⱼ ord_E (f^* φⱼ)`. Similarly, when `K_X + D` is `ℝ`-Cartier for a canonical
divisor `K_X`, every divisor over `X` has a discrepancy with respect to `D`.

Two elementary facts used to bound discrepancies uniformly over a compact family of boundaries
are also recorded: the divisors `f x` of an affine family over a finite-dimensional space have
finitely many components altogether, and a continuous function `g < a` on a compact set stays
`≤ a` after adding a small multiple of a fixed number.

## Main definitions

* `MMP.Flips.cartierSubmodule K X`: the `K`-submodule of `K`-Cartier `K`-divisors on `X`.

## Main results

* `MMP.Flips.exists_linearMap_isMultiplicityAlong`: the multiplicity along a divisor over `X`
  is an `ℝ`-linear form on `cartierSubmodule ℝ X`.
* `MMP.Flips.IsMultiplicityAlong.eq_zero_of_notMem_supp`: the multiplicity of `G` along `E`
  vanishes when the generic point of the centre of `E` is not in `Supp G`.
* `MMP.Flips.exists_isDiscrepancy_of_isCartierCombination`: if `K_X + D` is `ℝ`-Cartier, every
  divisor over `X` has a discrepancy with respect to `D`.
* `MMP.Flips.ProperDivisorOver.center_subset_iff_mem`: the centre of `E` lies in a closed set
  if and only if its generic point does.
* `AffineMap.exists_finset_support_subset`: an affine family of finitely supported functions on
  a finite-dimensional space has a common finite support.
* `IsCompact.exists_pos_forall_add_mul_le`: a strict upper bound of a continuous function on a
  compact set survives small perturbations.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped WithZero

/-! ### Affine families and compact sets -/

/-- The finitely supported functions `f x` of an affine family over a finite-dimensional space
are all supported on one finite set. -/
theorem AffineMap.exists_finset_support_subset {𝕜 V α M : Type*} [DivisionRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] [AddCommGroup M] [Module 𝕜 M]
    (f : V →ᵃ[𝕜] (α →₀ M)) : ∃ S : Finset α, ∀ x, (f x).support ⊆ S := by
  classical
  let b := Module.finBasis 𝕜 V
  refine ⟨Finset.univ.biUnion (fun i => (f.linear (b i)).support) ∪ (f 0).support, fun x => ?_⟩
  have hx : f x = f.linear x + f 0 := by simpa using f.map_vadd 0 x
  rw [hx, ← b.sum_repr x, map_sum]
  simp_rw [map_smul]
  exact Finsupp.support_add.trans <| Finset.union_subset_union
    (Finsupp.support_finset_sum.trans <| Finset.biUnion_mono fun i _ => Finsupp.support_smul)
    le_rfl

/-- If `g < a` on a compact set `C`, then `g + η c ≤ a` on `C` for all small `η ≥ 0`. -/
theorem IsCompact.exists_pos_forall_add_mul_le {E : Type*} [TopologicalSpace E] {C : Set E}
    (hC : IsCompact C) {g : E → ℝ} (hg : ContinuousOn g C) {a : ℝ} (h : ∀ x ∈ C, g x < a)
    (c : ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) ε, g x + η * c ≤ a := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₁, hx₁, hmax⟩ := hC.exists_isMaxOn hne hg
  have hδ : 0 < a - g x₁ := sub_pos.mpr (h x₁ hx₁)
  refine ⟨(a - g x₁) / (|c| + 1), by positivity, fun x hx η hη => ?_⟩
  have h1 : η * (|c| + 1) ≤ a - g x₁ := (le_div_iff₀ (by positivity)).mp hη.2
  have h2 : η * c ≤ η * |c| := mul_le_mul_of_nonneg_left (le_abs_self c) hη.1
  linarith [isMaxOn_iff.mp hmax x hx, hη.1]

namespace MMP.Flips

open MMP.Mori

/-! ### The submodule of `K`-Cartier divisors -/

section Cartier

variable (K : Type*) [Ring K] (X : Scheme.{u}) [IsLocallyNoetherian X] [IsNormal X]

/-- The `K`-Cartier `K`-divisors form a `K`-submodule of the `K`-divisors. -/
def cartierSubmodule : Submodule K (DivisorWithCoeffs K X) where
  carrier := {D | IsCartierCombination D}
  add_mem' ha hb := by simpa using ha.smul_add_smul hb 1 1
  zero_mem' := IsCartierCombination.zero
  smul_mem' c _ ha := by simpa using ha.smul_add_smul IsCartierCombination.zero c 0

variable {K X} in
@[simp]
theorem mem_cartierSubmodule {D : DivisorWithCoeffs K X} :
    D ∈ cartierSubmodule K X ↔ IsCartierCombination D := Iff.rfl

end Cartier

/-! ### The centre of a divisor over `X` -/

/-- The centre of a divisor `(Y, f, E)` over `X` lies in a closed set `Z` if and only if the
image `f(η_E)` of the generic point of `E` does. -/
theorem ProperDivisorOver.center_subset_iff_mem {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (E : ProperDivisorOver k sX) {Z : Set X} (hZ : IsClosed Z) :
    (E.center : Set X) ⊆ Z ↔ E.f E.E.genericPoint ∈ Z := by
  rw [coe_center, Set.image_subset_iff, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
    (hZ.preimage E.f.continuous).closure_subset_iff, Set.singleton_subset_iff, Set.mem_preimage]

/-! ### Multiplicities along a divisor over `X` -/

section Multiplicity

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral in
/-- **Multiplicity along a divisor whose centre avoids the support.** If the generic point of the
centre of `E` does not lie in `Supp G`, every multiplicity of `G` along `E` is `0`. -/
theorem IsMultiplicityAlong.eq_zero_of_notMem_supp {G : RDivisor X} {m : ℕ}
    {r : Fin m → ℝ} {L : Fin m → Divisor X} {F : Valuation X.functionField ℤᵐ⁰}
    {E : ProperDivisorOver k sX} {μ : ℝ} (h : IsMultiplicityAlong sX G r L F E μ)
    (hx : E.f E.E.genericPoint ∉ (G.supp : Set X)) : μ = 0 := by
  classical
  obtain ⟨-, -, hEF, hLc, hGeq, L', hpb, rfl⟩ := h
  have := E.isIntegral
  have := E.isLocallyNoetherian
  have := E.isNormal
  have := E.isDominant
  set x := E.f E.E.genericPoint
  choose V hV φ hφ using fun i => hLc i x
  let Z0 := MMP.Mori.pointComponent x
  let g' : Fin m → X.functionField := fun i =>
    MMP.Threefold.Mori.Helpers.evalFF Z0 ((φ i : MMP.Mori.RationalFunctions X))
  have hg' : ∀ i, g' i ≠ 0 := fun i => ((φ i).isUnit.map _).ne_zero
  have hZ : ∀ Γ : MMP.Mori.PrimeDivisor X, Γ.component = Z0 := fun Γ => Subsingleton.elim
    (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := X)) _ _
  have key := MMP.Threefold.Bridges.sum_ord_functionFieldMap_eq_zero (f := E.f) E.E g' hg' r
    fun Γ hΓ => by
      have e1 : G.coeff Γ = 0 := by
        by_contra hne
        exact hx (DivisorWithCoeffs.support_subset_supp hne hΓ)
      rw [hGeq, coeff_sum_smul_toRDivisor] at e1
      have e2 : ∀ i, (X.ord (g' i) Γ.genericPoint : ℝ) = (L i).coeff Γ := fun i => by
        rw [hφ i Γ ⟨x, hΓ, hV i⟩, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ]
      simp_rw [e2, mul_comm _ (r _)]
      simpa [mul_comm] using e1
  have hcoeff : ∀ i, ((L' i).coeff E.E : ℝ) =
      E.Y.ord (functionFieldMap E.f (g' i)) E.E.genericPoint :=
    fun i => mod_cast
      MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF (hpb i).2 (hφ i) E.E (hV i) Z0
  simp_rw [hcoeff, mul_comm (r _)]
  exact key

/-- Multiplicities along `F` computed on the same realization add under concatenation of
presentations. -/
private theorem IsMultiplicityAlong.add_append {G₁ G₂ : RDivisor X} {m₁ m₂ : ℕ}
    {r₁ : Fin m₁ → ℝ} {r₂ : Fin m₂ → ℝ} {L₁ : Fin m₁ → Divisor X} {L₂ : Fin m₂ → Divisor X}
    {F : Valuation X.functionField ℤᵐ⁰} {E : ProperDivisorOver k sX} {μ₁ μ₂ : ℝ}
    (h₁ : IsMultiplicityAlong sX G₁ r₁ L₁ F E μ₁) (h₂ : IsMultiplicityAlong sX G₂ r₂ L₂ F E μ₂) :
    IsMultiplicityAlong sX (G₁ + G₂) (Fin.append r₁ r₂) (Fin.append L₁ L₂) F E (μ₁ + μ₂) := by
  obtain ⟨hX, hF, hE, hc₁, hG₁, L₁', hp₁, hμ₁⟩ := h₁
  obtain ⟨-, -, -, hc₂, hG₂, L₂', hp₂, hμ₂⟩ := h₂
  refine ⟨hX, hF, hE, Fin.addCases (fun j => by simpa using hc₁ j)
    (fun j => by simpa using hc₂ j), ?_, Fin.append L₁' L₂',
    Fin.addCases (fun j => by simpa using hp₁ j) (fun j => by simpa using hp₂ j), ?_⟩
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, ← hG₁, ← hG₂]
  · simp only [hμ₁, hμ₂, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- **The multiplicity along a divisor over `X` is `ℝ`-linear on `ℝ`-Cartier divisors.** For a
divisor `E` over a normal variety `X` realizing `F`, there is a linear form `ℓ` on the
`ℝ`-Cartier divisors such that `ℓ D` is a multiplicity of `D` along `E` for some presentation
of `D`. -/
theorem exists_linearMap_isMultiplicityAlong (hX : IsNormalVariety k sX)
    {F : Valuation X.functionField ℤᵐ⁰} (hF : HasNonemptyCenter k sX F) {E : ProperDivisorOver k sX}
    (hE : E.valuation = F) :
    ∃ ℓ : cartierSubmodule ℝ X →ₗ[ℝ] ℝ, ∀ D : cartierSubmodule ℝ X, ∃ (m : ℕ) (r : Fin m → ℝ)
      (L : Fin m → Divisor X), IsMultiplicityAlong sX (D : RDivisor X) r L F E (ℓ D) := by
  have hex : ∀ D : cartierSubmodule ℝ X, ∃ μ : ℝ, ∃ (m : ℕ) (r : Fin m → ℝ)
      (L : Fin m → Divisor X), IsMultiplicityAlong sX (D : RDivisor X) r L F E μ := fun D => by
    obtain ⟨m, r, L, hL, hsum⟩ := D.2
    obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_of_eq_sum hL hsum hX hF hE
    exact ⟨μ, m, r, L, hμ⟩
  choose μ hμ using hex
  have uniq : ∀ (D : cartierSubmodule ℝ X) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X)
      (ν : ℝ), IsMultiplicityAlong sX (D : RDivisor X) r L F E ν → ν = μ D :=
    fun D m r L ν h => by
      obtain ⟨m', r', L', h'⟩ := hμ D
      exact (IsMultiplicityAlong.eq_and_eq_neg_log sX F).1 _ r L r' L' E E ν _ h h'
  refine ⟨{ toFun := μ, map_add' := fun D₁ D₂ => ?_, map_smul' := fun c D => ?_ }, hμ⟩
  · obtain ⟨m₁, r₁, L₁, h₁⟩ := hμ D₁
    obtain ⟨m₂, r₂, L₂, h₂⟩ := hμ D₂
    exact (uniq (D₁ + D₂) _ _ _ (h₁.add_append h₂)).symm
  · obtain ⟨m₁, r₁, L₁, h₁⟩ := hμ D
    exact (uniq (c • D) _ _ _ (h₁.smul c rfl)).symm

/-- If `K + D` is `ℝ`-Cartier for a canonical divisor `K`, every divisor over `X` has a
discrepancy with respect to `D`. -/
theorem exists_isDiscrepancy_of_isCartierCombination [PerfectField k]
    (hX : IsNormalVariety k sX) {n : ℕ}
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {D : RDivisor X}
    (hKD : IsCartierCombination (Divisor.toRDivisor K + D)) (E : ProperDivisorOver k sX) :
    ∃ a : ℝ, IsDiscrepancy sX n K D E.valuation a := by
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hDiv : divisorOfForm ω = K :=
    MMP.Mori.DivisorWithCoeffs.ext' fun Γ => by rw [MMP.Mori.coeff_divisorOfForm, hω]
  obtain ⟨m, r, L, hLc, hsum⟩ := id hKD
  rw [← hDiv] at hsum
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_non_klt_centres_strata.exists_isDiscrepancyWith_of_presentation_aux hX
      hK.topologicalKrullDim_eq hω0 hLc hsum E
  exact ⟨a, hK, hKD, Helpers_lem_bcv_non_klt_centres_strata.hasNonemptyCenter_valuation_aux' E,
    E, ω, m, r, L, rfl, hDiv, ha⟩

end Multiplicity

end MMP.Flips
