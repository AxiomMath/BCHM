module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Singularities.DltLogTerminal
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionBasics
public import MMP.AlgebraicGeometry.Resolution.SncPreservingLogResolution
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence

/-!
Helpers of card `lem_bcv_add_divisor_avoiding_centres`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bcv_add_divisor_avoiding_centres` is a card.
-/

@[expose] public section

namespace Helpers_lem_bcv_add_divisor_avoiding_centres

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Resolution
open MMP.Mori MMP.Flips
open scoped WithZero









section MultiplicityVanishing

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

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
theorem IsMultiplicityAlong.add_append {G₁ G₂ : RDivisor X} {m₁ m₂ : ℕ}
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
  · rw [hμ₁, hμ₂]
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The `ℝ`-Cartier divisors form a real subspace of `ℝ`-divisors. -/
def cartierSubmodule (X : Scheme.{u}) [IsLocallyNoetherian X] [IsNormal X] :
    Submodule ℝ (RDivisor X) where
  carrier := {D | IsCartierCombination D}
  add_mem' {a b} ha hb := by simpa using ha.smul_add_smul hb 1 1
  zero_mem' := IsCartierCombination.zero
  smul_mem' c {a} ha := by simpa using ha.smul_add_smul (IsCartierCombination.zero (X := X)) c 0

theorem mem_cartierSubmodule {D : RDivisor X} :
    D ∈ cartierSubmodule X ↔ IsCartierCombination D := Iff.rfl

/-- **The multiplicity along a divisor over `X` is `ℝ`-linear on `ℝ`-Cartier divisors.** -/
theorem exists_linearMap_isMultiplicityAlong (hX : IsNormalVariety k sX)
    {F : Valuation X.functionField ℤᵐ⁰} (hF : HasNonemptyCenter k sX F) {E : ProperDivisorOver k sX}
    (hE : E.valuation = F) :
    ∃ ℓ : cartierSubmodule X →ₗ[ℝ] ℝ, ∀ D : cartierSubmodule X, ∃ (m : ℕ) (r : Fin m → ℝ)
      (L : Fin m → Divisor X), IsMultiplicityAlong sX (D : RDivisor X) r L F E (ℓ D) := by
  have hex : ∀ D : cartierSubmodule X, ∃ μ : ℝ, ∃ (m : ℕ) (r : Fin m → ℝ) (L : Fin m → Divisor X),
      IsMultiplicityAlong sX (D : RDivisor X) r L F E μ := fun D => by
    obtain ⟨m, r, L, hL, hsum⟩ := D.2
    obtain ⟨μ, hμ⟩ := exists_isMultiplicityAlong_of_eq_sum hL hsum hX hF hE
    exact ⟨μ, m, r, L, hμ⟩
  choose μ hμ using hex
  have uniq : ∀ (D : cartierSubmodule X) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor X) (ν : ℝ),
      IsMultiplicityAlong sX (D : RDivisor X) r L F E ν → ν = μ D := fun D m r L ν h => by
    obtain ⟨m', r', L', h'⟩ := hμ D
    exact (IsMultiplicityAlong.eq_and_eq_neg_log sX F).1 _ r L r' L' E E ν _ h h'
  refine ⟨{ toFun := μ, map_add' := fun D₁ D₂ => ?_, map_smul' := fun c D => ?_ }, hμ⟩
  · obtain ⟨m₁, r₁, L₁, h₁⟩ := hμ D₁
    obtain ⟨m₂, r₂, L₂, h₂⟩ := hμ D₂
    exact (uniq (D₁ + D₂) _ _ _ (IsMultiplicityAlong.add_append h₁ h₂)).symm
  · obtain ⟨m₁, r₁, L₁, h₁⟩ := hμ D
    exact (uniq (c • D) _ _ _ (h₁.smul c rfl)).symm

/-- If `K + D` is `ℝ`-Cartier for a canonical divisor `K`, every divisor over `X` has a
discrepancy with respect to `D`. -/
theorem exists_isDiscrepancy_of_isCartierCombination [PerfectField k]
    (hX : IsNormalVariety k sX) {n : ℕ}
    {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {D : RDivisor X}
    (hKD : IsCartierCombination (Divisor.toRDivisor K + D)) (E : ProperDivisorOver k sX) :
    ∃ a : ℝ, IsDiscrepancy sX n K D E.valuation a := by
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hDiv : divisorOfForm ω = K :=
    MMP.Mori.DivisorWithCoeffs.ext' fun Γ => by rw [MMP.Mori.coeff_divisorOfForm, hω]
  obtain ⟨m₂, r₂, L₂, hLc₂, hsum₂⟩ := id hKD
  rw [← hDiv] at hsum₂
  obtain ⟨a₀, ha₀⟩ := MMP.Flips.exists_isDiscrepancyWith_of_isCartier hX hn hω0 hLc₂ hsum₂ E
  exact ⟨a₀, hK, hKD, E.hasNonemptyCenter, E, ω, m₂, r₂, L₂, rfl, hDiv, ha₀⟩

/-- The centre of a divisor over `X` lies in a closed set if and only if its generic point does. -/
theorem center_subset_iff_mem {Z : Set X} (hZ : IsClosed Z) (E : ProperDivisorOver k sX) :
    (E.center : Set X) ⊆ Z ↔ E.f E.E.genericPoint ∈ Z := by
  rw [ProperDivisorOver.coe_center]
  constructor
  · intro h
    have hg : E.E.genericPoint ∈ (E.E.support : Set E.Y) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact h ⟨_, hg, rfl⟩
  · intro hx
    rintro _ ⟨y, hy, rfl⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hy
    exact ((specializes_iff_mem_closure.mpr hy).map E.f.continuous).mem_closed hZ hx


/-- The prime divisors occurring in the divisors `f x` of an affine family form a finite set. -/
theorem exists_finset_support_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E →ᵃ[ℝ] RDivisor X) :
    ∃ S : Finset (MMP.Mori.PrimeDivisor X), ∀ x, (f x).support ⊆ S := by
  classical
  let b := Module.finBasis ℝ E
  refine ⟨(f 0).support ∪ Finset.univ.biUnion fun i => (f.linear (b i)).support,
    fun x P hP => ?_⟩
  by_contra hPS
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or, not_exists,
    Finsupp.mem_support_iff, not_not] at hPS
  obtain ⟨h0, hi⟩ := hPS
  have hfx : f x = f 0 + f.linear x := by
    have : f x - f 0 = f.linear (x - 0) := by
      rw [← vsub_eq_sub, ← vsub_eq_sub, f.linearMap_vsub]
    rw [sub_zero] at this
    rw [← this]
    abel
  have hlin : f.linear x = ∑ i, b.repr x i • f.linear (b i) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, map_smul]
  apply Finsupp.mem_support_iff.mp hP
  rw [hfx, hlin]
  simp [Finsupp.finset_sum_apply, h0, hi]

/-- If `g < 1` on a compact set, then adding a small multiple of `c` to `g` keeps it `≤ 1`. -/
theorem exists_pos_forall_add_mul_le_one {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    (hg : Continuous g) {C : Set E} (hC : IsCompact C) (h : ∀ x ∈ C, g x < 1) {c : ℝ}
    (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) ε, g x + η * c ≤ 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  obtain ⟨x₁, hx₁, hmax⟩ := hC.exists_isMaxOn hne hg.continuousOn
  refine ⟨(1 - g x₁) / c, div_pos (sub_pos.mpr (h x₁ hx₁)) hc, fun x hx η hη => ?_⟩
  have h1 : η * c ≤ 1 - g x₁ := (le_div_iff₀ hc).mp hη.2
  have h2 : g x ≤ g x₁ := isMaxOn_iff.mp hmax x hx
  linarith



end MultiplicityVanishing

end Helpers_lem_bcv_add_divisor_avoiding_centres
