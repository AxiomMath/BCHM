module
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyExistence

/-!
# Adding a divisor avoiding the non-klt centres of a compact family keeps lc

Let `X` be a normal variety over a field of characteristic zero with canonical divisor `K_X`, and
let `𝒦` be a compact family of boundaries in a finite-dimensional affine space of `ℝ`-divisors on
`X` such that `(X, Θ)` is log canonical for every `Θ ∈ 𝒦`. Let `H` be an effective `ℝ`-Cartier
divisor whose support contains no non-klt centre of any `(X, Θ)`, `Θ ∈ 𝒦`. Then there is
`η₀ > 0` such that `(X, Θ + η H)` is log canonical for all `Θ ∈ 𝒦` and `0 ≤ η ≤ η₀`.

On a log resolution `f : Y ⟶ X` of the union of the supports of the family and of `H`, the
coefficients of the crepant pull-back `Γ(Θ)` are continuous affine functions of `Θ`; on a
component `B` with `mult_B f^*H > 0` they are `< 1` (otherwise `f(B)` would be a non-klt centre
inside `Supp H`), hence bounded away from `1` on the compact family, and a small `η₀` keeps all
coefficients of `Γ(Θ) + η f^*H` at most `1`.

## Main results

* `BCHM.exists_pos_forall_isLogCanonical_add_smul_of_isCompact`: the uniform `η₀`.

## Implementation notes

The space of `ℝ`-divisors `RDivisor X` carries no topology, so the compact family is given by an
affine parametrisation: an affine map `f : E →ᵃ[ℝ] RDivisor X` from a finite-dimensional real
normed space and a compact set `C ⊆ E`, the family being `f '' C`. A compact subset of a
finite-dimensional affine subspace `𝒱` of `ℝ`-divisors is of this form (take `E` the direction
of `𝒱` and `f` an affine identification), and conversely `f '' C` is compact in the affine span
of the range of `f`.

In [BCHM], `K_X + Θ` is required to be `ℝ`-Cartier for every `Θ ∈ 𝒱`; this is not assumed.
The family may be replaced by the affine span of `f '' C`, on which `K_X + Θ` is `ℝ`-Cartier
because `ℝ`-Cartier divisors are stable under affine combinations and `K_X + Θ` is `ℝ`-Cartier
for `Θ ∈ f '' C` (part of log canonicity). The Cartier divisor `H` of [BCHM] is generalized to an
effective `ℝ`-Cartier `ℝ`-divisor, and quasi-projectivity of `X` is not assumed: a projective log
resolution exists for every normal variety in characteristic zero. The canonical divisor `K` of
dimension `n` is explicit and the same for all pairs. The base field is any field of
characteristic zero, rather than `ℂ` as in [BCHM].

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Intersection

open MMP.Mori MMP.Resolution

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
  have := isSeparated_terminal_from_of_hom sX
  have := hres.isVariety_source
  have : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (k := k) (f := f ≫ sX)
  have := isSeparated_terminal_from_of_hom (f ≫ sX)
  set T := MMP.Flips.birationalInverseTransform f hf D
  have hsub : ∀ P, T.coeff P ≠ 0 ∨ MMP.Flips.IsExceptionalPrimeDivisor sX f P →
      (P.support : Set Y) ⊆ (exceptionalSet f : Set Y) ∪
        f ⁻¹' (S.sup fun E => (E.idealSheaf.support : Set X)) := by
    rintro P (hP | ⟨hY, hf', hp, hEx⟩)
    · obtain ⟨Γ, hΓ, hPΓ⟩ :=
        MMP.Flips.exists_support_subset_preimage_of_coeff_birationalInverseTransform_ne_zero
          f hf hP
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

end MMP.Intersection

namespace MMP.BCHM

open MMP.Mori MMP.Flips
open scoped WithZero

section MultiplicityVanishing

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral in
/-- **Multiplicity along a divisor whose centre avoids the support.** If the generic point of the
centre of `E` does not lie in `Supp G`, every multiplicity of `G` along `E` is `0`. -/
private theorem IsMultiplicityAlong.eq_zero_of_notMem_supp {G : RDivisor X} {m : ℕ}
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
  · rw [hμ₁, hμ₂]
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The `ℝ`-Cartier divisors form a real subspace of `ℝ`-divisors. -/
private def cartierSubmodule (X : Scheme.{u}) [IsLocallyNoetherian X] [IsNormal X] :
    Submodule ℝ (RDivisor X) where
  carrier := {D | IsCartierCombination D}
  add_mem' {a b} ha hb := by simpa using ha.smul_add_smul hb 1 1
  zero_mem' := IsCartierCombination.zero
  smul_mem' c {a} ha := by simpa using ha.smul_add_smul (IsCartierCombination.zero (X := X)) c 0

private theorem mem_cartierSubmodule {D : RDivisor X} :
    D ∈ cartierSubmodule X ↔ IsCartierCombination D := Iff.rfl

/-- **The multiplicity along a divisor over `X` is `ℝ`-linear on `ℝ`-Cartier divisors.** -/
private theorem exists_linearMap_isMultiplicityAlong (hX : IsNormalVariety k sX)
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
private theorem exists_isDiscrepancy_of_isCartierCombination [PerfectField k]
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
private theorem center_subset_iff_mem {Z : Set X} (hZ : IsClosed Z) (E : ProperDivisorOver k sX) :
    (E.center : Set X) ⊆ Z ↔ E.f E.E.genericPoint ∈ Z := by
  rw [ProperDivisorOver.coe_center]
  refine ⟨fun h => ?_, fun hx => ?_⟩
  · have hg : E.E.genericPoint ∈ (E.E.support : Set E.Y) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl
    exact h ⟨_, hg, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hy
    exact ((specializes_iff_mem_closure.mpr hy).map E.f.continuous).mem_closed hZ hx

/-- **Uniform bound on the discrepancy along one divisor.** Let `(X, f x)`, `x ∈ C`, be a compact
family of log canonical pairs and `H ≥ 0` an `ℝ`-Cartier divisor whose support contains no non-klt
centre of any `(X, f x)`. For every divisor `D` over `X` there is `ε > 0` such that
`a(D, f x + η H) ≥ -1` for all `x ∈ C` and `0 ≤ η ≤ ε`. -/
private theorem exists_pos_forall_isDiscrepancy_add_smul_of_isCompact [PerfectField k]
    (hX : IsNormalVariety k sX) {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ᵃ[ℝ] RDivisor X) {C : Set E} (hC : IsCompact C)
    (hlc : ∀ x ∈ C, IsLogCanonical sX n K (f x))
    {H : RDivisor X} (hH : 0 ≤ H) (hHC : IsCartierCombination H)
    (hW : ∀ x ∈ C, ∀ W : Set X, IsNonKltCentre sX (f x) W → ¬ W ⊆ (H.supp : Set X))
    (D : ProperDivisorOver k sX) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) ε, ∀ a : ℝ,
      IsDiscrepancy sX n K (f x + η • H) D.valuation a → -1 ≤ a := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  have hF := D.hasNonemptyCenter
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_isMultiplicityAlong hX hF (E := D) rfl
  have hKD : ∀ x ∈ C, IsCartierCombination (Divisor.toRDivisor K + f x) := fun x hx =>
    (hlc x hx).2.2.1
  have hdiff : ∀ x ∈ C, f x - f x₀ ∈ cartierSubmodule X := fun x hx => by
    rw [mem_cartierSubmodule, show f x - f x₀ = (1 : ℝ) • (Divisor.toRDivisor K + f x) +
      (-1 : ℝ) • (Divisor.toRDivisor K + f x₀) by module]
    exact (hKD x hx).smul_add_smul (hKD x₀ hx₀) 1 (-1)
  have hfx : ∀ x, f x - f x₀ = f.linear (x - x₀) := fun x => by
    rw [← vsub_eq_sub, ← vsub_eq_sub, f.linearMap_vsub]
  let W : Submodule ℝ E := Submodule.comap f.linear (cartierSubmodule X)
  have hmemW : ∀ x ∈ C, x - x₀ ∈ W := fun x hx => by
    rw [Submodule.mem_comap, ← hfx]
    exact hdiff x hx
  let ℓW : W →ₗ[ℝ] ℝ := ℓ.comp (f.linear.restrict (p := W) (q := cartierSubmodule X)
    (fun w hw => hw))
  let ψ : C → ℝ := fun y => ℓW ⟨y - x₀, hmemW y y.2⟩
  have hψc : Continuous ψ := (LinearMap.continuous_of_finiteDimensional ℓW).comp
    (Continuous.subtype_mk (continuous_subtype_val.sub continuous_const) _)
  have hψ : ∀ y : C, ψ y = ℓ ⟨f y - f x₀, hdiff y y.2⟩ := fun y => by
    simp only [ψ, ℓW, LinearMap.comp_apply]
    congr 1
    exact Subtype.ext (hfx y).symm
  obtain ⟨a₀, ha₀⟩ := exists_isDiscrepancy_of_isCartierCombination hX hK (hKD x₀ hx₀) D
  have hdisc : ∀ y : C, IsDiscrepancy sX n K (f y) D.valuation (a₀ - ψ y) := fun y => by
    obtain ⟨m, r, L, h⟩ := hℓ ⟨f y - f x₀, hdiff y y.2⟩
    rw [hψ]
    exact IsDiscrepancy.sub_of_isMultiplicityAlong (D' := f y) ha₀ h
  have hlcy : ∀ y : C, -1 ≤ a₀ - ψ y := fun y =>
    (hlc y y.2).2.2.2 D.valuation hF _ (hdisc y)
  obtain ⟨m, r, L, hHpres⟩ := hℓ ⟨H, hHC⟩
  set μH := ℓ ⟨H, hHC⟩ with hμH
  have hμnn : 0 ≤ μH := IsMultiplicityAlong.nonneg hHpres hH
  have hdisc' : ∀ (y : C) (η : ℝ), IsDiscrepancy sX n K (f y + η • H) D.valuation
      (a₀ - ψ y - η * μH) := fun y η =>
    IsDiscrepancy.sub_of_isMultiplicityAlong (hdisc y)
      (hHpres.smul η (G' := (f y + η • H) - f y) (by simp))
  rcases hμnn.eq_or_lt with h0 | hpos
  · refine ⟨1, one_pos, fun x hx η hη a ha => ?_⟩
    have := (hdisc' ⟨x, hx⟩ η).eq ha
    rw [← h0] at this
    linarith [hlcy ⟨x, hx⟩]
  · haveI : CompactSpace C := isCompact_iff_compactSpace.mp hC
    haveI : Nonempty C := ⟨⟨x₀, hx₀⟩⟩
    obtain ⟨y₁, -, hy₁'⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
      (continuous_const.add (continuous_const.sub hψc) :
        Continuous fun y : C => 1 + (a₀ - ψ y)).continuousOn
    have hy₁ : ∀ y : C, 1 + (a₀ - ψ y₁) ≤ 1 + (a₀ - ψ y) := fun y =>
      isMinOn_iff.mp hy₁' y (Set.mem_univ y)
    have hδ : 0 < 1 + (a₀ - ψ y₁) := by
      by_contra hle
      push Not at hle
      have hlog : IsLogDiscrepancy sX n K (f y₁) D.valuation (1 + (a₀ - ψ y₁)) :=
        ⟨_, hdisc y₁, rfl⟩
      have hlcy₁ := hlc y₁ y₁.2
      have hNK : IsNonKltCentre sX (f y₁) (D.center : Set X) :=
        ⟨⟨hlcy₁.1.isNormalVariety, fun P => (hlcy₁.1.isBoundary P).1,
          n, K, hK, hKD y₁ y₁.2⟩, D, n, K, _, rfl, hlog, hle⟩
      have hx : D.f D.E.genericPoint ∉ (H.supp : Set X) := fun hxm =>
        hW y₁ y₁.2 _ hNK ((center_subset_iff_mem H.supp.isClosed D).mpr hxm)
      exact hpos.ne' (IsMultiplicityAlong.eq_zero_of_notMem_supp hHpres hx)
    refine ⟨(1 + (a₀ - ψ y₁)) / μH, div_pos hδ hpos, fun x hx η hη a ha => ?_⟩
    have h1 := (hdisc' ⟨x, hx⟩ η).eq ha
    have h2 : η * μH ≤ 1 + (a₀ - ψ y₁) := (le_div_iff₀ hpos).mp hη.2
    have h3 := hy₁ ⟨x, hx⟩
    linarith

/-- The prime divisors occurring in the divisors `f x` of an affine family form a finite set. -/
private theorem exists_finset_support_affine {E : Type*} [NormedAddCommGroup E]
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
private theorem exists_pos_forall_add_mul_le_one {E : Type*} [TopologicalSpace E] {g : E → ℝ}
    (hg : Continuous g) {C : Set E} (hC : IsCompact C) (h : ∀ x ∈ C, g x < 1) {c : ℝ}
    (hc : 0 < c) : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) ε, g x + η * c ≤ 1 := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  obtain ⟨x₁, hx₁, hmax⟩ := hC.exists_isMaxOn hne hg.continuousOn
  refine ⟨(1 - g x₁) / c, div_pos (sub_pos.mpr (h x₁ hx₁)) hc, fun x hx η hη => ?_⟩
  have h1 : η * c ≤ 1 - g x₁ := (le_div_iff₀ hc).mp hη.2
  have h2 : g x ≤ g x₁ := isMaxOn_iff.mp hmax x hx
  linarith

/-- A component of `H` has coefficient `< 1` in every `f x`: otherwise it would be a non-klt
centre inside `Supp H`. -/
private theorem coeff_lt_one_of_coeff_ne_zero [PerfectField k] (hX : IsNormalVariety k sX)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ H : RDivisor X}
    (hΔ : IsLogCanonical sX n K Δ)
    (hW : ∀ W : Set X, IsNonKltCentre sX Δ W → ¬ W ⊆ (H.supp : Set X))
    {P : MMP.Mori.PrimeDivisor X} (hP : H.coeff P ≠ 0) : Δ.coeff P < 1 := by
  refine lt_of_le_of_ne (hΔ.1.isBoundary P).2 fun h1 => ?_
  let DP : ProperDivisorOver k sX :=
    ⟨DivisorOver.ofPrimeDivisor k hX P, (inferInstance : IsProper (𝟙 X))⟩
  obtain ⟨a, ha⟩ := exists_isDiscrepancy_of_isCartierCombination hX hK hΔ.2.2.1 DP
  have hval : DP.valuation = P.divisorialValuation :=
    Valuation.ext fun φ => by
      change P.divisorialValuation (functionFieldMap (𝟙 X) φ) = _
      rw [functionFieldMap_id_apply]
  have ha' : a = -1 := by
    have := IsDiscrepancy.eq_neg_coeff (hval ▸ ha)
    rw [this, h1]
  have hlog : IsLogDiscrepancy sX n K Δ DP.valuation (1 + a) := ⟨a, ha, rfl⟩
  have hNK : IsNonKltCentre sX Δ (DP.center : Set X) :=
    ⟨⟨hX, fun Q => (hΔ.1.isBoundary Q).1, n, K, hK, hΔ.2.2.1⟩, DP, n, K, _, rfl, hlog,
      by rw [ha']; norm_num⟩
  refine hW _ hNK ((center_subset_iff_mem H.supp.isClosed DP).mpr ?_)
  exact DivisorWithCoeffs.support_subset_supp hP (by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact subset_closure rfl)

/-- Adding a small multiple of `H` to each member of the family keeps it a family of
boundaries. -/
private theorem exists_pos_forall_isBoundary_add_smul_of_isCompact [PerfectField k]
    (hX : IsNormalVariety k sX) {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ᵃ[ℝ] RDivisor X) {C : Set E} (hC : IsCompact C)
    (hlc : ∀ x ∈ C, IsLogCanonical sX n K (f x)) {H : RDivisor X} (hH : 0 ≤ H)
    (hW : ∀ x ∈ C, ∀ W : Set X, IsNonKltCentre sX (f x) W → ¬ W ⊆ (H.supp : Set X)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) ε, IsBoundary (f x + η • H) := by
  classical
  have hcoeff : ∀ P : MMP.Mori.PrimeDivisor X, ∃ ε : ℝ, 0 < ε ∧
      (H.coeff P ≠ 0 → ∀ x ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) ε, (f x).coeff P + η * H.coeff P ≤ 1) :=
    fun P => by
    by_cases hP : H.coeff P = 0
    · exact ⟨1, one_pos, fun h => absurd hP h⟩
    · have hpos : 0 < H.coeff P := lt_of_le_of_ne (hH P) (Ne.symm hP)
      have hcont : Continuous fun x => (f x).coeff P :=
        ((Finsupp.lapply (R := ℝ) P).toAffineMap.comp f).continuous_of_finiteDimensional
      obtain ⟨ε, hε, hε'⟩ := exists_pos_forall_add_mul_le_one hcont hC
        (fun x hx => coeff_lt_one_of_coeff_ne_zero hX hK (hlc x hx) (hW x hx) hP) hpos
      exact ⟨ε, hε, fun _ => hε'⟩
  choose ε hε hε' using hcoeff
  obtain ⟨ε₀, hε₀, hle⟩ :=
    Finset.exists_pos_forall_le_of_forall_pos H.support ε fun P _ => hε P
  refine ⟨ε₀, hε₀, fun x hx η hη P => ?_⟩
  have hc : (f x + η • H).coeff P = (f x).coeff P + η * H.coeff P := by
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, smul_eq_mul]
  rw [hc]
  have hb := (hlc x hx).1.isBoundary P
  refine ⟨add_nonneg hb.1 (mul_nonneg hη.1 (hH P)), ?_⟩
  by_cases hP : H.coeff P = 0
  · rw [hP, mul_zero, add_zero]
    exact hb.2
  · exact hε' P hP x hx η ⟨hη.1, hη.2.trans (hle P (Finsupp.mem_support_iff.mpr hP))⟩

end MultiplicityVanishing

/-- **Adding a divisor avoiding the non-klt centres of a compact family keeps lc.** Let `X` be a
normal variety over a field of characteristic zero with canonical divisor `K` of dimension `n`,
`f : E →ᵃ[ℝ] RDivisor X` an affine map from a finite-dimensional real normed space and `C ⊆ E`
compact, such that `(X, f x)` is log canonical for every `x ∈ C`. Let `H` be an effective
`ℝ`-Cartier divisor whose support contains no non-klt centre of any `(X, f x)`, `x ∈ C`. Then
there is `η₀ > 0` such that `(X, f x + η H)` is log canonical for every `x ∈ C` and
`0 ≤ η ≤ η₀`. -/
@[mmp "lem_bcv_add_divisor_avoiding_centres"]
public theorem exists_pos_forall_isLogCanonical_add_smul_of_isCompact
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ᵃ[ℝ] RDivisor X) {C : Set E} (hC : IsCompact C)
    (hlc : ∀ x ∈ C, IsLogCanonical sX n K (f x))
    {H : RDivisor X} (hH : H.IsEffective) (hHC : IsCartierCombination H)
    (hW : ∀ x ∈ C, ∀ W : Set X, IsNonKltCentre sX (f x) W → ¬ W ⊆ (H.supp : Set X)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ x ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) η₀,
      IsLogCanonical sX n K (f x + η • H) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, one_pos, fun x hx => absurd hx (Set.notMem_empty x)⟩
  have hlc₀ := hlc x₀ hx₀
  have hX : IsNormalVariety k sX := hlc₀.1.isNormalVariety
  have hK : K.IsCanonicalDivisor sX n := hlc₀.2.1
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  have hH' : 0 ≤ H := fun P => hH P
  obtain ⟨S₀, hS₀⟩ := exists_finset_support_affine f
  obtain ⟨Y, g, hres, -, hsnc, -⟩ :=
    MMP.Resolution.exists_isLogResolution_isIso_restrict_of_isSNCClosedSubset sX hX
      (S₀ ∪ H.support)
  have hsupp : ∀ (x : E) (η : ℝ), (f x + η • H).support ⊆ S₀ ∪ H.support := fun x η P hP => by
    rcases Finset.mem_union.mp (Finsupp.support_add hP) with h | h
    · exact Finset.mem_union_left _ (hS₀ x h)
    · exact Finset.mem_union_right _ (Finsupp.support_smul h)
  obtain ⟨εB, hεB, hbd⟩ :=
    exists_pos_forall_isBoundary_add_smul_of_isCompact hX hK f hC hlc hH' hW
  have hlr : ∀ x ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) εB, MMP.Flips.IsLogResolution sX (f x + η • H) g :=
    fun x hx η hη =>
      MMP.Intersection.isLogResolution_of_isSNCClosedSubset_rdivisor hn (S₀ ∪ H.support)
        (hsupp x η) ⟨hX, hbd x hx η hη⟩ hres hsnc
  obtain ⟨-, -, -, -, hb0, G, -, hGiff, -⟩ := hlr x₀ hx₀ 0 ⟨le_rfl, hεB.le⟩
  have hkey : ∀ P : MMP.Mori.PrimeDivisor Y, ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ C, ∀ η ∈ Set.Icc (0 : ℝ) ε,
      ∀ (hY : IsNormalVariety k (g ≫ sX)) (hb : IsBirationalMorphism g) (hp : IsProper g)
        (a : ℝ), IsDiscrepancy sX n K (f x + η • H)
          (ProperDivisorOver.mk ⟨Y, g, hY, hb, P⟩ hp).valuation a → -1 ≤ a := fun P => by
    by_cases hP : IsNormalVariety k (g ≫ sX) ∧ IsBirationalMorphism g ∧ IsProper g
    · obtain ⟨hY, hb, hp⟩ := hP
      obtain ⟨ε, hε, hε'⟩ := exists_pos_forall_isDiscrepancy_add_smul_of_isCompact hX hK f hC hlc
        hH' hHC hW (ProperDivisorOver.mk ⟨Y, g, hY, hb, P⟩ hp)
      exact ⟨ε, hε, fun x hx η hη hY' hb' hp' a ha => hε' x hx η hη a ha⟩
    · exact ⟨1, one_pos, fun x hx η hη hY hb hp => absurd ⟨hY, hb, hp⟩ hP⟩
  choose ε hε hε' using hkey
  obtain ⟨ε₂, hε₂, hle₂⟩ :=
    Finset.exists_pos_forall_le_of_forall_pos G.support ε fun P _ => hε P
  refine ⟨min εB ε₂, lt_min hεB hε₂, fun x hx η hη => ?_⟩
  have hη1 : η ∈ Set.Icc (0 : ℝ) εB := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have hKD : IsCartierCombination (Divisor.toRDivisor K + (f x + η • H)) := by
    have := (hlc x hx).2.2.1.smul_add_smul hHC 1 η
    rwa [show (1 : ℝ) • (Divisor.toRDivisor K + f x) + η • H =
      Divisor.toRDivisor K + (f x + η • H) by module] at this
  exact isLogCanonical_of_isLogResolution sX hK hKD g (hlr x hx η hη1)
    fun hY hb hp P hP a ha => by
      have h1 : G.coeff P = 1 := (hGiff P).mpr (Or.inr ⟨hY, hb, hp, hP⟩)
      have hPG : P ∈ G.support := Finsupp.mem_support_iff.mpr fun h0 => by
        rw [DivisorWithCoeffs.coeff_apply, h0] at h1
        exact absurd h1 (by norm_num)
      exact hε' P x hx η ⟨hη.1, hη.2.trans ((min_le_right _ _).trans (hle₂ P hPG))⟩ hY hb hp a ha

end MMP.BCHM
