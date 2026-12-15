module
public import MMP.AlgebraicGeometry.Bertini.VeryGeneralMember
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.QLinearEquivalence
public import MMP.AlgebraicGeometry.Variety.NotCountableUnionClosed
public import MMP.AlgebraicGeometry.Positivity.RationalRelativeAmpleAffine
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierMultiples
public import StacksFrontier.AlgebraicGeometry.IncidenceDistinctPairs.FibreDimension
public import StacksFrontier.AlgebraicGeometry.Intersection.Projections.GeneralLineProperIntersectionOfCodimension

/-!
# Very general members of an ample `ℚ`-class exist

Let `X` be a normal projective variety over an uncountable algebraically closed field `k`, `A₀` an
ample `ℚ`-divisor on `X` and `𝒢` a set of `ℚ`-divisors on `X` containing a very general member of
the class of `A₀` (`BCHM.ContainsVeryGeneralMember`). Some ample `ℚ`-divisor `A ∈ 𝒢` has the form
`A = (1 / m) A'` with `m ≥ 2` an integer and `A'` an effective Cartier divisor linearly equivalent
to `m A₀`, and satisfies `A ∼_ℚ A₀`.

## Main results

* `BCHM.ContainsVeryGeneralMember.exists_mem_isRelativelyAmple`: if `𝒢` contains a very general
  member of the class of an ample `ℚ`-divisor `A₀`, then `𝒢` contains an ample `ℚ`-divisor
  `A = (1 / m) A'` with `A'` an effective Cartier divisor, `A' ∼ m A₀` and `A ∼_ℚ A₀`.

## Implementation notes

The base field `k` of `BCHM.ContainsVeryGeneralMember.exists_mem_isRelativelyAmple` is any
uncountable algebraically closed field, whereas [BCHM] works over `ℂ`. Uncountability of `k` makes
a very general subset of `|m A₀|` nonempty. Over a countable field and for `X` of positive
dimension, `|m A₀|` has countably many closed points, each a proper closed subset, so
`BCHM.ContainsVeryGeneralMember sX A₀ ∅` holds and `𝒢 = ∅` has no ample member.

Ampleness of `A₀` and of `A` is `Flips.IsRelativelyAmple` along the structure morphism
`sX : X ⟶ Spec k`, applied to `A₀.toRDivisor` and `A.toRDivisor`. No `ℚ`-Cartier hypothesis on
`A₀` is imposed: an ample `ℚ`-divisor has an ample Cartier multiple. The `ℚ`-divisor `m A₀` need
not be integral for every `m`, and the linear equivalence `A' ∼ m A₀` is stated through an integral
divisor `H` with `H = m A₀`, the form used by `BCHM.ContainsVeryGeneralMember`. The `ℚ`-linear
equivalence `A ∼_ℚ A₀` is `Mori.RDivisor.QLinearlyEquivalent`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori

/-- **Very general members exist.** Let `X` be a normal projective variety over an uncountable
algebraically closed field `k`, `A₀` an ample `ℚ`-divisor on `X` and `𝒢` a set of `ℚ`-divisors
containing a very general member of the class of `A₀`. The set `𝒢` contains an ample `ℚ`-divisor
`A = (1 / m) A'` with `m ≥ 2`, `A'` an effective Cartier divisor, `A' ∼ H` for the divisor
`H = m A₀`, and `A ∼_ℚ A₀`. -/
@[mmp "lem_bnv_member_exists"]
public theorem ContainsVeryGeneralMember.exists_mem_isRelativelyAmple
    {k : Type u} [Field k] [IsAlgClosed k] [Uncountable k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral X] (hX : Mori.IsProjectiveVariety k sX) {A₀ : QDivisor X}
    (hA₀ : Flips.IsRelativelyAmple sX A₀.toRDivisor) {𝒢 : Set (QDivisor X)}
    (h𝒢 : ContainsVeryGeneralMember sX A₀ 𝒢) :
    ∃ A ∈ 𝒢, ∃ (m : ℕ) (A' H : Divisor X), 2 ≤ m ∧ 0 ≤ A' ∧ A'.IsCartier ∧
      Divisor.toQDivisor H = (m : ℚ) • A₀ ∧ A'.LinearlyEquivalent H ∧
      A = (m : ℚ)⁻¹ • Divisor.toQDivisor A' ∧
      Flips.IsRelativelyAmple sX A.toRDivisor ∧
      A.toRDivisor.QLinearlyEquivalent A₀.toRDivisor := by
  classical
  obtain ⟨c, hc, L, hLeq, hLc, hLa⟩ := MMP.Mori.QDivisor.isAmple_of_isRelativelyAmple hA₀
  obtain ⟨n₀, hn₀⟩ :=
    hLa.exists_forall_ge_forall_mem_nonvanishingOpen (F := 0) Divisor.isCartier_zero
  obtain ⟨d₀, hd₀⟩ := Filter.eventually_atTop.1 (hLa.eventually_isVeryAmple_nsmul (sX := sX))
  set N : ℕ := max (max n₀ d₀) 2 with hN
  have hN2 : 2 ≤ N := le_max_right _ _
  obtain ⟨M, s, hs⟩ := hn₀ N (le_trans (le_max_left _ _) (le_max_left _ _))
  have hva := hd₀ N (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨D, hDe, hDc, M, s, hs⟩ : ∃ (D : Divisor X), D = N • L ∧
      ∃ (hDc : D.IsCartier) (M : ℕ) (s : Fin (M + 1) → D.divisorialSubmodule ⊤),
        haveI := hDc.isInvertibleModule_divisorialSheaf
        ∀ x : X, ∃ i, x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X D.divisorialSheaf (s i) :=
    ⟨N • L + 0, add_zero _, (hLc.nsmul N).add Divisor.isCartier_zero, M, s, hs⟩
  subst hDe
  haveI := hDc.isInvertibleModule_divisorialSheaf
  letI : Module k ((N • L).divisorialSubmodule ⊤) :=
    Module.compHom _ (scalarsToGlobalSections k sX)
  haveI hfin : Module.Finite k ((N • L).divisorialSubmodule ⊤) :=
    hDc.finite_divisorialSubmodule_top sX
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨i₀, hi₀⟩ := hs x₀
  have hs0 : s i₀ ≠ 0 := by
    intro h0
    rw [h0] at hi₀
    change x₀ ∈ Stacks.Ample.nonvanishingLocus (N • L).divisorialSheaf 0 at hi₀
    rw [Stacks.Ample.nonvanishingLocus_zero] at hi₀
    exact hi₀
  haveI : Nontrivial ((N • L).divisorialSubmodule ⊤) := ⟨⟨s i₀, 0, hs0⟩⟩
  have hm : 2 ≤ N * c := by nlinarith
  have hHq : Divisor.toQDivisor (N • L) = ((N * c : ℕ) : ℚ) • A₀ := by
    rw [map_nsmul, hLeq, Nat.cast_mul, mul_smul]
    exact (Nat.cast_smul_eq_nsmul ℚ N _).symm
  obtain ⟨Z, hZ, hsub⟩ := h𝒢 (N * c) hm (N • L) hHq hDc hva hfin
  obtain ⟨M', hM'⟩ : ∃ M', Module.finrank k ((N • L).divisorialSubmodule ⊤) = M' + 1 :=
    ⟨Module.finrank k ((N • L).divisorialSubmodule ⊤) - 1, by
      have := Module.finrank_pos (R := k) (M := (N • L).divisorialSubmodule ⊤)
      omega⟩
  haveI : FiniteDimensional k (Module.Dual k ((N • L).divisorialSubmodule ⊤)) := inferInstance
  have hfr : Module.finrank k (Module.Dual k ((N • L).divisorialSubmodule ⊤)) =
      (Module.finrank k ((N • L).divisorialSubmodule ⊤) - 1) + 1 := by
    rw [Subspace.dual_finrank_eq]
    omega
  haveI : Nontrivial (Module.Dual k ((N • L).divisorialSubmodule ⊤)) :=
    Module.nontrivial_of_finrank_pos (R := k) (by rw [Subspace.dual_finrank_eq]; omega)
  haveI : IrreducibleSpace
      (projectiveSpaceOfModule k (Module.Dual k ((N • L).divisorialSubmodule ⊤))) :=
    ProjectiveSpaceOfModule.irreducibleSpace_projectiveSpaceOfModule_of_finrank_eq k _ hfr
  obtain ⟨p, hpc, hp⟩ := Scheme.exists_mem_closedPoints_forall_notMem
    (projectiveSpaceOfModuleToSpec k (Module.Dual k ((N • L).divisorialSubmodule ⊤))) Z
    (fun i => (hZ i).1) (fun i => (hZ i).2)
  have hpS := hsub ⟨hpc, fun h => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
    exact hp i hi⟩
  obtain ⟨σ, hσ, hσq⟩ : ∃ (σ : (N • L).divisorialSubmodule ⊤) (hσ : σ ≠ 0),
      Projectivization.mapEquiv (Module.evalEquiv k ((N • L).divisorialSubmodule ⊤)).symm
        ((ProjectiveSpaceOfModule.closedPointsEquivDual k _).symm ⟨p, hpc⟩) =
        Projectivization.mk k σ hσ :=
    ⟨_, Projectivization.rep_nonzero _, (Projectivization.mk_rep _).symm⟩
  have hmem := hpS hpc σ hσ hσq
  set u := (Divisor.isUnit_sectionToRationalFunctions hσ).unit with hu
  have hA'eq : (N • L).zeroDivisor σ hσ = principalDivisor u + N • L :=
    Divisor.zeroDivisor_eq _ σ hσ
  have hA'c : ((N • L).zeroDivisor σ hσ).IsCartier := by
    rw [hA'eq]
    exact (Divisor.isCartier_principalDivisor _).add hDc
  have hA'amp : haveI := hA'c.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X ((N • L).zeroDivisor σ hσ).divisorialSheaf := by
    haveI := hA'c.isInvertibleModule_divisorialSheaf
    have hDamp : Stacks.Ample.IsAmple X (N • L).divisorialSheaf := hLa.nsmul N (by omega)
    exact (Stacks.RelativeVeryAmple.isAmple_congr _ _
      (Divisor.divisorialSheafMulIso (D := N • L) (D' := (N • L).zeroDivisor σ hσ) u⁻¹
        (fun E => by
          rw [hA'eq, DivisorWithCoeffs.coeff_add, coeff_principalDivisor, PrimeDivisor.ord_inv]
          ring))).mp hDamp
  have hrel : Flips.IsRelativelyAmpleCartier sX ((N • L).zeroDivisor σ hσ) := by
    have := hA'c.isInvertibleModule_divisorialSheaf
    have h := (Stacks.AmpleRelativeFiniteType.tfae_six sX
      ((N • L).zeroDivisor σ hσ).divisorialSheaf).out 1 2
    exact ⟨hA'c, (h.1 hA'amp).2⟩
  have hcoeff : ∀ P : Mori.PrimeDivisor X,
      (((N • L).zeroDivisor σ hσ).coeff P : ℤ) = P.ord u + N * L.coeff P := by
    intro P
    have := congrArg (fun D : Divisor X => DivisorWithCoeffs.coeff D P) hA'eq
    simpa [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, coeff_principalDivisor]
      using this
  have hLP : ∀ P : Mori.PrimeDivisor X, ((L.coeff P : ℤ) : ℚ) = c * A₀.coeff P := by
    intro P
    have := congrArg (fun q : QDivisor X => DivisorWithCoeffs.coeff q P) hLeq
    simpa [DivisorWithCoeffs.coeff_smul, Divisor.coeff_toQDivisor] using this
  have hmpos : ((N * c : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨_, hmem, N * c, (N • L).zeroDivisor σ hσ, N • L, hm,
    Divisor.zeroDivisor_nonneg _ σ hσ, hA'c, hHq, ⟨u, by rw [hA'eq]; abel⟩, rfl, ?_, ?_⟩
  · refine ⟨1, fun _ => (((N * c : ℕ) : ℝ))⁻¹, fun _ => (N • L).zeroDivisor σ hσ, le_rfl,
      fun _ => by positivity, fun _ => hrel, ?_⟩
    ext P
    simp [QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor, Divisor.coeff_toQDivisor,
      DivisorWithCoeffs.coeff_smul]
  · refine ⟨1, fun _ => (((N * c : ℕ) : ℚ))⁻¹, fun _ => u, ?_⟩
    ext P
    have h1 := hcoeff P
    have h2 := hLP P
    simp only [Finset.univ_unique, Finset.sum_singleton]
    change DivisorWithCoeffs.coeff _ P = DivisorWithCoeffs.coeff _ P
    simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_add,
      DivisorWithCoeffs.coeff_smul, QDivisor.coeff_toRDivisor, Divisor.coeff_toRDivisor,
      Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul]
    have h1' : ((((N • L).zeroDivisor σ hσ).coeff P : ℤ) : ℝ) =
        (P.ord u : ℝ) + N * (L.coeff P : ℝ) := by exact_mod_cast h1
    have h2' : (L.coeff P : ℝ) = (c : ℝ) * ((A₀.coeff P : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast
    rw [h1', h2']
    have hc0 : (c : ℝ) ≠ 0 := by positivity
    have hN0 : (N : ℝ) ≠ 0 := by
      have : 0 < N := by omega
      positivity
    field_simp
    ring

end MMP.BCHM
