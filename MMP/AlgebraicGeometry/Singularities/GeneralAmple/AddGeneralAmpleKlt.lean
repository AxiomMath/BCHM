module
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleLc
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleNonKltCentres

/-!
# Adding general ample divisors keeps a pair klt

Let `k` be a perfect field, `(X, Θ)` a Kawamata log terminal (klt) pair over `k`, `π : X → U` a
morphism of schemes, `(f, Σ, G)` a log resolution triple on `X` with `Supp Θ ⊆ G`, and
`A_1, …, A_l` a general family of ample `ℚ`-divisors over `U` with respect to `(f, Σ, G)`. For
real numbers `s_1, …, s_l` with `0 ≤ s_i ≤ 1`, the pair `(X, Θ + ∑ s_i A_i)` is klt.

## Main results

* `IsKawamataLogTerminal.add_sum_smul_of_isGeneralAmpleFamily`: adding general ample `ℚ`-divisors
  with coefficients in `[0, 1]` keeps a pair klt.

## Implementation notes

The general family is taken with respect to a family of triples `T`, and the condition
`Supp Θ ⊆ G` is imposed for one triple `T j = (f_j, Σ_j, G_j)` of `T`; a family general with
respect to a single triple is the case of a one-element index type. `Supp Θ ⊆ G` is stated for
the prime divisors: every prime divisor with nonzero coefficient in `Θ` has nonzero coefficient
in `G`.

The klt property of `Θ` and of `Θ + ∑ s_i A_i` is computed with one fixed canonical divisor `K`
of `X`, where `X` has dimension `n`. Properness of `π` and normality of `U` are not needed and
not assumed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

/-- **Adding general ample divisors keeps klt.** Let `(X, Θ)` be a klt pair over a perfect field,
computed with a canonical divisor `K` of dimension `n`, `T` a family of triples on `X` with
`Supp Θ ⊆ G_j` for the triple `T j = (f_j, Σ_j, G_j)`, `π : X → U` a morphism, and `A_i` a
general family of ample `ℚ`-divisors over `U` with respect to `T`. For real numbers `s_i` with
`0 ≤ s_i ≤ 1`, the pair `(X, Θ + ∑ s_i A_i)` is klt. -/
@[mmp "lem_bcv_general_ample_klt"]
public theorem IsKawamataLogTerminal.add_sum_smul_of_isGeneralAmpleFamily
    {k : Type u} [Field k] [PerfectField k] {X U : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {Θ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Θ)
    {π : X ⟶ U} {J : Type*} {T : J → LogResolutionTriple sX} (j : J)
    (hΘG : Θ.support ⊆ (T j).G.support)
    {ι : Type*} [Fintype ι] {A : ι → QDivisor X} (hA : IsGeneralAmpleFamily sX π T A)
    {s : ι → ℝ} (hs : ∀ i, s i ∈ Set.Icc (0 : ℝ) 1) :
    IsKawamataLogTerminal sX n K (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)) := by
  classical
  obtain ⟨hlv, hK, hKΘ, hall⟩ := id hklt
  have hlc : IsLogCanonical sX n K Θ :=
    ⟨hlv, hK, hKΘ, fun F hF a ha => by
      have := hall F hF (1 + a) ⟨a, ha, rfl⟩
      linarith⟩
  have hsupp : ∀ P, Θ.coeff P ≠ 0 → (T j).G.coeff P ≠ 0 := fun P hP =>
    Finsupp.mem_support_iff.1 (hΘG (Finsupp.mem_support_iff.2 hP))
  have hlc' := IsGeneralAmpleFamily.isLogCanonical_add_sum_smul hA hlc j hsupp
    (fun i => (hs i).1) (fun i => (hs i).2)
  obtain ⟨hlv', hK', hKΘ', -⟩ := id hlc'
  refine ⟨hlv', hK', hKΘ', fun F hF b hb => ?_⟩
  by_contra hb0
  replace hb0 : b ≤ 0 := not_lt.mp hb0
  obtain ⟨a, ha, rfl⟩ := id hb
  obtain ⟨-, -, -, E, -, -, -, -, hE, -, -⟩ := id ha
  have hpair : IsLogPair sX (Θ + ∑ i, s i • QDivisor.toRDivisor (A i)) :=
    ⟨hlv'.isNormalVariety, fun P => (hlv'.isBoundary P).1, ⟨n, K, hK', hKΘ'⟩⟩
  have hNK : IsNonKltCentre sX (Θ + ∑ i, s i • QDivisor.toRDivisor (A i))
      (E.center : Set X) :=
    ⟨hpair, E, n, K, 1 + a, rfl, by rw [hE]; exact hb, hb0⟩
  have hNK' := (IsGeneralAmpleFamily.isNonKltCentre_add_sum_smul_iff hA hlc j hsupp hs
    (E.center : Set X)).1 hNK
  obtain ⟨-, F', n', K', b', -, hb', hb'0⟩ := hNK'
  have hb'' := MMP.Flips.IsLogDiscrepancy.of_isCanonicalDivisor hK hKΘ hb'
  have hF' := MMP.Flips.ProperDivisorOver.hasNonemptyCenter F'
  have := hall _ hF' b' hb''
  linarith

end MMP.BCHM
