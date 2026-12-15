module
public import MMP.AlgebraicGeometry.Singularities.KltCrepantCoefficients
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafProperPushforward
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward

/-!
# Push-forward of a round-up divisor on a birational model of a klt pair

Let `(X, Θ)` be a Kawamata log terminal pair (`Flips.IsKawamataLogTerminal`) with canonical divisor
`K_X`, `N` a divisor on `X` such that `P' = N - K_X - Θ` is `ℝ`-Cartier, and `g : W ⟶ X` a proper
birational morphism from a normal variety with a canonical divisor `K_W` such that `g_* K_W = K_X`.
Put `M = K_W + ⌈g^*P'⌉`. Then `g_* 𝒪_W(M) = 𝒪_X(N)` as subsheaves of the constant sheaf of rational
functions `k(X) = k(W)`.

Writing `K_W + Γ = g^*(K_X + Θ)`, every coefficient of `Γ` is `< 1` by
`Flips.IsKawamataLogTerminal.coeff_lt_one_of_isRCartierPullback`. Since `N = (K_X + Θ) + P'` is
`ℝ`-Cartier, `g^*N = K_W + Γ + g^*P'`, so `M - g^*N = (⌈g^*P'⌉ - g^*P') - Γ`; hence `M ≥ ⌊g^*N⌋`,
and `M` agrees with `N` along the strict transform of every prime divisor of `X`, so `g_* M = N`,
and `Mori.Divisor.mem_divisorialSubmodule_iff_of_roundDown_le` gives the equality of sheaves.

## Main results

* `Flips.IsKawamataLogTerminal.mem_divisorialSubmodule_iff_mem_canonical_add_roundUp`: for every
  open `U ⊆ X`, a rational function `φ` is a section of `𝒪_X(N)` over `U` if and only if `g^*φ` is
  a section of `𝒪_W(K_W + ⌈g^*P'⌉)` over `g⁻¹(U)`.

## Implementation notes

The pull-back `g^*P'` is an `ℝ`-divisor `P` with `Flips.IsRCartierPullback g (N - K_X - Θ) P`,
which also records that `P'` is `ℝ`-Cartier.

The equality of subsheaves of `k(X)` is stated section by section: for every open `U ⊆ X` and every
`φ ∈ k(X)`, the restriction of `φ` to `U` lies in `Mori.Divisor.divisorialSubmodule N U` if and
only if the restriction of the image `g^*φ ∈ k(W)` of `φ` to `g⁻¹(U)` lies in
`Mori.Divisor.divisorialSubmodule (K_W + ⌈P⌉) (g⁻¹(U))`.

In Kollár–Mori, 2.70, `Θ` is a `ℚ`-divisor with `K_X + Θ` and `P'` `ℚ`-Cartier, over `ℂ`, and `g`
is a log resolution. Here `Θ` is an `ℝ`-divisor, `K_X + Θ` and `P'` are `ℝ`-Cartier (the klt
condition `Flips.IsKawamataLogTerminal` is for `ℝ`-divisors), the base field is any perfect field,
and `g` is any proper birational morphism from a normal variety.

## References

* J. Kollár, S. Mori, *Birational geometry of algebraic varieties*, 2.70.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- **The round-up divisor pushes forward to `N`.** Let `(X, Θ)` be a klt pair over a perfect
field with canonical divisor `K`, `N` a divisor on `X` such that `P' = N - K - Θ` is `ℝ`-Cartier,
`g : W ⟶ X` a proper birational morphism from a normal variety, `K_W` a canonical divisor of `W`
with `g_* K_W = K`, and `P = g^*P'`. Then `g_* 𝒪_W(K_W + ⌈P⌉) = 𝒪_X(N)` inside `k(X) = k(W)`:
for every open `U ⊆ X`, a rational function `φ` is a section of `𝒪_X(N)` over `U` if and only if
`g^*φ` is a section of `𝒪_W(K_W + ⌈P⌉)` over `g⁻¹(U)`. -/
@[mmp "lem_bnv_roundup_pushforward"]
public theorem IsKawamataLogTerminal.mem_divisorialSubmodule_iff_mem_canonical_add_roundUp
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {n : ℕ} {K : Divisor X} {Θ : RDivisor X} (hklt : IsKawamataLogTerminal sX n K Θ)
    {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] (g : W ⟶ X)
    [IsProper g] (hW : IsNormalVariety k (g ≫ sX)) (hg : IsBirationalMorphism g)
    {K_W : Divisor W} (hKW : K_W.IsCanonicalDivisor (g ≫ sX) n)
    (hpush : RationalMap.transformDivisor (X := W) g.toRationalMap K_W = K)
    {N : Divisor X} {P : RDivisor W}
    (hP : IsRCartierPullback g (Divisor.toRDivisor N - Divisor.toRDivisor K - Θ) P)
    (U : X.Opens) (φ : X.functionField) :
    haveI := hg.isDominant
    (rationalFunctionsPresheaf X).map (homOfLE le_top : U ⟶ ⊤).op
        ((rationalFunctionsPresheafTopEquiv X).symm
          ((rationalFunctionsEquivFunctionField X).symm φ)) ∈ N.divisorialSubmodule U ↔
      (rationalFunctionsPresheaf W).map (homOfLE le_top : g ⁻¹ᵁ U ⟶ ⊤).op
          ((rationalFunctionsPresheafTopEquiv W).symm
            ((rationalFunctionsEquivFunctionField W).symm (functionFieldMap g φ))) ∈
        (K_W + P.roundUp).divisorialSubmodule (g ⁻¹ᵁ U) := by
  classical
  have hX : IsNormalVariety k sX := hklt.1.isNormalVariety
  haveI : IsDominant g := hg.isDominant
  haveI : CompactSpace W := by
    haveI := hW.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (g ≫ sX)
  obtain ⟨m, r, L, hLc, hKΘ⟩ := hklt.2.2.1
  have hex : ∀ j, ∃ (hB : ∀ Z : irreducibleComponents W,
      g (componentGenericPoint W Z) ∉ (L j).supp) (L' : Divisor W), (L j).IsPullback g hB L' :=
    fun j => by
      have hB := MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant g (L j)
      obtain ⟨L', h⟩ := (hLc j).exists_isPullback hB
      exact ⟨hB, L', h⟩
  choose hB L' hpb using hex
  let Q : RDivisor W := ∑ j, r j • Divisor.toRDivisor (L' j)
  have hQ : IsRCartierPullback g (Divisor.toRDivisor K + Θ) Q :=
    ⟨m, r, L, L', hLc, by simpa only [toRDivisor_eq_mapCoeffs] using hKΘ,
      fun j => ⟨hB j, hpb j⟩, rfl⟩
  have hΓ : IsRCartierPullback g (Divisor.toRDivisor K + Θ)
      (Divisor.toRDivisor K_W + (Q - Divisor.toRDivisor K_W)) := by
    rwa [add_sub_cancel]
  have hlt := IsKawamataLogTerminal.coeff_lt_one_of_isRCartierPullback hklt g hW hg hKW hpush hΓ
  have hT : IsRCartierPullback g (Divisor.toRDivisor N) (Q + P) := by
    have hT0 := IsRCartierPullback.smul_add_smul hQ hP 1 1
    have e1 : (1 : ℝ) • (Divisor.toRDivisor K + Θ) +
        (1 : ℝ) • (Divisor.toRDivisor N - Divisor.toRDivisor K - Θ) =
        Divisor.toRDivisor N := by
      rw [one_smul, one_smul]; abel
    rwa [e1, one_smul, one_smul] at hT0
  have hgQ := transformDivisor_of_isRCartierPullback hX hW hg hQ
  have hgP := transformDivisor_of_isRCartierPullback hX hW hg hP
  have cK : ∀ {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] (D : Divisor Y)
      (F : Mori.PrimeDivisor Y), (Divisor.toRDivisor D).coeff F = (D.coeff F : ℝ) :=
    fun _ _ => rfl
  refine MMP.Mori.Divisor.mem_divisorialSubmodule_iff_of_roundDown_le hX hW hg hT
    (M := K_W + P.roundUp) ?_ ?_ U φ
  · rw [Finsupp.le_def]
    intro F
    show (DivisorWithCoeffs.roundDown (Q + P)).coeff F ≤ (K_W + P.roundUp).coeff F
    have h1 := hlt F
    rw [DivisorWithCoeffs.coeff_sub, cK] at h1
    rw [DivisorWithCoeffs.coeff_roundDown, DivisorWithCoeffs.coeff_add,
      DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_roundUp]
    have h2 : ⌊Q.coeff F + P.coeff F⌋ < K_W.coeff F + ⌈P.coeff F⌉ + 1 := by
      rw [Int.floor_lt]
      push_cast
      have := Int.le_ceil (P.coeff F)
      linarith
    omega
  · refine DivisorWithCoeffs.ext' fun E => ?_
    obtain ⟨F, heq, hiso, htr⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hW hg E
    have h1 : (RationalMap.transformDivisor (X := W) g.toRationalMap (K_W + P.roundUp)).coeff E =
        (K_W + P.roundUp).coeff F := by
      rw [DivisorWithCoeffs.coeff_apply, htr (K_W + P.roundUp)]
      rfl
    have hK : K.coeff E = K_W.coeff F := by
      rw [← hpush, DivisorWithCoeffs.coeff_apply, htr K_W]
      rfl
    have hQE : (Divisor.toRDivisor K + Θ).coeff E = Q.coeff F := by
      have := htr Q
      rw [hgQ] at this
      exact this
    have hPE : (Divisor.toRDivisor N - Divisor.toRDivisor K - Θ).coeff E = P.coeff F := by
      have := htr P
      rw [hgP] at this
      exact this
    have hΘ0 := (hklt.1.isBoundary E).1
    have h2 := hlt F
    rw [DivisorWithCoeffs.coeff_sub, cK] at h2
    rw [DivisorWithCoeffs.coeff_add, cK] at hQE
    rw [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_sub, cK, cK] at hPE
    have hK' : (K.coeff E : ℝ) = K_W.coeff F := by exact_mod_cast hK
    have hc : ⌈P.coeff F⌉ = N.coeff E - K.coeff E := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [h1, DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_roundUp, hc]
    omega

end MMP.Flips
