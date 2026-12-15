module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.CrepantBoundary
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimesOver
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.Defs
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.DiscriminantTransfer
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PullbackLcOffBoundary
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.ReducedPullbackLc
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.HorizontalBoundary
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimePullbackReduced
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.VerticalPrimeImage
public import MMP.AlgebraicGeometry.Divisor.ExceptionalTransform
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Singularities.BoundaryPerturbation
public import MMP.AlgebraicGeometry.Singularities.NonKltCentre.AddDivisorAvoidingCentresLcAux
public import MMP.AlgebraicGeometry.Positivity.RestrictOpenBase
public import MMP.AlgebraicGeometry.Divisor.EffectiveRCartierPositivity
public import MMP.AlgebraicGeometry.Morphisms.GenericSmoothness
import all MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimePullbackReduced

/-!
# The candidate log canonical threshold on a semistable root model is attained

Let `f : (X, B) → Y` be a klt-trivial fibration (`Flips.IsKltTrivialFibration`) of normal
projective complex varieties of dimension `n`, with rational `n`-form `Ω` on `X` and normalized
data `(b, φ, D)` (`Flips.IsNormalizedData`). Let `π : X̃ → X` be the normalization of `X` in the
function field `ℂ(X)(φ^{1/b})`. A semistable root model of `f` (`Flips.IsSemistableRootModel`)
provides a morphism `ρ : V → X̃` and a weakly semistable morphism `h : V → T` onto a smooth variety
`T` with simple normal crossings divisor `Σ_T`. Put `K_V = div_V((π ∘ ρ)^* Ω)` and let
`B_V = (π ∘ ρ)^*(K_X + B) - K_V` be the model boundary (`Flips.crepantBoundary`).

For a prime divisor `P` of `T` with generic point `η_P`, write `𝒬_P(h)` for the set of prime
divisors `Q` of `V` with `h(Q) = P`, and `S_P(h, B_V)` for the set of real numbers `t` for which
there is an open `U ∋ η_P` of `T` such that `(V, B_V|_{h⁻¹(U)} + t h^*P|_U)` is sub-lc over `U`
(`Flips.IsSubLcOver`). If `t₀` is the least of the numbers `1 - coeff_Q(B_V)`, `Q ∈ 𝒬_P(h)`, then
`t₀ ∈ S_P(h, B_V)`.

Near `h⁻¹(P)` the divisor `B_V + t₀ h^*P` lies below the reduced divisor `h^*P`, and `(V, h^*P)` is
sub-lc over a neighbourhood of `η_P`: by
`IsWeaklySemistableWithReducedFibres.isSubLcOver_restrictOpen_pullback` when `P` is a component of
`Σ_T`, and by `IsWeaklySemistableWithReducedFibres.isSubLcOver_restrictOpen_of_isPullback` when it
is not, `h` then being smooth over a neighbourhood of `η_P` disjoint from `Σ_T`. Since log
discrepancies decrease as the boundary grows, `(V, B_V + t₀ h^*P)` is sub-lc there as well.

## Main results

* `Flips.IsSemistableRootModel.mem_lcThresholdSet_crepantBoundary_of_isLeast`: the least value `t₀`
  of `1 - coeff_Q(B_V)`, `Q ∈ 𝒬_P(h)`, lies in `S_P(h, B_V)`.

## Implementation notes

* The minimum over the finite non-empty set `𝒬_P(h)` (`Mori.PrimeDivisor.primesOver h P`) is a
  number `t₀` with Mathlib's `IsLeast`; the conclusion holds for any such `t₀`.
* The threshold set `S_P(h, B_V)` is the set whose supremum defines `Flips.lcThresholdOver`,
  written out with the same data: an open `U ∋ η_P` with `h⁻¹(U)` non-empty on which `P|_U` is
  Cartier, and a pull-back `h^*P|_U` along `h ∣_ U`. The boundary is the `ℚ`-divisor
  `Flips.crepantBoundary` of `ρ ≫ π`, regarded as an `ℝ`-divisor.
* All varieties are over `ℂ`, the field over which
  `IsWeaklySemistableWithReducedFibres.isSubLcOver_restrictOpen_pullback` is stated.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

namespace MMP.Flips

open MMP.Mori

/-- The closed immersion of a prime divisor sends the generic point to the generic point. -/
private theorem subschemeι_genericPoint_aux {S : Scheme.{0}} [IsIntegral S] [IsLocallyNoetherian S]
    [IsNormal S] (Γ : Mori.PrimeDivisor S) :
    haveI : IsIntegral Γ.idealSheaf.subscheme := Γ.integral
    Γ.idealSheaf.subschemeι.base (genericPoint Γ.idealSheaf.subscheme) = Γ.genericPoint := by
  haveI : IsIntegral Γ.idealSheaf.subscheme := Γ.integral
  have hr : Set.range Γ.idealSheaf.subschemeι.base = (Γ.support : Set S) :=
    Scheme.IdealSheafData.range_subschemeι _
  have h1 : closure ({Γ.idealSheaf.subschemeι.base (genericPoint Γ.idealSheaf.subscheme)} :
      Set S) = closure {Γ.genericPoint} := by
    have hc : closure ({genericPoint Γ.idealSheaf.subscheme} : Set Γ.idealSheaf.subscheme) =
        Set.univ := genericPoint_spec _
    rw [← Set.image_singleton, Γ.idealSheaf.subschemeι.isClosedEmbedding.isClosedMap
      |>.closure_image_eq_of_continuous Γ.idealSheaf.subschemeι.base.hom.continuous, hc,
      Set.image_univ, hr, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  have g1 : IsGenericPoint (Γ.idealSheaf.subschemeι.base (genericPoint Γ.idealSheaf.subscheme))
      (closure {Γ.genericPoint}) := by rw [← h1]; exact isGenericPoint_closure
  exact g1.eq isGenericPoint_closure

/-- **Generic smoothness of a prime divisor.** Over a perfect field, every prime divisor of a
variety `T` meets some open `U` containing its generic point in a smooth scheme. -/
private theorem exists_open_isSmoothScheme_prime {k : Type} [Field k] [PerfectField k]
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] (P : Mori.PrimeDivisor T) :
    ∃ U : T.Opens, P.genericPoint ∈ U ∧
      IsSmoothScheme ((P.idealSheaf.subschemeι ⁻¹ᵁ U).ι ≫ P.idealSheaf.subschemeι ≫ sT) := by
  haveI : IsIntegral P.idealSheaf.subscheme := P.integral
  set ι := P.idealSheaf.subschemeι with hι
  set sZ := ι ≫ sT with hsZ
  haveI : LocallyOfFiniteType sZ := inferInstance
  have hS : (genericPoint P.idealSheaf.subscheme) ∈ (sZ.smoothLocus : Set P.idealSheaf.subscheme) :=
    sZ.genericPoint_mem_smoothLocus_of_perfectField
  obtain ⟨O, hO, hOS⟩ := ι.isClosedEmbedding.isInducing.isOpen_iff.mp sZ.smoothLocus.isOpen
  refine ⟨⟨O, hO⟩, ?_, ?_⟩
  · have : ι (genericPoint P.idealSheaf.subscheme) ∈ O := by
      show genericPoint P.idealSheaf.subscheme ∈ ι ⁻¹' O
      rw [hOS]; exact hS
    rw [← subschemeι_genericPoint_aux P]
    exact this
  · have hpre : ι ⁻¹ᵁ (⟨O, hO⟩ : T.Opens) = sZ.smoothLocus := SetLike.coe_injective hOS
    rw [hpre]
    have hsm : Smooth ((sZ.smoothLocus).ι ≫ sZ) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff,
        ← Scheme.Hom.preimage_smoothLocus_eq (sZ.smoothLocus).ι sZ, Scheme.Opens.ι_preimage_self]
    exact (MMP.Mori.isSmoothScheme_iff _).2 hsm

/-- **Sub-log-canonicity is inherited by smaller `ℝ`-Cartier boundaries.** If `(X, D)` is sub-lc
over `U` and `D' ≤ D` is a boundary on `f⁻¹(U)` with `K|_{f⁻¹(U)} + D'` `ℝ`-Cartier, then
`(X, D')` is sub-lc over `U`. -/
private theorem isSubLcOver_of_le {k : Type} [Field k] [PerfectField k]
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    [CompactSpace X] [LocallyOfFiniteType sX] {Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens)
    [Nonempty (f ⁻¹ᵁ U)] {n : ℕ} {K : Divisor X} {D D' : RDivisor (f ⁻¹ᵁ U)}
    (h : IsSubLcOver sX f U n K D)
    (hD' : IsCartierCombination (Divisor.toRDivisor (K.restrictOpen (f ⁻¹ᵁ U)) + D'))
    (hle : D' ≤ D) : IsSubLcOver sX f U n K D' := by
  haveI : IsDominant (f ⁻¹ᵁ U).ι :=
    Opens.isDominant_ι ((f ⁻¹ᵁ U).isOpen.dense (Set.nonempty_coe_sort.mp ‹_›))
  haveI : IsNoetherian X := {}
  haveI : CompactSpace (f ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  obtain ⟨hX, hK, hKD, hall⟩ := h
  have hXV : IsNormalVariety k ((f ⁻¹ᵁ U).ι ≫ sX) := hX.restrictOpen (f ⁻¹ᵁ U)
  unfold IsSubLcOver
  refine ⟨hX, hK, hD', fun E hE F hF b hb => ?_⟩
  obtain ⟨a', ha', rfl⟩ := hb
  obtain ⟨hKV, -, -, E', -, -, -, -, hv, -, -⟩ := id ha'
  obtain ⟨a, ha⟩ :=
    Helpers_lem_bcv_add_divisor_avoiding_centres.exists_isDiscrepancy_of_isCartierCombination
      hXV hKV hKD E'
  rw [hv] at ha
  have h1 := hall E hE F hF (1 + a) ⟨a, ha, rfl⟩
  have h2 := IsDiscrepancy.le_of_le ha ha' hle
  linarith

/-- A neighbourhood of the generic point of `P` over which the boundary is controlled: it meets
`Supp Σ_T` only in `P`, avoids `Supp Σ_T` when `P ⊄ Supp Σ_T`, and every vertical prime divisor
in the support of `B` whose generic point maps into it lies over `P`. -/
private theorem exists_open_avoiding {k : Type} [Field k] {V T : Scheme.{0}}
    [IsLocallyNoetherian V] [IsNormal V] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {SigmaT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h) (B : QDivisor V)
    (P : Mori.PrimeDivisor T) :
    ∃ U : T.Opens, P.genericPoint ∈ U ∧ (U : Set T) ∩ SigmaT.supp ⊆ P.support ∧
      (¬ (P.support : Set T) ⊆ SigmaT.supp → U ≤ (DivisorWithCoeffs.supp SigmaT).compl) ∧
      ∀ Q : Mori.PrimeDivisor V, B.coeff Q ≠ 0 → h Q.genericPoint ∈ U → ¬ Q.IsHorizontal h →
        Q ∈ PrimeDivisor.primesOver h P := by
  classical
  have hclos : ∀ E : Mori.PrimeDivisor T, IsClosed (E.support : Set T) := fun E => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]; exact isClosed_closure
  have hgen : ∀ E : Mori.PrimeDivisor T, E.genericPoint ∈ (E.support : Set T) := fun E => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact subset_closure rfl
  let S : Finset (Mori.PrimeDivisor V) :=
    B.support.filter fun Q => ¬ Q.IsHorizontal h ∧ Q ∉ PrimeDivisor.primesOver h P
  let C₁ : Set T := ⋃ Q ∈ S, closure {h Q.genericPoint}
  have hC₁ : IsClosed C₁ := (S.finite_toSet).isClosed_biUnion fun Q _ => isClosed_closure
  have hη₁ : P.genericPoint ∉ C₁ := by
    intro hmem
    obtain ⟨Q, hQS, hQ⟩ := Set.mem_iUnion₂.1 hmem
    have hQS' := Finset.mem_filter.1 hQS
    obtain ⟨P', hP'⟩ := hh.exists_genericPoint_eq_of_not_isHorizontal hQS'.2.1
    rw [hP', ← AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint] at hQ
    have hPP' : P = P' :=
      MMP.IsWeaklySemistableWithReducedFibres.eq_of_genericPoint_mem_support_aux hQ
    subst hPP'
    refine hQS'.2.2 ?_
    refine MMP.IsWeaklySemistableWithReducedFibres.mem_primesOver_of_map_genericPoint_mem hh P ?_
    rw [hP']; exact hgen P
  let C₂ : Set T := ⋃ E ∈ SigmaT.support.filter (· ≠ P), (E.support : Set T)
  have hC₂ : IsClosed C₂ := (Finset.finite_toSet _).isClosed_biUnion fun E _ => hclos E
  have hη₂ : P.genericPoint ∉ C₂ := by
    intro hmem
    obtain ⟨E, hES, hE⟩ := Set.mem_iUnion₂.1 hmem
    have hEP : P = E :=
      MMP.IsWeaklySemistableWithReducedFibres.eq_of_genericPoint_mem_support_aux hE
    exact (Finset.mem_filter.1 hES).2 hEP.symm
  obtain ⟨C₃, hC₃, hη₃, hC₃S⟩ : ∃ C₃ : Set T, IsClosed C₃ ∧ P.genericPoint ∉ C₃ ∧
      (¬ (P.support : Set T) ⊆ SigmaT.supp → (SigmaT.supp : Set T) ⊆ C₃) := by
    by_cases hP : (P.support : Set T) ⊆ SigmaT.supp
    · exact ⟨∅, isClosed_empty, by simp, fun h' => absurd hP h'⟩
    · refine ⟨SigmaT.supp, SigmaT.supp.isClosed, fun hm => hP ?_, fun _ => subset_rfl⟩
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
      exact closure_minimal (Set.singleton_subset_iff.2 hm) SigmaT.supp.isClosed
  refine ⟨⟨(C₁ ∪ C₂ ∪ C₃)ᶜ, (hC₁.union hC₂ |>.union hC₃).isOpen_compl⟩, ?_, ?_, ?_, ?_⟩
  · show P.genericPoint ∈ (C₁ ∪ C₂ ∪ C₃)ᶜ
    rintro ((h1 | h2) | h3)
    exacts [hη₁ h1, hη₂ h2, hη₃ h3]
  · rintro x ⟨hxU, hxS⟩
    change x ∈ (C₁ ∪ C₂ ∪ C₃)ᶜ at hxU
    obtain ⟨E, hEc, hxE⟩ := DivisorWithCoeffs.mem_supp_iff.1 hxS
    by_cases hEP : E = P
    · subst hEP; exact hxE
    · exfalso
      refine hxU (Or.inl (Or.inr ?_))
      exact Set.mem_iUnion₂.2 ⟨E, Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hEc, hEP⟩, hxE⟩
  · intro hP x hx
    intro hxS
    exact hx (Or.inr (hC₃S hP hxS))
  · intro Q hQ hQU hQh
    by_contra hQP
    refine hQU (Or.inl (Or.inl ?_))
    exact Set.mem_iUnion₂.2 ⟨Q, Finset.mem_filter.2
      ⟨Finsupp.mem_support_iff.2 hQ, hQh, hQP⟩, subset_closure rfl⟩

/-- A `ℚ`-Cartier `ℚ`-divisor is an `ℝ`-Cartier combination. -/
private theorem isCartierCombination_of_isQCartier_aux {X : Scheme.{0}} [IsLocallyNoetherian X]
    [IsNormal X] {B : QDivisor X} (hB : B.IsQCartier) :
    IsCartierCombination (QDivisor.toRDivisor B) := by
  obtain ⟨m₀, hm₀, M, hM, hMc⟩ := hB.exists_pos
  have hm₀r : (m₀ : ℝ) ≠ 0 := by exact_mod_cast hm₀.ne'
  have key : QDivisor.toRDivisor B = ∑ j : Fin 1, (m₀ : ℝ)⁻¹ • Divisor.toRDivisor M := by
    ext Γ
    have h1 := congrArg (fun G : QDivisor X => G.coeff Γ) hM
    simp only [Divisor.coeff_toQDivisor, DivisorWithCoeffs.coeff_smul, zsmul_eq_mul,
      Int.cast_natCast] at h1
    have h2 : (M.coeff Γ : ℝ) = m₀ * (B.coeff Γ : ℝ) := by exact_mod_cast h1
    simp only [QDivisor.coeff_toRDivisor, Fin.sum_univ_one, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toRDivisor, smul_eq_mul]
    rw [h2]
    field_simp
  exact ⟨1, fun _ => (m₀ : ℝ)⁻¹, fun _ => M, fun _ => hMc, by
    simpa only [toRDivisor_eq_mapCoeffs] using key⟩

/-- Restriction of an `ℝ`-Cartier divisor to an open set. -/
private theorem isCartierCombination_restrictOpen_aux {X : Scheme.{0}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] {D : RDivisor X} (hD : IsCartierCombination D)
    (W : X.Opens) [Nonempty W] [IsDominant W.ι] :
    IsCartierCombination (DivisorWithCoeffs.restrictOpen W D) := by
  obtain ⟨m, r, L, hL, hsum⟩ := hD
  refine ⟨m, r, fun j => (L j).restrictOpen W,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hL j) W, ?_⟩
  have hsum' : D = ∑ j, r j • Divisor.toRDivisor (L j) := hsum
  show DivisorWithCoeffs.restrictOpen W D =
    ∑ j, r j • Divisor.toRDivisor ((L j).restrictOpen W)
  ext P
  have key := congrArg
    (fun D : RDivisor X => D.coeff (OpenWeilRestriction.primeDivisorMap W.ι P)) hsum'
  simp only [coeff_sum_smul_toRDivisor] at key
  rw [DivisorWithCoeffs.coeff_restrictOpen, coeff_sum_smul_toRDivisor]
  simp only [DivisorWithCoeffs.coeff_restrictOpen]
  exact key

set_option maxHeartbeats 800000 in
/-- Let `h : V ⟶ T` be a weakly semistable morphism over `ℂ` and `(V, B)` a pair with
`K_V + B` `ℚ`-Cartier. If the coefficients of the horizontal prime divisors in `B` are `≤ 0` and
`t₀ + coeff_Q(B) ≤ 1` for the prime divisors `Q` over a prime divisor `P` of `T`, then there is an
open `U` containing the generic point of `P` such that `(V, B|_{h⁻¹(U)} + t₀ h^*P|_U)` is sub-lc
over `U`. -/
private theorem mem_threshold_core
    {V T : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsLocallyNoetherian T] [IsNormal T] {sT : T ⟶ Spec (.of ℂ)} {SigmaT : Divisor T}
    {h : V ⟶ T} (hh : IsWeaklySemistableWithReducedFibres sT SigmaT h)
    {sV : V ⟶ Spec (.of ℂ)} [LocallyOfFiniteType sV] (e : sV = h ≫ sT)
    {n : ℕ} (hn : topologicalKrullDim V = n) {ΩV : RationalPluriForms sV n 1} (hΩ : ΩV ≠ 0)
    {B : QDivisor V} (hq : (Divisor.toQDivisor (divisorOfForm ΩV) + B).IsQCartier)
    (hhor : ∀ Q : Mori.PrimeDivisor V, Q.IsHorizontal h → B.coeff Q ≤ 0)
    (P : Mori.PrimeDivisor T) {t₀ : ℝ}
    (ht : ∀ Q ∈ PrimeDivisor.primesOver h P, t₀ + (B.coeff Q : ℝ) ≤ 1) :
    t₀ ∈ {t : ℝ | ∃ (U : T.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (h ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)))
      (hP : ∀ Z : irreducibleComponents (h ⁻¹ᵁ U),
        (h ∣_ U) (componentGenericPoint (h ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)))
      (P' : Divisor (h ⁻¹ᵁ U)),
        Divisor.IsPullback (h ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)) hP P' ∧
          IsSubLcOver sV h U n (divisorOfForm ΩV)
            ((QDivisor.toRDivisor B).restrictOpen (h ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} := by
  subst e
  classical
  haveI hvar := hh.isSNCPair.isVariety
  haveI hlft : LocallyOfFiniteType sT := hvar.toLocallyOfFiniteType
  haveI hTi : IsIntegral T := hvar.toIsIntegral
  haveI := hh.surjective
  haveI hdomh : IsDominant h := inferInstance
  haveI hTc : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace sT
  haveI : IsNoetherian T := {}
  haveI : IsNoetherian V := {}
  obtain ⟨U₀, hU₀η, hU₀S, hU₀c, hU₀B⟩ := exists_open_avoiding hh B P
  obtain ⟨U₁, hU₁η, hU₁sm⟩ := exists_open_isSmoothScheme_prime (sT := sT) P
  let U : T.Opens := U₀ ⊓ U₁
  have hηU : P.genericPoint ∈ U := ⟨hU₀η, hU₁η⟩
  have hUU₀ : U ≤ U₀ := inf_le_left
  have hUU₁ : U ≤ U₁ := inf_le_right
  obtain ⟨x, hx⟩ := (inferInstance : Surjective h).surj P.genericPoint
  haveI hne : Nonempty (h ⁻¹ᵁ U) := ⟨⟨x, by show h x ∈ U; rw [hx]; exact hηU⟩⟩
  haveI hUne : Nonempty U := ⟨⟨P.genericPoint, hηU⟩⟩
  haveI hUdom : IsDominant U.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  haveI hWdom : IsDominant (h ⁻¹ᵁ U).ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty _
  haveI hWc : CompactSpace (h ⁻¹ᵁ U) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI hUc : CompactSpace U :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hCc : Divisor.IsCartier (Finsupp.single P 1 : Divisor T) :=
    MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hh.isSNCPair.isSmoothScheme P
  have hcartU := Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen hCc U
  obtain ⟨hBg, hΔ⟩ := hh.exists_isPullback_single_sum_primesOver P
  set Δ : Divisor V := ∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q 1 with hΔdef
  have hΔc := hΔ.isCartier hCc
  have hΔcoeff : ∀ Q : Mori.PrimeDivisor V, Δ.coeff Q = if Q ∈ PrimeDivisor.primesOver h P
      then 1 else 0 := by
    intro Q
    show (∑ Q' ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q' (1 : ℤ)) Q = _
    rw [Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Set.Finite.mem_toFinset]
  haveI : IsDominant (h ∣_ U) := IsDominant.morphismRestrict h U
  have hP : ∀ Z : irreducibleComponents (h ⁻¹ᵁ U),
      (h ∣_ U) (componentGenericPoint (h ⁻¹ᵁ U) Z) ∉
        DivisorWithCoeffs.supp
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)) :=
    fun Z => map_componentGenericPoint_notMem_supp_of_isDominant (h ∣_ U) _ Z
  obtain ⟨P', hpb⟩ := hcartU.exists_isPullback hP
  have hU1 := Helpers_lem_bqp_exceptional_contracted.isPullback_restrictOpen U hCc
  have hV1 := Helpers_lem_bqp_exceptional_contracted.isPullback_restrictOpen (h ⁻¹ᵁ U) hΔc
  haveI : IsDominant ((h ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι]; infer_instance
  haveI : IsDominant ((h ⁻¹ᵁ U).ι ≫ h) := inferInstance
  have hc1 := Divisor.IsPullback.comp hCc hU1 hpb
    (fun W => map_componentGenericPoint_notMem_supp_of_isDominant
      ((h ∣_ U) ≫ U.ι) _ W)
  have hc2 := Divisor.IsPullback.comp hCc hΔ hV1
    (fun W => map_componentGenericPoint_notMem_supp_of_isDominant
      ((h ⁻¹ᵁ U).ι ≫ h) _ W)
  have hc1' := Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom (morphismRestrict_ι h U)
    (hB' := fun W => map_componentGenericPoint_notMem_supp_of_isDominant
      ((h ⁻¹ᵁ U).ι ≫ h) _ W) hc1
  have heq : P' = Δ.restrictOpen (h ⁻¹ᵁ U) := Divisor.IsPullback.eq hCc hc1' hc2
  subst heq
  refine ⟨U, hηU, hne, hcartU, hP, _, hpb, ?_⟩
  have hsub : IsSubLcOver (h ≫ sT) h U n (divisorOfForm ΩV)
      (Divisor.toRDivisor (Δ.restrictOpen (h ⁻¹ᵁ U))) := by
    by_cases hPS : (P.support : Set T) ⊆ SigmaT.supp
    · exact MMP.IsWeaklySemistableWithReducedFibres.isSubLcOver_restrictOpen_pullback hh hn hΩ P
        hPS U (fun y hy => hU₀S ⟨hUU₀ hy.1, hy.2⟩) hΔ
    · have hUc' : U ≤ (DivisorWithCoeffs.supp SigmaT).compl := hUU₀.trans (hU₀c hPS)
      have hPsm : IsSmoothScheme
          ((P.idealSheaf.subschemeι ⁻¹ᵁ U).ι ≫ P.idealSheaf.subschemeι ≫ sT) := by
        have hle : P.idealSheaf.subschemeι ⁻¹ᵁ U ≤ P.idealSheaf.subschemeι ⁻¹ᵁ U₁ :=
          fun z hz => hUU₁ hz
        have hs := (MMP.Mori.isSmoothScheme_iff _).1 hU₁sm
        rw [MMP.Mori.isSmoothScheme_iff]
        have : (P.idealSheaf.subschemeι ⁻¹ᵁ U).ι ≫ P.idealSheaf.subschemeι ≫ sT =
            P.idealSheaf.subscheme.homOfLE hle ≫
              (P.idealSheaf.subschemeι ⁻¹ᵁ U₁).ι ≫ P.idealSheaf.subschemeι ≫ sT := by
          rw [← Category.assoc (P.idealSheaf.subscheme.homOfLE hle), Scheme.homOfLE_ι]
        rw [this]
        infer_instance
      exact (MMP.IsWeaklySemistableWithReducedFibres.isSubLcOver_restrictOpen_of_isPullback hh hn
        hΩ P U hηU hUc' hPsm hΔ).2.2.2
  have hqR : IsCartierCombination
      (Divisor.toRDivisor (divisorOfForm ΩV) + QDivisor.toRDivisor B) := by
    have := isCartierCombination_of_isQCartier_aux hq
    simpa only [map_add, QDivisor.toRDivisor_toQDivisor] using this
  have hqW := isCartierCombination_restrictOpen_aux hqR (h ⁻¹ᵁ U)
  have hΔR : IsCartierCombination (Divisor.toRDivisor (Δ.restrictOpen (h ⁻¹ᵁ U))) :=
    ⟨1, fun _ => 1, fun _ => Δ.restrictOpen (h ⁻¹ᵁ U),
      fun _ => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen hΔc _, by
        simp [toRDivisor_eq_mapCoeffs]⟩
  have hres : DivisorWithCoeffs.restrictOpen (h ⁻¹ᵁ U)
      (Divisor.toRDivisor (divisorOfForm ΩV) + QDivisor.toRDivisor B) =
      Divisor.toRDivisor ((divisorOfForm ΩV).restrictOpen (h ⁻¹ᵁ U)) +
        (QDivisor.toRDivisor B).restrictOpen (h ⁻¹ᵁ U) := by
    ext E
    simp [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_add,
      Divisor.coeff_toRDivisor]
  have hD' := hqW.smul_add_smul hΔR 1 t₀
  rw [hres, one_smul] at hD'
  refine isSubLcOver_of_le h U hsub (by rw [← add_assoc]; exact hD') ?_
  refine Finsupp.le_def.2 fun E => ?_
  obtain ⟨Q, hQdef⟩ : ∃ Q : Mori.PrimeDivisor V,
      Q = OpenWeilRestriction.primeDivisorMap (h ⁻¹ᵁ U).ι E := ⟨_, rfl⟩
  have hQη : h Q.genericPoint ∈ U := by
    have hgp := OpenWeilRestriction.genericPoint_primeDivisorMap (h ⁻¹ᵁ U).ι E
    rw [hQdef]
    change h (AlgebraicGeometry.PrimeDivisor.genericPoint
      (OpenWeilRestriction.primeDivisorMap (h ⁻¹ᵁ U).ι E)) ∈ U
    rw [hgp]
    exact E.genericPoint.2
  have hlhs : (DivisorWithCoeffs.restrictOpen (h ⁻¹ᵁ U) (QDivisor.toRDivisor B) +
      t₀ • Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen (h ⁻¹ᵁ U) Δ)).coeff E =
      (B.coeff Q : ℝ) + t₀ * (Δ.coeff Q : ℝ) := by
    simp [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul,
      DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor,
      hQdef]
  have hrhs : (Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen (h ⁻¹ᵁ U) Δ)).coeff E =
      (Δ.coeff Q : ℝ) := by
    simp [DivisorWithCoeffs.coeff_restrictOpen, Divisor.coeff_toRDivisor, hQdef]
  change DivisorWithCoeffs.coeff _ E ≤ DivisorWithCoeffs.coeff _ E
  rw [hlhs, hrhs, hΔcoeff Q]
  by_cases hQP : Q ∈ PrimeDivisor.primesOver h P
  · rw [if_pos hQP]
    have := ht Q hQP
    push_cast
    linarith
  · rw [if_neg hQP]
    have hB0 : B.coeff Q ≤ 0 := by
      by_cases hhorQ : Q.IsHorizontal h
      · exact hhor Q hhorQ
      · by_contra hpos
        exact hQP (hU₀B Q (ne_of_gt (not_le.1 hpos)) (hUU₀ hQη) hhorQ)
    have : (B.coeff Q : ℝ) ≤ 0 := by exact_mod_cast hB0
    push_cast
    linarith

set_option maxHeartbeats 1600000 in
/-- **The candidate threshold is attained.** Let `f : (X, B) → Y` be a klt-trivial fibration of
normal projective complex varieties with rational `n`-form `Ω` on `X` and normalized data
`(b, φ, D)`, let `π : X̃ ⟶ X` be the normalization of `X` in `ℂ(X)(φ^{1/b})`, and let `h : V ⟶ T`
and `ρ : V ⟶ X̃` be the morphisms of a semistable root model of `f`. Put
`K_V = div_V((π ∘ ρ)^* Ω)` and `B_V = (π ∘ ρ)^*(K_X + B) - K_V`. Let `P` be a prime divisor of `T`
and `t₀` the least of the numbers `1 - coeff_Q(B_V)` over the prime divisors `Q` of `V` with
`h(Q) = P`. Then there is an open `U` of `T` containing the generic point of `P` such that
`(V, B_V|_{h⁻¹(U)} + t₀ h^*P|_U)` is sub-lc over `U`. -/
@[mmp "lem_msp_lct_on_model_threshold_attained"]
public theorem IsSemistableRootModel.mem_lcThresholdSet_crepantBoundary_of_isLeast
    {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    (hX : AlgebraicGeometry.IsProjectiveVariety ℂ sX)
    (hY : AlgebraicGeometry.IsProjectiveVariety ℂ sY)
    {f : X ⟶ Y} [IsDominant f] {n : ℕ} {Ω : RationalPluriForms sX n 1} {B : QDivisor X} {b : ℕ}
    {φ : (RationalFunctions X)ˣ} {D : QDivisor Y}
    (hK : IsKltTrivialFibration sX sY f n Ω B b φ D) (hφ : IsNormalizedData f b φ)
    (hB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    {T : Scheme.{0}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of ℂ)} {nT : ℕ} {ωT : RationalPluriForms sT nT 1} {α : T ⟶ Y}
    {SigmaT : Divisor T} {V : Scheme.{0}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V]
    [CompactSpace V] {gV : rootsOfUnity b ℂ → (V ≅ V)} {h : V ⟶ T}
    {ρ : V ⟶ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).normalization}
    [IsDominant (ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization)]
    [LocallyOfFiniteType ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
        (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX)]
    {XT : Scheme.{0}} [IsIntegral XT] [IsLocallyNoetherian XT] [IsNormal XT] [CompactSpace XT]
    {νX : XT ⟶ X} [IsDominant νX] [LocallyOfFiniteType (νX ≫ sX)] {fT : XT ⟶ T}
    {BXT : RDivisor XT} {φT : (RationalFunctions XT)ˣ} {DT : QDivisor T} {ν : V ⟶ XT}
    (hM : IsSemistableRootModel sX sY f n Ω (QDivisor.toRDivisor B) b φ D sT nT ωT α SigmaT gV h
      ρ νX fT BXT φT DT ν)
    (P : Mori.PrimeDivisor T) {t₀ : ℝ}
    (ht₀ : IsLeast
      ((fun Q => 1 - ((crepantBoundary sX Ω B hB (ρ ≫ (Spec.map (CommRingCat.ofHom
          (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
            C (rationalFunctionsEquivFunctionField X φ))))) ≫
          X.fromSpecStalk (genericPoint X)).fromNormalization)).coeff Q : ℝ)) ''
        Mori.PrimeDivisor.primesOver h P) t₀) :
    t₀ ∈ {t : ℝ | ∃ (U : T.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (h ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)))
      (hP : ∀ Z : irreducibleComponents (h ⁻¹ᵁ U),
        (h ∣_ U) (componentGenericPoint (h ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)))
      (P' : Divisor (h ⁻¹ᵁ U)),
        Divisor.IsPullback (h ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor T)) hP P' ∧
          IsSubLcOver ((ρ ≫ (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
              (AdjoinRoot (Polynomial.X ^ b - C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization) ≫ sX) h U n
            (divisorOfForm (pullbackRationalPluriForms sX (ρ ≫ (Spec.map (CommRingCat.ofHom
              (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
                C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization) Ω))
            ((QDivisor.toRDivisor (crepantBoundary sX Ω B hB (ρ ≫ (Spec.map (CommRingCat.ofHom
              (algebraMap X.functionField (AdjoinRoot (Polynomial.X ^ b -
                C (rationalFunctionsEquivFunctionField X φ))))) ≫
              X.fromSpecStalk (genericPoint X)).fromNormalization))).restrictOpen (h ⁻¹ᵁ U) +
              t • Divisor.toRDivisor P')} := by
  classical
  have hsplit : (Polynomial.X ^ b - 1 : X.functionField[X]).Splits := by
    letI := functionFieldAlgebra sX
    have := (IsAlgClosed.splits (Polynomial.X ^ b - 1 : ℂ[X])).map
      (algebraMap ℂ X.functionField)
    simpa [Polynomial.map_sub, Polynomial.map_pow] using this
  obtain ⟨hΩ', hKV, -, hqV, -⟩ :=
    IsSemistableRootModel.discriminant_eq_one_sub_lcThresholdOver_crepantBoundary hK hB hM
  obtain ⟨hcontr, -⟩ := id hK
  set π := (Spec.map (CommRingCat.ofHom (algebraMap X.functionField
      (AdjoinRoot (Polynomial.X ^ b -
        C (rationalFunctionsEquivFunctionField X φ))))) ≫
      X.fromSpecStalk (genericPoint X)).fromNormalization with hπ
  have hsXeq : f ≫ sY = sX := hcontr.comp_eq
  have hstr : (ρ ≫ π) ≫ sX = h ≫ sT := by
    have h1 : (ρ ≫ π ≫ f) ≫ sY = (h ≫ α) ≫ sY := by rw [hM.ρ_comp]
    rw [Category.assoc, Category.assoc, hsXeq, Category.assoc, hM.α_comp_sY] at h1
    rw [Category.assoc]; exact h1
  have hn' : topologicalKrullDim V = n := hKV.topologicalKrullDim_eq
  refine mem_threshold_core hM.isWeaklySemistableWithReducedFibres hstr hn' hΩ' hqV ?_ P ?_
  · intro Q hQ
    obtain ⟨m, hm0, hm⟩ :=
      IsSemistableRootModel.exists_int_coeff_crepantBoundary_eq_of_isHorizontal hX hY hK hφ
        hsplit hB hM Q hQ
    rw [hm]
    exact_mod_cast hm0
  · intro Q hQ
    have := ht₀.2 ⟨Q, hQ, rfl⟩
    linarith

end MMP.Flips
