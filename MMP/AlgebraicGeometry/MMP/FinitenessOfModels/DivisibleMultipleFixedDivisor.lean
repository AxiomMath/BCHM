module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.FiniteGenerationDatum
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.SmallestRationalAffineHull
public import MMP.AlgebraicGeometry.MMP.FiniteGeneration.FixedDivisorOver
public import MMP.AlgebraicGeometry.MMP.Induction.ExistenceOfLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.Induction.Nonvanishing
public import MMP.AlgebraicGeometry.Positivity.BaseLocus.StableFixedDivisor
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.DatumLogTerminalModels
public import MMP.AlgebraicGeometry.MMP.FinitenessOfModels.PositiveCoefficientStablyFixed
public import MMP.AlgebraicGeometry.MMP.Compactification.KltCompactificationExistsAux
public import MMP.AlgebraicGeometry.Morphisms.Separated
public import MMP.AlgebraicGeometry.MMP.Termination.FlipSequenceStabilizedTail
import all MMP.AlgebraicGeometry.MMP.MinimalModel.FixedPartUniformity
import all MMP.AlgebraicGeometry.MMP.BasepointFree.UniformRelativeFreeness
import all MMP.AlgebraicGeometry.MMP.Threefold.BigBoundaryModelFixedParts
import all MMP.AlgebraicGeometry.MMP.FinitenessOfModels.StableFixedDivisorPersistence

/-!
# Fixed divisors of divisible multiples for finite-generation data

Assume that `BCHM.ExistenceOfLogTerminalModels` and `BCHM.Nonvanishing` hold in dimension `n`. Let
`(π, A, B)` be a finite-generation datum of dimension `n` (`BCHM.IsFiniteGenerationDatum`), with
`π : X ⟶ Z`, and `Δ = A + B`, and let `W(Δ)` (`Mori.RDivisor.smallestRationalAffineHull`) be the
smallest affine subspace of `ℝ`-divisors defined over `ℚ` containing `Δ`. Then there are `η > 0`
and an integer `r ≥ 1` such that for every `Ξ ∈ W(Δ)` with `‖Ξ - Δ‖ < η` and every integer `k ≥ 1`
for which `k(K_X + Ξ)/r` is Cartier, every component of `Fix(k(K_X + Ξ)/Z)` lies in the stable
fixed divisor of `K_X + Δ` over `Z` (`Mori.RDivisor.stableFixedDivisorOver`).

## Main results

* `BCHM.IsFiniteGenerationDatum.exists_fixedDivisorOver_subset_stableFixedDivisorOver`: if
  `BCHM.ExistenceOfLogTerminalModels` and `BCHM.Nonvanishing` hold in dimension `n`, then for a
  finite-generation datum of dimension `n` and every `Ξ` close to `Δ` in `W(Δ)`, the fixed divisor
  of a sufficiently divisible multiple of `K_X + Ξ` lies in the stable fixed divisor of `K_X + Δ`.

## Implementation notes

The hypotheses `BCHM.ExistenceOfLogTerminalModels` and `BCHM.Nonvanishing` are stated for complex
varieties in `Scheme.{0}`, so the finite-generation datum is taken with `k = ℂ` and
`X Z : Scheme.{0}`. The norm `‖Ξ - Δ‖` is the maximum of the absolute values of the coefficients of
`Ξ - Δ`; all norms on the finite-dimensional span of `Supp Δ` are equivalent, so this only changes
the value of `η`. That `k(K_X + Ξ)/r` is a Cartier divisor `D` means `(k / r) • (K_X + Ξ) = D` as
`ℝ`-divisors with `D` Cartier, so that `k(K_X + Ξ) = rD` and `Fix(k(K_X + Ξ)/Z)` is
`Mori.Divisor.fixedDivisorOver π (r • D)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 8.1
-/

open CategoryTheory AlgebraicGeometry Filter Topology

attribute [-instance] AlgebraicGeometry.IsVariety.toIsIntegral

namespace MMP.Fourfold

open MMP.Mori

/-- Fixed-part uniformity along a rational affine family, without `ℚ`-factoriality of the source:
the pull-backs of the family to the common model are supplied as a rational affine family. -/
private theorem fixedPart_uniformity_aux {X Y T Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    {sY : Y ⟶ Spec (.of ℂ)} {sT : T ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsIntegral Y] [IsIntegral T]
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian T] [IsNormal T] [CompactSpace X] [CompactSpace Y] [CompactSpace T]
    (hX : IsNormalVariety ℂ sX)
    (hYQ : IsQFactorial sY) (hYp : Mori.IsProjectiveVariety ℂ sY)
    (hZp : Mori.IsProjectiveVariety ℂ sZ) (hT : IsNormalVariety ℂ sT)
    (fX : X ⟶ Z) (fY : Y ⟶ Z) (hfX : fX ≫ sZ = sX) (hfY : fY ≫ sZ = sY)
    (φ : X.RationalMap Y)
    (hover : MMP.Flips.RationalMap.IsOver fX fY φ)
    (p : T ⟶ X) (q : T ⟶ Y) [IsProper p] [IsProper q]
    (hp : IsBirationalMorphism p) (hq : IsBirationalMorphism q)
    (hpX : p ≫ sX = sT) (hqY : q ≫ sY = sT)
    (h : X.RationalMap T) (hh : Mori.RationalMap.IsInverse p.toRationalMap h)
    (hhq : h.compHom q = φ)
    {s : ℕ} {V : Set (Fin s → ℝ)} (hV : IsRationalAffineSubspace V)
    (D : (Fin s → ℝ) → RDivisor X)
    (KY : Divisor Y) (hKY : ∃ m : ℕ, KY.IsCanonicalDivisor sY m)
    (Γ : (Fin s → ℝ) → RDivisor Y) {n' : ℕ} (PY : Fin n' → Mori.PrimeDivisor Y)
    (b : Fin n' → (Fin s → ℚ) × ℚ) (hΓcoeff : ∀ t i, (Γ t).coeff (PY i) = ratAffineForm (b i) t)
    (hΓsupp : ∀ t, ↑(Γ t).support ⊆ Set.range PY)
    (hD' : ∀ t ∈ V, RationalMap.transformDivisor φ (D t) = Divisor.toRDivisor KY + Γ t)
    (hGP : ∃ GP : (Fin s → ℝ) → RDivisor T, IsRatAffineFamily GP ∧
      ∀ t ∈ V, MMP.Flips.IsRCartierPullback p (D t) (GP t))
    (P Q : (Fin s → ℝ) → RDivisor T)
    (hP : ∀ t ∈ V, MMP.Flips.IsRCartierPullback p (D t) (P t))
    (hQ : ∀ t ∈ V, MMP.Flips.IsRCartierPullback q (Divisor.toRDivisor KY + Γ t) (Q t))
    (hqE : ∀ t ∈ V, RationalMap.transformDivisor (X := T) q.toRationalMap (P t - Q t) = 0)
    {δ : Fin s → ℝ} (hδV : δ ∈ V)
    (hΓ0 : 0 ≤ Γ δ) (hΓklt : IsRealKltPair sY (Γ δ))
    (G : QDivisor Y) (hG0 : 0 ≤ G) (hGbig : G.IsRelativelyBig fY)
    (hGΓ : QDivisor.toRDivisor G ≤ Γ δ)
    (hEδ : 0 ≤ P δ - Q δ)
    (hnef : MMP.Flips.IsRelativelyNef ℂ sY fY (Divisor.toRDivisor KY + Γ δ)) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ t in 𝓝[(rationalAffineHull δ : Set (Fin s → ℝ))] δ,
      ∀ k : ℕ, 0 < k → ∀ C : Divisor X, C.IsCartier →
        Divisor.toRDivisor ((r : ℤ) • C) = (k : ℝ) • D t →
          ∀ F : Mori.PrimeDivisor X, 0 < relativeFixedMultiplicity fX ((r : ℤ) • C) F →
            ∃ G' : Mori.PrimeDivisor T,
              RationalMap.transformPrimeDivisor (X := T) p.toRationalMap G' = some F ∧
                0 < (P δ - Q δ).coeff G' := by
  classical
  have := hp.isDominant
  have := hq.isDominant
  have hY : IsNormalVariety ℂ sY := hYQ.1
  have hZ : Mori.IsVariety ℂ sZ := hZp.toIsVariety
  have : IsSeparated sZ := hZ.toIsSeparated
  have hZc : p ≫ fX = q ≫ fY := comp_eq_comp_of_isOver_of_comp_eq sZ fX fY hover p q hh hhq
    (by rw [Category.assoc, Category.assoc, hfX, hfY, hpX, hqY])
  have hTX : IsNormalVariety ℂ (p ≫ sX) := hpX ▸ hT
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := isSeparated_toTerminal_of_isNormalVariety hX
  have hΓfam : IsRatAffineFamily Γ := isRatAffineFamily_of_coeff Γ PY b hΓcoeff hΓsupp
  have hD'fam : IsRatAffineFamily (fun t => Divisor.toRDivisor KY + Γ t) := hΓfam.const_add KY
  obtain ⟨VQ, hΔVQ, hVQrel, ⟨bb, hbb, hfree⟩, -, -⟩ :=
    exists_uniform_freeness hYQ hYp hZp fY hfY hKY hΓ0 hΓklt hG0 hGbig hGΓ hnef
  obtain ⟨GP, hGPfam, hGP⟩ := hGP
  obtain ⟨GQ, hGQfam, hGQ⟩ := hD'fam.exists_isRCartierPullback hYQ.2 q
  have hPV : ∀ t ∈ V, P t = GP t := fun t ht =>
    MMP.Flips.IsRCartierPullback.eq p (hP t ht) (hGP t ht)
  have hQV : ∀ t ∈ V, Q t = GQ t := fun t ht =>
    MMP.Flips.IsRCartierPullback.eq q (hQ t ht) (hGQ t)
  have hEδ' : 0 ≤ GP δ - GQ δ := by simpa only [← hPV δ hδV, ← hQV δ hδV] using hEδ
  obtain ⟨hWV, hEev⟩ := (hGPfam.sub hGQfam).eventually_nonneg hV hδV hEδ'
  have hΓev := hΓfam.eventually_mem_convexHull hΔVQ hVQrel
  obtain ⟨SY, hSY⟩ := hD'fam.exists_finset
  obtain ⟨e, he, hecart⟩ := exists_zsmul_isCartier hYQ.2 SY
  refine ⟨e * bb, Nat.mul_pos he hbb, ?_⟩
  filter_upwards [hEev, hΓev, self_mem_nhdsWithin] with t ⟨hEt0, hEtsupp⟩ hΓt htW k hk C hC
    hCk F hF
  have htV : t ∈ V := hWV htW
  set C' : Divisor Y := RationalMap.transformDivisor φ C with hC'def
  have hC'k : Divisor.toRDivisor (((e * bb : ℕ) : ℤ) • C') =
      (k : ℝ) • (Divisor.toRDivisor KY + Γ t) := by
    rw [map_zsmul, hC'def, toRDivisor_transformDivisor, ← map_zsmul, ← map_zsmul, hCk,
      transformDivisor_smul, hD' t htV]
  have hC'supp : C'.support ⊆ SY :=
    support_subset_of_toRDivisor_zsmul_eq (Nat.mul_pos he hbb).ne' _ hC'k (hSY t)
  have hCe : ((e : ℤ) • C').IsCartier := hecart C' hC'supp
  obtain ⟨hDY, hfreeY⟩ :=
    isCartier_and_isRelativelyFreeDivisor_mul_zsmul hbb hk (hfree (Γ t) hΓt) hCe hC'k
  have hpos := pos_transformDivisor_of_pos_relativeFixedMultiplicity hX hY hT hZ p q fX fY hp
    hq hpX hqY hfX hfY hZc (hP t htV) (hQ t htV) (by rwa [hPV t htV, hQV t htV])
    (hqE t htV) (by exact_mod_cast hk) (hC.zsmul _) hCk hDY hC'k hfreeY hF
  obtain ⟨G', hG'p, -, htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hX hTX hp F
  refine ⟨G', (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p G' F).2 hG'p, ?_⟩
  rw [DivisorWithCoeffs.coeff, htr, hPV t htV, hQV t htV] at hpos
  have hmem : G' ∈ (GP δ - GQ δ).support := hEtsupp ▸ Finsupp.mem_support_iff.2 hpos.ne'
  rw [hPV δ hδV, hQV δ hδV]
  exact (hEδ' G').lt_of_ne (Finsupp.mem_support_iff.1 hmem).symm

/-- A parametrised rational affine subspace `b₀ + span w` is cut out by finitely many rational
affine equations. -/
private theorem exists_finset_eq_mk' {s p : ℕ} (b₀ : Fin s → ℚ) (w : Fin p → Fin s → ℚ) :
    ∃ F : Finset ((Fin s → ℚ) × ℚ),
      ((AffineSubspace.mk' (fun i => (b₀ i : ℝ))
        (Submodule.span ℝ (Set.range fun j i => (w j i : ℝ))) : AffineSubspace ℝ (Fin s → ℝ)) :
          Set (Fin s → ℝ)) = {x | ∀ f ∈ F, ratAffineForm f x = 0} := by
  classical
  let Ann : Submodule ℚ (Fin s → ℚ) :=
    { carrier := {c | ∀ j, ∑ i, c i * w j i = 0}
      add_mem' := fun {c c'} hc hc' j => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc j, hc' j, add_zero]
      zero_mem' := fun j => by simp
      smul_mem' := fun q c hc j => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc j, mul_zero] }
  let bs := Module.finBasis ℚ Ann
  refine ⟨Finset.univ.image fun i => ((bs i : Fin s → ℚ), -∑ k, (bs i : Fin s → ℚ) k * b₀ k),
    ?_⟩
  have hcoef : ∀ c : Fin s → ℚ, c ∈ Ann → ∀ x : Fin s → ℝ,
      (∀ i, ratAffineForm ((bs i : Fin s → ℚ), -∑ k, (bs i : Fin s → ℚ) k * b₀ k) x = 0) →
        ∑ k, (c k : ℝ) * (x k - b₀ k) = 0 := by
    intro c hc x hx
    have hc' : c = ∑ i, (bs.repr ⟨c, hc⟩ i) • (bs i : Fin s → ℚ) := coe_eq_sum_repr_smul bs ⟨c, hc⟩
    have hlin : ∑ k, (c k : ℝ) * (x k - b₀ k) =
        ∑ i, ((bs.repr ⟨c, hc⟩ i : ℚ) : ℝ) *
          ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * (x k - b₀ k) := by
      conv_lhs => rw [hc']
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hx i
    simp only [ratAffineForm] at this
    have h2 : ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * (x k - b₀ k) =
        ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * x k - ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * (b₀ k : ℝ) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h2]
    push_cast at this
    rw [show ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * x k -
        ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * (b₀ k : ℝ) = 0 by linarith, mul_zero]
  ext x
  simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_span_range_iff_exists_fun, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, ht⟩ i
    have hb := (bs i).2
    simp only [ratAffineForm]
    have hx : ∀ k, x k = (b₀ k : ℝ) + ∑ j, t j * (w j k : ℝ) := fun k => by
      have := congrFun ht k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this
      linarith
    simp only [hx, mul_add, Finset.sum_add_distrib]
    have h3 : ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * ∑ j, t j * (w j k : ℝ) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := hb j
      have h4 : ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * (w j k : ℝ) = 0 := by exact_mod_cast this
      calc ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * (t j * (w j k : ℝ))
          = t j * ∑ k, ((bs i : Fin s → ℚ) k : ℝ) * (w j k : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [h4, mul_zero]
    rw [h3]
    push_cast
    simp
  · intro hx
    set z : Fin s → ℝ := x - fun i => (b₀ i : ℝ) with hz
    have hz' : ∀ c ∈ (Ann : Set (Fin s → ℚ)), ∑ k, (c k : ℝ) * z k = 0 := fun c hc =>
      hcoef c hc x hx
    have hxspan := mem_span_rational_solutions (Ann : Set (Fin s → ℚ)) z hz'
    have hW : z ∈ Submodule.span ℝ (Set.range fun j i => (w j i : ℝ)) := by
      refine Submodule.span_le.2 ?_ hxspan
      rintro _ ⟨y, hy, rfl⟩
      exact map_cast_mem_span w (mem_span_of_forall_relation w y fun c hc => hy c hc)
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hW
    exact ⟨t, by rw [ht]⟩

/-- A function of divisors with rational affine coefficients on the subspace `b₀ + span w`
agrees there with a rational affine family on the whole space. -/
private theorem exists_isRatAffineFamily_eq_on_mk' {T : Scheme.{0}} {s p : ℕ}
    (b₀ : Fin s → ℚ) (w : Fin p → Fin s → ℚ)
    (α : Mori.PrimeDivisor T → ℚ) (β : Mori.PrimeDivisor T → Fin s → ℚ)
    (Pull : (Fin s → ℝ) → RDivisor T)
    (hPull : ∀ c ∈ ((AffineSubspace.mk' (fun i => (b₀ i : ℝ))
        (Submodule.span ℝ (Set.range fun j i => (w j i : ℝ))) : AffineSubspace ℝ (Fin s → ℝ)) :
          Set (Fin s → ℝ)), ∀ E, (Pull c).coeff E = α E + ∑ i, (β E i : ℝ) * c i) :
    ∃ GP : (Fin s → ℝ) → RDivisor T, IsRatAffineFamily GP ∧
      ∀ c ∈ ((AffineSubspace.mk' (fun i => (b₀ i : ℝ))
        (Submodule.span ℝ (Set.range fun j i => (w j i : ℝ))) : AffineSubspace ℝ (Fin s → ℝ)) :
          Set (Fin s → ℝ)), GP c = Pull c := by
  classical
  set c0 : Fin s → ℝ := fun i => (b₀ i : ℝ) with hc0
  set cj : Fin p → Fin s → ℝ := fun j i => (b₀ i : ℝ) + (w j i : ℝ) with hcj
  have hmem0 : c0 ∈ ((AffineSubspace.mk' c0
      (Submodule.span ℝ (Set.range fun j i => (w j i : ℝ))) : AffineSubspace ℝ (Fin s → ℝ)) :
        Set (Fin s → ℝ)) := AffineSubspace.self_mem_mk' _ _
  have hmemj : ∀ j, cj j ∈ ((AffineSubspace.mk' c0
      (Submodule.span ℝ (Set.range fun j i => (w j i : ℝ))) : AffineSubspace ℝ (Fin s → ℝ)) :
        Set (Fin s → ℝ)) := fun j => by
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    have : cj j - c0 = fun i => (w j i : ℝ) := by
      ext i; simp [hcj, hc0]
    rw [this]
    exact Submodule.subset_span ⟨j, rfl⟩
  let S₀ : Finset (Mori.PrimeDivisor T) :=
    (Pull c0).support ∪ Finset.univ.biUnion fun j => (Pull (cj j)).support
  let β' : Mori.PrimeDivisor T → (Fin s → ℚ) × ℚ := fun E => if E ∈ S₀ then (β E, α E) else 0
  let GP : (Fin s → ℝ) → RDivisor T := fun t =>
    ∑ E ∈ S₀, ratAffineForm (β' E) t • Finsupp.single E (1 : ℝ)
  have hGPcoeff : ∀ t P, (GP t).coeff P = ratAffineForm (β' P) t := by
    intro t P
    simp only [GP, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases hP : P ∈ S₀
    · simp [hP]
    · have : β' P = 0 := by simp [β', hP]
      rw [this, ratAffineForm_zero]
      simp [hP]
  refine ⟨GP, ⟨S₀, β', fun P hP => by simp [β', hP], hGPcoeff⟩, fun c hc => ?_⟩
  ext E
  change (GP c).coeff E = (Pull c).coeff E
  rw [hGPcoeff]
  by_cases hE : E ∈ S₀
  · simp only [β', hE, if_true, ratAffineForm]
    rw [hPull c hc E]
    ring
  · have h0 : β' E = 0 := by simp [β', hE]
    rw [h0, ratAffineForm_zero]
    have hE0 : (Pull c0).coeff E = 0 := by
      by_contra h
      exact hE (Finset.mem_union_left _ (Finsupp.mem_support_iff.2 h))
    have hEj : ∀ j, (Pull (cj j)).coeff E = 0 := fun j => by
      by_contra h
      exact hE (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩))
    have h1 := hPull c0 hmem0 E
    have hj := fun j => hPull (cj j) (hmemj j) E
    rw [hE0] at h1
    have hjz : ∀ j, ∑ i, (β E i : ℝ) * (w j i : ℝ) = 0 := fun j => by
      have := hj j
      rw [hEj j] at this
      simp only [hcj, mul_add, Finset.sum_add_distrib] at this
      simp only [hc0] at h1
      linarith
    have hct : ∃ t : Fin p → ℝ, c = c0 + ∑ j, t j • fun i => (w j i : ℝ) := by
      have hc' := hc
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        Submodule.mem_span_range_iff_exists_fun] at hc'
      obtain ⟨t, ht⟩ := hc'
      exact ⟨t, by rw [ht]; abel⟩
    obtain ⟨t, htc⟩ := hct
    rw [hPull c hc E, htc]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    have h3 : ∑ i, (β E i : ℝ) * ∑ j, t j * (w j i : ℝ) = 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      calc ∑ i, (β E i : ℝ) * (t j * (w j i : ℝ))
          = t j * ∑ i, (β E i : ℝ) * (w j i : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hjz j, mul_zero]
    simp only [hc0] at h1
    linarith

end MMP.Fourfold

namespace MMP.BCHM

open MMP.Mori MMP.Flips MMP.FourfoldProofs.FourfoldProjectiveThreefoldF3Proof

/-- **Fixed divisors of divisible multiples for finite-generation data.** Assume
`ExistenceOfLogTerminalModels n` and `Nonvanishing n`. If `(π, A, B)` is a finite-generation datum
of dimension `n`, with `π : X ⟶ Z` and canonical divisor `K` of `X`, and `Δ = A + B`, then there
are `η > 0` and an integer `r ≥ 1` such that for every `Ξ` in the smallest rational affine hull
`W(Δ)` whose coefficients are within `η` of those of `Δ`, every integer `k ≥ 1` and every Cartier
divisor `D` with `(k / r)(K + Ξ) = D`, every component of the fixed divisor `Fix(rD/Z)` lies in the
stable fixed divisor of `K + Δ` over `Z`. -/
@[mmp "lem_bfm_e_to_f_3"]
public theorem IsFiniteGenerationDatum.exists_fixedDivisorOver_subset_stableFixedDivisorOver
    {n : ℕ} {X Z : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {π : X ⟶ Z} {K : Divisor X} {A : QDivisor X} {B : RDivisor X}
    (hF : IsFiniteGenerationDatum sX sZ π n K A B)
    (hC : ExistenceOfLogTerminalModels n) (hD : Nonvanishing n) :
    ∃ η : ℝ, 0 < η ∧ ∃ r : ℕ, 1 ≤ r ∧
      ∀ Ξ ∈ RDivisor.smallestRationalAffineHull (A.toRDivisor + B),
        (∀ P, |Ξ.coeff P - (A.toRDivisor + B).coeff P| < η) →
        ∀ k : ℕ, 1 ≤ k → ∀ D : Divisor X, D.IsCartier →
          ((k : ℝ) / r) • (Divisor.toRDivisor K + Ξ) = Divisor.toRDivisor D →
          Divisor.fixedDivisorOver π ((r : ℤ) • D) ⊆
            RDivisor.stableFixedDivisorOver π (Divisor.toRDivisor K + (A.toRDivisor + B)) := by
  classical
  obtain ⟨Y, hYln, hYn, sY, πY, μ, hcomp, hltm⟩ := hF.exists_isLogTerminalModel hC hD
  haveI := hYln
  haveI := hYn
  haveI hZn : IsNormal Z := hF.isNormalVariety_base.2
  have hZv : Mori.IsVariety ℂ sZ := hF.isNormalVariety_base.1
  have hYq := hltm.isQuasiProjectiveVariety_target
  have hYQ := hltm.isQFactorial_target
  have hYv : Mori.IsVariety ℂ sY := hYq.toIsVariety
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYv.toLocallyOfFiniteType
  haveI : QuasiCompact sY := hYv.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : IsSeparated sZ := hZv.toIsSeparated
  haveI : Z.IsSeparated := .of_hom sZ
  have hX : IsNormalVariety ℂ sX := hF.isNormalVariety
  have hYnv : IsNormalVariety ℂ sY := ⟨hYv, hYn⟩
  have hXp : Mori.IsProjectiveVariety ℂ sX := hF.isProjectiveVariety
  have hXq : Mori.IsQuasiProjectiveVariety ℂ sX := by
    haveI := hF.isProjectiveVariety
    exact AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety ℂ sX
  have hlc := hltm.isLogCanonical
  have hK : K.IsCanonicalDivisor sX n := hlc.2.1
  have hnp := hltm.isNegative
  have hbc := hnp.isBirationalContractionOver
  obtain ⟨W, p, q, hres, hWl, hWn, pD, qD, h1, h2, h3, h4, -⟩ := hnp.exists_commonResolution
  haveI := hWl
  haveI := hWn
  have hnonpos : RationalMap.IsNonPositive sX sY π πY μ
      (Divisor.toRDivisor K + (A.toRDivisor + B)) :=
    ⟨hbc, W, p, q, hres, hWl, hWn, pD, qD, h1, h2, h3, h4⟩
  have hWp : IsNormalVariety ℂ (p ≫ sX) := hres.isNormalVariety
  haveI : IsIntegral W := hWp.1.toIsIntegral
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : CompactSpace W := by
    haveI := hWp.1.toQuasiCompact
    exact QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsDominant p := hres.isBirationalMorphism_fst.isDominant
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  haveI : IsSeparated (X ↘ ⊤_ Scheme) := MMP.Fourfold.isSeparated_toTerminal_of_isNormalVariety hX
  haveI : IsSeparated (Y ↘ ⊤_ Scheme) :=
    MMP.Fourfold.isSeparated_toTerminal_of_isNormalVariety hYnv
  haveI : IsSeparated q := IsSeparated.of_comp q (Y ↘ ⊤_ Scheme)
  obtain ⟨hinvmap, hinv, hcompq⟩ := hres.exists_isInverse_compHom
  have hπY : IsGrothendieckProjective πY := hbc.isGrothendieckProjective_target
  have hYp : Mori.IsProjectiveVariety ℂ sY :=
    IsProjectiveVariety.of_isProjective hF.isProjectiveVariety_base hπY hcomp
  have hklt := hnonpos.isKawamataLogTerminal_transformDivisor hF.isKawamataLogTerminal hYnv
  haveI := hF.isProjectiveVariety
  haveI := hF.isProjectiveVariety_base
  haveI : IsProper π := hbc.isGrothendieckProjective.isProper
  have hA0 : 0 ≤ A.toRDivisor := qToRDivisor_nonneg hF.nonneg_A
  set Δ : RDivisor X := A.toRDivisor + B with hΔdef
  have hΔ0 : 0 ≤ Δ := add_nonneg hA0 hF.nonneg_B
  let Sset : Finset (Mori.PrimeDivisor X) := K.support ∪ Δ.support
  let ee := Sset.equivFin
  let PX : Fin Sset.card → Mori.PrimeDivisor X := fun i => (ee.symm i).1
  have hPX : Function.Injective PX := fun i j hij => ee.symm.injective (Subtype.ext hij)
  have hPXmem : ∀ P ∈ Sset, ∃ i, PX i = P := fun P hP => ⟨ee ⟨P, hP⟩, by simp [PX]⟩
  let δ : Fin Sset.card → ℝ := fun i => Δ (PX i)
  have hΔsum : Δ = ∑ i, δ i • Finsupp.single (PX i) (1 : ℝ) :=
    eq_sum_smul_single hPX Δ fun P hP =>
      hPXmem P (Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hP))
  have hΔsum' : Δ = ∑ i, Finsupp.single (PX i) (δ i) :=
    hΔsum.trans (Finset.sum_congr rfl fun i _ => Finsupp.smul_single_one _ _)
  have hb : IsCartierCombination
      (Divisor.toRDivisor K + ∑ i, Finsupp.single (PX i) (δ i)) := by
    rw [← hΔsum']; exact hlc.2.2.1
  obtain ⟨Vaff, b₀, pp, w, hVaff, hbV, hCart, -, hpullAll⟩ :=
    MMP.Fourfold.exists_rat_affineSubspace_isCartierCombination_and_coeff_pullback_affine
      sX hX hK PX δ hb
  subst hVaff
  obtain ⟨α, β, hαβ⟩ := hpullAll W p hres.isGrothendieckProjective_fst
    hres.isBirationalMorphism_fst
  set Vset : Set (Fin Sset.card → ℝ) := ((AffineSubspace.mk' (fun i => (b₀ i : ℝ))
    (Submodule.span ℝ (Set.range fun j i => (w j i : ℝ))) : AffineSubspace ℝ (Fin Sset.card → ℝ)) :
      Set (Fin Sset.card → ℝ)) with hVset
  have hVrat : MMP.Fourfold.IsRationalAffineSubspace Vset := MMP.Fourfold.exists_finset_eq_mk' b₀ w
  let D : (Fin Sset.card → ℝ) → RDivisor X := fun t =>
    Divisor.toRDivisor K + ∑ i, Finsupp.single (PX i) (t i)
  have hPex : ∀ t ∈ Vset, ∃ G, IsRCartierPullback p (D t) G := fun t ht =>
    (existsUnique_isRCartierPullback p (hCart t ht)).exists
  choose! P hP using hPex
  obtain ⟨GP, hGPfam, hGPeq⟩ := MMP.Fourfold.exists_isRatAffineFamily_eq_on_mk' b₀ w α β P
    (fun c hc E => hαβ c hc (P c) (hP c hc) E)
  have hGP : ∃ GP : (Fin Sset.card → ℝ) → RDivisor W, MMP.Fourfold.IsRatAffineFamily GP ∧
      ∀ t ∈ Vset, IsRCartierPullback p (D t) (GP t) :=
    ⟨GP, hGPfam, fun t ht => by rw [hGPeq t ht]; exact hP t ht⟩
  let KY : Divisor Y := Mori.RationalMap.transformDivisor μ K
  have hKY : ∃ m : ℕ, KY.IsCanonicalDivisor sY m :=
    ⟨n, RationalMap.IsBirationalContractionOver.isCanonicalDivisor_transformDivisor_ef2 hX hYnv
      hbc hres hK⟩
  let Γ : (Fin Sset.card → ℝ) → RDivisor Y := fun t =>
    Mori.RationalMap.transformDivisor μ (∑ i, Finsupp.single (PX i) (t i))
  let SY : Finset (Mori.PrimeDivisor Y) :=
    Finset.univ.biUnion fun i => (Mori.RationalMap.transformPrimeDivisor μ (PX i)).toFinset
  let eY := SY.equivFin
  let PY : Fin SY.card → Mori.PrimeDivisor Y := fun j => (eY.symm j).1
  let bY : Fin SY.card → (Fin Sset.card → ℚ) × ℚ := fun j =>
    (fun i => if Mori.RationalMap.transformPrimeDivisor μ (PX i) = some (PY j) then 1 else 0, 0)
  have hΓcoeffP : ∀ t (F : Mori.PrimeDivisor Y), (Γ t).coeff F =
      ∑ i, if Mori.RationalMap.transformPrimeDivisor μ (PX i) = some F then t i else 0 := by
    intro t F
    simp only [Γ, map_sum, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Mori.RationalMap.transformDivisor_single]
    rcases hi : Mori.RationalMap.transformPrimeDivisor μ (PX i) with _ | Q'
    · simp
    · by_cases hQ' : Q' = F
      · subst hQ'
        simp
      · simp [Finsupp.single_apply, hQ']
  have hΓcoeff : ∀ t j, (Γ t).coeff (PY j) = MMP.Fourfold.ratAffineForm (bY j) t := by
    intro t j
    rw [hΓcoeffP]
    simp only [bY, MMP.Fourfold.ratAffineForm, Rat.cast_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  have hΓsupp : ∀ t, ↑(Γ t).support ⊆ Set.range PY := by
    intro t F hF
    have hF' : (Γ t).coeff F ≠ 0 := Finsupp.mem_support_iff.mp hF
    rw [hΓcoeffP] at hF'
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hF'
    have hiF : Mori.RationalMap.transformPrimeDivisor μ (PX i) = some F := by
      by_contra hne
      exact hi (ite_eq_right hne)
    have hFS : F ∈ SY := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [hiF]⟩
    exact ⟨eY ⟨F, hFS⟩, by simp [PY]⟩
  have hD' : ∀ t ∈ Vset, Mori.RationalMap.transformDivisor μ (D t) =
      Divisor.toRDivisor KY + Γ t := fun t _ => by
    simp only [D, Γ, map_add, transformDivisor_toRDivisor, KY]
  have hQex : ∀ t, ∃ G, IsRCartierPullback q (Divisor.toRDivisor KY + Γ t) G := fun t =>
    (existsUnique_isRCartierPullback q (hYQ.isCartierCombination _)).exists
  choose Q hQ using hQex
  have hqE : ∀ t ∈ Vset,
      Mori.RationalMap.transformDivisor (X := W) q.toRationalMap (P t - Q t) = 0 :=
    fun t ht => transformDivisor_sub_eq_zero_of_isInverse hres.isBirationalMorphism_fst
      hres.isBirationalMorphism_snd hinv hcompq hbc.not_isInverseExceptional (hD' t ht) (hP t ht)
      (hQ t)
  have hδV : δ ∈ Vset := hbV
  have hΓδ : Γ δ = Mori.RationalMap.transformDivisor μ Δ := by
    change Mori.RationalMap.transformDivisor μ (∑ i, Finsupp.single (PX i) (δ i)) = _
    rw [← hΔsum']
  have hDδ : D δ = Divisor.toRDivisor K + Δ := by
    change Divisor.toRDivisor K + ∑ i, Finsupp.single (PX i) (δ i) = _
    rw [← hΔsum']
  have hKΓδ : Divisor.toRDivisor KY + Γ δ =
      Mori.RationalMap.transformDivisor μ (Divisor.toRDivisor K + Δ) := by
    rw [hΓδ, (map_add (Mori.RationalMap.transformDivisor μ) (Divisor.toRDivisor K) Δ),
      transformDivisor_toRDivisor]
  have hPδ : P δ = pD := MMP.Flips.IsRCartierPullback.eq p (hP δ hδV) (by rw [hDδ]; exact h1)
  have hQδ : Q δ = qD := MMP.Flips.IsRCartierPullback.eq q (hQ δ) (by rw [hKΓδ]; exact h2)
  have hEδ : 0 ≤ P δ - Q δ := by rw [hPδ, hQδ]; exact h3
  have hΓ0 : 0 ≤ Γ δ := by
    rw [hΓδ]; exact transformDivisor_nonneg μ hΔ0
  have hΓklt : MMP.Fourfold.IsRealKltPair sY (Γ δ) := by
    rw [hΓδ]; exact Helpers_thm_bqp_klt_compactification.isRealKltPair_of_isKawamataLogTerminal' hklt
  have hAbig : A.IsRelativelyBig π :=
    MMP.ChainRelativeBigCoreUniformFreeness.isRelativelyBig_of_hasRelativelyAmpleMultiple sX sZ π
      hF.comp_eq (MMP.IndexTailFromSequence.hasRelativelyAmpleMultiple_of_isRelativelyAmple hX
        hF.isNormalVariety_base hF.comp_eq hF.isQCartier hF.isRelativelyAmple)
  obtain ⟨hG0, -, hGbig⟩ := MMP.Fourfold.isRelativelyBig_transformDivisor_of_isBirationalContraction
    sX sY sZ hX hXp hYQ hYp hF.isProjectiveVariety_base π πY hF.comp_eq hcomp μ hbc.isBirational
    hbc.isOver hbc.not_isInverseExceptional A hF.nonneg_A hF.isQCartier hAbig
  have hGΓ : QDivisor.toRDivisor (Mori.RationalMap.transformDivisor μ A) ≤ Γ δ := by
    rw [hΓδ, hΔdef, map_add, transformDivisor_qToRDivisor]
    exact le_add_of_nonneg_right (transformDivisor_nonneg μ hF.nonneg_B)
  have hnef : MMP.Flips.IsRelativelyNef ℂ sY πY (Divisor.toRDivisor KY + Γ δ) := by
    rw [hKΓδ]; exact hltm.isRelativelyNef
  obtain ⟨r, hr, hev⟩ := MMP.Fourfold.fixedPart_uniformity_aux (sT := p ≫ sX) hX hYQ hYp
    hF.isProjectiveVariety_base hWp π πY hF.comp_eq hcomp μ hbc.isOver p q
    hres.isBirationalMorphism_fst hres.isBirationalMorphism_snd rfl
    (by rw [hres.comp_eq_comp]) hinvmap hinv hcompq hVrat D KY hKY Γ PY bY hΓcoeff hΓsupp hD'
    hGP P Q hP (fun t _ => hQ t) hqE hδV hΓ0 hΓklt (Mori.RationalMap.transformDivisor μ A) hG0
    hGbig hGΓ hEδ hnef
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hev⟩ := hev
  refine ⟨ε, hε, r, hr, fun Ξ hΞ hclose k hk Dc hDc hDk F hF' => ?_⟩
  have hmem := mem_rationalAffineHull_of_isInSmallestRationalAffineHull PX hΞ
  have hdist : dist (fun i => Ξ (PX i)) δ < ε :=
    (dist_pi_lt_iff hε).mpr fun i => by rw [Real.dist_eq]; exact hclose (PX i)
  have hΞsupp : ∀ P, P ∉ Set.range PX → Ξ.coeff P = 0 := by
    intro P hP
    by_contra hne
    obtain ⟨i, hi⟩ := hPXmem P (Finset.mem_union_right _ (hΞ.1 (Finsupp.mem_support_iff.2 hne)))
    exact hP ⟨i, hi⟩
  have hcoord : D (fun i => Ξ (PX i)) = Divisor.toRDivisor K + Ξ := by
    change Divisor.toRDivisor K + ∑ i, Finsupp.single (PX i) (Ξ.coeff (PX i)) = _
    rw [MMP.Fourfold.sum_single_coeff_of_injective hPX hΞsupp]
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrk : Divisor.toRDivisor ((r : ℤ) • Dc) = (k : ℝ) • D (fun i => Ξ (PX i)) := by
    rw [hcoord, map_zsmul, ← hDk, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, smul_smul]
    congr 1
    field_simp
  obtain ⟨G', hG'p, hG'pos⟩ := hev hdist hmem k hk Dc hDc hrk F hF'
  exact RationalMap.IsBirationalContractionOver.mem_stableFixedDivisorOver_of_coeff_pos hX hXq
    hYnv hYQ hbc hres (by rw [← hPδ] at h1; exact h1) (by rw [← hQδ] at h2; exact h2) hG'p hG'pos

end MMP.BCHM
