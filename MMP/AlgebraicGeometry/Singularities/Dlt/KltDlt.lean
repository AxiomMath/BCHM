module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyLocal
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Divisor.QCartierFiniteDescent

/-!
# Kawamata log terminal pairs are divisorially log terminal

A klt pair `(X, Γ)` is dlt: the smooth locus of `X` is a dense open subset, so removing from it
the support of `Γ` leaves a nonempty open subset `X°` on which `(X°, 0)` is log smooth, and every
divisor over `X` (in particular every one whose center lies in `Z = X ∖ X°`) has positive log
discrepancy because `(X, Γ)` is klt.

## Main results

* `Flips.IsKawamataLogTerminal.isDivisoriallyLogTerminal`: a klt pair is dlt.

## Implementation notes

The base field `k` is an arbitrary perfect field rather than `ℂ`; perfectness is what makes the
smooth locus of a variety dense (`singularLocus_ne_top_and_dense_smoothLocus`), and over an
imperfect field a regular variety may be nowhere smooth, so that it is klt without being dlt.

The hypothesis `Γ ≥ 0` of [BCHM] is part of `Flips.IsKawamataLogTerminal`, whose underlying log
variety has a boundary `Γ` with coefficients in `[0, 1]`, so it is not a separate hypothesis.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry
open scoped WithZero

universe u

namespace MMP.Flips

open MMP.Mori MMP.BCHM

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

/-- With a presentation of `div(ω) + D` by Cartier divisors, every divisor over `X` (with proper
model) has a discrepancy computed with these choices. -/
private theorem exists_isDiscrepancyWith_of_presentation' (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) {D : RDivisor X} {ω : RationalPluriForms sX n 1}
    (hω : ω ≠ 0) {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hLc : ∀ j, (L j).IsCartier)
    (hsum : Divisor.toRDivisor (divisorOfForm ω) + D = ∑ j, r j • Divisor.toRDivisor (L j))
    (E : ProperDivisorOver k sX) : ∃ b, IsDiscrepancyWith sX n D ω r L E b := by
  haveI := E.isIntegral
  haveI := E.isNormal
  haveI := E.isLocallyNoetherian
  haveI := E.isDominant
  haveI := E.isProper
  haveI : CompactSpace E.Y := QuasiCompact.compactSpace_of_compactSpace E.f
  choose L' hL' using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant E.f (hLc j)
  exact ⟨_, hX, hn, hω, hLc, hsum, L', fun j => ⟨_, hL' j⟩, rfl⟩

/-- Positivity of a log discrepancy of a klt pair, computed with any canonical divisor `K'`
and any index `n'`. -/
private theorem pos_of_isLogDiscrepancy {n n' : ℕ} {K K' : Divisor X} {Γ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Γ) {F : Valuation X.functionField ℤᵐ⁰} {b : ℝ}
    (hb : IsLogDiscrepancy sX n' K' Γ F b) : 0 < b := by
  obtain ⟨hlv, hK, hC0, hpos⟩ := h
  obtain ⟨a, ha, rfl⟩ := hb
  obtain ⟨-, -, hF, E, ω', m', r', L', hE, -, hwd'⟩ := id ha
  obtain ⟨hX, hn', hω0', -⟩ := id hwd'
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain rfl : n = n' := by exact_mod_cast hn.symm.trans hn'
  obtain ⟨ω, hω0, hω⟩ := MMP.Positivity.IsCanonicalDivisor.exists_ordForm_eq hX hK
  have hDiv : divisorOfForm ω = K :=
    MMP.Mori.DivisorWithCoeffs.ext' fun Γ => by rw [MMP.Mori.coeff_divisorOfForm, hω]
  obtain ⟨m₂, r₂, L₂, hLc₂, hsum₂⟩ := id hC0
  rw [← hDiv] at hsum₂
  obtain ⟨a₀, ha₀⟩ := exists_isDiscrepancyWith_of_presentation' hX hn hω0 hLc₂ hsum₂ E
  have hdisc : IsDiscrepancy sX n K Γ F a₀ := ⟨hK, hC0, hF, E, ω, m₂, r₂, L₂, hE, hDiv, ha₀⟩
  have h1 := hpos F hF (1 + a₀) ⟨a₀, hdisc, rfl⟩
  have h2 := ha₀.eq hwd' rfl
  linarith

/-- On an open subset of the smooth locus missing `Supp Γ`, the restriction of the boundary of a
klt pair is zero and the restricted pair is log smooth. -/
private theorem isLogSmooth_restrictOpen_of_klt {n : ℕ} {K : Divisor X} {Γ : RDivisor X}
    (h : IsKawamataLogTerminal sX n K Γ) (U : X.Opens) [Nonempty U]
    (hU : U ≤ Mori.smoothLocus sX) (hΓ : ∀ x ∈ U, x ∉ Γ.supp) :
    IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Γ) := by
  have hX : IsNormalVariety k sX := h.1.isNormalVariety
  have hΓ0 : DivisorWithCoeffs.restrictOpen U Γ = 0 := by
    refine DivisorWithCoeffs.ext' fun W => ?_
    rw [DivisorWithCoeffs.coeff_zero, DivisorWithCoeffs.coeff_restrictOpen]
    by_contra hne
    have hmem := DivisorWithCoeffs.support_subset_supp hne
      (MMP.Flips.primeDivisor_genericPoint_mem_support
        (OpenWeilRestriction.primeDivisorMap U.ι W))
    refine hΓ _ W.genericPoint.2 ?_
    have e := OpenWeilRestriction.genericPoint_primeDivisorMap U.ι W
    exact (congrArg (· ∈ (Γ.supp : Set X)) e).mp hmem
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  have hsm : IsSmoothScheme (U.ι ≫ sX) := by
    unfold IsSmoothScheme
    rw [smoothLocus_eq_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq,
      ← smoothLocus_eq_smoothLocus]
    exact eq_top_iff.2 fun x _ => hU x.2
  have hKU := Divisor.IsCanonicalDivisor.restrictOpen hX h.2.1 U
  have hsnc : MMP.Flips.IsSNCDivisor (U.ι ≫ sX)
      (MMP.Intersection.reducedDivisor (0 : RDivisor U.toScheme)) := by
    have h0 : MMP.Intersection.reducedDivisor (0 : RDivisor U.toScheme) = 0 := by
      simp [MMP.Intersection.reducedDivisor, MMP.Intersection.reducedDivisorOf]
    rw [h0]
    refine ⟨fun E => Or.inl rfl, fun E hE => by simp at hE, fun p _ => ?_⟩
    have : IsRegularLocalRing (U.toScheme.presheaf.stalk p) :=
      ((MMP.singularLocus_ne_top_and_dense_smoothLocus sX).2 (U.ι ≫ sX) hsm p).1
    obtain ⟨m, z, hz⟩ := MMP.Mori.exists_isRegularSystemOfParameters (U.toScheme.presheaf.stalk p)
    exact ⟨m, z, fun E => absurd E.2.1 (by simp), hz, fun E => absurd E.2.1 (by simp),
      fun E => absurd E.2.1 (by simp)⟩
  rw [hΓ0]
  refine ⟨⟨hX.restrictOpen U, fun P => le_refl _, n, K.restrictOpen U, hKU, ?_⟩, hsm, hsnc⟩
  refine ⟨1, fun _ => 1, fun _ => K.restrictOpen U,
    fun _ => MMP.Fourfold.isCartier_of_isSmoothScheme hsm _, ?_⟩
  ext P
  simp [Divisor.toRDivisor]

/-- A Kawamata log terminal pair `(X, Γ)` over a perfect field is divisorially log terminal. -/
@[mmp "lem_bcv_model_klt_dlt"]
public theorem IsKawamataLogTerminal.isDivisoriallyLogTerminal {n : ℕ} {K : Divisor X}
    {Γ : RDivisor X} (h : IsKawamataLogTerminal sX n K Γ) :
    IsDivisoriallyLogTerminal sX Γ := by
  have hX : IsNormalVariety k sX := h.1.isNormalVariety
  let S : X.Opens := Mori.smoothLocus sX ⊓ Γ.supp.compl
  let Z : TopologicalSpace.Closeds X := ⟨(S : Set X)ᶜ, S.isOpen.isClosed_compl⟩
  have hZc : (Z.compl : X.Opens) = S := by ext; simp [Z]
  have hgen : genericPoint X ∈ S := by
    refine ⟨MMP.Threefold.Mori.OpenRestriction.genericPoint_mem_smoothLocus', ?_⟩
    intro hmem
    obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact MMP.Threefold.Mori.OpenRestriction.genericPoint_notMem_support E hE
  haveI : Nonempty (Z.compl : X.Opens) := hZc ▸ ⟨⟨genericPoint X, hgen⟩⟩
  refine ⟨⟨hX, fun P => (h.1.isBoundary P).1, n, K, h.2.1, h.2.2.1⟩, h.1.isBoundary, Z, ?_,
    fun n' K' E _ b hb => pos_of_isLogDiscrepancy h hb⟩
  exact isLogSmooth_restrictOpen_of_klt h (Z.compl : X.Opens)
    (fun x hx => (show x ∈ S from hZc ▸ hx).1) (fun x hx => (show x ∈ S from hZc ▸ hx).2)

end MMP.Flips
