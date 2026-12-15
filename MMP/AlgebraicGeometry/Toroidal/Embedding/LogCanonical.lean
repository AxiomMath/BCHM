module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Embedding.BoundaryDivisor
public import MMP.AlgebraicGeometry.Toroidal.Embedding.Defs
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyProperties
public import MMP.AlgebraicGeometry.Divisor.Canonical.ExistsDivisorOfForm
public import MMP.AlgebraicGeometry.Toroidal.Embedding.LogCanonicalCartier
public import MMP.AlgebraicGeometry.Toroidal.Embedding.FormOrderBound

/-!
# Toroidal embeddings give log canonical pairs

Let `X` be a normal variety of dimension `n` over `ℂ` with canonical divisor `K_X`, let
`U ⊆ X` be a toroidal embedding, and let `D_U` be the reduced divisor with support `X \ U`. Then
the pair `(X, D_U)` is log canonical.

## Main results

* `IsToroidalEmbedding.isLogCanonical`: for a toroidal embedding `U ⊆ X` of a normal variety
  over `ℂ` and any canonical divisor `K_X`, the pair `(X, D_U)` is log canonical.

## Implementation notes

* The statement is over `ℂ`, because `IsToroidalEmbedding.neg_one_le_ordPullback_of_ordForm_eq`,
  the lower bound `-1` on the order of the form `dz₁/z₁ ∧ ⋯ ∧ dzₙ/zₙ` in torus coordinates
  `z₁, …, zₙ` along a divisor over an affine toric variety, is stated over `ℂ`.
* Log canonicity is `Flips.IsLogCanonical`, which takes the canonical divisor `K_X` and the
  dimension `n` as explicit data; the result holds for every canonical divisor `K_X`.
* The reduced divisor `D_U` is regarded as an `ℝ`-divisor via `Mori.Divisor.toRDivisor`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73]
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.10
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace MMP

open MMP.Mori

section Helpers

open TopologicalSpace

open Classical in
/-- The coefficient of a prime divisor `E` of a Noetherian scheme `X` in the divisorial part of
`f⁻¹(Z)`. -/
private theorem coeff_preimageDivisor_aux {X B : Scheme.{0}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B) (E : Mori.PrimeDivisor X) :
    DivisorWithCoeffs.coeff (preimageDivisor f Z) E =
      if Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) E.support
        then 1 else 0 := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  simp only [hfin.mem_toFinset, Set.mem_setOf_eq]
  rfl

/-- The boundary divisor `D_U` is reduced: its coefficients are `0` or `1`. -/
private theorem coeff_boundaryDivisor_mem {X : Scheme.{0}} [IsLocallyNoetherian X]
    [CompactSpace X] (U : X.Opens) (E : Mori.PrimeDivisor X) :
    0 ≤ (boundaryDivisor U).coeff E ∧ (boundaryDivisor U).coeff E ≤ 1 := by
  classical
  haveI : IsNoetherian X := ⟨⟩
  haveI : NoetherianSpace X := inferInstance
  have : (boundaryDivisor U).coeff E = _ := coeff_preimageDivisor_aux (𝟙 X) U.compl E
  rw [this]
  split_ifs <;> simp

/-- The order of the pull-back of `h • τ` along a divisor over `X`. -/
private theorem ordPullback_smul_aux {k : Type} [Field k] [PerfectField k] {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] (hX : IsNormalVariety k sX) {n : ℕ}
    (hn : topologicalKrullDim X = n) (D : DivisorOver k sX) {m : ℤ}
    {h : X.functionField} (hh : h ≠ 0) {τ : RationalPluriForms sX n m} (hτ : τ ≠ 0) :
    haveI := D.isIntegral
    haveI := D.isLocallyNoetherian
    haveI := D.isDominant
    D.ordPullback (h • τ) =
      D.Y.ord (functionFieldMap D.f h) D.E.genericPoint + D.ordPullback τ := by
  have := D.isIntegral
  have := D.isLocallyNoetherian
  have := D.isDominant
  let := functionFieldAlgebra sX
  obtain ⟨β, N, hN⟩ := D.exists_ordPullback_eq hX hn
  have hhτ : h • τ ≠ 0 := smul_ne_zero hh hτ
  rw [hN m _ hhτ, hN m τ hτ]
  have hr : (ZTensorPower.basis β m).repr (h • τ) () =
      h * (ZTensorPower.basis β m).repr τ () := by
    have := congrArg (fun f => f ()) ((ZTensorPower.basis β m).repr.map_smul h τ)
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    exact this
  have hc0 := repr_ne_zero_of_ne_zero β hτ
  rw [hr, map_mul, Scheme.ord_mul ((map_ne_zero _).mpr hh) ((map_ne_zero _).mpr hc0)]
  ring

end Helpers

/-- **Toroidal embeddings give log canonical pairs.** If `U ⊆ X` is a toroidal embedding of a
normal variety `X` over `ℂ`, with boundary divisor `D_U`, then `(X, D_U)` is log canonical for
every canonical divisor `K_X` of `X`. -/
@[mmp "lem_tsr_toroidal_pair_lc"]
public theorem IsToroidalEmbedding.isLogCanonical {X : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [LocallyOfFiniteType sX] (hX : IsNormalVariety ℂ sX) {U : X.Opens}
    (hU : IsToroidalEmbedding sX U) {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) :
    Flips.IsLogCanonical sX n K (Divisor.toRDivisor (boundaryDivisor U)) := by
  classical
  haveI : IsAlgClosed ℂ := Complex.isAlgClosed
  haveI hXv : Mori.IsVariety ℂ sX := hX.1
  have hn : topologicalKrullDim X = n := hK.topologicalKrullDim_eq
  obtain ⟨ω₀, hω₀0, hω₀K⟩ := Divisor.IsCanonicalDivisor.exists_divisorOfForm_eq hX hK
  have hcomb : Flips.IsCartierCombination
      (Divisor.toRDivisor K + Divisor.toRDivisor (boundaryDivisor U)) := by
    refine ⟨1, fun _ => 1, fun _ => divisorOfForm ω₀ + boundaryDivisor U,
      fun _ => IsToroidalEmbedding.isCartier_divisorOfForm_add_boundaryDivisor hX hU hn hω₀0, ?_⟩
    rw [hω₀K]
    refine DivisorWithCoeffs.ext' fun Γ => ?_
    simp [Divisor.coeff_toRDivisor, DivisorWithCoeffs.coeff_add]
  refine ⟨⟨hX, fun E => ?_⟩, hK, hcomb, fun F _ a ha => ?_⟩
  · rw [Divisor.coeff_toRDivisor]
    obtain ⟨h0, h1⟩ := coeff_boundaryDivisor_mem U E
    exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
  obtain ⟨-, -, -, E, ω, m, r, L, -, -, hw⟩ := ha
  obtain ⟨-, -, hω0, hLc, hsum, L', hpb, haeq⟩ := hw
  have hcart := IsToroidalEmbedding.isCartier_divisorOfForm_add_boundaryDivisor hX hU hn hω0
  have hXn : Mori.IsNormalVariety ℂ sX := hX
  haveI := E.toDivisorOver.isIntegral
  haveI := E.toDivisorOver.isLocallyNoetherian
  haveI := E.toDivisorOver.isNormal
  haveI := E.toDivisorOver.isDominant
  haveI : IsProper E.f := E.isProper
  set x := E.f E.E.genericPoint with hx
  obtain ⟨V, hxV, φ, hφ⟩ := hcart x
  choose V' hV' φ' hφ' using fun j => hLc j x
  let Z0 := MMP.Mori.pointComponent x
  let g : X.functionField := MMP.Threefold.Mori.Helpers.evalFF Z0 (φ : RationalFunctions X)
  let g' : Fin m → X.functionField := fun j =>
    MMP.Threefold.Mori.Helpers.evalFF Z0 ((φ' j : RationalFunctions X))
  have hg0 : g ≠ 0 := (φ.isUnit.map _).ne_zero
  have hg'0 : ∀ j, g' j ≠ 0 := fun j => ((φ' j).isUnit.map _).ne_zero
  have hZ : ∀ Γ : Mori.PrimeDivisor X, Γ.component = Z0 := fun Γ => Subsingleton.elim
    (h := MMP.Threefold.Mori.Helpers.subsingleton_irreducibleComponents (X := X)) _ _
  have hgΓ : ∀ Γ : Mori.PrimeDivisor X, x ∈ Γ.support →
      X.ord g Γ.genericPoint = Γ.ordForm ω + (boundaryDivisor U).coeff Γ := by
    intro Γ hΓ
    have := hφ Γ ⟨x, hΓ, hxV⟩
    rw [MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ] at this
    rw [← this, DivisorWithCoeffs.coeff_add, coeff_divisorOfForm]
  have hg'Γ : ∀ (Γ : Mori.PrimeDivisor X) (j : Fin m), x ∈ Γ.support →
      X.ord (g' j) Γ.genericPoint = (L j).coeff Γ := by
    intro Γ j hΓ
    rw [hφ' j Γ ⟨x, hΓ, hV' j⟩, MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ]
  have hgi : g⁻¹ ≠ 0 := inv_ne_zero hg0
  set τ : RationalPluriForms sX n 1 := g⁻¹ • ω with hτ
  have hτ0 : τ ≠ 0 := smul_ne_zero hgi hω0
  have hordτ : ∀ Γ : Mori.PrimeDivisor X, Γ.ordForm τ = -X.ord g Γ.genericPoint + Γ.ordForm ω := by
    intro Γ
    rw [hτ, Γ.ordForm_smul_of_topologicalKrullDim_eq hn hgi hω0, ← zpow_neg_one,
      MMP.Mori.ord_zpow _ hg0]
    ring
  have hbound : -1 ≤ E.toDivisorOver.ordPullback τ := by
    refine IsToroidalEmbedding.neg_one_le_ordPullback_of_ordForm_eq hXn hn hU V hτ0
      (fun Γ hΓ => ?_) E.toDivisorOver hxV
    have hne : (Γ.support ∩ V).Nonempty := (Γ.genericPoint_mem_iff V).mp hΓ
    have := hφ Γ hne
    rw [MMP.Threefold.Mori.Helpers.ord_eq_scheme_ord, hZ] at this
    rw [hordτ, ← this, DivisorWithCoeffs.coeff_add, coeff_divisorOfForm]
    ring
  have e1 : E.toDivisorOver.ordPullback τ =
      - E.Y.ord (functionFieldMap E.f g) E.E.genericPoint + E.toDivisorOver.ordPullback ω := by
    rw [hτ, ordPullback_smul_aux hXn hn E.toDivisorOver hgi hω0, map_inv₀, ← zpow_neg_one,
      MMP.Mori.ord_zpow _ ((map_ne_zero _).mpr hg0)]
    ring
  have hco : ∀ Γ : Mori.PrimeDivisor X, (Γ.ordForm ω : ℝ) +
      ((boundaryDivisor U).coeff Γ : ℝ) = ∑ j, r j * ((L j).coeff Γ : ℝ) := by
    intro Γ
    have := congrArg (fun G : RDivisor X => G.coeff Γ) hsum
    simpa only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor, coeff_divisorOfForm,
      Flips.coeff_sum_smul_toRDivisor] using this
  let G : Option (Fin m) → X.functionField := fun j => Option.elim j g g'
  let w : Option (Fin m) → ℝ := fun j => Option.elim j 1 fun i => -r i
  have hG : ∀ j, G j ≠ 0 := by
    rintro (_ | i)
    exacts [hg0, hg'0 i]
  have key := MMP.Threefold.Bridges.sum_ord_functionFieldMap_eq_zero (f := E.f) E.E G hG w
    fun Γ hΓ => by
      simp only [Fintype.sum_option, G, w, Option.elim]
      simp_rw [hg'Γ Γ _ hΓ, hgΓ Γ hΓ]
      have e5 : ∑ i, ((L i).coeff Γ : ℝ) * -r i = -∑ i, r i * ((L i).coeff Γ : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e5]
      push_cast
      linarith [hco Γ]
  have hcoeffi : ∀ j, ((L' j).coeff E.E : ℝ) =
      E.Y.ord (functionFieldMap E.f (g' j)) E.E.genericPoint := by
    intro j
    obtain ⟨hC, hCp⟩ := hpb j
    exact_mod_cast MMP.Threefold.Bridges.coeff_isPullback_eq_ord_evalFF hCp (hφ' j) E.E (hV' j) Z0
  simp only [Fintype.sum_option, G, w, Option.elim] at key
  simp_rw [hcoeffi] at haeq
  have e5 : ∑ i, (E.Y.ord (functionFieldMap E.f (g' i)) E.E.genericPoint : ℝ) * -r i =
      -∑ i, r i * (E.Y.ord (functionFieldMap E.f (g' i)) E.E.genericPoint : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e5] at key
  have hb : (-1 : ℝ) ≤ (E.toDivisorOver.ordPullback τ : ℝ) := by exact_mod_cast hbound
  rw [e1] at hb
  push_cast at hb
  linarith

end MMP

end
