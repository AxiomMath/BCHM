module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Resolution.Principalization.SimultaneousLogResolution
public import MMP.AlgebraicGeometry.Singularities.GeneralAmple.AddGeneralAmpleKlt
import all MMP.AlgebraicGeometry.Bertini.FreeLinearSystem
import all MMP.AlgebraicGeometry.Morphisms.ValuativeCentre
import all MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
import all MMP.AlgebraicGeometry.Singularities.GeneralAmple.GeneralAmpleFamilyExists
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.CentreLift
public import MMP.AlgebraicGeometry.Morphisms.Birational.StrictTransformPrime

/-!
# Klt pairs absorb general members of ample classes

Let `W` be a normal projective variety over a field `k` of characteristic zero, `(W, Δ)` a klt
log variety with `Δ` a `ℚ`-divisor, and `A` an ample `ℚ`-Cartier `ℚ`-divisor on `W`. Then there
is an effective `ℚ`-divisor `H ∼_ℚ A` such that `(W, Δ + H)` is again a klt log variety.

One takes `H = (1/N) H_N` for a general member `H_N` of the very ample linear system `|NA|`,
`N ≥ 2`, whose pull-back to a log resolution of `(W, Δ)` is smooth and meets the boundary and
the exceptional divisors in simple normal crossings.

## Main results

* `Flips.IsKawamataLogTerminal.exists_isKawamataLogTerminal_add_of_isAmple`: a klt log variety
  `(W, Δ)` and an ample `ℚ`-divisor `A` give an effective `H ∼_ℚ A` with `(W, Δ + H)` klt.

## Implementation notes

* The statement is classically made over `ℂ`; here `k` is any field of characteristic zero, over
  which log resolutions exist and Bertini's theorem holds for free linear systems. Bertini's
  theorem is used in the form of a nonzero polynomial in the coefficients of a member of a free
  system, whose non-vanishing at a `k`-rational coefficient vector makes the member general; since
  `k` is infinite, such a coefficient vector exists, and algebraic closedness of `k` is not needed.
* The klt property is computed with a fixed canonical divisor `K` of dimension `n`, the same
  for `Δ` and for `Δ + H`. Normality of `W` and effectivity of `Δ` are part of `(W, Δ)` being a
  klt log variety (`Flips.IsKawamataLogTerminal`). The `ℚ`-divisors `Δ` and `Δ + H` enter the
  klt condition through `Mori.QDivisor.toRDivisor`.
* The proof builds a general family of ample `ℚ`-divisors with respect to a log resolution of
  `(W, Δ)` (`BCHM.IsGeneralAmpleFamily`) consisting of the single member `H`, and applies
  `BCHM.IsKawamataLogTerminal.add_sum_smul_of_isGeneralAmpleFamily`.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 2.13.5
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.59
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.KltAmple

open MMP.Threefold.Bridges
open Stacks.NonvanishingOpen (nonvanishingOpen)
open MMP.Resolution (IsSNCFamily componentsOf)
open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)

attribute [local instance] globalSectionsModule

/-- The invertibility of `L` in the spelling the zero scheme takes. -/
local instance {X : Scheme.{u}} {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L] :
    SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
  (inferInstance : Stacks.Ample.IsInvertibleModule X L)

section SNC

variable {k : Type u} [Field k] {N : ℕ} {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {L : X.Modules} [Stacks.Ample.IsInvertibleModule X L]

/-- General members of a free system have smooth traces: polynomial form, over any field of
characteristic zero. -/
private theorem exists_polynomial_smooth_zeroScheme' [CharZero k]
    [IsVariety k (X ↘ Spec (.of k))]
    (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : ⨆ c : Fin (N + 1) → k, nonvanishingOpen X L (systemSection s c) = ⊤)
    {I : Type u} [Finite I] {Y : I → Scheme.{u}} (ι : (i : I) → Y i ⟶ X)
    [∀ i, IsImmersion (ι i)] [∀ i, Smooth (ι i ≫ X ↘ Spec (.of k))] :
    ∃ Q : MvPolynomial (Fin (N + 1)) k, Q ≠ 0 ∧ ∀ c : Fin (N + 1) → k,
      MvPolynomial.eval c Q ≠ 0 →
        ∀ i, Smooth (((zeroScheme X L (systemSection s c)).comap (ι i)).subschemeι ≫ ι i ≫
          X ↘ Spec (.of k)) := by
  classical
  have hgen := exists_mem_subset_compl_supportSet (k := k) s hs
  have := Fintype.ofFinite I
  choose QY hQY0 hQY using fun i => exists_polynomial_smooth_trace (k := k) s hgen (ι i)
  refine ⟨∏ i, QY i, Finset.prod_ne_zero_iff.mpr fun i _ => hQY0 i, fun c hc i => hQY i c ?_⟩
  rw [map_prod] at hc
  exact (Finset.prod_ne_zero_iff.mp hc) i (Finset.mem_univ _)

/-- General members of the system contain no component of a stratum: polynomial form. -/
private lemma exists_polynomial_not_subset [CharZero k]
    [IsVariety k (X ↘ Spec (.of k))]
    (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : ⨆ c : Fin (N + 1) → k, nonvanishingOpen X L (systemSection s c) = ⊤)
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsImmersion j] [Smooth (j ≫ X ↘ Spec (.of k))]
    {Λ : Type u} [Finite Λ] (G : Λ → Y.IdealSheafData) :
    ∃ Q : MvPolynomial (Fin (N + 1)) k, Q ≠ 0 ∧ ∀ c : Fin (N + 1) → k,
      MvPolynomial.eval c Q ≠ 0 →
        ∀ (J : Set Λ), ∀ W ∈ componentsOf (⋂ i ∈ J, ((G i).support : Set Y)),
          ¬ W ⊆ (((zeroScheme X L (systemSection s c)).comap j).support : Set Y) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : IsNoetherian X := ⟨⟩
  have : TopologicalSpace.NoetherianSpace Y := by
    rw [TopologicalSpace.noetherianSpace_iff_isCompact]
    intro t
    rw [j.isEmbedding.isInducing.isCompact_iff]
    exact TopologicalSpace.NoetherianSpace.isCompact _
  let S : Set (Set Y) := ⋃ J : Set Λ, componentsOf (⋂ i ∈ J, ((G i).support : Set Y))
  have hclosed : ∀ J : Set Λ, IsClosed (⋂ i ∈ J, ((G i).support : Set Y)) := fun J =>
    isClosed_biInter fun i _ => (G i).support.isClosed
  have hSfin : S.Finite := Set.finite_iUnion fun J =>
    (MMP.Resolution.Aux.finite_and_cover_componentsOf (hclosed J)).1
  have hgen : ∀ W : S, ∃ ξ : Y, (W : Set Y) = closure {ξ} := by
    rintro ⟨W, hW⟩
    obtain ⟨J, hJ⟩ := Set.mem_iUnion.mp hW
    obtain ⟨ξ, -, hξ⟩ := MMP.Resolution.Aux.exists_eq_closure_of_mem_componentsOf (hclosed J) hJ
    exact ⟨ξ, hξ⟩
  choose ξ hξ using hgen
  choose P hP0 hP using exists_ne_zero_eval_ne_zero_imp_mem_nonvanishingOpen (k := k) s hs
  have := hSfin.fintype
  let Q : MvPolynomial (Fin (N + 1)) k := ∏ W : S, P (j.base (ξ W))
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun W _ => hP0 _
  refine ⟨Q, hQ, fun c hcQ J W hW hWH => ?_⟩
  have hWS : W ∈ S := Set.mem_iUnion.mpr ⟨J, hW⟩
  have hprod : ∏ W' : S, MvPolynomial.eval c (P (j.base (ξ W'))) ≠ 0 := by
    simpa only [Q, map_prod] using hcQ
  have hnv := hP (j.base (ξ ⟨W, hWS⟩)) c
    (Finset.prod_ne_zero_iff.mp hprod ⟨W, hWS⟩ (Finset.mem_univ _))
  have hmem : ξ ⟨W, hWS⟩ ∈ (((zeroScheme X L (systemSection s c)).comap j).support : Set Y) :=
    hWH (by
      have h := hξ ⟨W, hWS⟩
      simp only at h
      exact h.symm.subset (subset_closure (Set.mem_singleton _)))
  rw [Scheme.IdealSheafData.support_comap] at hmem
  exact notMem_supportSet_zeroScheme_of_mem_nonvanishingOpen L _ hnv hmem

/-- **Bertini's theorem for a free system and an snc family, in polynomial form, over any field of
characteristic zero.** -/
private theorem exists_polynomial_sncProp [CharZero k]
    [IsVariety k (X ↘ Spec (.of k))]
    (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : ⨆ c : Fin (N + 1) → k, nonvanishingOpen X L (systemSection s c) = ⊤)
    {Y : Scheme.{u}} (j : Y ⟶ X) [IsImmersion j] [Smooth (j ≫ X ↘ Spec (.of k))]
    {Λ : Type u} [Finite Λ] (G : Λ → Y.IdealSheafData)
    (hG : IsSNCFamily (j ≫ X ↘ Spec (.of k)) G) :
    ∃ Q : MvPolynomial (Fin (N + 1)) k, Q ≠ 0 ∧ ∀ c : Fin (N + 1) → k,
      MvPolynomial.eval c Q ≠ 0 →
      let H := (zeroScheme X L (systemSection s c)).comap j
      Smooth (H.subschemeι ≫ j ≫ X ↘ Spec (.of k)) ∧
      (∀ (J : Set Λ), ∀ W ∈ componentsOf (⋂ i ∈ J, ((G i).support : Set Y)),
        ¬ W ⊆ (H.support : Set Y)) ∧
      IsSNCFamily (j ≫ X ↘ Spec (.of k)) (fun o : Option Λ => o.elim H G) := by
  classical
  let Yι : Option (Set Λ) → Scheme.{u} := fun o => o.elim Y fun J => (stratum G J).subscheme
  let ι : (o : Option (Set Λ)) → Yι o ⟶ X := fun o => match o with
    | none => j
    | some J => (stratum G J).subschemeι ≫ j
  have : ∀ o, IsImmersion (ι o) := fun o => match o with
    | none => inferInstanceAs (IsImmersion j)
    | some J => inferInstanceAs (IsImmersion ((stratum G J).subschemeι ≫ j))
  have : ∀ o, Smooth (ι o ≫ X ↘ Spec (.of k)) := fun o => match o with
    | none => inferInstanceAs (Smooth (j ≫ X ↘ Spec (.of k)))
    | some J => by
      have := smooth_stratum (k := k) j G hG J
      change Smooth (((stratum G J).subschemeι ≫ j) ≫ X ↘ Spec (.of k))
      rwa [Category.assoc]
  obtain ⟨Q₁, hQ₁, hc₁⟩ := exists_polynomial_smooth_zeroScheme' (k := k) s hs ι
  obtain ⟨Q₂, hQ₂, hc₂⟩ := exists_polynomial_not_subset s hs j G
  refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, fun c hc => ?_⟩
  rw [map_mul] at hc
  have h₁ := hc₁ c (left_ne_zero_of_mul hc)
  have hW := hc₂ c (right_ne_zero_of_mul hc)
  have hH : Smooth (((zeroScheme X L (systemSection s c)).comap j).subschemeι ≫ j ≫
      X ↘ Spec (.of k)) := h₁ none
  refine ⟨hH, hW, isSNCFamily_of_smooth_strata s j G hG c hH (fun J => ?_) hW⟩
  have : Smooth (((zeroScheme X L (systemSection s c)).comap
      ((stratum G J).subschemeι ≫ j)).subschemeι ≫ ((stratum G J).subschemeι ≫ j) ≫
        X ↘ Spec (.of k)) := h₁ (some J)
  simpa only [Category.assoc] using this

end SNC

section SNCAdd

open TopologicalSpace MMP.Resolution

variable {k : Type u} [Field k] {N : ℕ} {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
  {L : Y.Modules} [Stacks.Ample.IsInvertibleModule Y L]

open Classical in
/-- **Bertini's theorem for simple normal crossings in the space of sections, in polynomial form,
over any field of characteristic zero.** -/
private theorem exists_polynomial_smooth_zeroScheme_isSNC_add [CharZero k]
    [IsSmoothVariety k (Y ↘ Spec (.of k))] {R : Type*} [Zero R]
    (s : Fin (N + 1) → Γ(L, ⊤))
    (hs : ⨆ c : Fin (N + 1) → k, nonvanishingOpen Y L (systemSection s c) = ⊤)
    (G : MMP.Mori.DivisorWithCoeffs R Y)
    (hG : G.IsSNC (Y ↘ Spec (.of k))) :
    ∃ Q : MvPolynomial (Fin (N + 1)) k, Q ≠ 0 ∧ ∀ c : Fin (N + 1) → k,
      MvPolynomial.eval c Q ≠ 0 →
        Smooth ((zeroScheme Y L (systemSection s c)).subschemeι ≫ Y ↘ Spec (.of k)) ∧
        ∃ T : Finset (MMP.Mori.PrimeDivisor Y),
          (∀ Z : Set Y, Maximal (fun W : Set Y => IsIrreducible W ∧
              W ⊆ (zeroScheme Y L (systemSection s c)).support) Z ↔ ∃ E ∈ T, E.support = Z) ∧
          Disjoint T G.support ∧
          (∑ E ∈ T ∪ G.support, Finsupp.single E (1 : ℤ) : MMP.Mori.Divisor Y).IsSNC
            (Y ↘ Spec (.of k)) := by
  classical
  haveI : Smooth (𝟙 Y ≫ Y ↘ Spec (.of k)) := by rw [Category.id_comp]; infer_instance
  haveI : NoetherianSpace Y := Aux.noetherianSpace_of_finiteType (Y ↘ Spec (.of k))
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have hfam : IsSNCFamily (𝟙 Y ≫ Y ↘ Spec (.of k)) (fun E : G.support => E.1.idealSheaf) := by
    rw [Category.id_comp]; exact isSNCFamily_idealSheaf_of_isSNC hG
  obtain ⟨Q, hQ0, hUc⟩ := exists_polynomial_sncProp s hs (𝟙 Y) _ hfam
  refine ⟨Q, hQ0, fun c hcU => ?_⟩
  obtain ⟨hsm, havoid, hsnc⟩ := hUc c hcU
  set Z := zeroScheme Y L (systemSection s c)
  simp only [Scheme.IdealSheafData.comap_id, Category.id_comp] at hsm havoid hsnc
  rw [Scheme.IdealSheafData.comap_id] at hsm
  have hZpure : MMP.Mori.IsPureCodimOne Z.support := (hsnc.1 none).2.1
  set C := componentsOf (Z.support : Set Y)
  have hfin : C.Finite := (Aux.finite_and_cover_componentsOf Z.support.isClosed).1
  haveI : Fintype C := hfin.fintype
  choose ξ hξV hξ1 using fun V : C => exists_coheight_eq_one_of_mem_componentsOf hZpure V.2
  let P : C → MMP.Mori.PrimeDivisor Y := fun V => PrimeDivisor.ofCoheightOne (ξ V) (hξ1 V)
  have hPsupp : ∀ V : C, (P V).support = V := fun V => by
    change ((Stacks.Chow.integralComponentAt (ξ V)).support : Set Y) = V
    rw [Stacks.Chow.coe_support_integralComponentAt, ← hξV]
  have hPideal : ∀ V : C, (P V).idealSheaf = componentsFamily (Z.support : Set Y) V := by
    intro V
    change Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({ξ V} : Set Y)) =
      Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (V : Set Y))
    congr 1
    ext1
    rw [Closeds.coe_closure, Closeds.coe_closure, hξV V, closure_closure]
  let T : Finset (MMP.Mori.PrimeDivisor Y) := Finset.univ.image P
  have hTsub : ∀ E ∈ T, E.support ⊆ (Z.support : Set Y) := by
    intro E hE
    obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hE
    rw [hPsupp]
    exact V.2.1.2
  -- the stalk of a component of `Z` is that of `Z`, and only one component passes through
  have hloc : ∀ (x : Y) {n : ℕ} (z : Fin n → Y.presheaf.stalk x) (m : Fin n),
      MMP.Mori.IsRegularSystemOfParameters z →
      IdealSheafData.stalk Z x = Ideal.span {z m} → ∀ V : C, x ∈ (V : Set Y) →
      IdealSheafData.stalk (P V).idealSheaf x = Ideal.span {z m} ∧
        ∀ V' : C, x ∈ (V' : Set Y) → V' = V := fun x n z m hz hZx V hxV => by
    rw [hPideal]
    exact stalk_componentsFamily_eq_span_and_unique Z hz hZx V hxV
  refine ⟨hsm, T, fun W => ?_, ?_, ?_⟩
  · constructor
    · intro hW
      exact ⟨P ⟨W, hW⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), hPsupp _⟩
    · rintro ⟨E, hE, rfl⟩
      obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hE
      rw [hPsupp]
      exact V.2
  · rw [Finset.disjoint_left]
    intro E hET hED
    have hirr : IsIrreducible E.support := by
      rw [PrimeDivisor.support_eq_closure]; exact isIrreducible_singleton.closure
    have hcomp : E.support ∈ componentsOf (⋂ i ∈ ({⟨E, hED⟩} : Set G.support),
        ((i.1.idealSheaf.support : Set Y))) := by
      simp only [Set.mem_singleton_iff, Set.iInter_iInter_eq_left]
      exact ⟨⟨hirr, le_rfl⟩, fun W hW _ => hW.2⟩
    exact havoid _ _ hcomp (hTsub E hET)
  · have hsupp : (∑ E ∈ T ∪ G.support, Finsupp.single E (1 : ℤ) :
        MMP.Mori.Divisor Y).support = T ∪ G.support := by
      ext E
      rw [Finsupp.mem_support_iff, Finsupp.finset_sum_apply]
      simp [Finsupp.single_apply]
      tauto
    rw [MMP.Mori.DivisorWithCoeffs.IsSNC, hsupp]
    refine ⟨fun E hE => ?_, fun x => ?_⟩
    · rcases Finset.mem_union.1 hE with hET | hED
      · obtain ⟨V, -, rfl⟩ := Finset.mem_image.1 hET
        refine isSmoothScheme_subscheme_of_stalk_eq_span_parameter _ _ fun y hy => ?_
        have hyV : y ∈ (V : Set Y) := by rw [← hPsupp V]; exact hy
        obtain ⟨n, z, c, hz, hc, -⟩ := hsnc.2 y
        let i : {o : Option G.support //
            y ∈ ((fun o : Option G.support => o.elim Z fun E => E.1.idealSheaf) o).support} :=
          ⟨none, V.2.1.2 hyV⟩
        exact ⟨n, z, c i, hz, (hloc y z (c i) hz (hc i) V hyV).1⟩
      · exact hG.1 E hED
    · obtain ⟨n, z, c, hz, hc, hinj⟩ := hsnc.2 x
      have hmemT : ∀ E : {E : MMP.Mori.PrimeDivisor Y // E ∈ T ∪ G.support ∧ x ∈ E.support},
          E.1 ∉ G.support → E.1 ∈ T :=
        fun E h => (Finset.mem_union.1 E.2.1).resolve_right h
      have hcomp : ∀ E : {E : MMP.Mori.PrimeDivisor Y // E ∈ T ∪ G.support ∧ x ∈ E.support},
          E.1 ∉ G.support → ∃ V : C, x ∈ (V : Set Y) ∧ P V = E.1 := by
        intro E h
        obtain ⟨V, -, hV⟩ := Finset.mem_image.1 (hmemT E h)
        refine ⟨V, ?_, hV⟩
        rw [← hPsupp V, hV]
        exact E.2.2
      let j : {E : MMP.Mori.PrimeDivisor Y // E ∈ T ∪ G.support ∧ x ∈ E.support} → Fin n :=
        fun E => if h : E.1 ∈ G.support then c ⟨some ⟨E.1, h⟩, E.2.2⟩
          else c ⟨none, hTsub _ (hmemT E h) E.2.2⟩
      refine ⟨n, z, j, hz, fun E E' hEE' => ?_, fun E => ?_⟩
      · by_cases hE : E.1 ∈ G.support <;> by_cases hE' : E'.1 ∈ G.support
        · have h := hinj (show c _ = c _ from (dif_pos hE).symm.trans (hEE'.trans (dif_pos hE')))
          have h' := congrArg Subtype.val h
          simp only [Option.some.injEq] at h'
          exact Subtype.ext (Subtype.mk.inj h')
        · have h := hinj (show c _ = c _ from (dif_pos hE).symm.trans (hEE'.trans (dif_neg hE')))
          exact absurd (congrArg Subtype.val h) (by simp)
        · have h := hinj (show c _ = c _ from (dif_neg hE).symm.trans (hEE'.trans (dif_pos hE')))
          exact absurd (congrArg Subtype.val h) (by simp)
        · obtain ⟨V, hxV, hV⟩ := hcomp E hE
          obtain ⟨V', hxV', hV'⟩ := hcomp E' hE'
          have hZx := hc ⟨none, hTsub _ (hmemT E hE) E.2.2⟩
          have := (hloc x z _ hz hZx V hxV).2 V' hxV'
          subst this
          exact Subtype.ext (hV.symm.trans hV')
      · by_cases hE : E.1 ∈ G.support
        · have hjE : j E = c ⟨some ⟨E.1, hE⟩, E.2.2⟩ := dif_pos hE
          rw [hjE]
          exact hc ⟨some ⟨E.1, hE⟩, E.2.2⟩
        · have hjE : j E = c ⟨none, hTsub _ (hmemT E hE) E.2.2⟩ := dif_neg hE
          rw [hjE]
          obtain ⟨V, hxV, hV⟩ := hcomp E hE
          have := (hloc x z _ hz (hc ⟨none, hTsub _ (hmemT E hE) E.2.2⟩) V hxV).1
          rwa [hV] at this

end SNCAdd

section WeilBertini

open MMP.Mori TopologicalSpace

open Classical in
/-- **Bertini's theorem for snc divisors, in Weil-divisor form, over any field of characteristic
zero.** -/
private theorem exists_polynomial_zeroDivisor_eq_sum_isSNC' {k : Type u} [Field k]
    [CharZero k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsSmoothVariety k (Y ↘ Spec (.of k))] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (D : Divisor Y) (hD : D.IsCartier) {ι : Type*} [Fintype ι]
    (t : ι → D.divisorialSubmodule ⊤)
    (ht : ∀ y : Y, ∃ (i : ι) (hi : t i ≠ 0), y ∉ (D.zeroDivisor (t i) hi).supp)
    (S : Finset (MMP.Mori.PrimeDivisor Y))
    (hS : DivisorWithCoeffs.IsSNC (Y ↘ Spec (.of k)) (∑ E ∈ S, Finsupp.single E (1 : ℤ))) :
    ∃ Q : MvPolynomial ι k, Q ≠ 0 ∧ ∀ c : ι → k, MvPolynomial.eval c Q ≠ 0 →
      ∀ hτ : (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i) ≠ 0,
        ∃ T : Finset (MMP.Mori.PrimeDivisor Y),
          D.zeroDivisor _ hτ = ∑ E ∈ T, Finsupp.single E (1 : ℤ) ∧ Disjoint T S ∧
          DivisorWithCoeffs.IsSNC (Y ↘ Spec (.of k)) (∑ E ∈ T ∪ S, Finsupp.single E (1 : ℤ)) ∧
          ∀ E ∈ T, ∀ E' ∈ T, E ≠ E' → Disjoint E.support E'.support := by
  classical
  have hL := hD.isInvertibleModule_divisorialSheaf
  have : TopologicalSpace.NoetherianSpace Y :=
    MMP.Resolution.Aux.noetherianSpace_of_finiteType (Y ↘ Spec (.of k))
  obtain ⟨i₀, -, -⟩ := ht (Nonempty.some inferInstance)
  set N := Fintype.card ι - 1
  have hcard : Fintype.card ι = N + 1 := by
    have := Fintype.card_pos_iff.mpr ⟨i₀⟩
    omega
  let e : ι ≃ Fin (N + 1) := Fintype.equivFinOfCardEq hcard
  let s : Fin (N + 1) → Γ(D.divisorialSheaf, ⊤) := fun j => t (e.symm j)
  have hsys : ∀ c : ι → k, MMP.Threefold.Bridges.systemSection (k := k) s (c ∘ e.symm) =
      ∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i := by
    intro c
    rw [MMP.Threefold.Bridges.systemSection_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun j => rfl)
  have hs : ⨆ c : Fin (N + 1) → k, Stacks.NonvanishingOpen.nonvanishingOpen Y D.divisorialSheaf
      (MMP.Threefold.Bridges.systemSection s c) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨i, hi, hy⟩ := ht y
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨Pi.single (e i) 1, ?_⟩
    have h1 : MMP.Threefold.Bridges.systemSection (k := k) s (Pi.single (e i) 1) = t i := by
      rw [MMP.Threefold.Bridges.systemSection_apply,
        Finset.sum_eq_single (e i) (fun j _ hj => by simp [hj]) (by simp)]
      simp only [s, Equiv.symm_apply_apply, Pi.single_eq_same]
      exact one_smul k _
    rw [h1]
    exact mem_nonvanishingOpen_of_notMem_supp D hD (t i) hi y hy
  obtain ⟨Q', hQ'0, hQ'⟩ := exists_polynomial_smooth_zeroScheme_isSNC_add s hs _ hS
  -- the general member alone is an snc family, i.e. a smooth divisor
  have : Smooth (𝟙 Y ≫ Y ↘ Spec (.of k)) := by
    rw [Category.id_comp]
    infer_instance
  have hG : MMP.Resolution.IsSNCFamily (𝟙 Y ≫ Y ↘ Spec (.of k))
      (PEmpty.elim : PEmpty.{u + 1} → _) := by
    refine ⟨fun i => i.elim, fun x => ?_⟩
    obtain ⟨n, z, -, hz, -⟩ := hS.2 x
    exact ⟨n, z, fun i => i.1.elim, hz, fun i => i.1.elim, fun i => i.1.elim⟩
  obtain ⟨Q₂, hQ₂0, hQ₂⟩ := exists_polynomial_sncProp s hs (𝟙 Y) _ hG
  refine ⟨MvPolynomial.rename e.symm (Q' * Q₂), fun h => mul_ne_zero hQ'0 hQ₂0
    (MvPolynomial.rename_injective _ e.symm.injective (h.trans (map_zero _).symm)),
    fun c hc hτ => ?_⟩
  rw [MvPolynomial.eval_rename, map_mul] at hc
  have hc' : MvPolynomial.eval (c ∘ e.symm) Q' ≠ 0 := left_ne_zero_of_mul hc
  have hc₂ : MvPolynomial.eval (c ∘ e.symm) Q₂ ≠ 0 := right_ne_zero_of_mul hc
  obtain ⟨-, T, hTcomp, hTS, hsnc⟩ := hQ' (c ∘ e.symm) hc'
  obtain ⟨-, -, hsncZ⟩ := hQ₂ (c ∘ e.symm) hc₂
  simp only [Scheme.IdealSheafData.comap_id] at hsncZ
  rw [support_sum_single] at hTS hsnc
  rw [hsys] at hsncZ hTcomp
  have hred : IsReduced (zeroScheme Y D.divisorialSheaf
      (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i)).subscheme :=
    (hsncZ.1 none).1
  have hZ : ∀ x ∈ (zeroScheme Y D.divisorialSheaf
      (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i)).support,
      ∃ (n : ℕ) (z : Fin n → Y.presheaf.stalk x) (m : Fin n), IsRegularSystemOfParameters z ∧
        IdealSheafData.stalk (zeroScheme Y D.divisorialSheaf
          (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i)) x =
          Ideal.span {z m} := fun x hx => by
    obtain ⟨n, z, j, hz, hI, -⟩ := hsncZ.2 x
    exact ⟨n, z, j ⟨none, hx⟩, hz, hI ⟨none, hx⟩⟩
  refine ⟨T, ?_, hTS, hsnc, fun E hE E' hE' => disjoint_support_of_mem_componentsOf hZ
    ((hTcomp E.support).mpr ⟨E, hE, rfl⟩) ((hTcomp E'.support).mpr ⟨E', hE', rfl⟩)⟩
  ext E
  change (D.zeroDivisor _ hτ).coeff E =
    DivisorWithCoeffs.coeff (∑ E ∈ T, Finsupp.single E (1 : ℤ) : Divisor Y) E
  rw [coeff_sum_single]
  split_ifs with hET
  · exact @coeff_zeroDivisor_eq_one_of_isReduced Y _ _ _ _ D hD _ _ hτ hred E
      (((hTcomp E.support).mpr ⟨E, hET, rfl⟩).1.2
        (MMP.Flips.primeDivisor_genericPoint_mem_support E))
  · by_cases hEZ : E.genericPoint ∈
        (zeroScheme Y D.divisorialSheaf
          (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i)).supportSet
    · exfalso
      obtain ⟨-, hcov⟩ := MMP.Resolution.Aux.finite_and_cover_componentsOf
        (zeroScheme Y D.divisorialSheaf
          (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i)).support.isClosed
      obtain ⟨W, hW, hEW⟩ := Set.mem_sUnion.mp (hcov hEZ)
      obtain ⟨E', hE'T, hE'W⟩ := (hTcomp W).mp hW
      exact hET (by
        rwa [(MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support E' E
          (hE'W ▸ hEW)).symm])
    · exact coeff_zeroDivisor_eq_zero_of_notMem D hD _ hτ E hEZ

open Classical in
/-- **Bertini for a system pulled back along a dominant morphism from a smooth variety, in
Weil-divisor form, over any field of characteristic zero.** -/
private theorem exists_polynomial_pullback_zeroDivisor_eq_sum_isSNC_of_isDominant' {k : Type u}
    [Field k] [CharZero k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian Y] [IsNormal Y] {f : Y ⟶ X} [IsDominant f]
    [IsSmoothVariety k (f ≫ sX)] {H : Divisor X} (hHc : H.IsCartier) {ι : Type*} [Fintype ι]
    (s : ι → H.divisorialSubmodule ⊤)
    (hs : ∀ y : Y, ∃ (i : ι) (hi : s i ≠ 0), f y ∉ (H.zeroDivisor (s i) hi).supp)
    (S : Finset (MMP.Mori.PrimeDivisor Y))
    (hS : DivisorWithCoeffs.IsSNC (f ≫ sX) (∑ E ∈ S, Finsupp.single E (1 : ℤ))) :
    ∃ Q : MvPolynomial ι k, Q ≠ 0 ∧ ∀ c : ι → k, MvPolynomial.eval c Q ≠ 0 →
      ∀ (hσ : (∑ i, scalarsToGlobalSections k sX (c i) • s i) ≠ 0)
        (hB : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉
          (H.zeroDivisor (∑ i, scalarsToGlobalSections k sX (c i) • s i) hσ).supp)
        (H' : Divisor Y),
        (H.zeroDivisor (∑ i, scalarsToGlobalSections k sX (c i) • s i) hσ).IsPullback f hB H' →
        ∃ T : Finset (MMP.Mori.PrimeDivisor Y), H' = ∑ E ∈ T, Finsupp.single E (1 : ℤ) ∧
          Disjoint T S ∧
          DivisorWithCoeffs.IsSNC (f ≫ sX) (∑ E ∈ T ∪ S, Finsupp.single E (1 : ℤ)) ∧
          ∀ E ∈ T, ∀ E' ∈ T, E ≠ E' → Disjoint E.support E'.support := by
  classical
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (f ≫ sX)
  let : Y.Over (Spec (.of k)) := ⟨f ≫ sX⟩
  have : IsSmoothVariety k (Y ↘ Spec (.of k)) := ‹IsSmoothVariety k (f ≫ sX)›
  have hBH : ∀ Z : irreducibleComponents Y, f (componentGenericPoint Y Z) ∉ H.supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f _ Z
  have hD' := Divisor.isPullback_pullback hHc hBH
  set t : ι → (H.pullback hHc hBH).divisorialSubmodule ⊤ := fun i => pullSec f hHc hD' (s i)
  have ht : ∀ y : Y, ∃ (i : ι) (hi : t i ≠ 0),
      y ∉ ((H.pullback hHc hBH).zeroDivisor (t i) hi).supp := by
    intro y
    obtain ⟨i, hi, hy⟩ := hs y
    obtain ⟨h, hpb⟩ := isPullback_zeroDivisor_pullSec f hHc hD' (s i) hi
      (fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant f _ Z)
    refine ⟨i, h, fun hmem => hy ?_⟩
    have := MMP.Flips.supp_eq_preimage_supp_of_isPullback
      ((Divisor.isCartier_principalDivisor _).add hHc) (Divisor.zeroDivisor_nonneg _ _ hi) hpb
    have hmem' : y ∈ (((H.pullback hHc hBH).zeroDivisor (t i) h).supp : Set Y) := hmem
    rwa [this] at hmem'
  obtain ⟨Q, hQ0, hQ⟩ := exists_polynomial_zeroDivisor_eq_sum_isSNC' (k := k) (Y := Y)
    (H.pullback hHc hBH) (MMP.Fourfold.isCartier_of_isPullback f hHc hD') t ht S hS
  refine ⟨Q, hQ0, fun c hc hσ hB H' hH' => ?_⟩
  have hτeq : (∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i) =
      pullSec f hHc hD' (∑ i, scalarsToGlobalSections k sX (c i) • s i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pullSec_smul]
    congr 1
  obtain ⟨hτ0, hpbτ⟩ := isPullback_zeroDivisor_pullSec f hHc hD' _ hσ hB
  obtain ⟨T, hT, hTS, hsnc, hdisj⟩ := hQ c hc (hτeq ▸ hτ0)
  refine ⟨T, ?_, hTS, hsnc, hdisj⟩
  rw [hH'.eq ((Divisor.isCartier_principalDivisor _).add hHc) hpbτ, ← hT]
  congr 1
  exact hτeq.symm

end WeilBertini

section Bertini

open MMP.Mori MMP.Flips MMP.BCHM

open Classical in
/-- **Bertini on one log resolution, over any field of characteristic zero.** -/
private theorem bertini_triple'
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : Mori.IsProjectiveVariety k sX) (t : LogResolutionTriple sX)
    {D : Divisor X} (hD : D.IsCartier) {M : ℕ} (s : Fin (M + 1) → D.divisorialSubmodule ⊤)
    (hs : ∀ x : X, ∃ (i : Fin (M + 1)) (hi : s i ≠ 0), x ∉ (D.zeroDivisor (s i) hi).supp)
    (S : Finset (Mori.PrimeDivisor t.Y))
    (hS : DivisorWithCoeffs.IsSNC (t.f ≫ sX) (∑ E ∈ S, Finsupp.single E (1 : ℤ)))
    (hSig : ∀ E, t.sigma.coeff E ≠ 0 → E ∈ S) :
    ∃ Q : MvPolynomial (Fin (M + 1)) k, Q ≠ 0 ∧ ∀ c : Fin (M + 1) → k,
      MvPolynomial.eval c Q ≠ 0 →
      ∃ hσ : (∑ i, scalarsToGlobalSections k sX (c i) • s i) ≠ 0,
        (∀ P, (D.zeroDivisor _ hσ).coeff P ≠ 0 → t.G.coeff P = 0) ∧
        ∃ (hB : ∀ Z : irreducibleComponents t.Y,
            t.f (componentGenericPoint t.Y Z) ∉ (D.zeroDivisor _ hσ).supp)
          (T' : Finset (Mori.PrimeDivisor t.Y)),
          (D.zeroDivisor _ hσ).IsPullback t.f hB (∑ E ∈ T', Finsupp.single E (1 : ℤ)) ∧
          Disjoint T' S ∧
          DivisorWithCoeffs.IsSNC (t.f ≫ sX) (∑ E ∈ T' ∪ S, Finsupp.single E (1 : ℤ)) := by
  classical
  haveI : IsIntegral X := hX.toIsIntegral
  haveI := isSmoothVariety_triple t
  haveI : IsDominant t.f := (isBirationalMorphism_triple t).isDominant
  haveI := isProper_triple t
  haveI : CompactSpace t.Y := QuasiCompact.compactSpace_of_compactSpace t.f
  have hXn : IsNormalVariety k sX := ⟨inferInstance, inferInstance⟩
  obtain ⟨Q₁, hQ₁, hQ₁'⟩ := exists_polynomial_pullback_zeroDivisor_eq_sum_isSNC_of_isDominant'
    (sX := sX) (f := t.f) hD s (fun y => hs (t.f y)) S hS
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨j₀, hj₀, -⟩ := hs x₀
  obtain ⟨Q₂, hQ₂, hσ⟩ := MMP.BCHM.exists_polynomial_sum_smul_ne_zero sX s j₀ hj₀
  refine ⟨Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, fun c hc => ?_⟩
  rw [map_mul] at hc
  have hσc := hσ c (right_ne_zero_of_mul hc)
  refine ⟨hσc, ?_⟩
  have hB : ∀ Z : irreducibleComponents t.Y, t.f (componentGenericPoint t.Y Z) ∉
      (D.zeroDivisor (∑ i, scalarsToGlobalSections k sX (c i) • s i) hσc).supp :=
    fun Z => MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant t.f _ Z
  have hZc : (D.zeroDivisor (∑ i, scalarsToGlobalSections k sX (c i) • s i) hσc).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hD
  obtain ⟨H', hH'⟩ := hZc.exists_isPullback hB
  obtain ⟨T', hT', hTS, hsnc, -⟩ := hQ₁' c (left_ne_zero_of_mul hc) hσc hB H' hH'
  subst hT'
  refine ⟨?_, hB, T', hH', hTS, hsnc⟩
  intro P hP
  by_contra hG
  obtain ⟨E, hEP, hiso, -⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hXn
      (isNormalVariety_triple t) (isBirationalMorphism_triple t) P
  haveI := hiso
  have hcoeff := MMP.Positivity.coeff_eq_of_isPullback E P hEP hZc hH'
  rw [MMP.BCHM.coeff_sum_single] at hcoeff
  have hET : E ∈ T' := by
    by_contra hE
    rw [if_neg hE] at hcoeff
    exact hP hcoeff.symm
  have hσE : t.sigma.coeff E = 1 := by
    refine t.coeff_sigma_eq_one_of_birationalInverseTransform (isBirationalMorphism_triple t) E ?_
    rw [coeff_birationalInverseTransform_of_map_eq hXn t.G (isNormalVariety_triple t)
      (isBirationalMorphism_triple t) E P hEP]
    exact hG
  exact Finset.disjoint_left.1 hTS hET (hSig E (by rw [hσE]; exact one_ne_zero))

open Classical in
/-- **A general member of a free system meets finitely many log resolutions transversally, over
any field of characteristic zero.** -/
private theorem exists_general_member'
    {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    (hX : Mori.IsProjectiveVariety k sX) {J : Type*} [Finite J] (T : J → LogResolutionTriple sX)
    {D : Divisor X} (hD : D.IsCartier) {M : ℕ} (s : Fin (M + 1) → D.divisorialSubmodule ⊤)
    (hs : ∀ x : X, ∃ (i : Fin (M + 1)) (hi : s i ≠ 0), x ∉ (D.zeroDivisor (s i) hi).supp)
    (S : ∀ j, Finset (Mori.PrimeDivisor (T j).Y))
    (hS : ∀ j, DivisorWithCoeffs.IsSNC ((T j).f ≫ sX) (∑ E ∈ S j, Finsupp.single E (1 : ℤ)))
    (hSig : ∀ j E, (T j).sigma.coeff E ≠ 0 → E ∈ S j) :
    ∃ (σ : D.divisorialSubmodule ⊤) (hσ : σ ≠ 0), ∀ j,
      (∀ P, (D.zeroDivisor σ hσ).coeff P ≠ 0 → (T j).G.coeff P = 0) ∧
      ∃ (hB : ∀ Z : irreducibleComponents (T j).Y,
          (T j).f (componentGenericPoint (T j).Y Z) ∉ (D.zeroDivisor σ hσ).supp)
        (T' : Finset (Mori.PrimeDivisor (T j).Y)),
        (D.zeroDivisor σ hσ).IsPullback (T j).f hB (∑ E ∈ T', Finsupp.single E (1 : ℤ)) ∧
        Disjoint T' (S j) ∧
        DivisorWithCoeffs.IsSNC ((T j).f ≫ sX) (∑ E ∈ T' ∪ S j, Finsupp.single E (1 : ℤ)) := by
  haveI : IsIntegral X := hX.toIsIntegral
  haveI := Fintype.ofFinite J
  choose Q hQ0 hQ using fun j => bertini_triple' hX (T j) hD s hs (S j) (hS j) (hSig j)
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨j₀, hj₀, -⟩ := hs x₀
  obtain ⟨Q₂, hQ₂, hσ⟩ := MMP.BCHM.exists_polynomial_sum_smul_ne_zero sX s j₀ hj₀
  have h0 : Q₂ * ∏ j, Q j ≠ 0 :=
    mul_ne_zero hQ₂ (Finset.prod_ne_zero_iff.2 fun j _ => hQ0 j)
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.eval c (Q₂ * ∏ j, Q j) ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (MvPolynomial.funext fun c => by rw [h c, map_zero])
  rw [map_mul, map_prod] at hc
  have hcj : ∀ j, MvPolynomial.eval c (Q j) ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hc) j (Finset.mem_univ j)
  have hσc := hσ c (left_ne_zero_of_mul hc)
  refine ⟨∑ i, scalarsToGlobalSections k sX (c i) • s i, hσc, fun j => ?_⟩
  obtain ⟨_, hG, hB, T', hpb, hdisj, hsnc⟩ := hQ j c (hcj j)
  exact ⟨hG, hB, T', hpb, hdisj, hsnc⟩

end Bertini

section Main

open MMP.Mori MMP.Flips MMP.BCHM

private theorem transformDivisor_mapCoeffs_aux' {X' Y' : Scheme.{u}} {R S : Type*}
    [AddCommGroup R] [AddCommGroup S] (f : R →+ S) (φ : X'.RationalMap Y')
    (D : DivisorWithCoeffs R X') :
    RationalMap.transformDivisor φ (DivisorWithCoeffs.mapCoeffsAddMonoidHom f D) =
      DivisorWithCoeffs.mapCoeffsAddMonoidHom f (RationalMap.transformDivisor φ D) := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D D' h h' => simp only [map_add, h, h']
  | single P r =>
    have h1 : ∀ (Z : Scheme.{u}) (Q : Mori.PrimeDivisor Z),
        DivisorWithCoeffs.mapCoeffsAddMonoidHom f (Finsupp.single Q r) =
          Finsupp.single Q (f r) := fun Z Q => by
      rw [DivisorWithCoeffs.mapCoeffsAddMonoidHom_apply]
      exact Finsupp.mapRange_single
    rw [h1, RationalMap.transformDivisor_single, RationalMap.transformDivisor_single]
    rcases RationalMap.transformPrimeDivisor φ P with _ | Q
    · exact (map_zero (DivisorWithCoeffs.mapCoeffsAddMonoidHom f)).symm
    · exact (h1 Y' Q).symm

private theorem transformDivisor_toRDivisor_aux' {X' Y' : Scheme.{u}} (φ : X'.RationalMap Y')
    (D : Divisor X') :
    RationalMap.transformDivisor φ (Divisor.toRDivisor D) =
      Divisor.toRDivisor (RationalMap.transformDivisor φ D) :=
  transformDivisor_mapCoeffs_aux' _ φ D

/-- Every finite set of prime divisors of a normal variety over a field of characteristic zero
consists of components of the reduced divisor `G` of a triple. -/
private theorem exists_triple' {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : Mori.IsNormalVariety k sX) [IsLocallyNoetherian X]
    [IsNormal X] (F : Finset (Mori.PrimeDivisor X)) :
    ∃ T : BCHM.LogResolutionTriple sX, ∀ P ∈ F, T.G.coeff P ≠ 0 := by
  classical
  set G : Divisor X := ∑ E ∈ F, Finsupp.single E (1 : ℤ) with hG
  have hG01 : MMP.Intersection.IsReducedEffective G := fun P => by
    rw [hG, MMP.BCHM.coeff_sum_single]
    split_ifs <;> simp
  have hbd : IsBoundary (Divisor.toRDivisor G) := fun E => by
    have h := hG01 E
    rw [Divisor.coeff_toRDivisor]
    rcases h with h | h <;> rw [h] <;> simp
  obtain ⟨Y, f, hlr, -⟩ := exists_isLogResolution_isProjectiveMorphism sX hX
    (Divisor.toRDivisor G) hbd
  have hlr' := hlr
  obtain ⟨-, -, -, -, hf, G', -, hiff, hsnc⟩ := hlr
  refine ⟨⟨Y, f, G', G, hG01, hlr', hsnc, fun P hP => (hiff P).2 (Or.inr hP), ?_⟩, ?_⟩
  · intro hf' P hP
    refine (hiff P).2 (Or.inl ?_)
    change (RationalMap.transformDivisor _ (Divisor.toRDivisor G)).coeff P ≠ 0
    rw [transformDivisor_toRDivisor_aux', Divisor.coeff_toRDivisor]
    exact_mod_cast hP
  · intro P hP
    show G.coeff P ≠ 0
    rw [hG, MMP.BCHM.coeff_sum_single, if_pos hP]
    exact one_ne_zero

/-- **Klt pairs absorb general members of ample classes**, the proof. -/
private theorem exists_isKawamataLogTerminal_add_of_isAmple_aux
    {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}} {sW : W ⟶ Spec (.of k)}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    (hW : Mori.IsProjectiveVariety k sW) {n : ℕ} {K : Divisor W} {Δ : QDivisor W}
    (hklt : IsKawamataLogTerminal sW n K (QDivisor.toRDivisor Δ))
    {A : QDivisor W} (hA : A.IsAmple) :
    ∃ H : QDivisor W, H.IsEffective ∧ H.QLinearlyEquivalent A ∧
      IsKawamataLogTerminal sW n K (QDivisor.toRDivisor (Δ + H)) := by
  classical
  have hXv : Mori.IsVariety k sW := hW.toIsVariety
  have hXn : IsNormalVariety k sW := ⟨hXv, inferInstance⟩
  obtain ⟨c, hc, Ac, hAc, hAcC, hAcA⟩ := hA
  obtain ⟨T0, hT0⟩ := exists_triple' hXn (QDivisor.toRDivisor Δ).support
  obtain ⟨N, D, hN, rfl, hDc, Mm, s, hs⟩ := exists_free_system hAcC hAcA 2
  obtain ⟨S0, htot, hSig⟩ : ∃ S0 : Finset (Mori.PrimeDivisor T0.Y),
      T0.sigma = ∑ E ∈ S0, Finsupp.single E (1 : ℤ) ∧
        ∀ E, T0.sigma.coeff E ≠ 0 → E ∈ S0 :=
    ⟨T0.sigma.support, eq_sum_single_support T0.isSNCDivisor_sigma.1,
      fun E hE => Finsupp.mem_support_iff.2 hE⟩
  have hS : DivisorWithCoeffs.IsSNC (T0.f ≫ sW) (∑ E ∈ S0, Finsupp.single E (1 : ℤ)) := by
    have h := MMP.Flips.IsSNCDivisor.isSNC (k := k) T0.isLogResolution.2.1
      T0.isLogResolution.2.2.1 T0.isSNCDivisor_sigma
    rwa [htot] at h
  obtain ⟨σ, hσ, hmain⟩ := exists_general_member' hW (J := Unit) (fun _ => T0) hDc s hs
    (fun _ => S0) (fun _ => hS) (fun _ => hSig)
  obtain ⟨hG, hB, T', hpb, hdisj, hsnc⟩ := hmain ()
  set H₀ : Divisor W := (N • Ac).zeroDivisor σ hσ with hH₀
  have hHc : H₀.IsCartier := by
    rw [hH₀, Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hDc
  set u := (Divisor.isUnit_sectionToRationalFunctions hσ).unit with hu
  have hH : H₀ = principalDivisor u + N • Ac := Divisor.zeroDivisor_eq _ σ hσ
  haveI := hHc.isInvertibleModule_divisorialSheaf
  haveI := hDc.isInvertibleModule_divisorialSheaf
  have hDamp : Stacks.Ample.IsAmple W (N • Ac).divisorialSheaf :=
    isAmple_nsmul' hAcC hAcA N (by omega)
  have hHamp : Stacks.Ample.IsAmple W H₀.divisorialSheaf :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _
      (Divisor.divisorialSheafMulIso (D := N • Ac) (D' := H₀) u⁻¹ (fun E => by
        rw [hH, DivisorWithCoeffs.coeff_add, coeff_principalDivisor, PrimeDivisor.ord_inv]
        ring))).mp hDamp
  have hHrel : Flips.IsRelativelyAmpleCartier sW H₀ :=
    isRelativelyAmpleCartier_of_isAmple sW hHc hHamp
  have hH₀eff : H₀.IsEffective :=
    DivisorWithCoeffs.isEffective_iff_nonneg.2 (Divisor.zeroDivisor_nonneg _ σ hσ)
  have hNc : 2 ≤ N * c := by nlinarith
  have hpos : (0 : ℚ) ≤ (((N * c : ℕ) : ℚ))⁻¹ := by positivity
  refine ⟨(((N * c : ℕ) : ℚ))⁻¹ • Divisor.toQDivisor H₀, ?_, ?_, ?_⟩
  · have := DivisorWithCoeffs.isEffective_iff_nonneg.1 hH₀eff
    refine DivisorWithCoeffs.isEffective_iff_nonneg.2 fun P => ?_
    have h1 : (0 : ℤ) ≤ H₀ P := this P
    change (0 : ℚ) ≤ (((N * c : ℕ) : ℚ))⁻¹ * ((H₀ P : ℤ) : ℚ)
    have : (0 : ℚ) ≤ ((H₀ P : ℤ) : ℚ) := by exact_mod_cast h1
    positivity
  · refine ⟨N * c, by omega, u, ?_⟩
    ext P
    have hcP := congrArg (fun D : Divisor W => DivisorWithCoeffs.coeff D P) hH
    have hAcP := congrArg (fun q : QDivisor W => DivisorWithCoeffs.coeff q P) hAc
    simp only [DivisorWithCoeffs.coeff_add, DivisorWithCoeffs.coeff_smul, coeff_principalDivisor,
      smul_eq_mul, nsmul_eq_mul, Divisor.coeff_toQDivisor] at hcP hAcP
    simp only [DivisorWithCoeffs.coeff_sub, DivisorWithCoeffs.coeff_smul,
      Divisor.coeff_toQDivisor, coeff_principalDivisor, smul_eq_mul]
    have hcP' : ((H₀.coeff P : ℤ) : ℚ) = (P.ord u : ℚ) + N * (Ac.coeff P : ℚ) := by
      exact_mod_cast hcP
    have hc0 : (c : ℚ) ≠ 0 := by positivity
    have hN0 : (N : ℚ) ≠ 0 := by
      have : 0 < N := by omega
      positivity
    push_cast
    rw [hcP', hAcP]
    simp only [zsmul_eq_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp
    push_cast
    ring
  · set H : QDivisor W := (((N * c : ℕ) : ℚ))⁻¹ • Divisor.toQDivisor H₀ with hHdef
    have hfam : IsGeneralAmpleFamily sW sW (fun _ : Unit => T0) (fun _ : Unit => H) := by
      refine ⟨fun _ => N * c, fun _ => H₀, fun _ => hNc, fun _ => hH₀eff, fun _ => hHrel,
        fun _ => rfl, fun j => ⟨fun _ P hP => hG P hP, ?_⟩⟩
      refine ⟨fun _ => ∑ E ∈ T', Finsupp.single E (1 : ℤ), fun _ => ⟨hB, hpb⟩,
        fun _ P hP hex => ?_, ?_⟩
      · have hP' : (∑ E ∈ T', Finsupp.single E (1 : ℤ) : Divisor T0.Y).coeff P ≠ 0 := hP
        have hPT : P ∈ T' := by
          by_contra hn
          apply hP'
          rw [MMP.BCHM.coeff_sum_single]
          exact if_neg hn
        have h0 : T0.sigma.coeff P = 0 := by
          by_contra h1
          exact Finset.disjoint_left.1 hdisj hPT (hSig P h1)
        have h1 := T0.coeff_sigma_eq_one_of_isExceptional P hex
        rw [h0] at h1
        exact zero_ne_one h1
      · have hsum : (∑ _i : Unit, ∑ E ∈ T', Finsupp.single E (1 : ℤ)) + T0.sigma =
            ∑ E ∈ T' ∪ S0, Finsupp.single E (1 : ℤ) := by
          rw [Finset.univ_unique, Finset.sum_singleton, htot, Finset.sum_union hdisj]
        show IsSNCDivisor (T0.f ≫ sW)
          ((∑ _i : Unit, ∑ E ∈ T', Finsupp.single E (1 : ℤ)) + T0.sigma)
        rw [hsum]
        exact ⟨fun P => by rw [MMP.BCHM.coeff_sum_single]; split_ifs <;> simp, hsnc.1,
          fun p _ => hsnc.2 p⟩
    have hΘG : (QDivisor.toRDivisor Δ).support ⊆ T0.G.support := fun P hP =>
      Finsupp.mem_support_iff.2 (hT0 P hP)
    have hkl := MMP.BCHM.IsKawamataLogTerminal.add_sum_smul_of_isGeneralAmpleFamily hklt
      (π := sW) (T := fun _ : Unit => T0) () hΘG hfam (s := fun _ => (1 : ℝ))
      (fun _ => ⟨zero_le_one, le_rfl⟩)
    have heq : QDivisor.toRDivisor (Δ + H) = QDivisor.toRDivisor Δ +
        ∑ _i : Unit, (1 : ℝ) • QDivisor.toRDivisor H := by
      ext P
      simp [QDivisor.toRDivisor]
    rw [heq]
    exact hkl

end Main

end MMP.KltAmple

namespace MMP.Flips

open MMP.Mori

/-- **Klt pairs absorb general members of ample classes.** Let `W` be a normal projective
variety over a field of characteristic zero, `(W, Δ)` a klt log variety with `Δ` a `ℚ`-divisor,
computed with a canonical divisor `K` of dimension `n`, and `A` an ample `ℚ`-divisor on `W`.
Then there is an effective `ℚ`-divisor `H ∼_ℚ A` such that `(W, Δ + H)` is klt. -/
@[mmp "lem_msp_klt_ample_member"]
public theorem IsKawamataLogTerminal.exists_isKawamataLogTerminal_add_of_isAmple
    {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}} {sW : W ⟶ Spec (.of k)}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W] [CompactSpace W] [LocallyOfFiniteType sW]
    (hW : Mori.IsProjectiveVariety k sW) {n : ℕ} {K : Divisor W} {Δ : QDivisor W}
    (hklt : IsKawamataLogTerminal sW n K (QDivisor.toRDivisor Δ))
    {A : QDivisor W} (hA : A.IsAmple) :
    ∃ H : QDivisor W, H.IsEffective ∧ H.QLinearlyEquivalent A ∧
      IsKawamataLogTerminal sW n K (QDivisor.toRDivisor (Δ + H)) :=
  MMP.KltAmple.exists_isKawamataLogTerminal_add_of_isAmple_aux hW hklt hA

end MMP.Flips
