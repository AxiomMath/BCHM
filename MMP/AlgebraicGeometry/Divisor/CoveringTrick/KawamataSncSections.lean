module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPair
public import MMP.AlgebraicGeometry.Modules.SerreGeneration
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.Singularities.Bertini.GeneralMemberSNC
public import MMP.AlgebraicGeometry.Resolution.MaximalOrderAttained
public import MMP.AlgebraicGeometry.Singularities.LogCanonicalOneResolution
public import MMP.AlgebraicGeometry.Positivity.AmpleCartierMultiples
public import MMP.AlgebraicGeometry.Singularities.Snc.SncPairProdAux
public import MMP.AlgebraicGeometry.Divisor.AmpleSectionDivisor
public import MMP.AlgebraicGeometry.Divisor.LocalSectionDivisor
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.Resolution.BlowupSequence
public import MMP.AlgebraicGeometry.Resolution.OrderReduction.RegularStalkComponents

/-!
# The data of a Kawamata covering

Let `B` be a smooth projective variety of dimension `n` over an algebraically closed field of
characteristic zero, `D_B = ∑_{i ∈ I} D_i` a reduced simple normal crossing divisor and `m_i ≥ 1`
integers. Then there are an ample Cartier divisor `M` and, for `i ∈ I` and `1 ≤ j ≤ n`, nonzero
sections `s_{ij} ∈ H⁰(B, 𝒪_B(m_i M))` with divisor of zeros `(s_{ij})₀ = D_i + H_{ij}`, where
the `H_{ij}` are smooth effective reduced divisors, `D_B + ∑_{i,j} H_{ij}` is a reduced snc
divisor (so no two of the `D_i`, `H_{ij}` share a component), and
`D_i ∩ H_{i1} ∩ ⋯ ∩ H_{in} = ∅` for every `i`.

## Main results

* `IsSNCPair.exists_isAmple_zeroDivisor_eq_add_isSNCDivisor`: the existence of `M`, the
  `s_{ij}` and the `H_{ij}`.

## Implementation notes

* Divisors are Weil divisors; on the smooth variety `B` they are Cartier. The ample Cartier
  divisor `M` is a divisor with `Mori.Divisor.IsCartier` and `Mori.Divisor.IsAmple`, the space
  `H⁰(B, 𝒪_B(m_i M))` is `(m_i • M).divisorialSubmodule ⊤`, and `div(s_{ij})` is the divisor of
  zeros `Mori.Divisor.zeroDivisor`.
* The components `D_i` are the prime divisors in `D_B.support`, each regarded as the divisor
  `Finsupp.single D_i 1`; the integers `m_i` are indexed by them.
* Smoothness of `H_{ij}` is smoothness over `k` of its support with the reduced structure. Since
  the coefficients of the snc divisor `D_B + ∑ H_{ij}` are `0` or `1` and every `H_{ij}` is
  effective, the `H_{ij}` are reduced and no two of the `D_i`, `H_{ij}` share a component.
* The dimension of `B` is its topological Krull dimension.
* Abramovich and Karu work over `ℂ`; the statement here is made over any algebraically closed
  field of characteristic zero, which is what Bertini's theorem needs.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*], §5
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.IsSNCPair

open MMP.Mori

open Stacks.AlgebraicGeometry.ProjectiveSpaceGeneratingSections (globalSectionsModule)
open Stacks.NonvanishingOpen (nonvanishingOpen)

attribute [local instance] globalSectionsModule

/-- The invertibility of `L` in the spelling the zero scheme takes. -/
local instance isInvertible_of_isInvertibleModule' {Y : Scheme.{u}} (L : Y.Modules)
    [h : Stacks.Ample.IsInvertibleModule Y L] :
    SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := h

private theorem support_sum_single' {Y : Scheme.{u}} (S : Finset (Mori.PrimeDivisor Y)) :
    (∑ F ∈ S, Finsupp.single F (1 : ℤ)).support = S := by
  classical
  ext F; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

open Classical in
private theorem coeff_sum_single' {Y : Scheme.{u}} (S : Finset (Mori.PrimeDivisor Y))
    (F : Mori.PrimeDivisor Y) :
    DivisorWithCoeffs.coeff (∑ E ∈ S, Finsupp.single E (1 : ℤ) : Divisor Y) F =
      if F ∈ S then 1 else 0 := by
  change (∑ E ∈ S, Finsupp.single E (1 : ℤ)) F = _
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- A divisor all of whose coefficients are `0` or `1` is the sum of its prime divisors. -/
private theorem eq_sum_single_support_of_coeff {Y : Scheme.{u}} (D : Divisor Y)
    (h : ∀ E : Mori.PrimeDivisor Y, D.coeff E = 0 ∨ D.coeff E = 1) :
    D = ∑ E ∈ D.support, Finsupp.single E (1 : ℤ) := by
  classical
  refine DivisorWithCoeffs.ext' fun E => ?_
  rw [coeff_sum_single']
  rcases h E with h0 | h1
  · rw [if_neg]
    · exact h0
    · intro hE
      exact (Finsupp.mem_support_iff.mp hE) h0
  · rw [if_pos]
    · exact h1
    · rw [Finsupp.mem_support_iff]
      change D.coeff E ≠ 0
      rw [h1]
      exact one_ne_zero

/-- The components of an snc divisor form an snc family. -/
private theorem isSNCFamily_idealSheaf_of_isSNC' {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} {R : Type*} [Zero R] {D : MMP.Mori.DivisorWithCoeffs R X}
    (hD : D.IsSNC f) :
    MMP.Resolution.IsSNCFamily f (fun E : D.support => E.1.idealSheaf) := by
  refine ⟨fun E => ⟨?_, MMP.Resolution.isPureCodimOne_support_primeDivisor E.1, hD.1 E.1 E.2⟩,
    fun x => ?_⟩
  · haveI := E.1.integral
    infer_instance
  · obtain ⟨n, z, j, hz, hj, hI⟩ := hD.2 x
    refine ⟨n, z, fun E => j ⟨E.1.1, E.1.2, E.2⟩, hz, fun E => hI ⟨E.1.1, E.1.2, E.2⟩,
      fun E E' h => ?_⟩
    exact Subtype.ext (Subtype.ext (Subtype.mk.inj (hj h)))

/-- A general linear combination of finitely many sections, one of them nonzero, is nonzero. -/
private theorem exists_polynomial_sum_smul_ne_zero' {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsLocallyNoetherian X] [IsNormal X]
    {H : Divisor X} {ι : Type*} [Fintype ι] (s : ι → H.divisorialSubmodule ⊤) (j : ι)
    (hj : s j ≠ 0) :
    ∃ Q : MvPolynomial ι k, Q ≠ 0 ∧ ∀ c : ι → k, MvPolynomial.eval c Q ≠ 0 →
      (∑ i, scalarsToGlobalSections k sX (c i) • s i) ≠ 0 := by
  classical
  let p : Submodule k (ι → k) :=
    { carrier := {c | ∑ i, scalarsToGlobalSections k sX (c i) • s i = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_ofPred_eq, Pi.add_apply, map_add, add_smul,
          Finset.sum_add_distrib] at *
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro a c hc
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul] at *
        rw [← Finset.smul_sum, hc, smul_zero] }
  have hjp : (Pi.single j 1 : ι → k) ∉ p := by
    intro h
    apply hj
    have : ∑ i, scalarsToGlobalSections k sX ((Pi.single j 1 : ι → k) i) • s i = 0 := h
    rwa [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp),
      Pi.single_eq_same, map_one, one_smul] at this
  obtain ⟨ℓ, hℓ, hp⟩ := Submodule.exists_le_ker_of_notMem hjp
  let Q : MvPolynomial ι k :=
    ∑ i, MvPolynomial.C (ℓ (fun j => if i = j then 1 else 0)) * MvPolynomial.X i
  have heval : ∀ c, MvPolynomial.eval c Q = ℓ c := by
    intro c
    rw [LinearMap.pi_apply_eq_sum_univ ℓ c]
    simp [Q, mul_comm]
  exact ⟨Q, fun h => hℓ (by rw [← heval, h, map_zero]),
    fun c hc h0 => hc ((heval c).trans (LinearMap.mem_ker.mp (hp h0)))⟩

open Classical in
/-- **Bertini's theorem for snc divisors, in Weil-divisor form, with strata.** On a smooth
variety over an algebraically closed field of characteristic zero, let `D` be a Cartier divisor,
`t` finitely many sections of `𝒪_Y(D)` without common zero, and `∑_{E ∈ S} E` snc. Then some
member `σ` of the system has divisor of zeros a reduced divisor `∑_{E ∈ T} E` on a set `T` of
prime divisors disjoint from `S`, with `∑_{E ∈ T ∪ S} E` snc, whose support is smooth, and which
contains no component of any intersection of members of `S`. -/
private theorem exists_zeroDivisor_eq_sum_isSNC_strata {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsSmoothVariety k (Y ↘ Spec (.of k))] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    (D : Divisor Y) (hD : D.IsCartier) {N : ℕ}
    (t : Fin (N + 1) → D.divisorialSubmodule ⊤)
    (ht : ∀ y : Y, ∃ (i : Fin (N + 1)) (hi : t i ≠ 0), y ∉ (D.zeroDivisor (t i) hi).supp)
    (S : Finset (Mori.PrimeDivisor Y))
    (hS : DivisorWithCoeffs.IsSNC (Y ↘ Spec (.of k)) (∑ E ∈ S, Finsupp.single E (1 : ℤ))) :
    ∃ (σ : D.divisorialSubmodule ⊤) (hσ : σ ≠ 0) (T : Finset (Mori.PrimeDivisor Y)),
      D.zeroDivisor σ hσ = ∑ E ∈ T, Finsupp.single E (1 : ℤ) ∧ Disjoint T S ∧
      DivisorWithCoeffs.IsSNC (Y ↘ Spec (.of k)) (∑ E ∈ T ∪ S, Finsupp.single E (1 : ℤ)) ∧
      IsSmoothScheme ((D.zeroDivisor σ hσ).suppIdeal.subschemeι ≫ Y ↘ Spec (.of k)) ∧
      ∀ J : Set (Mori.PrimeDivisor Y), J ⊆ (S : Set (Mori.PrimeDivisor Y)) →
        ∀ W ∈ MMP.Resolution.componentsOf (⋂ E ∈ J, (E.support : Set Y)),
          ¬ W ⊆ ⋃ E ∈ T, (E.support : Set Y) := by
  have hL := hD.isInvertibleModule_divisorialSheaf
  have : TopologicalSpace.NoetherianSpace Y :=
    MMP.Resolution.Aux.noetherianSpace_of_finiteType (Y ↘ Spec (.of k))
  let s : Fin (N + 1) → Γ(D.divisorialSheaf, ⊤) := t
  have hs : ⨆ c : Fin (N + 1) → k, nonvanishingOpen Y D.divisorialSheaf
      (MMP.Threefold.Bridges.systemSection s c) = ⊤ := by
    refine eq_top_iff.mpr fun y _ => ?_
    obtain ⟨i, hi, hy⟩ := ht y
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨Pi.single i 1, ?_⟩
    have h1 : MMP.Threefold.Bridges.systemSection (k := k) s (Pi.single i 1) = t i := by
      rw [MMP.Threefold.Bridges.systemSection_apply,
        Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp only [Pi.single_eq_same]
      exact one_smul k _
    rw [h1]
    exact mem_nonvanishingOpen_of_notMem_supp D hD (t i) hi y hy
  have hG : MMP.Resolution.IsSNCFamily (𝟙 Y ≫ Y ↘ Spec (.of k))
      (fun E : (∑ E ∈ S, Finsupp.single E (1 : ℤ) : Divisor Y).support => E.1.idealSheaf) := by
    rw [Category.id_comp]
    exact isSNCFamily_idealSheaf_of_isSNC' hS
  have : Smooth (𝟙 Y ≫ Y ↘ Spec (.of k)) := by
    rw [Category.id_comp]
    infer_instance
  obtain ⟨-, U, hU, hUc⟩ :=
    MMP.Threefold.Bridges.exists_dense_open_isSNCFamily_zeroScheme s hs (𝟙 Y) _ hG
  obtain ⟨Q₁, hQ₁0, hQ₁⟩ := exists_polynomial_dualPoint_mem U hU
  obtain ⟨y₀⟩ : Nonempty Y := inferInstance
  obtain ⟨j, hj, -⟩ := ht y₀
  obtain ⟨Q₂, hQ₂0, hQ₂⟩ := exists_polynomial_sum_smul_ne_zero' (Y ↘ Spec (.of k)) t j hj
  obtain ⟨c, hc⟩ : ∃ c : Fin (N + 1) → k, MvPolynomial.eval c (Q₁ * Q₂) ≠ 0 := by
    by_contra h
    push Not at h
    exact mul_ne_zero hQ₁0 hQ₂0 (MvPolynomial.funext fun c => by simp [h c])
  rw [map_mul] at hc
  have hc₁ := left_ne_zero_of_mul hc
  have hc₂ := right_ne_zero_of_mul hc
  have hτ := hQ₂ c hc₂
  have hsys : MMP.Threefold.Bridges.systemSection (k := k) s c =
      ∑ i, scalarsToGlobalSections k (Y ↘ Spec (.of k)) (c i) • t i := by
    rw [MMP.Threefold.Bridges.systemSection_apply]
    rfl
  have hc0 : c ≠ 0 := by
    intro h0
    apply hτ
    rw [← hsys, h0, map_zero]
    rfl
  obtain ⟨hsm, havoid, hsnc⟩ := hUc c hc0 (hQ₁ c hc0 hc₁)
  simp only [Scheme.IdealSheafData.comap_id, Category.id_comp] at havoid hsnc
  have hσ : (MMP.Threefold.Bridges.systemSection (k := k) s c : D.divisorialSubmodule ⊤) ≠ 0 := by
    rw [hsys]; exact hτ
  obtain ⟨T, hTcomp, hTsnc⟩ :=
    MMP.Threefold.Bridges.exists_finset_isSNC_union_of_isSNCFamily (f := Y ↘ Spec (.of k))
      (zeroScheme Y D.divisorialSheaf (MMP.Threefold.Bridges.systemSection s c)) S hsnc
  have hred : IsReduced
      (zeroScheme Y D.divisorialSheaf (MMP.Threefold.Bridges.systemSection s c)).subscheme :=
    (hsnc.1 none).1
  have hZsupp : ((zeroScheme Y D.divisorialSheaf
      (MMP.Threefold.Bridges.systemSection s c)).support : Set Y) =
        ⋃ E ∈ T, (E.support : Set Y) := by
    refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun E hE =>
      ((hTcomp E.support).mpr ⟨E, hE, rfl⟩).1.2)
    obtain ⟨-, hcov⟩ := MMP.Resolution.Aux.finite_and_cover_componentsOf
      (zeroScheme Y D.divisorialSheaf (MMP.Threefold.Bridges.systemSection s c)).support.isClosed
    obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (hcov hx)
    obtain ⟨E, hET, hEW⟩ := (hTcomp W).mp hW
    exact Set.mem_iUnion₂.mpr ⟨E, hET, hEW ▸ hxW⟩
  have hzd : D.zeroDivisor _ hσ = ∑ E ∈ T, Finsupp.single E (1 : ℤ) := by
    ext E
    change (D.zeroDivisor _ hσ).coeff E =
      DivisorWithCoeffs.coeff (∑ E ∈ T, Finsupp.single E (1 : ℤ) : Divisor Y) E
    rw [coeff_sum_single']
    split_ifs with hET
    · exact coeff_zeroDivisor_eq_one_of_isReduced D hD _ hσ E
        (((hTcomp E.support).mpr ⟨E, hET, rfl⟩).1.2
          (MMP.Flips.primeDivisor_genericPoint_mem_support E))
    · by_cases hEZ : E.genericPoint ∈
          (zeroScheme Y D.divisorialSheaf (MMP.Threefold.Bridges.systemSection s c)).supportSet
      · exfalso
        obtain ⟨-, hcov⟩ := MMP.Resolution.Aux.finite_and_cover_componentsOf
          (zeroScheme Y D.divisorialSheaf
            (MMP.Threefold.Bridges.systemSection s c)).support.isClosed
        obtain ⟨W, hW, hEW⟩ := Set.mem_sUnion.mp (hcov hEZ)
        obtain ⟨E', hE'T, hE'W⟩ := (hTcomp W).mp hW
        exact hET (by
          rwa [(MMP.Threefold.Mori.primeDivisor_eq_of_genericPoint_mem_support E' E
            (hE'W ▸ hEW)).symm])
      · exact coeff_zeroDivisor_eq_zero_of_notMem D hD _ hσ E hEZ
  refine ⟨MMP.Threefold.Bridges.systemSection s c, hσ, T, hzd, ?_, hTsnc, ?_, ?_⟩
  · refine Finset.disjoint_left.2 fun E hET hES => ?_
    have hES' : E ∈ (∑ E ∈ S, Finsupp.single E (1 : ℤ) : Divisor Y).support := by
      rw [support_sum_single']; exact hES
    refine havoid {⟨E, hES'⟩} E.support ?_ ((hTcomp E.support).mpr ⟨E, hET, rfl⟩).1.2
    simp only [Set.mem_singleton_iff, Set.iInter_iInter_eq_left]
    have hirr : IsIrreducible E.support := by
      rw [PrimeDivisor.support_eq_closure]
      exact isIrreducible_singleton.closure
    exact ⟨⟨hirr, le_rfl⟩, fun W hW _ => hW.2⟩
  · have hsm' := (hsnc.1 none).2.2
    have hsupp : (zeroScheme Y D.divisorialSheaf
        (MMP.Threefold.Bridges.systemSection s c)).support = (D.zeroDivisor _ hσ).supp := by
      refine TopologicalSpace.Closeds.ext ?_
      rw [hzd, DivisorWithCoeffs.coe_supp, support_sum_single']
      exact hZsupp
    have hZeq := Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme
      (zeroScheme Y D.divisorialSheaf (MMP.Threefold.Bridges.systemSection s c)) _ hsupp
    change IsSmoothScheme
      ((Scheme.IdealSheafData.vanishingIdeal (D.zeroDivisor _ hσ).supp).subschemeι ≫ _)
    rw [← hZeq]
    exact hsm'
  · intro J hJ W hW hWsub
    refine havoid {e | e.1 ∈ J} W ?_ (hWsub.trans hZsupp.ge)
    convert hW using 2
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Subtype.forall]
    refine ⟨fun h E hE => h E (by rw [support_sum_single']; exact hJ hE) hE, fun h E _ hE => h E hE⟩

/-! ### The dimension count -/

section Dimension

open TopologicalSpace MMP.Resolution

private def Zseq {X : Type*} (A : Set X) (Hs : ℕ → Set X) : ℕ → Set X
  | 0 => A
  | j + 1 => Zseq A Hs j ∩ Hs j

private theorem isClosed_Zseq {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClosed A)
    {Hs : ℕ → Set X} (hH : ∀ j, IsClosed (Hs j)) (j : ℕ) : IsClosed (Zseq A Hs j) := by
  induction j with
  | zero => exact hA
  | succ j ih => exact ih.inter (hH j)

private theorem isClosed_of_mem_componentsOf {X : Type*} [TopologicalSpace X] {D W : Set X}
    (hD : IsClosed D) (hW : W ∈ componentsOf D) : IsClosed W := by
  have h1 : IsIrreducible (closure W) := hW.1.1.closure
  have h2 : closure W ⊆ D := closure_minimal hW.1.2 hD
  exact closure_subset_iff_isClosed.mp (hW.2 ⟨h1, h2⟩ subset_closure)

private theorem exists_mem_componentsOf_superset {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {D W : Set X} (hD : IsClosed D) (hW : IsIrreducible W) (hWD : W ⊆ D) :
    ∃ W₀ ∈ componentsOf D, W ⊆ W₀ := by
  obtain ⟨hfin, hcov⟩ := Aux.finite_and_cover_componentsOf hD
  obtain ⟨z, hz, hWz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hW) hfin.toFinset
    (fun z hz => isClosed_of_mem_componentsOf hD (hfin.mem_toFinset.mp hz))
    (by simpa using hWD.trans hcov)
  exact ⟨z, hfin.mem_toFinset.mp hz, hWz⟩

private theorem exists_subset_biInter {X : Type*} [TopologicalSpace X] {P : Type*}
    (supp : P → Set X) (hcl : ∀ e, IsClosed (supp e)) (A : P) (T : ℕ → Finset P) :
    ∀ (j : ℕ) (W : Set X), IsIrreducible W →
      W ⊆ Zseq (supp A) (fun j => ⋃ e ∈ T j, supp e) j →
      ∃ J : Set P, J ⊆ {A} ∪ ⋃ j' < j, ((T j' : Finset P) : Set P) ∧
        W ⊆ (⋂ e ∈ J, supp e) ∧
        (⋂ e ∈ J, supp e) ⊆ Zseq (supp A) (fun j => ⋃ e ∈ T j, supp e) j := by
  intro j
  induction j with
  | zero =>
    intro W hW hWZ
    refine ⟨{A}, by simp, ?_, ?_⟩
    · simpa [Zseq] using hWZ
    · simp [Zseq]
  | succ j ih =>
    intro W hW hWZ
    have hWZ' : W ⊆ Zseq (supp A) (fun j => ⋃ e ∈ T j, supp e) j :=
      hWZ.trans Set.inter_subset_left
    have hWH : W ⊆ ⋃ e ∈ T j, supp e := hWZ.trans Set.inter_subset_right
    obtain ⟨J, hJ, hWJ, hJZ⟩ := ih W hW hWZ'
    obtain ⟨z, hz, hWz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hW) ((T j).image supp)
      (by
        intro z hz
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hz
        exact hcl e)
      (by simpa using hWH)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨insert e J, ?_, ?_, ?_⟩
    · intro a ha
      rcases ha with rfl | ha
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, Nat.lt_succ_self j, he⟩)
      · rcases hJ ha with h | h
        · exact Or.inl h
        · obtain ⟨j', hj', hmem⟩ := Set.mem_iUnion₂.mp h
          exact Or.inr (Set.mem_iUnion₂.mpr ⟨j', hj'.trans (Nat.lt_succ_self j), hmem⟩)
    · intro x hx
      simp only [Set.mem_iInter, Set.mem_insert_iff, forall_eq_or_imp]
      exact ⟨hWz hx, fun e' he' => (Set.mem_iInter₂.mp (hWJ hx)) e' he'⟩
    · intro x hx
      simp only [Set.mem_iInter, Set.mem_insert_iff, forall_eq_or_imp] at hx
      refine ⟨hJZ (Set.mem_iInter₂.mpr hx.2), ?_⟩
      exact Set.mem_iUnion₂.mpr ⟨e, he, hx.1⟩

/-- **The dimension count.** If the hypersurfaces `Hs j = ⋃_{e ∈ T j} supp e` contain no component
of any stratum `⋂_{e ∈ J} supp e`, `J ⊆ S j`, where `S j` contains `A` and the earlier `T j'`,
then the intersection `A ∩ Hs 0 ∩ ⋯ ∩ Hs (n - 1)` is empty on an irreducible noetherian space of
dimension at most `n`, `A` being a proper irreducible closed subset. -/
private theorem zseq_eq_empty_of_strata {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [IrreducibleSpace X] {n : ℕ} (hn : topologicalKrullDim X ≤ n)
    {P : Type*} (supp : P → Set X) (hcl : ∀ e, IsClosed (supp e)) (A : P)
    (hA : IsIrreducible (supp A)) (hAne : supp A ≠ Set.univ)
    (T : ℕ → Finset P) (S : ℕ → Set P)
    (hS : ∀ j < n, {A} ∪ ⋃ j' < j, ((T j' : Finset P) : Set P) ⊆ S j)
    (hstr : ∀ j < n, ∀ J ⊆ S j, ∀ W ∈ componentsOf (⋂ e ∈ J, supp e),
      ¬ W ⊆ ⋃ e ∈ T j, supp e) :
    Zseq (supp A) (fun j => ⋃ e ∈ T j, supp e) n = ∅ := by
  set Hs : ℕ → Set X := fun j => ⋃ e ∈ T j, supp e with hHs
  have hHcl : ∀ j, IsClosed (Hs j) := fun j =>
    (T j).finite_toSet.isClosed_biUnion fun e _ => hcl e
  have hfin : ∀ a : IrreducibleCloseds X, Order.height a ≤ n := by
    intro a
    have := (Order.height_le_krullDim a).trans hn
    exact_mod_cast this
  have hstar : ∀ j < n, ∀ W ∈ componentsOf (Zseq (supp A) Hs j), ¬ W ⊆ Hs j := by
    intro j hj W hW hWH
    obtain ⟨J, hJ, hWJ, hJZ⟩ := exists_subset_biInter supp hcl A T j W hW.1.1 hW.1.2
    refine hstr j hj J (hJ.trans (hS j hj)) W ⟨⟨hW.1.1, hWJ⟩, fun W' hW' hle => ?_⟩ hWH
    exact hW.2 ⟨hW'.1, hW'.2.trans hJZ⟩ hle
  let top' : IrreducibleCloseds X := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X,
    isClosed_univ⟩
  have key : ∀ j ≤ n, ∀ a : IrreducibleCloseds X,
      (a : Set X) ∈ componentsOf (Zseq (supp A) Hs j) →
        Order.height a + ((j + 1 : ℕ) : ℕ∞) ≤ n := by
    intro j
    induction j with
    | zero =>
      intro hj a ha
      have haA : (a : Set X) = supp A := by
        refine Set.Subset.antisymm ha.1.2 ?_
        exact ha.2 ⟨hA, le_rfl⟩ ha.1.2 |> fun h => by simpa using h
      have hlt : a < top' := by
        refine lt_of_le_of_ne (fun x _ => Set.mem_univ x) fun h => hAne ?_
        rw [← haA, h]
        rfl
      have h1 := Order.height_strictMono hlt (lt_of_le_of_lt (hfin a) (by simp))
      have h2 : Order.height a + 1 ≤ Order.height top' := Order.add_one_le_of_lt h1
      simpa using h2.trans (hfin top')
    | succ j ih =>
      intro hj a ha
      have hjn : j < n := hj
      have hZ : Zseq (supp A) Hs (j + 1) = Zseq (supp A) Hs j ∩ Hs j := rfl
      obtain ⟨W₀, hW₀, haW₀⟩ := exists_mem_componentsOf_superset (isClosed_Zseq (hcl A) hHcl j)
        a.isIrreducible (by
          have := ha.1.2
          rw [hZ] at this
          exact this.trans Set.inter_subset_left)
      let b : IrreducibleCloseds X :=
        ⟨W₀, hW₀.1.1, isClosed_of_mem_componentsOf (isClosed_Zseq (hcl A) hHcl j) hW₀⟩
      have hb := ih hjn.le b hW₀
      have hlt : a < b := by
        refine lt_of_le_of_ne haW₀ fun h => ?_
        refine hstar j hjn W₀ hW₀ ?_
        have h' : (b : Set X) = (a : Set X) := by rw [h]
        change W₀ = (a : Set X) at h'
        rw [h']
        have := ha.1.2
        rw [hZ] at this
        exact this.trans Set.inter_subset_right
      have h1 := Order.height_strictMono hlt (lt_of_le_of_lt (hfin a) (by simp))
      have h2 : Order.height a + 1 ≤ Order.height b := Order.add_one_le_of_lt h1
      calc Order.height a + ((j + 1 + 1 : ℕ) : ℕ∞)
          = (Order.height a + 1) + ((j + 1 : ℕ) : ℕ∞) := by push_cast; ring
        _ ≤ Order.height b + ((j + 1 : ℕ) : ℕ∞) := by gcongr
        _ ≤ n := hb
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨-, hcov⟩ := Aux.finite_and_cover_componentsOf (isClosed_Zseq (hcl A) hHcl n)
  obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp (hcov hx)
  let a : IrreducibleCloseds X :=
    ⟨W, hW.1.1, isClosed_of_mem_componentsOf (isClosed_Zseq (hcl A) hHcl n) hW⟩
  have h := key n le_rfl a hW
  have h' : ((n + 1 : ℕ) : ℕ∞) ≤ n := le_trans le_add_self h
  exact absurd (by exact_mod_cast h') (by omega)

end Dimension

/-! ### Choosing the divisors one after the other -/

section Sequence

open scoped Classical

noncomputable section

open MMP.Resolution

/-- The set of prime divisors available after the first `m` steps. -/
private def Sst {Y : Scheme.{u}} {P : Type*} [Fintype P] {r : ℕ} (e : P ≃ Fin r)
    (S₀ : Finset (Mori.PrimeDivisor Y)) (T : P → Finset (Mori.PrimeDivisor Y)) (m : ℕ) :
    Finset (Mori.PrimeDivisor Y) :=
  S₀ ∪ (Finset.univ.filter fun p' => (e p' : ℕ) < m).biUnion T

/-- The properties of one Bertini step. -/
private def SncStep {k : Type u} [Field k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k))
    (S T : Finset (Mori.PrimeDivisor Y)) : Prop :=
  Disjoint T S ∧
    DivisorWithCoeffs.IsSNC sY (∑ E ∈ T ∪ S, Finsupp.single E (1 : ℤ)) ∧
    IsSmoothScheme ((∑ E ∈ T, Finsupp.single E (1 : ℤ) : Divisor Y).suppIdeal.subschemeι ≫ sY) ∧
    ∀ J : Set (Mori.PrimeDivisor Y), J ⊆ (S : Set (Mori.PrimeDivisor Y)) →
      ∀ W ∈ componentsOf (⋂ E ∈ J, (E.support : Set Y)), ¬ W ⊆ ⋃ E ∈ T, (E.support : Set Y)

private def SeqFacts {k : Type u} [Field k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k))
    {P : Type*} [Fintype P] {r : ℕ} (e : P ≃ Fin r)
    (Q : P → Finset (Mori.PrimeDivisor Y) → Prop) (S₀ : Finset (Mori.PrimeDivisor Y))
    (T : P → Finset (Mori.PrimeDivisor Y)) (p : P) : Prop :=
  Q p (T p) ∧ SncStep sY (Sst e S₀ T (e p)) (T p)

private theorem Sst_congr {Y : Scheme.{u}} {P : Type*} [Fintype P] {r : ℕ} (e : P ≃ Fin r)
    (S₀ : Finset (Mori.PrimeDivisor Y)) {T T' : P → Finset (Mori.PrimeDivisor Y)} {m : ℕ}
    (h : ∀ p', (e p' : ℕ) < m → T' p' = T p') : Sst e S₀ T' m = Sst e S₀ T m := by
  unfold Sst
  congr 1
  refine Finset.biUnion_congr rfl fun p' hp' => h p' ?_
  simpa using hp'

private theorem seqFacts_congr {k : Type u} [Field k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k))
    {P : Type*} [Fintype P] {r : ℕ} (e : P ≃ Fin r)
    (Q : P → Finset (Mori.PrimeDivisor Y) → Prop) (S₀ : Finset (Mori.PrimeDivisor Y))
    {T T' : P → Finset (Mori.PrimeDivisor Y)} {p : P}
    (h : ∀ p', (e p' : ℕ) ≤ e p → T' p' = T p') :
    SeqFacts sY e Q S₀ T' p ↔ SeqFacts sY e Q S₀ T p := by
  unfold SeqFacts
  rw [Sst_congr e S₀ (fun p' hp' => h p' hp'.le), h p le_rfl]

private theorem exists_sequence {k : Type u} [Field k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k))
    {P : Type*} [Fintype P] {r : ℕ} (e : P ≃ Fin r)
    (Q : P → Finset (Mori.PrimeDivisor Y) → Prop) (S₀ : Finset (Mori.PrimeDivisor Y))
    (h₀ : DivisorWithCoeffs.IsSNC sY (∑ E ∈ S₀, Finsupp.single E (1 : ℤ)))
    (step : ∀ (p : P) (S : Finset (Mori.PrimeDivisor Y)),
      DivisorWithCoeffs.IsSNC sY (∑ E ∈ S, Finsupp.single E (1 : ℤ)) →
        ∃ T, Q p T ∧ SncStep sY S T) :
    ∃ T : P → Finset (Mori.PrimeDivisor Y),
      DivisorWithCoeffs.IsSNC sY (∑ E ∈ Sst e S₀ T r, Finsupp.single E (1 : ℤ)) ∧
        ∀ p, SeqFacts sY e Q S₀ T p := by
  have main : ∀ m : ℕ, m ≤ r → ∃ T : P → Finset (Mori.PrimeDivisor Y),
      DivisorWithCoeffs.IsSNC sY (∑ E ∈ Sst e S₀ T m, Finsupp.single E (1 : ℤ)) ∧
        ∀ p, (e p : ℕ) < m → SeqFacts sY e Q S₀ T p := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ => ∅, ?_, fun p hp => absurd hp (Nat.not_lt_zero _)⟩
      have : Sst e S₀ (fun _ => ∅) 0 = S₀ := by
        simp [Sst]
      rw [this]
      exact h₀
    | succ m ih =>
      intro hm
      obtain ⟨T, hsnc, hfacts⟩ := ih (Nat.le_of_lt hm)
      set q : P := e.symm ⟨m, hm⟩ with hq
      have heq : (e q : ℕ) = m := by simp [hq]
      obtain ⟨Tn, hQ, hstep⟩ := step q (Sst e S₀ T m) hsnc
      refine ⟨Function.update T q Tn, ?_, ?_⟩
      · have hS : Sst e S₀ (Function.update T q Tn) (m + 1) = Tn ∪ Sst e S₀ T m := by
          ext x
          simp only [Sst, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (h | ⟨p', hp', hx⟩)
            · exact Or.inr (Or.inl h)
            · by_cases hpq : p' = q
              · subst hpq
                simp at hx
                exact Or.inl hx
              · rw [Function.update_of_ne hpq] at hx
                have : (e p' : ℕ) < m := by
                  have : (e p' : ℕ) ≠ m := fun h => hpq (e.injective (Fin.ext (h.trans heq.symm)))
                  omega
                exact Or.inr (Or.inr ⟨p', this, hx⟩)
          · rintro (h | h | ⟨p', hp', hx⟩)
            · exact Or.inr ⟨q, by omega, by simpa using h⟩
            · exact Or.inl h
            · have hpq : p' ≠ q := fun h => by subst h; omega
              exact Or.inr ⟨p', by omega, by rwa [Function.update_of_ne hpq]⟩
        rw [hS]
        have := hstep.2.1
        convert this using 2
      · intro p hp
        by_cases hpq : p = q
        · rw [hpq]
          unfold SeqFacts
          have hS : Sst e S₀ (Function.update T q Tn) (e q) = Sst e S₀ T m := by
            rw [heq]
            refine Sst_congr e S₀ fun p' hp' => ?_
            have hp'q : p' ≠ q := fun h => by subst h; omega
            exact Function.update_of_ne hp'q _ _
          rw [hS, Function.update_self]
          exact ⟨hQ, hstep⟩
        · have hlt : (e p : ℕ) < m := by
            have : (e p : ℕ) ≠ m := fun h => hpq (e.injective (Fin.ext (h.trans heq.symm)))
            omega
          rw [seqFacts_congr sY e Q S₀ (T := T) (p := p) (fun p' hp' => ?_)]
          · exact hfacts p hlt
          · have hp'q : p' ≠ q := fun h => by subst h; omega
            exact Function.update_of_ne hp'q _ _
  obtain ⟨T, hsnc, hfacts⟩ := main r le_rfl
  exact ⟨T, hsnc, fun p => hfacts p (e p).isLt⟩

end

end Sequence

/-- A quasi-projective integral normal scheme over a field carries an ample Cartier divisor. -/
private theorem exists_isCartier_isAmple {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (hqp : IsQuasiProjective sX) :
    ∃ H : Divisor X, ∃ hH : H.IsCartier, H.IsAmple hH := by
  obtain ⟨-, M, hMinv, hMamp⟩ :=
    (isQuasiProjective_iff_hProjectiveIsQuasiProjective sX).mp hqp
  have hM : Stacks.Ample.IsAmple X M :=
    Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine sX M hMamp
  obtain ⟨IX, hIX, -, -, n, hn, ⟨eX⟩⟩ :=
    MMP.Threefold.Resolution.exists_isEffectiveCartierDivisor_of_isAmple M hM isClosed_empty
      (Set.notMem_empty (genericPoint X))
  obtain ⟨H, -, hHc, ⟨eH⟩, -⟩ :=
    MMP.Threefold.Resolution.exists_divisor_of_isEffectiveCartierDivisor IX hIX
  haveI := hHc.isInvertibleModule_divisorialSheaf
  exact ⟨H, hHc, (Stacks.RelativeVeryAmple.isAmple_congr _ _ (eX ≪≫ eH.symm)).mp
    (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple M n hn hM)⟩

/-- On the nonvanishing open of a nonzero section `t` of `𝒪_Y(D)`, `D` Cartier, the divisor of
zeros `(t)₀` vanishes. -/
private theorem notMem_supp_of_mem_nonvanishingOpen' {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] (D : Divisor Y) (hD : D.IsCartier)
    [Stacks.Ample.IsInvertibleModule Y D.divisorialSheaf]
    (t : D.divisorialSubmodule ⊤) (ht : t ≠ 0) (y : Y)
    (hy : y ∈ nonvanishingOpen Y D.divisorialSheaf t) :
    y ∉ (D.zeroDivisor t ht).supp := by
  have hyZ := notMem_supportSet_zeroScheme_of_mem_nonvanishingOpen D.divisorialSheaf t hy
  intro hmem
  obtain ⟨E, hE, hyE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  have hEZ : E.genericPoint ∉ (zeroScheme Y D.divisorialSheaf t).supportSet := by
    intro hη
    apply hyZ
    have hcl : IsClosed (zeroScheme Y D.divisorialSheaf t).supportSet :=
      (zeroScheme Y D.divisorialSheaf t).support.isClosed
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hyE
    exact hcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη) hyE
  exact hE (coeff_zeroDivisor_eq_zero_of_notMem D hD t ht E hEZ)

/-- The divisor of zeros of a section, read in a larger divisor. -/
private theorem zeroDivisor_inclusion {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] [CompactSpace X] {D D' : Divisor X} (h : D ≤ D')
    (σ : D.divisorialSubmodule ⊤) (hσ : σ ≠ 0)
    (hσ' : Submodule.inclusion (Divisor.divisorialSubmodule_mono h ⊤) σ ≠ 0) :
    D'.zeroDivisor (Submodule.inclusion (Divisor.divisorialSubmodule_mono h ⊤) σ) hσ' =
      D.zeroDivisor σ hσ + (D' - D) := by
  rw [Divisor.zeroDivisor_eq, Divisor.zeroDivisor_eq]
  have : (Divisor.isUnit_sectionToRationalFunctions hσ').unit =
      (Divisor.isUnit_sectionToRationalFunctions hσ).unit := Units.ext rfl
  rw [this]
  abel

/-- **The Kawamata covering data.** Let `B` be a smooth projective variety of dimension `n` over an
algebraically closed field of characteristic zero, `D_B = ∑_{i} D_i` a reduced snc divisor and
`m_i ≥ 1` integers. Then there are an ample Cartier divisor `M`, and for every component `D_i`
and `j < n` a nonzero section `s_{ij}` of `𝒪_B(m_i M)` and a smooth effective divisor `H_{ij}`
with `(s_{ij})₀ = D_i + H_{ij}`, such that `D_B + ∑_{i,j} H_{ij}` is a reduced snc divisor and
`D_i ∩ H_{i1} ∩ ⋯ ∩ H_{in} = ∅` for every `i`. -/
@[mmp "lem_tsr_ak_kawamata_package"]
public theorem exists_isAmple_zeroDivisor_eq_add_isSNCDivisor
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} [IsLocallyNoetherian B] [IsNormal B] [CompactSpace B]
    [IsIntegral B] {DB : Divisor B} (hB : IsSNCPair sB DB)
    (hproj : Mori.IsProjectiveVariety k sB) {n : ℕ} (hn : topologicalKrullDim B = n)
    (m : DB.support → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ (M : Divisor B) (hM : M.IsCartier), M.IsAmple hM ∧
      ∃ (H : DB.support → Fin n → Divisor B)
        (s : (i : DB.support) → Fin n → (m i • M).divisorialSubmodule ⊤)
        (hs : ∀ i j, s i j ≠ 0),
        (∀ i j, (m i • M).zeroDivisor (s i j) (hs i j) = Finsupp.single i.1 1 + H i j) ∧
        (∀ i j, 0 ≤ H i j ∧ IsSmoothScheme ((H i j).suppIdeal.subschemeι ≫ sB)) ∧
        Flips.IsSNCDivisor sB (DB + ∑ i, ∑ j, H i j) ∧
        ∀ i, (i.1.support : Set B) ∩ ⋂ j, ((H i j).supp : Set B) = ∅ := by
  classical
  letI : B.Over (Spec (.of k)) := ⟨sB⟩
  have hvar : AlgebraicGeometry.IsVariety k sB := hB.isVariety
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : LocallyOfFiniteType sB := hvar.toLocallyOfFiniteType
  haveI : QuasiCompact sB := hvar.toQuasiCompact
  haveI : TopologicalSpace.NoetherianSpace B :=
    MMP.Resolution.Aux.noetherianSpace_of_finiteType sB
  haveI hsmv : IsSmoothVariety k (B ↘ Spec (.of k)) :=
    { toIsVariety := hvar
      toSmooth := (isSmoothScheme_iff sB).mp hB.isSmoothScheme }
  obtain ⟨M₀, hM₀c, hM₀a⟩ := exists_isCartier_isAmple (sX := sB)
    ((isQuasiProjectiveVariety_iff_isQuasiProjective k sB).mp
      (AlgebraicGeometry.IsProjectiveVariety.isQuasiProjectiveVariety k sB))
  have hDc : ∀ i : DB.support, Divisor.IsCartier (Finsupp.single i.1 (1 : ℤ) : Divisor B) :=
    fun i =>
    MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hB.isSmoothScheme i.1
  have hserre := fun i : DB.support =>
    hM₀a.exists_forall_ge_forall_mem_nonvanishingOpen (hDc i).neg
  choose n₀ hn₀ using hserre
  set ν : ℕ := Finset.univ.sup n₀ + 1 with hν
  have hνn : ∀ i, n₀ i ≤ m i * ν := fun i => by
    have h1 : n₀ i ≤ Finset.univ.sup n₀ := Finset.le_sup (Finset.mem_univ i)
    have h2 : ν ≤ m i * ν := Nat.le_mul_of_pos_left ν (hm i)
    omega
  choose N s hs using fun i => hn₀ i (m i * ν) (hνn i)
  let L : DB.support → Divisor B := fun i =>
    (m i * ν) • M₀ + -(Finsupp.single i.1 (1 : ℤ))
  have hLc : ∀ i, (L i).IsCartier := fun i => (hM₀c.nsmul _).add (hDc i).neg
  let t : (i : DB.support) → Fin (N i + 1) → (L i).divisorialSubmodule ⊤ := fun i l => s i l
  have ht : ∀ (i : DB.support) (y : B), ∃ (l : Fin (N i + 1)) (hl : t i l ≠ 0),
      y ∉ ((L i).zeroDivisor (t i l) hl).supp := by
    intro i y
    haveI := (hLc i).isInvertibleModule_divisorialSheaf
    obtain ⟨l, hl⟩ := hs i y
    have hne : t i l ≠ 0 := by
      intro h0
      have h0' : s i l = 0 := h0
      rw [h0'] at hl
      change y ∈ Stacks.Ample.nonvanishingLocus (L i).divisorialSheaf 0 at hl
      rw [Stacks.Ample.nonvanishingLocus_zero] at hl
      exact hl
    exact ⟨l, hne, notMem_supp_of_mem_nonvanishingOpen' (L i) (hLc i) (t i l) hne y hl⟩
  have step : ∀ (p : DB.support × Fin n) (S : Finset (Mori.PrimeDivisor B)),
      DivisorWithCoeffs.IsSNC sB (∑ E ∈ S, Finsupp.single E (1 : ℤ)) →
        ∃ T : Finset (Mori.PrimeDivisor B),
          (∃ (σ : (L p.1).divisorialSubmodule ⊤) (hσ : σ ≠ 0),
            (L p.1).zeroDivisor σ hσ = ∑ E ∈ T, Finsupp.single E (1 : ℤ)) ∧ SncStep sB S T := by
    intro p S hS
    have hS' : DivisorWithCoeffs.IsSNC (B ↘ Spec (.of k))
        (∑ E ∈ S, Finsupp.single E (1 : ℤ)) := hS
    have ht' := ht p.1
    obtain ⟨σ, hσ, T, hzd, hdisj, hsnc, hsm, hstr⟩ :=
      exists_zeroDivisor_eq_sum_isSNC_strata (Y := B) (L p.1) (hLc p.1) (t p.1) ht' S hS'
    refine ⟨T, ⟨σ, hσ, hzd⟩, hdisj, hsnc, ?_, hstr⟩
    rw [hzd] at hsm
    exact hsm
  have h₀ : DivisorWithCoeffs.IsSNC sB (∑ E ∈ DB.support, Finsupp.single E (1 : ℤ)) :=
    (DivisorWithCoeffs.isSNC_iff_of_support_eq (support_sum_single' DB.support).symm).mp
      (Flips.IsSNCDivisor.isSNC hvar hB.isSmoothScheme hB.isSNCDivisor)
  let eι := Fintype.equivFin DB.support
  let e : DB.support × Fin n ≃ Fin (n * Fintype.card DB.support) :=
    (Equiv.prodComm _ _).trans ((Equiv.prodCongr (Equiv.refl _) eι).trans finProdFinEquiv)
  have he : ∀ (i : DB.support) (j j' : Fin n), j' < j → (e (i, j') : ℕ) < e (i, j) := by
    intro i j j' h
    have hp : 0 < Fintype.card DB.support := Fintype.card_pos_iff.mpr ⟨i⟩
    simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, finProdFinEquiv_apply_val]
    have : (j' : ℕ) < j := h
    nlinarith
  obtain ⟨T, hsnc, hfacts⟩ := exists_sequence sB e
    (fun p T => ∃ (σ : (L p.1).divisorialSubmodule ⊤) (hσ : σ ≠ 0),
      (L p.1).zeroDivisor σ hσ = ∑ E ∈ T, Finsupp.single E (1 : ℤ)) DB.support h₀ step
  choose σ hσ hzd using fun p => (hfacts p).1
  let H : DB.support → Fin n → Divisor B := fun i j =>
    ∑ E ∈ T (i, j), Finsupp.single E (1 : ℤ)
  have hMc : (ν • M₀).IsCartier := hM₀c.nsmul ν
  have hMa : (ν • M₀).IsAmple hMc := hM₀a.nsmul ν (by omega)
  have hmM : ∀ i, m i • (ν • M₀) = L i + Finsupp.single i.1 (1 : ℤ) := by
    intro i
    simp only [L, smul_smul]
    abel
  have hle : ∀ i, L i ≤ m i • (ν • M₀) := by
    intro i
    rw [hmM i]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.mpr zero_le_one)
  let s' : (i : DB.support) → Fin n → (m i • (ν • M₀)).divisorialSubmodule ⊤ := fun i j =>
    Submodule.inclusion (Divisor.divisorialSubmodule_mono (hle i) ⊤) (σ (i, j))
  have hs' : ∀ i j, s' i j ≠ 0 := fun i j h0 =>
    hσ (i, j) (Submodule.inclusion_injective _ (h0.trans (map_zero _).symm))
  refine ⟨ν • M₀, hMc, hMa, H, s', hs', ?_, ?_, ?_, ?_⟩
  · intro i j
    show (m i • (ν • M₀)).zeroDivisor
      (Submodule.inclusion (Divisor.divisorialSubmodule_mono (hle i) ⊤) (σ (i, j))) (hs' i j) = _
    rw [zeroDivisor_inclusion (hle i) (σ (i, j)) (hσ (i, j)) (hs' i j), hzd (i, j)]
    have : m i • (ν • M₀) - L i = Finsupp.single i.1 1 := by
      rw [hmM i]
      abel
    rw [this]
    exact add_comm _ _
  · intro i j
    exact ⟨Finset.sum_nonneg fun E _ => Finsupp.single_nonneg.mpr zero_le_one,
      (hfacts (i, j)).2.2.2.1⟩
  · have hdisjS : ∀ p, Disjoint (T p) DB.support := fun p =>
      (hfacts p).2.1.mono_right Finset.subset_union_left
    have hdisjT : ∀ p p', p ≠ p' → Disjoint (T p) (T p') := by
      intro p p' hpp
      have hne : (e p : ℕ) ≠ e p' := fun h => hpp (e.injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine Disjoint.symm (((hfacts p').2.1).mono_right ?_)
        intro x hx
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, by simpa using hlt, hx⟩)
      · refine ((hfacts p).2.1).mono_right ?_
        intro x hx
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p', by simpa using hlt, hx⟩)
    have hSst : Sst e DB.support T (n * Fintype.card DB.support) =
        DB.support ∪ Finset.univ.biUnion T := by
      unfold Sst
      congr 1
      rw [Finset.filter_true_of_mem]
      intro p _
      exact (e p).isLt
    have hsum : ∑ E ∈ Sst e DB.support T (n * Fintype.card DB.support),
        Finsupp.single E (1 : ℤ) = DB + ∑ i, ∑ j, H i j := by
      have hdj : Disjoint DB.support (Finset.univ.biUnion T) := by
        refine Finset.disjoint_left.mpr fun x hx hx' => ?_
        obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx'
        exact Finset.disjoint_left.mp (hdisjS p) hp hx
      rw [hSst, Finset.sum_union hdj,
        Finset.sum_biUnion (fun p _ p' _ hpp => hdisjT p p' hpp),
        ← eq_sum_single_support_of_coeff DB hB.isSNCDivisor.1, Fintype.sum_prod_type]
    have hF : Flips.IsSNCDivisor sB
        (∑ E ∈ Sst e DB.support T (n * Fintype.card DB.support), Finsupp.single E (1 : ℤ)) := by
      refine ⟨fun E => ?_, hsnc.1, fun p _ => hsnc.2 p⟩
      rw [coeff_sum_single']
      split_ifs <;> simp
    rw [← hsum]
    exact hF
  · intro i
    have hirr : IsIrreducible (i.1.support : Set B) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact isIrreducible_singleton.closure
    let T' : ℕ → Finset (Mori.PrimeDivisor B) := fun j =>
      if h : j < n then T (i, ⟨j, h⟩) else ∅
    let S' : ℕ → Set (Mori.PrimeDivisor B) := fun j =>
      if h : j < n then ((Sst e DB.support T (e (i, ⟨j, h⟩)) : Finset _) : Set _) else ∅
    have key := zseq_eq_empty_of_strata (X := B) hn.le
      (fun E : Mori.PrimeDivisor B => (E.support : Set B))
      (fun E => E.idealSheaf.support.isClosed) i.1 hirr
      (Helpers_lem_tsr_tor_snc_product.support_ne_univ i.1) T' S' ?_ ?_
    · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      have hmem : ∀ m' ≤ n, x ∈ Zseq (i.1.support : Set B)
          (fun j => ⋃ E ∈ T' j, (E.support : Set B)) m' := by
        intro m'
        induction m' with
        | zero => intro _; exact hx.1
        | succ m' ih =>
          intro hm'
          refine ⟨ih (by omega), ?_⟩
          have hm'n : m' < n := hm'
          have h1 := Set.mem_iInter.mp hx.2 ⟨m', hm'n⟩
          change x ∈ ((∑ E ∈ T (i, ⟨m', hm'n⟩), Finsupp.single E (1 : ℤ) : Divisor B).supp :
            Set B) at h1
          rw [DivisorWithCoeffs.coe_supp, support_sum_single'] at h1
          simpa [T', dif_pos hm'n] using h1
      have := hmem n le_rfl
      rw [key] at this
      exact this
    · intro j hj a ha
      simp only [S', dif_pos hj, Finset.mem_coe]
      rcases ha with ha | ha
      · rw [Set.mem_singleton_iff] at ha
        subst ha
        exact Finset.mem_union_left _ i.2
      · obtain ⟨j', hj', hmem⟩ := Set.mem_iUnion₂.mp ha
        have hj'n : j' < n := hj'.trans hj
        simp only [T', dif_pos hj'n, Finset.mem_coe] at hmem
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(i, ⟨j', hj'n⟩), ?_, hmem⟩)
        simpa using he i ⟨j, hj⟩ ⟨j', hj'n⟩ hj'
    · intro j hj J hJ W hW
      have := (hfacts (i, ⟨j, hj⟩)).2.2.2.2 J (by simpa [S', dif_pos hj] using hJ) W hW
      simpa [T', dif_pos hj] using this

end MMP.IsSNCPair
