module
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.HorizontalPrimeDivisor
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.Arithmetic
public import MMP.AlgebraicGeometry.Positivity.Ample.AffineNonvanishingFinitePoints
public import MMP.AlgebraicGeometry.Divisor.LinearSystem
public import MMP.AlgebraicGeometry.MMP.Abundance.NumericalDimensionOnePencil
public import MMP.AlgebraicGeometry.Divisor.LocalSectionDivisor
public import MMP.AlgebraicGeometry.ChowForm.FibreSheafPieces

/-!
# Vertical negative parts are absorbed by pull-backs from the base

Let `π : X ⟶ U` be a dominant morphism from a normal integral scheme `X` to a quasi-projective
variety `U`, and let `G` be an `ℝ`-divisor on `X` all of whose prime divisors with negative
coefficient are vertical over `U`. Then there are an effective Cartier divisor `L` on `X` with
`𝒪_X(L) ≅ π^* 𝒩` for an invertible `𝒪_U`-module `𝒩`, and a real number `c ≥ 0`, such that
`G + c L ≥ 0`. One may take `𝒩` to be a power of an ample invertible sheaf on `U`, and `L` to be
the divisor of zeros of `π^* s₀` for a global section `s₀` of `𝒩` that does not vanish at the
generic point of `U` and vanishes on `closure (π(P))` for every prime divisor `P` of `X` with
`G.coeff P < 0`.

## Main results

* `Mori.RDivisor.exists_isCartier_pullback_nonneg_add_smul`: if `π : X ⟶ U` is dominant and the
  negative part of an `ℝ`-divisor `G` on `X` is vertical over `U`, then `G + c L ≥ 0` for some
  `c ≥ 0` and some effective Cartier divisor `L` with `𝒪_X(L) ≅ π^* 𝒩` for an invertible
  `𝒪_U`-module `𝒩`.

## Implementation notes

In [BCHM], `π` is a dominant projective morphism from a normal complex variety to a
quasi-projective complex variety. In `Mori.RDivisor.exists_isCartier_pullback_nonneg_add_smul`, `U`
is a quasi-projective variety over an arbitrary field `k`, and `X` is a quasi-compact locally
Noetherian normal integral scheme. Quasi-compactness of `X` cannot be dropped. Let `X` be `𝔸¹`
with infinitely many origins, mapped onto `𝔸¹`, and let `G = -P` for one origin `P`. Every
invertible sheaf on `𝔸¹` is trivial and every global function on `X` is pulled back from `𝔸¹`, so
an effective Cartier divisor `L` on `X` with `𝒪_X(L) ≅ π^* 𝒩` and `P ≤ L` is the divisor of zeros
of a polynomial vanishing at `0`, and contains every origin of `X`; but a Weil divisor has finitely
many components.

Projectivity of `π` is not assumed: a prime divisor `D` of `X` is vertical over `U` when `π(D)` is
not dense in `U`; since `U` is irreducible, the closure of `π(D)` is a proper closed subset of `U`
and does not contain the generic point of `U`, whether or not `π` is closed.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], proof of Lemma 3.2.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.RDivisor

/-- A prime divisor whose generic point lies on a prime divisor `P` is `P`: both generic points
have coheight one, so neither is a proper generization of the other. -/
private theorem eq_of_genericPoint_mem_support' {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {E P : PrimeDivisor Y} (hE : E.genericPoint ∈ P.support) : E = P := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have hle : E.genericPoint ≤ P.genericPoint := specializes_iff_mem_closure.mpr hE
  by_contra hne
  have hlt : E.genericPoint < P.genericPoint := lt_of_le_not_ge hle fun h =>
    hne (AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      (Specializes.antisymm (show E.genericPoint ⤳ P.genericPoint from h)
        (show P.genericPoint ⤳ E.genericPoint from hle)).eq)
  have h2 := Order.coheight_add_one_le hlt
  rw [Mori.PrimeDivisor.coheight_genericPoint, Mori.PrimeDivisor.coheight_genericPoint] at h2
  exact absurd h2 (by decide)

/-- A nonzero section `σ` of an invertible module `F` on a quasi-compact normal integral scheme,
nonvanishing at some point, is cut out by an effective Cartier divisor `L` with
`𝒪_X(L) ≅ F` and `X ∖ Supp L` the nonvanishing locus of `σ`. -/
private theorem exists_isCartier_isEffective_iso_of_mem_nonvanishingLocus
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    (F : X.Modules) [Stacks.Ample.IsInvertibleModule X F] (σ : Γ(F, ⊤)) {x₀ : X}
    (hx₀ : x₀ ∈ Stacks.Ample.nonvanishingLocus F σ) :
    ∃ L : Divisor X, L.IsCartier ∧ L.IsEffective ∧ Nonempty (L.divisorialSheaf ≅ F) ∧
      ((L.supp : Set X)ᶜ = Stacks.Ample.nonvanishingLocus F σ) := by
  have : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property F :=
    InvertibleSheafGeneral.isInvertible_of_isInvertibleModule _
  have hne0 : σ ≠ 0 := by
    intro h
    rw [h, Stacks.Ample.mem_nonvanishingLocus_iff] at hx₀
    exact hx₀ (by simp)
  have hevaltop : (Stacks.SheafOfModules.sectionsOfTop F σ).eval (Opposite.op ⊤) = σ :=
    Stacks.SheafOfModules.sectionsOfTop_eval_top _ σ
  have hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property
      (Stacks.SheafOfModules.sectionsOfTop F σ) :=
    isRegularSection_of_eval_top_ne_zero _ _ (by rwa [hevaltop])
  have hZc := (isEffectiveCartierDivisor_zeroScheme_iff_isRegularSection X _ _).2 hreg
  obtain ⟨M, -, hMc, ⟨eM⟩, -⟩ :=
    MMP.Threefold.Resolution.exists_divisor_of_isEffectiveCartierDivisor _ hZc
  let e : F ≅ M.divisorialSheaf :=
    invertibleSheafIsoZeroSchemeOfIsRegularSection _ _ hreg ≪≫ eM.symm
  let t' : Γ(M.divisorialSheaf, ⊤) := (e.hom.app ⊤).hom σ
  have hnv : Stacks.Ample.nonvanishingLocus M.divisorialSheaf t' =
      Stacks.Ample.nonvanishingLocus F σ :=
    Stacks.CokernelSupport.nonvanishingLocus_iso_app e σ
  let t : M.divisorialSubmodule ⊤ := t'
  have ht : t ≠ 0 := by
    intro h0
    have h0' : t' = 0 := h0
    have hx' := hx₀
    rw [← hnv, h0', Stacks.Ample.nonvanishingLocus_zero] at hx'
    exact hx'
  have hsupp : Stacks.Ample.nonvanishingLocus F σ = ((M.zeroDivisor t ht).supp : Set X)ᶜ :=
    hnv.symm.trans (Divisor.nonvanishingLocus_eq_compl_supp_zeroDivisor hMc t ht)
  refine ⟨M.zeroDivisor t ht, ?_, DivisorWithCoeffs.isEffective_iff_nonneg.2
    (M.zeroDivisor_nonneg t ht), ⟨?_⟩, ?_⟩
  · rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hMc
  · exact Divisor.divisorialSheafMulIso (Divisor.isUnit_sectionToRationalFunctions ht).unit
      (D := M.zeroDivisor t ht) (D' := M) (fun E => by
        rw [Divisor.zeroDivisor_eq, DivisorWithCoeffs.coeff_add, coeff_principalDivisor]
        ring) ≪≫ e.symm
  · exact hsupp.symm

/-- **Vertical negative parts are absorbed by pull-backs from the base.** Let `π : X ⟶ U` be a
dominant morphism from a quasi-compact normal integral scheme `X` to a quasi-projective variety
`U` over `k`, and `G` an `ℝ`-divisor on `X` whose prime divisors with negative coefficient are
all vertical over `U`. Then there are an effective Cartier divisor `L` on `X` with
`𝒪_X(L) ≅ π^* 𝒩` for an invertible `𝒪_U`-module `𝒩`, and `c ≥ 0`, with `G + c L ≥ 0`. -/
@[mmp "lem_bpr_vertical_absorption"]
public theorem exists_isCartier_pullback_nonneg_add_smul {k : Type u} [Field k]
    {X U : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    {sU : U ⟶ Spec (.of k)} (hU : IsQuasiProjectiveVariety k sU)
    (π : X ⟶ U) [IsDominant π] (G : RDivisor X)
    (hG : ∀ P : PrimeDivisor X, G.coeff P < 0 → ¬ P.IsHorizontal π) :
    ∃ L : Divisor X, L.IsCartier ∧ L.IsEffective ∧
      (∃ 𝒩 : U.Modules, Stacks.Ample.IsInvertibleModule U 𝒩 ∧
        Nonempty (L.divisorialSheaf ≅ (Scheme.Modules.pullback π).obj 𝒩)) ∧
      ∃ c : ℝ, 0 ≤ c ∧ 0 ≤ G + c • Divisor.toRDivisor L := by
  classical
  obtain ⟨hvar, hqp⟩ := (isQuasiProjectiveVariety_iff k sU).1 hU
  haveI : AlgebraicGeometry.IsIntegral U := hvar.toIsIntegral
  haveI : QuasiCompact sU := hvar.toQuasiCompact
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace sU
  haveI := Stacks.Ample.isInvertibleModule_unit (Spec (.of k))
  obtain ⟨A, hAinv, hA⟩ := exists_isAmple_of_isQuasiProjective sU (Stacks.Ample.unitModule _)
    (Stacks.Ample.isAmple_unitModule_of_isAffine _) hqp
  set S : Finset (PrimeDivisor X) := G.support.filter fun P => G.coeff P < 0
  let T : Set U := ⋃ P ∈ S, closure (π '' (P.support : Set X))
  have hTc : IsClosed T := S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
  have hηT : genericPoint U ∉ T := by
    intro h
    obtain ⟨P, hP, hmem⟩ := Set.mem_iUnion₂.1 h
    have hPneg : G.coeff P < 0 := (Finset.mem_filter.1 hP).2
    refine hG P hPneg ?_
    have hcl : closure (π '' (P.support : Set X)) = Set.univ := by
      refine Set.eq_univ_of_univ_subset ?_
      rw [← (genericPoint_spec U).def]
      exact closure_minimal (Set.singleton_subset_iff.2 hmem) isClosed_closure
    intro x
    rw [hcl]
    exact Set.mem_univ x
  obtain ⟨𝒩, h𝒩, s, hηs, hsT⟩ : ∃ (𝒩 : U.Modules) (_ : Stacks.Ample.IsInvertibleModule U 𝒩)
      (s : Γ(𝒩, ⊤)), genericPoint U ∈ Stacks.Ample.nonvanishingLocus 𝒩 s ∧
        Stacks.Ample.nonvanishingLocus 𝒩 s ⊆ Tᶜ := by
    obtain ⟨n, -, s, -, hηs, hsT⟩ := MMP.exists_isAffineOpen_powNonvanishingOpen_of_isAmple A hA
      (Set.finite_singleton (genericPoint U)) ⟨Tᶜ, hTc.isOpen_compl⟩
      (Set.singleton_subset_iff.2 hηT)
    rw [Stacks.AmpleTheory.coe_powNonvanishingOpen] at hηs hsT
    exact ⟨_, inferInstance, s, hηs rfl, hsT⟩
  haveI : Stacks.Ample.IsInvertibleModule X ((Scheme.Modules.pullback π).obj 𝒩) := inferInstance
  have hpre := Stacks.NonvanishingPullback.preimage_nonvanishingLocus_pullbackGlobalSections π 𝒩 s
  have hη : π (genericPoint X) = genericPoint U := map_genericPoint_of_isDominant π
  have hx₀ : genericPoint X ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback π).obj 𝒩)
      ((pullbackGlobalSections π 𝒩).hom s) := by
    rw [← hpre, Set.mem_preimage, hη]
    exact hηs
  obtain ⟨L, hLc, hLe, hLiso, hLsupp⟩ :=
    exists_isCartier_isEffective_iso_of_mem_nonvanishingLocus _ _ hx₀
  have hpos : ∀ P ∈ S, 1 ≤ L.coeff P := by
    intro P hP
    have hξ : P.genericPoint ∈ (L.supp : Set X) := by
      by_contra hnot
      have h1 : P.genericPoint ∈ (L.supp : Set X)ᶜ := hnot
      rw [hLsupp, ← hpre, Set.mem_preimage] at h1
      have h2 : π P.genericPoint ∈ T := by
        refine Set.mem_iUnion₂.2 ⟨P, hP, subset_closure ⟨P.genericPoint, ?_, rfl⟩⟩
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact subset_closure rfl
      exact hsT h1 h2
    obtain ⟨E, hE, hEP⟩ := DivisorWithCoeffs.mem_supp_iff.1 hξ
    have hEP' : P.genericPoint ∈ E.support := hEP
    obtain rfl := eq_of_genericPoint_mem_support' hEP'
    have h0 : 0 ≤ L.coeff P := hLe P
    omega
  have hc : 0 ≤ ∑ P ∈ S, -G.coeff P :=
    Finset.sum_nonneg fun P hP => neg_nonneg.2 (Finset.mem_filter.1 hP).2.le
  refine ⟨L, hLc, hLe, ⟨𝒩, h𝒩, hLiso⟩, ∑ P ∈ S, -G.coeff P, hc, ?_⟩
  intro P
  have hL : (Divisor.toRDivisor L) P = ((L.coeff P : ℤ) : ℝ) := by
    first | rfl | simp
  rw [Finsupp.add_apply, Finsupp.smul_apply, hL, smul_eq_mul]
  have hL0 : (0 : ℝ) ≤ ((L.coeff P : ℤ) : ℝ) := by exact_mod_cast hLe P
  by_cases hP : P ∈ S
  · have h1 : (1 : ℝ) ≤ ((L.coeff P : ℤ) : ℝ) := by exact_mod_cast hpos P hP
    have h2 : -G.coeff P ≤ ∑ P ∈ S, -G.coeff P :=
      Finset.single_le_sum (f := fun P => -G.coeff P)
        (fun P hP => neg_nonneg.2 (Finset.mem_filter.1 hP).2.le) hP
    have h3 : G P = G.coeff P := rfl
    calc (0 : RDivisor X) P = 0 := rfl
      _ ≤ G P + (∑ P ∈ S, -G.coeff P) * ((L.coeff P : ℤ) : ℝ) := by nlinarith
  · have hG0 : 0 ≤ G.coeff P := by
      by_contra hneg
      push Not at hneg
      exact hP (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hneg.ne, hneg⟩)
    have h3 : G P = G.coeff P := rfl
    calc (0 : RDivisor X) P = 0 := rfl
      _ ≤ G P + (∑ P ∈ S, -G.coeff P) * ((L.coeff P : ℤ) : ℝ) := by
        rw [h3]; nlinarith [mul_nonneg hc hL0]

end MMP.Mori.RDivisor
