module
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.MMP.Threefold.CurveNegativity
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective

/-!
# An effective Cartier divisor dominating an `ℝ`-divisor

Let `k` be a field and `Y` a normal integral scheme, projective over `Spec k`, carrying an ample
Cartier divisor `H`. Every `ℝ`-divisor `D` on `Y` is dominated, coefficient by coefficient, by an
effective Cartier divisor `G`: `coeff_P D ≤ coeff_P G` for every prime divisor `P`.

## Main results

* `Mori.RDivisor.exists_isCartier_isEffective_coeff_le`: every `ℝ`-divisor is dominated by an
  effective Cartier divisor.

## Implementation notes

Ampleness of `H` is expressed as `Flips.IsRelativelyAmpleCartier` for the structure morphism
`Y ⟶ Spec k`. The predicate `Flips.IsRelativelyAmpleCartier` requires the instances
`IsLocallyNoetherian Y` and `CompactSpace Y`, so
`Mori.RDivisor.exists_isCartier_isEffective_coeff_le` assumes both, although each follows from
projectivity over a field. The projectivity hypothesis `IsGrothendieckProjective` is not used in
the proof: for each prime divisor `P`, the divisor of zeros (`Mori.Divisor.zeroDivisor`) of a
global section of some `𝒪_Y(nH)` vanishing along `P` is an effective Cartier divisor `G_P` with
`1 ≤ coeff_P G_P`, and the divisor `G = ∑_P ⌈coeff_P D⌉ G_P`, summed over the prime divisors in
the support of `D`, dominates `D`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM]
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.RDivisor

section Helpers

open RingedSpaceModuleAdjunction Stacks.Ample Stacks.RelativeVeryAmple

/-- A prime divisor is not the generic point of an integral scheme. -/
private theorem genericPoint_ne_genericPoint {Y : Scheme.{u}} [IsIntegral Y] (P : PrimeDivisor Y) :
    P.genericPoint ≠ genericPoint Y := by
  intro h
  have h1 : Order.coheight P.genericPoint = 1 :=
    AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
  rw [h] at h1
  have : Order.coheight (genericPoint Y) = 0 := by
    rw [Order.coheight_eq_zero]
    intro y _
    exact (genericPoint_spec Y).specializes (Set.mem_univ y)
  rw [this] at h1
  exact zero_ne_one h1

/-- A Cartier divisor which is ample over `Spec k` has an ample divisorial sheaf. -/
private theorem isAmple_divisorialSheaf_of_isRelativelyAmpleCartier {k : Type u} [Field k]
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y]
    {s : Y ⟶ Spec (.of k)} {L : Divisor Y} (h : MMP.Flips.IsRelativelyAmpleCartier s L) :
    haveI := h.1.isInvertibleModule_divisorialSheaf
    Stacks.Ample.IsAmple Y L.divisorialSheaf := by
  obtain ⟨hL, hamp⟩ := h
  haveI := hL.isInvertibleModule_divisorialSheaf
  exact Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hamp ⊤ (isAffineOpen_top _))

/-- `𝒪_Y(mA) ≅ 𝒪_Y(A)^{⊗ m}` for a Cartier divisor `A`. -/
private noncomputable def divisorialSheafNsmulIso {V : Scheme.{u}} [IsLocallyNoetherian V]
    [IsNormal V] [CompactSpace V] {A : Divisor V} (hA : A.IsCartier) (m : ℕ) :
    haveI := hA.isInvertibleModule_divisorialSheaf
    (m • A).divisorialSheaf ≅ Stacks.Ample.tensorPowModule V A.divisorialSheaf (m : ℤ) := by
  haveI := hA.isInvertibleModule_divisorialSheaf
  induction m with
  | zero =>
    exact eqToIso (by rw [zero_smul]) ≪≫ Divisor.divisorialSheafZeroIso ≪≫
      (Stacks.Ample.tensorPowModuleZeroIso V A.divisorialSheaf).symm
  | succ n ih =>
    exact eqToIso (by rw [succ_nsmul]) ≪≫
      ((hA.nsmul n).divisorialSheafTensorIso hA).symm ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).mapIso ih).app _ ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso
        (Stacks.Ample.tensorPowModuleOneIso V A.divisorialSheaf).symm ≪≫
      Stacks.Ample.tensorPowModuleAddIso V A.divisorialSheaf (n : ℤ) 1 ≪≫
      eqToIso (by push_cast; rfl)

section ZeroDivisor

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsIntegral X] [CompactSpace X]

/-- A nonzero section `σ` of `𝒪_X(M)` is the rational function `φ` with `div φ + M = (σ)₀`;
multiplication by `φ⁻¹` carries it to the section `1` of `𝒪_X((σ)₀)`. -/
private theorem divisorialSheafMulIso_app_eq_oneSection {M : Divisor X}
    (σ : M.divisorialSubmodule ⊤) (hσ : σ ≠ 0) :
    ((Divisor.divisorialSheafMulIso (D := M) (D' := M.zeroDivisor σ hσ)
        (Divisor.isUnit_sectionToRationalFunctions hσ).unit⁻¹ fun E => by
          rw [Divisor.zeroDivisor_eq, DivisorWithCoeffs.coeff_add, coeff_principalDivisor,
            PrimeDivisor.ord_inv]; ring).hom.app ⊤ σ) =
      MMP.Threefold.Mori.oneSection (M.zeroDivisor_nonneg σ hσ) := by
  refine Subtype.ext (funext fun Z => ?_)
  change ((Divisor.isUnit_sectionToRationalFunctions hσ).unit⁻¹ : (RationalFunctions X)ˣ).1 Z.1 *
      σ.1 Z = ((Divisor.structureSheafToDivisorialSheaf _).app ⊤ (1 : Γ(X, ⊤))).1 Z
  rw [Divisor.coe_structureSheafToDivisorialSheaf_app, map_one]
  have h1 : σ.1 Z = ((Divisor.isUnit_sectionToRationalFunctions hσ).unit :
      RationalFunctions X) Z.1 := rfl
  rw [h1, ← Pi.mul_apply, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rfl

/-- The nonvanishing locus of a section of `𝒪_X(M)` is the complement of its divisor of zeros, for
a Cartier divisor `M`. -/
private theorem nonvanishingLocus_eq_compl_supp_zeroDivisor {M : Divisor X} (hM : M.IsCartier)
    (σ : M.divisorialSubmodule ⊤) (hσ : σ ≠ 0) :
    haveI := hM.isInvertibleModule_divisorialSheaf
    Stacks.Ample.nonvanishingLocus M.divisorialSheaf σ = ((M.zeroDivisor σ hσ).supp : Set X)ᶜ := by
  haveI := hM.isInvertibleModule_divisorialSheaf
  have hZc : (M.zeroDivisor σ hσ).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hM
  haveI := hZc.isInvertibleModule_divisorialSheaf
  rw [← Stacks.CokernelSupport.nonvanishingLocus_iso_app (Divisor.divisorialSheafMulIso (D := M)
    (D' := M.zeroDivisor σ hσ) (Divisor.isUnit_sectionToRationalFunctions hσ).unit⁻¹ fun E => by
      rw [Divisor.zeroDivisor_eq, DivisorWithCoeffs.coeff_add, coeff_principalDivisor,
        PrimeDivisor.ord_inv]; ring) σ]
  rw [divisorialSheafMulIso_app_eq_oneSection σ hσ]
  exact MMP.Threefold.Mori.nonvanishingLocus_oneSection _ hZc

/-- On a normal integral scheme with an ample Cartier divisor `H`, every prime divisor `P` is
contained in the support of an effective Cartier divisor `G` (the zero divisor of a section of some
`𝒪_X(nH)`), and `G` has coefficient at least one along `P`. -/
private theorem exists_isCartier_nonneg_one_le_coeff {H : Divisor X} (hH : H.IsCartier)
    (hamp : haveI := hH.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X H.divisorialSheaf) (P : PrimeDivisor X) :
    ∃ G : Divisor X, G.IsCartier ∧ 0 ≤ G ∧ 1 ≤ G.coeff P := by
  haveI := hH.isInvertibleModule_divisorialSheaf
  have hη : genericPoint X ∈ (closure {P.genericPoint} : Set X)ᶜ := by
    intro h
    exact genericPoint_ne_genericPoint P
      ((specializes_iff_mem_closure.mpr h).antisymm
        ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
  obtain ⟨n, -, s, -, hηs, hsW⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite
      H.divisorialSheaf hamp (Set.finite_singleton (genericPoint X))
      ⟨(closure {P.genericPoint})ᶜ, isClosed_closure.isOpen_compl⟩
      (Set.singleton_subset_iff.2 hη)
  haveI := (hH.nsmul n).isInvertibleModule_divisorialSheaf
  let e := divisorialSheafNsmulIso hH n
  let σ : (n • H).divisorialSubmodule ⊤ := e.inv.app ⊤ s
  have hnv : Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf σ =
      Stacks.Ample.nonvanishingLocus (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ))
        s :=
    (Stacks.CokernelSupport.nonvanishingLocus_iso_app e.symm s)
  have hηnv : genericPoint X ∈ Stacks.Ample.nonvanishingLocus
      (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ)) s := by
    rw [← Stacks.AmpleTheory.coe_powNonvanishingOpen]
    exact hηs rfl
  have hσ : σ ≠ 0 := by
    intro h0
    have h1 : genericPoint X ∈ Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf σ := by
      rw [hnv]; exact hηnv
    have h4 : ∀ t : Γ((n • H).divisorialSheaf, ⊤), t = 0 →
        genericPoint X ∉ Stacks.Ample.nonvanishingLocus (n • H).divisorialSheaf t := by
      intro t ht
      rw [ht, Stacks.Ample.nonvanishingLocus_zero]
      exact id
    exact h4 σ h0 h1
  have hPnv : P.genericPoint ∉ Stacks.Ample.nonvanishingLocus
      (Stacks.Ample.tensorPowModule X H.divisorialSheaf (n : ℤ)) s := by
    intro h
    rw [← Stacks.AmpleTheory.coe_powNonvanishingOpen] at h
    exact hsW h (subset_closure rfl)
  have hPsupp : P.genericPoint ∈ (((n • H).zeroDivisor σ hσ).supp : Set X) := by
    by_contra hnot
    apply hPnv
    rw [← hnv, nonvanishingLocus_eq_compl_supp_zeroDivisor (hH.nsmul n) σ hσ]
    exact hnot
  refine ⟨(n • H).zeroDivisor σ hσ, ?_, (n • H).zeroDivisor_nonneg σ hσ, ?_⟩
  · rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add (hH.nsmul n)
  · obtain ⟨E, hE, hPE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hPsupp
    have hEP : E = P := by
      refine AlgebraicGeometry.PrimeDivisor.genericPoint_injective ?_
      by_contra hne
      have hspec : E.genericPoint ⤳ P.genericPoint := by
        rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        exact hPE
      have hlt : P.genericPoint < E.genericPoint :=
        lt_iff_le_not_ge.2 ⟨hspec, fun h => hne (hspec.antisymm h).eq⟩
      have h1 := Order.coheight_add_one_le hlt
      rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint,
        AlgebraicGeometry.PrimeDivisor.coheight_genericPoint] at h1
      exact absurd h1 (by decide)
    subst hEP
    have hnn : (0 : ℤ) ≤ ((n • H).zeroDivisor σ hσ).coeff E := (n • H).zeroDivisor_nonneg σ hσ E
    have : ((n • H).zeroDivisor σ hσ).coeff E ≠ 0 := hE
    omega

end ZeroDivisor

end Helpers

/-- **An effective Cartier divisor dominating an `ℝ`-divisor.** On a normal integral scheme `Y`
projective over a field `k` with an ample Cartier divisor `H`, every `ℝ`-divisor `D` is dominated
by an effective Cartier divisor: there is an effective Cartier divisor `G` with
`coeff_P D ≤ coeff_P G` for every prime divisor `P`. -/
@[mmp "lem_bpr_cartier_dominating_field"]
public theorem exists_isCartier_isEffective_coeff_le {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsNormal Y] [IsLocallyNoetherian Y]
    [CompactSpace Y] (hY : MMP.IsGrothendieckProjective sY) {H : Divisor Y}
    (hH : MMP.Flips.IsRelativelyAmpleCartier sY H) (D : RDivisor Y) :
    ∃ G : Divisor Y, G.IsCartier ∧ G.IsEffective ∧
      ∀ P : PrimeDivisor Y, D.coeff P ≤ (G.coeff P : ℝ) := by
  classical
  have hHc : H.IsCartier := hH.1
  have hamp := isAmple_divisorialSheaf_of_isRelativelyAmpleCartier hH
  choose G hGc hG0 hG1 using fun P : PrimeDivisor Y =>
    exists_isCartier_nonneg_one_le_coeff hHc hamp P
  let m : PrimeDivisor Y → ℕ := fun P => ⌈D P⌉₊
  have hcoeff : ∀ Q : PrimeDivisor Y,
      (∑ P ∈ D.support, m P • G P).coeff Q = ∑ P ∈ D.support, (m P : ℤ) * (G P).coeff Q := by
    intro Q
    simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hcart : (∑ P ∈ D.support, m P • G P).IsCartier :=
    Finset.sum_induction _ Divisor.IsCartier (fun _ _ ha hb => ha.add hb)
      Divisor.isCartier_zero fun P _ => (hGc P).nsmul _
  refine ⟨∑ P ∈ D.support, m P • G P, hcart, fun Q => ?_, fun Q => ?_⟩
  · rw [hcoeff]
    exact Finset.sum_nonneg fun P _ => mul_nonneg (by positivity) (hG0 P Q)
  · rw [hcoeff]
    push_cast
    by_cases hQ : Q ∈ D.support
    · have hle : (m Q : ℤ) ≤ ∑ P ∈ D.support, (m P : ℤ) * (G P).coeff Q := by
        calc (m Q : ℤ) ≤ (m Q : ℤ) * (G Q).coeff Q := by
              have := hG1 Q
              nlinarith [(Nat.cast_nonneg (m Q) : (0 : ℤ) ≤ m Q)]
          _ ≤ ∑ P ∈ D.support, (m P : ℤ) * (G P).coeff Q :=
              Finset.single_le_sum (f := fun P => (m P : ℤ) * (G P).coeff Q)
                (fun P _ => mul_nonneg (by positivity) (hG0 P Q)) hQ
      have h2 : (m Q : ℝ) ≤ ((∑ P ∈ D.support, (m P : ℤ) * (G P).coeff Q : ℤ) : ℝ) := by
        exact_mod_cast hle
      calc D.coeff Q = D Q := rfl
        _ ≤ (m Q : ℝ) := Nat.le_ceil _
        _ ≤ _ := by push_cast at h2; exact h2
    · have hD0 : D Q = 0 := Finsupp.notMem_support_iff.mp hQ
      have : (0 : ℤ) ≤ ∑ P ∈ D.support, (m P : ℤ) * (G P).coeff Q :=
        Finset.sum_nonneg fun P _ => mul_nonneg (by positivity) (hG0 P Q)
      calc D.coeff Q = D Q := rfl
        _ = 0 := hD0
        _ ≤ _ := by exact_mod_cast this

end MMP.Mori.RDivisor

end
