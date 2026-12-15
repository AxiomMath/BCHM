module
public import MMP.AlgebraicGeometry.MMP.Abundance.NumericalDimensionOnePencil

/-!
# Effective ample divisors avoiding finitely many points

Let `X` be a normal integral Noetherian scheme over an affine scheme `S` and `A` an ample Cartier
divisor on `X`. For every finite set `T` of points of `X` there are an integer `m ≥ 1` and an
effective ample Cartier divisor `M` on `X` with `M ∼ m A` and `T ∩ Supp M = ∅`.

Some section `s` of `𝒪_X(m A)` does not vanish at any point of `T`. Its divisor of zeros
`M = div(s) + m A` is effective and linearly equivalent to `m A`, its support is the vanishing
locus of `s`, and `𝒪_X(M) ≅ 𝒪_X(m A)` is ample.

## Main results

* `IsRelativelyAmpleCartier.exists_isEffective_linearlyEquivalent_nsmul_disjoint_supp`:
  for an `f`-ample Cartier divisor `A` and a finite set `T` of points there are `m ≥ 1` and an
  effective `f`-ample Cartier divisor `M ∼ m A` whose support is disjoint from `T`.

## Implementation notes

[BCHM] states the lemma for a smooth projective variety over `ℂ`. The argument only uses that `X`
is a normal integral Noetherian scheme carrying the ample sheaf `𝒪_X(A)`, so the statement is made
in that generality. Ampleness is `IsRelativelyAmpleCartier` along a morphism `f : X ⟶ S` to an
affine scheme; for `S = Spec ℂ` this is ampleness over `ℂ`. The base must be affine: for `f` the
identity of `ℙ¹`, every Cartier divisor is `f`-ample, while no effective divisor is linearly
equivalent to a negative multiple of a point.

The finite set of points is a finite set `T : Set X`, and `x ∉ Supp M` for all `x ∈ T` is
`Disjoint T (Supp M)`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips

open MMP.Mori

/-- `𝒪_X(mA) ≅ 𝒪_X(A)^{⊗ m}` for a Cartier divisor `A`. -/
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

/-- A Cartier divisor with ample divisorial sheaf on a compact scheme over an affine base is
relatively ample. -/
public theorem isRelativelyAmpleCartier_of_isAmple {X S : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [IsAffine S] (f : X ⟶ S)
    {H : Divisor X} (hH : H.IsCartier)
    (hL : haveI := hH.isInvertibleModule_divisorialSheaf
      Stacks.Ample.IsAmple X H.divisorialSheaf) :
    IsRelativelyAmpleCartier f H := by
  haveI := hH.isInvertibleModule_divisorialSheaf
  refine ⟨hH, fun U hU => ?_⟩
  haveI : QuasiCompact f := quasiCompact_of_compactSpace f
  have hc : IsCompact (f ⁻¹' (U : Set S)) :=
    QuasiCompact.isCompact_preimage (f := f) U U.isOpen hU.isCompact
  haveI : IsIso (⊤ : X.Opens).ι := by
    rw [← Scheme.topIso_hom]; infer_instance
  exact Stacks.RelativeAmpleComposition.isAmple_restrict_of_le (le_top) _
    (Stacks.AmpleBridge.isAmple_pullbackModule_of_isIso _ _ hL)
    (isCompact_iff_compactSpace.1 hc)

/-- **Effective ample divisors avoiding finitely many points.** Let `X` be a normal integral
Noetherian scheme, `f : X ⟶ S` a morphism to an affine scheme and `A` an `f`-ample Cartier
divisor. For every finite set `T` of points of `X` there are `m ≥ 1` and an effective `f`-ample
Cartier divisor `M` with `M ∼ m A` and `T ∩ Supp M = ∅`. -/
@[mmp "lem_nak_effective_ample_avoiding"]
public theorem IsRelativelyAmpleCartier.exists_isEffective_linearlyEquivalent_nsmul_disjoint_supp
    {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsAffine S] {f : X ⟶ S} {A : Divisor X} (hA : IsRelativelyAmpleCartier f A)
    {T : Set X} (hT : T.Finite) :
    ∃ m : ℕ, 0 < m ∧ ∃ M : Divisor X, IsRelativelyAmpleCartier f M ∧ M.IsEffective ∧
      M.LinearlyEquivalent (m • A) ∧ Disjoint T M.supp := by
  classical
  obtain ⟨hAc, hamp⟩ := hA
  haveI := hAc.isInvertibleModule_divisorialSheaf
  have hL : Stacks.Ample.IsAmple X A.divisorialSheaf :=
    Stacks.HProjective.isAmple_of_isAmple_restrictTop _ (hamp ⊤ (isAffineOpen_top _))
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hT' : (insert x₀ T).Finite := hT.insert x₀
  obtain ⟨n, hn, s, -, hSs, -⟩ :=
    Stacks.AmpleFiniteAffineNonvanishing.exists_affine_nonvanishingOpen_containing_finite
      A.divisorialSheaf hL hT' ⊤ (fun _ _ => trivial)
  rw [Stacks.AmpleTheory.coe_powNonvanishingOpen] at hSs
  have hMc : (n • A).IsCartier := hAc.nsmul n
  haveI := hMc.isInvertibleModule_divisorialSheaf
  let e : (n • A).divisorialSheaf ≅ Stacks.Ample.tensorPowModule X A.divisorialSheaf (n : ℤ) :=
    divisorialSheafNsmulIso hAc n
  let t' : Γ((n • A).divisorialSheaf, ⊤) := (e.symm.hom.app ⊤).hom s
  have hnv : Stacks.Ample.nonvanishingLocus (n • A).divisorialSheaf t' =
      Stacks.Ample.nonvanishingLocus (Stacks.Ample.tensorPowModule X A.divisorialSheaf (n : ℤ))
        s :=
    Stacks.CokernelSupport.nonvanishingLocus_iso_app e.symm s
  let t : (n • A).divisorialSubmodule ⊤ := t'
  have ht : t ≠ 0 := by
    intro h0
    have h0' : t' = 0 := h0
    have hx' := hSs (Set.mem_insert x₀ T)
    rw [← hnv, h0', Stacks.Ample.nonvanishingLocus_zero] at hx'
    exact hx'
  have hsupp : Stacks.Ample.nonvanishingLocus
      (Stacks.Ample.tensorPowModule X A.divisorialSheaf (n : ℤ)) s =
      (((n • A).zeroDivisor t ht).supp : Set X)ᶜ :=
    hnv.symm.trans (Divisor.nonvanishingLocus_eq_compl_supp_zeroDivisor hMc t ht)
  have hlin : ((n • A).zeroDivisor t ht).LinearlyEquivalent (n • A) :=
    ⟨_, by rw [Divisor.zeroDivisor_eq]; abel⟩
  have hHc : ((n • A).zeroDivisor t ht).IsCartier := by
    rw [Divisor.zeroDivisor_eq]
    exact (Divisor.isCartier_principalDivisor _).add hMc
  haveI := hHc.isInvertibleModule_divisorialSheaf
  have hHL : Stacks.Ample.IsAmple X ((n • A).zeroDivisor t ht).divisorialSheaf :=
    (Stacks.RelativeVeryAmple.isAmple_congr _ _ (hlin.divisorialSheafIso ≪≫ e)).2
      (Stacks.AmplePositivePower.isAmple_tensorPowModule_of_isAmple _ n hn hL)
  refine ⟨n, hn, (n • A).zeroDivisor t ht, isRelativelyAmpleCartier_of_isAmple f hHc hHL,
    DivisorWithCoeffs.isEffective_iff_nonneg.2 ((n • A).zeroDivisor_nonneg t ht), hlin,
    Set.disjoint_left.2 fun x hx hxH => ?_⟩
  have := hSs (Set.mem_insert_of_mem x₀ hx)
  rw [hsupp] at this
  exact this hxH

end MMP.Flips

end
