module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.LinearAlgebra.LatticePairing
public import MMP.AlgebraicGeometry.Toric.ToricMorphism

/-!
# The kernel of an isogeny of tori

For an injective homomorphism of finite free `ℤ`-modules `ψ : N₂ →ₗ[ℤ] N''`, the cokernel of
the dual map `LinearMap.dualMap ψ : Module.Dual ℤ N'' →ₗ[ℤ] Module.Dual ℤ N₂` is finite. Over an
algebraically closed field `k` of characteristic zero, the characters
`Multiplicative (Module.Dual ℤ N₂) →* kˣ` trivial on the range of the dual map are as many as
the elements of this cokernel. These characters are the `k`-points of the kernel of the
homomorphism of tori induced by `ψ`.

## Main results

* `finite_and_card_characters_trivial_on_range_dualMap`: for an injective `ψ`, the quotient
  `Module.Dual ℤ N₂ ⧸ LinearMap.range ψ.dualMap` is finite, and the characters of
  `Module.Dual ℤ N₂` trivial on `LinearMap.range ψ.dualMap` are equinumerous with it.

## Implementation notes

A character `Module.Dual ℤ N₂ → kˣ` is a monoid homomorphism
`Multiplicative (Module.Dual ℤ N₂) →* kˣ`; these correspond to `k`-algebra homomorphisms
`AddMonoidAlgebra k (Module.Dual ℤ N₂) → k` by `AddMonoidAlgebra.lift`. The lattices `N₂` and
`N''` may have different ranks: for an injective `ψ` the cokernel of `ψ.dualMap` is always finite.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §1.3
-/

open Module

public section

namespace MMP

/-- An injective homomorphism of lattices has a left inverse up to a nonzero integer multiple. -/
private theorem exists_comp_eq_smul {N₂ N'' : Type*} [AddCommGroup N₂] [Free ℤ N₂]
    [Module.Finite ℤ N₂] [AddCommGroup N''] [Free ℤ N''] [Module.Finite ℤ N'']
    (ψ : N₂ →ₗ[ℤ] N'') (hψ : Function.Injective ψ) :
    ∃ (c : ℤ) (φ : N'' →ₗ[ℤ] N₂), c ≠ 0 ∧ ∀ x, φ (ψ x) = c • x := by
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm (Module.Free.chooseBasis ℤ N'') (LinearMap.range ψ)
  let e : LinearMap.range ψ ≃ₗ[ℤ] N₂ := (LinearEquiv.ofInjective ψ hψ).symm
  have ha : ∀ i, snf.a i ≠ 0 := by
    intro i h
    have := snf.snf i
    rw [h, zero_smul] at this
    exact snf.bN.ne_zero i (Subtype.ext this)
  set c : ℤ := ∏ i, snf.a i with hc
  have hc0 : c ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => ha i)
  have hdvd : ∀ i, snf.a i ∣ c := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let φ : N'' →ₗ[ℤ] N₂ := ∑ i, (snf.bM.coord (snf.f i)).smulRight ((c / snf.a i) • e (snf.bN i))
  have key : ∀ s : LinearMap.range ψ, φ (s : N'') = c • e s := by
    intro s
    have : φ ∘ₗ (LinearMap.range ψ).subtype = c • (e : LinearMap.range ψ →ₗ[ℤ] N₂) := by
      refine snf.bN.ext (fun i0 => ?_)
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.smul_apply,
        LinearEquiv.coe_coe, snf.snf i0, φ]
      simp [LinearMap.sum_apply]
      rw [Finset.sum_eq_single i0]
      · simp [← mul_smul, Int.mul_ediv_cancel' (hdvd i0), mul_comm]
      · intro b _ hb
        simp [Finsupp.single_apply, snf.f.injective.eq_iff, Ne.symm hb]
      · simp
    exact LinearMap.congr_fun this s
  refine ⟨c, φ, hc0, fun x => ?_⟩
  have := key (LinearEquiv.ofInjective ψ hψ x)
  simpa [e] using this

/-- Over an algebraically closed field of characteristic zero, the characters of an abelian group
trivial on a subgroup of finite index are as numerous as the cosets. -/
private theorem card_characters_trivial_on (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (M : Type*) [AddCommGroup M] (R : AddSubgroup M) (hfin : Finite (M ⧸ R)) :
    Nat.card {χ : Multiplicative M →* kˣ // ∀ r ∈ R, χ (Multiplicative.ofAdd r) = 1} =
      Nat.card (M ⧸ R) := by
  let H : Subgroup (Multiplicative M) := AddSubgroup.toSubgroup R
  have e : M ⧸ R ≃ Multiplicative M ⧸ H :=
    Quotient.congr (Equiv.refl _) (by
      intro a b
      simp [QuotientGroup.leftRel_apply, QuotientAddGroup.leftRel_apply, H]
      exact Iff.rfl)
  have hfin' : Finite (Multiplicative M ⧸ H) := Finite.of_equiv _ e
  have : NeZero (Monoid.exponent (Multiplicative M ⧸ H)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  rw [Nat.card_congr e]
  have h1 : Nat.card {χ : Multiplicative M →* kˣ // ∀ r ∈ R, χ (Multiplicative.ofAdd r) = 1} =
      Nat.card (MonoidHom.domRestrictHom H kˣ).ker := by
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun χ => ?_))
    simp only [MonoidHom.mem_ker]
    constructor
    · intro h
      ext ⟨x, hx⟩
      have := h (Multiplicative.toAdd x) hx
      simpa [MonoidHom.domRestrictHom] using this
    · intro h r hr
      have := congrArg (fun f => (f ⟨Multiplicative.ofAdd r, hr⟩ : kˣ)) h
      simpa [MonoidHom.domRestrictHom] using this
  rw [h1, Nat.card_congr (MonoidHom.domRestrictHomKerEquiv kˣ H).toEquiv,
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]

/-- For an injective homomorphism of finite free `ℤ`-modules `ψ : N₂ →ₗ[ℤ] N''`, the quotient
of `Module.Dual ℤ N₂` by the range of `ψ.dualMap` is finite, and over an algebraically closed
field `k` of characteristic zero the characters `Multiplicative (Module.Dual ℤ N₂) →* kˣ`
trivial on the range of `ψ.dualMap` have the same cardinality as this quotient. -/
@[mmp "lem_tsr_ak_isogeny_kernel_finite"]
public theorem finite_and_card_characters_trivial_on_range_dualMap (k : Type*) [Field k]
    [IsAlgClosed k] [CharZero k] {N₂ N'' : Type*} [AddCommGroup N₂] [Free ℤ N₂]
    [Module.Finite ℤ N₂] [AddCommGroup N''] [Free ℤ N''] [Module.Finite ℤ N'']
    (ψ : N₂ →ₗ[ℤ] N'') (hψ : Function.Injective ψ) :
    Finite (Dual ℤ N₂ ⧸ LinearMap.range ψ.dualMap) ∧
      Nat.card {χ : Multiplicative (Dual ℤ N₂) →* kˣ //
          ∀ m : Dual ℤ N'', χ (Multiplicative.ofAdd (ψ.dualMap m)) = 1} =
        Nat.card (Dual ℤ N₂ ⧸ LinearMap.range ψ.dualMap) := by
  obtain ⟨c, φ, hc0, hφ⟩ := exists_comp_eq_smul ψ hψ
  have hfin : Finite (Dual ℤ N₂ ⧸ LinearMap.range ψ.dualMap) := by
    refine Module.finite_of_fg_torsion _ (fun x => ?_)
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨⟨c, mem_nonZeroDivisors_of_ne_zero hc0⟩, ?_⟩
    rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨φ.dualMap f, ?_⟩
    ext x
    simp [hφ]
  refine ⟨hfin, ?_⟩
  have h := card_characters_trivial_on k (Dual ℤ N₂) (LinearMap.range ψ.dualMap).toAddSubgroup hfin
  refine Eq.trans ?_ h
  refine Nat.card_congr (Equiv.subtypeEquivRight (fun χ => ?_))
  constructor
  · intro hχ r hr
    obtain ⟨m, rfl⟩ := hr
    exact hχ m
  · intro hχ m
    exact hχ _ ⟨m, rfl⟩

end MMP

end
