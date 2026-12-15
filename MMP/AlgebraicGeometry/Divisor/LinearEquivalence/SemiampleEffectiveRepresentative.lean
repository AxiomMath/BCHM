module
public import MMP.AlgebraicGeometry.Positivity.Ample.SemiampleOver
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.AmpleEffectiveRepresentative
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.PrincipalDivisorPullbackDominant
public import MMP.AlgebraicGeometry.Divisor.LinearEquivalence.RLinearEquivalenceOverSpec
public import MMP.AlgebraicGeometry.Singularities.ExceptionalPullback

/-!
# Semiample `ℝ`-divisors are `ℝ`-linearly equivalent to effective `ℝ`-divisors

Let `X` be a normal variety over a field `k`. An `ℝ`-divisor `D` on `X` is semiample when there are
a normal scheme `Z` proper over `k`, a dominant morphism `g : X ⟶ Z` and an ample `ℝ`-Cartier
divisor `H` on `Z` such that `D` is `ℝ`-linearly equivalent to the pull-back of `H` along `g`.
Every semiample `ℝ`-divisor on `X` is `ℝ`-linearly equivalent to an effective `ℝ`-divisor.

## Main results

* `Mori.RDivisor.IsSemiampleOver.exists_nonneg_rLinearlyEquivalent`: a semiample `ℝ`-divisor is
  `ℝ`-linearly equivalent to an effective `ℝ`-divisor.

## Implementation notes

A normal variety over a field `k` is an integral, locally noetherian, compact, normal scheme `X`
with a morphism `sX : X ⟶ Spec k`, and semiampleness is `Mori.RDivisor.IsSemiampleOver sX`.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

namespace RDivisor

/-- The target of a dominant morphism from an irreducible space is irreducible. -/
private theorem irreducibleSpace_of_isDominant' {X Y : Scheme.{u}} [IrreducibleSpace X]
    (f : X ⟶ Y) [IsDominant f] : IrreducibleSpace Y := by
  have hd : DenseRange f := IsDominant.denseRange (f := f)
  have hX : IsIrreducible (Set.univ : Set X) := IrreducibleSpace.isIrreducible_univ X
  have h1 : IsIrreducible (f '' Set.univ) := hX.image _ f.continuous.continuousOn
  have h2 := h1.closure
  rw [Set.image_univ, hd.closure_eq] at h2
  exact (irreducibleSpace_def Y).2 h2

/-- The pull-back of a real combination of principal divisors along a dominant morphism is the
corresponding combination of principal divisors. -/
private theorem exists_isRCartierPullback_principal {X Z : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    (g : X ⟶ Z) [IsDominant g] {n : ℕ} (r : Fin n → ℝ) (φ : Fin n → (RationalFunctions Z)ˣ) :
    ∃ φ' : Fin n → (RationalFunctions X)ˣ,
      MMP.Flips.IsRCartierPullback g (∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)))
        (∑ i, r i • Divisor.toRDivisor (principalDivisor (φ' i))) := by
  refine ⟨fun i => Units.map
    ((rationalFunctionsEquivFunctionField X).symm.toRingHom.comp
      ((functionFieldMap g).comp
        (rationalFunctionsEquivFunctionField Z).toRingHom)).toMonoidHom (φ i), ?_⟩
  exact ⟨n, r, fun i => principalDivisor (φ i), fun i => principalDivisor (Units.map
    ((rationalFunctionsEquivFunctionField X).symm.toRingHom.comp
      ((functionFieldMap g).comp
        (rationalFunctionsEquivFunctionField Z).toRingHom)).toMonoidHom (φ i)),
    fun i => Divisor.isCartier_principalDivisor _, rfl,
    fun i => ⟨_, Divisor.isPullback_principalDivisor_functionFieldMap g (φ i)⟩, rfl⟩

/-- **A semiample divisor is `ℝ`-linearly equivalent to an effective divisor.** Let `X` be a normal
variety over a field `k` with structure morphism `sX` and `D` a semiample `ℝ`-divisor on `X`. Then
there is an effective `ℝ`-divisor `D'` on `X` that is `ℝ`-linearly equivalent to `D`. -/
@[mmp "lem_bnv_semiample_effective"]
public theorem IsSemiampleOver.exists_nonneg_rLinearlyEquivalent {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} {D : RDivisor X} (hD : D.IsSemiampleOver sX) :
    ∃ D' : RDivisor X, 0 ≤ D' ∧ D.RLinearlyEquivalent D' := by
  obtain ⟨Z, hZn, hZc, hZnor, ψ, g, H, G, -, hg, -, hamp, hpb, hlin⟩ := hD
  haveI := hZn
  haveI := hZc
  haveI := hZnor
  haveI := hg
  haveI : IrreducibleSpace Z := irreducibleSpace_of_isDominant' g
  haveI : IsIntegral Z := by
    haveI : ∀ x : Z, IsDomain (Z.presheaf.stalk x) := IsNormal.stalk_isDomain
    haveI : IsReduced Z := isReduced_of_isReduced_stalk Z
    exact isIntegral_of_irreducibleSpace_of_isReduced Z
  obtain ⟨H', hH'0, n, r, φ, hHH'⟩ := hamp.exists_nonneg_rLinearlyEquivalent
  obtain ⟨φ', hP⟩ := exists_isRCartierPullback_principal g r φ
  have hH'eq : H' = (1 : ℝ) • H +
      (-1 : ℝ) • ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ i)) := by
    rw [← hHH']
    simp
  have hG' : MMP.Flips.IsRCartierPullback g H'
      (G - ∑ i, r i • Divisor.toRDivisor (principalDivisor (φ' i))) := by
    have := MMP.Flips.IsRCartierPullback.smul_add_smul hpb hP 1 (-1)
    rw [hH'eq]
    convert this using 1
    simp [sub_eq_add_neg]
  have hG'0 := (MMP.Fourfold.isEffective_of_isRCartierPullback g hG'.isRCartier hH'0).2 _ hG'
  refine ⟨_, hG'0, ?_⟩
  obtain ⟨m, s, χ, hχ⟩ := (rLinearlyEquivalentOver_spec_iff sX D G).1 hlin
  refine ⟨m + n, Fin.append s r, Fin.append χ φ', ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← hχ]
  abel

end RDivisor

end MMP.Mori
