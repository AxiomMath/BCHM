module
public import MMP.AlgebraicGeometry.FunctionField.FiniteMorphismExtension
public import MMP.AlgebraicGeometry.Chow.PushforwardDivCycleNorm
public import MMP.AlgebraicGeometry.Singularities.AdjointIdeal.GeneralMember
public import StacksFrontier.AlgebraicGeometry.Spaces.SteinFactorizationFiniteFibres

/-!
# Push-forward of principal divisors along a finite morphism

Let `k` be a field and `p : X' ⟶ X` a finite surjective morphism of normal integral schemes of
finite type over `k`. The function field `k(X')` is a finite extension of `k(X)` through `p^*`;
write `N_{k(X')/k(X)}` for its norm. For a prime divisor `Q`, write `η_Q` for its generic point,
`κ(Q)` for the residue field at `η_Q`, and `v_Q` for the order of vanishing along `Q`; for a prime
divisor `Q` of `X'`, `p(Q)` is the prime divisor of `X` with generic point `p(η_Q)`, and the
push-forward of `Q` is `p_* Q = [κ(Q) : κ(p(Q))] p(Q)`. For `ψ ∈ k(X')^*`, the push-forward of the
principal divisor of `ψ` is the principal divisor of its norm:

  `p_* div(ψ) = div(N_{k(X')/k(X)}(ψ))`.

## Main results

* `Mori.coeff_principalDivisor_norm`: the coefficient of `div(N(ψ))` at a prime divisor `P` of
  `X` is `∑_{Q ↦ P} [κ(Q) : κ(P)] · v_Q(ψ)`, the sum over the prime divisors `Q` of `X'` whose
  generic point maps to that of `P`.

## Implementation notes

The identity of Weil divisors is stated coefficient by coefficient: the coefficient of
`p_* div(ψ)` at `P` is, by definition of the push-forward, the sum of `[κ(Q) : κ(P)] · v_Q(ψ)`
over the prime divisors `Q` of `X'` with `p(η_Q) = η_P`, and two Weil divisors are equal exactly
when all their coefficients agree. The fibre of `p` over `η_P` is finite, so the sum is a finite
sum, written with `finsum`. The degree `[κ(Q) : κ(p(Q))]` is
`AlgebraicGeometry.Scheme.Hom.residueDegree`.

The rational function `ψ` is a unit of the function field `X'.functionField`; the principal
divisor `Mori.principalDivisor` takes a unit of the ring of rational functions, and the two are
identified by `Mori.rationalFunctionsEquivFunctionField`. The extension `k(X) → k(X')` is
`Mori.functionFieldMapAlgebra p`, which is finite by `Mori.finite_functionField_of_isFinite`, and
the norm is `Algebra.norm`, a monoid homomorphism, so it maps units to units.

The schemes `X` and `X'` are assumed normal, integral, locally Noetherian and quasi-compact, so
that their principal divisors are defined; they need not be separated. Only the structure
morphism `X ⟶ Spec k` is given, locally of finite type: `X'` lies over `k` through `p`, and `p`
is finite, so `X'` is locally of finite type over `k`.

## References

* W. Fulton, *Intersection Theory*, Proposition 1.4(b)
* [Stacks Project, Lemma 42.18.1](https://stacks.math.columbia.edu/tag/02RS)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- The coefficient formula for an arbitrary algebra structure on `k(X')` over `k(X)` equal to the
one given by `dominantFunctionFieldMap`. -/
private theorem coeff_principalDivisor_norm_aux {k : Type u} [Field k] {X X' : Scheme.{u}}
    [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X] [CompactSpace X]
    [IsIntegral X'] [IsNormal X'] [IsLocallyNoetherian X'] [CompactSpace X']
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] (p : X' ⟶ X) [IsFinite p] [Surjective p]
    (ψ : X'.functionFieldˣ) (P : PrimeDivisor X) [alg : Algebra X.functionField X'.functionField]
    (halg : alg = (dominantFunctionFieldMap p).toAlgebra) :
    (principalDivisor (Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom
        (Units.map (Algebra.norm X.functionField) ψ))).coeff P =
      ∑ᶠ Q : {Q : PrimeDivisor X' // p Q.genericPoint = P.genericPoint},
        (p.residueDegree Q.1.genericPoint : ℤ) *
          (principalDivisor (Units.map (rationalFunctionsEquivFunctionField X').symm.toMonoidHom
            ψ)).coeff Q.1 := by
  classical
  set C := Stacks.Chow.fieldChowSituation k with hC
  have hgen : p (genericPoint X') = genericPoint X := map_genericPoint_of_isDominant p
  have hfinres : ∀ x : X', letI := (p.residueFieldMap x).hom.toAlgebra
      Module.Finite (X.residueField (p x)) (X'.residueField x) := fun x =>
    finite_residueFieldMap_of_surjective_of_locallyOfFiniteType (𝟙 X') p (fun x => ⟨x, rfl⟩) x
  set n := Stacks.Chow.relativeDimension C.dimensionFunction sX (genericPoint X) with hn
  have hX : Stacks.Chow.schemeDeltaDimension C sX = WithBotTop.coe n :=
    Stacks.Chow.schemeDeltaDimension_eq_genericPoint C sX
  have hdim : ∀ x : X', Stacks.Chow.relativeDimension C.dimensionFunction (p ≫ sX) x =
      Stacks.Chow.relativeDimension C.dimensionFunction sX (p x) := fun x => by
    rw [Stacks.Chow.relativeDimension_comp_eq_add_trdeg]
    letI := (p.residueFieldMap x).hom.toAlgebra
    haveI := hfinres x
    have h0 : Stacks.Chow.residueTrdeg p x = 0 := trdeg_eq_zero
    rw [h0]
    simp
  have hX' : Stacks.Chow.schemeDeltaDimension C (p ≫ sX) = WithBotTop.coe n := by
    rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint C (p ≫ sX), hdim, hgen]
  have key := congrArg (fun c : Stacks.Chow.CycleGroup C sX (n - 1) => c.1 P.genericPoint)
    (MMP.Chow.properPushforwardHom_principalDivisorCycle C (p ≫ sX) sX p rfl hX' hX
      (ψ : X'.functionField)).2
  rw [← halg] at key
  rw [Stacks.Chow.properPushforwardHom_apply, Stacks.Chow.properPushforward_apply,
    Stacks.Chow.principalDivisorCycle_apply] at key
  simp only [Stacks.Chow.principalDivisorCycle_apply, hdim, if_true] at key
  have hL : (principalDivisor (Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom
        (Units.map (Algebra.norm X.functionField) ψ))).coeff P =
      Scheme.ord (Algebra.norm X.functionField (ψ : X'.functionField)) P.genericPoint := by
    rw [coeff_principalDivisor, PrimeDivisor.ord_eq_ord_rationalFunctionsEquivFunctionField]
    simp
  have hR : ∀ Q : PrimeDivisor X', (principalDivisor (Units.map
      (rationalFunctionsEquivFunctionField X').symm.toMonoidHom ψ)).coeff Q =
      Scheme.ord (ψ : X'.functionField) Q.genericPoint := fun Q => by
    rw [coeff_principalDivisor, PrimeDivisor.ord_eq_ord_rationalFunctionsEquivFunctionField]
    simp
  rw [hL, ← key]
  simp only [hR]
  set g : {Q : PrimeDivisor X' // p Q.genericPoint = P.genericPoint} → X' :=
    fun Q => Q.1.genericPoint with hg
  have hginj : Function.Injective g := fun a b h =>
    Subtype.ext (PrimeDivisor.genericPoint_injective h)
  set F : X' → ℤ := fun x => Scheme.ord (ψ : X'.functionField) x *
    (p.residueDegree x : ℤ) with hF
  have h1 : ∑ᶠ Q : {Q : PrimeDivisor X' // p Q.genericPoint = P.genericPoint},
      (p.residueDegree Q.1.genericPoint : ℤ) * Scheme.ord (ψ : X'.functionField) Q.1.genericPoint
      = ∑ᶠ x ∈ Set.range g, F x := by
    rw [finsum_mem_range hginj]
    exact finsum_congr fun Q => mul_comm _ _
  rw [h1]
  refine finsum_congr fun x => ?_
  by_cases hx : x ∈ p ⁻¹' {P.genericPoint}
  · by_cases hc : Order.coheight x = 1
    · have hmem : x ∈ Set.range g :=
        ⟨⟨PrimeDivisor.ofCoheightOne x hc,
          (congrArg p (PrimeDivisor.genericPoint_ofCoheightOne x hc)).trans hx⟩,
          PrimeDivisor.genericPoint_ofCoheightOne x hc⟩
      rw [finsum_eq_if, finsum_eq_if, if_pos hx, if_pos hmem]
    · have h0 : F x = 0 := by
        simp [hF, Scheme.ord_eq_zero_of_coheight_neq_one hc]
      have h0' : Scheme.ord (ψ : X'.functionField) x * (p.residueDegree x : ℤ) = 0 := h0
      rw [finsum_eq_if, finsum_eq_if, h0, h0', ite_self, ite_self]
  · have hmem : x ∉ Set.range g := by
      rintro ⟨Q, rfl⟩
      exact hx Q.2
    rw [finsum_eq_if, finsum_eq_if, if_neg hx, if_neg hmem]

/-- **The norm and principal divisors** (Fulton, Proposition 1.4(b)). Let `p : X' ⟶ X` be a
finite surjective morphism of normal varieties over a field `k` and `ψ ∈ k(X')^*`. Then
`p_* div(ψ) = div(N_{k(X')/k(X)}(ψ))`, with `p_* Q = [κ(Q) : κ(p(Q))] p(Q)`: at every prime
divisor `P` of `X`, the coefficient of `div(N(ψ))` is `∑ [κ(Q) : κ(P)] · v_Q(ψ)` over the prime
divisors `Q` of `X'` lying over `P`. -/
@[mmp "lem_bfd_norm_principal"]
public theorem coeff_principalDivisor_norm {k : Type u} [Field k] {X X' : Scheme.{u}}
    [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X] [CompactSpace X]
    [IsIntegral X'] [IsNormal X'] [IsLocallyNoetherian X'] [CompactSpace X']
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] (p : X' ⟶ X) [IsFinite p] [Surjective p]
    (ψ : X'.functionFieldˣ) (P : PrimeDivisor X) :
    letI := functionFieldMapAlgebra p
    (principalDivisor (Units.map (rationalFunctionsEquivFunctionField X).symm.toMonoidHom
        (Units.map (Algebra.norm X.functionField) ψ))).coeff P =
      ∑ᶠ Q : {Q : PrimeDivisor X' // p Q.genericPoint = P.genericPoint},
        (p.residueDegree Q.1.genericPoint : ℤ) *
          (principalDivisor (Units.map (rationalFunctionsEquivFunctionField X').symm.toMonoidHom
            ψ)).coeff Q.1 := by
  have halg : functionFieldMapAlgebra p = (dominantFunctionFieldMap p).toAlgebra := by
    rw [dominantFunctionFieldMap_eq_functionFieldMap]
    rfl
  exact coeff_principalDivisor_norm_aux sX p ψ P (alg := functionFieldMapAlgebra p) halg

end MMP.Mori
