module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.GenericPoint

/-!
# Restriction of divisors along a dominant morphism

Let `f : X ⟶ Y` be a dominant morphism of schemes, with `X` irreducible and Noetherian, and let
`D = ∑ d_P P` be a divisor on `Y`. For a prime divisor `Q` of `X` with generic point `ξ_Q`, let
`c_Q(D) = d_P` if the closure `P` of `f(ξ_Q)` is a prime divisor of `Y`, that is, if `f(ξ_Q)` has
codimension one, and `c_Q(D) = 0` otherwise. The *restriction* of `D` along `f` is the divisor
`f^♮ D = ∑_Q c_Q(D) Q` on `X`.

The sum is finite: if `f(ξ_Q)` is the generic point of `P`, then `ξ_Q` lies in the proper closed
subset `f⁻¹(P)` of `X` (proper because `f` is dominant), and since `Q` has codimension one, `ξ_Q`
is the generic point of an irreducible component of `f⁻¹(P)`, of which there are finitely many.

## Main definitions

* `DivisorWithCoeffs.restrictAlong`: the restriction `f^♮ D` of a divisor along a dominant
  morphism.

## Implementation notes

In [BCHM] the schemes are normal, integral and Noetherian and the divisors are `ℝ`-divisors.
`restrictAlong` only assumes `X` irreducible with Noetherian underlying space and `f` dominant,
and takes coefficients in any type `R` with a zero; `ℝ`-divisors are the case `R = ℝ`. A prime
divisor of `Y` is determined by its generic point, so "the closure of `f(ξ_Q)` is a prime
divisor" is the condition that `f(ξ_Q)` has coheight one in the specialization order, and the
prime divisor is then `AlgebraicGeometry.PrimeDivisor.ofCoheightOne`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace MMP.Mori.DivisorWithCoeffs

/-- A closed subset of an irreducible Noetherian scheme not containing the generic point contains
the generic points of only finitely many prime divisors. -/
public theorem finite_setOf_genericPoint_mem {X : Scheme.{u}} [NoetherianSpace X]
    [IrreducibleSpace X] {T : Set X} (hT : IsClosed T) (hη : genericPoint X ∉ T) :
    {Q : PrimeDivisor X | Q.genericPoint ∈ T}.Finite := by
  obtain ⟨S, hSfin, hSirr, hTS⟩ :=
    NoetherianSpace.exists_finite_set_closeds_irreducible ⟨T, hT⟩
  have hTS' : T = ⋃ t ∈ S, (t : Set X) := by
    have h1 := congrArg (fun s : Closeds X => (s : Set X)) hTS
    simp only [Closeds.coe_mk] at h1
    rw [h1, Closeds.coe_sSup, Set.sUnion_image]
    exact (hSfin.isClosed_biUnion fun t _ => t.isClosed).closure_eq
  let G : Set X := ⋃ t ∈ S, {x | IsGenericPoint x (t : Set X)}
  have hG : G.Finite :=
    hSfin.biUnion fun t _ => Set.Subsingleton.finite fun x hx y hy => hx.eq hy
  refine (hG.preimage
    (AlgebraicGeometry.PrimeDivisor.genericPoint_injective.injOn)).subset ?_
  intro Q hQT
  have hQT : Q.genericPoint ∈ T := hQT
  rw [hTS', Set.mem_iUnion₂] at hQT
  obtain ⟨t, ht, hQt⟩ := hQT
  obtain ⟨g, hg⟩ := QuasiSober.sober (hSirr t ht) t.isClosed
  have htT : (t : Set X) ⊆ T := by
    rw [hTS']
    exact Set.subset_biUnion_of_mem (u := fun t : Closeds X => (t : Set X)) ht
  refine Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩
  show IsGenericPoint (AlgebraicGeometry.PrimeDivisor.genericPoint Q) (t : Set X)
  have hgQ : g ⤳ Q.genericPoint := hg.specializes hQt
  by_cases hne : g = Q.genericPoint
  · exact hne ▸ hg
  exfalso
  have h1 : Q.genericPoint < g := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hgQ) fun hle => hne ?_
    exact (Scheme.le_iff_specializes.mp hle).antisymm hgQ |>.eq.symm
  have h2 : g < genericPoint X := by
    refine lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
      ((genericPoint_spec X).specializes (Set.mem_univ g))) fun hle => hη ?_
    refine htT ?_
    rw [← hg.def]
    exact specializes_iff_mem_closure.mp (Scheme.le_iff_specializes.mp hle)
  have h3 := Order.coheight_add_one_le h1
  have h4 := Order.coheight_add_one_le h2
  rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint] at h3
  have : (Order.coheight (genericPoint X) + 1 + 1 : ℕ∞) ≤ 1 :=
    (add_le_add_left h4 1).trans h3
  have h0 : (2 : ℕ∞) ≤ 1 := le_trans (by
    rw [add_assoc]; exact le_add_self) this
  exact absurd h0 (by decide)

/-- For a dominant morphism `f : X ⟶ Y` from an irreducible Noetherian scheme and a prime divisor
`P` of `Y`, only finitely many prime divisors `Q` of `X` have `f(ξ_Q) = ξ_P`. -/
public theorem finite_setOf_genericPoint_map_eq {X Y : Scheme.{u}} [NoetherianSpace X]
    [IrreducibleSpace X] (f : X ⟶ Y) [IsDominant f] (P : PrimeDivisor Y) :
    {Q : PrimeDivisor X | f Q.genericPoint = P.genericPoint}.Finite := by
  have hη : genericPoint X ∉ f ⁻¹' closure {P.genericPoint} := by
    intro hη
    have hrange : Set.range f ⊆ closure {P.genericPoint} := by
      rintro _ ⟨z, rfl⟩
      rw [← specializes_iff_mem_closure]
      exact (specializes_iff_mem_closure.mpr hη).trans
        (((genericPoint_spec X).specializes (Set.mem_univ z)).map f.continuous)
    have hnmax : ¬ IsMax P.genericPoint := by
      rw [← Order.coheight_eq_zero, AlgebraicGeometry.PrimeDivisor.coheight_genericPoint]
      exact one_ne_zero
    apply hnmax
    intro y _
    rw [Scheme.le_iff_specializes, specializes_iff_mem_closure]
    have hcl : closure (Set.range f) ⊆ closure {P.genericPoint} :=
      closure_minimal hrange isClosed_closure
    rw [f.denseRange.closure_range] at hcl
    exact hcl (Set.mem_univ _)
  refine (finite_setOf_genericPoint_mem (isClosed_closure.preimage f.continuous) hη).subset ?_
  intro Q hQ
  show f Q.genericPoint ∈ closure {P.genericPoint}
  rw [hQ]
  exact subset_closure rfl

open scoped Classical in
/-- The *restriction* `f^♮ D` of a divisor `D = ∑ d_P P` on `Y` along a dominant morphism
`f : X ⟶ Y` from an irreducible Noetherian scheme: the coefficient of a prime divisor `Q` of `X`
is `d_P` when the closure `P` of the image `f(ξ_Q)` of the generic point of `Q` is a prime divisor
of `Y`, and `0` otherwise. -/
@[mmp "def_bfd_divisor_restriction"]
public def restrictAlong {R : Type*} [Zero R] {X Y : Scheme.{u}} [NoetherianSpace X]
    [IrreducibleSpace X] (f : X ⟶ Y) [IsDominant f] (D : DivisorWithCoeffs R Y) :
    DivisorWithCoeffs R X :=
  Finsupp.ofSupportFinite
    (fun Q => if hQ : Order.coheight (f Q.genericPoint) = 1 then
      D.coeff (AlgebraicGeometry.PrimeDivisor.ofCoheightOne _ hQ) else 0) (by
    refine (D.support.finite_toSet.biUnion
      fun P _ => finite_setOf_genericPoint_map_eq f P).subset ?_
    intro Q hQ
    simp only [Function.mem_support, ne_eq, dite_eq_right_iff, not_forall] at hQ
    obtain ⟨hcoh, hne⟩ := hQ
    refine Set.mem_iUnion₂.mpr ⟨_, Finsupp.mem_support_iff.mpr hne, ?_⟩
    exact (AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ hcoh).symm)

end MMP.Mori.DivisorWithCoeffs
