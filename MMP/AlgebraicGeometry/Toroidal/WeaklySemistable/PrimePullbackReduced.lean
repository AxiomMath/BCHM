module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.PrimesOverFinite
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.VerticalPrimeFibreComponent

/-!
# Pull-backs of prime divisors under weakly semistable morphisms are reduced

Let `T` be a smooth variety over a field `k` with a reduced snc divisor `DT`, let `h : V ⟶ T` be
weakly semistable with respect to `DT` (`IsWeaklySemistableWithReducedFibres`), and let `P` be a
prime divisor of `T`. Then the pull-back `h^*P` is defined and equals the reduced divisor
`∑_{Q ∈ 𝒬_P} Q`, where `𝒬_P` is the finite set of prime divisors `Q` of `V` with `h(Q) = P`
(`Mori.PrimeDivisor.primesOver`).

Since `T` is smooth, `P` is Cartier, and the support of `h^*P` is `h⁻¹(P)`, whose irreducible
components are the `Q ∈ 𝒬_P`. Write `η_P` and `η_Q` for the generic points of `P` and `Q`. For
`Q ∈ 𝒬_P`, `h(η_Q) = η_P` and `η_Q` is the generic point of a component of the fibre `V_{η_P}`,
which is reduced since `h` is weakly semistable. If `p` is a uniformizer of `𝒪_{T,η_P}`, the ring
`𝒪_{V,η_Q}/p` is the local ring of `V_{η_P}` at `η_Q`, Artinian and reduced, hence a field, so
`h^*p` is a uniformizer of `𝒪_{V,η_Q}` and the coefficient of `Q` in `h^*P` is one.

## Main results

* `IsWeaklySemistableWithReducedFibres.exists_isPullback_single_sum_primesOver`:
  `h^*P = ∑_{Q ∈ 𝒬_P} Q`.

## Implementation notes

The prime divisor `P` is the divisor `Finsupp.single P 1`. The pull-back predicate
`Mori.Divisor.IsPullback` carries the condition that no generic point of a component of `V` maps
into `Supp P`; `exists_isPullback_single_sum_primesOver` asserts that no generic point of a
component of `V` maps into `Supp P`, as part of asserting that `h^*P` is defined. The finite sum
is indexed by the `Finset` obtained from `IsWeaklySemistableWithReducedFibres.finite_primesOver`.
The local noetherianity and normality of `V` and `T` follow from the weak semistability of `h` and
are taken as instance arguments, as the pull-back predicate requires them.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.IsWeaklySemistableWithReducedFibres

open MMP.Mori

section Aux

variable {V T : Scheme.{u}}

/-- The support of a prime divisor is closed. -/
private theorem isClosed_support_aux (P : Mori.PrimeDivisor T) : IsClosed (P.support : Set T) := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
  exact isClosed_closure

/-- The generic point of a prime divisor lies on it. -/
private theorem genericPoint_mem_support_aux (P : Mori.PrimeDivisor T) :
    P.genericPoint ∈ (P.support : Set T) := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
  exact subset_closure rfl

/-- A prime divisor is not the whole space: its generic point has coheight one. -/
private theorem support_ne_univ_aux (P : Mori.PrimeDivisor T) : (P.support : Set T) ≠ Set.univ := by
  intro h
  have hmax : IsMax P.genericPoint := fun y _ => by
    refine specializes_iff_mem_closure.mpr ?_
    rw [← AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint, h]
    trivial
  have h0 := Order.coheight_eq_zero.mpr hmax
  rw [P.coheight_genericPoint] at h0
  exact one_ne_zero h0

/-- `1` is a local equation of a prime divisor on the complement of its support. -/
private theorem isLocalEquation_one_compl_support_aux [IsLocallyNoetherian T] [IsNormal T]
    (P : Mori.PrimeDivisor T) :
    Divisor.IsLocalEquation (Finsupp.single P 1 : Divisor T)
      ⟨(P.support : Set T)ᶜ, (isClosed_support_aux P).isOpen_compl⟩ 1 := by
  classical
  intro D hD
  obtain ⟨w, hwD, hwU⟩ := hD
  rw [PrimeDivisor.ord_one]
  show (Finsupp.single P (1 : ℤ)) D = 0
  rw [Finsupp.single_apply, if_neg]
  rintro rfl
  exact hwU hwD

/-- A prime divisor whose generic point lies on another prime divisor is that prime divisor. -/
private theorem eq_of_genericPoint_mem_support_aux {E P : Mori.PrimeDivisor T}
    (hE : E.genericPoint ∈ P.support) : E = P := by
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

/-- A dominant morphism from an irreducible scheme maps the generic point outside the support of
every divisor. -/
private theorem map_componentGenericPoint_notMem_supp_aux [IrreducibleSpace V] (f : V ⟶ T)
    [IsDominant f] (D : Divisor T) (Z : irreducibleComponents V) :
    f (componentGenericPoint V Z) ∉ D.supp := by
  intro hmem
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
  have hZ : (Z.1 : Set V) = Set.univ := by
    simpa only [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] using Z.2
  have hgen : IsGenericPoint (componentGenericPoint V Z) Set.univ := by
    have := isGenericPoint_componentGenericPoint V Z
    rwa [hZ] at this
  have hfgen : closure {f (componentGenericPoint V Z)} = Set.univ := by
    have := (hgen.image f.continuous).def
    rwa [Set.image_univ, f.denseRange.closure_range] at this
  refine support_ne_univ_aux E (Set.eq_univ_of_univ_subset ?_)
  rw [← hfgen]
  exact closure_minimal (Set.singleton_subset_iff.mpr hE) (isClosed_support_aux E)

/-- The generic point of a prime divisor lying over `P` maps to the generic point of `P`. -/
private theorem map_genericPoint_eq_of_mem_primesOver {h : V ⟶ T} {P : Mori.PrimeDivisor T}
    {E : Mori.PrimeDivisor V} (hE : E ∈ PrimeDivisor.primesOver h P) :
    h E.genericPoint = P.genericPoint := by
  have hE' : h '' (E.support : Set V) = P.support := hE
  have h1 : h E.genericPoint ∈ (P.support : Set T) := by
    rw [← hE']
    exact ⟨E.genericPoint, genericPoint_mem_support_aux E, rfl⟩
  have h2 : P.genericPoint ∈ h '' (E.support : Set V) := by
    rw [hE']
    exact genericPoint_mem_support_aux P
  obtain ⟨w, hw, hwη⟩ := h2
  have hw' : E.genericPoint ⤳ w := by
    rw [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact hw
  have h3 : h E.genericPoint ⤳ P.genericPoint := hwη ▸ hw'.map h.continuous
  have h4 : P.genericPoint ⤳ h E.genericPoint := by
    rw [specializes_iff_mem_closure,
      ← AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact h1
  exact (h3.antisymm h4).eq

/-- A prime divisor whose generic point maps into `P` lies over `P`: it is an irreducible closed
subset of `h⁻¹(P)` of codimension one, hence a component of `h⁻¹(P)`. -/
private theorem mem_primesOver_of_map_genericPoint_mem {k : Type u} [Field k]
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) (P : Mori.PrimeDivisor T)
    {E : Mori.PrimeDivisor V} (hE : h E.genericPoint ∈ (P.support : Set T)) :
    E ∈ PrimeDivisor.primesOver h P := by
  have hsub : (E.support : Set V) ⊆ h ⁻¹' (P.support : Set T) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact closure_minimal (Set.singleton_subset_iff.mpr hE)
      ((isClosed_support_aux P).preimage h.continuous)
  have hirr : IsIrreducible (E.support : Set V) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure_genericPoint]
    exact isIrreducible_singleton.closure
  obtain ⟨Z, hZmax, hEZ⟩ := exists_maximal_isIrreducible_superset hirr hsub
  have hZ : Z ∈ AlgebraicGeometry.PrimeDivisor.support '' PrimeDivisor.primesOver h P := by
    rw [hh.image_support_primesOver P]
    exact hZmax
  obtain ⟨Q, hQ, rfl⟩ := hZ
  have hmem : E.genericPoint ∈ Q.support := hEZ (genericPoint_mem_support_aux E)
  obtain rfl := eq_of_genericPoint_mem_support_aux hmem
  exact hQ

/-- Let `f : R → S` be a local homomorphism into a discrete valuation ring whose closed
fibre `S / f(𝔪_R) S` is a field, and `𝔪_R = (r)`. Then `f r` is a uniformizer of `S`. -/
private theorem irreducible_map_of_isField_quotient {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] [IsDiscreteValuationRing S] [IsLocalRing R] (f : R →+* S) {r : R}
    (hr : IsLocalRing.maximalIdeal R = Ideal.span {r})
    (hfield : IsField (S ⧸ Ideal.map f (IsLocalRing.maximalIdeal R))) : Irreducible (f r) := by
  have hmax : (Ideal.map f (IsLocalRing.maximalIdeal R)).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ hfield
  have h1 := IsLocalRing.eq_maximalIdeal hmax
  rw [hr, Ideal.map_span, Set.image_singleton] at h1
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr h1.symm

/-- If `r ∈ 𝒪_{T,t}` represents a rational function `φ` with `v_P(φ) = 1`, where `t` is the
generic point of `P`, then `r` generates the maximal ideal of `𝒪_{T,t}`. -/
private theorem maximalIdeal_eq_span_of_ord_eq_one [IsLocallyNoetherian T] [IsNormal T]
    (P : Mori.PrimeDivisor T) {t : T} (ht : t = P.genericPoint) {W : irreducibleComponents T}
    (hW : t ∈ W.1) (φ : (RationalFunctions T)ˣ) (hφ : P.ord φ = 1) {r : T.presheaf.stalk t}
    (hr : (stalkToRationalFunctions T hW).hom r = (φ : RationalFunctions T) W) :
    IsLocalRing.maximalIdeal (T.presheaf.stalk t) = Ideal.span {r} := by
  subst ht
  obtain rfl : W = P.component := eq_of_mem_irreducibleComponents hW P.genericPoint_mem_component
  haveI : IsDiscreteValuationRing (T.presheaf.stalk P.genericPoint) :=
    P.isDiscreteValuationRing_localRing
  have hval : P.valuation (P.toComponent.hom r) = WithZero.exp 1 := by
    have := P.valuation_component φ
    rw [← hr, hφ] at this
    exact this
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (T.presheaf.stalk P.genericPoint)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr0 hϖ
  have hn : P.valuation (P.toComponent.hom r) = WithZero.exp (n : ℤ) := by
    rw [hu, map_mul, map_mul, map_pow, map_pow, P.valuation_toComponent_of_isUnit u.isUnit,
      P.valuation_toComponent_of_irreducible hϖ, one_mul, ← WithZero.exp_nsmul]
    simp
  rw [hn] at hval
  have hn1 : n = 1 := by exact_mod_cast WithZero.exp_injective hval
  subst hn1
  have hirr : Irreducible r := by
    rw [hu, pow_one]
    exact (irreducible_units_mul u).mpr hϖ
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hirr

/-- **The coefficient of a prime divisor over `P` is one.** If `E` lies over `P` and `φ` is a local
equation of `P` near `h(η_E) = η_P`, then `v_E(h^*φ) = 1`: `𝒪_{V,η_E} / 𝔪_{T,η_P}` is the local
ring of the reduced fibre at the generic point of one of its components, hence a field. -/
private theorem ordUnit_pullbackComponent_eq_one {k : Type u} [Field k]
    [IsLocallyNoetherian V] [IsNormal V] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) (P : Mori.PrimeDivisor T)
    (E : Mori.PrimeDivisor V) (hEt : h E.genericPoint = P.genericPoint)
    (hvert : ¬ E.IsHorizontal h)
    (hB : ∀ Z : irreducibleComponents V,
      h (componentGenericPoint V Z) ∉ DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor T))
    {U : T.Opens} {φ : (RationalFunctions T)ˣ}
    (hφ : Divisor.IsLocalEquation (Finsupp.single P 1 : Divisor T) U φ)
    (hxU : h E.genericPoint ∈ U)
    (hE : (E.support ∩ h ⁻¹ᵁ U).Nonempty) :
    E.ordUnit (pullbackComponent h hB hφ E.component (E.map_componentGenericPoint_mem h hE)) = 1 := by
  classical
  have hsp : componentGenericPoint V E.component ⤳ E.genericPoint := E.specializes_genericPoint
  have hsp' : h (componentGenericPoint V E.component) ⤳ h E.genericPoint :=
    hsp.map h.continuous
  set W := pointComponent (h (componentGenericPoint V E.component)) with hWdef
  have hW : h (componentGenericPoint V E.component) ∈ W.1 := mem_pointComponent _
  have hWt : h E.genericPoint ∈ W.1 :=
    hsp'.mem_closed (isClosed_of_mem_irreducibleComponents _ W.2) hW
  have hZ : h (componentGenericPoint V E.component) ∈ U := E.map_componentGenericPoint_mem h hE
  obtain ⟨r, hr⟩ := exists_stalk_eq_of_forall_zero_le_ord hWt φ fun D hD => by
    rw [← hφ D ⟨_, hD, hxU⟩]
    show 0 ≤ (Finsupp.single P (1 : ℤ)) D
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  have hord : P.ord φ = 1 := by
    have := hφ P ⟨P.genericPoint, genericPoint_mem_support_aux P, hEt ▸ hxU⟩
    rw [← this]
    show (Finsupp.single P (1 : ℤ)) P = 1
    simp
  have hmax := maximalIdeal_eq_span_of_ord_eq_one P hEt hWt φ hord hr
  haveI : IsReduced (h.fiber (h E.genericPoint)) := hh.isReduced_fiber _
  have hcomp := hh.closure_asFiber_genericPoint_mem_irreducibleComponents E hvert
  have hfield := AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents _ _ hcomp
  have hfield' := (quotientStalkEquivFiberStalk h E.genericPoint).toMulEquiv.isField hfield
  haveI : IsDiscreteValuationRing (V.presheaf.stalk E.genericPoint) :=
    E.isDiscreteValuationRing_localRing
  have hirr : Irreducible ((h.stalkMap E.genericPoint).hom r) :=
    irreducible_map_of_isField_quotient (h.stalkMap E.genericPoint).hom hmax hfield'
  obtain ⟨a, ha⟩ := hφ.exists_unit_stalk hZ (hB E.component) hW
  have hay : (a : T.presheaf.stalk (h (componentGenericPoint V E.component))) =
      (T.presheaf.stalkSpecializes hsp').hom r := by
    refine stalkToRationalFunctions_injective hW ?_
    rw [ha, ← hr]
    change _ = (T.presheaf.stalkSpecializes hsp' ≫ T.presheaf.stalkSpecializes _).hom r
    rw [TopCat.Presheaf.stalkSpecializes_comp]
    rfl
  have hψ := pullbackComponent_eq hB hφ hZ hW a ha
  set ψ := pullbackComponent h hB hφ E.component (E.map_componentGenericPoint_mem h hE) with hψdef
  have hψval : (ψ : V.presheaf.stalk (componentGenericPoint V E.component)) =
      E.toComponent.hom ((h.stalkMap E.genericPoint).hom r) := by
    rw [hψ, Units.coe_map, hay]
    change (h.stalkMap _).hom ((T.presheaf.stalkSpecializes hsp').hom r) = _
    exact (Scheme.Hom.stalkSpecializes_stalkMap_apply h _ _ hsp r)
  have hv := E.valuation_eq_exp_ordUnit ψ
  rw [hψval, E.valuation_toComponent_of_irreducible hirr] at hv
  exact (WithZero.exp_injective hv).symm

end Aux

/-- If `h : V ⟶ T` is weakly semistable with respect to a divisor `DT` of `T` and `P` is a prime
divisor of `T`, then the pull-back `h^*P` is defined and is the reduced divisor `∑_{Q ∈ 𝒬_P} Q`,
the sum over the prime divisors `Q` of `V` with `h(Q) = P`. -/
@[mmp "lem_msp_components_over_prime"]
public theorem exists_isPullback_single_sum_primesOver {k : Type u} [Field k] {V T : Scheme.{u}}
    [IsLocallyNoetherian V] [IsNormal V] [IsLocallyNoetherian T] [IsNormal T]
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) (P : Mori.PrimeDivisor T) :
    ∃ hB : ∀ Z : irreducibleComponents V,
        h (componentGenericPoint V Z) ∉ DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor T),
      Divisor.IsPullback h (Finsupp.single P 1) hB
        (∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q 1) := by
  classical
  haveI : IsIntegral V := hh.isNormalVariety.1.toIsIntegral
  haveI := hh.surjective
  haveI : IsDominant h := inferInstance
  have hB : ∀ Z : irreducibleComponents V,
      h (componentGenericPoint V Z) ∉ DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor T) :=
    fun Z => map_componentGenericPoint_notMem_supp_aux h _ Z
  refine ⟨hB, Divisor.IsPullback.of_forall_exists fun E => ?_⟩
  have hcart := MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme
    hh.isSNCPair.isSmoothScheme P
  have hcoeff : DivisorWithCoeffs.coeff
      (∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q (1 : ℤ) : Divisor V) E =
        if E ∈ PrimeDivisor.primesOver h P then 1 else 0 := by
    show (∑ Q ∈ (hh.finite_primesOver P).toFinset, Finsupp.single Q (1 : ℤ)) E = _
    rw [Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Set.Finite.mem_toFinset]
  by_cases hE : h E.genericPoint ∈ (P.support : Set T)
  · have hEP : E ∈ PrimeDivisor.primesOver h P := mem_primesOver_of_map_genericPoint_mem hh P hE
    have hEt : h E.genericPoint = P.genericPoint := map_genericPoint_eq_of_mem_primesOver hEP
    have hvert : ¬ E.IsHorizontal h := by
      intro hd
      have himg : h '' (E.support : Set V) = P.support := hEP
      unfold PrimeDivisor.IsHorizontal at hd
      rw [himg] at hd
      refine support_ne_univ_aux P ?_
      rw [← (isClosed_support_aux P).closure_eq]
      exact hd.closure_eq
    obtain ⟨U, hxU, φ, hφ⟩ := hcart (h E.genericPoint)
    have hmem : (E.support ∩ h ⁻¹ᵁ U).Nonempty := (E.genericPoint_mem_iff _).mp hxU
    refine ⟨U, φ, hφ, hmem, ?_⟩
    rw [hcoeff, if_pos hEP]
    exact (ordUnit_pullbackComponent_eq_one hh P E hEt hvert hB hφ hxU hmem).symm
  · have hEP : E ∉ PrimeDivisor.primesOver h P := fun hEP =>
      hE (map_genericPoint_eq_of_mem_primesOver hEP ▸ genericPoint_mem_support_aux P)
    let U : T.Opens := ⟨(P.support : Set T)ᶜ, (isClosed_support_aux P).isOpen_compl⟩
    have hxU : h E.genericPoint ∈ U := hE
    have hφ : Divisor.IsLocalEquation (Finsupp.single P 1 : Divisor T) U 1 :=
      isLocalEquation_one_compl_support_aux P
    have hmem : (E.support ∩ h ⁻¹ᵁ U).Nonempty := (E.genericPoint_mem_iff _).mp hxU
    refine ⟨U, 1, hφ, hmem, ?_⟩
    rw [hcoeff, if_neg hEP]
    have hZ := E.map_componentGenericPoint_mem h hmem
    have hW := mem_pointComponent (h (componentGenericPoint V E.component))
    have h1 := pullbackComponent_eq hB hφ hZ hW 1 (by simp)
    rw [h1, map_one, PrimeDivisor.ordUnit_one]

end MMP.IsWeaklySemistableWithReducedFibres

end
