module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.SemistableRootModel.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# The stalk of the eigensheaf `𝓕_1` at the generic point

Let `k` be a field, `X` an integral scheme over `k` through `s_X` with a rational `n`-form `Ω`
(`Mori.RationalPluriForms`), `T` a normal integral scheme locally of finite type over `k` through
`s_T` with a rational `n_T`-form `ω_T` whose divisor `div_T(ω_T)` (`Mori.divisorOfForm`) is
Cartier, and `V` a normal integral scheme with dominant morphisms `p : V ⟶ X` and `h : V ⟶ T`. Let
`K_{V/T} = div_V(p^* Ω) - h^* div_T(ω_T)` be the relative canonical divisor
(`Flips.relativeCanonicalDivisor`). For a natural number `b` let `μ_b = rootsOfUnity b k` be the
group of `b`-th roots of unity in `k`, and let `ĝ_V`, for `g ∈ μ_b`, be automorphisms of `V`. The
eigensheaf `𝓕_1` of the character `g ↦ g` of `μ_b` is the subsheaf of `h_* 𝒪_V(K_{V/T})` whose
sections over an open `U ⊆ T` are the sections `u` of `𝒪_V(K_{V/T})` over `h⁻¹(U)` with
`u ∘ ĝ_V = g u` for all `g ∈ μ_b`. As `V` is integral, all these sections are rational functions
`u ∈ k(V)` and the restriction maps are inclusions, and as `T` is irreducible the opens containing
the generic point `η_T` of `T` are exactly the non-empty opens. Hence `u ∈ k(V)` lies in the stalk
`(𝓕_1)_{η_T}` if and only if `u ∘ ĝ_V = g u` for all `g ∈ μ_b`, and either `u = 0` or there is a
non-empty open `U ⊆ T` with `ord_Q(u) + coeff_Q(K_{V/T}) ≥ 0` for every prime divisor `Q` of `V`
meeting `h⁻¹(U)`, where `ord_Q(u)` is the order of `u` along `Q` and `coeff_Q(K_{V/T})` is the
coefficient of `Q` in `K_{V/T}`.

## Main results

* `mem_stalk_eigensheaf_one_iff_ord_add_coeff_nonneg`: the description of the stalk of `𝓕_1` at
  `η_T` by orders of vanishing along prime divisors.

## Implementation notes

* The stalk is described inside `k(V)`: `u` lies in the stalk when its restriction to `h⁻¹(U)`
  lies in `Mori.Divisor.divisorialSubmodule` of `K_{V/T}` for some open `U ∋ η_T`, and
  `u ∘ ĝ_V = g u` for every `g`, the pull-back along `ĝ_V` being
  `AlgebraicGeometry.functionFieldMap` and `g ∈ k` acting through the `k`-structure `h ≫ s_T`.
* The equivalence uses nothing about a semistable root model (`Flips.IsSemistableRootModel`) beyond
  the integrality of `V` and `T` and the data defining `K_{V/T}`, so it is stated for arbitrary
  dominant `p` and `h` and an arbitrary family `ĝ_V` of automorphisms of `V`. For a semistable root
  model one takes `p = ρ ≫ π`, where `π : X̃ ⟶ X` is the normalization of `X` in
  `k(X)[t]/(t^b - φ)` for a unit `φ ∈ k(X)`, and `ρ : V ⟶ X̃` is the morphism of the model.
* The order `ord_Q(u)` is Mathlib's `AlgebraicGeometry.Scheme.ord` at the generic point of `Q`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace MMP.Flips

open MMP.Mori

/-- **The stalk of the eigensheaf `𝓕_1`.** Let `K_{V/T} = div_V(p^* Ω) - h^* div_T(ω_T)` be the
relative canonical divisor, `μ_b` the group of `b`-th roots of unity in `k`, and `ĝ_V` (`g ∈ μ_b`)
automorphisms of `V`. A rational function `u ∈ k(V)` lies in the stalk at the generic point `η_T`
of the eigensheaf `𝓕_1 ⊆ h_* 𝒪_V(K_{V/T})` (that is, `u` is a section of `𝒪_V(K_{V/T})` over
`h⁻¹(U)` for some open `U ∋ η_T`, and `u ∘ ĝ_V = g u` for all `g ∈ μ_b`) if and only if
`u ∘ ĝ_V = g u` for all `g ∈ μ_b`, and either `u = 0` or there is a non-empty open `U ⊆ T` such
that `ord_Q(u) + coeff_Q(K_{V/T}) ≥ 0` for every prime divisor `Q` of `V` meeting `h⁻¹(U)`. -/
@[mmp "lem_msp_eigen_rank_one_stalk"]
public theorem mem_stalk_eigensheaf_one_iff_ord_add_coeff_nonneg
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    {n nT : ℕ} {Ω : RationalPluriForms sX n 1}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {p : V ⟶ X} [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] {h : V ⟶ T} [IsDominant h]
    {b : ℕ} (gV : rootsOfUnity b k → (V ≅ V)) (u : V.functionField) :
    ((∃ U : T.Opens, genericPoint T ∈ U ∧
      (rationalFunctionsPresheaf V).map (homOfLE (le_top : h ⁻¹ᵁ U ≤ ⊤)).op
          ((rationalFunctionsPresheafTopEquiv V).symm
            ((rationalFunctionsEquivFunctionField V).symm u)) ∈
        (relativeCanonicalDivisor sX Ω ωT hωT p h).divisorialSubmodule (h ⁻¹ᵁ U)) ∧
      ∀ g : rootsOfUnity b k,
        functionFieldMap (gV g).hom u =
          (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
            ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((g : kˣ) : k))) * u) ↔
      (∀ g : rootsOfUnity b k,
        functionFieldMap (gV g).hom u =
          (V.presheaf.germ ⊤ (genericPoint V) trivial).hom
            ((h ≫ sT).appTop.hom ((Scheme.ΓSpecIso (.of k)).inv.hom ((g : kˣ) : k))) * u) ∧
      (u = 0 ∨ ∃ U : T.Opens, (U : Set T).Nonempty ∧
        ∀ Q : Mori.PrimeDivisor V, (Q.support ∩ (h ⁻¹ᵁ U : Set V)).Nonempty →
          0 ≤ V.ord u Q.genericPoint + (relativeCanonicalDivisor sX Ω ωT hωT p h).coeff Q) := by
  have key : ∀ U : T.Opens,
      (rationalFunctionsPresheaf V).map (homOfLE (le_top : h ⁻¹ᵁ U ≤ ⊤)).op
          ((rationalFunctionsPresheafTopEquiv V).symm
            ((rationalFunctionsEquivFunctionField V).symm u)) ∈
        (relativeCanonicalDivisor sX Ω ωT hωT p h).divisorialSubmodule (h ⁻¹ᵁ U) ↔
      ∀ Q : Mori.PrimeDivisor V, (Q.support ∩ (h ⁻¹ᵁ U : Set V)).Nonempty →
        u = 0 ∨ -(relativeCanonicalDivisor sX Ω ωT hωT p h).coeff Q ≤ V.ord u Q.genericPoint :=
    fun U => Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' _ _ u
  have hgen : ∀ U : T.Opens, (U : Set T).Nonempty → genericPoint T ∈ U := fun U hU => by
    obtain ⟨v, hv⟩ := hU
    exact ((genericPoint_spec T).mem_open_set_iff U.isOpen).2 ⟨v, Set.mem_univ _, hv⟩
  refine and_comm.trans (and_congr_right fun _ => ?_)
  constructor
  · rintro ⟨U, hU, hmem⟩
    by_cases hu : u = 0
    · exact Or.inl hu
    · refine Or.inr ⟨U, ⟨_, hU⟩, fun Q hQ => ?_⟩
      rcases (key U).1 hmem Q hQ with h0 | h0
      · exact absurd h0 hu
      · linarith
  · rintro (hu | ⟨U, hU, hQ⟩)
    · refine ⟨⊤, trivial, (key ⊤).2 fun Q _ => Or.inl hu⟩
    · refine ⟨U, hgen U hU, (key U).2 fun Q hQne => Or.inr ?_⟩
      linarith [hQ Q hQne]

end MMP.Flips

end
