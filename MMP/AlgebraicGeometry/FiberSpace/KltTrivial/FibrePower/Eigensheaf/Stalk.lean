module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Automorphism
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.RelativeCanonicalDivisor
public import MMP.AlgebraicGeometry.FiberSpace.KltTrivial.FibrePower.Eigensheaf.Defs
public import MMP.AlgebraicGeometry.FiberSpace.VerticalDivisor
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux

/-!
# The stalk of an eigensheaf of a fibre power by horizontal divisors

Let `k` be a field, let `b` and `s` be natural numbers, and let `μ_b` be the group of `b`-th roots
of unity in `k`. Let `X` and `T` be integral schemes over `k` with rational top forms `Ω` on `X`
and `ω_T` on `T`, such that the divisor `div_T(ω_T)` of `ω_T` is Cartier. Let `p : V ⟶ X` and
`h : V ⟶ T` be dominant morphisms from an integral scheme `V`, and for each `g ∈ μ_b` let `ĝ_V` be
an automorphism of `V` over `T`. Let `V^{(s)} = V ×_T ⋯ ×_T V` be the `s`-th fibre power of `h`,
with projections `pr_i : V^{(s)} → V`, structure morphism `h^{(s)} : V^{(s)} → T` and function
field `k(V^{(s)})`. For `g = (g_1, …, g_s) ∈ μ_b^s` let `ĝ^{(s)}` be the automorphism of `V^{(s)}`
acting on the `i`-th factor as the automorphism of `V` attached to `g_i`, and let
`χ(g) = g_1 ⋯ g_s ∈ k`. Let `K_{V/T} = div_V(p^*Ω) - h^*div_T(ω_T)` be the relative canonical
divisor, where `div_V(p^*Ω)` is the divisor of the pull-back of `Ω` to `V`, and let
`K^{(s)} = Σ_i pr_i^*K_{V/T}` (`Flips.fibrePowerRelativeCanonicalDivisor`). We write `⌊K^{(s)}⌋`
for the round-down of `K^{(s)}`, obtained by taking the integral part of every coefficient, and
`𝒪_{V^{(s)}}(⌊K^{(s)}⌋)` for the sheaf whose sections over an open `W ⊆ V^{(s)}` are the rational
functions `u` with `u = 0` or `div(u) + ⌊K^{(s)}⌋ ≥ 0` on `W`, `div(u)` being the principal divisor
of `u`. The `s`-th eigensheaf `𝓕_s` (`Flips.fibrePowerEigensheaf`) has as sections over an open
`U ⊆ T` the sections `u` of `𝒪_{V^{(s)}}(⌊K^{(s)}⌋)` over `(h^{(s)})⁻¹(U)` with
`u ∘ ĝ^{(s)} = χ(g) u` for every `g ∈ μ_b^s`. Assume that `V^{(s)}` is a Noetherian normal integral
scheme and that `h^{(s)}` is dominant.

Then a rational function `u ∈ k(V^{(s)})` lies in the stalk of `𝓕_s` at the generic point `η_T`
of `T` (that is, `u ∈ 𝓕_s(U)` for some open `U ∋ η_T`) if and only if `u ∘ ĝ^{(s)} = χ(g) u` for
every `g ∈ μ_b^s`, and either `u = 0` or `ord_Q(u) + coeff_Q(K^{(s)}) ≥ 0` for every prime divisor
`Q` of `V^{(s)}` horizontal over `T`, that is, with `h^{(s)}(Q)` dense in `T`. Here `ord_Q(u)` is
the order of vanishing of `u` along `Q` and `coeff_Q(K^{(s)})` is the coefficient of `Q` in
`K^{(s)}`.

## Main results

* `Flips.mem_stalk_fibrePowerEigensheaf_iff_ord_add_coeff_nonneg`: the description of the stalk
  of `𝓕_s` at `η_T` by orders of vanishing along horizontal prime divisors.

## Implementation notes

* The fibre power is `CategoryTheory.Limits.widePullback T (fun _ : Fin s => V) (fun _ => h)`, with
  `h^{(s)} = CategoryTheory.Limits.WidePullback.base` and `ĝ^{(s)} = Flips.widePullbackAut`.
* The stalk is described inside `k(V^{(s)})`: `u` lies in the stalk when its restriction to
  `(h^{(s)})⁻¹(U)` lies in `𝓕_s(U)` for some open `U ∋ η_T`. The pull-back `u ∘ ĝ^{(s)}` is
  `AlgebraicGeometry.functionFieldMap`, and `χ(g)` acts on `k(V^{(s)})` through the composite of
  `h^{(s)}` with the structure morphism `T ⟶ Spec k`.
* [Ambro2004] works over `ℂ`, with `V^{(s)}` a normal projective variety and `h^{(s)}` surjective;
  here `k` is an arbitrary field, `μ_b = rootsOfUnity b k`, and `V^{(s)}` is only assumed to be a
  Noetherian normal integral scheme with `h^{(s)}` dominant.
* Horizontality of `Q` is `Mori.PrimeDivisor.IsHorizontal`, and `ord_Q(u)` is Mathlib's
  `AlgebraicGeometry.Scheme.ord` at the generic point of `Q`, an integer compared with the rational
  coefficient of `K^{(s)}`.

## References

* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace MMP.Flips

open MMP.Mori

/-- On an integral scheme, the component-wise eigen-condition at components `Z'`, `Z` of an
endomorphism `f` is the eigen-condition on the function field. -/
private theorem eigen_component_iff {W : Scheme.{u}} [IsIntegral W] (f : W ⟶ W) [IsDominant f]
    (c : Γ(W, ⊤)) (u : W.functionField) (Z Z' : irreducibleComponents W)
    (e : f (componentGenericPoint W Z') = componentGenericPoint W Z) :
    ((f.stalkMap (componentGenericPoint W Z')).hom
        ((W.presheaf.stalkSpecializes (specializes_of_eq e)).hom
          ((rationalFunctionsEquivFunctionField W).symm u Z)) =
      (W.presheaf.germ ⊤ (componentGenericPoint W Z') trivial).hom c *
        (rationalFunctionsEquivFunctionField W).symm u Z') ↔
    functionFieldMap f u = (W.presheaf.germ ⊤ (genericPoint W) trivial).hom c * u := by
  have hinj : Function.Injective
      (algebraMap (W.presheaf.stalk (componentGenericPoint W Z')) W.functionField) :=
    IsFractionRing.injective _ _
  have hZ : ∀ Z : irreducibleComponents W,
      algebraMap (W.presheaf.stalk (componentGenericPoint W Z)) W.functionField
        ((rationalFunctionsEquivFunctionField W).symm u Z) = u := fun Z =>
    Helpers_lem_voc_sections_non_positive.stalkSpecializes_rationalFunctionsEquivFunctionField_symm
      Z u
  rw [← hinj.eq_iff, map_mul, hZ Z']
  have h1 : algebraMap (W.presheaf.stalk (componentGenericPoint W Z')) W.functionField
      ((f.stalkMap (componentGenericPoint W Z')).hom
        ((W.presheaf.stalkSpecializes (specializes_of_eq e)).hom
          ((rationalFunctionsEquivFunctionField W).symm u Z))) = functionFieldMap f u := by
    conv_rhs => rw [← hZ Z]
    rw [← MMP.Mori.algebraMap_stalkSpecializes (specializes_of_eq e)
      ((rationalFunctionsEquivFunctionField W).symm u Z)]
    exact (MMP.Mori.functionFieldMap_algebraMap_stalk f (componentGenericPoint W Z') _).symm
  have h2 : algebraMap (W.presheaf.stalk (componentGenericPoint W Z')) W.functionField
      ((W.presheaf.germ ⊤ (componentGenericPoint W Z') trivial).hom c) =
      (W.presheaf.germ ⊤ (genericPoint W) trivial).hom c :=
    by
    rw [← MMP.Mori.algebraMap_stalkSpecializes (genericPoint_specializes (componentGenericPoint W Z'))
      ((W.presheaf.germ ⊤ (componentGenericPoint W Z') trivial).hom c),
      ]
    erw [TopCat.Presheaf.germ_stalkSpecializes_apply]
    change (W.presheaf.stalkSpecializes (genericPoint_specializes (genericPoint W))).hom _ = _
    rw [TopCat.Presheaf.stalkSpecializes_refl]
    rfl
  rw [h1, h2]

/-- For a `ℚ`-divisor `K`, `ord_Q(u) + coeff_Q(K) ≥ 0` is `ord_Q(u) ≥ -coeff_Q(⌊K⌋)`. -/
private theorem coeff_conv {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    (K : QDivisor W) (u : W.functionField) (Q : MMP.Mori.PrimeDivisor W) :
    0 ≤ ((W.ord u Q.genericPoint : ℤ) : ℚ) + K.coeff Q ↔
      -(DivisorWithCoeffs.roundDown K).coeff Q ≤ W.ord u Q.genericPoint := by
  rw [DivisorWithCoeffs.coeff_roundDown, neg_le, Int.le_floor]
  push_cast
  constructor <;> intro h <;> linarith

/-- A non-zero rational function has `ord_Q(u) + coeff_Q(K) < 0` along finitely many prime
divisors only. -/
private theorem finite_not_nonneg {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
    [IsNormal W] [CompactSpace W] (K : QDivisor W) {u : W.functionField} (hu : u ≠ 0) :
    {Q : MMP.Mori.PrimeDivisor W | ¬ 0 ≤ ((W.ord u Q.genericPoint : ℤ) : ℚ) + K.coeff Q}.Finite := by
  let ψ : (RationalFunctions W)ˣ :=
    Units.map (rationalFunctionsEquivFunctionField W).symm.toRingHom.toMonoidHom (Units.mk0 u hu)
  have hψ : rationalFunctionsEquivFunctionField W (ψ : RationalFunctions W) = u := by
    simp [ψ]
  refine ((finite_ord_ne_zero ψ).union K.support.finite_toSet).subset ?_
  intro Q hQ
  by_contra hcon
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Finset.mem_coe,
    Finsupp.mem_support_iff] at hcon
  apply hQ
  have h1 : W.ord u Q.genericPoint = 0 := by
    rw [← hψ,
      ← Helpers_lem_voc_sections_non_positive.ord_eq_ord_rationalFunctionsEquivFunctionField']
    exact hcon.1
  have h2 : K.coeff Q = 0 := hcon.2
  rw [h1, h2]
  simp

/-- Removing from `T` the closures of the images of finitely many vertical prime divisors leaves an
open set containing the generic point and missing the images of these divisors. -/
private theorem exists_open_avoiding {W T : Scheme.{u}} [IsLocallyNoetherian W] [IrreducibleSpace T]
    (bs : W ⟶ T) (S : Set (MMP.Mori.PrimeDivisor W)) (hS : S.Finite)
    (hv : ∀ Q ∈ S, ¬ Q.IsHorizontal bs) :
    ∃ U : T.Opens, genericPoint T ∈ U ∧ ∀ Q ∈ S, ∀ x ∈ (Q.support : Set W), bs x ∉ U := by
  have hC : IsClosed (⋃ Q ∈ S, closure (bs '' (Q.support : Set W))) :=
    hS.isClosed_biUnion fun _ _ => isClosed_closure
  refine ⟨⟨(⋃ Q ∈ S, closure (bs '' (Q.support : Set W)))ᶜ, hC.isOpen_compl⟩, ?_, ?_⟩
  · intro hmem
    obtain ⟨Q, hQ, hη⟩ := Set.mem_iUnion₂.1 hmem
    apply hv Q hQ
    unfold MMP.Mori.PrimeDivisor.IsHorizontal
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec T).def]
    exact closure_minimal (Set.singleton_subset_iff.2 hη) isClosed_closure
  · intro Q hQ x hx hmem
    exact hmem (Set.mem_iUnion₂.2 ⟨Q, hQ, subset_closure ⟨x, hx, rfl⟩⟩)

/-- The stalk condition at the generic point of the base, in terms of horizontal prime
divisors. -/
private theorem stalk_core {W T : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [CompactSpace W] [IsIntegral T] (bs : W ⟶ T) (K : QDivisor W) (u : W.functionField) :
    (∃ U : T.Opens, genericPoint T ∈ U ∧ ∀ E : MMP.Mori.PrimeDivisor W,
        (E.support ∩ (bs ⁻¹ᵁ U : Set W)).Nonempty →
          u = 0 ∨ -(DivisorWithCoeffs.roundDown K).coeff E ≤ W.ord u E.genericPoint) ↔
      (u = 0 ∨ ∀ Q : MMP.Mori.PrimeDivisor W, Q.IsHorizontal bs →
        0 ≤ ((W.ord u Q.genericPoint : ℤ) : ℚ) + K.coeff Q) := by
  constructor
  · rintro ⟨U, hU, hA⟩
    by_cases hu : u = 0
    · exact Or.inl hu
    · refine Or.inr fun Q hQ => ?_
      obtain ⟨y, hyU, x, hx, rfl⟩ := hQ.inter_open_nonempty (U : Set T) U.isOpen ⟨_, hU⟩
      rcases hA Q ⟨x, hx, hyU⟩ with h0 | h0
      · exact absurd h0 hu
      · exact (coeff_conv K u Q).2 h0
  · rintro (hu | hQ)
    · exact ⟨⊤, trivial, fun E _ => Or.inl hu⟩
    · by_cases hu : u = 0
      · exact ⟨⊤, trivial, fun E _ => Or.inl hu⟩
      · obtain ⟨U, hU, hUQ⟩ := exists_open_avoiding bs _ (finite_not_nonneg K hu)
          (fun Q hQS hH => hQS (hQ Q hH))
        refine ⟨U, hU, fun E ⟨x, hxE, hxU⟩ => Or.inr ((coeff_conv K u E).1 ?_)⟩
        by_contra hn
        exact hUQ E hn x hxE hxU

/-- **The stalk of an eigensheaf of a fibre power by horizontal divisors.** Let `h : V ⟶ T` be a
dominant morphism of integral schemes over a field `k`, with automorphisms `ĝ_V` of `V` over `T`
for `g ∈ μ_b = rootsOfUnity b k`, and let `V^{(s)} = V ×_T ⋯ ×_T V` be a Noetherian normal integral
scheme dominating `T` through `h^{(s)}`, with automorphisms `ĝ^{(s)}` for `g ∈ μ_b^s`, relative
canonical divisor `K^{(s)}` and `s`-th eigensheaf `𝓕_s`. A rational function `u ∈ k(V^{(s)})` lies
in the stalk of `𝓕_s` at the generic point `η_T` of `T` (its restriction to `(h^{(s)})⁻¹(U)` lies
in `𝓕_s(U)` for some open `U ∋ η_T`) if and only if `u ∘ ĝ^{(s)} = χ(g) u` for all `g ∈ μ_b^s`,
where `χ(g) = g_1 ⋯ g_s`, and either `u = 0` or `ord_Q(u) + coeff_Q(K^{(s)}) ≥ 0` for every prime
divisor `Q` of `V^{(s)}` horizontal over `T` (with `h^{(s)}(Q)` dense in `T`), where `ord_Q` is the
order of vanishing along `Q` and `coeff_Q` the coefficient of `Q`. -/
@[mmp "lem_msp_power_rank_one_stalk"]
public theorem mem_stalk_fibrePowerEigensheaf_iff_ord_add_coeff_nonneg
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    {n nT : ℕ} {Ω : RationalPluriForms sX n 1}
    {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] {ωT : RationalPluriForms sT nT 1}
    (hωT : (divisorOfForm ωT).IsCartier)
    {V : Scheme.{u}} [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    {p : V ⟶ X} [IsDominant p] [LocallyOfFiniteType (p ≫ sX)] {h : V ⟶ T} [IsDominant h]
    [LocallyOfFinitePresentation h] {b : ℕ} (gV : rootsOfUnity b k → (V ≅ V))
    (hgV : ∀ g, (gV g).hom ≫ h = h) {s : ℕ}
    [IsIntegral (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsLocallyNoetherian (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [IsNormal (widePullback T (fun _ : Fin s => V) (fun _ => h))]
    [CompactSpace (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u})]
    [IsDominant (WidePullback.base (fun _ : Fin s => h))]
    (u : (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}).functionField) :
    (∃ U : T.Opens, genericPoint T ∈ U ∧
      (rationalFunctionsPresheaf _).map
          (homOfLE (le_top : WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U ≤ ⊤)).op
          ((rationalFunctionsPresheafTopEquiv _).symm
            ((rationalFunctionsEquivFunctionField _).symm u)) ∈
        fibrePowerEigensheaf sX Ω ωT hωT p h gV hgV s U) ↔
      (∀ g : Fin s → rootsOfUnity b k,
        functionFieldMap (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h)
            (fun i => gV (g i)) (fun i => hgV (g i))).hom u =
          ((widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.germ ⊤
              (genericPoint _) trivial).hom
            ((WidePullback.base (fun _ : Fin s => h) ≫ sT).appTop.hom
              ((Scheme.ΓSpecIso (.of k)).inv.hom (∏ i, ((g i : kˣ) : k)))) * u) ∧
      (u = 0 ∨ ∀ Q : MMP.Mori.PrimeDivisor (widePullback T (fun _ : Fin s => V) (fun _ => h)),
        Q.IsHorizontal (WidePullback.base (fun _ : Fin s => h)) →
          0 ≤ ((Scheme.ord u Q.genericPoint : ℤ) : ℚ) +
            (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s).coeff Q) := by
  have core := stalk_core (WidePullback.base (fun _ : Fin s => h))
    (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s) u
  have hη : ∀ U : T.Opens, genericPoint T ∈ U →
      ∀ Z : irreducibleComponents
        (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
      componentGenericPoint _ Z ∈ WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U := by
    intro U hU Z
    rw [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z]
    change WidePullback.base (fun _ : Fin s => h) (genericPoint _) ∈ U
    rwa [map_genericPoint_of_isDominant]
  let Z0 : irreducibleComponents
      (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}) :=
    ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; rfl⟩
  have key : ∀ U : T.Opens, genericPoint T ∈ U →
      ((rationalFunctionsPresheaf _).map
          (homOfLE (le_top : WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U ≤ ⊤)).op
          ((rationalFunctionsPresheafTopEquiv _).symm
            ((rationalFunctionsEquivFunctionField _).symm u)) ∈
        fibrePowerEigensheaf sX Ω ωT hωT p h gV hgV s U ↔
      ((∀ E : MMP.Mori.PrimeDivisor
          (widePullback T (fun _ : Fin s => V) (fun _ => h) : Scheme.{u}),
        (E.support ∩ (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U : Set _)).Nonempty →
          u = 0 ∨ -(DivisorWithCoeffs.roundDown
            (fibrePowerRelativeCanonicalDivisor sX Ω ωT hωT p h s)).coeff E ≤
              Scheme.ord u E.genericPoint) ∧
      (∀ g : Fin s → rootsOfUnity b k,
        functionFieldMap (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h)
            (fun i => gV (g i)) (fun i => hgV (g i))).hom u =
          ((widePullback T (fun _ : Fin s => V) (fun _ => h)).presheaf.germ ⊤
              (genericPoint _) trivial).hom
            ((WidePullback.base (fun _ : Fin s => h) ≫ sT).appTop.hom
              ((Scheme.ΓSpecIso (.of k)).inv.hom (∏ i, ((g i : kˣ) : k)))) * u))) := by
    intro U hU
    refine and_congr (Helpers_lem_voc_sections_non_positive.mem_divisorialSubmodule_iff' _
      (WidePullback.base (fun _ : Fin s => h) ⁻¹ᵁ U) u)
      ?_
    constructor
    · intro H g
      have e : (widePullbackAut (B := T) (Y := fun _ : Fin s => V) (fun _ => h)
          (fun i => gV (g i)) (fun i => hgV (g i))).hom (componentGenericPoint _ Z0) =
          componentGenericPoint _ Z0 := by
        rw [Helpers_lem_voc_sections_non_positive.componentGenericPoint_eq Z0]
        exact map_genericPoint_of_isDominant _
      exact (eigen_component_iff _ _ u Z0 Z0 e).1 (H g Z0 Z0 (hη U hU Z0) (hη U hU Z0) e)
    · intro H g Z' Z hZ' hZ e
      exact (eigen_component_iff _ _ u Z Z' e).2 (H g)
  constructor
  · rintro ⟨U, hU, hmem⟩
    obtain ⟨hA, hR⟩ := (key U hU).1 hmem
    exact ⟨hR, core.1 ⟨U, hU, hA⟩⟩
  · rintro ⟨hR, hc⟩
    obtain ⟨U, hU, hA⟩ := core.2 hc
    exact ⟨U, hU, (key U hU).2 ⟨hA, hR⟩⟩

end MMP.Flips

end
