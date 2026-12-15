module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearDivisor
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearStrictTransform
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.TransportRestriction
public import MMP.AlgebraicGeometry.Cohomology.LongExactDimensionBounds

/-!
# Agreement near a prime divisor transports restricted sections

Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be birational contractions over a common base such that `ψ'`
agrees with `ψ` near a prime divisor `S` of `X`, and let `T = ψ_* S`, `T' = ψ'_* S` be prime
divisors of `Z` and `Z'`, with their reduced structures and closed immersions `j : T ⟶ Z`,
`j' : T' ⟶ Z'`. For every divisor `D` on `X`, if `H⁰(T, j^* 𝒪_Z(ψ_* D)) ≠ 0` then
`H⁰(T', j'^* 𝒪_{Z'}(ψ'_* D)) ≠ 0`.

Agreement near `S` gives open subschemes `O ⊆ Z` containing `T` and `O' ⊆ Z'` containing `T'`,
and an isomorphism `ι : O ≅ O'` induced by `ψ' ∘ ψ⁻¹`. The isomorphism `ι` restricts to an
isomorphism `τ : T ≅ T'`, and `τ^*(j'^* 𝒪_{Z'}(ψ'_* D)) ≅ j^* 𝒪_Z(ψ_* D)`; as `τ` is an
isomorphism, `H⁰(T, τ^* ℳ') ≅ H⁰(T', ℳ')` for every `𝒪_{T'}`-module `ℳ'`.

## Main results

* `BCHM.RationalMap.AgreesNear.nontrivial_cohomologyOverField_zero_pullback_divisorialSheaf`:
  if `ψ'` agrees with `ψ` near `S` and `H⁰(T, j^* 𝒪_Z(ψ_* D)) ≠ 0`, then
  `H⁰(T', j'^* 𝒪_{Z'}(ψ'_* D)) ≠ 0`.

## Implementation notes

Agreement near `S` is `BCHM.RationalMap.AgreesNear ψ ψ' (Finsupp.single S 1)`, and
`T = ψ_* S`, `T' = ψ'_* S` are recorded by `ψ_* S = T` and `ψ'_* S = T'` as `ℝ`-divisors, with
`T`, `T'` prime divisors. The prime divisor `T` carries its reduced structure, the closed
subscheme of its ideal sheaf, and `j` is its closed immersion. The divisorial sheaf is
`Mori.Divisor.divisorialSheaf` and the pull-back of modules is
`AlgebraicGeometry.Scheme.Modules.pullback`. Cohomology `H⁰` is
`AlgebraicGeometry.cohomologyOverField`, over a field `k` through structure morphisms
`sZ : Z ⟶ Spec k`, `sZ' : Z' ⟶ Spec k`, and "`≠ 0`" is `Nontrivial`; nontriviality of `H⁰`
does not depend on the `k`-structure, so `sZ` and `sZ'` are arbitrary.

In [BCHM, §5], `ψ` and `ψ'` are log terminal models of normal varieties and `ψ_* D` is Cartier on
an open neighbourhood of `T`. The theorem
`nontrivial_cohomologyOverField_zero_pullback_divisorialSheaf` requires neither: `ψ`, `ψ'` are
birational contractions over an arbitrary base `U`, `D` is an arbitrary divisor, `X` is integral
and separated, and `Z`, `Z'` are integral, separated, locally Noetherian and normal.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap.AgreesNear

open MMP.Mori

/-- For an isomorphism `f : A ≅ B` of schemes, pull-back of `𝒪`-modules along `f` is push-forward
along the inverse. -/
private noncomputable def pullbackIsoPushforwardInv {A B : Scheme.{u}} (f : A ≅ B) :
    Scheme.Modules.pullback f.hom ≅ Scheme.Modules.pushforward f.inv := by
  let η : 𝟭 B.Modules ≅ Scheme.Modules.pushforward f.inv ⋙ Scheme.Modules.pushforward f.hom :=
    (Scheme.Modules.pushforwardId B).symm ≪≫
      Scheme.Modules.pushforwardCongr (f.inv_hom_id).symm ≪≫
      (Scheme.Modules.pushforwardComp f.inv f.hom).symm
  let ε : Scheme.Modules.pushforward f.hom ⋙ Scheme.Modules.pushforward f.inv ≅ 𝟭 A.Modules :=
    (Scheme.Modules.pushforwardComp f.hom f.inv) ≪≫
      Scheme.Modules.pushforwardCongr f.hom_inv_id ≪≫ Scheme.Modules.pushforwardId A
  haveI : (Scheme.Modules.pushforward f.inv).IsEquivalence :=
    Functor.IsEquivalence.mk' (Scheme.Modules.pushforward f.hom) η ε
  let e := (Scheme.Modules.pushforward f.inv).asEquivalence
  let iso : e.inverse ≅ Scheme.Modules.pushforward f.hom :=
    e.inverse.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft e.inverse η ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso _ ≪≫
      Functor.leftUnitor _
  exact Adjunction.leftAdjointUniq (Scheme.Modules.pullbackPushforwardAdjunction f.hom)
    (Adjunction.ofNatIsoRight e.toAdjunction iso)

/-- Nontriviality of `H⁰` is nontriviality of the group of global sections. -/
private theorem nontrivial_cohomologyOverField_zero_iff {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (F : X.Modules) :
    Nontrivial (cohomologyOverField k f F 0) ↔ Nontrivial Γ(F, ⊤) := by
  exact (Equiv.nontrivial_congr
    (cohomologyOverFieldZeroIsoSections k f F).toLinearEquiv.toEquiv).trans Iff.rfl

/-- Nontriviality of global sections is invariant under isomorphism of modules. -/
private theorem nontrivial_sections_of_iso {X : Scheme.{u}} {F G : X.Modules} (e : F ≅ G)
    (h : Nontrivial Γ(F, ⊤)) : Nontrivial Γ(G, ⊤) := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨e.hom.app ⊤ a, e.hom.app ⊤ b, fun h => hab ?_⟩
  have h1 := congrArg (e.inv.app ⊤) h
  have h2 : ∀ x : Γ(F, ⊤), e.inv.app ⊤ (e.hom.app ⊤ x) = x := fun x => by
    exact congrArg (fun φ : F ⟶ F => φ.app ⊤ x) e.hom_inv_id
  rwa [h2, h2] at h1

/-- If the pull-back of a module along an isomorphism has a nonzero global section, so has the
module. -/
private theorem nontrivial_sections_of_pullback {A B : Scheme.{u}} (f : A ≅ B) (M : B.Modules)
    (h : Nontrivial Γ((Scheme.Modules.pullback f.hom).obj M, ⊤)) : Nontrivial Γ(M, ⊤) := by
  have h1 := nontrivial_sections_of_iso ((pullbackIsoPushforwardInv f).app M) h
  rw [Scheme.Modules.pushforward_obj_obj] at h1
  simpa using h1

/-- Restriction of an isomorphism of reduced closed subschemes along equalities of ideal
sheaves. -/
private theorem exists_iso_of_ideal_eq {Z Z' : Scheme.{u}} {O : Z.Opens} {O' : Z'.Opens}
    (ι : O.toScheme ≅ O'.toScheme) {I J : Z.IdealSheafData} {I' J' : Z'.IdealSheafData}
    (h : I = J) (h' : I' = J')
    (H : ∃ τ : I.subscheme ≅ I'.subscheme, ∃ (j : I.subscheme ⟶ O.toScheme)
        (j' : I'.subscheme ⟶ O'.toScheme),
        j ≫ O.ι = I.subschemeι ∧ j' ≫ O'.ι = I'.subschemeι ∧ τ.hom ≫ j' = j ≫ ι.hom) :
    ∃ τ : J.subscheme ≅ J'.subscheme, ∃ (j : J.subscheme ⟶ O.toScheme)
        (j' : J'.subscheme ⟶ O'.toScheme),
        j ≫ O.ι = J.subschemeι ∧ j' ≫ O'.ι = J'.subschemeι ∧ τ.hom ≫ j' = j ≫ ι.hom := by
  subst h h'
  exact H

/-- The ideal sheaf of a prime divisor is the vanishing ideal of its support. -/
private theorem vanishingIdeal_support_idealSheaf' {X : Scheme.{u}} (E : Mori.PrimeDivisor X) :
    Scheme.IdealSheafData.vanishingIdeal E.idealSheaf.support = E.idealSheaf := by
  have := E.integral
  exact (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme _ _ rfl).symm

/-- The reduced ideal sheaf of the support of the prime divisor `E` is the ideal sheaf of `E`. -/
private theorem suppIdeal_single_one {X : Scheme.{u}} (E : Mori.PrimeDivisor X) :
    DivisorWithCoeffs.suppIdeal (Finsupp.single E (1 : ℝ) : DivisorWithCoeffs ℝ X) =
      E.idealSheaf := by
  have h : DivisorWithCoeffs.supp (Finsupp.single E (1 : ℝ) : DivisorWithCoeffs ℝ X) =
      E.idealSheaf.support :=
    le_antisymm (DivisorWithCoeffs.supp_single_le E 1)
      (DivisorWithCoeffs.support_subset_supp (by simp [DivisorWithCoeffs.coeff_apply]))
  rw [DivisorWithCoeffs.suppIdeal, h, vanishingIdeal_support_idealSheaf']

/-- **Agreement transports restricted sections.** Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be
birational contractions over `U` such that `ψ'` agrees with `ψ` near a prime divisor `S` of `X`,
and let `T = ψ_* S` and `T' = ψ'_* S` be prime divisors, with closed immersions
`j : T ⟶ Z`, `j' : T' ⟶ Z'`. If `D` is a divisor on `X` with `H⁰(T, j^* 𝒪_Z(ψ_* D)) ≠ 0`, then
`H⁰(T', j'^* 𝒪_{Z'}(ψ'_* D)) ≠ 0`. -/
@[mmp "lem_bnv_plt_section_transport_section"]
public theorem nontrivial_cohomologyOverField_zero_pullback_divisorialSheaf
    {k : Type u} [Field k] {X Z Z' U : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    [IsIntegral Z] [Z.IsSeparated] [IsLocallyNoetherian Z] [IsNormal Z]
    [IsIntegral Z'] [Z'.IsSeparated] [IsLocallyNoetherian Z'] [IsNormal Z']
    {π : X ⟶ U} {πZ : Z ⟶ U} {πZ' : Z' ⟶ U}
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ' : X.RationalMap Z'}
    (hψ : IsBirationalContractionOver π πZ ψ) (hψ' : IsBirationalContractionOver π πZ' ψ')
    {S : Mori.PrimeDivisor X} (hagree : AgreesNear ψ ψ' (Finsupp.single S (1 : ℝ)))
    {T : Mori.PrimeDivisor Z} {T' : Mori.PrimeDivisor Z'}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    (hT' : Mori.RationalMap.transformDivisor ψ' (Finsupp.single S (1 : ℝ)) =
      Finsupp.single T' 1)
    (sZ : Z ⟶ Spec (.of k)) (sZ' : Z' ⟶ Spec (.of k)) {D : Divisor X}
    (hsec : Nontrivial (cohomologyOverField k (T.idealSheaf.subschemeι ≫ sZ)
      ((Scheme.Modules.pullback T.idealSheaf.subschemeι).obj
        (Divisor.divisorialSheaf (Mori.RationalMap.transformDivisor ψ D))) 0)) :
    Nontrivial (cohomologyOverField k (T'.idealSheaf.subschemeι ≫ sZ')
      ((Scheme.Modules.pullback T'.idealSheaf.subschemeι).obj
        (Divisor.divisorialSheaf (Mori.RationalMap.transformDivisor ψ' D))) 0) := by
  obtain ⟨χ, hχ, O, O', hOs, hO's, ι, hι⟩ := hagree
  obtain ⟨τ, j, j', hj, hj', hτ⟩ :=
    exists_iso_suppScheme_transformDivisor_of_comp_eq hψ hψ' hχ (Finsupp.single S (1 : ℝ))
      hOs hO's ι hι
  obtain ⟨τ, j, j', hj, hj', hτ⟩ := exists_iso_of_ideal_eq ι
    (J := T.idealSheaf) (J' := T'.idealSheaf)
    (by rw [DivisorWithCoeffs.suppIdeal, ← DivisorWithCoeffs.suppIdeal, hT]
        exact suppIdeal_single_one T)
    (by rw [DivisorWithCoeffs.suppIdeal, ← DivisorWithCoeffs.suppIdeal, hT']
        exact suppIdeal_single_one T')
    ⟨τ, j, j', hj, hj', hτ⟩
  obtain ⟨e⟩ := nonempty_pullback_divisorialSheaf_transformDivisor_iso_of_comp_eq hψ hψ' hχ ι hι
    T.idealSheaf.subschemeι T'.idealSheaf.subschemeι τ.hom j j' hj hj' hτ D
  rw [nontrivial_cohomologyOverField_zero_iff] at hsec ⊢
  exact nontrivial_sections_of_pullback τ _ (nontrivial_sections_of_iso e.symm hsec)

end MMP.BCHM.RationalMap.AgreesNear

end
