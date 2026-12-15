module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.CartierMovingLemma
public import MMP.AlgebraicGeometry.Divisor.InvertibleSheafCartier
public import MMP.AlgebraicGeometry.Divisor.QuasiProjectiveCartierSupport
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalCurveNegativity

/-!
# A Cartier divisor of an invertible sheaf avoiding finitely many points

Let `U` be a normal quasi-projective variety over an infinite field `k`, `𝒩` an invertible
`𝒪_U`-module and `S ⊆ U` a finite set of points. Then `𝒩 ≅ 𝒪_U(N')` for a Cartier divisor `N'` on
`U` whose support `Supp N'` contains no point of `S`.

Write `𝒩 ≅ 𝒪_U(H)` for a Cartier divisor `H`. For an ample `L` and `n ≫ 0` the sheaves
`𝒩 ⊗ L^{⊗ n}` and `L^{⊗ n}` are globally generated, so, since a vector space over an infinite
field is not a finite union of proper subspaces, each has a global section vanishing at no point of
`S`. The divisors `A`, `B` of these two sections are effective Cartier divisors missing `S`, with
`𝒩 ≅ 𝒪_U(A - B)`, and `N'` is the Weil divisor of `A - B`.

## Main results

* `Mori.IsQuasiProjectiveVariety.exists_isCartier_divisorialSheaf_iso_notMem_supp`: the Cartier
  divisor `N'` with `𝒪_U(N') ≅ 𝒩` and `S ∩ Supp N' = ∅`.

## Implementation notes

[BCHM10] states this result over `ℂ`; here `k` is any infinite field, which is all the choice of
the sections uses. Local Noetherianity of `U`, which follows from `U` being a variety, is taken as
an instance argument, as the divisorial sheaf `Mori.Divisor.divisorialSheaf` requires it.

The moving lemma `Fourfold.exists_isEffective_nonempty_sheaf_iso_sub_disjoint` is stated for
projective varieties, but its argument only uses an ample invertible sheaf, so it is proved here
again for quasi-projective varieties.

## References

* [C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM10]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Mori.IsQuasiProjectiveVariety

attribute [local instance] AlgebraicGeometry.hasSheafifyAddCommGrpCat
  MMP.CartierDivisor.isInvertible_sheaf
  Stacks.SheafInternalHom.schemeMonoidalCategory

/-- **Moving a Cartier divisor off finitely many points** on a quasi-projective variety over an
infinite field: `𝒪(H) ≅ 𝒪(A - B)` for effective Cartier divisors `A`, `B` whose supports miss a
given finite set. -/
private theorem exists_isEffective_nonempty_sheaf_iso_sub_disjoint' {k : Type u} [Field k]
    [Infinite k] {Y : Scheme.{u}} {sY : Y ⟶ Spec (.of k)}
    (hY : AlgebraicGeometry.IsQuasiProjectiveVariety k sY)
    (H : Y.CartierDivisor) {S : Set Y} (hS : S.Finite) :
    ∃ A B : Y.CartierDivisor, MMP.Intersection.IsEffective A ∧ MMP.Intersection.IsEffective B ∧
      Nonempty (MMP.CartierDivisor.sheaf H ≅ MMP.CartierDivisor.sheaf (A - B)) ∧
      Disjoint S (MMP.Intersection.cartierSupport A) ∧
      Disjoint S (MMP.Intersection.cartierSupport B) := by
  have : IsIntegral Y := hY.toIsVariety.toIsIntegral
  obtain ⟨-, L, hLi, hLa⟩ := Stacks.HProjective.isQuasiProjective_of_isHQuasiProjective sY
    ((AlgebraicGeometry.isQuasiProjective_iff_isHQuasiProjective_of_isAffine sY).mp
      hY.isQuasiProjective)
  have hL : Stacks.Ample.IsAmple Y L :=
    Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine sY L hLa
  have hgen :=
    (Stacks.AmpleCharacterization.quasiSeparatedSpace_and_isGeneratedByGlobalSections_of_isAmple
      L hL).2
  obtain ⟨n₁, hn₁⟩ := hgen (MMP.CartierDivisor.sheaf H) inferInstance
    (Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule _)
  obtain ⟨n₂, hn₂⟩ := hgen (MMP.CartierDivisor.sheaf (0 : Y.CartierDivisor)) inferInstance
    (Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule _)
  set n := max n₁ n₂
  set P := Stacks.Ample.tensorPowModule Y L n
  have hS' : (insert (genericPoint Y) S).Finite := hS.insert _
  have : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 P :=
    InvertibleSheafGeneral.isInvertible_of_isInvertibleModule _
  have := Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj
    (MMP.CartierDivisor.sheaf H) P
  have := Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj
    (MMP.CartierDivisor.sheaf (0 : Y.CartierDivisor)) P
  obtain ⟨s₁, hs₁⟩ := MMP.Fourfold.exists_forall_mem_nvOpen_of_isGeneratedByGlobalSections sY
    _ (hn₁ n (le_max_left _ _)) hS'
  obtain ⟨s₂, hs₂⟩ := MMP.Fourfold.exists_forall_mem_nvOpen_of_isGeneratedByGlobalSections sY
    _ (hn₂ n (le_max_right _ _)) hS'
  obtain ⟨A, hA, ⟨eA⟩, hAs⟩ := MMP.Fourfold.exists_isEffective_nonempty_sheaf_iso_of_mem_nvOpen _ s₁
    (hs₁ _ (Set.mem_insert _ _))
  obtain ⟨B, hB, ⟨eB⟩, hBs⟩ := MMP.Fourfold.exists_isEffective_nonempty_sheaf_iso_of_mem_nvOpen _ s₂
    (hs₂ _ (Set.mem_insert _ _))
  obtain ⟨C, ⟨eC⟩⟩ := MMP.Fourfold.exists_nonempty_iso_cartierDivisor_sheaf P
  have h₁ : MMP.Intersection.LinearlyEquivalent (H + C) A :=
    MMP.CartierDivisor.linearlyEquivalent_of_sheaf_iso
      ((MMP.CartierDivisorSheaf.sheafMulIso H C).symm ≪≫
        MMP.CartierDivisorSheaf.tensorIso (Iso.refl _) eC.symm ≪≫
        ((Stacks.SheafInternalHom.tensorLeftIso Y.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y)
          (MMP.CartierDivisor.sheaf H)).app P).symm ≪≫
        eA.symm)
  have h₂ : MMP.Intersection.LinearlyEquivalent (0 + C) B :=
    MMP.CartierDivisor.linearlyEquivalent_of_sheaf_iso
      ((MMP.CartierDivisorSheaf.sheafMulIso 0 C).symm ≪≫
        MMP.CartierDivisorSheaf.tensorIso (Iso.refl _) eC.symm ≪≫
        ((Stacks.SheafInternalHom.tensorLeftIso Y.presheaf
          (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf Y)
            (MMP.CartierDivisor.sheaf (0 : Y.CartierDivisor))).app P).symm ≪≫
        eB.symm)
  have h : MMP.Intersection.LinearlyEquivalent H (A - B) := by
    unfold MMP.Intersection.LinearlyEquivalent
    convert (MMP.Intersection.principalSubgroup Y).sub_mem h₁ h₂ using 1
    abel
  refine ⟨A, B, hA, hB, (MMP.CartierDivisor.nonempty_sheaf_iso_iff H (A - B)).2 h, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x hx => hAs x (hs₁ x (Set.mem_insert_of_mem _ hx))
  · exact Set.disjoint_left.mpr fun x hx => hBs x (hs₂ x (Set.mem_insert_of_mem _ hx))

/-- **A Cartier divisor of an invertible sheaf avoiding finitely many points.** On a normal
quasi-projective variety `U` over an infinite field `k`, every invertible `𝒪_U`-module `𝒩` is
isomorphic to `𝒪_U(N')` for a Cartier divisor `N'` whose support misses a given finite set `S`
of points. -/
@[mmp "lem_bpr_invertible_divisor_avoiding_points"]
public theorem exists_isCartier_divisorialSheaf_iso_notMem_supp {k : Type u} [Field k]
    [Infinite k] {U : Scheme.{u}} {sU : U ⟶ Spec (.of k)} (hU : IsQuasiProjectiveVariety k sU)
    [IsLocallyNoetherian U] [IsNormal U] (𝒩 : U.Modules) [Stacks.Ample.IsInvertibleModule U 𝒩]
    {S : Set U} (hS : S.Finite) :
    ∃ N' : Divisor U, N'.IsCartier ∧ Nonempty (N'.divisorialSheaf ≅ 𝒩) ∧
      ∀ x ∈ S, x ∉ N'.supp := by
  have hU' : AlgebraicGeometry.IsQuasiProjectiveVariety k sU := hU
  have : IsIntegral U := hU'.toIsVariety.toIsIntegral
  have : CompactSpace U := @QuasiCompact.compactSpace_of_compactSpace _ _ sU
    hU'.toIsVariety.toQuasiCompact _
  have : IsNoetherian U := ⟨⟩
  obtain ⟨H, ⟨eH⟩⟩ := MMP.CartierDivisor.exists_nonempty_iso_sheaf 𝒩
  obtain ⟨A, B, hA, hB, ⟨e⟩, hAS, hBS⟩ :=
    exists_isEffective_nonempty_sheaf_iso_sub_disjoint' hU' H hS
  obtain ⟨w, hw⟩ := MMP.Intersection.exists_isWeilDivisorOfCartier (A - B)
  refine ⟨w, hw.isCartier, ?_, ?_⟩
  · obtain ⟨e'⟩ := hw.nonempty_sheaf_iso_divisorialSheaf
    exact ⟨e'.symm ≪≫ e.symm ≪≫ eH.symm⟩
  · intro x hx hxw
    rw [MMP.Mori.DivisorWithCoeffs.mem_supp_iff] at hxw
    obtain ⟨P, hP, hxP⟩ := hxw
    have hsub : P.support ⊆ MMP.Intersection.cartierSupport (A - B) := by
      by_contra h
      exact hP ((hw P).eq_zero_of_not_subset h)
    have hxA : x ∉ MMP.Intersection.cartierSupport A := fun h => Set.disjoint_left.mp hAS hx h
    have hxB : x ∉ MMP.Intersection.cartierSupport B := fun h => Set.disjoint_left.mp hBS hx h
    rw [MMP.Intersection.germ_cartierSupport_eq_zero_iff] at hxA hxB
    have : x ∉ MMP.Intersection.cartierSupport (A - B) := by
      rw [MMP.Intersection.germ_cartierSupport_eq_zero_iff, map_sub, hxA, hxB, sub_zero]
    exact this (hsub hxP)

end MMP.Mori.IsQuasiProjectiveVariety
