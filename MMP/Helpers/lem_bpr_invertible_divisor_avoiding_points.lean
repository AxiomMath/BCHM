module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.DivisorialSheaf
public import MMP.AlgebraicGeometry.Divisor.CartierMovingLemma
public import MMP.AlgebraicGeometry.Divisor.InvertibleSheafCartier
public import MMP.AlgebraicGeometry.Divisor.QuasiProjectiveCartierSupport
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.PushforwardComparison
public import MMP.AlgebraicGeometry.Resolution.Surface.ExceptionalCurveNegativity

/-!
Helpers of card `lem_bpr_invertible_divisor_avoiding_points`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bpr_invertible_divisor_avoiding_points` is a card.
-/

@[expose] public section

namespace Helpers_lem_bpr_invertible_divisor_avoiding_points

universe u

open CategoryTheory AlgebraicGeometry
attribute [local instance] AlgebraicGeometry.hasSheafifyAddCommGrpCat

attribute [local instance] AlgebraicGeometry.hasSheafifyAddCommGrpCat
  MMP.CartierDivisor.isInvertible_sheaf
  Stacks.SheafInternalHom.schemeMonoidalCategory

/-- **Moving a Cartier divisor off finitely many points** on a quasi-projective variety over an
infinite field: `𝒪(H) ≅ 𝒪(A - B)` for effective Cartier divisors `A`, `B` whose supports miss a
given finite set. -/
theorem exists_isEffective_nonempty_sheaf_iso_sub_disjoint' {k : Type u} [Field k]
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

end Helpers_lem_bpr_invertible_divisor_avoiding_points
