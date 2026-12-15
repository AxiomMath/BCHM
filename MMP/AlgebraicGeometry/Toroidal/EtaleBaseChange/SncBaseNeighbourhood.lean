module
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.SncDivisorPreimage

/-!
# Étale neighbourhoods of an SNC base

If `(B, D_B)` is an SNC base over a field `k` and `π : B₁ ⟶ B` is an étale morphism with `B₁`
affine and connected, then `(B₁, π⁻¹(D_B)_red)` is an SNC base.

## Main results

* `IsSNCBase.of_etale`: if `(B, D_B)` is an SNC base and `π : B₁ ⟶ B` is étale with `B₁`
  affine and connected, then `(B₁, π⁻¹(D_B)_red)` is an SNC base.

## Implementation notes

The reduced preimage `π⁻¹(D_B)_red` is `Mori.preimageDivisor π DB.supp`, the sum, with
coefficient one, of the irreducible components of `π⁻¹(Supp D_B)` that are prime divisors of
`B₁`. The structure morphism of `B₁` over `k` is `π ≫ sB`. In [AK00] the base field is `ℂ`;
`IsSNCBase.of_etale` is stated over an arbitrary field `k`, as `IsSNCBase` is.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

/-- A morphism that is smooth at every point is smooth. -/
private theorem smooth_of_isSmoothScheme_aux {X S : Scheme.{u}} {f : X ⟶ S}
    (h : Mori.IsSmoothScheme f) : Smooth f := by
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth)
    (fun U : {U : X.Opens // Smooth (U.ι ≫ f)} => U.1) ?_ fun U => U.2
  rw [← h, Mori.smoothLocus, sSup_eq_iSup']
  rfl

/-- **Étale neighbourhoods of an SNC base.** If `(B, D_B)` is an SNC base and `π : B₁ ⟶ B` is
étale with `B₁` affine and connected, then `(B₁, π⁻¹(D_B)_red)` is an SNC base over `k`, with
structure morphism `π ≫ sB`. -/
@[mmp "lem_tzn1_or_etale_base_snc"]
public theorem IsSNCBase.of_etale {k : Type u} [Field k] {B B₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCBase sB DB)
    (π : B₁ ⟶ B) [Etale π] [IsAffine B₁] [ConnectedSpace B₁] :
    IsSNCBase (π ≫ sB) (Mori.preimageDivisor π DB.supp) := by
  haveI : Smooth sB := smooth_of_isSmoothScheme_aux hB.isSmoothScheme
  haveI : Smooth (π ≫ sB) := inferInstance
  have hsnc := isSmoothScheme_and_isSNCDivisor_preimageDivisor_of_etale hB.isSmoothScheme
    hB.isSNCDivisor π
  haveI : AlgebraicGeometry.IsIntegral B₁ :=
    Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (π ≫ sB)
  haveI : IsAffineHom (π ≫ sB) := isAffineHom_of_isAffine _
  haveI : IsSeparated (π ≫ sB) := IsSeparated.of_isAffineHom _
  haveI : LocallyOfFinitePresentation (π ≫ sB) := inferInstance
  haveI : LocallyOfFiniteType (π ≫ sB) := inferInstance
  haveI : QuasiCompact (π ≫ sB) := instQuasiCompactOfIsAffineHom _
  haveI hvar : AlgebraicGeometry.IsVariety k (π ≫ sB) := {}
  have hqp : AlgebraicGeometry.IsQuasiProjective (π ≫ sB) :=
    (Stacks.HProjective.modulesIsQuasiProjective_iff_isQuasiProjective _).2
      (Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom _ inferInstance)
  exact ⟨⟨hvar, hsnc.1, hsnc.2⟩, ⟨hqp⟩⟩

end MMP
