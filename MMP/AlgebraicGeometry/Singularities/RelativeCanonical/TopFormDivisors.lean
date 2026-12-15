module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.Basic
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.Singularities.LocalGenerator
public import MMP.AlgebraicGeometry.Divisor.SmoothRDivisors
public import MMP.AlgebraicGeometry.Intersection.CartierRestriction
public import MMP.AlgebraicGeometry.Divisor.SmoothWeilCartier
import MMP.AlgebraicGeometry.Singularities.RelativeCanonical.FormOrders

/-!
# The relative canonical divisor compares divisors of top forms

Let `φ : Y ⟶ X` be a birational morphism of non-singular varieties of dimension `n` over a
field `k`, and `ω` a nonzero rational `n`-form on `X`. Then
`div_Y(φ^*ω) = φ^* div_X(ω) + K_{Y/X}`: near `y ∈ Y` with `x = φ(y)`, write `ω = h σ` with `σ` a
generator of `Ω^n_{X,x}`; then `φ^*σ = J τ` with `τ` a generator of `Ω^n_{Y,y}` and `J` the
Jacobian determinant of `φ` at `y`, a local equation of `K_{Y/X}`, so `φ^*ω = (φ^♯h) J τ`. More
generally, for a rational `m`-canonical form `ω = h σ^{⊗m}` with `m ∈ ℤ`, one has
`div_Y(φ^*ω) = φ^* div_X(ω) + m K_{Y/X}`.

## Main results

* `Intersection.IsRelativeCanonicalDivisor.divisorOfForm_pullbackRationalPluriForms`:
  `div_Y(φ^*ω) = φ^* div_X(ω) + m K_{Y/X}`, as Weil divisors on `Y`.

## Implementation notes

The divisor `div(ω)` of a rational form is the Weil divisor `Mori.divisorOfForm`, and the pull-back
of forms is `Mori.pullbackRationalPluriForms`, `Y` being a `k`-scheme through `φ ≫ s_X`. The
relative canonical divisor `K_{Y/X}` and the pull-back `φ^*D` are Cartier divisors on `Y`
(`Intersection.IsRelativeCanonicalDivisor`, `Intersection.IsPullback`). Accordingly `φ^* div_X(ω)`
is read as the Weil divisor of a pull-back `φ^*D` of a Cartier divisor `D` on `X` whose Weil
divisor is `div_X(ω)` (on the non-singular `X` a Cartier divisor with Weil divisor `div_X(ω)`
exists), and `div_Y(φ^*ω)` is compared with the Weil divisor of the Cartier divisor
`φ^*D + m K_{Y/X}` (`Intersection.IsWeilDivisorOfCartier`).

[Lazarsfeld2004] proves `div_Y(φ^*ω) = φ^* div_X(ω) + K_{Y/X}` for `m = 1` (where
`1 • K_{Y/X} = K_{Y/X}` by `one_zsmul`);
`Intersection.IsRelativeCanonicalDivisor.divisorOfForm_pullbackRationalPluriForms` holds for all
`m ∈ ℤ`. Properness of `φ` is not needed, since equality of Weil divisors on `Y` is local on `Y`.
The forms have degree `n = dim X`, and `X`, `Y` are taken locally Noetherian and quasi-compact, as
`Mori.divisorOfForm` requires; non-singular varieties are locally Noetherian and quasi-compact.

## References

* [R. Lazarsfeld, *Positivity in algebraic geometry II*][Lazarsfeld2004], §9.1.B
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Intersection

open MMP.Mori (Divisor RationalPluriForms divisorOfForm pullbackRationalPluriForms)

/-- **The relative canonical divisor compares divisors of forms** (Lazarsfeld §9.1.B). Let
`φ : Y ⟶ X` be a birational morphism of non-singular varieties of dimension `n` over `k`, `ω` a
nonzero rational `m`-canonical form on `X` (for `m = 1`, a rational `n`-form), `D` a Cartier
divisor on `X` with Weil divisor `div_X(ω)`, `D'` a pull-back of `D` along `φ` and
`K = K_{Y/X}`. Then `div_Y(φ^*ω) = [D'] + m[K]`, that is,
`div_Y(φ^*ω) = φ^* div_X(ω) + m K_{Y/X}`. -/
@[mmp "lem_ami_relative_canonical_forms"]
public theorem IsRelativeCanonicalDivisor.divisorOfForm_pullbackRationalPluriForms
    {k : Type u} [Field k] {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
    [MMP.Mori.IsVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    (hX : MMP.Mori.IsSmoothScheme sX) {φ : Y ⟶ X} [MMP.Mori.IsVariety k (φ ≫ sX)]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsDominant φ]
    (hY : MMP.Mori.IsSmoothScheme (φ ≫ sX)) (hφ : MMP.Mori.IsBirationalMorphism φ)
    {n : ℕ} (hn : topologicalKrullDim X = n) {m : ℤ} {ω : RationalPluriForms sX n m}
    (hω : ω ≠ 0)
    {D : X.CartierDivisor} (hD : IsWeilDivisorOfCartier D (divisorOfForm ω))
    {D' : Y.CartierDivisor} (hD' : IsPullback φ D D') {wD' : Divisor Y}
    (hwD' : IsWeilDivisorOfCartier D' wD')
    {K : Y.CartierDivisor} (hK : IsRelativeCanonicalDivisor sX φ K) {wK : Divisor Y}
    (hwK : IsWeilDivisorOfCartier K wK) :
    divisorOfForm (pullbackRationalPluriForms sX φ ω) = wD' + m • wK := by
  classical
  haveI : LocallyOfFiniteType sX := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType (φ ≫ sX) := AlgebraicGeometry.IsVariety.toLocallyOfFiniteType
  haveI : LocallyOfFinitePresentation sX :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : LocallyOfFinitePresentation (φ ≫ sX) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  haveI : Smooth sX := (MMP.Mori.isSmoothScheme_iff _).mp hX
  haveI : Smooth (φ ≫ sX) := (MMP.Mori.isSmoothScheme_iff _).mp hY
  haveI : IsIntegral X := AlgebraicGeometry.IsVariety.toIsIntegral sX
  haveI : IsIntegral Y := AlgebraicGeometry.IsVariety.toIsIntegral (φ ≫ sX)
  haveI : IsNormal X := isNormal_of_smooth_over_field sX
  haveI : IsNormal Y := isNormal_of_smooth_over_field (φ ≫ sX)
  have hnY : topologicalKrullDim Y = n :=
    (topologicalKrullDim_eq_of_isBirationalMorphism sX (φ ≫ sX) hφ).symm.trans hn
  obtain ⟨n', hn', hdiv⟩ := hK.exists_isDivisorOfHom sX hφ
  obtain rfl : n = n' := by exact_mod_cast hnY.symm.trans hn'
  have := smoothOfRelativeDimension_of_isVariety sX n hn
  have := smoothOfRelativeDimension_of_isVariety (φ ≫ sX) n hnY
  haveI : Stacks.Ample.IsInvertibleModule X (Scheme.Hom.relativeDifferentialForms sX (n : ℤ)) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms sX n
  haveI : Stacks.Ample.IsInvertibleModule Y
      (Scheme.Hom.relativeDifferentialForms (φ ≫ sX) (n : ℤ)) :=
    Stacks.Discriminant.isInvertible_relativeDifferentialForms (φ ≫ sX) n
  have hsmX : ∀ Γ : MMP.Mori.PrimeDivisor X, Γ.genericPoint ∈ MMP.Mori.smoothLocus sX :=
    fun Γ => by
      have h : MMP.Mori.smoothLocus sX = ⊤ := hX
      rw [h]
      trivial
  have hsmY : ∀ Γ : MMP.Mori.PrimeDivisor Y, Γ.genericPoint ∈ MMP.Mori.smoothLocus (φ ≫ sX) :=
    fun Γ => by
      have h : MMP.Mori.smoothLocus (φ ≫ sX) = ⊤ := hY
      rw [h]
      trivial
  have hlineX : letI := MMP.Mori.functionFieldAlgebra sX
      Module.finrank X.functionField (⋀[X.functionField]^n Ω[X.functionField⁄k]) = 1 :=
    MMP.Positivity.finrank_topForms_functionField_eq_one ⟨inferInstance, inferInstance⟩ hsmX hn
  have hlineY : letI := MMP.Mori.functionFieldAlgebra (φ ≫ sX)
      Module.finrank Y.functionField (⋀[Y.functionField]^n Ω[Y.functionField⁄k]) = 1 :=
    MMP.Positivity.finrank_topForms_functionField_eq_one ⟨inferInstance, inferInstance⟩ hsmY hnY
  have hntX : letI := MMP.Mori.functionFieldAlgebra sX
      Nontrivial (⋀[X.functionField]^n Ω[X.functionField⁄k]) := by
    letI := MMP.Mori.functionFieldAlgebra sX
    exact Module.nontrivial_of_finrank_pos (R := X.functionField) (by rw [hlineX]; exact one_pos)
  refine MMP.Mori.DivisorWithCoeffs.ext' fun E => ?_
  obtain ⟨V, hxV, s₀, g, d, hs₀, hd, hσg⟩ :=
    exists_isTrivializingGenerator_smul_eq_gen (sZ := sX) hntX (φ E.genericPoint)
  haveI : Nonempty V := ⟨⟨_, hxV⟩⟩
  obtain ⟨hd0, hordX⟩ := ordForm_eq_of_smul_eq_gen hs₀ hd hσg
  obtain ⟨U, hηU, r, hrloc, hpull⟩ :=
    ordForm_pullbackRationalPluriForms_eq_of_isDivisorOfHom hdiv hlineX hlineY hs₀ hd hσg E hxV
  letI := MMP.Mori.functionFieldAlgebra sX
  have hspanX := (finrank_eq_one_iff_of_nonzero _ hσg).mp hlineX
  let b := MMP.Mori.basisOfSpanSingleton hspanX hσg
  have hb : b () = formsOfSections (sZ := sX) V n g := MMP.Mori.basisOfSpanSingleton_apply _ _ _
  have hh0 := MMP.Mori.repr_ne_zero_of_ne_zero b (m := m) hω
  obtain ⟨N, hN1, hN2⟩ := (hwK E).eq_length hrloc
  have hKord : wK.coeff E =
      ((Ring.ord (Y.presheaf.stalk E.genericPoint)
        (Y.presheaf.germ U E.genericPoint hηU r)).toNat : ℤ) := by
    have h1 : Ring.ord (Y.presheaf.stalk E.genericPoint)
        (Y.presheaf.germ U E.genericPoint hηU r) = N := ord_eq_of_length_eq hN1
    rw [hN2, h1]
    simp
  haveI : IsRegularLocalRing (X.presheaf.stalk (φ E.genericPoint)) :=
    isRegularLocalRing_stalk_of_smooth_over_field sX _
  haveI : UniqueFactorizationMonoid (X.presheaf.stalk (φ E.genericPoint)) :=
    IsRegularLocalRing.uniqueFactorizationMonoid _
  obtain ⟨a, b', ⟨g₀, hg₀, hab⟩, ha', hb', g', hg', hab'⟩ := hD'.2 E.genericPoint
  have ha0 : a ≠ 0 := fun h0 => nonZeroDivisors.ne_zero ha' (by rw [h0, map_zero])
  have hb0 : b' ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hb' (by rw [h0, map_zero])
  have ha0' : φ.stalkMap E.genericPoint a ≠ 0 := nonZeroDivisors.ne_zero ha'
  have hb0' : φ.stalkMap E.genericPoint b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  set ψ : X.functionField := X.germToFunctionField V d ^ m *
    (MMP.Mori.ZTensorPower.basis b m).repr ω () with hψ
  have hψ0 : ψ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hd0) hh0
  have hord : ∀ (y : X) (hy : y ⤳ φ E.genericPoint), Order.coheight y = 1 →
      ((Ring.ord (X.presheaf.stalk y) (X.presheaf.stalkSpecializes hy a)).toNat : ℤ) -
        (Ring.ord (X.presheaf.stalk y) (X.presheaf.stalkSpecializes hy b')).toNat =
          X.ord ψ y := by
    intro y hy hy1
    have hPy : MMP.Mori.PrimeDivisor.genericPoint
        (AlgebraicGeometry.PrimeDivisor.ofCoheightOne y hy1 : MMP.Mori.PrimeDivisor X) = y :=
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne y hy1
    have hyV : y ∈ V := hy.mem_open V.isOpen hxV
    have hsa := MMP.Intersection.stalkSpecializes_ne_zero hy ha0
    have hsb := MMP.Intersection.stalkSpecializes_ne_zero hy hb0
    have e1 := IsWeilDivisorOfCartier.ord_sub_ord_eq_coeff hD hy1 (hg₀.stalkSpecializes hy)
      (mem_nonZeroDivisors_of_ne_zero hsa) (mem_nonZeroDivisors_of_ne_zero hsb)
      (hab.stalkSpecializes hy)
    refine e1.trans ((MMP.Mori.coeff_divisorOfForm ω _).trans ?_)
    rw [hordX _ (by rw [hPy]; exact hyV) ω hω b hb, hPy, hψ,
      Scheme.ord_mul (zpow_ne_zero _ hd0) hh0, MMP.Mori.ord_zpow _ hd0]
  obtain ⟨w, hw⟩ := exists_unit_mul_eq_mul_of_forall_ord_eq (φ E.genericPoint) ha0 hb0 hψ0 hord
  haveI : Ring.KrullDimLE 1
      (Y.presheaf.stalk (MMP.Intersection.primeDivisorSubvariety E).genericPoint) :=
    krullDimLE_of_coheight_le (by
      rw [show (MMP.Intersection.primeDivisorSubvariety E).genericPoint = E.genericPoint from rfl,
        E.coheight_genericPoint]
      simp)
  have hD'ord := MMP.Intersection.isOrderAlong_of_isFraction (V :=
    MMP.Intersection.primeDivisorSubvariety E) hg' ha' hb' hab'
  have hwD'c : wD'.coeff E =
      ((Ring.ord (Y.presheaf.stalk E.genericPoint)
        (φ.stalkMap E.genericPoint a)).toNat : ℤ) -
      (Ring.ord (Y.presheaf.stalk E.genericPoint) (φ.stalkMap E.genericPoint b')).toNat :=
    (hwD' E).unique hD'ord
  have hu := congrArg (functionFieldMap φ) hw
  rw [map_mul, map_mul, MMP.Mori.functionFieldMap_algebraMap_stalk φ E.genericPoint a,
    MMP.Mori.functionFieldMap_algebraMap_stalk φ E.genericPoint (w : X.presheaf.stalk _),
    MMP.Mori.functionFieldMap_algebraMap_stalk φ E.genericPoint b'] at hu
  have hinj : Function.Injective
      (algebraMap (Y.presheaf.stalk E.genericPoint) Y.functionField) :=
    IsFractionRing.injective _ _
  have hwu : IsUnit (φ.stalkMap E.genericPoint (w : X.presheaf.stalk _)) :=
    w.isUnit.map _
  have hna : algebraMap (Y.presheaf.stalk E.genericPoint) Y.functionField
      (φ.stalkMap E.genericPoint a) ≠ 0 := (map_ne_zero_iff _ hinj).mpr ha0'
  have hnb : algebraMap (Y.presheaf.stalk E.genericPoint) Y.functionField
      (φ.stalkMap E.genericPoint b') ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb0'
  have hnw : algebraMap (Y.presheaf.stalk E.genericPoint) Y.functionField
      (φ.stalkMap E.genericPoint (w : X.presheaf.stalk _)) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hwu.ne_zero
  have hnu : functionFieldMap φ ψ ≠ 0 := (map_ne_zero _).mpr hψ0
  have hord2 := congrArg (fun z => Y.ord z E.genericPoint) hu
  simp only [Scheme.ord_mul hna hnw, Scheme.ord_mul hnu hnb] at hord2
  rw [MMP.Mori.PrimeDivisor.ord_algebraMap_of_isUnit E hwu,
    Scheme.ord_algebraMap_stalk E.coheight_genericPoint ha0',
    Scheme.ord_algebraMap_stalk E.coheight_genericPoint hb0'] at hord2
  have hψord : Y.ord (functionFieldMap φ ψ) E.genericPoint =
      m * Y.ord (functionFieldMap φ (X.germToFunctionField V d)) E.genericPoint +
        Y.ord (functionFieldMap φ ((MMP.Mori.ZTensorPower.basis b m).repr ω ()))
          E.genericPoint := by
    rw [hψ, map_mul, map_zpow₀, Scheme.ord_mul (zpow_ne_zero _ ((map_ne_zero _).mpr hd0))
      ((map_ne_zero _).mpr hh0), MMP.Mori.ord_zpow _ ((map_ne_zero _).mpr hd0)]
  have hfin : wD'.coeff E = Y.ord (functionFieldMap φ ψ) E.genericPoint := by
    rw [hwD'c]
    simp only at hord2
    omega
  rw [MMP.Mori.coeff_divisorOfForm]
  change E.ordForm (pullbackRationalPluriForms sX φ ω) = wD'.coeff E + m * wK.coeff E
  rw [hpull ω hω b hb, hfin, hKord, hψord]
  ring

end MMP.Intersection
