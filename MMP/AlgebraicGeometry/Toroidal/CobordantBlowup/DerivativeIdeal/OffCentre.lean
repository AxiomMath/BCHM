module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothDerivativeIdeals
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth

/-!
# Derivative ideals on the cobordant blow-up away from the centre

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero
(`IsLogSmoothOver`), `J = K^{1/d}` a centre on it (`IsToroidalCentre`), and `σ : W' ⟶ W` the
cobordant blow-up of `W` along `J` with exceptional coordinate `s` (`IsCobordantBlowup`), a log
smooth `B`-scheme through `σ ≫ f` with boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`
(`IsCobordantBlowup.isLogSmoothOver`). Over `W° = W ∖ V(K)` the blow-up is the smooth projection
`W° × 𝔾ₘ → W°` and `s` is a unit, so on `W'° = σ⁻¹(W°)` the boundary of `W'` is the reduced
preimage of `D_W`. Consequently, for every ideal sheaf `ℐ ⊆ 𝒪_W` and every `i ≥ 0`, the ideals
`𝒟^{(≤ i)}_{W'/B}(ℐ 𝒪_{W'})` and `𝒟^{(≤ i)}_{W/B}(ℐ) 𝒪_{W'}` agree on `W'°`.

## Main results

* `IsCobordantBlowup.logDerivativeIdeal_comap_ι_off_support`: the derivative ideals
  `𝒟^{(≤ i)}_{W'/B}(ℐ 𝒪_{W'})` and `𝒟^{(≤ i)}_{W/B}(ℐ) 𝒪_{W'}` have the same restriction to
  `σ⁻¹(W ∖ V(K))`.

## Implementation notes

* `W ∖ V(K)` is the open `K.support.compl`, and the restriction of an ideal sheaf to the open
  `W'° = σ⁻¹(W ∖ V(K))` is its pullback along the open immersion `W'°.ι`.
* `ℐ 𝒪_{W'}` is the scheme-theoretic preimage `ℐ.comap σ`, and the boundary of `W'` is the
  radical of `D_W.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})`, as in
  `IsCobordantBlowup`.
* The hypothesis `hK : IsToroidalCentre sB DB f DW K d` makes `W'` log smooth
  (`IsCobordantBlowup.isLogSmoothOver`), so the derivative ideals of `W'` can be computed on the
  open `W'°`. The hypothesis `hd : 0 < d`, under which the blow-up is trivial off `V(K)`, is
  stated separately, although it follows from `hK` by `IsToroidalCentre.pos`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185][ATW19]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private theorem smooth_laurent_off (k : Type u) [Field k] : Algebra.Smooth k k[T;T⁻¹] := by
  haveI : Algebra.Smooth k (MvPolynomial PUnit.{u+1} k) := inferInstance
  haveI : Algebra.Smooth k (Polynomial k) :=
    Algebra.Smooth.of_equiv (MvPolynomial.pUnitAlgEquiv k)
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) k[T;T⁻¹] := inferInstance
  haveI : Algebra.Smooth (Polynomial k) k[T;T⁻¹] :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial k)
  haveI : IsScalarTower k (Polynomial k) k[T;T⁻¹] := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    simp
  exact Algebra.Smooth.comp k (Polynomial k) k[T;T⁻¹]

private theorem smooth_spec_laurent_off (k : Type u) [Field k] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  haveI := smooth_laurent_off k
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact (RingHom.smooth_algebraMap (R := k) (S := k[T;T⁻¹])).2 this

private theorem radical_radical_off {X : Scheme.{u}} (J : X.IdealSheafData) :
    J.radical.radical = J.radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := J.radical),
    Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.vanishingIdeal_support]

/-- **Derivative ideals on the cobordant blow-up off the centre.** Let `(W, D_W, f)` be a log
smooth `B`-scheme over a field of characteristic zero, `K^{1/d}` a centre on it with `d > 0`, and
`σ : W' ⟶ W` the cobordant blow-up of `W` along `K^{1/d}` with exceptional coordinate `s`, a
`B`-scheme through `σ ≫ f` with boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`. Then for every ideal
sheaf `ℐ` on `W` and every `i`, `𝒟^{(≤ i)}_{W'/B}(ℐ 𝒪_{W'})` and `𝒟^{(≤ i)}_{W/B}(ℐ) 𝒪_{W'}` have
the same restriction to `σ⁻¹(W ∖ V(K))`. -/
@[mmp "lem_tzn1_cb_monomial_center_derivations_off_center"]
public theorem IsCobordantBlowup.logDerivativeIdeal_comap_ι_off_support {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hd : 0 < d) (hW : IsLogSmoothOver sB DB f DW)
    (hK : IsToroidalCentre sB DB f DW K d) (I : W.IdealSheafData) (i : ℕ) :
    (logDerivativeIdeal (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical i
        (I.comap σ)).comap (σ ⁻¹ᵁ K.support.compl).ι =
      ((logDerivativeIdeal f DW i I).comap σ).comap (σ ⁻¹ᵁ K.support.compl).ι := by
  obtain ⟨e, he1, -, -, hb⟩ := hσ.exists_iso_pullback_off_support hd DW
  set Wo : W.Opens := K.support.compl with hWo
  haveI : Smooth (pullback.fst (Wo.ι ≫ f ≫ sB)
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (smooth_spec_laurent_off k)
  haveI : Smooth ((σ ⁻¹ᵁ Wo).ι ≫ σ) := by
    rw [← morphismRestrict_ι, ← he1]
    infer_instance
  have hW' := hσ.isLogSmoothOver hW hK
  have h1 := hW'.logDerivativeIdeal_comap_of_smooth (σ ⁻¹ᵁ Wo).ι (I.comap σ) i
  have h2 := hW.logDerivativeIdeal_comap_of_smooth ((σ ⁻¹ᵁ Wo).ι ≫ σ) I i
  rw [hb, radical_radical_off, ← Scheme.IdealSheafData.comap_comp,
    ← Category.assoc] at h1
  rw [← h1, ← Scheme.IdealSheafData.comap_comp, ← h2]

end MMP

end
