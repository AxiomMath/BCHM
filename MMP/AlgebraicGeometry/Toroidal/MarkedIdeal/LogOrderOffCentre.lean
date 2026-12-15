module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrderSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre

/-!
# Logarithmic order on a cobordant blow-up away from its centre

Let `B` be a scheme over a field `k` of characteristic zero, let `(W, D_W, f)` be a log smooth
`B`-scheme (`IsLogSmoothOver`), let `K ⊆ 𝒪_W` be an ideal sheaf and `d` a positive integer such
that `(K, d)` is a centre (`IsToroidalCentre`), and let `σ : W' → W` be the cobordant blow-up of
`W` along `J = K^{1/d}` (`IsCobordantBlowup`), with exceptional coordinate `s`. Then `W'` is a
`B`-scheme through `f ∘ σ` with boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`. Writing `W° = W ∖ V(K)`,
the blow-up restricts over `W°` to the projection `W° × 𝔾ₘ → W°`, a smooth morphism, and `s` is a
unit there. For an ideal sheaf `𝒳 ⊆ 𝒪_W`, write `𝒳𝒪_{W'}` for its pullback to `W'` and
`logord_{𝒳/B}` for its logarithmic order (`logOrder`). The logarithmic order does not change under
pullback away from the centre: for `w' ∈ W'` with `σ(w') ∉ V(K)`,
`logord_{𝒳𝒪_{W'}/B}(w') = logord_{𝒳/B}(σ(w'))`.

## Main results

* `IsCobordantBlowup.logOrder_comap_of_notMem_support`: for `σ(w') ∉ V(K)`,
  `logOrder (σ ≫ f) D_{W'} (𝒳.comap σ) w' = logOrder f D_W 𝒳 (σ w')`.

## Implementation notes

* The extension `𝒳𝒪_{W'}` is the pullback `𝒳.comap σ`, and the boundary `D_{W'}` is the radical of
  `D_W.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})`, as in `IsCobordantBlowup`. The
  action of `𝔾ₘ` on `W'` is over `Spec k` through `f ∘ σ` followed by `B → Spec k`.
* The hypothesis that `(K, d)` is a centre (`IsToroidalCentre`) makes `W'` log smooth
  (`IsCobordantBlowup.isLogSmoothOver`); this is what lets the logarithmic order on `W'` be
  computed on the open `σ⁻¹(W ∖ V(K))`, since the logarithmic derivative ideal is local under open
  immersions of log smooth schemes. The positivity `0 < d` (also `IsToroidalCentre.pos`) makes the
  blow-up trivial off `V(K)`. Coherence of `𝒳` is not needed.
* The hypothesis `[CharZero k]` is that of `IsLogSmoothOver.logOrder_comap_of_smooth`, the
  invariance of logarithmic orders under strict smooth pullback; Włodarczyk works over `ℂ`.

## References

* J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*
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

/-- **Logarithmic order away from the centre.** Let `(W, D_W, f)` be a log smooth `B`-scheme
and `σ : W' ⟶ W` the cobordant blow-up of `W` along a centre `K^{1/d}`, with exceptional
coordinate `s`, so that `W'` is a `B`-scheme through `σ ≫ f` with boundary
`D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`. Then for every ideal sheaf `𝒳` on `W` and every `w' ∈ W'` with
`σ(w') ∉ V(K)`, `logord_{𝒳𝒪_{W'}/B}(w') = logord_{𝒳/B}(σ(w'))`. -/
@[mmp "lem_tzn1_mk_log_order_off_center"]
public theorem IsCobordantBlowup.logOrder_comap_of_notMem_support {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hW : IsLogSmoothOver sB DB f DW) (hd : 0 < d)
    (hK : IsToroidalCentre sB DB f DW K d)
    (X : W.IdealSheafData) {w' : W'} (hw' : σ.base w' ∉ K.support) :
    logOrder (σ ≫ f) (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
      (X.comap σ) w' = logOrder f DW X (σ.base w') := by
  obtain ⟨e, he1, -, -, hb⟩ := hσ.exists_iso_pullback_off_support hd DW
  set Wo : W.Opens := K.support.compl with hWo
  have hwo : w' ∈ σ ⁻¹ᵁ Wo := hw'
  haveI : Smooth (pullback.fst (Wo.ι ≫ f ≫ sB)
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (smooth_spec_laurent_off k)
  haveI : Smooth ((σ ⁻¹ᵁ Wo).ι ≫ σ) := by
    rw [← morphismRestrict_ι, ← he1]
    infer_instance
  have hW' := hσ.isLogSmoothOver hW hK
  have h1 := hW'.logOrder_comap_of_smooth (σ ⁻¹ᵁ Wo).ι (X.comap σ) ⟨w', hwo⟩
  have h2 := hW.logOrder_comap_of_smooth ((σ ⁻¹ᵁ Wo).ι ≫ σ) X ⟨w', hwo⟩
  rw [hb, radical_radical_off, ← Scheme.IdealSheafData.comap_comp,
    ← Category.assoc] at h1
  rw [Category.assoc] at h2
  exact (h1.symm.trans h2)

end MMP

end
