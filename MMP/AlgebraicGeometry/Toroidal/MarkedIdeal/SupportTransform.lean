module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.AdmissibleCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ControlledTransform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Support
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SupportSubsetLogSupport
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.LogOrderOffCentre
public import MMP.AlgebraicGeometry.Resolution.BirationalTransformTriple

/-!
# Supports of marked ideals under one admissible cobordant blow-up

Let `k` be a field of characteristic zero, `B` a `k`-scheme with structure morphism
`s_B : B → Spec k` and divisor `D_B`, `(W, D_W, f)` a log smooth `B`-scheme (`IsLogSmoothOver`),
`(ℐ, a)` a marked ideal on `W` (`MarkedIdeal`), `K` an ideal sheaf on `W`, `d` a positive integer,
and `σ : W' → W` the cobordant blow-up (`IsCobordantBlowup`) of the toroidal centre `K^{1/d}`
(`IsToroidalCentre`), which is `a`-admissible for `ℐ` (`IsAdmissibleFor`). The blow-up `W'` carries
an action of `𝔾ₘ` over `Spec k` and an exceptional coordinate `s ∈ Γ(W', 𝒪_{W'})` with zero locus
`V(s)`; it is a `B`-scheme through `σ ≫ f`, with boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`.

For a scheme `X` over `B` with boundary `D_X` and a marked ideal `(𝒥, b)` on `X`, write
`supp(𝒥, b)` for the set of points of `X` at which the logarithmic order of `𝒥`, relative to the
structure morphism `X → B` and `D_X`, is at least `b` (`MarkedIdeal.logSupport`). Then the support
of the controlled transform `(ℐ', a) = (s^{-a} ℐ 𝒪_{W'}, a)` (`cobordantControlledTransform`) on
`W'` lies over the support of `(ℐ, a)` on `W`: `supp(ℐ', a) ⊆ σ⁻¹(supp(ℐ, a))`.

## Main results

* `IsCobordantBlowup.logSupport_cobordantControlledTransform_subset`: the controlled transform
  `(ℐ', a)` satisfies `supp(ℐ', a) ⊆ σ⁻¹(supp(ℐ, a))`.

## Implementation notes

* The boundary of `W'` is the radical of
  `D_W.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})`, and the action of `𝔾ₘ` on
  `W'` is over `Spec k` through `σ ≫ f ≫ s_B`.
* The marking `a` may be `0`: a marked ideal on `W` of marking `0` has support all of `W`, so the
  inclusion `supp(ℐ', a) ⊆ σ⁻¹(supp(ℐ, a))` holds for `a = 0` as well.

## References

* J. Włodarczyk, *Cobordant blow-ups*, [arXiv:2203.03090](https://arxiv.org/abs/2203.03090)
* D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, [arXiv:2003.03659](https://arxiv.org/abs/2003.03659)
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private theorem supportTransform_stalk_mono {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : X) : IdealSheafData.stalk I x ≤ IdealSheafData.stalk J x := by
  unfold IdealSheafData.stalk
  exact iSup_mono fun U ↦ iSup_mono fun hs ↦ Ideal.map_mono (h U)

private theorem supportTransform_logDerivativeIdeal_mono {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) (a : ℕ) {I I' : W.IdealSheafData} (h : I ≤ I') :
    logDerivativeIdeal f DW a I ≤ logDerivativeIdeal f DW a I' := by
  unfold logDerivativeIdeal
  refine sInf_le_sInf fun J hJ W₀ l hl hδ V g hg => hJ W₀ l hl hδ V g ?_
  exact (Scheme.IdealSheafData.le_def.1 (Scheme.IdealSheafData.comap_mono W₀.ι h) V) hg

private theorem supportTransform_logOrder_anti {W B : Scheme.{u}} (f : W ⟶ B)
    (DW : W.IdealSheafData) {I I' : W.IdealSheafData} (h : I ≤ I') (w : W) :
    logOrder f DW I' w ≤ logOrder f DW I w := by
  unfold logOrder
  refine le_iInf₂ fun a ha => iInf₂_le a ?_
  rw [eq_top_iff, ← ha]
  exact supportTransform_stalk_mono (supportTransform_logDerivativeIdeal_mono f DW a h) w

/-- **Supports under one admissible cobordant blow-up.** Let `(W, D_W, f)` be a log smooth
`B`-scheme, `(ℐ, a)` a marked ideal on `W`, and `σ : W' ⟶ W` the cobordant blow-up of a toroidal
centre `K^{1/d}` which is `a`-admissible for `ℐ`, with exceptional coordinate `s`; `W'` is a
`B`-scheme through `σ ≫ f` with boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`. Then the support of the
controlled transform `(s^{-a} ℐ 𝒪_{W'}, a)` lies in the preimage under `σ` of the support of
`(ℐ, a)`. -/
@[mmp "lem_tzn1_mk_support_transform"]
public theorem IsCobordantBlowup.logSupport_cobordantControlledTransform_subset {k : Type u}
    [Field k] [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hW : IsLogSmoothOver sB DB f DW)
    (hK : IsToroidalCentre sB DB f DW K d) {a : MarkedIdeal W}
    (ha : IsAdmissibleFor K d a.I a.m) :
    MarkedIdeal.logSupport (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
        ⟨cobordantControlledTransform σ s a.I a.m, a.m⟩ ⊆
      σ.base ⁻¹' a.logSupport f DW := by
  intro w' hw'
  show ((a.m : ℕ) : ℕ∞) ≤ logOrder f DW a.I (σ.base w')
  by_cases hwK : σ.base w' ∈ K.support
  · exact hK.support_subset_logSupport hW ha hwK
  · have h1 := hσ.logOrder_comap_of_notMem_support hW hK.pos hK a.I hwK
    have h2 := supportTransform_logOrder_anti (σ ≫ f)
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
      (Resolution.le_idealColon (a.I.comap σ)
        (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a.m}))) w'
    exact le_trans hw' (h2.trans h1.le)

end MMP

end
