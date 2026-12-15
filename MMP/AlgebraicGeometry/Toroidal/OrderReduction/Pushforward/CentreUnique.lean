module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforward
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Defs
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.SmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ChartGeneratorsAux
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.HypersurfaceLifting
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp

/-!
# Sections of a pushforward of a centre

Let `(W, D_W, f)` be a log smooth `B`-scheme, `H ⊆ W` a `B`-submanifold of codimension `1`
(`IsSubmanifoldOverBase`) and `(K, d)` a pushforward to `W` of a pair `(K_H, d)` on `H`
(`IsCentrePushforward`). Let `U ⊆ W` be open, `h ∈ 𝒪(U)` a generator of `𝓘_H` on `U`, and `∂` a
logarithmic derivation of `U` relative to `B` with `∂ h = 1`. Then for every `e ≥ 0` the sections
of `J_e(K, d)` on `U` (`weightedSectionIdeal`) are exactly the `g ∈ 𝒪_U` such that
`(∂^i g)|_{H ∩ U} ∈ J_{e-i}(K_H, d)` for `0 ≤ i < e`. In particular the ideals `J_e(K, d)` of a
pushforward are determined by `(K_H, d)` near `H`.

## Main results

* `IsCentrePushforward.mem_comap_weightedSectionIdeal_iff`: description of the sections of
  `J_e(K, d)` over the affine opens of `U` through a transversal derivation `∂`.

## Implementation notes

* The open `U` is the open subscheme `U.toScheme` with open immersion `U.ι`; the generator `h` is
  a global section of `U.toScheme`, and `𝓘_H|_U = h 𝒪_U` is
  `H.comap U.ι = Scheme.IdealSheafData.ofIdealTop (Ideal.span {h})`.
* A section of `𝒟_{W/B}` over `U` is, as in `IsLogDerivation`, a derivation of `𝒪_U` relative to
  `U.ι ≫ f` that is logarithmic along `D_W.comap U.ι`; `∂^i` is the `i`-fold iterate of its action
  on the sections over an affine open `V` of `U`.
* `H ∩ U` is the open `H.subschemeι ⁻¹ᵁ U` of `H.subscheme`, the restriction of sections of `𝒪_U`
  to it is along the closed immersion `H.subschemeι ∣_ U`, and `J_{e-i}(K_H, d)` is restricted to
  it along its open immersion. The preimage of an affine open under this closed immersion is
  affine, so membership is tested in the sections over an affine open.
* Abramovich, Temkin and Włodarczyk state the result for `e ≥ 1`. For `e = 0` both sides are
  everything, since `J_0(K, d) = 𝒪_W`, so the result is stated for all `e : ℕ`.
* The hypothesis that `(K_H, d)` is a centre on `H` is not needed: the proof only uses that
  `(K, d)` is a centre on `W` and the two defining properties of a pushforward.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field is any field of
  characteristic zero, which the description of the sections of a centre through derivations
  requires.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §4
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace PushforwardUniqueAux

/-- A section over an affine open `V` restricts into the pullback of an ideal sheaf `I` along a
closed immersion `T` exactly when it lies in `I(V)` modulo the kernel of `T`. -/
private theorem mem_comap_ideal_iff {Z Y : Scheme.{u}} (T : Z ⟶ Y) [IsClosedImmersion T]
    (I : Y.IdealSheafData) (V : Y.affineOpens) (x : Γ(Y, V.1)) :
    T.app V.1 x ∈ (I.comap T).ideal ⟨T ⁻¹ᵁ V.1, V.2.preimage T⟩ ↔
      x ∈ I.ideal V ⊔ T.ker.ideal V := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isAffineOpen I T V _ le_rfl, ← Scheme.Hom.app_eq_appLE,
    Scheme.Hom.ker_apply, Ideal.mem_map_iff_of_surjective _
      (Scheme.Hom.app_surjective T V.1 V.2)]
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine Submodule.mem_sup.2 ⟨y, hy, x - y, ?_, by ring⟩
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.2 hxy.symm
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨y, hy, ?_⟩
    rw [map_add, RingHom.mem_ker.1 hz, add_zero]

/-- The kernel of the restriction of a closed immersion to an open of the target is the
restriction of its kernel. -/
private theorem ker_morphismRestrict_subschemeι {W : Scheme.{u}} (H : W.IdealSheafData)
    (U : W.Opens) : (H.subschemeι ∣_ U).ker = H.comap U.ι := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ _ _ _
      (isPullback_morphismRestrict H.subschemeι U),
    Scheme.IdealSheafData.ker_subschemeι]

end PushforwardUniqueAux

/-- **Sections of a pushforward.** Let `H` be a `B`-submanifold of codimension `1` of a log smooth
`B`-scheme `(W, D_W, f)` over a field of characteristic zero, and `(K, d)` a pushforward to `W` of
`(K_H, d)`. Let `U ⊆ W` be open, `h ∈ 𝒪(U)` with `𝓘_H|_U = h 𝒪_U`, and `∂` a logarithmic
derivation of `U` relative to `B` with `∂ h = 1`. Then for every `e`, a section `g` of `𝒪_U` over
an affine open `V ⊆ U` lies in `J_e(K, d)` if and only if `(∂^i g)|_{H ∩ V} ∈ J_{e-i}(K_H, d)` for
all `0 ≤ i < e`. -/
@[mmp "lem_tzn1_al_pushforward_unique"]
public theorem IsCentrePushforward.mem_comap_weightedSectionIdeal_iff {k : Type u} [Field k]
    [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW H : W.IdealSheafData} {KH : H.subscheme.IdealSheafData} {K : W.IdealSheafData} {d : ℕ}
    (hW : IsLogSmoothOver sB DB f DW) (hH : IsSubmanifoldOverBase sB DB f DW H 1)
    (hP : IsCentrePushforward sB DB f DW H KH K d) (U : W.Opens) (h : Γ(U.toScheme, ⊤))
    (hh : H.comap U.ι = Scheme.IdealSheafData.ofIdealTop (Ideal.span {h}))
    (D : (PresheafOfModulesOfCommRing.unit U.toScheme.presheaf).Derivation (U.ι ≫ f).c)
    (hD : IsLogDerivation (DW.comap U.ι) D) (hDh : D.d (X := op ⊤) h = (1 : Γ(U.toScheme, ⊤)))
    (e : ℕ) (V : U.toScheme.affineOpens) (g : Γ(U.toScheme, V.1)) :
    g ∈ ((weightedSectionIdeal K d e).comap U.ι).ideal V ↔
      ∀ i < e, (H.subschemeι ∣_ U).app V.1 ((D.d (X := op V.1))^[i] g) ∈
        ((weightedSectionIdeal KH d (e - i : ℕ)).comap (H.subschemeι ⁻¹ᵁ U).ι).ideal
          ⟨(H.subschemeι ∣_ U) ⁻¹ᵁ V.1, V.2.preimage _⟩ := by
  have hd := hP.isToroidalCentre.pos
  have hrad : (DW.comap U.ι).radical = DW.comap U.ι :=
    Helpers_lem_tzn1_cb_monomial_center_derivations_chart_generators.radical_comap_eq
      hW.isReduced U.ι
  have hW' := hW.comp_of_smooth U.ι
  have hH' := hH.comap_of_smooth U.ι
  have hK' := hP.isToroidalCentre.comap_of_smooth U.ι
  have hD' : IsLogDerivation (DW.comap U.ι).radical D := by rwa [hrad]
  have hsm : ∀ n : ℤ, weightedSectionIdeal (K.comap U.ι) d n =
      (weightedSectionIdeal K d n).comap U.ι := fun n =>
    weightedSectionIdeal_comap_of_smooth U.ι K hd n
  have hHK' : H.comap U.ι ≤ weightedSectionIdeal (K.comap U.ι) d 1 := by
    rw [hsm]
    exact Scheme.IdealSheafData.comap_mono U.ι hP.le_weightedSectionIdeal_one
  have hcompI : ∀ n : ℕ, (weightedSectionIdeal KH d n).comap (H.subschemeι ⁻¹ᵁ U).ι =
      ((weightedSectionIdeal K d n).comap U.ι).comap (H.subschemeι ∣_ U) := by
    intro n
    rw [← hP.weightedSectionIdeal_comap,
      IsToroidalCentre.weightedSectionIdeal_comap_subschemeι hW hP.isToroidalCentre hH
        hP.le_weightedSectionIdeal_one, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]
  have hcompL : ∀ n : ℕ, weightedSectionIdeal ((K.comap U.ι).comap (H.comap U.ι).subschemeι) d n =
      ((weightedSectionIdeal K d n).comap U.ι).comap (H.comap U.ι).subschemeι := by
    intro n
    rw [IsToroidalCentre.weightedSectionIdeal_comap_subschemeι hW' hK' hH' hHK', hsm]
  have keyR : ∀ (n : ℕ) (x : Γ(U.toScheme, V.1)),
      (H.subschemeι ∣_ U).app V.1 x ∈
          ((weightedSectionIdeal KH d n).comap (H.subschemeι ⁻¹ᵁ U).ι).ideal
            ⟨(H.subschemeι ∣_ U) ⁻¹ᵁ V.1, V.2.preimage _⟩ ↔
        x ∈ ((weightedSectionIdeal K d n).comap U.ι).ideal V ⊔ (H.comap U.ι).ideal V := by
    intro n x
    rw [hcompI n, PushforwardUniqueAux.mem_comap_ideal_iff,
      PushforwardUniqueAux.ker_morphismRestrict_subschemeι]
  have keyL : ∀ (n : ℕ) (x : Γ(U.toScheme, V.1)),
      (H.comap U.ι).subschemeι.app V.1 x ∈
          (weightedSectionIdeal ((K.comap U.ι).comap (H.comap U.ι).subschemeι) d n).ideal
            ⟨(H.comap U.ι).subschemeι ⁻¹ᵁ V.1, V.2.preimage _⟩ ↔
        x ∈ ((weightedSectionIdeal K d n).comap U.ι).ideal V ⊔ (H.comap U.ι).ideal V := by
    intro n x
    rw [hcompL n, PushforwardUniqueAux.mem_comap_ideal_iff,
      Scheme.IdealSheafData.ker_subschemeι]
  constructor
  · intro hg i hi
    have h1 := LiftingAux.iterate_deriv_mem hW' hK' hD' V i (e : ℤ) g (by rwa [hsm])
    have e1 : (e : ℤ) - i = ((e - i : ℕ) : ℤ) := by omega
    rw [e1, hsm] at h1
    rw [keyR]
    exact Ideal.mem_sup_left h1
  · intro hg
    have := IsToroidalCentre.mem_weightedSectionIdeal_of_iterate_derivation_restrict_mem hW' hH' h
      hh D hD' hDh hK' hHK' e V g (fun i hi => (keyL _ _).2 ((keyR _ _).1 (hg i hi)))
    rwa [hsm] at this

end MMP

end
