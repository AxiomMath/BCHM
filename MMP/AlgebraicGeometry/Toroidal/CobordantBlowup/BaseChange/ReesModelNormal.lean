module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebra
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesVertexIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Exists
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.LogSmooth
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.Normal
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.DenseComplBoundary
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.BaseBoundary
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.ReesAlgebraFiniteType
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Centre

/-!
# The Rees-algebra model of a base-changed cobordant blow-up is normal and noetherian

Let `(W, D_W, f)` be a log smooth `B`-scheme with a centre `K^{1/d}` (`IsToroidalCentre`), let
`β : (B'', D'') ⟶ (B, D_B)` be a base modification and `(W'', D_{W''}, f'')`, `g : W'' ⟶ W`, the
base change of `(W, D_W, f)` along `β` (`IsNormalizedBaseChange`). Fix an affine open `U''` of
`W''`, let `A'' = A((K 𝒪_{W''})^{1/d})(U'')` be the Rees algebra of the centre `(K 𝒪_{W''}, d)`
over `U''` (`weightedReesAlgebra`) and `X_{U''} = Spec A'' ∖ V(A''_{>0} A'')` the complement of its
vertex (`weightedReesVertexIdeal`), with projection `σ_X : X_{U''} ⟶ U''`.

Then `X_{U''}` is normal and noetherian. Moreover, for any morphism `σ : W' ⟶ W` and any morphism
`ν_X : X_{U''} ⟶ P_{U''} = W' ×_W U''` with `pr_{W''} ∘ ν_X = σ_X`, the preimage under `ν_X` of
`P° ∩ P_{U''}`, where `P° = (f'' ∘ pr_{W''})⁻¹(B'' ∖ D'')`, is dense in `X_{U''}`.

The reason is that `X_{U''}`, with its projection, exceptional coordinate and grading action, is
the cobordant blow-up of the log smooth `B''`-scheme `U''` along `(K 𝒪_{U''})^{1/d}`, hence a log
smooth `B''`-scheme whose boundary contains the preimage of `D''`.

## Main results

* `IsToroidalCentre.isNormal_isNoetherian_dense_reesModel`: the complement `X_{U''}` of the vertex
  in `Spec A((K 𝒪_{W''})^{1/d})(U'')` is normal and noetherian, and the part of it over
  `B'' ∖ D''`, pulled back along any `ν_X` over `U''`, is dense.

## Implementation notes

* The opens `P_{U''}` and `P°` are opens of `pullback σ g`: the preimage of `U''` under the second
  projection, and the preimage of `B'' ∖ D''` under its composite with `f''`.
* Density of `ν_X⁻¹(P° ∩ P_{U''})` depends on `ν_X` only through `pr_{W''} ∘ ν_X = σ_X`, which
  makes it the preimage of `f''⁻¹(B'' ∖ D'')` under `σ_X`. So the statement holds for every such
  `ν_X` and every `σ : W' ⟶ W`; the cobordant blow-up structure of `σ` is not a hypothesis.
* The base field is an arbitrary algebraically closed field of characteristic `0`, as for
  `IsToroidalCentre.comap_of_isNormalizedBaseChange`; Włodarczyk works over `k = ℂ`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **The Rees-algebra model is normal, noetherian and generically biregular.** Let
`g : W'' ⟶ W`, `f'' : W'' ⟶ B''` be the base change of the log smooth `B`-scheme `(W, D_W, f)`
along a base modification `β : (B'', D'') ⟶ (B, D_B)`, and `K^{1/d}` a centre on `W`. For an affine
open `U''` of `W''`, let `A''` be the Rees algebra of `(K 𝒪_{W''})^{1/d}` over `U''` and
`X_{U''} = Spec A'' ∖ V(A''_{>0}A'')`, with projection `σ_X` to `U''`. Then `X_{U''}` is normal and
noetherian, and for every `σ : W' ⟶ W` and every `ν_X : X_{U''} ⟶ W' ×_W U''` with
`pr_{W''} ∘ ν_X = σ_X`, the preimage under `ν_X` of the part of `W' ×_W U''` over `B'' ∖ D''` is
dense in `X_{U''}`. -/
@[mmp "lem_tzn1_cb_blowup_base_change_rees_model_normal_dense"]
public theorem IsToroidalCentre.isNormal_isNoetherian_dense_reesModel {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {B W B'' W'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ}
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hK : IsToroidalCentre sB DB f DW K d)
    (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'') (U'' : W''.affineOpens) :
    let A := Algebra.adjoin Γ(W'', U'')
      (weightedReesAlgebra (K.comap g) d U'' : Set Γ(W'', U'')[T;T⁻¹])
    let X : (Spec (.of A)).Opens := ⟨((Spec (.of A)).zeroLocus (U := ⊤)
        ((Scheme.ΓSpecIso (.of A)).inv ''
          {x | ↑x ∈ weightedReesVertexIdeal (K.comap g) d U''}))ᶜ,
      (Scheme.zeroLocus_isClosed _ _).isOpen_compl⟩
    let σX : X.toScheme ⟶ U''.1.toScheme :=
      X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W'', U'') A)) ≫ U''.2.isoSpec.inv
    IsNormal X.toScheme ∧ IsNoetherian X.toScheme ∧
      ∀ {W' : Scheme.{u}} (σ : W' ⟶ W)
        (νX : X.toScheme ⟶ (pullback.snd σ g ⁻¹ᵁ U''.1).toScheme),
        νX ≫ (pullback.snd σ g ∣_ U''.1) = σX →
        Dense ((νX ⁻¹ᵁ ((pullback.snd σ g ⁻¹ᵁ U''.1).ι ⁻¹ᵁ
          ((pullback.snd σ g ≫ f'') ⁻¹ᵁ D''.supp.compl)) : X.toScheme.Opens) :
          Set X.toScheme) := by
  intro A X σX
  have hK'' := IsToroidalCentre.comap_of_isNormalizedBaseChange hK hW hβ hbc
  have hB'' := hβ.isSNCBase_source
  have hW'' := IsNormalizedBaseChange.isLogSmoothOver hbc hW hβ
  obtain ⟨Wt, σt, s, inst, hσ⟩ := hK''.exists_isCobordantBlowup hW''
  have hls := hσ.isLogSmoothOver hW'' hK''
  have hdt := hls.dense_compl_support
  have hbt := hls.preimage_supp_subset_support
  haveI : IsNormal Wt := hls.isNormal
  obtain ⟨j, hj, hrange, hcomm, -⟩ := hσ.exists_chart U''
  haveI := hj
  have hr : Set.range j = Set.range X.ι := by
    rw [Scheme.Opens.range_ι]
    exact (Scheme.Hom.coe_opensRange j).symm.trans hrange
  let e : (σt ⁻¹ᵁ U''.1).toScheme ≅ X.toScheme := IsOpenImmersion.isoOfRangeEq j X.ι hr
  have hfac : e.hom ≫ X.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac j X.ι hr
  have hι : X.ι = e.inv ≫ j := by rw [← hfac]; simp
  have h2 : j ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W'', U'') A)) ≫ U''.2.isoSpec.inv
      = σt ∣_ U''.1 := by
    rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hσX : σX = e.inv ≫ σt ∣_ U''.1 := by
    show X.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W'', U'') A)) ≫ U''.2.isoSpec.inv = _
    rw [hι, Category.assoc, h2]
  haveI : IsOpenImmersion (e.inv ≫ (σt ⁻¹ᵁ U''.1).ι) := inferInstance
  have hnorm : IsNormal X.toScheme :=
    AlgebraicGeometry.isNormal_of_isOpenImmersion (e.inv ≫ (σt ⁻¹ᵁ U''.1).ι)
  have hN : IsNoetherianRing A := by
    obtain ⟨Ar, hAr, -, -, hNr⟩ :=
      IsToroidalCentre.exists_fg_subalgebra_eq_weightedReesAlgebra hB'' hW'' hK'' U''
    have h : ((weightedReesAlgebra (K.comap g) d U'' : Submodule _ _) :
        Set Γ(W'', U'')[T;T⁻¹]) = (Ar : Set Γ(W'', U'')[T;T⁻¹]) := by
      rw [← hAr]; rfl
    have h' : A = Ar := by
      show Algebra.adjoin Γ(W'', U'') (weightedReesAlgebra (K.comap g) d U'' :
        Set Γ(W'', U'')[T;T⁻¹]) = Ar
      rw [h, Algebra.adjoin_eq]
    rw [h']
    exact hNr
  have hnoeth : IsNoetherian X.toScheme := by
    haveI : IsNoetherianRing A := hN
    haveI : IsLocallyNoetherian X.toScheme := inferInstance
    haveI : CompactSpace X.toScheme :=
      QuasiCompact.compactSpace_of_compactSpace X.ι
    exact ⟨⟩
  refine ⟨hnorm, hnoeth, ?_⟩
  intro W' σ νX hν
  have hsq : νX ≫ (pullback.snd σ g ⁻¹ᵁ U''.1).ι ≫ pullback.snd σ g = σX ≫ U''.1.ι := by
    rw [← morphismRestrict_ι, ← Category.assoc, hν]
  have hσX' : σX ≫ U''.1.ι = (e.inv ≫ (σt ⁻¹ᵁ U''.1).ι) ≫ σt := by
    rw [hσX, Category.assoc, morphismRestrict_ι, Category.assoc]
  have hkey : νX ≫ (pullback.snd σ g ⁻¹ᵁ U''.1).ι ≫ pullback.snd σ g ≫ f'' =
      (e.inv ≫ (σt ⁻¹ᵁ U''.1).ι) ≫ σt ≫ f'' := by
    have := congrArg (· ≫ f'') (hsq.trans hσX')
    simpa only [Category.assoc] using this
  refine Dense.mono ?_
    (hdt.preimage (e.inv ≫ (σt ⁻¹ᵁ U''.1).ι).isOpenEmbedding.isOpenMap)
  intro x hx
  have hx' : ((e.inv ≫ (σt ⁻¹ᵁ U''.1).ι) ≫ σt ≫ f'').base x ∉ (D''.supp : Set B'') :=
    fun h => hx (hbt h)
  rw [← hkey] at hx'
  exact hx'

end MMP
