module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Centre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.NormalizedPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.ReesModel
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.ReesChartIdentification
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.TorusAction
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.BaseChange.Boundary
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.SmoothPullback

/-!
# Cobordant blow-ups under base change

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)`, `J = K^{1/d}` a centre
on it (`IsToroidalCentre`) and `σ : W' ⟶ W` the cobordant blow-up of `W` along `J`
(`IsCobordantBlowup`), with exceptional coordinate `s`; it is a `B`-scheme through `f ∘ σ`, with
boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`. Let `β : (B'', D'') ⟶ (B, D_B)` be a base modification,
`(W'', D_{W''}, f'')` with `g : W'' ⟶ W` the base change of `(W, D_W, f)` along `β`, and
`(Y'', D_{Y''}, f_Y)` with `g' : Y'' ⟶ W'` the base change of `(W', D_{W'}, f ∘ σ)` along `β`
(`IsNormalizedBaseChange`). Then `Y''` is the cobordant blow-up of `W''` along the centre
`(K 𝒪_{W''}, d)` (`IsToroidalCentre.comap_of_isNormalizedBaseChange`): there is a morphism
`σ'' : Y'' ⟶ W''` over `W` and over `B''`, and an action of `𝔾ₘ` on `Y''` for which `g'` is
equivariant, such that `σ''` is the cobordant blow-up of `W''` along `(K 𝒪_{W''})^{1/d}` with
exceptional coordinate `g'^* s`, and the boundary `D_{Y''}` is `(σ''⁻¹(D_{W''}) ∪ V(g'^* s))_red`.

## Main results

* `IsCobordantBlowup.of_isNormalizedBaseChange`: the base change along a base modification of the
  cobordant blow-up of `W` along `K^{1/d}` is the cobordant blow-up of the base change `W''` along
  `(K 𝒪_{W''})^{1/d}`, equivariantly, compatibly with the exceptional coordinates and with the
  boundaries.

## Implementation notes

* Both base changes are given by the characteristic predicate `IsNormalizedBaseChange`, and
  `IsCobordantBlowup` characterises the cobordant blow-up up to unique isomorphism. So the
  isomorphism over `W''` in [Wło] between the base change of `W'` and the cobordant blow-up of
  `W''` is expressed by the existence of `σ'' : Y'' ⟶ W''` making `Y''` itself the cobordant
  blow-up of `W''`, with `σ''` compatible with the projections to `W` and to `B''`.
* The action of `𝔾ₘ` on `Y''` is asserted to exist, together with the equivariance of
  `g' : Y'' ⟶ W'`; the invariance of `σ''` is part of `IsCobordantBlowup`. As a scheme over
  `Spec k`, `Y''` is taken through `σ'' ≫ f'' ≫ sB''`; the equation
  `g' ≫ σ ≫ f ≫ sB = σ'' ≫ f'' ≫ sB''`, needed to view `g'` as a morphism over `Spec k`, is part
  of the conclusion.
* The boundaries are written by the formula of `IsCobordantBlowup`:
  `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red` and the boundary of the cobordant blow-up of `W''` is
  `(σ''⁻¹(D_{W''}) ∪ V(g'^* s))_red`.
* As for `IsToroidalCentre.comap_of_isNormalizedBaseChange`, the base field is an arbitrary
  algebraically closed field of characteristic `0`; [Wło] works over `k = ℂ`.

## References

* [Wło] J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private lemma appTop_inv_hom_apply {X Y : Scheme.{u}} (l : X ≅ Y) (w : Γ(Y, ⊤)) :
    l.inv.appTop (l.hom.appTop w) = w := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
  rfl

/-- An open subscheme `V` of `Spec A` (the complement of the vertex), identified with `Y` over
`Spec R` and compatibly with `T`, gives a Rees chart of `Y`. -/
private lemma isReesChart_of_iso {R : Type u} [CommRing R] (A : Subalgebra R R[T;T⁻¹])
    (V : (Spec (.of A)).Opens)
    (hV : (V : Set (Spec (.of A))) = ((Spec (.of A)).zeroLocus (U := ⊤)
      ((Scheme.ΓSpecIso (.of A)).inv '' {x : A | (x : R[T;T⁻¹]) ∈ reesVertexIdeal A}))ᶜ)
    {Y : Scheme.{u}} (q : Y ⟶ Spec (.of R)) (s : Γ(Y, ⊤)) (l : V.toScheme ≅ Y)
    (hq : l.hom ≫ q = V.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (hs : ∃ x : A, (x : R[T;T⁻¹]) = T 1 ∧
      l.hom.appTop s = V.ι.appTop ((Scheme.ΓSpecIso (.of A)).inv x)) :
    IsReesChart A q s (l.inv ≫ V.ι) := by
  haveI : IsOpenImmersion (l.inv ≫ V.ι) := inferInstance
  refine ⟨this, ?_, ?_, ?_⟩
  · rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]
    exact hV
  · rw [Category.assoc, ← hq, Iso.inv_hom_id_assoc]
  · obtain ⟨x, hx1, hx2⟩ := hs
    refine ⟨x, hx1, ?_⟩
    rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, ← hx2]
    exact appTop_inv_hom_apply l s

/-- An open subscheme `V` of `Spec A` (the complement of the vertex), identified with `Y` over
`U₀ ≅ Spec R` and compatibly with `T`, gives a Rees chart of `Y` for the structure morphism
`q₀ ≫ τ.hom` and the section `(m₁ ≫ m₂)^* s₀`. -/
private lemma exists_isReesChart_of_iso {R : Type u} [CommRing R] (A : Subalgebra R R[T;T⁻¹])
    (V : (Spec (.of A)).Opens)
    (hV : (V : Set (Spec (.of A))) = ((Spec (.of A)).zeroLocus (U := ⊤)
      ((Scheme.ΓSpecIso (.of A)).inv '' {x : A | (x : R[T;T⁻¹]) ∈ reesVertexIdeal A}))ᶜ)
    {Y P U₀ : Scheme.{u}} (q₀ : Y ⟶ U₀) (τ : U₀ ≅ Spec (.of R)) (m₁ : Y ⟶ P) {P' : Scheme.{u}}
    {m₂ : P ⟶ P'} {s₀ : Γ(P', ⊤)} (l : V.toScheme ≅ Y)
    (hq : l.hom ≫ q₀ = V.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ τ.inv)
    (hs : ∃ x : A, (x : R[T;T⁻¹]) = T 1 ∧
      (l.hom ≫ m₁ ≫ m₂).appTop s₀ = V.ι.appTop ((Scheme.ΓSpecIso (.of A)).inv x)) :
    ∃ j, IsReesChart A (q₀ ≫ τ.hom) (m₁.appTop (m₂.appTop s₀)) j := by
  refine ⟨_, isReesChart_of_iso A V hV (q₀ ≫ τ.hom) _ l ?_ ?_⟩
  · rw [← Category.assoc, hq]
    simp
  · exact hs

set_option maxHeartbeats 4000000 in
/-- **Cobordant blow-ups commute with base change.** Let `σ : W' ⟶ W` be the cobordant blow-up,
with exceptional coordinate `s`, of the log smooth `B`-scheme `(W, D_W, f)` along a centre
`K^{1/d}`, and `β : (B'', D'') ⟶ (B, D_B)` a base modification over an algebraically closed field
of characteristic `0`. Let `(W'', D_{W''}, f'')`, `g : W'' ⟶ W`, be the base change of
`(W, D_W, f)` along `β`, and `(Y'', D_{Y''}, f_Y)`, `g' : Y'' ⟶ W'`, the base change of
`(W', (σ⁻¹(D_W) ∪ V(s))_red, f ∘ σ)` along `β`. Then there are `σ'' : Y'' ⟶ W''` over `W` and over
`B''` and an action of `𝔾ₘ` on `Y''` making `g'` equivariant, for which `σ''` is the cobordant
blow-up of `W''` along `(K 𝒪_{W''})^{1/d}` with exceptional coordinate `g'^* s`, and
`D_{Y''} = (σ''⁻¹(D_{W''}) ∪ V(g'^* s))_red`. -/
@[mmp "lem_tzn1_cb_blowup_base_change"]
public theorem IsCobordantBlowup.of_isNormalizedBaseChange {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {B W W' B'' W'' Y'' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {sB'' : B'' ⟶ Spec (.of k)} {DB : Mori.Divisor B} {D'' : Mori.Divisor B''} {f : W ⟶ B}
    {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    {β : B'' ⟶ B} {g : W'' ⟶ W} {f'' : W'' ⟶ B''} {DW'' : W''.IdealSheafData}
    {g' : Y'' ⟶ W'} {fY : Y'' ⟶ B''} {DY : Y''.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (hK : IsToroidalCentre sB DB f DW K d)
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hβ : IsBaseModification sB sB'' DB D'' β)
    (hbc : IsNormalizedBaseChange f DW β D'' g f'' DW'')
    (hbc' : IsNormalizedBaseChange (σ ≫ f)
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical β D'' g' fY DY) :
    ∃ (σ'' : Y'' ⟶ W'') (_ : σ'' ≫ g = g' ≫ σ) (_ : σ'' ≫ f'' = fY)
      (hk : g' ≫ σ ≫ f ≫ sB = σ'' ≫ f'' ≫ sB'')
      (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ'' ≫ f'' ≫ sB''))),
      (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ'' ≫ f'' ≫ sB''))).left ≫ g' =
        ((_ ◁ Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g' hk) ≫
          ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (X := Over.mk (σ ≫ f ≫ sB))).left ∧
      IsCobordantBlowup (f'' ≫ sB'') (K.comap g) d σ'' (g'.appTop s) ∧
      DY = (DW''.comap σ'' ⊓
        Scheme.IdealSheafData.ofIdealTop (Ideal.span {g'.appTop s})).radical := by
  obtain ⟨σ'', hσ'', hf, hqc, e, he, -, -, -⟩ :=
    IsNormalizedBaseChange.exists_normalization_pullback hβ hbc hbc'
  haveI := hqc
  obtain ⟨hk, inst, hequiv, hinv, -⟩ :=
    IsCobordantBlowup.exists_modObj_normalization_pullback hW hK hσ hβ hbc hσ'' e he
  refine ⟨σ'', hσ'', hf, hk, inst, hequiv, ?_, ?_⟩
  · refine ⟨hinv, fun U'' => ?_⟩
    dsimp only
    obtain ⟨νX, hfin, hν0, hkX, instX, -, -, -, hs, hbir, -, -, -⟩ :=
      IsCobordantBlowup.exists_isFinite_reesModel_toPullback hW hK hσ hβ hbc U''
    obtain ⟨l, hl1, hl2, hl3, -⟩ :=
      IsCobordantBlowup.exists_unique_iso_reesModel_preimage s hW hK hβ hbc hσ'' e he U'' νX hfin
        hν0 hs hbir
    obtain ⟨j, hj⟩ : ∃ j, IsReesChart
        (Algebra.adjoin Γ(W'', U''.1) (weightedReesAlgebra (K.comap g) d U'' :
          Set Γ(W'', U''.1)[T;T⁻¹])) (σ'' ∣_ U''.1 ≫ U''.2.isoSpec.hom)
        ((σ'' ⁻¹ᵁ U''.1).ι.appTop (g'.appTop s)) j := by
      refine exists_isReesChart_of_iso _ _ ?_ (σ'' ∣_ U''.1) U''.2.isoSpec
        (σ'' ⁻¹ᵁ U''.1).ι (m₂ := g') (s₀ := s) l ?_ ?_
      · rw [reesVertexIdeal_adjoin (K.comap g) hK.pos U'']
        rfl
      · exact hl2
      · obtain ⟨x, hx1, hx2⟩ := hl3
        refine ⟨x, hx1, ?_⟩
        convert hx2 using 3
    clear l hl1 hl2 hl3 hbir hs hfin hν0 hkX instX νX
    refine ⟨j, hj.isOpenImmersion, ?_, hj.comp.symm, hj.exists_s, ?_⟩
    · rw [← reesVertexIdeal_adjoin (K.comap g) hK.pos U'']
      exact hj.range_eq
    · intro e₁ g₁ x hx
      haveI : Flat ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))).hom := flat_G
      haveI : Flat (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ'' ≫ f'' ≫ sB''))).left := flat_snd_asOver _ _
      have hs₀ := IsCobordantBlowup.equivariant_s hσ
      have hs₁ := equivariant_s_transfer_over ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σ'' ≫ f'' ≫ sB'')) (Over.mk (σ ≫ f ≫ sB))
        (Over.homMk (V := Over.mk (σ ≫ f ≫ sB)) g' hk) hequiv
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T (-1))) s hs₀
      have χ0 := appTop_inv_T_zero (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ'' ≫ f'' ≫ sB''))).left
      have χadd := appTop_inv_T_add (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ'' ≫ f'' ≫ sB''))).left
      exact IsReesChart.equivariant
        (ModObj.smul (M := (Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (X := Over.mk (σ'' ≫ f'' ≫ sB''))).left
        (snd ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ'' ≫ f'' ≫ sB''))).left (σ'' ⁻¹ᵁ U''.1)
        (fun e => (fst ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
          (Over.mk (σ'' ≫ f'' ≫ sB''))).left.appTop
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T e))) χ0 χadd (g'.appTop s) hs₁
        (σ'' ∣_ U''.1 ≫ U''.2.isoSpec.hom) hj
        (resLE_comp_eq_assoc _ _ σ'' hinv inf_le_left inf_le_right _) e₁ g₁ x hx
  · obtain ⟨-, -, -, -, hDW''⟩ := hbc
    obtain ⟨-, -, -, -, hDY⟩ := hbc'
    rw [hDY]
    exact vanishingIdeal_preimage_sup_eq_radical_comap_inf hσ'' hf s DW D''.supp rfl hDW''

end MMP
