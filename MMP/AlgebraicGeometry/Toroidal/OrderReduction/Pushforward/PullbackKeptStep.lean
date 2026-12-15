module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforward
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransform
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformSubmanifold
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.HomExt
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.CentreSectionsAgree
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.PullbackRestrict
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformPullback
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.Pushforward.PullbackIdentification
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DependsOnlyOnSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforwardStrictTransform

/-!
# A kept step of the pullback of a pushforward

Let `(W, D_W, f)` be a log smooth `B`-scheme, `H' ⊆ W` a `B`-submanifold of codimension `1`
(`IsSubmanifoldOverBase`), `ε : H' ≅ H` an isomorphism onto a `B`-scheme `H`, `K_H` an ideal
sheaf on `H` and `(K, d)` a pushforward to `W` of `(ε^* K_H, d)` (`IsCentrePushforward`). Let
`σ : W' → W` and `σ_H : H₁ → H` be the cobordant blow-ups along `K^{1/d}` and `K_H^{1/d}` with
exceptional coordinates `s`, `s_H` (`IsCobordantBlowup`), `H'₁ ⊆ W'` the strict transform of `H'`
(`cobordantStrictTransform`) and `ε₁ : H'₁ ≅ H₁` an isomorphism lying over `ε` with
`ε₁^* s_H = s|_{H'₁}`.

Let `h : Y → W` be a morphism from a log smooth `B'`-scheme such that `H_Y = V(𝓘_{H'} 𝒪_Y)` is a
`B'`-submanifold of codimension `1`, `φ : H_Y ≅ Z` an isomorphism of log smooth `B'`-schemes and
`h_Z : Z → H` with `h_Z ∘ φ = ε ∘ h|_{H_Y}`. Suppose that `(K 𝒪_Y, d)` and `(K_H 𝒪_Z, d)` are
centres, let `σ_Y : Y' → Y`, `σ_Z : Z' → Z` be cobordant blow-ups along them with exceptional
coordinates `s_Y`, `s_Z`, and `h' : Y' → W'`, `h'_Z : Z' → H₁` lifts of `h`, `h_Z` pulling `s`,
`s_H` back to `s_Y`, `s_Z`. Then the step of the pullback is again a pushforward step:

1. `(K 𝒪_Y, d)` is a pushforward to `Y` of `(φ^*(K_H 𝒪_Z), d)`, and `J_e(J_d(K'', d), d) =
   J_e(K 𝒪_Y, d)` for every other pushforward `(K'', d)` of that centre;
2. `H_{Y,1} = V(𝓘_{H'₁} 𝒪_{Y'})` is the strict transform of `H_Y` in `Y'` and a `B'`-submanifold of
   codimension `1` of `Y'`;
3. there is an isomorphism of log smooth `B'`-schemes `φ₁ : H_{Y,1} ≅ Z'` lying over `φ`, with
   `φ₁^* s_Z = s_Y|_{H_{Y,1}}` and `h'_Z ∘ φ₁ = ε₁ ∘ h'|_{H_{Y,1}}`.

## Main results

* `IsCentrePushforward.comap_cobordantBlowup_step`: the pullback along `h` of a pushforward step
  is a pushforward step, with strict transform `H_{Y,1}` and isomorphism `φ₁ : H_{Y,1} ≅ Z'`.

## Implementation notes

* Closed subschemes are given by their ideal sheaves: `H_Y` is `H'.comap h`, `H_{Y,1}` is
  `(cobordantStrictTransform σ s H').comap h'`, and the restrictions `h|_{H_Y}`, `h'|_{H_{Y,1}}`
  are `Scheme.IdealSheafData.subschemeMap`. As in `IsSubmanifoldOverBase`, a submanifold `H` of
  `(W, D_W, f)` carries the boundary `(D_W ∩ H)_red` and the structure morphism `f|_H`; the
  cobordant blow-up `σ : W' → W` carries the boundary `(σ⁻¹(D_W) ∪ V(s))_red` and `f ∘ σ`.
* An isomorphism `φ : X ≅ X'` of log smooth `B'`-schemes is an isomorphism of schemes commuting
  with the structure morphisms and pulling the boundary of `X'` back to that of `X`.
* That `ε₁` and `φ₁` lie over `ε` and `φ` (`σ_H ∘ ε₁ = ε ∘ σ|_{H'₁}`,
  `σ_Z ∘ φ₁ = φ ∘ σ_Y|_{H_{Y,1}}`) is written as an equation of morphisms into `W` and `Y`, through
  the closed immersions of `H'` and `H_Y`, which determines the restrictions of `σ` and `σ_Y`.
  Compatibility of `φ₁` with the structure morphisms to `B'` follows from it and is not repeated.
* Abramovich, Temkin and Włodarczyk ask `H` to be a log smooth `B`-scheme, `ε` to be an
  isomorphism of log smooth `B`-schemes and `(K_H, d)` to be a centre on `H`. None of this enters
  the argument: `H` only needs the structure morphism `f_H : H → B` through which its cobordant
  blow-up is formed, `ε` is an isomorphism of schemes, and only the centres `(K 𝒪_Y, d)` and
  `(K_H 𝒪_Z, d)` are used. These hypotheses are therefore dropped. The structure of log smooth
  `B'`-schemes on `Y`, `Z` and the compatibility of `φ` with it are kept, since they give that of
  `φ₁`.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field is any field of
  characteristic zero, as for `IsCentrePushforward.weightedSectionIdeal_eq` and
  `IsSubmanifoldOverBase.cobordantStrictTransform`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §4
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **A kept step of the pullback of a pushforward.** Let `(K, d)` be a pushforward to the log
smooth `B`-scheme `W` of `(ε^* K_H, d)` from a codimension `1` submanifold `H' ≅ H`, with cobordant
blow-ups `σ : W' ⟶ W`, `σ_H : H₁ ⟶ H` and an identification `ε₁ : H'₁ ≅ H₁` of the strict
transform of `H'` over `ε`. Let `h : Y ⟶ W` with `H_Y = V(𝓘_{H'} 𝒪_Y)` a codimension `1`
submanifold, `φ : H_Y ≅ Z` an isomorphism of log smooth `B'`-schemes and `h_Z : Z ⟶ H` with
`h_Z ∘ φ = ε ∘ h|_{H_Y}`, and let `h' : Y' ⟶ W'`, `h'_Z : Z' ⟶ H₁` be lifts to cobordant blow-ups
`σ_Y`, `σ_Z` along the centres `(K 𝒪_Y, d)`, `(K_H 𝒪_Z, d)` matching the exceptional coordinates.
Then `(K 𝒪_Y, d)` is a pushforward of `(φ^*(K_H 𝒪_Z), d)` with the sections of `J_d(K'', d)` for
every other pushforward `K''`; `H_{Y,1} = V(𝓘_{H'₁} 𝒪_{Y'})` is the strict transform of `H_Y`, a
codimension `1` submanifold of `Y'`; and there is an isomorphism of log smooth `B'`-schemes
`φ₁ : H_{Y,1} ≅ Z'` over `φ` with `φ₁^* s_Z = s_Y|_{H_{Y,1}}` and
`h'_Z ∘ φ₁ = ε₁ ∘ h'|_{H_{Y,1}}`. -/
@[mmp "lem_tzn1_al_pushforward_pullback_kept_step"]
public theorem IsCentrePushforward.comap_cobordantBlowup_step {k : Type u} [Field k] [CharZero k]
    {B W W' H H₁ : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {H' : W.IdealSheafData} (hH' : IsSubmanifoldOverBase sB DB f DW H' 1)
    {fH : H ⟶ B} (ε : H'.subscheme ≅ H)
    {KH : H.IdealSheafData} {K : W.IdealSheafData} {d : ℕ}
    (hK : IsCentrePushforward sB DB f DW H' (KH.comap ε.hom) K d)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {σH : H₁ ⟶ H} {sH : Γ(H₁, ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σH ≫ fH ≫ sB))]
    (hσH : IsCobordantBlowup (fH ≫ sB) KH d σH sH)
    (ε₁ : (cobordantStrictTransform σ s H').subscheme ≅ H₁)
    (hε₁ : ε₁.hom ≫ σH ≫ ε.inv ≫ H'.subschemeι =
      (cobordantStrictTransform σ s H').subschemeι ≫ σ)
    (hε₁s : ε₁.hom.appTop sH = (cobordantStrictTransform σ s H').subschemeι.appTop s)
    {B' Y Y' Z Z' : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'}
    {fY : Y ⟶ B'} {DY : Y.IdealSheafData} (hYls : IsLogSmoothOver sB' DB' fY DY)
    {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData} (hZls : IsLogSmoothOver sB' DB' fZ DZ)
    (h : Y ⟶ W) (hHY : IsSubmanifoldOverBase sB' DB' fY DY (H'.comap h) 1)
    (hZ : Z ⟶ H) (φ : (H'.comap h).subscheme ≅ Z)
    (hφf : φ.hom ≫ fZ = (H'.comap h).subschemeι ≫ fY)
    (hφD : DZ.comap φ.hom = (DY.comap (H'.comap h).subschemeι).radical)
    (hφ : φ.hom ≫ hZ = (H'.comap h).subschemeMap H' h (H'.le_map_comap h) ≫ ε.hom)
    (hKY : IsToroidalCentre sB' DB' fY DY (K.comap h) d)
    (hKZ : IsToroidalCentre sB' DB' fZ DZ (KH.comap hZ) d)
    {σY : Y' ⟶ Y} {sY : Γ(Y', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σY ≫ fY ≫ sB'))]
    (hσY : IsCobordantBlowup (fY ≫ sB') (K.comap h) d σY sY)
    {σZ : Z' ⟶ Z} {sZ : Γ(Z', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σZ ≫ fZ ≫ sB'))]
    (hσZ : IsCobordantBlowup (fZ ≫ sB') (KH.comap hZ) d σZ sZ)
    (h' : Y' ⟶ W') (hh' : h' ≫ σ = σY ≫ h) (hh's : h'.appTop s = sY)
    (hZ' : Z' ⟶ H₁) (hhZ' : hZ' ≫ σH = σZ ≫ hZ) (hhZ's : hZ'.appTop sH = sZ) :
    (IsCentrePushforward sB' DB' fY DY (H'.comap h) ((KH.comap hZ).comap φ.hom) (K.comap h) d ∧
      ∀ K'' : Y.IdealSheafData,
        IsCentrePushforward sB' DB' fY DY (H'.comap h) ((KH.comap hZ).comap φ.hom) K'' d →
        ∀ e : ℤ, weightedSectionIdeal (weightedSectionIdeal K'' d d) d e =
          weightedSectionIdeal (K.comap h) d e) ∧
    ((cobordantStrictTransform σ s H').comap h' = cobordantStrictTransform σY sY (H'.comap h) ∧
      IsSubmanifoldOverBase sB' DB' (σY ≫ fY)
        (DY.comap σY ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sY})).radical
        ((cobordantStrictTransform σ s H').comap h') 1) ∧
    ∃ φ₁ : ((cobordantStrictTransform σ s H').comap h').subscheme ≅ Z',
      φ₁.hom ≫ σZ ≫ φ.inv ≫ (H'.comap h).subschemeι =
          ((cobordantStrictTransform σ s H').comap h').subschemeι ≫ σY ∧
      φ₁.hom.appTop sZ = ((cobordantStrictTransform σ s H').comap h').subschemeι.appTop sY ∧
      (DZ.comap σZ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sZ})).radical.comap φ₁.hom =
        ((DY.comap σY ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sY})).radical.comap
          ((cobordantStrictTransform σ s H').comap h').subschemeι).radical ∧
      φ₁.hom ≫ hZ' = ((cobordantStrictTransform σ s H').comap h').subschemeMap
          (cobordantStrictTransform σ s H') h'
          ((cobordantStrictTransform σ s H').le_map_comap h') ≫ ε₁.hom := by
  have hd : 0 < d := hK.isToroidalCentre.pos
  have hHJ : IsAdmissibleFor K d H' 1 := by simpa using hK.le_weightedSectionIdeal_one
  obtain ⟨hr1, hr2, -⟩ := hK.restrict_comap h
  have hcomapeq : (KH.comap ε.hom).comap
      ((H'.comap h).subschemeMap H' h (H'.le_map_comap h)) = (KH.comap hZ).comap φ.hom := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hφ]
  have P : IsCentrePushforward sB' DB' fY DY (H'.comap h) ((KH.comap hZ).comap φ.hom)
      (K.comap h) d :=
    ⟨hKY, hr1, fun e => by rw [← hcomapeq]; exact hr2 e⟩
  obtain ⟨hadm, hstrict⟩ :=
    IsCobordantBlowup.comap_cobordantStrictTransform hd hσ hHJ h hσY h' hh' hh's
  refine ⟨⟨P, fun K'' hK'' e => ?_⟩, ⟨hstrict, ?_⟩, ?_⟩
  · rw [(weightedSectionIdeal_weightedSectionIdeal_and_isCobordantBlowup_iff sB' DB' fY DY K''
      hd).1 e]
    exact IsCentrePushforward.weightedSectionIdeal_eq hYls hHY hK'' P e
  · rw [hstrict]
    exact hHY.cobordantStrictTransform hYls hKY hσY hadm
  · have key : ∀ (A : Y'.IdealSheafData) (_ : A = cobordantStrictTransform σY sY (H'.comap h))
        (m : A.subscheme ⟶ (cobordantStrictTransform σ s H').subscheme)
        (_ : m ≫ (cobordantStrictTransform σ s H').subschemeι = A.subschemeι ≫ h'),
        ∃ φ₁ : A.subscheme ≅ Z',
          φ₁.hom ≫ σZ ≫ φ.inv ≫ (H'.comap h).subschemeι = A.subschemeι ≫ σY ∧
          φ₁.hom.appTop sZ = A.subschemeι.appTop sY ∧
          (DZ.comap σZ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sZ})).radical.comap
              φ₁.hom =
            ((DY.comap σY ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {sY})).radical.comap
              A.subschemeι).radical ∧
          φ₁.hom ≫ hZ' = m ≫ ε₁.hom := by
      intro A hA m hm
      subst hA
      obtain ⟨σH₀, hσH₀, -⟩ :=
        IsCentrePushforward.isCobordantBlowup_strictTransform hYls hHY P hσY
      have hL : ∀ e : ℤ, (weightedSectionIdeal (KH.comap hZ) d e).comap φ.hom =
          weightedSectionIdeal ((KH.comap hZ).comap φ.hom) d e := fun e =>
        (weightedSectionIdeal_comap_of_smooth φ.hom (KH.comap hZ) hd e).symm
      obtain ⟨⟨φ', ⟨hφ'1, hφ'2⟩, -⟩, hiso, hreg⟩ :=
        IsCentrePushforward.existsUnique_isIso_cobordantStrictTransform hYls hHY P hσY σH₀ hσH₀
          φ.hom hφf hφD hL hσZ
      obtain ⟨hI, -, hbd⟩ := hiso φ' hφ'1 hφ'2
      haveI := hI
      refine ⟨asIso φ', ?_, ?_, ?_, ?_⟩
      · simp only [asIso_hom]
        rw [← Category.assoc, hφ'1, Category.assoc, Iso.hom_inv_id_assoc, hσH₀]
      · exact hφ'2
      · exact hbd
      · simp only [asIso_hom]
        have hs2 : (φ' ≫ hZ').appTop sH =
            (cobordantStrictTransform σY sY (H'.comap h)).subschemeι.appTop sY := by
          simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
          rw [hhZ's, hφ'2]
        have hs3 : (m ≫ ε₁.hom).appTop sH =
            (cobordantStrictTransform σY sY (H'.comap h)).subschemeι.appTop sY := by
          have h1 := congr($(congrArg Scheme.Hom.appTop hm) s)
          simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h1 ⊢
          rw [hε₁s, h1, hh's]
        have e1 : ((φ' ≫ hZ') ≫ σH) ≫ ε.inv ≫ H'.subschemeι =
            (cobordantStrictTransform σY sY (H'.comap h)).subschemeι ≫ σY ≫ h := by
          simp only [Category.assoc]
          rw [reassoc_of% hhZ', reassoc_of% hφ'1, reassoc_of% hφ, Iso.hom_inv_id_assoc,
            Scheme.IdealSheafData.subschemeMap_subschemeι, reassoc_of% hσH₀]
        have e2 : ((m ≫ ε₁.hom) ≫ σH) ≫ ε.inv ≫ H'.subschemeι =
            (cobordantStrictTransform σY sY (H'.comap h)).subschemeι ≫ σY ≫ h := by
          simp only [Category.assoc]
          rw [hε₁, reassoc_of% hm, hh']
        refine hσH.hom_ext ?_ (hs2.trans hs3.symm) fun O => ?_
        · rw [← cancel_mono (ε.inv ≫ H'.subschemeι)]
          exact e1.trans e2.symm
        · rw [hs2]
          exact hreg O
    exact key _ hstrict _ (Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _)

end MMP

end
