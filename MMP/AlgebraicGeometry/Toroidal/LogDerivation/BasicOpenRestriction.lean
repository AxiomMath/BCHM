module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenBaseChange
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealCoherentAux
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionAux

/-!
# Logarithmic derivations on a basic open of an affine open

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`), `V ⊆ W` an affine open and
`h ∈ 𝒪(V)`. The sheaf `𝒟_{W/B}` of logarithmic derivations is quasi-coherent, so its sections
over the basic open `D(h) ⊆ V` are the localization at `h` of its sections over `V`: every
section `δ'` of `𝒟_{W/B}` over `D(h)` is `h⁻ⁿ δ|_{D(h)}` for some `n ≥ 0` and some section `δ` of
`𝒟_{W/B}` over `V`.

## Main results

* `IsLogSmoothOver.exists_pow_smul_eq_restrict_logDerivation`: every logarithmic derivation over
  `D(h)` becomes, after multiplication by a power of `h`, the restriction of a logarithmic
  derivation over `V`.

## Implementation notes

* A section of `𝒟_{W/B}` over an open `W₁ ⊆ W` is a derivation `δ` of `𝒪_{W₁}` relative to
  `W₁ ↪ W ⟶ B` with `IsLogDerivation (D_W.comap W₁.ι) δ`. Its value on a section `s` of `𝒪_W`
  over the image `W₁.ι ''ᵁ V₁` of an open `V₁ ⊆ W₁` is read in `𝒪_W` through `Scheme.Hom.appIso`.
* Since `h` is a unit on `D(h)`, the equality `δ' = h⁻ⁿ δ|_{D(h)}` is stated in the equivalent
  form `hⁿ δ' = δ|_{D(h)}`, compared on every section of `𝒪_W` over every open of `D(h)`: for
  `V₀ ⊆ D(h)` lying inside the image of an open `V₁ ⊆ V` and a section `s` over that image,
  `hⁿ · δ'(s|_{V₀}) = δ(s)|_{V₀}`.
* For affine opens lying over an affine open of `B`, the statement follows from
  `IsLogSmoothOver.exists_linearEquiv_tensorProduct_logDerivations_basicOpen` applied to
  `D(h) ⊆ Spec A ⊆ f⁻¹(Spec R)`. An affine open `V` is covered by finitely many basic opens of
  this kind, on which one obtains local extensions `δᵢ` of `hⁿ δ'`; the differences `δᵢ - δⱼ` on
  the overlaps are killed by a power of `h`, so the `hᵐ δᵢ` glue to a logarithmic derivation over
  `V`.
* A derivation over an open `W₀ ⊆ W` is handled through its action on the sections of `𝒪_W` over
  the opens contained in `W₀` (a family of additive maps compatible with restriction, satisfying
  the Leibniz rule and killing the pullbacks of sections of `𝒪_B`); such families can be added,
  multiplied by sections, restricted and glued, and correspond to the derivations of the open
  subscheme.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW_relative]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace AffLocAux

open TensorProduct Helpers_lem_tzn1_mk_derivative_ideal_coherent

variable {W B : Scheme.{u}}

/-- A derivation over an open `W₀` of `W`, read on the sections of `𝒪_W` over the opens of `W₀`. -/
private structure FD (f : W ⟶ B) (W₀ : W.Opens) where
  d : ∀ V : W.Opens, V ≤ W₀ → (Γ(W, V) →+ Γ(W, V))
  leib : ∀ V (hV : V ≤ W₀) (a b : Γ(W, V)), d V hV (a * b) = a * d V hV b + b * d V hV a
  res : ∀ {V V' : W.Opens} (hV : V ≤ W₀) (h : V' ≤ V) (a : Γ(W, V)),
    d V' (h.trans hV) (rs h a) = rs h (d V hV a)
  kill : ∀ (Y : B.Opens) (V : W.Opens) (hV : V ≤ W₀) (hY : V ≤ f ⁻¹ᵁ Y) (b : Γ(B, Y)),
    d V hV (f.appLE Y V hY b) = 0

private lemma app_appLE {f : W ⟶ B} (W₀ : W.Opens) {Y : B.Opens} {V : W.Opens}
    (hY : V ≤ f ⁻¹ᵁ Y) (b : Γ(B, Y)) :
    W₀.ι.app V (f.appLE Y V hY b) =
      W₀.toScheme.presheaf.map (homOfLE (W₀.ι.preimage_mono hY)).op
        (W₀.ι.app (f ⁻¹ᵁ Y) (f.app Y b)) :=
  app_rs W₀ hY (f.app Y b)

private noncomputable def toFD {f : W ⟶ B} {W₀ : W.Opens} (δ : Der f W₀) : FD f W₀ where
  d V hV := actHom δ V hV
  leib V hV a b := act_mul δ hV a b
  res hV h a := act_res δ hV h a
  kill Y V hV hY b := by
    apply app_injective W₀ V hV
    show W₀.ι.app V (act δ V hV _) = _
    rw [app_act, app_appLE, dd_map]
    have := δ.d_app (X := op Y) b
    have h2 : δ.d (X := op (W₀.ι ⁻¹ᵁ f ⁻¹ᵁ Y)) (W₀.ι.app (f ⁻¹ᵁ Y) (f.app Y b)) = 0 := this
    show _ = (W₀.ι.app V).hom 0
    rw [map_zero]
    show W₀.toScheme.presheaf.map _ (dd δ _ _) = 0
    rw [show dd δ (W₀.ι ⁻¹ᵁ f ⁻¹ᵁ Y) (W₀.ι.app (f ⁻¹ᵁ Y) (f.app Y b)) = 0 from h2]
    simp

private lemma appIso_hom_res {W₀ : W.Opens} {X₁ X₂ : W₀.toScheme.Opens} (h : X₂ ≤ X₁)
    (y : Γ(W, W₀.ι ''ᵁ X₁)) :
    (W₀.ι.appIso X₂).hom (rs (W₀.ι.image_mono h) y) =
      W₀.toScheme.presheaf.map (homOfLE h).op ((W₀.ι.appIso X₁).hom y) := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom']
  have e1 : X₂ ≤ W₀.ι ⁻¹ᵁ (W₀.ι ''ᵁ X₂) := (W₀.ι.preimage_image_eq X₂).ge
  have h1 := congr_arg (fun φ : Γ(W, W₀.ι ''ᵁ X₁) ⟶ Γ(W₀.toScheme, X₂) => φ.hom y)
    (Scheme.Hom.map_appLE W₀.ι (U := W₀.ι ''ᵁ X₂) (U' := W₀.ι ''ᵁ X₁) e1
      (homOfLE (W₀.ι.image_mono h)).op)
  have e0 : X₁ ≤ W₀.ι ⁻¹ᵁ (W₀.ι ''ᵁ X₁) := (W₀.ι.preimage_image_eq X₁).ge
  have h2 := congr_arg (fun φ : Γ(W, W₀.ι ''ᵁ X₁) ⟶ Γ(W₀.toScheme, X₂) => φ.hom y)
    (Scheme.Hom.appLE_map W₀.ι (U := W₀.ι ''ᵁ X₁) e0 (homOfLE h).op)
  exact h1.trans h2.symm

private lemma appIso_inv_res {W₀ : W.Opens} {X₁ X₂ : W₀.toScheme.Opens} (h : X₂ ≤ X₁)
    (y : Γ(W₀.toScheme, X₁)) :
    (W₀.ι.appIso X₂).inv (W₀.toScheme.presheaf.map (homOfLE h).op y) =
      rs (W₀.ι.image_mono h) ((W₀.ι.appIso X₁).inv y) := by
  apply (ConcreteCategory.bijective_of_isIso (W₀.ι.appIso X₂).hom).1
  rw [Iso.inv_hom_id_apply, appIso_hom_res, Iso.inv_hom_id_apply]

private noncomputable def ofFD {f : W ⟶ B} {W₀ : W.Opens} (D : FD f W₀) : Der f W₀ where
  d {X} := ((W₀.ι.appIso X.unop).hom.hom.toAddMonoidHom).comp
      ((D.d (W₀.ι ''ᵁ X.unop) (image_le W₀ _)).comp
        ((W₀.ι.appIso X.unop).inv.hom.toAddMonoidHom))
  d_mul {X} a b := by
    show (W₀.ι.appIso X.unop).hom
        (D.d _ _ ((W₀.ι.appIso X.unop).inv (a * b))) = a * (W₀.ι.appIso X.unop).hom
        (D.d _ _ ((W₀.ι.appIso X.unop).inv b)) + b * (W₀.ι.appIso X.unop).hom
        (D.d _ _ ((W₀.ι.appIso X.unop).inv a))
    rw [map_mul, D.leib, map_add, map_mul, map_mul, Iso.inv_hom_id_apply,
      Iso.inv_hom_id_apply]
  d_map {X Y} g x := by
    have hle : Y.unop ≤ X.unop := leOfHom g.unop
    have hg : g = (homOfLE hle).op := rfl
    subst hg
    show (W₀.ι.appIso Y.unop).hom
        (D.d _ _ ((W₀.ι.appIso Y.unop).inv (W₀.toScheme.presheaf.map (homOfLE hle).op x))) =
      W₀.toScheme.presheaf.map (homOfLE hle).op
        ((W₀.ι.appIso X.unop).hom (D.d _ _ ((W₀.ι.appIso X.unop).inv x)))
    rw [appIso_inv_res, D.res (image_le W₀ _) (W₀.ι.image_mono hle), appIso_hom_res]
  d_app {X} a := by
    have e : W₀.ι ''ᵁ (W₀.ι ≫ f) ⁻¹ᵁ X.unop ≤ f ⁻¹ᵁ X.unop := by
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    have key : (W₀.ι.appIso ((W₀.ι ≫ f) ⁻¹ᵁ X.unop)).hom (f.appLE X.unop _ e a) =
        (W₀.ι ≫ f).app X.unop a := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE]
      have := congr_arg (fun φ : Γ(B, X.unop) ⟶ Γ(W₀.toScheme, (W₀.ι ≫ f) ⁻¹ᵁ X.unop) => φ.hom a)
        (Scheme.Hom.appLE_comp_appLE W₀.ι f X.unop (W₀.ι ''ᵁ (W₀.ι ≫ f) ⁻¹ᵁ X.unop)
          ((W₀.ι ≫ f) ⁻¹ᵁ X.unop) e (W₀.ι.preimage_image_eq _).ge)
      exact this
    show (W₀.ι.appIso ((W₀.ι ≫ f) ⁻¹ᵁ X.unop)).hom
      (D.d _ _ ((W₀.ι.appIso ((W₀.ι ≫ f) ⁻¹ᵁ X.unop)).inv ((W₀.ι ≫ f).app X.unop a))) = 0
    rw [← key, Iso.hom_inv_id_apply, D.kill, map_zero]

private lemma act_ofFD {f : W ⟶ B} {W₀ : W.Opens} (D : FD f W₀) {V : W.Opens} (hV : V ≤ W₀)
    (g : Γ(W, V)) : act (ofFD D) V hV g = D.d V hV g := by
  have key : ∀ (X' : W₀.toScheme.Opens) (V₂ : W.Opens) (e : W₀.ι ''ᵁ X' = V₂) (hV₂ : V₂ ≤ W₀)
      (g : Γ(W, V₂)), act (ofFD D) V₂ hV₂ g = D.d V₂ hV₂ g := by
    intro X' V₂ e
    subst e
    intro hV₂ g
    have h1 := appIso_inv_dd (ofFD D) X' ((W₀.ι.appIso X').hom g)
    rw [Iso.hom_inv_id_apply] at h1
    rw [← h1]
    show (W₀.ι.appIso X').inv ((W₀.ι.appIso X').hom
      (D.d _ _ ((W₀.ι.appIso X').inv ((W₀.ι.appIso X').hom g)))) = _
    simp only [Iso.hom_inv_id_apply]
  exact key (W₀.ι ⁻¹ᵁ V) V (by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.2 hV) hV g

/-- `D` maps the ideal sheaf `J` into itself on affine opens. -/
private def LogFD {f : W ⟶ B} {W₀ : W.Opens} (J : W.IdealSheafData) (D : FD f W₀) : Prop :=
  ∀ (X : W.affineOpens) (hX : X.1 ≤ W₀), ∀ a ∈ J.ideal X, D.d X.1 hX a ∈ J.ideal X

private lemma logFD_toFD {f : W ⟶ B} {W₀ : W.Opens} (J : W.IdealSheafData) (δ : Der f W₀)
    (h : IsLogDerivation (J.comap W₀.ι) δ) : LogFD J (toFD δ) := by
  intro X hX a ha
  obtain ⟨V', e⟩ := preimage_image_aff W₀ X hX
  have hX' : X = imgAff W₀ V' := Subtype.ext e.symm
  subst hX'
  have h1 := h V' ((W₀.ι.appIso V'.1).hom a)
    ((mem_comap_iff J W₀ V' _).2 (by rwa [Iso.hom_inv_id_apply]))
  have h2 := (mem_comap_iff J W₀ V' _).1 h1
  have h3 := appIso_inv_dd δ V'.1 ((W₀.ι.appIso V'.1).hom a)
  rw [Iso.hom_inv_id_apply] at h3
  show act δ _ hX a ∈ _
  rw [← h3]
  exact h2

private lemma isLog_ofFD {f : W ⟶ B} {W₀ : W.Opens} (J : W.IdealSheafData) (D : FD f W₀)
    (h : LogFD J D) : IsLogDerivation (J.comap W₀.ι) (ofFD D) := by
  intro V' a ha
  have ha' := (mem_comap_iff J W₀ V' a).1 ha
  refine (mem_comap_iff J W₀ V' ((ofFD D).d (X := op V'.1) a)).2 ?_
  show (W₀.ι.appIso V'.1).inv ((W₀.ι.appIso V'.1).hom
    (D.d _ _ ((W₀.ι.appIso V'.1).inv a))) ∈ _
  rw [Iso.hom_inv_id_apply]
  exact h (imgAff W₀ V') (image_le W₀ _) _ ha'

/-! ### Operations -/

private def FD.restrict {f : W ⟶ B} {W₀ W₁ : W.Opens} (D : FD f W₀) (h : W₁ ≤ W₀) : FD f W₁ where
  d V hV := D.d V (hV.trans h)
  leib V hV a b := D.leib V (hV.trans h) a b
  res hV h' a := D.res (hV.trans h) h' a
  kill Y V hV hY b := D.kill Y V (hV.trans h) hY b

private def FD.smul {f : W ⟶ B} {W₀ : W.Opens} (g : Γ(W, W₀)) (D : FD f W₀) : FD f W₀ where
  d V hV := (AddMonoidHom.mulLeft (rs hV g)).comp (D.d V hV)
  leib V hV a b := by
    show rs hV g * D.d V hV (a * b) = a * (rs hV g * D.d V hV b) + b * (rs hV g * D.d V hV a)
    rw [D.leib]; ring
  res {V V'} hV h a := by
    show rs (h.trans hV) g * D.d V' (h.trans hV) (rs h a) = rs h (rs hV g * D.d V hV a)
    rw [D.res, map_mul, rs_comp]
  kill Y V hV hY b := by
    show rs hV g * D.d V hV _ = 0
    rw [D.kill, mul_zero]

private def FD.add {f : W ⟶ B} {W₀ : W.Opens} (D₁ D₂ : FD f W₀) : FD f W₀ where
  d V hV := D₁.d V hV + D₂.d V hV
  leib V hV a b := by
    show D₁.d V hV (a * b) + D₂.d V hV (a * b) = a * (D₁.d V hV b + D₂.d V hV b) +
      b * (D₁.d V hV a + D₂.d V hV a)
    rw [D₁.leib, D₂.leib]; ring
  res hV h a := by
    show D₁.d _ _ (rs h a) + D₂.d _ _ (rs h a) = rs h (D₁.d _ hV a + D₂.d _ hV a)
    rw [D₁.res, D₂.res, map_add]
  kill Y V hV hY b := by
    show D₁.d V hV _ + D₂.d V hV _ = 0
    rw [D₁.kill, D₂.kill, add_zero]

private def FD.sub {f : W ⟶ B} {W₀ : W.Opens} (D₁ D₂ : FD f W₀) : FD f W₀ where
  d V hV := D₁.d V hV - D₂.d V hV
  leib V hV a b := by
    show D₁.d V hV (a * b) - D₂.d V hV (a * b) = a * (D₁.d V hV b - D₂.d V hV b) +
      b * (D₁.d V hV a - D₂.d V hV a)
    rw [D₁.leib, D₂.leib]; ring
  res hV h a := by
    show D₁.d _ _ (rs h a) - D₂.d _ _ (rs h a) = rs h (D₁.d _ hV a - D₂.d _ hV a)
    rw [D₁.res, D₂.res, map_sub]
  kill Y V hV hY b := by
    show D₁.d V hV _ - D₂.d V hV _ = 0
    rw [D₁.kill, D₂.kill, sub_zero]

private def FD.zero (f : W ⟶ B) (W₀ : W.Opens) : FD f W₀ where
  d _ _ := 0
  leib V hV a b := by simp
  res hV h a := by simp
  kill Y V hV hY b := rfl

private lemma logFD_restrict {f : W ⟶ B} {W₀ W₁ : W.Opens} {J : W.IdealSheafData} {D : FD f W₀}
    (hD : LogFD J D) (h : W₁ ≤ W₀) : LogFD J (D.restrict h) :=
  fun X hX a ha => hD X (hX.trans h) a ha

private lemma logFD_smul {f : W ⟶ B} {W₀ : W.Opens} {J : W.IdealSheafData} {D : FD f W₀}
    (hD : LogFD J D) (g : Γ(W, W₀)) : LogFD J (D.smul g) :=
  fun X hX a ha => (J.ideal X).mul_mem_left _ (hD X hX a ha)

private lemma logFD_add {f : W ⟶ B} {W₀ : W.Opens} {J : W.IdealSheafData} {D₁ D₂ : FD f W₀}
    (h₁ : LogFD J D₁) (h₂ : LogFD J D₂) : LogFD J (D₁.add D₂) :=
  fun X hX a ha => (J.ideal X).add_mem (h₁ X hX a ha) (h₂ X hX a ha)

private lemma logFD_sub {f : W ⟶ B} {W₀ : W.Opens} {J : W.IdealSheafData} {D₁ D₂ : FD f W₀}
    (h₁ : LogFD J D₁) (h₂ : LogFD J D₂) : LogFD J (D₁.sub D₂) :=
  fun X hX a ha => (J.ideal X).sub_mem (h₁ X hX a ha) (h₂ X hX a ha)

private lemma logFD_zero (f : W ⟶ B) (W₀ : W.Opens) (J : W.IdealSheafData) :
    LogFD J (FD.zero f W₀) :=
  fun X hX a ha => (J.ideal X).zero_mem

/-! ### Determination by global sections over an affine open -/

private lemma FD.eq_of_affine {f : W ⟶ B} {W₀ : W.Opens} (D₁ D₂ : FD f W₀) {U V : W.Opens}
    (hV : IsAffineOpen V) (hUV : U ≤ V) (hUW : U ≤ W₀)
    (h : ∀ a : Γ(W, V), D₁.d U hUW (rs hUV a) = D₂.d U hUW (rs hUV a)) (X : W.Opens)
    (hX : X ≤ U) (a : Γ(W, X)) : D₁.d X (hX.trans hUW) a = D₂.d X (hX.trans hUW) a := by
  apply Helpers_lem_tzn1_etale_derivations.ext_of_local
  intro x hx
  obtain ⟨X₀, hX₀, hxX₀, hX₀X⟩ := Helpers_lem_tzn1_etale_derivations.exists_affine_nhd W hx
  refine ⟨X₀, hX₀X, hxX₀, ?_⟩
  have hX₀U := hX₀X.trans hX
  have hX₀V := hX₀U.trans hUV
  have hres := Helpers_lem_tzn1_etale_derivations.etale_res hV hX₀ hX₀V
  have key : D₁.d X₀ (hX₀U.trans hUW) = D₂.d X₀ (hX₀U.trans hUW) :=
    Helpers_lem_tzn1_etale_derivations.eq_of_etale (rs hX₀V) (RingHom.id Γ(W, X₀)) hres
      (D₁.d X₀ (hX₀U.trans hUW)) (D₂.d X₀ (hX₀U.trans hUW))
      (fun x y => D₁.leib X₀ _ x y)
      (fun x y => D₂.leib X₀ _ x y)
      (fun b => by
        have h1 := D₁.res hUW hX₀U (rs hUV b)
        have h2 := D₂.res hUW hX₀U (rs hUV b)
        show D₁.d X₀ _ (rs hX₀V b) = D₂.d X₀ _ (rs hX₀V b)
        rw [← rs_comp hUV hX₀U b, h1, h2, h b])
  have h1 := D₁.res (hX.trans hUW) hX₀X a
  have h2 := D₂.res (hX.trans hUW) hX₀X a
  show rs hX₀X _ = rs hX₀X _
  rw [← h1, ← h2]
  exact DFunLike.congr_fun key _

/-! ### Gluing -/

/-- `t` agrees with `D i` applied to `s` on every open `Y ≤ X ⊓ A i`. -/
private abbrev GlueRel {f : W ⟶ B} {ι : Type*} (A : ι → W.Opens) (D : ∀ i, FD f (A i))
    (X : W.Opens) (s t : Γ(W, X)) : Prop :=
  ∀ i (Y : W.Opens) (hY : Y ≤ X) (hYi : Y ≤ A i), rs hY t = (D i).d Y hYi (rs hY s)

private lemma FD.glueRel_unique {f : W ⟶ B} {ι : Type*} (A : ι → W.Opens) (D : ∀ i, FD f (A i))
    {W₀ : W.Opens} (hW₀ : W₀ ≤ ⨆ i, A i) {X : W.Opens} (hX : X ≤ W₀) {s t t' : Γ(W, X)}
    (h : GlueRel A D X s t) (h' : GlueRel A D X s t') : t = t' := by
  apply Helpers_lem_tzn1_etale_derivations.ext_of_local
  intro x hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hW₀ (hX hx))
  exact ⟨X ⊓ A i, inf_le_left, ⟨hx, hi⟩, by
    rw [h i (X ⊓ A i) inf_le_left inf_le_right, h' i (X ⊓ A i) inf_le_left inf_le_right]⟩

private lemma FD.exists_glueRel {f : W ⟶ B} {ι : Type*} (A : ι → W.Opens) (D : ∀ i, FD f (A i))
    (hc : ∀ i j (X : W.Opens) (hi : X ≤ A i) (hj : X ≤ A j) (a : Γ(W, X)),
      (D i).d X hi a = (D j).d X hj a)
    {W₀ : W.Opens} (hW₀ : W₀ ≤ ⨆ i, A i) {X : W.Opens} (hX : X ≤ W₀) (s : Γ(W, X)) :
    ∃ t, GlueRel A D X s t := by
  let sf : ∀ i, Γ(W, X ⊓ A i) := fun i =>
    (D i).d (X ⊓ A i) inf_le_right (rs inf_le_left s)
  have hcomp : TopCat.Presheaf.IsCompatible W.presheaf (fun i => X ⊓ A i) sf := by
    intro i j
    show rs inf_le_left (sf i) = rs inf_le_right (sf j)
    simp only [sf]
    have hZX : (X ⊓ A i) ⊓ (X ⊓ A j) ≤ X := inf_le_left.trans inf_le_left
    have hZi : (X ⊓ A i) ⊓ (X ⊓ A j) ≤ A i := inf_le_left.trans inf_le_right
    have hZj : (X ⊓ A i) ⊓ (X ⊓ A j) ≤ A j := inf_le_right.trans inf_le_right
    have e1 : rs (inf_le_left : (X ⊓ A i) ⊓ (X ⊓ A j) ≤ X ⊓ A i)
        ((D i).d (X ⊓ A i) inf_le_right (rs inf_le_left s)) =
        (D i).d _ hZi (rs hZX s) := by
      rw [← (D i).res inf_le_right inf_le_left, rs_comp]
    have e2 : rs (inf_le_right : (X ⊓ A i) ⊓ (X ⊓ A j) ≤ X ⊓ A j)
        ((D j).d (X ⊓ A j) inf_le_right (rs inf_le_left s)) =
        (D j).d _ hZj (rs hZX s) := by
      rw [← (D j).res inf_le_right inf_le_right, rs_comp]
    rw [e1, e2]
    exact hc i j _ hZi hZj _
  obtain ⟨t, ht, -⟩ : ∃! t : Γ(W, X), ∀ i, rs (inf_le_left : X ⊓ A i ≤ X) t = sf i :=
    TopCat.Sheaf.existsUnique_gluing' W.sheaf (fun i => X ⊓ A i) X
    (fun i => homOfLE inf_le_left) (fun y hy => TopologicalSpace.Opens.mem_iSup.mpr (by
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hW₀ (hX hy))
      exact ⟨i, hy, hi⟩)) sf hcomp
  refine ⟨t, ?_⟩
  intro i' Y hY hYi'
  apply Helpers_lem_tzn1_etale_derivations.ext_of_local
  intro y hy
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hW₀ (hX (hY hy)))
  refine ⟨Y ⊓ A i, inf_le_left, ⟨hy, hi⟩, ?_⟩
  have hZX : Y ⊓ A i ≤ X := inf_le_left.trans hY
  have hZYi : Y ⊓ A i ≤ X ⊓ A i := inf_le_inf_right _ hY
  have e1 : rs (inf_le_left : Y ⊓ A i ≤ Y) (rs hY t) =
      (D i).d (Y ⊓ A i) inf_le_right (rs hZX s) := by
    rw [rs_comp]
    have : rs hZX t = rs hZYi (rs (inf_le_left : X ⊓ A i ≤ X) t) := by
      rw [rs_comp]
    rw [this, ht i]
    simp only [sf]
    rw [← (D i).res inf_le_right hZYi, rs_comp]
  have e2 : rs (inf_le_left : Y ⊓ A i ≤ Y) ((D i').d Y hYi' (rs hY s)) =
      (D i).d (Y ⊓ A i) inf_le_right (rs hZX s) := by
    rw [← (D i').res hYi' inf_le_left, rs_comp]
    exact hc i' i _ (inf_le_left.trans hYi') inf_le_right _
  rw [e1, e2]

private lemma FD.exists_glue {f : W ⟶ B} {ι : Type*} (A : ι → W.Opens) (D : ∀ i, FD f (A i))
    (hc : ∀ i j (X : W.Opens) (hi : X ≤ A i) (hj : X ≤ A j) (a : Γ(W, X)),
      (D i).d X hi a = (D j).d X hj a)
    (W₀ : W.Opens) (hW₀ : W₀ ≤ ⨆ i, A i) :
    ∃ E : FD f W₀, ∀ i (X : W.Opens) (hi : X ≤ A i) (hX : X ≤ W₀) (a : Γ(W, X)),
      E.d X hX a = (D i).d X hi a := by
  have uniq : ∀ (X : W.Opens) (hX : X ≤ W₀) (s t t' : Γ(W, X)), GlueRel A D X s t →
      GlueRel A D X s t' → t = t' := fun X hX _ _ _ h h' => FD.glueRel_unique A D hW₀ hX h h'
  have ex : ∀ (X : W.Opens) (hX : X ≤ W₀) (s : Γ(W, X)), ∃ t, GlueRel A D X s t :=
    fun X hX s => FD.exists_glueRel A D hc hW₀ hX s
  choose T hT using ex
  have Tadd : ∀ X (hX : X ≤ W₀) (s s' : Γ(W, X)), T X hX (s + s') = T X hX s + T X hX s' := by
    intro X hX s s'
    refine uniq X hX (s + s') _ _ (hT X hX _) ?_
    intro i Y hY hYi
    rw [map_add, map_add, map_add, hT X hX s i Y hY hYi, hT X hX s' i Y hY hYi]
  have Tmul : ∀ X (hX : X ≤ W₀) (a b : Γ(W, X)),
      T X hX (a * b) = a * T X hX b + b * T X hX a := by
    intro X hX a b
    refine uniq X hX (a * b) _ _ (hT X hX _) ?_
    intro i Y hY hYi
    rw [map_add, map_mul, map_mul, hT X hX b i Y hY hYi, hT X hX a i Y hY hYi, map_mul,
      (D i).leib]
  have Tres : ∀ X X' (hX : X ≤ W₀) (h : X' ≤ X) (s : Γ(W, X)),
      T X' (h.trans hX) (rs h s) = rs h (T X hX s) := by
    intro X X' hX h s
    refine uniq X' (h.trans hX) (rs h s) _ _ (hT X' (h.trans hX) _) ?_
    intro i Y hY hYi
    rw [rs_comp, hT X hX s i Y (hY.trans h) hYi, rs_comp]
  have Tkill : ∀ (Y : B.Opens) (X : W.Opens) (hX : X ≤ W₀) (hY : X ≤ f ⁻¹ᵁ Y) (b : Γ(B, Y)),
      T X hX (f.appLE Y X hY b) = 0 := by
    intro Y X hX hY b
    refine uniq X hX (f.appLE Y X hY b) _ _ (hT X hX _) ?_
    intro i Y' hY' hYi
    have : rs hY' (f.appLE Y X hY b) = f.appLE Y Y' (hY'.trans hY) b :=
      Helpers_lem_tzn1_etale_derivations.resMap_appLE f hY hY' b
    rw [this, (D i).kill, map_zero]
  refine ⟨⟨fun X hX => AddMonoidHom.mk' (T X hX) (Tadd X hX), Tmul, fun {X X'} hX h s =>
    Tres X X' hX h s, Tkill⟩, ?_⟩
  intro i X hi hX a
  refine uniq X hX a _ _ (hT X hX a) ?_
  intro i' Y hY hYi'
  rw [← (D i).res hi hY a]
  exact hc i i' _ _ hYi' _

private lemma logFD_of_local {f : W ⟶ B} {W₀ : W.Opens} (J : W.IdealSheafData) (E : FD f W₀)
    (hloc : ∀ x ∈ W₀, ∃ (A : W.Opens), x ∈ A ∧ ∃ D : FD f A, LogFD J D ∧
      ∀ (X : W.Opens) (hXA : X ≤ A) (hX : X ≤ W₀) (a : Γ(W, X)), E.d X hX a = D.d X hXA a) :
    LogFD J E := by
  intro X hX a ha
  refine mem_of_local X (J.ideal X) (E.d X.1 hX a) ?_
  intro y hy
  obtain ⟨A, hyA, D, hD, hED⟩ := hloc y (hX hy)
  obtain ⟨V, hyV, hVle⟩ := exists_aff y (X.1 ⊓ A) ⟨hy, hyA⟩
  have hVX : V.1 ≤ X.1 := hVle.trans inf_le_left
  have hVA : V.1 ≤ A := hVle.trans inf_le_right
  refine ⟨V, hVX, hyV, ?_⟩
  have h1 : rs hVX (E.d X.1 hX a) = D.d V.1 hVA (rs hVX a) := by
    rw [← E.res hX hVX a]
    exact hED _ _ _ _
  rw [h1]
  have h2 : rs hVX a ∈ (J.ideal X).map (rs hVX) := Ideal.mem_map_of_mem _ ha
  have hm : (J.ideal X).map (rs hVX) = J.ideal V := J.map_ideal (U := V) (V := X) hVX
  rw [hm] at h2 ⊢
  exact hD V hVA _ h2

/-! ### Comparison with the global sections of an open subscheme -/

private lemma topIso_app (A : W.Opens) (z : Γ(A.toScheme, ⊤)) :
    A.ι.app A (A.topIso.hom z) =
      A.toScheme.presheaf.map (eqToHom (Scheme.Opens.ι_preimage_self A)).op z := by
  rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_app]
  erw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private lemma topIso_act {f : W ⟶ B} (A : W.Opens) (δ : Der f A) (a : Γ(W, A)) :
    A.topIso.hom (δ.d (X := op ⊤) (A.topIso.inv a)) = act δ A le_rfl a := by
  apply app_injective A A le_rfl
  refine (topIso_app A (δ.d (X := op ⊤) (A.topIso.inv a))).trans ?_
  rw [app_act]
  have h1 : A.toScheme.presheaf.map (eqToHom (Scheme.Opens.ι_preimage_self A)).op
      (A.topIso.inv a) = A.ι.app A a := by
    rw [← topIso_app, Iso.inv_hom_id_apply]
  have h2 := δ.d_map (eqToHom (Scheme.Opens.ι_preimage_self A)).op (A.topIso.inv a)
  rw [h1] at h2
  exact h2.symm

/-- The `ℤ`-derivation of the ring of sections over `X` induced by `D`. -/
private noncomputable def derOf {f : W ⟶ B} {W₀ : W.Opens} (D : FD f W₀) (X : W.Opens)
    (hX : X ≤ W₀) : Derivation ℤ Γ(W, X) Γ(W, X) :=
  Derivation.mk' (D.d X hX).toIntLinearMap (fun a b => D.leib X hX a b)

/-- The `𝒪(A)`-module of `ℤ`-derivations of `Γ(W, A)` spanned by the logarithmic derivations. -/
private def logSpan (DW : W.IdealSheafData) (f : W ⟶ B) (A : W.Opens) :
    Submodule Γ(W, A) (Derivation ℤ Γ(W, A) Γ(W, A)) :=
  Submodule.span _ {d | ∃ δ : (PresheafOfModulesOfCommRing.unit A.toScheme.presheaf).Derivation
      (A.ι ≫ f).c, IsLogDerivation (DW.comap A.ι) δ ∧
      ∀ a, d a = A.topIso.hom (δ.d (X := op ⊤) (A.topIso.inv a))}

private lemma exists_FD_of_mem_logSpan {f : W ⟶ B} {DW : W.IdealSheafData} {A : W.Opens}
    {m : Derivation ℤ Γ(W, A) Γ(W, A)} (hm : m ∈ logSpan DW f A) :
    ∃ δA : FD f A, LogFD DW δA ∧ ∀ a, m a = δA.d A le_rfl a := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
  · rintro d ⟨δ, hδ, hd⟩
    refine ⟨toFD δ, logFD_toFD DW δ hδ, fun a => ?_⟩
    rw [hd, topIso_act]
    rfl
  · exact ⟨FD.zero f A, logFD_zero f A DW, fun a => rfl⟩
  · rintro x y - - ⟨δ₁, h₁, e₁⟩ ⟨δ₂, h₂, e₂⟩
    refine ⟨δ₁.add δ₂, logFD_add h₁ h₂, fun a => ?_⟩
    show x a + y a = _
    rw [e₁, e₂]
    rfl
  · rintro c x - ⟨δ₁, h₁, e₁⟩
    refine ⟨δ₁.smul c, logFD_smul h₁ c, fun a => ?_⟩
    show c * x a = rs (le_rfl : A ≤ A) c * _
    rw [e₁, rs_self]

private lemma derOf_mem_logSpan {f : W ⟶ B} {DW : W.IdealSheafData} {A : W.Opens}
    {δ : FD f A} (hδ : LogFD DW δ) : derOf δ A le_rfl ∈ logSpan DW f A := by
  refine Submodule.subset_span ⟨ofFD δ, isLog_ofFD DW δ hδ, fun a => ?_⟩
  rw [topIso_act, act_ofFD]
  rfl

/-- Over an affine open `A` lying over an affine open of `B`, a logarithmic derivation over `D(h)`
becomes, after multiplication by a power of `h`, the restriction of one over `A`, and a logarithmic
derivation over `A` vanishing on `D(h)` is killed by a power of `h`. -/
private theorem local_dep {k : Type u} [Field k] {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (R : B.affineOpens) (A : W.affineOpens)
    (hA : A.1 ≤ f ⁻¹ᵁ R.1) (h : Γ(W, A.1)) :
    (∀ δ'' : FD f (W.basicOpen h), LogFD DW δ'' → ∃ (n : ℕ) (δA : FD f A.1), LogFD DW δA ∧
      ∀ (X : W.Opens) (hXh : X ≤ W.basicOpen h) (a : Γ(W, X)),
        rs (hXh.trans (W.basicOpen_le h)) h ^ n * δ''.d X hXh a =
          δA.d X (hXh.trans (W.basicOpen_le h)) a) ∧
    (∀ ε : FD f A.1, LogFD DW ε →
      (∀ (X : W.Opens) (hXh : X ≤ W.basicOpen h) (a : Γ(W, X)),
        ε.d X (hXh.trans (W.basicOpen_le h)) a = 0) →
      ∃ m : ℕ, ∀ (X : W.Opens) (hX : X ≤ A.1) (a : Γ(W, X)),
        rs hX h ^ m * ε.d X hX a = 0) := by
  letI inst : Algebra Γ(W, A.1) Γ(W, W.basicOpen h) := (rs (W.basicOpen_le h)).toAlgebra
  haveI : IsLocalization.Away h Γ(W, W.basicOpen h) := A.2.isLocalization_basicOpen h
  obtain ⟨e, he⟩ := hW.exists_linearEquiv_tensorProduct_logDerivations_basicOpen R A hA h
  let e' : Γ(W, W.basicOpen h) ⊗[Γ(W, A.1)] logSpan DW f A.1 ≃ₗ[Γ(W, W.basicOpen h)]
      logSpan DW f (W.basicOpen h) := e
  have he' : ∀ (c : Γ(W, W.basicOpen h)) (d : logSpan DW f A.1) (a : Γ(W, A.1)),
      (e' (c ⊗ₜ d) : Derivation ℤ Γ(W, W.basicOpen h) Γ(W, W.basicOpen h))
          (algebraMap _ _ a) =
        c * algebraMap _ _ ((d : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a) := he
  haveI : IsLocalizedModule (Submonoid.powers h)
      (TensorProduct.mk Γ(W, A.1) Γ(W, W.basicOpen h) (logSpan DW f A.1) 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers h) Γ(W, W.basicOpen h) _).2
      (TensorProduct.isBaseChange _ _ _)
  refine ⟨?_, ?_⟩
  · intro δ'' hδ''
    let d'' : logSpan DW f (W.basicOpen h) := ⟨derOf δ'' _ le_rfl, derOf_mem_logSpan hδ''⟩
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj (Submonoid.powers h)
      (TensorProduct.mk Γ(W, A.1) Γ(W, W.basicOpen h) (logSpan DW f A.1) 1) (e'.symm d'')
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
    obtain ⟨δA, hδA, hm⟩ := exists_FD_of_mem_logSpan m.2
    have hs : algebraMap Γ(W, A.1) Γ(W, W.basicOpen h) s.1 =
        (rs (W.basicOpen_le h) h) ^ n := by
      rw [← hn, map_pow]; rfl
    have h2 : e' (s • e'.symm d'') = (rs (W.basicOpen_le h) h) ^ n • d'' := by
      rw [Submonoid.smul_def, ← algebraMap_smul Γ(W, W.basicOpen h) s.1, map_smul,
        LinearEquiv.apply_symm_apply, hs]
    have h3 : (rs (W.basicOpen_le h) h) ^ n • d'' = e' (1 ⊗ₜ m) := by
      rw [← h2, hms]; rfl
    have key : ∀ a : Γ(W, A.1), (rs (W.basicOpen_le h) h) ^ n *
        δ''.d (W.basicOpen h) le_rfl (rs (W.basicOpen_le h) a) =
        rs (W.basicOpen_le h) (δA.d A.1 le_rfl a) := by
      intro a
      have h4 := congrArg (fun x : logSpan DW f (W.basicOpen h) =>
        (x : Derivation ℤ Γ(W, W.basicOpen h) Γ(W, W.basicOpen h)) (rs (W.basicOpen_le h) a)) h3
      simp only [Submodule.coe_smul, Derivation.smul_apply] at h4
      have h5 := he' 1 m a
      refine h4.trans (h5.trans ?_)
      rw [one_mul]
      show rs (W.basicOpen_le h) ((m : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a) = _
      rw [hm]
    refine ⟨n, δA, hδA, ?_⟩
    intro X hXh a
    have hX := hXh.trans (W.basicOpen_le h)
    have := FD.eq_of_affine ((δ''.smul ((rs (W.basicOpen_le h) h) ^ n)))
      (δA.restrict (W.basicOpen_le h)) A.2 (W.basicOpen_le h) le_rfl (fun a => by
        show rs le_rfl ((rs (W.basicOpen_le h) h) ^ n) *
          δ''.d (W.basicOpen h) le_rfl (rs (W.basicOpen_le h) a) =
          δA.d (W.basicOpen h) _ (rs (W.basicOpen_le h) a)
        rw [rs_self, key a]
        exact (δA.res le_rfl (W.basicOpen_le h) a).symm) X hXh a
    have e2 : rs hXh ((rs (W.basicOpen_le h) h) ^ n) = rs hX h ^ n := by
      rw [map_pow, rs_comp]
    have this' : rs hXh ((rs (W.basicOpen_le h) h) ^ n) * δ''.d X hXh a = δA.d X hX a := this
    rwa [e2] at this'
  · intro ε hε hz
    let dε : logSpan DW f A.1 := ⟨derOf ε A.1 le_rfl, derOf_mem_logSpan hε⟩
    have h1 : e' (1 ⊗ₜ dε) = 0 := by
      apply Subtype.ext
      refine Helpers_lem_tzn1_etale_derivations.derivation_eq_of_etale
        (rs (W.basicOpen_le h))
        (Helpers_lem_tzn1_etale_derivations.etale_res A.2 (A.2.basicOpen h) (W.basicOpen_le h))
        _ _ (fun a => ?_)
      refine (he' 1 dε a).trans ?_
      rw [one_mul]
      show rs (W.basicOpen_le h) (ε.d A.1 le_rfl a) = 0
      rw [← ε.res le_rfl (W.basicOpen_le h) a]
      exact hz _ le_rfl _
    have h2 : (TensorProduct.mk Γ(W, A.1) Γ(W, W.basicOpen h) (logSpan DW f A.1) 1) dε = 0 := by
      apply e'.injective
      rw [map_zero]
      exact h1
    obtain ⟨s', hs'⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers h)
      (TensorProduct.mk Γ(W, A.1) Γ(W, W.basicOpen h) (logSpan DW f A.1) 1)).1 h2
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 s'.2
    refine ⟨n, fun X hX a => ?_⟩
    have hring : ∀ a : Γ(W, A.1), h ^ n * ε.d A.1 le_rfl a = 0 := by
      intro a
      have h3 := congrArg (fun x : logSpan DW f A.1 =>
        (x : Derivation ℤ Γ(W, A.1) Γ(W, A.1)) a) hs'
      simp only [Submonoid.smul_def, Submodule.coe_smul, Derivation.smul_apply] at h3
      rwa [← hn] at h3
    have := FD.eq_of_affine (ε.smul (h ^ n)) (FD.zero f A.1) A.2 le_rfl le_rfl (fun a => by
        show rs le_rfl (h ^ n) * ε.d A.1 le_rfl (rs le_rfl a) = 0
        rw [rs_self, rs_self]
        exact hring a) X hX a
    have this' : rs hX (h ^ n) * ε.d X hX a = 0 := this
    rwa [map_pow] at this'

private lemma bo_res {V A : W.Opens} (hle : A ≤ V) (h : Γ(W, V)) :
    W.basicOpen (rs hle h) = A ⊓ W.basicOpen h := W.basicOpen_res h (homOfLE hle).op

/-- A finite cover of an affine open by basic opens lying over affine opens of the base. -/
private lemma exists_cover {f : W ⟶ B} {V : W.Opens} (hV : IsAffineOpen V) :
    ∃ (ι : Type u) (_ : Finite ι) (g : ι → Γ(W, V)) (R : ι → B.affineOpens),
      V ≤ ⨆ i, W.basicOpen (g i) ∧ ∀ i, W.basicOpen (g i) ≤ f ⁻¹ᵁ (R i).1 := by
  let S : Set Γ(W, V) := {g | ∃ R : B.affineOpens, W.basicOpen g ≤ f ⁻¹ᵁ R.1}
  have hspan : Ideal.span S = ⊤ := by
    refine hV.self_le_iSup_basicOpen_iff.1 ?_
    intro x hx
    obtain ⟨R, hxR, -⟩ := exists_aff (f x) ⊤ trivial
    obtain ⟨g, hg, hxg⟩ := hV.exists_basicOpen_le (V := f ⁻¹ᵁ R.1) ⟨x, hxR⟩ hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨g, ⟨R, hg⟩⟩, hxg⟩
  obtain ⟨s', hs'S, hs'top⟩ := (Ideal.span_eq_top_iff_finite S).1 hspan
  have hcov := hV.self_le_iSup_basicOpen_iff.2 hs'top
  haveI : Finite ↥(s' : Set Γ(W, V)) := s'.finite_toSet.to_subtype
  choose R hR using fun i : ↥(s' : Set Γ(W, V)) => hs'S i.2
  exact ⟨↥(s' : Set Γ(W, V)), inferInstance, fun i => i.1, R, hcov, hR⟩

/-- For a section `h` over an affine open `V`, every logarithmic derivation `δ'` over `D(h)`
satisfies `hⁿ δ' = δ|_{D(h)}` for some `n` and some logarithmic derivation `δ` over `V`. -/
private theorem exists_FD_pow {k : Type u} [Field k] {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {V : W.Opens} (hV : IsAffineOpen V) (h : Γ(W, V))
    (δ' : FD f (W.basicOpen h)) (hδ' : LogFD DW δ') :
    ∃ (n : ℕ) (δ : FD f V), LogFD DW δ ∧
      ∀ (X : W.Opens) (hXh : X ≤ W.basicOpen h) (a : Γ(W, X)),
        rs (hXh.trans (W.basicOpen_le h)) h ^ n * δ'.d X hXh a =
          δ.d X (hXh.trans (W.basicOpen_le h)) a := by
  obtain ⟨ι, hι, g, R, hcover, hgR⟩ := exists_cover (f := f) hV
  haveI := Fintype.ofFinite ι
  let A : ι → W.Opens := fun i => W.basicOpen (g i)
  have hAV : ∀ i, A i ≤ V := fun i => W.basicOpen_le (g i)
  have hAaff : ∀ i, IsAffineOpen (A i) := fun i => hV.basicOpen (g i)
  let hh : ∀ i, Γ(W, A i) := fun i => rs (hAV i) h
  have hloc : ∀ i, ∃ (n : ℕ) (δA : FD f (A i)), LogFD DW δA ∧
      ∀ (X : W.Opens) (hXh : X ≤ A i ⊓ W.basicOpen h) (a : Γ(W, X)),
        rs (hXh.trans (inf_le_right.trans (W.basicOpen_le h))) h ^ n *
          δ'.d X (hXh.trans inf_le_right) a = δA.d X (hXh.trans inf_le_left) a := by
    intro i
    have hle : W.basicOpen (hh i) ≤ W.basicOpen h := by
      rw [bo_res]; exact inf_le_right
    obtain ⟨n, δA, hδA, hE⟩ := (local_dep hW (R i) ⟨A i, hAaff i⟩ (hgR i) (hh i)).1
      (δ'.restrict hle) (logFD_restrict hδ' hle)
    refine ⟨n, δA, hδA, fun X hXh a => ?_⟩
    have hXh' : X ≤ W.basicOpen (hh i) := by rw [bo_res]; exact hXh
    have := hE X hXh' a
    have e1 : rs (hXh'.trans (W.basicOpen_le (hh i))) (hh i) =
        rs (hXh.trans (inf_le_right.trans (W.basicOpen_le h))) h := rs_comp _ _ h
    rwa [e1] at this
  choose n δA hδA hEq using hloc
  let N : ℕ := Finset.univ.sup n
  have hnN : ∀ i, n i ≤ N := fun i => Finset.le_sup (Finset.mem_univ i)
  let dhat : ∀ i, FD f (A i) := fun i => (δA i).smul (hh i ^ (N - n i))
  have hdhat : ∀ i, LogFD DW (dhat i) := fun i => logFD_smul (hδA i) _
  have hP1 : ∀ i (X : W.Opens) (hX : X ≤ A i ⊓ W.basicOpen h) (a : Γ(W, X)),
      rs (hX.trans (inf_le_right.trans (W.basicOpen_le h))) h ^ N *
          δ'.d X (hX.trans inf_le_right) a = (dhat i).d X (hX.trans inf_le_left) a := by
    intro i X hX a
    show _ = rs (hX.trans inf_le_left) (hh i ^ (N - n i)) * (δA i).d X (hX.trans inf_le_left) a
    rw [← hEq i X hX a, ← mul_assoc, map_pow, rs_comp, ← pow_add, Nat.sub_add_cancel (hnN i)]
  have hAij : ∀ i j, W.basicOpen (g i * g j) = A i ⊓ A j :=
    fun i j => W.basicOpen_mul (g i) (g j)
  have hovl : ∀ i j, ∃ m : ℕ, ∀ (X : W.Opens) (hX : X ≤ A i ⊓ A j) (a : Γ(W, X)),
      rs (hX.trans (inf_le_left.trans (hAV i))) h ^ m *
        ((dhat i).d X (hX.trans inf_le_left) a - (dhat j).d X (hX.trans inf_le_right) a) = 0 := by
    intro i j
    let Aij : W.affineOpens := ⟨W.basicOpen (g i * g j), hV.basicOpen _⟩
    have hAijle : Aij.1 ≤ A i ⊓ A j := (hAij i j).le
    have hAijge : A i ⊓ A j ≤ Aij.1 := (hAij i j).ge
    let ε : FD f Aij.1 := ((dhat i).restrict (hAijle.trans inf_le_left)).sub
      ((dhat j).restrict (hAijle.trans inf_le_right))
    have hεlog : LogFD DW ε :=
      logFD_sub (logFD_restrict (hdhat i) _) (logFD_restrict (hdhat j) _)
    have hAV' : Aij.1 ≤ V := hAijle.trans (inf_le_left.trans (hAV i))
    let hij : Γ(W, Aij.1) := rs hAV' h
    have hz : ∀ (X : W.Opens) (hXh : X ≤ W.basicOpen hij) (a : Γ(W, X)),
        ε.d X (hXh.trans (W.basicOpen_le hij)) a = 0 := by
      intro X hXh a
      have hXh' : X ≤ Aij.1 ⊓ W.basicOpen h := hXh.trans (bo_res hAV' h).le
      have hXi : X ≤ A i ⊓ W.basicOpen h :=
        le_inf (hXh'.trans (inf_le_left.trans (hAijle.trans inf_le_left)))
          (hXh'.trans inf_le_right)
      have hXj : X ≤ A j ⊓ W.basicOpen h :=
        le_inf (hXh'.trans (inf_le_left.trans (hAijle.trans inf_le_right)))
          (hXh'.trans inf_le_right)
      show (dhat i).d X _ a - (dhat j).d X _ a = 0
      rw [← hP1 i X hXi a, ← hP1 j X hXj a, sub_self]
    obtain ⟨m, hm⟩ :=
      (local_dep hW (R i) Aij ((hAijle.trans inf_le_left).trans (hgR i)) hij).2 ε hεlog hz
    refine ⟨m, fun X hX a => ?_⟩
    have h1 := hm X (hX.trans hAijge) a
    have e1 : rs (hX.trans hAijge) hij = rs (hX.trans (inf_le_left.trans (hAV i))) h :=
      rs_comp hAV' _ h
    rwa [e1] at h1
  choose m hm using hovl
  let M : ℕ := Finset.univ.sup (fun p : ι × ι => m p.1 p.2)
  have hmM : ∀ i j, m i j ≤ M := fun i j => Finset.le_sup (f := fun p : ι × ι => m p.1 p.2)
    (Finset.mem_univ (i, j))
  let dt : ∀ i, FD f (A i) := fun i => (dhat i).smul (hh i ^ M)
  have hdt : ∀ i, LogFD DW (dt i) := fun i => logFD_smul (hdhat i) _
  have hc : ∀ i j (X : W.Opens) (hi : X ≤ A i) (hj : X ≤ A j) (a : Γ(W, X)),
      (dt i).d X hi a = (dt j).d X hj a := by
    intro i j X hi hj a
    have hX : X ≤ A i ⊓ A j := le_inf hi hj
    have h1 := hm i j X hX a
    show rs hi (hh i ^ M) * (dhat i).d X hi a = rs hj (hh j ^ M) * (dhat j).d X hj a
    have e1 : rs hi (hh i ^ M) = rs (hi.trans (hAV i)) h ^ M := by rw [map_pow, rs_comp]
    have e2 : rs hj (hh j ^ M) = rs (hi.trans (hAV i)) h ^ M := by rw [map_pow, rs_comp]
    have key : rs (hi.trans (hAV i)) h ^ M * ((dhat i).d X hi a - (dhat j).d X hj a) = 0 := by
      rw [← Nat.sub_add_cancel (hmM i j), pow_add, mul_assoc, h1, mul_zero]
    rw [e1, e2, ← sub_eq_zero, ← mul_sub]
    exact key
  obtain ⟨E, hE⟩ := FD.exists_glue A dt hc V hcover
  have hElog : LogFD DW E := by
    refine logFD_of_local DW E (fun x hx => ?_)
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcover hx)
    exact ⟨A i, hi, dt i, hdt i, fun X hXA hX a => hE i X hXA hX a⟩
  refine ⟨N + M, E, hElog, ?_⟩
  intro X hXh a
  have hXV : X ≤ V := hXh.trans (W.basicOpen_le h)
  apply Helpers_lem_tzn1_etale_derivations.ext_of_local
  intro x hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hcover (hXV hx))
  refine ⟨X ⊓ A i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  have hZ : X ⊓ A i ≤ A i ⊓ W.basicOpen h := le_inf inf_le_right (inf_le_left.trans hXh)
  show rs (inf_le_left : X ⊓ A i ≤ X) (rs hXV h ^ (N + M) * δ'.d X hXh a) =
    rs (inf_le_left : X ⊓ A i ≤ X) (E.d X hXV a)
  rw [map_mul, ← E.res hXV inf_le_left a, ← δ'.res hXh inf_le_left a,
    hE i (X ⊓ A i) inf_le_right _ _]
  show _ = rs inf_le_right (hh i ^ M) * (dhat i).d (X ⊓ A i) inf_le_right _
  rw [← hP1 i (X ⊓ A i) hZ (rs inf_le_left a), map_pow, map_pow, rs_comp, rs_comp, pow_add,
    mul_assoc]
  ring

end AffLocAux

open AffLocAux Helpers_lem_tzn1_mk_derivative_ideal_coherent

/-- **Sections of the logarithmic derivation sheaf over a basic open come from the affine open
after multiplying by a power of `h`.** Let `(W, D_W, f)` be a log smooth `B`-scheme, `V ⊆ W` an
affine open and `h ∈ 𝒪(V)`. Then every section `δ'` of `𝒟_{W/B}` over the basic open `D(h)` is
`h⁻ⁿ δ|_{D(h)}` for some `n` and some section `δ` of `𝒟_{W/B}` over `V`; equivalently
`hⁿ δ' = δ|_{D(h)}`. -/
@[mmp "lem_tzn1_derivative_ideal_generators_affine_localization"]
public theorem IsLogSmoothOver.exists_pow_smul_eq_restrict_logDerivation {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW) {V : W.Opens}
    (hV : IsAffineOpen V) (h : Γ(W, V))
    (δ' : (PresheafOfModulesOfCommRing.unit (W.basicOpen h).toScheme.presheaf).Derivation
      ((W.basicOpen h).ι ≫ f).c)
    (hδ' : IsLogDerivation (DW.comap (W.basicOpen h).ι) δ') :
    ∃ (n : ℕ) (δ : (PresheafOfModulesOfCommRing.unit V.toScheme.presheaf).Derivation
        (V.ι ≫ f).c),
      IsLogDerivation (DW.comap V.ι) δ ∧
        ∀ (V₀ : (W.basicOpen h).toScheme.Opens) (V₁ : V.toScheme.Opens)
          (h₀ : (W.basicOpen h).ι ''ᵁ V₀ ≤ V) (h₁ : (W.basicOpen h).ι ''ᵁ V₀ ≤ V.ι ''ᵁ V₁)
          (s : Γ(W, V.ι ''ᵁ V₁)),
          W.presheaf.map (homOfLE h₀).op h ^ n *
              ((W.basicOpen h).ι.appIso V₀).inv (δ'.d (X := op V₀)
                (((W.basicOpen h).ι.appIso V₀).hom (W.presheaf.map (homOfLE h₁).op s))) =
            W.presheaf.map (homOfLE h₁).op
              ((V.ι.appIso V₁).inv (δ.d (X := op V₁) ((V.ι.appIso V₁).hom s))) := by
  obtain ⟨n, E, hE, hEq⟩ := exists_FD_pow hW hV h (toFD δ') (logFD_toFD DW δ' hδ')
  refine ⟨n, ofFD E, isLog_ofFD DW E hE, ?_⟩
  intro V₀ V₁ h₀ h₁ s
  have e1 := appIso_inv_dd δ' V₀ (((W.basicOpen h).ι.appIso V₀).hom (rs h₁ s))
  rw [Iso.hom_inv_id_apply] at e1
  have e2 := appIso_inv_dd (ofFD E) V₁ ((V.ι.appIso V₁).hom s)
  rw [Iso.hom_inv_id_apply] at e2
  show rs h₀ h ^ n * (((W.basicOpen h).ι.appIso V₀).inv (dd δ' V₀ _)) =
    rs h₁ ((V.ι.appIso V₁).inv (dd (ofFD E) V₁ _))
  rw [e1, e2, act_ofFD]
  have h3 := hEq ((W.basicOpen h).ι ''ᵁ V₀) (image_le _ _) (rs h₁ s)
  have h4 := E.res (image_le V V₁) h₁ s
  rw [← h4]
  exact h3

end MMP
