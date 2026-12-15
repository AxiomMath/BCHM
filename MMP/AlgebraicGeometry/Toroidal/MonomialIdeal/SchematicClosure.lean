module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Defs
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.NonmonomialLocus
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivations
public import MMP.AlgebraicGeometry.Toroidal.LogSmooth.StrictSmoothPullback
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivationsEtale
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.DerivationStableCriterion
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.AbsoluteLogDerivationsEtale
import all MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.DerivationStableCriterion

/-!
# Schematic closures of monomial subschemes are monomial

Let `(W, D_W, f)` be a log smooth `B`-scheme (`IsLogSmoothOver`) over a base `(B, D_B)` lying
over an algebraically closed field `k` of characteristic zero, `𝒦 ⊆ 𝒪_W` an ideal sheaf, `w ∈ W`
a point and `Y₀` a set of generizations of `w` disjoint from the non-monomial locus `N(𝒦)`
(`nonMonomialLocus`). Let `J' ⊆ 𝒪_{W,w}` be the kernel of `𝒪_{W,w} → ∏_{y ∈ Y₀} 𝒪_{W,y} / 𝒦_y`:
the ideal at `w` of the schematic closure of the germs of `V(𝒦)` at the points of `Y₀`. Then `J'`
is the stalk at `w` of a monomial ideal (`IsMonomialIdeal`) on some open neighbourhood `O` of `w`.

## Main results

* `IsLogSmoothOver.exists_isMonomialIdeal_stalk_eq_iInf_comap_stalk`: there are an open
  neighbourhood `O` of `w` and a monomial ideal `𝒥` on `(O, D_W ∩ O, f|_O)` whose stalk at `w` is
  `J'`.

## Implementation notes

* A point `y` is a generization of `w` when `y ⤳ w`; the generizations of `w` are the points of
  `Spec 𝒪_{W,w}`, and the localization map `𝒪_{W,w} → 𝒪_{W,y}` is
  `W.presheaf.stalkSpecializes`.
* The kernel of `𝒪_{W,w} → ∏_{y ∈ Y₀} 𝒪_{W,y} / 𝒦_y` is written as the infimum over `y ∈ Y₀`
  of the preimages of the stalks `𝒦_y` (`AlgebraicGeometry.IdealSheafData.stalk`); for empty
  `Y₀` it is `⊤`.
* An open subscheme `O` of `W` carries the boundary `D_W.comap O.ι` and the structure morphism
  `O.ι ≫ f`, as in `nonMonomialLocus`. The stalk of an ideal sheaf on `O` at `w` is compared with
  an ideal of `𝒪_{W,w}` through `AlgebraicGeometry.Scheme.Opens.stalkIso`.
* Ideal sheaves (`Scheme.IdealSheafData`) are quasi-coherent, and `W` is locally noetherian, so
  a coherence hypothesis on `𝒦` is automatic.
* The field `ℂ` of [ATW20] is replaced by an algebraically closed field of characteristic zero,
  the setting of the monomial criterion `IsLogSmoothOver.isMonomialIdeal_iff`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

section Aux

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- If the pullback of `N` along an étale morphism `φ` is monomial, then the germ at `φ x` of
a logarithmic derivation preserves the stalk of `N`. -/
private theorem germ_deriv_mem_of_comap_monomial {Y : Scheme.{u}} (φ : Y ⟶ W) [Etale φ]
    (N : W.IdealSheafData)
    (hN : IsMonomialIdeal sB DB (φ ≫ f) (DW.comap φ) (N.comap φ)) (V : W.affineOpens)
    (δ : letI := Mori.sectionAlgebra (f ≫ sB) V.1; Derivation k Γ(W, V.1) Γ(W, V.1))
    (hδ : letI := Mori.sectionAlgebra (f ≫ sB) V.1; ∀ a ∈ DW.ideal V, δ a ∈ DW.ideal V)
    (a : Γ(W, V.1)) (ha : a ∈ N.ideal V) (x : Y) (hx : φ x ∈ V.1) :
    letI := Mori.sectionAlgebra (f ≫ sB) V.1
    (W.presheaf.germ V.1 (φ x) hx).hom (δ a) ∈ (N.ideal V).map (W.presheaf.germ V.1 (φ x) hx).hom := by
  letI := Mori.sectionAlgebra (f ≫ sB) V.1
  obtain ⟨V'', hV'', hxV'', hsub⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := φ ⁻¹ᵁ V.1) hx
  let V' : Y.affineOpens := ⟨V'', hV''⟩
  have h : V'.1 ≤ φ ⁻¹ᵁ V.1 := hsub
  obtain ⟨δ', hext, hpres⟩ := exists_ext_logDerivation (f ≫ sB) φ DW V V' h δ hδ
  letI := Mori.sectionAlgebra ((φ ≫ f) ≫ sB) V'.1
  have hmem : φ.appLE V.1 V'.1 h a ∈ (N.comap φ).ideal V' := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE N φ V V' h]
    exact Ideal.mem_map_of_mem _ ha
  have hstab := stable_of_isMonomialIdeal hN V' δ' hpres _ hmem
  have hb : φ.appLE V.1 V'.1 h (δ a) ∈ (N.comap φ).ideal V' := by
    rw [← hext]; exact hstab
  exact germ_mem_of_appLE_mem φ N V V' h x hxV'' (δ a) (φ x) rfl hx hb

/-- Membership of the image of a ring element in an ideal extended to a localization at a prime. -/
private theorem algebraMap_mem_map_iff' {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal R) [P.IsPrime] [IsLocalization.AtPrime S P] (I : Ideal R) (a : R) :
    algebraMap R S a ∈ I.map (algebraMap R S) ↔ ∃ t : R, t ∉ P ∧ t * a ∈ I := by
  rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl]
  constructor
  · rintro ⟨⟨i, m⟩, h⟩
    rw [← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨c * m, (c * m).2, ?_⟩
    have : (c : R) * m * a = c * i := by
      calc (c : R) * m * a = c * (a * m) := by ring
        _ = _ := hc
    rw [this]
    exact I.mul_mem_left _ i.2
  · rintro ⟨t, ht, hta⟩
    refine ⟨⟨⟨t * a, hta⟩, ⟨t, ht⟩⟩, ?_⟩
    simp only [map_mul]
    ring

/-- Away from the non-monomial locus of `K`, the germ of a logarithmic derivation preserves the
stalk of `K`. -/
private theorem germ_deriv_mem_stalk (K : W.IdealSheafData) {y : W}
    (hy : y ∉ nonMonomialLocus sB DB f DW K) (V : W.affineOpens) (hyV : y ∈ V.1)
    (δ : letI := Mori.sectionAlgebra (f ≫ sB) V.1; Derivation k Γ(W, V.1) Γ(W, V.1))
    (hδ : letI := Mori.sectionAlgebra (f ≫ sB) V.1; ∀ a ∈ DW.ideal V, δ a ∈ DW.ideal V)
    (s : Γ(W, V.1)) (hs : (W.presheaf.germ V.1 y hyV).hom s ∈ IdealSheafData.stalk K y) :
    (W.presheaf.germ V.1 y hyV).hom (δ s) ∈ IdealSheafData.stalk K y := by
  letI := Mori.sectionAlgebra (f ≫ sB) V.1
  obtain ⟨O, hyO, hmon⟩ : ∃ O : W.Opens, y ∈ O ∧
      IsMonomialIdeal sB DB (O.ι ≫ f) (DW.comap O.ι) (K.comap O.ι) := by
    simp only [nonMonomialLocus, Set.mem_setOf_eq, not_forall, not_not] at hy
    obtain ⟨O, hO, h⟩ := hy
    exact ⟨O, hO, h⟩
  rw [IdealSheafData.stalk_eq_map_germ K y V hyV] at hs ⊢
  letI : Algebra Γ(W, V.1) (W.presheaf.stalk y) := (W.presheaf.germ V.1 y hyV).hom.toAlgebra
  haveI := V.2.isLocalization_stalk ⟨y, hyV⟩
  obtain ⟨t, ht, hts⟩ := (algebraMap_mem_map_iff' (V.2.primeIdealOf ⟨y, hyV⟩).asIdeal _ s).1 hs
  have h1 : (W.presheaf.germ V.1 y hyV).hom (δ (t * s)) ∈
      (K.ideal V).map (W.presheaf.germ V.1 y hyV).hom :=
    germ_deriv_mem_of_comap_monomial O.ι K hmon V δ hδ (t * s) hts ⟨y, hyO⟩ hyV
  have hu : IsUnit (algebraMap Γ(W, V.1) (W.presheaf.stalk y) t) :=
    IsLocalization.map_units (W.presheaf.stalk y)
      (⟨t, ht⟩ : (V.2.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul] at h1
  have h2 : (W.presheaf.germ V.1 y hyV).hom s * (W.presheaf.germ V.1 y hyV).hom (δ t) ∈
      (K.ideal V).map (W.presheaf.germ V.1 y hyV).hom := Ideal.mul_mem_right _ _ hs
  have h3 := (Submodule.add_mem_iff_left _ h2).1 h1
  have h4 := Ideal.mul_mem_left _ (↑hu.unit⁻¹ : W.presheaf.stalk y) h3
  rwa [← mul_assoc, show (↑hu.unit⁻¹ : W.presheaf.stalk y) *
    (W.presheaf.germ V.1 y hyV).hom t = 1 from hu.val_inv_mul, one_mul] at h4

/-- The kernel of `𝒪_{W,w} → ∏_{y ∈ Y₀} 𝒪_{W,y} / 𝒦_y` is stable under the germs of the
logarithmic derivations. -/
private theorem germ_deriv_mem_iInf (K : W.IdealSheafData) {w : W} {Y₀ : Set W}
    (hY : ∀ y ∈ Y₀, y ⤳ w) (hN : Disjoint Y₀ (nonMonomialLocus sB DB f DW K))
    (V : W.affineOpens) (hwV : w ∈ V.1)
    (δ : letI := Mori.sectionAlgebra (f ≫ sB) V.1; Derivation k Γ(W, V.1) Γ(W, V.1))
    (hδ : letI := Mori.sectionAlgebra (f ≫ sB) V.1; ∀ a ∈ DW.ideal V, δ a ∈ DW.ideal V)
    (s : Γ(W, V.1))
    (hs : (W.presheaf.germ V.1 w hwV).hom s ∈ ⨅ (y : W) (hy : y ∈ Y₀),
      (IdealSheafData.stalk K y).comap (W.presheaf.stalkSpecializes (hY y hy)).hom) :
    (W.presheaf.germ V.1 w hwV).hom (δ s) ∈ ⨅ (y : W) (hy : y ∈ Y₀),
      (IdealSheafData.stalk K y).comap (W.presheaf.stalkSpecializes (hY y hy)).hom := by
  simp only [Submodule.mem_iInf, Ideal.mem_comap] at hs ⊢
  intro y hy
  have hyV : y ∈ V.1 := (hY y hy).mem_open V.1.isOpen hwV
  have hgerm : ∀ a : Γ(W, V.1), (W.presheaf.stalkSpecializes (hY y hy)).hom
      ((W.presheaf.germ V.1 w hwV).hom a) = (W.presheaf.germ V.1 y hyV).hom a := fun a =>
    congrArg (fun F => F.hom a) (W.presheaf.germ_stalkSpecializes hwV (hY y hy))
  have hs' := hs y hy
  rw [hgerm] at hs'
  rw [hgerm]
  exact germ_deriv_mem_stalk K (Set.disjoint_left.1 hN hy) V hyV δ hδ s hs'

/-- The module of absolute logarithmic derivations over an affine open of a log smooth scheme is
finitely generated. -/
private theorem fg_absoluteLogDerivations (hW : IsLogSmoothOver sB DB f DW) (V : W.affineOpens) :
    (absoluteLogDerivations sB f DW V).FG := by
  letI := Mori.sectionAlgebra (f ≫ sB) V.1
  obtain ⟨hNoeth, hFP⟩ := hW.noetherian_and_finitePresentation V
  haveI := hNoeth
  haveI : Module.Finite Γ(W, V.1) Ω[Γ(W, V.1)⁄k] := inferInstance
  haveI : IsNoetherian Γ(W, V.1) (Derivation k Γ(W, V.1) Γ(W, V.1)) :=
    isNoetherian_of_linearEquiv (KaehlerDifferential.linearMapEquivDerivation k Γ(W, V.1))
  exact IsNoetherian.noetherian _

/-- If `t · δ(s) ∈ I` for the generators `δ` of a module of derivations and `s` of an ideal `I`,
then `t · δ(j) ∈ I` for all `δ` in the module and `j ∈ I`. -/
private theorem mul_deriv_mem_of_span {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (I : Ideal A) (t : A) (S : Set A) (hS : I = Ideal.span S) (Δ : Set (Derivation R A A))
    (h : ∀ δ ∈ Δ, ∀ s ∈ S, t * δ s ∈ I) :
    ∀ δ ∈ Submodule.span A Δ, ∀ j ∈ I, t * δ j ∈ I := by
  intro δ hδ
  induction hδ using Submodule.span_induction with
  | mem δ hδ =>
    intro j hj
    rw [hS] at hj
    induction hj using Submodule.span_induction with
    | mem s hs => exact h δ hδ s hs
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact I.add_mem hx hy
    | smul c x hxm hx =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
        show t * (c * δ x) = c * (t * δ x) by ring,
        show t * (x * δ c) = (t * δ c) * x by ring]
      exact I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ (by rw [hS]; exact hxm))
  | zero => intro j _; simp
  | add x y _ _ hx hy => intro j hj; rw [Derivation.add_apply, mul_add]; exact I.add_mem (hx j hj) (hy j hj)
  | smul c x _ hx =>
    intro j hj
    rw [Derivation.smul_apply, smul_eq_mul, show t * (c * x j) = c * (t * x j) by ring]
    exact I.mul_mem_left _ (hx j hj)

/-- The restriction of a boundary to an open subscheme is reduced, hence radical. -/
private theorem radical_comap_opens_eq (hW : IsLogSmoothOver sB DB f DW) (O : W.Opens) :
    (DW.comap O.ι).radical = DW.comap O.ι := by
  haveI : IsLocallyNoetherian W := ⟨fun V => (hW.noetherian_and_finitePresentation V).1⟩
  haveI := hW.isReduced
  haveI : IsReduced (DW.comap O.ι).subscheme := isReduced_comap_subscheme O.ι DW
  have h1 := Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme (DW.comap O.ι)
    (DW.comap O.ι).support rfl
  exact (h1.trans (Scheme.IdealSheafData.vanishingIdeal_support (I := DW.comap O.ι))).symm

end Aux

section Gen

/-- On the basic open of `t`, the restriction of `t` is a unit. -/
private theorem isUnit_appLE_basicOpen {W : Scheme.{u}} (V : W.Opens) (t : Γ(W, V))
    (V₂ : (W.basicOpen t).toScheme.Opens) (h : V₂ ≤ (W.basicOpen t).ι ⁻¹ᵁ V) :
    IsUnit ((W.basicOpen t).ι.appLE V V₂ h t) := by
  have hb : V₂ ≤ (W.basicOpen t).toScheme.basicOpen ((W.basicOpen t).ι.app V t) := by
    rw [← Scheme.preimage_basicOpen]
    intro x _
    show (W.basicOpen t).ι x ∈ W.basicOpen t
    exact (x.2)
  have := (RingedSpace.isUnit_res_basicOpen (W.basicOpen t).toScheme.toRingedSpace
    ((W.basicOpen t).ι.app V t)).map ((W.basicOpen t).toScheme.presheaf.map (homOfLE hb).op).hom
  convert this using 1
  simp only [Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply]
  show _ = ConcreteCategory.hom ((W.basicOpen t).toScheme.presheaf.map (homOfLE hb).op)
    (ConcreteCategory.hom ((W.basicOpen t).toScheme.presheaf.map
      (homOfLE (Scheme.basicOpen_le _ _)).op) _)
  conv_rhs => rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The sections over `V₂` of the ideal sheaf on an affine open subscheme `O ⊆ V` generated by
an ideal of `Γ(X, V)`. -/
private theorem ofIdealTop_ideal_appLE {X : Scheme.{u}} (O : X.Opens) [IsAffine O.toScheme]
    (V : X.Opens) (hOV : O ≤ V) (I : Ideal Γ(X, V)) (V₂ : O.toScheme.affineOpens)
    (h : V₂.1 ≤ O.ι ⁻¹ᵁ V) :
    (Scheme.IdealSheafData.ofIdealTop
      (I.map (O.ι.appLE V ⊤ (fun x _ => hOV x.2)).hom)).ideal V₂ =
      I.map (O.ι.appLE V V₂.1 h).hom := by
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map]
  congr 1
  exact congrArg (fun F => F.hom) (Scheme.Hom.appLE_map O.ι (fun x _ => hOV x.2)
    (homOfLE (le_top : V₂.1 ≤ ⊤)).op)

/-- The stalk of the ideal sheaf on an affine open subscheme generated by an ideal of `Γ(X, V)`,
transported to the stalk of `X`, is the extension of that ideal. -/
private theorem stalk_ofIdealTop_comap {X : Scheme.{u}} (O : X.Opens) [IsAffine O.toScheme]
    (V : X.Opens) (hOV : O ≤ V) (I : Ideal Γ(X, V)) (w : X) (hw : w ∈ O) (hwV : w ∈ V) :
    (IdealSheafData.stalk (Scheme.IdealSheafData.ofIdealTop
      (I.map (O.ι.appLE V ⊤ (fun x _ => hOV x.2)).hom)) ⟨w, hw⟩).comap
        (O.stalkIso ⟨w, hw⟩).inv.hom = I.map (X.presheaf.germ V w hwV).hom := by
  let U : O.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let x : O := ⟨w, hw⟩
  rw [IdealSheafData.stalk_eq_map_germ _ x U trivial,
    ofIdealTop_ideal_appLE O V hOV I U (fun x _ => hOV x.2), Ideal.map_map]
  have key : ∀ a : Γ(X, V), (O.toScheme.presheaf.germ ⊤ x trivial).hom
      (O.ι.appLE V ⊤ (fun x _ => hOV x.2) a) =
      (O.stalkIso x).inv.hom ((X.presheaf.germ V w hwV).hom a) := by
    intro a
    rw [Scheme.Opens.stalkIso_inv]
    have h1 := Scheme.Hom.germ_stalkMap_apply O.ι V x hwV a
    exact (TopCat.Presheaf.germ_res_apply O.toScheme.presheaf
      (homOfLE (fun y _ => hOV y.2 : (⊤ : O.toScheme.Opens) ≤ O.ι ⁻¹ᵁ V)) x _ _).trans h1.symm
  have hbij : Function.Bijective (O.stalkIso x).inv.hom :=
    ConcreteCategory.bijective_of_isIso (O.stalkIso x).inv
  have e : (O.toScheme.presheaf.germ ⊤ x trivial).hom.comp
      (O.ι.appLE V ⊤ (fun x _ => hOV x.2)).hom =
      (O.stalkIso x).inv.hom.comp (X.presheaf.germ V w hwV).hom :=
    RingHom.ext key
  rw [e, ← Ideal.map_map, Ideal.comap_map_of_bijective _ hbij]

end Gen

/-- **Schematic closures of monomial subschemes are monomial.** Let `(W, D_W, f)` be a log smooth
`B`-scheme over an algebraically closed field of characteristic zero, `𝒦` an ideal sheaf on `W`,
`w ∈ W`, and `Y₀` a set of generizations of `w` disjoint from the non-monomial locus `N(𝒦)`.
Then the kernel `J'` of `𝒪_{W,w} → ∏_{y ∈ Y₀} 𝒪_{W,y} / 𝒦_y` is the stalk at `w` of a monomial
ideal `𝒥` on some open neighbourhood `O` of `w`. -/
@[mmp "lem_tzn1_or_closure_monomial"]
public theorem IsLogSmoothOver.exists_isMonomialIdeal_stalk_eq_iInf_comap_stalk {k : Type u}
    [Field k] [IsAlgClosed k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) (K : W.IdealSheafData) (w : W) (Y₀ : Set W)
    (hY : ∀ y ∈ Y₀, y ⤳ w) (hN : Disjoint Y₀ (nonMonomialLocus sB DB f DW K)) :
    ∃ (O : W.Opens) (hw : w ∈ O) (J : O.toScheme.IdealSheafData),
      IsMonomialIdeal sB DB (O.ι ≫ f) (DW.comap O.ι) J ∧
        (IdealSheafData.stalk J ⟨w, hw⟩).comap (O.stalkIso ⟨w, hw⟩).inv.hom =
          ⨅ (y : W) (hy : y ∈ Y₀),
            (IdealSheafData.stalk K y).comap (W.presheaf.stalkSpecializes (hY y hy)).hom := by
  classical
  obtain ⟨V₀, hV₀, hwV, -⟩ := exists_isAffineOpen_mem_and_subset (x := w) (U := ⊤) trivial
  let V : W.affineOpens := ⟨V₀, hV₀⟩
  letI := Mori.sectionAlgebra (f ≫ sB) V.1
  obtain ⟨hNoeth, -⟩ := hW.noetherian_and_finitePresentation V
  haveI := hNoeth
  set J' : Ideal (W.presheaf.stalk w) := ⨅ (y : W) (hy : y ∈ Y₀),
    (IdealSheafData.stalk K y).comap (W.presheaf.stalkSpecializes (hY y hy)).hom with hJ'
  letI : Algebra Γ(W, V.1) (W.presheaf.stalk w) := (W.presheaf.germ V.1 w hwV).hom.toAlgebra
  haveI := V.2.isLocalization_stalk ⟨w, hwV⟩
  haveI hP : (V.2.primeIdealOf ⟨w, hwV⟩).asIdeal.IsPrime := (V.2.primeIdealOf ⟨w, hwV⟩).isPrime
  let P := (V.2.primeIdealOf ⟨w, hwV⟩).asIdeal
  let I : Ideal Γ(W, V.1) := J'.comap (W.presheaf.germ V.1 w hwV).hom
  have hI : I.map (W.presheaf.germ V.1 w hwV).hom = J' :=
    IsLocalization.map_comap P.primeCompl _ J'
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  obtain ⟨Δ, hΔ⟩ := fg_absoluteLogDerivations hW V
  have hkey : ∀ δ ∈ Δ, ∀ s ∈ S, ∃ t : Γ(W, V.1), t ∉ P ∧ t * δ s ∈ I := by
    intro δ hδ s hs
    have hδ' : δ ∈ absoluteLogDerivations sB f DW V := hΔ ▸ Submodule.subset_span hδ
    have hsI : s ∈ I := hS ▸ Ideal.subset_span hs
    have hsJ : (W.presheaf.germ V.1 w hwV).hom s ∈ J' := hsI
    have := germ_deriv_mem_iInf K hY hN V hwV δ
      ((Resolution.mem_logDerivations_iff _ _ _ δ).1 hδ') s hsJ
    have h2 : (W.presheaf.germ V.1 w hwV).hom (δ s) ∈ J' := this
    rw [← hI] at h2
    exact (algebraMap_mem_map_iff' P I (δ s)).1 h2
  choose! T hT using hkey
  let t : Γ(W, V.1) := ∏ δ ∈ Δ, ∏ s ∈ S, T δ s
  have ht : t ∉ P := by
    intro h
    rw [Ideal.IsPrime.prod_mem_iff] at h
    obtain ⟨δ, hδ, h⟩ := h
    rw [Ideal.IsPrime.prod_mem_iff] at h
    obtain ⟨s, hs, h⟩ := h
    exact (hT δ hδ s hs).1 h
  have htI : ∀ δ ∈ (Δ : Set (Derivation k Γ(W, V.1) Γ(W, V.1))), ∀ s ∈ (S : Set Γ(W, V.1)),
      t * δ s ∈ I := by
    intro δ hδ s hs
    obtain ⟨a, ha⟩ : T δ s ∣ t :=
      (Finset.dvd_prod_of_mem (fun s => T δ s) hs).trans
        (Finset.dvd_prod_of_mem (fun δ => ∏ s ∈ S, T δ s) hδ)
    rw [ha, show T δ s * a * δ s = a * (T δ s * δ s) by ring]
    exact I.mul_mem_left _ (hT δ hδ s hs).2
  have hmain := mul_deriv_mem_of_span I t (S : Set Γ(W, V.1)) hS.symm
    (Δ : Set (Derivation k Γ(W, V.1) Γ(W, V.1))) htI
  rw [hΔ] at hmain
  have hwO : w ∈ W.basicOpen t := by
    have h1 := V.2.fromSpec_preimage_basicOpen t
    have h3 : (V.2.primeIdealOf ⟨w, hwV⟩ : PrimeSpectrum Γ(W, V.1)) ∈
        (V.2.fromSpec ⁻¹ᵁ W.basicOpen t) := by
      rw [h1]; exact ht
    have h4 := V.2.fromSpec_primeIdealOf ⟨w, hwV⟩
    have h3' : V.2.fromSpec (V.2.primeIdealOf ⟨w, hwV⟩) ∈ W.basicOpen t := h3
    rw [h4] at h3'
    exact h3'
  have hOV : W.basicOpen t ≤ V.1 := W.basicOpen_le t
  haveI : IsAffine (W.basicOpen t).toScheme := V.2.basicOpen t
  refine ⟨W.basicOpen t, hwO, Scheme.IdealSheafData.ofIdealTop
    (I.map ((W.basicOpen t).ι.appLE V.1 ⊤ (fun x _ => hOV x.2)).hom), ?_, ?_⟩
  · have hrad := radical_comap_opens_eq hW (W.basicOpen t)
    have hO : IsLogSmoothOver sB DB ((W.basicOpen t).ι ≫ f) (DW.comap (W.basicOpen t).ι) := by
      have := hW.comp_of_smooth (W.basicOpen t).ι
      rwa [hrad] at this
    rw [hO.isMonomialIdeal_iff]
    intro V₂
    letI := Mori.sectionAlgebra (((W.basicOpen t).ι ≫ f) ≫ sB) V₂.1
    intro δ₂ hδ₂ a ha
    have hle : V₂.1 ≤ (W.basicOpen t).ι ⁻¹ᵁ V.1 := fun x _ => hOV x.2
    have hspan := hW.span_extensions_absoluteLogDerivations (W.basicOpen t).ι V V₂ hle
    rw [hrad] at hspan
    rw [← hspan] at hδ₂
    rw [ofIdealTop_ideal_appLE (W.basicOpen t) V.1 hOV I V₂ hle] at ha ⊢
    revert a
    induction hδ₂ using Submodule.span_induction with
    | mem δ' hδ'mem =>
      obtain ⟨δ₀, hδ₀, hext⟩ := hδ'mem
      intro a ha
      induction ha using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨j, hj, rfl⟩ := hb
        rw [hext]
        have h1 := hmain δ₀ hδ₀ j hj
        have hu := isUnit_appLE_basicOpen V.1 t V₂.1 hle
        have h2 : (W.basicOpen t).ι.appLE V.1 V₂.1 hle (t * δ₀ j) ∈
            I.map ((W.basicOpen t).ι.appLE V.1 V₂.1 hle).hom := Ideal.mem_map_of_mem _ h1
        rw [map_mul] at h2
        have h4 := Ideal.mul_mem_left _ (↑hu.unit⁻¹ : Γ(W.basicOpen t, V₂.1)) h2
        rwa [← mul_assoc, show (↑hu.unit⁻¹ : Γ(W.basicOpen t, V₂.1)) *
          (W.basicOpen t).ι.appLE V.1 V₂.1 hle t = 1 from hu.val_inv_mul, one_mul] at h4
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x hxm hx =>
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hxm)
    | zero => intro a _; simp
    | add x y _ _ hx hy =>
      intro a ha; rw [Derivation.add_apply]; exact add_mem (hx a ha) (hy a ha)
    | smul c x _ hx =>
      intro a ha; rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hx a ha)
  · rw [stalk_ofIdealTop_comap (W.basicOpen t) V.1 hOV I w hwO hwV, hI]

end MMP
