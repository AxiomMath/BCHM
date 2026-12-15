module
public import MMP.AlgebraicGeometry.Toroidal.LogOrder.RelativeLogOrder
public import MMP.AlgebraicGeometry.Toroidal.Submanifold.LogDerivationsLiftPrincipalOpen
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp

/-!
# The logarithmic order does not drop on restriction to a `B`-submanifold

Let `(W, D_W, f)` be a log smooth `B`-scheme over a field `k` of characteristic zero
(`IsLogSmoothOver`) and `H ⊆ W` a `B`-submanifold (`IsSubmanifoldOverBase`), which is itself a
log smooth `B`-scheme with boundary `(D_W ∩ H)_red` and structure morphism `f|_H`
(`IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase`). For an ideal sheaf `𝒳 ⊆ 𝒪_W` and a
point `w ∈ H`, the relative logarithmic order of the restricted ideal `𝒳𝒪_H` at `w` is at least
that of `𝒳`: `logord_{𝒳𝒪_H/B}(w) ≥ logord_{𝒳/B}(w)`.

Near `w` every log derivation of `H` over `B` is the restriction of a log derivation of `W` over
`B` preserving `𝓘_H`, so every generator `P̄(x|_H)` of `𝒟^{(≤ j)}_{H/B}(𝒳𝒪_H)` is the restriction
`P(x)|_H` of a generator of `𝒟^{(≤ j)}_{W/B}(𝒳)`. Hence the stalk of the former at `w` lies in the
image of the stalk of the latter, which is proper for `j < logord_{𝒳/B}(w)`.

## Main results

* `IsLogSmoothOver.logOrder_le_logOrder_comap_of_isSubmanifoldOverBase`:
  `logOrder f D_W 𝒳 w ≤ logOrder (f|_H) D_H (𝒳𝒪_H) w` for `w ∈ H`.

## Implementation notes

* The submanifold `H` is given by its ideal sheaf `H : W.IdealSheafData`, with underlying scheme
  `H.subscheme` and closed immersion `H.subschemeι`. A point `w ∈ H` is a point
  `w : H.subscheme`, whose image in `W` is `H.subschemeι w`.
* The restricted ideal `𝒳𝒪_H` is the inverse image ideal sheaf `𝒳.comap H.subschemeι`; the
  morphism `f|_H` is `H.subschemeι ≫ f` and the boundary `D_H = (D_W ∩ H)_red` is
  `(D_W.comap H.subschemeι).radical`, as in `IsLogSmoothOver.subscheme_of_isSubmanifoldOverBase`.
* [ATW20] assume `𝒳` coherent. This is automatic: `W` is locally of finite type over `k`, hence
  locally Noetherian, so every quasi-coherent ideal sheaf on it is coherent.
* [ATW20] work over `ℂ`; here `k` is any field of characteristic zero, as in the lifting of log
  derivations from `H` to `W` on which the proof rests.

## References

* [ATW20]: D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and
  principalization of ideals*, arXiv:2003.03659
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace LogOrdRestrAux

private theorem appLE_congr_hom' {X Y : Scheme.{u}} {p q : X ⟶ Y} (e : p = q) {U : Y.Opens}
    {V : X.Opens} (h : V ≤ p ⁻¹ᵁ U) (h' : V ≤ q ⁻¹ᵁ U) :
    p.appLE U V h = q.appLE U V h' := by
  subst e; rfl

private theorem topIso_inv_app {Y W : Scheme.{u}} (ι : Y ⟶ W) (Wa : W.Opens) (y : Γ(W, Wa)) :
    (ι ⁻¹ᵁ Wa).topIso.inv.hom (ι.app Wa y) = (ι ∣_ Wa).app ⊤ (Wa.topIso.inv.hom y) := by
  have e : (ι ∣_ Wa) ≫ Wa.ι = (ι ⁻¹ᵁ Wa).ι ≫ ι := morphismRestrict_ι ι Wa
  have hA : (ι ⁻¹ᵁ Wa).topIso.inv = (ι ⁻¹ᵁ Wa).ι.appLE (ι ⁻¹ᵁ Wa) ⊤ (by simp) := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  have hB : Wa.topIso.inv = Wa.ι.appLE Wa ⊤ (by simp) := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]; rfl
  have h1 := Scheme.Hom.appLE_comp_appLE ((ι ⁻¹ᵁ Wa).ι) ι Wa (ι ⁻¹ᵁ Wa) ⊤ le_rfl (by simp)
  have h2 := Scheme.Hom.appLE_comp_appLE (ι ∣_ Wa) Wa.ι Wa ⊤ ⊤ (by simp) (by simp)
  rw [hA, hB, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
  rw [← CommRingCat.comp_apply, h1, ← CommRingCat.comp_apply]
  exact congrArg (fun t => t.hom y)
    ((appLE_congr_hom' e.symm (U := Wa) (V := ⊤) (by simp) (by simp)).trans h2.symm)

private theorem compat {Y W B : Scheme.{u}} (ι : Y ⟶ W) (f : W ⟶ B) (Wa : W.Opens)
    (δbar : (PresheafOfModulesOfCommRing.unit (ι ⁻¹ᵁ Wa).toScheme.presheaf).Derivation
      ((ι ⁻¹ᵁ Wa).ι ≫ ι ≫ f).c)
    (δ : (PresheafOfModulesOfCommRing.unit Wa.toScheme.presheaf).Derivation (Wa.ι ≫ f).c)
    (hdl : ∀ (V : Wa.toScheme.Opens) (s : Γ(Wa.toScheme, V)),
      δbar.d (X := op ((ι ∣_ Wa) ⁻¹ᵁ V)) ((ι ∣_ Wa).app V s) =
        (ι ∣_ Wa).app V (δ.d (X := op V) s))
    (y : Γ(W, Wa)) :
    (ι ⁻¹ᵁ Wa).topIso.hom (δbar.d (X := op ⊤) ((ι ⁻¹ᵁ Wa).topIso.inv (ι.app Wa y))) =
      ι.app Wa (Wa.topIso.hom (δ.d (X := op ⊤) (Wa.topIso.inv y))) := by
  rw [topIso_inv_app]
  have h1 := hdl ⊤ (Wa.topIso.inv y)
  have h2 := topIso_inv_app ι Wa (Wa.topIso.hom (δ.d (X := op ⊤) (Wa.topIso.inv y)))
  have e3 : ∀ t : Γ(Wa.toScheme, ⊤), Wa.topIso.inv.hom (Wa.topIso.hom t) = t :=
    fun t => Iso.hom_inv_id_apply _ _
  have h2' : (ι ⁻¹ᵁ Wa).topIso.inv.hom
      (ι.app Wa (Wa.topIso.hom (δ.d (X := op ⊤) (Wa.topIso.inv y)))) =
      (ι ∣_ Wa).app ⊤ (δ.d (X := op ⊤) (Wa.topIso.inv y)) :=
    h2.trans (congrArg (fun x => (ι ∣_ Wa).app ⊤ x) (e3 _))
  erw [h1]
  rw [← h2']
  exact Iso.inv_hom_id_apply _ _

/-- Derivations of `S` that restrict along `φ` to derivations of `R` raising the filtration `M` by
one raise the filtration of the extended ideals by one. -/
private theorem foldr_mem_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (M : ℕ → Ideal R) (hmono : ∀ k, M k ≤ M (k + 1)) (Gs : Set (Derivation ℤ R R))
    (hstep : ∀ d' ∈ Gs, ∀ k, ∀ x ∈ M k, d' x ∈ M (k + 1))
    (l : List (Derivation ℤ S S))
    (hl : ∀ d ∈ l, ∃ d' ∈ Gs, ∀ y, d (φ y) = φ (d' y)) (k : ℕ) (x : S)
    (hx : x ∈ (M k).map φ) :
    l.foldr (fun d h => d h) x ∈ (M (k + l.length)).map φ := by
  have step : ∀ (d : Derivation ℤ S S), (∃ d' ∈ Gs, ∀ y, d (φ y) = φ (d' y)) →
      ∀ k, ∀ x ∈ (M k).map φ, d x ∈ (M (k + 1)).map φ := by
    rintro d ⟨d', hd', hdd'⟩ k x hx
    unfold Ideal.map at hx ⊢
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [hdd']
      exact Ideal.subset_span ⟨d' a, hstep d' hd' k a ha, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
    | smul c x hxm hx =>
      rw [smul_eq_mul, Derivation.leibniz]
      refine Ideal.add_mem _ ?_ ?_
      · simp only [smul_eq_mul]
        exact Ideal.mul_mem_left _ _ hx
      · simp only [smul_eq_mul]
        refine Ideal.mul_mem_right _ _ ?_
        exact Ideal.span_mono (Set.image_mono (hmono k)) hxm
  induction l generalizing k x with
  | nil => simpa using hx
  | cons d l ih =>
    simp only [List.foldr_cons, List.length_cons]
    rw [show k + (l.length + 1) = k + l.length + 1 by omega]
    exact step d (hl d (by simp)) _ _ (ih (fun e he => hl e (by simp [he])) k x hx)

open DerivCompAux in
/-- Near a point `h` of `H`, on the preimage of a suitable principal open of `W`, the derivative
ideal of the restricted ideal `𝒳𝒪_H` is contained in the restriction of that of `𝒳`. -/
private theorem local_ideal_le {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {H : W.IdealSheafData} {n : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H n) (X : W.IdealSheafData) (j : ℕ)
    (R : B.affineOpens) (U : W.affineOpens) (hUR : U.1 ≤ f ⁻¹ᵁ R.1)
    (h : H.subscheme) (hh : H.subschemeι h ∈ U.1) :
    ∃ a : Γ(W, U.1), H.subschemeι h ∈ W.basicOpen a ∧
      ∃ hV : IsAffineOpen (H.subschemeι ⁻¹ᵁ W.basicOpen a),
      IsGood (H.subschemeι ≫ f) (⟨_, hV⟩ : H.subscheme.affineOpens) ∧
      (logDerivativeIdeal (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical j
        (X.comap H.subschemeι)).ideal ⟨_, hV⟩ ≤
        ((logDerivativeIdeal f DW j X).comap H.subschemeι).ideal ⟨_, hV⟩ := by
  have hH' := hW.subscheme_of_isSubmanifoldOverBase hH
  obtain ⟨a, haW, hlift⟩ :=
    hW.exists_basicOpen_logDerivation_lift_of_isSubmanifoldOverBase hH R U hUR h hh
  have hWaaff : IsAffineOpen (W.basicOpen a) := U.2.basicOpen a
  have hV : IsAffineOpen (H.subschemeι ⁻¹ᵁ W.basicOpen a) :=
    IsAffineHom.isAffine_preimage _ hWaaff
  have hgood : IsGood (H.subschemeι ≫ f) (⟨_, hV⟩ : H.subscheme.affineOpens) := by
    refine ⟨R, fun z hz => ?_⟩
    have : H.subschemeι z ∈ W.basicOpen a := hz
    exact hUR (W.basicOpen_le a this)
  refine ⟨a, haW, hV, hgood, ?_⟩
  set ι := H.subschemeι with hι
  set Wa := W.basicOpen a with hWa
  let Vb : H.subscheme.affineOpens := ⟨ι ⁻¹ᵁ Wa, hV⟩
  let Wa' : W.affineOpens := ⟨Wa, hWaaff⟩
  have hJ : InS f DW j X (logDerivativeIdeal f DW j X) := by
    rw [logDerivativeIdeal_eq_Qsheaf hW X j]
    exact Qsheaf_mem hW X j
  have hle : Aid f DW X j Wa' ≤ (logDerivativeIdeal f DW j X).ideal Wa' :=
    Aid_le_of_InS hJ Wa'
  rw [logDerivativeIdeal_eq_Qsheaf hH', Qsheaf_ideal_of_good hH' _ _ Vb hgood]
  rw [Scheme.IdealSheafData.ideal_comap_of_isAffineOpen _ ι Wa' Vb le_rfl]
  refine le_trans ?_ (Ideal.map_mono hle)
  refine Ideal.span_le.2 ?_
  rintro x ⟨l, hl, hdl, g, hg, rfl⟩
  have hl' : ∀ d ∈ l, ∃ d' ∈ Gset f DW Wa', ∀ y : Γ(W, Wa),
      d ((ι.app Wa).hom y) = (ι.app Wa).hom (d' y) := by
    intro d hd
    obtain ⟨δbar, hlogbar, hdd⟩ := hdl d hd
    obtain ⟨δ, hlogδ, -, hdl'⟩ := hlift δbar hlogbar
    refine ⟨conjDer Wa'.1.topIso.commRingCatIsoToRingEquiv (derAt δ ⊤),
      ⟨δ, hlogδ, fun a => rfl⟩, fun y => ?_⟩
    rw [hdd]
    exact compat ι f Wa δbar δ hdl' y
  have e : ι.appLE Wa (ι ⁻¹ᵁ Wa) le_rfl = ι.app Wa := (Scheme.Hom.app_eq_appLE ι).symm
  have hg0 : g ∈ (Aid f DW X 0 Wa').map (ι.app Wa).hom := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isAffineOpen X ι Wa' Vb le_rfl] at hg
    rw [e] at hg
    exact Ideal.map_mono (ideal_le_Aid X 0 Wa') hg
  have key := foldr_mem_map (ι.app Wa).hom (fun k => Aid f DW X k Wa')
    (fun k => Aid_mono X (Nat.le_succ k) Wa') (Gset f DW Wa')
    (fun d' hd' k x hx => Gset_apply_mem_Aid hd' hx) l hl' 0 g hg0
  have key2 := Ideal.map_mono (f := (ι.app Wa).hom) (Aid_mono (f := f) (DW := DW) X
    (show 0 + l.length ≤ j by omega) Wa') key
  rw [e]
  exact key2

/-- The derivative ideal of the restricted ideal `𝒳𝒪_H` on `H` is contained in the restriction of
the derivative ideal of `𝒳` on `W`. -/
private theorem logDerivativeIdeal_le_comap {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {H : W.IdealSheafData} {n : ℕ}
    (hH : IsSubmanifoldOverBase sB DB f DW H n) (X : W.IdealSheafData) (j : ℕ) :
    logDerivativeIdeal (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical j
        (X.comap H.subschemeι) ≤
      (logDerivativeIdeal f DW j X).comap H.subschemeι := by
  have h : ∀ p : H.subscheme, ∃ V : H.subscheme.affineOpens, p ∈ V.1 ∧
      (logDerivativeIdeal (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical j
        (X.comap H.subschemeι)).ideal V ≤
        ((logDerivativeIdeal f DW j X).comap H.subschemeι).ideal V := by
    intro p
    obtain ⟨R, hR, hpR, -⟩ := exists_isAffineOpen_mem_and_subset (X := B)
      (x := f (H.subschemeι p)) (U := ⊤) trivial
    obtain ⟨U, hU, hpU, hsub⟩ := exists_isAffineOpen_mem_and_subset (X := W)
      (x := H.subschemeι p) (U := f ⁻¹ᵁ R) hpR
    obtain ⟨a, haW, hV, -, hle⟩ := local_ideal_le hW hH X j ⟨R, hR⟩ ⟨U, hU⟩ hsub p hpU
    exact ⟨⟨_, hV⟩, haW, hle⟩
  choose V hpV hle using h
  refine Scheme.IdealSheafData.le_of_iSup_eq_top V ?_ hle
  exact eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hpV x⟩

end LogOrdRestrAux

/-- *The log order does not drop on restriction*: if `H` is a `B`-submanifold of a log smooth
`B`-scheme `(W, D_W, f)` over a field of characteristic zero, `𝒳` is an ideal sheaf on `W` and
`w` is a point of `H`, then the relative logarithmic order of `𝒳` at `w` is at most that of the
restricted ideal `𝒳𝒪_H` on the log smooth `B`-scheme `(H, (D_W ∩ H)_red, f|_H)`. -/
@[mmp "lem_tzn1_mk_log_order_restriction"]
public theorem IsLogSmoothOver.logOrder_le_logOrder_comap_of_isSubmanifoldOverBase
    {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {H : W.IdealSheafData} {n : ℕ} (hH : IsSubmanifoldOverBase sB DB f DW H n)
    (X : W.IdealSheafData) (w : H.subscheme) :
    logOrder f DW X (H.subschemeι w) ≤
      logOrder (H.subschemeι ≫ f) (DW.comap H.subschemeι).radical (X.comap H.subschemeι) w := by
  unfold logOrder
  refine le_iInf₂ fun j hj => iInf₂_le j ?_
  rw [IdealSheafData.stalk_eq_top_iff_notMem_support] at hj ⊢
  intro hmem
  apply hj
  refine Scheme.IdealSheafData.support_antitone
    (LogOrdRestrAux.logDerivativeIdeal_le_comap hW hH X j) ?_
  rw [Scheme.IdealSheafData.support_comap]
  exact hmem

end MMP

end
