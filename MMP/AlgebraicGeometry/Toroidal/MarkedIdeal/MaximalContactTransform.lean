module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.AdmissibleCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ControlledTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.MaximalContact
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ControlledTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformSubmanifold
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionIdeal
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.Coherent
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.BasicOpenRestriction
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionAux
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealCoherentAux
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivativeIdeal.ControlledTransform
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealCoherent

/-!
# Maximal contact is preserved by cobordant blow-ups

Let `(W, D_W, f)` be a log smooth `B`-scheme, `(ℐ, a)` a marked ideal on `W` with `a ≥ 1` and
`H ⊆ W` a maximal contact for `(ℐ, a)` (`MarkedIdeal.IsMaximalContact`). Let `J = K^{1/d}` be a
centre on `W` (`IsToroidalCentre`) which is `a`-admissible for `ℐ` and `1`-admissible for `𝓘_H`
(`IsAdmissibleFor`), i.e. `ℐ ⊆ J_a` and `𝓘_H ⊆ J_1`, and let `σ : W' → W` be the cobordant blow-up
of `W` along `J` with exceptional coordinate `s` (`IsCobordantBlowup`). Then the strict transform
`H' = V(s^{-1} 𝓘_H 𝒪_{W'})` of `H` (`cobordantStrictTransform`) is a maximal contact for the
transformed marked ideal `(s^{-a} ℐ 𝒪_{W'}, a)` (`cobordantControlledTransform`) on `W'`, with
structure morphism `f ∘ σ` and boundary `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`.

## Main results

* `MarkedIdeal.IsMaximalContact.cobordantStrictTransform`: the strict transform of a maximal
  contact is a maximal contact for the controlled transform of the marked ideal.

## Implementation notes

* The boundary of `W'` is the radical ideal sheaf
  `(D_W.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical`, as for
  `IsCobordantBlowup`.
* The hypothesis `a ≥ 1` cannot be dropped: for `a = 0` a maximal contact is any codimension one
  submanifold with `𝓘_H ⊆ ℐ`, and for `ℐ = 𝓘_H` the transform `ℐ 𝒪_{W'} = s · 𝓘_{H'}` does not
  contain `𝓘_{H'}` in general.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field is any field of
  characteristic zero, as for `IsCobordantBlowup.logDerivativeIdeal_cobordantControlledTransform`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MaxContactAux

open Opposite Helpers_lem_tzn1_mk_derivative_ideal_coherent Helpers_lem_tzn1_etale_derivations

variable {W B : Scheme.{u}}

/-- A logarithmic derivation over `W₁` restricts to every smaller open `A'`, compatibly with
the action on sections. -/
private theorem exists_restrict_der (f : W ⟶ B) {W₁ A' : W.Opens} (hle : A' ≤ W₁) (D : Der f W₁)
    (DWi : W.IdealSheafData) (hD : IsLogDerivation (DWi.comap W₁.ι) D) :
    ∃ D' : Der f A', IsLogDerivation (DWi.comap A'.ι) D' ∧
      ∀ (V : W.Opens) (hV : V ≤ A') (g : Γ(W, V)),
        act D' V hV g = act D V (hV.trans hle) g := by
  let j : A'.toScheme ⟶ W₁.toScheme := W.homOfLE hle
  obtain ⟨D'', hD'', -⟩ := Etale.existsUnique_derivation_extension j (W₁.ι ≫ f) D
  have hlog'' := Etale.derivation_d_mem_ideal_comap j (W₁.ι ≫ f) D (DWi.comap W₁.ι) hD D'' hD''
  have claim : ∀ (ι' : A'.toScheme ⟶ W) (g' : A'.toScheme ⟶ B) (hι : j ≫ W₁.ι = ι')
      (hg : j ≫ W₁.ι ≫ f = g'),
      ∃ D' : (PresheafOfModulesOfCommRing.unit A'.toScheme.presheaf).Derivation g'.c,
        IsLogDerivation (DWi.comap ι') D' ∧
        ∀ (V : W.Opens) (hV : V ≤ W₁) (g : Γ(W, V)),
          D'.d (X := op (ι' ⁻¹ᵁ V)) (ι'.app V g) = ι'.app V (act D V hV g) := by
    intro ι' g' hι hg
    subst hι hg
    refine ⟨D'', ?_, ?_⟩
    · rw [Scheme.IdealSheafData.comap_comp]
      exact hlog''
    · intro V hV g
      have h1 := hD'' (W₁.ι ⁻¹ᵁ V) (W₁.ι.app V g)
      have h2 := app_act D V hV g
      show D''.d (X := op (j ⁻¹ᵁ (W₁.ι ⁻¹ᵁ V))) (j.app _ (W₁.ι.app V g)) =
        j.app _ (W₁.ι.app V (act D V hV g))
      rw [h1, h2]
      rfl
  obtain ⟨D', hlog, hS⟩ := claim A'.ι (A'.ι ≫ f) (by simp [j]) (by simp [j])
  refine ⟨D', hlog, fun V hV g => ?_⟩
  apply app_injective A' V hV
  rw [app_act]
  exact hS V (hV.trans hle) g

private theorem top_le_preimage (A : W.Opens) : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A :=
  fun x _ => x.2

private theorem appLE_top_eq (A : W.Opens) (y : Γ(W, A)) (h : ⊤ ≤ A.ι ⁻¹ᵁ A) :
    A.ι.appLE A ⊤ h y = A.topIso.inv y := by
  rw [Scheme.Opens.topIso_inv]
  simp only [Scheme.Hom.appLE, Scheme.Opens.ι_app, CommRingCat.comp_apply,
    Scheme.Opens.toScheme_presheaf_map]
  erw [← W.presheaf.map_comp]
  rfl

private theorem topIso_inv_eq (A : W.Opens) (y : Γ(W, A)) :
    A.topIso.inv y = A.toScheme.presheaf.map (homOfLE (top_le_preimage A)).op (A.ι.app A y) :=
  (appLE_top_eq A y (top_le_preimage A)).symm

/-- The action of a derivation on `Γ(W, W₀)` is the derivation of the ring of global sections of
`W₀`. -/
private theorem act_self {f : W ⟶ B} {A : W.Opens} (δ : Der f A) (a : Γ(W, A)) :
    act δ A le_rfl a = A.topIso.hom (δ.d (X := op ⊤) (A.topIso.inv a)) := by
  have key : A.topIso.inv (act δ A le_rfl a) = δ.d (X := op ⊤) (A.topIso.inv a) := by
    rw [topIso_inv_eq, topIso_inv_eq, app_act]
    exact (δ.d_map (homOfLE (top_le_preimage A)).op (A.ι.app A a)).symm
  rw [← key]
  exact (Iso.inv_hom_id_apply _ _).symm

/-- A relation between derivations holding on the global sections of an affine open `A` holds on
all sections over affine opens of `A`, since restriction is étale. -/
private theorem act_eq_sum_aff {f : W ⟶ B} {A : W.Opens} (hA : IsAffineOpen A) {n : ℕ}
    (δ : Der f A) (δs : Fin n → Der f A) (c : Fin n → Γ(W, A))
    (hc : ∀ a, act δ A le_rfl a = ∑ l, c l * act (δs l) A le_rfl a)
    {V : W.Opens} (hV : IsAffineOpen V) (hVA : V ≤ A) (g : Γ(W, V)) :
    act δ V hVA g = ∑ l, rs hVA (c l) * act (δs l) V hVA g := by
  let D₂ : Γ(W, V) →+ Γ(W, V) := AddMonoidHom.mk'
    (fun x => ∑ l, rs hVA (c l) * act (δs l) V hVA x) (fun x y => by
      simp only [act_add, mul_add, Finset.sum_add_distrib])
  have h := eq_of_etale (resMap hVA) (RingHom.id _) (etale_res hA hV hVA)
    (actHom δ V hVA) D₂ (fun x y => act_mul δ hVA x y) (fun x y => by
      show ∑ l, rs hVA (c l) * act (δs l) V hVA (x * y) =
        x * ∑ l, rs hVA (c l) * act (δs l) V hVA y + y * ∑ l, rs hVA (c l) * act (δs l) V hVA x
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [act_mul]
      ring)
    (fun a => by
      show act δ V hVA (rs hVA a) = ∑ l, rs hVA (c l) * act (δs l) V hVA (rs hVA a)
      rw [show rs hVA a = resMap hVA a from rfl, act_res δ le_rfl hVA a, hc, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, act_res (δs l) le_rfl hVA a])
  exact DFunLike.congr_fun h g

private theorem act_eq_sum {f : W ⟶ B} {A : W.Opens} (hA : IsAffineOpen A) {n : ℕ}
    (δ : Der f A) (δs : Fin n → Der f A) (c : Fin n → Γ(W, A))
    (hc : ∀ a, act δ A le_rfl a = ∑ l, c l * act (δs l) A le_rfl a)
    {V : W.Opens} (hVA : V ≤ A) (g : Γ(W, V)) :
    act δ V hVA g = ∑ l, rs hVA (c l) * act (δs l) V hVA g := by
  apply ext_of_local
  intro x hx
  obtain ⟨V', hV', hxV', hV'le⟩ := exists_affine_nhd W hx
  refine ⟨V', hV'le, hxV', ?_⟩
  have e1 := act_res δ hVA hV'le g
  have e2 : ∀ l, resMap hV'le (act (δs l) V hVA g) = act (δs l) V' (hV'le.trans hVA) (rs hV'le g) :=
    fun l => (act_res (δs l) hVA hV'le g).symm
  show resMap hV'le (act δ V hVA g) = resMap hV'le (∑ l, rs hVA (c l) * act (δs l) V hVA g)
  rw [show resMap hV'le (act δ V hVA g) = rs hV'le (act δ V hVA g) from rfl, ← e1,
    act_eq_sum_aff hA δ δs c hc hV' (hV'le.trans hVA), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, rs_comp, e2]

/-- A derivation over `A`, as a `ℤ`-derivation of the ring of sections `Γ(W, A)`. -/
private noncomputable def ringDer {f : W ⟶ B} {A : W.Opens} (δ : Der f A) :
    Derivation ℤ Γ(W, A) Γ(W, A) :=
  Derivation.mk' (AddMonoidHom.mk' (act δ A le_rfl) (act_add δ le_rfl)).toIntLinearMap
    (fun a b => by
      show act δ A le_rfl (a * b) = a • act δ A le_rfl b + b • act δ A le_rfl a
      rw [act_mul, smul_eq_mul, smul_eq_mul])

private theorem ringDer_apply {f : W ⟶ B} {A : W.Opens} (δ : Der f A) (a : Γ(W, A)) :
    ringDer δ a = act δ A le_rfl a := rfl

variable {k : Type u} [Field k] {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
  {f : W ⟶ B} {DW : W.IdealSheafData}

/-- Finitely many logarithmic derivations over an affine open generate all of them, at the level
of the ring of sections. -/
private theorem exists_generators (hW : IsLogSmoothOver sB DB f DW) (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) :
    ∃ (n : ℕ) (δs : Fin n → Der f A.1), (∀ l, IsLogDerivation (DW.comap A.1.ι) (δs l)) ∧
      ∀ δ : Der f A.1, IsLogDerivation (DW.comap A.1.ι) δ →
        ∃ c : Fin n → Γ(W, A.1), ∀ a, act δ A.1 le_rfl a = ∑ l, c l * act (δs l) A.1 le_rfl a := by
  obtain ⟨hfin, -⟩ := hW.logDerivations_coherent R A hA
  let S : Set (Derivation ℤ Γ(W, A.1) Γ(W, A.1)) :=
    {d | ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation
        (A.1.ι ≫ f).c,
      IsLogDerivation (DW.comap A.1.ι) δ ∧
        ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))}
  obtain ⟨t, htS, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1
    (Module.Finite.iff_fg.1 hfin)
  have hch : ∀ d : t, ∃ δ : Der f A.1, IsLogDerivation (DW.comap A.1.ι) δ ∧
      ∀ a, d.1 a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a)) := fun d => htS d.2
  choose δt hlog hval using hch
  refine ⟨t.card, fun l => δt ⟨_, (t.equivFin.symm l).2⟩, fun l => hlog _, ?_⟩
  intro δ hδ
  have hmem : ringDer δ ∈ Submodule.span Γ(W, A.1) (t : Set (Derivation ℤ Γ(W, A.1) Γ(W, A.1))) := by
    rw [← hspan]
    refine Submodule.subset_span ⟨δ, hδ, fun a => ?_⟩
    rw [ringDer_apply, act_self]
  obtain ⟨cf, hcf⟩ := Submodule.mem_span_finset.1 hmem
  refine ⟨fun l => cf (t.equivFin.symm l).1, fun a => ?_⟩
  have h1 : (∑ i ∈ t, cf i • i) a = ∑ i ∈ t, cf i * i a := by
    have := map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := Γ(W, A.1)) (M := Γ(W, A.1)))
      (fun i => cf i • i) t
    have h2 := congrFun this a
    simpa [Finset.sum_apply] using h2
  have h3 : act δ A.1 le_rfl a = ∑ i ∈ t, cf i * i a := by
    rw [← h1, hcf.2]
    rfl
  rw [h3, ← Finset.sum_coe_sort t (fun i => cf i * i a),
    ← Equiv.sum_comp t.equivFin.symm (fun i : t => cf i.1 * i.1 a)]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [hval, act_self]

private theorem image_preimage_le (W₀ V : W.Opens) : W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ V) ≤ V := by
  rintro _ ⟨z, hz, rfl⟩
  exact hz

/-- Quasi-coherence of logarithmic derivations, in terms of the action on sections. -/
private theorem exists_pow_smul_act (hW : IsLogSmoothOver sB DB f DW) {A : W.Opens}
    (hA : IsAffineOpen A) (h : Γ(W, A)) (δ' : Der f (W.basicOpen h))
    (hδ' : IsLogDerivation (DW.comap (W.basicOpen h).ι) δ') :
    ∃ (n : ℕ) (δ : Der f A), IsLogDerivation (DW.comap A.ι) δ ∧
      ∀ (V : W.Opens) (hV : V ≤ W.basicOpen h) (g : Γ(W, V)),
        rs (hV.trans (W.basicOpen_le h)) h ^ n * act δ' V hV g =
          act δ V (hV.trans (W.basicOpen_le h)) g := by
  obtain ⟨n, δ, hδ, hrel⟩ := hW.exists_pow_smul_eq_restrict_logDerivation hA h δ' hδ'
  refine ⟨n, δ, hδ, fun V hV g => ?_⟩
  have hVA : V ≤ A := hV.trans (W.basicOpen_le h)
  have hP₀V := image_preimage_le (W.basicOpen h) V
  have hVP₀ := le_image_preimage (W₀ := W.basicOpen h) hV
  have hP₁V := image_preimage_le A V
  have hVP₁ := le_image_preimage (W₀ := A) hVA
  have h₀ : (W.basicOpen h).ι ''ᵁ ((W.basicOpen h).ι ⁻¹ᵁ V) ≤ A := hP₀V.trans hVA
  have h₁ : (W.basicOpen h).ι ''ᵁ ((W.basicOpen h).ι ⁻¹ᵁ V) ≤ A.ι ''ᵁ (A.ι ⁻¹ᵁ V) :=
    hP₀V.trans hVP₁
  have key := hrel ((W.basicOpen h).ι ⁻¹ᵁ V) (A.ι ⁻¹ᵁ V) h₀ h₁ (rs hP₁V g)
  have e1 := appIso_inv_dd δ' ((W.basicOpen h).ι ⁻¹ᵁ V)
    (((W.basicOpen h).ι.appIso ((W.basicOpen h).ι ⁻¹ᵁ V)).hom (rs h₁ (rs hP₁V g)))
  rw [Iso.hom_inv_id_apply] at e1
  have e2 := appIso_inv_dd δ (A.ι ⁻¹ᵁ V) ((A.ι.appIso (A.ι ⁻¹ᵁ V)).hom (rs hP₁V g))
  rw [Iso.hom_inv_id_apply] at e2
  have key' : rs h₀ h ^ n * ((W.basicOpen h).ι.appIso ((W.basicOpen h).ι ⁻¹ᵁ V)).inv
        (dd δ' ((W.basicOpen h).ι ⁻¹ᵁ V)
          (((W.basicOpen h).ι.appIso ((W.basicOpen h).ι ⁻¹ᵁ V)).hom (rs h₁ (rs hP₁V g)))) =
      rs h₁ ((A.ι.appIso (A.ι ⁻¹ᵁ V)).inv
        (dd δ (A.ι ⁻¹ᵁ V) ((A.ι.appIso (A.ι ⁻¹ᵁ V)).hom (rs hP₁V g)))) := key
  rw [e1, e2, rs_comp, act_res δ' hV hP₀V, ← rs_comp hP₁V h₁, act_res δ hVA hP₁V,
    rs_comp] at key'
  have key2 := congrArg (rs hVP₀) key'
  rw [map_mul, map_pow, rs_comp, rs_comp, rs_self] at key2
  refine key2.trans ?_
  show rs hVP₀ (rs h₁ (rs hP₁V (act δ V hVA g))) = _
  rw [rs_comp, rs_comp, rs_self]

/-- The sheaf of logarithmic derivations of a log smooth scheme is locally of finite type, in the
form of local generators used for derivative ideals. -/
private theorem exists_local_generators (hW : IsLogSmoothOver sB DB f DW) (w : W) :
    ∃ (W₀ : W.Opens) (_ : w ∈ W₀) (n : ℕ) (δ : Fin n → Der f W₀),
      (∀ l, δ l ∈ (Set.univ : Set (Der f W₀)) ∧ IsLogDerivation (DW.comap W₀.ι) (δ l)) ∧
      ∀ (W₁ : W.Opens), ∀ D ∈ (Set.univ : Set (Der f W₁)),
        IsLogDerivation (DW.comap W₁.ι) D →
        ∀ x ∈ W₀ ⊓ W₁, ∃ (V : W.Opens) (_ : x ∈ V) (hV : V ≤ W₀ ⊓ W₁) (h : Fin n → Γ(W, V)),
          ∀ (V' : W.Opens) (hV' : V' ≤ V) (g : Γ(W, V')),
            act D V' (hV'.trans (hV.trans inf_le_right)) g =
              ∑ l, rs hV' (h l) * act (δ l) V' (hV'.trans (hV.trans inf_le_left)) g := by
  obtain ⟨R, hwR, -⟩ := exists_aff (f.base w) ⊤ trivial
  obtain ⟨A, hwA, hAle⟩ := exists_aff w (f ⁻¹ᵁ R.1) hwR
  obtain ⟨n, δs, hlog, hgen⟩ := exists_generators hW R A hAle
  refine ⟨A.1, hwA, n, δs, fun l => ⟨Set.mem_univ _, hlog l⟩, ?_⟩
  intro W₁ D _ hD x hx
  obtain ⟨h, hhle, hxh⟩ := A.2.exists_basicOpen_le (V := A.1 ⊓ W₁) ⟨x, hx⟩ hx.1
  have hBW₁ : W.basicOpen h ≤ W₁ := hhle.trans inf_le_right
  obtain ⟨D', hD'log, hD'act⟩ := exists_restrict_der f hBW₁ D DW hD
  obtain ⟨m, δ, hδlog, hrel⟩ := exists_pow_smul_act hW A.2 h D' hD'log
  obtain ⟨c, hc⟩ := hgen δ hδlog
  have hU : IsUnit (rs (W.basicOpen_le h) h) :=
    RingedSpace.isUnit_res_basicOpen W.toRingedSpace h
  obtain ⟨v, hv⟩ := hU.exists_left_inv
  refine ⟨W.basicOpen h, hxh, hhle,
    fun l => v ^ m * rs (W.basicOpen_le h) (c l), ?_⟩
  intro V' hV' g
  have hV'A : V' ≤ A.1 := hV'.trans (W.basicOpen_le h)
  have h1 := hrel V' hV' g
  have h3 := act_eq_sum A.2 δ δs c hc hV'A g
  have e : rs hV' v * rs hV'A h = 1 := by
    have h4 : rs hV' v * rs hV' (rs (W.basicOpen_le h) h) = 1 := by
      rw [← map_mul, hv, map_one]
    rwa [rs_comp] at h4
  rw [← hD'act V' hV' g]
  calc act D' V' hV' g
      = (rs hV' v * rs hV'A h) ^ m * act D' V' hV' g := by
        rw [e, one_pow, one_mul]
    _ = rs hV' v ^ m * (rs hV'A h ^ m * act D' V' hV' g) := by
        rw [mul_pow, mul_assoc]
    _ = _ := by
        rw [h1, h3, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, map_pow, rs_comp]
        ring

end MaxContactAux

namespace MarkedIdeal

/-- **Maximal contact is preserved.** Let `H` be a maximal contact for the marked ideal
`𝔞 = (ℐ, a)`, `a ≥ 1`, on the log smooth `B`-scheme `(W, D_W, f)`, and let `σ : W' ⟶ W` be the
cobordant blow-up, with exceptional coordinate `s`, of a centre `J = K^{1/d}` with `ℐ ⊆ J_a` and
`𝓘_H ⊆ J_1`. Then the strict transform `H'` of `H` is a maximal contact for
`(s^{-a} ℐ 𝒪_{W'}, a)` on `(W', (σ⁻¹(D_W) ∪ V(s))_red, f ∘ σ)`. -/
@[mmp "lem_tzn1_mk_maximal_contact_transform"]
public theorem IsMaximalContact.cobordantStrictTransform {k : Type u} [Field k] [CharZero k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {𝔞 : MarkedIdeal W} {H : W.IdealSheafData}
    (hH : 𝔞.IsMaximalContact sB DB f DW H) (ha : 1 ≤ 𝔞.m) (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (hI : IsAdmissibleFor K d 𝔞.I 𝔞.m)
    (hHJ : IsAdmissibleFor K d H 1) :
    IsMaximalContact sB DB (σ ≫ f)
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
      ⟨cobordantControlledTransform σ s 𝔞.I 𝔞.m, 𝔞.m⟩ (MMP.cobordantStrictTransform σ s H) := by
  refine ⟨IsSubmanifoldOverBase.cobordantStrictTransform hH.1 hW hK hσ hHJ, ?_⟩
  have hFT : CbFlemAux.FT f DW (fun _ => Set.univ) := fun y =>
    MaxContactAux.exists_local_generators hW y
  have h2 : H ≤ logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I := hH.2
  have h3 : MMP.cobordantStrictTransform σ s H ≤
      cobordantControlledTransform σ s (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I)
        (𝔞.m - (𝔞.m - 1)) := by
    rw [show 𝔞.m - (𝔞.m - 1) = 1 by omega]
    exact CbFlemAux.cct_mono h2
  have h4 : cobordantControlledTransform σ s (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I)
        (𝔞.m - (𝔞.m - 1)) ≤
      logDerivativeIdeal (σ ≫ f)
        (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical (𝔞.m - 1)
        (cobordantControlledTransform σ s 𝔞.I 𝔞.m) (transformedDerivations f DW σ s fun _ => Set.univ) := by
    rw [logDerivativeIdeal_eq]
    exact le_sInf fun J' hJ' => CbFlemAux.ge_global hW hK hσ hI (fun _ => Set.univ) hFT
      (Nat.sub_le _ _) J' hJ' le_rfl
  exact (h3.trans h4).trans
    (CbFlemAux.logDerivativeIdeal_mono _ _ _ le_rfl fun _ => Set.subset_univ _)

end MarkedIdeal

end MMP

end
