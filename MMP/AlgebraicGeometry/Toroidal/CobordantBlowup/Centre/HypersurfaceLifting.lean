module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.RestrictedSections
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealDerivation
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.DerivativeIdealComp
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.Homogenization

/-!
# Lifting membership in the ideals of sections of a centre from a hypersurface

Let `(W, D_W, f)` be a log smooth scheme over a base `(B, D_B)` (`IsLogSmoothOver`), let `H ⊆ W`
be a `B`-submanifold of codimension `1` (`IsSubmanifoldOverBase`) whose ideal sheaf is generated
by a global section `h`, and let `∂` be a global logarithmic derivation of `W` relative to `B`
(`IsLogDerivation`) with `∂ h = 1`. Let `J = K^{1/d}` be a centre on `W` (`IsToroidalCentre`) with
`h ∈ J_1`, so that `(K 𝒪_H, d)` is a centre on `H`
(`IsToroidalCentre.subscheme_of_isSubmanifoldOverBase`). If a section `g` of `𝒪_W` satisfies
`(∂^i g)|_H ∈ J_{a-i}(K 𝒪_H, d)` for `0 ≤ i < a`, then `g ∈ J_a(K, d)`.

## Main results

* `IsToroidalCentre.mem_weightedSectionIdeal_of_iterate_derivation_restrict_mem`: a section `g`
  over an affine open of `W` with `(∂^i g)|_H ∈ J_{a-i}(K 𝒪_H, d)` for `0 ≤ i < a` lies in
  `J_a(K, d)`.

## Implementation notes

* The submanifold is given by its ideal sheaf `H : W.IdealSheafData`, with closed immersion
  `H.subschemeι`; `𝓘_H = h 𝒪_W` is `H = Scheme.IdealSheafData.ofIdealTop (Ideal.span {h})` for
  `h : Γ(W, ⊤)`, and `h ∈ J_1` is `H ≤ weightedSectionIdeal K d 1`, the hypothesis of
  `IsToroidalCentre.subscheme_of_isSubmanifoldOverBase`.
* A global section of `𝒟_{W/B}` is, as in `IsLogDerivation`, a derivation of `𝒪_W` relative to
  `f` that is logarithmic along `D_W`; `∂^i` is the `i`-fold iterate of its action on the sections
  over an affine open `V`.
* Membership in an ideal sheaf is tested on affine opens, so the section is taken over an affine
  open `V ⊆ W`; its restriction to `H ∩ V` is along `H.subschemeι.app V`, and the preimage of `V`
  under the closed immersion is affine.
* Abramovich, Temkin and Włodarczyk work over `ℂ`; here the base field is any field of
  characteristic zero, which the results on the ideals of sections used in the proof require.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace LiftingAux

/-- The `n`-fold iterate of a derivation applied to `x * h`, when `δ h = 1`. -/
private theorem iterate_leibniz {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (h : R)
    (hδ : δ h = 1) :
    ∀ (n : ℕ) (x : R), (⇑δ)^[n+1] (x * h) = (⇑δ)^[n+1] x * h + ((n + 1 : ℕ) : R) * (⇑δ)^[n] x := by
  intro n
  induction n with
  | zero => intro x; simp [Derivation.leibniz, hδ, mul_comm]
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply' _ (n + 1), ih, map_add, Derivation.leibniz, hδ,
      ← nsmul_eq_mul, map_nsmul, ← Function.iterate_succ_apply' (⇑δ) (n + 1) x,
      ← Function.iterate_succ_apply' (⇑δ) n x]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
    push_cast
    ring

private theorem iterate_add' {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (n : ℕ) (x y : R) :
    (⇑δ)^[n] (x + y) = (⇑δ)^[n] x + (⇑δ)^[n] y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      map_add, ih]

/-- Positive natural numbers are units in the sections of a `k`-scheme, `k` of characteristic
zero. -/
private theorem isUnit_natCast {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (s : X ⟶ Spec (.of k)) (U : X.Opens) (n : ℕ) (hn : n ≠ 0) : IsUnit ((n : ℕ) : Γ(X, U)) := by
  let φ : k →+* Γ(X, U) := ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop ≫
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  have : ((n : ℕ) : Γ(X, U)) = φ ((n : ℕ) : k) := (map_natCast φ _).symm
  rw [this]
  exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hn)).map φ

section Schemes

variable {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}

/-- Global logarithmic derivations lower the weight by one on every affine open. -/
private theorem deriv_mem (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d)
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c}
    (hD : IsLogDerivation DW D) (V : W.affineOpens) (e : ℤ)
    (g : Γ(W, V.1)) (hg : g ∈ (weightedSectionIdeal K d e).ideal V) :
    D.d (X := op V.1) g ∈ (weightedSectionIdeal K d (e - 1)).ideal V := by
  have key : D.d (X := op V.1) g ∈
      (logDerivativeIdeal f DW 1 (weightedSectionIdeal K d e)).ideal V := by
    rw [DerivCompAux.logDerivativeIdeal_eq_Qsheaf hW _ 1]
    intro V' hV' hgood
    obtain ⟨δ, hδG, hδD⟩ := GluingTaylorAux.exists_gset_of_global hD V'
    have hres : DerivCompAux.resR hV' (D.d (X := op V.1) g) =
        D.d (X := op V'.1) (DerivCompAux.resR hV' g) :=
      (D.d_map (homOfLE hV').op g).symm
    have hg' : DerivCompAux.resR hV' g ∈ (weightedSectionIdeal K d e).ideal V' := by
      rw [← (weightedSectionIdeal K d e).map_ideal (U := V') (V := V) hV']
      exact Ideal.mem_map_of_mem _ hg
    have := DerivCompAux.Gset_apply_mem_Aid (I := weightedSectionIdeal K d e) (a := 0) hδG
      (DerivCompAux.ideal_le_Aid (weightedSectionIdeal K d e) 0 V' hg')
    rw [hres, ← hδD]
    simpa using this
  have h3 := hK.logDerivativeIdeal_weightedSectionIdeal_le hW 1 e
  have h4 := (Scheme.IdealSheafData.le_def.1 h3 V) key
  have e1 : e - ((1 : ℕ) : ℤ) = e - 1 := by simp
  rw [e1] at h4
  exact h4

private theorem iterate_deriv_mem (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData}
    {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d)
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c}
    (hD : IsLogDerivation DW D) (V : W.affineOpens) (n : ℕ) :
    ∀ (e : ℤ) (g : Γ(W, V.1)), g ∈ (weightedSectionIdeal K d e).ideal V →
      (⇑(DerivCompAux.derAt D V.1))^[n] g ∈ (weightedSectionIdeal K d (e - n)).ideal V := by
  induction n with
  | zero => intro e g hg; simpa using hg
  | succ n ih =>
    intro e g hg
    rw [Function.iterate_succ_apply]
    have := ih (e - 1) (DerivCompAux.derAt D V.1 g) (deriv_mem hW hK hD V e g hg)
    have e1 : e - 1 - (n : ℤ) = e - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [e1] at this

end Schemes

section Comap

variable {W : Scheme.{u}}

private theorem exists_of_mem_comap_ideal (H J : W.IdealSheafData) (V : W.affineOpens)
    (x : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ V.1))
    (hx : x ∈ (J.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ V.1, V.2.preimage _⟩) :
    ∃ y ∈ J.ideal V, H.subschemeι.app V.1 y = x := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isAffineOpen J H.subschemeι V _ le_rfl,
    ← Scheme.Hom.app_eq_appLE] at hx
  obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (Scheme.IdealSheafData.subschemeι_app_surjective H V)).1 hx
  exact ⟨y, hy, rfl⟩

private theorem mem_comap_ideal_of_mem (H J : W.IdealSheafData) (V : W.affineOpens)
    (y : Γ(W, V.1)) (hy : y ∈ J.ideal V) :
    H.subschemeι.app V.1 y ∈
      (J.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ V.1, V.2.preimage _⟩ := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isAffineOpen J H.subschemeι V _ le_rfl,
    ← Scheme.Hom.app_eq_appLE]
  exact Ideal.mem_map_of_mem _ hy

end Comap

end LiftingAux

/-- **Lifting from a hypersurface.** Let `H` be a `B`-submanifold of codimension `1` of a log
smooth `B`-scheme `(W, D_W, f)` over a field of characteristic zero, with `𝓘_H = h 𝒪_W`, let `∂`
be a global logarithmic derivation of `W` relative to `B` with `∂ h = 1`, and let `(K, d)` be a
centre on `W` with `h ∈ J_1(K, d)`. If a section `g` of `𝒪_W` over an affine open `V` satisfies
`(∂^i g)|_H ∈ J_{a-i}(K 𝒪_H, d)` for all `0 ≤ i < a`, then `g ∈ J_a(K, d)`. -/
@[mmp "lem_tzn1_mk_lifting"]
public theorem IsToroidalCentre.mem_weightedSectionIdeal_of_iterate_derivation_restrict_mem
    {k : Type u} [Field k] [CharZero k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {H : W.IdealSheafData} (hH : IsSubmanifoldOverBase sB DB f DW H 1) (h : Γ(W, ⊤))
    (hh : H = Scheme.IdealSheafData.ofIdealTop (Ideal.span {h}))
    (D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c)
    (hD : IsLogDerivation DW D) (hDh : D.d (X := op ⊤) h = (1 : Γ(W, ⊤)))
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d)
    (hHK : H ≤ weightedSectionIdeal K d 1) (a : ℕ) (V : W.affineOpens) (g : Γ(W, V.1))
    (hg : ∀ i < a, H.subschemeι.app V.1 ((D.d (X := op V.1))^[i] g) ∈
      (weightedSectionIdeal (K.comap H.subschemeι) d (a - i : ℕ)).ideal
        ⟨H.subschemeι ⁻¹ᵁ V.1, V.2.preimage _⟩) :
    g ∈ (weightedSectionIdeal K d a).ideal V := by
  have hd := hK.pos
  have hcomap : ∀ e : ℤ, weightedSectionIdeal (K.comap H.subschemeι) d e =
      (weightedSectionIdeal K d e).comap H.subschemeι := fun e =>
    IsToroidalCentre.weightedSectionIdeal_comap_subschemeι hW hK hH hHK e
  induction a generalizing V g with
  | zero =>
    have h0 : weightedSectionIdeal K d ((0 : ℕ) : ℤ) = ⊤ :=
      CbSecDerivAux.weighted_eq_top_of_nonpos K hd _ (by simp)
    rw [h0, Scheme.IdealSheafData.ideal_top]
    exact Submodule.mem_top
  | succ a ih =>
    let ρ : Γ(W, V.1) →+* Γ(H.subscheme, H.subschemeι ⁻¹ᵁ V.1) := (H.subschemeι.app V.1).hom
    let V' : H.subscheme.affineOpens := ⟨H.subschemeι ⁻¹ᵁ V.1, V.2.preimage _⟩
    let hV : Γ(W, V.1) := (W.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom h
    let δ : Derivation ℤ Γ(W, V.1) Γ(W, V.1) := DerivCompAux.derAt D V.1
    have hHV : H.ideal V = Ideal.span {hV} := by
      rw [hh, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
    have hVH : hV ∈ H.ideal V := hHV ▸ Ideal.mem_span_singleton_self hV
    have hρV : ρ hV = 0 := by
      have := hVH
      rw [← Scheme.IdealSheafData.ker_subschemeι_app] at this
      exact this
    have hVJ1 : hV ∈ (weightedSectionIdeal K d 1).ideal V :=
      Scheme.IdealSheafData.le_def.1 hHK V hVH
    have hδh : δ hV = 1 := by
      have := D.d_map (homOfLE (le_top : V.1 ≤ ⊤)).op h
      rw [hDh] at this
      exact this.trans (map_one (W.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom)
    have h0 : ρ g ∈ ((weightedSectionIdeal K d ((a + 1 : ℕ) : ℤ)).comap H.subschemeι).ideal V' := by
      have := hg 0 (Nat.succ_pos a)
      rw [hcomap] at this
      exact this
    obtain ⟨k', hk', hk'g⟩ := LiftingAux.exists_of_mem_comap_ideal H _ V _ h0
    have hker : g - k' ∈ H.ideal V := by
      rw [← Scheme.IdealSheafData.ker_subschemeι_app]
      show ρ (g - k') = 0
      rw [map_sub, ← hk'g]
      exact sub_self _
    rw [hHV, Ideal.mem_span_singleton'] at hker
    obtain ⟨g', hg'⟩ := hker
    have hgeq : g = k' + g' * hV := by rw [hg']; ring
    have hg'ok : ∀ i < a, H.subschemeι.app V.1 ((D.d (X := op V.1))^[i] g') ∈
        (weightedSectionIdeal (K.comap H.subschemeι) d (a - i : ℕ)).ideal
          ⟨H.subschemeι ⁻¹ᵁ V.1, V.2.preimage _⟩ := by
      intro i hi
      have hi1 := LiftingAux.iterate_leibniz δ hV hδh i g'
      have hgsplit : (⇑δ)^[i + 1] g = (⇑δ)^[i + 1] k' +
          ((⇑δ)^[i + 1] g' * hV + ((i + 1 : ℕ) : Γ(W, V.1)) * (⇑δ)^[i] g') := by
        conv_lhs => rw [hgeq]
        rw [LiftingAux.iterate_add', hi1]
      have happ := congrArg ρ hgsplit
      rw [map_add, map_add, map_mul, hρV, mul_zero, zero_add, map_mul, map_natCast] at happ
      have hA : ρ ((⇑δ)^[i + 1] g) ∈
          (weightedSectionIdeal (K.comap H.subschemeι) d (a - i : ℕ)).ideal V' := by
        have := hg (i + 1) (by omega)
        have e : a + 1 - (i + 1) = a - i := by omega
        rw [e] at this
        exact this
      have hB : ρ ((⇑δ)^[i + 1] k') ∈
          (weightedSectionIdeal (K.comap H.subschemeι) d (a - i : ℕ)).ideal V' := by
        have := LiftingAux.iterate_deriv_mem hW hK hD V (i + 1) ((a + 1 : ℕ) : ℤ) k' hk'
        have e : ((a + 1 : ℕ) : ℤ) - ((i + 1 : ℕ) : ℤ) = ((a - i : ℕ) : ℤ) := by omega
        rw [e] at this
        rw [hcomap]
        exact LiftingAux.mem_comap_ideal_of_mem H _ V _ this
      have hC : ((i + 1 : ℕ) : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ V.1)) * ρ ((⇑δ)^[i] g') ∈
          (weightedSectionIdeal (K.comap H.subschemeι) d (a - i : ℕ)).ideal V' := by
        have : ((i + 1 : ℕ) : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ V.1)) * ρ ((⇑δ)^[i] g') =
            ρ ((⇑δ)^[i + 1] g) - ρ ((⇑δ)^[i + 1] k') := by
          rw [happ]; ring
        rw [this]
        exact Ideal.sub_mem _ hA hB
      obtain ⟨u, hu⟩ := LiftingAux.isUnit_natCast (H.subschemeι ≫ f ≫ sB)
        (H.subschemeι ⁻¹ᵁ V.1) (i + 1) (Nat.succ_ne_zero i)
      have : ρ ((⇑δ)^[i] g') = ((u⁻¹ : Units _) : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ V.1)) *
          (((i + 1 : ℕ) : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ V.1)) * ρ ((⇑δ)^[i] g')) := by
        rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
      show ρ ((⇑δ)^[i] g') ∈ _
      rw [this]
      exact Ideal.mul_mem_left _ _ hC
    have hg'mem := ih V g' hg'ok
    rw [hgeq]
    refine Ideal.add_mem _ hk' ?_
    have h1 : hV * g' ∈ ((weightedSectionIdeal K d 1) * (weightedSectionIdeal K d a)).ideal V := by
      rw [Scheme.IdealSheafData.ideal_mul]
      exact Ideal.mul_mem_mul hVJ1 hg'mem
    have h2 := Scheme.IdealSheafData.le_def.1
      ((weightedSectionIdeal_mul_le_and_antitone K d).1 1 (a : ℤ)) V h1
    have e : (1 : ℤ) + (a : ℤ) = ((a + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, mul_comm] at h2
    exact h2

end MMP

end
