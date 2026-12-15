module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivationTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalDivisibility
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealDerivation
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivationTransform

/-!
# Iterated transformed derivations of `g s^{-e}`

Let `J = K^{1/d}` be a centre on a log smooth `B`-scheme `(W, D_W, f)` (`IsToroidalCentre`) and
`σ : W' ⟶ W` its cobordant blow-up with exceptional coordinate `s` (`IsCobordantBlowup`). Then
`s` is a non-zero-divisor on every open of `W'`. Let `∂₁, …, ∂ₗ` be logarithmic derivations of
`W` relative to `B` over an open `W₀ ⊆ W`, and `s∂₁, …, s∂ₗ` derivations of `W'` over `σ⁻¹(W₀)`
which kill `s` and send `σ^* g` to `s · σ^*(∂_c g)`, as provided by
`IsCobordantBlowup.exists_isLogDerivation_transform`. If `V ⊆ W₀`, `g ∈ 𝒪_W(V)`, `e ≥ l` and
`y ∈ 𝒪_{W'}(U')` for an open `U' ⊆ σ⁻¹(V)` satisfy `s^e y = σ^* g`, then
`s^{e-l} (s∂₁) ⋯ (s∂ₗ)(y) = σ^*(∂₁ ⋯ ∂ₗ(g))` on `U'`. In particular, for `g ∈ J_e(V)` one has
`∂₁ ⋯ ∂ₗ(g) ∈ J_{e-l}(V)` and `(s∂₁) ⋯ (s∂ₗ)(g s^{-e}) = ∂₁ ⋯ ∂ₗ(g) s^{-(e-l)}`.

## Main results

* `IsCobordantBlowup.pow_sub_mul_foldr_eq_appLE_foldr`: `s` is a non-zero-divisor, the identity
  `s^{e-l} (s∂₁) ⋯ (s∂ₗ)(y) = σ^*(∂₁ ⋯ ∂ₗ(g))`, and its consequence for sections of `J_e`.

## Implementation notes

* The transformed derivations `s∂_c` are not constructed here: any derivations `E c` of `W'` over
  `σ⁻¹(W₀)`, relative to `f ∘ σ`, which kill `s` and send `σ^* g` to `s · σ^*(∂_c g)` are allowed.
  These are exactly the two value formulas of `IsCobordantBlowup.exists_isLogDerivation_transform`.
* Since the `E c` live on the open subscheme `σ⁻¹(W₀)`, an open `U' ⊆ σ⁻¹(V)` is an open of the
  scheme `σ⁻¹(W₀)` lying in the preimage of `V` under `σ⁻¹(W₀) ⟶ W`; the restriction of `s` to
  it is `(σ⁻¹(W₀)).ι.appLE ⊤ U' _ s`.
* A derivation `∂` over `W₀` acts on `𝒪_W(V)`, for `V ⊆ W₀`, through `𝒪_W(V) ≅ 𝒪_{W₀}(W₀ ∩ V)`,
  as in `IsCobordantBlowup.logDerivativeIdeal_cobordantControlledTransform`. The word `∂₁ ⋯ ∂ₗ`
  is the right fold over `List.finRange l`.
* Ideal sheaves are given by their sections over affine opens, so the statement about `J_e(V)`
  takes `V` affine. The element `g s^{-e}` of `𝒪_{W'}(U')` is the unique `y` with `s^e y = σ^* g`
  (unique as `s` is a non-zero-divisor); the last claim says that such `y` exist and that their
  image under `(s∂₁) ⋯ (s∂ₗ)` is the `x` with `s^{e-l} x = σ^*(∂₁ ⋯ ∂ₗ(g))`.
* As in `IsCobordantBlowup.exists_isLogDerivation_transform`, the base field is any field of
  characteristic zero rather than `ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory AlgebraicGeometry Opposite LaurentPolynomial

universe u

namespace MMP

namespace CbBasicAux

section Algebra

variable {R R' : Type*} [CommRing R] [CommRing R']

private lemma deriv_pow_zero (θ : R →+ R) (hθ : ∀ a b, θ (a * b) = a * θ b + b * θ a) (s : R)
    (hs : θ s = 0) (m : ℕ) : θ (s ^ m) = 0 := by
  induction m with
  | zero =>
    have := hθ 1 1
    have h1 : θ 1 = 0 := by
      rw [mul_one] at this
      linear_combination -this
    rw [pow_zero]
    exact h1
  | succ m ih => rw [pow_succ, hθ, ih, hs]; simp

private lemma deriv_step (θ : R →+ R) (hθ : ∀ a b, θ (a * b) = a * θ b + b * θ a) (s : R)
    (hs : s ∈ nonZeroDivisors R) (hθs : θ s = 0) {e : ℕ} {c t u : R} (hc : s ^ (e + 1) * c = t)
    (ht : θ t = s * u) : s ^ e * θ c = u := by
  have h1 : θ t = s ^ (e + 1) * θ c := by
    rw [← hc, hθ, deriv_pow_zero θ hθ s hθs, mul_zero, add_zero]
  have : (s ^ e * θ c - u) * s = 0 := by
    have h2 : s ^ (e + 1) * θ c = s * u := h1.symm.trans ht
    linear_combination h2
  have h3 := (mem_nonZeroDivisors_iff.1 hs).2 _ this
  exact sub_eq_zero.1 h3

/-- The identity `(s∂₁) ⋯ (s∂ₚ)(ξ) = s^{e-p} ∂₁ ⋯ ∂ₚ(x)` for `s^e ξ = x`. -/
private lemma word_xi {ι : Type*} (φ : R →+* R') (s : R') (hs : s ∈ nonZeroDivisors R')
    (D : ι → R → R) (θ : ι → (R' →+ R'))
    (hθ : ∀ i a b, θ i (a * b) = a * θ i b + b * θ i a) (hθs : ∀ i, θ i s = 0)
    (hθφ : ∀ i y, θ i (φ y) = s * φ (D i y)) (w : List ι) :
    ∀ (e : ℕ) (ξ : R') (x : R), s ^ e * ξ = φ x → w.length ≤ e →
      s ^ (e - w.length) * (w.foldr (fun i h => θ i h) ξ) = φ (w.foldr (fun i h => D i h) x) := by
  induction w with
  | nil => intro e ξ x h _; simpa using h
  | cons i w ih =>
    intro e ξ x hξ hlen
    simp only [List.length_cons] at hlen
    have h1 := ih e ξ x hξ (by omega)
    have h2 : e - w.length = (e - (w.length + 1)) + 1 := by omega
    rw [h2] at h1
    have := deriv_step (θ i) (hθ i) s hs (hθs i) h1
      (by rw [hθφ])
    simp only [List.foldr_cons, List.length_cons]
    exact this

end Algebra

open Helpers_lem_tzn1_etale_derivations Helpers_lem_tzn1_mk_derivative_ideal_coherent

section Transport

variable {W W' : Scheme.{u}} (σ : W' ⟶ W) (W'₀ : W'.Opens)

private lemma preimage_le (U : W.Opens) (V : W'₀.toScheme.Opens)
    (h : V ≤ (W'₀.ι ≫ σ) ⁻¹ᵁ U) : W'₀.ι ''ᵁ V ≤ σ ⁻¹ᵁ U := by
  rintro _ ⟨z, hz, rfl⟩
  exact h hz

private lemma appIso_appLE (U : W.Opens) (V : W'₀.toScheme.Opens)
    (h : V ≤ (W'₀.ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)) :
    (W'₀.ι.appIso V).hom (σ.appLE U (W'₀.ι ''ᵁ V) (preimage_le σ W'₀ U V h) g) =
      (W'₀.ι ≫ σ).appLE U V h g := by
  have hle : V ≤ W'₀.ι ⁻¹ᵁ (W'₀.ι ''ᵁ V) := (W'₀.ι.preimage_image_eq V).ge
  have := Scheme.Hom.appLE_comp_appLE W'₀.ι σ U (W'₀.ι ''ᵁ V) V (preimage_le σ W'₀ U V h) hle
  have h2 := congrArg (fun φ => φ.hom g) this
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  refine Eq.trans ?_ h2
  show (W'₀.ι.appIso V).hom (σ.appLE U (W'₀.ι ''ᵁ V) (preimage_le σ W'₀ U V h) g) = _
  rw [Scheme.Hom.appIso_hom']

private lemma appIso_s (s : Γ(W', ⊤)) (V : W'₀.toScheme.Opens) :
    (W'₀.ι.appIso V).hom (W'.presheaf.map (homOfLE le_top : W'₀.ι ''ᵁ V ⟶ ⊤).op s) =
      W'₀.ι.appLE ⊤ V (by simp) s := by
  have hle : V ≤ W'₀.ι ⁻¹ᵁ (W'₀.ι ''ᵁ V) := (W'₀.ι.preimage_image_eq V).ge
  have := Scheme.Hom.map_appLE W'₀.ι hle (homOfLE (le_top : W'₀.ι ''ᵁ V ≤ ⊤)).op
  have h2 := congrArg (fun φ => φ.hom s) this
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  refine Eq.trans ?_ h2
  show (W'₀.ι.appIso V).hom (W'.presheaf.map (homOfLE le_top).op s) = _
  rw [Scheme.Hom.appIso_hom']

/-- Sections of an ideal sheaf whose pullback is divisible by `s ^ e` are divisible by `s ^ e`
on `W'₀`. -/
private lemma exists_xi (s : Γ(W', ⊤)) (T : W.IdealSheafData) (e : ℕ)
    (hle : T.comap σ ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ e}))
    (U : W.affineOpens) (V : W'₀.toScheme.affineOpens) (h : V.1 ≤ (W'₀.ι ≫ σ) ⁻¹ᵁ U.1)
    (y : Γ(W, U.1)) (hy : y ∈ T.ideal U) :
    ∃ c : Γ(W'₀.toScheme, V.1), (W'₀.ι.appLE ⊤ V.1 (by simp) s) ^ e * c =
      (W'₀.ι ≫ σ).appLE U.1 V.1 h y := by
  have hP := preimage_le σ W'₀ U.1 V.1 h
  have hmem : σ.appLE U.1 (W'₀.ι ''ᵁ V.1) hP y ∈ (T.comap σ).ideal (imgAff W'₀ V) := by
    rw [Stacks.IdealSheaf.ideal_comap_appLE T σ U (imgAff W'₀ V) hP]
    exact Ideal.mem_map_of_mem _ hy
  have h2 := Scheme.IdealSheafData.le_def.1 hle (imgAff W'₀ V) hmem
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton'] at h2
  obtain ⟨c', hc'⟩ := h2
  refine ⟨(W'₀.ι.appIso V.1).hom c', ?_⟩
  have h3 := congrArg (W'₀.ι.appIso V.1).hom hc'
  rw [map_mul, appIso_appLE σ W'₀ U.1 V.1 h y] at h3
  rw [← h3, mul_comm]
  congr 1
  rw [map_pow, map_pow, appIso_s]

end Transport

/-- A section which is locally of the form `y` with `S^e y = G`, for a non-zero-divisor `S`, is
globally of this form. -/
private lemma exists_glue {X : Scheme.{u}} (S : Γ(X, ⊤))
    (hS : ∀ O : X.Opens, resMap (le_top : O ≤ ⊤) S ∈ nonZeroDivisors Γ(X, O))
    (U' : X.Opens) (G : Γ(X, U')) (e : ℕ)
    (loc : ∀ z ∈ U', ∃ (P : X.Opens) (hP : P ≤ U'), z ∈ P ∧ ∃ c : Γ(X, P),
      resMap (le_top : P ≤ ⊤) S ^ e * c = resMap hP G) :
    ∃ y : Γ(X, U'), resMap (le_top : U' ≤ ⊤) S ^ e * y = G := by
  have loc' : ∀ z : U', ∃ (P : X.Opens) (hP : P ≤ U'), (z : X) ∈ P ∧ ∃ c : Γ(X, P),
      resMap (le_top : P ≤ ⊤) S ^ e * c = resMap hP G := fun z => loc z.1 z.2
  choose P hP hzP c hc using loc'
  have hcomp : TopCat.Presheaf.IsCompatible X.presheaf P c := by
    intro x y
    show resMap inf_le_left (c x) = resMap inf_le_right (c y)
    have e1 : resMap (inf_le_left : P x ⊓ P y ≤ P x) (resMap (le_top : P x ≤ ⊤) S ^ e * c x) =
        resMap (inf_le_right : P x ⊓ P y ≤ P y) (resMap (le_top : P y ≤ ⊤) S ^ e * c y) := by
      rw [hc x, hc y, resMap_comp, resMap_comp]
    simp only [map_mul, map_pow, resMap_comp] at e1
    have hn := pow_mem (hS (P x ⊓ P y)) e
    have : (resMap inf_le_left (c x) - resMap inf_le_right (c y)) *
        resMap (le_top : P x ⊓ P y ≤ ⊤) S ^ e = 0 := by
      rw [sub_mul]
      have e2 : resMap (le_top : P x ⊓ P y ≤ ⊤) S ^ e * resMap inf_le_left (c x) =
          resMap (le_top : P x ⊓ P y ≤ ⊤) S ^ e * resMap inf_le_right (c y) := e1
      linear_combination e2
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff.1 hn).2 _ this)
  obtain ⟨t, ht⟩ : ∃ t : Γ(X, U'), ∀ z : U', resMap (hP z) t = c z := by
    obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf P U'
      (fun z => homOfLE (hP z)) (fun y hy => TopologicalSpace.Opens.mem_iSup.mpr
        ⟨⟨y, hy⟩, hzP ⟨y, hy⟩⟩) c hcomp
    exact ⟨t, ht⟩
  refine ⟨t, ext_of_local fun z hz => ⟨P ⟨z, hz⟩, hP ⟨z, hz⟩, hzP ⟨z, hz⟩, ?_⟩⟩
  rw [map_mul, map_pow, resMap_comp, ht ⟨z, hz⟩]
  exact hc ⟨z, hz⟩

end CbBasicAux

/-- **Iterated transformed derivations of `g s^{-e}`.** Let `σ : W' ⟶ W` be the cobordant blow-up,
with exceptional coordinate `s`, of a centre `J = K^{1/d}` on a log smooth `B`-scheme
`(W, D_W, f)` over a field of characteristic zero. Let `∂₁, …, ∂ₗ` be logarithmic derivations of
`W` over an open `W₀`, and `E₁, …, Eₗ` derivations of `W'` over `σ⁻¹(W₀)` which kill `s` and send
`σ^* g` to `s · σ^*(∂_c g)` (the derivations `s∂_c`). Then:
* `s` is a non-zero-divisor of `𝒪_{W'}(U')` for every open `U'`;
* if `V ⊆ W₀`, `g ∈ 𝒪_W(V)`, `l ≤ e`, `U' ⊆ σ⁻¹(V)` and `s^e y = σ^* g`, then
  `s^{e-l} E₁ ⋯ Eₗ(y) = σ^*(∂₁ ⋯ ∂ₗ(g))`;
* if moreover `V` is affine and `g ∈ J_e(V)`, then `∂₁ ⋯ ∂ₗ(g) ∈ J_{e-l}(V)`, and on every
  `U' ⊆ σ⁻¹(V)` the section `y = g s^{-e}` exists and `E₁ ⋯ Eₗ(y) = ∂₁ ⋯ ∂ₗ(g) s^{-(e-l)}`. -/
@[mmp "lem_tzn1_cb_flem_basic_identity"]
public theorem IsCobordantBlowup.pow_sub_mul_foldr_eq_appLE_foldr {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) (W₀ : W.Opens) {l : ℕ}
    (D : Fin l →
      (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hD : ∀ c, IsLogDerivation (DW.comap W₀.ι) (D c))
    (E : Fin l → (PresheafOfModulesOfCommRing.unit (σ ⁻¹ᵁ W₀).toScheme.presheaf).Derivation
      ((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f).c)
    (hEs : ∀ (c : Fin l) (V' : (σ ⁻¹ᵁ W₀).toScheme.Opens),
      (E c).d (X := op V') ((σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (by simp) s) = 0)
    (hEg : ∀ (c : Fin l) (V' : (σ ⁻¹ᵁ W₀).toScheme.Opens) (U : W.Opens) (hU : U ≤ W₀)
      (hUV : V' ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)),
      (E c).d (X := op V') (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V' hUV g) =
        (σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (by simp) s *
          ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE (W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ U)) V'
            (by rwa [Scheme.Hom.image_preimage_eq_opensRange_inf,
              Scheme.Opens.opensRange_ι, inf_eq_right.2 hU])
            ((W₀.ι.appIso (W₀.ι ⁻¹ᵁ U)).inv
              ((D c).d (X := op (W₀.ι ⁻¹ᵁ U)) (W₀.ι.app U g)))) :
    let act : ∀ V : W.Opens, V ≤ W₀ → Fin l → Γ(W, V) → Γ(W, V) := fun V hV c g ↦
      W.presheaf.map (homOfLE (by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
          exact le_inf hV le_rfl : V ≤ W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ V))).op
        ((W₀.ι.appIso (W₀.ι ⁻¹ᵁ V)).inv ((D c).d (X := op (W₀.ι ⁻¹ᵁ V)) (W₀.ι.app V g)))
    (∀ U' : W'.Opens,
      W'.presheaf.map (homOfLE le_top : U' ⟶ ⊤).op s ∈ nonZeroDivisors Γ(W', U')) ∧
    (∀ (V : W.Opens) (hV : V ≤ W₀) (g : Γ(W, V)) (e : ℕ), l ≤ e →
      ∀ (U' : (σ ⁻¹ᵁ W₀).toScheme.Opens) (hU' : U' ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ V)
        (y : Γ((σ ⁻¹ᵁ W₀).toScheme, U')),
        (σ ⁻¹ᵁ W₀).ι.appLE ⊤ U' (by simp) s ^ e * y = ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE V U' hU' g →
        (σ ⁻¹ᵁ W₀).ι.appLE ⊤ U' (by simp) s ^ (e - l) *
            (List.finRange l).foldr (β := Γ((σ ⁻¹ᵁ W₀).toScheme, U'))
              (fun c h ↦ (E c).d (X := op U') h) y =
          ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE V U' hU' ((List.finRange l).foldr (act V hV) g)) ∧
    ∀ (V : W.affineOpens) (hV : V.1 ≤ W₀) (e : ℕ), l ≤ e →
      ∀ g ∈ (weightedSectionIdeal K d e).ideal V,
        (List.finRange l).foldr (act V.1 hV) g ∈
            (weightedSectionIdeal K d ((e : ℤ) - l)).ideal V ∧
        ∀ (U' : (σ ⁻¹ᵁ W₀).toScheme.Opens) (hU' : U' ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ V.1),
          ∃ y x : Γ((σ ⁻¹ᵁ W₀).toScheme, U'),
            (σ ⁻¹ᵁ W₀).ι.appLE ⊤ U' (by simp) s ^ e * y =
              ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE V.1 U' hU' g ∧
            (σ ⁻¹ᵁ W₀).ι.appLE ⊤ U' (by simp) s ^ (e - l) * x =
              ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE V.1 U' hU' ((List.finRange l).foldr (act V.1 hV) g) ∧
            (List.finRange l).foldr (β := Γ((σ ⁻¹ᵁ W₀).toScheme, U'))
              (fun c h ↦ (E c).d (X := op U') h) y = x := by
  intro act
  have hnzd : ∀ U' : (σ ⁻¹ᵁ W₀).toScheme.Opens,
      (σ ⁻¹ᵁ W₀).ι.appLE ⊤ U' (by simp) s ∈ nonZeroDivisors Γ((σ ⁻¹ᵁ W₀).toScheme, U') :=
    fun U' => hσ.appLE_mem_nonZeroDivisors (σ ⁻¹ᵁ W₀).ι U'
  have h1 : ∀ U' : W'.Opens,
      W'.presheaf.map (homOfLE le_top : U' ⟶ ⊤).op s ∈ nonZeroDivisors Γ(W', U') := by
    intro U'
    have := hσ.appLE_mem_nonZeroDivisors (𝟙 W') U'
    exact this
  have h2 : ∀ (V : W.Opens) (hV : V ≤ W₀) (g : Γ(W, V)) (e : ℕ), l ≤ e →
      ∀ (U' : (σ ⁻¹ᵁ W₀).toScheme.Opens) (hU' : U' ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ V)
        (y : Γ((σ ⁻¹ᵁ W₀).toScheme, U')),
        (σ ⁻¹ᵁ W₀).ι.appLE ⊤ U' (by simp) s ^ e * y = ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE V U' hU' g →
        (σ ⁻¹ᵁ W₀).ι.appLE ⊤ U' (by simp) s ^ (e - l) *
            (List.finRange l).foldr (β := Γ((σ ⁻¹ᵁ W₀).toScheme, U'))
              (fun c h ↦ (E c).d (X := op U') h) y =
          ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE V U' hU' ((List.finRange l).foldr (act V hV) g) := by
    intro V hV g e hle U' hU' y hy
    have key := CbBasicAux.word_xi (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE V U' hU').hom _ (hnzd U')
      (fun c => act V hV c) (fun c => (E c).d (X := op U'))
      (fun c a b => (E c).d_mul a b) (fun c => hEs c U') (fun c y => ?_)
      (List.finRange l) e y g hy (by rw [List.length_finRange]; exact hle)
    · rw [List.length_finRange] at key
      exact key
    · refine (hEg c U' V hV hU' y).trans ?_
      congr 1
      exact (Helpers_lem_tzn1_etale_derivations.appLE_resMap ((σ ⁻¹ᵁ W₀).ι ≫ σ) hU'
        (Helpers_lem_tzn1_mk_derivative_ideal_coherent.le_image_preimage hV) _).symm
  refine ⟨h1, h2, ?_⟩
  intro V hV e hle g hg
  have hmem : ∀ (w : List (Fin l)) (e' : ℤ) (x : Γ(W, V.1)),
      x ∈ (weightedSectionIdeal K d e').ideal V →
      w.foldr (fun c h => act V.1 hV c h) x ∈
        (weightedSectionIdeal K d (e' - w.length)).ideal V := by
    intro w
    induction w with
    | nil => intro e' x hx; simpa using hx
    | cons c w ih =>
      intro e' x hx
      have h3 := ih e' x hx
      have h4 : act V.1 hV c (w.foldr (fun c h => act V.1 hV c h) x) ∈
          (logDerivativeIdeal f DW 1 (weightedSectionIdeal K d (e' - w.length))).ideal V :=
        CbDerivExtAux.act_mem_logDerivativeIdeal hW (D c) (hD c) _ V hV h3
      have h5 := Scheme.IdealSheafData.le_def.1
        (IsToroidalCentre.logDerivativeIdeal_weightedSectionIdeal_le hW hK 1
          (e' - w.length)) V h4
      have h6 : e' - (w.length : ℤ) - ((1 : ℕ) : ℤ) = e' - ((c :: w).length : ℤ) := by
        simp only [List.length_cons]; push_cast; ring
      rw [h6] at h5
      exact h5
  have hJ := hmem (List.finRange l) e g hg
  simp only [List.length_finRange] at hJ
  refine ⟨hJ, fun U' hU' => ?_⟩
  obtain ⟨y, hy⟩ := CbBasicAux.exists_glue ((σ ⁻¹ᵁ W₀).ι.appTop s)
    (fun O => hnzd O) U' (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE V.1 U' hU' g) e (fun z hz => by
      obtain ⟨P, hPaff, hzP, hPU⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := U') hz
      have hPU' : P ≤ U' := hPU
      obtain ⟨c, hc⟩ := CbBasicAux.exists_xi σ (σ ⁻¹ᵁ W₀) s (weightedSectionIdeal K d e) e
        (hσ.comap_le_ofIdealTop_span_pow (le_refl _)) V ⟨P, hPaff⟩ (hPU'.trans hU') g hg
      exact ⟨P, hPU', hzP, c, hc.trans
        (Helpers_lem_tzn1_etale_derivations.resMap_appLE _ hU' hPU' g).symm⟩)
  exact ⟨y, _, hy, h2 V.1 hV g e hle U' hU' y hy, rfl⟩

end MMP
