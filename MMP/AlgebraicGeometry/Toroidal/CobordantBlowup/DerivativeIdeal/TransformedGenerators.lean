module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.TransformedDerivations
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivationTransform
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivationTransform

/-!
# Local generators of transformed modules of logarithmic derivations

Let `W` and `B` be schemes over a field `k` of characteristic zero, let `D_W` be a reduced divisor
on `W` and let `f : W ⟶ B` be log smooth with respect to `D_W`. Let `K^{1/d}` be a centre on `W`,
given by an ideal `K` and a positive integer `d` (`IsToroidalCentre`), and let `σ : W' ⟶ W` be its
cobordant blow-up with exceptional coordinate `s` (`IsCobordantBlowup`) and boundary
`D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`. Write `𝒟_{W/B}` for the sheaf of derivations of `W` over `B`
which are logarithmic along `D_W`, and `𝒟_{W'/B}` for those of `W'` which are logarithmic along
`D_{W'}`. Let `𝓕 ⊆ 𝒟_{W/B}` be an `𝒪_W`-submodule with transformed module `σ^c(𝓕) ⊆ 𝒟_{W'/B}`
(`transformedDerivations`). For a derivation `δ` of `W` over an open `W₀ ⊆ W`, its transform `sδ`
is the derivation of `W'` over `σ⁻¹(W₀)` which kills `s` and sends `σ^* g` to `s · σ^*(δ g)` for
every section `g` of `𝒪_W` over `W₀`. If `δ₁, …, δₙ ∈ 𝓕(W₀)` generate `𝓕` over `W₀`, then
`sδ₁, …, sδₙ` are sections of `σ^c(𝓕)` over `σ⁻¹(W₀)`, logarithmic along `D_{W'}`, which generate
`σ^c(𝓕)` over `σ⁻¹(W₀)`. In particular `σ^c(𝓕)` is of finite type when `𝓕` is.

## Main results

* `IsCobordantBlowup.exists_transformedDerivations_generators`: local generators `δₗ` of `𝓕` give
  local generators `sδₗ` of `σ^c(𝓕)`, and `σ^c(𝓕)` is of finite type when `𝓕` is.

## Implementation notes

* The submodule `𝓕` is given by a set `𝓕 W₀` of derivations over each open `W₀ ⊆ W`, of which
  only the logarithmic ones (along `D_W`) are used. That `δ₁, …, δₙ` generate `𝓕` over `W₀`
  means that every logarithmic `∂ ∈ 𝓕 W₁` is, near every point of `W₀ ∩ W₁`, an
  `𝒪_W`-combination `∑ₗ hₗ δₗ`. A derivation over an open `X₀` of a scheme `X` acts on
  `Γ(X, V)`, for `V ⊆ X₀`, through `Γ(X, V) ≅ Γ(X₀, X₀ ∩ V)`; two derivations are compared by
  their actions on all sections.
* Generation of `σ^c(𝓕)` by the `sδₗ` is stated for every element of `σ^c(𝓕)`, logarithmic or
  not (all of them are, being locally combinations of logarithmic derivations).
* Abramovich–Temkin–Włodarczyk and Włodarczyk work over `ℂ`; here the base field `k` is any
  field of characteristic zero.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

open CategoryTheory AlgebraicGeometry Opposite LaurentPolynomial

universe u

namespace MMP

namespace CbGenAux

open Helpers_lem_tzn1_mk_derivative_ideal_coherent Helpers_lem_tzn1_etale_derivations

section Transport

variable {W' : Scheme.{u}}

/-- Sections of `X₀` over the preimage of `P`, viewed as sections of `W'` over `P`. -/
private noncomputable def rho (X₀ : W'.Opens) (P : W'.Opens) (hP : P ≤ X₀) :
    Γ(X₀.toScheme, X₀.ι ⁻¹ᵁ P) →+* Γ(W', P) :=
  ((X₀.ι.appIso (X₀.ι ⁻¹ᵁ P)).inv ≫ W'.presheaf.map (homOfLE (le_image_preimage hP)).op).hom

private lemma act_eq_rho {B : Scheme.{u}} {q : W' ⟶ B} {X₀ : W'.Opens} (D : Der q X₀)
    (P : W'.Opens) (hP : P ≤ X₀) (g : Γ(W', P)) :
    act D P hP g = rho X₀ P hP (D.d (X := op (X₀.ι ⁻¹ᵁ P)) (X₀.ι.app P g)) := rfl

private lemma appLE_eq_appIso (X₀ : W'.Opens) (O : W'.Opens) (V : X₀.toScheme.Opens)
    (h : V ≤ X₀.ι ⁻¹ᵁ O) (hI : X₀.ι ''ᵁ V ≤ O) (y : Γ(W', O)) :
    X₀.ι.appLE O V h y = (X₀.ι.appIso V).hom (W'.presheaf.map (homOfLE hI).op y) := by
  have hle : V ≤ X₀.ι ⁻¹ᵁ (X₀.ι ''ᵁ V) := (X₀.ι.preimage_image_eq V).ge
  have := Scheme.Hom.map_appLE X₀.ι hle (homOfLE hI).op
  have h2 := congrArg (fun φ => φ.hom y) this
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  symm
  refine Eq.trans ?_ h2
  show (X₀.ι.appIso V).hom (W'.presheaf.map (homOfLE hI).op y) = _
  rw [Scheme.Hom.appIso_hom']

private lemma rho_appLE (X₀ : W'.Opens) (P : W'.Opens) (hP : P ≤ X₀) (O : W'.Opens)
    (hPO : P ≤ O) (h : X₀.ι ⁻¹ᵁ P ≤ X₀.ι ⁻¹ᵁ O) (y : Γ(W', O)) :
    rho X₀ P hP (X₀.ι.appLE O (X₀.ι ⁻¹ᵁ P) h y) = resMap hPO y := by
  have hI : X₀.ι ''ᵁ (X₀.ι ⁻¹ᵁ P) ≤ O := by
    rintro _ ⟨z, hz, rfl⟩
    exact hPO hz
  rw [appLE_eq_appIso X₀ O _ h hI y]
  unfold rho
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [Iso.hom_inv_id_apply]
  exact resMap_comp hI _ y

private lemma rho_pullback {W : Scheme.{u}} (σ : W' ⟶ W) (X₀ : W'.Opens) (P : W'.Opens)
    (hP : P ≤ X₀) (U : W.Opens) (hPU : P ≤ σ ⁻¹ᵁ U)
    (hUV : X₀.ι ⁻¹ᵁ P ≤ (X₀.ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)) :
    rho X₀ P hP ((X₀.ι ≫ σ).appLE U (X₀.ι ⁻¹ᵁ P) hUV g) = σ.appLE U P hPU g := by
  have e := Scheme.Hom.appLE_comp_appLE X₀.ι σ U (σ ⁻¹ᵁ U) (X₀.ι ⁻¹ᵁ P) le_rfl
    (X₀.ι.preimage_mono hPU)
  have e2 := congrArg (fun φ => φ.hom g) e
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at e2
  rw [← e2, rho_appLE X₀ P hP (σ ⁻¹ᵁ U) hPU]
  exact resMap_appLE σ le_rfl hPU g

private lemma rho_res (X₀ : W'.Opens) (P : W'.Opens) (hP : P ≤ X₀) (V₁ : X₀.toScheme.Opens)
    (hPV : P ≤ X₀.ι ''ᵁ V₁) (h : X₀.ι ⁻¹ᵁ P ≤ V₁) (y : Γ(X₀.toScheme, V₁)) :
    rho X₀ P hP (X₀.toScheme.presheaf.map (homOfLE h).op y) =
      resMap hPV ((X₀.ι.appIso V₁).inv y) := by
  have := Scheme.Hom.appIso_inv_naturality X₀.ι (homOfLE h).op
  have h2 := congrArg (fun φ => φ.hom y) this
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  unfold rho
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
  rw [h2]
  have hIm : X₀.ι ''ᵁ (X₀.ι ⁻¹ᵁ P) ≤ X₀.ι ''ᵁ V₁ := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, h hz, rfl⟩
  have hP' : P ≤ X₀.ι ''ᵁ (X₀.ι ⁻¹ᵁ P) := le_image_preimage hP
  exact resMap_comp hIm hP' _

private lemma app_pullback {W : Scheme.{u}} (σ : W' ⟶ W) (X₀ : W'.Opens) (P : W'.Opens)
    (U : W.Opens) (hPU : P ≤ σ ⁻¹ᵁ U) (hUV : X₀.ι ⁻¹ᵁ P ≤ (X₀.ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)) :
    X₀.ι.app P (σ.appLE U P hPU g) = (X₀.ι ≫ σ).appLE U (X₀.ι ⁻¹ᵁ P) hUV g := by
  have e := Scheme.Hom.appLE_comp_appLE X₀.ι σ U P (X₀.ι ⁻¹ᵁ P) hPU le_rfl
  have e2 := congrArg (fun φ => φ.hom g) e
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at e2
  rw [← e2]
  rw [Scheme.Hom.app_eq_appLE]

private lemma app_res (X₀ : W'.Opens) (P O : W'.Opens) (hPO : P ≤ O) (y : Γ(W', O)) :
    X₀.ι.app P (resMap hPO y) = X₀.ι.appLE O (X₀.ι ⁻¹ᵁ P) (X₀.ι.preimage_mono hPO) y := by
  have e := Scheme.Hom.map_appLE X₀.ι (U := P) (U' := O) (V := X₀.ι ⁻¹ᵁ P) le_rfl
    (homOfLE hPO).op
  have e2 := congrArg (fun φ => φ.hom y) e
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at e2
  rw [Scheme.Hom.app_eq_appLE]
  exact e2

private lemma le_preimage_top {W' : Scheme.{u}} (X₀ : W'.Opens) (V : X₀.toScheme.Opens) :
    V ≤ X₀.ι ⁻¹ᵁ ⊤ := by simp

/-- The condition that a derivation `D` over `V₁` takes the values of `∑ᵢ hᵢ · s∂ᵢ` on `s` and
on the pullbacks `σ^* g`: it kills `s` and sends `σ^* g` to `s · ∑ᵢ hᵢ · σ^*(∂ᵢ g)`. -/
private def TVal {W B : Scheme.{u}} {f : W ⟶ B} (σ : W' ⟶ W) (s : Γ(W', ⊤)) {X₀ : W'.Opens}
    (D : Der (σ ≫ f) X₀) (V₁ : X₀.toScheme.Opens) {m : ℕ} (Wi : Fin m → W.Opens)
    (dr : ∀ i, Der f (Wi i)) (h : Fin m → Γ(X₀.toScheme, V₁)) : Prop :=
  ∀ (V' : X₀.toScheme.Opens) (hV' : V' ≤ V₁),
    D.d (X := op V') (X₀.ι.appLE ⊤ V' (le_preimage_top X₀ V') s) = 0 ∧
    ∀ (U : W.Opens) (hU : ∀ i, U ≤ Wi i) (hUV : V' ≤ (X₀.ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)),
      D.d (X := op V') ((X₀.ι ≫ σ).appLE U V' hUV g) =
        X₀.ι.appLE ⊤ V' (le_preimage_top X₀ V') s * ∑ i,
          X₀.toScheme.presheaf.map (homOfLE hV').op (h i) *
            (X₀.ι ≫ σ).appLE ((Wi i).ι ''ᵁ ((Wi i).ι ⁻¹ᵁ U)) V'
              (by rwa [Scheme.Hom.image_preimage_eq_opensRange_inf,
                Scheme.Opens.opensRange_ι, inf_eq_right.2 (hU i)])
              (((Wi i).ι.appIso ((Wi i).ι ⁻¹ᵁ U)).inv
                ((dr i).d (X := op ((Wi i).ι ⁻¹ᵁ U)) ((Wi i).ι.app U g)))

private lemma preimage_le_of {W : Scheme.{u}} (σ : W' ⟶ W) (X₀ : W'.Opens) {P : W'.Opens}
    {U : W.Opens} (hPU : P ≤ σ ⁻¹ᵁ U) : X₀.ι ⁻¹ᵁ P ≤ (X₀.ι ≫ σ) ⁻¹ᵁ U :=
  X₀.ι.preimage_mono hPU

private lemma preimage_le_of_image (X₀ : W'.Opens) {P : W'.Opens} (V₁ : X₀.toScheme.Opens)
    (hP : P ≤ X₀.ι ''ᵁ V₁) : X₀.ι ⁻¹ᵁ P ≤ V₁ :=
  (X₀.ι.preimage_mono hP).trans (X₀.ι.preimage_image_eq V₁).le

private lemma act_transformed_s {W B : Scheme.{u}} {f : W ⟶ B} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    {X₀ : W'.Opens} (D : Der (σ ≫ f) X₀) (V₁ : X₀.toScheme.Opens) {m : ℕ} (Wi : Fin m → W.Opens)
    (dr : ∀ i, Der f (Wi i)) (h : Fin m → Γ(X₀.toScheme, V₁)) (hval : TVal σ s D V₁ Wi dr h)
    (P : W'.Opens) (hP : P ≤ X₀.ι ''ᵁ V₁) :
    act D P (hP.trans (image_le X₀ V₁)) (resMap le_top s) = 0 := by
  have hle := preimage_le_of_image X₀ V₁ hP
  rw [act_eq_rho, app_res X₀ P ⊤ le_top s]
  have := (hval _ hle).1
  rw [this]
  exact (rho X₀ P _).map_zero

private lemma act_transformed {W B : Scheme.{u}} {f : W ⟶ B} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    {X₀ : W'.Opens} (D : Der (σ ≫ f) X₀) (V₁ : X₀.toScheme.Opens) {m : ℕ} (Wi : Fin m → W.Opens)
    (dr : ∀ i, Der f (Wi i)) (h : Fin m → Γ(X₀.toScheme, V₁)) (hval : TVal σ s D V₁ Wi dr h)
    (P : W'.Opens) (hP : P ≤ X₀.ι ''ᵁ V₁) (U : W.Opens) (hU : ∀ i, U ≤ Wi i)
    (hPU : P ≤ σ ⁻¹ᵁ U) (g : Γ(W, U)) :
    act D P (hP.trans (image_le X₀ V₁)) (σ.appLE U P hPU g) =
      resMap le_top s * ∑ i, resMap hP ((X₀.ι.appIso V₁).inv (h i)) *
        σ.appLE U P hPU (act (dr i) U (hU i) g) := by
  have hle := preimage_le_of_image X₀ V₁ hP
  have hUV := preimage_le_of σ X₀ hPU
  rw [act_eq_rho, app_pullback σ X₀ P U hPU hUV g, (hval _ hle).2 U hU hUV g, map_mul,
    rho_appLE X₀ P _ ⊤ le_top, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, rho_res X₀ P _ V₁ hP hle]
  congr 1
  have := appLE_resMap (X₀.ι ≫ σ) hUV (le_image_preimage (hU i)) 
    (((Wi i).ι.appIso ((Wi i).ι ⁻¹ᵁ U)).inv ((dr i).d (X := op ((Wi i).ι ⁻¹ᵁ U)) ((Wi i).ι.app U g)))
  rw [← this, rho_pullback σ X₀ P _ U hPU hUV]
  rfl

/-- The values of a derivation `E` of `X₀` on `s` and on the pullbacks, as for `s δ`. -/
private lemma act_pullback_value {W B : Scheme.{u}} {f : W ⟶ B} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    {X₀ : W'.Opens} (D : Der (σ ≫ f) X₀) (P : W'.Opens) (hP : P ≤ X₀) (U : W.Opens)
    (hPU : P ≤ σ ⁻¹ᵁ U) (g y : Γ(W, U))
    (hE : D.d (X := op (X₀.ι ⁻¹ᵁ P)) ((X₀.ι ≫ σ).appLE U (X₀.ι ⁻¹ᵁ P)
        (preimage_le_of σ X₀ hPU) g) =
      X₀.ι.appLE ⊤ (X₀.ι ⁻¹ᵁ P) (le_preimage_top X₀ _) s *
        (X₀.ι ≫ σ).appLE U (X₀.ι ⁻¹ᵁ P) (preimage_le_of σ X₀ hPU) y) :
    act D P hP (σ.appLE U P hPU g) = resMap le_top s * σ.appLE U P hPU y := by
  rw [act_eq_rho, app_pullback σ X₀ P U hPU (preimage_le_of σ X₀ hPU) g, hE, map_mul,
    rho_appLE X₀ P hP ⊤ le_top, rho_pullback σ X₀ P hP U hPU]

private lemma act_kills_s {B : Scheme.{u}} {q : W' ⟶ B} (s : Γ(W', ⊤))
    {X₀ : W'.Opens} (D : Der q X₀) (P : W'.Opens) (hP : P ≤ X₀)
    (hE : D.d (X := op (X₀.ι ⁻¹ᵁ P)) (X₀.ι.appLE ⊤ (X₀.ι ⁻¹ᵁ P) (le_preimage_top X₀ _) s) = 0) :
    act D P hP (resMap le_top s) = 0 := by
  rw [act_eq_rho, app_res X₀ P ⊤ le_top s, hE]
  exact (rho X₀ P _).map_zero

end Transport

section Uniqueness

variable {k : Type u} [Field k] {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)}
  {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
  [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]

private lemma laurentDer_zero {R : Type*} [CommRing R] (a : R[T;T⁻¹]) :
    CbDerivExtAux.laurentDer (0 : Derivation ℤ R R) a = 0 := by
  rw [CbDerivExtAux.laurentDer_apply]
  simp

/-- A derivation of `𝒪_{W'}` over an affine open `P ⊆ σ⁻¹(U)`, with `U ⊆ W` affine, which kills `s`
and `σ^* 𝒪_W(U)` is zero. -/
private lemma uniq_aff (hσ : IsCobordantBlowup p K d σ s) (U : W.affineOpens) (P : W'.Opens)
    (hP : IsAffineOpen P) (hPU : P ≤ σ ⁻¹ᵁ U.1) (θ : Derivation ℤ Γ(W', P) Γ(W', P))
    (hs : θ (resMap le_top s) = 0) (hg : ∀ g : Γ(W, U.1), θ (σ.appLE U.1 P hPU g) = 0) :
    θ = 0 := by
  obtain ⟨j, hj, -, hcomm, ⟨x0, hx0, hxs⟩, -⟩ := hσ.exists_chart U
  haveI := hj
  have hnzd : resMap (le_top : P ≤ ⊤) s ∈ nonZeroDivisors Γ(W', P) :=
    hσ.appLE_mem_nonZeroDivisors (𝟙 W') P
  have hstab : ∀ a ∈ Algebra.adjoin Γ(W, U.1)
      (weightedReesAlgebra K d U : Set Γ(W, U.1)[T;T⁻¹]),
      CbDerivExtAux.laurentDer (0 : Derivation ℤ Γ(W, U.1) Γ(W, U.1)) a ∈ Algebra.adjoin Γ(W, U.1)
        (weightedReesAlgebra K d U : Set Γ(W, U.1)[T;T⁻¹]) := by
    intro a _
    rw [laurentDer_zero]
    exact zero_mem _
  refine derivation_eq_of_etale (CbDerivExtAux.chartMap σ U j P hPU)
    (CbDerivExtAux.chartMap_etale σ U j P hP hPU) θ 0 (fun a => ?_)
  have key := CbDerivExtAux.K_forward (dR := (0 : Derivation ℤ Γ(W, U.1) Γ(W, U.1)))
    (hstab := hstab) x0 hx0 (CbDerivExtAux.chartMap σ U j P hPU) (σ.appLE U.1 P hPU).hom
    (fun g => CbDerivExtAux.chartMap_alg σ U j hcomm P hPU g) (resMap le_top s)
    (CbDerivExtAux.chartMap_sx σ U j x0 s hxs P hPU) hnzd θ hs
    (fun g => (hg g).trans (by simp only [Derivation.zero_apply, map_zero, mul_zero])) a
  rw [key]
  have : CbDerivExtAux.subDer (0 : Derivation ℤ Γ(W, U.1) Γ(W, U.1)) _ hstab a = 0 :=
    Subtype.ext (by rw [CbDerivExtAux.subDer_coe, laurentDer_zero]; rfl)
  rw [this, map_zero]
  rfl

/-- **Uniqueness principle.** A compatible family of derivations of `𝒪_{W'}` over the opens of
`V₀ ⊆ σ⁻¹(Q)` which kill `s` and the pullbacks `σ^* g`, `g ∈ 𝒪_W(U)`, `U ⊆ Q`, vanishes. -/
private lemma uniq (hσ : IsCobordantBlowup p K d σ s) (Q : W.Opens) (V₀ : W'.Opens)
    (hV₀ : V₀ ≤ σ ⁻¹ᵁ Q) (Θ : ∀ P : W'.Opens, P ≤ V₀ → Derivation ℤ Γ(W', P) Γ(W', P))
    (hres : ∀ (P P' : W'.Opens) (hP : P ≤ V₀) (h : P' ≤ P) (a : Γ(W', P)),
      resMap h (Θ P hP a) = Θ P' (h.trans hP) (resMap h a))
    (hs : ∀ (P : W'.Opens) (hP : P ≤ V₀), Θ P hP (resMap le_top s) = 0)
    (hg : ∀ (P : W'.Opens) (hP : P ≤ V₀) (U : W.Opens) (_ : U ≤ Q) (hPU : P ≤ σ ⁻¹ᵁ U)
      (g : Γ(W, U)), Θ P hP (σ.appLE U P hPU g) = 0)
    (P : W'.Opens) (hP : P ≤ V₀) (a : Γ(W', P)) : Θ P hP a = 0 := by
  refine ext_of_local fun x hx => ?_
  have hxQ : σ x ∈ Q := hV₀ (hP hx)
  obtain ⟨U, hU, hxU, hUQ⟩ := exists_isAffineOpen_mem_and_subset (x := σ x) (U := Q) hxQ
  have hUQ' : U ≤ Q := hUQ
  obtain ⟨P', hP', hxP', hP'le⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := P ⊓ σ ⁻¹ᵁ U) ⟨hx, hxU⟩
  have hP'P : P' ≤ P := hP'le.trans inf_le_left
  have hP'U : P' ≤ σ ⁻¹ᵁ U := hP'le.trans inf_le_right
  refine ⟨P', hP'P, hxP', ?_⟩
  rw [hres P P' hP hP'P a, map_zero]
  have := uniq_aff hσ ⟨U, hU⟩ P' hP' hP'U (Θ P' (hP'P.trans hP)) (hs _ _)
    (fun g => hg P' _ U hUQ' hP'U g)
  rw [this]
  rfl

end Uniqueness

section Generation

private lemma der_sum_apply {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (D : ι → Derivation ℤ A A) (a : A) : (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

private lemma comb_apply {A : Type*} [CommRing A] {ι : Type*} (s : Finset ι)
    (D₀ : Derivation ℤ A A) (c : ι → A) (D : ι → Derivation ℤ A A) (a : A) :
    (D₀ - ∑ i ∈ s, c i • D i) a = D₀ a - ∑ i ∈ s, c i * D i a := by
  rw [Derivation.sub_apply, der_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]

/-- **Generation.** Locally on `σ⁻¹(W₀)`, every element of `σ^c(𝓕)` is an `𝒪_{W'}`-combination of
the `s δₗ`. -/
private lemma gen_core {k : Type u} [Field k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {f : W ⟶ B} {DW : W.IdealSheafData} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    (F : ∀ W₀ : W.Opens, Set (Der f W₀)) (W₀ : W.Opens) {n : ℕ} (δ : Fin n → Der f W₀)
    (hcomb : ∀ (W₁ : W.Opens), ∀ D ∈ F W₁, IsLogDerivation (DW.comap W₁.ι) D →
      ∀ x ∈ W₀ ⊓ W₁, ∃ (V : W.Opens) (_ : x ∈ V) (hV : V ≤ W₀ ⊓ W₁) (h : Fin n → Γ(W, V)),
        ∀ (V' : W.Opens) (hV' : V' ≤ V) (g : Γ(W, V')),
          act D V' (hV'.trans (hV.trans inf_le_right)) g =
            ∑ l, resMap hV' (h l) * act (δ l) V' (hV'.trans (hV.trans inf_le_left)) g)
    (E : Fin n → Der (σ ≫ f) (σ ⁻¹ᵁ W₀))
    (hEs : ∀ (l : Fin n) (V' : (σ ⁻¹ᵁ W₀).toScheme.Opens),
      (E l).d (X := op V') ((σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (le_preimage_top _ V') s) = 0)
    (hEg : ∀ (l : Fin n) (V' : (σ ⁻¹ᵁ W₀).toScheme.Opens) (U : W.Opens) (hU : U ≤ W₀)
      (hUV : V' ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)),
      (E l).d (X := op V') (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V' hUV g) =
        (σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (le_preimage_top _ V') s *
          ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V' hUV (act (δ l) U hU g))
    (W'₁ : W'.Opens) (D : Der (σ ≫ f) W'₁) (hD : D ∈ transformedDerivations f DW σ s F W'₁)
    (x : W') (hx : x ∈ σ ⁻¹ᵁ W₀ ⊓ W'₁) :
    ∃ (V : W'.Opens) (_ : x ∈ V) (hV : V ≤ σ ⁻¹ᵁ W₀ ⊓ W'₁) (h : Fin n → Γ(W', V)),
      ∀ (V' : W'.Opens) (hV' : V' ≤ V) (g : Γ(W', V')),
        act D V' (hV'.trans (hV.trans inf_le_right)) g =
          ∑ l, resMap hV' (h l) * act (E l) V' (hV'.trans (hV.trans inf_le_left)) g := by
  classical
  obtain ⟨V₁, hxV₁, m, Wi, dr, h, hmem, hV₁Wi, hval⟩ := hD ⟨x, hx.2⟩
  have hσx : ∀ i, σ x ∈ Wi i := fun i => hV₁Wi i hxV₁
  choose Vi hxVi hVi r hr using fun i =>
    hcomb (Wi i) (dr i) (hmem i).1 (hmem i).2 (σ x) ⟨hx.1, hσx i⟩
  let O : W.Opens := ⟨⋂ i, (Vi i : Set W), isOpen_iInter_of_finite fun i => (Vi i).isOpen⟩
  let Q : W.Opens := W₀ ⊓ O
  have hxQ : σ x ∈ Q := ⟨hx.1, Set.mem_iInter.2 fun i => hxVi i⟩
  have hQW₀ : Q ≤ W₀ := inf_le_left
  have hQVi : ∀ i, Q ≤ Vi i := fun i y hy => Set.mem_iInter.1 hy.2 i
  let V : W'.Opens := W'₁.ι ''ᵁ V₁ ⊓ σ ⁻¹ᵁ Q
  have hxV : x ∈ V := ⟨⟨⟨x, hx.2⟩, hxV₁, rfl⟩, hxQ⟩
  have hVI : V ≤ W'₁.ι ''ᵁ V₁ := inf_le_left
  have hVQ : V ≤ σ ⁻¹ᵁ Q := inf_le_right
  have hVle : V ≤ σ ⁻¹ᵁ W₀ ⊓ W'₁ :=
    le_inf (fun y hy => hQW₀ (hVQ hy)) (hVI.trans (image_le W'₁ V₁))
  have hVσ : ∀ i, V ≤ σ ⁻¹ᵁ (Vi i) := fun i => hVQ.trans (σ.preimage_mono (hQVi i))
  obtain ⟨hl, hhl⟩ : ∃ hl : Fin n → Γ(W', V), ∀ l, hl l =
      ∑ i, resMap hVI ((W'₁.ι.appIso V₁).inv (h i)) * σ.appLE (Vi i) V (hVσ i) (r i l) :=
    ⟨_, fun _ => rfl⟩
  refine ⟨V, hxV, hVle, hl, ?_⟩
  have hDle : ∀ {P : W'.Opens}, P ≤ V → P ≤ W'₁ := fun hP => (hP.trans hVle).trans inf_le_right
  have hEle : ∀ {P : W'.Opens}, P ≤ V → P ≤ σ ⁻¹ᵁ W₀ := fun hP => (hP.trans hVle).trans inf_le_left
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ∀ P : W'.Opens, P ≤ V → Derivation ℤ Γ(W', P) Γ(W', P),
      ∀ P hP a, Θ P hP a = act D P (hDle hP) a -
        ∑ l, resMap hP (hl l) * act (E l) P (hEle hP) a :=
    ⟨fun P hP => CbDerivExtAux.ddDer D P (hDle hP) -
      ∑ l, resMap hP (hl l) • CbDerivExtAux.ddDer (E l) P (hEle hP), fun P hP a => by
      rw [comb_apply]
      rfl⟩
  have hres : ∀ (P P' : W'.Opens) (hP : P ≤ V) (h' : P' ≤ P) (a : Γ(W', P)),
      resMap h' (Θ P hP a) = Θ P' (h'.trans hP) (resMap h' a) := by
    intro P P' hP h' a
    rw [hΘ, hΘ, map_sub, map_sum]
    congr 1
    · exact (act_res D (hDle hP) h' a).symm
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, resMap_comp]
      exact congrArg _ (act_res (E l) (hEle hP) h' a).symm
  have hs : ∀ (P : W'.Opens) (hP : P ≤ V), Θ P hP (resMap le_top s) = 0 := by
    intro P hP
    rw [hΘ, act_transformed_s σ s D V₁ Wi dr h hval P (hP.trans hVI), zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [act_kills_s s (E l) P (hEle hP) (hEs l _), mul_zero]
  have hg : ∀ (P : W'.Opens) (hP : P ≤ V) (U : W.Opens) (_ : U ≤ Q) (hPU : P ≤ σ ⁻¹ᵁ U)
      (g : Γ(W, U)), Θ P hP (σ.appLE U P hPU g) = 0 := by
    intro P hP U hUQ hPU g
    have hU : ∀ i, U ≤ Wi i := fun i => (hUQ.trans (hQVi i)).trans ((hVi i).trans inf_le_right)
    have hUW₀ : U ≤ W₀ := hUQ.trans hQW₀
    have hE : ∀ l, act (E l) P (hEle hP) (σ.appLE U P hPU g) =
        resMap le_top s * σ.appLE U P hPU (act (δ l) U hUW₀ g) := fun l =>
      act_pullback_value σ s (E l) P (hEle hP) U hPU g (act (δ l) U hUW₀ g)
        (hEg l _ U hUW₀ (preimage_le_of σ _ hPU) g)
    have hdr : ∀ i, act (dr i) U (hU i) g =
        ∑ l, resMap (hUQ.trans (hQVi i)) (r i l) * act (δ l) U hUW₀ g :=
      fun i => hr i U (hUQ.trans (hQVi i)) g
    have hL : ∀ i, σ.appLE U P hPU (act (dr i) U (hU i) g) =
        ∑ l, σ.appLE (Vi i) P (hP.trans (hVσ i)) (r i l) * σ.appLE U P hPU (act (δ l) U hUW₀ g) := by
      intro i
      rw [hdr i, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, appLE_resMap σ hPU (hUQ.trans (hQVi i))]
    have hR : ∀ l, resMap hP (hl l) = ∑ i, resMap (hP.trans hVI) ((W'₁.ι.appIso V₁).inv (h i)) *
        σ.appLE (Vi i) P (hP.trans (hVσ i)) (r i l) := by
      intro l
      rw [hhl, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, resMap_comp, resMap_appLE σ (hVσ i) hP]
    rw [hΘ, act_transformed σ s D V₁ Wi dr h hval P (hP.trans hVI) U hU hPU g, sub_eq_zero]
    simp only [hE, hR, hL]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  intro V' hV' g
  have := uniq hσ Q V hVQ Θ hres hs hg V' hV' g
  rw [hΘ] at this
  exact sub_eq_zero.1 this

/-- The transformed generators `s δₗ`, and their generation of `σ^c(𝓕)`. -/
private lemma exists_E_full {k : Type u} [Field k] [CharZero k] {B W W' : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    (hW : IsLogSmoothOver sB DB f DW) {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    (F : ∀ W₀ : W.Opens, Set (Der f W₀)) (W₀ : W.Opens) {n : ℕ} (δ : Fin n → Der f W₀)
    (hδ : ∀ l, δ l ∈ F W₀ ∧ IsLogDerivation (DW.comap W₀.ι) (δ l))
    (hcomb : ∀ (W₁ : W.Opens), ∀ D ∈ F W₁, IsLogDerivation (DW.comap W₁.ι) D →
      ∀ x ∈ W₀ ⊓ W₁, ∃ (V : W.Opens) (_ : x ∈ V) (hV : V ≤ W₀ ⊓ W₁) (h : Fin n → Γ(W, V)),
        ∀ (V' : W.Opens) (hV' : V' ≤ V) (g : Γ(W, V')),
          act D V' (hV'.trans (hV.trans inf_le_right)) g =
            ∑ l, resMap hV' (h l) * act (δ l) V' (hV'.trans (hV.trans inf_le_left)) g) :
    ∃ E : Fin n → Der (σ ≫ f) (σ ⁻¹ᵁ W₀),
      (∀ l, E l ∈ transformedDerivations f DW σ s F (σ ⁻¹ᵁ W₀) ∧
        IsLogDerivation ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop
          (Ideal.span {s})).radical.comap (σ ⁻¹ᵁ W₀).ι) (E l) ∧
        ∀ V' : (σ ⁻¹ᵁ W₀).toScheme.Opens,
          (E l).d (X := op V') ((σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (le_preimage_top _ V') s) = 0 ∧
          ∀ (U : W.Opens) (hU : U ≤ W₀) (hUV : V' ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)),
            (E l).d (X := op V') (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V' hUV g) =
              (σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (le_preimage_top _ V') s *
                ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V' hUV (act (δ l) U hU g)) ∧
      ∀ (W'₁ : W'.Opens), ∀ D ∈ transformedDerivations f DW σ s F W'₁,
        ∀ x ∈ σ ⁻¹ᵁ W₀ ⊓ W'₁, ∃ (V : W'.Opens) (_ : x ∈ V) (hV : V ≤ σ ⁻¹ᵁ W₀ ⊓ W'₁)
          (h : Fin n → Γ(W', V)),
          ∀ (V' : W'.Opens) (hV' : V' ≤ V) (g : Γ(W', V')),
            act D V' (hV'.trans (hV.trans inf_le_right)) g =
              ∑ l, resMap hV' (h l) * act (E l) V' (hV'.trans (hV.trans inf_le_left)) g := by
  have hE : ∀ l, ∃ E : Der (σ ≫ f) (σ ⁻¹ᵁ W₀),
      IsLogDerivation ((DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop
        (Ideal.span {s})).radical.comap (σ ⁻¹ᵁ W₀).ι) E ∧
      ∀ V' : (σ ⁻¹ᵁ W₀).toScheme.Opens,
        E.d (X := op V') ((σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (le_preimage_top _ V') s) = 0 ∧
        ∀ (U : W.Opens) (hU : U ≤ W₀) (hUV : V' ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)),
          E.d (X := op V') (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V' hUV g) =
            (σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (le_preimage_top _ V') s *
              ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE (W₀.ι ''ᵁ (W₀.ι ⁻¹ᵁ U)) V'
                (by rwa [Scheme.Hom.image_preimage_eq_opensRange_inf,
                  Scheme.Opens.opensRange_ι, inf_eq_right.2 hU])
                ((W₀.ι.appIso (W₀.ι ⁻¹ᵁ U)).inv
                  ((δ l).d (X := op (W₀.ι ⁻¹ᵁ U)) (W₀.ι.app U g))) := by
    intro l
    obtain ⟨-, E, h1, h2⟩ :=
      IsCobordantBlowup.exists_isLogDerivation_transform hW hK hσ W₀ (δ l) (hδ l).2
    exact ⟨E, h1, h2⟩
  choose E hlog hval using hE
  have hact : ∀ (l : Fin n) (V : (σ ⁻¹ᵁ W₀).toScheme.Opens) (U : W.Opens) (hU : U ≤ W₀)
      (hUV : V ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)),
      (E l).d (X := op V) (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V hUV g) =
        (σ ⁻¹ᵁ W₀).ι.appLE ⊤ V (le_preimage_top _ V) s *
          ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V hUV (act (δ l) U hU g) := by
    intro l V U hU hUV g
    rw [(hval l V).2 U hU hUV g]
    congr 1
    exact (appLE_resMap ((σ ⁻¹ᵁ W₀).ι ≫ σ) hUV (le_image_preimage hU) _).symm
  refine ⟨E, fun l => ⟨?_, hlog l, fun V => ⟨(hval l V).1, hact l V⟩⟩, ?_⟩
  · intro x
    refine ⟨⊤, trivial, 1, fun _ => W₀, fun _ => δ l, fun _ => 1,
      fun _ => ⟨(hδ l).1, (hδ l).2⟩, fun _ => fun y _ => y.2, fun V' _ => ⟨(hval l V').1, ?_⟩⟩
    intro U hU hUV g
    rw [(hval l V').2 U (hU 0) hUV g]
    simp only [Fin.sum_univ_one, map_one, one_mul]
    rfl
  · intro W'₁ D hD x hx
    exact gen_core hσ F W₀ δ hcomb E (fun l V => (hval l V).1) (fun l V U hU hUV g => hact l V U hU hUV g)
      W'₁ D hD x hx

end Generation

end CbGenAux

/-- **Generators of the transformed module.** Let `σ : W' ⟶ W` be the cobordant blow-up, with
exceptional coordinate `s`, of a centre `K^{1/d}` on a log smooth `B`-scheme `(W, D_W, f)` over a
field of characteristic zero, and `𝓕` a family of logarithmic derivations of `W`. If
`δ₁, …, δₙ ∈ 𝓕(W₀)` are logarithmic and generate `𝓕` over `W₀`, then there are logarithmic
derivations `sδ₁, …, sδₙ ∈ σ^c(𝓕)(σ⁻¹(W₀))` of `W'` (along `D_{W'} = (σ⁻¹(D_W) ∪ V(s))_red`),
killing `s` and sending `σ^* g` to `s · σ^*(δₗ g)` for every section `g` of `𝒪_W` over `W₀`, which
generate `σ^c(𝓕)` over `σ⁻¹(W₀)`: every section of `σ^c(𝓕)` is, near every point of `σ⁻¹(W₀)`,
an `𝒪_{W'}`-combination of them. In particular, if `𝓕` is of finite type then so is `σ^c(𝓕)`. -/
@[mmp "lem_tzn1_cb_flem_transformed_generators"]
public theorem IsCobordantBlowup.exists_transformedDerivations_generators {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    (F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)) :
    let act : ∀ {X Y : Scheme.{u}} {q : X ⟶ Y} {X₀ : X.Opens},
        (PresheafOfModulesOfCommRing.unit X₀.toScheme.presheaf).Derivation (X₀.ι ≫ q).c →
          ∀ V : X.Opens, V ≤ X₀ → Γ(X, V) → Γ(X, V) :=
      fun {X _ _ X₀} δ V hV g ↦
        X.presheaf.map (homOfLE (by
            rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
            exact le_inf hV le_rfl : V ≤ X₀.ι ''ᵁ (X₀.ι ⁻¹ᵁ V))).op
          ((X₀.ι.appIso (X₀.ι ⁻¹ᵁ V)).inv (δ.d (X := op (X₀.ι ⁻¹ᵁ V)) (X₀.ι.app V g)))
    let DW' : W'.IdealSheafData :=
      (DW.comap σ ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s})).radical
    (∀ (W₀ : W.Opens) (n : ℕ)
        (δ : Fin n → (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation
          (W₀.ι ≫ f).c),
      (∀ l, δ l ∈ F W₀ ∧ IsLogDerivation (DW.comap W₀.ι) (δ l)) →
      (∀ (W₁ : W.Opens), ∀ D ∈ F W₁, IsLogDerivation (DW.comap W₁.ι) D →
        ∀ x ∈ W₀ ⊓ W₁, ∃ (V : W.Opens) (_ : x ∈ V) (hV : V ≤ W₀ ⊓ W₁) (h : Fin n → Γ(W, V)),
          ∀ (V' : W.Opens) (hV' : V' ≤ V) (g : Γ(W, V')),
            act D V' (hV'.trans (hV.trans inf_le_right)) g =
              ∑ l, W.presheaf.map (homOfLE hV').op (h l) *
                act (δ l) V' (hV'.trans (hV.trans inf_le_left)) g) →
      ∃ E : Fin n → (PresheafOfModulesOfCommRing.unit (σ ⁻¹ᵁ W₀).toScheme.presheaf).Derivation
          ((σ ⁻¹ᵁ W₀).ι ≫ σ ≫ f).c,
        (∀ l, E l ∈ transformedDerivations f DW σ s F (σ ⁻¹ᵁ W₀) ∧
          IsLogDerivation (DW'.comap (σ ⁻¹ᵁ W₀).ι) (E l) ∧
          ∀ V' : (σ ⁻¹ᵁ W₀).toScheme.Opens,
            (E l).d (X := op V') ((σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (by simp) s) = 0 ∧
            ∀ (U : W.Opens) (hU : U ≤ W₀) (hUV : V' ≤ ((σ ⁻¹ᵁ W₀).ι ≫ σ) ⁻¹ᵁ U)
              (g : Γ(W, U)),
              (E l).d (X := op V') (((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V' hUV g) =
                (σ ⁻¹ᵁ W₀).ι.appLE ⊤ V' (by simp) s *
                  ((σ ⁻¹ᵁ W₀).ι ≫ σ).appLE U V' hUV (act (δ l) U hU g)) ∧
        ∀ (W'₁ : W'.Opens), ∀ D ∈ transformedDerivations f DW σ s F W'₁,
          ∀ x ∈ σ ⁻¹ᵁ W₀ ⊓ W'₁, ∃ (V : W'.Opens) (_ : x ∈ V) (hV : V ≤ σ ⁻¹ᵁ W₀ ⊓ W'₁)
            (h : Fin n → Γ(W', V)),
            ∀ (V' : W'.Opens) (hV' : V' ≤ V) (g : Γ(W', V')),
              act D V' (hV'.trans (hV.trans inf_le_right)) g =
                ∑ l, W'.presheaf.map (homOfLE hV').op (h l) *
                  act (E l) V' (hV'.trans (hV.trans inf_le_left)) g) ∧
    ((∀ w : W, ∃ (W₀ : W.Opens) (_ : w ∈ W₀) (n : ℕ)
        (δ : Fin n → (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation
          (W₀.ι ≫ f).c),
        (∀ l, δ l ∈ F W₀ ∧ IsLogDerivation (DW.comap W₀.ι) (δ l)) ∧
        ∀ (W₁ : W.Opens), ∀ D ∈ F W₁, IsLogDerivation (DW.comap W₁.ι) D →
          ∀ x ∈ W₀ ⊓ W₁, ∃ (V : W.Opens) (_ : x ∈ V) (hV : V ≤ W₀ ⊓ W₁) (h : Fin n → Γ(W, V)),
            ∀ (V' : W.Opens) (hV' : V' ≤ V) (g : Γ(W, V')),
              act D V' (hV'.trans (hV.trans inf_le_right)) g =
                ∑ l, W.presheaf.map (homOfLE hV').op (h l) *
                  act (δ l) V' (hV'.trans (hV.trans inf_le_left)) g) →
      ∀ w' : W', ∃ (W'₀ : W'.Opens) (_ : w' ∈ W'₀) (n : ℕ)
        (E : Fin n → (PresheafOfModulesOfCommRing.unit W'₀.toScheme.presheaf).Derivation
          (W'₀.ι ≫ σ ≫ f).c),
        (∀ l, E l ∈ transformedDerivations f DW σ s F W'₀ ∧
          IsLogDerivation (DW'.comap W'₀.ι) (E l)) ∧
        ∀ (W'₁ : W'.Opens), ∀ D ∈ transformedDerivations f DW σ s F W'₁,
          ∀ x ∈ W'₀ ⊓ W'₁, ∃ (V : W'.Opens) (_ : x ∈ V) (hV : V ≤ W'₀ ⊓ W'₁)
            (h : Fin n → Γ(W', V)),
            ∀ (V' : W'.Opens) (hV' : V' ≤ V) (g : Γ(W', V')),
              act D V' (hV'.trans (hV.trans inf_le_right)) g =
                ∑ l, W'.presheaf.map (homOfLE hV').op (h l) *
                  act (E l) V' (hV'.trans (hV.trans inf_le_left)) g) := by
  intro act DW'
  refine ⟨fun W₀ n δ hδ hcomb => ?_, fun hF w' => ?_⟩
  · obtain ⟨E, hE1, hE2⟩ := CbGenAux.exists_E_full hW hK hσ F W₀ δ hδ hcomb
    exact ⟨E, hE1, hE2⟩
  · obtain ⟨W₀, hw, n, δ, hδ, hcomb⟩ := hF (σ w')
    obtain ⟨E, hE1, hE2⟩ := CbGenAux.exists_E_full hW hK hσ F W₀ δ hδ hcomb
    exact ⟨σ ⁻¹ᵁ W₀, hw, n, E, fun l => ⟨(hE1 l).1, (hE1 l).2.1⟩, hE2⟩

end MMP
