module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TaylorPair
public import MMP.AlgebraicGeometry.Toroidal.SncBase
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.WeightedSectionIdeal
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.LiftCobordantBlowup
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivationTransform
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtension
public import MMP.AlgebraicGeometry.Morphisms.Etale.DerivationExtensionIdeal
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalDivisibility
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.DerivationTransform
import all MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Gluing.LiftCobordantBlowup

/-!
# Taylor pairs and the centres of an admissible sequence

Let `(ψ, χ, ∂, h, ∂⁻, h⁻)` be a Taylor pair for the marked ideal `(ℐ, a)` on the log smooth
`B`-scheme `W` (`IsTaylorPair`), with `ψ, χ : W̄ ⟶ W`, and let `W_n → ⋯ → W_0 = W` be an
`(ℐ, a)`-admissible cobordant sequence (`CobordantSequence.IsAdmissible`) with centres
`K_k^{1/d_k}`. Put `W̄_0 = W̄`, `ψ_0 = ψ`, `χ_0 = χ`, and let `W̄_{k+1}` be the cobordant blow-up
of `W̄_k` along `(ψ_k^* K_k)^{1/d_k}` (`IsCobordantBlowup`), with exceptional coordinate `s̄`, and
`ψ_{k+1}, χ_{k+1} : W̄_{k+1} ⟶ W_{k+1}` the morphisms induced by `ψ_k` and `χ_k`. Then for every
`k < n` and `e ∈ ℤ` the ideals of sections `(J_k)_e = J_e(K_k, d_k)` (`weightedSectionIdeal`)
satisfy `ψ_k^* (J_k)_e = χ_k^* (J_k)_e`.

## Main results

* `IsTaylorPair.comap_weightedSectionIdeal_eq_of_isAdmissible`: the pullbacks of the ideals of
  sections of an admissible centre along the lifted morphisms `ψ_n, χ_n` agree.

## Implementation notes

* The statement is made for the centre after the last stage of a sequence `S` of length `n`: a
  centre `K^{1/d}` on `W_n` that is `a`-admissible for the running ideal `ℐ_n` of `S`. The
  `k`-th centre of a longer admissible sequence is of this form for the truncation of length `k`,
  so this gives the equality for every `k < n`.
* The tower `(W̄_k, ψ_k, χ_k)` is a hypothesis, a predicate on `(W̄_n, ψ_n, χ_n)` defined by
  recursion on `S`. For the empty sequence it says that `W̄_0 ≅ W̄` compatibly with `ψ_0, χ_0` and
  `ψ, χ`. For the extension of `S` by the blow-up `σ : W_{n+1} ⟶ W_n` with exceptional coordinate
  `s` along `K^{1/d}`, it says that there are `(W̄_n, ψ_n, χ_n)` satisfying the predicate for `S`,
  a cobordant blow-up `σ̄ : W̄_{n+1} ⟶ W̄_n` along `(ψ_n^* K)^{1/d}` (for some action of `𝔾ₘ`)
  with exceptional coordinate `s̄`, and that `ψ_{n+1}, χ_{n+1}` lie over `ψ_n, χ_n`
  (`σ ∘ ψ_{n+1} = ψ_n ∘ σ̄`, `σ ∘ χ_{n+1} = χ_n ∘ σ̄`) and pull `s` back to `s̄`. These two
  conditions characterise the induced morphisms, since `s̄` is a non-zero-divisor and the
  homogeneous sections `g s^{-e}` of the Rees algebra are then determined by `g` and `s`.
* The pullback `φ^* ℐ = ℐ 𝒪_{W̄}` of an ideal sheaf is `Scheme.IdealSheafData.comap`.
* The hypotheses `1 ≤ a`, a field of characteristic zero and an SNC base are those under which
  Taylor pairs lift along admissible blow-ups.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Principalization of ideals on toroidal orbifolds*,
  arXiv:1709.03185], the lemma on homogenization, part (4)
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace SeqSectionsAux

open Opposite Helpers_lem_tzn1_mk_derivative_ideal_coherent

private theorem seq_isLogSmooth {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s) :
    IsLogSmoothOver sB DB fX DX := by
  cases S with
  | nil hW => exact hW
  | snoc S K d hK _ _ σ s act' _ _ _ hX' _ => exact hX'

private theorem stalkMap_pow_mem {X Y : Scheme.{u}} (e : X ⟶ Y) (x : X) (N : ℕ)
    {y : Y.presheaf.stalk (e.base x)}
    (hy : y ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk (e.base x)) ^ N) :
    (e.stalkMap x).hom y ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) ^ N := by
  have h1 := Ideal.mem_map_of_mem (e.stalkMap x).hom hy
  rw [Ideal.map_pow] at h1
  refine Ideal.pow_right_mono ?_ N h1
  refine Ideal.map_le_iff_le_comap.2 (fun a ha => ?_)
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  exact ((IsLocalRing.mem_maximalIdeal _).1 ha) (isUnit_of_map_unit _ _ hu)

private theorem taylor_transport {W W' Y : Scheme.{u}} (e : Y ⟶ W') (φ₁ φ₂ : W' ⟶ W)
    (E : ∀ (U : W.Opens) (N : ℕ), Γ(W, U) → Γ(W, U)) (q : Y)
    (H : ∀ (U : W.Opens) (hψ : e.base q ∈ φ₁ ⁻¹ᵁ U) (hχ : e.base q ∈ φ₂ ⁻¹ᵁ U) (g : Γ(W, U))
      (N : ℕ),
        W'.presheaf.germ (φ₂ ⁻¹ᵁ U) (e.base q) hχ (φ₂.app U g) -
            W'.presheaf.germ (φ₁ ⁻¹ᵁ U) (e.base q) hψ (φ₁.app U (E U N g)) ∈
          IsLocalRing.maximalIdeal (W'.presheaf.stalk (e.base q)) ^ N) :
    ∀ (U : W.Opens) (hψ : q ∈ (e ≫ φ₁) ⁻¹ᵁ U) (hχ : q ∈ (e ≫ φ₂) ⁻¹ᵁ U) (g : Γ(W, U)) (N : ℕ),
        Y.presheaf.germ ((e ≫ φ₂) ⁻¹ᵁ U) q hχ ((e ≫ φ₂).app U g) -
            Y.presheaf.germ ((e ≫ φ₁) ⁻¹ᵁ U) q hψ ((e ≫ φ₁).app U (E U N g)) ∈
          IsLocalRing.maximalIdeal (Y.presheaf.stalk q) ^ N := by
  intro U hψ hχ g N
  have h := stalkMap_pow_mem e q N (H U hψ hχ g N)
  have key : ∀ (φ : W' ⟶ W) (hφ : q ∈ (e ≫ φ) ⁻¹ᵁ U) (x : Γ(W, U)),
      (e.stalkMap q).hom (W'.presheaf.germ (φ ⁻¹ᵁ U) (e.base q) hφ (φ.app U x)) =
        Y.presheaf.germ ((e ≫ φ) ⁻¹ᵁ U) q hφ ((e ≫ φ).app U x) := by
    intro φ hφ x
    exact congrArg (fun F => F.hom (φ.app U x)) (Scheme.Hom.germ_stalkMap e (φ ⁻¹ᵁ U) q hφ)
  rw [map_sub, key φ₂ hχ, key φ₁ hψ] at h
  exact h

private theorem isClosed_image_of_isIso {Y W' : Scheme.{u}} (e : Y ⟶ W') [IsIso e] (q : Y)
    (hq : IsClosed ({q} : Set Y)) : IsClosed ({e.base q} : Set W') := by
  have := e.isClosedEmbedding.isClosedMap _ hq
  rwa [Set.image_singleton] at this

private theorem comap_radical_congr {X Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : A.radical = B.radical) (g : X ⟶ Y) : (A.comap g).radical = (B.comap g).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support,
    ← Scheme.IdealSheafData.vanishingIdeal_support (I := B.comap g),
    Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
    ← Scheme.IdealSheafData.support_radical A, h, Scheme.IdealSheafData.support_radical]

/-- A Taylor pair precomposed with an isomorphism is a Taylor pair. -/
private theorem isTaylorPair_of_isIso {W W' Y B : Scheme.{u}} {f : W ⟶ B} {DW : W.IdealSheafData}
    {f' : W' ⟶ B} {DW' : W'.IdealSheafData} {𝔞 : MarkedIdeal W} {ψ χ : W' ⟶ W}
    {D D' : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h h' : Γ(W, ⊤)}
    (hT : IsTaylorPair f DW f' DW' 𝔞 ψ χ D h D' h') (e : Y ⟶ W') [IsIso e] :
    IsTaylorPair f DW (e ≫ f') (DW.comap (e ≫ ψ)).radical 𝔞 (e ≫ ψ) (e ≫ χ) D h D' h' := by
  haveI := hT.etale_left
  haveI := hT.etale_right
  refine ⟨inferInstance, inferInstance, by rw [Category.assoc, hT.comp_left],
    by rw [Category.assoc, hT.comp_right], rfl, ?_, hT.isLogDerivation, hT.isLogDerivation',
    hT.mem_logDerivativeIdeal, hT.mem_logDerivativeIdeal', ?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact comap_radical_congr (hT.radical_comap_right.trans hT.radical_comap_left.symm) e
  · intro q hq hsupp
    obtain ⟨hpt, hcong⟩ := hT.taylor (e.base q) (isClosed_image_of_isIso e q hq) hsupp
    exact ⟨hpt, taylor_transport e ψ χ (fun U N g => ∑ k ∈ Finset.range N,
      Ring.inverse (k.factorial : Γ(W, U)) * (D.d (X := op U))^[k] g *
        W.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op h ^ k) q
      (fun U hψ hχ g N => hcong U hψ hχ g N)⟩
  · intro q hq hsupp
    obtain ⟨hpt, hcong⟩ := hT.taylor_symm (e.base q) (isClosed_image_of_isIso e q hq) hsupp
    exact ⟨hpt, taylor_transport e χ ψ (fun U N g => ∑ k ∈ Finset.range N,
      Ring.inverse (k.factorial : Γ(W, U)) * (D'.d (X := op U))^[k] g *
        W.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op h' ^ k) q
      (fun U hψ hχ g N => hcong U hψ hχ g N)⟩

private theorem claimA {Z W' W : Scheme.{u}} (ι : Z ⟶ W') (σ : W' ⟶ W) (U : W.Opens)
    (V' : W'.Opens) (hUV : V' ≤ σ ⁻¹ᵁ U) (hUV'' : ι ⁻¹ᵁ V' ≤ (ι ≫ σ) ⁻¹ᵁ U) (y : Γ(W, U)) :
    ι.app V' (σ.appLE U V' hUV y) = (ι ≫ σ).appLE U (ι ⁻¹ᵁ V') hUV'' y := by
  have h2 := congrArg (fun F => F.hom y)
    (Scheme.Hom.appLE_comp_appLE ι σ U V' (ι ⁻¹ᵁ V') hUV le_rfl)
  rw [Scheme.Hom.app_eq_appLE ι (U := V')]
  exact h2

private theorem claimB {Z W' : Scheme.{u}} (ι : Z ⟶ W') (V' : W'.Opens) (s : Γ(W', ⊤)) :
    ι.app V' (W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s) =
      ι.appLE ⊤ (ι ⁻¹ᵁ V') (ι.preimage_mono le_top) s := by
  rw [Scheme.Hom.app_eq_appLE ι (U := V')]
  exact congrArg (fun F => F.hom s)
    (Scheme.Hom.map_appLE ι (U := V') (U' := ⊤) (V := ι ⁻¹ᵁ V') le_rfl (homOfLE le_top).op)

private theorem act_props {W' W B : Scheme.{u}} {σ : W' ⟶ W} {f : W ⟶ B} (s : Γ(W', ⊤))
    (D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c)
    (D₀ : Der f (⊤ : W.Opens))
    (hD₀ : ∀ (V : W.Opens) (a : Γ(W, V)),
      D₀.d (X := op ((⊤ : W.Opens).ι ⁻¹ᵁ V)) ((⊤ : W.Opens).ι.app V a) =
        (⊤ : W.Opens).ι.app V (D.d (X := op V) a))
    (δ : Der (σ ≫ f) (σ ⁻¹ᵁ ⊤))
    (hV : ∀ V : W'.Opens, V ≤ σ ⁻¹ᵁ ⊤)
    (P1 : ∀ V' : (σ ⁻¹ᵁ ⊤).toScheme.Opens, V' ≤ (σ ⁻¹ᵁ ⊤).ι ⁻¹ᵁ ⊤)
    (P2 : ∀ (U : W.Opens) (V' : (σ ⁻¹ᵁ ⊤).toScheme.Opens), V' ≤ ((σ ⁻¹ᵁ ⊤).ι ≫ σ) ⁻¹ᵁ U →
      V' ≤ ((σ ⁻¹ᵁ ⊤).ι ≫ σ) ⁻¹ᵁ ((⊤ : W.Opens).ι ''ᵁ (⊤ : W.Opens).ι ⁻¹ᵁ U))
    (hδ : ∀ (V' : (σ ⁻¹ᵁ ⊤).toScheme.Opens),
      δ.d (X := op V') ((σ ⁻¹ᵁ ⊤).ι.appLE ⊤ V' (P1 V') s) = 0 ∧
      ∀ (U : W.Opens) (hU : U ≤ ⊤) (hUV : V' ≤ ((σ ⁻¹ᵁ ⊤).ι ≫ σ) ⁻¹ᵁ U) (g : Γ(W, U)),
        δ.d (X := op V') (((σ ⁻¹ᵁ ⊤).ι ≫ σ).appLE U V' hUV g) =
          (σ ⁻¹ᵁ ⊤).ι.appLE ⊤ V' (P1 V') s *
            ((σ ⁻¹ᵁ ⊤).ι ≫ σ).appLE ((⊤ : W.Opens).ι ''ᵁ (⊤ : W.Opens).ι ⁻¹ᵁ U) V'
              (P2 U V' hUV)
              (((⊤ : W.Opens).ι.appIso ((⊤ : W.Opens).ι ⁻¹ᵁ U)).inv
                (D₀.d (X := op ((⊤ : W.Opens).ι ⁻¹ᵁ U)) ((⊤ : W.Opens).ι.app U g))))
    (V' : W'.Opens) :
    act δ V' (hV V') (W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s) = 0 ∧
    ∀ (U : W.Opens) (hUV : V' ≤ σ ⁻¹ᵁ U) (g : Γ(W, U)),
      act δ V' (hV V') (σ.appLE U V' hUV g) =
        W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s *
          σ.appLE U V' hUV (D.d (X := op U) g) := by
  refine ⟨?_, ?_⟩
  · apply app_injective (σ ⁻¹ᵁ ⊤) V' (hV V')
    rw [app_act, claimB]
    exact ((hδ _).1).trans (map_zero _).symm
  · intro U hUV g
    have hUV'' : (σ ⁻¹ᵁ ⊤).ι ⁻¹ᵁ V' ≤ ((σ ⁻¹ᵁ ⊤).ι ≫ σ) ⁻¹ᵁ U := fun x hx => hUV hx
    have hact : act D₀ U le_top g = D.d (X := op U) g := by
      apply app_injective (⊤ : W.Opens) U le_top
      rw [app_act]
      exact hD₀ U g
    apply app_injective (σ ⁻¹ᵁ ⊤) V' (hV V')
    rw [app_act, map_mul, claimB, claimA _ σ U V' hUV hUV'' (D.d g), ← hact,
      claimA _ σ U V' hUV hUV'' g]
    refine ((hδ _).2 U le_top hUV'' g).trans ?_
    congr 1
    exact (congrArg (fun F => F.hom (((⊤ : W.Opens).ι.appIso ((⊤ : W.Opens).ι ⁻¹ᵁ U)).inv
      (D₀.d (X := op ((⊤ : W.Opens).ι ⁻¹ᵁ U)) ((⊤ : W.Opens).ι.app U g))))
      (Scheme.Hom.map_appLE ((σ ⁻¹ᵁ ⊤).ι ≫ σ) hUV''
        (homOfLE (le_image_preimage (le_top : U ≤ (⊤ : W.Opens)))).op)).symm

/-- A derivation over the open `W₀`, where `W₀` is everything, is a global derivation, acting as
`act`. -/
private theorem exists_global_of_der {W B : Scheme.{u}} (g : W ⟶ B) (W₀ : W.Opens)
    (hW₀ : ∀ V : W.Opens, V ≤ W₀) (δ : Der g W₀) :
    ∃ D₁ : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation g.c,
      ∀ (V : W.Opens) (x : Γ(W, V)), D₁.d (X := op V) x = act δ V (hW₀ V) x := by
  refine ⟨{ d := fun {Y} => AddMonoidHom.mk' (fun x : Γ(W, Y.unop) => act δ Y.unop (hW₀ _) x)
              (act_add δ (hW₀ _))
            d_mul := fun {Y} a b => by
              change act δ Y.unop (hW₀ _) (a * b) = a * act δ Y.unop (hW₀ _) b +
                b * act δ Y.unop (hW₀ _) a
              exact act_mul δ (hW₀ Y.unop) a b
            d_map := fun {Y Y'} h x => by
              change act δ Y'.unop (hW₀ _) (W.presheaf.map h x) =
                W.presheaf.map h (act δ Y.unop (hW₀ _) x)
              exact act_res δ (hW₀ _) (leOfHom h.unop) x
            d_app := fun {Y} a => ?_ }, fun V x => rfl⟩
  have h := CbDerivExtAux.act_kills_base δ Y.unop a (g ⁻¹ᵁ Y.unop) (hW₀ _) le_rfl
  rw [← Scheme.Hom.app_eq_appLE] at h
  exact h

/-- A global section that is locally divisible by a global section `s`, which is a
non-zero-divisor over every affine open, is globally divisible by `s`. -/
private theorem exists_div_of_local {X : Scheme.{u}} (s : Γ(X, ⊤))
    (hs : ∀ V : X.affineOpens, rs (le_top : (V : X.Opens) ≤ ⊤) s ∈
      nonZeroDivisors Γ(X, V))
    (a : Γ(X, ⊤))
    (ha : ∀ V : X.affineOpens, ∃ y : Γ(X, V),
      rs (le_top : (V : X.Opens) ≤ ⊤) s * y = rs (le_top : (V : X.Opens) ≤ ⊤) a) :
    ∃ h₁ : Γ(X, ⊤), s * h₁ = a := by
  have hs' : ∀ (O : X.Opens) (t : Γ(X, O)), rs (le_top : O ≤ ⊤) s * t = 0 → t = 0 := by
    intro O t ht
    refine TopCat.Presheaf.section_ext X.sheaf O t 0 (fun x hx => ?_)
    obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := O) hx
    have hVO' : V ≤ O := hVO
    have h1 : rs (le_top : V ≤ ⊤) s * rs hVO' t = 0 := by
      have := congrArg (rs hVO') ht
      rw [map_zero, map_mul, rs_comp] at this
      exact this
    have h2 : rs hVO' t = 0 := by
      have := (mem_nonZeroDivisors_iff.1 (hs ⟨V, hV⟩)).1 (rs hVO' t)
      exact this h1
    have h3 : X.presheaf.germ V x hxV (rs hVO' t) = X.presheaf.germ O x hx t :=
      TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hVO') x hxV t
    change X.presheaf.germ O x hx t = X.presheaf.germ O x hx 0
    rw [← h3, h2, map_zero, map_zero]
  choose y hy using ha
  have hcov : (⊤ : X.Opens) ≤ iSup (fun V : X.affineOpens => V.1) := by
    intro x _
    obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := x) (U := ⊤) trivial
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf (fun V : X.affineOpens => V.1) y := by
    intro V V'
    have hO : ∀ (W : X.affineOpens) (h : V.1 ⊓ V'.1 ≤ W.1),
        rs (le_top : V.1 ⊓ V'.1 ≤ ⊤) s * rs h (y W) = rs (le_top : V.1 ⊓ V'.1 ≤ ⊤) a := by
      intro W h
      have := congrArg (rs h) (hy W)
      rw [map_mul, rs_comp, rs_comp] at this
      exact this
    have := hs' (V.1 ⊓ V'.1) (rs inf_le_left (y V) - rs inf_le_right (y V'))
      (by rw [mul_sub, hO V inf_le_left, hO V' inf_le_right, sub_self])
    exact sub_eq_zero.1 this
  obtain ⟨h₁, hh₁, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf
    (fun V : X.affineOpens => V.1) ⊤ (fun V => homOfLE le_top) hcov y hcompat
  let h₁' : Γ(X, ⊤) := h₁
  have hh₁' : ∀ V : X.affineOpens, rs (le_top : V.1 ≤ ⊤) h₁' = y V := hh₁
  refine ⟨h₁', ?_⟩
  have hfin : ∀ V : X.affineOpens,
      rs (le_top : V.1 ≤ ⊤) (s * h₁') = rs (le_top : V.1 ≤ ⊤) a := by
    intro V
    rw [map_mul, hh₁']
    exact hy V
  exact TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun V : X.affineOpens => V.1) ⊤
    (fun V => homOfLE le_top) hcov (s * h₁') a hfin

private theorem logDerivativeIdeal_mono_aux' {W B : Scheme.{u}} (f : W ⟶ B) (DW : W.IdealSheafData)
    (a : ℕ) {I I' : W.IdealSheafData} (h : I ≤ I') :
    logDerivativeIdeal f DW a I ≤ logDerivativeIdeal f DW a I' := by
  unfold logDerivativeIdeal
  refine sInf_le_sInf fun J hJ W₀ l hl hδ V g hg => hJ W₀ l hl hδ V g ?_
  exact (Scheme.IdealSheafData.le_def.1 (Scheme.IdealSheafData.comap_mono W₀.ι h) V) hg

private theorem exists_h₁ {k : Type u} [Field k] [CharZero k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) {𝔞 : MarkedIdeal W} (ha : 1 ≤ 𝔞.m)
    (hI : IsAdmissibleFor K d 𝔞.I 𝔞.m) {h : Γ(W, ⊤)}
    (hh : ∀ V : W.affineOpens, W.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op h ∈
      (logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I).ideal V) :
    ∃ h₁ : Γ(W', ⊤), s * h₁ = σ.appTop h := by
  have hJ1 : logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I ≤ weightedSectionIdeal K d 1 := by
    calc logDerivativeIdeal f DW (𝔞.m - 1) 𝔞.I
        ≤ logDerivativeIdeal f DW (𝔞.m - 1) (weightedSectionIdeal K d 𝔞.m) :=
          logDerivativeIdeal_mono_aux' f DW _ hI
      _ ≤ weightedSectionIdeal K d ((𝔞.m : ℤ) - ((𝔞.m - 1 : ℕ) : ℤ)) :=
          hK.logDerivativeIdeal_weightedSectionIdeal_le hW (𝔞.m - 1) 𝔞.m
      _ = weightedSectionIdeal K d 1 := by
          congr 1; push_cast [Nat.cast_sub ha]; ring
  have hhJ : ∀ V : W.affineOpens, W.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op h ∈
      (weightedSectionIdeal K d 1).ideal V := fun V =>
    Scheme.IdealSheafData.le_def.1 hJ1 V (hh V)
  have hle : (weightedSectionIdeal K d 1).comap σ ≤
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ 1}) :=
    hσ.comap_le_ofIdealTop_span_pow (a := 1) (le_refl _)
  refine exists_div_of_local s (fun V => GluingLiftAux.exceptional_nzd hσ V) (σ.appTop h)
    (fun V => ?_)
  have hmem := Scheme.IdealSheafData.le_def.1 hle V (GluingLiftAux.mem_pullback_ideal σ hhJ V)
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton] at hmem
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨c, ?_⟩
  rw [← hc, map_pow, pow_one, mul_comm]

private theorem exists_D₁ {k : Type u} [Field k] [CharZero k]
    {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (hW : IsLogSmoothOver sB DB f DW)
    {K : W.IdealSheafData} {d : ℕ}
    (hK : IsToroidalCentre sB DB f DW K d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s)
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c}
    (hD : IsLogDerivation DW D) :
    ∃ D₁ : (PresheafOfModulesOfCommRing.unit W'.presheaf).Derivation (σ ≫ f).c,
    (∀ V' : W'.Opens,
      D₁.d (X := op V') (W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s) = 0 ∧
      ∀ (U : W.Opens) (hUV : V' ≤ σ ⁻¹ᵁ U) (g : Γ(W, U)),
        D₁.d (X := op V') (σ.appLE U V' hUV g) =
          W'.presheaf.map (homOfLE (le_top : V' ≤ ⊤)).op s *
            σ.appLE U V' hUV (D.d (X := op U) g)) := by
  obtain ⟨D₀, hD₀, -⟩ := Etale.existsUnique_derivation_extension (⊤ : W.Opens).ι f D
  have hlog₀ : IsLogDerivation (DW.comap (⊤ : W.Opens).ι) D₀ :=
    Etale.derivation_d_mem_ideal_comap _ f D DW hD D₀ hD₀
  obtain ⟨-, δ, hδlog, hδ⟩ :=
    IsCobordantBlowup.exists_isLogDerivation_transform hW hK hσ ⊤ D₀ hlog₀
  have hV : ∀ V : W'.Opens, V ≤ σ ⁻¹ᵁ ⊤ := fun V x _ => trivial
  obtain ⟨D₁, hD₁⟩ := exists_global_of_der (σ ≫ f) (σ ⁻¹ᵁ ⊤) hV δ
  refine ⟨D₁, fun V' => ?_⟩
  simp only [hD₁]
  exact act_props s D D₀ hD₀ δ hV (fun V' x _ => trivial)
    (fun U V' hUV => hUV.trans (((σ ⁻¹ᵁ ⊤).ι ≫ σ).preimage_mono
      (le_image_preimage (le_top : U ≤ (⊤ : W.Opens))))) hδ V'

/-- The tower `(W̄_k, ψ_k, χ_k)` over a cobordant sequence, as a predicate on
`(W̄_n, ψ_n, χ_n)`. -/
private abbrev Tower {k : Type u} [Field k] {B W W' : Scheme.{u}} (sB : B ⟶ Spec (.of k))
    {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} (ψ χ : W' ⟶ W) {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B}
    {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} (S : CobordantSequence sB DB f DW n X fX DX act s)
    (Y : Scheme.{u}) (ψn χn : Y ⟶ X) : Prop :=
  CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦ (Y : Scheme.{u}) → (Y ⟶ X) → (Y ⟶ X) → Prop)
      (fun _ Y₀ ψ₀ χ₀ ↦ ∃ e : Y₀ ≅ W', e.hom ≫ ψ = ψ₀ ∧ e.hom ≫ χ = χ₀)
      (fun {_ X₀ fX₀ _ _ _} _ K₀ d₀ _ _ _ {_} σ s₁ _ _ _ _ _ _ ih Y₁ ψ₁ χ₁ ↦
        ∃ (Y₀ : Scheme.{u}) (ψ₀ χ₀ : Y₀ ⟶ X₀) (σ' : Y₁ ⟶ Y₀) (s' : Γ(Y₁, ⊤))
          (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ' ≫ ψ₀ ≫ fX₀ ≫ sB))),
          ih Y₀ ψ₀ χ₀ ∧ IsCobordantBlowup (ψ₀ ≫ fX₀ ≫ sB) (K₀.comap ψ₀) d₀ σ' s' ∧
            ψ₁ ≫ σ = σ' ≫ ψ₀ ∧ ψ₁.appTop s₁ = s' ∧ χ₁ ≫ σ = σ' ≫ χ₀ ∧ χ₁.appTop s₁ = s')
      S Y ψn χn

private theorem main {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B} {DW' : W'.IdealSheafData}
    {𝔞 : MarkedIdeal W} {ψ χ : W' ⟶ W}
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h : Γ(W, ⊤)}
    {D' : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h' : Γ(W, ⊤)}
    (hB : IsSNCBase sB DB) (ha : 1 ≤ 𝔞.m)
    (hT : IsTaylorPair f DW f' DW' 𝔞 ψ χ D h D' h')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐn : X.IdealSheafData} (hS : S.IsAdmissible 𝔞.I 𝔞.m ℐn) :
    ∀ (Y : Scheme.{u}) (ψn χn : Y ⟶ X), Tower sB ψ χ S Y ψn χn →
      ∃ (fY : Y ⟶ B) (DY : Y.IdealSheafData)
        (Dn : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation fX.c) (hn : Γ(X, ⊤))
        (Dn' : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation fX.c) (hn' : Γ(X, ⊤)),
        IsTaylorPair fX DX fY DY ⟨ℐn, 𝔞.m⟩ ψn χn Dn hn Dn' hn' := by
  induction hS with
  | nil hW =>
    intro Y ψn χn htow
    obtain ⟨e, he1, he2⟩ := htow
    subst he1 he2
    exact ⟨_, _, D, h, D', h', isTaylorPair_of_isIso hT e.hom⟩
  | @snoc n₀ X₀ fX₀ DX₀ act₀ s₀ S₀ K₀ d₀ hK₀ cK cW X₁ σ s₁ act₁ isCB sc ss hX' hact' ℐ₀ hS₀
      hadm ih =>
    intro Y₁ ψ₁ χ₁ htow
    obtain ⟨Y₀, ψ₀, χ₀, σ', s', inst, htow₀, hσb, h1, h2, h3, h4⟩ := htow
    obtain ⟨fY, DY, Dn, hn, Dn', hn', hTT⟩ := ih Y₀ ψ₀ χ₀ htow₀
    obtain ⟨instσ, -, hσ⟩ := isCB
    have hW₀ := seq_isLogSmooth S₀
    have ha' : 1 ≤ (⟨ℐ₀, 𝔞.m⟩ : MarkedIdeal X₀).m := ha
    obtain ⟨h₁, hh₁⟩ := exists_h₁ hW₀ hK₀ hσ ha' hadm hTT.mem_logDerivativeIdeal
    obtain ⟨h₁', hh₁'⟩ := exists_h₁ hW₀ hK₀ hσ ha' hadm hTT.mem_logDerivativeIdeal'
    obtain ⟨D₁, hD₁⟩ := exists_D₁ hW₀ hK₀ hσ hTT.isLogDerivation
    obtain ⟨D₁', hD₁'⟩ := exists_D₁ hW₀ hK₀ hσ hTT.isLogDerivation'
    exact ⟨σ' ≫ fY, (DY.comap σ' ⊓ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s'})).radical,
      D₁, h₁, D₁', h₁', IsTaylorPair.lift_isCobordantBlowup hB hW₀ ha' hTT hK₀ hadm hσ hσb h1 h2
        h3 h4 hD₁ hD₁' hh₁ hh₁'⟩

end SeqSectionsAux

/-- **The centres of an admissible sequence pull back equally along a lifted Taylor pair.** Let
`(ψ, χ, ∂, h, ∂⁻, h⁻)` be a Taylor pair for `𝔞 = (ℐ, a)`, `a ≥ 1`, and `S` a cobordant sequence
`W_n → ⋯ → W_0 = W` that is `a`-admissible for `ℐ` with running ideal `ℐ_n`. Let
`ψ_n, χ_n : W̄_n ⟶ W_n` be obtained from `ψ, χ` by lifting along the blow-ups of `S`: `W̄_{k+1}`
is the cobordant blow-up of `W̄_k` along `ψ_k^* K_k`, and `ψ_{k+1}, χ_{k+1}` lie over `ψ_k, χ_k`
and pull the exceptional coordinate back to that of `W̄_{k+1}`. Then for every centre `K^{1/d}` on
`W_n` that is `a`-admissible for `ℐ_n`, `ψ_n^* J_e(K, d) = χ_n^* J_e(K, d)` for all `e ∈ ℤ`. -/
@[mmp "lem_tzn1_mk_gluing_sequence_sections"]
public theorem IsTaylorPair.comap_weightedSectionIdeal_eq_of_isAdmissible {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {f' : W' ⟶ B} {DW' : W'.IdealSheafData}
    {𝔞 : MarkedIdeal W} {ψ χ : W' ⟶ W}
    {D : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h : Γ(W, ⊤)}
    {D' : (PresheafOfModulesOfCommRing.unit W.presheaf).Derivation f.c} {h' : Γ(W, ⊤)}
    (hB : IsSNCBase sB DB) (ha : 1 ≤ 𝔞.m)
    (hT : IsTaylorPair f DW f' DW' 𝔞 ψ χ D h D' h')
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {ℐn : X.IdealSheafData} (hS : S.IsAdmissible 𝔞.I 𝔞.m ℐn)
    {K : X.IdealSheafData} {d : ℕ} (hK : IsToroidalCentre sB DB fX DX K d)
    (hadm : IsAdmissibleFor K d ℐn 𝔞.m)
    {Y : Scheme.{u}} (ψn χn : Y ⟶ X)
    (htower : CobordantSequence.rec
      (motive := fun _ X _ _ _ _ _ ↦ (Y : Scheme.{u}) → (Y ⟶ X) → (Y ⟶ X) → Prop)
      (fun _ Y₀ ψ₀ χ₀ ↦ ∃ e : Y₀ ≅ W', e.hom ≫ ψ = ψ₀ ∧ e.hom ≫ χ = χ₀)
      (fun {_ X₀ fX₀ _ _ _} _ K₀ d₀ _ _ _ {_} σ s₁ _ _ _ _ _ _ ih Y₁ ψ₁ χ₁ ↦
        ∃ (Y₀ : Scheme.{u}) (ψ₀ χ₀ : Y₀ ⟶ X₀) (σ' : Y₁ ⟶ Y₀) (s' : Γ(Y₁, ⊤))
          (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
            (Over.mk (σ' ≫ ψ₀ ≫ fX₀ ≫ sB))),
          ih Y₀ ψ₀ χ₀ ∧ IsCobordantBlowup (ψ₀ ≫ fX₀ ≫ sB) (K₀.comap ψ₀) d₀ σ' s' ∧
            ψ₁ ≫ σ = σ' ≫ ψ₀ ∧ ψ₁.appTop s₁ = s' ∧ χ₁ ≫ σ = σ' ≫ χ₀ ∧ χ₁.appTop s₁ = s')
      S Y ψn χn)
    (e : ℤ) :
    (weightedSectionIdeal K d e).comap ψn = (weightedSectionIdeal K d e).comap χn := by
  obtain ⟨fY, DY, Dn, hn, Dn', hn', hTT⟩ :=
    SeqSectionsAux.main hB ha hT hS Y ψn χn htower
  exact IsTaylorPair.comap_weightedSectionIdeal_eq hB (SeqSectionsAux.seq_isLogSmooth S)
    (𝔞 := ⟨ℐn, 𝔞.m⟩) ha hTT hK hadm e

end MMP

end
