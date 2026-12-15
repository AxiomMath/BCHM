module
public import MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange
import all MMP.AlgebraicGeometry.Toroidal.LogDerivation.EtaleBaseChange

/-!
# Derivations in a toroidal chart descend

Let `(V, u, Q, θ, m, φ, ψ)` be a toroidal chart (`ToroidalChartOverBase`) of `(W, D_W, f)` over a
base `(B, D_B)` over a field `k`, with étale `φ : U ⟶ W`. Let `U₁ ⊆ U` be open and `δ` a derivation
of `𝒪_{U₁}` which kills `(f ∘ φ)⁻¹ 𝒪_B` and maps the ideal `ℐ_{D_W} 𝒪_{U₁}` of `φ⁻¹(D_W) ∩ U₁`
into itself. Then every point `x ∈ U₁` has an open neighbourhood `U₂ ⊆ U₁` on which `δ` is an
`𝒪`-linear combination `∑ a_i ext(δ_i)` of the extensions along `φ`
(`Etale.existsUnique_derivation_extension`) of finitely many logarithmic derivations `δ_i` of an
open `W₀ ⊆ W` relative to `B` (`IsLogDerivation`).

The key point is that over affine opens `Spec A' ⊆ φ⁻¹(Spec A)` with `Spec A` inside the image
`φ(U)`, the logarithmic derivations of `A'` are the base change of those of `A` along the étale
map `A → A'`, since `A` is noetherian with finitely generated Kähler differentials (the toroidal
chart covers `Spec A`).

## Main results

* `ToroidalChartOverBase.exists_eq_sum_mul_pullback_logDerivation`: near every point of `U₁`, a
  logarithmic derivation of `𝒪_{U₁}` relative to `B` is a combination of extensions of
  logarithmic derivations of an open of `W`.

## Implementation notes

* Derivations of `𝒪_{U₁}` killing `(f ∘ φ)⁻¹ 𝒪_B` are
  `(PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation (U₁.ι ≫ c.φ ≫ f).c`, as in
  `Etale.existsUnique_derivation_extension`. The ideal `ℐ_{D_W} 𝒪_{U₁}` is the scheme-theoretic
  preimage `(D_W.comap φ).comap U₁.ι`.
* A logarithmic derivation of an open `W₀ ⊆ W` is a derivation `δ_i` relative to `W₀.ι ≫ f` with
  `IsLogDerivation (D_W.comap W₀.ι) δ_i`; its values on opens of `W₀` are identified with sections
  of `𝒪_W` by `Scheme.Hom.appIso`.
* The derivation `∑ a_i ext(δ_i)` of `𝒪_{U₂}` is not formed. Its value on the pullback
  `s ∘ φ` of a local section `s` of `𝒪_W` over an open of `W₀` is `∑ a_i (δ_i s ∘ φ)`, and a
  derivation of `𝒪_{U₂}` relative to `B` is determined by these values because `U₂ ⟶ W₀` is
  étale. So the identity `δ|_{U₂} = ∑ a_i ext(δ_i)|_{U₂}` is stated as
  `δ(s ∘ φ) = ∑ a_i (δ_i s ∘ φ)` on `U₂ ∩ φ⁻¹(dom s)`, for every such `s`.
* No hypothesis on the characteristic of `k` and no log smoothness of `(W, D_W, f)` is needed:
  the chart alone gives the finiteness of `A` and of its Kähler differentials on affine opens
  inside `φ(U)`, and the boundary condition is transported along the étale map. Abramovich,
  Temkin and Włodarczyk work over `k = ℂ`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

namespace ChartDescentAux

section Glue

open MMP.Etale

/-- A family of additive maps `Γ(W, W₀.ι ''ᵁ V) → Γ(X, N)`, indexed by opens `V ⊆ W₀` and
`N ⊆ O ∩ g⁻¹(W₀.ι ''ᵁ V)`, which are derivations along `g`, compatible with restriction. -/
private structure IsLocalDer {X W : Scheme.{u}} (g : X ⟶ W) (W₀ : W.Opens) (O : X.Opens)
    (E : ∀ (V : W₀.toScheme.Opens) (N : X.Opens), N ≤ O → N ≤ g ⁻¹ᵁ (W₀.ι ''ᵁ V) →
      Γ(W, W₀.ι ''ᵁ V) → Γ(X, N)) : Prop where
  map_add : ∀ V N h₁ h₂ s t, E V N h₁ h₂ (s + t) = E V N h₁ h₂ s + E V N h₁ h₂ t
  leibniz : ∀ V N h₁ h₂ s t, E V N h₁ h₂ (s * t) =
    g.appLE _ N h₂ s * E V N h₁ h₂ t + g.appLE _ N h₂ t * E V N h₁ h₂ s
  res_N : ∀ V (N N' : X.Opens) (h : N' ≤ N) h₁ h₂ s,
    E V N' (h.trans h₁) (h.trans h₂) s = X.presheaf.map (homOfLE h).op (E V N h₁ h₂ s)
  res_V : ∀ (V₂ V₁ : W₀.toScheme.Opens) (h : V₂ ≤ V₁) N h₁ h₂ s,
    E V₂ N h₁ h₂ (W.presheaf.map (homOfLE (show W₀.ι ''ᵁ V₂ ≤ W₀.ι ''ᵁ V₁ from
      fun x hx => Set.image_mono h hx)).op s) =
      E V₁ N h₁ (h₂.trans (g.preimage_mono (show W₀.ι ''ᵁ V₂ ≤ W₀.ι ''ᵁ V₁ from
      fun x hx => Set.image_mono h hx))) s

private theorem glue_eq {X W : Scheme.{u}} (g : X ⟶ W) (W₀ : W.Opens) (hW₀ : IsAffineOpen W₀)
    (O : X.Opens) (hO : O ≤ g ⁻¹ᵁ (W₀.ι ''ᵁ ⊤))
    (E₁ E₂ : ∀ (V : W₀.toScheme.Opens) (N : X.Opens), N ≤ O → N ≤ g ⁻¹ᵁ (W₀.ι ''ᵁ V) →
      Γ(W, W₀.ι ''ᵁ V) → Γ(X, N))
    (H₁ : IsLocalDer g W₀ O E₁) (H₂ : IsLocalDer g W₀ O E₂)
    (base : ∀ s, E₁ ⊤ O le_rfl hO s = E₂ ⊤ O le_rfl hO s) :
    ∀ V N h₁ h₂ s, E₁ V N h₁ h₂ s = E₂ V N h₁ h₂ s := by
  intro V N hNO hNg s
  haveI : IsAffine W₀.toScheme := hW₀
  apply ext_of_local
  intro y hy
  obtain ⟨y₀, hy₀V, hy₀⟩ : g y ∈ W₀.ι ''ᵁ V := hNg hy
  obtain ⟨V₂, hV₂, hy₂, hV₂V⟩ := exists_affine_nhd W₀.toScheme hy₀V
  have hgy2 : g y ∈ W₀.ι ''ᵁ V₂ := ⟨y₀, hy₂, hy₀⟩
  obtain ⟨N₂, hN₂, hyN₂, hN₂le⟩ := exists_affine_nhd X (O := N ⊓ g ⁻¹ᵁ (W₀.ι ''ᵁ V₂))
    (x := y) ⟨hy, hgy2⟩
  have hN₂N : N₂ ≤ N := hN₂le.trans inf_le_left
  have hN₂g : N₂ ≤ g ⁻¹ᵁ (W₀.ι ''ᵁ V₂) := hN₂le.trans inf_le_right
  have hle2 : W₀.ι ''ᵁ V₂ ≤ W₀.ι ''ᵁ V := fun x hx => Set.image_mono hV₂V hx
  have hle1 : W₀.ι ''ᵁ V₂ ≤ W₀.ι ''ᵁ (⊤ : W₀.toScheme.Opens) :=
    fun x hx => Set.image_mono (le_top : V₂ ≤ ⊤) hx
  have hT : IsAffineOpen (W₀.ι ''ᵁ (⊤ : W₀.toScheme.Opens)) :=
    (isAffineOpen_top W₀.toScheme).image_of_isOpenImmersion W₀.ι
  have hV₂' : IsAffineOpen (W₀.ι ''ᵁ V₂) := hV₂.image_of_isOpenImmersion W₀.ι
  have key : ∀ t : Γ(W, W₀.ι ''ᵁ V₂),
      E₁ V₂ N₂ (hN₂N.trans hNO) hN₂g t = E₂ V₂ N₂ (hN₂N.trans hNO) hN₂g t := by
    have := eq_of_etale (resMap hle1) (g.appLE _ N₂ hN₂g).hom (etale_resMap hT hV₂' hle1)
      (AddMonoidHom.mk' (E₁ V₂ N₂ (hN₂N.trans hNO) hN₂g) (H₁.map_add _ _ _ _))
      (AddMonoidHom.mk' (E₂ V₂ N₂ (hN₂N.trans hNO) hN₂g) (H₂.map_add _ _ _ _))
      (fun x y => H₁.leibniz _ _ _ _ x y) (fun x y => H₂.leibniz _ _ _ _ x y) (fun a => by
        show E₁ V₂ N₂ _ _ (resMap hle1 a) = E₂ V₂ N₂ _ _ (resMap hle1 a)
        have e1 := H₁.res_V V₂ ⊤ le_top N₂ (hN₂N.trans hNO) hN₂g a
        have e2 := H₂.res_V V₂ ⊤ le_top N₂ (hN₂N.trans hNO) hN₂g a
        refine e1.trans (Eq.trans ?_ e2.symm)
        have r1 := H₁.res_N ⊤ O N₂ (hN₂N.trans hNO) le_rfl hO a
        have r2 := H₂.res_N ⊤ O N₂ (hN₂N.trans hNO) le_rfl hO a
        exact r1.trans ((congrArg _ (base a)).trans r2.symm))
    intro t
    exact DFunLike.congr_fun this t
  refine ⟨N₂, hN₂N, hyN₂, ?_⟩
  have r1 := H₁.res_N V N N₂ hN₂N hNO hNg s
  have r2 := H₂.res_N V N N₂ hN₂N hNO hNg s
  have v1 := H₁.res_V V₂ V hV₂V N₂ (hN₂N.trans hNO) hN₂g s
  have v2 := H₂.res_V V₂ V hV₂V N₂ (hN₂N.trans hNO) hN₂g s
  show X.presheaf.map (homOfLE hN₂N).op (E₁ V N hNO hNg s) =
    X.presheaf.map (homOfLE hN₂N).op (E₂ V N hNO hNg s)
  rw [← r1, ← r2, ← v1, ← v2]
  exact key _

end Glue

section Alg

open KaehlerDifferential LogDerEtaleAux

private theorem derivation_sum_apply {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M] {ι : Type*}
    (s : Finset ι) (f : ι → Derivation R A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp [Derivation.coeFn_coe]

private theorem ring_decomp {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S'] [Algebra.Etale S S']
    [Module.FinitePresentation S Ω[S⁄R]] (J : Ideal S) (hJ : J.FG) (D : Derivation ℤ S' S')
    (hD1 : ∀ r : R, D (algebraMap R S' r) = 0)
    (hD2 : ∀ x ∈ J.map (algebraMap S S'), D x ∈ J.map (algebraMap S S')) :
    ∃ (n : ℕ) (a : Fin n → S') (d : Fin n → Derivation ℤ S S),
      (∀ i r, d i (algebraMap R S r) = 0) ∧ (∀ i, ∀ x ∈ J, d i x ∈ J) ∧
      ∀ s : S, D (algebraMap S S' s) = ∑ i, a i * algebraMap S S' (d i s) := by
  classical
  obtain ⟨e, he⟩ := exists_logEquiv R S S' J hJ
  have hmem : D ∈ (logSub R S' (J.map (algebraMap S S'))).map (toInt R S') :=
    (mem_map_toInt_iff R S' _ D).2 ⟨hD1, hD2⟩
  obtain ⟨d₀, hd₀, hD⟩ := hmem
  obtain ⟨t, ht⟩ := e.surjective ⟨d₀, hd₀⟩
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
  refine ⟨s.card, fun i => (s.equivFin.symm i).1.1,
    fun i => ((s.equivFin.symm i).1.2 : Derivation R S S).restrictScalars ℤ, ?_, ?_, ?_⟩
  · intro i r
    exact ((s.equivFin.symm i).1.2 : Derivation R S S).map_algebraMap r
  · intro i x hx
    exact (s.equivFin.symm i).1.2.2 x hx
  · intro σ
    have h1 : D (algebraMap S S' σ) = d₀ (algebraMap S S' σ) := by
      rw [← hD]; rfl
    have h2 : d₀ = ((e t : logSub R S' (J.map (algebraMap S S'))) : Derivation R S' S') := by
      rw [ht]
    have h3 : ∀ p : S' × logSub R S J,
        ((e (p.1 ⊗ₜ[S] p.2) : logSub R S' (J.map (algebraMap S S'))) : Derivation R S' S')
          (algebraMap S S' σ) = p.1 * algebraMap S S' ((p.2 : Derivation R S S) σ) :=
      fun p => by rw [he]; exact derEquiv_tmul R S S' p.1 p.2 σ
    rw [h1, h2, hs, map_sum, Submodule.coe_sum, derivation_sum_apply,
      Finset.sum_congr rfl (fun p _ => h3 p), ← Finset.sum_coe_sort s]
    exact (Equiv.sum_comp s.equivFin.symm
      (fun p => p.1.1 * algebraMap S S' ((p.1.2 : Derivation R S S) σ))).symm

end Alg

section Finiteness

open KaehlerDifferential LogDerEtaleAux

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- The chart `c`, viewed as a chart at another point `w'` of the image of `c.φ`. -/
private def chartAt (c : ToroidalChartOverBase sB DB f DW w) (w' : W)
    (h : w' ∈ Set.range c.φ.base) : ToroidalChartOverBase sB DB f DW w' :=
  have hmem : f.base w' ∈ c.V := by
    obtain ⟨x, rfl⟩ := h
    exact c.range_subset ⟨x, rfl⟩
  { c with
    isBaseChart := { c.isBaseChart with mem := hmem }
    mem_range := h }

/-- The ring of sections over an affine open inside the image of a toroidal chart is noetherian,
and its Kähler differentials over the sections of an affine open of the base are finitely
generated. -/
private theorem finiteness' (c : ToroidalChartOverBase sB DB f DW w) (R : B.affineOpens)
    (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1) (hAc : ∀ w' ∈ A.1, w' ∈ Set.range c.φ.base) :
    letI : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
    IsNoetherianRing Γ(W, A.1) ∧ Module.Finite Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] := by
  letI : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
  have hch : ∀ w : A.1, ∃ (c : ToroidalChartOverBase sB DB f DW w) (u : c.U)
      (C : c.U.Opens), IsAffineOpen C ∧ u ∈ C ∧ C ≤ c.φ ⁻¹ᵁ A.1 ∧ c.φ u = w := by
    intro w
    let c' := chartAt c w (hAc w w.2)
    obtain ⟨u, hu⟩ := c'.mem_range
    have hu' : u ∈ c'.φ ⁻¹ᵁ A.1 := by
      show c'.φ u ∈ A.1
      rw [show c'.φ u = (w : W) from hu]
      exact w.2
    obtain ⟨C, hC, huC, hCsub⟩ := exists_isAffineOpen_mem_and_subset hu'
    exact ⟨c', u, C, hC, huC, hCsub, hu⟩
  choose c u C haff huC hle hu using hch
  let S : A.1 → Set W := fun w => (c w).φ.base '' ((C w : Set (c w).U))
  have hopen : ∀ w, IsOpen (S w) := fun w =>
    isOpenMap_of_etale (c w).φ (c w).etale_φ _ (C w).isOpen
  have hcov : (A.1 : Set W) ⊆ ⋃ w, S w := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, u ⟨x, hx⟩, huC ⟨x, hx⟩, hu ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := IsCompact.elim_finite_subcover A.2.isCompact S hopen hcov
  let C' : t → Type u := fun j => Γ((c j.1).U, C j.1)
  letI : ∀ j : t, Algebra Γ(W, A.1) (C' j) := fun j =>
    ((c j.1).φ.appLE A.1 (C j.1) (hle j.1)).hom.toAlgebra
  letI : ∀ j : t, Algebra Γ(B, R.1) (C' j) := fun j =>
    (algebraMap Γ(W, A.1) (C' j)).comp (algebraMap Γ(B, R.1) Γ(W, A.1)) |>.toAlgebra
  haveI : ∀ j : t, IsScalarTower Γ(B, R.1) Γ(W, A.1) (C' j) := fun j =>
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : ∀ j : t, Algebra.Etale Γ(W, A.1) (C' j) := fun j => by
    have := HasRingHomProperty.appLE @Etale (c j.1).φ (c j.1).etale_φ ⟨A.1, A.2⟩
      ⟨C j.1, haff j.1⟩ (hle j.1)
    exact RingHom.Etale.toAlgebra this
  haveI : ∀ j : t, IsNoetherianRing (C' j) := fun j => by
    haveI := chart_isLocallyNoetherian (c j.1)
    exact IsLocallyNoetherian.component_noetherian ⟨C j.1, haff j.1⟩
  haveI : ∀ j : t, Algebra.FinitePresentation Γ(B, R.1) (C' j) := fun j => by
    have hle' : C j.1 ≤ ((c j.1).φ ≫ f) ⁻¹ᵁ R.1 :=
      (hle j.1).trans (((c j.1).φ).preimage_mono hA)
    haveI := chart_lfp (c j.1)
    have := HasRingHomProperty.appLE @LocallyOfFinitePresentation ((c j.1).φ ≫ f) inferInstance
      ⟨R.1, R.2⟩ ⟨C j.1, haff j.1⟩ hle'
    have e : (((c j.1).φ ≫ f).appLE R.1 (C j.1) hle').hom =
        ((c j.1).φ.appLE A.1 (C j.1) (hle j.1)).hom.comp (f.appLE R.1 A.1 hA).hom := by
      rw [← Scheme.Hom.appLE_comp_appLE (c j.1).φ f R.1 A.1 (C j.1) hA (hle j.1)]
      rfl
    rw [e] at this
    exact this
  refine desc (R₀ := Γ(B, R.1)) (A := Γ(W, A.1)) (ι := t) C' ?_
  intro p
  have hpA : A.2.fromSpec p ∈ A.1 := fromSpec_mem A.2 p
  have hx : A.2.fromSpec p ∈ ⋃ i ∈ t, S i := ht hpA
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i, hi, u', hu'C, hu'φ⟩ := hx
  refine ⟨⟨i, hi⟩, (haff i).primeIdealOf ⟨u', hu'C⟩, ?_⟩
  have h1 := comap_primeIdealOf (c i).φ A.2 (haff i) (hle i) ⟨u', hu'C⟩
  have h2 : (A.2.primeIdealOf ⟨(c i).φ u', (hle i) hu'C⟩) = p := by
    have := primeIdealOf_fromSpec A.2 p hpA
    rw [← this]
    congr 1
    exact Subtype.ext hu'φ
  exact h1.trans h2

end Finiteness

section Key

variable {k : Type u} [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
  {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {w : W}

/-- A derivation relative to `g` kills the sections pulled back from the base. -/
private theorem der_kills {X T : Scheme.{u}} (g : X ⟶ T)
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (R' : T.Opens)
    (N : X.Opens) (h : N ≤ g ⁻¹ᵁ R') (r : Γ(T, R')) :
    δ.d (X := op N) (g.appLE R' N h r) = 0 := by
  have := δ.d_map (homOfLE h).op (g.app R' r)
  have h2 := δ.d_app (X := op R') r
  refine this.trans ?_
  have h3 : δ.d (g.app R' r) = 0 := h2
  rw [h3]
  exact map_zero _

private theorem appLE_ι {Y T : Scheme.{u}} (h : Y ⟶ T) (U₁ : Y.Opens)
    (A'' : U₁.toScheme.Opens) (R' : T.Opens) (hA : U₁.ι ''ᵁ A'' ≤ h ⁻¹ᵁ R')
    (hA'' : A'' ≤ (U₁.ι ≫ h) ⁻¹ᵁ R') :
    (U₁.ι ≫ h).appLE R' A'' hA'' = h.appLE R' (U₁.ι ''ᵁ A'') hA := by
  have e : U₁.ι.appLE (U₁.ι ''ᵁ A'') A'' (by simp) = 𝟙 _ := by
    rw [← Scheme.Hom.appIso_hom', Scheme.Opens.ι_appIso]; rfl
  rw [← Scheme.Hom.appLE_comp_appLE U₁.ι h R' (U₁.ι ''ᵁ A'') A'' hA (by simp), e]
  exact Category.comp_id _

private theorem appLE_ι_apply {Y T : Scheme.{u}} (h : Y ⟶ T) (U₁ : Y.Opens)
    (A'' : U₁.toScheme.Opens) (R' : T.Opens) (hA : U₁.ι ''ᵁ A'' ≤ h ⁻¹ᵁ R')
    (hA'' : A'' ≤ (U₁.ι ≫ h) ⁻¹ᵁ R') (r : Γ(T, R')) :
    (U₁.ι ≫ h).appLE R' A'' hA'' r = h.appLE R' (U₁.ι ''ᵁ A'') hA r :=
  congrArg (fun F => F.hom r) (appLE_ι h U₁ A'' R' hA hA'')

private theorem appLE_image_top {W Y : Scheme.{u}} (φ : Y ⟶ W) (A : W.Opens) (U₂ : Y.Opens)
    (hA' : U₂ ≤ φ ⁻¹ᵁ A) (hT : U₂ ≤ φ ⁻¹ᵁ (A.ι ''ᵁ ⊤)) (y : Γ(W, A.ι ''ᵁ ⊤)) :
    (φ.appLE (A.ι ''ᵁ ⊤) U₂ hT).hom y = (φ.appLE A U₂ hA').hom (A.topIso.hom y) := by
  rw [Scheme.Opens.topIso_hom]
  exact (congrArg (fun F => F.hom y)
    (Scheme.Hom.map_appLE φ hA' (eqToHom (by simp : A = A.ι ''ᵁ ⊤)).op)).symm

private theorem key_decomp (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens)
    (δ : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation
      (U₁.ι ≫ c.φ ≫ f).c)
    (hδ : IsLogDerivation ((DW.comap c.φ).comap U₁.ι) δ)
    (R : B.affineOpens) (A : W.affineOpens) (hA : A.1 ≤ f ⁻¹ᵁ R.1)
    (hAc : ∀ w' ∈ A.1, w' ∈ Set.range c.φ.base)
    (A'' : U₁.toScheme.Opens) (hA'' : IsAffineOpen A'')
    (hAg : A'' ≤ (U₁.ι ≫ c.φ) ⁻¹ᵁ A.1)
    (hle : A'' ≤ (U₁.ι ≫ c.φ) ⁻¹ᵁ (A.1.ι ''ᵁ ⊤)) :
    ∃ (n : ℕ) (δs : Fin n →
        (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation (A.1.ι ≫ f).c)
      (_ : ∀ i, IsLogDerivation (DW.comap A.1.ι) (δs i)) (ã : Fin n → Γ(U₁.toScheme, A'')),
      ∀ s : Γ(W, A.1.ι ''ᵁ ⊤),
        δ.d (X := op A'') ((U₁.ι ≫ c.φ).appLE (A.1.ι ''ᵁ ⊤) A'' hle s) =
          ∑ i, ã i * (U₁.ι ≫ c.φ).appLE (A.1.ι ''ᵁ ⊤) A'' hle ((δs i).d (X := op ⊤) s) := by
  classical
  set U₂ : c.U.Opens := U₁.ι ''ᵁ A'' with hU₂
  have hU₂aff : IsAffineOpen U₂ := hA''.image_of_isOpenImmersion U₁.ι
  have hA' : U₂ ≤ c.φ ⁻¹ᵁ A.1 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hAg hy
  letI : Algebra Γ(W, A.1) Γ(c.U, U₂) := (c.φ.appLE A.1 U₂ hA').hom.toAlgebra
  letI : Algebra Γ(B, R.1) Γ(W, A.1) := (f.appLE R.1 A.1 hA).hom.toAlgebra
  letI : Algebra Γ(B, R.1) Γ(c.U, U₂) :=
    ((algebraMap Γ(W, A.1) Γ(c.U, U₂)).comp (algebraMap Γ(B, R.1) Γ(W, A.1))).toAlgebra
  haveI : IsScalarTower Γ(B, R.1) Γ(W, A.1) Γ(c.U, U₂) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale Γ(W, A.1) Γ(c.U, U₂) :=
    RingHom.Etale.toAlgebra
      (HasRingHomProperty.appLE @Etale c.φ c.etale_φ ⟨A.1, A.2⟩ ⟨U₂, hU₂aff⟩ hA')
  obtain ⟨hNoeth, hFin⟩ := finiteness' c R A hA hAc
  haveI : IsNoetherianRing Γ(W, A.1) := hNoeth
  haveI : Module.Finite Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] := hFin
  haveI : Module.FinitePresentation Γ(W, A.1) Ω[Γ(W, A.1)⁄Γ(B, R.1)] :=
    Module.finitePresentation_of_finite _ _
  let dA : Γ(c.U, U₂) →+ Γ(c.U, U₂) := δ.d (X := op A'')
  have dA_mul : ∀ a b, dA (a * b) = a * dA b + b * dA a := fun a b => δ.d_mul (X := op A'') a b
  let D : Derivation ℤ Γ(c.U, U₂) Γ(c.U, U₂) :=
    Derivation.mk' dA.toIntLinearMap (fun a b => by
      rw [smul_eq_mul, smul_eq_mul]
      exact dA_mul a b)
  have hD0 : ∀ y, D y = dA y := fun y => rfl
  have hR : A'' ≤ (U₁.ι ≫ c.φ ≫ f) ⁻¹ᵁ R.1 := hAg.trans ((U₁.ι ≫ c.φ).preimage_mono hA)
  have hR' : U₂ ≤ (c.φ ≫ f) ⁻¹ᵁ R.1 := hA'.trans (c.φ.preimage_mono hA)
  have hD1 : ∀ r : Γ(B, R.1), D (algebraMap Γ(B, R.1) Γ(c.U, U₂) r) = 0 := by
    intro r
    have h0 := der_kills (U₁.ι ≫ c.φ ≫ f) δ R.1 A'' hR r
    rw [appLE_ι_apply (c.φ ≫ f) U₁ A'' R.1 hR' hR r] at h0
    have e : (c.φ ≫ f).appLE R.1 U₂ hR' r =
        c.φ.appLE A.1 U₂ hA' (f.appLE R.1 A.1 hA r) := by
      rw [← Scheme.Hom.appLE_comp_appLE c.φ f R.1 A.1 U₂ hA hA', CommRingCat.comp_apply]
    rw [e] at h0
    exact h0
  have hD2 : ∀ x ∈ (DW.ideal A).map (algebraMap Γ(W, A.1) Γ(c.U, U₂)),
      D x ∈ (DW.ideal A).map (algebraMap Γ(W, A.1) Γ(c.U, U₂)) := by
    intro x hx
    have h1 : (DW.comap c.φ).ideal ⟨U₂, hU₂aff⟩ =
        (DW.ideal A).map (algebraMap Γ(W, A.1) Γ(c.U, U₂)) :=
      Stacks.IdealSheaf.ideal_comap_appLE DW c.φ A ⟨U₂, hU₂aff⟩ hA'
    have h2 := Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion (DW.comap c.φ) U₁.ι
      ⟨A'', hA''⟩
    rw [← h1] at hx ⊢
    rw [Scheme.Opens.ι_appIso] at h2
    have hx' : x ∈ ((DW.comap c.φ).comap U₁.ι).ideal ⟨A'', hA''⟩ := by
      rw [h2]
      exact hx
    have h3 := hδ ⟨A'', hA''⟩ x hx'
    rw [h2] at h3
    rw [hD0]
    exact h3
  obtain ⟨n, a, d, hd1, hd2, hval⟩ := ring_decomp (R := Γ(B, R.1)) (S := Γ(W, A.1))
    (S' := Γ(c.U, U₂)) (DW.ideal A) (IsNoetherian.noetherian _) D hD1 hD2
  have hset := LogDerEtaleAux.span_set_eq f R A hA DW
  have hmem : ∀ i, d i ∈ {d : Derivation ℤ Γ(W, A.1) Γ(W, A.1) |
      ∃ δ : (PresheafOfModulesOfCommRing.unit A.1.toScheme.presheaf).Derivation (A.1.ι ≫ f).c,
        IsLogDerivation (DW.comap A.1.ι) δ ∧
          ∀ a, d a = A.1.topIso.hom (δ.d (X := op ⊤) (A.1.topIso.inv a))} := by
    intro i
    rw [hset]
    exact ⟨hd1 i, hd2 i⟩
  choose δs hlog hδd using hmem
  have hT : U₂ ≤ c.φ ⁻¹ᵁ (A.1.ι ''ᵁ ⊤) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hle hy
  have hB : ∀ y : Γ(W, A.1.ι ''ᵁ ⊤), (U₁.ι ≫ c.φ).appLE (A.1.ι ''ᵁ ⊤) A'' hle y =
      c.φ.appLE A.1 U₂ hA' (A.1.topIso.hom y) := by
    intro y
    exact (appLE_ι_apply c.φ U₁ A'' (A.1.ι ''ᵁ ⊤) hT hle y).trans
      (appLE_image_top c.φ A.1 U₂ hA' hT y)
  refine ⟨n, δs, hlog, a, fun s => ?_⟩
  have h1 := hval (A.1.topIso.hom s)
  refine (congrArg (fun z => dA z) (hB s)).trans (h1.trans (Finset.sum_congr rfl fun i _ => ?_))
  refine congrArg (fun z => a i * z) ?_
  have e3 : d i (A.1.topIso.hom s) = A.1.topIso.hom ((δs i).d (X := op ⊤) s) :=
    (hδd i _).trans (congrArg (fun z => A.1.topIso.hom ((δs i).d (X := op ⊤) z))
      (Iso.hom_inv_id_apply A.1.topIso s))
  exact (congrArg (algebraMap Γ(W, A.1) Γ(c.U, U₂)) e3).trans (hB _).symm

end Key

section Assembly

/-- The value of a derivation of the structure presheaf on an open, as an additive map of
rings. -/
private def dR {X T : Scheme.{u}} {h : X ⟶ T}
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation h.c) (N : X.Opens) :
    Γ(X, N) →+ Γ(X, N) := δ.d (X := op N)

private theorem dR_mul {X T : Scheme.{u}} {h : X ⟶ T}
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation h.c) (N : X.Opens)
    (a b : Γ(X, N)) : dR δ N (a * b) = a * dR δ N b + b * dR δ N a :=
  δ.d_mul (X := op N) a b

private theorem dR_map {X T : Scheme.{u}} {h : X ⟶ T}
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation h.c) {N N' : X.Opens}
    (hN : N' ≤ N) (x : Γ(X, N)) :
    dR δ N' (X.presheaf.map (homOfLE hN).op x) = X.presheaf.map (homOfLE hN).op (dR δ N x) :=
  δ.d_map (homOfLE hN).op x

private theorem app_res {X W : Scheme.{u}} (g : X ⟶ W) {V V' : W.Opens} (hle : V' ≤ V)
    (s : Γ(W, V)) :
    g.app V' (W.presheaf.map (homOfLE hle).op s) =
      X.presheaf.map (homOfLE (g.preimage_mono hle)).op (g.app V s) :=
  congrArg (fun F => F.hom s) (Scheme.Hom.naturality g (homOfLE hle).op)

private theorem map_map {X : Scheme.{u}} {N N' N'' : X.Opens} (h₁ : N'' ≤ N') (h₂ : N' ≤ N)
    (x : Γ(X, N)) :
    X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op x) =
      X.presheaf.map (homOfLE (h₁.trans h₂)).op x := by
  rw [← CommRingCat.comp_apply, ← X.presheaf.map_comp]
  rfl

private theorem isLocalDer_E1 {X W T : Scheme.{u}} (g : X ⟶ W) (h : X ⟶ T) (W₀ : W.Opens)
    (O : X.Opens) (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation h.c) :
    IsLocalDer g W₀ O (fun V N _ h₂ s =>
      X.presheaf.map (homOfLE h₂).op (dR δ (g ⁻¹ᵁ (W₀.ι ''ᵁ V)) (g.app _ s))) where
  map_add V N h₁ h₂ s t := by
    simp only [map_add]
  leibniz V N h₁ h₂ s t := by
    show _ = X.presheaf.map (homOfLE h₂).op (g.app _ s) *
      X.presheaf.map (homOfLE h₂).op (dR δ (g ⁻¹ᵁ (W₀.ι ''ᵁ V)) (g.app _ t)) +
      X.presheaf.map (homOfLE h₂).op (g.app _ t) *
      X.presheaf.map (homOfLE h₂).op (dR δ (g ⁻¹ᵁ (W₀.ι ''ᵁ V)) (g.app _ s))
    rw [map_mul, dR_mul, map_add, map_mul, map_mul]
  res_N V N N' hN h₁ h₂ s :=
    (map_map hN h₂ _).symm
  res_V V₂ V₁ hV N h₁ h₂ s := by
    have hle : W₀.ι ''ᵁ V₂ ≤ W₀.ι ''ᵁ V₁ := fun x hx => Set.image_mono hV hx
    show X.presheaf.map (homOfLE h₂).op (dR δ _ (g.app _ (W.presheaf.map (homOfLE hle).op s))) =
      X.presheaf.map _ (dR δ _ (g.app _ s))
    rw [app_res g hle s, dR_map, map_map]

/-- The value of a derivation of an open `W₀ ⊆ W` on an open `V ⊆ W₀`, as an additive map of the
rings of sections of `𝒪_W` over `W₀.ι ''ᵁ V`. -/
private def dW {W T : Scheme.{u}} (W₀ : W.Opens) {h : W₀.toScheme ⟶ T}
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation h.c)
    (V : W₀.toScheme.Opens) : Γ(W, W₀.ι ''ᵁ V) →+ Γ(W, W₀.ι ''ᵁ V) := δ.d (X := op V)

private theorem dW_mul {W T : Scheme.{u}} (W₀ : W.Opens) {h : W₀.toScheme ⟶ T}
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation h.c)
    (V : W₀.toScheme.Opens) (a b : Γ(W, W₀.ι ''ᵁ V)) :
    dW W₀ δ V (a * b) = a * dW W₀ δ V b + b * dW W₀ δ V a :=
  δ.d_mul (X := op V) a b

private theorem dW_map {W T : Scheme.{u}} (W₀ : W.Opens) {h : W₀.toScheme ⟶ T}
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation h.c)
    {V₂ V₁ : W₀.toScheme.Opens} (hV : V₂ ≤ V₁) (hle : W₀.ι ''ᵁ V₂ ≤ W₀.ι ''ᵁ V₁)
    (x : Γ(W, W₀.ι ''ᵁ V₁)) :
    dW W₀ δ V₂ (W.presheaf.map (homOfLE hle).op x) =
      W.presheaf.map (homOfLE hle).op (dW W₀ δ V₁ x) :=
  δ.d_map (homOfLE hV).op x

private theorem isLocalDer_E2 {X W T : Scheme.{u}} (g : X ⟶ W) (W₀ : W.Opens) (O : X.Opens)
    (h : W₀.toScheme ⟶ T) {n : ℕ}
    (δs : Fin n → (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation h.c)
    (ã : Fin n → Γ(X, O)) :
    IsLocalDer g W₀ O (fun V N h₁ h₂ s => ∑ i, X.presheaf.map (homOfLE h₁).op (ã i) *
      X.presheaf.map (homOfLE h₂).op (g.app _ (dW W₀ (δs i) V s))) where
  map_add V N h₁ h₂ s t := by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
  leibniz V N h₁ h₂ s t := by
    show _ = X.presheaf.map (homOfLE h₂).op (g.app _ s) *
      (∑ i, X.presheaf.map (homOfLE h₁).op (ã i) *
        X.presheaf.map (homOfLE h₂).op (g.app _ (dW W₀ (δs i) V t))) +
      X.presheaf.map (homOfLE h₂).op (g.app _ t) *
      (∑ i, X.presheaf.map (homOfLE h₁).op (ã i) *
        X.presheaf.map (homOfLE h₂).op (g.app _ (dW W₀ (δs i) V s)))
    simp only [dW_mul, map_add, map_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  res_N V N N' hN h₁ h₂ s := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_map, map_map]
  res_V V₂ V₁ hV N h₁ h₂ s := by
    have hle : W₀.ι ''ᵁ V₂ ≤ W₀.ι ''ᵁ V₁ := fun x hx => Set.image_mono hV hx
    refine Finset.sum_congr rfl fun i _ => ?_
    show X.presheaf.map (homOfLE h₁).op (ã i) * X.presheaf.map (homOfLE h₂).op
        (g.app _ (dW W₀ (δs i) V₂ (W.presheaf.map (homOfLE hle).op s))) = _
    rw [dW_map W₀ (δs i) hV hle, app_res g hle, map_map]

private theorem ι_app_res {Y : Scheme.{u}} (U₁ : Y.Opens) (A'' : U₁.toScheme.Opens)
    (z : Γ(Y, U₁.ι ''ᵁ A'')) (hAι : A'' ≤ U₁.ι ⁻¹ᵁ (U₁.ι ''ᵁ A'')) :
    U₁.toScheme.presheaf.map (homOfLE hAι).op (U₁.ι.app (U₁.ι ''ᵁ A'') z) = z := by
  have e1 : ((U₁.ι.appIso A'').hom).hom z = z :=
    congrArg (fun I => I.hom.hom z) (Scheme.Opens.ι_appIso U₁ A'')
  rw [Scheme.Hom.appIso_hom] at e1
  exact e1

private theorem appIso_conj {W T : Scheme.{u}} (W₀ : W.Opens) {h : W₀.toScheme ⟶ T}
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation h.c)
    (V : W₀.toScheme.Opens) (s : Γ(W, W₀.ι ''ᵁ V)) :
    (W₀.ι.appIso V).inv (δ.d (X := op V) ((W₀.ι.appIso V).hom s)) = dW W₀ δ V s := by
  have e1 : ((W₀.ι.appIso V).hom).hom s = s :=
    congrArg (fun I => I.hom.hom s) (Scheme.Opens.ι_appIso W₀ V)
  have e2 : ∀ y : Γ(W, W₀.ι ''ᵁ V), ((W₀.ι.appIso V).inv).hom y = y := fun y =>
    congrArg (fun I => I.inv.hom y) (Scheme.Opens.ι_appIso W₀ V)
  refine (e2 _).trans ?_
  exact congrArg (fun z => δ.d (X := op V) z) e1

private theorem map_refl {X : Scheme.{u}} {N : X.Opens} (x : Γ(X, N)) :
    X.presheaf.map (homOfLE (le_refl N)).op x = x := by
  have : (homOfLE (le_refl N)).op = 𝟙 _ := rfl
  rw [this]
  simp

end Assembly

end ChartDescentAux

/-- **Derivations in a toroidal chart descend.** Let `c` be a toroidal chart of `(W, D_W, f)`,
`U₁ ⊆ U` open and `δ` a derivation of `𝒪_{U₁}` relative to `B` mapping `ℐ_{D_W} 𝒪_{U₁}` into
itself. Then every `x ∈ U₁` has an open neighbourhood `U₂ ⊆ U₁ ∩ φ⁻¹(W₀)`, for some open
`W₀ ⊆ W`, on which `δ = ∑ a_i ext(δ_i)` for finitely many logarithmic derivations `δ_i` of `W₀`
relative to `B` and `a_i ∈ 𝒪(U₂)`: for every local section `s` of `𝒪_W` over an open of `W₀`,
`δ(s ∘ φ) = ∑ a_i (δ_i s ∘ φ)` on `U₂ ∩ φ⁻¹(dom s)`. -/
@[mmp "lem_tzn1_log_derivations_chart_descent"]
public theorem ToroidalChartOverBase.exists_eq_sum_mul_pullback_logDerivation {k : Type u}
    [Field k] {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {w : W} (c : ToroidalChartOverBase sB DB f DW w) (U₁ : c.U.Opens)
    (δ : (PresheafOfModulesOfCommRing.unit U₁.toScheme.presheaf).Derivation
      (U₁.ι ≫ c.φ ≫ f).c)
    (hδ : IsLogDerivation ((DW.comap c.φ).comap U₁.ι) δ) (x : c.U) (hx : x ∈ U₁) :
    ∃ (W₀ : W.Opens) (U₂ : c.U.Opens) (_ : x ∈ U₂) (_ : U₂ ≤ U₁ ⊓ c.φ ⁻¹ᵁ W₀) (n : ℕ)
      (δs : Fin n →
        (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
      (_ : ∀ i, IsLogDerivation (DW.comap W₀.ι) (δs i)) (a : Fin n → Γ(c.U, U₂)),
      ∀ (V : W₀.toScheme.Opens) (s : Γ(W, W₀.ι ''ᵁ V)),
        U₁.toScheme.presheaf.map (homOfLE inf_le_right :
            U₁.ι ⁻¹ᵁ U₂ ⊓ (U₁.ι ≫ c.φ) ⁻¹ᵁ (W₀.ι ''ᵁ V) ⟶ _).op
          (δ.d (X := op ((U₁.ι ≫ c.φ) ⁻¹ᵁ (W₀.ι ''ᵁ V))) ((U₁.ι ≫ c.φ).app _ s)) =
        ∑ i, U₁.toScheme.presheaf.map (homOfLE inf_le_left :
              U₁.ι ⁻¹ᵁ U₂ ⊓ (U₁.ι ≫ c.φ) ⁻¹ᵁ (W₀.ι ''ᵁ V) ⟶ _).op (U₁.ι.app U₂ (a i)) *
          U₁.toScheme.presheaf.map (homOfLE inf_le_right :
              U₁.ι ⁻¹ᵁ U₂ ⊓ (U₁.ι ≫ c.φ) ⁻¹ᵁ (W₀.ι ''ᵁ V) ⟶ _).op
            ((U₁.ι ≫ c.φ).app _ ((W₀.ι.appIso V).inv
              ((δs i).d (X := op V) ((W₀.ι.appIso V).hom s)))) := by
  classical
  haveI := c.etale_φ
  have hopen : IsOpen (Set.range c.φ.base) :=
    (LogDerEtaleAux.isOpenMap_of_etale c.φ c.etale_φ).isOpen_range
  let W₁ : W.Opens := ⟨Set.range c.φ.base, hopen⟩
  have hxW₁ : c.φ x ∈ W₁ := ⟨x, rfl⟩
  obtain ⟨R₀, hR₀, hxR, -⟩ := exists_isAffineOpen_mem_and_subset (X := B) (x := f (c.φ x))
    (U := ⊤) trivial
  let R : B.affineOpens := ⟨R₀, hR₀⟩
  obtain ⟨A₀, hA₀, hxA, hAsub⟩ := exists_isAffineOpen_mem_and_subset (X := W) (x := c.φ x)
    (U := f ⁻¹ᵁ R₀ ⊓ W₁) ⟨hxR, hxW₁⟩
  let A : W.affineOpens := ⟨A₀, hA₀⟩
  obtain ⟨A'', hA'', hxA'', hA''sub⟩ := exists_isAffineOpen_mem_and_subset
    (X := U₁.toScheme) (x := ⟨x, hx⟩) (U := (U₁.ι ≫ c.φ) ⁻¹ᵁ A.1) (show c.φ x ∈ A₀ from hxA)
  have hAg : A'' ≤ (U₁.ι ≫ c.φ) ⁻¹ᵁ A.1 := fun y hy => hA''sub hy
  have hle : A'' ≤ (U₁.ι ≫ c.φ) ⁻¹ᵁ (A.1.ι ''ᵁ ⊤) :=
    hAg.trans ((U₁.ι ≫ c.φ).preimage_mono (le_of_eq (Scheme.Opens.ι_image_top A.1).symm))
  obtain ⟨n, δs, hlog, ã, hid⟩ :=
    ChartDescentAux.key_decomp c U₁ δ hδ R A (fun y hy => (hAsub hy).1)
      (fun w' hw' => (hAsub hw').2) A'' hA'' hAg hle
  refine ⟨A.1, U₁.ι ''ᵁ A'', ⟨⟨x, hx⟩, hxA'', rfl⟩,
    le_inf (U₁.ι_image_le A'') (by rintro _ ⟨y, hy, rfl⟩; exact hAg hy), n, δs, hlog, ã, ?_⟩
  intro V s
  have hAι : A'' ≤ U₁.ι ⁻¹ᵁ (U₁.ι ''ᵁ A'') := le_of_eq (U₁.ι.preimage_image_eq A'').symm
  have h₁ : U₁.ι ⁻¹ᵁ (U₁.ι ''ᵁ A'') ⊓ (U₁.ι ≫ c.φ) ⁻¹ᵁ (A.1.ι ''ᵁ V) ≤ A'' :=
    inf_le_left.trans (le_of_eq (U₁.ι.preimage_image_eq A''))
  have main := ChartDescentAux.glue_eq (U₁.ι ≫ c.φ) A.1 A.2 A'' hle _ _
    (ChartDescentAux.isLocalDer_E1 (U₁.ι ≫ c.φ) (U₁.ι ≫ c.φ ≫ f) A.1 A'' δ)
    (ChartDescentAux.isLocalDer_E2 (U₁.ι ≫ c.φ) A.1 A'' (A.1.ι ≫ f) δs ã)
    (fun s => by
      show U₁.toScheme.presheaf.map (homOfLE hle).op
          (ChartDescentAux.dR δ _ ((U₁.ι ≫ c.φ).app _ s)) =
        ∑ i, U₁.toScheme.presheaf.map (homOfLE (le_refl A'')).op (ã i) *
          U₁.toScheme.presheaf.map (homOfLE hle).op
            ((U₁.ι ≫ c.φ).app _ (ChartDescentAux.dW A.1 (δs i) ⊤ s))
      rw [← ChartDescentAux.dR_map δ hle]
      refine (hid s).trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [ChartDescentAux.map_refl]
      rfl)
    V _ h₁ inf_le_right s
  refine main.trans (Finset.sum_congr rfl fun i _ => ?_)
  have e1 : U₁.toScheme.presheaf.map (homOfLE h₁).op (ã i) =
      U₁.toScheme.presheaf.map (homOfLE inf_le_left).op (U₁.ι.app (U₁.ι ''ᵁ A'') (ã i)) :=
    (congrArg (U₁.toScheme.presheaf.map (homOfLE h₁).op)
      (ChartDescentAux.ι_app_res U₁ A'' (ã i) hAι).symm).trans
      (ChartDescentAux.map_map h₁ hAι _)
  have e2 := congrArg (fun y => U₁.toScheme.presheaf.map (homOfLE (inf_le_right :
    U₁.ι ⁻¹ᵁ (U₁.ι ''ᵁ A'') ⊓ (U₁.ι ≫ c.φ) ⁻¹ᵁ (A.1.ι ''ᵁ V) ≤
      (U₁.ι ≫ c.φ) ⁻¹ᵁ (A.1.ι ''ᵁ V))).op ((U₁.ι ≫ c.φ).app _ y))
    (ChartDescentAux.appIso_conj A.1 (δs i) V s).symm
  exact congrArg₂ (· * ·) e1 e2

end MMP
