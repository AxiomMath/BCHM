module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.IsoOffCentre

/-!
# Morphisms into a cobordant blow-up away from the centre

Let `W` be a scheme over a field `k`, `K` an ideal sheaf on `W` and `d > 0` a natural number. Let
`σ : W' → W` be the cobordant blow-up of `W` along `K^{1/d}` (`IsCobordantBlowup`), with
exceptional coordinate `s`, and let `h : Z → W` be a morphism of schemes such that the extension
`K 𝒪_Z` is the unit ideal. Then no point of `Z` maps into `V(K)`, so `h` factors through
`W ∖ V(K)`, over which `σ` is the trivial `𝔾ₘ`-bundle with `s` the inverse of the coordinate of
`𝔾ₘ`. Choosing the section `1` of `𝔾ₘ` gives a lift `h' : Z → W'` of `h` along `σ` with
`h'^* s = 1`.

## Main results

* `IsCobordantBlowup.exists_lift_appTop_eq_one`: if `K 𝒪_Z = 𝒪_Z`, there is `h' : Z ⟶ W'` with
  `h' ≫ σ = h` and `h'^* s = 1`.

## Implementation notes

* The extension `K 𝒪_Z` along `h` is the inverse image `K.comap h` of the ideal sheaf `K`.
* `IsCobordantBlowup.exists_lift_appTop_eq_one` assumes only `0 < d`; in [Wlodarczyk] the ideal
  sheaf `K` and the integer `d` moreover form a centre on a log smooth scheme.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*,
  arXiv:2007.13846][Wlodarczyk]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- Every scheme `Z` over `Spec k` has a morphism `g : Z ⟶ 𝔾ₘ` over `Spec k` pulling the
coordinate of `𝔾ₘ` back to `1`. -/
public theorem exists_hom_spec_laurent_appTop_eq_one {k : Type u} [Field k] {Z : Scheme.{u}}
    (q : Z ⟶ Spec (.of k)) :
    ∃ g : Z ⟶ Spec (.of k[T;T⁻¹]),
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = q ∧
      g.appTop ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1 := by
  let ev : k[T;T⁻¹] →+* k := LaurentPolynomial.eval₂ (RingHom.id k) (1 : kˣ)
  have hev1 : ev (T 1) = 1 := by simp [ev]
  have hev2 : ev.comp (algebraMap k k[T;T⁻¹]) = RingHom.id k := by
    ext a
    simp [ev, LaurentPolynomial.algebraMap_apply]
  refine ⟨q ≫ Spec.map (CommRingCat.ofHom ev), ?_, ?_⟩
  · simp only [Category.assoc, ← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap k k[T;T⁻¹]) ≫ CommRingCat.ofHom ev =
        𝟙 (CommRingCat.of k) := by
      ext a
      exact congrArg (fun f => f a) hev2
    rw [this, Spec.map_id, Category.comp_id]
  · simp only [Scheme.Hom.comp_appTop]
    have h1 := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ev)) (T 1)
    have h2 : (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom ev)))
        ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) = 1 := by
      have h1' : (Scheme.ΓSpecIso (.of k)).inv (ev (T 1)) =
          (Scheme.Hom.appTop (Spec.map (CommRingCat.ofHom ev)))
            ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1)) := h1
      rw [← h1', hev1, map_one]
    rw [CommRingCat.comp_apply, h2, map_one]

/-- Let `σ : W' ⟶ W` be the cobordant blow-up of `W` along `K^{1/d}`, `d > 0`, with exceptional
coordinate `s`, and let `h : Z ⟶ W` be a morphism with `K 𝒪_Z = 𝒪_Z`. Then there is a morphism
`h' : Z ⟶ W'` with `σ ∘ h' = h` and `h'^* s = 1`. -/
@[mmp "lem_tzn1_al_smooth_pullback_defined_delete_map"]
public theorem IsCobordantBlowup.exists_lift_appTop_eq_one {k : Type u} [Field k]
    {W W' Z : Scheme.{u}} {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (hd : 0 < d) (h : Z ⟶ W) (hK : K.comap h = ⊤) :
    ∃ h' : Z ⟶ W', h' ≫ σ = h ∧ h'.appTop s = 1 := by
  obtain ⟨e, he⟩ := hσ.exists_iso_pullback_off_support hd K
  obtain ⟨hfst, hst, -⟩ := he
  generalize hWo : (K.support.compl : W.Opens) = Wo at e hfst hst
  have hrange : Set.range h ⊆ Set.range (Scheme.Opens.ι Wo) := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι, ← hWo]
    intro hz
    have : z ∈ (K.comap h).support := by
      rw [Scheme.IdealSheafData.support_comap]
      exact hz
    rw [hK, Scheme.IdealSheafData.support_top] at this
    exact this
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : Z ⟶ Wo, h₀ ≫ Scheme.Opens.ι Wo = h :=
    ⟨IsOpenImmersion.lift _ h hrange, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨g, hgq, hgX⟩ := exists_hom_spec_laurent_appTop_eq_one (h ≫ p)
  have hg : h₀ ≫ Scheme.Opens.ι Wo ≫ p =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) := by
    rw [← Category.assoc, hh₀, hgq]
  refine ⟨Limits.pullback.lift h₀ g hg ≫ e.inv ≫ (σ ⁻¹ᵁ Wo).ι, ?_, ?_⟩
  · simp only [Category.assoc]
    rw [← morphismRestrict_ι, ← hfst]
    simp [hh₀]
  · have hLg : (Limits.pullback.lift h₀ g hg ≫ e.inv) ≫
        (e.hom ≫ Limits.pullback.snd _ _) = g := by simp
    have h1 : (Scheme.Hom.appTop (Limits.pullback.lift h₀ g hg ≫ e.inv))
        ((Scheme.Hom.appTop (e.hom ≫ Limits.pullback.snd _ _))
          ((Scheme.ΓSpecIso (.of k[T;T⁻¹])).inv (T 1))) = 1 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hLg]
      exact hgX
    have h2 := congrArg (Scheme.Hom.appTop (Limits.pullback.lift h₀ g hg ≫ e.inv)) hst
    rw [map_mul, h1, mul_one, map_one] at h2
    rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact h2

end MMP

end
