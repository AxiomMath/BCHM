module
public import MMP.AlgebraicGeometry.Toroidal.Saturation.DifferentialSaturation
public import MMP.AlgebraicGeometry.Toroidal.MonomialIdeal.Saturation

/-!
# The differential saturation lies in the monomial saturation

Let `(W, D_W, f)` be a `B`-scheme, `B` lying over a field `k` by `s_B : B ⟶ Spec k`, and let
`ℐ ⊆ 𝒪_W` be an ideal sheaf. The differential saturation `𝒟^∞_{W/B}(ℐ)`
(`logDifferentialSaturation`) is contained in the monomial saturation `ℳ(ℐ)`
(`monomialSaturation`).

Every logarithmic derivation relative to `B` over an open `W₀ ⊆ W` is `k`-linear, since it
kills the sections pulled back from `B`, and on an affine open `V ⊆ W₀` it is therefore a
section of the sheaf `𝒟_W` of absolute logarithmic derivations over `V`. So each generator
`δ₁(⋯(δⱼ(g)))` of `𝒟^{(≤ a)}_{W/B}(ℐ)` is a generator of `ℳ(ℐ)`.

## Main results

* `logDifferentialSaturation_le_monomialSaturation`: `𝓕^∞(ℐ) ⊆ ℳ(ℐ)` for every family `𝓕`
  of local logarithmic derivations. In particular `𝒟^∞_{W/B}(ℐ) ⊆ ℳ(ℐ)`.

## Implementation notes

* Abramovich, Temkin and Włodarczyk prove the inclusion on a log smooth `B`-scheme, showing that
  `ℳ(ℐ)` is a monomial ideal, hence stable under `𝒟_{W/B}`, and that it contains `ℐ`. The
  comparison of generators of `𝒟^{(≤ a)}_{W/B}(ℐ)` with generators of `ℳ(ℐ)` needs neither log
  smoothness nor any hypothesis on `k`, so the result is stated without them.
* The family `𝓕` is arbitrary. Restricting `𝓕` only shrinks `𝓕^∞(ℐ)`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659]
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace MMP

private theorem presheafDerivation_kills_appLE {X T : Scheme.{u}} (g : X ⟶ T)
    (δ : (PresheafOfModulesOfCommRing.unit X.presheaf).Derivation g.c) (V : X.Opens)
    (hV : V ≤ g ⁻¹ᵁ ⊤) (s : Γ(T, ⊤)) :
    δ.d (X := op V) (g.appLE ⊤ V hV s) = 0 := by
  have h1 : g.appLE ⊤ V hV s = X.presheaf.map (homOfLE hV).op (g.app ⊤ s) := rfl
  rw [h1]
  have := δ.d_map (homOfLE hV).op (g.app ⊤ s)
  refine this.trans ?_
  have h3 : δ.d (g.app ⊤ s) = 0 := δ.d_app (X := op ⊤) s
  rw [h3]
  exact map_zero _

private theorem exists_absoluteLogDerivation_of_logDerivation {k : Type u} [Field k]
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW : W.IdealSheafData)
    (W₀ : W.Opens)
    (δ : (PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c)
    (hδ : IsLogDerivation (DW.comap W₀.ι) δ) (V : W₀.toScheme.affineOpens) :
    letI := MMP.Mori.sectionAlgebra (f ≫ sB) (W₀.ι ''ᵁ V.1)
    ∃ D : Derivation k Γ(W, W₀.ι ''ᵁ V.1) Γ(W, W₀.ι ''ᵁ V.1),
      D ∈ absoluteLogDerivations sB f DW ⟨W₀.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion W₀.ι⟩ ∧
      ∀ x, (W₀.ι.appIso V.1).inv.hom (δ.d (X := op V.1) x) =
        D ((W₀.ι.appIso V.1).inv.hom x) := by
  letI := MMP.Mori.sectionAlgebra (f ≫ sB) (W₀.ι ''ᵁ V.1)
  let e : Γ(W, W₀.ι ''ᵁ V.1) ≃+* Γ(W₀.toScheme, V.1) :=
    (W₀.ι.appIso V.1).commRingCatIsoToRingEquiv
  let dd : Γ(W₀.toScheme, V.1) →+ Γ(W₀.toScheme, V.1) := δ.d (X := op V.1)
  have hkill : ∀ c : k, dd (e (algebraMap k Γ(W, W₀.ι ''ᵁ V.1) c)) = 0 := by
    intro c
    have h1 : e (algebraMap k Γ(W, W₀.ι ''ᵁ V.1) c) =
        (W₀.ι ≫ f).appLE ⊤ V.1 (by simp)
          (sB.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of k)).inv c)) := by
      have a1 := Scheme.Hom.appLE_comp_appLE W₀.ι (f ≫ sB) ⊤ (W₀.ι ''ᵁ V.1) V.1 (by simp)
        (by simp)
      have a2 := Scheme.Hom.appLE_comp_appLE (W₀.ι ≫ f) sB ⊤ ⊤ V.1 (by simp) (by simp)
      have key : ((Scheme.ΓSpecIso (.of k)).inv ≫ ((f ≫ sB).appLE ⊤ (W₀.ι ''ᵁ V.1) (by simp) ≫
          (W₀.ι.appIso V.1).hom)) =
        ((Scheme.ΓSpecIso (.of k)).inv ≫
          (sB.appLE ⊤ ⊤ (by simp) ≫ (W₀.ι ≫ f).appLE ⊤ V.1 (by simp))) := by
        rw [Scheme.Hom.appIso_hom', a1, a2]
        rfl
      exact congrArg (fun φ => φ.hom c) key
    rw [h1]
    exact presheafDerivation_kills_appLE _ δ V.1 (by simp) _
  have hmul : ∀ a b : Γ(W₀.toScheme, V.1), dd (a * b) = a * dd b + b * dd a :=
    fun a b => δ.d_mul a b
  let D : Derivation k Γ(W, W₀.ι ''ᵁ V.1) Γ(W, W₀.ι ''ᵁ V.1) :=
    Derivation.mk'
      { toFun := fun a => e.symm (dd (e a))
        map_add' := fun a b => by simp
        map_smul' := fun c a => by
          have h1 : c • a = algebraMap k Γ(W, W₀.ι ''ᵁ V.1) c * a := Algebra.smul_def c a
          simp only [h1, map_mul, hmul, hkill, mul_zero, add_zero, RingHom.id_apply]
          rw [Algebra.smul_def]
          simp }
      (fun a b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, hmul, map_add,
          RingEquiv.symm_apply_apply, smul_eq_mul, RingEquiv.apply_symm_apply])
  refine ⟨D, ?_, fun x => ?_⟩
  · intro a ha
    have h1 : e a ∈ (DW.comap W₀.ι).ideal V := by
      rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap]
      change e.symm (e a) ∈ _
      rw [e.symm_apply_apply]; exact ha
    have h2 : dd (e a) ∈ (DW.comap W₀.ι).ideal V := hδ V (e a) h1
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap] at h2
    exact h2
  · change e.symm (dd x) = e.symm (dd (e (e.symm x)))
    rw [e.apply_symm_apply]

private theorem exists_list_transport {k : Type u} [Field k]
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW : W.IdealSheafData)
    (W₀ : W.Opens) (V : W₀.toScheme.affineOpens) :
    letI := MMP.Mori.sectionAlgebra (f ≫ sB) (W₀.ι ''ᵁ V.1)
    ∀ l : List ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation
        (W₀.ι ≫ f).c), (∀ δ ∈ l, IsLogDerivation (DW.comap W₀.ι) δ) →
      ∃ l' : List (Derivation k Γ(W, W₀.ι ''ᵁ V.1) Γ(W, W₀.ι ''ᵁ V.1)),
        (∀ D ∈ l', D ∈ absoluteLogDerivations sB f DW
          ⟨W₀.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion W₀.ι⟩) ∧
        ∀ g : Γ(W₀.toScheme, V.1),
          (W₀.ι.appIso V.1).inv.hom (l.foldr (fun δ h ↦ δ.d (X := op V.1) h) g) =
            l'.foldr (fun D h ↦ D h) ((W₀.ι.appIso V.1).inv.hom g) := by
  letI := MMP.Mori.sectionAlgebra (f ≫ sB) (W₀.ι ''ᵁ V.1)
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨[], fun D hD => absurd hD List.not_mem_nil, fun g => rfl⟩
  | cons δ l ih =>
    intro hl
    obtain ⟨l', hl', hfold⟩ := ih (fun δ' h => hl δ' (List.mem_cons_of_mem _ h))
    obtain ⟨D, hD, hDδ⟩ := exists_absoluteLogDerivation_of_logDerivation sB f DW W₀ δ
      (hl δ (List.mem_cons_self ..)) V
    refine ⟨D :: l', ?_, fun g => ?_⟩
    · intro D' hD'
      rcases List.mem_cons.1 hD' with rfl | h
      · exact hD
      · exact hl' D' h
    · exact (hDδ (l.foldr (fun δ h ↦ δ.d (X := op V.1) h) g)).trans (congrArg D (hfold g))

/-- **The differential saturation lies in the monomial saturation.** For an ideal sheaf `ℐ` on a
`B`-scheme `(W, D_W, f)`, with `B` lying over a field `k`, `𝓕^∞(ℐ) ⊆ ℳ(ℐ)` for every family
`𝓕` of local logarithmic derivations relative to `B`. In particular,
`𝒟^∞_{W/B}(ℐ) ⊆ ℳ(ℐ)`. -/
@[mmp "lem_tzn1_or_saturation_inclusion"]
public theorem logDifferentialSaturation_le_monomialSaturation {k : Type u} [Field k]
    {B W : Scheme.{u}} (sB : B ⟶ Spec (.of k)) (f : W ⟶ B) (DW I : W.IdealSheafData)
    (F : ∀ W₀ : W.Opens,
      Set ((PresheafOfModulesOfCommRing.unit W₀.toScheme.presheaf).Derivation (W₀.ι ≫ f).c) :=
      fun _ ↦ Set.univ) :
    logDifferentialSaturation f DW I F ≤ monomialSaturation sB f DW I := by
  unfold logDifferentialSaturation monomialSaturation
  refine iSup_le fun a => le_sInf fun J hJ => ?_
  unfold logDerivativeIdeal
  refine sInf_le ?_
  intro W₀ l _ hl V g hg
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap]
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, Ideal.mem_comap] at hg
  obtain ⟨l', hl', hfold⟩ := exists_list_transport sB f DW W₀ V l (fun δ h => (hl δ h).2)
  rw [hfold]
  exact hJ ⟨W₀.ι ''ᵁ V.1, V.2.image_of_isOpenImmersion W₀.ι⟩ l' hl' _ hg

end MMP
