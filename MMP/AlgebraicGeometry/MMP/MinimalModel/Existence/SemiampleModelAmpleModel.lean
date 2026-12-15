module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.AmpleModel
public import MMP.AlgebraicGeometry.MMP.Contraction.NonPositiveContraction
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Divisor.LinearSystem.RLinearEquivalence
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalEffectiveFixed
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Normalization.NormalizationOfVariety
public import MMP.AlgebraicGeometry.Variety.ProjectiveOverQuasiProjective
public import MMP.AlgebraicGeometry.Divisor.Negativity.ProperBirational

/-!
# A semiample model gives the ample model

Let `U` be a quasi-projective variety, `π : X ⟶ U` a dominant projective morphism from a normal
variety, `(X, Δ)` a log pair with canonical divisor `K_X`, and `φ : X ⤏ Y` a
`(K_X + Δ)`-non-positive birational contraction over `U` onto a normal variety `Y` with a
projective `π_Y : Y ⟶ U`. Let `h : Y ⟶ Z` be a contraction onto a normal variety `Z` with a
projective `π_Z : Z ⟶ U` such that `π_Z ∘ h = π_Y`, and `H` an `ℝ`-Cartier divisor on `Z`, ample
over `U`, with `K_Y + φ_* Δ ∼_ℝ h^* H`. Then `h ∘ φ`, together with `H`, is an ample model of
`K_X + Δ` over `U`.

## Main results

* `BCHM.RationalMap.IsNonPositive.isAmpleModel_compHom`: `(h ∘ φ, H)` is an ample model of
  `K_X + Δ` over `U`.

## Implementation notes

The varieties are schemes over a perfect field `k`; [BCHM] works over `ℂ`. Perfectness is used
by the comparison of log discrepancies of `(X, Δ)` and `(Y, φ_* Δ)`, through which the effective
divisor `E` of the ample model is computed on an arbitrary resolution.

The divisor `K_Y + φ_* Δ` is written `φ_* (K_X + Δ)`, the birational transform of `K_X + Δ`, as in
`BCHM.RationalMap.IsWeakLogCanonicalModel`. The pull-back `h^* H` is an `ℝ`-divisor `H_Y` on `Y`
with `Flips.IsRCartierPullback h H H_Y`. Several hypotheses of [BCHM] are contained in others and
are not assumed separately: the projectivity of `π` and `π_Y`, and the `ℝ`-Cartier property of
`K_Y + φ_* Δ`, are part of `BCHM.RationalMap.IsNonPositive`; that `Y` and `Z` are varieties is part
of the contraction `Flips.IsContraction`, their normality being the instances `IsNormal Y` and
`IsNormal Z`; that `H` is `ℝ`-Cartier is part of `Flips.IsRelativelyAmple`.

The ample model is checked on the single common resolution of `φ` supplied by non-positivity: any
other projective birational model `W ⟶ X` on which `h ∘ φ` is a morphism is dominated, together
with that resolution, by the normalization of the closure of the graph of the birational map
between the two models inside their fibre product over `X`. This replaces the passage to the
normalization of the base and the discrepancy comparison of [BCHM], and needs neither the
normality nor the projectivity of `U`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, Lemma 3.6.6(3)][BCHM]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

/-- A scheme with a separated structure morphism to `Spec k` is separated. -/
private theorem scheme_isSeparated {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (_ : IsSeparated sX) : X.IsSeparated :=
  ⟨by rw [← Limits.terminal.comp_from sX]; infer_instance⟩

/-- A partial isomorphism representing a morphism `p` is compatible with `p`. -/
private theorem partialIso_key {X W : Scheme.{u}} [IsReduced W] [X.IsSeparated]
    {p : W ⟶ X} (e : W.PartialIso X) (he : e.toRationalMap = p.toRationalMap) :
    e.iso.hom ≫ e.target.ι = e.source.ι ≫ p := by
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W₁, hW₁, hs, ht, heq⟩ := he
  have hs' : W₁ ≤ e.source := hs
  have ht' : W₁ ≤ ⊤ := le_top
  have heq' : W.homOfLE hs' ≫ (e.iso.hom ≫ e.target.ι) = W.homOfLE ht' ≫ (W.topIso.hom ≫ p) :=
    heq
  have r1 : W.homOfLE ht' ≫ W.topIso.hom ≫ p = W₁.ι ≫ p := by
    rw [Scheme.topIso_hom, Scheme.homOfLE_ι_assoc]
  have r2 : W.homOfLE hs' ≫ e.source.ι ≫ p = W₁.ι ≫ p := by rw [Scheme.homOfLE_ι_assoc]
  haveI : IsDominant (W.homOfLE hs') :=
    AlgebraicGeometry.Opens.isDominant_homOfLE hW₁ hs'
  exact ext_of_isDominant (W.homOfLE hs') (heq'.trans (r1.trans r2.symm))

/-- Let `p : W ⟶ X` be a morphism of irreducible schemes which is an open immersion on a nonempty
open `A ⊆ W`. Then `p` has a rational inverse `ψ` such that, whenever `q : W ⟶ Y` agrees on `A`
with `h ∘ p` for a morphism `h : B ⟶ Y` on a dense open `B ⊆ X`, `q ∘ ψ = h` as rational
maps. -/
private theorem exists_isInverse_of_isOpenImmersion {W X : Scheme.{u}} [IrreducibleSpace W]
    [IrreducibleSpace X] (p : W ⟶ X) (A : W.Opens) (hA : (A : Set W).Nonempty)
    [IsOpenImmersion (A.ι ≫ p)] :
    ∃ ψ : X.RationalMap W, Mori.RationalMap.IsInverse (X := W) p.toRationalMap ψ ∧
      ∀ {Y : Scheme.{u}} (q : W ⟶ Y) (B : X.Opens) (hB : Dense (B : Set X)) (h : B.toScheme ⟶ Y)
        (l : A.toScheme ⟶ B), l ≫ B.ι = A.ι ≫ p → l ≫ h = A.ι ≫ q →
          ψ.compHom q = (Scheme.PartialMap.mk B hB h).toRationalMap := by
  let R := (A.ι ≫ p).opensRange
  obtain ⟨a, ha⟩ := hA
  have hR : (R : Set X).Nonempty := ⟨(A.ι ≫ p) ⟨a, ha⟩, ⟨a, ha⟩, rfl⟩
  let e : W.PartialIso X :=
    { source := A
      dense_source := A.isOpen.dense ⟨a, ha⟩
      target := R
      dense_target := R.isOpen.dense hR
      iso := Scheme.Hom.isoOpensRange (A.ι ≫ p) }
  have he : e.toRationalMap = p.toRationalMap := by
    rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
    refine ⟨A, A.isOpen.dense ⟨a, ha⟩, le_rfl, le_top, ?_⟩
    change W.homOfLE le_rfl ≫ (Scheme.Hom.isoOpensRange (A.ι ≫ p)).hom ≫
        (A.ι ≫ p).opensRange.ι = W.homOfLE (le_top : A ≤ ⊤) ≫ W.topIso.hom ≫ p
    rw [Scheme.Hom.isoOpensRange_hom_ι, Scheme.topIso_hom, Scheme.homOfLE_ι_assoc,
      Scheme.homOfLE_ι_assoc]
  refine ⟨e.symm.toRationalMap, ⟨e, he, rfl⟩, ?_⟩
  intro Y q B hB h l hl₁ hl₂
  have hRle : R ≤ B := by
    rintro _ ⟨x, rfl⟩
    rw [← hl₁]
    exact (l x).2
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨R, R.isOpen.dense hR, le_rfl, hRle, ?_⟩
  have key : e.iso.inv ≫ l = X.homOfLE hRle := by
    rw [← cancel_mono B.ι, Category.assoc, hl₁, Scheme.homOfLE_ι]
    change (Scheme.Hom.isoOpensRange (A.ι ≫ p)).inv ≫ A.ι ≫ p = (A.ι ≫ p).opensRange.ι
    rw [Iso.inv_comp_eq, Scheme.Hom.isoOpensRange_hom_ι]
  change X.homOfLE le_rfl ≫ (e.iso.inv ≫ A.ι) ≫ q = X.homOfLE hRle ≫ h
  rw [Scheme.homOfLE_rfl, Category.id_comp, ← key, Category.assoc, Category.assoc, hl₂]

/-- A birational morphism `r : W ⟶ Γ` onto an irreducible scheme maps some nonempty open
`A ⊆ W` isomorphically onto an open of any given nonempty open subscheme `j : O ⟶ Γ`. -/
private theorem exists_isOpenImmersion_lift {W Γ O : Scheme.{u}} [Nonempty W]
    [IrreducibleSpace Γ] [Nonempty O] {r : W ⟶ Γ} (hr : Mori.IsBirationalMorphism r)
    (j : O ⟶ Γ) [IsOpenImmersion j] :
    ∃ (A : W.Opens) (m : A.toScheme ⟶ O), (A : Set W).Nonempty ∧ IsOpenImmersion m ∧
      m ≫ j = A.ι ≫ r := by
  obtain ⟨W₀, ⟨w, hw⟩, h₀⟩ := hr.exists_isOpenImmersion
  obtain ⟨o⟩ := ‹Nonempty O›
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := nonempty_preirreducible_inter (W₀.ι ≫ r).opensRange.isOpen
    j.opensRange.isOpen ⟨(W₀.ι ≫ r) ⟨w, hw⟩, ⟨w, hw⟩, rfl⟩ ⟨j o, o, rfl⟩
  let A : W.Opens := W₀ ⊓ r ⁻¹ᵁ j.opensRange
  have : IsOpenImmersion (A.ι ≫ r) := by
    rw [← Scheme.homOfLE_ι W (inf_le_left : A ≤ W₀), Category.assoc]
    infer_instance
  let m := IsOpenImmersion.lift j (A.ι ≫ r) (by rintro _ ⟨a, rfl⟩; exact a.2.2)
  have hm : m ≫ j = A.ι ≫ r := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion (m ≫ j) := by rw [hm]; infer_instance
  exact ⟨A, m, ⟨x.1, x.2, hx⟩, .of_comp m j, hm⟩

/-- **A common model of two proper birational models of a variety.** Let `p : W ⟶ X` and
`p₀ : W₀ ⟶ X` be proper birational morphisms of varieties over `k` with rational inverses `h`,
`h₀`. The normalization `W'` of the closure of the graph of `h₀ ∘ p` in `W ×_X W₀` is a normal
variety with proper birational morphisms `a : W' ⟶ W`, `b : W' ⟶ W₀` over `X`, and the rational
inverse `ψ` of `a ≫ p` satisfies `ψ ∘ a = h` and `ψ ∘ b = h₀`. -/
private theorem exists_common_model {k : Type u} [Field k] {X W W₀ : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} (hX : Mori.IsVariety k sX)
    {p : W ⟶ X} {p₀ : W₀ ⟶ X} [IsProper p] [IsProper p₀]
    (hW : Mori.IsVariety k (p ≫ sX)) (hW₀ : Mori.IsVariety k (p₀ ≫ sX))
    {h : X.RationalMap W} {h₀ : X.RationalMap W₀}
    (H : Mori.RationalMap.IsInverse (X := W) p.toRationalMap h)
    (H₀ : Mori.RationalMap.IsInverse (X := W₀) p₀.toRationalMap h₀) :
    ∃ (W' : Scheme.{u}) (a : W' ⟶ W) (b : W' ⟶ W₀) (ψ : X.RationalMap W'),
      Mori.IsNormalVariety k (a ≫ p ≫ sX) ∧ IsProper a ∧ IsProper b ∧
      Mori.IsBirationalMorphism a ∧ Mori.IsBirationalMorphism b ∧ a ≫ p = b ≫ p₀ ∧
      Mori.RationalMap.IsInverse (X := W') (a ≫ p).toRationalMap ψ ∧
      ψ.compHom a = h ∧ ψ.compHom b = h₀ := by
  classical
  haveI : AlgebraicGeometry.IsVariety k sX := hX
  haveI : AlgebraicGeometry.IsVariety k (p ≫ sX) := hW
  haveI : AlgebraicGeometry.IsVariety k (p₀ ≫ sX) := hW₀
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsIntegral W := hW.toIsIntegral
  haveI : IsIntegral W₀ := hW₀.toIsIntegral
  haveI : IsSeparated sX := hX.toIsSeparated
  haveI : X.IsSeparated := scheme_isSeparated (sX := sX) inferInstance
  haveI : LocallyOfFiniteType sX := hX.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : QuasiCompact sX := hX.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := ⟨⟩
  obtain ⟨e, he, rfl⟩ := H
  obtain ⟨e₀, he₀, rfl⟩ := H₀
  have key := partialIso_key e he
  have key₀ := partialIso_key e₀ he₀
  let R : X.Opens := e.target ⊓ e₀.target
  have hRd : Dense (R : Set X) :=
    e.dense_target.inter_of_isOpen_left e₀.dense_target e.target.isOpen
  have hRne : (R : Set X).Nonempty := hRd.nonempty
  haveI : Nonempty R := hRne.to_subtype
  let t : R.toScheme ⟶ W := X.homOfLE (inf_le_left : R ≤ e.target) ≫ e.iso.inv ≫ e.source.ι
  let t₀ : R.toScheme ⟶ W₀ :=
    X.homOfLE (inf_le_right : R ≤ e₀.target) ≫ e₀.iso.inv ≫ e₀.source.ι
  have ht : t ≫ p = R.ι := by
    simp only [t, Category.assoc]
    rw [← key, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]
  have ht₀ : t₀ ≫ p₀ = R.ι := by
    simp only [t₀, Category.assoc]
    rw [← key₀, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]
  haveI : IsOpenImmersion t := by simp only [t]; infer_instance
  haveI : IsOpenImmersion t₀ := by simp only [t₀]; infer_instance
  let s : R.toScheme ⟶ pullback p p₀ := pullback.lift t t₀ (ht.trans ht₀.symm)
  have : IsImmersion s := by
    have : IsImmersion (s ≫ pullback.fst p p₀) := by
      rw [pullback.lift_fst]; infer_instance
    exact IsImmersion.of_comp s (pullback.fst _ _)
  have : TopologicalSpace.NoetherianSpace R := TopologicalSpace.NoetherianSpace.set (R : Set X)
  have : QuasiCompact s := quasiCompact_of_noetherianSpace_source s
  have : IsOpenImmersion s.toImage := isOpenImmersion_toImage s (.inl inferInstance)
  let g₁ : s.image ⟶ W := s.imageι ≫ pullback.fst p p₀
  let g₂ : s.image ⟶ W₀ := s.imageι ≫ pullback.snd p p₀
  let sΓ : s.image ⟶ Spec (.of k) := g₁ ≫ p ≫ sX
  have hΓ : AlgebraicGeometry.IsVariety k sΓ := by
    simpa only [sΓ, g₁, Category.assoc] using
      Scheme.Hom.isVariety_image k s (pullback.fst p p₀ ≫ p ≫ sX)
  have hg₁ : IsProper g₁ := by dsimp only [g₁]; infer_instance
  have hg₂ : IsProper g₂ := by dsimp only [g₂]; infer_instance
  have hcomm : g₁ ≫ p = g₂ ≫ p₀ := by
    simp only [g₁, g₂, Category.assoc, pullback.condition]
  obtain ⟨W', ν, hν, hνfin, hνb, -, -, -⟩ := MMP.exists_normalization_of_isVariety sΓ hΓ
  haveI : IsIntegral s.image := hΓ.toIsIntegral
  haveI : IsIntegral W' := hν.1.toIsIntegral
  haveI : IsFinite ν := hνfin
  haveI : IsProper ν := inferInstance
  obtain ⟨A, m, hA, hm, hmj⟩ := exists_isOpenImmersion_lift hνb s.toImage
  haveI : Nonempty A := hA.to_subtype
  have hmt : m ≫ t = A.ι ≫ ν ≫ g₁ := by
    calc m ≫ t = m ≫ s.toImage ≫ s.imageι ≫ pullback.fst p p₀ := by
          rw [Scheme.Hom.toImage_imageι_assoc, pullback.lift_fst]
      _ = (m ≫ s.toImage) ≫ g₁ := by simp only [g₁, Category.assoc]
      _ = A.ι ≫ ν ≫ g₁ := by rw [hmj, Category.assoc]
  have hmt₀ : m ≫ t₀ = A.ι ≫ ν ≫ g₂ := by
    calc m ≫ t₀ = m ≫ s.toImage ≫ s.imageι ≫ pullback.snd p p₀ := by
          rw [Scheme.Hom.toImage_imageι_assoc, pullback.lift_snd]
      _ = (m ≫ s.toImage) ≫ g₂ := by simp only [g₂, Category.assoc]
      _ = A.ι ≫ ν ≫ g₂ := by rw [hmj, Category.assoc]
  haveI : IsOpenImmersion (A.ι ≫ ν ≫ g₁) := by rw [← hmt]; infer_instance
  haveI : IsOpenImmersion (A.ι ≫ ν ≫ g₂) := by rw [← hmt₀]; infer_instance
  have hmp : A.ι ≫ (ν ≫ g₁) ≫ p = m ≫ R.ι := by
    have e1 : A.ι ≫ (ν ≫ g₁) ≫ p = (A.ι ≫ ν ≫ g₁) ≫ p := by simp only [Category.assoc]
    rw [e1, ← hmt, Category.assoc, ht]
  haveI : IsOpenImmersion (A.ι ≫ (ν ≫ g₁) ≫ p) := by rw [hmp]; infer_instance
  obtain ⟨ψ, hψ, hψq⟩ := exists_isInverse_of_isOpenImmersion ((ν ≫ g₁) ≫ p) A hA
  refine ⟨W', ν ≫ g₁, ν ≫ g₂, ψ, ?_, inferInstance, inferInstance,
    Mori.IsBirationalMorphism.of_isOpenImmersion_comp A.ι (ν ≫ g₁),
    Mori.IsBirationalMorphism.of_isOpenImmersion_comp A.ι (ν ≫ g₂),
    (Category.assoc _ _ _).trans ((congrArg (ν ≫ ·) hcomm).trans (Category.assoc _ _ _).symm),
    hψ, ?_, ?_⟩
  · rw [Category.assoc]; exact hν
  · refine hψq (ν ≫ g₁) e.target e.dense_target (e.iso.inv ≫ e.source.ι)
      (m ≫ X.homOfLE (inf_le_left : R ≤ e.target)) ?_ ?_
    · rw [Category.assoc, Scheme.homOfLE_ι, hmp]
    · rw [← hmt]; simp only [t, Category.assoc]
  · refine hψq (ν ≫ g₂) e₀.target e₀.dense_target (e₀.iso.inv ≫ e₀.source.ι)
      (m ≫ X.homOfLE (inf_le_right : R ≤ e₀.target)) ?_ ?_
    · rw [Category.assoc, Scheme.homOfLE_ι, hmp]
    · rw [← hmt₀]; simp only [t₀, Category.assoc]

/-- A morphism out of a reduced scheme into a separated one is determined by its composite with the
inverse `h'` of a birational morphism `p'`. -/
private theorem eq_of_compHom_eq {X W' Y : Scheme.{u}} [IsReduced X] [IsReduced W']
    [Y.IsSeparated] {p' : W' ⟶ X} {h' : X.RationalMap W'}
    (H : Mori.RationalMap.IsInverse (X := W') p'.toRationalMap h')
    {φ₁ φ₂ : W' ⟶ Y} (h : h'.compHom φ₁ = h'.compHom φ₂) : φ₁ = φ₂ := by
  obtain ⟨e, -, rfl⟩ := H
  rw [Scheme.PartialIso.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at h
  obtain ⟨V, hV, hV1, hV2, heq⟩ := h
  simp only [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.compHom_hom,
    Category.assoc] at heq
  have h1 : e.iso.inv ≫ e.source.ι ≫ φ₁ = e.iso.inv ≫ e.source.ι ≫ φ₂ := by
    haveI : IsDominant (X.homOfLE (show V ≤ e.target from hV1)) :=
      AlgebraicGeometry.Opens.isDominant_homOfLE hV hV1
    refine ext_of_isDominant (X.homOfLE (show V ≤ e.target from hV1)) ?_
    exact heq
  have h2 : e.source.ι ≫ φ₁ = e.source.ι ≫ φ₂ := (cancel_epi _).1 h1
  haveI : IsDominant e.source.ι := AlgebraicGeometry.Opens.isDominant_ι e.dense_source
  exact ext_of_isDominant e.source.ι h2

private theorem compHom_comp_eq {X Y Z T : Scheme.{u}} (h : X.RationalMap Y) (a : Y ⟶ Z)
    (p : Z ⟶ T) : (h.compHom a).compHom p = h.compHom (a ≫ p) := by
  obtain ⟨f, rfl⟩ := h.exists_rep
  rw [← Scheme.RationalMap.compHom_toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  rfl

/-- A contraction is dominant: `𝒪_Z ⟶ q_* 𝒪_W` being an isomorphism forces `q` to be
surjective. -/
private theorem isDominant_of_isContraction {k : Type u} [Field k] {Z W : Scheme.{u}}
    {sZ : Z ⟶ Spec (.of k)} {sW : W ⟶ Spec (.of k)} {q : W ⟶ Z}
    (hc : IsContraction k sZ sW q) : IsDominant q := by
  haveI := hc.isProper
  haveI : IsIntegral Z := hc.isVariety_target.toIsIntegral
  have hcl : IsClosed (Set.range q) := q.isClosedMap.isClosed_range
  have hsurj : Set.range q = Set.univ := by
    by_contra hne
    obtain ⟨z, hz⟩ : ∃ z, z ∉ Set.range q := by
      by_contra h
      exact hne (Set.eq_univ_of_forall fun z => by_contra fun hz => h ⟨z, hz⟩)
    let U : Z.Opens := ⟨(Set.range q)ᶜ, hcl.isOpen_compl⟩
    have hbot : q ⁻¹ᵁ U = ⊥ := by
      refine TopologicalSpace.Opens.ext (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · exact absurd ⟨x, rfl⟩ (show q x ∈ (Set.range q)ᶜ from hx)
      · exact hx.elim
    haveI : Nonempty U := ⟨⟨z, hz⟩⟩
    haveI : IsDomain Γ(Z, U) := IsIntegral.component_integral U
    haveI := hc.isIso_app U
    haveI : Subsingleton Γ(W, q ⁻¹ᵁ U) := by rw [hbot]; infer_instance
    have hb := (ConcreteCategory.isIso_iff_bijective (q.app U)).1 (hc.isIso_app U)
    haveI : Subsingleton Γ(Z, U) := hb.1.subsingleton
    exact not_subsingleton Γ(Z, U) ‹_›
  exact ⟨by rw [DenseRange, hsurj]; exact dense_univ⟩

section Divisor

variable {k : Type u} [Field k] {W V U : Scheme.{u}}
  [IsLocallyNoetherian V] [CompactSpace V] [IsNormal V]
  [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]

private theorem rLE_symm {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B : RDivisor X} (h : RDivisor.RLinearlyEquivalentOver π A B) :
    RDivisor.RLinearlyEquivalentOver π B A := by
  obtain ⟨k, l, r, φ, s, L, hL, h⟩ := h
  refine ⟨k, l, fun i => -r i, φ, fun j => -s j, L, hL, ?_⟩
  rw [← neg_sub, h]
  simp only [neg_smul, Finset.sum_neg_distrib, neg_add_rev]
  abel

private theorem rLE_congr {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B A' B' : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (e : A' - B' = A - B) :
    RDivisor.RLinearlyEquivalentOver π A' B' := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  exact ⟨k, l, r, φ, s, L, hL, by rwa [e]⟩

private theorem rLE_trans {X U : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X]
    {π : X ⟶ U} {A B C : RDivisor X}
    (h1 : RDivisor.RLinearlyEquivalentOver π A B) (h2 : RDivisor.RLinearlyEquivalentOver π B C) :
    RDivisor.RLinearlyEquivalentOver π A C := by
  obtain ⟨k, l, r, φ, s, L, hL, h1⟩ := h1
  obtain ⟨k', l', r', φ', s', L', hL', h2⟩ := h2
  refine ⟨k + k', l + l', Fin.append r r', Fin.append φ φ', Fin.append s s', Fin.append L L',
    fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [← sub_add_sub_cancel A B C, h1, h2]
    abel

private theorem isCartierCombination_of_rLE {X U : Scheme.{u}} [IsLocallyNoetherian X]
    [CompactSpace X] [IsNormal X] {π : X ⟶ U} {A B : RDivisor X}
    (h : RDivisor.RLinearlyEquivalentOver π A B) (hB : IsCartierCombination B) :
    IsCartierCombination A := by
  obtain ⟨k, l, r, φ, s, L, hL, hAB⟩ := h
  obtain ⟨m, r', L', hL', hB⟩ := hB
  refine ⟨m + (k + l), Fin.append r' (Fin.append r s),
    Fin.append L' (Fin.append (fun i => principalDivisor (φ i)) L), fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL' j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa using Divisor.isCartier_principalDivisor (φ i)
      · simpa using (hL i).1
  · have : A = B + (A - B) := by abel
    rw [this, hAB, hB, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, toRDivisor_eq_mapCoeffs]

private theorem isCartierCombination_sub {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : RDivisor X} (h : IsCartierCombination D) (h' : IsCartierCombination D') :
    IsCartierCombination (D - D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r (-r'), Fin.append L L', fun j => ?_, ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa using hL j
    · simpa using hL' j
  · rw [Fin.sum_univ_add]
    simp [sub_eq_add_neg, Finset.sum_neg_distrib, neg_smul]

private theorem isCartierCombination_of_isRCartierPullback {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination D := by
  obtain ⟨m, r, L, L', hL, hD, -, -⟩ := h
  exact ⟨m, r, L, hL, by rw [hD]; simp only [toRDivisor_eq_mapCoeffs]⟩

private theorem isCartierCombination_of_isRCartierPullback' {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, -, hpb, rfl⟩ := h
  exact ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j), rfl⟩

private theorem isRCartier_of_isCartierCombination {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {D : RDivisor X} (h : IsCartierCombination D) :
    MMP.Fourfold.RDivisor.IsRCartier D := by
  obtain ⟨m, r, L, hL, hD⟩ := h
  have hD' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hD
  exact ⟨m, r, L, hL, fun Γ => by rw [hD', MMP.Fourfold.coeff_sum_smul_toRDivisor]⟩

private theorem transformDivisor_nonneg {k : Type u} [Field k] {W Y : Scheme.{u}}
    {sY : Y ⟶ Spec (.of k)} [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian W] [CompactSpace W] [IsNormal W]
    (hY : IsNormalVariety k sY) {q : W ⟶ Y} [IsProper q] (hW : IsNormalVariety k (q ≫ sY))
    (hq : IsBirationalMorphism q) {E : RDivisor W} (hE : 0 ≤ E) :
    0 ≤ RationalMap.transformDivisor (X := W) q.toRationalMap E := by
  rw [Finsupp.le_def]
  intro P
  obtain ⟨E', -, -, htr⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply
    hY hW hq P
  rw [htr]
  exact (Finsupp.le_def.1 hE) E'

private theorem isNumericallyTrivialOver_of_rLE {sW : W ⟶ Spec (.of k)} [QuasiCompact sW]
    {b : W ⟶ V} {π₀ : V ⟶ U} {N : RDivisor W}
    (hN : RDivisor.RLinearlyEquivalentOver (b ≫ π₀) N 0) :
    IsNumericallyTrivialOver k sW b N := by
  have hnum := RDivisor.RLinearlyEquivalentOver.isWeilNumericallyEquivalentOver (k := k)
    (sX := sW) hN
  have h : IsNumericallyTrivialOver k sW (b ≫ π₀) (N - 0) := hnum
  rw [sub_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, fun Γ hΓ => h3 Γ (fun x hx => by
    change π₀ (b x) = π₀ (b Γ.point)
    rw [hΓ x hx])⟩

/-- A member of the real linear system of a pull-back along a proper birational morphism is the
pull-back of a member of the real linear system downstairs. -/
private theorem exists_isRCartierPullback_of_mem_realLinearSystemOver
    {sV : V ⟶ Spec (.of k)} (hV : IsNormalVariety k sV) {b : W ⟶ V} [IsProper b]
    (hW : IsNormalVariety k (b ≫ sV)) (hb : IsBirationalMorphism b) {π₀ : V ⟶ U}
    {B : RDivisor V} {B' C' : RDivisor W} (hB : IsRCartierPullback b B B')
    (hC : C' ∈ RDivisor.realLinearSystemOver (b ≫ π₀) B') :
    ∃ C : RDivisor V, C ∈ RDivisor.realLinearSystemOver π₀ B ∧ IsRCartierPullback b C C' := by
  classical
  haveI : IsIntegral V := hV.1.toIsIntegral
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsDominant b := hb.isDominant
  haveI : QuasiCompact (b ≫ sV) := hW.1.toQuasiCompact
  obtain ⟨hC0, hCl⟩ := hC
  have hpush := RDivisor.RLinearlyEquivalentOver.transformDivisor hV hW hb hCl
  rw [transformDivisor_of_isRCartierPullback hV hW hb hB] at hpush
  have hC0' : 0 ≤ RationalMap.transformDivisor (X := W) b.toRationalMap C' :=
    transformDivisor_nonneg hV hW hb hC0
  have hCc := isCartierCombination_of_rLE hpush (isCartierCombination_of_isRCartierPullback hB)
  obtain ⟨G', hG', -⟩ := existsUnique_isRCartierPullback b hCc
  have hGG' := RDivisor.RLinearlyEquivalentOver.pullback hpush hG' hB
  have hN : RDivisor.RLinearlyEquivalentOver (b ≫ π₀) (C' - G') 0 :=
    rLE_congr (rLE_trans hCl (rLE_symm hGG')) (by rw [sub_zero])
  have hnt := isNumericallyTrivialOver_of_rLE (sW := b ≫ sV) hN
  have hpush0 : RationalMap.transformDivisor (X := W) b.toRationalMap (C' - G') = 0 := by
    rw [map_sub, transformDivisor_of_isRCartierPullback hV hW hb hG', sub_self]
  have hN0 := IsNumericallyTrivialOver.eq_zero_of_transformDivisor_eq_zero (sW := b ≫ sV) hV hW
    rfl hb hnt hpush0
  have : C' = G' := sub_eq_zero.1 hN0
  exact ⟨_, ⟨hC0', hpush⟩, this ▸ hG'⟩

/-- **Fixed parts pull back.** If `E₀` lies below every member of `|B/U|_ℝ` and `B ∼_{ℝ,U} F + E₀`,
then the pull-back `E'` of `E₀` along a proper birational morphism `b` lies below every member of
`|b^*B/U|_ℝ` and `b^*B ∼_{ℝ,U} b^*F + E'`. -/
private theorem fixed_part_pullback
    {sV : V ⟶ Spec (.of k)} (hV : IsNormalVariety k sV) {b : W ⟶ V} [IsProper b]
    (hW : IsNormalVariety k (b ≫ sV)) (hb : IsBirationalMorphism b) {π₀ : V ⟶ U}
    {B F E₀ : RDivisor V} {B' F' E' : RDivisor W}
    (hB : IsRCartierPullback b B B') (hF : IsRCartierPullback b F F')
    (hE : IsRCartierPullback b E₀ E') (hE₀ : 0 ≤ E₀)
    (hlin : RDivisor.RLinearlyEquivalentOver π₀ B (F + E₀))
    (hfix : ∀ C ∈ RDivisor.realLinearSystemOver π₀ B, E₀ ≤ C) :
    0 ≤ E' ∧ RDivisor.RLinearlyEquivalentOver (b ≫ π₀) B' (F' + E') ∧
      ∀ C' ∈ RDivisor.realLinearSystemOver (b ≫ π₀) B', E' ≤ C' := by
  classical
  haveI : IsIntegral V := hV.1.toIsIntegral
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsDominant b := hb.isDominant
  have hE₀c := isCartierCombination_of_isRCartierPullback hE
  refine ⟨(MMP.Fourfold.isEffective_of_isRCartierPullback b
    (isRCartier_of_isCartierCombination hE₀c) hE₀).2 E' hE,
    RDivisor.RLinearlyEquivalentOver.pullback hlin hB (MMP.Fourfold.isRCartierPullback_add hF hE),
    fun C' hC' => ?_⟩
  obtain ⟨C, hC, hCp⟩ := exists_isRCartierPullback_of_mem_realLinearSystemOver hV hW hb hB hC'
  have hle := hfix C hC
  have hCc := isCartierCombination_of_isRCartierPullback hCp
  have hdc := isCartierCombination_sub hCc hE₀c
  obtain ⟨G'', hG'', -⟩ := existsUnique_isRCartierPullback b hdc
  have hG0 : 0 ≤ G'' :=
    (MMP.Fourfold.isEffective_of_isRCartierPullback b (isRCartier_of_isCartierCombination hdc)
      (sub_nonneg.2 hle)).2 G'' hG''
  have h2 := MMP.Fourfold.isRCartierPullback_add hE hG''
  rw [add_sub_cancel] at h2
  have := IsRCartierPullback.eq b hCp h2
  rw [this]
  exact le_add_of_nonneg_right hG0

/-- **Fixed parts push forward.** If `E'` lies below every member of `|a^*B/U|_ℝ` and
`a^*B ∼_{ℝ,U} a^*F + E'`, then `a_*E'` lies below every member of `|B/U|_ℝ` and
`B ∼_{ℝ,U} F + a_*E'`. -/
private theorem fixed_part_pushforward
    {sV : V ⟶ Spec (.of k)} (hV : IsNormalVariety k sV) {a : W ⟶ V} [IsProper a]
    (hW : IsNormalVariety k (a ≫ sV)) (ha : IsBirationalMorphism a) {π₀ : V ⟶ U}
    {B F : RDivisor V} {B' F' E' : RDivisor W}
    (hB : IsRCartierPullback a B B') (hF : IsRCartierPullback a F F')
    (hE' : 0 ≤ E') (hlin : RDivisor.RLinearlyEquivalentOver (a ≫ π₀) B' (F' + E'))
    (hfix : ∀ C' ∈ RDivisor.realLinearSystemOver (a ≫ π₀) B', E' ≤ C') :
    0 ≤ RationalMap.transformDivisor (X := W) a.toRationalMap E' ∧
      RDivisor.RLinearlyEquivalentOver π₀ B
        (F + RationalMap.transformDivisor (X := W) a.toRationalMap E') ∧
      ∀ C ∈ RDivisor.realLinearSystemOver π₀ B,
        RationalMap.transformDivisor (X := W) a.toRationalMap E' ≤ C := by
  classical
  haveI : IsIntegral V := hV.1.toIsIntegral
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsDominant a := ha.isDominant
  refine ⟨transformDivisor_nonneg hV hW ha hE', ?_, fun C hC => ?_⟩
  · have h := RDivisor.RLinearlyEquivalentOver.transformDivisor hV hW ha hlin
    rwa [map_add, transformDivisor_of_isRCartierPullback hV hW ha hB,
      transformDivisor_of_isRCartierPullback hV hW ha hF] at h
  · obtain ⟨hC0, hCl⟩ := hC
    have hCc := isCartierCombination_of_rLE hCl (isCartierCombination_of_isRCartierPullback hB)
    obtain ⟨G', hG', -⟩ := existsUnique_isRCartierPullback a hCc
    have hG0 : 0 ≤ G' :=
      (MMP.Fourfold.isEffective_of_isRCartierPullback a (isRCartier_of_isCartierCombination hCc)
        hC0).2 G' hG'
    have hG'B := RDivisor.RLinearlyEquivalentOver.pullback hCl hG' hB
    have hle := hfix G' ⟨hG0, hG'B⟩
    have h1 : 0 ≤ RationalMap.transformDivisor (X := W) a.toRationalMap (G' - E') :=
      transformDivisor_nonneg hV hW ha (sub_nonneg.2 hle)
    rw [map_sub, transformDivisor_of_isRCartierPullback hV hW ha hG'] at h1
    exact sub_nonneg.1 h1

end Divisor

/-- The inverse of a birational morphism `p` composed with `p` is the identity rational map. -/
private theorem compHom_eq_id {X W : Scheme.{u}} [IsReduced W] [X.IsSeparated]
    {p : W ⟶ X} {h : X.RationalMap W}
    (H : Mori.RationalMap.IsInverse (X := W) p.toRationalMap h) :
    h.compHom p = Scheme.Hom.toRationalMap (𝟙 X) := by
  obtain ⟨e, he, rfl⟩ := H
  have key := partialIso_key e he
  rw [Scheme.PartialIso.toRationalMap, ← Scheme.RationalMap.compHom_toRationalMap]
  change _ = (Scheme.Hom.toPartialMap (𝟙 X)).toRationalMap
  rw [Scheme.PartialMap.toRationalMap_eq_iff]
  refine ⟨e.target, e.dense_target, le_rfl, le_top, ?_⟩
  change X.homOfLE le_rfl ≫ (e.iso.inv ≫ e.source.ι) ≫ p = X.homOfLE le_top ≫ (X.topIso.hom ≫ 𝟙 X)
  rw [Scheme.topIso_hom, Category.comp_id, Scheme.homOfLE_ι, Scheme.homOfLE_rfl, Category.id_comp,
    Category.assoc, ← key, Iso.inv_hom_id_assoc]

/-- **One resolution suffices for an ample model, over a base which is only a variety.** Let
`π : X ⟶ U` be a projective morphism of varieties over `k` with `X` normal, `D` an `ℝ`-Cartier
divisor on `X`, `g : X ⤏ Z` a rational map over `U` to a normal variety `Z` with `π_Z : Z ⟶ U`
projective, and `H` an `ℝ`-divisor on `Z` ample over `U`. If for one projective birational
morphism `p₀ : W₀ ⟶ X` from a normal variety, with `q₀ = g ∘ p₀` a contraction over `U`, there is
`E₀ ≥ 0` with `p₀^* D ∼_{ℝ,U} q₀^* H + E₀` lying below every member of `|p₀^* D/U|_ℝ`, then
`(g, H)` is an ample model of `D` over `U`. -/
private theorem isAmpleModel_of_resolution {k : Type u} [Field k] {X Z U W₀ : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    [IsLocallyNoetherian W₀] [CompactSpace W₀] [IsNormal W₀]
    {sX : X ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    (hX : Mori.IsVariety k sX) (hU : Mori.IsVariety k sU)
    {π : X ⟶ U} {πZ : Z ⟶ U} (hπp : IsGrothendieckProjective π)
    {g : X.RationalMap Z} {D : RDivisor X} {H : RDivisor Z}
    (hD : IsCartierCombination D) (hZ : IsNormalVariety k sZ)
    (hπZ : IsGrothendieckProjective πZ) (hg : Flips.RationalMap.IsOver π πZ g)
    (hgk : Flips.RationalMap.IsOver sX sZ g) (hH : IsRelativelyAmple πZ H)
    {p₀ : W₀ ⟶ X} {q₀ : W₀ ⟶ Z} (hW₀ : IsNormalVariety k (p₀ ≫ sX))
    (hp₀ : IsGrothendieckProjective p₀) (hp₀b : IsBirationalMorphism p₀)
    (hq₀ : ∃ h : Scheme.RationalMap X W₀,
      Mori.RationalMap.IsInverse (X := W₀) p₀.toRationalMap h ∧ h.compHom q₀ = g)
    (hq₀π : q₀ ≫ πZ = p₀ ≫ π)
    (hq₀c : IsContraction k sZ (p₀ ≫ sX) q₀)
    {pD qH E₀ : RDivisor W₀} (hpD : IsRCartierPullback p₀ D pD)
    (hqH : IsRCartierPullback q₀ H qH) (hE₀ : 0 ≤ E₀)
    (hlin : RDivisor.RLinearlyEquivalentOver (p₀ ≫ π) pD (qH + E₀))
    (hfix : ∀ C ∈ RDivisor.realLinearSystemOver (p₀ ≫ π) pD, E₀ ≤ C) :
    IsAmpleModel sX sZ π πZ g D H := by
  classical
  haveI : AlgebraicGeometry.IsVariety k sX := hX
  haveI : IsSeparated sX := hX.toIsSeparated
  haveI hXs : X.IsSeparated := scheme_isSeparated (sX := sX) inferInstance
  haveI : IsSeparated sU := hU.toIsSeparated
  haveI hUs : U.IsSeparated := scheme_isSeparated (sX := sU) inferInstance
  haveI : IsSeparated sZ := hZ.1.toIsSeparated
  haveI hZs : Z.IsSeparated := scheme_isSeparated (sX := sZ) inferInstance
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsIntegral Z := hZ.1.toIsIntegral
  haveI : IsIntegral W₀ := hW₀.1.toIsIntegral
  haveI : IsDominant p₀ := hp₀b.isDominant
  haveI : IsProper p₀ := hp₀.isProper
  haveI : IsProper π := hπp.isProper
  haveI : IsProper πZ := hπZ.isProper
  haveI : IsDominant q₀ := isDominant_of_isContraction hq₀c
  obtain ⟨h₀, hinv₀, hh₀⟩ := hq₀
  refine ⟨hD, hZ, hπZ, hg, hgk, hH, ?_⟩
  intro W p q hWn hpp hpb hq
  obtain ⟨h, hinv, hhq⟩ := hq
  haveI : IsIntegral W := hWn.1.toIsIntegral
  haveI : IsDominant p := hpb.isDominant
  haveI : IsProper p := hpp.isProper
  obtain ⟨W', a, b, ψ, hW'n, ha_pr, hb_pr, ha_bir, hb_bir, hab, hψ, hψa, hψb⟩ :=
    exists_common_model hX hWn.1 hW₀.1 hinv hinv₀
  haveI : IsIntegral W' := hW'n.1.toIsIntegral
  haveI : LocallyOfFiniteType (a ≫ p ≫ sX) := hW'n.1.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W' := LocallyOfFiniteType.isLocallyNoetherian (a ≫ p ≫ sX)
  haveI : QuasiCompact (a ≫ p ≫ sX) := hW'n.1.toQuasiCompact
  haveI : CompactSpace W' := QuasiCompact.compactSpace_of_compactSpace (a ≫ p ≫ sX)
  haveI : IsNormal W' := hW'n.2
  haveI : IsDominant a := ha_bir.isDominant
  haveI : IsDominant b := hb_bir.isDominant
  have E3 : a ≫ q = b ≫ q₀ :=
    eq_of_compHom_eq hψ (by
      rw [← compHom_comp_eq, hψa, hhq, ← compHom_comp_eq, hψb, hh₀])
  haveI : IsDominant (a ≫ q) := by rw [E3]; infer_instance
  haveI : IsDominant q := IsDominant.of_comp a q
  have hWa : IsNormalVariety k (a ≫ (p ≫ sX)) := hW'n
  have hWb : IsNormalVariety k (b ≫ (p₀ ≫ sX)) := by
    rw [← Category.assoc, ← hab, Category.assoc]; exact hW'n
  have hcomp : q ≫ sZ = p ≫ sX := by
    refine ext_of_isDominant a ?_
    rw [← Category.assoc, E3, Category.assoc, hq₀c.comp_eq, ← Category.assoc, ← hab,
      Category.assoc]
  have hqπ : q ≫ πZ = p ≫ π := by
    refine ext_of_isDominant a ?_
    rw [← Category.assoc, E3, Category.assoc, hq₀π, ← Category.assoc, ← hab, Category.assoc]
  haveI : IsProper (q ≫ πZ) := by rw [hqπ]; infer_instance
  haveI : IsProper q := IsProper.of_comp q πZ
  have hia := MMP.Resolution.Bridges.isIso_app_and_isConnected_of_isBirationalMorphism
    (a ≫ (p ≫ sX)) (p ≫ sX) hWa.1 hWn a ha_bir
  have hib := MMP.Resolution.Bridges.isIso_app_and_isConnected_of_isBirationalMorphism
    (b ≫ (p₀ ≫ sX)) (p₀ ≫ sX) hWb.1 hW₀ b hb_bir
  have hcontr : IsContraction k sZ (p ≫ sX) q := by
    refine ⟨hZ.1, hWn.1, hcomp, inferInstance, fun V => ?_⟩
    have i1 : IsIso (q₀.app V) := hq₀c.isIso_app V
    have i2 : IsIso (b.app (q₀ ⁻¹ᵁ V)) := hib.1 _
    have i3 : IsIso (a.app (q ⁻¹ᵁ V)) := hia.1 _
    have h1 : IsIso ((a ≫ q).app V) := by
      rw [E3, Scheme.Hom.comp_app]
      exact @IsIso.comp_isIso _ _ _ _ _ (q₀.app V) (b.app (q₀ ⁻¹ᵁ V)) i1 i2
    rw [Scheme.Hom.comp_app] at h1
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (q.app V) (a.app (q ⁻¹ᵁ V)) i3 h1
  refine ⟨hcontr, ?_⟩
  intro _ _ _ pDW qHW hpDW hqHW
  have hE₀c : IsCartierCombination E₀ := by
    have h1 : RDivisor.RLinearlyEquivalentOver (p₀ ≫ π) E₀ (pD - qH) :=
      rLE_congr (rLE_symm hlin) (by abel)
    exact isCartierCombination_of_rLE h1 (isCartierCombination_sub
      (isCartierCombination_of_isRCartierPullback' hpD)
      (isCartierCombination_of_isRCartierPullback' hqH))
  obtain ⟨pD', hpD', -⟩ := existsUnique_isRCartierPullback (b ≫ p₀) hD
  obtain ⟨qH', hqH', -⟩ := existsUnique_isRCartierPullback (b ≫ q₀)
    (isCartierCombination_of_isRCartierPullback hqH)
  obtain ⟨E', hE', -⟩ := existsUnique_isRCartierPullback b hE₀c
  have hpD'b : IsRCartierPullback b pD pD' := (IsRCartierPullback.comp_iff hpD).1 hpD'
  have hqH'b : IsRCartierPullback b qH qH' := (IsRCartierPullback.comp_iff hqH).1 hqH'
  have hpD'a : IsRCartierPullback a pDW pD' :=
    (IsRCartierPullback.comp_iff hpDW).1 (by rw [hab]; exact hpD')
  have hqH'a : IsRCartierPullback a qHW qH' :=
    (IsRCartierPullback.comp_iff hqHW).1 (by rw [E3]; exact hqH')
  obtain ⟨hE'0, hlin', hfix'⟩ :=
    fixed_part_pullback (sV := p₀ ≫ sX) hW₀ hWb hb_bir hpD'b hqH'b hE' hE₀ hlin hfix
  have hbase : a ≫ (p ≫ π) = b ≫ (p₀ ≫ π) := by
    rw [← Category.assoc, ← Category.assoc, hab]
  rw [← hbase] at hlin' hfix'
  obtain ⟨h1, h2, h3⟩ :=
    fixed_part_pushforward (sV := p ≫ sX) hWn hWa ha_bir hpD'a hqH'a hE'0 hlin' hfix'
  exact ⟨_, h1, h2, h3⟩

/-- **A semiample model gives the ample model** (BCHM Lemma 3.6.6(3)). Let `U` be a
quasi-projective variety, `π : X ⟶ U` a dominant morphism of `k`-varieties, `(X, Δ)` a log pair
with canonical divisor `K`, and `φ : X ⤏ Y` a `(K + Δ)`-non-positive birational contraction over
`U` (with `π_Y : Y ⟶ U`) onto a normal variety `Y`. Let `h : Y ⟶ Z` be a contraction onto a
normal variety `Z` with `π_Z : Z ⟶ U` projective and `h ≫ π_Z = π_Y`, and `H` an `ℝ`-divisor on
`Z` ample over `U` whose pull-back `H_Y = h^* H` satisfies `φ_* (K + Δ) ∼_ℝ H_Y`. Then `h ∘ φ`,
together with `H`, is an ample model of `K + Δ` over `U`. -/
@[mmp "lem_bmn_semiample_model_ample"]
public theorem IsNonPositive.isAmpleModel_compHom {k : Type u} [Field k] [PerfectField k]
    {X Y Z U : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
    {sZ : Z ⟶ Spec (.of k)} {sU : U ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian Y] [CompactSpace Y] [IsNormal Y]
    [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z]
    (hU : Mori.IsQuasiProjectiveVariety k sU) {π : X ⟶ U} [IsDominant π] (hπ : π ≫ sU = sX)
    {n : ℕ} {K : Divisor X} (hK : K.IsCanonicalDivisor sX n) {Δ : RDivisor X}
    (hΔ : IsLogPair sX Δ) {πY : Y ⟶ U} {φ : X.RationalMap Y}
    (hφ : IsNonPositive sX sY π πY φ (Divisor.toRDivisor K + Δ))
    {πZ : Z ⟶ U} (hπZ : IsGrothendieckProjective πZ) {h : Y ⟶ Z}
    (hh : Flips.IsContraction k sZ sY h) (hhZ : h ≫ πZ = πY)
    {H : RDivisor Z} (hH : Flips.IsRelativelyAmple πZ H) {HY : RDivisor Y}
    (hHY : IsRCartierPullback h H HY)
    (hlin : RDivisor.RLinearlyEquivalent
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) HY) :
    IsAmpleModel sX sZ π πZ (φ.compHom h) (Divisor.toRDivisor K + Δ) H := by
  classical
  have hbc := hφ.isBirationalContractionOver
  have hπp : IsGrothendieckProjective π := hbc.isGrothendieckProjective
  obtain ⟨hUv, -⟩ := (isQuasiProjectiveVariety_iff k sU).1 hU
  haveI : IsSeparated sU := hUv.toIsSeparated
  haveI hUs : U.IsSeparated := scheme_isSeparated (sX := sU) inferInstance
  have hYv : Mori.IsVariety k sY := hh.isVariety_source
  have hYnv : IsNormalVariety k sY := ⟨hYv, inferInstance⟩
  have hZv : Mori.IsVariety k sZ := hh.isVariety_target
  have hZ : IsNormalVariety k sZ := ⟨hZv, inferInstance⟩
  haveI : IsIntegral Y := hYv.toIsIntegral
  haveI : IsIntegral Z := hZv.toIsIntegral
  obtain ⟨W₀, p₀, q₀, hres, hLN, hNorm, pD, qD', hpD, hqD', hE0, hexc⟩ :=
    hφ.exists_commonResolution
  haveI := hLN
  haveI := hNorm
  have hW₀ := hres.isNormalVariety
  haveI : IsIntegral W₀ := hW₀.1.toIsIntegral
  haveI : QuasiCompact (p₀ ≫ sX) := hW₀.1.toQuasiCompact
  haveI : CompactSpace W₀ := QuasiCompact.compactSpace_of_compactSpace (p₀ ≫ sX)
  have hp₀b := hres.isBirationalMorphism_fst
  have hq₀b := hres.isBirationalMorphism_snd
  haveI : IsDominant p₀ := hp₀b.isDominant
  haveI : IsDominant q₀ := hq₀b.isDominant
  haveI : IsProper q₀ := hres.isGrothendieckProjective_snd.isProper
  haveI : IrreducibleSpace X := by
    have h1 : IsIrreducible (Set.range p₀) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ W₀).image _ p₀.continuous.continuousOn
    have h2 := h1.closure
    have h3 : Dense (Set.range p₀) := ‹IsDominant p₀›.denseRange
    rw [h3.closure_eq] at h2
    exact (irreducibleSpace_def X).2 h2
  haveI : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have hXqp : Mori.IsQuasiProjectiveVariety k sX :=
    Mori.IsQuasiProjectiveVariety.of_isGrothendieckProjective hU hπp hπ
  obtain ⟨hXv, -⟩ := (isQuasiProjectiveVariety_iff k sX).1 hXqp
  haveI : IsSeparated sX := hXv.toIsSeparated
  haveI hXs : X.IsSeparated := scheme_isSeparated (sX := sX) inferInstance
  haveI : IsDominant h := isDominant_of_isContraction hh
  have hW₀' : IsNormalVariety k (q₀ ≫ sY) := by
    rw [hres.comp_eq_comp]; exact hW₀
  have hq₀iso := (MMP.Resolution.Bridges.isIso_app_and_isConnected_of_isBirationalMorphism
    (q₀ ≫ sY) sY hW₀'.1 hYnv q₀ hq₀b).1
  have hcontr : IsContraction k sZ (p₀ ≫ sX) (q₀ ≫ h) := by
    refine ⟨hh.isVariety_target, hW₀.1, ?_, ?_, fun V => ?_⟩
    · rw [Category.assoc, hh.comp_eq, hres.comp_eq_comp]
    · haveI := hh.isProper
      infer_instance
    · have i1 : IsIso (h.app V) := hh.isIso_app V
      have i2 : IsIso (q₀.app (h ⁻¹ᵁ V)) := hq₀iso _
      rw [Scheme.Hom.comp_app]
      exact @IsIso.comp_isIso _ _ _ _ _ (h.app V) (q₀.app (h ⁻¹ᵁ V)) i1 i2
  have hbase : p₀ ≫ π = q₀ ≫ πY :=
    IsCommonResolution.comp_eq_comp_of_isOver hres hbc.isOver
  obtain ⟨G'', hG'', -⟩ := existsUnique_isRCartierPullback q₀
    (isCartierCombination_of_isRCartierPullback' hHY)
  have hqH : IsRCartierPullback (q₀ ≫ h) H G'' := (IsRCartierPullback.comp_iff hHY).2 hG''
  have hDG : RDivisor.RLinearlyEquivalentOver πY
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Δ)) HY := by
    obtain ⟨m, r, ψ, hψ⟩ := hlin
    exact ⟨m, 0, r, ψ, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, by simpa using hψ⟩
  have hpush : RDivisor.RLinearlyEquivalentOver (q₀ ≫ πY) qD' G'' :=
    RDivisor.RLinearlyEquivalentOver.pullback hDG hqD' hG''
  have hlinW : RDivisor.RLinearlyEquivalentOver (p₀ ≫ π) pD (G'' + (pD - qD')) := by
    rw [hbase]
    exact rLE_congr hpush (by abel)
  have hfix : ∀ C ∈ RDivisor.realLinearSystemOver (p₀ ≫ π) pD, pD - qD' ≤ C := by
    intro C hC
    rw [hbase] at hC
    have hC' : C ∈ RDivisor.realLinearSystemOver (q₀ ≫ πY) (qD' + (pD - qD')) := by
      rw [show qD' + (pD - qD') = pD by abel]; exact hC
    exact RDivisor.le_of_mem_realLinearSystemOver hYnv hW₀' hq₀b πY hqD' hE0
      (fun P hP => hexc P (Finsupp.mem_support_iff.1 hP)) hC'
  obtain ⟨h₀, hinv, hh₀⟩ := hres.exists_isInverse_compHom
  have hq₀ : ∃ h' : Scheme.RationalMap X W₀,
      Mori.RationalMap.IsInverse (X := W₀) p₀.toRationalMap h' ∧
        h'.compHom (q₀ ≫ h) = φ.compHom h :=
    ⟨h₀, hinv, by rw [← compHom_comp_eq, hh₀]⟩
  have hg : Flips.RationalMap.IsOver π πZ (φ.compHom h) := by
    change (φ.compHom h).compHom πZ = π.toRationalMap
    rw [compHom_comp_eq, hhZ]
    exact hbc.isOver
  have hfk : φ.compHom sY = Scheme.Hom.toRationalMap sX := by
    rw [← hh₀, compHom_comp_eq, hres.comp_eq_comp, ← compHom_comp_eq, compHom_eq_id hinv,
      ← Scheme.RationalMap.compHom_toRationalMap]
    simp [Scheme.Hom.toRationalMap]
  have hgk : Flips.RationalMap.IsOver sX sZ (φ.compHom h) := by
    change (φ.compHom h).compHom sZ = Scheme.Hom.toRationalMap sX
    rw [compHom_comp_eq, hh.comp_eq]
    exact hfk
  have hq₀π : (q₀ ≫ h) ≫ πZ = p₀ ≫ π := by rw [Category.assoc, hhZ, hbase]
  exact isAmpleModel_of_resolution hXv hUv hπp
    (isCartierCombination_of_isRCartierPullback hpD) hZ hπZ hg hgk hH hW₀
    hres.isGrothendieckProjective_fst hp₀b hq₀ hq₀π hcontr hpD hqH hE0 hlinW hfix

end MMP.BCHM.RationalMap
