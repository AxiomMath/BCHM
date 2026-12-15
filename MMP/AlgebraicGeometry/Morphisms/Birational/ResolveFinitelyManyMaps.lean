module
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Intersection.ProperCurveDegree
public import MMP.AlgebraicGeometry.MMP.Abundance.Basic
public import MMP.AlgebraicGeometry.Morphisms.SteinFactorization

/-!
# Resolving finitely many rational maps

Let `X` be a variety over a field `k` and `g_i : X ⤏ X_i` (`i ∈ ι`, `ι` finite) rational maps over
`k` to proper `k`-schemes. Then there are a normal variety `W` and a projective birational
morphism `p : W ⟶ X` such that every `g_i ∘ p` is a morphism `q_i : W ⟶ X_i`. One takes the
closure `Γ` of the graph of `(g_i)_i` on a dense open of definition in `X ×_k ∏_i X_i`; its
projection to `X` is proper and birational, and a normal projective Chow modification of it is
the required `p`.

## Main results

* `exists_isNormalVariety_isBirationalMorphism_compHom_eq`: a normal variety `W` and a
  projective birational morphism `p : W ⟶ X` with every `g_i ∘ p` a morphism.

## Implementation notes

In [BCHM] the variety `X` is assumed normal and the `X_i` projective varieties. Neither is needed:
`W` is normal by construction whatever `X` is, and the projection of the graph closure to `X` is
proper as soon as each `X_i` is proper over `k`, which is all the Chow lemma asks for. So `X` is
only a variety and each structure morphism `X_i ⟶ Spec k` only proper; a projective `X_i`
qualifies through `AlgebraicGeometry.IsProjective.isProper`. That `g_i` is a rational map of
`k`-schemes is `Flips.RationalMap.IsOver sX (s_i) g_i`.

The identity `g_i ∘ p = q_i` is stated, as in `Mori.IsCommonResolution`, as `g_i = q_i ∘ p⁻¹`:
there is a rational map `h : X ⤏ W` inverse to `p` with `h` followed by `q_i` equal to `g_i`.
Since `p` is birational the two forms are equivalent, and this one avoids the composition of
rational maps, which is only defined after a dominant one.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace MMP.BCHM.RationalMap

/-- A finite product of proper `k`-schemes: a proper `k`-scheme `Z` with projections `π i` to
the factors `Xi i` such that any family of `k`-morphisms `T ⟶ Xi i` factors through `Z`. -/
private theorem exists_product {k : Type u} [Field k] {ι : Type v} [Finite ι]
    (Xi : ι → Scheme.{u}) (si : ∀ i, Xi i ⟶ Spec (.of k)) (hsi : ∀ i, IsProper (si i)) :
    ∃ (Z : Scheme.{u}) (sZ : Z ⟶ Spec (.of k)) (π : ∀ i, Z ⟶ Xi i),
      IsProper sZ ∧ (∀ i, π i ≫ si i = sZ) ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of k)) (ti : ∀ i, T ⟶ Xi i),
        (∀ i, ti i ≫ si i = t) →
        ∃ F : T ⟶ Z, F ≫ sZ = t ∧ ∀ i, F ≫ π i = ti i := by
  revert Xi
  refine Finite.induction_empty_option (P := fun α => ∀ (Xi : α → Scheme.{u})
    (si : ∀ i, Xi i ⟶ Spec (.of k)), (∀ i, IsProper (si i)) →
    ∃ (Z : Scheme.{u}) (sZ : Z ⟶ Spec (.of k)) (π : ∀ i, Z ⟶ Xi i),
      IsProper sZ ∧ (∀ i, π i ≫ si i = sZ) ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of k)) (ti : ∀ i, T ⟶ Xi i),
        (∀ i, ti i ≫ si i = t) →
        ∃ F : T ⟶ Z, F ≫ sZ = t ∧ ∀ i, F ≫ π i = ti i) ?_ ?_ ?_ ι
  · intro α β e h Xi si hsi
    obtain ⟨Z, sZ, π, hp, hπ, hl⟩ := h (fun a => Xi (e a)) (fun a => si (e a)) (fun a => hsi _)
    have key : ∀ (j j' : β) (hj : j' = j) (f : Z ⟶ Xi j'),
        (f ≫ eqToHom (congrArg Xi hj)) ≫ si j = f ≫ si j' := by
      rintro j j' rfl f
      simp
    refine ⟨Z, sZ, fun j => π (e.symm j) ≫ eqToHom (congrArg Xi (e.apply_symm_apply j)), hp,
      fun j => ?_, fun T t ti hti => ?_⟩
    · rw [key j _ (e.apply_symm_apply j) (π (e.symm j))]
      exact hπ _
    · obtain ⟨F, hF1, hF2⟩ := hl T t (fun a => ti (e a)) (fun a => hti _)
      refine ⟨F, hF1, fun j => ?_⟩
      have key3 : ∀ (j j' : β) (hj : j' = j), ti j' ≫ eqToHom (congrArg Xi hj) = ti j := by
        rintro j j' rfl
        simp
      rw [← Category.assoc, hF2]
      exact key3 _ _ (e.apply_symm_apply j)
  · intro Xi si hsi
    exact ⟨Spec (.of k), 𝟙 _, fun i => PEmpty.elim i, inferInstance, fun i => PEmpty.elim i,
      fun T t ti _ => ⟨t, by simp, fun i => PEmpty.elim i⟩⟩
  · intro α _ h Xi si hsi
    obtain ⟨Z, sZ, π, hp, hπ, hl⟩ := h (fun a => Xi (some a)) (fun a => si (some a))
      (fun a => hsi _)
    haveI := hp
    haveI := hsi none
    refine ⟨Limits.pullback sZ (si none), Limits.pullback.fst sZ (si none) ≫ sZ,
      fun o => Option.rec (Limits.pullback.snd sZ (si none))
        (fun a => Limits.pullback.fst sZ (si none) ≫ π a) o, inferInstance, fun o => ?_,
      fun T t ti hti => ?_⟩
    · cases o with
      | none => exact (Limits.pullback.condition).symm
      | some a => simp [hπ a]
    · obtain ⟨F, hF1, hF2⟩ := hl T t (fun a => ti (some a)) (fun a => hti _)
      refine ⟨Limits.pullback.lift F (ti none) (by rw [hF1, hti]), by simp [hF1], fun o => ?_⟩
      cases o with
      | none => simp
      | some a => simp [hF2 a]

/-- A rational map over `Spec k` is represented by a morphism on a dense open which is a
morphism over `Spec k` on the nose. -/
private theorem exists_rep_isOver {k : Type u} [Field k] {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} (g : X.RationalMap Y)
    (hg : Flips.RationalMap.IsOver sX sY g) :
    ∃ (D : X.Opens) (hD : Dense (D : Set X)) (a : D.toScheme ⟶ Y),
      a ≫ sY = D.ι ≫ sX ∧ (Scheme.PartialMap.mk D hD a).toRationalMap = g := by
  obtain ⟨r, rfl⟩ := g.exists_rep
  rw [Flips.RationalMap.IsOver, ← Scheme.RationalMap.compHom_toRationalMap,
    Scheme.PartialMap.toRationalMap_eq_iff] at hg
  obtain ⟨V, hV, hV1, hV2, heq⟩ := hg
  replace hV1 : V ≤ r.domain := hV1
  refine ⟨V, hV, X.homOfLE hV1 ≫ r.hom, ?_, ?_⟩
  · simp only [Scheme.PartialMap.restrict, Scheme.PartialMap.compHom_hom,
      Scheme.Hom.toPartialMap_hom, Scheme.topIso_hom] at heq
    have h2 : X.homOfLE hV1 ≫ r.hom ≫ sY =
        X.homOfLE (le_top : V ≤ ⊤) ≫ (⊤ : X.Opens).ι ≫ sX := heq
    rw [Scheme.homOfLE_ι_assoc] at h2
    simpa only [Category.assoc] using h2
  · rw [← Scheme.PartialMap.restrict_toRationalMap r V hV hV1]
    rfl

/-- **The closure of the graph.** Let `X` be a variety over `k`, `O ⊆ X` a nonempty open and
`F : O ⟶ Z` a `k`-morphism to a proper `k`-scheme. The scheme-theoretic image `Γ` of
`(F, id) : O ⟶ Z ×_k X` is a variety, proper over `X`, containing `O` as an open subscheme `j`
with `j ≫ p₁ = O ↪ X` and `j ≫ p₂ = F`. -/
private theorem exists_graph {k : Type u} [Field k] {X Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} (hX : Mori.IsVariety k sX)
    [IsProper sZ] (O : X.Opens) (hO : (O : Set X).Nonempty) (F : O.toScheme ⟶ Z)
    (hF : F ≫ sZ = O.ι ≫ sX) :
    ∃ (Γ : Scheme.{u}) (p₁ : Γ ⟶ X) (p₂ : Γ ⟶ Z) (j : O.toScheme ⟶ Γ),
      Mori.IsVariety k (p₁ ≫ sX) ∧ p₂ ≫ sZ = p₁ ≫ sX ∧ IsProper p₁ ∧
      IsOpenImmersion j ∧ j ≫ p₁ = O.ι ∧ j ≫ p₂ = F := by
  haveI := hX
  haveI : IsIntegral X := hX.toIsIntegral
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  haveI : IsNoetherian X := ⟨⟩
  haveI : Nonempty O := hO.to_subtype
  let s : O.toScheme ⟶ Limits.pullback sZ sX := Limits.pullback.lift F O.ι hF
  haveI : IsImmersion s := by
    have : IsImmersion (s ≫ Limits.pullback.snd sZ sX) := by
      rw [Limits.pullback.lift_snd]; infer_instance
    exact IsImmersion.of_comp s (Limits.pullback.snd _ _)
  haveI : TopologicalSpace.NoetherianSpace O := TopologicalSpace.NoetherianSpace.set (O : Set X)
  haveI : QuasiCompact s := quasiCompact_of_noetherianSpace_source s
  haveI : IsOpenImmersion s.toImage := isOpenImmersion_toImage s (.inl inferInstance)
  refine ⟨s.image, s.imageι ≫ Limits.pullback.snd sZ sX, s.imageι ≫ Limits.pullback.fst sZ sX,
    s.toImage, ?_, ?_, ?_, inferInstance, ?_, ?_⟩
  · have := Scheme.Hom.isVariety_image k s (Limits.pullback.snd sZ sX ≫ sX)
    rwa [← Category.assoc] at this
  · simp only [Category.assoc, Limits.pullback.condition]
  · infer_instance
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, Limits.pullback.lift_snd]
  · rw [← Category.assoc, Scheme.Hom.toImage_imageι, Limits.pullback.lift_fst]

/-- A morphism of irreducible schemes which is an open immersion after precomposition with an open
immersion from a nonempty scheme is birational. -/
private theorem isBirationalMorphism_of_isOpenImmersion_comp {O Γ Y : Scheme.{u}}
    [IrreducibleSpace Γ] [IrreducibleSpace Y] [Nonempty O] (j : O ⟶ Γ) [IsOpenImmersion j]
    (f : Γ ⟶ Y) [IsOpenImmersion (j ≫ f)] : Mori.IsBirationalMorphism f := by
  have hle : j.opensRange ≤ f ⁻¹ᵁ (j ≫ f).opensRange := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨o⟩ := ‹Nonempty O›
  refine Flips.isBirationalMorphism_of_isIso_resLE f j.opensRange (j ≫ f).opensRange
    ⟨j o, o, rfl⟩ ⟨(j ≫ f) o, o, rfl⟩ hle ?_
  have e : (Scheme.Hom.isoOpensRange j).hom ≫ f.resLE _ _ hle =
      (Scheme.Hom.isoOpensRange (j ≫ f)).hom := by
    rw [← cancel_mono (j ≫ f).opensRange.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.Hom.isoOpensRange_hom_ι_assoc, Scheme.Hom.isoOpensRange_hom_ι]
  have h : f.resLE _ _ hle =
      (Scheme.Hom.isoOpensRange j).inv ≫ (Scheme.Hom.isoOpensRange (j ≫ f)).hom := by
    rw [← e, Iso.inv_hom_id_assoc]
  rw [h]
  infer_instance

/-- A birational morphism of integral schemes, locally of finite type and birational in the sense
of `AlgebraicGeometry.IsBirational`, is a birational morphism. -/
private theorem isBirationalMorphism_of_isBirational' {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : IsBirational f) :
    Mori.IsBirationalMorphism f := by
  have : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  have : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]; exact Set.finite_singleton _
  obtain ⟨U, V, hUV, hU, hV, hiso⟩ :=
    exists_dense_opens_isIso_resLE_of_isBirational f hf (Or.inl ⟨inferInstance, inferInstance⟩)
  exact Flips.isBirationalMorphism_of_isIso_resLE f U V hU.nonempty hV.nonempty hUV hiso

/-- A birational morphism is an open immersion on a dense open. -/
private theorem exists_isOpenImmersion_of_isBirationalMorphism {X Y : Scheme.{u}}
    {f : X ⟶ Y} (hf : Mori.IsBirationalMorphism f) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ IsOpenImmersion (U.ι ≫ f) := by
  obtain ⟨e, he⟩ := hf
  rw [Scheme.PartialIso.toRationalMap, Scheme.PartialMap.toRationalMap_eq_iff] at he
  obtain ⟨W, hW, hWe, hWf, h⟩ := he
  simp only [Scheme.PartialMap.restrict_hom] at h
  have : IsOpenImmersion e.toPartialMap.hom := by
    change IsOpenImmersion (e.iso.hom ≫ e.target.ι)
    infer_instance
  refine ⟨W, hW, ?_⟩
  have : W.ι ≫ f = X.homOfLE hWf ≫ f.toPartialMap.hom := by
    change W.ι ≫ f = (X.homOfLE (le_top : W ≤ ⊤) ≫ X.topIso.hom) ≫ f
    simp only [Scheme.topIso_hom, Scheme.homOfLE_ι]
  rw [this, ← h]
  infer_instance

/-- A birational morphism `r : W ⟶ Γ` onto an irreducible scheme maps some nonempty open
`A ⊆ W` isomorphically onto an open of any given nonempty open subscheme `j : O ⟶ Γ`. -/
private theorem exists_isOpenImmersion_lift {W Γ O : Scheme.{u}} [Nonempty W]
    [IrreducibleSpace Γ] [Nonempty O] {r : W ⟶ Γ} (hr : Mori.IsBirationalMorphism r)
    (j : O ⟶ Γ) [IsOpenImmersion j] :
    ∃ (A : W.Opens) (m : A.toScheme ⟶ O), (A : Set W).Nonempty ∧ IsOpenImmersion m ∧
      m ≫ j = A.ι ≫ r := by
  obtain ⟨W₀, hW₀, h₀⟩ := exists_isOpenImmersion_of_isBirationalMorphism hr
  obtain ⟨w, hw⟩ := hW₀.nonempty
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

/-- **Resolving finitely many rational maps.** Let `X` be a variety over `k` and
`g_i : X ⤏ X_i` (`i` in a finite type `ι`) rational maps over `k` to proper `k`-schemes. Then
there are a normal variety `W` and a projective birational morphism `p : W ⟶ X` such that every
`g_i ∘ p` is a morphism `q_i : W ⟶ X_i` over `k`; here `g_i ∘ p = q_i` is expressed as
`g_i = q_i ∘ h` for a rational inverse `h : X ⤏ W` of `p`. -/
@[mmp "lem_bcv_model_resolve_maps"]
public theorem exists_isNormalVariety_isBirationalMorphism_compHom_eq {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : Mori.IsVariety k sX)
    {ι : Type v} [Finite ι] {Xi : ι → Scheme.{u}} {si : ∀ i, Xi i ⟶ Spec (.of k)}
    (hsi : ∀ i, IsProper (si i)) (g : ∀ i, Mori.RationalMap X (Xi i))
    (hg : ∀ i, Flips.RationalMap.IsOver sX (si i) (g i)) :
    ∃ (W : Scheme.{u}) (p : W ⟶ X), Mori.IsNormalVariety k (p ≫ sX) ∧
      IsGrothendieckProjective p ∧ Mori.IsBirationalMorphism p ∧
      ∃ h : Mori.RationalMap X W, Mori.RationalMap.IsInverse (X := W) p.toRationalMap h ∧
        ∀ i, ∃ q : W ⟶ Xi i, q ≫ si i = p ≫ sX ∧ h.compHom q = g i := by
  haveI := hX
  haveI : IsIntegral X := hX.toIsIntegral
  choose D hD a ha hga using fun i => exists_rep_isOver (g i) (hg i)
  obtain ⟨Z, sZ, π, hZp, hπ, hlift⟩ := exists_product Xi si hsi
  haveI := hZp
  let O : X.Opens := ⨅ i, D i
  have hOd : Dense (O : Set X) := by
    rw [TopologicalSpace.Opens.coe_iInf]
    have := (Set.finite_range fun i => (D i : Set X)).dense_sInter
      (by rintro _ ⟨i, rfl⟩; exact (D i).isOpen) (by rintro _ ⟨i, rfl⟩; exact hD i)
    simpa [Set.sInter_range] using this
  have hOne : (O : Set X).Nonempty := hOd.nonempty
  have hle : ∀ i, O ≤ D i := fun i => iInf_le _ i
  let ai : ∀ i, O.toScheme ⟶ Xi i := fun i => X.homOfLE (hle i) ≫ a i
  have hai : ∀ i, ai i ≫ si i = O.ι ≫ sX := fun i => by
    simp only [ai, Category.assoc, ha i, Scheme.homOfLE_ι_assoc]
  obtain ⟨F, hF1, hF2⟩ := hlift O.toScheme (O.ι ≫ sX) ai hai
  obtain ⟨Γ, p₁, p₂, j, hΓv, hp₂, hp₁prop, hjopen, hj₁, hj₂⟩ := exists_graph hX O hOne F hF1
  haveI : IsIntegral Γ := hΓv.toIsIntegral
  haveI : Nonempty O := hOne.to_subtype
  haveI : IsOpenImmersion (j ≫ p₁) := by rw [hj₁]; infer_instance
  have hb₁ : Mori.IsBirationalMorphism p₁ := isBirationalMorphism_of_isOpenImmersion_comp j p₁
  obtain ⟨W, h, hWv, hWn, hhp, hhb, hhp'⟩ :=
    MMP.Resolution.Bridges.exists_isProjective_isBirational_isNormal_chowModification k hΓv hX
      p₁ rfl hp₁prop (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hb₁)
  haveI : IsIntegral W := hWv.toIsIntegral
  haveI : LocallyOfFiniteType h :=
    LocallyOfFiniteType.of_comp (f := h) (g := p₁ ≫ sX) hWv.toLocallyOfFiniteType
  have hhB : Mori.IsBirationalMorphism h := isBirationalMorphism_of_isBirational' h hhb
  have hWv' : AlgebraicGeometry.IsVariety k ((h ≫ p₁) ≫ sX) := by
    rwa [Category.assoc]
  haveI : LocallyOfFiniteType (h ≫ p₁) :=
    LocallyOfFiniteType.of_comp (f := h ≫ p₁) (g := sX) hWv'.toLocallyOfFiniteType
  have hpB : Mori.IsBirationalMorphism (h ≫ p₁) :=
    isBirationalMorphism_of_isBirational' (h ≫ p₁)
      (hhb.comp (MMP.Resolution.Bridges.isBirational_of_isBirationalMorphism hb₁))
  obtain ⟨A, m, hAne, hmopen, hm⟩ := exists_isOpenImmersion_lift hhB j
  have hm₁ : m ≫ O.ι = A.ι ≫ h ≫ p₁ := by
    rw [← hj₁, ← Category.assoc, hm, Category.assoc]
  haveI : IsOpenImmersion (A.ι ≫ h ≫ p₁) := by rw [← hm₁]; infer_instance
  obtain ⟨ψ, hψ, hψq⟩ := exists_isInverse_of_isOpenImmersion (h ≫ p₁) A hAne
  refine ⟨W, h ≫ p₁, ⟨hWv', hWn⟩, hhp', hpB, ψ, hψ, fun i => ⟨h ≫ p₂ ≫ π i, ?_, ?_⟩⟩
  · simp only [Category.assoc, hπ i, hp₂]
  · have hl₂ : m ≫ ai i = A.ι ≫ h ≫ p₂ ≫ π i := by
      rw [← hF2 i, ← hj₂, ← Category.assoc, ← Category.assoc, hm]
      simp only [Category.assoc]
    rw [hψq (h ≫ p₂ ≫ π i) O hOd (ai i) m hm₁ hl₂, ← hga i,
      ← Scheme.PartialMap.restrict_toRationalMap (Scheme.PartialMap.mk (D i) (hD i) (a i)) O hOd
        (hle i)]
    rfl

end MMP.BCHM.RationalMap
