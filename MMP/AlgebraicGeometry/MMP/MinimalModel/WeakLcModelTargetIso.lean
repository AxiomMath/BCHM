module
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveComp
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Morphisms.Birational.CompHomIso

/-!
# Weak log canonical models up to isomorphism of the target

Let `k` be a field, `U` a scheme, `X` a normal variety of dimension `n` over `k` with a morphism
`X ⟶ U`, `K` a canonical divisor of `X`, `Δ` an `ℝ`-divisor on `X`, and `ψ₀ : X ⤏ Z₀` a rational
map to a normal variety `Z₀` with a morphism `Z₀ ⟶ U`. For an isomorphism `ξ : Z₀ ≅ Z` over both
`U` and `Spec k`, `ψ₀` is a weak log canonical model of `K + Δ` over `U` if and only if the
composite `ξ ∘ ψ₀` is.

## Main results

* `BCHM.RationalMap.isWeakLogCanonicalModel_compHom_iff`: being a weak log canonical model is
  invariant under composing with an isomorphism of the target over `U`.

## Implementation notes

The composite `ξ ∘ ψ₀` is `ψ₀.compHom ξ.hom`. Varieties are schemes over `Spec k` for an arbitrary
field `k`, rather than over `ℂ` as in [BCHM], so `ξ` is required to commute with the structure
morphisms to `Spec k` as well as with those to `U`. Projectivity of `X`, `Z₀` and `Z` over `U`,
birationality of `ψ₀` and log canonicity of `(X, Δ)` are not separate hypotheses: they are part of
`BCHM.RationalMap.IsWeakLogCanonicalModel` on each side of the equivalence.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori

private theorem qp_transport {k : Type u} [Field k] {Z₀ Z : Scheme.{u}}
    {sZ₀ : Z₀ ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    (ξ : Z₀ ≅ Z) (hs : ξ.hom ≫ sZ = sZ₀) (h : MMP.Mori.IsQuasiProjectiveVariety k sZ₀) :
    MMP.Mori.IsQuasiProjectiveVariety k sZ := by
  have e : sZ = ξ.inv ≫ sZ₀ := by rw [← hs]; simp
  subst e
  have h1 : IsQuasiProjective ξ.inv :=
    (isQuasiProjective_iff_hProjectiveIsQuasiProjective _).mpr
      (Stacks.HProjective.isQuasiProjective_of_isQuasiAffineHom _ inferInstance)
  haveI := h.toIsVariety
  haveI := h.toIsVariety.toIsIntegral
  haveI := h.toIsVariety.toIsSeparated
  haveI := h.toIsVariety.toLocallyOfFiniteType
  haveI := h.toIsVariety.toQuasiCompact
  haveI : IsIntegral Z := IsIntegral.of_isIso ξ.hom
  haveI : AlgebraicGeometry.IsVariety k (ξ.inv ≫ sZ₀) := ⟨⟩
  exact ⟨IsQuasiProjective.comp _ _ h1 h.isQuasiProjective⟩

section RatMap

variable {X Y Z : Scheme.{u}}

private theorem mem_dom_compHom {ψ : X.RationalMap Y} (f : Y ⟶ Z) {x : X}
    (hx : x ∈ Mori.RationalMap.dom ψ) : x ∈ Mori.RationalMap.dom (ψ.compHom f) := by
  obtain ⟨g, hg, rfl⟩ := Mori.RationalMap.definedAt_iff.mp hx
  rw [← Scheme.RationalMap.compHom_toRationalMap]
  exact Mori.RationalMap.definedAt_iff.mpr ⟨g.compHom f, hg, rfl⟩

private theorem isBirational_compHom {ψ : X.RationalMap Y} (hψ : Mori.RationalMap.IsBirational ψ)
    (η : Y ≅ Z) : Mori.RationalMap.IsBirational (ψ.compHom η.hom) := by
  obtain ⟨e, he⟩ := hψ
  refine ⟨⟨e.source, e.dense_source, η.inv ⁻¹ᵁ e.target,
    e.dense_target.preimage η.inv.isOpenEmbedding.isOpenMap,
    e.iso ≪≫ (asIso (η.inv ∣_ e.target)).symm⟩, ?_⟩
  rw [← he, Scheme.PartialIso.toRationalMap, Scheme.PartialIso.toRationalMap,
    ← Scheme.RationalMap.compHom_toRationalMap]
  have key : (asIso (η.inv ∣_ e.target)).inv ≫ (η.inv ⁻¹ᵁ e.target).ι =
      e.target.ι ≫ η.hom := by
    have h1 : (η.inv ∣_ e.target) ≫ e.target.ι = (η.inv ⁻¹ᵁ e.target).ι ≫ η.inv :=
      morphismRestrict_ι _ _
    have h2 : (η.inv ⁻¹ᵁ e.target).ι = (η.inv ∣_ e.target) ≫ e.target.ι ≫ η.hom := by
      rw [← Category.assoc, h1, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [h2]
    simp
  congr 1
  change (⟨_, _, _⟩ : X.PartialMap Z) = ⟨_, _, _⟩
  congr 1
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, key,
    Scheme.PartialIso.toPartialMap_hom]
  exact (Category.assoc _ _ _).symm

end RatMap

section PD

variable {A B : Scheme.{u}}

/-- The prime divisor of `B` with generic point the image of the generic point of `P`. -/
private noncomputable def pdMap (η : A ≅ B) (P : Mori.PrimeDivisor A) : Mori.PrimeDivisor B :=
  AlgebraicGeometry.PrimeDivisor.ofCoheightOne (η.hom P.genericPoint)
    ((Scheme.coheight_iso_hom_apply η _).trans P.coheight_genericPoint)

private theorem pdMap_genericPoint (η : A ≅ B) (P : Mori.PrimeDivisor A) :
    (pdMap η P).genericPoint = η.hom P.genericPoint :=
  AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne _ _

private theorem pdMap_symm (η : A ≅ B) (P : Mori.PrimeDivisor A) :
    pdMap η.symm (pdMap η P) = P := by
  apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
  change (pdMap η.symm (pdMap η P)).genericPoint = P.genericPoint
  rw [pdMap_genericPoint, pdMap_genericPoint]
  change (η.hom ≫ η.inv) P.genericPoint = P.genericPoint
  rw [Iso.hom_inv_id]; rfl

end PD

section TPD

variable {X A B : Scheme.{u}}

private theorem coe_transform_eq_closure_singleton [IsReduced X]
    [IsSeparated (A ↘ ⊤_ Scheme)] {φ : X.RationalMap A} (g' : X.PartialMap A)
    (hg' : g'.toRationalMap = φ) (P : Mori.PrimeDivisor X)
    (hP : P.genericPoint ∈ g'.domain) :
    (MMP.Mori.RationalMap.transform φ P.idealSheaf.support : Set A) =
      closure {g'.hom ⟨P.genericPoint, hP⟩} := by
  have hZ : closure ((P.idealSheaf.support : Set X) ∩ g'.domain) = P.idealSheaf.support := by
    refine le_antisymm ?_ ?_
    · exact closure_minimal Set.inter_subset_left P.idealSheaf.support.isClosed
    · change P.support ⊆ _
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact closure_mono
        (Set.singleton_subset_iff.mpr ⟨Positivity.PrimeDivisor.genericPoint_mem_support' P, hP⟩)
  rw [← MMP.Positivity.closure_image_eq_transform g' hg' _ hZ, TopologicalSpace.Closeds.coe_closure]
  refine le_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono ?_)
  · rintro _ ⟨q, hq, rfl⟩
    have hq' : P.genericPoint ⤳ g'.domain.ι q := by
      have : g'.domain.ι q ∈ P.support := hq
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at this
      exact specializes_iff_mem_closure.mpr this
    have h1 := (g'.domain.ι.isOpenEmbedding.isInducing.specializes_iff (y := q)
      (x := ⟨P.genericPoint, hP⟩)).mp (by rw [Scheme.Opens.ι_apply]; exact hq')
    exact specializes_iff_mem_closure.mp (h1.map g'.hom.continuous)
  · exact Set.singleton_subset_iff.mpr
      ⟨⟨P.genericPoint, hP⟩, Positivity.PrimeDivisor.genericPoint_mem_support' P, rfl⟩

private theorem tpd_genericPoint_eq [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    {φ : X.RationalMap A} {P : Mori.PrimeDivisor X}
    {E : Mori.PrimeDivisor A} (h : Mori.RationalMap.transformPrimeDivisor φ P = some E)
    (g' : X.PartialMap A) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain) :
    E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩ := by
  have h1 := Mori.RationalMap.support_transformPrimeDivisor h
  rw [coe_transform_eq_closure_singleton g' hg' P hP,
    AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h1
  exact (inseparable_iff_closure_eq.2 h1).eq

/-- If a representative sends the generic point of `P` to that of `E`, the strict transform of
`P` is `E`. -/
private theorem tpd_eq_some_of_genericPoint_eq [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    {φ : X.RationalMap A} {P : Mori.PrimeDivisor X} {E : Mori.PrimeDivisor A}
    (g' : X.PartialMap A) (hg' : g'.toRationalMap = φ) (hP : P.genericPoint ∈ g'.domain)
    (hE : E.genericPoint = g'.hom ⟨P.genericPoint, hP⟩) :
    Mori.RationalMap.transformPrimeDivisor φ P = some E := by
  refine Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mpr
    ⟨Mori.RationalMap.definedAt_iff.mpr ⟨g', hP, hg'⟩, ?_⟩
  have h1 : Mori.RationalMap.transform φ P.idealSheaf.support = E.idealSheaf.support := by
    apply SetLike.coe_injective
    rw [coe_transform_eq_closure_singleton g' hg' P hP, ← hE]
    exact (AlgebraicGeometry.PrimeDivisor.support_eq_closure E).symm
  have := E.integral
  rw [Mori.RationalMap.transformIdeal, h1, MMP.Positivity.vanishingIdeal_support_of_isReduced]

private theorem tpd_compHom_some [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    [IsSeparated (B ↘ ⊤_ Scheme)] {ψ : X.RationalMap A} {P : Mori.PrimeDivisor X}
    {F : Mori.PrimeDivisor A} (h : Mori.RationalMap.transformPrimeDivisor ψ P = some F)
    (η : A ≅ B) :
    Mori.RationalMap.transformPrimeDivisor (ψ.compHom η.hom) P = some (pdMap η F) := by
  obtain ⟨hdef, -⟩ := Mori.RationalMap.transformPrimeDivisor_eq_some_iff.mp h
  obtain ⟨g', hg'P, hg'⟩ := Mori.RationalMap.definedAt_iff.mp hdef
  have hη := tpd_genericPoint_eq h g' hg' hg'P
  refine tpd_eq_some_of_genericPoint_eq (g'.compHom η.hom) ?_ hg'P ?_
  · rw [Scheme.RationalMap.compHom_toRationalMap, hg']
  · rw [pdMap_genericPoint, hη]
    rfl

private theorem tpd_compHom [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    [IsSeparated (B ↘ ⊤_ Scheme)] (ψ : X.RationalMap A) (P : Mori.PrimeDivisor X) (η : A ≅ B) :
    Mori.RationalMap.transformPrimeDivisor (ψ.compHom η.hom) P =
      (Mori.RationalMap.transformPrimeDivisor ψ P).map (pdMap η) := by
  rcases h : Mori.RationalMap.transformPrimeDivisor ψ P with _ | F
  · rcases h' : Mori.RationalMap.transformPrimeDivisor (ψ.compHom η.hom) P with _ | F'
    · rfl
    · exfalso
      have := tpd_compHom_some h' η.symm
      rw [Iso.symm_hom, Scheme.RationalMap.compHom_hom_compHom_inv, h] at this
      exact absurd this (by simp)
  · rw [tpd_compHom_some h η]
    rfl

private theorem tpd_hom [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    (η : X ≅ A) (P : Mori.PrimeDivisor X) :
    Mori.RationalMap.transformPrimeDivisor η.hom.toRationalMap P = some (pdMap η P) :=
  tpd_eq_some_of_genericPoint_eq η.hom.toPartialMap rfl trivial (by rw [pdMap_genericPoint]; rfl)

end TPD

section DivT

variable {X A B : Scheme.{u}} {R : Type*} [AddCommMonoid R]

/-- The push-forward of divisors along an isomorphism. -/
private noncomputable def pdPush (η : A ≅ B) : DivisorWithCoeffs R A →+ DivisorWithCoeffs R B :=
  DivisorWithCoeffs.mapPrimeDivisors (fun P => some (pdMap η P))

private theorem pdPush_single (η : A ≅ B) (P : Mori.PrimeDivisor A) (r : R) :
    pdPush η (Finsupp.single P r) = Finsupp.single (pdMap η P) r :=
  DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some
    (φ := fun P => some (pdMap η P)) (D := P) (E := pdMap η P) rfl r

private theorem pdPush_symm (η : A ≅ B) (D : DivisorWithCoeffs R A) :
    pdPush η.symm (pdPush η D) = D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single P r => rw [pdPush_single, pdPush_single, pdMap_symm]

private theorem transformDivisor_hom [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    (η : X ≅ A) (D : DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor η.hom.toRationalMap D = pdPush η D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single P r =>
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some (tpd_hom η P), pdPush_single]

private theorem transformDivisor_compHom_iso [IsReduced X] [IsSeparated (A ↘ ⊤_ Scheme)]
    [IsSeparated (B ↘ ⊤_ Scheme)] (ψ : X.RationalMap A) (η : A ≅ B)
    (D : DivisorWithCoeffs R X) :
    Mori.RationalMap.transformDivisor (ψ.compHom η.hom) D =
      pdPush η (Mori.RationalMap.transformDivisor ψ D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D D' h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single P r =>
    rw [Mori.RationalMap.transformDivisor_single, Mori.RationalMap.transformDivisor_single,
      tpd_compHom]
    rcases Mori.RationalMap.transformPrimeDivisor ψ P with _ | F
    · simp
    · simp [pdPush_single]

end DivT

section Cartier

/-- A real combination of Cartier divisors is its own `ℝ`-Cartier pullback along the identity. -/
private theorem isRCartierPullback_id' {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [IsNormal X] {m : ℕ} {r : Fin m → ℝ} {L : Fin m → Divisor X} (hL : ∀ j, (L j).IsCartier)
    {D : RDivisor X} (hD : D = ∑ j, r j • Divisor.toRDivisor (L j)) :
    MMP.Flips.IsRCartierPullback (𝟙 X) D D :=
  ⟨m, r, L, L, hL, hD, fun j => ⟨fun Z =>
    MMP.Flips.map_componentGenericPoint_notMem_supp_of_isDominant (𝟙 X) (L j) Z,
    Divisor.isPullback_id (L j) _⟩, hD⟩

/-- The `ℝ`-Cartier divisor `D₀` on `A` corresponds to `η_* D₀` on `B`: the latter pulls back to
the former, and conversely. -/
private theorem rcartier_iso {k : Type u} [Field k] {A B : Scheme.{u}}
    [IsIntegral A] [IsLocallyNoetherian A] [IsNormal A]
    [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B]
    {sA : A ⟶ Spec (.of k)} {sB : B ⟶ Spec (.of k)}
    (hA : IsNormalVariety k sA) (hB : IsNormalVariety k sB) (η : A ≅ B)
    (hs : η.hom ≫ sB = sA) {D₀ : RDivisor A} (hc : MMP.Flips.IsCartierCombination D₀) :
    MMP.Flips.IsRCartierPullback η.inv D₀ (pdPush η D₀) ∧
      MMP.Flips.IsRCartierPullback η.hom (pdPush η D₀) D₀ := by
  haveI : QuasiCompact sA := hA.1.toQuasiCompact
  haveI : QuasiCompact sB := hB.1.toQuasiCompact
  haveI : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace sA
  haveI : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace sB
  haveI := hA.1.toIsSeparated
  haveI := hB.1.toIsSeparated
  haveI := isSeparated_terminal_from_of_isSeparated sA
  haveI := isSeparated_terminal_from_of_isSeparated sB
  obtain ⟨D, hD, -⟩ := MMP.Flips.existsUnique_isRCartierPullback η.inv hc
  have hsB : η.inv ≫ sA = sB := by rw [← hs]; simp
  have hBn : IsNormalVariety k (η.inv ≫ sA) := hsB ▸ hB
  have h1 := MMP.Flips.transformDivisor_of_isRCartierPullback hA hBn
    (isBirationalMorphism_of_isIso η.inv) hD
  have h2 : Mori.RationalMap.transformDivisor η.inv.toRationalMap D = pdPush η.symm D :=
    transformDivisor_hom η.symm D
  have h3 : pdPush η D₀ = D := by
    have := pdPush_symm η.symm D
    rw [Iso.symm_symm_eq] at this
    rw [← h1, h2]
    exact this
  rw [h3]
  refine ⟨hD, ?_⟩
  obtain ⟨m, r, L, hL, hDe⟩ := hc
  have hid := isRCartierPullback_id' hL (D := D₀) hDe
  exact (MMP.Flips.IsRCartierPullback.comp_iff hD (g := η.hom) (G' := D₀)).1
    (by rw [Iso.hom_inv_id]; exact hid)

end Cartier

private theorem isBirationalContractionOver_compHom {X Z₀ Z U : Scheme.{u}} {π : X ⟶ U}
    {π₀ : Z₀ ⟶ U} {πZ : Z ⟶ U} {ψ₀ : X.RationalMap Z₀} [IsReduced X]
    [IsSeparated (Z₀ ↘ ⊤_ Scheme)] [IsSeparated (Z ↘ ⊤_ Scheme)] (ξ : Z₀ ≅ Z)
    (hπ : ξ.hom ≫ πZ = π₀) (hbc : IsBirationalContractionOver π π₀ ψ₀) :
    IsBirationalContractionOver π πZ (ψ₀.compHom ξ.hom) := by
  have hπZ : πZ = ξ.inv ≫ π₀ := by rw [← hπ]; simp
  exact
    { isGrothendieckProjective := hbc.isGrothendieckProjective
      isGrothendieckProjective_target := by
        rw [hπZ]
        exact Stacks.QuasiProjectiveCompactification.isProjective_comp_of_isClosedImmersion _ _
          inferInstance hbc.isGrothendieckProjective_target
      isBirational := isBirational_compHom hbc.isBirational ξ
      isOver := by
        show (ψ₀.compHom ξ.hom).compHom πZ = π.toRationalMap
        rw [Scheme.RationalMap.compHom_compHom, hπ]
        exact hbc.isOver
      isMorphismInCodimOne := by
        refine Mori.le_closedsCodimension_iff.mpr fun W hW => ?_
        refine Mori.le_closedsCodimension_iff.mp hbc.isMorphismInCodimOne W (hW.trans ?_)
        intro x hx hx'
        exact hx (mem_dom_compHom ξ.hom hx')
      not_isInverseExceptional := fun F hF => by
        have hex : ∃ P, Mori.RationalMap.transformPrimeDivisor ψ₀ P =
            some (pdMap ξ.symm F) := by
          by_contra hne
          push Not at hne
          exact hbc.not_isInverseExceptional _ hne
        obtain ⟨P, hP⟩ := hex
        refine hF P ?_
        rw [tpd_compHom, hP]
        have := pdMap_symm ξ.symm F
        rw [Iso.symm_symm_eq] at this
        simp [this] }

private theorem isBirationalMorphism_comp_iso {W Z₀ Z : Scheme.{u}} {q : W ⟶ Z₀}
    (hq : IsBirationalMorphism q) (ξ : Z₀ ≅ Z) : IsBirationalMorphism (q ≫ ξ.hom) := by
  unfold IsBirationalMorphism
  rw [Scheme.Hom.toRationalMap_comp]
  exact isBirational_compHom hq ξ

private theorem isCommonResolution_comp_iso {k : Type u} [Field k] {X Z₀ Z W : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sZ₀ : Z₀ ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    {ψ₀ : X.RationalMap Z₀} {p : W ⟶ X} {q : W ⟶ Z₀} [CompactSpace Z] [QuasiSeparatedSpace Z]
    (ξ : Z₀ ≅ Z) (hs : ξ.hom ≫ sZ = sZ₀) (hres : IsCommonResolution sX sZ₀ ψ₀ p q) :
    IsCommonResolution sX sZ (ψ₀.compHom ξ.hom) p (q ≫ ξ.hom) := by
  have hqproj : MMP.IsGrothendieckProjective (q ≫ ξ.hom) :=
    MMP.isProjective_comp hres.isGrothendieckProjective_snd
      (Stacks.FiniteMorphismProjective.isProjective_of_isFinite _)
  have hbirat := isBirationalMorphism_comp_iso hres.isBirationalMorphism_snd ξ
  exact
    { isNormalVariety := hres.isNormalVariety
      isGrothendieckProjective_fst := hres.isGrothendieckProjective_fst
      isBirationalMorphism_fst := hres.isBirationalMorphism_fst
      isGrothendieckProjective_snd := hqproj
      isBirationalMorphism_snd := hbirat
      comp_eq_comp := by rw [Category.assoc, hs]; exact hres.comp_eq_comp
      exists_isInverse_compHom := by
        obtain ⟨g, hg, hgq⟩ := hres.exists_isInverse_compHom
        exact ⟨g, hg, by rw [← Scheme.RationalMap.compHom_compHom, hgq]⟩ }

private theorem isExceptionalPrimeDivisor_comp_iso {k : Type u} [Field k] {Z₀ Z W : Scheme.{u}}
    {sZ₀ : Z₀ ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)} {q : W ⟶ Z₀} (ξ : Z₀ ≅ Z)
    (hs : ξ.hom ≫ sZ = sZ₀) {G : Mori.PrimeDivisor W}
    (h : MMP.Flips.IsExceptionalPrimeDivisor sZ₀ q G) :
    MMP.Flips.IsExceptionalPrimeDivisor sZ (q ≫ ξ.hom) G := by
  obtain ⟨hY, hf, hp, hex⟩ := h
  have hbirat := isBirationalMorphism_comp_iso hf ξ
  refine ⟨by rw [Category.assoc, hs]; exact hY, hbirat, inferInstance, ?_⟩
  have himg : ((q ≫ ξ.hom) '' (G.support : Set W) : Set Z) =
      ξ.hom '' (q '' (G.support : Set W)) := by
    rw [← Set.image_comp]; rfl
  change topologicalKrullDim (((q ≫ ξ.hom) '' (G.support : Set W) : Set Z)) + 2 ≤
    topologicalKrullDim Z
  change topologicalKrullDim ((q '' (G.support : Set W) : Set Z₀)) + 2 ≤
    topologicalKrullDim Z₀ at hex
  rw [himg, Scheme.topologicalKrullDim_image_iso_hom, ← Scheme.topologicalKrullDim_eq_of_iso ξ]
  exact hex

/-- If `ψ₀` is a weak log canonical model of `K + Δ` over `U`, then so is `ψ₀.compHom ξ.hom` for
an isomorphism `ξ : Z₀ ≅ Z` compatible with the structure morphisms to `U` and `Spec k`. -/
private theorem isWeakLogCanonicalModel_compHom {k : Type u} [Field k] {X Z₀ Z U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sZ₀ : Z₀ ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Z₀] [IsNormal Z₀] [IsLocallyNoetherian Z] [IsNormal Z]
    {π : X ⟶ U} {π₀ : Z₀ ⟶ U} {πZ : Z ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {ψ₀ : X.RationalMap Z₀} (ξ : Z₀ ≅ Z) (hπ : ξ.hom ≫ πZ = π₀) (hs : ξ.hom ≫ sZ = sZ₀)
    (h : IsWeakLogCanonicalModel sX sZ₀ π π₀ n K Δ ψ₀) :
    IsWeakLogCanonicalModel sX sZ π πZ n K Δ (ψ₀.compHom ξ.hom) := by
  have hqp : Mori.IsQuasiProjectiveVariety k sZ :=
    qp_transport ξ hs h.isQuasiProjectiveVariety_target
  have hZ₀v : IsNormalVariety k sZ₀ :=
    ⟨h.isQuasiProjectiveVariety_target.toIsVariety, inferInstance⟩
  have hZv : IsNormalVariety k sZ := ⟨hqp.toIsVariety, inferInstance⟩
  haveI : IsIntegral Z₀ := hZ₀v.1.toIsIntegral
  haveI : IsIntegral Z := hZv.1.toIsIntegral
  haveI : IsSeparated sZ₀ := hZ₀v.1.toIsSeparated
  haveI : IsSeparated sZ := hZv.1.toIsSeparated
  haveI := isSeparated_terminal_from_of_isSeparated sZ₀
  haveI := isSeparated_terminal_from_of_isSeparated sZ
  haveI : QuasiCompact sZ₀ := hZ₀v.1.toQuasiCompact
  haveI : QuasiCompact sZ := hZv.1.toQuasiCompact
  haveI : LocallyOfFiniteType sZ₀ := hZ₀v.1.toLocallyOfFiniteType
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  have hπZ : πZ = ξ.inv ≫ π₀ := by rw [← hπ]; simp
  have hξs : ξ.inv ≫ sZ₀ = sZ := by rw [← hs]; simp
  have hbc' : IsBirationalContractionOver π πZ (ψ₀.compHom ξ.hom) :=
    isBirationalContractionOver_compHom ξ hπ h.isNonPositive.isBirationalContractionOver
  obtain ⟨W, p, q, hres, hWl, hWn, pD, qD, hpD, hqD, hle, hexc⟩ :=
    h.isNonPositive.exists_commonResolution
  haveI := hWl
  haveI := hWn
  have hWv : IsNormalVariety k (p ≫ sX) := hres.isNormalVariety
  haveI : IsIntegral W := hWv.1.toIsIntegral
  haveI : QuasiCompact (p ≫ sX) := hWv.1.toQuasiCompact
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sX)
  haveI : IsDominant q := hres.isBirationalMorphism_snd.isDominant
  set D : RDivisor X := Divisor.toRDivisor K + Δ with hD
  have hc : MMP.Flips.IsCartierCombination (Mori.RationalMap.transformDivisor ψ₀ D) := by
    obtain ⟨m, r, L, L', hL, hDe, -, -⟩ := hqD
    exact ⟨m, r, L, hL, hDe⟩
  obtain ⟨hinv, hhom⟩ := rcartier_iso hZ₀v hZv ξ hs hc
  have htr : Mori.RationalMap.transformDivisor (ψ₀.compHom ξ.hom) D =
      pdPush ξ (Mori.RationalMap.transformDivisor ψ₀ D) :=
    transformDivisor_compHom_iso ψ₀ ξ D
  have hqD' : MMP.Flips.IsRCartierPullback (q ≫ ξ.hom)
      (Mori.RationalMap.transformDivisor (ψ₀.compHom ξ.hom) D) qD := by
    rw [htr]
    exact (MMP.Flips.IsRCartierPullback.comp_iff hhom (g := q) (G' := qD)).2 hqD
  have hres' := isCommonResolution_comp_iso ξ hs hres
  have hexc' : ∀ G : Mori.PrimeDivisor W, (pD - qD).coeff G ≠ 0 →
      MMP.Flips.IsExceptionalPrimeDivisor sZ (q ≫ ξ.hom) G := fun G hG =>
    isExceptionalPrimeDivisor_comp_iso ξ hs (hexc G hG)
  have hnef : MMP.Flips.IsRelativelyNef k sZ πZ
      (Mori.RationalMap.transformDivisor (ψ₀.compHom ξ.hom) D) := by
    rw [htr]
    exact MMP.Flips.IsRCartierPullback.isRelativelyNef_of_isRelativelyNef (h := ξ.inv) hξs
      (by rw [hπZ]) hinv h.isRelativelyNef
  exact
    { isLogCanonical := h.isLogCanonical
      isQuasiProjectiveVariety_target := hqp
      isNonPositive := ⟨hbc', W, p, q ≫ ξ.hom, hres', hWl, hWn, pD, qD, hpD, hqD', hle, hexc'⟩
      isRelativelyNef := hnef }

/-- Being a weak log canonical model of `K + Δ` over `U` is invariant under composing with an
isomorphism `ξ : Z₀ ≅ Z` of the target, compatible with the structure morphisms to `U` and to
`Spec k`. -/
@[mmp "lem_bfm_iso_weak_model"]
public theorem isWeakLogCanonicalModel_compHom_iff {k : Type u} [Field k] {X Z₀ Z U : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sZ₀ : Z₀ ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsLocallyNoetherian Z₀] [IsNormal Z₀] [IsLocallyNoetherian Z] [IsNormal Z]
    {π : X ⟶ U} {π₀ : Z₀ ⟶ U} {πZ : Z ⟶ U} {n : ℕ} {K : Divisor X} {Δ : RDivisor X}
    {ψ₀ : X.RationalMap Z₀} (ξ : Z₀ ≅ Z) (hπ : ξ.hom ≫ πZ = π₀) (hs : ξ.hom ≫ sZ = sZ₀) :
    IsWeakLogCanonicalModel sX sZ₀ π π₀ n K Δ ψ₀ ↔
      IsWeakLogCanonicalModel sX sZ π πZ n K Δ (ψ₀.compHom ξ.hom) := by
  refine ⟨isWeakLogCanonicalModel_compHom ξ hπ hs, fun h => ?_⟩
  have hπ' : ξ.symm.hom ≫ π₀ = πZ := by rw [← hπ]; simp
  have hs' : ξ.symm.hom ≫ sZ₀ = sZ := by rw [← hs]; simp
  have := isWeakLogCanonicalModel_compHom (ψ₀ := ψ₀.compHom ξ.hom) ξ.symm hπ' hs' h
  rwa [Iso.symm_hom, Scheme.RationalMap.compHom_hom_compHom_inv] at this

end MMP.BCHM.RationalMap
