module
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.Defs
public import MMP.AlgebraicGeometry.Toroidal.EtaleBaseChange.BaseModification

/-!
# Étale base change commutes with base modifications

Let `(W, D_W, f)` be a `B`-scheme over the SNC base `(B, D_B)`, `π : B₁ ⟶ B` an étale morphism
with `B₁` affine and connected, and `(W₁, D_{W₁}, f₁)` the étale base change of `(W, D_W, f)`
along `π`. Let `β₀ : (B₀, D₀) ⟶ (B, D_B)` be a base modification, with base change
`g₀ : W₀ ⟶ W`, `f₀ : W₀ ⟶ B₀` and boundary `D_{W₀}`, and let `β₀,₁ : B₀ ×_B B₁ ⟶ B₁` be the
induced base modification of `(B₁, π⁻¹(D_B)_red)`, with boundary `D₀,₁` the reduced preimage of
`D₀`. Then the base change of `W₁` along `β₀,₁` is `W₀ ×_B B₁ = W₀ ×_W W₁`, with projections to
`W₁` and to `B₀ ×_B B₁`, and its boundary is the reduced preimage of `D_{W₀}`.

## Main results

* `IsNormalizedBaseChange.of_isEtaleBaseChange`: the base change of `(W₁, D_{W₁}, f₁)` along `β₀,₁`
  is `W₀ ×_W W₁`, with boundary the reduced preimage of `D_{W₀}`.

## Implementation notes

The scheme `W₀ ×_W W₁` is described by a characteristic predicate: `W'` with `h : W' ⟶ W₀` and
`g' : W' ⟶ W₁` forms a pullback square over `g₀` and `g`, and `f' : W' ⟶ B₀ ×_B B₁` is the
morphism with components `h ≫ f₀` and `g' ≫ f₁`. The base modification `β₀,₁` is
`pullback.snd β₀ π` with boundary `Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp`, as in
`IsBaseModification.pullback_snd_of_etale`; the reduced preimage of `D_{W₀}` is
`(D_{W₀}.comap h).radical`, as in `IsEtaleBaseChange`. The theorem
`IsNormalizedBaseChange.of_isEtaleBaseChange` does not assume that `(W, D_W, f)` is log smooth.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace MMP

namespace EtaleBaseModificationNormalization

/-- Relative normalization only depends on the source up to isomorphism. -/
private theorem exists_iso_normalization {X X' Y : Scheme.{u}} (e : X ≅ X') (k : X' ⟶ Y)
    (k' : X ⟶ Y) (hk : k' = e.hom ≫ k) [QuasiCompact k] [QuasiSeparated k]
    [QuasiCompact k'] [QuasiSeparated k'] :
    ∃ ε : k'.normalization ≅ k.normalization,
      ε.hom ≫ k.fromNormalization = k'.fromNormalization := by
  have hk2 : k = e.inv ≫ k' := by rw [hk]; simp
  let a : k'.normalization ⟶ k.normalization :=
    k'.normalizationDesc (e.hom ≫ k.toNormalization) k.fromNormalization (by rw [hk]; simp)
  let b : k.normalization ⟶ k'.normalization :=
    k.normalizationDesc (e.inv ≫ k'.toNormalization) k'.fromNormalization (by rw [hk2]; simp)
  have ha : a ≫ k.fromNormalization = k'.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hb : b ≫ k'.fromNormalization = k.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hta : k'.toNormalization ≫ a = e.hom ≫ k.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  have htb : k.toNormalization ≫ b = e.inv ≫ k'.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine Scheme.Hom.normalization.hom_ext k' _ _ k'.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, hta, Category.assoc, htb]; simp
    · rw [Category.assoc, hb, ha]
    · simp
  · refine Scheme.Hom.normalization.hom_ext k _ _ k.fromNormalization ?_ ?_ ?_
    · rw [← Category.assoc, htb, Category.assoc, hta]; simp
    · rw [Category.assoc, ha, hb]
    · simp

/-- Relative normalization of an open immersion commutes with smooth base change. -/
private theorem normalization_isPullback {P P' : Scheme.{u}} (U : P.Opens) (V : P'.Opens)
    (q : P' ⟶ P) [Smooth q] (hV : V = q ⁻¹ᵁ U) [hU : QuasiCompact U.ι] :
    ∃ (_ : QuasiCompact V.ι)
      (ν : @Scheme.Hom.normalization _ _ V.ι _ (instQuasiSeparatedOfMonoScheme _) ⟶
        @Scheme.Hom.normalization _ _ U.ι _ (instQuasiSeparatedOfMonoScheme _)),
      IsPullback ν (@Scheme.Hom.fromNormalization _ _ V.ι _ (instQuasiSeparatedOfMonoScheme _))
        (@Scheme.Hom.fromNormalization _ _ U.ι _ (instQuasiSeparatedOfMonoScheme _)) q := by
  subst hV
  have hsq := (isPullback_morphismRestrict q U)
  have hqc : QuasiCompact (q ⁻¹ᵁ U).ι :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) hsq hU
  refine ⟨hqc, ?_⟩
  haveI : QuasiSeparated U.ι := instQuasiSeparatedOfMonoScheme _
  haveI : QuasiSeparated (q ⁻¹ᵁ U).ι := instQuasiSeparatedOfMonoScheme _
  let e := hsq.isoPullback
  have he : (q ⁻¹ᵁ U).ι = e.hom ≫ pullback.snd U.ι q := by simp [e]
  haveI : QuasiCompact (pullback.snd U.ι q) := inferInstance
  haveI : QuasiSeparated (pullback.snd U.ι q) := inferInstance
  obtain ⟨ε, hε⟩ := exists_iso_normalization e (pullback.snd U.ι q) (q ⁻¹ᵁ U).ι he
  let φ := Scheme.Hom.normalizationPullback U.ι q
  have hcomm : (ε.hom ≫ φ ≫ pullback.fst _ _) ≫ U.ι.fromNormalization =
      (q ⁻¹ᵁ U).ι.fromNormalization ≫ q := by
    rw [← hε]
    simp only [Category.assoc]
    rw [pullback.condition, ← Category.assoc φ, Scheme.Hom.normalizationPullback_snd]
  refine ⟨ε.hom ≫ φ ≫ pullback.fst _ _, ?_⟩
  refine IsPullback.of_iso_pullback ⟨hcomm⟩ (ε ≪≫ asIso φ) ?_ ?_
  · simp [φ]
  · simp [φ, hε]

open TopologicalSpace in
/-- A closed subset of a noetherian space has finitely many maximal irreducible subsets, and they
cover it. -/
private theorem finite_maximal_irreducible {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    {Z : Set X} (hZ : IsClosed Z) :
    {T : Set X | Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ Z) T}.Finite ∧
      ∀ y ∈ Z, ∃ T : Set X, Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ Z) T ∧ y ∈ T := by
  classical
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z) T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  refine ⟨hSfin.subset fun T hT => hmaxS T hT, ?_⟩
  intro y hy
  have hy' : y ∈ ⋃₀ S := hSeq ▸ hy
  obtain ⟨t₀, ht₀, hyt₀⟩ := hy'
  have hfin : {t | t ∈ S ∧ y ∈ t}.Finite := hSfin.subset fun t ht => ht.1
  obtain ⟨t, ht⟩ := hfin.exists_maximal ⟨t₀, ht₀, hyt₀⟩
  refine ⟨t, ⟨⟨hSirr t ht.1.1, hSeq ▸ Set.subset_sUnion_of_mem ht.1.1⟩, ?_⟩, ht.1.2⟩
  rintro T' ⟨hT'i, hT'Z⟩ htT'
  obtain ⟨t', ht'S, hT't'⟩ := hsub T' hT'i hT'Z
  have := ht.2 (y := t') ⟨ht'S, hT't' (htT' ht.1.2)⟩ (htT'.trans hT't')
  exact hT't'.trans this

open TopologicalSpace in
/-- An irreducible closed subset of coheight one of a scheme is the support of a prime divisor. -/
private theorem exists_primeDivisor_support_eq {X : Scheme.{u}} (T : IrreducibleCloseds X)
    (hT : Order.coheight T = 1) :
    ∃ E : AlgebraicGeometry.PrimeDivisor X, E.support = (T : Set X) := by
  set e := irreducibleSetEquivPoints (α := X)
  have hco : Order.coheight (e T) = 1 := by rw [Order.coheight_orderIso]; exact hT
  have hη : (T : Set X) = closure {e T} := by
    have : ((e.symm (e T) : IrreducibleCloseds X) : Set X) = T := by rw [e.symm_apply_apply]
    rw [← this]; rfl
  exact ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e T) hco, by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hη]⟩

open TopologicalSpace in
/-- If every irreducible component of `f⁻¹(Z)` has codimension one, then `f⁻¹(Z)` is the support
of its divisorial part `f⁻¹(Z)_red`. -/
private theorem supp_preimageDivisor_eq {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B)
    (hcod : ∀ T : IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) (T : Set X) →
        Order.coheight T = 1) :
    ((Mori.preimageDivisor f Z).supp : Set X) = f.base ⁻¹' (Z : Set B) := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B)
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨hfinmax, hcover⟩ := finite_maximal_irreducible hZ'c
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hE) hinj hfinmax
  have hD : Mori.preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  have hcoeff : ∀ E : AlgebraicGeometry.PrimeDivisor X,
      (Mori.preimageDivisor f Z).coeff E ≠ 0 ↔ Pr E := by
    intro E
    rw [hD, Mori.DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hfin.mem_toFinset]
  ext y
  rw [SetLike.mem_coe, Mori.DivisorWithCoeffs.mem_supp_iff]
  refine ⟨fun ⟨E, hE, hyE⟩ => ((hcoeff E).mp hE).1.2 hyE, fun hy => ?_⟩
  · obtain ⟨T, hT, hyT⟩ := hcover y hy
    have hTc : IsClosed T := by
      have : closure T ⊆ T := hT.2 ⟨hT.1.1.closure, closure_minimal hT.1.2 hZ'c⟩ subset_closure
      exact closure_subset_iff_isClosed.mp this
    let C : IrreducibleCloseds X := ⟨T, hT.1.1, hTc⟩
    obtain ⟨E, hE⟩ := exists_primeDivisor_support_eq C (hcod C hT)
    have hE' : E.support = T := hE
    refine ⟨E, (hcoeff E).mpr ?_, ?_⟩
    · change Maximal _ E.support
      rwa [hE']
    · rwa [hE']

/-- The support of the divisorial part of the preimage of the boundary of an snc pair under a
dominant morphism from a compact, locally noetherian, integral scheme is the preimage of the
boundary. -/
private theorem supp_preimageDivisor_eq_preimage {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} (hB : IsSNCPair sB DB) (f : X ⟶ B)
    [IsDominant f] [IsIntegral X] [IsLocallyNoetherian X] [CompactSpace X] :
    ((Mori.preimageDivisor f DB.supp).supp : Set X) = f.base ⁻¹' (DB.supp : Set B) := by
  classical
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  refine supp_preimageDivisor_eq f DB.supp ?_
  intro T hT
  obtain ⟨E, hE⟩ := hB.exists_primeDivisor_support_eq_of_maximal f hT
  set e := irreducibleSetEquivPoints (α := X)
  have hTE : T = e.symm E.genericPoint := by
    apply TopologicalSpace.IrreducibleCloseds.ext
    rw [← hE, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    rfl
  rw [hTE, Order.coheight_orderIso]
  exact E.coheight_genericPoint

/-- The support of the reduced preimage of the boundary of a base modification under the first
projection of `B₀ ×_B B₁` is the preimage of that boundary. -/
theorem supp_preimageDivisor_fst_of_isBaseModification {k : Type u} [Field k] {B B₀ B₁ : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {s₀ : B₀ ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {D₀ : Mori.Divisor B₀} {β₀ : B₀ ⟶ B} (hβ : IsBaseModification sB s₀ DB D₀ β₀)
    (π : B₁ ⟶ B) [Etale π] [IsAffine B₁] [ConnectedSpace B₁] :
    ((Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp).supp : Set (pullback β₀ π :
      Scheme.{u})) = (pullback.fst β₀ π).base ⁻¹' (D₀.supp : Set B₀) := by
  classical
  have hmod := hβ.pullback_snd_of_etale π
  have hB₀ := hβ.isSNCBase_source
  haveI hvarP : AlgebraicGeometry.IsVariety k (pullback.snd β₀ π ≫ π ≫ sB) :=
    hmod.isSNCBase_source.isVariety
  haveI : AlgebraicGeometry.IsVariety k s₀ := hB₀.isVariety
  haveI : IsIntegral (pullback β₀ π : Scheme.{u}) := hvarP.toIsIntegral
  haveI : IsIntegral B₀ := hB₀.isVariety.toIsIntegral
  haveI : LocallyOfFiniteType (pullback.snd β₀ π ≫ π ≫ sB) := hvarP.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian (pullback β₀ π : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd β₀ π ≫ π ≫ sB)
  haveI : QuasiCompact (pullback.snd β₀ π ≫ π ≫ sB) := hvarP.toQuasiCompact
  haveI : CompactSpace (pullback β₀ π : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd β₀ π ≫ π ≫ sB)
  haveI : UniversallyOpen (pullback.fst β₀ π) := UniversallyOpen.of_flat (pullback.fst β₀ π)
  haveI : IsDominant (pullback.fst β₀ π) :=
    ⟨((Scheme.Hom.isOpenMap (pullback.fst β₀ π)).isOpen_range).dense (Set.range_nonempty _)⟩
  exact supp_preimageDivisor_eq_preimage hB₀.toIsSNCPair (pullback.fst β₀ π)

/-- Pasting the pullback squares of `W ×_B B₀` and `W ×_B B₁` gives an étale morphism
`q : W₁ ×_{B₁} (B₀ ×_B B₁) ⟶ W ×_B B₀` and a pullback square `W' ⟶ W₀ ⟶ W ×_B B₀`. -/
theorem exists_etale_isPullback_pullback_snd {B B₀ B₁ W W₀ W₁ W' : Scheme.{u}} {f : W ⟶ B}
    {β₀ : B₀ ⟶ B} {π : B₁ ⟶ B} [Etale π] {g : W₁ ⟶ W} {f₁ : W₁ ⟶ B₁}
    (h₁ : IsPullback g f₁ f π) {g₀ : W₀ ⟶ W} {f₀ : W₀ ⟶ B₀} {w : W₀ ⟶ pullback f β₀}
    (hw₁ : w ≫ pullback.fst f β₀ = g₀) (hw₂ : w ≫ pullback.snd f β₀ = f₀)
    {h : W' ⟶ W₀} {g' : W' ⟶ W₁} (hW' : IsPullback h g' g₀ g)
    {f' : W' ⟶ pullback β₀ π} (hf'₁ : f' ≫ pullback.fst β₀ π = h ≫ f₀)
    (hf'₂ : f' ≫ pullback.snd β₀ π = g' ≫ f₁) :
    ∃ (q : pullback f₁ (pullback.snd β₀ π) ⟶ pullback f β₀)
      (a : W' ⟶ pullback f₁ (pullback.snd β₀ π)),
      Etale q ∧ a ≫ pullback.fst _ _ = g' ∧ a ≫ pullback.snd _ _ = f' ∧
      q ≫ pullback.snd f β₀ = pullback.snd _ _ ≫ pullback.fst β₀ π ∧ IsPullback a h q w := by
  have hcond₀ : g₀ ≫ f = f₀ ≫ β₀ := by
    rw [← hw₁, ← hw₂, Category.assoc, Category.assoc, pullback.condition]
  have hπ : g ≫ f = f₁ ≫ π := h₁.w
  obtain ⟨q, hq₁, hq₂⟩ : ∃ q : pullback f₁ (pullback.snd β₀ π) ⟶ pullback f β₀,
      q ≫ pullback.fst f β₀ = pullback.fst _ _ ≫ g ∧
      q ≫ pullback.snd f β₀ = pullback.snd _ _ ≫ pullback.fst β₀ π :=
    ⟨pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _ ≫ pullback.fst β₀ π) (by
      rw [Category.assoc, Category.assoc, hπ, ← Category.assoc, pullback.condition,
        pullback.condition, Category.assoc]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨a, ha₁, ha₂⟩ : ∃ a : W' ⟶ pullback f₁ (pullback.snd β₀ π),
      a ≫ pullback.fst _ _ = g' ∧ a ≫ pullback.snd _ _ = f' :=
    ⟨pullback.lift g' f' hf'₂.symm, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have T2 := IsPullback.of_hasPullback f₁ (pullback.snd β₀ π)
  have T3 := IsPullback.of_hasPullback β₀ π
  have T4 := IsPullback.of_hasPullback f β₀
  have R : IsPullback (pullback.fst f₁ (pullback.snd β₀ π) ≫ g)
      (pullback.snd f₁ (pullback.snd β₀ π)) f (pullback.snd β₀ π ≫ π) := T2.paste_horiz h₁
  have S2 : IsPullback q (pullback.snd f₁ (pullback.snd β₀ π)) (pullback.snd f β₀)
      (pullback.fst β₀ π) := by
    refine IsPullback.of_right (h₁₁ := q) (h₁₂ := pullback.fst f β₀) (v₁₁ := pullback.snd _ _)
      (v₁₂ := pullback.snd f β₀) (v₁₃ := f) (h₂₁ := pullback.fst β₀ π) (h₂₂ := β₀) ?_ ?_ T4
    · rw [hq₁, pullback.condition]
      exact R
    · rw [hq₂]
  haveI : Etale q := MorphismProperty.of_isPullback (P := @Etale) S2.flip inferInstance
  have R'' : IsPullback (g' ≫ f₁) h π (f₀ ≫ β₀) := by
    have := (hW'.flip.paste_horiz h₁.flip)
    rwa [hcond₀] at this
  have R' : IsPullback f' h (pullback.fst β₀ π) f₀ := by
    refine IsPullback.of_right (h₁₁ := f') (h₁₂ := pullback.snd β₀ π) (v₁₁ := h)
      (v₁₂ := pullback.fst β₀ π) (v₁₃ := π) (h₂₁ := f₀) (h₂₂ := β₀) ?_ hf'₁ T3.flip
    rw [hf'₂]
    exact R''
  have hac : a ≫ q = h ≫ w := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hq₁, hw₁, ← Category.assoc, ha₁, hW'.w.symm]
    · rw [Category.assoc, Category.assoc, hq₂, hw₂, ← Category.assoc, ha₂, hf'₁]
  refine ⟨q, a, inferInstance, ha₁, ha₂, hq₂, ?_⟩
  refine IsPullback.of_right (h₁₁ := a) (h₁₂ := pullback.snd f₁ (pullback.snd β₀ π))
    (v₁₁ := h) (v₁₂ := q) (v₁₃ := pullback.fst β₀ π) (h₂₁ := w)
    (h₂₂ := pullback.snd f β₀) ?_ hac S2.flip
  rw [ha₂, hw₂]
  exact R'

/-- The boundary of the base change of `(W₁, DW₁)` along `B₀ ×_B B₁ ⟶ B₁`: the reduced preimage
of `DW₀` is the reduced subscheme on the union of the preimages of `DW₁` and of the boundary. -/
theorem comap_radical_eq_vanishingIdeal {B₀ Q W W₀ W₁ W' : Scheme.{u}} {DW : W.IdealSheafData}
    {DW₀ : W₀.IdealSheafData} {DW₁ : W₁.IdealSheafData} {D : Mori.Divisor B₀}
    {D' : Mori.Divisor Q} {p : Q ⟶ B₀} {g : W₁ ⟶ W} {g₀ : W₀ ⟶ W} {f₀ : W₀ ⟶ B₀}
    {h : W' ⟶ W₀} {g' : W' ⟶ W₁} {f' : W' ⟶ Q}
    (hDW₀ : DW₀ = Scheme.IdealSheafData.vanishingIdeal
      (DW.support.preimage g₀.continuous ⊔ D.supp.preimage f₀.continuous))
    (hDW₁ : DW₁ = (DW.comap g).radical)
    (hsupp : (D'.supp : Set Q) = p.base ⁻¹' (D.supp : Set B₀))
    (hw : h ≫ g₀ = g' ≫ g) (hf : f' ≫ p = h ≫ f₀) :
    (DW₀.comap h).radical = Scheme.IdealSheafData.vanishingIdeal
      (DW₁.support.preimage g'.continuous ⊔ D'.supp.preimage f'.continuous) := by
  have hsuppDW₀ : (DW₀.support : Set W₀) = g₀.base ⁻¹' (DW.support : Set W) ∪
      f₀.base ⁻¹' (D.supp : Set B₀) := by
    rw [hDW₀, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl
  have hsuppDW₁ : (DW₁.support : Set W₁) = g.base ⁻¹' (DW.support : Set W) := by
    rw [hDW₁, Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap]; rfl
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.support_comap]
  congr 1
  apply TopologicalSpace.Closeds.ext
  ext x
  have hx₁ : g.base (g'.base x) = g₀.base (h.base x) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hw]
  have hx₂ : p.base (f'.base x) = f₀.base (h.base x) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hf]
  simp only [TopologicalSpace.Closeds.coe_sup, TopologicalSpace.Closeds.coe_preimage,
    Set.mem_union, Set.mem_preimage, SetLike.mem_coe]
  change h x ∈ (DW₀.support : Set W₀) ↔ g' x ∈ (DW₁.support : Set W₁) ∨
    f' x ∈ (D'.supp : Set Q)
  rw [hsuppDW₀, hsuppDW₁, hsupp]
  simp only [Set.mem_union, Set.mem_preimage, SetLike.mem_coe]
  rw [hx₁, hx₂]

end EtaleBaseModificationNormalization

open EtaleBaseModificationNormalization

/-- **Étale base change commutes with base modifications.** Let `(W₁, D_W₁, f₁)` with
`g : W₁ ⟶ W` be the étale base change of `(W, D_W, f)` along `π : B₁ ⟶ B`, and let
`(W₀, D_W₀, f₀)` with `g₀ : W₀ ⟶ W` be the base change of `(W, D_W, f)` along the base
modification `β₀ : (B₀, D₀) ⟶ (B, D_B)`. If `W' = W₀ ×_W W₁` with projections `h` and `g'`, and
`f' : W' ⟶ B₀ ×_B B₁` has components `h ≫ f₀` and `g' ≫ f₁`, then `(W', (h⁻¹ D_W₀)_red, f')`
with `g'` is the base change of `(W₁, D_W₁, f₁)` along `B₀ ×_B B₁ ⟶ B₁`, whose boundary is the
reduced preimage of `D₀`. -/
@[mmp "lem_tzn1_or_etale_base_modification"]
public theorem IsNormalizedBaseChange.of_isEtaleBaseChange {k : Type u} [Field k]
    {B W B₀ B₁ W₀ W₁ W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {s₀ : B₀ ⟶ Spec (.of k)}
    {DB : Mori.Divisor B} {D₀ : Mori.Divisor B₀} {β₀ : B₀ ⟶ B}
    (hβ : IsBaseModification sB s₀ DB D₀ β₀)
    {π : B₁ ⟶ B} [Etale π] [IsAffine B₁] [ConnectedSpace B₁]
    {f : W ⟶ B} {DW : W.IdealSheafData}
    {g : W₁ ⟶ W} {f₁ : W₁ ⟶ B₁} {DW₁ : W₁.IdealSheafData}
    (h₁ : IsEtaleBaseChange f DW π g f₁ DW₁)
    {g₀ : W₀ ⟶ W} {f₀ : W₀ ⟶ B₀} {DW₀ : W₀.IdealSheafData}
    (h₀ : IsNormalizedBaseChange f DW β₀ D₀ g₀ f₀ DW₀)
    {h : W' ⟶ W₀} {g' : W' ⟶ W₁} (hW' : IsPullback h g' g₀ g)
    {f' : W' ⟶ pullback β₀ π} (hf'₁ : f' ≫ pullback.fst β₀ π = h ≫ f₀)
    (hf'₂ : f' ≫ pullback.snd β₀ π = g' ≫ f₁) :
    IsNormalizedBaseChange f₁ DW₁ (pullback.snd β₀ π)
      (Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp) g' f' (DW₀.comap h).radical := by
  classical
  obtain ⟨hqc₀, e₀, he₀1, he₀2, hDW₀⟩ := h₀
  have hsupp := supp_preimageDivisor_fst_of_isBaseModification hβ π
  obtain ⟨w, hw⟩ : ∃ w : W₀ ⟶ pullback f β₀, w = e₀.hom ≫
      @Scheme.Hom.fromNormalization _ _ (pullback.snd f β₀ ⁻¹ᵁ D₀.supp.compl).ι _
        (instQuasiSeparatedOfMonoScheme _) := ⟨_, rfl⟩
  have hw₁ : w ≫ pullback.fst f β₀ = g₀ := by rw [hw, Category.assoc, he₀1]
  have hw₂ : w ≫ pullback.snd f β₀ = f₀ := by rw [hw, Category.assoc, he₀2]
  obtain ⟨q, a, _, ha₁, ha₂, hq₂, S1⟩ :=
    exists_etale_isPullback_pullback_snd h₁.isPullback hw₁ hw₂ hW' hf'₁ hf'₂
  have hV : (pullback.snd f₁ (pullback.snd β₀ π) ⁻¹ᵁ
      (Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp).supp.compl) =
      q ⁻¹ᵁ (pullback.snd f β₀ ⁻¹ᵁ D₀.supp.compl) := by
    rw [← Scheme.Hom.comp_preimage, hq₂, Scheme.Hom.comp_preimage]
    congr 1
    ext x
    simp [hsupp]
  obtain ⟨hqc', ν, hν⟩ := normalization_isPullback
    (pullback.snd f β₀ ⁻¹ᵁ D₀.supp.compl) _ q hV
  have S1' : IsPullback a (h ≫ e₀.hom) q
      (@Scheme.Hom.fromNormalization _ _ (pullback.snd f β₀ ⁻¹ᵁ D₀.supp.compl).ι _
        (instQuasiSeparatedOfMonoScheme _)) :=
    S1.of_iso (Iso.refl _) (Iso.refl _) e₀ (Iso.refl _) (by simp) (by simp) (by simp) (by simp [hw])
  let e' := IsPullback.isoIsPullback _ _ S1'.flip hν
  have he' : e'.hom ≫ @Scheme.Hom.fromNormalization _ _
      (pullback.snd f₁ (pullback.snd β₀ π) ⁻¹ᵁ
        (Mori.preimageDivisor (pullback.fst β₀ π) D₀.supp).supp.compl).ι _
      (instQuasiSeparatedOfMonoScheme _) = a :=
    IsPullback.isoIsPullback_hom_snd _ _ S1'.flip hν
  refine ⟨hqc', e', ?_, ?_, comap_radical_eq_vanishingIdeal hDW₀ h₁.boundary_eq hsupp hW'.w hf'₁⟩
  · rw [← Category.assoc, he', ha₁]
  · rw [← Category.assoc, he', ha₂]

end MMP
