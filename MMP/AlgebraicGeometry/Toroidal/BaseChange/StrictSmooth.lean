module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.BaseChange.Defs
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding

/-!
# Base change of a strict smooth scheme along a base modification

Let `f : W ⟶ B` be smooth and let the boundary of `W` be `D_W = f⁻¹(D_B)_red`; call such a
triple `(W, D_W, f)` strict over `(B, D_B)`. Let `β : (B'', D'') ⟶ (B, D_B)` be a base
modification (`IsBaseModification`), so that `B''` is a smooth variety and `β⁻¹(D_B) ⊆ D''`. The
base change of `(W, D_W, f)` along `β` (`IsNormalizedBaseChange`) is then the fibre product
`W ×_B B''`, with the projections `g : W ×_B B'' ⟶ W` and `f'' : W ×_B B'' ⟶ B''`, and with
boundary `f''⁻¹(D'')_red`.

The fibre product `W ×_B B''` is smooth over `B''`, hence normal, and the open
`W ×_B (B'' ∖ D'')` is dense in it because a smooth morphism is open; so the normalization of
`W ×_B B''` in `W ×_B (B'' ∖ D'')` is `W ×_B B''` itself. The boundary `g⁻¹(D_W) ∪ f''⁻¹(D'')`
equals `f''⁻¹(β⁻¹(D_B) ∪ D'') = f''⁻¹(D'')`, since `β⁻¹(D_B) ⊆ D''`.

## Main results

* `isNormalizedBaseChange_pullback_of_smooth`: for smooth `f` with `D_W = f⁻¹(D_B)_red`, the
  fibre product `W ×_B B''` with its projections and the boundary `f''⁻¹(D'')_red` is the base
  change of `(W, D_W, f)` along a base modification `β`.

## Implementation notes

The relative normalization of a nonempty open immersion `j : U ⟶ X` into a normal integral scheme
is trivial: on an affine open `A` of `X`, the ring `Γ(X, A)` is an integrally closed domain with
fraction field the function field, into which `Γ(U, j⁻¹ A)` embeds. Applying this fact to the open
`B'' ∖ D''` of `B''` and using smooth base change of the relative normalization along
`W ×_B B'' ⟶ B''` shows that the relative normalization of `W ×_B (B'' ∖ D'')` in `W ×_B B''` is
trivial, without using normality of `W ×_B B''`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

universe u

namespace MMP

/-- The relative normalization of an integrally closed domain `R` with fraction ring `K` in a
ring `S` embedded in `K` over `R` is `R` itself. -/
private lemma bijective_algebraMap_integralClosure {R S K : Type*} [CommRing R]
    [IsIntegrallyClosed R] [CommRing S] [Algebra R S] [CommRing K] [Algebra R K]
    [IsFractionRing R K] (ψ : S →+* K) (hψ : Function.Injective ψ)
    (hc : ∀ r, ψ (algebraMap R S r) = algebraMap R K r) :
    Function.Bijective (algebraMap R (integralClosure R S)) := by
  constructor
  · intro a b h
    apply IsFractionRing.injective R K
    have := congrArg (fun t : integralClosure R S => ψ t.1) h
    simpa [hc] using this
  · rintro ⟨s, hs⟩
    let φ : S →ₐ[R] K := { ψ with commutes' := hc }
    have hint : IsIntegral R (ψ s) := hs.map φ
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨a, Subtype.ext (hψ ?_)⟩
    simp [hc, ha]

/-- For a nonempty open `V` of a normal integral scheme and an affine open `A`, the ring
`Γ(X, A)` is its own integral closure in `Γ(V, V ∩ A)`. -/
private lemma bijective_algebraMap_integralClosure_opens {X : Scheme.{u}} [IsIntegral X]
    [IsNormal X] (V : X.Opens) [Nonempty V] {A : X.Opens} (hA : IsAffineOpen A) [Nonempty A]
    [QuasiCompact V.ι] [QuasiSeparated V.ι] :
    letI := (V.ι.app A).hom.toAlgebra
    Function.Bijective (algebraMap Γ(X, A) (integralClosure Γ(X, A) Γ(V, V.ι ⁻¹ᵁ A))) := by
  letI := (V.ι.app A).hom.toAlgebra
  haveI : IsIntegrallyClosed Γ(X, A) :=
    (isNormal_iff_forall_affineOpen_normal X).mp ‹_› ⟨A, hA⟩ ‹_›
  haveI : IsFractionRing Γ(X, A) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X A hA
  have hη : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  have hηA : genericPoint X ∈ A :=
    ((genericPoint_spec X).mem_open_set_iff A.isOpen).mpr (by simpa using ‹Nonempty A›)
  let x0 : V := ⟨genericPoint X, hη⟩
  have hW : x0 ∈ V.ι ⁻¹ᵁ A := hηA
  let ψ : Γ(V, V.ι ⁻¹ᵁ A) →+* X.functionField :=
    (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ A) x0 hW ≫ (V.stalkIso x0).hom).hom
  refine bijective_algebraMap_integralClosure (K := X.functionField) ψ ?_ ?_
  · have h1 : Function.Injective (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ A) x0 hW) :=
      germ_injective_of_isIntegral _ _ _
    have h2 : Function.Injective (V.stalkIso x0).hom := (ConcreteCategory.bijective_of_isIso _).1
    exact h2.comp h1
  · intro r
    have key : V.ι.app A ≫ (V.toScheme.presheaf.germ (V.ι ⁻¹ᵁ A) x0 hW ≫ (V.stalkIso x0).hom) =
        X.presheaf.germ A (V.ι x0) hW := by
      rw [← Category.assoc, ← Scheme.Hom.germ_stalkMap V.ι A x0 hW, Category.assoc,
        ← Scheme.Opens.stalkIso_inv]
      simp
    exact congrArg (fun f => f.hom r) key

/-- The relative normalization of a quasi-compact open immersion into a normal integral scheme
is an isomorphism (the open is nonempty, hence dense). -/
private lemma isIso_fromNormalization_opens_ι {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    (V : X.Opens) [Nonempty V] [QuasiCompact V.ι] [QuasiSeparated V.ι] :
    IsIso (Scheme.Hom.fromNormalization V.ι) := by
  let U : X → X.Opens := fun x => (X.affineCover.f (X.affineCover.idx x)).opensRange
  have hU : ∀ x, IsAffineOpen (U x) := fun x => isAffineOpen_opensRange _
  have hcov : ⨆ x, U x = ⊤ := by
    refine top_unique fun x _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, X.affineCover.covers x⟩
  have key := (IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) (f := Scheme.Hom.fromNormalization V.ι) U hcov).mpr
  refine key fun x => ?_
  haveI : Nonempty (U x) := ⟨⟨x, X.affineCover.covers x⟩⟩
  show IsIso (Scheme.Hom.fromNormalization V.ι ∣_ U x)
  rw [isIso_morphismRestrict_iff_isIso_app _ (hU x), Scheme.Hom.fromNormalization_app _ (hU x)]
  haveI : IsIso (CommRingCat.ofHom (algebraMap Γ(X, U x)
      (letI := (V.ι.app (U x)).hom.toAlgebra
       integralClosure Γ(X, U x) Γ(V, V.ι ⁻¹ᵁ U x)))) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact bijective_algebraMap_integralClosure_opens V (hU x)
  infer_instance

/-- Whether the relative normalization of a quasi-compact quasi-separated morphism `j : Y ⟶ X`
maps isomorphically to `X` only depends on `j` up to an isomorphism of the source. -/
private lemma isIso_fromNormalization_of_iso {Y₁ Y₂ X : Scheme.{u}} (j₁ : Y₁ ⟶ X) (j₂ : Y₂ ⟶ X)
    [QuasiCompact j₁] [QuasiSeparated j₁] [QuasiCompact j₂] [QuasiSeparated j₂]
    [IsIso (Scheme.Hom.fromNormalization j₂)] (e : Y₁ ≅ Y₂) (he : e.hom ≫ j₂ = j₁) :
    IsIso (Scheme.Hom.fromNormalization j₁) := by
  have H₁ : j₁ = (e.hom ≫ j₂.toNormalization) ≫ j₂.fromNormalization := by simp [he]
  have H₂ : j₂ = (e.inv ≫ j₁.toNormalization) ≫ j₁.fromNormalization := by
    simp [← he]
  let D := j₁.normalizationDesc (e.hom ≫ j₂.toNormalization) j₂.fromNormalization H₁
  let D' := j₂.normalizationDesc (e.inv ≫ j₁.toNormalization) j₁.fromNormalization H₂
  have hD : D ≫ j₂.fromNormalization = j₁.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hD' : D' ≫ j₁.fromNormalization = j₂.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp _ _ _ _
  have hDD' : D ≫ D' = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext j₁ _ _ j₁.fromNormalization ?_ ?_ (by simp)
    · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
        Scheme.Hom.toNormalization_normalizationDesc]
      simp
    · rw [Category.assoc, hD', hD]
  have hD'D : D' ≫ D = 𝟙 _ := by
    refine Scheme.Hom.normalization.hom_ext j₂ _ _ j₂.fromNormalization ?_ ?_ (by simp)
    · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
        Scheme.Hom.toNormalization_normalizationDesc]
      simp
    · rw [Category.assoc, hD, hD']
  haveI : IsIso D := ⟨D', hDD', hD'D⟩
  rw [← hD]
  infer_instance

/-- The generic point of an integral scheme is not on a prime divisor. -/
private theorem genericPoint_notMem_support_primeDivisor {X : Scheme.{u}} [IsIntegral X]
    (E : AlgebraicGeometry.PrimeDivisor X) : genericPoint X ∉ E.support := by
  intro h
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr h)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)

/-- If `f : W ⟶ B` is smooth and `D_W = f⁻¹(D_B)_red`, then the base change of `(W, D_W, f)`
along a base modification `β : (B'', D'') ⟶ (B, D_B)` is the fibre product `W ×_B B''`, with
the two projections and with boundary the reduced preimage of `D''`. -/
@[mmp "lem_tzn1_base_change_strict"]
public theorem isNormalizedBaseChange_pullback_of_smooth {k : Type u} [Field k]
    {B B'' W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sB'' : B'' ⟶ Spec (.of k)}
    {D_B : Mori.Divisor B} {D'' : Mori.Divisor B''} {β : B'' ⟶ B}
    (hβ : IsBaseModification sB sB'' D_B D'' β) (f : W ⟶ B) [Smooth f]
    {DW : W.IdealSheafData}
    (hDW : DW = Scheme.IdealSheafData.vanishingIdeal (D_B.supp.preimage f.continuous)) :
    IsNormalizedBaseChange f DW β D'' (pullback.fst f β) (pullback.snd f β)
      (Scheme.IdealSheafData.vanishingIdeal
        (D''.supp.preimage (pullback.snd f β).continuous)) := by
  classical
  have hvar : AlgebraicGeometry.IsVariety k sB'' := hβ.isSNCBase_source.isVariety
  haveI : IsIntegral B'' := hvar.toIsIntegral
  haveI : LocallyOfFiniteType sB'' := hvar.toLocallyOfFiniteType
  haveI : Smooth sB'' := (Mori.isSmoothScheme_iff sB'').mp hβ.isSNCBase_source.isSmoothScheme
  haveI : IsNormal B'' := isNormal_of_smooth_over_field sB''
  haveI : IsLocallyNoetherian B'' := LocallyOfFiniteType.isLocallyNoetherian sB''
  haveI : IsLocallyNoetherian (pullback f β) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f β)
  let V : B''.Opens := D''.supp.compl
  have hη : genericPoint B'' ∈ V := by
    intro hmem
    obtain ⟨E, -, hE⟩ := Mori.DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact genericPoint_notMem_support_primeDivisor E hE
  haveI : Nonempty V := ⟨⟨_, hη⟩⟩
  haveI : QuasiCompact V.ι := inferInstance
  haveI : QuasiSeparated V.ι := instQuasiSeparatedOfMonoScheme _
  have h0 := isIso_fromNormalization_opens_ι V
  haveI : QuasiCompact (pullback.snd f β ⁻¹ᵁ V).ι := inferInstance
  haveI : QuasiSeparated (pullback.snd f β ⁻¹ᵁ V).ι := instQuasiSeparatedOfMonoScheme _
  haveI : QuasiCompact (pullback.snd V.ι (pullback.snd f β)) := inferInstance
  haveI : QuasiSeparated (pullback.snd V.ι (pullback.snd f β)) :=
    instQuasiSeparatedOfMonoScheme _
  haveI : IsIso (Scheme.Hom.fromNormalization (pullback.snd V.ι (pullback.snd f β))) := by
    rw [← Scheme.Hom.normalizationPullback_snd V.ι (pullback.snd f β)]
    infer_instance
  have hsq := isPullback_morphismRestrict (pullback.snd f β) V
  haveI : IsIso (Scheme.Hom.fromNormalization (pullback.snd f β ⁻¹ᵁ V).ι) :=
    isIso_fromNormalization_of_iso _ _ hsq.isoPullback hsq.isoPullback_hom_snd
  refine ⟨inferInstance, (asIso (Scheme.Hom.fromNormalization (pullback.snd f β ⁻¹ᵁ V).ι)).symm,
    ?_, ?_, ?_⟩
  · simp
  · simp
  · refine congrArg Scheme.IdealSheafData.vanishingIdeal ?_
    symm
    refine sup_eq_right.mpr fun x hx => ?_
    rw [← SetLike.mem_coe, Closeds.coe_preimage] at hx ⊢
    rw [Set.mem_preimage, hDW, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      Closeds.coe_preimage, Set.mem_preimage] at hx
    have hcomm : f (pullback.fst f β x) = β (pullback.snd f β x) := by
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
    refine hβ.preimage_supp_subset ?_
    rw [Set.mem_preimage, ← hcomm]
    exact hx

end MMP
