module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Prechart
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.Etale.PureCodimOneDescent
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.BoundaryVertical
public import MMP.AlgebraicGeometry.Toric.Normal

/-!
# Weakly semistable precharts suffice for weak semistability

Let `B` be a scheme over a field `k` with a divisor `D_B`, and let `f : X → B` be a morphism from a
variety such that every closed point of `X` has a weakly semistable prechart
(`WeaklySemistablePrechart`). Then `X` is a normal variety, `f⁻¹(Supp D_B)` is the support of the
divisor `D_X = f⁻¹(Supp D_B)_red` (`Mori.preimageDivisor`), and `f` is weakly semistable over
`(B, D_B)` (`IsWeaklySemistable`).

## Main results

* `isWeaklySemistable_of_forall_weaklySemistablePrechart`: a morphism from a variety with a weakly
  semistable prechart at every closed point is weakly semistable, and its source is normal.

## Implementation notes

In [AK00], weak semistability is defined only for a morphism from a normal variety `X`, and a
toroidal morphism with respect to `(D_X, D_B)` only when `f⁻¹(Supp D_B) ⊆ Supp D_X`. Since
`IsWeaklySemistable` does not include these assumptions,
`isWeaklySemistable_of_forall_weaklySemistablePrechart` asserts them as part of its conclusion: `X`
is normal, and `f⁻¹(Supp D_B) = Supp D_X`.

`isWeaklySemistable_of_forall_weaklySemistablePrechart` holds over an arbitrary field `k`, and
`(B, D_B)` need not be an snc pair (`IsSNCPair`): the only conditions on `B` are those of the snc
chart (`IsSNCChart`) contained in each weakly semistable prechart.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

section Aux

open CategoryTheory.Limits TensorProduct TopologicalSpace

/-- Components of the zero locus of a section which does not vanish identically on an integral
locally Noetherian scheme have codimension one (Krull's principal ideal theorem). -/
private lemma coheight_eq_one_of_maximal_zeroLocus {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] (F : Γ(W, ⊤)) (hF : ((W.basicOpen F : W.Opens) : Set W).Nonempty)
    (T : IrreducibleCloseds W)
    (hT : Maximal (fun S : Set W => IsIrreducible S ∧ S ⊆ W.zeroLocus {F}) (T : Set W)) :
    Order.coheight T = 1 := by
  classical
  set e := irreducibleSetEquivPoints (α := W) with he
  set ζ : W := e T with hζ
  have hTe : e.symm ζ = T := e.symm_apply_apply T
  have hTζ : (T : Set W) = closure {ζ} := by rw [← hTe]; rfl
  have hζF : ζ ∈ W.zeroLocus {F} := hT.1.2 (hTζ ▸ subset_closure rfl)
  have hcoh : Order.coheight T = Order.coheight ζ := by
    rw [← hTe, Order.coheight_orderIso]
  rw [hcoh]
  have hlow : 1 ≤ Order.coheight ζ := by
    have hη : genericPoint W ∈ (W.basicOpen F : Set W) := by
      rw [(genericPoint_spec W).mem_open_set_iff (W.basicOpen F).isOpen]
      simpa using hF
    have hne : genericPoint W ≠ ζ := by
      rintro h
      rw [h] at hη
      rw [Scheme.zeroLocus_singleton] at hζF
      exact hζF hη
    have hsp : genericPoint W ⤳ ζ := by
      rw [specializes_iff_mem_closure, (genericPoint_spec W).def]
      exact Set.mem_univ _
    have hlt : ζ < genericPoint W :=
      lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp)
        (fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm hsp).eq.symm)
    have : 0 < Order.coheight ζ := Order.coheight_pos.mpr (not_isMax_iff.mpr ⟨_, hlt⟩)
    exact Order.one_le_iff_pos.mpr this
  have hup : Order.coheight ζ ≤ 1 := by
    obtain ⟨_, ⟨U, hU', rfl⟩, hζU, -⟩ :=
      (Scheme.isBasis_affineOpens W).exists_subset_of_mem_open (Set.mem_univ ζ) isOpen_univ
    have hU : IsAffineOpen U := hU'
    haveI : IsNoetherianRing Γ(W, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    set p := hU.primeIdealOf ⟨ζ, hζU⟩ with hp
    haveI := hU.isLocalization_stalk ⟨ζ, hζU⟩
    set FU : Γ(W, U) := (W.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom F with hFU
    have hzl : W.zeroLocus {FU} = W.zeroLocus {F} ∪ (U : Set W)ᶜ := by
      rw [← Scheme.zeroLocus_map W (le_top : U ≤ ⊤) {F}, Set.image_singleton]
    have hmin : p.asIdeal ∈ (Ideal.span {FU}).minimalPrimes := by
      refine ⟨⟨p.isPrime, ?_⟩, ?_⟩
      · rw [Ideal.span_singleton_le_iff_mem]
        have : p ∈ hU.fromSpec ⁻¹' W.zeroLocus {FU} := by
          show hU.fromSpec p ∈ W.zeroLocus {FU}
          rw [hzl, hp, hU.fromSpec_primeIdealOf]; exact Or.inl hζF
        rw [hU.fromSpec_preimage_zeroLocus] at this
        have := (PrimeSpectrum.mem_zeroLocus _ _).mp this
        exact this (Set.mem_singleton _)
      · rintro q ⟨hq, hFq⟩ hqp
        let q' : PrimeSpectrum Γ(W, U) := ⟨q, hq⟩
        have hq'F : hU.fromSpec q' ∈ W.zeroLocus {F} := by
          have h1 : q' ∈ PrimeSpectrum.zeroLocus {FU} := by
            rw [PrimeSpectrum.mem_zeroLocus]
            exact Set.singleton_subset_iff.mpr (hFq (Ideal.mem_span_singleton_self FU))
          rw [← hU.fromSpec_preimage_zeroLocus] at h1
          have h1' : hU.fromSpec q' ∈ W.zeroLocus {FU} := h1
          rw [hzl] at h1'
          rcases h1' with h1' | h1'
          · exact h1'
          · exact absurd (hU.range_fromSpec ▸ ⟨q', rfl⟩) h1'
        have hle : q' ≤ p := hqp
        have hsp : hU.fromSpec q' ⤳ ζ := by
          have := ((PrimeSpectrum.le_iff_specializes _ _).mp hle).map hU.fromSpec.continuous
          rwa [hp, hU.fromSpec_primeIdealOf] at this
        have hcl : closure {hU.fromSpec q'} ⊆ W.zeroLocus {F} :=
          closure_minimal (Set.singleton_subset_iff.mpr hq'F) (Scheme.zeroLocus_isClosed _ _)
        have hsub : closure {ζ} ⊆ closure {hU.fromSpec q'} :=
          closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hsp))
            isClosed_closure
        have hle2 := hT.2 (y := closure {hU.fromSpec q'})
          ⟨isIrreducible_singleton.closure, hcl⟩ (hTζ ▸ hsub)
        have hsp' : ζ ⤳ hU.fromSpec q' :=
          specializes_iff_mem_closure.mpr (hTζ ▸ hle2 (subset_closure rfl))
        have heq : hU.fromSpec q' = ζ := (hsp.antisymm hsp').eq
        have : q' = p := by
          haveI := hU.isOpenImmersion_fromSpec
          apply hU.fromSpec.isOpenEmbedding.injective
          rw [heq, hp, hU.fromSpec_primeIdealOf]
        exact le_of_eq (by rw [hp] at this; exact (congrArg PrimeSpectrum.asIdeal this).symm)
    have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {FU}) _ hmin
    letI := TopCat.Presheaf.algebra_section_stalk W.presheaf (⟨ζ, hζU⟩ : U)
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal
      (W.presheaf.stalk ((⟨ζ, hζU⟩ : U) : W))
    have h3 := ringKrullDim_stalk_eq_coheight ζ
    rw [h2] at h3
    have h4 : ((p.asIdeal.height : ℕ∞) : WithBot ℕ∞) = ((Order.coheight ζ : ℕ∞) : WithBot ℕ∞) := h3
    have h5 : (p.asIdeal.height : ℕ∞) = Order.coheight ζ := by exact_mod_cast h4
    rw [← h5]; exact h1
  exact le_antisymm hup hlow

private lemma zeroLocus_spec_inv {A : Type u} [CommRing A] (a : A) :
    (Spec (.of A)).zeroLocus {(Scheme.ΓSpecIso (.of A)).inv a} =
      (PrimeSpectrum.zeroLocus {a} : Set (PrimeSpectrum A)) := by
  rw [Scheme.zeroLocus_singleton, basicOpen_eq_of_affine]
  exact (congrArg compl (PrimeSpectrum.basicOpen_eq_zeroLocus_compl a)).trans (compl_compl _)

/-- The preimage of the zero locus of a nonzero element of a domain under an open morphism from
an integral scheme is the zero locus of a section that does not vanish identically. -/
private lemma exists_section_zeroLocus_eq {W : Scheme.{u}} [IsIntegral W] {A : Type u} [CommRing A]
    [IsDomain A] (h : W ⟶ Spec (.of A)) (hopen : IsOpenMap h) (a : A) (ha : a ≠ 0) :
    ∃ F : Γ(W, ⊤), W.zeroLocus {F} = h ⁻¹' (PrimeSpectrum.zeroLocus {a} : Set (PrimeSpectrum A)) ∧
      ((W.basicOpen F : W.Opens) : Set W).Nonempty := by
  have hF : W.zeroLocus {h.appTop ((Scheme.ΓSpecIso (.of A)).inv a)} =
      h ⁻¹' (PrimeSpectrum.zeroLocus {a} : Set (PrimeSpectrum A)) := by
    rw [← zeroLocus_spec_inv, Scheme.preimage_zeroLocus, Set.image_singleton]
    rfl
  refine ⟨h.appTop ((Scheme.ΓSpecIso (.of A)).inv a), hF, ?_⟩
  obtain ⟨w₀⟩ : Nonempty W := inferInstance
  have h1 : (⊥ : PrimeSpectrum A) ∈ Set.range h := by
    have hy : h w₀ ∈ Set.range h := ⟨w₀, rfl⟩
    refine Specializes.mem_open ?_ hopen.isOpen_range hy
    exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨w, hw⟩ := h1
  refine ⟨w, ?_⟩
  by_contra hnot
  have : w ∈ W.zeroLocus {h.appTop ((Scheme.ΓSpecIso (.of A)).inv a)} := by
    rw [Scheme.zeroLocus_singleton]; exact hnot
  rw [hF] at this
  have h2 : (⊥ : PrimeSpectrum A) ∈ (PrimeSpectrum.zeroLocus {a} : Set (PrimeSpectrum A)) := by
    rw [← hw]; exact this
  rw [PrimeSpectrum.mem_zeroLocus] at h2
  exact ha (by simpa using h2 (Set.mem_singleton a))

private lemma preimage_homOfVector_zeroLocus {X S : Scheme.{u}} (f : X ⟶ S) {ι : Type u} [Fintype ι]
    (v : ι → Γ(X, ⊤)) :
    (AffineSpace.homOfVector f v).base ⁻¹'
        ((𝔸(ι; S)).zeroLocus {∏ j, AffineSpace.coord S j} : Set 𝔸(ι; S)) =
      X.zeroLocus {∏ j, v j} := by
  rw [Scheme.preimage_zeroLocus, Set.image_singleton]
  congr 2
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => AffineSpace.homOfVector_appTop_coord f v j

private lemma preimage_comp_homOfVector {Y S₀ : Scheme.{u}} {R : Type u} [CommRing R]
    (t : Y ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ S₀) {ι : Type u} [Fintype ι] (r : ι → R) :
    (t ≫ AffineSpace.homOfVector s (fun j => (Scheme.ΓSpecIso (.of R)).inv (r j))).base ⁻¹'
        ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀)) =
      t.base ⁻¹' (PrimeSpectrum.zeroLocus {∏ j, r j} : Set (PrimeSpectrum R)) := by
  have : (t ≫ AffineSpace.homOfVector s (fun j => (Scheme.ΓSpecIso (.of R)).inv (r j))).base ⁻¹'
        ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀)) =
      t.base ⁻¹' ((AffineSpace.homOfVector s
        (fun j => (Scheme.ΓSpecIso (.of R)).inv (r j))).base ⁻¹'
        ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) := rfl
  rw [this, preimage_homOfVector_zeroLocus, ← map_prod, zeroLocus_spec_inv]

private lemma preimage_eq_aux {X B V W Y S₀ : Scheme.{u}} (f : X ⟶ B) (q : V ⟶ B)
    (p : W ⟶ pullback f q) {ι : Type u} [Fintype ι] (s : V ⟶ S₀) (z : ι → Γ(V, ⊤))
    (T : Y ⟶ 𝔸(ι; S₀)) (c : W ⟶ pullback T (AffineSpace.homOfVector s z))
    (hc : c ≫ pullback.snd _ _ = p ≫ pullback.snd f q) (S : Set B)
    (hS : q.base ⁻¹' S = V.zeroLocus {∏ j, z j}) :
    (p ≫ pullback.fst f q).base ⁻¹' (f.base ⁻¹' S) =
      (c ≫ pullback.fst _ _).base ⁻¹'
        (T.base ⁻¹' ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) := by
  have h1 : (p ≫ pullback.fst f q).base ⁻¹' (f.base ⁻¹' S) =
      (p ≫ pullback.snd f q).base ⁻¹' (V.zeroLocus {∏ j, z j}) := by
    rw [← hS]
    have e1 : p ≫ pullback.fst f q ≫ f = p ≫ pullback.snd f q ≫ q := by rw [pullback.condition]
    exact congrArg (fun φ : W ⟶ B => φ.base ⁻¹' S) e1
  have h2 : (c ≫ pullback.fst _ _).base ⁻¹'
        (T.base ⁻¹' ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) =
      (c ≫ pullback.snd _ _).base ⁻¹' (V.zeroLocus {∏ j, z j}) := by
    rw [← preimage_homOfVector_zeroLocus s z]
    have e1 : c ≫ pullback.fst T (AffineSpace.homOfVector s z) ≫ T =
        c ≫ pullback.snd T (AffineSpace.homOfVector s z) ≫ AffineSpace.homOfVector s z := by
      rw [pullback.condition]
    exact congrArg (fun φ : W ⟶ 𝔸(ι; S₀) => φ.base ⁻¹'
      ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) e1
  rw [h1, h2, hc]

/-- The preimage in `W` of `f⁻¹(Supp D_B)` is the preimage of the toric boundary `∂X_σ`. -/
private lemma prechart_preimage_eq {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {x : X}
    (P : WeaklySemistablePrechart sB DB f x) :
    letI := P.addCommGroup
    (P.p ≫ pullback.fst f P.q).base ⁻¹' (f.base ⁻¹' (DB.supp : Set B)) =
      (P.c ≫ pullback.fst _ _).base ⁻¹'
        ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ P.N →ₗ[ℤ] Module.Dual ℤ P.N)
          P.σ).support : Set _) := by
  letI := P.addCommGroup
  haveI := P.free
  haveI := P.finite
  have hz : P.q.base ⁻¹' (DB.supp : Set B) =
      P.V.zeroLocus {∏ j : ULift.{u} (Fin P.n), P.z j.down} := by
    rw [P.isSNCChart.preimage_supp]
    congr 2
    exact (Fintype.prod_equiv Equiv.ulift _ _ (fun j => rfl)).symm
  rw [preimage_eq_aux f P.q P.p _ _ _ P.c P.c_snd (DB.supp : Set B) hz]
  congr 1
  refine (preimage_comp_homOfVector _ _ _).trans ?_
  have hv := P.isWeaklySemistable.preimage_toricMorphism_zeroLocus (k := k) (𝕜 := ℝ)
    P.isRationalPolyhedral P.salient (ψ := P.φ.dualMap) (fun _ _ => rfl) P.mapsTo
  rw [← hv]
  congr 3
  exact (Fintype.prod_equiv Equiv.ulift _ _ (fun j => rfl))

private lemma isNormal_of_etale_pullback {Y S V W : Scheme.{u}} [IsNormal Y] (T : Y ⟶ S)
    (Zm : V ⟶ S) [Smooth Zm] (c : W ⟶ pullback T Zm) [Etale c] : IsNormal W := by
  haveI : Smooth (pullback.fst T Zm) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback T Zm).flip ‹_›
  haveI : IsNormal (pullback T Zm) := isNormal_of_smooth (pullback.fst T Zm)
  exact isNormal_of_etale c

private lemma isOpenMap_comp_fst {Y S V W : Scheme.{u}} (T : Y ⟶ S)
    (Zm : V ⟶ S) [Smooth Zm] (c : W ⟶ pullback T Zm) [Etale c] :
    IsOpenMap (c ≫ pullback.fst T Zm) := by
  haveI : Smooth (pullback.fst T Zm) :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback T Zm).flip ‹_›
  haveI : UniversallyOpen (pullback.fst T Zm) := UniversallyOpen.of_flat (pullback.fst T Zm)
  haveI : UniversallyOpen c := UniversallyOpen.of_flat c
  exact (Scheme.Hom.isOpenMap (pullback.fst T Zm)).comp (Scheme.Hom.isOpenMap c)

private lemma isLocallyNoetherian_of_isVariety {k : Type u} [Field k] {W : Scheme.{u}}
    (s : W ⟶ Spec (.of k)) (h : AlgebraicGeometry.IsVariety k s) : IsLocallyNoetherian W := by
  haveI := h.toLocallyOfFiniteType
  exact LocallyOfFiniteType.isLocallyNoetherian s

/-- The étale neighbourhood of a weakly semistable prechart is normal. -/
private lemma prechart_isNormal {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {x : X}
    (P : WeaklySemistablePrechart sB DB f x) : IsNormal P.W := by
  letI := P.addCommGroup
  haveI := P.free
  haveI := P.finite
  haveI := P.isSNCChart.smooth
  haveI := P.etale_c
  haveI : IsNormal (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ P.N →ₗ[ℤ] Module.Dual ℤ P.N) (P.σ : Set (ℝ ⊗[ℤ] P.N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k LinearMap.id
      P.isRationalPolyhedral P.salient
  exact isNormal_of_etale_pullback _ _ P.c

/-- The components of the preimage of `f⁻¹(Supp D_B)` in the étale neighbourhood of a weakly
semistable prechart have codimension one. -/
private lemma prechart_coheight_eq_one {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {x : X}
    (P : WeaklySemistablePrechart sB DB f x) (C' : IrreducibleCloseds P.W)
    (hC' : Maximal (fun T : Set P.W => IsIrreducible T ∧
        T ⊆ (P.p ≫ pullback.fst f P.q).base ⁻¹' (f.base ⁻¹' (DB.supp : Set B))) (C' : Set P.W)) :
    Order.coheight C' = 1 := by
  letI := P.addCommGroup
  haveI := P.free
  haveI := P.finite
  haveI : IsIntegral P.W := P.isVariety.toIsIntegral
  haveI : IsLocallyNoetherian P.W := isLocallyNoetherian_of_isVariety _ P.isVariety
  haveI := P.isSNCChart.smooth
  haveI := P.etale_c
  obtain ⟨hχ, hbd⟩ := P.isWeaklySemistable.support_toricBoundary_eq_zeroLocus (k := k) (𝕜 := ℝ)
    P.isRationalPolyhedral P.salient (ψ := boundaryMonomialExponent P.φ) rfl
  haveI : IsDomain (AddMonoidAlgebra k (Module.Dual ℤ P.N)) :=
    (isLocalization_away_prod_X_and_isIntegrallyClosed_addMonoidAlgebra (k := k)
      (Module.Free.chooseBasis ℤ (Module.Dual ℤ P.N))).2.2.1
  have ha : (⟨AddMonoidAlgebra.of' k (Module.Dual ℤ P.N) (boundaryMonomialExponent P.φ), hχ⟩ :
      supportedSubalgebra k (toricMonoid ℝ
        (LinearMap.id : Module.Dual ℤ P.N →ₗ[ℤ] Module.Dual ℤ P.N) (P.σ : Set (ℝ ⊗[ℤ] P.N)))) ≠
      0 := by
    intro h0
    have := congrArg Subtype.val h0
    simp only [AddMonoidAlgebra.of'_apply] at this
    exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp this)
  obtain ⟨F, hF, hFne⟩ := exists_section_zeroLocus_eq (P.c ≫ pullback.fst _ _)
    (isOpenMap_comp_fst _ _ P.c) _ ha
  have e := prechart_preimage_eq P
  have hset : (P.p ≫ pullback.fst f P.q).base ⁻¹' (f.base ⁻¹' (DB.supp : Set B)) =
      P.W.zeroLocus {F} := by
    rw [hF]
    exact e.trans (congrArg (fun S => (P.c ≫ pullback.fst _ _).base ⁻¹' S) hbd)
  rw [hset] at hC'
  exact coheight_eq_one_of_maximal_zeroLocus F hFne C' hC'

/-- If every irreducible component of `f⁻¹(Z)` has codimension one, then `f⁻¹(Z)` is the support
of its divisorial part `f⁻¹(Z)_red`. -/
private lemma supp_preimageDivisor_eq {X B : Scheme.{u}} [NoetherianSpace X] (f : X ⟶ B)
    (Z : Closeds B)
    (hcod : ∀ T : IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (Z : Set B)) (T : Set X) →
        Order.coheight T = 1) :
    ((preimageDivisor f Z).supp : Set X) = f.base ⁻¹' (Z : Set B) := by
  classical
  set Z' : Set X := f.base ⁻¹' (Z : Set B) with hZ'
  have hZ'c : IsClosed Z' := Z.isClosed.preimage f.continuous
  obtain ⟨S, hSfin, hScl, hSirr, hSeq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ'c
  have hsub : ∀ T : Set X, IsIrreducible T → T ⊆ Z' → ∃ t ∈ S, T ⊆ t := by
    intro T hT hTZ
    rw [hSeq] at hTZ
    obtain ⟨z, hz, hTz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hT) hSfin.toFinset
      (fun z hz => hScl z (by simpa using hz)) (by simpa using hTZ)
    exact ⟨z, by simpa using hz, hTz⟩
  have hmaxS : ∀ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T → T ∈ S := by
    intro T hT
    obtain ⟨t, htS, hTt⟩ := hsub T hT.1.1 hT.1.2
    have htZ : t ⊆ Z' := hSeq ▸ Set.subset_sUnion_of_mem htS
    have := hT.2 ⟨hSirr t htS, htZ⟩ hTt
    exact (Set.Subset.antisymm hTt this) ▸ htS
  have hcover : ∀ y ∈ Z', ∃ T : Set X, Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') T ∧
      y ∈ T := by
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
  set Pr : AlgebraicGeometry.PrimeDivisor X → Prop := fun E =>
    Maximal (fun S' : Set X => IsIrreducible S' ∧ S' ⊆ Z') E.support with hPr
  have hinj : Set.InjOn (fun E : AlgebraicGeometry.PrimeDivisor X => E.support) {E | Pr E} := by
    intro E₁ _ E₂ _ h
    apply AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    simp only [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at h
    exact (inseparable_iff_closure_eq.mpr h).eq
  have hfin : {E : AlgebraicGeometry.PrimeDivisor X | Pr E}.Finite :=
    Set.Finite.of_injOn (f := fun E : AlgebraicGeometry.PrimeDivisor X => E.support)
      (fun E hE => hmaxS _ hE) hinj hSfin
  have hD : preimageDivisor f Z = ∑ E ∈ hfin.toFinset, Finsupp.single E (1 : ℤ) :=
    finsum_mem_eq_finite_toFinset_sum
      (fun E : AlgebraicGeometry.PrimeDivisor X => Finsupp.single E (1 : ℤ)) hfin
  have hcoeff : ∀ E : AlgebraicGeometry.PrimeDivisor X,
      (preimageDivisor f Z).coeff E ≠ 0 ↔ Pr E := by
    intro E
    rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    simp only [Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp [hfin.mem_toFinset]
  ext y
  rw [SetLike.mem_coe, DivisorWithCoeffs.mem_supp_iff]
  refine ⟨fun ⟨E, hE, hyE⟩ => ((hcoeff E).mp hE).1.2 hyE, fun hy => ?_⟩
  obtain ⟨T, hT, hyT⟩ := hcover y hy
  have hTc : IsClosed T := closure_subset_iff_isClosed.mp
    (hT.2 ⟨hT.1.1.closure, closure_minimal hT.1.2 hZ'c⟩ subset_closure)
  let C : IrreducibleCloseds X := ⟨T, hT.1.1, hTc⟩
  have hC : Order.coheight C = 1 := hcod C hT
  set e := irreducibleSetEquivPoints (α := X) with he
  have hCe : e.symm (e C) = C := e.symm_apply_apply C
  have hCη : (T : Set X) = closure {e C} := by
    have : ((e.symm (e C) : IrreducibleCloseds X) : Set X) = T := by rw [hCe]; rfl
    rw [← this]; rfl
  have hco : Order.coheight (e C) = 1 := by rw [Order.coheight_orderIso]; exact hC
  refine ⟨AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco, ?_, ?_⟩
  · rw [hcoeff]
    show Maximal _ (AlgebraicGeometry.PrimeDivisor.ofCoheightOne (e C) hco).support
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
    exact hT
  · rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne, ← hCη]
    exact hyT

/-- The image of an étale morphism is open, so it contains every generization of its points. -/
private lemma mem_range_of_closure {W X : Scheme.{u}} (g : W ⟶ X) (hg : Etale g) {y x : X}
    (hxy : x ∈ closure ({y} : Set X)) (hx : x ∈ Set.range g) : y ∈ Set.range g := by
  haveI := hg
  haveI : UniversallyOpen g := UniversallyOpen.of_flat g
  exact (specializes_iff_mem_closure.mpr hxy).mem_open (Scheme.Hom.isOpenMap g).isOpen_range hx

/-- A weakly semistable cone has a surjective rational extension: every coordinate vector is
a rational multiple of the image of the generator of a ray. -/
private lemma baseChange_rat_surjective {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ) :
    Function.Surjective (φ.baseChange ℚ) := by
  classical
  have hbasis : ∀ j : Fin n, ((1 : ℚ) ⊗ₜ[ℤ] (Pi.single j (1 : ℤ) : Fin n → ℤ)) ∈
      LinearMap.range (φ.baseChange ℚ) := by
    intro j
    obtain ⟨ρ, v, -, -, -, m, hm, hv⟩ := hws.1.2 j
    refine ⟨(1 / (m : ℚ)) ⊗ₜ[ℤ] v, ?_⟩
    rw [LinearMap.baseChange_tmul, hv]
    have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have : (Pi.single j m : Fin n → ℤ) = m • (Pi.single j 1 : Fin n → ℤ) := by
      ext i; by_cases h : i = j <;> simp [Pi.single_apply, h]
    rw [this, ← TensorProduct.smul_tmul, zsmul_eq_mul]
    congr 1
    field_simp
  rw [← LinearMap.range_eq_top]
  refine eq_top_iff.mpr fun y _ => ?_
  induction y using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | tmul r u =>
    have hu : u = ∑ j, u j • (Pi.single j 1 : Fin n → ℤ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu, TensorProduct.tmul_sum]
    refine sum_mem fun j _ => ?_
    rw [TensorProduct.tmul_smul]
    have : (r ⊗ₜ[ℤ] (Pi.single j 1 : Fin n → ℤ)) =
        r • ((1 : ℚ) ⊗ₜ[ℤ] (Pi.single j 1 : Fin n → ℤ)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact zsmul_mem (Submodule.smul_mem _ r (hbasis j)) _

end Aux

/-- Let `f : X ⟶ B` be a morphism from a variety such that every closed point of `X` has a weakly
semistable prechart. Then `X` is a normal variety, `f⁻¹(Supp D_B)` is the support of
`f⁻¹(Supp D_B)_red`, and `f` is weakly semistable over `(B, D_B)`. -/
@[mmp "lem_tsr_ws_prechart_criterion"]
public theorem isWeaklySemistable_of_forall_weaklySemistablePrechart {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    (hX : AlgebraicGeometry.IsVariety k (f ≫ sB))
    (h : ∀ x ∈ closedPoints X, Nonempty (WeaklySemistablePrechart sB DB f x)) :
    IsNormalVariety k (f ≫ sB) ∧
      ((preimageDivisor f DB.supp).supp : Set X) = f.base ⁻¹' (DB.supp : Set B) ∧
      IsWeaklySemistable sB DB f := by
  classical
  haveI := hX
  haveI hloc : IsLocallyNoetherian X := isLocallyNoetherian_of_isVariety _ hX
  haveI : LocallyOfFiniteType (f ≫ sB) := hX.toLocallyOfFiniteType
  haveI : QuasiCompact (f ≫ sB) := hX.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  have hetale : ∀ {x : X} (P : WeaklySemistablePrechart sB DB f x),
      Etale (P.p ≫ Limits.pullback.fst f P.q) := by
    intro x P
    haveI : Etale P.q := P.isSNCChart.etale
    haveI := P.etale_p
    infer_instance
  have hclosed : ∀ y : X, ∃ x ∈ closedPoints X, x ∈ closure ({y} : Set X) := by
    intro y
    obtain ⟨x, hx, hxc⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 (f ≫ sB)
      (closure ({y} : Set X)) isClosed_closure ⟨y, subset_closure rfl⟩
    exact ⟨x, hxc, hx⟩
  have hcod : ∀ T : TopologicalSpace.IrreducibleCloseds X,
      Maximal (fun S : Set X => IsIrreducible S ∧ S ⊆ f.base ⁻¹' (DB.supp : Set B)) (T : Set X) →
        Order.coheight T = 1 := by
    intro T hT
    obtain ⟨x, hxT, hxc⟩ := (closedPoints_of_locallyOfFiniteType_field k).2.1 (f ≫ sB)
      (T : Set X) T.isClosed T.isIrreducible.nonempty
    obtain ⟨P⟩ := h x hxc
    haveI := hetale P
    exact MMP.Etale.coheight_eq_one_of_components_preimage (P.p ≫ Limits.pullback.fst f P.q)
      ⟨f.base ⁻¹' (DB.supp : Set B), DB.supp.isClosed.preimage f.continuous⟩
      (fun C' hC' => prechart_coheight_eq_one P C' hC') T hT ⟨x, hxT, P.w, P.fst_apply⟩
  have hsupp : ((preimageDivisor f DB.supp).supp : Set X) = f.base ⁻¹' (DB.supp : Set B) :=
    supp_preimageDivisor_eq f DB.supp hcod
  have hnormal : IsNormal X := by
    refine isNormal_of_forall_exists_flat fun y => ?_
    obtain ⟨x, hx, hxy⟩ := hclosed y
    obtain ⟨P⟩ := h x hx
    haveI := hetale P
    exact ⟨P.W, P.p ≫ Limits.pullback.fst f P.q, inferInstance, prechart_isNormal P,
      mem_range_of_closure _ (hetale P) hxy ⟨P.w, P.fst_apply⟩⟩
  refine ⟨⟨hX, hnormal⟩, hsupp, ?_⟩
  intro x hx
  obtain ⟨P⟩ := h x hx
  letI := P.addCommGroup
  refine ⟨{
    V := P.V, q := P.q, b' := P.b', n := P.n, z := P.z, i := P.i,
    isSNCChart := P.isSNCChart, N := P.N, addCommGroup := P.addCommGroup, free := P.free,
    finite := P.finite, σ := P.σ, isRationalPolyhedral := P.isRationalPolyhedral,
    salient := P.salient, φ := P.φ, mapsTo := P.mapsTo,
    surjective := baseChange_rat_surjective P.isWeaklySemistable, W := P.W, p := P.p,
    etale_p := P.etale_p, w := P.w, fst_apply := P.fst_apply, snd_apply := P.snd_apply,
    isVariety := P.isVariety, c := P.c, etale_c := P.etale_c, c_snd := P.c_snd,
    preimage_supp := ?_ }, ?_⟩
  · exact (congrArg (fun S => (P.p ≫ Limits.pullback.fst f P.q).base ⁻¹' S) hsupp).trans
      (prechart_preimage_eq P)
  · exact P.isWeaklySemistable

end MMP
