module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.SNC
public import MMP.AlgebraicGeometry.Resolution.SNCPullback
public import MMP.AlgebraicGeometry.Resolution.SNCWeight.StratumBlowup
public import MMP.AlgebraicGeometry.Resolution.OneBlowupTotalTransform
public import MMP.AlgebraicGeometry.Vanishing.SncTorsionFreeness
public import MMP.AlgebraicGeometry.Resolution.DisjoiningSequence

/-!
Helpers of card `lem_tsr_sing_etale_snc`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_tsr_sing_etale_snc` is a card.
-/

@[expose] public section

namespace Helpers_lem_tsr_sing_etale_snc

universe u

open CategoryTheory AlgebraicGeometry




/-- A prime divisor contained in a closed set of pure codimension one is one of its irreducible
components. -/
theorem mem_componentsOf_of_support_subset {X : Scheme.{u}} {S : Set X} (hS : IsClosed S)
    (hpure : MMP.Mori.IsPureCodimOne (⟨S, hS⟩ : TopologicalSpace.Closeds X))
    (P : MMP.Mori.PrimeDivisor X) (hP : (P.support : Set X) ⊆ S) :
    (P.support : Set X) ∈ MMP.Resolution.componentsOf S := by
  have hηS : P.genericPoint ∈ S :=
    hP (by rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl)
  obtain ⟨W, hW, hηW⟩ := MMP.Resolution.exists_mem_componentsOf hηS
  have hWcl : IsClosed W := MMP.Resolution.isClosed_of_mem_componentsOf hS hW
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hW.1.1 hWcl
  have hmax : Maximal (fun W' : TopologicalSpace.IrreducibleCloseds X => (W' : Set X) ⊆ S)
      ⟨W, hW.1.1, hWcl⟩ :=
    ⟨hW.1.2, fun W' hW' hle => hW.2 ⟨W'.isIrreducible, hW'⟩ hle⟩
  have hcod := hpure _ hmax
  have hξc : Order.coheight ξ = 1 := by
    rw [← Stacks.Divisors.PrimeDivisor.codimension_closureSingleton]
    convert hcod using 2
    ext1
    exact hξ.def
  set Q := AlgebraicGeometry.PrimeDivisor.ofCoheightOne ξ hξc with hQ
  have hQs : (Q.support : Set X) = W := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne]
    exact hξ.def
  have hPQ : (P.support : Set X) ⊆ Q.support := by
    rw [hQs, AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact closure_minimal (Set.singleton_subset_iff.mpr hηW) hWcl
  have hPQe := MMP.Fourfold.SNCWeight.PrimeDivisorUnion.eq_of_support_subset hPQ
  rw [hPQe, hQs]
  exact hW

/-- A divisor whose components are members of an snc family is snc. -/
theorem isSNC_of_isSNCFamily {k : Type u} [Field k] {X : Scheme.{u}}
    {s : X ⟶ Spec (.of k)} {ι : Type*} {F : ι → X.IdealSheafData}
    (hF : MMP.Resolution.IsSNCFamily s F)
    {R : Type*} [Zero R] (D : MMP.Mori.DivisorWithCoeffs R X)
    (hD : ∀ P ∈ D.support, ∃ i, F i = P.idealSheaf) :
    MMP.Mori.DivisorWithCoeffs.IsSNC s D := by
  choose g hg using hD
  refine ⟨fun P hP => ?_, fun x => ?_⟩
  · rw [← hg P hP]; exact (hF.1 _).2.2
  · obtain ⟨n, w, c, hw, hc, hinj⟩ := hF.2 x
    have hmem : ∀ P : {P : MMP.Mori.PrimeDivisor X // P ∈ D.support ∧ x ∈ P.support},
        x ∈ (F (g P.1 P.2.1)).support := fun P => by rw [hg]; exact P.2.2
    refine ⟨n, w, fun P => c ⟨_, hmem P⟩, hw, fun P Q hPQ => ?_, fun P => ?_⟩
    · have h : g P.1 P.2.1 = g Q.1 Q.2.1 := congrArg Subtype.val (hinj hPQ)
      have : P.1.idealSheaf = Q.1.idealSheaf := by
        rw [← hg P.1 P.2.1, ← hg Q.1 Q.2.1, h]
      exact Subtype.ext (MMP.Mori.PrimeDivisor.ext_idealSheaf this)
    · have := hc ⟨_, hmem P⟩
      rwa [hg] at this

/-- At a point `y` where `T` is snc with coordinates `w` and indices `C`, the stalk at `y` of the
ideal of an irreducible component `V ∋ y` of the closed set `T` is `(w_c)` for some `c ∈ C`. -/
theorem exists_stalk_componentsFamily_eq {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {T : Set Y} (hT : IsClosed T) {y : Y} {n : ℕ}
    {w : Fin n → Y.presheaf.stalk y} {C : Finset (Fin n)}
    (hw : MMP.Mori.IsRegularSystemOfParameters w)
    (hTy : Y.fromSpecStalk y ⁻¹' T = ⋃ c ∈ C, PrimeSpectrum.zeroLocus {w c})
    (V : MMP.Resolution.componentsOf T) (hyV : y ∈ (V : Set Y)) :
    ∃ c ∈ C, IdealSheafData.stalk (MMP.Resolution.componentsFamily T V) y = Ideal.span {w c} ∧
      ∃ q : PrimeSpectrum (Y.presheaf.stalk y), (V : Set Y) = closure {Y.fromSpecStalk y q} ∧
        q.asIdeal = Ideal.span {w c} := by
  obtain ⟨ξ, hξT, hVξ⟩ := MMP.Resolution.Aux.exists_eq_closure_of_mem_componentsOf hT V.2
  have hξy : ξ ⤳ y := specializes_iff_mem_closure.mpr (hVξ ▸ hyV)
  obtain ⟨q, hq⟩ : ξ ∈ Set.range (Y.fromSpecStalk y) := by
    rw [Scheme.range_fromSpecStalk]; exact hξy
  have hstalk : IdealSheafData.stalk (MMP.Resolution.componentsFamily T V) y = q.asIdeal := by
    have : MMP.Resolution.componentsFamily T V = Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure ({Y.fromSpecStalk y q} : Set Y)) := by
      unfold MMP.Resolution.componentsFamily
      congr 1
      ext1
      rw [TopologicalSpace.Closeds.coe_closure, TopologicalSpace.Closeds.coe_closure, hq,
        ← hVξ, (MMP.Resolution.Aux.isClosed_of_mem_componentsOf hT V.2).closure_eq]
    rw [this]
    exact Stacks.Chow.idealStalk_vanishingIdeal_closure_fromSpecStalk y q
  have hqT : q ∈ Y.fromSpecStalk y ⁻¹' T := by
    rw [Set.mem_preimage, hq]; exact hξT
  rw [hTy] at hqT
  obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.1 hqT
  replace hwc : w c ∈ q.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).1 hwc (Set.mem_singleton _)
  let p' : PrimeSpectrum (Y.presheaf.stalk y) :=
    ⟨Ideal.span {w c}, MMP.Resolution.isPrime_span_singleton_of_isRegularSystemOfParameters hw c⟩
  have hp'q : p' ≤ q := (Ideal.span_singleton_le_iff_mem _).2 hwc
  have hp'T : p' ∈ Y.fromSpecStalk y ⁻¹' T := by
    rw [hTy]
    refine Set.mem_biUnion hc ?_
    rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
    exact Ideal.subset_span rfl
  have hsp : Y.fromSpecStalk y p' ⤳ ξ :=
    hq ▸ ((PrimeSpectrum.le_iff_specializes _ _).1 hp'q).map (Y.fromSpecStalk y).continuous
  have hsub : (V : Set Y) ⊆ closure {Y.fromSpecStalk y p'} := by
    rw [hVξ]
    exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hsp))
      isClosed_closure
  have hcl : closure {Y.fromSpecStalk y p'} = (V : Set Y) :=
    (V.2.2 ⟨isIrreducible_singleton.closure,
      closure_minimal (Set.singleton_subset_iff.2 hp'T) hT⟩ hsub).antisymm hsub
  have hpq : p' = q := by
    apply (Y.fromSpecStalk y).isEmbedding.injective
    rw [hq]
    refine Inseparable.eq ?_
    rw [inseparable_iff_closure_eq, hcl, hVξ]
  exact ⟨c, hc, hstalk.trans (by rw [← hpq]), q, hq ▸ hVξ, by rw [← hpq]⟩

theorem coe_support_componentsFamily {Y : Scheme.{u}} {D : Set Y} (hD : IsClosed D)
    (V : MMP.Resolution.componentsOf D) :
    ((MMP.Resolution.componentsFamily D V).support : Set Y) = (V : Set Y) := by
  unfold MMP.Resolution.componentsFamily
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_closure,
    (MMP.Resolution.Aux.isClosed_of_mem_componentsOf hD V.2).closure_eq]

/-- **A closed subset which is snc at every point has an snc family of components**, without
any finiteness of the set of components. -/
theorem isSNCFamily_componentsFamily_of_forall_isSNCAt {k : Type u} [Field k]
    [PerfectField k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType sY]
    {T : Set Y} (hT : IsClosed T) (h : ∀ y, MMP.Resolution.IsSNCAt T y) :
    MMP.Mori.IsPureCodimOne (⟨T, hT⟩ : TopologicalSpace.Closeds Y) ∧
      MMP.Resolution.IsSNCFamily sY (MMP.Resolution.componentsFamily T) := by
  classical
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  have hsupp := coe_support_componentsFamily hT
  have hpar : ∀ V : MMP.Resolution.componentsOf T, ∀ y ∈ (MMP.Resolution.componentsFamily T V).support,
      ∃ (m : ℕ) (w : Fin m → Y.presheaf.stalk y) (j : Fin m),
        MMP.Mori.IsRegularSystemOfParameters w ∧
          IdealSheafData.stalk (MMP.Resolution.componentsFamily T V) y = Ideal.span {w j} := by
    intro V y hy
    rw [← SetLike.mem_coe, hsupp] at hy
    obtain ⟨n, w, C, hw, hTy⟩ := h y
    obtain ⟨c, -, hc, -⟩ := exists_stalk_componentsFamily_eq hT hw hTy V hy
    exact ⟨n, w, c, hw, hc⟩
  have hpure : ∀ V : MMP.Resolution.componentsOf T,
      MMP.Mori.IsPureCodimOne (MMP.Resolution.componentsFamily T V).support :=
    fun V => MMP.Resolution.isPureCodimOne_support_of_stalk_eq_span_parameter _ (hpar V)
  refine ⟨?_, fun V =>
    ⟨Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _,
    hpure V, MMP.Resolution.isSmoothScheme_subscheme_of_stalk_eq_span_parameter sY _ (hpar V)⟩,
    fun y => ?_⟩
  · intro W hW
    have hWc : (W : Set Y) ∈ MMP.Resolution.componentsOf T := by
      refine ⟨⟨W.isIrreducible, hW.1⟩, fun S hS hWS => ?_⟩
      have := hW.2 (y := ⟨closure S, hS.1.closure, isClosed_closure⟩)
        (closure_minimal hS.2 hT) (hWS.trans subset_closure)
      exact subset_closure.trans this
    refine hpure ⟨W, hWc⟩ W ⟨?_, fun W' hW' _ => ?_⟩
    · change (W : Set Y) ⊆ ((MMP.Resolution.componentsFamily T ⟨W, hWc⟩).support : Set Y)
      rw [hsupp]
    · change (W' : Set Y) ⊆ ((MMP.Resolution.componentsFamily T ⟨W, hWc⟩).support : Set Y) at hW'
      rw [hsupp] at hW'
      exact hW'
  · obtain ⟨n, w, C, hw, hTy⟩ := h y
    have hmem : ∀ V : {V // y ∈ (MMP.Resolution.componentsFamily T V).support},
        y ∈ (V.1 : Set Y) := fun V => by
      have := V.2
      rwa [← SetLike.mem_coe, hsupp] at this
    choose c _ hc q hq hqc using fun V : {V // y ∈ (MMP.Resolution.componentsFamily T V).support} =>
      exists_stalk_componentsFamily_eq hT hw hTy V.1 (hmem V)
    refine ⟨n, w, c, hw, hc, fun V V' hVV' => ?_⟩
    have hqq : q V = q V' := PrimeSpectrum.ext ((hqc V).trans (by rw [hVV', hqc V']))
    apply Subtype.ext
    apply Subtype.ext
    rw [hq V, hq V', hqq]

/-- A divisor all of whose components lie in a closed subset which is snc at every point is snc. -/
theorem isSNC_of_forall_isSNCAt {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [LocallyOfFiniteType sX] {S : Set X} (hScl : IsClosed S)
    (hS : ∀ y, MMP.Resolution.IsSNCAt S y)
    {R : Type*} [Zero R] (Δ : MMP.Mori.DivisorWithCoeffs R X)
    (hΔ : ∀ P ∈ Δ.support, (P.support : Set X) ⊆ S) : Δ.IsSNC sX := by
  obtain ⟨hpure, hfam⟩ := isSNCFamily_componentsFamily_of_forall_isSNCAt sX hScl hS
  exact isSNC_of_isSNCFamily hfam Δ fun P hP =>
    ⟨⟨_, mem_componentsOf_of_support_subset hScl hpure P (hΔ P hP)⟩,
      MMP.Fourfold.SNCWeight.PrimeDivisorUnion.componentsFamily_eq_idealSheaf _ P rfl⟩

end Helpers_lem_tsr_sing_etale_snc
