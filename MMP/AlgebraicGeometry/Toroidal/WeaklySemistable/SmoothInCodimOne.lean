module
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.SmoothOffDivisor
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.VerticalPrimeFibreComponent
public import MMP.AlgebraicGeometry.Morphisms.Smooth.FlatSmoothFibre
public import MMP.AlgebraicGeometry.Morphisms.Smooth.GenericSmoothnessCharZero

/-!
# Weakly semistable morphisms are smooth in codimension one

Let $k$ be a field of characteristic zero, let $T$ be a variety over $k$ with a simple normal
crossings divisor $\Sigma_T \subset T$, and let $h \colon V \to T$ be a morphism of varieties
over $k$ that is weakly semistable with respect to $\Sigma_T$ and has reduced fibres
(`IsWeaklySemistableWithReducedFibres`). Then every point of $V$ of codimension at most one lies
in the smooth locus of $h$.

The restriction of $h$ to $h^{-1}(T \setminus \Sigma_T)$ is smooth, since $h$ is weakly
semistable. A point of $V$ of codimension one not lying over $T \setminus \Sigma_T$ is the generic
point $\eta_Q$ of a prime divisor $Q$ of $V$ whose image in $T$ is a prime divisor $P$ of $T$; then
$h(\eta_Q)$ is the generic point $\eta_P$ of $P$, and $\eta_Q$ is the generic point of an
irreducible component of the fibre $V_{\eta_P}$ of $h$ over $\eta_P$. The fibre $V_{\eta_P}$ is
reduced and the residue field $\kappa(\eta_P)$ has characteristic zero, so $V_{\eta_P}$ is smooth
over $\kappa(\eta_P)$ on a dense open subset. As $h$ is flat, $h$ is smooth at $\eta_Q$.

## Main results

* `IsWeaklySemistableWithReducedFibres.mem_smoothLocus_of_coheight_le_one`: a point of $V$ of
  codimension at most one lies in the smooth locus `h.smoothLocus`.

## Implementation notes

* The codimension of a point `x` is its coheight `Order.coheight x` in the specialization order
  of $V$, so that generic points of irreducible components have codimension `0` and generic
  points of prime divisors have codimension `1`.
* The open set where $h$ is smooth is Mathlib's `Scheme.Hom.smoothLocus`, which is defined for
  morphisms locally of finite presentation; local finite presentation of $h$ is an instance
  argument. It holds for every weakly semistable $h$, since $V$ and $T$ are of finite type over
  $k$.
* The theorem is stated over an arbitrary field of characteristic zero rather than over
  $\mathbb{C}$ as in Abramovich–Karu [AK00]; characteristic zero is what generic smoothness of
  reduced fibres requires.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP

open MMP.Mori

open TopologicalSpace in
/-- If a dense open subset of a Noetherian space is given, it contains every point whose closure
is an irreducible component. -/
private theorem mem_of_closure_mem_irreducibleComponents {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] {z : X} (hz : closure {z} ∈ irreducibleComponents X) {O : Set X}
    (hO : IsOpen O) (hd : Dense O) : z ∈ O := by
  classical
  set S : Set (Set X) := {C' | C' ∈ irreducibleComponents X ∧ C' ≠ closure {z}} with hS
  have hfin : S.Finite :=
    (NoetherianSpace.finite_irreducibleComponents (α := X)).subset (fun C hC => hC.1)
  set W := (⋃ C' ∈ S, C')ᶜ with hW
  have hWo : IsOpen W :=
    (hfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents C hC.1).isOpen_compl
  have hzW : z ∈ W := by
    intro hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨C', hC', hzC'⟩ := hmem
    apply hC'.2
    have : closure {z} ⊆ C' :=
      closure_minimal (by simpa using hzC') (isClosed_of_mem_irreducibleComponents C' hC'.1)
    exact (hz.eq_of_le hC'.1.1 this).symm
  obtain ⟨y, hyW, hyO⟩ := hd.inter_open_nonempty W hWo ⟨z, hzW⟩
  have hyc : irreducibleComponent y = closure {z} := by
    by_contra hne
    exact hyW (by
      simp only [Set.mem_iUnion]
      exact ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y, hne⟩,
        mem_irreducibleComponent⟩)
  have hy : y ∈ closure {z} := hyc ▸ mem_irreducibleComponent
  exact (specializes_iff_mem_closure.2 hy).mem_open hO hyO

/-- The residue fields of a scheme over a field of characteristic zero have characteristic zero. -/
private theorem charZero_residueField {k : Type u} [Field k] [CharZero k] {T : Scheme.{u}}
    (sT : T ⟶ Spec (.of k)) (t : T) :
    CharZero (IsLocalRing.ResidueField (T.presheaf.stalk t)) := by
  let φ : k →+* IsLocalRing.ResidueField (T.presheaf.stalk t) :=
    (IsLocalRing.residue (T.presheaf.stalk t)).comp
      ((T.presheaf.germ ⊤ t trivial).hom.comp
        (sT.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))
  exact charZero_of_injective_ringHom (f := φ) φ.injective

/-- The fibres of a weakly semistable morphism are Noetherian spaces. -/
private theorem noetherianSpace_fiber {k : Type u} [Field k] {V T : Scheme.{u}}
    {sT : T ⟶ Spec (.of k)} {DT : Divisor T} {h : V ⟶ T}
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) (t : T) :
    TopologicalSpace.NoetherianSpace (h.fiber t) := by
  haveI : LocallyOfFiniteType (h ≫ sT) := hh.isNormalVariety.1.toLocallyOfFiniteType
  haveI : QuasiCompact (h ≫ sT) := hh.isNormalVariety.1.toQuasiCompact
  haveI : CompactSpace V := by
    have := QuasiCompact.isCompact_preimage (f := h ≫ sT) Set.univ isOpen_univ isCompact_univ
    exact ⟨by simpa using this⟩
  haveI : IsLocallyNoetherian (Spec (.of k)) := inferInstance
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (h ≫ sT)
  haveI : IsNoetherian V := ⟨⟩
  haveI : TopologicalSpace.NoetherianSpace (h ⁻¹' {t}) := TopologicalSpace.NoetherianSpace.set _
  exact (TopologicalSpace.noetherianSpace_iff_of_homeomorph (h.fiberHomeo t)).2 inferInstance

/-- The generic point of an integral scheme lies outside the support of any divisor. -/
private theorem genericPoint_notMem_supp {X : Scheme.{u}} [IsIntegral X] (D : Divisor X) :
    genericPoint X ∉ D.supp := by
  intro hmem
  obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.1 hmem
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have h3 : genericPoint X = E.genericPoint :=
    ((genericPoint_specializes _).antisymm (specializes_iff_mem_closure.mpr hE)).eq
  have := E.coheight_genericPoint
  rw [← h3, Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y] at this
  exact absurd this (by decide)

/-- **Weakly semistable morphisms are smooth in codimension one.** If `h : V ⟶ T` is weakly
semistable with respect to the snc divisor `Σ_T` over a field of characteristic zero, then every
point of `V` of codimension at most one lies in the smooth locus of `h`. -/
@[mmp "lem_msp_codim_one_smooth"]
public theorem IsWeaklySemistableWithReducedFibres.mem_smoothLocus_of_coheight_le_one
    {k : Type u} [Field k] [CharZero k] {V T : Scheme.{u}} {sT : T ⟶ Spec (.of k)}
    {DT : Divisor T} {h : V ⟶ T} [LocallyOfFinitePresentation h]
    (hh : IsWeaklySemistableWithReducedFibres sT DT h) {x : V} (hx : Order.coheight x ≤ 1) :
    x ∈ h.smoothLocus := by
  haveI : IsIntegral T := hh.isSNCPair.isVariety.toIsIntegral
  haveI : Flat h := hh.flat
  haveI : LocallyOfFiniteType (h ≫ sT) := hh.isNormalVariety.1.toLocallyOfFiniteType
  by_cases hU : h x ∈ (DT.supp.compl : T.Opens)
  · have hs : Smooth (h ∣_ DT.supp.compl) := hh.smooth_morphismRestrict
    have hs2 : Smooth ((h ⁻¹ᵁ DT.supp.compl).ι ≫ h) := by
      rw [← morphismRestrict_ι]
      infer_instance
    have h3 := Scheme.Hom.smoothLocus_eq_top ((h ⁻¹ᵁ DT.supp.compl).ι ≫ h)
    rw [← Scheme.Hom.preimage_smoothLocus_eq] at h3
    have : (⟨x, hU⟩ : h ⁻¹ᵁ DT.supp.compl) ∈
        (h ⁻¹ᵁ DT.supp.compl).ι ⁻¹ᵁ h.smoothLocus := by rw [h3]; trivial
    exact this
  · have hxs : h x ∈ DT.supp := by
      by_contra hn
      exact hU hn
    have hnotgen : h x ≠ genericPoint T := fun heq =>
      genericPoint_notMem_supp DT (heq ▸ hxs)
    have h1 : Order.coheight x = 1 := by
      refine le_antisymm hx ?_
      by_contra hlt
      have h0 : Order.coheight x = 0 := by
        rw [not_le] at hlt
        exact ENat.lt_one_iff_eq_zero.1 hlt
      rw [Order.coheight_eq_zero] at h0
      obtain ⟨x', hx'x, hx'⟩ := Flat.generalizingMap h
        (show genericPoint T ⤳ h x from genericPoint_specializes _)
      have : x' ≤ x := h0 (show x ≤ x' from hx'x)
      have hxx : x' = x := ((show x ⤳ x' from this).antisymm hx'x).eq.symm
      exact hnotgen (hxx ▸ hx')
    let Q : Mori.PrimeDivisor V := AlgebraicGeometry.PrimeDivisor.ofCoheightOne x h1
    have hQx : Mori.PrimeDivisor.genericPoint Q = x :=
      AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne x h1
    have hvert : ¬ Mori.PrimeDivisor.IsHorizontal h Q := by
      intro hd
      apply hnotgen
      have hsub : h '' (Q.support : Set V) ⊆ closure {h x} := by
        rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
        refine (image_closure_subset_closure_image h.continuous).trans ?_
        rw [Set.image_singleton]
        have hQx' : AlgebraicGeometry.PrimeDivisor.genericPoint Q = x := hQx
        rw [hQx']
      have hgp : IsGenericPoint (h x) (Set.univ : Set T) := by
        have := (hd.mono hsub).closure_eq
        rwa [closure_closure] at this
      exact hgp.eq (genericPoint_spec T)
    have hcomp : closure {h.asFiber x} ∈ irreducibleComponents (h.fiber (h x)) := by
      have := hh.closure_asFiber_genericPoint_mem_irreducibleComponents Q hvert
      rwa [hQx] at this
    haveI := hh.isReduced_fiber (h x)
    haveI : CharZero (IsLocalRing.ResidueField (T.presheaf.stalk (h x))) :=
      charZero_residueField sT (h x)
    haveI : TopologicalSpace.NoetherianSpace (h.fiber (h x)) := noetherianSpace_fiber hh (h x)
    haveI : LocallyOfFiniteType h := locallyOfFiniteType_of_comp h sT
    have hl : LocallyOfFiniteType (h.fiberToSpecResidueField (h x)) := by
      unfold Scheme.Hom.fiberToSpecResidueField
      exact MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
        (IsPullback.of_hasPullback h (T.fromSpecResidueField (h x))) ‹_›
    obtain ⟨hO, hd⟩ := @Scheme.Hom.isOpen_dense_smoothLocus_of_charZero
      (IsLocalRing.ResidueField (T.presheaf.stalk (h x))) _ _ _ _
      (h.fiberToSpecResidueField (h x)) hl
    haveI : IsLocallyNoetherian (Spec (T.residueField (h x))) := inferInstance
    haveI : LocallyOfFinitePresentation (h.fiberToSpecResidueField (h x)) :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 hl
    have hz := (Scheme.Hom.mem_smoothLocus (f := h.fiberToSpecResidueField (h x))).1
      (mem_of_closure_mem_irreducibleComponents hcomp hO hd)
    refine Scheme.Hom.mem_smoothLocus_of_flat_of_formallySmooth_fiber h x ?_ hz
    exact Flat.stalkMap h x

end MMP

end
