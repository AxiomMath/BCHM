module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Basic
public import MMP.AlgebraicGeometry.Resolution.SNCPullback
public import MMP.AlgebraicGeometry.Resolution.OrderUpperSemicontinuous
import MMP.AlgebraicGeometry.Morphisms.Smooth.ClosedFibreParameters
import MMP.AlgebraicGeometry.Resolution.OneBlowupTotalTransform

/-!
# Generic relative snc

For a dominant morphism `p : V ⟶ T` of varieties over a field `k` of characteristic zero, with `V`
smooth, and an snc divisor `G` on `V`, there is a dense open `T° ⊆ T_sm` of the smooth locus of `T`
over which `G` is *relatively snc*: at every closed point `x` of `p⁻¹(T°)`

* every component of `G` through `x` dominates `T`;
* `p` is smooth at `x`;
* the images of local equations at `x` of the components of `G` through `x` in the local ring
  `𝒪_{V_{p(x)},x}` of the fibre `V_{p(x)}` are part of a regular system of parameters.

The open `T°` is obtained by applying generic smoothness to `p` and to the restrictions of `p` to
the irreducible components of all intersections `⋂_{i ∈ I} Gᵢ` and removing the closures of the
images of the non-dominant strata; a smooth subvariety of codimension `c` of a smooth fibre is cut
out at a point by `c` members of a regular system of parameters.

## Main results

* `IsSNCDivisor.exists_dense_open_relativeSNC`: generic relative snc.

## Implementation notes

Kollár et al. work over `ℂ`; `exists_dense_open_relativeSNC` allows any field `k` of characteristic
zero. A point of the fibre `V_t = p.fiber t` is written as a point `z` of the scheme-theoretic
fibre, with image `x = p.fiberι t z` in `V`; the image of `p.fiberι t` is `p⁻¹(t)`. The local
equations of a component `E` of `G` through `x` are the generators of the stalk `ℐ_{E,x}` of its
ideal sheaf, and their images in `𝒪_{V_t,z}` are taken along the stalk map of `p.fiberι t`.
`exists_dense_open_relativeSNC` quantifies over every choice of local equations; since local
equations are determined up to units, a single choice would give an equivalent assertion.

The strata `⋂_{i ∈ I} Gᵢ` are the closed subschemes cut out by the sum of the ideal sheaves of the
components `Gᵢ`, and `T°` is the complement of the closure of the image of the non-smooth locus of
`p` and of each stratum over `T`, together with the closures of the images of the non-dominant
components of `G`. Rather than applying generic smoothness to the irreducible components of a
stratum, `exists_dense_open_relativeSNC` uses that the generic point of `T` does not lie in the
closure of the image of the non-smooth locus of the stratum: the local ring of `T` at its generic
point is a field of characteristic zero, and the strata are smooth over `k`, hence have regular
local rings. At a point `x` over `T°` the dimensions of the fibres of a stratum through `x` and of
`V` differ by the number of local equations at `x`, so that the local equations at `x` extend to a
regular system of parameters of the fibre `V_{p(x)}`.

## References

* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips]
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.IsSNCDivisor

open MMP.Mori

section Aux

open IsLocalRing

/-! ### Strata of a divisor -/

section Stratum

variable {V : Scheme.{u}}

/-- The ideal sheaf of the scheme-theoretic intersection of finitely many prime divisors. -/
private abbrev stratum (I : Finset (Mori.PrimeDivisor V)) : V.IdealSheafData :=
  I.sup fun E => E.idealSheaf

/-- The stalk of a stratum is the sum of the stalks of its components. -/
private lemma stalk_stratum (I : Finset (Mori.PrimeDivisor V)) (x : V) :
    IdealSheafData.stalk (stratum I) x = I.sup fun E => IdealSheafData.stalk E.idealSheaf x := by
  classical
  induction I using Finset.induction_on with
  | empty => exact IdealSheafData.stalk_bot x
  | insert F J _ ih =>
    have : stratum (insert F J) = F.idealSheaf ⊔ stratum J := Finset.sup_insert
    rw [this, IdealSheafData.stalk_sup, ih, Finset.sup_insert]

/-- A point lies on a stratum if and only if it lies on all its components. -/
private lemma mem_support_stratum {I : Finset (Mori.PrimeDivisor V)} {x : V} :
    x ∈ (stratum I).support ↔ ∀ E ∈ I, x ∈ E.support := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Scheme.IdealSheafData.support_bot,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    trivial
  | insert F J _ ih =>
    have : stratum (insert F J) = F.idealSheaf ⊔ stratum J := Finset.sup_insert
    rw [this, Scheme.IdealSheafData.support_sup, ← SetLike.mem_coe,
      TopologicalSpace.Closeds.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, ih,
      Finset.forall_mem_insert]
    rfl

variable {k : Type u} [Field k] {sV : V ⟶ Spec (.of k)} {G : Divisor V}

/-- At a closed point, the stalk of the intersection of finitely many components of an snc
divisor through the point is the quotient of a regular local ring by part of a regular system of
parameters. -/
private theorem stratum_data [IsLocallyNoetherian V] (hG : IsSNCDivisor sV G)
    (I : Finset (Mori.PrimeDivisor V)) (hI : ∀ E ∈ I, E ∈ G.support) {x : V}
    (hx : IsClosed ({x} : Set V)) (hxI : ∀ E ∈ I, x ∈ E.support) :
    ∃ n : ℕ, ringKrullDim (V.presheaf.stalk x) = n ∧ I.card ≤ n ∧
      IsRegularLocalRing (V.presheaf.stalk x) ∧
      IsRegularLocalRing (V.presheaf.stalk x ⧸ IdealSheafData.stalk (stratum I) x) ∧
      ringKrullDim (V.presheaf.stalk x ⧸ IdealSheafData.stalk (stratum I) x) =
        ((n - I.card : ℕ) : WithBot ℕ∞) := by
  classical
  obtain ⟨n, z, j, hz, hj, hst⟩ := hG.2.2 x hx
  haveI : IsRegularLocalRing (V.presheaf.stalk x) :=
    isRegularLocalRing_of_isRegularSystemOfParameters hz
  let c : I → Fin n := fun E => j ⟨E.1, hI E.1 E.2, hxI E.1 E.2⟩
  have hc : Function.Injective c := fun E E' h => Subtype.ext (Subtype.mk.inj (hj h))
  let s : Finset (Fin n) := Finset.univ.image c
  have hs : s.card = I.card := by rw [Finset.card_image_of_injective _ hc]; simp
  have hstalk : IdealSheafData.stalk (stratum I) x = Ideal.span (z '' s) := by
    rw [stalk_stratum]
    apply le_antisymm
    · refine Finset.sup_le fun E hE => ?_
      rw [hst ⟨E, hI E hE, hxI E hE⟩]
      refine Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨c ⟨E, hE⟩, ?_, rfl⟩)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨E, hE⟩, Finset.mem_univ _, rfl⟩)
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨⟨E, hE⟩, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
      refine Finset.le_sup (f := fun E => IdealSheafData.stalk E.idealSheaf x) hE ?_
      rw [hst ⟨E, hI E hE, hxI E hE⟩]
      exact Ideal.subset_span rfl
  obtain ⟨hreg, hdim, -⟩ :=
    MMP.Flips.ResolutionInputs.isRegularSystemOfParameters_quotient_image hz s
  rw [hs] at hdim
  refine ⟨n, hz.2, ?_, inferInstance, ?_, ?_⟩
  · rw [← hs]
    exact (Finset.card_le_univ s).trans (by simp)
  · rw [hstalk]; exact hreg
  · rw [hstalk]; exact hdim

/-- All local rings of a stratum of an snc divisor are regular. -/
private theorem isRegularLocalRing_stalk_stratum [PerfectField k] [LocallyOfFiniteType sV]
    [QuasiCompact sV] (hG : IsSNCDivisor sV G) (I : Finset (Mori.PrimeDivisor V))
    (hI : ∀ E ∈ I, E ∈ G.support) (c : (stratum I).subscheme) :
    IsRegularLocalRing ((stratum I).subscheme.presheaf.stalk c) := by
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian sV
  refine isRegularLocalRing_stalk_subscheme_of_forall_isClosed (sV := sV) (stratum I)
    (fun x hx hxD => ?_) c
  obtain ⟨n, -, -, -, hQ, -⟩ := stratum_data hG I hI hx (mem_support_stratum.mp hxD)
  exact hQ

end Stratum

section Good

variable {k : Type u} [Field k] [CharZero k] {V T : Scheme.{u}} {sV : V ⟶ Spec (.of k)}
  {sT : T ⟶ Spec (.of k)} {G : Divisor V}

/-- The dense open of the base over which the strata of the snc divisor are smooth. -/
private theorem exists_good_open [IsIntegral T] [LocallyOfFiniteType sV] [QuasiCompact sV]
    [LocallyOfFiniteType sT] (hV : Smooth sV) (p : V ⟶ T) (hp : p ≫ sT = sV)
    (hG : IsSNCDivisor sV G) :
    ∃ T₀ : T.Opens, Dense (T₀ : Set T) ∧ T₀ ≤ smoothLocus sT ∧
      (∀ E ∈ G.support, ∀ x ∈ E.support, p x ∈ T₀ → p E.genericPoint = genericPoint T) ∧
      (∀ x : V, p x ∈ T₀ → x ∈ smoothLocus p) ∧
      (∀ I : Finset (Mori.PrimeDivisor V), (∀ E ∈ I, E ∈ G.support) →
        ∀ w : (stratum I).subscheme, p ((stratum I).subschemeι w) ∈ T₀ →
          w ∈ smoothLocus ((stratum I).subschemeι ≫ p)) := by
  classical
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian sV
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  haveI : CompactSpace V := (quasiCompact_iff_compactSpace sV).mp inferInstance
  haveI : IsNoetherian V := ⟨⟩
  haveI : LocallyOfFiniteType p := by
    have : LocallyOfFiniteType (p ≫ sT) := by rw [hp]; infer_instance
    exact locallyOfFiniteType_of_comp p sT
  haveI : LocallyOfFinitePresentation p :=
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType p
  haveI hlfp : ∀ I : Finset (Mori.PrimeDivisor V),
      LocallyOfFinitePresentation ((stratum I).subschemeι ≫ p) := fun I =>
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType _
  set η : T := genericPoint T with hη
  let N : Set T := ((sT.smoothLocus : Set T))ᶜ
  let Bp : Set T := closure (p '' ((p.smoothLocus : Set V))ᶜ)
  let BE : Mori.PrimeDivisor V → Set T := fun E =>
    if p E.genericPoint = η then ∅ else closure {p E.genericPoint}
  let BI : Finset (Mori.PrimeDivisor V) → Set T := fun I =>
    closure (p '' ((stratum I).subschemeι ''
      (((stratum I).subschemeι ≫ p).smoothLocus : Set _)ᶜ))
  let Bad : Set T := N ∪ Bp ∪ (⋃ E ∈ G.support, BE E) ∪ (⋃ I ∈ G.support.powerset, BI I)
  have hreg : ∀ x : V, IsRegularLocalRing (V.presheaf.stalk x) :=
    isRegularLocalRing_stalk_of_smooth_over_field sV
  have hηN : η ∉ N := fun h => h (Scheme.Hom.genericPoint_mem_smoothLocus_of_perfectField sT)
  have hηBp : η ∉ Bp := by
    refine notMem_closure_image_of_forall_ne p.continuous
      (p.smoothLocus.isOpen.isClosed_compl) genericPoint_specializes ?_
    intro x hx hpx
    exact hx (mem_smoothLocus_of_eq_genericPoint sT p x hpx (hreg x))
  have hηBE : ∀ E, η ∉ BE E := by
    intro E
    by_cases h : p E.genericPoint = η
    · simp [BE, h]
    · simp only [BE, h, if_false]
      intro hmem
      have h1 : p E.genericPoint ⤳ η := specializes_iff_mem_closure.mpr hmem
      exact h ((h1.antisymm (genericPoint_specializes _)).eq)
  have hclBI : ∀ I, IsClosed ((stratum I).subschemeι ''
      (((stratum I).subschemeι ≫ p).smoothLocus : Set _)ᶜ) := fun I =>
    (stratum I).subschemeι.isClosedEmbedding.isClosedMap _
      (((stratum I).subschemeι ≫ p).smoothLocus.isOpen.isClosed_compl)
  have hηBI : ∀ I ∈ G.support.powerset, η ∉ BI I := by
    intro I hI
    have hI' : ∀ E ∈ I, E ∈ G.support := fun E hE => Finset.mem_powerset.mp hI hE
    refine notMem_closure_image_of_forall_ne p.continuous (hclBI I) genericPoint_specializes ?_
    rintro _ ⟨c, hc, rfl⟩ hpx
    exact hc (mem_smoothLocus_of_eq_genericPoint sT ((stratum I).subschemeι ≫ p) c hpx
      (isRegularLocalRing_stalk_stratum hG I hI' c))
  have hBadClosed : IsClosed Bad := by
    refine ((sT.smoothLocus.isOpen.isClosed_compl.union isClosed_closure).union ?_).union ?_
    · refine isClosed_biUnion_finset fun E _ => ?_
      by_cases h : p E.genericPoint = η
      · simp [BE, h]
      · simp only [BE, h, if_false]; exact isClosed_closure
    · exact isClosed_biUnion_finset fun I _ => isClosed_closure
  have hηBad : η ∉ Bad := by
    simp only [Bad, Set.mem_union, Set.mem_iUnion, not_or, not_exists]
    exact ⟨⟨⟨hηN, hηBp⟩, fun E _ => hηBE E⟩, fun I hI => hηBI I hI⟩
  let T₀ : T.Opens := ⟨Badᶜ, hBadClosed.isOpen_compl⟩
  refine ⟨T₀, T₀.isOpen.dense ⟨η, hηBad⟩, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [smoothLocus_eq_smoothLocus]
    by_contra hn
    exact ht (Or.inl (Or.inl (Or.inl hn)))
  · intro E hE x hx hpx
    by_contra hne
    refine hpx (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨E, hE, ?_⟩)))
    simp only [BE, hne, if_false]
    rw [PrimeDivisor.support_eq_closure] at hx
    exact map_mem_closure p.continuous hx (by simp)
  · intro x hx
    rw [smoothLocus_eq_smoothLocus]
    by_contra hn
    exact hx (Or.inl (Or.inl (Or.inr (subset_closure ⟨x, hn, rfl⟩))))
  · intro I hI w hw
    rw [smoothLocus_eq_smoothLocus]
    by_contra hn
    exact hw (Or.inr (Set.mem_iUnion₂.mpr ⟨I, Finset.mem_powerset.mpr hI, subset_closure
      ⟨_, ⟨w, hn, rfl⟩, rfl⟩⟩))

end Good

section Core

variable {k : Type u} [Field k] {V T : Scheme.{u}} {sV : V ⟶ Spec (.of k)} {G : Divisor V}

/-- The local algebra at a closed point `x` of `V` over the smooth locus: the local equations of
the components of `G` through `x` are part of a regular system of parameters of any ring
isomorphic to the closed fibre `𝒪_{V,x} / 𝔪_{p x} 𝒪_{V,x}`. -/
private theorem exists_rsop_of_stratum [IsLocallyNoetherian V] [IsLocallyNoetherian T]
    (hG : IsSNCDivisor sV G) (p : V ⟶ T) (x : V) (hxcl : IsClosed ({x} : Set V))
    (hxsm : x ∈ smoothLocus p) (I : Finset (Mori.PrimeDivisor V))
    (hII : ∀ E, E ∈ I ↔ (E ∈ G.support ∧ x ∈ E.support))
    (hstr : ∀ w : (stratum I).subscheme, (stratum I).subschemeι w = x →
      w ∈ smoothLocus ((stratum I).subschemeι ≫ p))
    {F : Type*} [CommRing F] [IsLocalRing F]
    (ε : V.presheaf.stalk x ⧸ Ideal.map (p.stalkMap x).hom
      (maximalIdeal (T.presheaf.stalk (p x))) ≃+* F)
    (g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ x ∈ E.support} → V.presheaf.stalk x)
    (hg : ∀ E, IdealSheafData.stalk E.1.idealSheaf x = Ideal.span {g E}) :
    ∃ (n : ℕ) (w : Fin n → F) (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ x ∈ E.support} →
      Fin n), IsRegularSystemOfParameters w ∧ Function.Injective j ∧
        ∀ E, ε (Ideal.Quotient.mk _ (g E)) = w (j E) := by
  classical
  have hxD : x ∈ (stratum I).support := mem_support_stratum.mpr fun E hE => ((hII E).mp hE).2
  obtain ⟨w, rfl⟩ : ∃ w : (stratum I).subscheme, (stratum I).subschemeι w = x := by
    rw [← Set.mem_range, Scheme.IdealSheafData.range_subschemeι]; exact hxD
  have hqw := hstr w rfl
  obtain ⟨hflatp, -⟩ := flat_and_isRegularLocalRing_closedFibre_of_mem_smoothLocus p hxsm
  obtain ⟨hflatq, hfibq⟩ :=
    flat_and_isRegularLocalRing_closedFibre_of_mem_smoothLocus ((stratum I).subschemeι ≫ p) hqw
  obtain ⟨n, hn, hrn, -, -, hQdim⟩ := stratum_data hG I
    (fun E hE => ((hII E).mp hE).1) hxcl (fun E hE => ((hII E).mp hE).2)
  let idx : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ (stratum I).subschemeι w ∈ E.support} ≃
      Fin I.card := (Equiv.subtypeEquivRight fun E => (hII E).symm).trans I.equivFin
  let h : Fin I.card → V.presheaf.stalk ((stratum I).subschemeι w) := fun i => g (idx.symm i)
  have hstalk : IdealSheafData.stalk (stratum I) ((stratum I).subschemeι w) =
      Ideal.span (Set.range h) := by
    rw [stalk_stratum]
    apply le_antisymm
    · refine Finset.sup_le fun E hE => ?_
      have hE' : E ∈ G.support ∧ (stratum I).subschemeι w ∈ E.support := (hII E).mp hE
      rw [hg ⟨E, hE'⟩]
      refine Ideal.span_mono (Set.singleton_subset_iff.mpr ⟨idx ⟨E, hE'⟩, ?_⟩)
      simp [h]
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hE := (idx.symm i).2
      have hmem : (idx.symm i).1 ∈ I := (hII _).mpr hE
      have := Finset.le_sup (f := fun E : Mori.PrimeDivisor V =>
        IdealSheafData.stalk E.idealSheaf ((stratum I).subschemeι w)) hmem
      refine this ?_
      rw [hg (idx.symm i)]
      exact Ideal.mem_span_singleton_self _
  letI algB : Algebra (T.presheaf.stalk (p ((stratum I).subschemeι w)))
      (V.presheaf.stalk ((stratum I).subschemeι w)) := (p.stalkMap _).hom.toAlgebra
  letI algB' : Algebra (T.presheaf.stalk (p ((stratum I).subschemeι w)))
      ((stratum I).subscheme.presheaf.stalk w) :=
    (((stratum I).subschemeι ≫ p).stalkMap w).hom.toAlgebra
  haveI : Module.Flat (T.presheaf.stalk (p ((stratum I).subschemeι w)))
      (V.presheaf.stalk ((stratum I).subschemeι w)) := hflatp
  haveI : Module.Flat (T.presheaf.stalk (p ((stratum I).subschemeι w)))
      ((stratum I).subscheme.presheaf.stalk w) := hflatq
  haveI : IsLocalHom (algebraMap (T.presheaf.stalk (p ((stratum I).subschemeι w)))
      (V.presheaf.stalk ((stratum I).subschemeι w))) :=
    inferInstanceAs (IsLocalHom (p.stalkMap _).hom)
  let π := ((stratum I).subschemeι.stalkMap w).hom
  have hπ : Function.Surjective π := (stratum I).subschemeι.stalkMap_surjective w
  have hcomp : π.comp (algebraMap (T.presheaf.stalk (p ((stratum I).subschemeι w)))
      (V.presheaf.stalk ((stratum I).subschemeι w))) =
        algebraMap (T.presheaf.stalk (p ((stratum I).subschemeι w)))
          ((stratum I).subscheme.presheaf.stalk w) := by
    ext a
    change π ((p.stalkMap _).hom a) = (((stratum I).subschemeι ≫ p).stalkMap w).hom a
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  haveI : IsNoetherianRing ((stratum I).subscheme.presheaf.stalk w) :=
    isNoetherianRing_of_surjective _ _ π hπ
  have hB' : ringKrullDim ((stratum I).subscheme.presheaf.stalk w) =
      ((n - I.card : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv
      (MMP.Flips.ResolutionInputs.stalkQuotientEquiv (stratum I) w)]
    exact hQdim
  have hker : RingHom.ker π = Ideal.span (Set.range h) :=
    (IdealSheafData.ker_stalkMap_subschemeι_eq_stalk (stratum I) w).trans hstalk
  obtain ⟨e', u, hu⟩ := exists_isRegularSystemOfParameters_closedFibre π hπ hcomp hrn hn hB' h
    hker hfibq
  letI hlocQ : IsLocalRing (V.presheaf.stalk ((stratum I).subschemeι w) ⧸ Ideal.map
      (p.stalkMap _).hom (maximalIdeal (T.presheaf.stalk (p ((stratum I).subschemeι w))))) :=
    inferInstanceAs (IsLocalRing (ClosedFibre (T.presheaf.stalk (p ((stratum I).subschemeι w)))
      (V.presheaf.stalk ((stratum I).subschemeι w))))
  have hv := MMP.Resolution.isRegularSystemOfParameters_map_ringEquiv ε hu
  refine ⟨I.card + e', fun i => ε (Fin.append (fun i => (Ideal.Quotient.mk _ (h i) :
    V.presheaf.stalk ((stratum I).subschemeι w) ⧸ Ideal.map (p.stalkMap _).hom
      (maximalIdeal (T.presheaf.stalk (p ((stratum I).subschemeι w)))))) u i),
    fun E => Fin.castAdd e' (idx E), hv, ?_, ?_⟩
  · intro E E' hEE'
    exact idx.injective (Fin.castAdd_injective _ _ hEE')
  · intro E
    simp [h]

end Core

end Aux

/-- **Generic relative snc.** Let `p : V ⟶ T` be a dominant `k`-morphism of varieties over a field
of characteristic zero, with `V` smooth, and `G` an snc divisor on `V`. There is a dense open
`T°` of the smooth locus of `T` such that for every `t ∈ T°` and every point `z` of the fibre
`V_t` whose image `x` in `V` is closed: every component `E` of `G` through `x` dominates `T`
(`p η_E = η_T`), `p` is smooth at `x`, and the images in `𝒪_{V_t,z}` of local equations at `x`
of the components of `G` through `x` are part of a regular system of parameters. -/
@[mmp "lem_cbf_generic_snc"]
public theorem exists_dense_open_relativeSNC {k : Type u} [Field k] [CharZero k]
    {V T : Scheme.{u}} {sV : V ⟶ Spec (.of k)} {sT : T ⟶ Spec (.of k)}
    [AlgebraicGeometry.IsVariety k sV] [AlgebraicGeometry.IsVariety k sT]
    (hV : IsSmoothScheme sV) (p : V ⟶ T) [IsDominant p] (hp : p ≫ sT = sV)
    {G : Divisor V} (hG : IsSNCDivisor sV G) :
    ∃ T₀ : T.Opens, Dense (T₀ : Set T) ∧ T₀ ≤ smoothLocus sT ∧
      ∀ t ∈ T₀, ∀ z : p.fiber t, IsClosed ({p.fiberι t z} : Set V) →
        (∀ E ∈ G.support, p.fiberι t z ∈ E.support → p E.genericPoint = genericPoint T) ∧
        p.fiberι t z ∈ smoothLocus p ∧
        ∀ g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} →
            V.presheaf.stalk (p.fiberι t z),
          (∀ E, IdealSheafData.stalk E.1.idealSheaf (p.fiberι t z) = Ideal.span {g E}) →
          ∃ (n : ℕ) (w : Fin n → (p.fiber t).presheaf.stalk z)
            (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} → Fin n),
            IsRegularSystemOfParameters w ∧ Function.Injective j ∧
              ∀ E, (p.fiberι t).stalkMap z (g E) = w (j E) := by
  classical
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian sV
  haveI : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  haveI : LocallyOfFinitePresentation sV :=
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType sV
  have hVs : Smooth sV := (isSmoothScheme_iff sV).mp hV
  obtain ⟨T₀, hdense, hle, hdom, hsm, hstr⟩ := exists_good_open hVs p hp hG
  refine ⟨T₀, hdense, hle, fun t ht z hzcl => ?_⟩
  have hpx : p (p.fiberι t z) = t := by
    have := (Set.ext_iff.mp (Scheme.Hom.range_fiberι p t) (p.fiberι t z)).mp ⟨z, rfl⟩
    exact this
  have hT : p (p.fiberι t z) ∈ T₀ := by rw [hpx]; exact ht
  have hsmx : p.fiberι t z ∈ smoothLocus p := hsm _ hT
  refine ⟨fun E hE hxE => hdom E hE _ hxE hT, hsmx, fun g hg => ?_⟩
  obtain ⟨ε, hε⟩ := exists_quotient_ringEquiv_fiber_stalk p t z
  obtain ⟨n, w, j, hw, hj, hwj⟩ := exists_rsop_of_stratum hG p (p.fiberι t z) hzcl hsmx
    (G.support.filter fun E => p.fiberι t z ∈ E.support)
    (fun E => by simp [Finset.mem_filter])
    (fun w hw => hstr _ (fun E hE => (Finset.mem_filter.mp hE).1) w (by rw [hw]; exact hT))
    ε g hg
  exact ⟨n, w, j, hw, hj, fun E => (hε _).symm.trans (hwj E)⟩

end MMP.Flips.IsSNCDivisor
