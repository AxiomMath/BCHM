module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Discriminant.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.SubLcOverGenericPoint
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Rationality
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.LogResolution
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.ComputingResolutionExists
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Attained
public import MMP.AlgebraicGeometry.Singularities.Snc.GenericRelativeSnc
public import MMP.AlgebraicGeometry.Morphisms.Smooth.ClosedFibreParameters
public import MMP.AlgebraicGeometry.Singularities.Snc.LocalEquations
public import MMP.AlgebraicGeometry.Morphisms.Smooth.PullbackCartierOrder
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.LogResolution
import all MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.ComputingResolutionExists

/-!
# The discriminant is a `ℚ`-divisor

Let `f : X ⟶ Y` be a proper surjective morphism of normal varieties over a field `k` of
characteristic zero, with structure morphisms `sX : X ⟶ Spec k` and `sY : Y ⟶ Spec k` satisfying
`f ≫ sY = sX`, let `K_X = div_X(Ω)` for a nonzero rational top form `Ω`, and let `B` be a
`ℚ`-divisor on `X` with `K_X + B` `ℚ`-Cartier such that `(X, B)` is sub-lc over the generic point
of `Y`. For a prime divisor `P` of `Y` let `λ_P` be the log canonical threshold
`Flips.lcThresholdOver` of `(X, B)` over `P`. Then the discriminant `B_Y = ∑_P (1 - λ_P) P` of
`f : (X, B) → Y` is a `ℚ`-divisor: all its coefficients are rational, and only finitely many of
them are non-zero.

Each `λ_P` is rational by `Flips.IsSubLcOverGenericPoint.exists_rat_lcThresholdOver_eq`. For
finiteness, let `Supp B` be the support of `B`, let `μ : X̃ ⟶ X` be a log resolution of
`(X, Supp B)`, let `E ⊆ X̃` be the snc divisor formed by the exceptional locus of `μ` and the
strict transform of `Supp B`, and let `T° ⊆ Y` be a dense open over which `E` is relatively snc
over `Y`. For every prime divisor `P` of `Y` meeting `T°`, the pull-back of `P` to `X̃` is reduced
and transverse to `E` near the generic point of `P`, so `λ_P = 1` and the coefficient of `P` in
`B_Y` vanishes.

## Main results

* `Flips.IsSubLcOverGenericPoint.exists_qDivisor_discriminant_eq`: there is a `ℚ`-divisor `D` on
  `Y` with `coeff_P(B_Y) = coeff_P(D)` for every prime divisor `P` of `Y`.

## Implementation notes

* The discriminant `Flips.discriminant` is a function on the prime divisors of `Y`; being a
  `ℚ`-divisor means that it is the coefficient function of some `D : Mori.QDivisor Y`, which
  encodes both rationality and finiteness of the support.
* The boundary `B` is a `ℚ`-divisor, regarded as an `ℝ`-divisor through `Mori.QDivisor.toRDivisor`
  in the sub-lc condition and in the discriminant.
* The base `Y` is required to be a variety over `k` through `sY`: generic smoothness over `Y` is
  used for the finiteness of the support.

## References

* O. Fujino, S. Mori, *A canonical bundle formula*, J. Differential Geom. 56 (2000), §4
* F. Ambro, *Shokurov's boundary property*, J. Differential Geom. 67 (2004), §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.IsSubLcOverGenericPoint

open MMP.Mori

/-! ### Auxiliary lemmas on prime divisors and regular parameters -/

/-- The prime divisors whose generic point lies outside a dense open are finitely many. -/
private theorem finite_primeDivisor_genericPoint_notMem {Y : Scheme.{u}} [IsIntegral Y]
    [IsLocallyNoetherian Y] [CompactSpace Y] (T : Y.Opens) (hT : Dense (T : Set Y)) :
    {P : Mori.PrimeDivisor Y | P.genericPoint ∉ T}.Finite := by
  classical
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  obtain ⟨S, hS, hSZ⟩ := TopologicalSpace.NoetherianSpace.exists_finset_irreducible
    (⟨(T : Set Y)ᶜ, T.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds Y)
  have hZeq : ((T : Set Y)ᶜ) = ⋃ C ∈ S, (C : Set Y) := by
    simpa [TopologicalSpace.Closeds.coe_finset_sup] using
      congrArg (fun C : TopologicalSpace.Closeds Y => (C : Set Y)) hSZ
  have hgp : ∀ C ∈ S, ∃ g : Y, IsGenericPoint g (C : Set Y) := fun C hC =>
    ⟨_, (hS ⟨C, hC⟩).isGenericPoint_genericPoint C.isClosed⟩
  choose! g hg using hgp
  have hfin : (g '' (S : Set (TopologicalSpace.Closeds Y))).Finite := S.finite_toSet.image g
  refine Set.Finite.of_finite_image
    (f := fun P : Mori.PrimeDivisor Y => (P.genericPoint : Y)) (hfin.subset ?_)
    (fun P _ Q _ h => AlgebraicGeometry.PrimeDivisor.genericPoint_injective h)
  rintro _ ⟨P, hP, rfl⟩
  have hmem : P.genericPoint ∈ ((T : Set Y)ᶜ) := hP
  rw [hZeq] at hmem
  obtain ⟨C, hCS, hPC⟩ := Set.mem_iUnion₂.mp hmem
  refine ⟨C, hCS, ?_⟩
  have hsp : g C ⤳ P.genericPoint := by
    rw [specializes_iff_mem_closure, isGenericPoint_def.mp (hg C hCS)]; exact hPC
  rcases MMP.Flips.eq_or_eq_genericPoint_of_specializes P (g C) hsp with h | h
  · exact h
  · exfalso
    have hgC : g C ∈ (C : Set Y) := (hg C hCS).mem
    have hgZ : g C ∈ ((T : Set Y)ᶜ) := by
      rw [hZeq]; exact Set.mem_iUnion₂.mpr ⟨C, hCS, hgC⟩
    haveI : Nonempty Y := ⟨P.genericPoint⟩
    have hne : (T : Set Y).Nonempty := hT.nonempty
    have hη : genericPoint Y ∈ T := by
      obtain ⟨t, ht⟩ := hne
      exact ((genericPoint_spec Y).mem_open_set_iff T.isOpen).2 ⟨t, trivial, ht⟩
    exact hgZ (h ▸ hη)

/-- Smoothness of a morphism at all points over an open follows from smoothness at the closed
points of a scheme locally of finite type over a field. -/
private theorem mem_smoothLocus_of_forall_closed {k : Type u} [Field k] {V T : Scheme.{u}}
    {sV : V ⟶ Spec (.of k)} [LocallyOfFiniteType sV]
    (p : V ⟶ T) [LocallyOfFinitePresentation p] (T₀ : T.Opens)
    (h : ∀ x : V, IsClosed ({x} : Set V) → p x ∈ T₀ → x ∈ p.smoothLocus) :
    ∀ x : V, p x ∈ T₀ → x ∈ p.smoothLocus := by
  intro x hx
  by_contra hnot
  have hJ := LocallyOfFiniteType.jacobsonSpace sV
  rw [jacobsonSpace_iff_locallyClosed] at hJ
  have hlc : IsLocallyClosed ((p ⁻¹' (T₀ : Set T)) ∩ ((p.smoothLocus : Set V))ᶜ) :=
    (T₀.isOpen.preimage p.continuous).isLocallyClosed.inter
      p.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨y, ⟨hy1, hy2⟩, hy3⟩ := hJ _
    (⟨x, hx, hnot⟩ : ((p ⁻¹' (T₀ : Set T)) ∩ ((p.smoothLocus : Set V))ᶜ).Nonempty) hlc
  exact hy2 (h y (mem_closedPoints_iff.mp hy3) hy1)

/-- If the closed points of a closed subscheme have regular local rings which are quotients by a
regular parameter, the subscheme is smooth. -/
private theorem isSmoothScheme_idealSheaf_of_closed {k : Type u} [Field k] [PerfectField k]
    {Z : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)} [LocallyOfFiniteType sZ] [QuasiCompact sZ]
    (D : Z.IdealSheafData)
    (hD : ∀ x : Z, IsClosed ({x} : Set Z) → x ∈ D.support →
      ∃ (m : ℕ) (w : Fin m → Z.presheaf.stalk x) (j : Fin m),
        IsRegularSystemOfParameters w ∧ IdealSheafData.stalk D x = Ideal.span {w j}) :
    IsSmoothScheme (D.subschemeι ≫ sZ) := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian sZ
  haveI : LocallyOfFinitePresentation (D.subschemeι ≫ sZ) :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := D.subschemeι ≫ sZ)).mpr
      inferInstance
  rw [isSmoothScheme_iff, MMP.Flips.ResolutionInputs.smooth_iff_forall_isRegularLocalRing_stalk]
  refine MMP.isRegularLocalRing_stalk_subscheme_of_forall_isClosed (sV := sZ) D
    (fun x hx hxD => ?_)
  obtain ⟨m, w, j, hw, hj⟩ := hD x hx hxD
  have := isRegularLocalRing_of_isRegularSystemOfParameters hw
  rw [hj]
  exact MMP.Resolution.isRegularLocalRing_quotient_span_singleton_of_isRegularSystemOfParameters
    hw j

/-- The generic point of the subscheme of a prime divisor maps to the generic point of the prime
divisor. -/
private theorem subschemeι_genericPoint_idealSheaf {T : Scheme.{u}} (P : Mori.PrimeDivisor T)
    [IsIntegral P.idealSheaf.subscheme] :
    P.idealSheaf.subschemeι (genericPoint P.idealSheaf.subscheme) = P.genericPoint := by
  have hrange : Set.range P.idealSheaf.subschemeι = (P.idealSheaf.support : Set T) :=
    Scheme.IdealSheafData.range_subschemeι _
  have hsupp : (P.idealSheaf.support : Set T) = closure {P.genericPoint} :=
    AlgebraicGeometry.PrimeDivisor.support_eq_closure P
  have h1 : P.idealSheaf.subschemeι (genericPoint P.idealSheaf.subscheme) ∈
      closure {(P.genericPoint : T)} := by
    rw [← hsupp, ← hrange]; exact ⟨_, rfl⟩
  have h1' : (P.genericPoint : T) ⤳
      P.idealSheaf.subschemeι (genericPoint P.idealSheaf.subscheme) :=
    specializes_iff_mem_closure.mpr h1
  have h2 : (P.genericPoint : T) ∈ Set.range P.idealSheaf.subschemeι := by
    rw [hrange, hsupp]; exact subset_closure rfl
  obtain ⟨z, hz⟩ := h2
  have h3 : genericPoint P.idealSheaf.subscheme ⤳ z := (genericPoint_spec _).specializes trivial
  have h4 := h3.map P.idealSheaf.subschemeι.base.hom.continuous
  rw [hz] at h4
  exact (h4.antisymm h1').eq

/-- **A prime divisor is cut out by a regular parameter near its generic point.** Let `T` be
locally Noetherian and locally of finite type over a perfect field `k`, with `T₀` an open in the
smooth locus, and `P` a prime divisor with generic point in `T₀`. There is an open `U ⊆ T₀`
containing the generic point of `P` such that at every point of `P` in `U` the ideal of `P` in the
local ring is generated by a member of a regular system of parameters. -/
private theorem exists_open_regularParameter {k : Type u} [Field k] [PerfectField k]
    {T : Scheme.{u}} {sT : T ⟶ Spec (.of k)} [LocallyOfFiniteType sT] [IsLocallyNoetherian T]
    {T₀ : T.Opens} (hT₀ : T₀ ≤ smoothLocus sT) (P : Mori.PrimeDivisor T)
    (hP : P.genericPoint ∈ T₀) :
    ∃ U : T.Opens, P.genericPoint ∈ U ∧ U ≤ T₀ ∧ ∀ y ∈ U, y ∈ P.support →
      ∃ (m : ℕ) (w : Fin m → T.presheaf.stalk y) (j : Fin m),
        IsRegularSystemOfParameters w ∧ IdealSheafData.stalk P.idealSheaf y = Ideal.span {w j} := by
  classical
  haveI hint : IsIntegral P.idealSheaf.subscheme := P.integral
  set I := P.idealSheaf with hI
  set ι := I.subschemeι with hι
  haveI : LocallyOfFinitePresentation sT :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sT)).mpr ‹_›
  haveI : LocallyOfFinitePresentation (ι ≫ sT) :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := ι ≫ sT)).mpr inferInstance
  let N : Set I.subscheme := ((ι ≫ sT).smoothLocus : Set I.subscheme)ᶜ
  have hN : IsClosed N := (ι ≫ sT).smoothLocus.isOpen.isClosed_compl
  have hC : IsClosed (ι '' N) := ι.isClosedEmbedding.isClosedMap _ hN
  have hηC : P.genericPoint ∉ ι '' N := by
    rintro ⟨z, hz, hzP⟩
    have hz0 : z = genericPoint I.subscheme :=
      ι.isClosedEmbedding.injective (hzP.trans (subschemeι_genericPoint_idealSheaf P).symm)
    exact hz (hz0 ▸ Scheme.Hom.genericPoint_mem_smoothLocus_of_perfectField (ι ≫ sT))
  refine ⟨T₀ ⊓ ⟨(ι '' N)ᶜ, hC.isOpen_compl⟩, ⟨hP, hηC⟩, inf_le_left, fun y hy hyP => ?_⟩
  obtain ⟨z, rfl⟩ : y ∈ Set.range ι := by
    rw [Scheme.IdealSheafData.range_subschemeι]; exact hyP
  have hzN : z ∉ N := fun h => hy.2 ⟨z, h, rfl⟩
  have hzsm : z ∈ (ι ≫ sT).smoothLocus := by simpa [N] using hzN
  have hRz : IsRegularLocalRing (I.subscheme.presheaf.stalk z) :=
    (((MMP.mem_smoothLocus_iff_isRegularLocalRing_of_perfectField (ι ≫ sT)).1 z).mp hzsm)
  have hRy : IsRegularLocalRing (T.presheaf.stalk (ι z)) := by
    have h1 : ι z ∈ T₀ := hy.1
    have h2 : ι z ∈ sT.smoothLocus := by
      have := hT₀ h1
      rwa [smoothLocus_eq_smoothLocus] at this
    exact ((MMP.mem_smoothLocus_iff_isRegularLocalRing_of_perfectField sT).1 _).mp h2
  haveI := hRz
  haveI := hRy
  have hQ : IsRegularLocalRing (T.presheaf.stalk (ι z) ⧸ IdealSheafData.stalk I (ι z)) :=
    IsRegularLocalRing.of_ringEquiv (MMP.Flips.ResolutionInputs.stalkQuotientEquiv I z).symm
  obtain ⟨q, -, hqI, hq1⟩ := MMP.Intersection.exists_stalk_idealSheaf_eq_of_mem_support P hyP
  haveI : (IdealSheafData.stalk I (ι z)).IsPrime := hqI ▸ q.isPrime
  have hht : (IdealSheafData.stalk I (ι z)).height = 1 := by rw [hqI]; exact hq1
  have hdim := MMP.Flips.ResolutionInputs.ringKrullDim_quotient_add_one_of_height_eq_one
    (IdealSheafData.stalk I (ι z)) hht
  obtain ⟨s, ubar, hu⟩ := exists_isRegularSystemOfParameters
    (T.presheaf.stalk (ι z) ⧸ IdealSheafData.stalk I (ι z))
  have hdimQ : ringKrullDim (T.presheaf.stalk (ι z) ⧸ IdealSheafData.stalk I (ι z)) = s :=
    hu.2
  have hR : ringKrullDim (T.presheaf.stalk (ι z)) = ((1 + s : ℕ) : WithBot ℕ∞) := by
    rw [← hdim, hdimQ]; push_cast; rw [add_comm]
  obtain ⟨x, y', hxy, -, hIx⟩ :=
    MMP.Flips.ResolutionInputs.exists_flag_isRegularSystemOfParameters
    (I := IdealSheafData.stalk I (ι z)) (J := IdealSheafData.stalk I (ι z)) le_rfl hQ hdim hQ
    (r := 1) (m := s) le_rfl hR hdimQ
  refine ⟨1 + s, Fin.append x y', Fin.castAdd s ⟨0, Nat.one_pos⟩, hxy, ?_⟩
  rw [Fin.append_left]; exact hIx

/-- A prime divisor through a point `x` lying over a prime divisor `P` of the base, at a point
where `h^♯(a)` is a prime element generating the ideal of `P`, has the stalk ideal generated by
`h^♯(a)`. -/
private theorem stalk_eq_span_of_support_subset_preimage {V T : Scheme.{u}}
    [IsLocallyNoetherian V] (p : V ⟶ T) (P : Mori.PrimeDivisor T) (E : Mori.PrimeDivisor V)
    {x : V} [IsDomain (V.presheaf.stalk x)] (hxE : x ∈ E.support)
    (hE : (E.support : Set V) ⊆ p ⁻¹' (P.support : Set T))
    {a : T.presheaf.stalk (p x)} (ha : IdealSheafData.stalk P.idealSheaf (p x) = Ideal.span {a})
    (hprime : Prime ((p.stalkMap x).hom a)) :
    IdealSheafData.stalk E.idealSheaf x = Ideal.span {(p.stalkMap x).hom a} := by
  obtain ⟨q, hqx, hqE, hq1⟩ := MMP.Intersection.exists_stalk_idealSheaf_eq_of_mem_support E hxE
  set J := P.idealSheaf.comap p with hJ
  have hxJ : V.fromSpecStalk x q ∈ J.support := by
    rw [MMP.Resolution.mem_support_comap_iff, hqx]
    have : E.genericPoint ∈ E.support := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
    exact hE this
  have hle : IdealSheafData.stalk J x ≤ q.asIdeal := by
    have h1 := (MMP.Resolution.mem_support_iff_stalk_le_primeOfSpecializes J
      (MMP.Intersection.fromSpecStalk_specializes x q)).mp hxJ
    have h2 : MMP.Intersection.primeOfSpecializes (MMP.Intersection.fromSpecStalk_specializes x q)
        = q.asIdeal :=
      MMP.Intersection.comap_maximalIdeal_stalkSpecializes_fromSpecStalk x q
    rwa [h2] at h1
  have hπ : (p.stalkMap x).hom a ∈ q.asIdeal := by
    apply hle
    rw [hJ, IdealSheafData.stalk_comap, ha, Ideal.map_span, Set.image_singleton]
    exact Ideal.mem_span_singleton_self _
  rw [hqE]
  exact Ideal.eq_span_singleton_of_height_eq_one hq1 hπ hprime

/-- **Local coordinates at a closed point over a smooth prime divisor.** At a closed point `x` of
the fibre over `t`, where `p` is smooth, the components of an snc divisor `G` through `x` have
local equations which are, after lifting, part of a regular system of parameters of the fibre.
If moreover `p(x)` lies on a prime divisor `P` with a local equation `a` part of a regular system
of parameters at `p(x)`, then the local equations of the components of `G` through `x`, together
with `p^♯(a)`, are part of a regular system of parameters of `𝒪_{V,x}`: every prime divisor through
`x` with support over `P` has ideal generated by `p^♯(a)`. -/
private theorem exists_localCoords {k : Type u} [Field k] {V T : Scheme.{u}}
    {sV : V ⟶ Spec (.of k)} [IsLocallyNoetherian V] [IsLocallyNoetherian T]
    (p : V ⟶ T) {G : Divisor V} (hG : MMP.Flips.IsSNCDivisor sV G)
    (P : Mori.PrimeDivisor T) (S : Finset (Mori.PrimeDivisor V))
    (hS : ∀ E ∈ S, E ∈ G.support ∨ (E.support : Set V) ⊆ p ⁻¹' (P.support : Set T))
    (t : T) (z : p.fiber t) (hz : IsClosed ({p.fiberι t z} : Set V))
    (hsm : p.fiberι t z ∈ smoothLocus p)
    (hrel : ∀ g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} →
        V.presheaf.stalk (p.fiberι t z),
        (∀ E, IdealSheafData.stalk E.1.idealSheaf (p.fiberι t z) = Ideal.span {g E}) →
        ∃ (n : ℕ) (w : Fin n → (p.fiber t).presheaf.stalk z)
          (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} → Fin n),
          IsRegularSystemOfParameters w ∧ Function.Injective j ∧
            ∀ E, (p.fiberι t).stalkMap z (g E) = w (j E))
    (hgood : p (p.fiberι t z) ∈ P.support →
      ∃ (m : ℕ) (a : Fin m → T.presheaf.stalk (p (p.fiberι t z))) (j₀ : Fin m),
        IsRegularSystemOfParameters a ∧
          IdealSheafData.stalk P.idealSheaf (p (p.fiberι t z)) = Ideal.span {a j₀}) :
    ∃ (n : ℕ) (w : Fin n → V.presheaf.stalk (p.fiberι t z))
      (σ : {E : Mori.PrimeDivisor V // E ∈ S ∧ p.fiberι t z ∈ E.support} → Fin n),
      IsRegularSystemOfParameters w ∧ Function.Injective σ ∧
        ∀ E, IdealSheafData.stalk E.1.idealSheaf (p.fiberι t z) = Ideal.span {w (σ E)} := by
  classical
  set x := p.fiberι t z with hx
  obtain ⟨n₀, z₀, j₀', hz₀, hj₀', hst₀⟩ := hG.2.2 x hz
  let g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ x ∈ E.support} → V.presheaf.stalk x :=
    fun E => z₀ (j₀' E)
  have hg : ∀ E, IdealSheafData.stalk E.1.idealSheaf x = Ideal.span {g E} := hst₀
  by_cases hyP : p x ∈ P.support
  · obtain ⟨m, a, jP, ha, haP⟩ := hgood hyP
    obtain ⟨nf, w, jf, hw, hjf, hwg⟩ := hrel g hg
    obtain ⟨ε, hε⟩ := MMP.exists_quotient_ringEquiv_fiber_stalk p t z
    letI algB : Algebra (T.presheaf.stalk (p x)) (V.presheaf.stalk x) :=
      (p.stalkMap x).hom.toAlgebra
    obtain ⟨hflat, -⟩ := MMP.flat_and_isRegularLocalRing_closedFibre_of_mem_smoothLocus p hsm
    haveI : Module.Flat (T.presheaf.stalk (p x)) (V.presheaf.stalk x) := hflat
    haveI : IsLocalHom (algebraMap (T.presheaf.stalk (p x)) (V.presheaf.stalk x)) :=
      inferInstanceAs (IsLocalHom (p.stalkMap x).hom)
    letI hlocQ : IsLocalRing (V.presheaf.stalk x ⧸ Ideal.map (p.stalkMap x).hom
        (IsLocalRing.maximalIdeal (T.presheaf.stalk (p x)))) :=
      inferInstanceAs (IsLocalRing (ClosedFibre (T.presheaf.stalk (p x)) (V.presheaf.stalk x)))
    have hwb : IsRegularSystemOfParameters (fun i => ε.symm (w i)) :=
      MMP.Resolution.isRegularSystemOfParameters_map_ringEquiv ε.symm hw
    choose b0 hb0 using fun i => Ideal.Quotient.mk_surjective (ε.symm (w i))
    let b : Fin nf → V.presheaf.stalk x := fun i =>
      if h : ∃ E, jf E = i then g h.choose else b0 i
    have hbj : ∀ E, b (jf E) = g E := by
      intro E
      have h : ∃ E', jf E' = jf E := ⟨E, rfl⟩
      simp only [b, dif_pos h]
      exact congrArg g (hjf h.choose_spec)
    have hbb : (Ideal.Quotient.mk (Ideal.map (algebraMap (T.presheaf.stalk (p x))
        (V.presheaf.stalk x)) (IsLocalRing.maximalIdeal (T.presheaf.stalk (p x))))) ∘ b =
        fun i => ε.symm (w i) := by
      funext i
      by_cases h : ∃ E, jf E = i
      · obtain ⟨E, rfl⟩ := h
        rw [Function.comp_apply, hbj E, ← hwg E, ← hε (g E)]
        exact (ε.symm_apply_apply _).symm
      · simp only [b, dif_neg h, Function.comp_apply]; exact hb0 i
    have hrsop := MMP.Flips.ResolutionInputs.isRegularSystemOfParameters_append_of_flat ha hwb hbb
    haveI := isRegularLocalRing_of_isRegularSystemOfParameters hrsop
    haveI := IsRegularLocalRing.isDomain (V.presheaf.stalk x)
    have hprime : Prime ((p.stalkMap x).hom (a jP)) := by
      have := MMP.Intersection.prime_of_isRegularSystemOfParameters hrsop (Fin.castAdd nf jP)
      rwa [Fin.append_left] at this
    have hKL : ∀ E : {E : Mori.PrimeDivisor V // E ∈ S ∧ x ∈ E.support}, E.1 ∉ G.support →
        IdealSheafData.stalk E.1.idealSheaf x = Ideal.span {(p.stalkMap x).hom (a jP)} :=
      fun E hE => stalk_eq_span_of_support_subset_preimage p P E.1 E.2.2
        ((hS E.1 E.2.1).resolve_left hE) haP hprime
    refine ⟨m + nf, Fin.append (algebraMap (T.presheaf.stalk (p x)) (V.presheaf.stalk x) ∘ a) b,
      fun E => if h : E.1 ∈ G.support then Fin.natAdd m (jf ⟨E.1, h, E.2.2⟩)
        else Fin.castAdd nf jP, hrsop, ?_, ?_⟩
    · intro E1 E2 h12
      by_cases h1 : E1.1 ∈ G.support <;> by_cases h2 : E2.1 ∈ G.support
      · simp only [dif_pos h1, dif_pos h2] at h12
        have := hjf (Fin.ext (by simpa using congrArg Fin.val h12))
        exact Subtype.ext (Subtype.mk.inj this)
      · simp only [dif_pos h1, dif_neg h2] at h12
        exfalso
        have := congrArg Fin.val h12
        simp only [Fin.val_natAdd, Fin.coe_castAdd] at this
        have := jP.2
        omega
      · simp only [dif_neg h1, dif_pos h2] at h12
        exfalso
        have := congrArg Fin.val h12
        simp only [Fin.val_natAdd, Fin.coe_castAdd] at this
        have := jP.2
        omega
      · refine Subtype.ext (MMP.Intersection.eq_of_stalk_idealSheaf_eq E1.2.2 E2.2.2 ?_)
        rw [hKL E1 h1, hKL E2 h2]
    · intro E
      by_cases h : E.1 ∈ G.support
      · simp only [dif_pos h]
        rw [Fin.append_right, hbj]
        exact hg ⟨E.1, h, E.2.2⟩
      · simp only [dif_neg h]
        rw [Fin.append_left]
        exact hKL E h
  · have hSG : ∀ E : {E : Mori.PrimeDivisor V // E ∈ S ∧ x ∈ E.support}, E.1 ∈ G.support := by
      intro E
      rcases hS E.1 E.2.1 with h | h
      · exact h
      · exact absurd (h E.2.2) hyP
    refine ⟨n₀, z₀, fun E => j₀' ⟨E.1, hSG E, E.2.2⟩, hz₀, fun E1 E2 h => ?_,
      fun E => hst₀ ⟨E.1, hSG E, E.2.2⟩⟩
    have := hj₀' h
    exact Subtype.ext (Subtype.mk.inj this)

/-- Smoothness at all points over an open gives smoothness of the restriction. -/
private theorem smooth_morphismRestrict_of_smoothLocus {X' Y : Scheme.{u}} (q : X' ⟶ Y)
    [LocallyOfFinitePresentation q] (U₀ : Y.Opens)
    (h : ∀ x : X', q x ∈ U₀ → x ∈ q.smoothLocus) : Smooth (q ∣_ U₀) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  refine eq_top_iff.mpr fun w _ => ?_
  have h1 : (q ⁻¹ᵁ U₀).ι w ∈ q.smoothLocus := h _ w.2
  have h2 : w ∈ ((q ⁻¹ᵁ U₀).ι ≫ q).smoothLocus := by
    rw [← Scheme.Hom.preimage_smoothLocus_eq]; exact h1
  have h2' : w ∈ ((q ∣_ U₀) ≫ U₀.ι).smoothLocus := by
    simpa only [morphismRestrict_ι] using h2
  rw [Scheme.Hom.mem_smoothLocus] at h2' ⊢
  rw [Scheme.Hom.stalkMap_comp] at h2'
  haveI : IsIso (U₀.ι.stalkMap ((q ∣_ U₀) w)) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap U₀.ι _
  exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso _ _).mp h2'

/-- A prime divisor whose support lies over a prime divisor under a dominant morphism of integral
schemes is a maximal irreducible subset of the preimage. -/
private theorem maximal_of_subset_preimage {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (g : A ⟶ B) [IsDominant g] (F : Mori.PrimeDivisor B) (E : Mori.PrimeDivisor A)
    (hE : (E.support : Set A) ⊆ g ⁻¹' (F.support : Set B)) :
    Maximal (fun W : Set A => IsIrreducible W ∧ W ⊆ g ⁻¹' (F.support : Set B))
      (E.support : Set A) := by
  have hEirr : IsIrreducible (E.support : Set A) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isIrreducible_singleton.closure
  refine ⟨⟨hEirr, hE⟩, fun C ⟨hCirr, hC⟩ hEC => ?_⟩
  have hcl : IsClosed (g ⁻¹' (F.support : Set B)) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isClosed_closure.preimage g.continuous
  set c := hCirr.genericPoint with hc
  have hgen : IsGenericPoint c (closure C) := hCirr.isGenericPoint_genericPoint_closure
  have hEc : E.genericPoint ∈ closure C := by
    apply subset_closure
    apply hEC
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact subset_closure rfl
  have hsp : c ⤳ E.genericPoint := by
    rw [specializes_iff_mem_closure, isGenericPoint_def.mp hgen]; exact hEc
  rcases MMP.Flips.eq_or_eq_genericPoint_of_specializes E c hsp with h | h
  · intro y hy
    have : y ∈ closure {c} := by
      rw [isGenericPoint_def.mp hgen]; exact subset_closure hy
    rw [h] at this
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact this
  · exfalso
    have hcC : c ∈ closure C := hgen.mem
    have hcF : c ∈ g ⁻¹' (F.support : Set B) :=
      (closure_minimal hC hcl) hcC
    have : g c = genericPoint B := by rw [h]; exact map_genericPoint_of_isDominant g
    exact genericPoint_notMem_primeDivisor_support F (this ▸ hcF)

/-- **Restricting local coordinates to an open subscheme gives an snc divisor.** -/
private theorem isSNCDivisor_comapDomain_of_localCoords {k : Type u} [Field k] [PerfectField k]
    {V W : Scheme.{u}} (sV : V ⟶ Spec (.of k)) [LocallyOfFiniteType sV] (j : W ⟶ V)
    [IsOpenImmersion j] [CompactSpace W] (D : Divisor V)
    (hD : ∀ E, D.coeff E = 0 ∨ D.coeff E = 1)
    (hloc : ∀ x : W, IsClosed ({x} : Set W) →
      ∃ (n : ℕ) (z : Fin n → V.presheaf.stalk (j x))
        (jj : {E : Mori.PrimeDivisor V // E ∈ D.support ∧ j x ∈ E.support} → Fin n),
        IsRegularSystemOfParameters z ∧ Function.Injective jj ∧
          ∀ E, IdealSheafData.stalk E.1.idealSheaf (j x) = Ideal.span {z (jj E)}) :
    MMP.Flips.IsSNCDivisor (j ≫ sV)
      (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap j) D
        (OpenWeilRestriction.primeDivisorMap_injective j).injOn : Divisor W) := by
  have hW := fun x hx => (MMP.Threefold.Mori.OpenRestriction.sncStalk_restrict_iff j D x).mpr
    (hloc x hx)
  haveI : QuasiCompact (j ≫ sV) := (quasiCompact_iff_compactSpace (j ≫ sV)).mpr ‹_›
  refine ⟨fun E => hD _, fun E hE => ?_, hW⟩
  refine isSmoothScheme_idealSheaf_of_closed (sZ := j ≫ sV) E.idealSheaf (fun x hx hxE => ?_)
  obtain ⟨n, z, jj, hz, -, hst⟩ := hW x hx
  exact ⟨n, z, jj ⟨E, hE, hxE⟩, hz, hst ⟨E, hE, hxE⟩⟩

/-! ### The threshold over a prime divisor outside a closed set -/

/-- The conclusion of generic relative snc for `p : V ⟶ T` and an snc divisor `G` on `V`, over
the open `T₀`. -/
private def RelSNC {V T : Scheme.{u}} [IsIntegral T] (p : V ⟶ T) (G : Divisor V) (T₀ : T.Opens) : Prop :=
  ∀ t ∈ T₀, ∀ z : p.fiber t, IsClosed ({p.fiberι t z} : Set V) →
    (∀ E ∈ G.support, p.fiberι t z ∈ E.support → p E.genericPoint = genericPoint T) ∧
    p.fiberι t z ∈ smoothLocus p ∧
    ∀ g : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} →
        V.presheaf.stalk (p.fiberι t z),
      (∀ E, IdealSheafData.stalk E.1.idealSheaf (p.fiberι t z) = Ideal.span {g E}) →
      ∃ (n : ℕ) (w : Fin n → (p.fiber t).presheaf.stalk z)
        (j : {E : Mori.PrimeDivisor V // E ∈ G.support ∧ p.fiberι t z ∈ E.support} → Fin n),
        IsRegularSystemOfParameters w ∧ Function.Injective j ∧
          ∀ E, (p.fiberι t).stalkMap z (g E) = w (j E)

/-- **The threshold is one over a prime divisor in the good locus.** -/
private theorem lcThresholdOver_eq_one_of_mem {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [LocallyOfFiniteType sY] (f : X ⟶ Y) [IsProper f] [Surjective f]
    (hf : f ≫ sY = sX) {n : ℕ} (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (Br : RDivisor X)
    (hB : IsSubLcOverGenericPoint sX f n (divisorOfForm Ω) Br)
    {X' : Scheme.{u}} [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    (μ : X' ⟶ X) [IsProper μ] [IsDominant μ] (hμ : IsBirationalMorphism μ)
    (hX'v : Mori.IsVariety k (μ ≫ sX)) (hX's : IsSmoothScheme (μ ≫ sX)) {B' : RDivisor X'}
    (hRC : IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + Br)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B'))
    {G : Divisor X'} (hGsnc : MMP.Flips.IsSNCDivisor (μ ≫ sX) G)
    (hBG : ∀ F : Mori.PrimeDivisor X', B'.coeff F ≠ 0 → G.coeff F = 1)
    (hB'le : ∀ F : Mori.PrimeDivisor X', f (μ F.genericPoint) = genericPoint Y → B'.coeff F ≤ 1)
    {T₀ : Y.Opens} (hT₀sm : T₀ ≤ smoothLocus sY) (hrel : RelSNC (μ ≫ f) G T₀)
    (P : Mori.PrimeDivisor Y) (hP : P.genericPoint ∈ T₀) :
    lcThresholdOver sX f n (divisorOfForm Ω) Br P = 1 := by
  classical
  have hB' := hB
  obtain ⟨hKcart, U₁, hU₁ne, hsub⟩ := hB'
  have hX : IsNormalVariety k sX := hsub.1
  have hK : (divisorOfForm Ω).IsCanonicalDivisor sX n := hsub.2.1
  have hsurjf : Function.Surjective f := Surjective.surj
  haveI hYc : CompactSpace Y := ⟨by
    have := (isCompact_univ (X := X)).image f.base.hom.continuous
    rwa [Set.image_univ_of_surjective hsurjf] at this⟩
  haveI : AlgebraicGeometry.IsNoetherian Y := {}
  haveI : AlgebraicGeometry.IsNoetherian X' := {}
  have hμs : Function.Surjective μ := surjective_of_isProper_of_isDominant μ
  have hsurjh : Function.Surjective (μ ≫ f) := fun y => by
    obtain ⟨x, hx⟩ := hsurjf y
    obtain ⟨x', hx'⟩ := hμs x
    exact ⟨x', by change f (μ x') = y; rw [hx', hx]⟩
  haveI : IsDominant (μ ≫ f) := inferInstance
  haveI : LocallyOfFiniteType (μ ≫ sX) := hX'v.toLocallyOfFiniteType
  haveI : LocallyOfFiniteType ((μ ≫ f) ≫ sY) := by rw [Category.assoc, hf]; infer_instance
  haveI : LocallyOfFiniteType (μ ≫ f) := locallyOfFiniteType_of_comp (μ ≫ f) sY
  haveI : LocallyOfFinitePresentation (μ ≫ f) :=
    instLocallyOfFinitePresentationOfIsLocallyNoetherianOfLocallyOfFiniteType _
  obtain ⟨U, hηU, hUle, hUgood⟩ := exists_open_regularParameter hT₀sm P hP
  haveI hUFD : UniqueFactorizationMonoid (Y.presheaf.stalk P.genericPoint) := by
    have := P.isDiscreteValuationRing_localRing; infer_instance
  obtain ⟨Uc, hηUc, φ, hφ⟩ := exists_isLocalEquation_single' hUFD P
  let U₀ : Y.Opens := U ⊓ Uc
  have hηU₀ : P.genericPoint ∈ U₀ := ⟨hηU, hηUc⟩
  have hU₀T : U₀ ≤ T₀ := fun y hy => hUle hy.1
  have hcart : Divisor.IsCartier
      (DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1 : Divisor Y)) :=
    isCartier_restrictOpen_of_isLocalEquation' (hφ.mono inf_le_right) ⟨⟨_, hηU₀⟩⟩
  obtain ⟨x₀, hx₀⟩ := hsurjh P.genericPoint
  haveI : Nonempty ((μ ≫ f) ⁻¹ᵁ U₀) := ⟨⟨x₀, by change (μ ≫ f) x₀ ∈ U₀; rw [hx₀]; exact hηU₀⟩⟩
  haveI : Nonempty U₀ := ⟨⟨_, hηU₀⟩⟩
  haveI : IsDominant ((μ ≫ f) ∣_ U₀) :=
    (Helpers_lem_bqp_restrict_big.isDominant_morphismRestrict_iff (μ ≫ f) U₀).2 inferInstance
  haveI : CompactSpace ((μ ≫ f) ⁻¹ᵁ U₀) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hB0 : ∀ Z : irreducibleComponents ((μ ≫ f) ⁻¹ᵁ U₀),
      ((μ ≫ f) ∣_ U₀) (componentGenericPoint _ Z) ∉
        (DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1 : Divisor Y)).supp :=
    MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant ((μ ≫ f) ∣_ U₀) _
  obtain ⟨P₀', hP₀'⟩ := hcart.exists_isPullback hB0
  have hsmAll : ∀ x : X', (μ ≫ f) x ∈ T₀ → x ∈ (μ ≫ f).smoothLocus := by
    refine mem_smoothLocus_of_forall_closed (sV := μ ≫ sX) (μ ≫ f) T₀ ?_
    intro x hxcl hx
    obtain ⟨t, z, rfl⟩ : ∃ t z, (μ ≫ f).fiberι t z = x :=
      ⟨_, (μ ≫ f).asFiber x, Scheme.Hom.fiberι_asFiber (μ ≫ f) x⟩
    have hpx : (μ ≫ f) ((μ ≫ f).fiberι t z) = t :=
      (Set.ext_iff.mp (Scheme.Hom.range_fiberι (μ ≫ f) t) _).mp ⟨z, rfl⟩
    have ht : t ∈ T₀ := hpx ▸ hx
    have := (hrel t ht z hxcl).2.1
    rwa [smoothLocus_eq_smoothLocus] at this
  haveI hsm : Smooth ((μ ≫ f) ∣_ U₀) :=
    smooth_morphismRestrict_of_smoothLocus (μ ≫ f) U₀ fun x hx => hsmAll x (hU₀T hx)
  obtain ⟨Q, hQ⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff U₀.ι P).2
    (by rw [Scheme.Opens.range_ι]; exact hηU₀)
  have hP₀coeff :
      (DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1 : Divisor Y)).coeff Q = 1 := by
    rw [DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_apply, hQ,
      Finsupp.single_apply, if_pos rfl]
  have hPclosed : IsClosed (P.support : Set Y) := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]; exact isClosed_closure
  have hGP : ∀ E : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀), P₀'.coeff E ≠ 0 →
      f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) ∈ (P.support : Set Y) := by
    intro E hE
    have hEs : E.genericPoint ∈ (P₀'.supp : Set _) :=
      DivisorWithCoeffs.support_subset_supp hE (MMP.Flips.primeDivisor_genericPoint_mem_support E)
    have hpre := coe_supp_subset_preimage_of_isPullback' ((μ ≫ f) ∣_ U₀) hP₀' hEs
    rw [Set.mem_preimage, coe_supp_eq_biUnion'] at hpre
    obtain ⟨Q', hQ', hQs⟩ := Set.mem_iUnion₂.mp hpre
    have hQP : OpenWeilRestriction.primeDivisorMap U₀.ι Q' = P := by
      by_contra hne
      have h0 : (Finsupp.single P (1 : ℤ)) (OpenWeilRestriction.primeDivisorMap U₀.ι Q') ≠ 0 := by
        have h := Finsupp.mem_support_iff.mp hQ'
        exact h
      exact h0 (by rw [Finsupp.single_apply, if_neg (fun h => hne h.symm)])
    have hcomm : U₀.ι (((μ ≫ f) ∣_ U₀) E.genericPoint) =
        f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) :=
      congrArg (fun φ => φ E.genericPoint) (morphismRestrict_ι (μ ≫ f) U₀)
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hQs
    have h2 : U₀.ι (((μ ≫ f) ∣_ U₀) E.genericPoint) ∈
        closure {U₀.ι (AlgebraicGeometry.PrimeDivisor.genericPoint Q')} := by
      refine map_mem_closure U₀.ι.base.hom.continuous hQs ?_
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact Set.mem_singleton _
    rw [← hcomm, ← hQP, AlgebraicGeometry.PrimeDivisor.support_eq_closure,
      OpenWeilRestriction.genericPoint_primeDivisorMap]
    exact h2
  have hcoeff1 : ∀ E : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀),
      f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) ∈ (P.support : Set Y) → P₀'.coeff E = 1 := by
    intro E hE
    have hsubX : ((OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E).support : Set X') ⊆
        (μ ≫ f) ⁻¹' (P.support : Set Y) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact closure_minimal (Set.singleton_subset_iff.2 hE)
        (hPclosed.preimage (μ ≫ f).continuous)
    have hsubW : (E.support : Set ((μ ≫ f) ⁻¹ᵁ U₀)) ⊆
        ((μ ≫ f) ∣_ U₀) ⁻¹' (Q.support : Set U₀) := by
      intro y hy
      have h1 := hsubX ((MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff
        ((μ ≫ f) ⁻¹ᵁ U₀).ι E y).2 hy)
      have hcomm : U₀.ι (((μ ≫ f) ∣_ U₀) y) = (μ ≫ f) (((μ ≫ f) ⁻¹ᵁ U₀).ι y) :=
        congrArg (fun φ => φ y) (morphismRestrict_ι (μ ≫ f) U₀)
      show ((μ ≫ f) ∣_ U₀) y ∈ Q.support
      rw [← MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U₀.ι Q, hQ, hcomm]
      exact h1
    have hmax := maximal_of_subset_preimage ((μ ≫ f) ∣_ U₀) Q E hsubW
    have := Divisor.IsPullback.coeff_eq_of_smooth_of_maximal hcart hP₀' hmax
    rw [this, hP₀coeff]
  have hHOR : ∀ E : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀),
      OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E ∈ G.support →
      f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = genericPoint Y := by
    intro E hEG
    have hcl : IsClosed (((μ ≫ f) ⁻¹ᵁ U₀).ι ⁻¹'
        ((OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E).support : Set X')) := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact isClosed_closure.preimage ((μ ≫ f) ⁻¹ᵁ U₀).ι.continuous
    have hmem : ((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint ∈
        (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E).support :=
      (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff
        ((μ ≫ f) ⁻¹ᵁ U₀).ι E _).2 (MMP.Flips.primeDivisor_genericPoint_mem_support E)
    obtain ⟨x, hxS, hxcl⟩ := hcl.exists_closed_singleton ⟨E.genericPoint, hmem⟩
    have hx' : IsClosed ({((μ ≫ f) ⁻¹ᵁ U₀).ι x} : Set X') :=
      isClosed_singleton_of_isOpenImmersion (μ ≫ sX) _ hxcl
    have hxT : (μ ≫ f) (((μ ≫ f) ⁻¹ᵁ U₀).ι x) ∈ T₀ := hU₀T x.2
    obtain ⟨t, z, hz⟩ : ∃ t z, (μ ≫ f).fiberι t z = ((μ ≫ f) ⁻¹ᵁ U₀).ι x :=
      ⟨_, (μ ≫ f).asFiber _, Scheme.Hom.fiberι_asFiber _ _⟩
    have hpx : (μ ≫ f) ((μ ≫ f).fiberι t z) = t :=
      (Set.ext_iff.mp (Scheme.Hom.range_fiberι (μ ≫ f) t) _).mp ⟨z, rfl⟩
    have ht : t ∈ T₀ := by rw [← hpx, hz]; exact hxT
    have hcl' : IsClosed ({(μ ≫ f).fiberι t z} : Set X') := by rw [hz]; exact hx'
    have := (hrel t ht z hcl').1 _ hEG (by rw [hz]; exact hxS)
    have h2 : Mori.PrimeDivisor.genericPoint
        (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E) =
        ((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint :=
      OpenWeilRestriction.genericPoint_primeDivisorMap _ _
    rw [h2] at this
    exact this
  let Pset : Finset (Mori.PrimeDivisor X') :=
    P₀'.support.image (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι)
  let Dtot : Divisor X' := MMP.Intersection.reducedDivisorOf (G.support ∪ Pset)
  have hDtotsupp : Dtot.support = G.support ∪ Pset := MMP.Intersection.support_reducedDivisorOf _
  have hDred : ∀ E, Dtot.coeff E = 0 ∨ Dtot.coeff E = 1 :=
    MMP.Intersection.isReducedEffective_reducedDivisorOf _
  have hSprop : ∀ E ∈ Dtot.support,
      E ∈ G.support ∨ (E.support : Set X') ⊆ (μ ≫ f) ⁻¹' (P.support : Set Y) := by
    intro E hE
    rw [hDtotsupp] at hE
    rcases Finset.mem_union.mp hE with h | h
    · exact Or.inl h
    · right
      obtain ⟨E₀, hE₀, rfl⟩ := Finset.mem_image.mp h
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure,
        OpenWeilRestriction.genericPoint_primeDivisorMap]
      exact closure_minimal (Set.singleton_subset_iff.2
        (hGP E₀ (by rw [DivisorWithCoeffs.coeff_apply]; exact Finsupp.mem_support_iff.mp hE₀)))
        (hPclosed.preimage (μ ≫ f).continuous)
  have hloc : ∀ x : (μ ≫ f) ⁻¹ᵁ U₀, IsClosed ({x} : Set ((μ ≫ f) ⁻¹ᵁ U₀)) →
      ∃ (m : ℕ) (z : Fin m → X'.presheaf.stalk (((μ ≫ f) ⁻¹ᵁ U₀).ι x))
        (jj : {E : Mori.PrimeDivisor X' //
          E ∈ Dtot.support ∧ ((μ ≫ f) ⁻¹ᵁ U₀).ι x ∈ E.support} → Fin m),
        IsRegularSystemOfParameters z ∧ Function.Injective jj ∧
          ∀ E, IdealSheafData.stalk E.1.idealSheaf (((μ ≫ f) ⁻¹ᵁ U₀).ι x) =
            Ideal.span {z (jj E)} := by
    intro x hx
    have hx' : IsClosed ({((μ ≫ f) ⁻¹ᵁ U₀).ι x} : Set X') :=
      isClosed_singleton_of_isOpenImmersion (μ ≫ sX) _ hx
    have hxU : (μ ≫ f) (((μ ≫ f) ⁻¹ᵁ U₀).ι x) ∈ U₀ := x.2
    generalize ((μ ≫ f) ⁻¹ᵁ U₀).ι x = x' at hx' hxU ⊢
    obtain ⟨t, z, rfl⟩ : ∃ t z, (μ ≫ f).fiberι t z = x' :=
      ⟨_, (μ ≫ f).asFiber x', Scheme.Hom.fiberι_asFiber _ _⟩
    have hpx : (μ ≫ f) ((μ ≫ f).fiberι t z) = t :=
      (Set.ext_iff.mp (Scheme.Hom.range_fiberι (μ ≫ f) t) _).mp ⟨z, rfl⟩
    have htU : t ∈ U₀ := hpx ▸ hxU
    obtain ⟨-, hsmx, hrelf⟩ := hrel t (hU₀T htU) z hx'
    exact exists_localCoords (sV := μ ≫ sX) (μ ≫ f) hGsnc P Dtot.support hSprop t z hx' hsmx
      hrelf (fun hyP => hUgood _ hxU.1 hyP)
  have hGsncW : MMP.Flips.IsSNCDivisor (((μ ≫ f) ⁻¹ᵁ U₀).ι ≫ μ ≫ sX)
      (Finsupp.comapDomain (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι) Dtot
        (OpenWeilRestriction.primeDivisorMap_injective _).injOn : Divisor ((μ ≫ f) ⁻¹ᵁ U₀)) :=
    isSNCDivisor_comapDomain_of_localCoords (μ ≫ sX) ((μ ≫ f) ⁻¹ᵁ U₀).ι Dtot hDred hloc
  obtain ⟨G', hG'⟩ : ∃ G' : Divisor ((μ ≫ f) ⁻¹ᵁ U₀), G' = Finsupp.comapDomain
      (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι) Dtot
      (OpenWeilRestriction.primeDivisorMap_injective _).injOn := ⟨_, rfl⟩
  rw [← hG'] at hGsncW
  have hG'supp : ∀ E, E ∈ G'.support ↔
      OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E ∈ Dtot.support := by
    intro E; rw [hG', Finsupp.mem_support_iff, Finsupp.mem_support_iff]; rfl
  have hBG' : ∀ E, (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E ≠ 0 → E ∈ G'.support := by
    intro E hE
    rw [DivisorWithCoeffs.coeff_restrictOpen] at hE
    have h1 := hBG _ hE
    rw [hG'supp, hDtotsupp]
    apply Finset.mem_union_left
    rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, h1]; exact one_ne_zero
  have hPG' : ∀ E, P₀'.coeff E ≠ 0 → E ∈ G'.support := by
    intro E hE
    rw [hG'supp, hDtotsupp]
    apply Finset.mem_union_right
    exact Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr
      (by rwa [DivisorWithCoeffs.coeff_apply] at hE))
  have key := exists_isSubLcOver_add_smul_iff_of_isSNCDivisor hX f hΩ hK hKcart P hηU₀ hcart rfl
    μ hμ hX'v hX's B' P₀' G' hRC ⟨hB0, hP₀'⟩ hGsncW hBG' hPG'
  have hηP_ne : (P.genericPoint : Y) ≠ genericPoint Y := fun h =>
    genericPoint_notMem_primeDivisor_support P
      (h ▸ MMP.Flips.primeDivisor_genericPoint_mem_support P)
  have hcoeffB : ∀ E : Mori.PrimeDivisor ((μ ≫ f) ⁻¹ᵁ U₀),
      f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) ≠ genericPoint Y →
      (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E = 0 := by
    intro E hE
    by_contra hne
    rw [DivisorWithCoeffs.coeff_restrictOpen] at hne
    have h1 := hBG _ hne
    exact hE (hHOR E (by
      rw [Finsupp.mem_support_iff, ← DivisorWithCoeffs.coeff_apply, h1]; exact one_ne_zero))
  have hS : ∀ t : ℝ, (∀ E ∈ G'.support,
      (f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = genericPoint Y ∨
        f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = P.genericPoint) →
        (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E + t * (P₀'.coeff E : ℝ) ≤ 1) ↔ t ≤ 1 := by
    intro t
    constructor
    · intro H
      obtain ⟨E₀, hE₀η, hE₀pos⟩ := exists_primeDivisor_over_primeDivisor (μ ≫ f) hsurjh P U₀
        hηU₀ _ rfl hcart hP₀'
      have hE₀mem : E₀ ∈ G'.support := hPG' E₀ (ne_of_gt hE₀pos)
      have hE₀η' : f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E₀.genericPoint)) = P.genericPoint := hE₀η
      have hm : P₀'.coeff E₀ = 1 :=
        hcoeff1 E₀ (hE₀η' ▸ MMP.Flips.primeDivisor_genericPoint_mem_support P)
      have hβ := hcoeffB E₀ (by rw [hE₀η']; exact hηP_ne)
      have := H E₀ hE₀mem (Or.inr hE₀η')
      rw [hβ, hm] at this
      simpa using this
    · intro ht E hE hcond
      have hEs := (hG'supp E).mp hE
      rw [hDtotsupp] at hEs
      rcases Finset.mem_union.mp hEs with hEG | hEP
      · have hEy := hHOR E hEG
        have hm0 : P₀'.coeff E = 0 := by
          by_contra hne
          have := hGP E hne
          rw [hEy] at this
          exact genericPoint_notMem_primeDivisor_support P this
        have hβ : (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E ≤ 1 := by
          rw [DivisorWithCoeffs.coeff_restrictOpen]
          refine hB'le _ ?_
          rw [show Mori.PrimeDivisor.genericPoint
              (OpenWeilRestriction.primeDivisorMap ((μ ≫ f) ⁻¹ᵁ U₀).ι E) =
              ((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint from
            OpenWeilRestriction.genericPoint_primeDivisorMap _ _]
          exact hEy
        rw [hm0]
        simpa using hβ
      · obtain ⟨E₀, hE₀, hE₀E⟩ := Finset.mem_image.mp hEP
        obtain rfl : E₀ = E := OpenWeilRestriction.primeDivisorMap_injective _ hE₀E
        have hcne : P₀'.coeff E₀ ≠ 0 := by
          rw [DivisorWithCoeffs.coeff_apply]; exact Finsupp.mem_support_iff.mp hE₀
        have hEP' := hGP E₀ hcne
        have hm1 := hcoeff1 E₀ hEP'
        have hcond' : f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E₀.genericPoint)) = P.genericPoint := by
          rcases hcond with h | h
          · exact absurd (h ▸ hEP') (genericPoint_notMem_primeDivisor_support P)
          · exact h
        have hβ := hcoeffB E₀ (by rw [hcond']; exact hηP_ne)
        rw [hβ, hm1]
        simpa using ht
  refine le_antisymm ?_ ?_
  · exact (hS _).mp ((key _).mp
      ((IsSubLcOverGenericPoint.mem_lcThresholdSet_iff_le f Ω hΩ Br hB P _).mpr le_rfl))
  · exact (IsSubLcOverGenericPoint.mem_lcThresholdSet_iff_le f Ω hΩ Br hB P 1).mp
      ((key 1).mpr ((hS 1).mpr le_rfl))

/-- The threshold is `1` outside a finite set of prime divisors. -/
private theorem exists_finite_lcThresholdOver_eq_one {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [AlgebraicGeometry.IsVariety k sY] (f : X ⟶ Y) [IsProper f] [Surjective f]
    (hf : f ≫ sY = sX) {n : ℕ} (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (B : QDivisor X)
    (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    (hB : IsSubLcOverGenericPoint sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B)) :
    ∃ S : Set (Mori.PrimeDivisor Y), S.Finite ∧ ∀ P ∉ S,
      lcThresholdOver sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P = 1 := by
  classical
  have hB0 := hB
  obtain ⟨hKcart, U₁, hU₁ne, hsub⟩ := hB0
  have hXnv : IsNormalVariety k sX := hsub.1
  have hKcan : (divisorOfForm Ω).IsCanonicalDivisor sX n := hsub.2.1
  have hsurjf : Function.Surjective f := Surjective.surj
  haveI hYc : CompactSpace Y := ⟨by
    have := (isCompact_univ (X := X)).image f.base.hom.continuous
    rwa [Set.image_univ_of_surjective hsurjf] at this⟩
  haveI : IsDominant f := inferInstance
  let Δ : RDivisor X := Finsupp.mapRange (fun r : ℝ => if r ≠ 0 then (1 : ℝ) else 0) (by simp)
    (QDivisor.toRDivisor B)
  have hΔc : ∀ Q, ((QDivisor.toRDivisor B).coeff Q ≠ 0 → Δ.coeff Q = 1) ∧
      ((QDivisor.toRDivisor B).coeff Q = 0 → Δ.coeff Q = 0) :=
    fun Q => by
      simp only [Δ, DivisorWithCoeffs.coeff_apply, Finsupp.mapRange_apply]
      exact ⟨fun h => if_pos h, fun h => by simp [h]⟩
  have hΔ : IsBoundary Δ := fun E => by
    by_cases h0 : (QDivisor.toRDivisor B).coeff E = 0
    · rw [(hΔc E).2 h0]; simp
    · rw [(hΔc E).1 h0]; simp
  have hΔB : ∀ Q, (QDivisor.toRDivisor B).coeff Q ≠ 0 → Δ.coeff Q ≠ 0 := fun Q h => by
    rw [(hΔc Q).1 h]; exact one_ne_zero
  obtain ⟨X', μ, hlog, hproj, -, hbir, G, hG01, hGiff, -, hGsnc⟩ :=
    exists_isLogResolution_isEffectiveCartierDivisor_comap sX hXnv Δ hΔ (ι := PEmpty.{1})
      PEmpty.elim PEmpty.rec
  obtain ⟨-, hvar, hsm, hprop, -⟩ := hlog
  haveI : IsIntegral X' := hvar.toIsIntegral
  haveI : LocallyOfFiniteType (μ ≫ sX) := hvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian (μ ≫ sX)
  haveI : IsNormal X' :=
    isNormal_of_isRegular X' (MMP.Threefold.Resolution.isRegular_of_isSmoothScheme hsm)
  haveI : IsProper μ := hprop
  haveI : IsDominant μ := hbir.isDominant
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace μ
  haveI : AlgebraicGeometry.IsVariety k (μ ≫ sX) := hvar
  have hY' : IsNormalVariety k (μ ≫ sX) := ⟨hvar, inferInstance⟩
  obtain ⟨G', hG'⟩ := (existsUnique_isRCartierPullback μ hKcart).exists
  let B' : RDivisor X' :=
    G' - Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω))
  have hB' : IsRCartierPullback μ (Divisor.toRDivisor (divisorOfForm Ω) + QDivisor.toRDivisor B)
      (Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B') := by
    have : Divisor.toRDivisor (divisorOfForm (pullbackRationalPluriForms sX μ Ω)) + B' = G' := by
      simp [B']
    rw [this]; exact hG'
  have hBG : ∀ F : Mori.PrimeDivisor X', B'.coeff F ≠ 0 → G.coeff F = 1 := fun F hF =>
    coeff_eq_one_of_coeff_ne_zero hXnv hΩ hKcan hKcart hΔB μ hY' hbir hB'
      (fun P' hP' => (hGiff P').2 (Or.elim hP' Or.inl fun h => Or.inr (Or.inl h))) hF
  have hB'le : ∀ F : Mori.PrimeDivisor X', f (μ F.genericPoint) = genericPoint Y →
      B'.coeff F ≤ 1 := by
    intro F hF
    obtain ⟨x, hx⟩ := hU₁ne
    have hηU₁ : genericPoint Y ∈ U₁ :=
      ((genericPoint_spec Y).mem_open_set_iff U₁.isOpen).2 ⟨f x, trivial, hx⟩
    haveI : Nonempty (f ⁻¹ᵁ U₁) := ⟨⟨x, hx⟩⟩
    exact coeff_le_one_of_isSubLcOver f U₁ hΩ hKcan hKcart hsub μ hY' hbir hB' F (by
      change f (μ F.genericPoint) ∈ U₁
      rw [hF]; exact hηU₁)
  obtain ⟨T₀, hdense, hle, hrel⟩ := IsSNCDivisor.exists_dense_open_relativeSNC (sV := μ ≫ sX)
    (sT := sY) hsm (μ ≫ f) (by rw [Category.assoc, hf]) hGsnc
  refine ⟨{P | P.genericPoint ∉ T₀}, finite_primeDivisor_genericPoint_notMem T₀ hdense,
    fun P hP => ?_⟩
  have hP' : P.genericPoint ∈ T₀ := by
    by_contra h; exact hP h
  exact lcThresholdOver_eq_one_of_mem f hf Ω hΩ (QDivisor.toRDivisor B) hB μ hbir hvar hsm hB'
    hGsnc hBG hB'le hle hrel P hP'

/-- **The discriminant is a `ℚ`-divisor.** Let `f : X ⟶ Y` be a proper surjective `k`-morphism of
normal varieties over a field of characteristic zero, `Ω ≠ 0` a rational top form on `X` with
`K_X = div_X(Ω)`, and `B` a `ℚ`-divisor on `X` with `K_X + B` `ℚ`-Cartier such that `(X, B)` is
sub-lc over the generic point of `Y`. Then the discriminant `B_Y` of `f : (X, B) → Y` is a
`ℚ`-divisor: there is `D : QDivisor Y` with `coeff_P(B_Y) = coeff_P(D)` for every prime divisor
`P` of `Y`. -/
@[mmp "lem_cbf_discriminant_q_divisor"]
public theorem exists_qDivisor_discriminant_eq {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    {sY : Y ⟶ Spec (.of k)} [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [AlgebraicGeometry.IsVariety k sY] (f : X ⟶ Y) [IsProper f] [Surjective f]
    (hf : f ≫ sY = sX) {n : ℕ} (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (B : QDivisor X)
    (hKB : (Divisor.toQDivisor (divisorOfForm Ω) + B).IsQCartier)
    (hB : IsSubLcOverGenericPoint sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B)) :
    ∃ D : QDivisor Y, ∀ P : Mori.PrimeDivisor Y,
      discriminant sX f n (divisorOfForm Ω) (QDivisor.toRDivisor B) P = (D.coeff P : ℝ) := by
  classical
  obtain ⟨S, hS, hS1⟩ := exists_finite_lcThresholdOver_eq_one f hf Ω hΩ B hKB hB
  have hrat := fun P => exists_rat_lcThresholdOver_eq f Ω hΩ B hKB hB P
  choose q hq using hrat
  refine ⟨Finsupp.ofSupportFinite (fun P => if P ∈ S then 1 - q P else 0)
    (hS.subset fun P hP => by
      by_contra hPS
      exact hP (if_neg hPS)), fun P => ?_⟩
  by_cases hP : P ∈ S
  · simp [DivisorWithCoeffs.coeff_apply, Finsupp.ofSupportFinite_coe, hP, discriminant, hq P]
  · simp [DivisorWithCoeffs.coeff_apply, Finsupp.ofSupportFinite_coe, hP, discriminant, hS1 P hP]

end MMP.Flips.IsSubLcOverGenericPoint
