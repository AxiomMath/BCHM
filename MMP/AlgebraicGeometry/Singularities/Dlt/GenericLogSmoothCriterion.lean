module

public import MMP.AlgebraicGeometry.Singularities.Pair.DivisoriallyLogTerminal
public import MMP.AlgebraicGeometry.Singularities.Pair.NonKltCentre
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Singularities.Snc.RestrictOpen
public import MMP.AlgebraicGeometry.Divisor.QCartierFiniteDescent

/-!
# A dlt criterion at the generic points of the non-klt centres

Let `(X, Δ)` be a log pair whose boundary `Δ` has coefficients in `[0, 1]`. Then `(X, Δ)` is
divisorially log terminal if and only if, for every non-klt centre `W` of `(X, Δ)`, the generic
point of `W` has an open neighbourhood `X' ⊆ X` such that `(X', Δ|_{X'})` is log smooth.

For `⇒`, take the closed subset `Z` given by `BCHM.IsDivisoriallyLogTerminal.exists_closeds`: the
centre of a divisor of non-positive log discrepancy is not contained in `Z`, so its generic point
lies in `X ∖ Z`. For `⇐`, let `O` be the union of all open subsets on which the pair is log smooth;
log smoothness is local, so `(O, Δ|_O)` is log smooth, and every divisor over `X` with centre in
`Z = X ∖ O` has positive log discrepancy.

## Main results

* `BCHM.isDivisoriallyLogTerminal_iff_forall_isNonKltCentre`: the dlt criterion.

## Implementation notes

The variety is a `k`-scheme `X` with structure morphism `sX : X ⟶ Spec k` over a perfect field `k`;
[BCHM] works over `k = ℂ`. Over a perfect field the smooth locus of `X` is dense, so some nonempty
open subset avoiding `Supp Δ` is log smooth; this is needed for `⇐` when the pair has no non-klt
centre.

[BCHM] assumes `(X, Δ)` log canonical; only the consequences that `(X, Δ)` is a log pair
(`BCHM.IsLogPair`) and that `Δ` is a boundary (`Flips.IsBoundary`) are used, and these are the
hypotheses here. The open neighbourhood `X'` is an open subscheme `U : X.Opens`, the restriction
`Δ|_{X'}` is `Mori.DivisorWithCoeffs.restrictOpen U Δ`, and "the generic point of `W`" is any `η`
with `IsGenericPoint η W`; a non-klt centre is the centre of a divisor over `X`, an irreducible
closed subset, so it has exactly one generic point.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of log
  general type*][BCHM], §3.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM

open MMP.Mori MMP.Flips

variable {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]

private theorem isSmoothScheme_restrictOpen_iff (V : X.Opens) :
    IsSmoothScheme (V.ι ≫ sX) ↔ V ≤ Mori.smoothLocus sX := by
  haveI : LocallyOfFinitePresentation sX :=
    (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := sX)).mpr inferInstance
  unfold IsSmoothScheme
  rw [smoothLocus_eq_smoothLocus, ← Scheme.Hom.preimage_smoothLocus_eq,
    ← smoothLocus_eq_smoothLocus]
  constructor
  · intro h x hx
    have : (⟨x, hx⟩ : V) ∈ V.ι ⁻¹ᵁ Mori.smoothLocus sX := h ▸ trivial
    exact this
  · intro h
    exact eq_top_iff.2 fun x _ => h x.2

/-- The restriction of a log pair to a nonempty open subscheme is a log pair. -/
private theorem isLogPair_restrictOpen {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (U : X.Opens)
    [Nonempty U] : IsLogPair (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  have hX := hΔ.isNormalVariety
  haveI := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty U
  obtain ⟨n, K, hK, m, r, L, hLc, hsum⟩ := hΔ.exists_isCanonicalDivisor
  refine ⟨hX.restrictOpen U, fun P => ?_, n, K.restrictOpen U, hK.restrictOpen hX U, m, r,
    fun j => (L j).restrictOpen U,
    fun j => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hLc j) U, ?_⟩
  · rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact hΔ.isEffective _
  · ext P
    have key := congrArg (fun D : RDivisor X =>
      D.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)) hsum
    have h1 : ∀ Q : MMP.Mori.PrimeDivisor X,
        (∑ j, r j • (L j).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * ((L j).coeff Q : ℝ) := fun Q => coeff_sum_smul_toRDivisor r L Q
    have h2 : ∀ Q : MMP.Mori.PrimeDivisor U.toScheme,
        (∑ j, r j • ((L j).restrictOpen U).mapCoeffs (Int.cast : ℤ → ℝ) Int.cast_zero).coeff Q =
          ∑ j, r j * (((L j).restrictOpen U).coeff Q : ℝ) := fun Q =>
      coeff_sum_smul_toRDivisor r (fun j => (L j).restrictOpen U) Q
    rw [h1] at key
    rw [h2]
    simp only [DivisorWithCoeffs.coeff_add, Divisor.coeff_toRDivisor,
      DivisorWithCoeffs.coeff_restrictOpen] at key ⊢
    exact key

/-- Log smoothness is local: if `(U, Δ|_U)` is log smooth for the members `U` of a family of open
subschemes of `X`, it is log smooth for any nonempty open `O` covered by them. -/
private theorem isLogSmooth_restrictOpen_of_forall_mem {Δ : RDivisor X} (hΔ : IsLogPair sX Δ)
    (𝒰 : Set X.Opens) (O : X.Opens) [Nonempty O] (hO : ∀ x ∈ O, ∃ U ∈ 𝒰, x ∈ U)
    (h𝒰 : ∀ U ∈ 𝒰, IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ)) :
    IsLogSmooth (O.ι ≫ sX) (DivisorWithCoeffs.restrictOpen O Δ) := by
  classical
  refine ⟨isLogPair_restrictOpen hΔ O, ?_, ?_⟩
  · rw [isSmoothScheme_restrictOpen_iff]
    intro x hx
    obtain ⟨U, hU, hxU⟩ := hO x hx
    exact (isSmoothScheme_restrictOpen_iff U).mp (h𝒰 U hU).isSmoothScheme hxU
  · rw [MMP.Intersection.reducedDivisor_restrictOpen]
    refine isSNCDivisor_restrictOpen_of_forall_mem (S := MMP.Intersection.reducedDivisor Δ)
      (MMP.Intersection.isReducedEffective_reducedDivisorOf _) 𝒰 O hO fun U hU => ?_
    rw [← MMP.Intersection.reducedDivisor_restrictOpen]
    exact (h𝒰 U hU).isSNCDivisor

/-- On an open subset of the smooth locus missing `Supp Δ`, the restriction of `Δ` is zero and the
restricted pair is log smooth. -/
private theorem isLogSmooth_restrictOpen_of_smoothLocus [PerfectField k] {Δ : RDivisor X}
    (hΔ : IsLogPair sX Δ) (U : X.Opens) [Nonempty U] (hU : U ≤ Mori.smoothLocus sX)
    (hΓ : ∀ x ∈ U, x ∉ Δ.supp) :
    IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  have hΓ0 : DivisorWithCoeffs.restrictOpen U Δ = 0 := by
    refine DivisorWithCoeffs.ext' fun W => ?_
    rw [DivisorWithCoeffs.coeff_zero, DivisorWithCoeffs.coeff_restrictOpen]
    by_contra hne
    have hmem := DivisorWithCoeffs.support_subset_supp hne
      (MMP.Flips.primeDivisor_genericPoint_mem_support
        (OpenWeilRestriction.primeDivisorMap U.ι W))
    refine hΓ _ W.genericPoint.2 ?_
    have e := OpenWeilRestriction.genericPoint_primeDivisorMap U.ι W
    exact (congrArg (· ∈ (Δ.supp : Set X)) e).mp hmem
  have hsm : IsSmoothScheme (U.ι ≫ sX) := (isSmoothScheme_restrictOpen_iff U).mpr hU
  refine ⟨isLogPair_restrictOpen hΔ U, hsm, ?_⟩
  rw [hΓ0]
  have h0 : MMP.Intersection.reducedDivisor (0 : RDivisor U.toScheme) = 0 := by
    simp [MMP.Intersection.reducedDivisor, MMP.Intersection.reducedDivisorOf]
  rw [h0]
  refine ⟨fun E => Or.inl rfl, fun E hE => by simp at hE, fun p _ => ?_⟩
  have : IsRegularLocalRing (U.toScheme.presheaf.stalk p) :=
    ((MMP.singularLocus_ne_top_and_dense_smoothLocus sX).2 (U.ι ≫ sX) hsm p).1
  obtain ⟨m, z, hz⟩ := MMP.Mori.exists_isRegularSystemOfParameters (U.toScheme.presheaf.stalk p)
  exact ⟨m, z, fun E => absurd E.2.1 (by simp), hz, fun E => absurd E.2.1 (by simp),
    fun E => absurd E.2.1 (by simp)⟩

/-- The generic point of every non-klt centre of a dlt pair has a log smooth open neighbourhood. -/
public theorem exists_isLogSmooth_of_isDivisoriallyLogTerminal {Δ : RDivisor X}
    (h : IsDivisoriallyLogTerminal sX Δ) :
    ∀ W : Set X, IsNonKltCentre sX Δ W → ∀ η : X, IsGenericPoint η W →
      ∃ U : X.Opens, η ∈ U ∧
        IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) := by
  obtain ⟨-, -, Z, hZ, hpos⟩ := h
  rintro W ⟨-, F, n, K, b, hFW, hlb, hb0⟩ η hη
  refine ⟨(Z.compl : X.Opens), ?_, hZ⟩
  by_contra hηc
  have hηZ : η ∈ (Z : Set X) := by
    by_contra h'
    exact hηc (show η ∈ (Z.compl : X.Opens) from h')
  have hsub : (F.center : Set X) ⊆ Z := by
    rw [hFW, ← hη.def]
    exact closure_minimal (Set.singleton_subset_iff.2 hηZ) Z.isClosed
  exact absurd (hpos n K F hsub b hlb) (not_lt.2 hb0)

/-- A boundary on a log pair is divisorially log terminal if the generic point of every non-klt
centre has a log smooth open neighbourhood. -/
public theorem isDivisoriallyLogTerminal_of_forall_isNonKltCentre [PerfectField k]
    {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (hb : IsBoundary Δ)
    (h : ∀ W : Set X, IsNonKltCentre sX Δ W → ∀ η : X, IsGenericPoint η W →
      ∃ U : X.Opens, η ∈ U ∧
        IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ)) :
    IsDivisoriallyLogTerminal sX Δ := by
  classical
  let 𝒰 : Set X.Opens :=
    {U | IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ)}
  let O : X.Opens := sSup 𝒰
  let S : X.Opens := Mori.smoothLocus sX ⊓ Δ.supp.compl
  have hgen : genericPoint X ∈ S := by
    refine ⟨MMP.Threefold.Mori.OpenRestriction.genericPoint_mem_smoothLocus', ?_⟩
    intro hmem
    obtain ⟨E, -, hE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hmem
    exact MMP.Threefold.Mori.OpenRestriction.genericPoint_notMem_support E hE
  haveI : Nonempty S := ⟨⟨genericPoint X, hgen⟩⟩
  have hS𝒰 : S ∈ 𝒰 :=
    isLogSmooth_restrictOpen_of_smoothLocus hΔ S (fun x hx => hx.1) (fun x hx => hx.2)
  have hSO : S ≤ O := le_sSup hS𝒰
  haveI : Nonempty O := ⟨⟨genericPoint X, hSO hgen⟩⟩
  have hO : ∀ x ∈ O, ∃ U ∈ 𝒰, x ∈ U := fun x hx => by
    simpa [O, TopologicalSpace.Opens.mem_sSup] using hx
  have hOls : IsLogSmooth (O.ι ≫ sX) (DivisorWithCoeffs.restrictOpen O Δ) :=
    isLogSmooth_restrictOpen_of_forall_mem hΔ 𝒰 O hO fun U hU => hU
  let Z : TopologicalSpace.Closeds X := ⟨(O : Set X)ᶜ, O.isOpen.isClosed_compl⟩
  have hZc : (Z.compl : X.Opens) = O := by ext; simp [Z]
  refine ⟨hΔ, hb, Z, by rw [hZc]; exact hOls, ?_⟩
  intro n K E hEZ b hlb
  by_contra hneg
  have hirr : IsIrreducible (E.center : Set X) := E.center.isIrreducible
  have hη : IsGenericPoint hirr.genericPoint (E.center : Set X) := by
    have := hirr.isGenericPoint_genericPoint_closure
    rwa [E.center.isClosed.closure_eq] at this
  obtain ⟨U, hηU, hUls⟩ :=
    h (E.center : Set X) ⟨hΔ, E, n, K, b, rfl, hlb, not_lt.1 hneg⟩ _ hη
  have hUO : U ≤ O := le_sSup hUls
  exact hEZ hη.mem (hUO hηU)

/-- **dlt criterion.** A log pair `(X, Δ)` with `Δ` a boundary is divisorially log terminal if and
only if the generic point of every non-klt centre `W` of `(X, Δ)` has an open neighbourhood
`U ⊆ X` with `(U, Δ|_U)` log smooth. -/
@[mmp "lem_bcv_dlt_generic_log_smooth"]
public theorem isDivisoriallyLogTerminal_iff_forall_isNonKltCentre [PerfectField k]
    {Δ : RDivisor X} (hΔ : IsLogPair sX Δ) (hb : IsBoundary Δ) :
    IsDivisoriallyLogTerminal sX Δ ↔
      ∀ W : Set X, IsNonKltCentre sX Δ W → ∀ η : X, IsGenericPoint η W →
        ∃ U : X.Opens, η ∈ U ∧
          IsLogSmooth (U.ι ≫ sX) (DivisorWithCoeffs.restrictOpen U Δ) :=
  ⟨exists_isLogSmooth_of_isDivisoriallyLogTerminal,
    isDivisoriallyLogTerminal_of_forall_isNonKltCentre hΔ hb⟩

end MMP.BCHM
