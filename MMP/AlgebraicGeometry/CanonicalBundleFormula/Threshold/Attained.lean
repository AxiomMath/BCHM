module
public import MMP.AlgebraicGeometry.Morphisms.DominantMorphismRestrict
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.Defs
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.LogResolution
public import MMP.AlgebraicGeometry.CanonicalBundleFormula.Threshold.ComputingResolutionExists

/-!
# The threshold over a prime divisor is attained

Let `f : X ⟶ Y` be a proper surjective morphism of normal varieties over a field `k` of
characteristic zero, `K_X = div_X(Ω)` for a nonzero rational top form `Ω`, and `B` an
`ℝ`-divisor on `X` with `K_X + B` `ℝ`-Cartier such that `(X, B)` is sub-lc over the generic point
of `Y`. For a prime divisor `P` of `Y`, the set `S_P(f, B)` of reals `t` for which there is an
open `U ∋ η_P` with `P|_U` Cartier and `(X, B|_{f⁻¹(U)} + t f^*P_U)` sub-lc over `U` is exactly
the half-line `(-∞, λ_P]`, where `λ_P` is the threshold of `(X, B)` over `P`. In particular
`S_P` is non-empty and bounded above, and the supremum `λ_P` is attained.

## Main results

* `Flips.IsSubLcOverGenericPoint.mem_lcThresholdSet_iff_le`: `t ∈ S_P(f, B)` if and only if
  `t ≤ λ_P`.

## Implementation notes

* The set `S_P(f, B)` is the set whose supremum defines `Flips.lcThresholdOver`; its membership
  condition is written out in `mem_lcThresholdSet_iff_le`, with the same data: an open `U ∋ η_P`
  with `f⁻¹(U)` non-empty, the restriction `P|_U` Cartier, and a pull-back `P'` of `P|_U` along
  `f ∣_ U` with `(X, B|_{f⁻¹(U)} + t P')` sub-lc over `U`.
* [FujinoMori2000] works over `ℂ`; here `k` is any field of characteristic zero, where log
  resolutions exist. The normality of `X` and the `ℝ`-Cartier condition on `K_X + B` are part of
  the sub-lc hypothesis `Flips.IsSubLcOverGenericPoint`. The base `Y` is any integral, locally
  Noetherian, normal scheme.

## References

* [O. Fujino, S. Mori, *A canonical bundle formula*][FujinoMori2000], §4
* [F. Ambro, *Shokurov's boundary property*][Ambro2004], §2
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Flips.IsSubLcOverGenericPoint

open MMP.Mori

/-- A finite family of affine constraints `β i + t * m i ≤ 1`, with `m i ≥ 0`, at least one
`m i > 0`, and `β i ≤ 1` when `m i = 0`, cuts out a half-line `(-∞, λ]`. -/
private theorem exists_Iic_eq_setOf_forall {ι : Type*} (s : Finset ι) (c : ι → Prop)
    (β m : ι → ℝ) (hm : ∀ i ∈ s, c i → 0 ≤ m i) (h0 : ∃ i ∈ s, c i ∧ 0 < m i)
    (h1 : ∀ i ∈ s, c i → m i = 0 → β i ≤ 1) :
    ∃ lam : ℝ, {t : ℝ | ∀ i ∈ s, c i → β i + t * m i ≤ 1} = Set.Iic lam := by
  classical
  let s' := s.filter (fun i => c i ∧ 0 < m i)
  have hne : s'.Nonempty := by
    obtain ⟨i, hi, hc, hp⟩ := h0
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hc, hp⟩⟩
  refine ⟨s'.inf' hne (fun i => (1 - β i) / m i), ?_⟩
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_Iic, Finset.le_inf'_iff, s', Finset.mem_filter]
  constructor
  · rintro h i ⟨hi, hc, hp⟩
    have := h i hi hc
    rw [le_div_iff₀ hp]
    linarith
  · intro h i hi hc
    rcases (hm i hi hc).eq_or_lt with h0' | hp
    · have := h1 i hi hc h0'.symm
      rw [← h0']
      simpa using this
    · have := h i ⟨hi, hc, hp⟩
      rw [le_div_iff₀ hp] at this
      linarith

/-- The support of a divisor is the union of the supports of its prime components. -/
private theorem coe_supp_eq_biUnion'' {X : Scheme.{u}} (D : Divisor X) :
    (D.supp : Set X) = ⋃ E ∈ D.support, (AlgebraicGeometry.PrimeDivisor.support E) := by
  rw [MMP.Mori.DivisorWithCoeffs.supp, TopologicalSpace.Closeds.coe_finset_sup,
    Finset.sup_set_eq_biUnion]
  rfl

/-- A rational function which is, at a point `x`, the image of a unit of `𝒪_{X,x}` has order zero
along every prime divisor through `x`. -/
private theorem ord_eq_zero_of_isUnit_stalk'' {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {x : X} {W : irreducibleComponents X} (hx : x ∈ W.1)
    (φ : (RationalFunctions X)ˣ) (a : (X.presheaf.stalk x)ˣ)
    (ha : (stalkToRationalFunctions X hx).hom a = (φ : RationalFunctions X) W)
    (E : MMP.Mori.PrimeDivisor X) (hE : x ∈ E.support) : E.ord φ = 0 := by
  have hspec : E.genericPoint ⤳ x := by
    rwa [specializes_iff_mem_closure, ← AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  obtain rfl : W = E.component :=
    eq_of_mem_irreducibleComponents hx (E.support_subset_component hE)
  rw [PrimeDivisor.ord_eq_ordUnit]
  refine PrimeDivisor.ordUnit_eq_zero_of_isUnit E
    ((a.isUnit).map (X.presheaf.stalkSpecializes hspec).hom) ?_
  rw [E.toComponent_stalkSpecializes hspec hx, ha]
  rfl

/-- The inverse image of the support of an effective Cartier divisor lies in the support of its
pull-back. -/
private theorem preimage_subset_coe_supp_of_isPullback'' {T S : Scheme.{u}} [IsIntegral T]
    [IsLocallyNoetherian T] [IsNormal T] [IsLocallyNoetherian S] [IsNormal S]
    (g : S ⟶ T) [IsDominant g]
    {B : Divisor T} (hBc : B.IsCartier) (hB0 : 0 ≤ B)
    {hB : ∀ Z : irreducibleComponents S, g (componentGenericPoint S Z) ∉ B.supp}
    {B' : Divisor S} (h : B.IsPullback g hB B') :
    g ⁻¹' (B.supp : Set T) ⊆ (B'.supp : Set S) := by
  intro y hy
  by_contra hyB'
  obtain ⟨U, hxU, φ, hφ⟩ := hBc (g y)
  obtain ⟨a, ha⟩ := (h.isLocalEquation hφ).exists_unit_stalk (show y ∈ g ⁻¹ᵁ U from hxU) hyB'
    (mem_pointComponent y)
  obtain ⟨s, hs⟩ := exists_stalk_eq_of_forall_zero_le_ord (mem_pointComponent (g y)) φ
    fun E hE => by rw [← hφ E ⟨g y, hE, hxU⟩]; exact hB0 E
  set Z := pointComponent y
  set z := componentGenericPoint S Z
  have hzy : z ⤳ y := (isGenericPoint_componentGenericPoint S Z).specializes
    (mem_pointComponent y)
  have hgzy : g z ⤳ g y := g.base.hom.map_specializes hzy
  have hzU : g z ∈ U := hgzy.mem_open U.isOpen hxU
  have hWz : g z ∈ (pointComponent (g y)).1 :=
    mem_irreducibleComponent_of_irreducibleSpace _ _
  obtain ⟨a₀, ha₀⟩ := hφ.exists_unit_stalk hzU (hB Z) hWz
  have hs₀ : (T.presheaf.stalkSpecializes hgzy).hom s = a₀ := by
    apply stalkToRationalFunctions_injective hWz
    rw [ha₀]
    change (T.presheaf.stalkSpecializes hgzy ≫ T.presheaf.stalkSpecializes _).hom s = _
    rw [TopCat.Presheaf.stalkSpecializes_comp]
    exact hs
  have hsa : (g.stalkMap y).hom s = a := by
    apply stalkToRationalFunctions_injective (mem_pointComponent y)
    rw [ha]
    have e1 := congrArg Units.val ((pullbackLocalEquation_apply g hB hφ Z hzU).trans
      (pullbackComponent_eq hB hφ hzU hWz a₀ ha₀))
    change ((pullbackLocalEquation g hB hφ : (RationalFunctions S)ˣ) : RationalFunctions S) Z =
      (g.stalkMap z).hom a₀ at e1
    rw [e1, ← hs₀]
    change _ = (g.stalkMap z).hom ((T.presheaf.stalkSpecializes hgzy).hom s)
    rw [Scheme.Hom.stalkSpecializes_stalkMap_apply]
    rfl
  have hsu : IsUnit s := (isUnit_map_iff (g.stalkMap y).hom s).mp (hsa ▸ a.isUnit)
  obtain ⟨E, hE, hyE⟩ := DivisorWithCoeffs.mem_supp_iff.mp hy
  exact hE ((hφ E ⟨g y, hyE, hxU⟩).trans
    (ord_eq_zero_of_isUnit_stalk'' (mem_pointComponent (g y)) φ hsu.unit hs E hyE))

/-- If the generic point of a prime divisor `E₂` of an open subscheme specializes to that of a
prime divisor `E`, then `E₂ = E`, since both have coheight one. -/
private theorem eq_of_specializes_genericPoint {X' : Scheme.{u}} [IsIntegral X']
    [IsLocallyNoetherian X'] [IsNormal X'] (W : X'.Opens) [Nonempty W]
    (E₂ E : MMP.Mori.PrimeDivisor W) (hsp : E₂.genericPoint ⤳ E.genericPoint) : E₂ = E := by
  haveI : IsIntegral W.toScheme := inferInstance
  have hsp' : W.ι E₂.genericPoint ⤳ W.ι E.genericPoint := hsp.map W.ι.base.hom.continuous
  have hc1 : Order.coheight (W.ι E₂.genericPoint) = 1 := by
    rw [← OpenWeilRestriction.genericPoint_primeDivisorMap W.ι E₂]
    exact (OpenWeilRestriction.primeDivisorMap W.ι E₂).coheight_genericPoint
  have hzc : Order.coheight (W.ι E.genericPoint) = 1 := by
    rw [← OpenWeilRestriction.genericPoint_primeDivisorMap W.ι E]
    exact (OpenWeilRestriction.primeDivisorMap W.ι E).coheight_genericPoint
  have heq : W.ι E₂.genericPoint = W.ι E.genericPoint := by
    by_contra hne
    have hlt : W.ι E.genericPoint < W.ι E₂.genericPoint := by
      refine lt_of_le_not_ge (Scheme.le_iff_specializes.2 hsp') fun h' => hne ?_
      exact (hsp'.antisymm (Scheme.le_iff_specializes.1 h')).eq
    have h2 := Order.coheight_add_one_le hlt
    rw [hc1, hzc] at h2
    exact absurd h2 (by decide)
  exact AlgebraicGeometry.PrimeDivisor.genericPoint_injective
    (W.ι.isOpenEmbedding.injective heq)

/-- The multiplicity of a prime divisor of `h⁻¹(U₀)` in the pull-back `h^*P₀` of `P|_{U₀}` is
non-negative, and positive when the prime divisor lies over `P`. -/
private theorem coeff_pullback_nonneg_and_pos {X' Y : Scheme.{u}} [IsIntegral X']
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X'] [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] (h : X' ⟶ Y) [IsDominant h]
    (P : MMP.Mori.PrimeDivisor Y) (U₀ : Y.Opens)
    (hU₀ : P.genericPoint ∈ U₀) (P₀ : Divisor U₀)
    (hP₀ : P₀ = DivisorWithCoeffs.restrictOpen U₀ (Finsupp.single P 1 : Divisor Y))
    (hcart : P₀.IsCartier)
    {hB : ∀ Z : irreducibleComponents (h ⁻¹ᵁ U₀), (h ∣_ U₀) (componentGenericPoint _ Z) ∉ P₀.supp}
    {P₀' : Divisor (h ⁻¹ᵁ U₀)} (hp : P₀.IsPullback (h ∣_ U₀) hB P₀')
    (E : MMP.Mori.PrimeDivisor (h ⁻¹ᵁ U₀)) :
    0 ≤ P₀'.coeff E ∧
      (h ((h ⁻¹ᵁ U₀).ι E.genericPoint) = P.genericPoint → 0 < P₀'.coeff E) := by
  classical
  haveI : Nonempty U₀ := ⟨⟨_, hU₀⟩⟩
  haveI : Nonempty (h ⁻¹ᵁ U₀) := ⟨E.genericPoint⟩
  haveI : IsIntegral (h ⁻¹ᵁ U₀).toScheme := inferInstance
  haveI : IsIntegral U₀.toScheme := inferInstance
  haveI : IsDominant (h ∣_ U₀) :=
    (isDominant_morphismRestrict_iff h (U₀.isOpen.dense ⟨_, hU₀⟩)).2 inferInstance
  haveI : AlgebraicGeometry.IsNoetherian X' := {}
  haveI : CompactSpace (h ⁻¹ᵁ U₀) :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  have hcomm : ∀ v : (h ⁻¹ᵁ U₀), U₀.ι ((h ∣_ U₀) v) = h ((h ⁻¹ᵁ U₀).ι v) := fun v =>
    congrArg (fun φ => φ v) (morphismRestrict_ι h U₀)
  have hP₀coeff : ∀ Q : MMP.Mori.PrimeDivisor U₀, P₀.coeff Q =
      if P = OpenWeilRestriction.primeDivisorMap U₀.ι Q then 1 else 0 := by
    intro Q
    rw [hP₀, DivisorWithCoeffs.coeff_restrictOpen, DivisorWithCoeffs.coeff_apply,
      Finsupp.single_apply]
  have hG : IsRCartierPullback (h ∣_ U₀) (Divisor.toRDivisor P₀) (Divisor.toRDivisor P₀') :=
    ⟨1, fun _ => 1, fun _ => P₀, fun _ => P₀', fun _ => hcart, by simp,
      fun _ => ⟨hB, hp⟩, by simp⟩
  have hEV : (E.support ∩ ((h ∣_ U₀) ⁻¹ᵁ (⊤ : U₀.toScheme.Opens) : Set (h ⁻¹ᵁ U₀))).Nonempty :=
    ⟨E.genericPoint, by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
      exact subset_closure rfl,
      trivial⟩
  have hnn := IsRCartierPullback.coeff_nonneg_of_preimage hG (O := ⊤)
    (fun Q _ => by
      rw [Divisor.coeff_toRDivisor, hP₀coeff]
      split_ifs <;> simp) E hEV
  rw [Divisor.coeff_toRDivisor] at hnn
  have hnn' : 0 ≤ P₀'.coeff E := by exact_mod_cast hnn
  refine ⟨hnn', fun hEP => ?_⟩
  refine lt_of_le_of_ne hnn' (Ne.symm ?_)
  have hP₀nonneg : 0 ≤ P₀ := Finsupp.le_def.2 fun Q => by
    show (0 : ℤ) ≤ P₀ Q
    have := hP₀coeff Q
    rw [DivisorWithCoeffs.coeff_apply] at this
    rw [this]
    split_ifs <;> simp
  obtain ⟨Q, hQ⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff U₀.ι P).2
    (by rw [Scheme.Opens.range_ι]; exact hU₀)
  have hQc : P₀.coeff Q ≠ 0 := by rw [hP₀coeff, if_pos hQ.symm]; exact one_ne_zero
  have hgz : (h ∣_ U₀) E.genericPoint = Q.genericPoint := by
    apply U₀.ι.isOpenEmbedding.injective
    refine (hcomm E.genericPoint).trans ?_
    rw [hEP, ← hQ]
    exact OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hmem : (h ∣_ U₀) E.genericPoint ∈ (P₀.supp : Set U₀) := by
    rw [hgz]
    exact DivisorWithCoeffs.support_subset_supp hQc
      (MMP.Flips.primeDivisor_genericPoint_mem_support Q)
  have hsupp := preimage_subset_coe_supp_of_isPullback'' (h ∣_ U₀) hcart hP₀nonneg hp hmem
  rw [coe_supp_eq_biUnion''] at hsupp
  obtain ⟨E₂, hE₂, hzE₂⟩ := Set.mem_iUnion₂.mp hsupp
  have hsp : E₂.genericPoint ⤳ E.genericPoint := by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hzE₂
    exact specializes_iff_mem_closure.mpr hzE₂
  exact eq_of_specializes_genericPoint (h ⁻¹ᵁ U₀) E₂ E hsp ▸ Finsupp.mem_support_iff.mp hE₂

/-- **The threshold is attained.** Let `f : X ⟶ Y` be a proper surjective morphism from a normal
variety `X` over a field of characteristic zero to an integral, locally Noetherian, normal
scheme `Y`, `Ω ≠ 0` a rational top form on `X` with `K_X = div_X(Ω)`, and `B` an `ℝ`-divisor on
`X` such that `(X, B)` is sub-lc over the generic point of `Y`. For a prime divisor `P` of `Y`
and `t : ℝ`, there are an open `U ∋ η_P` with `f⁻¹(U)` non-empty and `P|_U` Cartier, and a
pull-back `P'` of `P|_U` along `f ∣_ U` with `(X, B|_{f⁻¹(U)} + t P')` sub-lc over `U`, if and
only if `t ≤ λ_P`, the threshold of `(X, B)` over `P`. -/
@[mmp "lem_cbf_threshold_value"]
public theorem mem_lcThresholdSet_iff_le {k : Type u} [Field k] [CharZero k]
    {X Y : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X]
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X] [LocallyOfFiniteType sX]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] (f : X ⟶ Y) [IsProper f] [Surjective f]
    {n : ℕ} (Ω : RationalPluriForms sX n 1) (hΩ : Ω ≠ 0) (B : RDivisor X)
    (hB : IsSubLcOverGenericPoint sX f n (divisorOfForm Ω) B) (P : Mori.PrimeDivisor Y)
    (t : ℝ) :
    (∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (hP : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
        (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (P' : Divisor (f ⁻¹ᵁ U)),
        Divisor.IsPullback (f ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hP P' ∧
          IsSubLcOver sX f U n (divisorOfForm Ω)
            (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')) ↔
      t ≤ lcThresholdOver sX f n (divisorOfForm Ω) B P := by
  classical
  have hB' := hB
  obtain ⟨hKB, U₁, hU₁ne, hsub⟩ := hB'
  have hX : IsNormalVariety k sX := hsub.1
  have hK : (divisorOfForm Ω).IsCanonicalDivisor sX n := hsub.2.1
  obtain ⟨U₀, P₀, hU₀, hP₀c, hP₀P, X', hXi, hXl, hXn, μ, hμp, hμ, -, hXv, hXs, hrest⟩ :=
    exists_snc_resolution_near_primeDivisor f Ω hΩ B hB P
  haveI : IsDominant μ := hμ.isDominant
  haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace μ
  haveI : IsDominant f := inferInstance
  obtain ⟨B', P₀', G, hRC, ⟨hP₀', hpb⟩, hG, hBG, hPG, ⟨E₀, hE₀G, hE₀P, hE₀pos⟩, hηY⟩ := hrest
  have key := exists_isSubLcOver_add_smul_iff_of_isSNCDivisor hX f hΩ hK hKB P hU₀ hP₀c hP₀P μ
    hμ hXv hXs B' P₀' G hRC ⟨hP₀', hpb⟩ hG hBG hPG
  obtain ⟨lam, hlam⟩ := exists_Iic_eq_setOf_forall G.support
    (fun E => f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = genericPoint Y ∨
      f (μ (((μ ≫ f) ⁻¹ᵁ U₀).ι E.genericPoint)) = P.genericPoint)
    (fun E => (B'.restrictOpen ((μ ≫ f) ⁻¹ᵁ U₀)).coeff E) (fun E => (P₀'.coeff E : ℝ))
    (fun E _ _ => by
      exact_mod_cast (coeff_pullback_nonneg_and_pos (μ ≫ f) P U₀ hU₀ P₀ hP₀P hP₀c hpb E).1)
    ⟨E₀, hE₀G, Or.inr hE₀P, by exact_mod_cast hE₀pos⟩
    (fun E hE hc hm0 => by
      rcases hc with hc | hc
      · exact hηY E hE hc
      · have := (coeff_pullback_nonneg_and_pos (μ ≫ f) P U₀ hU₀ P₀ hP₀P hP₀c hpb E).2 hc
        have h0 : (P₀'.coeff E : ℝ) = 0 := hm0
        have : (0 : ℝ) < P₀'.coeff E := by exact_mod_cast this
        linarith)
  have hS : ∀ t : ℝ, (∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (hP : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
        (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (P' : Divisor (f ⁻¹ᵁ U)),
        Divisor.IsPullback (f ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hP P' ∧
          IsSubLcOver sX f U n (divisorOfForm Ω)
            (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')) ↔ t ≤ lam := by
    intro t
    rw [key t, ← Set.mem_Iic, ← hlam]
    rfl
  have hthr : lcThresholdOver sX f n (divisorOfForm Ω) B P = lam := by
    have hset : {t : ℝ | ∃ (U : Y.Opens) (_ : P.genericPoint ∈ U) (_ : Nonempty (f ⁻¹ᵁ U))
      (_ : Divisor.IsCartier (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (hP : ∀ Z : irreducibleComponents (f ⁻¹ᵁ U),
        (f ∣_ U) (componentGenericPoint (f ⁻¹ᵁ U) Z) ∉
          DivisorWithCoeffs.supp
            (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)))
      (P' : Divisor (f ⁻¹ᵁ U)),
        Divisor.IsPullback (f ∣_ U)
          (DivisorWithCoeffs.restrictOpen U (Finsupp.single P 1 : Divisor Y)) hP P' ∧
          IsSubLcOver sX f U n (divisorOfForm Ω)
            (B.restrictOpen (f ⁻¹ᵁ U) + t • Divisor.toRDivisor P')} = Set.Iic lam :=
      Set.ext hS
    unfold lcThresholdOver
    simp only [hset]
    rw [if_pos ⟨⟨lam, le_rfl⟩, bddAbove_Iic⟩, csSup_Iic]
  rw [hthr]
  exact hS t

end MMP.Flips.IsSubLcOverGenericPoint
