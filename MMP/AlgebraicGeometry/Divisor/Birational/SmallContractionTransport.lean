module
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.MMP.Contraction.SmallContractionsIsoInCodimOne
public import MMP.AlgebraicGeometry.Divisor.Birational.IsoInCodimOnePushforward

/-!
# Transport of pulled-back divisors across a modification of small contractions

Let `f : X ⟶ Z` and `f⁺ : X⁺ ⟶ Z` be small birational contractions of normal varieties and
`g : X ⤏ X⁺` a modification of `f` into `f⁺` (so `f⁺ ∘ g = f` as maps). Then `g` is an
isomorphism outside closed subsets of codimension at least two, compatibly with `f` and `f⁺`.
Consequently the push-forward `g_*` carries the pull-back `f^*D_Z` of an `ℝ`-Cartier divisor
`D_Z` on `Z` to `f⁺^*D_Z`, and carries `div_X(ψ)` to `div_{X⁺}(ψ)` for every rational function
`ψ`: for real numbers `r_i`,
`g_*(f^*D_Z + ∑ r_i div_X(ψ_i)) = f⁺^*D_Z + ∑ r_i div_{X⁺}(ψ_i)`.

## Main results

* `IsModificationOf.transformDivisor_add_sum_smul_principalDivisor`: for a modification `g` of
  small contractions `f` into `f⁺`, the push-forward `g_*(f^*D_Z + ∑ r_i div_X(ψ_i))` equals
  `f⁺^*D_Z + ∑ r_i div_{X⁺}(ψ_i)`.

## Implementation notes

The rational functions `ψ_i ∈ k(X)^×` are read on `X⁺` through the birational identifications
`k(X) ≅ k(Z) ≅ k(X⁺)` given by `f` and `f⁺`; since `f⁺ ∘ g = f`, this is the identification
induced by `g`. Accordingly each `ψ_i` is given together with a unit `χ_i` of `k(Z)` with
`ψ_i = f^*χ_i`, and its counterpart on `X⁺` is `ψ⁺_i = f⁺^*χ_i` (`Mori.pullbackRationalFunction`).
As `f` is birational, every unit of `k(X)` arises this way.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM]
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

open MMP.Mori

section Helpers

open Helpers_lem_bcv_model_dlt_lc

/-- The coefficients of the pull-backs of one Cartier divisor `L` along `f` and `f'` agree at
prime divisors of opens `U ⊆ X`, `U' ⊆ X'` matched by an isomorphism `e : U ≅ U'` over `Z`. -/
private theorem coeff_pullback_eq_of_iso {X X' Z : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsIntegral X'] [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    {f : X ⟶ Z} {f' : X' ⟶ Z} [IsDominant f] [IsDominant f'] {U : X.Opens} {U' : X'.Opens}
    (e : U.toScheme ≅ U'.toScheme) (he : e.hom ≫ U'.ι ≫ f' = U.ι ≫ f)
    {L : Divisor Z} (hL : L.IsCartier)
    {hB : ∀ W : irreducibleComponents X, f (componentGenericPoint X W) ∉ L.supp}
    {hB' : ∀ W : irreducibleComponents X', f' (componentGenericPoint X' W) ∉ L.supp}
    {L₁ : Divisor X} {L₂ : Divisor X'} (h₁ : L.IsPullback f hB L₁)
    (h₂ : L.IsPullback f' hB' L₂)
    (P : Mori.PrimeDivisor U.toScheme) (Q : Mori.PrimeDivisor U'.toScheme)
    (hPQ : e.hom P.genericPoint = Q.genericPoint) :
    L₁.coeff (OpenWeilRestriction.primeDivisorMap U.ι P) =
      L₂.coeff (OpenWeilRestriction.primeDivisorMap U'.ι Q) := by
  haveI : Nonempty U := ⟨P.genericPoint⟩
  haveI : Nonempty U' := ⟨Q.genericPoint⟩
  haveI : IsNoetherian X := {}
  haveI : IsNoetherian X' := {}
  haveI : CompactSpace U :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : CompactSpace U' :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
  haveI : IsDominant U.ι := isDominant_ι_of_nonempty U
  haveI : IsDominant U'.ι := isDominant_ι_of_nonempty U'
  have hL₁c : L₁.IsCartier := h₁.isCartier hL
  have hL₂c : L₂.IsCartier := h₂.isCartier hL
  have p1 := isPullback_ι_restrictOpen U hL₁c
  have p2 := isPullback_ι_restrictOpen U' hL₂c
  obtain ⟨Q₂, hQ₂⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant e.hom
    (isCartier_restrictOpen hL₂c U')
  have c1 := Divisor.IsPullback.comp hL h₁ p1
    (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp (U.ι ≫ f) L)
  have c2 := Divisor.IsPullback.comp hL h₂ p2
    (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp (U'.ι ≫ f') L)
  have c3 := Divisor.IsPullback.comp hL c2 hQ₂
    (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp (e.hom ≫ U'.ι ≫ f') L)
  have c4 := isPullback_of_eq_hom he
    (hB' := MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp (U.ι ≫ f) L) c3
  calc L₁.coeff (OpenWeilRestriction.primeDivisorMap U.ι P)
      = (L₁.restrictOpen U).coeff P := (DivisorWithCoeffs.coeff_restrictOpen _ _ _).symm
    _ = Q₂.coeff P := by rw [c1.eq hL c4]
    _ = (L₂.restrictOpen U').coeff Q :=
      MMP.Positivity.coeff_eq_of_isPullback (f := e.hom) P Q hPQ
        (isCartier_restrictOpen hL₂c U') hQ₂
    _ = _ := DivisorWithCoeffs.coeff_restrictOpen _ _ _

/-- If a representative of `φ` is defined on `O` and restricts there to an isomorphism `e` onto
`O'`, and every prime divisor of `Y` is the transform of at most one prime divisor of `X`, then
the coefficient of `φ_* D` at (the closure of) a prime divisor `Q'` of `O'` is the coefficient of
`D` at (the closure of) the prime divisor `P₀` of `O` with `e (η_{P₀}) = η_{Q'}`. -/
private theorem exists_transformDivisor_apply_eq {X Y : Scheme.{u}} [IsReduced X]
    [IsSeparated (Y ↘ ⊤_ Scheme)] {φ : RationalMap X Y}
    (hφ : ∀ Q : Mori.PrimeDivisor Y,
      {P : Mori.PrimeDivisor X | φ.transformPrimeDivisor P = some Q}.Subsingleton)
    {O : X.Opens} {O' : Y.Opens} (e : O.toScheme ≅ O'.toScheme)
    (he : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X.homOfLE hO ≫ g.hom = e.hom ≫ O'.ι)
    (Q' : Mori.PrimeDivisor O'.toScheme) :
    ∃ P₀ : Mori.PrimeDivisor O.toScheme, e.hom P₀.genericPoint = Q'.genericPoint ∧
      ∀ D : DivisorWithCoeffs ℝ X,
        RationalMap.transformDivisor φ D (OpenWeilRestriction.primeDivisorMap O'.ι Q') =
          D (OpenWeilRestriction.primeDivisorMap O.ι P₀) := by
  obtain ⟨g, hg, hO, hcomm⟩ := he
  obtain ⟨x, hx⟩ : ∃ x : O.toScheme, e.hom x = Q'.genericPoint :=
    ⟨e.inv Q'.genericPoint, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
  have hco : Order.coheight x = 1 := by
    rw [← Topology.IsOpenEmbedding.coheight_eq _ e.hom.isOpenEmbedding, hx]
    exact Q'.coheight_genericPoint
  have hP0 : (AlgebraicGeometry.PrimeDivisor.ofCoheightOne x hco).genericPoint = x :=
    AlgebraicGeometry.PrimeDivisor.genericPoint_ofCoheightOne x hco
  generalize AlgebraicGeometry.PrimeDivisor.ofCoheightOne x hco = P0 at hP0
  have heP0 : e.hom P0.genericPoint = Q'.genericPoint := by rw [hP0, hx]
  refine ⟨P0, heP0, fun D => ?_⟩
  set P := OpenWeilRestriction.primeDivisorMap O.ι P0 with hPdef
  set Q := OpenWeilRestriction.primeDivisorMap O'.ι Q' with hQdef
  have hPg : P.genericPoint = O.ι P0.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hQg : Q.genericPoint = O'.ι Q'.genericPoint :=
    OpenWeilRestriction.genericPoint_primeDivisorMap _ _
  have hPdom : P.genericPoint ∈ g.domain := by
    rw [hPg]; exact hO P0.genericPoint.2
  have hE : Q.genericPoint = g.hom ⟨P.genericPoint, hPdom⟩ := by
    have h1 : (X.homOfLE hO ≫ g.hom) P0.genericPoint = (e.hom ≫ O'.ι) P0.genericPoint := by
      rw [hcomm]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, heP0] at h1
    have hpt : (⟨P.genericPoint, hPdom⟩ : g.domain) = X.homOfLE hO P0.genericPoint :=
      Subtype.ext (hPg.trans (Scheme.homOfLE_apply hO P0.genericPoint).symm)
    rw [hQg, ← h1, hpt]
  have hT : φ.transformPrimeDivisor P = some Q :=
    MMP.Flips.transformPrimeDivisor_eq_some_of_genericPoint_eq g hg hPdom hE
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hT
    (fun E' hE' => hφ Q hE' hT) D

/-- Under the hypotheses of `IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso`, a
prime divisor of the target is the transform of at most one prime divisor of the source. -/
private theorem eq_of_transformPrimeDivisor_eq_some {X Y : Scheme.{u}} [IsReduced X]
    [IsReduced Y] [X.IsSeparated] [Y.IsSeparated] {φ : RationalMap X Y} {ψ : RationalMap Y X}
    (hψ : RationalMap.IsInverse φ ψ) {O : X.Opens} {O' : Y.Opens}
    (hO : 2 ≤ closedsCodimension O.compl) (e : O.toScheme ≅ O'.toScheme)
    (he : ∃ g : X.PartialMap Y, g.toRationalMap = φ ∧
      ∃ hO : O ≤ g.domain, X.homOfLE hO ≫ g.hom = e.hom ≫ O'.ι)
    {P P' : Mori.PrimeDivisor X} {Q : Mori.PrimeDivisor Y}
    (h : φ.transformPrimeDivisor P = some Q) (h' : φ.transformPrimeDivisor P' = some Q) :
    P' = P := by
  have k := RationalMap.IsInverse.transformDivisor_transformDivisor_of_restrict_eq_iso hψ hO e he
    (R := ℤ)
  have k1 := k (Finsupp.single P 1)
  have k2 := k (Finsupp.single P' 1)
  rw [RationalMap.transformDivisor_single_of_eq_some h] at k1
  rw [RationalMap.transformDivisor_single_of_eq_some h'] at k2
  exact Finsupp.single_left_injective one_ne_zero (k2.symm.trans k1)

end Helpers

/-- **Transport of pulled-back divisors across a modification of small contractions.** Let
`f : X ⟶ Z` and `f' : X' ⟶ Z` be small birational contractions of normal varieties over `k` and
`g : X ⤏ X'` a modification of `f` into `f'`. Let `G = f^*D` and `G' = f'^*D` be the pull-backs
of an `ℝ`-Cartier divisor `D` on `Z`, and let `ψ i = f^*χ i` and `ψ' i = f'^*χ i` for units
`χ i` of `k(Z)`. Then
`g_*(G + ∑ r_i div_X(ψ i)) = G' + ∑ r_i div_{X'}(ψ' i)`. -/
@[mmp "lem_bcv_scaling_small_transport"]
public theorem IsModificationOf.transformDivisor_add_sum_smul_principalDivisor
    {k : Type u} [Field k] {X X' Z : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sX' : X' ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]
    [IsLocallyNoetherian X'] [IsNormal X'] [CompactSpace X']
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z]
    {f : X ⟶ Z} {f' : X' ⟶ Z} (hf : IsSmall k sZ sX f) (hf' : IsSmall k sZ sX' f')
    {g : X.RationalMap X'} (hg : IsModificationOf f f' g)
    {D : RDivisor Z} {G : RDivisor X} {G' : RDivisor X'}
    (hG : IsRCartierPullback f D G) (hG' : IsRCartierPullback f' D G')
    {ι : Type*} (s : Finset ι) (r : ι → ℝ) (χ : ι → (RationalFunctions Z)ˣ)
    (ψ : ι → (RationalFunctions X)ˣ) (ψ' : ι → (RationalFunctions X')ˣ)
    (hψ : ∀ i, ∃ h, pullbackRationalFunction f (χ i) h = ψ i)
    (hψ' : ∀ i, ∃ h, pullbackRationalFunction f' (χ i) h = ψ' i) :
    RationalMap.transformDivisor g
        (G + ∑ i ∈ s, r i • Divisor.toRDivisor (principalDivisor (ψ i))) =
      G' + ∑ i ∈ s, r i • Divisor.toRDivisor (principalDivisor (ψ' i)) := by
  classical
  haveI : IsIntegral X := hf.isVariety_source.toIsIntegral
  haveI : IsIntegral X' := hf'.isVariety_source.toIsIntegral
  haveI : IsIntegral Z := hf.isVariety_target.toIsIntegral
  haveI : IsSeparated sX := hf.isVariety_source.toIsSeparated
  haveI : IsSeparated sX' := hf'.isVariety_source.toIsSeparated
  haveI : X.IsSeparated := ⟨by
    rw [show Limits.terminal.from X = sX ≫ Limits.terminal.from (Spec (.of k)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  haveI : X'.IsSeparated := ⟨by
    rw [show Limits.terminal.from X' = sX' ≫ Limits.terminal.from (Spec (.of k)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  have hbf : IsBirationalMorphism f := hf.surjective_and_isBirational.2
  have hbf' : IsBirationalMorphism f' := hf'.surjective_and_isBirational.2
  haveI : IsDominant f := hbf.isDominant
  haveI : IsDominant f' := hbf'.isDominant
  obtain ⟨V, Vp, h2V, h2Vp, e, ⟨p, hp, hV, hpe⟩, hef⟩ :=
    IsModificationOf.exists_iso_of_isSmall hf hf' hg
  obtain ⟨ginv, hinv⟩ := hg.1.exists_isInverse
  have hO : 2 ≤ closedsCodimension (TopologicalSpace.Opens.compl V.compl) := by
    rw [TopologicalSpace.Closeds.compl_compl]; exact h2V
  have hrep : ∃ q : X.PartialMap X', q.toRationalMap = g ∧
      ∃ hO : V.compl ≤ q.domain, X.homOfLE hO ≫ q.hom = e.hom ≫ Scheme.Opens.ι Vp.compl :=
    ⟨p, hp, hV, hpe⟩
  have hφ : ∀ Q : Mori.PrimeDivisor X',
      {P : Mori.PrimeDivisor X | RationalMap.transformPrimeDivisor g P = some Q}.Subsingleton :=
    fun Q P hP P' hP' => (eq_of_transformPrimeDivisor_eq_some hinv hO e hrep hP hP').symm
  obtain ⟨m, r', L, L₁, hLc, hD, hpb, hGeq⟩ := hG
  choose hB₁ hpb₁ using hpb
  choose L₂ hL₂ using fun j => MMP.Threefold.Bridges.exists_isPullback_of_isDominant f' (hLc j)
  have hG'eq : G' = ∑ j, r' j • Divisor.toRDivisor (L₂ j) :=
    IsRCartierPullback.eq f' hG' ⟨m, r', L, L₂, hLc, hD, fun j => ⟨_, hL₂ j⟩, rfl⟩
  choose hBχ hψeq using hψ
  choose hBχ' hψ'eq using hψ'
  have hpψ : ∀ i, (principalDivisor (χ i)).IsPullback f (hBχ i) (principalDivisor (ψ i)) :=
    fun i => by
      have := Divisor.isPullback_principalDivisor (f := f) (χ i) (hBχ i)
      rwa [hψeq i] at this
  have hpψ' : ∀ i, (principalDivisor (χ i)).IsPullback f' (hBχ' i) (principalDivisor (ψ' i)) :=
    fun i => by
      have := Divisor.isPullback_principalDivisor (f := f') (χ i) (hBχ' i)
      rwa [hψ'eq i] at this
  have hcoeff : ∀ (P₀ : Mori.PrimeDivisor (Scheme.Opens.toScheme V.compl))
      (Q' : Mori.PrimeDivisor (Scheme.Opens.toScheme Vp.compl)),
      e.hom P₀.genericPoint = Q'.genericPoint →
      (G + ∑ i ∈ s, r i • Divisor.toRDivisor (principalDivisor (ψ i)))
          (OpenWeilRestriction.primeDivisorMap (Scheme.Opens.ι V.compl) P₀) =
        (G' + ∑ i ∈ s, r i • Divisor.toRDivisor (principalDivisor (ψ' i)))
          (OpenWeilRestriction.primeDivisorMap (Scheme.Opens.ι Vp.compl) Q') := by
    intro P₀ Q' hPQ
    rw [hGeq, hG'eq]
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have := coeff_pullback_eq_of_iso e hef (hLc j) (hpb₁ j) (hL₂ j) P₀ Q' hPQ
      exact congrArg (fun z : ℤ => r' j * (z : ℝ)) this
    · refine Finset.sum_congr rfl fun i _ => ?_
      have := coeff_pullback_eq_of_iso e hef (Divisor.isCartier_principalDivisor (χ i)) (hpψ i)
        (hpψ' i) P₀ Q' hPQ
      exact congrArg (fun z : ℤ => r i * (z : ℝ)) this
  refine Finsupp.ext fun Q => ?_
  have hQU : Q.genericPoint ∈ (Vp.compl : Set X') := by
    by_contra hQ
    have hmem : Q.genericPoint ∈ (Vp : Set X') := by simpa using hQ
    have := le_closedsCodimension_iff.mp h2Vp
      (TopologicalSpace.IrreducibleCloseds.closureSingleton Q.genericPoint)
      (closure_minimal (Set.singleton_subset_iff.mpr hmem) Vp.isClosed)
    rw [Q.codimension_closure_genericPoint] at this
    exact absurd this (by norm_num)
  obtain ⟨Q', hQ'⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff
    (Scheme.Opens.ι Vp.compl) Q).2
    (by rwa [Scheme.Opens.range_ι])
  subst hQ'
  obtain ⟨P₀, hP₀, hT⟩ := exists_transformDivisor_apply_eq hφ e hrep Q'
  rw [hT]
  exact hcoeff P₀ Q' hP₀

end MMP.Flips
