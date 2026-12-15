module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearDivisor
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.AdjunctionBoundary
public import MMP.AlgebraicGeometry.Singularities.Adjunction.DifferentWithForms
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearPushforward
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearStrictTransform
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.AdjunctionRestriction
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Singularities.Adjunction.EffectiveResidueAdjunction
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen

/-!
# Agreement near `S` transports the adjunction

Fix a plt datum `D : BCHM.NonvanishingPltDatum sX n K S B A₀` for `(X, S, B, A₀)` on a smooth
projective variety `X` of dimension `n + 1`. Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be birational
contractions such that `ψ'` agrees with `ψ` near `S`: the birational map `χ : Z ⤏ Z'` with
`χ ∘ ψ = ψ'` restricts to an isomorphism `ι : O ≅ O'` of opens containing `T = ψ_* S` and
`T' = ψ'_* S`, and `ι` restricts to an isomorphism `τ : T ≅ T'`. Then for every `ℝ`-divisor `B''`
on `X`, `τ_*(K_T + Ψ_ψ(B'')) = K_{T'} + Ψ_{ψ'}(B'')`, where `K_T = div_T(ρ_T)` and `Ψ_ψ(B'')` is
the adjunction boundary (`BCHM.NonvanishingPltDatum.IsAdjunctionBoundary`).

Indeed, `χ` carries `(ψ_* E)|_O` to `(ψ'_* E)|_{O'}` for every divisor `E` on `X`, in particular
for `K`, `S` and `A + B''`, hence carries `(K_Z + T + ψ_*(A + B''))|_O` to the corresponding
divisor on `O'`. The restriction of an `ℝ`-Cartier divisor to `T` depends only on a neighbourhood
of `T` and commutes with the isomorphism `ι`, and `τ_* div_T(ρ_T) = div_{T'}(ρ_{T'})` as `χ` is
compatible with the identifications of the function fields. By adjunction on both models,
`K_T + Ψ_ψ(B'') = (K_Z + T + ψ_*(A + B''))|_T` and similarly on `Z'`, so `τ_*` maps the first onto
the second.

## Main results

* `BCHM.NonvanishingPltDatum.IsAdjunctionBoundary.transformDivisor_iso_formDivisor_add`:
  `τ_*(K_T + Ψ_ψ(B'')) = K_{T'} + Ψ_{ψ'}(B'')`.

## Implementation notes

The push-forward `τ_*` along the isomorphism `τ` is the birational transform
`Mori.RationalMap.transformDivisor` under `τ.hom.toRationalMap`, as for `ι_*` in
`BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq`. The divisors
`K_T + Ψ_ψ(B'')` and `K_{T'} + Ψ_{ψ'}(B'')` are `div_T(ρ_T) + Θ` and `div_{T'}(ρ_{T'}) + Θ'` for
triples `(σ_Z, ρ_T, Θ)` and `(σ_{Z'}, ρ_{T'}, Θ')` satisfying
`BCHM.NonvanishingPltDatum.IsAdjunctionBoundary`.

The data of the agreement near `S` (`BCHM.RationalMap.AgreesNear`) enter unpacked, so that the
statement can refer to the isomorphism `ι : O ≅ O'`. That `τ` restricts `ι` is written as in
`BCHM.RationalMap.exists_iso_suppScheme_transformDivisor_of_comp_eq`: the closed immersions of `T`
into `Z` and of `T'` into `Z'` factor through `O` and `O'` by `j` and `j'`, and `τ ≫ j' = j ≫ ι`.
These factorizations replace the conditions `Supp (ψ_* S) ⊆ O` and `Supp (ψ'_* S) ⊆ O'`. Here `T`
and `T'` carry their reduced structures `T.idealSheaf.subscheme` and `T'.idealSheaf.subscheme`, the
reduced subschemes on `Supp (ψ_* S)` and `Supp (ψ'_* S)`; since `j'` is a monomorphism, `τ` is
determined by `ι`.

In [BCHM], `ψ` and `ψ'` are log terminal models of members of a family of pairs and `B''` lies in a
fixed finite-dimensional space of `ℝ`-divisors. The proof uses only that `ψ` and `ψ'` are
birational contractions over `Spec k` and that the adjunction boundaries exist, which
`BCHM.NonvanishingPltDatum.IsAdjunctionBoundary` contains; so the statement assumes only this, for
an arbitrary field `k` and every `ℝ`-divisor `B''`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

namespace MMP.BCHM.NonvanishingPltDatum.IsAdjunctionBoundary

open MMP.Mori MMP.Flips

/-- An isomorphism of schemes preserves the coheight of points. -/
private theorem coheight_of_isIso {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f] (x : A) :
    Order.coheight (f x) = Order.coheight x := by
  haveI : IsOpenImmersion f := inferInstance
  haveI : IsIso (f.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap f x
  have h1 : ringKrullDim (A.presheaf.stalk x) = ringKrullDim (B.presheaf.stalk (f x)) :=
    (ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv).symm
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h1
  exact_mod_cast h1.symm

/-- Under an isomorphism of schemes, a prime divisor goes to the prime divisor whose generic point
is the image of its generic point. -/
private theorem exists_primeDivisor_genericPoint_eq {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (P : Mori.PrimeDivisor A) : ∃ Q : Mori.PrimeDivisor B, f P.genericPoint = Q.genericPoint := by
  have hco : Order.coheight (f P.genericPoint) = 1 := by
    rw [coheight_of_isIso f, P.coheight_genericPoint]
  exact ⟨PrimeDivisor.ofCoheightOne _ hco, (PrimeDivisor.genericPoint_ofCoheightOne _ hco).symm⟩

/-- The coefficient of the transform of a divisor under an isomorphism `f` at `Q` is the
coefficient at `P` with `f η_P = η_Q`. -/
private theorem transformDivisor_iso_apply {A B : Scheme.{u}} [IsReduced A]
    [IsSeparated (B ↘ ⊤_ Scheme)] (f : A ⟶ B) [IsIso f] {R : Type*} [AddCommMonoid R]
    (T : DivisorWithCoeffs R A) (P : Mori.PrimeDivisor A) (Q : Mori.PrimeDivisor B)
    (hPQ : f P.genericPoint = Q.genericPoint) :
    Mori.RationalMap.transformDivisor f.toRationalMap T Q = T P :=
  MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq
    ((MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f P Q).mpr hPQ)
    (fun E' hE' => by
      have h := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff f E' Q).mp hE'
      exact PrimeDivisor.genericPoint_injective
        (f.isOpenEmbedding.injective (h.trans hPQ.symm))) _

/-- The pull-back of a Cartier divisor along the inverse of an isomorphism is its transform. -/
private theorem isPullback_inv_transformDivisor {A B : Scheme.{u}} [IsIntegral A]
    [IsLocallyNoetherian A] [IsNormal A] [IsIntegral B] [IsLocallyNoetherian B] [IsNormal B]
    [CompactSpace B] [IsSeparated (B ↘ ⊤_ Scheme)] (e : A ≅ B) {L : Divisor A}
    (hL : L.IsCartier) :
    L.IsPullback e.inv (fun Z => MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp
        e.inv L Z) (Mori.RationalMap.transformDivisor e.hom.toRationalMap L) := by
  haveI : IsDominant e.inv := inferInstance
  obtain ⟨N, hN⟩ := hL.exists_isPullback (f := e.inv)
    (fun Z => MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp e.inv L Z)
  convert hN using 1
  refine Finsupp.ext fun Q => ?_
  obtain ⟨P, hP⟩ := exists_primeDivisor_genericPoint_eq e.inv Q
  have hP' : e.hom P.genericPoint = Q.genericPoint := by
    rw [← hP, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  haveI : IsOpenImmersion e.inv := inferInstance
  haveI : IsIso (e.inv.stalkMap Q.genericPoint) :=
    IsOpenImmersion.instIsIsoCommRingCatStalkMap e.inv Q.genericPoint
  rw [transformDivisor_iso_apply e.hom L P Q hP']
  exact (MMP.Positivity.coeff_eq_of_isPullback Q P hP hL hN).symm

/-- A point lies in the support of the transform under an isomorphism of a divisor exactly when its
preimage lies in the support of the divisor. -/
private theorem mem_supp_transformDivisor_iso_iff {A B : Scheme.{u}} [IsReduced A]
    [IsSeparated (B ↘ ⊤_ Scheme)] (f : A ⟶ B) [IsIso f] {R : Type*} [AddCommMonoid R]
    (T : DivisorWithCoeffs R A) (x : A) :
    f x ∈ (Mori.RationalMap.transformDivisor f.toRationalMap T).supp ↔ x ∈ T.supp := by
  have key : ∀ (P : Mori.PrimeDivisor A) (x : A),
      x ∈ P.support ↔ f x ∈ closure {f P.genericPoint} := by
    intro P x
    rw [PrimeDivisor.support_eq_closure,
      ← Set.image_singleton (f := f) (a := P.genericPoint)]
    have := f.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image
      ({P.genericPoint} : Set A)
    rw [this]
    rfl
  rw [DivisorWithCoeffs.mem_supp_iff, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨P, hP⟩ := exists_primeDivisor_genericPoint_eq (inv f) Q
    have hPQ : f P.genericPoint = Q.genericPoint := by
      rw [← hP, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
    refine ⟨P, ?_, (key P x).mpr ?_⟩
    · rw [DivisorWithCoeffs.coeff_apply, ← transformDivisor_iso_apply f T P Q hPQ]; exact hQ
    · rw [hPQ]
      rw [PrimeDivisor.support_eq_closure] at hx
      exact hx
  · rintro ⟨P, hP, hx⟩
    obtain ⟨Q, hQ⟩ := exists_primeDivisor_genericPoint_eq f P
    refine ⟨Q, ?_, ?_⟩
    · rw [DivisorWithCoeffs.coeff_apply, transformDivisor_iso_apply f T P Q hQ]; exact hP
    · rw [PrimeDivisor.support_eq_closure]
      have := (key P x).mp hx
      rwa [hQ] at this

/-- A real combination of divisors is transported coefficientwise by an isomorphism. -/
private theorem transformDivisor_iso_sum {A B : Scheme.{u}} [IsReduced A]
    [IsSeparated (B ↘ ⊤_ Scheme)] (f : A ⟶ B) [IsIso f] {m : ℕ} (r : Fin m → ℝ)
    (L : Fin m → Divisor A) {D : RDivisor A} (hD : D = ∑ i, r i • Divisor.toRDivisor (L i)) :
    Mori.RationalMap.transformDivisor f.toRationalMap D =
      ∑ i, r i • Divisor.toRDivisor (Mori.RationalMap.transformDivisor f.toRationalMap (L i)) := by
  refine Finsupp.ext fun Q => ?_
  obtain ⟨P, hP⟩ := exists_primeDivisor_genericPoint_eq (inv f) Q
  have hPQ : f P.genericPoint = Q.genericPoint := by
    rw [← hP, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  rw [transformDivisor_iso_apply f D P Q hPQ, hD, Finsupp.finset_sum_apply,
    Finsupp.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, Finsupp.smul_apply]
  congr 1
  change ((L i).coeff P : ℝ) = ((Mori.RationalMap.transformDivisor f.toRationalMap (L i)) Q : ℝ)
  rw [transformDivisor_iso_apply f (L i) P Q hPQ]
  rfl

/-- Restrictions are transported by an isomorphism of pairs. -/
private theorem isRestriction_transformDivisor_iso {W W' S S' : Scheme.{u}}
    [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [IsIntegral W'] [IsLocallyNoetherian W'] [IsNormal W'] [CompactSpace W']
    [IsSeparated (W' ↘ ⊤_ Scheme)]
    [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S]
    [IsIntegral S'] [IsLocallyNoetherian S'] [IsNormal S'] [CompactSpace S']
    [IsSeparated (S' ↘ ⊤_ Scheme)]
    (ι : W ≅ W') (τ : S ≅ S') {j : S ⟶ W} {j' : S' ⟶ W'} (hτ : τ.hom ≫ j' = j ≫ ι.hom)
    {P : Mori.PrimeDivisor W} {P' : Mori.PrimeDivisor W'}
    (hP : ι.hom P.genericPoint = P'.genericPoint)
    {D : RDivisor W} {G : RDivisor S} (h : RDivisor.IsRestriction j P D G) :
    RDivisor.IsRestriction j' P' (Mori.RationalMap.transformDivisor ι.hom.toRationalMap D)
      (Mori.RationalMap.transformDivisor τ.hom.toRationalMap G) := by
  obtain ⟨m, r, L, L', hLc, hLP, hD, hpb, hG⟩ := h
  choose hB hpbS using hpb
  have hjj : j' ≫ ι.inv = τ.inv ≫ j := by
    rw [← cancel_epi τ.hom, ← Category.assoc, hτ]; simp
  have hM : ∀ i,
      Divisor.IsCartier (Mori.RationalMap.transformDivisor ι.hom.toRationalMap (L i)) :=
    fun i => (isPullback_inv_transformDivisor ι (hLc i)).isCartier (hLc i)
  have hgen : ∀ i, ∀ Z : irreducibleComponents S',
      j' (componentGenericPoint S' Z) ∉
        (Mori.RationalMap.transformDivisor ι.hom.toRationalMap (L i)).supp := by
    intro i Z hZ
    have h1 : componentGenericPoint S' Z = τ.hom (genericPoint S) := by
      rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint, map_genericPoint_of_isDominant]
    have h2 : j' (τ.hom (genericPoint S)) = ι.hom (j (genericPoint S)) := by
      rw [← Scheme.Hom.comp_apply, hτ, Scheme.Hom.comp_apply]
    rw [h1, h2, mem_supp_transformDivisor_iso_iff ι.hom (L i)] at hZ
    have := hB i (pointComponent (genericPoint S))
    rw [MMP.Fourfold.componentGenericPoint_eq_genericPoint] at this
    exact this hZ
  have hgen' : ∀ i, ∀ Z : irreducibleComponents S',
      (j' ≫ ι.inv) (componentGenericPoint S' Z) ∉ (L i).supp := by
    intro i Z hZ
    refine hgen i Z ?_
    have := (mem_supp_transformDivisor_iso_iff ι.hom (L i)
      (ι.inv (j' (componentGenericPoint S' Z)))).mpr hZ
    rwa [← Scheme.Hom.comp_apply, Iso.inv_hom_id] at this
  refine ⟨m, r, fun i => Mori.RationalMap.transformDivisor ι.hom.toRationalMap (L i),
    fun i => Mori.RationalMap.transformDivisor τ.hom.toRationalMap (L' i), hM, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [DivisorWithCoeffs.coeff_apply, transformDivisor_iso_apply ι.hom (L i) P P' hP]
    exact hLP i
  · exact transformDivisor_iso_sum ι.hom r L hD
  · intro i
    refine ⟨hgen i, ?_⟩
    obtain ⟨Q, hQ⟩ := (hM i).exists_isPullback (f := j') (hgen i)
    have h1 := Divisor.IsPullback.comp (hLc i) (isPullback_inv_transformDivisor ι (hLc i)) hQ
      (hgen' i)
    have h2 := Divisor.IsPullback.comp (hLc i) (hpbS i)
      (isPullback_inv_transformDivisor τ ((hpbS i).isCartier (hLc i)))
      (fun Z => by
        have := hgen' i Z
        rwa [hjj] at this)
    have h3 := Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom hjj.symm
      (hB' := hgen' i) h2
    rw [Divisor.IsPullback.eq (hLc i) h1 h3] at hQ
    exact hQ
  · exact transformDivisor_iso_sum τ.hom r L' hG

/-- A point of an open `U` lies in the support of `D|_U` exactly when its image lies in the
support of `D`. -/
private theorem mem_supp_restrictOpen_iff' {R : Type*} [Zero R] {X : Scheme.{u}} (U : X.Opens)
    (D : DivisorWithCoeffs R X) (x : U.toScheme) :
    x ∈ (D.restrictOpen U).supp ↔ U.ι x ∈ D.supp := by
  rw [DivisorWithCoeffs.mem_supp_iff, DivisorWithCoeffs.mem_supp_iff]
  constructor
  · rintro ⟨P, hP, hx⟩
    exact ⟨_, hP, (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι P x).mpr
      hx⟩
  · rintro ⟨E, hE, hx⟩
    obtain ⟨P, rfl⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι E x hx
    exact ⟨P, hE, (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff U.ι P x).mp
      hx⟩

/-- Restrictions restrict to an open neighbourhood. -/
private theorem isRestriction_restrictOpen {Z S : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsNormal Z] [IsLocallyNoetherian S] [IsNormal S] [CompactSpace S]
    (O : Z.Opens) [Nonempty O] [CompactSpace O]
    {j₀ : S ⟶ Z} {j : S ⟶ O} (hj : j ≫ O.ι = j₀) {P : Mori.PrimeDivisor Z}
    {P_O : Mori.PrimeDivisor O} (hP : OpenWeilRestriction.primeDivisorMap O.ι P_O = P)
    {D : RDivisor Z} {G : RDivisor S} (h : RDivisor.IsRestriction j₀ P D G) :
    RDivisor.IsRestriction j P_O (DivisorWithCoeffs.restrictOpen O D) G := by
  haveI : IsDominant O.ι := Helpers_lem_bcv_model_dlt_lc.isDominant_ι_of_nonempty O
  obtain ⟨m, r, L, L', hLc, hLP, hD, hpb, hG⟩ := h
  choose hB hpbS using hpb
  have hgen : ∀ i, ∀ Z : irreducibleComponents S,
      j (componentGenericPoint S Z) ∉ (DivisorWithCoeffs.restrictOpen O (L i)).supp := by
    intro i Z hZ
    rw [mem_supp_restrictOpen_iff'] at hZ
    refine hB i Z ?_
    rwa [← hj]
  refine ⟨m, r, fun i => DivisorWithCoeffs.restrictOpen O (L i), L',
    fun i => Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hLc i) O, ?_, ?_, ?_, hG⟩
  · intro i
    rw [DivisorWithCoeffs.coeff_restrictOpen, hP]
    exact hLP i
  · refine Finsupp.ext fun W => ?_
    have h1 : (DivisorWithCoeffs.restrictOpen O D) W =
        D (OpenWeilRestriction.primeDivisorMap O.ι W) := rfl
    rw [h1, hD, Finsupp.finset_sum_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_apply, Finsupp.smul_apply]
    rfl
  · intro i
    refine ⟨hgen i, ?_⟩
    obtain ⟨Q, hQ⟩ :=
      (Helpers_lem_bcv_model_dlt_lc.isCartier_restrictOpen (hLc i) O).exists_isPullback
        (f := j) (hgen i)
    have h1 := Divisor.IsPullback.comp (hLc i)
      (Helpers_lem_bcv_model_dlt_lc.isPullback_ι_restrictOpen O (hLc i)) hQ
      (fun Z => by
        have := hB i Z
        rwa [← hj] at this)
    have h2 := Helpers_lem_bcv_model_dlt_lc.isPullback_of_eq_hom hj (hB' := hB i) h1
    rw [Divisor.IsPullback.eq (hLc i) h2 (hpbS i)] at hQ
    exact hQ

/-- The coefficients of the transform of an integral divisor under an isomorphism are the
transported integers. -/
private theorem toRDivisor_transformDivisor_iso {A B : Scheme.{u}} [IsReduced A]
    [IsSeparated (B ↘ ⊤_ Scheme)] (f : A ⟶ B) [IsIso f] (M : Divisor A) :
    Divisor.toRDivisor (Mori.RationalMap.transformDivisor f.toRationalMap M) =
      Mori.RationalMap.transformDivisor f.toRationalMap (Divisor.toRDivisor M) := by
  refine Finsupp.ext fun Q => ?_
  obtain ⟨P, hP⟩ := exists_primeDivisor_genericPoint_eq (inv f) Q
  have hPQ : f P.genericPoint = Q.genericPoint := by
    rw [← hP, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
  rw [transformDivisor_iso_apply f (Divisor.toRDivisor M) P Q hPQ]
  change ((Mori.RationalMap.transformDivisor f.toRationalMap M Q : ℤ) : ℝ) = ((M P : ℤ) : ℝ)
  rw [transformDivisor_iso_apply f M P Q hPQ]

/-- Restriction to an open is additive. -/
private theorem restrictOpen_add' {R : Type*} [AddCommMonoid R] {X : Scheme.{u}} (U : X.Opens)
    (a b : DivisorWithCoeffs R X) :
    DivisorWithCoeffs.restrictOpen U (a + b) =
      DivisorWithCoeffs.restrictOpen U a + DivisorWithCoeffs.restrictOpen U b :=
  Finsupp.ext fun _ => rfl

/-- Restriction to an open commutes with the passage to real coefficients. -/
private theorem toRDivisor_restrictOpen' {X : Scheme.{u}} (U : X.Opens) (M : Divisor X) :
    Divisor.toRDivisor (DivisorWithCoeffs.restrictOpen U M) =
      DivisorWithCoeffs.restrictOpen U (Divisor.toRDivisor M) :=
  Finsupp.ext fun _ => rfl

/-- **Agreement transports the adjunction.** Let `D` be a plt datum for `(X, S, B, A₀)`, and let
`ψ : X ⤏ Z`, `ψ' : X ⤏ Z'` be birational contractions over `Spec k` and `χ : Z ⤏ Z'` with
`χ ∘ ψ = ψ'`, restricting to an isomorphism `ι : O ≅ O'` of opens. Let `T = ψ_* S` and
`T' = ψ'_* S` be normal prime divisors whose inclusions factor through `O` and `O'` by `j` and
`j'`, and let `τ : T ≅ T'` restrict `ι`, that is, `τ ≫ j' = j ≫ ι`. If `Θ = Ψ_ψ(B'')` and
`Θ' = Ψ_{ψ'}(B'')` are the adjunction boundaries, computed with `(σ_Z, ρ_T)` and
`(σ_{Z'}, ρ_{T'})`, then `τ_*(div_T(ρ_T) + Θ) = div_{T'}(ρ_{T'}) + Θ'`, that is,
`τ_*(K_T + Ψ_ψ(B'')) = K_{T'} + Ψ_{ψ'}(B'')`. -/
@[mmp "lem_bnv_plt_transport_divisor"]
public theorem transformDivisor_iso_formDivisor_add {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} {D : NonvanishingPltDatum sX n K S B A₀}
    {Z Z' : Scheme.{u}} {sZ : Z ⟶ Spec (.of k)} {sZ' : Z' ⟶ Spec (.of k)}
    [IsIntegral Z] [IsLocallyNoetherian Z] [CompactSpace Z] [IsNormal Z] [LocallyOfFiniteType sZ]
    [IsIntegral Z'] [IsLocallyNoetherian Z'] [CompactSpace Z'] [IsNormal Z']
    [LocallyOfFiniteType sZ']
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ' : X.RationalMap Z'}
    {T : Mori.PrimeDivisor Z} [IsNormal T.idealSheaf.subscheme]
    {T' : Mori.PrimeDivisor Z'} [IsNormal T'.idealSheaf.subscheme] {B'' : RDivisor X}
    {σZ : RationalTopForms sZ (n + 1)} {ρT : RationalTopForms (T.idealSheaf.subschemeι ≫ sZ) n}
    {Θ : RDivisor T.idealSheaf.subscheme}
    (hΘ : D.IsAdjunctionBoundary sZ ψ T B'' σZ ρT Θ)
    {σZ' : RationalTopForms sZ' (n + 1)}
    {ρT' : RationalTopForms (T'.idealSheaf.subschemeι ≫ sZ') n}
    {Θ' : RDivisor T'.idealSheaf.subscheme}
    (hΘ' : D.IsAdjunctionBoundary sZ' ψ' T' B'' σZ' ρT' Θ')
    (hψ : RationalMap.IsBirationalContractionOver sX sZ ψ)
    (hψ' : RationalMap.IsBirationalContractionOver sX sZ' ψ')
    {χ : Z.RationalMap Z'} (hχ : ψ.comp χ = ψ')
    {O : Z.Opens} {O' : Z'.Opens} (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : Z.PartialMap Z', g.toRationalMap = χ ∧
      ∃ hO : O ≤ g.domain, Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι)
    (τ : T.idealSheaf.subscheme ≅ T'.idealSheaf.subscheme)
    (j : T.idealSheaf.subscheme ⟶ O.toScheme) (j' : T'.idealSheaf.subscheme ⟶ O'.toScheme)
    (hj : j ≫ O.ι = T.idealSheaf.subschemeι) (hj' : j' ≫ O'.ι = T'.idealSheaf.subschemeι)
    (hτ : τ.hom ≫ j' = j ≫ ι.hom) :
    haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
    haveI : CompactSpace T.idealSheaf.subscheme :=
      T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
    haveI : IsLocallyNoetherian T'.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (T'.idealSheaf.subschemeι ≫ sZ')
    haveI : CompactSpace T'.idealSheaf.subscheme :=
      T'.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
    Mori.RationalMap.transformDivisor τ.hom.toRationalMap
        (Divisor.toRDivisor (formDivisor (T.idealSheaf.subschemeι ≫ sZ) ρT) + Θ) =
      Divisor.toRDivisor (formDivisor (T'.idealSheaf.subschemeι ≫ sZ') ρT') + Θ' := by
  classical
  haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T.idealSheaf.subschemeι ≫ sZ)
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsLocallyNoetherian T'.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian (T'.idealSheaf.subschemeι ≫ sZ')
  haveI : CompactSpace T'.idealSheaf.subscheme :=
    T'.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsIntegral X := inferInstance
  haveI : IsSeparated sX := hψ.isGrothendieckProjective.isProper.toIsSeparated
  haveI : IsSeparated sZ := hψ.isGrothendieckProjective_target.isProper.toIsSeparated
  haveI : IsSeparated sZ' := hψ'.isGrothendieckProjective_target.isProper.toIsSeparated
  haveI : X.IsSeparated := ⟨by
    rw [show Limits.terminal.from X = sX ≫ Limits.terminal.from (Spec (.of k)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  haveI : Z.IsSeparated := ⟨by
    rw [show Limits.terminal.from Z = sZ ≫ Limits.terminal.from (Spec (.of k)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  haveI : Z'.IsSeparated := ⟨by
    rw [show Limits.terminal.from Z' = sZ' ≫ Limits.terminal.from (Spec (.of k)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  haveI : Nonempty O := ⟨j (genericPoint T.idealSheaf.subscheme)⟩
  haveI : Nonempty O' := ⟨j' (genericPoint T'.idealSheaf.subscheme)⟩
  haveI : CompactSpace O := by
    haveI : IsNoetherian Z := {}
    infer_instance
  haveI : CompactSpace O' := by
    haveI : IsNoetherian Z' := {}
    infer_instance
  haveI : IsSeparated (T'.idealSheaf.subscheme ↘ ⊤_ Scheme) := by
    rw [show (T'.idealSheaf.subscheme ↘ ⊤_ Scheme) =
      T'.idealSheaf.subschemeι ≫ (Z' ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : IsSeparated (O'.toScheme ↘ ⊤_ Scheme) := by
    rw [show (O'.toScheme ↘ ⊤_ Scheme) = O'.ι ≫ (Z' ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hres := hΘ.isRestriction hψ
  have hres' := hΘ'.isRestriction hψ'
  obtain ⟨hTS, -⟩ := id hΘ
  obtain ⟨hTS', -⟩ := id hΘ'
  have hηT : T.genericPoint ∈ Set.range O.ι := ⟨j (genericPoint T.idealSheaf.subscheme), by
    rw [← Scheme.Hom.comp_apply, hj]; rfl⟩
  obtain ⟨T_O, hTO⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff O.ι T).2 hηT
  obtain ⟨P', hP'⟩ := exists_primeDivisor_genericPoint_eq ι.hom T_O
  have h1 := isRestriction_restrictOpen O hj hTO hres
  have h2 := isRestriction_transformDivisor_iso ι τ hτ hP' h1
  have hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) =
      Finsupp.single T 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hTS 1
  have hT'' : Mori.RationalMap.transformDivisor ψ' (Finsupp.single S (1 : ℝ)) =
      Finsupp.single T' 1 := DivisorWithCoeffs.mapPrimeDivisors_single_of_eq_some hTS' 1
  have hS := MMP.BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq
    hψ hψ' hχ ι hι (Finsupp.single S (1 : ℝ))
  rw [hT, hT''] at hS
  have hT'eq : OpenWeilRestriction.primeDivisorMap O'.ι P' = T' := by
    have h5 := congrArg (fun F => F P') hS
    rw [transformDivisor_iso_apply ι.hom _ T_O P' hP'] at h5
    have e1 : (DivisorWithCoeffs.restrictOpen O (Finsupp.single T (1 : ℝ))) T_O = 1 := by
      change (Finsupp.single T (1 : ℝ)) (OpenWeilRestriction.primeDivisorMap O.ι T_O) = 1
      rw [hTO]; simp
    have e2 : (DivisorWithCoeffs.restrictOpen O' (Finsupp.single T' (1 : ℝ))) P' =
        (Finsupp.single T' (1 : ℝ)) (OpenWeilRestriction.primeDivisorMap O'.ι P') := rfl
    rw [e1, e2] at h5
    by_contra hne
    rw [Finsupp.single_apply, if_neg (Ne.symm hne)] at h5
    exact zero_ne_one h5.symm
  have h3 := isRestriction_restrictOpen O' hj' hT'eq hres'
  have hK := MMP.BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq
    hψ hψ' hχ ι hι K
  have hA := MMP.BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq
    hψ hψ' hχ ι hι (D.A.toRDivisor + B'')
  have hK' : Mori.RationalMap.transformDivisor ι.hom.toRationalMap
      (DivisorWithCoeffs.restrictOpen O (Divisor.toRDivisor
        (Mori.RationalMap.transformDivisor ψ K))) =
      DivisorWithCoeffs.restrictOpen O' (Divisor.toRDivisor
        (Mori.RationalMap.transformDivisor ψ' K)) := by
    rw [← toRDivisor_restrictOpen', ← toRDivisor_transformDivisor_iso, hK,
      toRDivisor_restrictOpen']
  have hDeq : Mori.RationalMap.transformDivisor ι.hom.toRationalMap
      (DivisorWithCoeffs.restrictOpen O (Divisor.toRDivisor
        (Mori.RationalMap.transformDivisor ψ K) + Finsupp.single T 1 +
        Mori.RationalMap.transformDivisor ψ (D.A.toRDivisor + B''))) =
      DivisorWithCoeffs.restrictOpen O' (Divisor.toRDivisor
        (Mori.RationalMap.transformDivisor ψ' K) + Finsupp.single T' 1 +
        Mori.RationalMap.transformDivisor ψ' (D.A.toRDivisor + B'')) := by
    rw [restrictOpen_add', restrictOpen_add', restrictOpen_add', restrictOpen_add', map_add,
      map_add, hK', hS, hA]
  rw [hDeq] at h2
  obtain ⟨m, r, L, L', hLc, hLP, hD, hpb, hG⟩ := id h3
  have hCart : IsCartierCombination (DivisorWithCoeffs.restrictOpen O'
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor ψ' K) + Finsupp.single T' 1 +
        Mori.RationalMap.transformDivisor ψ' (D.A.toRDivisor + B''))) := ⟨m, r, L, hLc, hD⟩
  have hcoef : (DivisorWithCoeffs.restrictOpen O'
      (Divisor.toRDivisor (Mori.RationalMap.transformDivisor ψ' K) + Finsupp.single T' 1 +
        Mori.RationalMap.transformDivisor ψ' (D.A.toRDivisor + B''))).coeff P' = 0 := by
    rw [hD, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP i]
    simp
  have hrange : Set.range j'.base = (P'.support : Set O') := by
    have hT'range : Set.range T'.idealSheaf.subschemeι.base = (T'.support : Set Z') :=
      T'.idealSheaf.range_subschemeι
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      have h6 : O'.ι (j' s) ∈ (T'.support : Set Z') := by
        rw [← hT'range]; exact ⟨s, by rw [← hj']; rfl⟩
      have h7 : O'.ι (j' s) ∈
          (OpenWeilRestriction.primeDivisorMap O'.ι P').support := by
        rw [hT'eq]; exact h6
      exact (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff O'.ι P' _).1 h7
    · intro hx
      have h6 : O'.ι x ∈ (T'.support : Set Z') := by
        have h7 := (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff O'.ι P'
          x).2 hx
        rw [hT'eq] at h7
        exact h7
      rw [← hT'range] at h6
      obtain ⟨s, hs⟩ := h6
      refine ⟨s, O'.ι.isOpenEmbedding.injective ?_⟩
      rw [← hs, ← hj']
      rfl
  haveI : IsClosedImmersion j' := by
    haveI : IsClosedImmersion (j' ≫ O'.ι) := by rw [hj']; infer_instance
    exact IsClosedImmersion.of_comp j' O'.ι
  obtain ⟨G₀, -, hu⟩ := RDivisor.existsUnique_isRestriction j' P' hrange _ hCart hcoef
  exact (hu _ h2).trans (hu _ h3).symm

end MMP.BCHM.NonvanishingPltDatum.IsAdjunctionBoundary

end
