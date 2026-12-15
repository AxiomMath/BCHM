module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.MMP.Nonvanishing.PltDatum.Recurrent
public import MMP.AlgebraicGeometry.Divisor.Restriction.Defs
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearPushforward
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearStrictTransform
public import MMP.AlgebraicGeometry.MMP.Contraction.AgreesNearTransitive
public import MMP.AlgebraicGeometry.Divisor.Restriction.ExistsUnique
public import MMP.AlgebraicGeometry.Divisor.Restriction.Linearity
public import MMP.AlgebraicGeometry.Positivity.NefPullback
public import MMP.AlgebraicGeometry.Divisor.QFactorialRCartier
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardPrimeDivisor
public import MMP.AlgebraicGeometry.Intersection.RIntersectionNumber
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyWithRestrictOpen
public import MMP.AlgebraicGeometry.Morphisms.Birational.RationalMapComp
public import MMP.AlgebraicGeometry.Divisor.SectionAlgebra.NonPositiveSectionsAux
public import MMP.AlgebraicGeometry.Singularities.Adjunction.EffectiveResidueAdjunction
public import MMP.AlgebraicGeometry.Intersection.QCartierCurveProjection

/-!
# Nefness of restricted adjoint divisors for recurrent plt data

Let `X` be a smooth projective complex variety of dimension `n + 1` with canonical divisor `K`, let
`S` be a prime divisor, `B` an `ℝ`-divisor and `A₀` a `ℚ`-divisor on `X`, and let `D` be a plt
datum (`BCHM.NonvanishingPltDatum`) for `(X, S, B, A₀)`, with radius `D.α`, ample `ℚ`-divisors
`D.H` and `D.A`, and birational contractions `D.φ i : X ⤏ D.Y i`. The family of `D` consists of the
pairs `(B', t)` with `B'` an `ℝ`-divisor supported on the components of `B`, `t ≤ 1` and
`‖B' - B‖ < D.α * t`. An index `i` of `D` is recurrent (`BCHM.NonvanishingPltDatum.IsRecurrent`)
if for every `δ > 0` some log terminal model of `K + S + D.A + B' + t • D.H`, with `(B', t)` in the
family of `D` and `t < δ`, agrees with `D.φ i` near `S`.

Let `i` be a recurrent index of `D` and `(B', t)` a member of the family of `D`, let `ψ : X ⤏ Z`
be a log terminal model of `K + S + D.A + B' + t • D.H` which agrees with `D.φ i` near `S`, and let
`T = ψ_* S`, a normal prime divisor of `Z`. The restriction `(K_Z + T + ψ_*(D.A + B))|_T` is nef.
The divisor `(K_Z + T + ψ_*(D.A + B))|_T` is the limit, as `t₁ → 0`, of the restrictions to `T` of
`ψ_*(K + S + D.A + B₁ + t₁ • D.H)` for `(B₁, t₁)` in the family of `D`. As `i` is recurrent, for
every `δ > 0` some `(B₁, t₁)` in the family of `D` with `t₁ < δ` admits a log terminal model of
`K + S + D.A + B₁ + t₁ • D.H` agreeing with `ψ` near `S`, and for each such `(B₁, t₁)` the
restriction of `ψ_*(K + S + D.A + B₁ + t₁ • D.H)` to `T` is nef.

## Main results

* `BCHM.NonvanishingPltDatum.isRelativelyNef_of_isRestriction_of_isRecurrent`: every restriction of
  `ψ_*(K + S + D.A + B)` to `T` is nef.

## Implementation notes

The divisor `(K_Z + T + ψ_*(D.A + B))|_T` is written as a restriction
(`Mori.RDivisor.IsRestriction`) of `ψ_*(K + S + D.A + B)` to `T`, using `K_Z = ψ_* K` and
`T = ψ_* S`. A restriction of `ψ_*(K + S + D.A + B)` to `T` exists and is unique
(`Mori.RDivisor.existsUnique_isRestriction`).

Varieties are complex varieties in `Scheme.{0}`, with structure morphisms to `Spec ℂ`, and the log
terminal model `ψ` is over `Spec ℂ`. The condition that `T = ψ_* S` is a prime divisor is the
equation `ψ_* S = 1 · T`. The divisor `T` carries the reduced structure `T.idealSheaf.subscheme`,
and the normality of `T.idealSheaf.subscheme` is an instance argument. Nefness on the proper
variety `T` is `Flips.IsRelativelyNef` over `Spec ℂ`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §5 (the purely log terminal case of non-vanishing)
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM.NonvanishingPltDatum

open MMP.Mori MMP.Flips

section Aux

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

universe u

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

/-- The transform under an isomorphism followed by the transform under its inverse is the
identity. -/
private theorem transformDivisor_iso_inv {A B : Scheme.{u}} [IsReduced A] [IsReduced B]
    [IsSeparated (A ↘ ⊤_ Scheme)] [IsSeparated (B ↘ ⊤_ Scheme)] (e : A ≅ B) {R : Type*}
    [AddCommMonoid R] (M : DivisorWithCoeffs R A) :
    Mori.RationalMap.transformDivisor e.inv.toRationalMap
      (Mori.RationalMap.transformDivisor e.hom.toRationalMap M) = M := by
  refine Finsupp.ext fun P => ?_
  obtain ⟨Q, hQ⟩ := exists_primeDivisor_genericPoint_eq e.hom P
  have hQ' : e.inv Q.genericPoint = P.genericPoint := by
    rw [← hQ, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
  rw [transformDivisor_iso_apply e.inv _ Q P hQ', transformDivisor_iso_apply e.hom M P Q hQ]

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

/-- The composite of a dominant partial map with a partial map, at the generic point. -/
private theorem comp_fromFunctionField {X Z Z' : Scheme.{u}} [IsIntegral X] [Nonempty Z]
    (f : X.PartialMap Z) [IsDominant f.hom] (g : Z.PartialMap Z')
    (u : Spec X.functionField ⟶ g.domain.toScheme)
    (hu : u ≫ g.domain.ι = f.fromFunctionField) :
    (f.comp g).fromFunctionField = u ≫ g.hom := by
  have hx : genericPoint X ∈ f.domain :=
    Helpers_lem_bcv_poly_pushforward_prime.genericPoint_mem_domain f
  let cp : Spec X.functionField := IsLocalRing.closedPoint X.functionField
  have hcl : f.domain.fromSpecStalkOfMem (genericPoint X) hx cp = ⟨genericPoint X, hx⟩ := by
    apply Subtype.ext
    have h1 := Scheme.Opens.fromSpecStalkOfMem_ι f.domain (genericPoint X) hx
    have h2 : f.domain.ι (f.domain.fromSpecStalkOfMem (genericPoint X) hx cp) =
        X.fromSpecStalk (genericPoint X) cp := by
      rw [← h1]; rfl
    rw [Scheme.fromSpecStalk_closedPoint] at h2
    exact h2
  have hy : f.hom ⟨genericPoint X, hx⟩ ∈ g.domain := by
    have h1 : g.domain.ι (u cp) = f.hom ⟨genericPoint X, hx⟩ := by
      have := congrArg (fun φ => φ cp) hu
      simp only [Scheme.Hom.comp_apply] at this
      rw [this]
      change (f.domain.fromSpecStalkOfMem (genericPoint X) hx ≫ f.hom) cp = _
      rw [Scheme.Hom.comp_apply, hcl]
    rw [← h1]
    exact (u cp).2
  set V : f.domain.toScheme.Opens := f.hom ⁻¹ᵁ g.domain with hV
  set D : X.Opens := f.domain.ι ''ᵁ V with hD
  have hd : genericPoint X ∈ D := ⟨⟨_, hx⟩, hy, rfl⟩
  have hp : D.fromSpecStalkOfMem (genericPoint X) hd ≫
      (f.domain.ι.isoImage V).inv ≫ V.ι =
        f.domain.fromSpecStalkOfMem (genericPoint X) hx := by
    rw [← cancel_mono f.domain.ι, Scheme.Opens.fromSpecStalkOfMem_ι]
    have := Scheme.Hom.isoImage_inv_ι f.domain.ι V
    simp only [Category.assoc]
    rw [this, Scheme.Opens.fromSpecStalkOfMem_ι]
  have key : D.fromSpecStalkOfMem (genericPoint X) hd ≫
      (f.domain.ι.isoImage V).inv ≫ f.hom ∣_ g.domain = u := by
    rw [← cancel_mono g.domain.ι]
    simp only [Category.assoc]
    rw [morphismRestrict_ι, hu]
    have := congrArg (· ≫ f.hom) hp
    simp only [Category.assoc] at this
    exact this
  change D.fromSpecStalkOfMem (genericPoint X) hd ≫
    ((f.domain.ι.isoImage V).inv ≫ f.hom ∣_ g.domain ≫ g.hom) = _
  calc _ = (D.fromSpecStalkOfMem (genericPoint X) hd ≫
      (f.domain.ι.isoImage V).inv ≫ f.hom ∣_ g.domain) ≫ g.hom := by simp only [Category.assoc]
    _ = u ≫ g.hom := by rw [key]

/-- The generic point of `Spec k(X)` maps to a dense point under the inclusion of a nonempty open
containing the generic point. -/
private theorem isDominant_fromSpecStalkOfMem' {X' : Scheme.{u}} [IsIntegral X'] (O : X'.Opens)
    (hηO : genericPoint X' ∈ O) : IsDominant (O.fromSpecStalkOfMem (genericPoint X') hηO) := by
  obtain ⟨c, hc⟩ : ∃ c, X'.fromSpecStalk (genericPoint X') c = genericPoint X' :=
    ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  have e : O.ι ((O.fromSpecStalkOfMem (genericPoint X') hηO) c) = genericPoint X' := by
    rw [← Scheme.Hom.comp_apply, Scheme.Opens.fromSpecStalkOfMem_ι, hc]
  refine ⟨Dense.mono (Set.singleton_subset_iff.mpr ⟨c, rfl⟩) ?_⟩
  rw [dense_iff_closure_eq, O.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image,
    Set.image_singleton, e, (genericPoint_spec X').def]
  simp

/-- **Agreement is over the base.** Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be rational maps over `S`,
`ψ` dominant, and `χ : Z ⤏ Z'` with `χ ∘ ψ = ψ'` restrict to an isomorphism `ι : O ≅ O'` of
opens, `O` nonempty. Then `ι` is a morphism over `S`. -/
private theorem iota_comp_base {X Z Z' S : Scheme.{u}} [IsIntegral X] [IsIntegral Z] [IsIntegral Z']
    [S.IsSeparated] {sX : X ⟶ S} {sZ : Z ⟶ S} {sZ' : Z' ⟶ S}
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ' : X.RationalMap Z'}
    (hψ : ψ.compHom sZ = sX.toRationalMap) (hψ' : ψ'.compHom sZ' = sX.toRationalMap)
    {χ : Z.RationalMap Z'} (hχ : ψ.comp χ = ψ')
    {O : Z.Opens} {O' : Z'.Opens} (hne : (O : Set Z).Nonempty) (ι : O.toScheme ≅ O'.toScheme)
    (hι : ∃ g : Z.PartialMap Z', g.toRationalMap = χ ∧
      ∃ hO : O ≤ g.domain, Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι) :
    ι.hom ≫ O'.ι ≫ sZ' = O.ι ≫ sZ := by
  obtain ⟨g, rfl, hO, hc⟩ := hι
  obtain ⟨f, rfl⟩ := ψ.exists_rep
  haveI : IsDominant f.hom := (Scheme.PartialMap.isDominant_toRationalMap_iff f).mp inferInstance
  rw [Scheme.RationalMap.toRationalMap_comp] at hχ
  have hx : genericPoint X ∈ f.domain :=
    Helpers_lem_bcv_poly_pushforward_prime.genericPoint_mem_domain f
  have h1 : f.fromFunctionField ≫ sZ = X.fromSpecStalk (genericPoint X) ≫ sX := by
    have := congrArg Scheme.RationalMap.fromFunctionField hψ
    rw [MMP.Flips.RationalMap.fromFunctionField_compHom,
      Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom',
      Scheme.RationalMap.fromFunctionField_toRationalMap] at this
    exact this
  have h2 : (f.comp g).fromFunctionField ≫ sZ' = X.fromSpecStalk (genericPoint X) ≫ sX := by
    have := congrArg Scheme.RationalMap.fromFunctionField hψ'
    rw [← hχ] at this
    rw [MMP.Flips.RationalMap.fromFunctionField_compHom,
      Helpers_lem_voc_sections_non_positive.fromFunctionField_toRationalMap_hom',
      Scheme.RationalMap.fromFunctionField_toRationalMap] at this
    exact this
  haveI : IsDominant (f.domain.fromSpecStalkOfMem (genericPoint X) hx) :=
    isDominant_fromSpecStalkOfMem' f.domain hx
  haveI : IsDominant f.fromFunctionField :=
    inferInstanceAs (IsDominant (f.domain.fromSpecStalkOfMem (genericPoint X) hx ≫ f.hom))
  let cp : Spec X.functionField := IsLocalRing.closedPoint X.functionField
  have hsub : ∀ p : Spec X.functionField, p = cp := fun p => Subsingleton.elim _ _
  obtain ⟨p, hp⟩ := (IsDominant.denseRange (f := f.fromFunctionField)).exists_mem_open O.isOpen hne
  have hcpO : f.fromFunctionField cp ∈ O := by rw [← hsub p]; exact hp
  have hrange : Set.range f.fromFunctionField.base ⊆ Set.range O.ι.base := by
    rintro _ ⟨p, rfl⟩
    rw [Scheme.Opens.range_ι]
    rw [hsub p]
    exact hcpO
  let uO : Spec X.functionField ⟶ O.toScheme := IsOpenImmersion.lift O.ι f.fromFunctionField hrange
  have huO : uO ≫ O.ι = f.fromFunctionField := IsOpenImmersion.lift_fac _ _ _
  have hu : (uO ≫ Z.homOfLE hO) ≫ g.domain.ι = f.fromFunctionField := by
    rw [Category.assoc, Scheme.homOfLE_ι, huO]
  have h3 := comp_fromFunctionField f g (uO ≫ Z.homOfLE hO) hu
  haveI : IsDominant uO := by
    refine ⟨?_⟩
    have hd : DenseRange (O.ι ∘ uO) := by
      have := (IsDominant.denseRange (f := f.fromFunctionField))
      rw [← huO] at this
      exact this
    rw [denseRange_iff_closure_range] at hd ⊢
    have h := O.ι.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image (Set.range uO)
    rw [← Set.range_comp, hd] at h
    rw [h]
    simp
  refine ext_of_isDominant uO ?_
  calc uO ≫ ι.hom ≫ O'.ι ≫ sZ' = (uO ≫ Z.homOfLE hO ≫ g.hom) ≫ sZ' := by
        rw [hc]; simp only [Category.assoc]
    _ = (f.comp g).fromFunctionField ≫ sZ' := by rw [h3]; simp only [Category.assoc]
    _ = X.fromSpecStalk (genericPoint X) ≫ sX := h2
    _ = f.fromFunctionField ≫ sZ := h1.symm
    _ = uO ≫ O.ι ≫ sZ := by rw [← huO]; simp only [Category.assoc]

/-- The ideal sheaf of the support of a prime divisor with coefficient one. -/
private theorem suppIdeal_single_one {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    (T : Mori.PrimeDivisor Z) :
    DivisorWithCoeffs.suppIdeal (Finsupp.single T (1 : ℝ) : RDivisor Z) = T.idealSheaf := by
  have h : DivisorWithCoeffs.supp (Finsupp.single T (1 : ℝ) : RDivisor Z) =
      T.idealSheaf.support := by
    unfold DivisorWithCoeffs.supp
    rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sup_singleton]
  unfold DivisorWithCoeffs.suppIdeal
  rw [h]
  haveI : IsReduced T.idealSheaf.subscheme := inferInstance
  exact MMP.Positivity.vanishingIdeal_support_of_isReduced _

/-- Normality transfers along an isomorphism of schemes. -/
private theorem isNormal_of_iso {A B : Scheme.{u}} [IsNormal B] (e : A ≅ B) : IsNormal A := by
  haveI : IsOpenImmersion e.hom := inferInstance
  refine ⟨fun x => ?_, fun x => ?_⟩
  · haveI := IsNormal.stalk_isDomain (X := B) (e.hom x)
    haveI : IsIso (e.hom.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap e.hom x
    exact (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv.symm.toMulEquiv.isDomain _
  · haveI := IsNormal.stalk_normal (X := B) (e.hom x)
    haveI : IsIso (e.hom.stalkMap x) := IsOpenImmersion.instIsIsoCommRingCatStalkMap e.hom x
    exact (IsIntegrallyClosed.of_equiv (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv)

/-- Relative nefness descends along an isomorphism over the base: if the transform under `τ` of a
real combination of Cartier divisors on `T` is nef on `T'`, the combination is nef on `T`. -/
private theorem isRelativelyNef_of_transformDivisor_iso {T T' : Scheme.{0}}
    [IsIntegral T] [IsLocallyNoetherian T] [IsNormal T] [CompactSpace T]
    [IsSeparated (T ↘ ⊤_ Scheme)]
    [IsIntegral T'] [IsLocallyNoetherian T'] [IsNormal T'] [CompactSpace T']
    [IsSeparated (T' ↘ ⊤_ Scheme)]
    {sT : T ⟶ Spec (.of ℂ)} {sT' : T' ⟶ Spec (.of ℂ)} [QuasiCompact sT] [QuasiCompact sT']
    [IsSeparated sT'] [LocallyOfFiniteType sT']
    (τ : T ≅ T') (hτ : τ.hom ≫ sT' = sT) {m : ℕ} (r : Fin m → ℝ) (L : Fin m → Divisor T)
    (hL : ∀ i, (L i).IsCartier)
    (hnef : IsRelativelyNef ℂ sT' sT'
      (∑ i, r i • Divisor.toRDivisor (Mori.RationalMap.transformDivisor τ.hom.toRationalMap (L i)))) :
    IsRelativelyNef ℂ sT sT (∑ i, r i • Divisor.toRDivisor (L i)) := by
  have hM : ∀ i, Divisor.IsCartier (Mori.RationalMap.transformDivisor τ.hom.toRationalMap (L i)) :=
    fun i => (isPullback_inv_transformDivisor τ (hL i)).isCartier (hL i)
  have hpb : IsRCartierPullback τ.hom
      (∑ i, r i • Divisor.toRDivisor (Mori.RationalMap.transformDivisor τ.hom.toRationalMap (L i)))
      (∑ i, r i • Divisor.toRDivisor (L i)) := by
    refine ⟨m, r, fun i => Mori.RationalMap.transformDivisor τ.hom.toRationalMap (L i), L, hM,
      rfl, fun i => ⟨fun Z => MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp
        τ.symm.inv _ Z, ?_⟩, rfl⟩
    have h1 := isPullback_inv_transformDivisor τ.symm (hM i)
    have e : Mori.RationalMap.transformDivisor τ.symm.hom.toRationalMap
        (Mori.RationalMap.transformDivisor τ.hom.toRationalMap (L i)) = L i :=
      transformDivisor_iso_inv τ (L i)
    rw [e] at h1
    exact h1
  exact IsRCartierPullback.isRelativelyNef_of_isRelativelyNef (πZ := sT') (πY := sT) hτ hτ hpb
    hnef

/-- **Nefness transfers along agreement near `S`.** Let `ψ : X ⤏ Z` and `ψ' : X ⤏ Z'` be
birational contractions over `ℂ`, `ψ'` agreeing with `ψ` near `S`, with `T = ψ_* S` a normal prime
divisor of `Z`. If `ψ'_* E` is nef on the `ℚ`-factorial `Z'`, then every restriction of `ψ_* E` to
`T` is nef. -/
private theorem isRelativelyNef_of_isRestriction_of_agreesNear
    {X Z Z' : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)}
    {sZ' : Z' ⟶ Spec (.of ℂ)} [IsIntegral X]
    [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] [QuasiCompact sZ]
    [IsIntegral Z'] [IsLocallyNoetherian Z'] [IsNormal Z'] [CompactSpace Z'] [QuasiCompact sZ']
    [LocallyOfFiniteType sZ']
    {ψ : X.RationalMap Z} [ψ.IsDominant] {ψ' : X.RationalMap Z'}
    (hψ : BCHM.RationalMap.IsBirationalContractionOver sX sZ ψ)
    (hψ' : BCHM.RationalMap.IsBirationalContractionOver sX sZ' ψ')
    (hQ' : Fourfold.IsQFactorial sZ') {S : Mori.PrimeDivisor X} (E : RDivisor X)
    (hnef : IsRelativelyNef ℂ sZ' sZ' (Mori.RationalMap.transformDivisor ψ' E))
    (hagree : BCHM.RationalMap.AgreesNear ψ ψ' (Finsupp.single S (1 : ℝ)))
    {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    [IsLocallyNoetherian T.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme]
    {G : RDivisor T.idealSheaf.subscheme}
    (hG : RDivisor.IsRestriction T.idealSheaf.subschemeι T
      (Mori.RationalMap.transformDivisor ψ E) G) :
    IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ) G := by
  classical
  haveI hsX : IsSeparated sX := hψ.isGrothendieckProjective.isProper.toIsSeparated
  haveI hsZ : IsSeparated sZ := hψ.isGrothendieckProjective_target.isProper.toIsSeparated
  haveI hsZ' : IsSeparated sZ' := hψ'.isGrothendieckProjective_target.isProper.toIsSeparated
  haveI : X.IsSeparated := ⟨by
    rw [show Limits.terminal.from X = sX ≫ Limits.terminal.from (Spec (.of ℂ)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  haveI : Z.IsSeparated := ⟨by
    rw [show Limits.terminal.from Z = sZ ≫ Limits.terminal.from (Spec (.of ℂ)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  haveI : Z'.IsSeparated := ⟨by
    rw [show Limits.terminal.from Z' = sZ' ≫ Limits.terminal.from (Spec (.of ℂ)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  haveI : IsSeparated (Z ↘ ⊤_ Scheme) := inferInstance
  haveI : IsSeparated (Z' ↘ ⊤_ Scheme) := inferInstance
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsSeparated (T.idealSheaf.subscheme ↘ ⊤_ Scheme) := by
    rw [show (T.idealSheaf.subscheme ↘ ⊤_ Scheme) =
      T.idealSheaf.subschemeι ≫ (Z ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨χ, hχ, O, O', hO, hO', ι, g, hg, hOg, hc⟩ := hagree
  have hι : ∃ g : Z.PartialMap Z', g.toRationalMap = χ ∧
      ∃ hO : O ≤ g.domain, Z.homOfLE hO ≫ g.hom = ι.hom ≫ O'.ι := ⟨g, hg, hOg, hc⟩
  have hstr := BCHM.RationalMap.exists_iso_suppScheme_transformDivisor_of_comp_eq hψ hψ' hχ
    (Finsupp.single S (1 : ℝ)) hO hO' ι hι
  rw [hT] at hO
  have hηT : T.genericPoint ∈ Set.range O.ι := by
    have h1 : T.genericPoint ∈
        (DivisorWithCoeffs.supp (Finsupp.single T (1 : ℝ) : RDivisor Z) : Set Z) :=
      DivisorWithCoeffs.mem_supp_iff.mpr ⟨T, by simp [DivisorWithCoeffs.coeff_apply], by
        rw [PrimeDivisor.support_eq_closure]; exact subset_closure rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hO h1
  obtain ⟨o, ho⟩ := hηT
  haveI hNO : Nonempty O := ⟨o⟩
  haveI hNO' : Nonempty O' := ⟨ι.hom o⟩
  haveI : CompactSpace O := by
    haveI : IsNoetherian Z := {}
    infer_instance
  haveI : CompactSpace O' := by
    haveI : IsNoetherian Z' := {}
    infer_instance
  haveI : IsSeparated (O'.toScheme ↘ ⊤_ Scheme) := by
    rw [show (O'.toScheme ↘ ⊤_ Scheme) = O'.ι ≫ (Z' ↘ ⊤_ Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  obtain ⟨T_O, hTO⟩ := (OpenWeilRestriction.mem_range_primeDivisorMap_iff O.ι T).2 ⟨o, ho⟩
  obtain ⟨P', hP'⟩ := exists_primeDivisor_genericPoint_eq ι.hom T_O
  have hS := BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq
    hψ hψ' hχ ι hι (Finsupp.single S (1 : ℝ))
  rw [hT] at hS
  have hcoefT' : (Mori.RationalMap.transformDivisor ψ' (Finsupp.single S (1 : ℝ)))
      (OpenWeilRestriction.primeDivisorMap O'.ι P') = 1 := by
    have h5 := congrArg (fun F => F P') hS
    rw [transformDivisor_iso_apply ι.hom _ T_O P' hP'] at h5
    have e1 : (DivisorWithCoeffs.restrictOpen O (Finsupp.single T (1 : ℝ))) T_O = 1 := by
      change (Finsupp.single T (1 : ℝ)) (OpenWeilRestriction.primeDivisorMap O.ι T_O) = 1
      rw [hTO]; simp
    have e2 : (DivisorWithCoeffs.restrictOpen O'
        (Mori.RationalMap.transformDivisor ψ' (Finsupp.single S (1 : ℝ)))) P' =
        (Mori.RationalMap.transformDivisor ψ' (Finsupp.single S (1 : ℝ)))
          (OpenWeilRestriction.primeDivisorMap O'.ι P') := rfl
    rw [e1, e2] at h5
    exact h5.symm
  set T' : Mori.PrimeDivisor Z' := OpenWeilRestriction.primeDivisorMap O'.ι P' with hT'def
  have hTS' : Mori.RationalMap.transformPrimeDivisor ψ' S = some T' := by
    rcases h : Mori.RationalMap.transformPrimeDivisor ψ' S with _ | T3
    · rw [Mori.RationalMap.transformDivisor_single_of_eq_none h] at hcoefT'
      simp at hcoefT'
    · rw [Mori.RationalMap.transformDivisor_single_of_eq_some h] at hcoefT'
      by_cases hne : T3 = T'
      · rw [hne]
      · rw [Finsupp.single_apply, if_neg hne] at hcoefT'
        exact absurd hcoefT' zero_ne_one
  have hS' : Mori.RationalMap.transformDivisor ψ' (Finsupp.single S (1 : ℝ)) =
      Finsupp.single T' 1 := Mori.RationalMap.transformDivisor_single_of_eq_some hTS' 1
  haveI : IsLocallyNoetherian T'.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian T'.idealSheaf.subschemeι
  haveI : CompactSpace T'.idealSheaf.subscheme :=
    T'.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  haveI : IsSeparated (T'.idealSheaf.subscheme ↘ ⊤_ Scheme) := by
    rw [show (T'.idealSheaf.subscheme ↘ ⊤_ Scheme) =
      T'.idealSheaf.subschemeι ≫ (Z' ↘ ⊤_ Scheme) from Limits.terminal.hom_ext _ _]
    infer_instance
  simp only [DivisorWithCoeffs.suppScheme] at hstr
  rw [hT, hS', suppIdeal_single_one T, suppIdeal_single_one T'] at hstr
  obtain ⟨τ, j, j', hj, hj', hτ⟩ := hstr
  haveI : IsNormal T'.idealSheaf.subscheme := isNormal_of_iso τ.symm
  have hιb : ι.hom ≫ O'.ι ≫ sZ' = O.ι ≫ sZ :=
    iota_comp_base hψ.isOver hψ'.isOver hχ ⟨O.ι o, o.2⟩ ι hι
  have hτb : τ.hom ≫ (T'.idealSheaf.subschemeι ≫ sZ') = T.idealSheaf.subschemeι ≫ sZ := by
    rw [← hj', ← hj]
    calc τ.hom ≫ (j' ≫ O'.ι) ≫ sZ' = (τ.hom ≫ j') ≫ O'.ι ≫ sZ' := by simp only [Category.assoc]
      _ = (j ≫ ι.hom) ≫ O'.ι ≫ sZ' := by rw [hτ]
      _ = j ≫ ι.hom ≫ O'.ι ≫ sZ' := by simp only [Category.assoc]
      _ = j ≫ O.ι ≫ sZ := by rw [hιb]
      _ = (j ≫ O.ι) ≫ sZ := by simp only [Category.assoc]
  have h1 := isRestriction_restrictOpen O hj hTO hG
  have h2 := isRestriction_transformDivisor_iso ι τ hτ hP' h1
  have hE := BCHM.RationalMap.transformDivisor_restrictOpen_transformDivisor_of_comp_eq
    hψ hψ' hχ ι hι E
  rw [hE] at h2
  obtain ⟨m', r', L₁, L₁', hLc₁, hLP₁, hD₁, hpb₁, hG₁⟩ := id h2
  have hCart' : IsCartierCombination (DivisorWithCoeffs.restrictOpen O'
      (Mori.RationalMap.transformDivisor ψ' E)) := ⟨m', r', L₁, hLc₁, hD₁⟩
  have hcoef : (DivisorWithCoeffs.restrictOpen O'
      (Mori.RationalMap.transformDivisor ψ' E)).coeff P' = 0 := by
    rw [hD₁, DivisorWithCoeffs.coeff_apply, Finsupp.finset_sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finsupp.smul_apply, ← DivisorWithCoeffs.coeff_apply, Divisor.coeff_toRDivisor, hLP₁ i]
    simp
  have hcoefZ : (Mori.RationalMap.transformDivisor ψ' E).coeff T' = 0 := by
    have := hcoef
    rw [DivisorWithCoeffs.coeff_restrictOpen] at this
    exact this
  have hrangeT' : Set.range T'.idealSheaf.subschemeι.base = (T'.support : Set Z') :=
    T'.idealSheaf.range_subschemeι
  obtain ⟨G', hG', -⟩ := RDivisor.existsUnique_isRestriction T'.idealSheaf.subschemeι T'
    hrangeT' (Mori.RationalMap.transformDivisor ψ' E) (hQ'.isCartierCombination _) hcoefZ
  have h3 := isRestriction_restrictOpen O' hj' (rfl : OpenWeilRestriction.primeDivisorMap O'.ι P' = T')
    hG'
  have hrange : Set.range j'.base = (P'.support : Set O') := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      have h6 : O'.ι (j' s) ∈ (T'.support : Set Z') := by
        rw [← hrangeT']; exact ⟨s, by rw [← hj']; rfl⟩
      have h7 : O'.ι (j' s) ∈ (OpenWeilRestriction.primeDivisorMap O'.ι P').support := h6
      exact (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff O'.ι P' _).1 h7
    · intro hx
      have h6 : O'.ι x ∈ (T'.support : Set Z') :=
        (MMP.Threefold.Mori.OpenRestriction.mem_support_primeDivisorMap_iff O'.ι P' x).2 hx
      rw [← hrangeT'] at h6
      obtain ⟨s, hs⟩ := h6
      refine ⟨s, O'.ι.isOpenEmbedding.injective ?_⟩
      rw [← hs, ← hj']
      rfl
  haveI : IsClosedImmersion j' := by
    haveI : IsClosedImmersion (j' ≫ O'.ι) := by rw [hj']; infer_instance
    exact IsClosedImmersion.of_comp j' O'.ι
  obtain ⟨G₀, -, hu⟩ := RDivisor.existsUnique_isRestriction j' P' hrange _ hCart' hcoef
  have hGG : Mori.RationalMap.transformDivisor τ.hom.toRationalMap G = G' :=
    (hu _ h2).trans (hu _ h3).symm
  have hnefG' : IsRelativelyNef ℂ (T'.idealSheaf.subschemeι ≫ sZ')
      (T'.idealSheaf.subschemeι ≫ sZ') G' := by
    obtain ⟨m, r, L, L', hLc, -, hD, hpb, hGe⟩ := hG'
    exact IsRCartierPullback.isRelativelyNef_of_isRelativelyNef rfl rfl
      ⟨m, r, L, L', hLc, hD, hpb, hGe⟩ hnef
  obtain ⟨m, r, L, L', hLc, -, hD, hpb, hGe⟩ := hG
  have hL'c : ∀ i, (L' i).IsCartier := fun i => (hpb i).snd.isCartier (hLc i)
  have hnefsum : IsRelativelyNef ℂ (T'.idealSheaf.subschemeι ≫ sZ')
      (T'.idealSheaf.subschemeι ≫ sZ') (∑ i, r i • Divisor.toRDivisor
        (Mori.RationalMap.transformDivisor τ.hom.toRationalMap (L' i))) := by
    rw [← transformDivisor_iso_sum τ.hom r L' hGe, hGG]
    exact hnefG'
  rw [hGe]
  exact isRelativelyNef_of_transformDivisor_iso τ hτb r L' hL'c hnefsum

open Helpers_lem_bcv_poly_pushforward_prime in
/-- A birational map of integral schemes identifies their function fields. -/
private theorem exists_functionField_hom' {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {h : X.RationalMap Y} (hh : Mori.RationalMap.IsBirational h) :
    ∃ θ : Y.functionField →+* X.functionField,
      Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y) =
        h.fromFunctionField := by
  obtain ⟨g, hg⟩ := h.exists_rep
  obtain ⟨W, hWg, hWne, hoi⟩ := rep_open hh g hg
  haveI : Nonempty W := ⟨⟨hWne.some, hWne.some_mem⟩⟩
  haveI : IsDominant (X.homOfLE hWg ≫ g.hom) := by
    constructor
    obtain ⟨x⟩ := ‹Nonempty W›
    exact (X.homOfLE hWg ≫ g.hom).isOpenEmbedding.isOpen_range.dense ⟨_, ⟨x, rfl⟩⟩
  haveI : IsDominant W.ι := isDominant_opens_ι' W
  have hxW : genericPoint X ∈ W :=
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr (by simpa using hWne)
  have hι : Function.Bijective (functionFieldMap W.ι) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion W.ι ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  have hq : Function.Bijective (functionFieldMap (X.homOfLE hWg ≫ g.hom)) :=
    MMP.Mori.functionFieldMap_bijective_of_isOpenImmersion _ ⊤ ⟨⟨genericPoint X, hxW⟩, trivial⟩
  let ep := RingEquiv.ofBijective _ hι
  let θ : Y.functionField →+* X.functionField :=
    ep.symm.toRingHom.comp (functionFieldMap (X.homOfLE hWg ≫ g.hom))
  have hθ' : (functionFieldMap W.ι).comp θ = functionFieldMap (X.homOfLE hWg ≫ g.hom) :=
    RingHom.ext fun s => ep.apply_symm_apply _
  refine ⟨θ, ?_⟩
  have hA : Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫
      W.fromSpecStalkOfMem (genericPoint X) hxW =
        W.toScheme.fromSpecStalk (genericPoint W.toScheme) := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      functionFieldMap_fromSpecStalk W.ι]
  have hm : h.fromFunctionField = g.domain.fromSpecStalkOfMem (genericPoint X)
      (genericPoint_mem_domain g) ≫ g.hom := by
    rw [← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]
    rfl
  have hW : W.fromSpecStalkOfMem (genericPoint X) hxW ≫ X.homOfLE hWg =
      g.domain.fromSpecStalkOfMem (genericPoint X) (genericPoint_mem_domain g) := by
    rw [← cancel_mono g.domain.ι]
    simp
  have : IsIso (CommRingCat.ofHom (functionFieldMap W.ι)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hι
  refine (cancel_epi (Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)))).1 ?_
  calc Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫
        Spec.map (CommRingCat.ofHom θ) ≫ Y.fromSpecStalk (genericPoint Y)
      = Spec.map (CommRingCat.ofHom (functionFieldMap (X.homOfLE hWg ≫ g.hom))) ≫
        Y.fromSpecStalk (genericPoint Y) := by
        rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hθ']
    _ = W.toScheme.fromSpecStalk (genericPoint W.toScheme) ≫ (X.homOfLE hWg ≫ g.hom) :=
        functionFieldMap_fromSpecStalk _
    _ = Spec.map (CommRingCat.ofHom (functionFieldMap W.ι)) ≫ h.fromFunctionField := by
        rw [hm, ← hW, ← hA]
        simp only [Category.assoc]

/-- From `ψ_* (single S 1) = single T 1` one reads off `ψ_* S = T`. -/
private theorem transformPrimeDivisor_eq_some_of_single {X Z : Scheme.{u}} {ψ : X.RationalMap Z}
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1) :
    Mori.RationalMap.transformPrimeDivisor ψ S = some T := by
  rcases h : Mori.RationalMap.transformPrimeDivisor ψ S with _ | T3
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_none h] at hT
    have := congrArg (fun F => F T) hT
    simp at this
  · rw [Mori.RationalMap.transformDivisor_single_of_eq_some h] at hT
    have := Finsupp.single_left_injective (one_ne_zero (α := ℝ)) hT
    rw [this]

/-- Under a birational contraction, the coefficient of `ψ_* E` along `T = ψ_* S` is that of `E`
along `S`. -/
private theorem transformDivisor_apply_of_eq_some {X Z U : Scheme.{u}} [IsIntegral X]
    [X.IsSeparated] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z] {π : X ⟶ U} {πZ : Z ⟶ U}
    {ψ : X.RationalMap Z} (hψ : BCHM.RationalMap.IsBirationalContractionOver π πZ ψ)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformPrimeDivisor ψ S = some T) {R : Type*} [AddCommMonoid R]
    (E : DivisorWithCoeffs R X) : Mori.RationalMap.transformDivisor ψ E T = E S := by
  obtain ⟨θ, hθ⟩ := exists_functionField_hom' hψ.isBirational
  obtain ⟨P, -, -, hPu⟩ := hψ.exists_transformPrimeDivisor_eq_some θ hθ T
  have hSP : S = P := hPu S hT
  exact MMP.Positivity.mapPrimeDivisors_apply_of_forall_eq hT
    (fun E' hE' => (hPu E' hE').trans hSP.symm) E

/-- Every `ℝ`-divisor on `X` with coefficient zero along `S` has a push-forward to the
`ℚ`-factorial model `Z` which has a restriction to `T = ψ_* S`. -/
private theorem exists_isRestriction_transformDivisor {X Z : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} {sZ : Z ⟶ Spec (.of ℂ)} [IsIntegral X] [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] {ψ : X.RationalMap Z}
    (hψ : BCHM.RationalMap.IsBirationalContractionOver sX sZ ψ) (hQ : Fourfold.IsQFactorial sZ)
    {S : Mori.PrimeDivisor X} {T : Mori.PrimeDivisor Z}
    (hTS : Mori.RationalMap.transformPrimeDivisor ψ S = some T)
    [IsLocallyNoetherian T.idealSheaf.subscheme] [IsNormal T.idealSheaf.subscheme]
    (E : RDivisor X) (hE : E.coeff S = 0) :
    ∃ G : RDivisor T.idealSheaf.subscheme,
      RDivisor.IsRestriction T.idealSheaf.subschemeι T (Mori.RationalMap.transformDivisor ψ E) G := by
  haveI hsX : IsSeparated sX := hψ.isGrothendieckProjective.isProper.toIsSeparated
  haveI : X.IsSeparated := ⟨by
    rw [show Limits.terminal.from X = sX ≫ Limits.terminal.from (Spec (.of ℂ)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  have hc : (Mori.RationalMap.transformDivisor ψ E).coeff T = 0 := by
    rw [DivisorWithCoeffs.coeff_apply, transformDivisor_apply_of_eq_some hψ hTS E]
    exact hE
  exact (RDivisor.existsUnique_isRestriction T.idealSheaf.subschemeι T
    T.idealSheaf.range_subschemeι _ (hQ.isCartierCombination _) hc).exists

/-- A finite real combination of restrictions is a restriction. -/
private theorem isRestriction_sum {X S : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    [IsLocallyNoetherian S] [IsNormal S] {j : S ⟶ X} {P : Mori.PrimeDivisor X} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (D : ι → RDivisor X) (G : ι → RDivisor S)
    (h : ∀ i ∈ s, RDivisor.IsRestriction j P (D i) (G i)) :
    RDivisor.IsRestriction j P (∑ i ∈ s, c i • D i) (∑ i ∈ s, c i • G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, fun _ => 0, fun _ => 0, fun _ => 0, fun i => i.elim0, fun i => i.elim0, by simp,
      fun i => i.elim0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have := (h a (Finset.mem_insert_self a s)).smul_add_smul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (c a) 1
    simpa using this

/-- The coefficients of a divisor are bounded by its sup norm. -/
private theorem abs_coeff_le_supNorm {X : Scheme.{u}} (v : RDivisor X) (P : Mori.PrimeDivisor X) :
    |v.coeff P| ≤ DivisorWithCoeffs.supNorm v := by
  unfold DivisorWithCoeffs.supNorm
  by_cases hP : P ∈ v.support
  · have h := Finset.le_sup (f := fun P => ‖v.coeff P‖₊) hP
    have h2 : ((‖v.coeff P‖₊ : NNReal) : ℝ) ≤
        ((v.support.sup fun P => ‖v.coeff P‖₊ : NNReal) : ℝ) := NNReal.coe_le_coe.mpr h
    simpa using h2
  · have : v.coeff P = 0 := by
      rw [DivisorWithCoeffs.coeff_apply]
      exact Finsupp.notMem_support_iff.mp hP
    rw [this]
    simp

/-- A divisor supported on a finite set is the combination of its prime components. -/
private theorem eq_sum_single {X : Scheme.{u}} (v : RDivisor X) (V : Finset (Mori.PrimeDivisor X))
    (hv : v.support ⊆ V) : v = ∑ P ∈ V, v P • (Finsupp.single P (1 : ℝ) : RDivisor X) := by
  have h := Finsupp.sum_of_support_subset v hv (fun P c => Finsupp.single P c) (fun _ _ => by simp)
  rw [Finsupp.sum_single] at h
  refine h.trans (Finset.sum_congr rfl fun P _ => ?_)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

end Aux

section Main

attribute [local instance] AlgebraicGeometry.PrimeDivisor.integral

/-- **Nefness in the limit.** Let `D` be a plt datum for the prime divisor `S`, the `ℝ`-divisor `B`
and the `ℚ`-divisor `A₀` on a smooth projective complex variety `X` of dimension `n + 1` with
canonical divisor `K`, and `i` a recurrent index of `D`. Let `B'` be supported on the components of
`B` and `t ≤ 1` with `‖B' - B‖ < D.α * t`, let `ψ : X ⤏ Z` be a log terminal model of
`K + S + D.A + B' + t • D.H` agreeing with `D.φ i` near `S`, and let `T = ψ_* S`, a normal prime
divisor of `Z`. Then every restriction of `ψ_*(K + S + D.A + B)` to `T` is nef. -/
@[mmp "lem_bnv_plt_nef_limit"]
public theorem isRelativelyNef_of_isRestriction_of_isRecurrent {X : Scheme.{0}}
    {sX : X ⟶ Spec (.of ℂ)} [IsSmoothVariety ℂ sX] [IsLocallyNoetherian X] [CompactSpace X]
    [IsNormal X] {n : ℕ} {K : Divisor X} {S : Mori.PrimeDivisor X} {B : RDivisor X}
    {A₀ : QDivisor X} (D : NonvanishingPltDatum sX n K S B A₀) {i : Fin D.l}
    (hi : D.IsRecurrent i) {B' : RDivisor X} {t : ℝ} (hB' : B'.support ⊆ B.support)
    (ht₁ : t ≤ 1) (hB'B : DivisorWithCoeffs.supNorm (B' - B) < D.α * t)
    {Z : Scheme.{0}} [IsLocallyNoetherian Z] [IsNormal Z] {sZ : Z ⟶ Spec (.of ℂ)}
    {ψ : X.RationalMap Z}
    (hψ : RationalMap.IsLogTerminalModel sX sZ sX sZ (n + 1) K
      (Finsupp.single S 1 + D.A.toRDivisor + B' + t • D.H.toRDivisor) ψ)
    [Nonempty (D.Y i)] [(D.φ i).IsDominant]
    (hagree : RationalMap.AgreesNear (D.φ i) ψ (Finsupp.single S (1 : ℝ)))
    {T : Mori.PrimeDivisor Z}
    (hT : Mori.RationalMap.transformDivisor ψ (Finsupp.single S (1 : ℝ)) = Finsupp.single T 1)
    [IsNormal T.idealSheaf.subscheme] {G : RDivisor T.idealSheaf.subscheme}
    (hG : haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
        LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
      RDivisor.IsRestriction T.idealSheaf.subschemeι T
        (Mori.RationalMap.transformDivisor ψ
          (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B)) G) :
    haveI : IsLocallyNoetherian T.idealSheaf.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
    haveI : QuasiCompact sZ := hψ.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
    IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ) G := by
  classical
  haveI hlnT : IsLocallyNoetherian T.idealSheaf.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian T.idealSheaf.subschemeι
  haveI hqcZ : QuasiCompact sZ := hψ.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
  show IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ) G
  have hG0 : RDivisor.IsRestriction T.idealSheaf.subschemeι T
      (Mori.RationalMap.transformDivisor ψ
        (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B)) G := hG
  haveI : IsIntegral X := inferInstance
  haveI : IsIntegral Z := hψ.isQuasiProjectiveVariety_target.toIsVariety.toIsIntegral
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace sZ
  haveI : LocallyOfFiniteType sZ :=
    hψ.isQuasiProjectiveVariety_target.toIsVariety.toLocallyOfFiniteType
  have hψb : BCHM.RationalMap.IsBirationalContractionOver sX sZ ψ :=
    hψ.isNegative.isBirationalContractionOver
  haveI : ψ.IsDominant := by
    obtain ⟨e, he⟩ := hψb.isBirational
    rw [← he]
    exact (Scheme.PartialMap.isDominant_toRationalMap_iff _).mpr e.isDominant_toPartialMap_hom
  haveI hsX : IsSeparated sX := hψb.isGrothendieckProjective.isProper.toIsSeparated
  haveI hsZ : IsSeparated sZ := hψb.isGrothendieckProjective_target.isProper.toIsSeparated
  haveI : X.IsSeparated := ⟨by
    rw [show Limits.terminal.from X = sX ≫ Limits.terminal.from (Spec (.of ℂ)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  haveI : Z.IsSeparated := ⟨by
    rw [show Limits.terminal.from Z = sZ ≫ Limits.terminal.from (Spec (.of ℂ)) from
      Limits.terminal.hom_ext _ _]
    infer_instance⟩
  have hQ : Fourfold.IsQFactorial sZ := hψ.isQFactorial_target
  have hTS := transformPrimeDivisor_eq_some_of_single hT
  haveI : IsIntegral T.idealSheaf.subscheme := inferInstance
  haveI : CompactSpace T.idealSheaf.subscheme :=
    T.idealSheaf.subschemeι.isClosedEmbedding.compactSpace
  set V : Finset (Mori.PrimeDivisor X) := B.support with hV
  have hVS : ∀ P ∈ V, P ≠ S := by
    rintro P hP rfl
    exact (Finsupp.mem_support_iff.mp hP) D.coeff_self
  have hGP : ∀ P ∈ V, ∃ GP : RDivisor T.idealSheaf.subscheme, RDivisor.IsRestriction
      T.idealSheaf.subschemeι T
      (Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ))) GP := by
    intro P hP
    refine exists_isRestriction_transformDivisor hψb hQ hTS _ ?_
    rw [DivisorWithCoeffs.coeff_apply, Finsupp.single_apply, if_neg (hVS P hP)]
  choose! GP hGP using hGP
  have hHS : D.H.toRDivisor.coeff S = 0 := by
    have hH'S : D.H'.coeff S = 0 := by
      by_contra h
      exact (D.ne_and_coeff_eq_zero_of_coeff_H' S h).1 rfl
    have h2 : D.H S = 0 := by
      rw [D.H_eq]
      simp [Divisor.toQDivisor, DivisorWithCoeffs.mapCoeffsAddMonoidHom,
        DivisorWithCoeffs.mapCoeffs, DivisorWithCoeffs.coeff_apply] at hH'S ⊢
      simp [hH'S]
    rw [DivisorWithCoeffs.coeff_apply]
    change ((D.H S : ℚ) : ℝ) = 0
    rw [h2]; simp
  obtain ⟨GH, hGH⟩ := exists_isRestriction_transformDivisor hψb hQ hTS D.H.toRDivisor hHS
  have hcartRes : ∀ {D' : RDivisor Z} {G' : RDivisor T.idealSheaf.subscheme},
      RDivisor.IsRestriction T.idealSheaf.subschemeι T D' G' → IsCartierCombination G' := by
    intro D' G' h
    obtain ⟨m, r, L, L', hLc, -, hD, hpb, hGe⟩ := h
    exact IsRCartierPullback.isCartierCombination_pullback ⟨m, r, L, L', hLc, hD, hpb, hGe⟩
  have hq : ∀ q : ℕ, ∃ (t₁ : ℝ) (v : RDivisor X), 0 < t₁ ∧ t₁ < 1 / ((q : ℝ) + 1) ∧
      v.support ⊆ V ∧ DivisorWithCoeffs.supNorm v < D.α * t₁ ∧
      IsRelativelyNef ℂ (T.idealSheaf.subschemeι ≫ sZ) (T.idealSheaf.subschemeι ≫ sZ)
        ((1 : ℝ) • ((1 : ℝ) • G + (1 : ℝ) • ∑ P ∈ V, v P • GP P) + t₁ • GH) := by
    intro q
    obtain ⟨B₁, t₁, hB₁, ht₁₁, hBB₁, htlt, Zq, hlnq, hnq, sZq, ψq, hψq, hNe, hdom, hagq⟩ :=
      hi (1 / ((q : ℝ) + 1)) (by positivity)
    haveI := hlnq
    haveI := hnq
    haveI := hNe
    haveI := hdom
    haveI : IsIntegral Zq := hψq.isQuasiProjectiveVariety_target.toIsVariety.toIsIntegral
    haveI : QuasiCompact sZq := hψq.isQuasiProjectiveVariety_target.toIsVariety.toQuasiCompact
    haveI : CompactSpace Zq := QuasiCompact.compactSpace_of_compactSpace sZq
    haveI : LocallyOfFiniteType sZq :=
      hψq.isQuasiProjectiveVariety_target.toIsVariety.toLocallyOfFiniteType
    have hψqb : BCHM.RationalMap.IsBirationalContractionOver sX sZq ψq :=
      hψq.isNegative.isBirationalContractionOver
    haveI : IsSeparated sZq := hψqb.isGrothendieckProjective_target.isProper.toIsSeparated
    haveI : Zq.IsSeparated := ⟨by
      rw [show Limits.terminal.from Zq = sZq ≫ Limits.terminal.from (Spec (.of ℂ)) from
        Limits.terminal.hom_ext _ _]
      infer_instance⟩
    have hYn := D.isNormalVariety i
    haveI : IsIntegral (D.Y i) := hYn.1.toIsIntegral
    haveI : IsNormal (D.Y i) := hYn.2
    haveI : LocallyOfFiniteType (D.sY i) := hYn.1.toLocallyOfFiniteType
    haveI : IsLocallyNoetherian (D.Y i) := LocallyOfFiniteType.isLocallyNoetherian (D.sY i)
    haveI : IsSeparated (D.sY i) :=
      (D.isBirationalContractionOver i).isGrothendieckProjective_target.isProper.toIsSeparated
    haveI : (D.Y i).IsSeparated := ⟨by
      rw [show Limits.terminal.from (D.Y i) =
        D.sY i ≫ Limits.terminal.from (Spec (.of ℂ)) from Limits.terminal.hom_ext _ _]
      infer_instance⟩
    have hag : BCHM.RationalMap.AgreesNear ψ ψq (Finsupp.single S (1 : ℝ)) :=
      BCHM.RationalMap.AgreesNear.symm_trans (D.isBirationalContractionOver i) hψb hψqb
        hagree hagq
    have hnefq : IsRelativelyNef ℂ sZq sZq (Mori.RationalMap.transformDivisor ψq
        (Divisor.toRDivisor K + (Finsupp.single S 1 + D.A.toRDivisor + B₁ +
          t₁ • D.H.toRDivisor))) := hψq.isRelativelyNef
    set v : RDivisor X := B₁ - B with hvdef
    have hvV : v.support ⊆ V := by
      intro P hP
      have h1 := Finsupp.support_sub hP
      rcases Finset.mem_union.mp h1 with h | h
      · exact hB₁ h
      · exact h
    have hEq : Divisor.toRDivisor K + (Finsupp.single S 1 + D.A.toRDivisor + B₁ +
          t₁ • D.H.toRDivisor) =
        (1 : ℝ) • ((1 : ℝ) • (Divisor.toRDivisor K + Finsupp.single S 1 + D.A.toRDivisor + B) +
          (1 : ℝ) • ∑ P ∈ V, v P • (Finsupp.single P (1 : ℝ) : RDivisor X)) +
          t₁ • D.H.toRDivisor := by
      rw [← eq_sum_single v V hvV, hvdef]
      simp only [one_smul]
      abel
    have hlin : ∀ (D₁ D₂ : RDivisor X) (a b : ℝ),
        Mori.RationalMap.transformDivisor ψ (a • D₁ + b • D₂) =
          a • Mori.RationalMap.transformDivisor ψ D₁ + b • Mori.RationalMap.transformDivisor ψ D₂ := by
      intro D₁ D₂ a b
      have h := map_add (Mori.RationalMap.transformDivisorₗ ℝ ψ) (a • D₁) (b • D₂)
      rw [map_smul, map_smul] at h
      simpa using h
    have hsum : Mori.RationalMap.transformDivisor ψ
        (∑ P ∈ V, v P • (Finsupp.single P (1 : ℝ) : RDivisor X)) =
        ∑ P ∈ V, v P • Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ)) := by
      have h := map_sum (Mori.RationalMap.transformDivisorₗ ℝ ψ)
        (fun P => v P • (Finsupp.single P (1 : ℝ) : RDivisor X)) V
      simp only [map_smul] at h
      simpa using h
    have hres : RDivisor.IsRestriction T.idealSheaf.subschemeι T
        (Mori.RationalMap.transformDivisor ψ (Divisor.toRDivisor K +
          (Finsupp.single S 1 + D.A.toRDivisor + B₁ + t₁ • D.H.toRDivisor)))
        ((1 : ℝ) • ((1 : ℝ) • G + (1 : ℝ) • ∑ P ∈ V, v P • GP P) + t₁ • GH) := by
      rw [hEq, hlin, hlin, hsum]
      exact ((hG0.smul_add_smul (isRestriction_sum V (fun P => v P)
        (fun P => Mori.RationalMap.transformDivisor ψ (Finsupp.single P (1 : ℝ))) GP hGP)
        1 1).smul_add_smul hGH 1 t₁)
    have hnef := isRelativelyNef_of_isRestriction_of_agreesNear hψb hψqb hψq.isQFactorial_target
      (Divisor.toRDivisor K + (Finsupp.single S 1 + D.A.toRDivisor + B₁ + t₁ • D.H.toRDivisor))
      hnefq hag hT hres
    have hvn0 : 0 ≤ DivisorWithCoeffs.supNorm v := by
      unfold DivisorWithCoeffs.supNorm
      exact NNReal.coe_nonneg _
    have ht0 : 0 < t₁ := by
      have : 0 < D.α * t₁ := lt_of_le_of_lt hvn0 hBB₁
      exact (mul_pos_iff_of_pos_left D.α_pos).mp this
    exact ⟨t₁, v, ht0, htlt, hvV, hBB₁, hnef⟩
  have hCartG : IsCartierCombination G := hcartRes hG0
  rw [isRelativelyNef_iff_hasIntersectionNumber]
  refine ⟨hCartG, fun C hC x hx => ?_⟩
  have hCP : ∀ P ∈ V, ∃ a : ℝ, HasIntersectionNumber
      (T.idealSheaf.subschemeι ≫ sZ) (GP P) C a := fun P hP =>
    (hcartRes (hGP P hP)).exists_hasIntersectionNumber C
  choose! a ha using hCP
  obtain ⟨b, hb⟩ := (hcartRes hGH).exists_hasIntersectionNumber C
  by_contra hx0
  rw [not_le] at hx0
  set M : ℝ := D.α * ∑ P ∈ V, |a P| + |b| with hM
  have hM0 : 0 ≤ M := by
    have := D.α_pos
    positivity
  obtain ⟨q, hq'⟩ := exists_nat_gt (M / -x)
  obtain ⟨t₁, v, ht0, htlt, hvV, hvn, hnef⟩ := hq q
  have hI1 := hasIntersectionNumber_sum V (fun P => v P) GP a (fun P hP => ha P hP) (C := C)
  have hI2 := hx.smul_add_smul hI1 1 1
  have hI3 := hI2.smul_add_smul hb 1 t₁
  have hnn := ((isRelativelyNef_iff_hasIntersectionNumber _).1 hnef).2 C hC _ hI3
  have hvP : ∀ P, |v P| ≤ D.α * t₁ := fun P => by
    have := abs_coeff_le_supNorm v P
    rw [DivisorWithCoeffs.coeff_apply] at this
    exact this.trans hvn.le
  have hterm : ∀ P ∈ V, v P * a P ≤ D.α * t₁ * |a P| := by
    intro P _
    have h1 : v P * a P ≤ |v P| * |a P| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 : |v P| * |a P| ≤ D.α * t₁ * |a P| :=
      mul_le_mul_of_nonneg_right (hvP P) (abs_nonneg _)
    linarith
  have hsum : ∑ P ∈ V, v P * a P ≤ D.α * t₁ * ∑ P ∈ V, |a P| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have htb : t₁ * b ≤ t₁ * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) ht0.le
  have hxq : M < (q + 1 : ℝ) * -x := by
    have hnx : 0 < -x := by linarith
    have := (div_lt_iff₀ hnx).mp hq'
    nlinarith
  have htM : t₁ * M ≤ (1 / ((q : ℝ) + 1)) * M := by
    exact mul_le_mul_of_nonneg_right htlt.le hM0
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have h5 : (1 / ((q : ℝ) + 1)) * M < -x := by
    rw [one_div, inv_mul_eq_div, div_lt_iff₀ hq1]
    linarith
  have h6 : t₁ * M = D.α * t₁ * ∑ P ∈ V, |a P| + t₁ * |b| := by
    rw [hM]; ring
  simp only [one_mul, one_smul] at hnn
  linarith

end Main

end MMP.BCHM.NonvanishingPltDatum
