module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Pair.LogPair
public import MMP.AlgebraicGeometry.Morphisms.GrothendieckProjective
public import MMP.AlgebraicGeometry.Variety.QuasiProjective
public import MMP.AlgebraicGeometry.MMP.MinimalModel.WeakLcModel
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Intersection.PullbackCurveDegree
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveFieldExtension
public import MMP.AlgebraicGeometry.Divisor.Negativity.NegativityLemma
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant
public import MMP.AlgebraicGeometry.Divisor.Birational.ExceptionalNumericallyTrivial
public import MMP.AlgebraicGeometry.Intersection.CurveDegreeBridge
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackComp
public import MMP.AlgebraicGeometry.Divisor.RCartierPullbackLinear
public import MMP.AlgebraicGeometry.Divisor.Birational.PushforwardCommonResolution
public import MMP.AlgebraicGeometry.Morphisms.Birational.CommonResolutionOver
public import MMP.AlgebraicGeometry.Singularities.RCartierPullbackPushforward
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyLocal
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.SurfaceMatrix
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy

/-!
# A weak log canonical model contracts the divisors of positive discrepancy

Let `X̄` be a normal quasi-projective variety, `X ⊆ X̄` an open subset, `g : Ȳ ⟶ X̄` a projective
birational morphism from a normal variety and `Ȳ_X = g⁻¹(X)`. Let `(X, Δ)` be a log pair and
`(Ȳ, Γ)` a log canonical pair with `g_* K_Ȳ = K_X̄`, such that on `Ȳ_X`
`(K_Ȳ + Γ)|_{Ȳ_X} = g^*(K_X + Δ) + F` with `F ≥ 0` supported exactly on the prime divisors of
`Ȳ_X` exceptional over `X`. If `φ : Ȳ ⤏ Ỹ` is a weak log canonical model of `K_Ȳ + Γ` over `X̄`,
then `φ` contracts every prime divisor `P` of `Ȳ` which meets `Ȳ_X` and is exceptional over `X̄`:
`φ_* P = 0`.

## Main results

* `BCHM.RationalMap.IsWeakLogCanonicalModel.transformPrimeDivisor_eq_none_of_isExceptional`:
  a weak log canonical model of `K_Ȳ + Γ` over `X̄` contracts the prime divisors of `Ȳ` meeting
  `g⁻¹(X)` and exceptional over `X̄`.

## Implementation notes

In Lean the varieties `X̄`, `Ȳ`, `Ỹ` are `X`, `Y`, `Y'`, and the open subset of `X̄` is
`U : X.Opens`, with structure morphism `U.ι ≫ sX`; `Ȳ_X` is `g ⁻¹ᵁ U`, with the restriction
`g ∣_ U : g ⁻¹ᵁ U ⟶ U` of `g`. Restriction of divisors to an open subscheme is
`Mori.DivisorWithCoeffs.restrictOpen`.

The canonical divisor `K_Ȳ` is the divisor `K` of the weak log canonical model, whose data include
that `(Ȳ, Γ)` is log canonical with canonical divisor `K` (hence that `Ȳ` is a normal variety). The
condition `g_* K_Ȳ = K_X̄` fixes `K_X̄`, and `K_X` is its restriction to `U`; so `K_X` is written
`(g_* K)|_U`, with `g_*` the birational transform `Mori.RationalMap.transformDivisor`.

The pull-back `g^*(K_X + Δ)` is an `ℝ`-divisor `G` on `g ⁻¹ᵁ U` with
`Flips.IsRCartierPullback (g ∣_ U) (K_X + Δ) G`; this datum contains the `ℝ`-Cartier
presentation of `K_X + Δ`. That the support of `F` is the union of the prime divisors of
`g ⁻¹ᵁ U` exceptional over `U` means that a coefficient of `F` is nonzero exactly at those
prime divisors (`Flips.IsExceptionalPrimeDivisor`).

The conclusion `φ_* P = 0` is `transformPrimeDivisor φ P = none`; it gives
`transformDivisor φ (Finsupp.single P r) = 0` for every coefficient ring by
`Mori.RationalMap.transformDivisor_single_of_eq_none`.

The base field `k` is arbitrary, whereas Birkar, Cascini, Hacon and McKernan work over `ℂ`.

## References

* C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*, J. Amer. Math. Soc. 23 (2010), 405–468.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.BCHM.RationalMap

open MMP.Mori MMP.Flips

section Aux

/-- The difference of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
private theorem isCartierCombination_sub' {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : RDivisor X} (h : IsCartierCombination D) (h' : IsCartierCombination D') :
    IsCartierCombination (D - D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r (fun j => -r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The restriction to an open subscheme is additive. -/
private theorem restrictOpen_sub' {Z : Scheme.{u}} (V : Z.Opens) (D D' : RDivisor Z) :
    DivisorWithCoeffs.restrictOpen V (D - D') =
      DivisorWithCoeffs.restrictOpen V D - DivisorWithCoeffs.restrictOpen V D' := by
  ext P
  simp [DivisorWithCoeffs.coeff_apply]
  rfl

/-- The restriction of a Cartier divisor to a dense open is its pull-back along the inclusion. -/
private theorem isPullback_restrictOpen {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    [IsNormal Z] [CompactSpace Z] (V : Z.Opens) [Nonempty V] [IsIntegral V]
    [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V]
    [IsDominant V.ι] {N : Divisor Z} (hN : N.IsCartier) :
    N.IsPullback V.ι (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant V.ι N)
      (N.restrictOpen V) := by
  obtain ⟨N', hN'⟩ := hN.exists_isPullback (f := V.ι)
    (MMP.Fourfold.map_componentGenericPoint_notMem_supp_of_isDominant V.ι N)
  have hiso : ∀ P : MMP.Mori.PrimeDivisor V, IsIso (V.ι.stalkMap P.genericPoint) := fun P =>
    inferInstanceAs <| IsIso (V.ι.toLRSHom.stalkMap P.genericPoint)
  have : N' = N.restrictOpen V := by
    ext P
    change N'.coeff P = (N.restrictOpen V).coeff P
    rw [DivisorWithCoeffs.coeff_restrictOpen]
    exact MMP.Positivity.coeff_eq_of_isPullback P _
      (OpenWeilRestriction.genericPoint_primeDivisorMap V.ι P).symm hN hN'
  exact this ▸ hN'

/-- Restricting an `ℝ`-Cartier divisor to a dense open is pulling it back along the inclusion. -/
private theorem isRCartierPullback_restrictOpen {Z : Scheme.{u}} [IsIntegral Z]
    [IsLocallyNoetherian Z] [IsNormal Z] [CompactSpace Z] (V : Z.Opens) [Nonempty V]
    [IsIntegral V] [IsLocallyNoetherian V] [IsNormal V] [CompactSpace V] [IsDominant V.ι]
    {D : RDivisor Z} (hD : IsCartierCombination D) :
    IsRCartierPullback V.ι D (DivisorWithCoeffs.restrictOpen V D) := by
  obtain ⟨m, r, L, hL, hD'⟩ := hD
  have hD'' : D = ∑ j, r j • Divisor.toRDivisor (L j) := by
    simpa only [toRDivisor_eq_mapCoeffs] using hD'
  refine ⟨m, r, L, fun j => (L j).restrictOpen V, hL, hD'',
    fun j => ⟨_, isPullback_restrictOpen V (hL j)⟩, ?_⟩
  ext P
  change (DivisorWithCoeffs.restrictOpen V D).coeff P =
    (∑ j, r j • Divisor.toRDivisor ((L j).restrictOpen V)).coeff P
  rw [DivisorWithCoeffs.coeff_restrictOpen, hD'']
  simp only [DivisorWithCoeffs.coeff_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rfl

/-- The two halves of an `ℝ`-Cartier pull-back are combinations of Cartier divisors. -/
private theorem isCartierCombination_of_isRCartierPullback' {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination D ∧ IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := h
  exact ⟨⟨m, r, L, hL, by simpa only [toRDivisor_eq_mapCoeffs] using hD⟩,
    ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j),
      by simpa only [toRDivisor_eq_mapCoeffs] using hG⟩⟩

private theorem withBot_add_two_le_iff {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ} (h : d + c = n) :
    d + 2 ≤ n ↔ 2 ≤ c := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe d =>
    rw [← WithBot.coe_add] at h
    have h := WithBot.coe_injective h
    obtain ⟨hd, hc⟩ : d ≠ ⊤ ∧ c ≠ ⊤ := by
      rw [← not_or, ← ENat.add_eq_top, h]; exact ENat.natCast_ne_top n
    lift d to ℕ using hd
    lift c to ℕ using hc
    rw [show (n : WithBot ℕ∞) = ((n : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_ofNat,
      ← WithBot.coe_add, WithBot.coe_le_coe]
    norm_cast at h ⊢
    omega

private theorem exists_nat_topologicalKrullDim {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType sX] [CompactSpace X] :
    ∃ n : ℕ, topologicalKrullDim X = n := by
  have h1 := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX
  induction hd : topologicalKrullDim X using WithBot.recBotCoe with
  | bot =>
    exact ((Order.krullDim_eq_bot_iff.mp hd).false
      (TopologicalSpace.IrreducibleCloseds.closureSingleton (genericPoint X))).elim
  | coe d =>
    lift d to ℕ using fun h => h1 (by rw [hd, h]; rfl)
    exact ⟨d, rfl⟩

private theorem isExceptional_iff_two_le_coheight' {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} [IsIntegral X] [LocallyOfFiniteType sX] {n : ℕ}
    (hn : topologicalKrullDim X = n) (D : ProperDivisorOver k sX) :
    D.IsExceptional ↔ 2 ≤ Order.coheight (D.f D.E.genericPoint) := by
  unfold ProperDivisorOver.IsExceptional
  rw [D.center_eq_toDivisorOver_center, D.toDivisorOver.center_eq_closure_genericPoint, hn]
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX
    (D.f D.E.genericPoint)
  rw [hn] at h
  exact withBot_add_two_le_iff h

/-- A prime divisor of `Z` is exceptional over a normal variety `X` exactly when its generic
point maps to a point of coheight at least two. -/
private theorem isExceptionalPrimeDivisor_iff_two_le_coheight {k : Type u} [Field k]
    {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Z ⟶ X}
    [IsProper f] (hZ : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : MMP.Mori.PrimeDivisor Z) :
    IsExceptionalPrimeDivisor sX f E ↔ 2 ≤ Order.coheight (f E.genericPoint) := by
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  obtain ⟨n, hn⟩ := exists_nat_topologicalKrullDim sX
  refine ⟨?_, fun h => ⟨hZ, hf, inferInstance, (isExceptional_iff_two_le_coheight' hn
    (ProperDivisorOver.mk ⟨Z, f, hZ, hf, E⟩ inferInstance)).mpr h⟩⟩
  rintro ⟨hY, hf', hp, hexc⟩
  exact (isExceptional_iff_two_le_coheight' hn
    (ProperDivisorOver.mk ⟨Z, f, hY, hf', E⟩ hp)).mp hexc

/-- The coheight of a point of an open subscheme is that of its image. -/
private theorem coheight_openι {Z : Scheme.{u}} (V : Z.Opens) (x : V.toScheme) :
    Order.coheight (V.ι x) = Order.coheight x := by
  have h1 := ringKrullDim_stalk_eq_coheight (V.ι x)
  have h2 := ringKrullDim_stalk_eq_coheight x
  have hiso : IsIso (V.ι.stalkMap x) := inferInstanceAs <| IsIso (V.ι.toLRSHom.stalkMap x)
  have h3 : ringKrullDim (V.toScheme.presheaf.stalk x) =
      ringKrullDim (Z.presheaf.stalk (V.ι x)) :=
    (ringKrullDim_eq_of_ringEquiv (asIso (V.ι.stalkMap x)).commRingCatIsoToRingEquiv).symm
  rw [h1, h2] at h3
  exact_mod_cast h3.symm

/-- A prime divisor `E` of `W` that is not exceptional over `Y` lies over a prime divisor `P` of
`Y`, `q` is a local isomorphism at its generic point, and the coefficient of `P` in a push-forward
`q_* D` is the coefficient of `E` in `D`. -/
private theorem exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
    {k : Type u} [Field k] {W Y : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] [IsNormal W]
    [IsLocallyNoetherian Y] [IsNormal Y] {sY : Y ⟶ Spec (.of k)} (hY : IsNormalVariety k sY)
    (q : W ⟶ Y) (hW : IsNormalVariety k (q ≫ sY)) [IsProper q] (hqb : IsBirationalMorphism q)
    (E : MMP.Mori.PrimeDivisor W) (hE : ¬ IsExceptionalPrimeDivisor sY q E) :
    ∃ P : MMP.Mori.PrimeDivisor Y, q E.genericPoint = P.genericPoint ∧
      IsIso (q.stalkMap E.genericPoint) ∧
      ∀ D : RDivisor W, MMP.Mori.RationalMap.transformDivisor q.toRationalMap D P = D E := by
  haveI : IsIntegral Y := hY.1.toIsIntegral
  haveI : LocallyOfFiniteType sY := hY.1.toLocallyOfFiniteType
  haveI : IsSeparated sY := hY.1.toIsSeparated
  haveI : IsSeparated q := IsSeparated.of_comp q sY
  haveI : IsDominant q := hqb.isDominant
  set DE : ProperDivisorOver k sY := ProperDivisorOver.mk ⟨W, q, hW, hqb, E⟩ inferInstance
  have hnot : ¬ DE.IsExceptional := fun h => hE ⟨hW, hqb, inferInstance, h⟩
  have hc : ¬ 2 ≤ codimension DE.toDivisorOver.center := by
    intro h2
    refine hnot ?_
    rw [MMP.Positivity.DivisorOver.codimension_center] at h2
    unfold ProperDivisorOver.IsExceptional
    rw [ProperDivisorOver.center_eq_toDivisorOver_center,
      DivisorOver.center_eq_closure_genericPoint]
    have hd := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sY
      (DE.toDivisorOver.f DE.toDivisorOver.E.genericPoint)
    rw [← hd]
    gcongr
    rw [← WithBot.coe_ofNat]
    exact WithBot.coe_le_coe.mpr h2
  rw [MMP.Positivity.DivisorOver.two_le_codimension_center_iff hY] at hc
  simp only [not_forall, not_not] at hc
  obtain ⟨P, hv⟩ := hc
  have hEP : q E.genericPoint = P.genericPoint :=
    MMP.Positivity.DivisorOver.map_genericPoint_eq_of_valuation_eq hY.1 hv
  obtain ⟨E', hE'P, hiso', htr⟩ :=
    MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply hY hW hqb P
  have hbij := hqb.functionFieldMap_bijective
  have := P.isDiscreteValuationRing_localRing
  have : ValuationRing (Y.presheaf.stalk (q E.genericPoint)) := by rw [hEP]; infer_instance
  have : ValuationRing (Y.presheaf.stalk (q E'.genericPoint)) := by rw [hE'P]; infer_instance
  have hiso := MMP.Positivity.isIso_stalkMap_of_valuationRing q hbij E.genericPoint
  have hEE' : E'.genericPoint = E.genericPoint :=
    MMP.Positivity.eq_of_isIso_stalkMap q hbij (hEP.trans hE'P.symm)
  have hEE : E' = E := AlgebraicGeometry.PrimeDivisor.genericPoint_injective hEE'
  subst hEE
  exact ⟨P, hEP, hiso, htr⟩

/-- A prime divisor of `X'` exceptional over `X` has no transform under `g`. -/
private theorem transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor' {k : Type u}
    [Field k] {X X' : Scheme.{u}} (sX : X ⟶ Spec (.of k)) (hX : IsNormalVariety k sX)
    [IsReduced X'] (g : X' ⟶ X) {P : MMP.Mori.PrimeDivisor X'}
    (hP : IsExceptionalPrimeDivisor sX g P) :
    RationalMap.transformPrimeDivisor (X := X') g.toRationalMap P = none := by
  have := hX.1.toIsIntegral
  have := hX.1.toLocallyOfFiniteType
  have : IsSeparated sX := hX.1.toIsSeparated
  have : IsSeparated (X ↘ Limits.terminal Scheme) := by
    rw [show (X ↘ Limits.terminal Scheme) = sX ≫ (Spec (.of k) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  rcases h : RationalMap.transformPrimeDivisor (X := X') g.toRationalMap P with _ | Q
  · rfl
  exfalso
  have hgQ := (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff g P Q).mp h
  obtain ⟨hY, hf, hp, hexc⟩ := hP
  unfold ProperDivisorOver.IsExceptional at hexc
  rw [ProperDivisorOver.center_eq_toDivisorOver_center,
    DivisorOver.center_eq_closure_genericPoint] at hexc
  change topologicalKrullDim (closure {g P.genericPoint} : Set X) + 2 ≤ _ at hexc
  have hdim := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sX (g P.genericPoint)
  have hn := Stacks.Chow.topologicalKrullDim_closure_singleton_eq k sX (g P.genericPoint)
  rw [hgQ, Q.coheight_genericPoint] at hdim
  rw [hgQ] at hexc hn
  rw [← hdim, hn] at hexc
  generalize (Stacks.Chow.relativeDimension _ _ _).toNat = m at hexc
  push_cast at hexc
  have := Nat.cast_le.mp (WithBot.coe_le_coe.mp hexc)
  simp only at this
  omega

/-- Nefness pulls back along a morphism that carries the contracted curves to contracted curves. -/
private theorem isRelativelyNef_of_isRCartierPullback_of_contracted {k : Type u} [Field k]
    {B Z S T : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {sZ : Z ⟶ Spec (.of k)}
    [IsSeparated sB] [LocallyOfFiniteType sB] [QuasiCompact sB] [IsLocallyNoetherian B]
    [IsNormal B] [QuasiCompact sZ] [IsIntegral Z] [IsLocallyNoetherian Z] [IsNormal Z]
    [CompactSpace Z] (f : Z ⟶ B) (hf : f ≫ sB = sZ) (s : Z ⟶ T) (πB : B ⟶ S)
    (hcon : ∀ C : ProperCurve sZ, C.IsContractedBy s → ∀ Γ : ProperCurve sB,
      Γ.point = f C.point → Γ.IsContractedBy πB)
    {D' : RDivisor B} (hnef : IsRelativelyNef k sB πB D') {M : RDivisor Z}
    (hM : IsRCartierPullback f D' M) : IsRelativelyNef k sZ s M := by
  classical
  haveI : CompactSpace B := QuasiCompact.compactSpace_of_compactSpace sB
  obtain ⟨m, r, L₀, L₁, hL₀, hDeq, hpb, hMeq⟩ := hM
  choose hB hLp using hpb
  have hL₁c : ∀ j, (L₁ j).IsCartier := fun j => by
    rw [← (hLp j).pullback_eq (hL₀ j)]
    exact (hL₀ j).isCartier_pullback f (hB j)
  refine ⟨m, r, L₁, hL₁c, hMeq, ?_⟩
  intro C hC x hx
  obtain ⟨hLc, d, -, hd, hxs⟩ := hx
  have hdeg : ∀ j, (d j : ℤ) =
      (L₁ j).degreeOn k sZ C.ι C.dim_le (hLc j) := fun j =>
    (isCartierIntersectionNumber_iff_eq_degreeOn C _ (hLc j) (d j)).1 (hd j)
  by_cases hc : IsProperCurve sB (f C.point)
  · obtain ⟨Γ, hΓ⟩ : ∃ Γ : ProperCurve sB, Γ.point = f C.point := ⟨⟨_, hc⟩, rfl⟩
    have hq1 : ∀ i : Fin m, d i = (residueFieldDegree f C.point : ℤ) *
        (L₀ i).degreeOn k sB Γ.ι Γ.dim_le (hL₀ i) := by
      intro i
      rw [hdeg]
      exact (hLp i).degreeOn_eq_residueFieldDegree_mul hf (hL₀ i) _ C hΓ
    have hΓc : Γ.IsContractedBy πB := hcon C hC Γ hΓ
    have h1 : IsRIntersectionNumber k sB D' r L₀ Γ
        (∑ i, r i * ((L₀ i).degreeOn k sB Γ.ι Γ.dim_le (hL₀ i) : ℝ)) :=
      ⟨hL₀, fun i => (L₀ i).degreeOn k sB Γ.ι Γ.dim_le (hL₀ i), hDeq,
        fun i => (isCartierIntersectionNumber_iff_eq_degreeOn Γ _ (hL₀ i) _).2 rfl, rfl⟩
    obtain ⟨m'', r'', L'', hL'', hD'', hnn⟩ := hnef
    have h2 : IsRIntersectionNumber k sB D' r'' L'' Γ
        (∑ j, r'' j * ((L'' j).degreeOn k sB Γ.ι Γ.dim_le (hL'' j) : ℝ)) :=
      ⟨hL'', fun j => (L'' j).degreeOn k sB Γ.ι Γ.dim_le (hL'' j), hD'',
        fun j => (isCartierIntersectionNumber_iff_eq_degreeOn Γ _ (hL'' j) _).2 rfl, rfl⟩
    have h3 := (IsRIntersectionNumber.eq_and_linear k sB Γ).1 _ r L₀ r'' L'' _ _ h1 h2
    have h4 := hnn Γ hΓc _ h2
    rw [← h3] at h4
    have h5 : x = (residueFieldDegree f C.point : ℝ) *
        ∑ i, r i * ((L₀ i).degreeOn k sB Γ.ι Γ.dim_le (hL₀ i) : ℝ) := by
      rw [hxs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hq1 i]
      push_cast
      ring
    rw [h5]
    exact mul_nonneg (Nat.cast_nonneg _) h4
  · have : ∀ i : Fin m, d i = 0 := by
      intro i
      rw [hdeg]
      exact (hLp i).degreeOn_eq_zero_of_not_isProperCurve hf (hL₀ i) _ C hc
    simp [hxs, this]

/-- **The coefficient comparison on the resolution.** On a common resolution `(W, p, q)`, with
`p^*D₀ - q^*D' ≥ 0` and `D₀|_V = G + F` over `V ⟶ U`, the negativity lemma over `U` shows that
`p^*D₀ - q^*D' ≥ p^*F` on `p⁻¹ V`; in particular the coefficient of `F` at a prime divisor of `V`
is bounded by that of `p^*D₀ - q^*D'` at the prime divisor of `W` over it. -/
private theorem core_coeff_le {k : Type u} [Field k] {X Y Y' W : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sY' : Y' ⟶ Spec (.of k)}
    [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y]
    [IsLocallyNoetherian Y'] [IsNormal Y'] [QuasiCompact sY'] [IsLocallyNoetherian W]
    [IsNormal W]
    (hX : IsNormalVariety k sX) (hY : IsNormalVariety k sY) (hY' : IsNormalVariety k sY')
    (U : X.Opens) [Nonempty U] (V : Y.Opens) [Nonempty V] {g : Y ⟶ X} (hgs : g ≫ sX = sY)
    (gU : V.toScheme ⟶ U.toScheme) (hgU : gU ≫ U.ι = V.ι ≫ g) [IsProper gU]
    (hgUb : IsBirationalMorphism gU)
    {πY' : Y' ⟶ X} {p : W ⟶ Y} {q : W ⟶ Y'} [IsProper p] [IsProper q]
    (hW : IsNormalVariety k (p ≫ sY)) (hpb : IsBirationalMorphism p)
    (hqb : IsBirationalMorphism q) (hqs : q ≫ sY' = p ≫ sY) (hcomm : p ≫ g = q ≫ πY')
    [Nonempty (p ⁻¹ᵁ V)]
    {L : RDivisor U.toScheme} {G F : RDivisor V.toScheme}
    (hG : IsRCartierPullback gU L G)
    (hFsupp : ∀ Q : MMP.Mori.PrimeDivisor V.toScheme, F.coeff Q ≠ 0 →
      IsExceptionalPrimeDivisor (U.ι ≫ sX) gU Q)
    {D₀ : RDivisor Y} (hKΓ : DivisorWithCoeffs.restrictOpen V D₀ = G + F)
    {pD qD' : RDivisor W} {D' : RDivisor Y'}
    (hpD : IsRCartierPullback p D₀ pD) (hqD' : IsRCartierPullback q D' qD')
    (hnef : IsRelativelyNef k sY' πY' D') (hE0 : 0 ≤ pD - qD')
    (E : MMP.Mori.PrimeDivisor W) (PX : MMP.Mori.PrimeDivisor V.toScheme)
    (hEP : p E.genericPoint = V.ι PX.genericPoint) :
    F.coeff PX ≤ (pD - qD').coeff E := by
  classical
  haveI : IsIntegral W := hW.1.toIsIntegral
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : QuasiCompact sY := hY.1.toQuasiCompact
  haveI : QuasiCompact (p ≫ sY) := hW.1.toQuasiCompact
  haveI : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace sY
  haveI : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace (p ≫ sY)
  haveI : IsIntegral Y' := hY'.1.toIsIntegral
  haveI : IsSeparated sY' := hY'.1.toIsSeparated
  haveI : LocallyOfFiniteType sY' := hY'.1.toLocallyOfFiniteType
  set S : W.Opens := p ⁻¹ᵁ V with hSdef
  have hVv : IsNormalVariety k (V.ι ≫ sY) := hY.restrictOpen V
  have hSv : IsNormalVariety k (S.ι ≫ p ≫ sY) := hW.restrictOpen S
  have hUv : IsNormalVariety k (U.ι ≫ sX) := hX.restrictOpen U
  haveI : IsDominant V.ι := Opens.isDominant_ι (V.isOpen.dense ⟨_, (Classical.arbitrary V).2⟩)
  haveI : IsDominant S.ι := Opens.isDominant_ι (S.isOpen.dense ⟨_, (Classical.arbitrary S).2⟩)
  haveI : QuasiCompact (V.ι ≫ sY) := hVv.1.toQuasiCompact
  haveI : QuasiCompact (S.ι ≫ p ≫ sY) := hSv.1.toQuasiCompact
  haveI : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (V.ι ≫ sY)
  haveI : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace (S.ι ≫ p ≫ sY)
  haveI : IsDominant p := hpb.isDominant
  haveI : IsDominant q := hqb.isDominant
  haveI : IsDominant gU := hgUb.isDominant
  have hpXb : IsBirationalMorphism (p ∣_ V) := isBirationalMorphism_morphismRestrict hpb V
  have hsb : IsBirationalMorphism ((p ∣_ V) ≫ gU) := isBirationalMorphism_comp hpXb hgUb
  haveI : IsDominant (p ∣_ V) := hpXb.isDominant
  have hpXs : (p ∣_ V) ≫ V.ι ≫ sY = S.ι ≫ p ≫ sY := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc]
  have hgUs : gU ≫ U.ι ≫ sX = V.ι ≫ sY := by
    rw [← Category.assoc, hgU, Category.assoc, hgs]
  have hsU : ((p ∣_ V) ≫ gU) ≫ U.ι ≫ sX = S.ι ≫ p ≫ sY := by
    rw [Category.assoc, hgUs, hpXs]
  have hsU' : ((p ∣_ V) ≫ gU) ≫ U.ι = S.ι ≫ p ≫ g := by
    rw [Category.assoc, hgU, ← Category.assoc, morphismRestrict_ι, Category.assoc]
  obtain ⟨hLcc, hGcc⟩ := isCartierCombination_of_isRCartierPullback' hG
  obtain ⟨hD₀cc, hpDcc⟩ := isCartierCombination_of_isRCartierPullback' hpD
  obtain ⟨hD'cc, hqD'cc⟩ := isCartierCombination_of_isRCartierPullback' hqD'
  have hres : IsRCartierPullback V.ι D₀ (DivisorWithCoeffs.restrictOpen V D₀) :=
    isRCartierPullback_restrictOpen V hD₀cc
  have hFcc : IsCartierCombination F := by
    have : F = DivisorWithCoeffs.restrictOpen V D₀ - G := by rw [hKΓ]; abel
    rw [this]
    exact isCartierCombination_sub' (isCartierCombination_of_isRCartierPullback' hres).2 hGcc
  obtain ⟨Gp, hGp, -⟩ := existsUnique_isRCartierPullback (p ∣_ V) hGcc
  obtain ⟨Fp, hFp, -⟩ := existsUnique_isRCartierPullback (p ∣_ V) hFcc
  have hLp : IsRCartierPullback ((p ∣_ V) ≫ gU) L Gp :=
    (IsRCartierPullback.comp_iff hG).mpr hGp
  have hpDres : IsRCartierPullback S.ι pD (DivisorWithCoeffs.restrictOpen S pD) :=
    isRCartierPullback_restrictOpen S hpDcc
  have hqDres : IsRCartierPullback S.ι qD' (DivisorWithCoeffs.restrictOpen S qD') :=
    isRCartierPullback_restrictOpen S hqD'cc
  have hsplit : DivisorWithCoeffs.restrictOpen S pD = Gp + Fp := by
    have h1 : IsRCartierPullback (S.ι ≫ p) D₀ (DivisorWithCoeffs.restrictOpen S pD) :=
      (IsRCartierPullback.comp_iff hpD).mpr hpDres
    have h2 : IsRCartierPullback (p ∣_ V) (G + F) (Gp + Fp) := by
      simpa using IsRCartierPullback.smul_add_smul hGp hFp 1 1
    rw [← hKΓ] at h2
    have h3 : IsRCartierPullback ((p ∣_ V) ≫ V.ι) D₀ (Gp + Fp) :=
      (IsRCartierPullback.comp_iff hres).mpr h2
    rw [morphismRestrict_ι] at h3
    exact IsRCartierPullback.eq (S.ι ≫ p) h1 h3
  have hMcc := (isCartierCombination_of_isRCartierPullback' hqDres).2
  have hFpcc := (isCartierCombination_of_isRCartierPullback' hFp).2
  have hGpcc := (isCartierCombination_of_isRCartierPullback' hGp).2
  have hEcc : IsCartierCombination (DivisorWithCoeffs.restrictOpen S (pD - qD')) :=
    (isCartierCombination_of_isRCartierPullback'
      (isRCartierPullback_restrictOpen S (isCartierCombination_sub' hpDcc hqD'cc))).2
  have hBcc : IsCartierCombination
      (DivisorWithCoeffs.restrictOpen S (pD - qD') - Fp) := isCartierCombination_sub' hEcc hFpcc
  have hMBeq : DivisorWithCoeffs.restrictOpen S qD' +
      (DivisorWithCoeffs.restrictOpen S (pD - qD') - Fp) = Gp := by
    rw [restrictOpen_sub', hsplit]
    abel
  have hMnef : IsRelativelyNef k (S.ι ≫ p ≫ sY) ((p ∣_ V) ≫ gU)
      (DivisorWithCoeffs.restrictOpen S qD') := by
    have hM' : IsRCartierPullback (S.ι ≫ q) D' (DivisorWithCoeffs.restrictOpen S qD') :=
      (IsRCartierPullback.comp_iff hqD').mpr hqDres
    refine isRelativelyNef_of_isRCartierPullback_of_contracted (sB := sY')
      (sZ := S.ι ≫ p ≫ sY) (S.ι ≫ q) (by rw [Category.assoc, hqs]) ((p ∣_ V) ≫ gU) πY' ?_
      hnef hM'
    intro C hC Γ hΓ y hy
    have hΓ' : Γ.point = q (S.ι C.point) := hΓ
    haveI : IsSeparated (p ≫ sY) := hW.1.toIsSeparated
    haveI : IsProper (C.ι ≫ S.ι) := by
      have : IsProper ((C.ι ≫ S.ι) ≫ p ≫ sY) := by rw [Category.assoc]; infer_instance
      exact IsProper.of_comp (C.ι ≫ S.ι) (p ≫ sY)
    have hrange : Set.range (C.ι ≫ S.ι) = S.ι '' closure {C.point} := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
      congr 1
      change Set.range (Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure ({C.point} : Set S))).subschemeι = _
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal,
        TopologicalSpace.Closeds.coe_closure]
    have hcl : closure ({S.ι C.point} : Set W) ⊆ S.ι '' closure {C.point} := by
      rw [← hrange]
      refine closure_minimal ?_ (C.ι ≫ S.ι).isClosedMap.isClosed_range
      rw [Set.singleton_subset_iff, hrange]
      exact ⟨C.point, subset_closure rfl, rfl⟩
    have hsub : closure ({q (S.ι C.point)} : Set Y') ⊆ q '' closure {S.ι C.point} :=
      closure_minimal (Set.singleton_subset_iff.2 ⟨S.ι C.point, subset_closure rfl, rfl⟩)
        (q.isClosedMap _ isClosed_closure)
    rw [hΓ'] at hy ⊢
    obtain ⟨w, hw, rfl⟩ := hsub hy
    obtain ⟨x, hx, rfl⟩ := hcl hw
    have key : ∀ z : S.toScheme, πY' (q (S.ι z)) = U.ι (((p ∣_ V) ≫ gU) z) := fun z => by
      calc πY' (q (S.ι z)) = (S.ι ≫ q ≫ πY') z := rfl
        _ = (S.ι ≫ p ≫ g) z := by rw [hcomm]
        _ = (((p ∣_ V) ≫ gU) ≫ U.ι) z := by rw [hsU']
        _ = U.ι (((p ∣_ V) ≫ gU) z) := rfl
    rw [key, key, hC x hx]
  have hBG : ∀ Q : MMP.Mori.PrimeDivisor S.toScheme,
      ¬ IsExceptionalPrimeDivisor (U.ι ≫ sX) ((p ∣_ V) ≫ gU) Q →
        0 ≤ (DivisorWithCoeffs.restrictOpen S (pD - qD') - Fp).coeff Q := by
    intro Q hQ
    have hSv' : IsNormalVariety k (((p ∣_ V) ≫ gU) ≫ U.ι ≫ sX) := by rw [hsU]; exact hSv
    obtain ⟨R, hQR, -, -⟩ := exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
      hUv ((p ∣_ V) ≫ gU) hSv' hsb Q hQ
    have hVv' : IsNormalVariety k (gU ≫ U.ι ≫ sX) := by rw [hgUs]; exact hVv
    obtain ⟨P1, hP1R, -, -⟩ :=
      MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0} hUv hVv' hgUb R
    have hbijG := hgUb.functionFieldMap_bijective
    have hDVR := R.isDiscreteValuationRing_localRing
    have hz : gU ((p ∣_ V) Q.genericPoint) = R.genericPoint := hQR
    haveI : ValuationRing (U.toScheme.presheaf.stalk (gU P1.genericPoint)) := by
      rw [hP1R]; infer_instance
    haveI : ValuationRing (U.toScheme.presheaf.stalk (gU ((p ∣_ V) Q.genericPoint))) := by
      rw [hz]; infer_instance
    haveI : IsIso (gU.stalkMap P1.genericPoint) :=
      MMP.Positivity.isIso_stalkMap_of_valuationRing gU hbijG _
    haveI : IsIso (gU.stalkMap ((p ∣_ V) Q.genericPoint)) :=
      MMP.Positivity.isIso_stalkMap_of_valuationRing gU hbijG _
    haveI : IsSeparated (gU ≫ U.ι ≫ sX) := hVv'.1.toIsSeparated
    haveI : IsSeparated gU := IsSeparated.of_comp gU (U.ι ≫ sX)
    have hpz : (p ∣_ V) Q.genericPoint = P1.genericPoint :=
      (MMP.Positivity.eq_of_isIso_stalkMap gU hbijG (x₁ := P1.genericPoint)
        (x₂ := (p ∣_ V) Q.genericPoint) (hz.trans hP1R.symm)).symm
    haveI : ValuationRing (V.toScheme.presheaf.stalk ((p ∣_ V) Q.genericPoint)) := by
      have := P1.isDiscreteValuationRing_localRing
      rw [hpz]; infer_instance
    haveI : IsIso ((p ∣_ V).stalkMap Q.genericPoint) :=
      MMP.Positivity.isIso_stalkMap_of_valuationRing (p ∣_ V) hpXb.functionFieldMap_bijective _
    have hFP1 : F.coeff P1 = 0 := by
      by_contra hne
      have hexc := hFsupp P1 hne
      have hcoh := (isExceptionalPrimeDivisor_iff_two_le_coheight hUv hVv' hgUb P1).mp hexc
      rw [hP1R, R.coheight_genericPoint] at hcoh
      norm_num at hcoh
    have hFpQ : Fp.coeff Q = 0 := by
      rw [MMP.Fourfold.coeff_eq_of_isRCartierPullback Q P1 hpz hFp]; exact hFP1
    have h0 : 0 ≤ (DivisorWithCoeffs.restrictOpen S (pD - qD')).coeff Q := by
      rw [DivisorWithCoeffs.coeff_restrictOpen]; exact hE0 _
    have : (DivisorWithCoeffs.restrictOpen S (pD - qD') - Fp).coeff Q =
        (DivisorWithCoeffs.restrictOpen S (pD - qD')).coeff Q - Fp.coeff Q := by
      simp [DivisorWithCoeffs.coeff_apply]
    rw [this, hFpQ]
    linarith
  have hnum : IsNumericallyEquivalentOver k (S.ι ≫ p ≫ sY) ((p ∣_ V) ≫ gU) Gp
      (DivisorWithCoeffs.restrictOpen S qD' +
        (DivisorWithCoeffs.restrictOpen S (pD - qD') - Fp)) := by
    rw [hMBeq]
    exact ⟨hGpcc, hGpcc, fun C _ _ r₁ L₁ x₁ _ r₂ L₂ x₂ e₁ e₂ =>
      (IsRIntersectionNumber.eq_and_linear k (S.ι ≫ p ≫ sY) C).1 Gp r₁ L₁ r₂ L₂ x₁ x₂ e₁ e₂⟩
  have hBeff := isEffective_of_isNumericallyEquivalentOver_pullback k (U.ι ≫ sX)
    (S.ι ≫ p ≫ sY) hUv hSv ((p ∣_ V) ≫ gU) hsU hsb hLcc hLp hMcc hMnef hBcc hBG hnum
  have hηE : E.genericPoint ∈ S := by
    change p E.genericPoint ∈ V
    rw [hEP]
    change V.ι PX.genericPoint ∈ (V : Set Y)
    rw [← Scheme.Opens.range_ι]
    exact Set.mem_range_self _
  obtain ⟨EX, hEX⟩ := MMP.Threefold.Resolution.exists_primeDivisorMap_eq S E hηE
  have hηEX : E.genericPoint = S.ι EX.genericPoint := by
    rw [← hEX]; exact OpenWeilRestriction.genericPoint_primeDivisorMap S.ι EX
  have heq : (p ∣_ V) EX.genericPoint = PX.genericPoint := by
    apply V.ι.isOpenEmbedding.injective
    rw [← hEP, hηEX]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (by rw [morphismRestrict_ι]; rfl)
  haveI : ValuationRing (V.toScheme.presheaf.stalk ((p ∣_ V) EX.genericPoint)) := by
    have := PX.isDiscreteValuationRing_localRing
    rw [heq]; infer_instance
  haveI : IsIso ((p ∣_ V).stalkMap EX.genericPoint) :=
    MMP.Positivity.isIso_stalkMap_of_valuationRing (p ∣_ V) hpXb.functionFieldMap_bijective _
  have hFcoeff : Fp.coeff EX = F.coeff PX :=
    MMP.Fourfold.coeff_eq_of_isRCartierPullback EX PX heq hFp
  have hB := hBeff EX
  have hB' : (DivisorWithCoeffs.restrictOpen S (pD - qD') - Fp).coeff EX =
      (pD - qD').coeff E - Fp.coeff EX := by
    have : (DivisorWithCoeffs.restrictOpen S (pD - qD') - Fp).coeff EX =
        (DivisorWithCoeffs.restrictOpen S (pD - qD')).coeff EX - Fp.coeff EX := by
      simp [DivisorWithCoeffs.coeff_apply]
    rw [this, DivisorWithCoeffs.coeff_restrictOpen, hEX]
  rw [hB', hFcoeff] at hB
  linarith

end Aux

variable {k : Type u} [Field k] {X Y Y' : Scheme.{u}}
  {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sY' : Y' ⟶ Spec (.of k)}
  [IsLocallyNoetherian X] [IsNormal X]
  [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
  [IsLocallyNoetherian Y'] [IsNormal Y']

/-- Let `X` be a normal quasi-projective variety, `U ⊆ X` open, `g : Y ⟶ X` a projective
birational morphism, `(U, Δ)` a log pair and `K` a canonical divisor of `Y` such that
`(K + Γ)|_{g⁻¹ U} = (g ∣_ U)^*((g_* K)|_U + Δ) + F` with `F ≥ 0` supported exactly on the prime
divisors of `g⁻¹ U` exceptional over `U`. If `φ : Y ⤏ Y'` is a weak log canonical model of
`K + Γ` over `X`, then `φ_* P = 0` for every prime divisor `P` of `Y` meeting `g⁻¹ U` and
exceptional over `X`. -/
@[mmp "lem_bqp_exceptional_contracted"]
public theorem IsWeakLogCanonicalModel.transformPrimeDivisor_eq_none_of_isExceptional
    (hX : Mori.IsQuasiProjectiveVariety k sX) (U : X.Opens)
    {g : Y ⟶ X} (hgs : g ≫ sX = sY) (hgp : IsGrothendieckProjective g)
    (hgb : IsBirationalMorphism g)
    {Δ : RDivisor U.toScheme} (hΔ : IsLogPair (U.ι ≫ sX) Δ)
    {n : ℕ} {K : Divisor Y} {Γ : RDivisor Y}
    {G F : RDivisor (g ⁻¹ᵁ U).toScheme}
    (hG : IsRCartierPullback (g ∣_ U)
      (DivisorWithCoeffs.restrictOpen U
        (Mori.RationalMap.transformDivisor g.toRationalMap (Divisor.toRDivisor K)) + Δ) G)
    (hF : 0 ≤ F)
    (hFsupp : ∀ Q : Mori.PrimeDivisor (g ⁻¹ᵁ U).toScheme,
      F.coeff Q ≠ 0 ↔ IsExceptionalPrimeDivisor (U.ι ≫ sX) (g ∣_ U) Q)
    (hKΓ : DivisorWithCoeffs.restrictOpen (g ⁻¹ᵁ U) (Divisor.toRDivisor K + Γ) = G + F)
    {πY' : Y' ⟶ X} {φ : Y.RationalMap Y'}
    (hφ : IsWeakLogCanonicalModel sY sY' g πY' n K Γ φ)
    {P : Mori.PrimeDivisor Y} (hPU : (P.support ∩ (g ⁻¹ᵁ U : Set Y)).Nonempty)
    (hPexc : IsExceptionalPrimeDivisor sX g P) :
    Mori.RationalMap.transformPrimeDivisor φ P = none := by
  classical
  have hYv : IsNormalVariety k sY := hφ.isLogCanonical.1.isNormalVariety
  have hY'q := (isQuasiProjectiveVariety_iff k sY').1 hφ.isQuasiProjectiveVariety_target
  have hY'v : IsNormalVariety k sY' := ⟨hY'q.1, inferInstance⟩
  have hXv : IsNormalVariety k sX := ⟨((isQuasiProjectiveVariety_iff k sX).1 hX).1, inferInstance⟩
  haveI : QuasiCompact sY' := hY'v.1.toQuasiCompact
  haveI : IsProper g := hgp.isProper
  obtain ⟨hbc, W, p, q, hres, hWlN, hWN, pD, qD', hpD, hqD', hE0, hEexc⟩ := hφ.isNonPositive
  haveI := hWlN
  haveI := hWN
  haveI : IsProper p := hres.isGrothendieckProjective_fst.isProper
  haveI : IsProper q := hres.isGrothendieckProjective_snd.isProper
  haveI : IsIntegral W := hres.isNormalVariety.1.toIsIntegral
  haveI : IsSeparated (Y ↘ Limits.terminal Scheme) := by
    haveI := hYv.1.toIsSeparated
    rw [show (Y ↘ Limits.terminal Scheme) = sY ≫ (Spec (.of k) ↘ Limits.terminal Scheme) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  haveI : X.IsSeparated := by
    haveI := hXv.1.toIsSeparated
    refine ⟨?_⟩
    rw [show (Limits.terminal.from X) = sX ≫ (Limits.terminal.from (Spec (.of k))) from
      Limits.terminal.hom_ext _ _]
    infer_instance
  have hnef : IsRelativelyNef k sY' πY'
      (Mori.RationalMap.transformDivisor φ (Divisor.toRDivisor K + Γ)) := hφ.isRelativelyNef
  have hcomm : p ≫ g = q ≫ πY' := hres.comp_eq_comp_of_isOver hbc.isOver
  have hqs : q ≫ sY' = p ≫ sY := hres.comp_eq_comp
  obtain ⟨x, hxP, hxU⟩ := hPU
  haveI : Nonempty (g ⁻¹ᵁ U) := ⟨⟨x, hxU⟩⟩
  haveI : Nonempty U := ⟨⟨g x, hxU⟩⟩
  have hηP : P.genericPoint ∈ (g ⁻¹ᵁ U) := (P.genericPoint_mem_iff _).mpr ⟨x, hxP, hxU⟩
  obtain ⟨PX, hPX⟩ := MMP.Threefold.Resolution.exists_primeDivisorMap_eq (g ⁻¹ᵁ U) P hηP
  have hηPX : P.genericPoint = (g ⁻¹ᵁ U).ι PX.genericPoint := by
    rw [← hPX]; exact OpenWeilRestriction.genericPoint_primeDivisorMap _ PX
  obtain ⟨E, hEP, -, -⟩ := MMP.Positivity.exists_isIso_stalkMap_forall_transformDivisor_apply.{u, 0}
    hYv hres.isNormalVariety hres.isBirationalMorphism_fst P
  haveI : Nonempty (p ⁻¹ᵁ g ⁻¹ᵁ U) :=
    ⟨⟨E.genericPoint, by change p E.genericPoint ∈ g ⁻¹ᵁ U; rw [hEP]; exact hηP⟩⟩
  have hEPX : p E.genericPoint = (g ⁻¹ᵁ U).ι PX.genericPoint := hEP.trans hηPX
  have hle := core_coeff_le hXv hYv hY'v U (g ⁻¹ᵁ U) hgs (g ∣_ U) (morphismRestrict_ι g U)
    (isBirationalMorphism_morphismRestrict hgb U) hres.isNormalVariety
    hres.isBirationalMorphism_fst hres.isBirationalMorphism_snd hqs hcomm hG
    (fun Q hQ => (hFsupp Q).mp hQ) hKΓ hpD hqD' hnef hE0 E PX hEPX
  have hexcPX : IsExceptionalPrimeDivisor (U.ι ≫ sX) (g ∣_ U) PX := by
    have hgY : IsNormalVariety k (g ≫ sX) := by rw [hgs]; exact hYv
    have h1 := (isExceptionalPrimeDivisor_iff_two_le_coheight hXv hgY hgb P).mp hPexc
    have hUv : IsNormalVariety k (U.ι ≫ sX) := hXv.restrictOpen U
    have hVv' : IsNormalVariety k ((g ∣_ U) ≫ U.ι ≫ sX) := by
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hgs]
      exact hYv.restrictOpen (g ⁻¹ᵁ U)
    rw [isExceptionalPrimeDivisor_iff_two_le_coheight hUv hVv'
      (isBirationalMorphism_morphismRestrict hgb U)]
    have hpt : U.ι ((g ∣_ U) PX.genericPoint) = g P.genericPoint := by
      rw [hηPX, ← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rw [← coheight_openι U, hpt]
    exact h1
  have hne : F.coeff PX ≠ 0 := (hFsupp PX).mpr hexcPX
  have hpos : 0 < F.coeff PX := lt_of_le_of_ne (hF PX) (Ne.symm hne)
  have hexE : IsExceptionalPrimeDivisor sY' q E :=
    hEexc E (ne_of_gt (lt_of_lt_of_le hpos hle))
  have hnone : Mori.RationalMap.transformPrimeDivisor (X := W) q.toRationalMap E = none :=
    transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor' sY' hY'v q hexE
  have hsome : Mori.RationalMap.transformPrimeDivisor (X := W) p.toRationalMap E = some P :=
    (MMP.Positivity.transformPrimeDivisor_toRationalMap_eq_some_iff p E P).mpr hEP
  have h1 := Mori.IsCommonResolution.transformDivisor_snd_eq hYv hY'v hbc hres
    (Finsupp.single E (1 : ℝ))
  rw [Mori.RationalMap.transformDivisor_single_of_eq_none hnone,
    Mori.RationalMap.transformDivisor_single_of_eq_some hsome] at h1
  rcases hφP : Mori.RationalMap.transformPrimeDivisor φ P with _ | Q0
  · rfl
  · exfalso
    rw [Mori.RationalMap.transformDivisor_single_of_eq_some hφP] at h1
    exact (Finsupp.single_ne_zero.mpr one_ne_zero) h1.symm

end MMP.BCHM.RationalMap
