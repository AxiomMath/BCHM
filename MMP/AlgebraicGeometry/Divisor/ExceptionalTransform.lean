module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Intersection.PullbackCurveDegree
public import MMP.AlgebraicGeometry.Intersection.RCartierCurveDegree
public import MMP.AlgebraicGeometry.Morphisms.ProjectiveFieldExtension
public import MMP.AlgebraicGeometry.Divisor.Negativity.NegativityLemma
public import MMP.Combinatorics.WeightedGraph.ChainDeterminant
public import MMP.AlgebraicGeometry.Singularities.DiscrepancyLocal
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.Resolution.Surface.NegativeDefinite.SurfaceMatrix
public import MMP.AlgebraicGeometry.Singularities.SncDiscrepancy

/-!
Helpers of card `lem_bqp_exceptional_contracted`, copied by the card engine from its accepted proof file.
They rest on nothing open. Generated, and not edited while `lem_bqp_exceptional_contracted` is a card.
-/

@[expose] public section

namespace Helpers_lem_bqp_exceptional_contracted

universe u

open CategoryTheory AlgebraicGeometry
open MMP.Mori MMP.Flips
variable {k : Type u} [Field k] {X Y Y' : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)} {sY' : Y' ⟶ Spec (.of k)} [IsLocallyNoetherian X] [IsNormal X] [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY] [IsLocallyNoetherian Y'] [IsNormal Y']





section Aux

/-- The difference of two `ℝ`-Cartier divisors is `ℝ`-Cartier. -/
theorem isCartierCombination_sub' {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X]
    {D D' : RDivisor X} (h : IsCartierCombination D) (h' : IsCartierCombination D') :
    IsCartierCombination (D - D') := by
  obtain ⟨m, r, L, hL, rfl⟩ := h
  obtain ⟨m', r', L', hL', rfl⟩ := h'
  refine ⟨m + m', Fin.append r (fun j => -r' j), Fin.append L L',
    Fin.addCases (fun j => by simpa using hL j) (fun j => by simpa using hL' j), ?_⟩
  simp [Fin.sum_univ_add, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The restriction to an open subscheme is additive. -/
theorem restrictOpen_sub' {Z : Scheme.{u}} (V : Z.Opens) (D D' : RDivisor Z) :
    DivisorWithCoeffs.restrictOpen V (D - D') =
      DivisorWithCoeffs.restrictOpen V D - DivisorWithCoeffs.restrictOpen V D' := by
  ext P
  simp [DivisorWithCoeffs.coeff_apply]
  rfl

/-- The restriction of a Cartier divisor to a dense open is its pull-back along the inclusion. -/
theorem isPullback_restrictOpen {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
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
theorem isRCartierPullback_restrictOpen {Z : Scheme.{u}} [IsIntegral Z]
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
theorem isCartierCombination_of_isRCartierPullback' {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian Y] [IsNormal Y]
    {f : Y ⟶ X} {D : RDivisor X} {G : RDivisor Y} (h : IsRCartierPullback f D G) :
    IsCartierCombination D ∧ IsCartierCombination G := by
  obtain ⟨m, r, L, L', hL, hD, hpb, hG⟩ := h
  exact ⟨⟨m, r, L, hL, by simpa only [toRDivisor_eq_mapCoeffs] using hD⟩,
    ⟨m, r, L', fun j => Divisor.IsPullback.isCartier (hpb j).2 (hL j),
      by simpa only [toRDivisor_eq_mapCoeffs] using hG⟩⟩

theorem withBot_add_two_le_iff {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ} (h : d + c = n) :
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

theorem exists_nat_topologicalKrullDim {k : Type u} [Field k] {X : Scheme.{u}}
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

theorem isExceptional_iff_two_le_coheight' {k : Type u} [Field k] {X : Scheme.{u}}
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
theorem isExceptionalPrimeDivisor_iff_two_le_coheight {k : Type u} [Field k]
    {X Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX) {f : Z ⟶ X}
    [IsProper f] (hZ : IsNormalVariety k (f ≫ sX)) (hf : IsBirationalMorphism f)
    (E : MMP.Mori.PrimeDivisor Z) :
    IsExceptionalPrimeDivisor sX f E ↔ 2 ≤ Order.coheight (f E.genericPoint) := by
  haveI : IsIntegral X := hX.1.toIsIntegral
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : QuasiCompact sX := hX.1.toQuasiCompact
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  obtain ⟨n, hn⟩ := exists_nat_topologicalKrullDim sX
  constructor
  · rintro ⟨hY, hf', hp, hexc⟩
    exact (isExceptional_iff_two_le_coheight' hn
      (ProperDivisorOver.mk ⟨Z, f, hY, hf', E⟩ hp)).mp hexc
  · intro h
    exact ⟨hZ, hf, inferInstance, (isExceptional_iff_two_le_coheight' hn
      (ProperDivisorOver.mk ⟨Z, f, hZ, hf, E⟩ inferInstance)).mpr h⟩

/-- The coheight of a point of an open subscheme is that of its image. -/
theorem coheight_openι {Z : Scheme.{u}} (V : Z.Opens) (x : V.toScheme) :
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
theorem exists_transformDivisor_apply_eq_of_not_isExceptionalPrimeDivisor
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
theorem transformPrimeDivisor_eq_none_of_isExceptionalPrimeDivisor' {k : Type u}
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



end Aux

end Helpers_lem_bqp_exceptional_contracted
