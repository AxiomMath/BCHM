module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Singularities.PairClasses
public import MMP.AlgebraicGeometry.Singularities.Basic
public import MMP.AlgebraicGeometry.Variety.SmoothVarietyConstructions
public import MMP.AlgebraicGeometry.MMP.Flip.LogFlipSequenceQFactorial
public import MMP.AlgebraicGeometry.Singularities.TerminalThreefoldEchoFinite
public import MMP.AlgebraicGeometry.MMP.Abundance.FiniteRepresentationGeneration
public import MMP.AlgebraicGeometry.Singularities.KltSmallerBoundary
public import MMP.AlgebraicGeometry.Morphisms.Smooth.RegularParameters
public import MMP.AlgebraicGeometry.MMP.Fourfold.GoodModelFixedParts
public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.Singularities.Slc.NodeResidueForm
public import MMP.AlgebraicGeometry.MMP.Threefold.Canonical
public import MMP.AlgebraicGeometry.Resolution.OrderReduction.RegularStalkComponents

/-!
# A point of multiplicity larger than the dimension is not klt

Let `X` be a smooth variety of dimension `n ≥ 1` over a field of characteristic zero, `D ≥ 0` an
`ℝ`-divisor on `X` and `x ∈ X` a closed point with `mult_x D > n`. Then for every open subset
`X° ∋ x` the pair `(X°, D|_{X°})` is not Kawamata log terminal.

For `n = 1` the point `x` is a prime divisor of `X°` with coefficient `mult_x D > 1` in `D`, so
its log discrepancy `1 - mult_x D` is negative. For `n ≥ 2` one replaces `D` by a `ℚ`-divisor
`D_ℚ ≤ D` with `mult_x D_ℚ > n`; the exceptional divisor `E` of the blow-up of `X°` at `x` has
discrepancy `a(E, X°, D_ℚ) = n - 1 - mult_x D_ℚ < -1`, and discrepancies decrease as the boundary
grows, so `a(E, X°, D) < -1`.

## Main results

* `not_isKawamataLogTerminal_restrictOpen_of_lt_multiplicityAt`: if `mult_x D > n`, then
  `(X°, D|_{X°})` is not klt in dimension `n` with respect to any divisor `K` of `X°`.

## Implementation notes

The variety is a scheme `X` with a smooth structure morphism `sX : X ⟶ Spec k`
(`AlgebraicGeometry.IsSmoothVariety`) over a field `k` of characteristic zero. The open subset
`X°` is `U : X.Opens`, a variety through `U.ι ≫ sX`, and `D|_{X°}` is
`DivisorWithCoeffs.restrictOpen`. The multiplicity `mult_x D = ∑ dᵢ mult_x Pᵢ` is
`DivisorWithCoeffs.multiplicityAt`. Klt is `IsKawamataLogTerminal`, relative to an explicit
canonical divisor; "not klt" says that no divisor `K` of `U` makes `(U, D|_U)` klt.

The hypotheses `dim X = n` and `n ≥ 1` are not assumed. The klt predicate for dimension `n`
contains that `K` is a canonical divisor of dimension `n`, hence that `dim U = n`; and
`mult_x D > n ≥ 0` forces `D ≠ 0`, so `X` has a prime divisor and positive dimension.

## References

* C. Birkar, P. Cascini, C. D. Hacon, J. McKernan, *Existence of minimal models for varieties
  of log general type*, J. Amer. Math. Soc. 23 (2010), 405–468.
-/

open CategoryTheory AlgebraicGeometry

namespace MMP.BCHM

open MMP.Mori MMP.Flips

universe u

open TopologicalSpace in
/-- The coheight of a closed point of a variety is its dimension. -/
private theorem coheight_eq_of_isClosed {k : Type u} [Field k] {V : Scheme.{u}}
    {sV : V ⟶ Spec (.of k)} [IsIntegral V] [LocallyOfFiniteType sV] {n : ℕ}
    (hn : topologicalKrullDim V = n) {x : V} (hx : IsClosed ({x} : Set V)) :
    Order.coheight x = n := by
  have h := topologicalKrullDim_closure_singleton_add_coheight sV x
  rw [hx.closure_eq, hn] at h
  have h0 : topologicalKrullDim ({x} : Set V) = 0 := by
    haveI : Subsingleton ({x} : Set V) := Set.subsingleton_singleton.coe_sort
    haveI : DiscreteTopology ({x} : Set V) := Subsingleton.discreteTopology
    haveI : Nonempty (IrreducibleCloseds ({x} : Set V)) :=
      ⟨⟨{⟨x, rfl⟩}, isIrreducible_singleton, isClosed_discrete _⟩⟩
    exact le_antisymm (topologicalKrullDim_zero_of_discreteTopology _) Order.krullDim_nonneg
  rw [h0, zero_add] at h
  exact_mod_cast h

/-- A nonnegative real finitely supported function with `n < ∑ mₚ dₚ` is bounded below, in this
weighted sum, by a nonnegative rational finitely supported function `q ≤ d`. -/
private theorem exists_rat_finsupp_le_of_lt_sum {α : Type*} (d : α →₀ ℝ) (hd : ∀ P, 0 ≤ d P)
    (m : α → ℕ) (n : ℕ) (h : (n : ℝ) < d.sum fun P r => m P • r) :
    ∃ q : α →₀ ℚ, (∀ P, 0 ≤ q P) ∧ (∀ P, (q P : ℝ) ≤ d P) ∧
      (n : ℚ) < q.sum fun P r => m P • r := by
  classical
  set T : ℝ := d.sum fun P r => m P • r with hT
  set S : ℝ := ∑ P ∈ d.support, (m P : ℝ) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun P _ => Nat.cast_nonneg _
  set ε : ℝ := (T - n) / (S + 1) with hε
  have hε0 : 0 < ε := div_pos (sub_pos.2 h) (by linarith)
  have hex : ∀ P, ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ d P ∧ d P - ε ≤ q := by
    intro P
    rcases (hd P).eq_or_lt with h0 | hpos
    · exact ⟨0, le_rfl, by simp [← h0], by simp [← h0]; linarith⟩
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max 0 (d P - ε) < d P from
        max_lt hpos (by linarith))
      exact ⟨q, by exact_mod_cast (le_max_left _ _).trans hq1.le,
        hq2.le, by linarith [le_max_right 0 (d P - ε)]⟩
  choose q hq0 hqle hqge using hex
  have hsupp : ∀ P, q P ≠ 0 → P ∈ d.support := by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    have h1 : (q P : ℝ) ≤ 0 := h0 ▸ hqle P
    have h2 : (0 : ℝ) ≤ q P := by exact_mod_cast hq0 P
    exact_mod_cast le_antisymm h1 h2
  refine ⟨Finsupp.onFinset d.support q hsupp, hq0, hqle, ?_⟩
  rw [Finsupp.onFinset_sum _ (fun _ => smul_zero _)]
  have hsum : T - ε * S ≤ ∑ P ∈ d.support, (m P : ℝ) * q P := by
    have : T = ∑ P ∈ d.support, (m P : ℝ) * d P := by
      rw [hT, Finsupp.sum]
      exact Finset.sum_congr rfl fun P _ => by rw [nsmul_eq_mul]
    rw [this, hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun P _ => by
      have := hqge P
      have hm : (0 : ℝ) ≤ m P := Nat.cast_nonneg _
      nlinarith
  have hε' : ε * (S + 1) = T - n := by
    rw [hε]; field_simp
  have : (n : ℝ) < ∑ P ∈ d.support, (m P : ℝ) * q P := by nlinarith
  have h2 : ((n : ℚ) : ℝ) < ((∑ P ∈ d.support, (m P • q P : ℚ) : ℚ) : ℝ) := by
    push_cast
    simpa [nsmul_eq_mul] using this
  exact_mod_cast h2

open IsLocalRing in
/-- For a ring isomorphism `e : R → S` of local rings, `e(I) ⊆ 𝔪_S ^ k` if and only if
`I ⊆ 𝔪_R ^ k`. -/
private theorem map_le_pow_maximalIdeal_iff {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R →+* S) (he : Function.Bijective e) (I : Ideal R)
    (k : ℕ) : I.map e ≤ maximalIdeal S ^ k ↔ I ≤ maximalIdeal R ^ k := by
  have hm : (maximalIdeal R).map e = maximalIdeal S :=
    IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv (RingEquiv.ofBijective e he))
  rw [← hm, ← Ideal.map_pow]
  refine ⟨fun h ↦ ?_, Ideal.map_mono⟩
  have := Ideal.comap_mono (f := e) h
  rwa [Ideal.comap_map_of_bijective e he, Ideal.comap_map_of_bijective e he] at this

/-- The multiplicity of a prime divisor of an open subscheme at a point is that of its closure. -/
private theorem multiplicityAt_primeDivisorMap {V X : Scheme.{u}} (j : V ⟶ X)
    [IsOpenImmersion j] (E' : MMP.Mori.PrimeDivisor V) (v : V) :
    E'.multiplicityAt v =
      MMP.Mori.PrimeDivisor.multiplicityAt (OpenWeilRestriction.primeDivisorMap j E') (j v) := by
  unfold PrimeDivisor.multiplicityAt
  simp only [Scheme.IdealSheafData.stalkIdeal_eq_stalk]
  rw [← MMP.Threefold.Mori.OpenRestriction.idealSheaf_comap_primeDivisorMap j E',
    MMP.Threefold.Mori.OpenRestriction.stalk_comap_eq_map]
  have : IsIso (j.stalkMap v) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹_›).2 v
  have hbij := ConcreteCategory.bijective_of_isIso (j.stalkMap v)
  refine iSup_congr fun k => iSup_congr_Prop ?_ fun _ => rfl
  exact map_le_pow_maximalIdeal_iff (j.stalkMap v).hom hbij _ k

/-- The multiplicity of the restriction of a divisor to an open subscheme. -/
private theorem multiplicityAt_restrictOpen {R : Type*} [AddCommMonoid R] {X : Scheme.{u}}
    (U : X.Opens) (Δ : DivisorWithCoeffs R X) (y : U) :
    (Δ.restrictOpen U).multiplicityAt y = Δ.multiplicityAt (U.ι y) := by
  classical
  unfold DivisorWithCoeffs.multiplicityAt
  rw [Finsupp.sum, Finsupp.sum]
  refine Finset.sum_bij_ne_zero (fun W _ _ => OpenWeilRestriction.primeDivisorMap U.ι W)
    (fun W hW _ => ?_) (fun W₁ _ _ W₂ _ _ h => OpenWeilRestriction.primeDivisorMap_injective _ h)
    (fun P hP hne => ?_) (fun W _ _ => ?_)
  · simpa [DivisorWithCoeffs.restrictOpen, Finsupp.mem_support_iff] using hW
  · have hmem : U.ι y ∈ P.support := by
      by_contra h
      rw [PrimeDivisor.multiplicityAt_eq_zero_of_notMem P h] at hne
      simp at hne
    obtain ⟨W, rfl⟩ :=
      MMP.Threefold.Mori.OpenRestriction.exists_primeDivisorMap_eq_of_mem_support U.ι P y hmem
    refine ⟨W, ?_, ?_, rfl⟩
    · simpa [DivisorWithCoeffs.restrictOpen, Finsupp.mem_support_iff] using hP
    · rwa [multiplicityAt_primeDivisorMap U.ι W y, DivisorWithCoeffs.restrictOpen,
        Finsupp.comapDomain_apply]
  · rw [multiplicityAt_primeDivisorMap U.ι W y, DivisorWithCoeffs.restrictOpen,
      Finsupp.comapDomain_apply]

/-- If `m(K + B)` is Cartier for some `m > 0`, then `K + B` is an `ℝ`-combination of Cartier
divisors. -/
private theorem isCartierCombination_toRDivisor_add {X : Scheme.{u}} [IsLocallyNoetherian X]
    [IsNormal X] {K : Divisor X} {B : QDivisor X} (h : (Divisor.toQDivisor K + B).IsQCartier) :
    IsCartierCombination (Divisor.toRDivisor K + QDivisor.toRDivisor B) := by
  obtain ⟨m, hm, M, hM, hMc⟩ := h.exists_pos
  refine ⟨1, fun _ => 1 / (m : ℝ), fun _ => M, fun _ => hMc, ?_⟩
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine DivisorWithCoeffs.ext' fun Γ => ?_
  have := congrArg (fun G : QDivisor X => G.coeff Γ) hM
  simp only [Divisor.coeff_toQDivisor, smul_add, natCast_zsmul, DivisorWithCoeffs.coeff_add,
    DivisorWithCoeffs.coeff_smul, nsmul_eq_mul] at this
  have h' : (M.coeff Γ : ℚ) = m * (K.coeff Γ + B.coeff Γ) := by linear_combination this
  have h'' : (M.coeff Γ : ℝ) = m * (K.coeff Γ + B.coeff Γ) := by exact_mod_cast h'
  simp only [← MMP.Flips.toRDivisor_eq_mapCoeffs]
  rw [MMP.Flips.coeff_sum_smul_toRDivisor, Fin.sum_univ_one, h'', DivisorWithCoeffs.coeff_add,
    Divisor.coeff_toRDivisor, QDivisor.coeff_toRDivisor]
  field_simp

/-- A point of coheight `n ≤ 1` lying on a prime divisor `P` is its generic point, and then
`n = 1`: the generic point has coheight one. -/
private theorem eq_genericPoint_of_mem_support {V : Scheme.{u}} {n : ℕ} {x : V}
    (hx : Order.coheight x = n) (hn : n ≤ 1) (P : Mori.PrimeDivisor V)
    (hxP : x ∈ P.support) : n = 1 ∧ P.genericPoint = x := by
  have hcl : x ∈ closure ({P.genericPoint} : Set V) := by
    have := AlgebraicGeometry.PrimeDivisor.support_eq_closure P
    rw [← this]
    exact hxP
  have hle : x ≤ P.genericPoint :=
    Scheme.le_iff_specializes.2 (specializes_iff_mem_closure.2 hcl)
  by_cases h : x = P.genericPoint
  · refine ⟨?_, h.symm⟩
    have h1 : Order.coheight P.genericPoint = 1 :=
      AlgebraicGeometry.PrimeDivisor.coheight_genericPoint P
    rw [← h, hx] at h1
    exact_mod_cast h1
  · have h : x < P.genericPoint := lt_of_le_not_ge hle fun h' =>
      h (Specializes.antisymm (Scheme.le_iff_specializes.1 h')
        (Scheme.le_iff_specializes.1 hle)).eq
    exfalso
    have h1 := Order.coheight_add_one_le h
    rw [AlgebraicGeometry.PrimeDivisor.coheight_genericPoint, hx] at h1
    have : (2 : ℕ) ≤ n := by exact_mod_cast h1
    omega

/-- A prime divisor has multiplicity at most one at its generic point. -/
private theorem toNat_multiplicityAt_genericPoint_le_one {V : Scheme.{u}}
    [IsLocallyNoetherian V] (P : Mori.PrimeDivisor V) :
    (P.multiplicityAt P.genericPoint).toNat ≤ 1 := by
  set η := P.genericPoint
  have hI : P.idealSheaf.stalkIdeal η = IsLocalRing.maximalIdeal (V.presheaf.stalk η) :=
    (Scheme.IdealSheafData.stalkIdeal_eq_stalk _ _).trans
      (MMP.Resolution.Aux.stalk_idealSheaf_genericPoint P)
  have hne : IsLocalRing.maximalIdeal (V.presheaf.stalk η) ≠ ⊥ := by
    intro hbot
    have hfield : IsField (V.presheaf.stalk η) :=
      (IsLocalRing.isField_iff_maximalIdeal_eq).2 hbot
    have h0 : ringKrullDim (V.presheaf.stalk η) = 0 := ringKrullDim_eq_zero_of_isField hfield
    rw [ringKrullDim_stalk_eq_coheight, AlgebraicGeometry.PrimeDivisor.coheight_genericPoint] at h0
    simp at h0
  have hle : P.multiplicityAt η ≤ 1 := by
    unfold PrimeDivisor.multiplicityAt
    refine iSup₂_le fun k hk => ?_
    rw [hI] at hk
    by_contra hlt
    have h2 : 2 ≤ k := by
      by_contra h2
      push Not at h2
      have : k ≤ 1 := by omega
      exact hlt (by exact_mod_cast this)
    have hsq : IsLocalRing.maximalIdeal (V.presheaf.stalk η) ≤
        IsLocalRing.maximalIdeal (V.presheaf.stalk η) ^ 2 :=
      hk.trans (Ideal.pow_le_pow_right h2)
    refine hne (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (IsLocalRing.maximalIdeal (V.presheaf.stalk η))
      (IsLocalRing.maximalIdeal (V.presheaf.stalk η)) (IsNoetherian.noetherian _) ?_
      (IsLocalRing.maximalIdeal_le_jacobson _))
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact hsq
  exact ENat.toNat_le_of_le_coe (by simpa using hle)

open TopologicalSpace in
/-- The multiplicity of a prime divisor along the closure of a point is its multiplicity at the
point. -/
private theorem multiplicityAlong_eq_multiplicityAt {V : Scheme.{u}} (Γ : Mori.PrimeDivisor V)
    (Z : IrreducibleCloseds V) {x : V} (h : Z.isIrreducible.genericPoint = x) :
    Γ.multiplicityAlong Z = Γ.multiplicityAt x := by
  subst h
  rfl

open TopologicalSpace in
/-- On a smooth variety of dimension `n ≥ 2`, a closed point of multiplicity larger than `n`
for a `ℚ`-divisor `Q` makes the discrepancy `discrep(V, Q)` less than `-1`. -/
private theorem discrep_le_neg_one_of_lt_multiplicityAt {k : Type u} [Field k] [CharZero k]
    {V : Scheme.{u}} {sV : V ⟶ Spec (.of k)} [IsIntegral V] [IsLocallyNoetherian V]
    [IsNormal V] [LocallyOfFiniteType sV] [Smooth sV] (hV : IsNormalVariety k sV) {n : ℕ}
    (hn : 2 ≤ n) {K : Divisor V} (hK : K.IsCanonicalDivisor sV n) (Q : QDivisor V) {x : V}
    (hx : IsClosed ({x} : Set V)) (hmult : (n : ℚ) < Q.multiplicityAt x) :
    discrep sV n K Q < -1 := by
  haveI : PerfectField k := inferInstance
  have hsm : IsSmoothScheme sV := isSmoothScheme_of_smooth sV
  have hKQ : (Divisor.toQDivisor K + Q).IsQCartier :=
    MMP.Fourfold.isQCartier_of_isSmoothScheme hsm _
  let W : IrreducibleCloseds V := IrreducibleCloseds.closureSingleton x
  have hgen : W.isIrreducible.genericPoint = x :=
    (W.isIrreducible.isGenericPoint_genericPoint W.isClosed).eq (show IsGenericPoint x (W : Set V)
      from rfl)
  have hcod : codimension W = n := by
    rw [codimension_closureSingleton]
    exact coheight_eq_of_isClosed (sV := sV) hK.topologicalKrullDim_eq hx
  have hreg : IsRegularLocalRing (V.presheaf.stalk W.isIrreducible.genericPoint) := by
    rw [hgen]
    exact (ResolutionInputs.smooth_iff_forall_isRegularLocalRing_stalk sV).1 inferInstance x
  obtain ⟨⟨D₀, j, hj, hjf, hE⟩, -⟩ :=
    valuation_eq_blowupDivisor_of_isOpenImmersion_blowUp_of_charZero sV hV W
      (by rw [hcod]; exact_mod_cast hn) hreg
  have hd := isDiscrepancy_blowUp_of_isRegularLocalRing_of_charZero sV hV hK Q hKQ W (c := n)
    hcod.symm hn hreg D₀ j hjf hE
  have hcen : D₀.center = W := IrreducibleCloseds.ext (by
    rw [D₀.center_eq_closure_genericPoint, hE, W.isIrreducible.isGenericPoint_genericPoint_closure,
      W.isClosed.closure_eq])
  have hexc : D₀.IsExceptional :=
    (DivisorOver.isExceptional_iff_two_le_codimension hV D₀).2
      (by rw [hcen, hcod]; exact_mod_cast hn)
  have hsum : (Q.sum fun Γ b => b * ((Γ.multiplicityAlong W).toNat : ℚ)) =
      Q.multiplicityAt x := by
    unfold DivisorWithCoeffs.multiplicityAt
    refine Finsupp.sum_congr fun Γ _ => ?_
    rw [nsmul_eq_mul, mul_comm, multiplicityAlong_eq_multiplicityAt Γ W hgen]
  refine lt_of_le_of_lt (discrep_le hexc hd) ?_
  rw [hsum]
  rw [show (-1 : EReal) = ((-1 : ℝ) : EReal) by simp, EReal.coe_lt_coe_iff]
  have : ((n : ℚ) - 1 - Q.multiplicityAt x : ℚ) < -1 := by linarith
  exact_mod_cast this

/-- On a scheme, a nonnegative `ℚ`-divisor with coefficients `≤ 1` cannot have multiplicity larger
than `n ≤ 1` at a point of coheight `n`. -/
private theorem false_of_lt_multiplicityAt_of_coheight_le_one {V : Scheme.{u}}
    [IsLocallyNoetherian V] {n : ℕ} (hn1 : n ≤ 1) {x : V} (hcoh : Order.coheight x = n)
    (Q : QDivisor V) (hQ0 : ∀ P, 0 ≤ Q P) (hbd : ∀ P, Q P ≤ 1)
    (hQmult : (n : ℚ) < Q.multiplicityAt x) : False := by
  have hsup : ∀ P : Mori.PrimeDivisor V, (P.multiplicityAt x).toNat ≠ 0 →
      n = 1 ∧ P.genericPoint = x := fun P hP =>
    eq_genericPoint_of_mem_support hcoh hn1 P (by
      by_contra h
      exact hP (by rw [P.multiplicityAt_eq_zero_of_notMem h]; rfl))
  by_cases hex : ∃ P : Mori.PrimeDivisor V, (P.multiplicityAt x).toNat ≠ 0
  · obtain ⟨P₀, hP₀⟩ := hex
    obtain ⟨hn1', hgen₀⟩ := hsup P₀ hP₀
    have hsingle : DivisorWithCoeffs.multiplicityAt Q x =
        (P₀.multiplicityAt x).toNat • Q P₀ := by
      unfold DivisorWithCoeffs.multiplicityAt
      refine Finsupp.sum_eq_single P₀ (fun P _ hne => ?_) (fun _ => by simp)
      by_contra hz
      have : (P.multiplicityAt x).toNat ≠ 0 := fun h0 => hz (by rw [h0, zero_smul])
      exact hne (AlgebraicGeometry.PrimeDivisor.genericPoint_injective
        ((hsup P this).2.trans hgen₀.symm))
    have hm1 : (P₀.multiplicityAt x).toNat ≤ 1 := by
      rw [← hgen₀]
      exact toNat_multiplicityAt_genericPoint_le_one P₀
    have hQ0' : 0 ≤ Q P₀ := hQ0 P₀
    have : DivisorWithCoeffs.multiplicityAt Q x ≤ 1 := by
      rw [hsingle, nsmul_eq_mul]
      have hm : ((P₀.multiplicityAt x).toNat : ℚ) ≤ 1 := by exact_mod_cast hm1
      nlinarith [hbd P₀]
    have h1 : (n : ℚ) < DivisorWithCoeffs.multiplicityAt Q x := hQmult
    rw [hn1'] at h1
    norm_num at h1
    linarith
  · push Not at hex
    have : DivisorWithCoeffs.multiplicityAt Q x = 0 := by
      unfold DivisorWithCoeffs.multiplicityAt
      exact Finset.sum_eq_zero fun P _ => by
        show (P.multiplicityAt x).toNat • Q P = 0
        rw [hex P, zero_smul]
    have h1 : (n : ℚ) < DivisorWithCoeffs.multiplicityAt Q x := hQmult
    rw [this] at h1
    have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    linarith

/-- **A point of multiplicity larger than the dimension is not klt.** Let `X` be a smooth variety
over a field of characteristic zero, `D ≥ 0` an `ℝ`-divisor on `X` and `x ∈ X` a closed point with
`mult_x D > n`. Then for every open subset `U ∋ x` and every divisor `K` of `U`, the pair
`(U, D|_U)` is not klt with respect to `K` in dimension `n`. -/
@[mmp "lem_bnv_point_non_klt"]
public theorem not_isKawamataLogTerminal_restrictOpen_of_lt_multiplicityAt {k : Type u} [Field k]
    [CharZero k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsSmoothVariety k sX]
    [IsLocallyNoetherian X] [CompactSpace X] [IsNormal X] {n : ℕ} {D : RDivisor X} (hD : 0 ≤ D)
    {x : X} (hx : IsClosed ({x} : Set X)) (hmult : (n : ℝ) < D.multiplicityAt x)
    (U : X.Opens) (hxU : x ∈ U) (K : Divisor U) :
    haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
    haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace U.ι
    ¬ IsKawamataLogTerminal (U.ι ≫ sX) n K (D.restrictOpen U) := by
  intro hklt
  haveI : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hUv : IsSmoothVariety k (U.ι ≫ sX) := inferInstance
  have : IsIntegral U := inferInstance
  have : IsLocallyNoetherian U := inferInstance
  have : IsNormal U := inferInstance
  have : PerfectField k := inferInstance
  have : LocallyOfFiniteType (U.ι ≫ sX) := inferInstance
  haveI : CompactSpace U := QuasiCompact.compactSpace_of_compactSpace U.ι
  haveI : Smooth (U.ι ≫ sX) := inferInstance
  have hNV : IsNormalVariety k (U.ι ≫ sX) := hklt.1.1
  have hK : K.IsCanonicalDivisor (U.ι ≫ sX) n := hklt.2.1
  let x' : U := ⟨x, hxU⟩
  have hx' : IsClosed ({x'} : Set U) := by
    have : ({x'} : Set U) = U.ι ⁻¹' {x} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact ⟨by rintro rfl; rfl, fun h => Subtype.ext h⟩
    rw [this]
    exact hx.preimage U.ι.continuous
  have hDU : ∀ P, 0 ≤ (D.restrictOpen U) P := fun P => by
    have := hD (OpenWeilRestriction.primeDivisorMap U.ι P)
    simpa [DivisorWithCoeffs.restrictOpen] using this
  have hmultU : (n : ℝ) < (D.restrictOpen U).multiplicityAt x' := by
    rw [multiplicityAt_restrictOpen]
    exact hmult
  obtain ⟨Q, hQ0, hQle, hQmult⟩ := exists_rat_finsupp_le_of_lt_sum (D.restrictOpen U) hDU
    (fun P => (P.multiplicityAt x').toNat) n hmultU
  have hsm : IsSmoothScheme (U.ι ≫ sX) := MMP.Flips.isSmoothScheme_of_smooth _
  have hKQ : (Divisor.toQDivisor K + Q).IsQCartier :=
    MMP.Fourfold.isQCartier_of_isSmoothScheme hsm _
  have hCQ := isCartierCombination_toRDivisor_add hKQ
  have h0 : 0 ≤ QDivisor.toRDivisor Q := fun P => by
    have : (0 : ℝ) ≤ (Q P : ℝ) := Rat.cast_nonneg.2 (hQ0 P)
    simpa [QDivisor.toRDivisor, DivisorWithCoeffs.mapCoeffs] using this
  have hle : QDivisor.toRDivisor Q ≤ D.restrictOpen U := fun P => by
    simpa [QDivisor.toRDivisor, DivisorWithCoeffs.mapCoeffs] using hQle P
  have hkQ := hklt.of_le h0 hle hCQ
  have hdisc := ((MMP.Fourfold.isKawamataLogTerminal_iff_isKltPair (U.ι ≫ sX) n K Q hNV hK
    hkQ.1.isBoundary hKQ).1 hkQ).2.1
  by_cases hn2 : 2 ≤ n
  · exact absurd (discrep_le_neg_one_of_lt_multiplicityAt hNV hn2 hK Q hx' hQmult)
      (not_lt.2 hdisc.le)
  · exact false_of_lt_multiplicityAt_of_coheight_le_one (by omega)
      (coheight_eq_of_isClosed (sV := U.ι ≫ sX) hK.topologicalKrullDim_eq hx') Q hQ0
      (fun P => by
        have := (hkQ.1.isBoundary P).2
        rw [QDivisor.coeff_toRDivisor] at this
        exact_mod_cast this) hQmult

end MMP.BCHM
