module
public import MMP.AlgebraicGeometry.Singularities.SncLogDiscrepancyFormula

/-!
# Places of non-positive log discrepancy on an snc model are strata

Let `Y` be a smooth variety over a perfect field `k`, `Σ = B₁ + ⋯ + B_m` an snc divisor on `Y`,
`Γ = ∑ bⱼ Bⱼ` an `ℝ`-divisor with every `bⱼ ≤ 1`, and `F` a divisor over `Y` with centre `T` and
log discrepancy `a_ℓ(F, Y, Γ) ≤ 0`. Put `J = {j : T ⊆ Bⱼ}`. Then `T` is an irreducible component
of `⋂_{j ∈ J} Bⱼ`.

## Main results

* `maximal_center_subset_iInter_of_logDiscrepancy_nonpos`: the centre `T` is maximal among the
  irreducible subsets of `⋂_{j ∈ J} Bⱼ`.

## Implementation notes

The reduced snc divisor `Σ` is a `Divisor` `S` with `IsSNCDivisor`, whose components `Bⱼ` are the
members of `S.support`; `Γ` is an `ℝ`-divisor `B` supported on `Supp S`, with `bⱼ = B.coeff Bⱼ`.
The divisor `F` with nonempty centre is a `ProperDivisorOver` `ν`, with centre `ν.center`, and the
log discrepancy is the relation `IsLogDiscrepancy`, so the theorem holds for every value it relates
to `ν`. An irreducible component of a subset `C` is a maximal irreducible subset of `C`.

## References

* [C. Birkar, P. Cascini, C. Hacon, J. McKernan, *Existence of minimal models for varieties of
  log general type*][BCHM], §3.1
* [J. Kollár et al., *Flips and abundance for algebraic threefolds*][KollarFlips], 4.12.1
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Flips

section Helpers

open TopologicalSpace MMP.Mori MMP.Resolution

/-- Adding a member of a regular system of parameters strictly enlarges the ideal. -/
private theorem span_image_lt_span_image_insert {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {n : ℕ} {z : Fin n → R} (hz : IsRegularSystemOfParameters z)
    {J : Finset (Fin n)} {b : Fin n} (hb : b ∉ J) :
    Ideal.span (z '' (J : Set (Fin n))) <
      Ideal.span (z '' ((insert b J : Finset _) : Set (Fin n))) := by
  have := isRegularLocalRing_of_isRegularSystemOfParameters hz
  refine lt_of_le_of_ne (Ideal.span_mono (Set.image_mono (by simp))) fun h => ?_
  obtain ⟨_, h1, -⟩ := MMP.Flips.ResolutionInputs.isRegularSystemOfParameters_quotient_image hz J
  obtain ⟨_, h2, -⟩ :=
    MMP.Flips.ResolutionInputs.isRegularSystemOfParameters_quotient_image hz (insert b J)
  rw [← h] at h2
  rw [h1, Finset.card_insert_of_notMem hb] at h2
  have hle : (insert b J).card ≤ n := by
    simpa using Finset.card_le_univ (insert b J)
  rw [Finset.card_insert_of_notMem hb] at hle
  have : n - J.card = n - (J.card + 1) := by exact_mod_cast h2
  omega

/-- The prime of `𝒪_{X,x}` cut out by `J` members of a regular system of parameters has coheight
at least `#J`. -/
private theorem card_le_coheight_closure_coordPrime {X : Scheme.{u}} [IsLocallyNoetherian X] {x : X}
    {n : ℕ} {z : Fin n → X.presheaf.stalk x} (hz : IsRegularSystemOfParameters z)
    (J : Finset (Fin n)) :
    (J.card : ℕ∞) ≤ Order.coheight (IrreducibleCloseds.closureSingleton
      (X.fromSpecStalk x (coordPrime hz J))) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert b J hb ih =>
    have hlt : IrreducibleCloseds.closureSingleton (X.fromSpecStalk x (coordPrime hz (insert b J)))
        < IrreducibleCloseds.closureSingleton (X.fromSpecStalk x (coordPrime hz J)) :=
      closure_fromSpecStalk_ssubset (span_image_lt_span_image_insert hz hb)
    have := Order.coheight_add_one_le hlt
    rw [Finset.card_insert_of_notMem hb]
    push_cast
    calc (J.card : ℕ∞) + 1 ≤ _ + 1 := by gcongr
      _ ≤ _ := this

open Classical in
/-- At most `codim Z` components of an snc divisor contain `Z`. -/
private theorem card_le_codimension_of_isSNCDivisor {k : Type u} [Field k] {Y : Scheme.{u}}
    (sY : Y ⟶ Spec (.of k)) [IsLocallyNoetherian Y] [CompactSpace Y]
    {S : Divisor Y} (hS : IsSNCDivisor sY S) (Z : IrreducibleCloseds Y) :
    ((S.support.filter fun Q => (Z : Set Y) ⊆ Q.support).card : ℕ∞) ≤ codimension Z := by
  obtain ⟨p, hpZ, hp⟩ := Z.isClosed.exists_closed_singleton Z.isIrreducible.nonempty
  obtain ⟨n, z, j, hz, hj, hjE⟩ := hS.2.2 p hp
  set F := S.support.filter fun Q => (Z : Set Y) ⊆ Q.support with hF
  have hmem : ∀ Q ∈ F, Q ∈ S.support ∧ p ∈ Q.support := fun Q hQ =>
    ⟨(Finset.mem_filter.1 hQ).1, (Finset.mem_filter.1 hQ).2 hpZ⟩
  let g : F → Fin n := fun Q => j ⟨Q.1, hmem Q.1 Q.2⟩
  have hg : Function.Injective g := fun Q Q' h => Subtype.ext (Subtype.mk.inj (hj h))
  set T : Finset (Fin n) := F.attach.image g
  have hT : T.card = F.card := by
    rw [Finset.card_image_of_injective _ hg, Finset.card_attach]
  have hηp : Z.isIrreducible.genericPoint ⤳ p :=
    (Z.isIrreducible.isGenericPoint_genericPoint Z.isClosed).specializes hpZ
  obtain ⟨q, hq⟩ := exists_fromSpecStalk_eq_of_specializes hηp
  have hle : (coordPrime hz T).asIdeal ≤ q.asIdeal := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, hl, rfl⟩
    obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hl
    have h1 : Y.fromSpecStalk p q ∈ (Q.1.idealSheaf.support : Set Y) := by
      rw [hq]
      exact (Finset.mem_filter.1 Q.2).2
        (Z.isIrreducible.isGenericPoint_genericPoint Z.isClosed).mem
    have h2 := (fromSpecStalk_mem_support_iff_stalk_le _ p q).1 h1
    rw [hjE ⟨Q.1, hmem Q.1 Q.2⟩] at h2
    exact h2 (Ideal.subset_span rfl)
  have hZle : Z ≤ IrreducibleCloseds.closureSingleton (Y.fromSpecStalk p (coordPrime hz T)) := by
    intro y hy
    have hcl : (Z : Set Y) = closure {Z.isIrreducible.genericPoint} :=
      (Z.isIrreducible.isGenericPoint_genericPoint Z.isClosed).symm
    have hy' : y ∈ (Z : Set Y) := hy
    rw [hcl] at hy'
    change y ∈ closure {_}
    refine closure_minimal (Set.singleton_subset_iff.2 ?_) isClosed_closure hy'
    rw [← hq]
    exact (fromSpecStalk_mem_closure_iff p _ q).2 hle
  rw [← hT, codimension_eq_coheight]
  exact (card_le_coheight_closure_coordPrime hz T).trans (Order.coheight_anti hZle)

end Helpers

/-- **Places of non-positive log discrepancy on an snc model are strata.** Let `Y` be a smooth
variety over a perfect field `k`, `S = ∑ Bⱼ` an snc divisor on `Y`, `B = ∑ bⱼ Bⱼ` an `ℝ`-divisor
supported on `S` with every `bⱼ ≤ 1`, and `ν` a divisor over `Y` with a log discrepancy
`a_ℓ(ν, Y, B) ≤ 0`. Then the centre `T` of `ν` is an irreducible component of the intersection of
the components `Bⱼ` of `S` that contain `T`. -/
@[mmp "lem_bcv_snc_lc_place_stratum"]
public theorem maximal_center_subset_iInter_of_logDiscrepancy_nonpos {k : Type u} [Field k]
    [PerfectField k] {Y : Scheme.{u}} (sY : Y ⟶ Spec (.of k)) [IsIntegral Y]
    [IsLocallyNoetherian Y] [IsNormal Y] [CompactSpace Y] [LocallyOfFiniteType sY]
    (hY : Mori.IsVariety k sY) (hsm : Mori.IsSmoothScheme sY) {S : Mori.Divisor Y}
    (hS : IsSNCDivisor sY S) {B : Mori.RDivisor Y} (hBS : ∀ P, B.coeff P ≠ 0 → P ∈ S.support)
    (hb1 : ∀ P ∈ S.support, B.coeff P ≤ 1) (ν : ProperDivisorOver k sY) {d : ℕ}
    {K : Mori.Divisor Y} {b : ℝ} (hb : IsLogDiscrepancy sY d K B ν.valuation b) (hb0 : b ≤ 0) :
    Maximal (fun T : Set Y => IsIrreducible T ∧
        T ⊆ ⋂ P ∈ {P : Mori.PrimeDivisor Y | P ∈ S.support ∧ (ν.center : Set Y) ⊆ P.support},
          (P.support : Set Y))
      (ν.center : Set Y) := by
  classical
  obtain ⟨l, n, hbeq, -, -, hcod, -⟩ :=
    exists_logDiscrepancy_eq_add_sum_of_isSNCDivisor sY hY hsm hS hBS ν hb
  have hterm : 0 ≤ ∑ P ∈ S.support, (n P : ℝ) * (1 - B.coeff P) :=
    Finset.sum_nonneg fun P hP => mul_nonneg (Nat.cast_nonneg _) (by linarith [hb1 P hP])
  have hl : l = 0 := by
    have : (l : ℝ) ≤ 0 := by linarith
    exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
  subst hl
  set F := S.support.filter fun P => (ν.center : Set Y) ⊆ P.support with hF
  have hcod' : codimension ν.center ≤ (F.card : ℕ∞) := by simpa using hcod
  have hclosed : ∀ P : Mori.PrimeDivisor Y, IsClosed (P.support : Set Y) := fun P => by
    rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
    exact isClosed_closure
  refine ⟨⟨ν.center.isIrreducible, Set.subset_iInter₂ fun P hP => hP.2⟩, ?_⟩
  · rintro T ⟨hTirr, hTsub⟩ hcT
    set Z' : TopologicalSpace.IrreducibleCloseds Y := ⟨closure T, hTirr.closure, isClosed_closure⟩ with hZ'
    have hZ'sub : closure T ⊆ ⋂ P ∈ {P : Mori.PrimeDivisor Y | P ∈ S.support ∧
        (ν.center : Set Y) ⊆ P.support}, (P.support : Set Y) :=
      closure_minimal hTsub (isClosed_biInter fun P _ => hclosed P)
    have hFsub : F ⊆ S.support.filter fun Q => (Z' : Set Y) ⊆ Q.support := by
      intro P hP
      have hP' := Finset.mem_filter.1 hP
      refine Finset.mem_filter.2 ⟨hP'.1, ?_⟩
      intro y hy
      exact Set.mem_iInter₂.1 (hZ'sub hy) P ⟨hP'.1, hP'.2⟩
    have h2 : (F.card : ℕ∞) ≤ codimension Z' :=
      (by exact_mod_cast Finset.card_le_card hFsub : (F.card : ℕ∞) ≤ _).trans
        (card_le_codimension_of_isSNCDivisor sY hS Z')
    have hle : ν.center ≤ Z' := hcT.trans subset_closure
    have hfin : codimension Z' ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENat.coe_ne_top F.card) ?_
      rw [codimension_eq_coheight]
      exact (Order.coheight_anti hle).trans hcod'
    by_contra hnot
    have hnot' : ¬ T ⊆ (ν.center : Set Y) := hnot
    have hlt : ν.center < Z' := by
      refine lt_of_le_of_ne hle fun h => hnot' ?_
      rw [h]
      exact subset_closure
    have h3 := Order.coheight_add_one_le hlt
    rw [← codimension_eq_coheight, ← codimension_eq_coheight] at h3
    have h4 : codimension Z' + 1 ≤ codimension Z' := h3.trans (hcod'.trans h2)
    exact absurd ((ENat.add_one_le_iff hfin).1 h4) (lt_irrefl _)

end MMP.Flips
