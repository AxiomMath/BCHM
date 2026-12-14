module

public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction
public import MMP.AlgebraicGeometry.Singularities.MultiplierIdeal.ValuativeSections

/-!
# The Weil divisor of a Cartier divisor, and the dimension of a prime divisor

Let `S` be a Noetherian integral scheme. The Stacks Weil divisor `[D] = Σ_P v_P(D) P` of a
Cartier divisor `D` (`AlgebraicGeometry.cartierWeilDivisor`) is a Weil divisor of `D` in the sense
of orders along prime divisors (`MMP.Intersection.IsWeilDivisorOfCartier`): at the generic point
of a prime divisor `P` the local ring is one-dimensional, `D` has a local equation `g = a / b`
there with `a`, `b` regular, and both multiplicities are `ord_P(g) = ℓ(𝒪/a) - ℓ(𝒪/b)`.

Let `V` be an integral scheme locally of finite type over a field. A prime divisor `F` of `V` has
coheight one, so `dim F + 1 = dim V`. Hence `V` has positive dimension when it has a prime divisor,
and `dim F = m` when `dim V = m + 1`.

## Main results

* `MMP.Intersection.isWeilDivisorOfCartier_cartierWeilDivisor`: `[D]` is a Weil divisor of `D`.
* `AlgebraicGeometry.PrimeDivisor.exists_eq_add_one_of_topologicalKrullDim_eq`: a scheme of
  dimension `n` with a prime divisor has `n = m + 1` for some `m`.
* `AlgebraicGeometry.PrimeDivisor.topologicalKrullDim_idealSheaf_subscheme_eq`: a prime divisor of
  a scheme of dimension `m + 1` has dimension `m`.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace MMP.Intersection

/-- The Stacks Weil divisor `[D] = Σ_P v_P(D) P` of a Cartier divisor `D` is a Weil divisor of `D`
in the sense of orders along prime divisors. -/
theorem isWeilDivisorOfCartier_cartierWeilDivisor {S : Scheme.{u}} [IsIntegral S]
    [IsNoetherian S] (D : S.CartierDivisor) :
    IsWeilDivisorOfCartier D (weilDivisorEquivFinsupp (cartierWeilDivisor D)) := by
  intro P
  have hcoh : Order.coheight (MMP.Mori.PrimeDivisor.genericPoint P) = 1 :=
    PrimeDivisor.coheight_genericPoint P
  haveI : Ring.KrullDimLE 1 (S.presheaf.stalk (primeDivisorSubvariety P).genericPoint) :=
    krullDimLE_of_coheight_le hcoh.le
  obtain ⟨N, hN⟩ := exists_isOrderAlong D (primeDivisorSubvariety P)
  convert hN using 1
  have hN' := hN
  unfold IsOrderAlong at hN'
  dsimp only [primeDivisorSubvariety_genericPoint] at hN'
  obtain ⟨a, b, ha, hb, ⟨g, hg, hgab⟩, la, lb, hla, hlb, rfl⟩ := hN'
  change cartierMultiplicity D (MMP.Mori.PrimeDivisor.genericPoint P) = _
  rw [cartierMultiplicity_eq_ord_of_isLocalEquationAt hg]
  have hbK : algebraMap (S.presheaf.stalk _) S.functionField b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have key : totalQuotientStalkToFunctionField _ g *
      algebraMap (S.presheaf.stalk _) S.functionField b =
      algebraMap (S.presheaf.stalk _) S.functionField a := by
    have := congrArg (totalQuotientStalkToFunctionField _) hgab.2
    rwa [map_mul, totalQuotientStalkToFunctionField_stalkToTotalQuotient,
      totalQuotientStalkToFunctionField_stalkToTotalQuotient, mul_comm] at this
  have hord := S.ord_mul (x := MMP.Mori.PrimeDivisor.genericPoint P)
    (totalQuotientStalkToFunctionField_ne_zero_of_isLocalEquationAt hg) hbK
  rw [key, ord_algebraMap_stalk _ hcoh a (nonZeroDivisors.ne_zero ha),
    ord_algebraMap_stalk _ hcoh b (nonZeroDivisors.ne_zero hb)] at hord
  erw [hla, hlb, ENat.toNat_coe, ENat.toNat_coe] at hord
  omega

end MMP.Intersection

namespace AlgebraicGeometry.PrimeDivisor

/-- A scheme of dimension `n`, integral and locally of finite type over a field, which has a prime
divisor has positive dimension: `n = m + 1` for some `m`. -/
theorem exists_eq_add_one_of_topologicalKrullDim_eq {k : Type u} [Field k] {V : Scheme.{u}}
    (sV : V ⟶ Spec (.of k)) [IsIntegral V] [LocallyOfFiniteType sV] {n : ℕ}
    (hn : topologicalKrullDim V = n) (F : PrimeDivisor V) : ∃ m, n = m + 1 := by
  refine Nat.exists_eq_add_one_of_ne_zero fun hn0 => ?_
  subst hn0
  have h := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sV F.genericPoint
  rw [F.coheight_genericPoint, hn] at h
  revert h
  generalize topologicalKrullDim (closure {F.genericPoint} : Set V) = e
  induction e using WithBot.recBotCoe with
  | bot => simp
  | coe m =>
    induction m using ENat.recTopCoe with
    | top => norm_cast
    | coe m => norm_cast

/-- In `WithBot ℕ∞`, `e + 1 = n + 1` forces `e = n`. -/
private theorem eq_natCast_of_add_one_eq {e : WithBot ℕ∞} {n : ℕ}
    (h : e + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) : e = (n : WithBot ℕ∞) := by
  induction e using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add, ← WithBot.coe_natCast] at h
    exact (WithBot.bot_ne_coe h).elim
  | coe m =>
    induction m using ENat.recTopCoe with
    | top => norm_cast at h
    | coe m =>
      norm_cast at h ⊢
      omega

/-- On a scheme of dimension `m + 1`, integral and locally of finite type over a field, a prime
divisor has dimension `m`. -/
theorem topologicalKrullDim_idealSheaf_subscheme_eq {k : Type u} [Field k] {V : Scheme.{u}}
    (sV : V ⟶ Spec (.of k)) [IsIntegral V] [LocallyOfFiniteType sV] {m : ℕ}
    (hdim : topologicalKrullDim V = (m + 1 : ℕ)) (F : PrimeDivisor V) :
    topologicalKrullDim F.idealSheaf.subscheme = m := by
  have hPP := MMP.Flips.topologicalKrullDim_closure_singleton_add_coheight sV F.genericPoint
  rw [F.coheight_genericPoint, hdim] at hPP
  have e : (closure {F.genericPoint} : Set V) = Set.range F.idealSheaf.subschemeι.base := by
    rw [Scheme.IdealSheafData.range_subschemeι, ← F.support_eq_closure]
  rw [(Topology.IsEmbedding.toHomeomorph F.idealSheaf.subschemeι.isEmbedding).isHomeomorph
    |>.topologicalKrullDim_eq, ← e]
  exact eq_natCast_of_add_one_eq (by simpa using hPP)

end AlgebraicGeometry.PrimeDivisor
