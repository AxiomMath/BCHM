module

public import MMP.AlgebraicGeometry.MMP.Contraction.BirationalContraction

/-!
# Codimension of prime divisors and of centres of exceptional divisors

A prime divisor `E` of a scheme `X` is an irreducible closed subset of codimension one, the
closure of its generic point. An irreducible closed subset covered by finitely many prime divisors
lies in one of them.

A variety `X` of dimension `n` over a field has finite dimension, and a divisor `(Y, f, E)` over
`X` is exceptional, `dim f(E) ≤ n - 2`, exactly when the generic point of its centre has coheight
at least two: `dim f(E) + coheight = n` for the closure of a point.

## Main definitions

* `AlgebraicGeometry.PrimeDivisor.toIrreducibleCloseds`: the support of a prime divisor as an
  irreducible closed subset.

## Main results

* `AlgebraicGeometry.PrimeDivisor.codimension_toIrreducibleCloseds`: it has codimension one.
* `AlgebraicGeometry.PrimeDivisor.exists_mem_le_toIrreducibleCloseds`: an irreducible closed
  subset inside a finite union of prime divisors lies in one of them.
* `AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast`: a nonempty quasi-compact scheme
  locally of finite type over a field has finite dimension.
* `MMP.Flips.ProperDivisorOver.isExceptional_iff_two_le_coheight`: a divisor over a variety is
  exceptional iff its centre has codimension at least two.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AlgebraicGeometry.PrimeDivisor

variable {X : Scheme.{u}}

/-- The support of a prime divisor, as an irreducible closed subset: the closure of its generic
point. -/
noncomputable def toIrreducibleCloseds (E : PrimeDivisor X) : IrreducibleCloseds X :=
  IrreducibleCloseds.closureSingleton E.genericPoint

/-- The underlying set of `E.toIrreducibleCloseds` is the support of `E`. -/
@[simp]
theorem coe_toIrreducibleCloseds (E : PrimeDivisor X) :
    (E.toIrreducibleCloseds : Set X) = E.support :=
  E.support_eq_closure.symm

/-- A prime divisor has codimension one. -/
theorem codimension_toIrreducibleCloseds (E : PrimeDivisor X) :
    codimension E.toIrreducibleCloseds = 1 :=
  E.codimension_one

/-- An irreducible closed subset contained in the union of finitely many prime divisors is
contained in one of them. -/
theorem exists_mem_le_toIrreducibleCloseds {s : Finset (PrimeDivisor X)}
    (W : IrreducibleCloseds X) (hW : (W : Set X) ⊆ ⋃ E ∈ s, E.support) :
    ∃ E ∈ s, W ≤ E.toIrreducibleCloseds := by
  classical
  obtain ⟨z, hz, hWz⟩ := (isIrreducible_iff_sUnion_isClosed.mp W.isIrreducible)
    (s.image PrimeDivisor.support)
    (fun z hz ↦ by
      obtain ⟨E, -, rfl⟩ := Finset.mem_image.mp hz
      exact E.coe_toIrreducibleCloseds ▸ E.toIrreducibleCloseds.isClosed)
    (fun x hx ↦ by
      obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp (hW hx)
      exact ⟨E.support, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hE), hxE⟩)
  obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨E, hE, fun x hx ↦ E.coe_toIrreducibleCloseds.ge (hWz hx)⟩

end AlgebraicGeometry.PrimeDivisor

/-- If `d + c = n` in `WithBot ℕ∞` with `n` finite, then `d + 2 ≤ n` iff `2 ≤ c`. -/
theorem ENat.WithBot.add_two_le_iff_two_le_of_add_eq {d : WithBot ℕ∞} {c : ℕ∞} {n : ℕ}
    (h : d + c = n) : d + 2 ≤ n ↔ 2 ≤ c := by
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

/-- A nonempty quasi-compact scheme locally of finite type over a field has finite dimension. -/
theorem AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast {k : Type u} [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [Nonempty X] [LocallyOfFiniteType sX]
    [CompactSpace X] : ∃ n : ℕ, topologicalKrullDim X = n := by
  have h1 := topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX
  induction hd : topologicalKrullDim X using WithBot.recBotCoe with
  | bot =>
    exact ((Order.krullDim_eq_bot_iff.mp hd).false
      (IrreducibleCloseds.closureSingleton (Classical.arbitrary X))).elim
  | coe d =>
    lift d to ℕ using fun h ↦ h1 (by rw [hd, h]; rfl)
    exact ⟨d, rfl⟩

/-- On a variety of dimension `n`, a divisor `(Y, f, E)` over `X` is exceptional iff the generic
point of its centre `f(E)` has coheight at least two. -/
theorem MMP.Flips.ProperDivisorOver.isExceptional_iff_two_le_coheight {k : Type u} [Field k]
    {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} [IsIntegral X] [LocallyOfFiniteType sX] {n : ℕ}
    (hn : topologicalKrullDim X = n) (D : ProperDivisorOver k sX) :
    D.IsExceptional ↔ 2 ≤ Order.coheight (D.f D.E.genericPoint) := by
  have h := topologicalKrullDim_closure_singleton_add_coheight sX (D.f D.E.genericPoint)
  rw [hn] at h
  rw [IsExceptional, D.center_eq_toDivisorOver_center,
    D.toDivisorOver.center_eq_closure_genericPoint, hn]
  exact ENat.WithBot.add_two_le_iff_two_le_of_add_eq h
