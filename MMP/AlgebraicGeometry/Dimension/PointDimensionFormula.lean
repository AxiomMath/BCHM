module

public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Canonical.TopFormGenerator

/-!
# The dimension formula at a point

Let `X` be an integral scheme locally of finite type over a field `k` and `x ∈ X` a point. The
Krull dimension of the local ring `𝒪_{X,x}` is the difference of transcendence degrees
`trdeg_k k(X) - trdeg_k κ(x)`. Both transcendence degrees are finite, since `k(X)` and `κ(x)`
are finitely generated field extensions of `k`.

## Main results

* `ringKrullDim_stalk_eq_toNat_trdeg_functionField_sub`: the dimension formula
  `dim 𝒪_{X,x} = trdeg_k k(X) - trdeg_k κ(x)`.

## Implementation notes

The `k`-algebra structures on `k(X)` and `κ(x)` come from the structure morphism
`f : X ⟶ Spec k` through global sections. Both transcendence degrees are finite cardinals, so the
difference is taken between natural numbers with `Cardinal.toNat`. Truncation of this subtraction
never happens, because `trdeg_k κ(x) ≤ trdeg_k k(X)`; in particular `dim 𝒪_{X,x}` is a natural
number.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori

/-- **Dimension formula.** For an integral scheme `X` locally of finite type over a field `k` and
a point `x ∈ X`, `dim 𝒪_{X,x} = trdeg_k k(X) - trdeg_k κ(x)`. -/
@[mmp "lem_mmp_foundation_point_dimension_formula"]
public theorem ringKrullDim_stalk_eq_toNat_trdeg_functionField_sub {k : Type u} [Field k]
    {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X) :
    letI := functionFieldAlgebra f
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    ringKrullDim (X.presheaf.stalk x) =
      (((Algebra.trdeg k X.functionField).toNat -
        (Algebra.trdeg k (X.residueField x)).toNat : ℕ) : WithBot ℕ∞) := by
  letI := functionFieldAlgebra f
  letI : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have := essFiniteType_functionField (sX := f)
  have hK := trdeg_lt_aleph0 (K := k) (L := X.functionField)
  have h : topologicalKrullDim X =
      (Cardinal.toENat (Algebra.trdeg k (X.residueField x)) : WithBot ℕ∞) +
        ringKrullDim (X.presheaf.stalk x) :=
    (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x).trans
      (topologicalKrullDimAt_eq_trdeg_add_krullDim_stalk k X f x)
  rw [← toENat_trdeg_functionField (sX := f), ← Cardinal.cast_toNat_of_lt_aleph0 hK,
    Cardinal.toENat_nat] at h
  obtain ⟨d, hd⟩ : ∃ d : ℕ∞, ringKrullDim (X.presheaf.stalk x) = d :=
    WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot (by simp)
      (ringKrullDim_nonneg_of_nontrivial (R := X.presheaf.stalk x))) |>.imp fun _ h => h.symm
  rw [hd] at h ⊢
  have h' : (((Algebra.trdeg k X.functionField).toNat : ℕ) : ℕ∞) =
      Cardinal.toENat (Algebra.trdeg k (X.residueField x)) + d := by exact_mod_cast h
  generalize Algebra.trdeg k (X.residueField x) = c at h' ⊢
  generalize (Algebra.trdeg k X.functionField).toNat = n at h' ⊢
  have hc : c < Cardinal.aleph0 := by
    by_contra hc
    rw [Cardinal.toENat_eq_top.mpr (not_lt.mp hc), top_add] at h'
    exact ENat.coe_ne_top _ h'
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp hc
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e := by
    refine ENat.ne_top_iff_exists.mp ?_ |>.imp fun _ h => h.symm
    rintro rfl
    rw [add_top] at h'
    exact ENat.coe_ne_top _ h'
  simp only [Cardinal.toENat_nat, Cardinal.toNat_natCast] at h' ⊢
  norm_cast at h' ⊢
  rw [h', Nat.add_sub_cancel_left]

end MMP.Mori
