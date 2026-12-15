module
public import Mathlib
public import MMP.Attr

/-!
# A finite diagonalizable group is the disjoint union of its points

Let `N` be a finite abelian group and `k` a field containing enough roots of unity of order the
exponent of `N` (for instance an algebraically closed field of characteristic zero). The
diagonalizable group `H = Spec k[N]` has `N` as its character group, and its `k`-points are the
additive characters `ψ : N → k`, a character `n ∈ N` being the function `ψ ↦ ψ n` on them. The
`k`-algebra homomorphism `k[N] → ∏_{ψ} k`, `F ↦ (ψ(F))_ψ`, is then bijective, so that
`Spec k[N]` is the disjoint union of its `k`-points.

The proof is Dedekind's lemma: the distinct characters are linearly independent functions on
`N`, so the map is surjective, and both sides have dimension `|N|`.

## Main results

* `bijective_addMonoidAlgebra_lift_addChar`: evaluation at all additive characters is a bijection
  `k[N] → (AddChar N k → k)`.

## Implementation notes

* Abramovich and Karu start from a finite subgroup `H` of the torus over `ℂ` and its character
  group `X(H) = Hom(H, ℂˣ)`. Here the group scheme is `Spec k[N]` for the abstract finite abelian
  group `N = X(H)`, and the points of `H` are recovered as `AddChar N k`. Evaluation of `F ∈ k[N]`
  at a point `ψ` is `AddMonoidAlgebra.lift` of `ψ`, and the product map is `Pi.algHom`.
* Abramovich and Karu work over `ℂ`; here `k` is any field with
  `HasEnoughRootsOfUnity k (AddMonoid.exponent N)`, which is exactly what makes `N` and its
  character group have the same cardinality.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open Function

namespace MMP

private lemma card_addChar_eq {k N : Type*} [Field k] [AddCommGroup N]
    [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Nat.card (AddChar N k) = Nat.card N := by
  have h : HasEnoughRootsOfUnity k (Monoid.exponent (Multiplicative N)) := by
    simpa [AddMonoid.exponent] using ‹HasEnoughRootsOfUnity k (AddMonoid.exponent N)›
  let E : (Multiplicative N →* k) ≃ (Multiplicative N →* kˣ) :=
    { toFun := MonoidHom.toHomUnits
      invFun := fun f => (Units.coeHom k).comp f
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp }
  calc Nat.card (AddChar N k) = Nat.card (Multiplicative N →* k) :=
        Nat.card_congr AddChar.toMonoidHomEquiv
    _ = Nat.card (Multiplicative N →* kˣ) := Nat.card_congr E
    _ = Nat.card (Multiplicative N) := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ _
    _ = Nat.card N := Nat.card_congr Multiplicative.toAdd

/-- **A finite diagonalizable group is the disjoint union of its points.** For a finite abelian
group `N` and a field `k` with enough roots of unity of order the exponent of `N`, the
`k`-algebra homomorphism `k[N] → ∏_{ψ : AddChar N k} k`, `F ↦ (ψ(F))_ψ`, sending the basis
element of `n ∈ N` to the function `ψ ↦ ψ n`, is bijective. -/
@[mmp "lem_tzn1_qt_equivariant_neighbourhood_points"]
public theorem bijective_addMonoidAlgebra_lift_addChar {k N : Type*} [Field k] [AddCommGroup N]
    [Finite N] [HasEnoughRootsOfUnity k (AddMonoid.exponent N)] :
    Bijective (Pi.algHom k (fun _ : AddChar N k ↦ k)
      fun ψ ↦ AddMonoidAlgebra.lift k k N ψ.toMonoidHom) := by
  classical
  have hcard := card_addChar_eq (k := k) (N := N)
  haveI : Finite (AddChar N k) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Nat.card_pos.ne')
  haveI : Fintype N := Fintype.ofFinite N
  haveI : Fintype (AddChar N k) := Fintype.ofFinite _
  obtain ⟨e⟩ := Finite.card_eq.mp hcard.symm
  set Φ := Pi.algHom k (fun _ : AddChar N k ↦ k)
      fun ψ ↦ AddMonoidAlgebra.lift k k N ψ.toMonoidHom with hΦ
  have hΦe : ∀ n ψ, Φ (AddMonoidAlgebra.single n 1) ψ = ψ n := by
    intro n ψ
    simp [hΦ]
  have hli : LinearIndependent k (fun ψ : AddChar N k => (ψ : N → k)) :=
    (linearIndependent_monoidHom (Multiplicative N) k).comp
      (fun ψ : AddChar N k => (AddChar.toMonoidHomEquiv ψ)) AddChar.toMonoidHomEquiv.injective
  let A : Matrix (AddChar N k) (AddChar N k) k := fun ψ ψ' => ψ (e.symm ψ')
  have hrows : LinearIndependent k A.row :=
    hli.map' (LinearMap.funLeft k k e.symm)
      (LinearMap.ker_eq_bot.mpr
        (LinearMap.funLeft_injective_of_surjective _ _ _ e.symm.surjective))
  have hcols : LinearIndependent k A.col :=
    Matrix.linearIndependent_cols_iff_isUnit.mpr
      (Matrix.linearIndependent_rows_iff_isUnit.mp hrows)
  have hspan := hcols.span_eq_top_of_card_eq_finrank' (by simp)
  have hsurj : Surjective Φ := by
    have : LinearMap.range Φ.toLinearMap = ⊤ := by
      rw [eq_top_iff, ← hspan, Submodule.span_le]
      rintro _ ⟨ψ', rfl⟩
      refine ⟨AddMonoidAlgebra.single (e.symm ψ') 1, ?_⟩
      ext ψ
      exact hΦe _ _
    exact LinearMap.range_eq_top.mp this
  refine ⟨?_, hsurj⟩
  have hfin : Module.finrank k (AddMonoidAlgebra k N) = Module.finrank k (AddChar N k → k) := by
    simp only [Module.finrank_fintype_fun_eq_card]
    rw [← Fintype.card_congr e]
    exact (AddMonoidAlgebra.coeffLinearEquiv k (M := N) (S := k)).finrank_eq.trans
      (Module.finrank_finsupp_self (R := k) (ι := N))
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := Φ.toLinearMap) hfin).mpr hsurj

end MMP
