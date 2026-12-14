module

public import MMP.AlgebraicGeometry.Divisor.DivisorialSheafTensor
public import MMP.AlgebraicGeometry.Divisor.CartierDivisorSheafMul

/-!
# Divisorial sheaves of sums and multiples of Cartier divisors

Let `X` be a quasi-compact locally Noetherian normal scheme. A Cartier Weil divisor `W` on `X`
and a Cartier divisor `C` with `𝒪_X(W) ≅ 𝒪_X(C)` compare the two constructions of an invertible
sheaf from a divisor. The comparison is compatible with the group structures: if
`𝒪_X(W₁) ≅ 𝒪_X(C₁)` and `𝒪_X(W₂) ≅ 𝒪_X(C₂)`, then `𝒪_X(W₁ + W₂) ≅ 𝒪_X(C₁ + C₂)`, since both sides
are the tensor product of the two sheaves [Har77, II.6.13]; by induction, `𝒪_X(W) ≅ 𝒪_X(C)` gives
`𝒪_X(n W) ≅ 𝒪_X(n C)` for every `n ≥ 1`.

## Main results

* `MMP.Mori.Divisor.IsCartier.nonempty_divisorialSheaf_add_iso`: the comparison for `W₁ + W₂`.
* `MMP.Mori.Divisor.IsCartier.nonempty_divisorialSheaf_nsmul_iso`: the comparison for `n • W`,
  `n ≥ 1`.

## References

* [R. Hartshorne, *Algebraic geometry*][Har77], II.6.13
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace MMP.Mori.Divisor.IsCartier

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [CompactSpace X]

/-- If `𝒪_X(W₁) ≅ 𝒪_X(C₁)` and `𝒪_X(W₂) ≅ 𝒪_X(C₂)` for Cartier divisors `W₁`, `W₂`, then
`𝒪_X(W₁ + W₂) ≅ 𝒪_X(C₁ + C₂)`. -/
theorem nonempty_divisorialSheaf_add_iso {W₁ W₂ : Divisor X} (h₁ : W₁.IsCartier)
    (h₂ : W₂.IsCartier) {C₁ C₂ : X.CartierDivisor}
    (e₁ : W₁.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₁)
    (e₂ : W₂.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C₂) :
    Nonempty ((W₁ + W₂).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (C₁ + C₂)) :=
  ⟨(h₁.divisorialSheafTensorIso h₂).symm ≪≫ MMP.CartierDivisorSheaf.tensorIso e₁ e₂ ≪≫
    MMP.CartierDivisorSheaf.sheafMulIso C₁ C₂⟩

/-- If `𝒪_X(W) ≅ 𝒪_X(C)` for a Cartier divisor `W`, then `𝒪_X(n • W) ≅ 𝒪_X(n • C)` for every
`n ≥ 1`. -/
theorem nonempty_divisorialSheaf_nsmul_iso {W : Divisor X} (hW : W.IsCartier)
    {C : X.CartierDivisor} (e : W.divisorialSheaf ≅ MMP.CartierDivisor.sheaf C)
    (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ((n • W).divisorialSheaf ≅ MMP.CartierDivisor.sheaf (n • C)) := by
  induction n, hn using Nat.le_induction with
  | base => simpa only [one_nsmul] using ⟨e⟩
  | succ n _ ih =>
    obtain ⟨ie⟩ := ih
    simpa only [succ_nsmul] using (hW.nsmul n).nonempty_divisorialSheaf_add_iso hW ie e

end MMP.Mori.Divisor.IsCartier
