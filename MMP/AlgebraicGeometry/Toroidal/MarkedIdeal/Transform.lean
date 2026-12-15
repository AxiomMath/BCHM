module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.Transform
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible

/-!
# The transform of a marked ideal along a cobordant sequence

Let `𝔞 = (ℐ, a)` be a marked ideal on `W` (`MarkedIdeal`) and let `S` be a cobordant sequence
`W_n → ⋯ → W_0 = W` (`CobordantSequence`) with exceptional coordinates `s_1, …, s_n`. The
*transform* of `𝔞` along `S` is the marked ideal `(ℐ_n, a)` on `W_n`, where
`ℐ_n = (s_1 ⋯ s_n)^{-a} ℐ 𝒪_{W_n}` is the transform `CobordantSequence.transform S ℐ a`; the
marking is unchanged. The ideals `ℐ_k` along the first `k` steps satisfy
`ℐ_{k+1} = s_{k+1}^{-a} ℐ_k 𝒪_{W_{k+1}}`.

## Main definitions

* `MarkedIdeal.transform 𝔞 S`: the marked ideal `(ℐ_n, a)` on the last scheme `W_n` of `S`.

## Implementation notes

* The transform is defined for every cobordant sequence `S`, not only for `𝔞`-admissible ones
  (`MarkedIdeal.IsAdmissible`), as `CobordantSequence.transform` is. When
  `S.IsAdmissible 𝔞.I 𝔞.m ℐ'` holds, `ℐ'` is the ideal of `𝔞.transform S`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.1
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

/-- The *transform* `(ℐ_n, a)` of the marked ideal `𝔞 = (ℐ, a)` on `W` along the cobordant
sequence `S` ending at `W_n = X`: its ideal is the transform `ℐ_n = (s_1 ⋯ s_n)^{-a} ℐ 𝒪_X` of `ℐ`
along `S`, and its marking is `a`. -/
@[mmp "def_tzn1_mk_marked_transform"]
public noncomputable def transform {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)}
    (𝔞 : MarkedIdeal W) (S : CobordantSequence sB DB f DW n X fX DX act s) : MarkedIdeal X :=
  ⟨S.transform 𝔞.I 𝔞.m, 𝔞.m⟩

section

variable {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)}

/-- The ideal of `𝔞.transform S` is the transform `S.transform 𝔞.I 𝔞.m` of `𝔞.I`. -/
@[simp]
public theorem transform_I (𝔞 : MarkedIdeal W)
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (𝔞.transform S).I = S.transform 𝔞.I 𝔞.m :=
  rfl

/-- The marking of `𝔞.transform S` is the marking of `𝔞`. -/
@[simp]
public theorem transform_m (𝔞 : MarkedIdeal W)
    (S : CobordantSequence sB DB f DW n X fX DX act s) :
    (𝔞.transform S).m = 𝔞.m :=
  rfl

end

end MarkedIdeal

end MMP

end
