module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.Admissible
public import MMP.AlgebraicGeometry.Toroidal.Saturation.Balanced
public import MMP.AlgebraicGeometry.Toroidal.Saturation.CleanPart
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealFiltration
public import MMP.AlgebraicGeometry.Resolution.BirationalTransformTriple

/-!
# Admissibility for the clean part of an ideal sheaf

Let `(W, D_W, f)` be a log smooth `B`-scheme over an SNC base `(B, D_B)`, `B` lying over a field
`k`, and let `ℐ ⊆ 𝒪_W` be an ideal sheaf with clean part `ℐ^cln = (ℐ : ℳ(ℐ))` (`cleanPart`). For
`b ≥ a ≥ 0`, every cobordant sequence on `W` which is `(ℐ^cln, b)`-admissible
(`MarkedIdeal.IsAdmissible`) is `(ℐ, a)`-admissible.

## Main results

* `MarkedIdeal.IsAdmissible.of_cleanPart`: a `(ℐ^cln, b)`-admissible cobordant sequence is
  `(ℐ, a)`-admissible when `a ≤ b`.

## Implementation notes

* Abramovich–Temkin–Włodarczyk assume `ℐ` balanced (`IsBalanced`), which is what makes
  `ℐ^cln = ℳ(ℐ)⁻¹ℐ` meaningful. With the clean part defined as the ideal quotient
  `(ℐ : ℳ(ℐ))`, one always has `ℐ ⊆ ℐ^cln`, and the argument only uses this inclusion: if
  `ℐ_k ⊆ ℐ^cln_k ⊆ J^{(k)}_b`, then on the next cobordant blow-up
  `ℐ^cln_k 𝒪 = s^b ℐ^cln_{k+1}`, so `ℐ_{k+1} = s^{-a} ℐ_k 𝒪 ⊆ s^{b-a} ℐ^cln_{k+1} ⊆ ℐ^cln_{k+1}`,
  and `J^{(k)}_b ⊆ J^{(k)}_a` (`weightedSectionIdeal_mul_le_and_antitone`). The balancedness
  hypothesis is therefore dropped.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §5.1
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private theorem idealColon_mono {X : Scheme.{u}} {A A' B B' : X.IdealSheafData} (hA : A ≤ A')
    (hB : B' ≤ B) : Resolution.idealColon A B ≤ Resolution.idealColon A' B' := by
  unfold Resolution.idealColon
  rw [Scheme.IdealSheafData.le_ofIdeals_iff]
  intro V x hx
  have hx' := Scheme.IdealSheafData.ideal_ofIdeals_le
    (fun V => Submodule.colon (A.ideal V) (B.ideal V : Set Γ(X, V))) V hx
  rw [Submodule.mem_colon] at hx' ⊢
  intro t ht
  exact Scheme.IdealSheafData.le_def.1 hA V (hx' t (Scheme.IdealSheafData.le_def.1 hB V ht))

private theorem ofIdealTop_span_pow_antitone {X : Scheme.{u}} (s : Γ(X, ⊤)) {a b : ℕ}
    (hab : a ≤ b) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ b}) ≤
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a}) := by
  refine Scheme.IdealSheafData.le_def.2 fun U => ?_
  simp only [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton]
  rw [Ideal.span_singleton_le_span_singleton, map_pow, map_pow]
  exact pow_dvd_pow _ hab

private theorem controlledTransform_mono {W W' : Scheme.{u}} (σ : W' ⟶ W) (s : Γ(W', ⊤))
    {I J : W.IdealSheafData} (hIJ : I ≤ J) {a b : ℕ} (hab : a ≤ b) :
    cobordantControlledTransform σ s I a ≤ cobordantControlledTransform σ s J b :=
  idealColon_mono (Scheme.IdealSheafData.comap_mono σ hIJ) (ofIdealTop_span_pow_antitone s hab)

namespace MarkedIdeal

private theorem isAdmissible_of_le {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {I J : W.IdealSheafData} {a b : ℕ} (hIJ : I ≤ J) (hab : a ≤ b) {ℐ' : X.IdealSheafData}
    (h : S.IsAdmissible J b ℐ') : ∃ ℐ'' : X.IdealSheafData, S.IsAdmissible I a ℐ'' ∧ ℐ'' ≤ ℐ' := by
  induction h with
  | nil hW => exact ⟨_, .nil hW, hIJ⟩
  | snoc h hadm ih =>
    obtain ⟨ℐ'', h'', hle⟩ := ih
    have hab' : ((b : ℕ) : ℤ) ≥ (a : ℤ) := by exact_mod_cast hab
    exact ⟨_, .snoc h''
      (le_trans hle (le_trans hadm ((weightedSectionIdeal_mul_le_and_antitone _ _).2 hab'))),
      controlledTransform_mono _ _ hle hab⟩

/-- Let `ℐ` be an ideal sheaf on `W` with clean part `ℐ^cln` and let `a ≤ b`. Every cobordant
sequence on `W` which is `(ℐ^cln, b)`-admissible is `(ℐ, a)`-admissible. -/
@[mmp "lem_tzn1_mk_balanced_admissible"]
public theorem IsAdmissible.of_cleanPart {k : Type u} [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {I : W.IdealSheafData} {a b : ℕ} (hab : a ≤ b)
    (h : MarkedIdeal.IsAdmissible ⟨cleanPart sB f DW I, b⟩ S) :
    MarkedIdeal.IsAdmissible ⟨I, a⟩ S := by
  obtain ⟨ℐ', hℐ'⟩ := h
  obtain ⟨ℐ'', h'', -⟩ := isAdmissible_of_le (Resolution.le_idealColon I _) hab hℐ'
  exact ⟨ℐ'', h''⟩

end MarkedIdeal

end MMP

end
