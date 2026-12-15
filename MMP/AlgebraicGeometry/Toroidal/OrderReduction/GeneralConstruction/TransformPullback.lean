module
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.ReducedPullback.Defs
public import MMP.AlgebraicGeometry.Toroidal.MarkedIdeal.TransformPullback

/-!
# Running transforms along reduced pullbacks

Let `B` be a base scheme over a field `k`, and let `𝔞 = (ℐ, a)` be a marked ideal on a log smooth
`B`-scheme `W` (`MarkedIdeal`). Let `σ` be an `𝔞`-admissible cobordant sequence on `W`
(`MarkedIdeal.IsAdmissible`) with labels `λ`, last stage `W_n` and running transform `ℐ_n`
(`MarkedIdeal.transform`). Let `B'` be a second base scheme over `k`, let `Y` be a log smooth
`B'`-scheme, let `g : Y → W` be a morphism, and let `(τ, μ)` be the reduced pullback of `(σ, λ)`
along `g` (`CobordantSequence.IsReducedPullback`), with last stage `Y^{(n)}` and last morphism
`h_n : Y^{(n)} → W_n`. Then the transform of `(g^*ℐ, a)` along `τ` is `(h_n^*ℐ_n, a)`.

## Main results

* `MarkedIdeal.IsAdmissible.transform_comap_of_isReducedPullback`: the transform of the
  pulled-back marked ideal `(g^*ℐ, a)` along a reduced pullback `τ = g^*σ` is the pullback
  `(h_n^*ℐ_n, a)` of the transform of `(ℐ, a)` along `σ`.

## Implementation notes

* Unlike [ATW20, §5.1], the theorem does not assume that `τ` is `(g^*ℐ, a)`-admissible: the kept
  and deleted steps of the reduced pullback are the two alternatives of
  `MarkedIdeal.IsAdmissible.transform_comap`, which needs only the admissibility of `σ`. The labels
  `λ` are arbitrary, and log smoothness of `W` and `Y` is part of the data of the cobordant
  sequences.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659][ATW20]
-/
@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

namespace MarkedIdeal

/-- **Running transforms along reduced pullbacks.** Let `σ` be a cobordant sequence on
`(W, D_W, f)` with labels `l`, ending at `X = W_n`, admissible for the marked ideal `𝔞 = (ℐ, a)`,
and let `(τ, l')` be the reduced pullback of `(σ, l)` along `g : Y ⟶ W`, ending at `Z = Y^{(n)}`,
with last morphism `h : Z ⟶ X`. Then the transform of `(g^*ℐ, a)` along `τ` is `(h^*ℐ_n, a)`. -/
@[mmp "lem_tzn1_al_general_blocks_pullback_transform"]
public theorem IsAdmissible.transform_comap_of_isReducedPullback {k : Type u} [Field k]
    {B W : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {𝔞 : MarkedIdeal W} {σ : CobordantSequence sB DB f DW n X fX DX act s}
    (hσ : 𝔞.IsAdmissible σ) {l : Fin n → Label}
    {B' Y : Scheme.{u}} {sB' : B' ⟶ Spec (.of k)} {DB' : Mori.Divisor B'} {fY : Y ⟶ B'}
    {DY : Y.IdealSheafData} {g : Y ⟶ W}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B'} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB'))}
    {t : Fin m → Γ(Z, ⊤)} {τ : CobordantSequence sB' DB' fY DY m Z fZ DZ actZ t}
    {l' : Fin m → Label} {h : Z ⟶ X}
    (H : CobordantSequence.IsReducedPullback g σ l τ l' h) :
    transform (⟨𝔞.I.comap g, 𝔞.m⟩ : MarkedIdeal Y) τ = ⟨(𝔞.transform σ).I.comap h, 𝔞.m⟩ := by
  refine hσ.transform_comap τ g h ?_
  clear hσ
  induction H with
  | nil hW hY => rfl
  | keep H comap_ne_top μ h' comp_σ appTop_s ih => exact Or.inr ⟨_, ih, comp_σ, appTop_s⟩
  | delete H comap_eq_top μ h' comp_σ appTop_s ih => exact Or.inl ⟨appTop_s, comp_σ ▸ ih⟩

end MarkedIdeal

end MMP

end
