module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.OrderReduction.CobordantSequence.PullbackComparison

/-!
# Stable ideals under a comparison of pullbacks

Let `(κ, δ, α)` be a comparison with `e` free factors (`CobordantSequence.PullbackComparison`)
between a cobordant sequence `S'` on `Y`, ending at `Z` with a morphism `h : Z → X` to the last
stage `X = W_n` of a cobordant sequence `S` on `W`, and the fibre product `P = Y ×_W X` with
projection `q : P → X`. Let `L ⊆ 𝒪_X` be an ideal which is stable under the action of the torus
`T_n` on `X`, i.e. `act^* L · 𝒪 = pr^* L · 𝒪` on `T_n × X`. Then `α^*(L 𝒪_P) = pr₁^*(L 𝒪_Z)` on
`Z × 𝔾ₘ^e`, the extension `L 𝒪_Z` being taken along `h`.

The comparison satisfies `q ∘ α = act ∘ c` for `c = (δ ∘ pr₂, h ∘ pr₁) : Z × 𝔾ₘ^e → T_n × X`
(`CobordantSequence.PullbackComparison.hom_comp_q`), and `pr ∘ c = h ∘ pr₁`.

## Main results

* `CobordantSequence.PullbackComparison.comap_comap_eq_of_comap_smul_eq`: for a `T_n`-stable ideal
  `L` of `X`, `(L.comap q).comap α = (L.comap h).comap pr₁`.

## Implementation notes

* Closed subschemes are ideal sheaves (`AlgebraicGeometry.Scheme.IdealSheafData`) and the
  extension `g^* L · 𝒪` of an ideal along a morphism `g` is `L.comap g`. Stability of `L` is the
  equation `L.comap act = L.comap pr` on `T_n × X`, as for the centres of a cobordant sequence.
* Włodarczyk states the result for coherent `L`; here `L` is any quasi-coherent ideal sheaf.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **Stable ideals under a comparison.** Let `C = (κ, δ, α)` be a comparison with `e` free
factors between the cobordant sequence `S'` on `Y` with last morphism `h : Z ⟶ X` and the fibre
product `P` of the pullback square `hP`, with projection `q : P ⟶ X`. If the ideal `L` of `X` is
stable under the action `act` of `T_n` on `X`, then `α^*(L 𝒪_P) = pr₁^*(h^* L 𝒪_Z)` on
`Z × 𝔾ₘ^e`. -/
@[mmp "lem_tzn1_al_full_pullback_stable_ideal"]
public theorem CobordantSequence.PullbackComparison.comap_comap_eq_of_comap_smul_eq
    {k : Type u} [Field k]
    {B W Y : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B}
    {f : W ⟶ B} {DW : W.IdealSheafData} {g : Y ⟶ W}
    {n : ℕ} {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {m : ℕ} {Z : Scheme.{u}} {fZ : Z ⟶ B} {DZ : Z.IdealSheafData}
    {actZ : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) m).X
      (Over.mk (fZ ≫ sB))}
    {t : Fin m → Γ(Z, ⊤)}
    {S' : CobordantSequence sB DB (g ≫ f) (DW.comap g).radical m Z fZ DZ actZ t}
    {h : Z ⟶ X} {P : Scheme.{u}} {q : P ⟶ X} {p : P ⟶ Y}
    {hP : IsPullback q p
      (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) g}
    {e : ℕ} (C : CobordantSequence.PullbackComparison g S S' h hP e)
    (L : X.IdealSheafData)
    (hL : L.comap act.smul.left = L.comap (snd _ (Over.mk (fX ≫ sB))).left) :
    (L.comap q).comap C.α.hom = (L.comap h).comap (fst (Over.mk (fZ ≫ sB))
      (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) e).X).left := by
  rw [← Scheme.IdealSheafData.comap_comp, C.hom_comp_q, Over.comp_left,
    Scheme.IdealSheafData.comap_comp, hL, ← Scheme.IdealSheafData.comap_comp,
    ← Over.comp_left, lift_snd, ← Scheme.IdealSheafData.comap_comp, Over.comp_left]
  rfl

end MMP

end
