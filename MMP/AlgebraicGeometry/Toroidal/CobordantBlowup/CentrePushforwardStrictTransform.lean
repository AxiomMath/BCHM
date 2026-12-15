module
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.CentrePushforward
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransformBlowup

/-!
# Strict transforms of submanifolds under pushforwards of centres

Let `(W, D_W, f)` be a log smooth `B`-scheme, `H ⊆ W` a `B`-submanifold with ideal sheaf `𝓘_H`, and
`(K, d)` a pushforward (`IsCentrePushforward`) to `W` of a pair `(K_H, d)` on `H`. Let `σ : W' → W`
be the cobordant blow-up of `W` along `K^{1/d}` (`IsCobordantBlowup`), with exceptional coordinate
`s`. Since `𝓘_H ⊆ J_1(K, d)`, the strict transform `H' = V(σ^c(𝓘_H, 1)) ⊆ W'`
(`cobordantStrictTransform`) is defined, and it is the cobordant blow-up of `H` along `K_H^{1/d}`:
the restriction `σ|_{H'}` factors through `H`, the action of `𝔾ₘ` on `W'` restricts to `H'`, and
with the restriction of `s` as exceptional coordinate these data form the cobordant blow-up of `H`
along `K_H^{1/d}`.

## Main results

* `IsCentrePushforward.isCobordantBlowup_strictTransform`: the strict transform of `H` in the
  cobordant blow-up of `W` along a pushforward `(K, d)` of `(K_H, d)` is the cobordant blow-up of
  `H` along `(K_H, d)`.

## Implementation notes

* The ground field `k` has characteristic zero; it enters through the existence of coordinates
  adapted to the submanifold `H`, which uses derivations.
* A cobordant blow-up is a characterising property of the data `(σ, s, action)`, which determines
  them up to unique isomorphism over the base, compatibly with `s` and the action. Being
  isomorphic over `H`, `𝔾ₘ`-equivariantly and compatibly with `s`, to the cobordant blow-up of
  `H` is therefore stated as: the projection `H' → H`, the restricted action and the restricted
  exceptional coordinate satisfy `IsCobordantBlowup` for `K_H^{1/d}` on `H`.
* The action on `H'` is an action on `H'` as a `k`-scheme through `H' → H → W → B → Spec k`; that
  it is the restriction of the action on `W'` is the statement that the closed immersion
  `H' → W'` is equivariant (`CategoryTheory.IsModHom`).
* That `(K_H, d)` is a centre on `H` is not needed: it follows from the equality of the ideals
  `J_e(K 𝒪_H, d) = J_e(K_H, d)` and the fact that `K 𝒪_H` is a centre on `H`.

## References

* [D. Abramovich, M. Temkin, J. Włodarczyk, *Relative desingularization and principalization of
  ideals*, arXiv:2003.03659], §4
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- The cobordant blow-up predicate only depends on the centre through its ideals of sections. -/
private theorem isCobordantBlowup_congr {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (.of k)} {K K' : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hKK : ∀ e : ℤ, weightedSectionIdeal K d e = weightedSectionIdeal K' d e)
    (h : IsCobordantBlowup p K d σ s) : IsCobordantBlowup p K' d σ s := by
  have hR : weightedReesAlgebra K' d = weightedReesAlgebra K d := by
    funext U
    ext f
    exact forall_congr' fun e => by rw [hKK e]
  have hV : weightedReesVertexIdeal K' d = weightedReesVertexIdeal K d := by
    funext U
    simp only [weightedReesVertexIdeal, congrFun hR U]
  refine ⟨h.smul_comp, fun U => ?_⟩
  have := h.exists_chart U
  rw [hR, hV]
  exact this

/-- Let `(K, d)` be a pushforward of `(K_H, d)` from the `B`-submanifold `H` of the log smooth
`B`-scheme `W`, and let `σ : W' ⟶ W` with exceptional coordinate `s` be the cobordant blow-up of
`W` along `K^{1/d}`. Then the strict transform `H'` of `H` is the cobordant blow-up of `H` along
`K_H^{1/d}`: there is a morphism `σ_H : H' ⟶ H` lifting `σ|_{H'}` and an action of `𝔾ₘ` on `H'`
for which `H' ⟶ W'` is equivariant, such that `σ_H`, the restriction of `s` to `H'` and this action
form the cobordant blow-up of `H` along `K_H^{1/d}`. -/
@[mmp "lem_tzn1_cb_pushforward_restricts"]
public theorem IsCentrePushforward.isCobordantBlowup_strictTransform {k : Type u} [Field k]
    [CharZero k] {B W W' : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B}
    {DW : W.IdealSheafData} {H : W.IdealSheafData} {KH : H.subscheme.IdealSheafData}
    {K : W.IdealSheafData} {d l : ℕ} (hW : IsLogSmoothOver sB DB f DW)
    (hH : IsSubmanifoldOverBase sB DB f DW H l) (hK : IsCentrePushforward sB DB f DW H KH K d)
    {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ f ≫ sB))]
    (hσ : IsCobordantBlowup (f ≫ sB) K d σ s) :
    ∃ (σH : (cobordantStrictTransform σ s H).subscheme ⟶ H.subscheme)
      (hσH : σH ≫ H.subschemeι = (cobordantStrictTransform σ s H).subschemeι ≫ σ)
      (_ : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.mk (σH ≫ H.subschemeι ≫ f ≫ sB))),
      IsModHom ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
        (Over.homMk (cobordantStrictTransform σ s H).subschemeι
            (by simp only [Over.mk_hom]; rw [reassoc_of% hσH]) :
          Over.mk (σH ≫ H.subschemeι ≫ f ≫ sB) ⟶ Over.mk (σ ≫ f ≫ sB)) ∧
      IsCobordantBlowup (H.subschemeι ≫ f ≫ sB) KH d σH
        ((cobordantStrictTransform σ s H).subschemeι.appTop s) := by
  obtain ⟨σH, hσH, inst, hact, hbl, -⟩ :=
    hH.exists_isCobordantBlowup_cobordantStrictTransform hW hK.isToroidalCentre hσ
      (by simpa using hK.le_weightedSectionIdeal_one)
  letI inst' : ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))
    (Over.mk (σH ≫ H.subschemeι ≫ f ≫ sB)) := inst
  refine ⟨σH, hσH, inst', ⟨?_⟩, ?_⟩
  · ext1
    exact hact
  · exact isCobordantBlowup_congr hK.weightedSectionIdeal_comap hbl

end MMP

end
