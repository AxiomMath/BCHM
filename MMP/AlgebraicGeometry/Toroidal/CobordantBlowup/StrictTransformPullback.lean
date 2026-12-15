module
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.AdmissibleCentre
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.StrictTransform
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalNonZeroDivisor
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.ExceptionalDivisibility
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Centre.WeightedSectionIdealBaseChange

/-!
# Strict transforms pull back along morphisms of cobordant blow-ups

Let `σ : W' ⟶ W` be the cobordant blow-up of `W` along `J = K^{1/d}`, with exceptional coordinate
`s` (`IsCobordantBlowup`), and let `H ⊆ W` be a closed subscheme with `𝓘_H ⊆ J_1(K, d)`
(`IsAdmissibleFor K d 𝓘_H 1`). Let `h : Y ⟶ W` be a morphism, `σ_Y : Y' ⟶ Y` a cobordant
blow-up of `Y` along `(K 𝒪_Y)^{1/d}` with exceptional coordinate `s_Y`, and `h' : Y' ⟶ W'` a
morphism with `σ ∘ h' = h ∘ σ_Y` and `h'^* s = s_Y`. Then `H_Y = V(𝓘_H 𝒪_Y)` satisfies
`𝓘_{H_Y} ⊆ J_1(K 𝒪_Y, d)`, and the strict transforms correspond:
`σ^c(𝓘_H, 1) 𝒪_{Y'} = σ_Y^c(𝓘_{H_Y}, 1)` (`cobordantStrictTransform`).

For a section `x` of `𝓘_H`, `x s^{-1}` is a section of `𝒪_{W'}` with `s · x s^{-1} = σ^* x`, and
likewise `(h^* x) s_Y^{-1}` is a section of `𝒪_{Y'}`; pulling back along `h'`, both
`h'^*(x s^{-1})` and `(h^* x) s_Y^{-1}` multiply by `s_Y` to `σ_Y^* h^* x`, and `s_Y` is a
non-zero-divisor on every open of `Y'` (`IsCobordantBlowup.appLE_mem_nonZeroDivisors`).

## Main results

* `IsCobordantBlowup.comap_cobordantStrictTransform`: `𝓘_H 𝒪_Y ⊆ J_1(K 𝒪_Y, d)` and
  `(σ^c(𝓘_H, 1)) 𝒪_{Y'} = σ_Y^c(𝓘_H 𝒪_Y, 1)`.

## Implementation notes

* Włodarczyk assumes that `(K, d)` is a centre on a log smooth `B`-scheme `W`, that `H` is a
  `B`-submanifold, that `Y` is a log smooth `B'`-scheme and that `(K 𝒪_Y, d)` is a centre on `Y`.
  Of these hypotheses the argument only uses `d > 0` (part of being a centre), so only that is
  assumed; `W` and `Y` are schemes over a field `k` through arbitrary morphisms `p` and `pY`, as
  needed to form the cobordant blow-ups with their `𝔾ₘ`-actions.
* The extension `ℐ 𝒪_Y` of an ideal sheaf along `h` is
  `AlgebraicGeometry.Scheme.IdealSheafData.comap`, and the strict transform `σ^c(𝓘_H, 1)` is
  `cobordantStrictTransform σ s 𝓘_H`, an abbreviation of the controlled transform
  `cobordantControlledTransform σ s 𝓘_H 1`. Włodarczyk's final claim, that `V(𝓘_{H'_1} 𝒪_{Y'})`
  is the strict transform of `H_Y` when `H_Y` is a `B'`-submanifold, is the second conjunct read
  through this definition.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal compactification*]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

open Stacks.Divisors

/-- The exceptional coordinate of a cobordant blow-up is a non-zero-divisor: `V(s^a)` is an
effective Cartier divisor. -/
private theorem isEffectiveCartierDivisor_exceptional_aux {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W}
    {s : Γ(W', ⊤)} [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (a : ℕ) :
    IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a})) := by
  refine isEffectiveCartierDivisor_of_forall_mem_support _ fun x _ => ?_
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := x) (U := (⊤ : W'.Opens)) trivial
  refine ⟨⟨V, hV⟩, W'.presheaf.map (homOfLE le_top).op s ^ a, hxV, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, Set.image_singleton, map_pow]
  · have h1 := hσ.appLE_mem_nonZeroDivisors (𝟙 W') V
    have h2 : W'.presheaf.map (homOfLE le_top).op s ∈ nonZeroDivisors Γ(W', V) := by
      have e : (𝟙 W' : W' ⟶ W').appLE ⊤ V le_top s =
          W'.presheaf.map (homOfLE le_top).op s := by
        simp [Scheme.Hom.appLE]
      rwa [e] at h1
    exact Submonoid.pow_mem _ h2 a

private theorem idealColon_eq_colon_aux {X : Scheme.{u}} (A B : X.IdealSheafData)
    (hB : IsEffectiveCartierDivisor B) :
    Resolution.idealColon A B = A.colon B (fg_ideal_of_isEffectiveCartierDivisor B hB) :=
  Scheme.IdealSheafData.ofIdeals_ideal (A.colon B _)

private theorem idealColon_mul_cancel_left_aux {X : Scheme.{u}} (D J : X.IdealSheafData)
    (hD : IsEffectiveCartierDivisor D) : Resolution.idealColon (D * J) D = J := by
  rw [idealColon_eq_colon_aux _ _ hD]
  choose U hU hxU b hb hgen using
    fun x : X => exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD x
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun x : X => (⟨U x, hU x⟩ : X.affineOpens))
    (top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 ⟨z, hxU z⟩) fun x => ?_
  rw [Scheme.IdealSheafData.ideal_colon, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hgen x]
  ext d
  rw [Ideal.colon_span, Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton_mul]
  exact ⟨fun ⟨z, hz, hzd⟩ => ((hb x).left (show b x * d = b x * z by rw [hzd]; ring)) ▸ hz,
    fun hd => ⟨d, hd, mul_comm _ _⟩⟩

/-- The quotient by an effective Cartier divisor `D ⊇ A` commutes with pulling back along any
morphism `f` for which `f⁻¹D` is again an effective Cartier divisor. -/
private theorem idealColon_comap_aux {X Y : Scheme.{u}} (f : Y ⟶ X) {A D : X.IdealSheafData}
    (hD : IsEffectiveCartierDivisor D) (hfD : IsEffectiveCartierDivisor (D.comap f))
    (hAD : A ≤ D) : Resolution.idealColon (A.comap f) (D.comap f) =
      (Resolution.idealColon A D).comap f := by
  conv_lhs => rw [← mul_colon_eq_of_isEffectiveCartierDivisor D A hD hAD,
    AlgebraicGeometry.comap_mul, idealColon_mul_cancel_left_aux _ _ hfD]
  rw [idealColon_eq_colon_aux _ _ hD]

/-- The inverse image of the ideal sheaf generated by `s ^ a` is generated by `h^* s ^ a`. -/
private theorem comap_ofIdealTop_span_pow_aux {X Z : Scheme.{u}} (h : Z ⟶ X) (s : Γ(X, ⊤))
    (a : ℕ) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s ^ a})).comap h =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {h.appTop s ^ a}) := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (ι := {V : Z.affineOpens // ∃ U : X.affineOpens, V.1 ≤ h ⁻¹ᵁ U.1}) (fun V => V.1) ?_ ?_
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
      (x := h x) (U := (⊤ : X.Opens)) trivial
    obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
      (x := x) (U := h ⁻¹ᵁ U) hxU
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨V, hV⟩, ⟨U, hU⟩, hVU⟩, hxV⟩
  · rintro ⟨V, U, hVU⟩
    rw [Stacks.IdealSheaf.ideal_comap_appLE _ h U V hVU, Scheme.IdealSheafData.ofIdealTop_ideal,
      Scheme.IdealSheafData.ofIdealTop_ideal]
    simp only [Ideal.map_span, Set.image_singleton, map_pow]
    congr 3
    have e1 := congrArg (fun φ => φ.hom s)
      (Scheme.Hom.map_appLE h hVU (homOfLE (le_top : U.1 ≤ ⊤)).op)
    refine e1.trans ?_
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, CommRingCat.comp_apply]
    rfl

/-- The controlled transform commutes with pullback along `h'` over a morphism of the bases, when
`h'^* s' = tY`, and the exceptional divisors upstairs and downstairs are effective Cartier. -/
private theorem comap_cobordantControlledTransform_aux {X X' Z₀ Z₁ : Scheme.{u}}
    (σ' : X' ⟶ X) (s' : Γ(X', ⊤)) (ℐ : X.IdealSheafData) (a : ℕ)
    (hD : IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a})))
    (hle : ℐ.comap σ' ≤ Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a}))
    (σY : Z₁ ⟶ Z₀) (tY : Γ(Z₁, ⊤))
    (hY : IsEffectiveCartierDivisor (Scheme.IdealSheafData.ofIdealTop (Ideal.span {tY ^ a})))
    (h₁ : Z₀ ⟶ X) (h' : Z₁ ⟶ X') (hcomm : h' ≫ σ' = σY ≫ h₁) (hs : h'.appTop s' = tY) :
    cobordantControlledTransform σY tY (ℐ.comap h₁) a =
      (cobordantControlledTransform σ' s' ℐ a).comap h' := by
  have hDc : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {s' ^ a})).comap h' =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {tY ^ a}) := by
    rw [comap_ofIdealTop_span_pow_aux, hs]
  have h1 := idealColon_comap_aux h' hD (hDc ▸ hY) hle
  rw [hDc, ← Scheme.IdealSheafData.comap_comp] at h1
  rw [← h1, hcomm, Scheme.IdealSheafData.comap_comp]

/-- **Strict transforms pull back along morphisms of cobordant blow-ups.** Let `σ : W' ⟶ W` be the
cobordant blow-up of `W` along `K^{1/d}`, `d > 0`, with exceptional coordinate `s`, and let `H` be
an ideal sheaf on `W` with `H ⊆ J_1(K, d)`. Let `h : Y ⟶ W` be a morphism, `σY : Y' ⟶ Y` a
cobordant blow-up of `Y` along `(K 𝒪_Y)^{1/d}` with exceptional coordinate `sY`, and `h' : Y' ⟶ W'`
with `h' ≫ σ = σY ≫ h` and `h'^* s = sY`. Then `H 𝒪_Y ⊆ J_1(K 𝒪_Y, d)`, and the pullback along `h'`
of the strict transform `σ^c(H, 1)` is the strict transform `σY^c(H 𝒪_Y, 1)`. -/
@[mmp "lem_tzn1_al_pushforward_pullback_strict_transform"]
public theorem IsCobordantBlowup.comap_cobordantStrictTransform {k : Type u} [Field k]
    {W W' Y Y' : Scheme.{u}} {p : W ⟶ Spec (.of k)} {pY : Y ⟶ Spec (.of k)}
    {K : W.IdealSheafData} {d : ℕ} (hd : 0 < d) {σ : W' ⟶ W} {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) {H : W.IdealSheafData} (hHJ : IsAdmissibleFor K d H 1)
    (h : Y ⟶ W) {σY : Y' ⟶ Y} {sY : Γ(Y', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σY ≫ pY))]
    (hσY : IsCobordantBlowup pY (K.comap h) d σY sY) (h' : Y' ⟶ W')
    (hcomm : h' ≫ σ = σY ≫ h) (hs : h'.appTop s = sY) :
    IsAdmissibleFor (K.comap h) d (H.comap h) 1 ∧
      (cobordantStrictTransform σ s H).comap h' = cobordantStrictTransform σY sY (H.comap h) := by
  refine ⟨?_, ?_⟩
  · change H.comap h ≤ weightedSectionIdeal (K.comap h) d 1
    exact (Scheme.IdealSheafData.comap_mono h hHJ).trans (comap_weightedSectionIdeal_le h K hd 1)
  · exact (comap_cobordantControlledTransform_aux σ s H 1
      (isEffectiveCartierDivisor_exceptional_aux hσ 1) (hσ.comap_le_ofIdealTop_span_pow hHJ)
      σY sY (isEffectiveCartierDivisor_exceptional_aux hσY 1) h h' hcomm hs).symm

end MMP

end
