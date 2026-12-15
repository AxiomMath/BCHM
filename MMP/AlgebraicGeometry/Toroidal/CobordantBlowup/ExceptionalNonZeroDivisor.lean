module
public import Mathlib.Algebra.Field.Defs
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Defs
import all MMP.AlgebraicGeometry.Toroidal.CobordantBlowup.Sequence.AdmissibleSmoothPullback

/-!
# The exceptional coordinate of a cobordant blow-up is a non-zero-divisor

Let `W` be a scheme over a field `k`, `K ⊆ 𝒪_W` an ideal sheaf, `d` a natural number, and
`σ : W' ⟶ W` a cobordant blow-up of `W` along `J = K^{1/d}`, with exceptional coordinate `s`
(`IsCobordantBlowup`), and let `h : X ⟶ W'` be a flat morphism. Then for every open `O ⊆ X` the
restriction of `h^* s` to `O` is a non-zero-divisor of `𝒪_X(O)`.

Over an affine open `U ⊆ W`, `σ⁻¹(U)` is an open subscheme of `Spec A(J)(U)` with `s = T`, where
`A(J)(U) ⊆ 𝒪_W(U)[T, T⁻¹]` is the sections over `U` of the Rees algebra of `J`
(`weightedReesAlgebra`), and `T` is a non-zero-divisor of `A(J)(U)`, being a unit of the Laurent
polynomial ring. Multiplication by `s` is therefore injective on `𝒪_{W'}`, and stays injective
after the exact pullback along the flat morphism `h`.

## Main results

* `IsCobordantBlowup.appLE_mem_nonZeroDivisors`: for a flat `h : X ⟶ W'` and an open `O ⊆ X`,
  the restriction of `h^* s` to `O` lies in `nonZeroDivisors Γ(X, O)`.

## Implementation notes

* In [wlodarczyk2020] the scheme `W` is log smooth and `J` is a centre. Neither hypothesis is
  assumed here: the result holds for every cobordant blow-up, by the local description of
  `σ⁻¹(U)` as an open subscheme of `Spec A(J)(U)`.

## References

* [J. Włodarczyk, *Functorial resolution except for toroidal locus. Toroidal
  compactification*][wlodarczyk2020]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- **The exceptional coordinate is a non-zero-divisor.** Let `σ : W' ⟶ W` be the cobordant
blow-up of `W` along `K^{1/d}` with exceptional coordinate `s`, and `h : X ⟶ W'` a flat morphism.
Then for every open `O ⊆ X` the restriction of `h^* s` to `O` is a non-zero-divisor of
`Γ(X, O)`. -/
@[mmp "lem_tzn1_al_full_pullback_s_regular"]
public theorem IsCobordantBlowup.appLE_mem_nonZeroDivisors {k : Type u} [Field k]
    {W W' X : Scheme.{u}} {p : W ⟶ Spec (.of k)} {K : W.IdealSheafData} {d : ℕ} {σ : W' ⟶ W}
    {s : Γ(W', ⊤)}
    [ModObj ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k))) (Over.mk (σ ≫ p))]
    (hσ : IsCobordantBlowup p K d σ s) (h : X ⟶ W') [Flat h] (O : X.Opens) :
    h.appLE ⊤ O le_top s ∈ nonZeroDivisors Γ(X, O) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro t ht
  refine TopCat.Presheaf.IsSheaf.section_ext X.sheaf.property ?_
  intro x hx
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := (h ≫ σ) x) (U := (⊤ : W.Opens)) trivial
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset
    (x := h x) (U := σ ⁻¹ᵁ U) hxU
  obtain ⟨V', hV', hxV', hV'sub⟩ := exists_isAffineOpen_mem_and_subset
    (x := x) (U := O ⊓ h ⁻¹ᵁ V) ⟨hx, hxV⟩
  have hV'O : V' ≤ O := fun a ha => (hV'sub ha).1
  have hV'V : V' ≤ h ⁻¹ᵁ V := fun a ha => (hV'sub ha).2
  refine ⟨V', hV'O, hxV', ?_⟩
  have hs := restrict_mem_nonZeroDivisors hσ ⟨U, hU⟩ V hV (fun a ha => hVU ha)
  have hfl : RingHom.Flat (h.appLE V V' hV'V).hom :=
    HasRingHomProperty.appLE @Flat h inferInstance ⟨V, hV⟩ ⟨V', hV'⟩ hV'V
  have h1 := mem_nonZeroDivisors_of_flat _ hfl hs
  have h2 : (h.appLE V V' hV'V).hom (W'.presheaf.map (homOfLE le_top).op s) =
      X.presheaf.map (homOfLE hV'O).op (h.appLE ⊤ O le_top s) := by
    have e1 := Scheme.Hom.map_appLE h (U := V) (U' := ⊤) hV'V (homOfLE le_top).op
    have e2 := Scheme.Hom.appLE_map h (U := ⊤) (V := O) (V' := V') le_top (homOfLE hV'O).op
    have e1' := congrArg (fun F => F.hom s) e1
    have e2' := congrArg (fun F => F.hom s) e2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1' e2'
    rw [e1', ← e2']
  rw [h2] at h1
  change (X.presheaf.map (homOfLE hV'O).op).hom t = (X.presheaf.map (homOfLE hV'O).op).hom 0
  rw [map_zero]
  apply (mem_nonZeroDivisors_iff_right.1 h1)
  rw [← map_mul, ht, map_zero]

end MMP

end
