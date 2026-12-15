module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Defs
public import MMP.AlgebraicGeometry.GoodQuotient.StableSubschemeImage
public import MMP.AlgebraicGeometry.Variety.SmoothEmbedding
public import MMP.Analysis.Convex.RationalCone.Defs

/-!
# The image of the log smooth coarse model

Consider a cobordant sequence `(W_n, T_n) → ⋯ → (W_0, 1)` (`CobordantSequence`) with composite of
blow-ups `σ_{n,0} : W_n → W_0`, a `T_n`-stable closed subscheme `Z` of `W_n` cut out by an ideal
sheaf `H`, with inclusion `j : Z → W_n`, and a coarse datum `d` for `Z`
(`CobordantSequence.CoarseDatum`). The datum provides a good quotient `π_n : W_n → Y_n` with a
projective morphism `ρ_n : Y_n → W_0` satisfying `π_n ≫ ρ_n = σ_{n,0}`, a good quotient
`π_Z : Z → Y_Z` with a closed immersion `ι : Y_Z → Y_n` satisfying `π_Z ≫ ι = j ≫ π_n`, and a
projective morphism `p : Y^tor → Y_Z` which is an isomorphism over a dense open subset of `Y_Z`.
Let `(Z♮, D♮, f♮, q)` be the log smooth coarse model of `d`
(`CobordantSequence.CoarseDatum.logSmoothCoarseModel`), so that `Z♮ = Y^tor` and `q = ρ_n ∘ ι ∘ p`.
Then `q(Z♮) = σ_{n,0}(Z)`.

Indeed, the morphism `p` is projective, hence closed, and it is an isomorphism over a dense open
subset of `Y_Z`, so its image is closed and dense: `p` is surjective. The good quotient `π_Z` is
surjective, so `ι(Y_Z) = ι(π_Z(Z)) = π_n(j(Z))`, and `ρ_n(π_n(j(Z))) = σ_{n,0}(j(Z))`.

## Main results

* `CobordantSequence.CoarseDatum.range_logSmoothCoarseModel_snd_snd`:
  the image of `q` is the image of `Z` under `σ_{n,0}`.

## Implementation notes

* The morphism `q` is the third component of the triple `(D♮, f♮, q)` returned by
  `CobordantSequence.CoarseDatum.logSmoothCoarseModel`. The closed subscheme `Z` is
  `AlgebraicGeometry.Scheme.IdealSheafData.subscheme` of `H`, with inclusion
  `AlgebraicGeometry.Scheme.IdealSheafData.subschemeι`, and `σ_{n,0}` is computed by recursion on
  the cobordant sequence, as in `CobordantSequence.CoarseDatum`. The set `σ_{n,0}(Z)` is the range
  of `j ≫ σ_{n,0}`.

## References

* D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*
* [J. Włodarczyk, *Cobordant blow-ups*](https://arxiv.org/abs/2203.03090)
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

private theorem surjective_of_isGrothendieckProjective_of_dense {Y Z : Scheme.{u}} (p : Y ⟶ Z)
    (hp : IsGrothendieckProjective p) (O : Z.Opens) (hd : Dense (O : Set Z))
    (hiso : IsIso (p ∣_ O)) : Function.Surjective p := by
  have : IsProper p := hp.isProper
  have hclosed : IsClosed (Set.range p) := p.isClosedMap.isClosed_range
  have hO : (O : Set Z) ⊆ Set.range p := by
    intro z hz
    obtain ⟨x, hx⟩ := (p ∣_ O).surjective ⟨z, hz⟩
    refine ⟨(p ⁻¹ᵁ O).ι x, ?_⟩
    have h1 : O.ι ((p ∣_ O) x) = p ((p ⁻¹ᵁ O).ι x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
    rw [← h1, hx]
    rfl
  have : closure (O : Set Z) ⊆ Set.range p := closure_minimal hO hclosed
  rw [hd.closure_eq] at this
  intro z
  exact this (Set.mem_univ z)

private theorem surjective_of_isGoodQuotient {k : Type u} [Field k] {M : Type u} [AddCommMonoid M]
    {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y} (hπ : IsGoodQuotient M π) : Function.Surjective π := by
  have h := hπ.image_support_eq_support_map ⊥
    (by rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.comap_bot])
  have hff := hπ
  obtain ⟨haff, -, hV⟩ := hff
  have hker : π.ker = ⊥ := by
    haveI : IsAffineHom π := haff
    apply Scheme.IdealSheafData.ext
    funext U
    rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (hV U.1 U.2).1
  rw [Scheme.IdealSheafData.map_bot, hker, Scheme.IdealSheafData.support_bot,
    Scheme.IdealSheafData.support_bot] at h
  intro y
  have hy : y ∈ ((⊤ : TopologicalSpace.Closeds Y) : Set Y) := trivial
  rw [← h] at hy
  obtain ⟨x, -, hx⟩ := hy
  exact ⟨x, hx⟩

private theorem range_comp_eq_of_surjective {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Function.Surjective f) : Set.range (f ≫ g) = Set.range g := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨f a, by rw [Scheme.Hom.comp_apply]⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, by rw [Scheme.Hom.comp_apply]⟩

/-- For the log smooth coarse model `(Z♮, D♮, f♮, q)` of a coarse datum `d` for `Z = H.subscheme`,
`q(Z♮) = σ_{n,0}(Z)`: the image of `q : Z♮ → W_0` is the image of `j ≫ σ_{n,0}`, where
`j = H.subschemeι` and `σ_{n,0}` is the composite of the blow-ups of the cobordant sequence. -/
@[mmp "lem_tzn1_qt_coarse_model_image"]
public theorem CobordantSequence.CoarseDatum.range_logSmoothCoarseModel_snd_snd {k : Type u}
    [Field k] {B W : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Mori.Divisor B} {f : W ⟶ B} {DW : W.IdealSheafData} {n : ℕ}
    {X : Scheme.{u}} {fX : X ⟶ B} {DX : X.IdealSheafData}
    {act : ModObj (Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
      (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n).X
      (Over.mk (fX ≫ sB))}
    {s : Fin n → Γ(X, ⊤)} {S : CobordantSequence sB DB f DW n X fX DX act s}
    {M : Type u} [AddCommGroup M]
    {φ : Mon.mk ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) ≅
      Nat.rec (motive := fun _ ↦ Mon (Over (Spec (.of k)))) (𝟙_ _)
        (fun _ G ↦ G ⊗ Mon.mk ((Spec (.of k[T;T⁻¹])).asOver (Spec (.of k)))) n}
    [actM : ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (fX ≫ sB))]
    {hφ : actM.smul = (φ.hom.hom ▷ Over.mk (fX ≫ sB)) ≫ act.smul}
    {H : X.IdealSheafData}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.mk (H.subschemeι ≫ fX ≫ sB))]
    [IsModHom ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
      (Over.homMk H.subschemeι rfl :
        Over.mk (H.subschemeι ≫ fX ≫ sB) ⟶ Over.mk (fX ≫ sB))]
    (d : S.CoarseDatum M φ hφ H) :
    Set.range d.logSmoothCoarseModel.2.2 =
      Set.range (H.subschemeι ≫
        CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
          (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S) := by
  obtain ⟨O, hOd, hOiso⟩ := d.exists_isIso_p_restrict
  have hp : Function.Surjective d.p :=
    surjective_of_isGrothendieckProjective_of_dense d.p d.isGrothendieckProjective_p O hOd hOiso
  have hπ : Function.Surjective d.πZ := surjective_of_isGoodQuotient d.isGoodQuotient_πZ
  show Set.range (d.p ≫ d.ι ≫ d.ρn) = _
  rw [range_comp_eq_of_surjective _ _ hp, ← range_comp_eq_of_surjective d.πZ _ hπ,
    reassoc_of% d.πZ_comp_ι, d.πn_comp_ρn]

end MMP

end
