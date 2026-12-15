module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Defs
public import MMP.AlgebraicGeometry.Toroidal.Quotient.CoarseModel.Factorization
public import MMP.AlgebraicGeometry.GoodQuotient.StableSubschemeImage

/-!
# The log smooth coarse model maps boundary preimages into the boundary

Let `k` be a field, `B` a scheme over `k`, `W_0` a scheme and `f : W_0 → B` a morphism of schemes.
Consider a cobordant sequence (`CobordantSequence`) `(W_n, T_n) → ⋯ → (W_0, 1)` over `f`, a chain
of cobordant blow-ups `σ_i : W_i → W_{i-1}`, in which `T_n = 𝔾_m^n` is the split torus of rank `n`
acting on `W_n`, `1` is the trivial group acting on `W_0`, `D_{W_n}` is the boundary of `W_n` and
`σ_{n,0} = σ_1 ∘ ⋯ ∘ σ_n : W_n → W_0`. Let `j : Z → W_n` be a `T_n`-stable closed subscheme and let
`(Z♮, D♮, f♮, q)` be the log smooth coarse model
(`CobordantSequence.CoarseDatum.logSmoothCoarseModel`) of a coarse datum for `Z`: a scheme `Z♮`
with boundary `D♮`, a morphism `q : Z♮ → W_0` and its composite `f♮ = f ∘ q : Z♮ → B`. If `F ⊆ W_0`
is a subset with `σ_{n,0}⁻¹(F) ∩ Z ⊆ D_{W_n}`, then `q⁻¹(F) ⊆ D♮`.

A coarse datum for `Z` provides a normalized blow-up `b : Z^tor → Z`, a torific boundary `D^tor`
on `Z^tor` containing `b⁻¹(D_Z)`, where `D_Z = D_{W_n} ∩ Z`, and a good quotient
`π^tor : Z^tor → Z♮` (`CobordantSequence.CoarseDatum.πtor`) with `q ∘ π^tor = σ_{n,0} ∘ j ∘ b`; the
boundary `D♮` is the closure of `π^tor(D^tor)`. A point `y ∈ q⁻¹(F)` is `π^tor(z')` for some
`z' ∈ Z^tor`, as a good quotient is surjective; then `σ_{n,0}(j(b(z'))) = q(y) ∈ F`, so
`b(z') ∈ D_Z`, hence `z' ∈ D^tor` and `y ∈ π^tor(D^tor) ⊆ D♮`.

## Main results

* `CobordantSequence.CoarseDatum.preimage_logSmoothCoarseModel_subset_support`:
  `q⁻¹(F) ⊆ D♮` whenever `σ_{n,0}⁻¹(F) ∩ Z ⊆ D_{W_n}`.

## Implementation notes

* `F` is an arbitrary subset of `W_0`, not necessarily closed.
* `Z` is given by its ideal sheaf `H`, so the underlying set of `Z` in `W_n` is `H.support`, and
  the condition `σ_{n,0}⁻¹(F) ∩ Z ⊆ D_{W_n}` is stated as `σ_{n,0}⁻¹(F) ∩ H.support ⊆ D_{W_n}`.
  The composite `σ_{n,0}` is defined by recursion (`CobordantSequence.rec`) on the cobordant
  sequence.
* `q` and `D♮` are the components `.2.2` and `.1` of
  `CobordantSequence.CoarseDatum.logSmoothCoarseModel`.

## References

* [D. Abramovich, M. Temkin, *Torification of diagonalizable group actions on toroidal schemes*],
  arXiv:1407.2629
* [J. Włodarczyk, *Cobordant blow-ups*], arXiv:2203.03090
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial

universe u

namespace MMP

/-- A good quotient is surjective. -/
private theorem surjective_of_isGoodQuotient {k : Type u} [Field k]
    {M : Type u} [AddCommMonoid M] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X]
    {Y : Scheme.{u}} {π : X.left ⟶ Y}
    (hπ : IsGoodQuotient M π) : Function.Surjective π := by
  have hI : (⊥ : X.left.IdealSheafData).comap
        (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k)))
          (X := X)).left =
      (⊥ : X.left.IdealSheafData).comap
        (snd ((Spec (.of (AddMonoidAlgebra k M))).asOver (Spec (.of k))) X).left := by
    rw [Scheme.IdealSheafData.comap_bot, Scheme.IdealSheafData.comap_bot]
  have h := hπ.image_support_eq_support_map ⊥ hI
  haveI : IsAffineHom π := hπ.1
  have hker : (⊥ : X.left.IdealSheafData).map π = ⊥ := by
    ext U a
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom, Scheme.IdealSheafData.ideal_bot,
      Scheme.IdealSheafData.ideal_bot]
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    constructor
    · intro ha
      exact (hπ.2.2 U.1 U.2).1 (by rw [ha]; exact (map_zero _).symm)
    · intro ha; rw [ha]; exact map_zero _
  rw [hker, Scheme.IdealSheafData.support_bot, Scheme.IdealSheafData.support_bot] at h
  intro y
  have : y ∈ ((⊤ : TopologicalSpace.Closeds Y) : Set Y) := trivial
  rw [← h] at this
  obtain ⟨x, -, hx⟩ := this
  exact ⟨x, hx⟩

/-- **The coarse model puts boundary preimages into the boundary.** For the log smooth coarse model
`(Z♮, D♮, f♮, q)` of a coarse datum `d` for `Z = H.subscheme`, and a subset `F ⊆ W_0` with
`σ_{n,0}⁻¹(F) ∩ Z ⊆ D_{W_n}`, where `σ_{n,0}` is the composite of the blow-ups of the cobordant
sequence, one has `q⁻¹(F) ⊆ D♮`. -/
@[mmp "lem_tzn1_qt_coarse_model_boundary"]
public theorem CobordantSequence.CoarseDatum.preimage_logSmoothCoarseModel_subset_support
    {k : Type u} [Field k] {B W : Scheme.{u}}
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
    (d : S.CoarseDatum M φ hφ H) {F : Set W}
    (hF : (CobordantSequence.rec (motive := fun _ X _ _ _ _ _ ↦ X ⟶ W)
        (fun _ ↦ 𝟙 W) (fun {_ _ _ _ _ _} _ _ _ _ _ _ {_} σ _ _ _ _ _ _ _ ih ↦ σ ≫ ih) S).base ⁻¹'
          F ∩ H.support ⊆ DX.support) :
    d.logSmoothCoarseModel.2.2.base ⁻¹' F ⊆ d.logSmoothCoarseModel.1.support := by
  intro y hy
  have hs : Function.Surjective d.πtor.base := by
    letI := d.actTor
    exact surjective_of_isGoodQuotient d.isGoodQuotient_πtor
  obtain ⟨z, rfl⟩ := hs y
  have hfac := congr(($(d.πtor_comp_logSmoothCoarseModel_snd_snd).base) z)
  rw [Scheme.Hom.comp_base, TopCat.comp_app] at hfac
  have hmem : d.logSmoothCoarseModel.2.2 (d.πtor z) ∈ F := hy
  rw [hfac] at hmem
  simp only [Scheme.Hom.comp_apply] at hmem
  have hjm := hF ⟨hmem, by rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨_, rfl⟩⟩
  have hbz : (normalizedBlowUp (torificIdeal (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l)
      d.finite_irreducibleComponents) z ∈ ((DX.comap H.subschemeι).radical.support : Set H.subscheme) := by
    rw [Scheme.IdealSheafData.support_radical, Scheme.IdealSheafData.support_comap]
    exact hjm
  have hz : z ∈ ((torificBoundary (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l
        d.finite_irreducibleComponents (DX.comap H.subschemeι).radical).support : Set _) := by
    unfold torificBoundary
    rw [Scheme.IdealSheafData.support_radical]
    refine Scheme.IdealSheafData.support_antitone inf_le_left ?_
    rw [Scheme.IdealSheafData.support_comap]
    exact hbz
  have h1 : d.logSmoothCoarseModel.1 = Scheme.IdealSheafData.vanishingIdeal
      (TopologicalSpace.Closeds.closure (d.πtor.base ''
        (torificBoundary (Over.mk (H.subschemeι ≫ fX ≫ sB)) d.πZ d.l
          d.finite_irreducibleComponents (DX.comap H.subschemeι).radical).support)) := rfl
  rw [h1]
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_closure]
  exact subset_closure ⟨z, hz, rfl⟩

end MMP
