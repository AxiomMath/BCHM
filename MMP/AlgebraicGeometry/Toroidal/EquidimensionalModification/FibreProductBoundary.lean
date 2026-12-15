module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Basic
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.Analysis.Convex.RationalCone.Defs
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.AlgebraicGeometry.Toric.Boundary.Defs
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Toric.ToricBoundaryPreimage

/-!
# Pulled-back boundaries on a fibre product over an affine toric chart

Let `f_A : X_A → B_A` be a morphism of schemes, `D_{B_A} ⊆ B_A` a subset and `D'_A` a divisor on
`X_A` with `Supp D'_A = f_A⁻¹(D_{B_A})`. Let `u_1, …, u_k` be a basis of a lattice `N'` with dual
basis `u_1^*, …, u_k^*`, `τ' = cone(u_l : l ∈ S)` and `s_l = χ^{u_l^*}` on `X_{τ'}`. Let `σ''` be a
cone in `N_ℝ` and `φ : N → N'` a homomorphism with `φ_ℝ(σ'') ⊆ τ'` and `φ(v_ρ) ≠ 0` for the
primitive generator `v_ρ` of every ray `ρ ∈ σ''(1)`. Let `V₀` be a scheme with morphisms
`y : V₀ → X_{τ'}` and `Q : V₀ → B_A` such that `Q⁻¹(D_{B_A}) = V(∏_{l ∈ S} s_l ∘ y)`, and let `W`
be a scheme with morphisms `P : W → X_A ×_{B_A} V₀` and `C : W → X_{σ''} ×_{X_{τ'}} V₀` (the fibre
product of the toric morphism `X_φ` and `y`) over `V₀`. Then
`(pr_{X_A} ∘ P)⁻¹(Supp D'_A) = (pr_{X_{σ''}} ∘ C)⁻¹(∂X_{σ''})` as subsets of `W`.

## Main results

* `PointedCone.IsRationalPolyhedral.preimage_pullback_fst_supp_eq_preimage_toricBoundary_support`:
  the preimage of `Supp D'_A` under `pr_{X_A} ∘ P` equals the preimage of `∂X_{σ''}` under
  `pr_{X_{σ''}} ∘ C`.

## Implementation notes

The subset `∂X_{σ''} ×_{X_{τ'}} V₀` of the fibre product is expressed as the preimage of
`∂X_{σ''}` under the first projection. The base field `ℂ` is replaced by an arbitrary commutative
ring `k` and `ℝ` by an arbitrary linearly ordered field `𝕜`. The lattice `N` carries a perfect
pairing `p`; the lattice `N'`, classically `ℤ^k`, is any abelian group with a basis `b`, a pairing
`p'` and a dual family `b'`, and `τ' = cone(u_l : l ∈ S)` is the cone on the `b l`, `l ∈ S`, for a
finite set `S` of indices. The coordinate `s_l` is an element `s l` of `k[P_{τ'}]` whose image in
`k[M']` is `χ^{b' l}`, viewed as a global section of `X_{τ'}` through
`AlgebraicGeometry.Scheme.ΓSpecIso`; the zero locus is `AlgebraicGeometry.Scheme.zeroLocus`.

The schemes `X_A`, `B_A` need not be varieties, `D_{B_A}` need not be closed and `D'_A` need not
be reduced: only the support of `D'_A` enters.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*][AK00]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

public section

namespace MMP

universe u

/-- Vanishing of the pull-back of a global section at a point is vanishing at its image. -/
private theorem mem_zeroLocus_appTop_iff_boundary {Y X : Scheme.{u}} (f : Y ⟶ X) (a : Γ(X, ⊤))
    (y : Y) : y ∈ Y.zeroLocus {f.appTop a} ↔ f.base y ∈ X.zeroLocus {a} := by
  rw [Scheme.zeroLocus_singleton, Scheme.zeroLocus_singleton]
  have := Scheme.preimage_basicOpen f a
  have h2 : (y ∈ f ⁻¹ᵁ X.basicOpen a) ↔ f.base y ∈ X.basicOpen a := Iff.rfl
  rw [this] at h2
  simp only [Set.mem_compl_iff, SetLike.mem_coe]
  exact not_congr h2

/-- Let `f_A : X_A ⟶ B_A`, let `D'_A` be a divisor on `X_A` with `Supp D'_A = f_A⁻¹(D_{B_A})`, and
let `τ'` be the cone on the basis vectors `b l`, `l ∈ S`, with coordinates `s l = χ^{b' l}` on
`X_{τ'}`. Let `σ''` be a salient rational polyhedral cone and `φ` a homomorphism with
`φ_𝕜(σ'') ⊆ τ'` and `φ(v_ρ) ≠ 0` for the primitive generator `v_ρ` of every ray of `σ''`. If
`y : V₀ ⟶ X_{τ'}` and `Q : V₀ ⟶ B_A` satisfy `Q⁻¹(D_{B_A}) = V(∏_{l ∈ S} y^* s_l)`, and
`P : W ⟶ X_A ×_{B_A} V₀`, `C : W ⟶ X_{σ''} ×_{X_{τ'}} V₀` agree after projecting to `V₀`, then the
preimage of `Supp D'_A` under `pr_{X_A} ∘ P` is the preimage of the toric boundary `∂X_{σ''}` under
`pr_{X_{σ''}} ∘ C`. -/
@[mmp "lem_tsr_ak_upstairs_chart_boundary"]
public theorem PointedCone.IsRationalPolyhedral.preimage_pullback_fst_supp_eq_preimage_toricBoundary_support
    {k : Type u} [CommRing k] {𝕜 N N' ι : Type*} {M M' : Type u} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] [AddCommGroup M'] [AddCommGroup N']
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (p' : M' →ₗ[ℤ] N' →ₗ[ℤ] ℤ)
    (b : Module.Basis ι ℤ N') (b' : ι → M') (hb : ∀ i, p' (b' i) = b.coord i)
    (S : Finset ι) (τ' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N'))
    (hτ' : τ' = _root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)))
    {σ'' : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ'') (hσs : (σ'' : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (φ : N →ₗ[ℤ] N') (ψ : M' →ₗ[ℤ] M) (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u))
    (hφτ : Set.MapsTo (φ.baseChange 𝕜) (σ'' : Set (𝕜 ⊗[ℤ] N)) (τ' : Set (𝕜 ⊗[ℤ] N')))
    (hray : ∀ (ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)) (v : N), PointedCone.IsRayOf p ρ σ'' →
      TensorProduct.mk ℤ 𝕜 N 1 ⁻¹' (ρ : Set (𝕜 ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull 𝕜 {(1 : 𝕜) ⊗ₜ[ℤ] v} → φ v ≠ 0)
    (s : ι → supportedSubalgebra k (toricMonoid 𝕜 p' (τ' : Set (𝕜 ⊗[ℤ] N'))))
    (hs : ∀ l ∈ S, (s l : AddMonoidAlgebra k M') = AddMonoidAlgebra.of' k M' (b' l))
    {XA BA V₀ W : Scheme.{u}} (fA : XA ⟶ BA) (DBA : Set BA) (D' : Mori.Divisor XA)
    (hD' : (D'.supp : Set XA) = fA.base ⁻¹' DBA)
    (y : V₀ ⟶ affineToricVariety k 𝕜 p' (τ' : Set (𝕜 ⊗[ℤ] N'))) (Q : V₀ ⟶ BA)
    (hQ : Q.base ⁻¹' DBA =
      V₀.zeroLocus {∏ l ∈ S, y.appTop ((Scheme.ΓSpecIso _).inv.hom (s l))})
    (P : W ⟶ pullback fA Q) (C : W ⟶ pullback (toricMorphism k 𝕜 φ ψ hφψ hφτ) y)
    (hPC : P ≫ pullback.snd fA Q = C ≫ pullback.snd _ y) :
    (P ≫ pullback.fst fA Q).base ⁻¹' (D'.supp : Set XA) =
      (C ≫ pullback.fst _ y).base ⁻¹'
        ((toricBoundary k 𝕜 p σ'').support : Set (affineToricVariety k 𝕜 p σ'')) := by
  classical
  subst hτ'
  have hs' : ((∏ l ∈ S, s l : supportedSubalgebra k (toricMonoid 𝕜 p'
      (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) :
        Set (𝕜 ⊗[ℤ] N')))) : AddMonoidAlgebra k M') =
      ∏ l ∈ S, AddMonoidAlgebra.of' k M' (b' l) := by
    exact (map_prod (supportedSubalgebra k (toricMonoid 𝕜 p'
      (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) :
        Set (𝕜 ⊗[ℤ] N')))).val s S).trans (Finset.prod_congr rfl hs)
  have key := PointedCone.IsRationalPolyhedral.preimage_toricMorphism_zeroLocus_eq_toricBoundary_support
    (k := k) (𝕜 := 𝕜) p p' b b' hb S hσ hσs φ ψ hφψ hφτ hray (∏ l ∈ S, s l) hs'
  have h2 := Spec_zeroLocus_eq_zeroLocus
    (R := CommRingCat.of (supportedSubalgebra k (toricMonoid 𝕜 p'
      (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) :
        Set (𝕜 ⊗[ℤ] N'))))) ({∏ l ∈ S, s l} : Set _)
  rw [Set.image_singleton] at h2
  set a : Γ(affineToricVariety k 𝕜 p' (_root_.PointedCone.hull 𝕜
      ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) : Set (𝕜 ⊗[ℤ] N')), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (supportedSubalgebra k (toricMonoid 𝕜 p'
      (_root_.PointedCone.hull 𝕜 ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) :
        Set (𝕜 ⊗[ℤ] N')))))).inv.hom (∏ l ∈ S, s l) with ha
  have ha' : ∏ l ∈ S, y.appTop ((Scheme.ΓSpecIso _).inv.hom (s l)) = y.appTop a := by
    rw [ha, map_prod, map_prod]
  have hbd : ∀ z, (toricMorphism k 𝕜 φ ψ hφψ hφτ).base z ∈
      (affineToricVariety k 𝕜 p' (_root_.PointedCone.hull 𝕜
      ((fun l => (1 : 𝕜) ⊗ₜ[ℤ] b l) '' (S : Set ι)) : Set (𝕜 ⊗[ℤ] N'))).zeroLocus {a} ↔
      z ∈ ((toricBoundary k 𝕜 p σ'').support : Set (affineToricVariety k 𝕜 p σ'')) := by
    intro z
    rw [ha]
    refine Iff.trans ?_ (Set.ext_iff.1 key z)
    rw [h2]
    exact Iff.rfl
  rw [ha'] at hQ
  ext w
  have hα1 : fA.base ((P ≫ pullback.fst fA Q).base w) =
      Q.base ((P ≫ pullback.snd fA Q).base w) := by
    have := congrArg (fun F => F.base w) (show P ≫ pullback.fst fA Q ≫ fA =
      P ≫ pullback.snd fA Q ≫ Q by rw [pullback.condition])
    exact this
  have hcond : y.base ((P ≫ pullback.snd fA Q).base w) =
      (toricMorphism k 𝕜 φ ψ hφψ hφτ).base ((C ≫ pullback.fst _ y).base w) := by
    have := congrArg (fun F => F.base w)
      (show C ≫ pullback.snd (toricMorphism k 𝕜 φ ψ hφψ hφτ) y ≫ y =
        C ≫ pullback.fst (toricMorphism k 𝕜 φ ψ hφψ hφτ) y ≫
          toricMorphism k 𝕜 φ ψ hφψ hφτ by rw [← pullback.condition])
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hPC]
    exact this
  have hz := Set.ext_iff.1 hQ ((P ≫ pullback.snd fA Q).base w)
  rw [Set.mem_preimage, Set.mem_preimage, hD', Set.mem_preimage, hα1]
  have hz' : ((P ≫ pullback.snd fA Q).base w ∈ V₀.zeroLocus {y.appTop a}) ↔
      (C ≫ pullback.fst _ y).base w ∈
        ((toricBoundary k 𝕜 p σ'').support : Set (affineToricVariety k 𝕜 p σ'')) := by
    rw [mem_zeroLocus_appTop_iff_boundary, hcond]
    exact hbd _
  rw [← hz']
  exact hz

end MMP

end
