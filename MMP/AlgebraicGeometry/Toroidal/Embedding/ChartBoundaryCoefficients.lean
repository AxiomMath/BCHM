module
public import MMP.AlgebraicGeometry.Toroidal.Embedding.Defs
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormOrder
public import MMP.AlgebraicGeometry.Toric.Boundary.UnionToricDivisors
public import MMP.AlgebraicGeometry.Toric.Divisor.IsPrimeDivisor

/-!
# Boundary coefficients of a toroidal embedding in a toric chart

Let `U ⊆ X` be a toroidal embedding over a field `k` with boundary divisor `D_U`. Let `N` be a
lattice with dual lattice `M`, let `σ ⊆ N_ℝ` be a strictly convex rational polyhedral cone with
monoid `P_σ = σ^∨ ∩ M`, and let `X_σ = Spec k[P_σ]` be its affine toric variety, with toric
boundary `∂X_σ`. Fix a basis `b = (m₁, …, mₙ)` of `M` and let
`θ = dχ^{m₁}/χ^{m₁} ∧ ⋯ ∧ dχ^{mₙ}/χ^{mₙ}` be its logarithmic form. For a prime divisor `E` write
`η_E` for its generic point and `ord_E` for the order of vanishing along `E`. Suppose a scheme `W`
has morphisms `g : W → X` and `c : W → X_σ` with `g⁻¹(X ∖ U) = c⁻¹(∂X_σ)`. If `Γ'`, `Γ`, `Γ''`
are prime divisors of `W`, `X`, `X_σ` with `g(η_{Γ'}) = η_Γ` and `c(η_{Γ'}) = η_{Γ''}`, then the
coefficient of `Γ` in `D_U` is `-ord_{Γ''}(θ)`.

Both sides take only the values `0` and `1`: the coefficient of `Γ` in `D_U` is `1` exactly when
`Γ ⊆ X ∖ U`, and `ord_{Γ''}(θ) = -1` exactly when `Γ''` is the toric divisor `D_ρ` of a ray `ρ` of
`σ`, that is, when `Γ'' ⊆ ∂X_σ`. The two conditions match, since `η_{Γ'}` either lies in
`g⁻¹(X ∖ U) = c⁻¹(∂X_σ)` or does not.

## Main results

* `IsToroidalEmbedding.boundaryDivisor_apply_eq_neg_ordForm_logForm`: the coefficient of `Γ` in
  `Mori.boundaryDivisor U` equals `-ord_{Γ''}(θ)`, where `θ = logForm k K b` is the logarithmic
  form of `b` in the function field `K = k(X_σ)`.

## Implementation notes

* The ground field `k` is an arbitrary field, and `σ ⊆ 𝕜 ⊗[ℤ] N` for a linearly ordered field
  `𝕜`, the lattice being encoded by a perfect pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`. The function field
  `k(X_σ)` is identified with the fraction field of `k[M]` through a ring homomorphism
  `φ : k[M] → k(X_σ)` extending the canonical map on `k[P_σ]`, and `IsIntegral X_σ` and
  `IsLocallyNoetherian X_σ` are instance arguments.
* `W` is an arbitrary scheme and `g`, `c` are arbitrary morphisms; the hypotheses on them are the
  conditions on generic points and the equality `g⁻¹(X ∖ U) = c⁻¹(∂X_σ)`.
* `∂X_σ` enters through the underlying set of the ideal sheaf `toricBoundary k 𝕜 p σ`, and `X ∖ U`
  is the complement of the underlying set of `U`.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73]
* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §8.2
-/

open TensorProduct AlgebraicGeometry CategoryTheory

public section

namespace MMP

universe u

/-- If the generic point of a prime divisor `E` lies on a prime divisor `P`, then `E = P`:
both have codimension one. -/
private theorem primeDivisor_eq_of_genericPoint_mem_support {X : Scheme.{u}}
    {E P : Mori.PrimeDivisor X} (hE : E.genericPoint ∈ P.support) : E = P := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hE
  have hle : E.genericPoint ≤ P.genericPoint := specializes_iff_mem_closure.mpr hE
  by_contra hne
  have hlt : E.genericPoint < P.genericPoint := lt_of_le_not_ge hle fun h =>
    hne (AlgebraicGeometry.PrimeDivisor.genericPoint_injective
      (Specializes.antisymm (show E.genericPoint ⤳ P.genericPoint from h)
        (show P.genericPoint ⤳ E.genericPoint from hle)).eq)
  have h2 := Order.coheight_add_one_le hlt
  rw [MMP.Mori.PrimeDivisor.coheight_genericPoint,
    MMP.Mori.PrimeDivisor.coheight_genericPoint] at h2
  exact absurd h2 (by decide)

/-- The generic point of a prime divisor lies in its support. -/
private theorem genericPoint_mem_support {X : Scheme.{u}} (E : Mori.PrimeDivisor X) :
    E.genericPoint ∈ E.support := by
  rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure]
  exact subset_closure rfl

open scoped Classical in
/-- The coefficient of a prime divisor in the boundary of `U` is `1` if its generic point lies
outside `U` and `0` otherwise, when `X ∖ U` is the support of the boundary. -/
private theorem boundaryDivisor_apply_of_supp {X : Scheme.{u}} {U : X.Opens}
    (h : (Mori.boundaryDivisor U).supp = U.compl) (Γ : Mori.PrimeDivisor X) :
    Mori.boundaryDivisor U Γ = if Γ.genericPoint ∈ (U : Set X)ᶜ then 1 else 0 := by
  set S : Set (Mori.PrimeDivisor X) := {E | Maximal (fun W : Set X => IsIrreducible W ∧
    W ⊆ (𝟙 X : X ⟶ X).base ⁻¹' ((U.compl : TopologicalSpace.Closeds X) : Set X)) E.support}
    with hS
  have hD : Mori.boundaryDivisor U = ∑ᶠ E ∈ S, Finsupp.single E (1 : ℤ) := rfl
  have hSmem : ∀ E ∈ S, E.genericPoint ∈ (U : Set X)ᶜ := by
    intro E hE
    have hE' := hE
    rw [hS, Set.mem_setOf_eq] at hE'
    exact hE'.prop.2 (genericPoint_mem_support E)
  have hSfin : S.Finite := by
    by_contra hinf
    have h0 : Mori.boundaryDivisor U = 0 := by
      rw [hD]
      apply finsum_mem_eq_zero_of_infinite
      have : S ∩ Function.support (fun E : Mori.PrimeDivisor X => Finsupp.single E (1 : ℤ)) =
          S := by
        apply Set.inter_eq_left.mpr
        intro E _
        simp
      rwa [this]
    obtain ⟨E, hE⟩ := Set.Infinite.nonempty hinf
    have hEmem := hSmem E hE
    rw [h0, Mori.DivisorWithCoeffs.supp_zero] at h
    have : E.genericPoint ∈ ((U.compl : TopologicalSpace.Closeds X) : Set X) := hEmem
    rw [← h] at this
    simp at this
  have hDapply : ∀ E, Mori.boundaryDivisor U E = if E ∈ S then 1 else 0 := by
    intro E
    rw [hD, finsum_mem_eq_finite_toFinset_sum _ hSfin, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have hΓ : Γ ∈ S ↔ Γ.genericPoint ∈ (U : Set X)ᶜ := by
    refine ⟨hSmem Γ, fun hg => ?_⟩
    have hg' : Γ.genericPoint ∈ ((Mori.boundaryDivisor U).supp : Set X) := by
      rwa [h]
    rw [Mori.DivisorWithCoeffs.coe_supp] at hg'
    simp only [Set.mem_iUnion] at hg'
    obtain ⟨E, hE, hmem⟩ := hg'
    have hEΓ := primeDivisor_eq_of_genericPoint_mem_support hmem
    subst hEΓ
    by_contra hΓS
    have := hDapply Γ
    rw [if_neg hΓS] at this
    exact (Finsupp.mem_support_iff.mp hE) this
  rw [hDapply]
  by_cases hg : Γ.genericPoint ∈ (U : Set X)ᶜ
  · rw [if_pos (hΓ.mpr hg), if_pos hg]
  · rw [if_neg (fun h' => hg (hΓ.mp h')), if_neg hg]

/-- A prime divisor of `X_σ` is a toric divisor `D_ρ` exactly when its generic point lies in the
toric boundary. -/
private theorem exists_ray_iff_genericPoint_mem_toricBoundary
    {k : Type u} [Field k] {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    (Γ : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) :
    (∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
        Γ.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N))) ↔
      Γ.genericPoint ∈ ((toricBoundary k 𝕜 p σ).support :
        Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) := by
  rw [PointedCone.IsRationalPolyhedral.coe_support_toricBoundary k hσ p]
  constructor
  · rintro ⟨ρ, hρ, hΓρ⟩
    simp only [Set.mem_iUnion]
    refine ⟨ρ, hρ, ?_⟩
    have := genericPoint_mem_support Γ
    change Γ.genericPoint ∈ (Γ.idealSheaf.support : Set _) at this
    rwa [hΓρ] at this
  · intro h
    simp only [Set.mem_iUnion] at h
    obtain ⟨ρ, hρ, hmem⟩ := h
    obtain ⟨E, hE⟩ := PointedCone.IsRayOf.exists_primeDivisor_idealSheaf_eq_toricDivisor p hσ hσs
      hρ k
    refine ⟨ρ, hρ, ?_⟩
    have hmem' : Γ.genericPoint ∈ E.support := by
      change Γ.genericPoint ∈ (E.idealSheaf.support : Set _)
      rwa [hE]
    rw [primeDivisor_eq_of_genericPoint_mem_support hmem']
    exact hE

/-- **Boundary coefficients in a toric chart.** Let `U ⊆ X` be a toroidal embedding, `X_σ` the
affine toric variety of a strictly convex rational polyhedral cone `σ` with toric boundary `∂X_σ`,
`θ_b` the logarithmic form of a basis `b` of `M`, and `g : W → X`, `c : W → X_σ` morphisms with
`g⁻¹(X ∖ U) = c⁻¹(∂X_σ)`. If prime divisors `Γ'`, `Γ`, `Γ''` of `W`, `X`, `X_σ` have generic
points with `g(η_{Γ'}) = η_Γ` and `c(η_{Γ'}) = η_{Γ''}`, then the coefficient of `Γ` in the
boundary `D_U` is `-ord_{Γ''}(θ_b)`. -/
@[mmp "lem_tsr_sing_chart_boundary"]
public theorem IsToroidalEmbedding.boundaryDivisor_apply_eq_neg_ordForm_logForm
    {k : Type u} [Field k] {X : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {U : X.Opens}
    (hU : IsToroidalEmbedding sX U)
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {M : Type u} {N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N]
    [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair]
    {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone 𝕜 (𝕜 ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    [IsLocallyNoetherian (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))]
    (φ : AddMonoidAlgebra k M →+*
      (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField)
    (hφ : ∀ a : supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))),
      φ (a : AddMonoidAlgebra k M) =
        (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).presheaf.germ ⊤
          (genericPoint (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))) trivial
          ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
            (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))).inv a))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M)
    {W : Scheme.{u}} (g : W ⟶ X) (c : W ⟶ affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))
    (hgc : g ⁻¹' (U : Set X)ᶜ =
      c ⁻¹' ((toricBoundary k 𝕜 p σ).support :
        Set (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)))))
    (Γ' : Mori.PrimeDivisor W) (Γ : Mori.PrimeDivisor X)
    (Γ'' : Mori.PrimeDivisor (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))
    (hΓ : g Γ'.genericPoint = Γ.genericPoint) (hΓ'' : c Γ'.genericPoint = Γ''.genericPoint) :
    letI sXσ : affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) ⟶ Spec (.of k) :=
      Spec.map (CommRingCat.ofHom
        (algebraMap k (supportedSubalgebra k (toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))))))
    letI := Mori.functionFieldAlgebra sXσ
    letI := φ.toAlgebra
    Mori.boundaryDivisor U Γ =
      -Mori.PrimeDivisor.ordForm Γ''
        (Mori.RationalTopForms.toPluriForms sXσ
          (logForm k (affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))).functionField ⇑b)) := by
  classical
  have hL := boundaryDivisor_apply_of_supp hU.supp_boundaryDivisor Γ
  have hR := PointedCone.IsRationalPolyhedral.ordForm_toPluriForms_logForm p hσ hσs φ hφ b Γ''
  have hiff : Γ.genericPoint ∈ (U : Set X)ᶜ ↔
      ∃ ρ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N), PointedCone.IsRayOf p ρ σ ∧
        Γ''.idealSheaf = toricDivisor k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)) (ρ : Set (𝕜 ⊗[ℤ] N)) := by
    rw [exists_ray_iff_genericPoint_mem_toricBoundary p hσ hσs Γ'', ← hΓ'', ← hΓ]
    exact Set.ext_iff.mp hgc Γ'.genericPoint
  by_cases hc : Γ.genericPoint ∈ (U : Set X)ᶜ
  · rw [hL, if_pos hc, hR, if_pos (hiff.mp hc)]
    rfl
  · rw [hL, if_neg hc, hR, if_neg (fun h => hc (hiff.mpr h))]
    rfl

end MMP

end
