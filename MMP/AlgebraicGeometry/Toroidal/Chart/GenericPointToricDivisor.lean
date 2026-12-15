module
public import MMP.Formalized.lem_tsr_toric_orbit_ideal_prime
public import MMP.Formalized.lem_tsr_wsc_chart_image_open

/-!
# The image of a face chart contains the generic points of the toric divisors

Let `f : X → B` be a morphism and let a toroidal chart of `f` with respect to `(D_X, D_B)` at a
point `x` be given, with cone `(τ, φ)` and data `(W, p, w, c)`, such that the image
`pr_{X_τ}(c(w))` of the base point lies on the closed orbit `V(𝔪_τ)` of `X_τ`. Then for every ray
`ρ ∈ τ(1)` the image `pr_{X_τ}(c(W))` contains the generic point of the toric divisor `D_ρ`.

Since `ρ ⊆ τ`, the ideal `𝔭_{τ,ρ}` is contained in `𝔪_τ`, so the point
`pr_{X_τ}(c(w)) ∈ V(𝔪_τ) ⊆ V(𝔭_{τ,ρ}) = D_ρ` is a specialization of the generic point `𝔭_{τ,ρ}`
of `D_ρ`; the image `pr_{X_τ}(c(W))` is open, hence stable under generization.

## Main results

* `ToroidalChart.exists_isGenericPoint_toricDivisor_mem_range`: for every ray `ρ` of the cone of
  the chart, the image `pr_{X_τ}(c(W))` contains a generic point of the toric divisor `D_ρ`.

## Implementation notes

* `pr_{X_τ}` is the first projection `pullback.fst` of the fibre product, the image of `W` is
  `Set.range` of the underlying map of `c ≫ pullback.fst _ _`, and `V(𝔪_τ)` is
  `PrimeSpectrum.zeroLocus` of `orbitIdeal k ℝ _ τ τ`.
* The rays of `τ` are taken with respect to the evaluation pairing of `Module.Dual ℤ N`
  (`PointedCone.IsRayOf`), as for the toric boundary in `ToroidalChart`.
* "The generic point of `D_ρ` lies in the image" is stated as: some point of the image is a
  generic point of the support of `toricDivisor`. Generic points in a scheme are unique
  (`IsGenericPoint.eq`), so the two statements are equivalent; the latter records in addition
  that `D_ρ` has a generic point.
* The standing assumptions of Abramovich–Karu — `(B, D_B)` an snc pair, `X` a normal variety,
  `D_X` reduced and `x` a closed point — are not needed and are omitted. The base field is an
  arbitrary field `k` in place of `ℂ`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- **The image of a face chart contains the generic points of the toric divisors.** Let `c` be
a toroidal chart of `f : X ⟶ B` with respect to `(D_X, D_B)` at `x`, with cone `(c.σ, c.φ)`, such
that `pr_{X_σ}(c.c(c.w))` lies in `V(𝔪_σ)`. Then for every ray `ρ` of `c.σ`, the image
`pr_{X_σ}(c.c(c.W))` contains a generic point of the toric divisor `D_ρ`. -/
@[mmp "lem_tsr_wsc_generic_point"]
public theorem ToroidalChart.exists_isGenericPoint_toricDivisor_mem_range {k : Type u} [Field k]
    {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} {DX : Divisor X}
    {x : X} (c : ToroidalChart sB DB f DX x) :
    letI := c.addCommGroup
    letI := c.free
    letI := c.finite
    (c.c ≫ pullback.fst _ _).base c.w ∈
        PrimeSpectrum.zeroLocus
          (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)) (c.σ : Set (ℝ ⊗[ℤ] c.N)) : Set _) →
      ∀ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N),
        PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
        ∃ η ∈ Set.range (c.c ≫ pullback.fst _ _).base,
          IsGenericPoint η
            ((toricDivisor k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
              (c.σ : Set (ℝ ⊗[ℤ] c.N)) (ρ : Set (ℝ ⊗[ℤ] c.N))).support : Set _) := by
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  intro hw ρ hρ
  have hF : (ρ : Set (ℝ ⊗[ℤ] c.N)) ⊆ (c.σ : Set (ℝ ⊗[ℤ] c.N)) := by
    obtain ⟨m, _, hm'⟩ := hρ.1
    rw [hm']
    exact Set.inter_subset_left
  haveI : Module.Free ℤ (Module.Dual ℤ c.N) := inferInstance
  haveI : IsAddTorsionFree (Module.Dual ℤ c.N) := by
    refine ⟨fun n hn a b _ h => ?_⟩
    have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
    exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) this
  have hprime := isPrime_orbitIdeal k ℝ
    (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) hF
  let η : PrimeSpectrum (supportedSubalgebra k (toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) (c.σ : Set (ℝ ⊗[ℤ] c.N)))) :=
    ⟨_, hprime⟩
  have hle : orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)) (ρ : Set (ℝ ⊗[ℤ] c.N)) ≤
      orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (c.σ : Set (ℝ ⊗[ℤ] c.N)) (c.σ : Set (ℝ ⊗[ℤ] c.N)) := by
    refine Ideal.span_mono (Set.preimage_mono (Set.image_mono ?_))
    rintro m ⟨hm, u, hu, h⟩
    exact ⟨hm, u, hF hu, h⟩
  have hspec : η ⤳ (c.c ≫ pullback.fst _ _).base c.w :=
    (PrimeSpectrum.le_iff_specializes η _).1 (fun a ha => hw (hle ha))
  exact ⟨η, hspec.mem_open (isOpen_range_c_fst c) ⟨c.w, rfl⟩, PrimeSpectrum.closure_singleton η⟩

end MMP
