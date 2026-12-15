module
public import MMP.AlgebraicGeometry.Toric.OrbitIdeal
public import MMP.Analysis.Convex.RationalCone.ToricMonoidFace
public import MMP.AlgebraicGeometry.Toric.FaceOpen

/-!
# Points of affine toric varieties and closed torus orbits

For a rational polyhedral cone `σ` in `N_ℝ`, where `N` is a lattice with dual lattice `M`, the
toric monoid of `σ` is `P_σ`, its affine toric variety is `X_σ = Spec ℂ[P_σ]`, and its orbit ideal
is `𝔪_σ`, whose zero locus `V(𝔪_σ) ⊆ X_σ` is the closed torus orbit of `X_σ`. For `m ∈ M` put
`m^⊥ = {u ∈ N_ℝ | ⟨m, u⟩ = 0}`. Every point of `X_σ` is the image of a point of the closed torus
orbit of `X_τ` under the toric morphism `X_τ → X_σ`, for a face `τ = σ ∩ m^⊥` with `m ∈ P_σ`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_mem_zeroLocus_orbitIdeal_toricMorphism_base_eq`:
  over a commutative ring `k`, a linearly ordered field `𝕜` and a pairing `p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ`,
  for a rational polyhedral cone `σ ⊆ 𝕜 ⊗[ℤ] N` and a point `s` of `affineToricVariety k 𝕜 p σ`,
  there are `m ∈ toricMonoid 𝕜 p σ` and a point `s'` of `affineToricVariety k 𝕜 p τ`,
  `τ = σ ∩ m^⊥`, in the zero locus of `orbitIdeal k 𝕜 p τ τ`, mapped to `s` by `toricMorphism`
  of the identity maps of `M` and `N`.

## Implementation notes

The coefficient field `ℂ` is replaced by an arbitrary commutative ring `k`, the reals `ℝ` by a
linearly ordered field `𝕜`, and the lattice duality by an arbitrary pairing
`p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ` with `M` finitely generated. The cone `σ` need not be strictly convex.
The face `τ = σ ∩ m^⊥` is the set `σ ∩ {u | pairingBaseChange 𝕜 p.flip u (1 ⊗ₜ m) = 0}`, the
form used in `PointedCone.IsExposedFaceOf`, and the toric morphism is `toricMorphism` of the
identity maps of `M` and `N`. The set `V(𝔪_τ)` is `PrimeSpectrum.zeroLocus` of the orbit ideal
`𝔪_τ = orbitIdeal k 𝕜 p τ τ`.

## References

* [D. A. Cox, J. B. Little, H. K. Schenck, *Toric Varieties*][CLS11], §3.2
* [W. Fulton, *Introduction to Toric Varieties*][Ful93], §3.1
-/

open TensorProduct AlgebraicGeometry

public section

namespace MMP

/-- The character `χ^x ∈ k[P]` of an element `x` of a submonoid `P`. -/
private noncomputable def chi {k M : Type*} [CommRing k] [AddCommGroup M] (P : AddSubmonoid M)
    (x : M) (hx : x ∈ P) : supportedSubalgebra k P :=
  ⟨AddMonoidAlgebra.of' k M x, by
    classical
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hx)⟩

private lemma chi_add {k M : Type*} [CommRing k] [AddCommGroup M] (P : AddSubmonoid M)
    {x y : M} (hx : x ∈ P) (hy : y ∈ P) :
    chi (k := k) P (x + y) (P.add_mem hx hy) = chi P x hx * chi P y hy := by
  apply Subtype.ext
  simp [chi, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

private lemma chi_zero {k M : Type*} [CommRing k] [AddCommGroup M] (P : AddSubmonoid M) :
    chi (k := k) P 0 P.zero_mem = 1 := by
  apply Subtype.ext
  simp [chi, AddMonoidAlgebra.of'_apply]
  exact AddMonoidAlgebra.one_def.symm

private lemma inclusion_chi_eq_mul {k M : Type*} [CommRing k] [AddCommGroup M]
    {P Q : AddSubmonoid M} (hle : supportedSubalgebra k P ≤ supportedSubalgebra k Q) {q d : M}
    (hq : q ∈ P) (hd : d ∈ P) {a : supportedSubalgebra k Q}
    (ha : AddMonoidAlgebra.of' k M (q - d) = (a : AddMonoidAlgebra k M)) :
    Subalgebra.inclusion hle (chi (k := k) P q hq) = a * Subalgebra.inclusion hle (chi P d hd) := by
  apply Subtype.ext
  change (chi (k := k) P q hq).1 = (a : AddMonoidAlgebra k M) * (chi (k := k) P d hd).1
  rw [← ha]
  simp [chi, AddMonoidAlgebra.of'_apply, AddMonoidAlgebra.single_mul_single]

private lemma supportedSubalgebra_mono {k M : Type*} [CommRing k] [AddCommGroup M]
    {P Q : AddSubmonoid M} (h : (P : Set M) ⊆ Q) :
    supportedSubalgebra k P ≤ supportedSubalgebra k Q := fun x hx => by
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported] at hx ⊢
  exact hx.trans h

private noncomputable def chiFace {k M : Type*} [CommRing k] [AddCommGroup M] (P : AddSubmonoid M)
    (q : Ideal (supportedSubalgebra k P)) [hq : q.IsPrime] : AddSubmonoid M where
  carrier := {x | ∃ hx : x ∈ P, chi (k := k) P x hx ∉ q}
  zero_mem' := ⟨P.zero_mem, by
    rw [chi_zero]; exact (Ideal.ne_top_iff_one _).1 hq.ne_top⟩
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨P.add_mem hx hy, ?_⟩
    rw [chi_add P hx hy]
    exact fun h => (hq.mem_or_mem h).elim hx' hy'

private lemma mem_chiFace_iff {k M : Type*} [CommRing k] [AddCommGroup M] {P : AddSubmonoid M}
    {q : Ideal (supportedSubalgebra k P)} [q.IsPrime] {x : M} :
    x ∈ chiFace P q ↔ ∃ hx : x ∈ P, chi (k := k) P x hx ∉ q :=
  Iff.rfl

private lemma chiFace_le {k M : Type*} [CommRing k] [AddCommGroup M] (P : AddSubmonoid M)
    (q : Ideal (supportedSubalgebra k P)) [q.IsPrime] : chiFace P q ≤ P :=
  fun _ hx => ((mem_chiFace_iff (q := q)).1 hx).1

private lemma mem_chiFace_of_add_mem {k M : Type*} [CommRing k] [AddCommGroup M]
    {P : AddSubmonoid M} {q : Ideal (supportedSubalgebra k P)} [q.IsPrime] ⦃x y : M⦄
    (hx : x ∈ P) (hy : y ∈ P) (h : x + y ∈ chiFace P q) : x ∈ chiFace P q := by
  obtain ⟨_, hn⟩ := mem_chiFace_iff.1 h
  refine mem_chiFace_iff.2 ⟨hx, fun h' => hn ?_⟩
  rw [chi_add P hx hy]
  exact q.mul_mem_right _ h'

private lemma orbitIdeal_le_asIdeal {k : Type*} [CommRing k] {𝕜 M N : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : Set (𝕜 ⊗[ℤ] N)} {m : M}
    (q₀ : Ideal (supportedSubalgebra k (toricMonoid 𝕜 p σ))) [q₀.IsPrime]
    (hmF : m ∈ chiFace (toricMonoid 𝕜 p σ) q₀)
    (hFeq : (chiFace (toricMonoid 𝕜 p σ) q₀ : Set M) = (toricMonoid 𝕜 p σ : Set M) ∩
      {x | ∀ u ∈ σ ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0},
        pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] x) = 0})
    (hloc : (toricMonoid 𝕜 p (σ ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0}) :
      Set M) = {x | ∃ q ∈ toricMonoid 𝕜 p σ, ∃ n : ℕ, x = q - n • m})
    (hle : supportedSubalgebra k (toricMonoid 𝕜 p σ) ≤ supportedSubalgebra k
      (toricMonoid 𝕜 p (σ ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})))
    (s' : PrimeSpectrum (supportedSubalgebra k (toricMonoid 𝕜 p
      (σ ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0}))))
    (hcomap : ∀ a, Subalgebra.inclusion hle a ∈ s'.asIdeal ↔ a ∈ q₀) :
    orbitIdeal k 𝕜 p (σ ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})
      (σ ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0}) ≤ s'.asIdeal := by
  classical
  unfold orbitIdeal
  rw [Ideal.span_le]
  intro a ha
  obtain ⟨x, ⟨hxQ, u, huτ, hu⟩, hx⟩ := ha
  obtain ⟨q, hqP, kk, rfl⟩ := (Set.ext_iff.1 hloc x).1 hxQ
  have hqF : q ∉ chiFace (toricMonoid 𝕜 p σ) q₀ := by
    intro hqF
    have h2 := ((Set.ext_iff.1 hFeq q).1 hqF).2 u huτ
    have hu0' : pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0 := huτ.2
    apply hu
    rw [TensorProduct.tmul_sub, TensorProduct.tmul_smul, map_sub, map_nsmul, hu0', h2]
    simp
  have hqq : chi (k := k) (toricMonoid 𝕜 p σ) q hqP ∈ q₀ :=
    not_not.1 fun h => hqF (mem_chiFace_iff.2 ⟨hqP, h⟩)
  obtain ⟨hkP, hkq⟩ := mem_chiFace_iff.1 (AddSubmonoid.nsmul_mem _ hmF kk)
  have hmem := (hcomap _).2 hqq
  rw [inclusion_chi_eq_mul hle hqP hkP hx] at hmem
  exact (s'.isPrime.mem_or_mem hmem).resolve_right fun h => hkq ((hcomap _).1 h)

/-- Let `σ ⊆ 𝕜 ⊗[ℤ] N` be a rational polyhedral cone and `s ∈ X_σ`. Then there are `m ∈ P_σ` and a
point `s' ∈ V(𝔪_τ) ⊆ X_τ`, where `τ = σ ∩ m^⊥`, such that the toric morphism `X_τ ⟶ X_σ` of the
identity maps of `M` and `N` maps `s'` to `s`. -/
@[mmp "lem_tsr_toric_point_face"]
public theorem PointedCone.IsRationalPolyhedral.exists_mem_zeroLocus_orbitIdeal_toricMorphism_base_eq
    {k : Type*} [CommRing k] {𝕜 M N : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {σ : _root_.PointedCone 𝕜 (𝕜 ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (s : affineToricVariety k 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))) :
    ∃ m ∈ toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N)),
      ∃ s' : affineToricVariety k 𝕜 p
          ((σ : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0}),
        s' ∈ PrimeSpectrum.zeroLocus (orbitIdeal k 𝕜 p
            ((σ : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})
            ((σ : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0}) :
            Set (supportedSubalgebra k (toricMonoid 𝕜 p
              ((σ : Set (𝕜 ⊗[ℤ] N)) ∩
                {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})))) ∧
        (toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id (fun _ _ => rfl)
          (σ := (σ : Set (𝕜 ⊗[ℤ] N)) ∩
            {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})
          (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
          (fun u hu => by rw [LinearMap.baseChange_id]; exact hu.1)).base s' = s := by
  classical
  set P := toricMonoid 𝕜 p (σ : Set (𝕜 ⊗[ℤ] N))
  let q0 : Ideal (supportedSubalgebra k P) := (s : PrimeSpectrum (supportedSubalgebra k P)).asIdeal
  haveI hq0 : q0.IsPrime := (s : PrimeSpectrum (supportedSubalgebra k P)).isPrime
  obtain ⟨m, hmF, hFeq⟩ :=
    PointedCone.IsRationalPolyhedral.exists_mem_coe_eq_toricMonoid_inter_orthogonal hσ p
      (chiFace_le P q0) mem_chiFace_of_add_mem
  obtain ⟨hmP, hmq⟩ := mem_chiFace_iff.1 hmF
  refine ⟨m, hmP, ?_⟩
  have hloc := PointedCone.IsRationalPolyhedral.toricMonoid_inter_ker_eq p hσ hmP
  obtain ⟨-, hrange⟩ :=
    PointedCone.IsRationalPolyhedral.isOpenImmersion_toricMorphism_and_range_eq_basicOpen
      (k := k) p hσ hmP
  set Q := toricMonoid 𝕜 p ((σ : Set (𝕜 ⊗[ℤ] N)) ∩
    {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})
  have hle : supportedSubalgebra k P ≤ supportedSubalgebra k Q :=
    supportedSubalgebra_mono fun q hq => (Set.ext_iff.1 hloc q).2 ⟨q, hq, 0, by simp⟩
  have hmor : toricMorphism k 𝕜 (p := p) (p' := p) LinearMap.id LinearMap.id
        (fun _ _ => rfl)
        (σ := (σ : Set (𝕜 ⊗[ℤ] N)) ∩ {u | pairingBaseChange 𝕜 p.flip u ((1 : 𝕜) ⊗ₜ[ℤ] m) = 0})
        (σ' := (σ : Set (𝕜 ⊗[ℤ] N)))
        (fun u hu => by rw [LinearMap.baseChange_id]; exact hu.1) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom) := by
    unfold toricMorphism
    congr 2
    ext x
    simp [AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_id]
  rw [hmor] at hrange ⊢
  obtain ⟨s', hs'⟩ : (s : PrimeSpectrum (supportedSubalgebra k P)) ∈
      Set.range (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hle).toRingHom)).base := by
    rw [hrange]
    exact (PrimeSpectrum.mem_basicOpen _ _).2 hmq
  refine ⟨s', ?_, hs'⟩
  have hcomap : ∀ a : supportedSubalgebra k P, Subalgebra.inclusion hle a ∈ s'.asIdeal ↔
      a ∈ q0 := by
    intro a
    have : (PrimeSpectrum.comap (Subalgebra.inclusion hle).toRingHom s').asIdeal = q0 :=
      congrArg PrimeSpectrum.asIdeal hs'
    rw [← this]
    rfl
  exact (PrimeSpectrum.mem_zeroLocus (s' : PrimeSpectrum (supportedSubalgebra k Q)) _).2
    (SetLike.coe_subset_coe.2
      (orbitIdeal_le_asIdeal p q0 hmF hFeq hloc hle (s' : PrimeSpectrum (supportedSubalgebra k Q))
        hcomap))

end MMP

end
