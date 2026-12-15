module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.LinearAlgebra.LatticePairing
public import MMP.AlgebraicGeometry.Toric.ToricMorphism
public import MMP.AlgebraicGeometry.Normalization.LocallyOfFiniteTypeField
public import MMP.Analysis.Convex.RationalCone.Saturation
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.Analysis.Convex.RationalCone.ToricMonoidGenerates
public import MMP.Analysis.Convex.RationalCone.SaturationEqToricMonoid
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraIntegralClosure
public import MMP.Analysis.Convex.RationalCone.DualRationalPolyhedral
public import MMP.Analysis.Convex.RationalCone.Duality

/-!
# Normalized lattice base change of an affine toric variety

Let `k` be an algebraically closed field of characteristic zero. Let `σ ⊆ N_ℝ` be a cone and
`φ : N → ℤ^k` a homomorphism with `φ_ℝ(σ) ⊆ ℝ^k_{≥0}` and `φ ⊗ ℚ` surjective, so that `φ` induces a
toric morphism `X_φ : X_σ → 𝔸^k`. Let `m_1, …, m_k` be positive integers, `[m] : 𝔸^k → 𝔸^k` the
toric morphism `t_j ↦ t_j^{m_j}` of the diagonal matrix `diag(m)`, and
`Y = X_σ ×_{𝔸^k, [m]} 𝔸^k`. Let `N^♭ = {n ∈ N : m_j ∣ ⟨e_j^*, φ(n)⟩ for all j}` and
`φ^♭ : N^♭ → ℤ^k`, `n ↦ (⟨e_j^*, φ(n)⟩ / m_j)_j`. Then every quasi-compact open of `Y` has finitely
many irreducible components, and the normalization of `Y` is, over the second factor `𝔸^k`, a
disjoint union of finitely many, and at least one, copies of `X_{σ, N^♭}`, each mapping to `𝔸^k`
by `X_{φ^♭}`.

## Main results

* `PointedCone.IsRationalPolyhedral.exists_normalizationScheme_pullback_iso_sigma`: the
  normalization of `X_σ ×_{𝔸^k, [m]} 𝔸^k` is isomorphic over `𝔸^k` to `∐_{κ} X_{σ, N^♭}`, with
  `κ` finite and nonempty.

## Implementation notes

The cone `σ` lives in `ℝ ⊗[ℤ] N` for a lattice `N` paired perfectly with `M` by `p`, and the dual
map `φ^*` of `φ` is supplied as `ψ` with the adjointness `p (ψ m') u = m' (φ u)`. The affine space
`𝔸^k` is the affine toric variety of the orthant `ℝ^ι_{≥0}`, cut out by the coordinate
functionals `e_j^* = LinearMap.proj j`, and `[m]` is the toric morphism of
`(Matrix.diagonal m).mulVecLin`. The lattices lie in a universe independent of that of `k`; the
schemes lie in the larger of the two.

The sublattice `N^♭` is the preimage under `φ` of `∏_j m_j ℤ`, written
`Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {m j})`; its character lattice is
`Module.Dual ℤ N^♭` with the evaluation pairing. The map `φ^♭` is any linear map with
`m_j * φ^♭(n)_j = φ(n)_j`, which determines it. The cone `σ`, regarded in `N^♭_ℝ`, is its preimage
under the real extension of the inclusion `N^♭ ⊆ N`; this extension is an isomorphism, since
`N^♭` has finite index in `N`.

Abramovich and Karu work over `ℂ`. Over `k`, the coordinate ring of `Y` is embedded into a
product of copies of `k[Hom(N^♭, ℤ)]`, one for each tuple `ζ` of `m_j`-th roots of unity, by
twisting the characters of `X_σ` by a character `Hom(N^♭, ℤ) → kˣ` which on `(φ^♭)^* c` is
`∏_j ζ_j^{c(e_j)}`. Such a character exists because `kˣ` is divisible, `k` being algebraically
closed; the embedding is injective because the characters `ζ ↦ ∏_j ζ_j^{r_j}`, `0 ≤ r_j < m_j`,
are distinct, `k` containing primitive `m_j`-th roots of unity.

The normalization is `AlgebraicGeometry.Scheme.normalizationScheme`, which takes a proof that
every quasi-compact open of `Y` has finitely many irreducible components; the statement provides
such a proof. "Isomorphic over `𝔸^k`" is the commutativity of the isomorphism with the maps
`CategoryTheory.Limits.Sigma.desc (fun _ => X_{φ^♭})` and `ν ≫ pullback.snd` to `𝔸^k`, `ν` the
normalization morphism.

## References

* D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*, Invent. Math. 139
  (2000), 241–273, Lemma 5.3.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

public section

namespace MMP

universe u v

/-- A surjective ring endomorphism of a Noetherian ring is injective. -/
private theorem ringHom_injective_of_surjective_noetherian {S : Type*} [CommRing S]
    [IsNoetherianRing S] (g : S →+* S) (hg : Function.Surjective g) : Function.Injective g := by
  let K : ℕ → Ideal S := fun n => Nat.rec ⊥ (fun _ I => I.comap g) n
  have hK0 : K 0 = ⊥ := rfl
  have hKs : ∀ n, K (n+1) = (K n).comap g := fun n => rfl
  have hmono : Monotone K := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => simp [hK0]
    | succ n ih => rw [hKs (n+1), hKs n]; exact Ideal.comap_mono ih
  obtain ⟨n, hn⟩ := (monotone_stabilizes_iff_noetherian.2 ‹_›) ⟨K, hmono⟩
  have hmem : ∀ n z, z ∈ K n ↔ g^[n] z = 0 := by
    intro n
    induction n with
    | zero => intro z; simp [hK0]
    | succ n ih => intro z; rw [hKs, Ideal.mem_comap, ih, Function.iterate_succ_apply]
  have hsurj : Function.Surjective (g^[n]) := hg.iterate n
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := hsurj x
  have h1 : y ∈ K (n+1) := (hmem (n+1) y).2 (by rw [Function.iterate_succ_apply']; exact hx)
  have h2 : y ∈ K n := by
    have := hn (n+1) (Nat.le_succ n)
    simp only [OrderHom.coe_mk] at this
    rw [this]; exact h1
  exact (hmem n y).1 h2

/-- The minimal primes of a ring which is the intersection of finitely many primes with pairwise
isomorphic Noetherian quotients are exactly these primes. -/
private theorem minimalPrimes_eq_range_of_iInf_eq_bot {R : Type*} [CommRing R] {ι : Type*}
    [Finite ι] (p : ι → Ideal R) [hp : ∀ i, (p i).IsPrime] (hbot : ⨅ i, p i = ⊥)
    (hN : ∀ i, IsNoetherianRing (R ⧸ p i))
    (hiso : ∀ i j, Nonempty ((R ⧸ p i) ≃+* (R ⧸ p j))) :
    minimalPrimes R = Set.range p := by
  classical
  have := Fintype.ofFinite ι
  have hcont : ∀ q : Ideal R, q.IsPrime → ∃ i, p i ≤ q := by
    intro q hq
    have h : (Finset.univ.inf p) ≤ q := by
      refine le_trans ?_ (bot_le : (⊥ : Ideal R) ≤ q)
      rw [← hbot]
      simp [Finset.inf_univ_eq_iInf]
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.inf_le' hq).1 h
    exact ⟨i, hi⟩
  ext q
  constructor
  · intro hq
    obtain ⟨i, hi⟩ := hcont q hq.1.1
    exact ⟨i, (le_antisymm (hq.2 ⟨hp i, bot_le⟩ hi) hi).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨hp i, bot_le⟩, ?_⟩
    rintro r ⟨hr, -⟩ hri
    obtain ⟨j, hj⟩ := hcont r hr
    have hji : p j ≤ p i := hj.trans hri
    obtain ⟨e⟩ := hiso i j
    let f : (R ⧸ p j) →+* (R ⧸ p i) := Ideal.Quotient.factor hji
    have hf : Function.Surjective f := Ideal.Quotient.factor_surjective hji
    have := hN j
    let g : (R ⧸ p j) →+* (R ⧸ p j) := (e : (R ⧸ p i) →+* (R ⧸ p j)).comp f
    have hg : Function.Surjective g := e.surjective.comp hf
    have hginj : Function.Injective g := ringHom_injective_of_surjective_noetherian g hg
    have hfinj : Function.Injective f := fun a b h => hginj (by simp [g, h])
    have : p i ≤ p j := by
      intro x hx
      have h0 : f (Ideal.Quotient.mk (p j) x) = 0 := by
        simp [f, Ideal.Quotient.eq_zero_iff_mem, hx]
      have := hfinj (h0.trans (map_zero f).symm)
      simpa [Ideal.Quotient.eq_zero_iff_mem] using this
    exact this.trans hj

section Lattice

variable {M N ι : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι] [DecidableEq ι]

private abbrev Nb (φ : N →ₗ[ℤ] (ι → ℤ)) (m : ι → ℤ) : Submodule ℤ N :=
  Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {m j})

private theorem mem_Nb {φ : N →ₗ[ℤ] (ι → ℤ)} {m : ι → ℤ} {n : N} :
    n ∈ Nb φ m ↔ ∀ j, m j ∣ φ n j := by
  simp [Nb, Submodule.mem_pi, Ideal.mem_span_singleton]

private noncomputable def resM (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) (m : ι → ℤ) :
    M →ₗ[ℤ] Module.Dual ℤ (Nb φ m) :=
  (Nb φ m).subtype.dualMap ∘ₗ p

private theorem resM_apply (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) (m : ι → ℤ) (w : M)
    (n : Nb φ m) : resM p φ m w n = p w n := rfl

private theorem diag_apply (m : ι → ℤ) (x : ι → ℤ) :
    (Matrix.diagonal m).mulVecLin x = fun j => m j * x j := by
  funext j; simp [Matrix.mulVec_diagonal]

private theorem resM_psi (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) {φ : N →ₗ[ℤ] (ι → ℤ)}
    {ψ : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] M} (hφψ : ∀ m' u, p (ψ m') u = m' (φ u)) {m : ι → ℤ}
    {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)} (hφ' : ∀ n j, m j * φ' n j = φ n j)
    (w : Module.Dual ℤ (ι → ℤ)) :
    resM p φ m (ψ w) = φ'.dualMap ((Matrix.diagonal m).mulVecLin.dualMap w) := by
  ext n
  have : (Matrix.diagonal m).mulVecLin (φ' n) = φ n := by
    rw [diag_apply]; funext j; exact hφ' n j
  simp [resM_apply, hφψ, LinearMap.dualMap_apply, this]

private theorem resM_injective (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (φ : N →ₗ[ℤ] (ι → ℤ))
    {m : ι → ℤ} (hm : ∀ j, 0 < m j) : Function.Injective (resM p φ m) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hd : ∀ n : N, (∏ j, m j) • n ∈ Nb φ m := by
    intro n
    rw [mem_Nb]
    intro j
    simp only [map_zsmul, Pi.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  have h1 : ∀ n : N, p w n = 0 := by
    intro n
    have := LinearMap.congr_fun hw ⟨_, hd n⟩
    simp only [resM_apply, map_zsmul, smul_eq_mul, LinearMap.zero_apply] at this
    have hp : (∏ j, m j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hm j).ne'
    exact (mul_eq_zero.1 this).resolve_left hp
  have : p w = p 0 := by ext n; simp [h1]
  exact (LinearMap.IsPerfPair.bijective_left p).1 this

private theorem dual_eq_zero_of_surj {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hφ : Function.Surjective (φ.baseChange ℚ)) (w : Module.Dual ℤ (ι → ℤ))
    (hw : ∀ n, w (φ n) = 0) : w = 0 := by
  have h0 : (w ∘ₗ φ : N →ₗ[ℤ] ℤ) = 0 := by ext n; simpa using hw n
  have hW : ∀ y : ℚ ⊗[ℤ] (ι → ℤ), LinearMap.baseChange ℚ (w : (ι → ℤ) →ₗ[ℤ] ℤ) y = 0 := by
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    have : (LinearMap.baseChange ℚ (w : (ι → ℤ) →ₗ[ℤ] ℤ)) ((φ.baseChange ℚ) x) =
        (LinearMap.baseChange ℚ (w ∘ₗ φ : N →ₗ[ℤ] ℤ)) x := by
      rw [LinearMap.baseChange_comp]; rfl
    rw [this, h0]; simp
  apply (Pi.basisFun ℤ ι).ext
  intro j
  have := hW (1 ⊗ₜ Pi.single j 1)
  have h2 := congrArg (TensorProduct.rid ℤ ℚ) this
  simpa using h2

private theorem dualMap_injective_flat {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hφ : Function.Surjective (φ.baseChange ℚ)) {m : ι → ℤ} (hm : ∀ j, 0 < m j)
    {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)} (hφ' : ∀ n j, m j * φ' n j = φ n j) :
    Function.Injective (φ'.dualMap : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (Nb φ m)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  set dj : ι → ℤ := fun j => ∏ i ∈ Finset.univ.erase j, m i with hdj
  have hdj0 : ∀ j, dj j ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.2 fun i _ => (hm i).ne'
  have hmem : ∀ n : N, (∏ j, m j) • n ∈ Nb φ m := by
    intro n
    rw [mem_Nb]
    intro j
    simp only [map_zsmul, Pi.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  have key : ∀ n : N, φ' ⟨_, hmem n⟩ = (Matrix.diagonal dj).mulVecLin (φ n) := by
    intro n
    rw [diag_apply]
    funext j
    have h1 := hφ' ⟨_, hmem n⟩ j
    have h2 : m j * dj j = ∏ i, m i := Finset.mul_prod_erase _ _ (Finset.mem_univ j)
    simp only [map_zsmul, Pi.smul_apply, smul_eq_mul] at h1
    apply mul_left_cancel₀ (hm j).ne'
    rw [h1, ← mul_assoc, h2]
  have h0 : (w ∘ₗ (Matrix.diagonal dj).mulVecLin : Module.Dual ℤ (ι → ℤ)) = 0 := by
    apply dual_eq_zero_of_surj hφ
    intro n
    have := LinearMap.congr_fun hw ⟨_, hmem n⟩
    simpa [LinearMap.dualMap_apply, key n] using this
  apply (Pi.basisFun ℤ ι).ext
  intro j
  have := LinearMap.congr_fun h0 (Pi.single j 1)
  simp only [LinearMap.comp_apply, diag_apply, LinearMap.zero_apply] at this
  have h3 : (fun i => dj i * (Pi.single j (1:ℤ) : ι → ℤ) i) =
      dj j • (Pi.single j (1:ℤ) : ι → ℤ) := by
    funext i; by_cases h : i = j <;> simp [Pi.single_apply, h]
  rw [h3, map_zsmul, smul_eq_mul] at this
  simpa [hdj0 j] using this

/-- Every element of `Hom(N^♭, ℤ)` is the restriction of an element of `M` plus a combination of
the coordinate functionals `e_j^* ∘ φ^♭`. -/
private theorem exists_resM_add (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {φ : N →ₗ[ℤ] (ι → ℤ)}
    {m : ι → ℤ} (hm : ∀ j, 0 < m j) {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)}
    (hφ' : ∀ n j, m j * φ' n j = φ n j) (g : Module.Dual ℤ (Nb φ m)) :
    ∃ (w : M) (c : Module.Dual ℤ (ι → ℤ)), g = resM p φ m w + φ'.dualMap c := by
  classical
  set d : ℤ := ∏ j, m j with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => (hm j).ne'
  have hmem : ∀ n : N, d • n ∈ Nb φ m := by
    intro n
    rw [mem_Nb]
    intro j
    simp only [map_zsmul, Pi.smul_apply, smul_eq_mul]
    exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  let g' : N →ₗ[ℤ] ℤ := g ∘ₗ ((d • LinearMap.id : N →ₗ[ℤ] N).codRestrict (Nb φ m)
    (fun n => by simpa using hmem n))
  obtain ⟨w₀, hw₀⟩ := (LinearMap.IsPerfPair.bijective_left p).2 g'
  have hpw₀ : ∀ n : N, p w₀ n = g ⟨d • n, hmem n⟩ := by
    intro n; rw [hw₀]; rfl
  have hpw₀' : ∀ n : Nb φ m, p w₀ n = d * g n := by
    intro n
    rw [hpw₀]
    have : (⟨d • (n : N), hmem n⟩ : Nb φ m) = d • n := rfl
    rw [this, map_zsmul, smul_eq_mul]
  let f0 : N →+ (∀ j, ZMod (m j).natAbs) :=
    AddMonoidHom.mk' (fun n j => ((φ n j : ℤ) : ZMod (m j).natAbs)) (by intros; funext j; simp)
  have hf0 : ∀ n j, f0 n j = ((φ n j : ℤ) : ZMod (m j).natAbs) := fun n j => rfl
  have hker : ∀ n : N, n ∈ f0.ker ↔ n ∈ Nb φ m := by
    intro n
    rw [mem_Nb, AddMonoidHom.mem_ker]
    constructor
    · intro h j
      have := congrFun h j
      simp only [f0, AddMonoidHom.mk'_apply, Pi.zero_apply] at this
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      exact Int.natAbs_dvd.1 this
    · intro h
      funext j
      simp only [f0, AddMonoidHom.mk'_apply, Pi.zero_apply]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natAbs_dvd.2 (h j)
  let Q := AddCircle (1 : ℚ)
  let F : N →+ Q := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℚ))).comp
    ((AddMonoidHom.mulRight ((d : ℚ)⁻¹)).comp ((Int.castAddHom ℚ).comp (p w₀).toAddMonoidHom))
  have hF : ∀ n : N, F n = ((((p w₀ n : ℤ) : ℚ) * (d : ℚ)⁻¹ : ℚ) : Q) := fun n => rfl
  have hFker : ∀ x ∈ f0.ker, F x = 0 := by
    intro x hx
    have hx' := (hker x).1 hx
    rw [hF, hpw₀' ⟨x, hx'⟩]
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨g ⟨x, hx'⟩, ?_⟩
    simp only [Int.cast_mul]
    field_simp
    simp
  let gX : (N ⧸ f0.ker) →+ Q := QuotientAddGroup.lift f0.ker F hFker
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_divisible (A := Q)) (QuotientAddGroup.kerLift f0)
    (QuotientAddGroup.kerLift_injective f0) gX
  have hhF : ∀ n : N, h (f0 n) = F n := by
    intro n
    have := DFunLike.congr_fun hh (QuotientAddGroup.mk n)
    rw [AddMonoidHom.comp_apply, QuotientAddGroup.kerLift_mk] at this
    exact this
  have hbasis : ∀ j, ∃ z : ℤ, h (Pi.single j 1) = (((z : ℚ) * ((m j : ℚ))⁻¹ : ℚ) : Q) := by
    intro j
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (h (Pi.single j 1))
    have h0 : (m j).natAbs • h (Pi.single j 1) = 0 := by
      rw [← map_nsmul]
      have : (m j).natAbs • (Pi.single j (1 : ZMod (m j).natAbs) :
          ∀ j, ZMod (m j).natAbs) = 0 := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_apply, hij]
      rw [this, map_zero]
    rw [← hq] at h0
    have hmj : ((m j).natAbs : ℚ) = (m j : ℚ) := by
      have : ((m j).natAbs : ℤ) = m j := by rw [Int.natCast_natAbs, abs_of_pos (hm j)]
      calc ((m j).natAbs : ℚ) = (((m j).natAbs : ℤ) : ℚ) := (Int.cast_natCast _).symm
        _ = m j := by rw [this]
    have h1 : (((m j : ℚ) * q : ℚ) : Q) = 0 := by
      rw [← h0, ← hmj]
      show _ = ((((m j).natAbs • q : ℚ)) : Q)
      rw [nsmul_eq_mul]
    rw [AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨z, hz⟩ := h1
    refine ⟨z, ?_⟩
    rw [← hq]
    congr 1
    have hm0 : (m j : ℚ) ≠ 0 := by exact_mod_cast (hm j).ne'
    field_simp
    rw [mul_comm]
    simpa using hz.symm
  choose z hz using hbasis
  have hsum : ∀ n : N,
      h (f0 n) = (((∑ j, (φ n j : ℚ) * ((z j : ℚ) * ((m j : ℚ))⁻¹) : ℚ)) : Q) := by
    intro n
    have : f0 n =
        ∑ j, (φ n j) • (Pi.single j (1 : ZMod (m j).natAbs) : ∀ j, ZMod (m j).natAbs) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [hf0]
      · intro b _ hb; simp [Pi.single_eq_of_ne (Ne.symm hb)]
      · simp
    rw [this, map_sum]
    simp_rw [map_zsmul, hz]
    have e := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℚ)))
      (fun j => (φ n j : ℚ) * ((z j : ℚ) * ((m j : ℚ))⁻¹)) Finset.univ
    refine Eq.trans ?_ e.symm
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [AddCircle.coe_zsmul]
  let V : N → ℚ := fun n =>
    ((p w₀ n : ℤ) : ℚ) * (d : ℚ)⁻¹ - ∑ j, (φ n j : ℚ) * ((z j : ℚ) * ((m j : ℚ))⁻¹)
  have hVint : ∀ n, ∃ k : ℤ, (k : ℚ) = V n := by
    intro n
    have h1 := hsum n
    rw [hhF, hF] at h1
    have h2 : ((V n : ℚ) : Q) = 0 := by
      simp only [V]
      rw [AddCircle.coe_sub, h1, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at h2
    obtain ⟨k, hk⟩ := h2
    exact ⟨k, by simpa using hk⟩
  have hVadd : ∀ n n', V (n + n') = V n + V n' := by
    intro n n'
    simp only [V, map_add, Int.cast_add, add_mul, Pi.add_apply, Finset.sum_add_distrib]
    ring
  let E : N →+ ℤ := AddMonoidHom.mk' (fun n => ⌊V n⌋) (by
    intro n n'
    apply Int.cast_injective (α := ℚ)
    have hE : ∀ x, ((⌊V x⌋ : ℤ) : ℚ) = V x := by
      intro x; obtain ⟨k, hk⟩ := hVint x; rw [← hk, Int.floor_intCast]
    push_cast
    rw [hE, hE, hE, hVadd])
  have hEV : ∀ n, ((E n : ℤ) : ℚ) = V n := by
    intro x; obtain ⟨k, hk⟩ := hVint x; show ((⌊V x⌋ : ℤ) : ℚ) = _; rw [← hk, Int.floor_intCast]
  obtain ⟨w₁, hw₁⟩ := (LinearMap.IsPerfPair.bijective_left p).2 E.toIntLinearMap
  refine ⟨w₁, ∑ j, z j • (LinearMap.proj j : Module.Dual ℤ (ι → ℤ)), ?_⟩
  ext n
  apply Int.cast_injective (α := ℚ)
  have h1 : ((p w₁ n : ℤ) : ℚ) = V n := by
    rw [hw₁]; exact hEV n
  have h2 : ((p w₀ n : ℤ) : ℚ) * (d : ℚ)⁻¹ = g n := by
    rw [hpw₀' n]; have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
    push_cast; field_simp
  have h3 : ∀ j, (φ n j : ℚ) * ((z j : ℚ) * ((m j : ℚ))⁻¹) = (φ' n j : ℚ) * z j := by
    intro j
    have hmj : (m j : ℚ) ≠ 0 := by exact_mod_cast (hm j).ne'
    have : (φ n j : ℚ) = m j * φ' n j := by exact_mod_cast (hφ' n j).symm
    rw [this]; field_simp
  simp only [LinearMap.add_apply, resM_apply, LinearMap.dualMap_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Int.cast_add,
    Int.cast_sum, Int.cast_mul]
  rw [h1]
  simp only [V, h2, h3]
  have h4 : ∑ x, (z x : ℚ) * (φ' n x : ℚ) = ∑ x, (φ' n x : ℚ) * z x :=
    Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [h4]; ring

end Lattice

section Cone

variable {M N ι : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι] [DecidableEq ι]

private abbrev orthSet (ι : Type*) [Fintype ι] : Set (ℝ ⊗[ℤ] (ι → ℤ)) :=
  {u | ∀ j : ι, 0 ≤ pairingBaseChange ℝ
    (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u
    (1 ⊗ₜ LinearMap.proj j)}

private noncomputable abbrev orthMonoid (ι : Type*) [Fintype ι] :
    AddSubmonoid (Module.Dual ℤ (ι → ℤ)) :=
  toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)) (orthSet ι)

private theorem pairing_res (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (φ : N →ₗ[ℤ] (ι → ℤ)) (m : ι → ℤ) (w : M)
    (n : ℝ ⊗[ℤ] Nb φ m) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ (Nb φ m) →ₗ[ℤ] Module.Dual ℤ (Nb φ m))
      (1 ⊗ₜ resM p φ m w) n =
    pairingBaseChange ℝ p.flip ((Nb φ m).subtype.baseChange ℝ n) (1 ⊗ₜ w) := by
  induction n using TensorProduct.induction_on with
  | zero => simp
  | tmul a l => simp [resM, mul_comm]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem pairing_dualMap {φ : N →ₗ[ℤ] (ι → ℤ)} {m : ι → ℤ} (φ' : Nb φ m →ₗ[ℤ] (ι → ℤ))
    (c : Module.Dual ℤ (ι → ℤ)) (n : ℝ ⊗[ℤ] Nb φ m) :
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ (Nb φ m) →ₗ[ℤ] Module.Dual ℤ (Nb φ m))
      (1 ⊗ₜ φ'.dualMap c) n =
    pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
      (φ'.baseChange ℝ n) (1 ⊗ₜ c) := by
  induction n using TensorProduct.induction_on with
  | zero => simp
  | tmul a l => simp [mul_comm]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem orth_of_mem {φ : N →ₗ[ℤ] (ι → ℤ)} {m : ι → ℤ} (hm : ∀ j, 0 < m j)
    {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)} (hφ' : ∀ n j, m j * φ' n j = φ n j)
    {σ : Set (ℝ ⊗[ℤ] N)} (hφσ : Set.MapsTo (φ.baseChange ℝ) σ (orthSet ι))
    {n : ℝ ⊗[ℤ] Nb φ m} (hn : (Nb φ m).subtype.baseChange ℝ n ∈ σ) :
    φ'.baseChange ℝ n ∈ orthSet ι := by
  intro j
  have key : ∀ v : ℝ ⊗[ℤ] Nb φ m,
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
        (φ.baseChange ℝ ((Nb φ m).subtype.baseChange ℝ v)) (1 ⊗ₜ LinearMap.proj j) =
      (m j : ℝ) * pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
        (φ'.baseChange ℝ v) (1 ⊗ₜ LinearMap.proj j) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [← hφ']; ring
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  have h := hφσ hn j
  rw [key] at h
  exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm j)).1 h

private theorem pairingBaseChange_flip' (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (x : ℝ ⊗[ℤ] M)
    (y : ℝ ⊗[ℤ] N) : pairingBaseChange ℝ p x y = pairingBaseChange ℝ p.flip y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b n => simp; ring
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private theorem mem_orthMonoid_iff (c : Module.Dual ℤ (ι → ℤ)) :
    c ∈ orthMonoid ι ↔ ∀ l, 0 ≤ c (Pi.single l 1) := by
  constructor
  · intro H l
    have H' : ∀ u ∈ orthSet ι, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u (1 ⊗ₜ c) := H
    have := H' (1 ⊗ₜ Pi.single l 1) (by
      intro l'
      by_cases h : l' = l <;> simp [Pi.single_apply, h])
    simpa using this
  · intro H u hu
    have hm : c = ∑ l, (c (Pi.single l 1)) • (LinearMap.proj l : Module.Dual ℤ (ι → ℤ)) := by
      apply (Pi.basisFun ℤ ι).ext
      intro i
      simp [Pi.single_apply]
    change 0 ≤ pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u (1 ⊗ₜ c)
    rw [hm, tmul_sum, map_sum]
    refine Finset.sum_nonneg fun l _ => ?_
    rw [TensorProduct.tmul_smul, map_zsmul]
    exact zsmul_nonneg (hu l) (H l)

private theorem orthMonoid_fg : (orthMonoid ι).FG := by
  rw [AddSubmonoid.fg_iff]
  refine ⟨Set.range fun l : ι => (LinearMap.proj l : Module.Dual ℤ (ι → ℤ)), ?_,
    Set.finite_range _⟩
  apply le_antisymm
  · rw [AddSubmonoid.closure_le]
    rintro c ⟨l, rfl⟩
    rw [SetLike.mem_coe, mem_orthMonoid_iff]
    intro l'
    by_cases h : l = l' <;> simp [Pi.single_apply, h]
  · intro c hc
    rw [mem_orthMonoid_iff] at hc
    have hm : c = ∑ l, (c (Pi.single l 1)).toNat •
        (LinearMap.proj l : Module.Dual ℤ (ι → ℤ)) := by
      apply (Pi.basisFun ℤ ι).ext
      intro i
      simp [Pi.single_apply, Int.toNat_of_nonneg (hc i), hc i]
    rw [hm]
    refine AddSubmonoid.sum_mem _ fun l _ => AddSubmonoid.nsmul_mem _ ?_ _
    exact AddSubmonoid.subset_closure ⟨l, rfl⟩

/-- The monoid `S = φ^*(P_σ) + (φ^♭)^*(ℕ^ι) ⊆ Hom(N^♭, ℤ)`. -/
private noncomputable def monS (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (ℝ ⊗[ℤ] N))
    (φ : N →ₗ[ℤ] (ι → ℤ)) (m : ι → ℤ) (φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)) :
    AddSubmonoid (Module.Dual ℤ (Nb φ m)) :=
  (toricMonoid ℝ p σ).map (resM p φ m).toAddMonoidHom ⊔
    (orthMonoid ι).map φ'.dualMap.toAddMonoidHom

private theorem mem_monS {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} {σ : Set (ℝ ⊗[ℤ] N)}
    {φ : N →ₗ[ℤ] (ι → ℤ)} {m : ι → ℤ} {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)}
    {s : Module.Dual ℤ (Nb φ m)} :
    s ∈ monS p σ φ m φ' ↔
      ∃ w ∈ toricMonoid ℝ p σ, ∃ c ∈ orthMonoid ι, s = resM p φ m w + φ'.dualMap c := by
  constructor
  · intro h
    obtain ⟨a, ⟨w, hw, rfl⟩, b, ⟨c, hc, rfl⟩, rfl⟩ := AddSubmonoid.mem_sup.1 h
    exact ⟨w, hw, c, hc, rfl⟩
  · rintro ⟨w, hw, c, hc, rfl⟩
    exact AddSubmonoid.add_mem_sup ⟨w, hw, rfl⟩ ⟨c, hc, rfl⟩

private theorem finite_of_perf [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] : Module.Finite ℤ M ∧ Module.Free ℤ M :=
  let e : M ≃ₗ[ℤ] Module.Dual ℤ N :=
    LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)
  ⟨Module.Finite.equiv e.symm, Module.Free.of_equiv e.symm⟩

/-- The dual cone of `S` is the cone `σ`, viewed in `N^♭_ℝ`. -/
private theorem dualCone_monS [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) {φ : N →ₗ[ℤ] (ι → ℤ)} {m : ι → ℤ}
    (hm : ∀ j, 0 < m j) {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)} (hφ' : ∀ n j, m j * φ' n j = φ n j)
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (orthSet ι)) :
    (dualConeBaseChange ℝ (LinearMap.id : Module.Dual ℤ (Nb φ m) →ₗ[ℤ] Module.Dual ℤ (Nb φ m))
      ((TensorProduct.mk ℤ ℝ (Module.Dual ℤ (Nb φ m)) 1) ''
        (monS p (σ : Set (ℝ ⊗[ℤ] N)) φ m φ' : Set (Module.Dual ℤ (Nb φ m)))) :
        Set (ℝ ⊗[ℤ] Nb φ m)) =
      ((Nb φ m).subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N)) := by
  haveI := (finite_of_perf p).1
  ext n
  simp only [SetLike.mem_coe, PointedCone.mem_dual, Set.mem_image, Set.mem_preimage,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    have hdd := PointedCone.IsRationalPolyhedral.dualConeBaseChange_dualConeBaseChange_flip
      (𝕜 := ℝ) (R := ℤ) p hσ
    have hrat := PointedCone.IsRationalPolyhedral.dualConeBaseChange hσ p.flip
    obtain ⟨T, hT⟩ := hrat
    have hmem : (Nb φ m).subtype.baseChange ℝ n ∈
        dualConeBaseChange ℝ p (dualConeBaseChange ℝ p.flip (σ : Set (ℝ ⊗[ℤ] N)) :
          Set (ℝ ⊗[ℤ] M)) := by
      rw [hT]
      unfold dualConeBaseChange
      rw [PointedCone.dual_hull, PointedCone.mem_dual]
      rintro x ⟨w, hw, rfl⟩
      have hwD : (1 : ℝ) ⊗ₜ[ℤ] w ∈ dualConeBaseChange ℝ p.flip (σ : Set (ℝ ⊗[ℤ] N)) := by
        rw [hT]; exact PointedCone.subset_hull ⟨w, hw, rfl⟩
      have hwP : w ∈ toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)) := hwD
      have hres := h (resM p φ m w) (mem_monS.2 ⟨w, hwP, 0, (orthMonoid ι).zero_mem, by simp⟩)
      simp only [TensorProduct.mk_apply] at hres
      rw [pairing_res] at hres
      rw [pairingBaseChange_flip']
      exact hres
    rw [hdd] at hmem
    exact hmem
  · intro hn s hs
    obtain ⟨w, hw, c, hc, rfl⟩ := mem_monS.1 hs
    simp only [TensorProduct.mk_apply, TensorProduct.tmul_add, map_add, LinearMap.add_apply]
    rw [pairing_res, pairing_dualMap]
    have hw' : ∀ u ∈ (σ : Set (ℝ ⊗[ℤ] N)), 0 ≤ pairingBaseChange ℝ p.flip u (1 ⊗ₜ w) := hw
    have hc' : ∀ u ∈ orthSet ι, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u (1 ⊗ₜ c) := hc
    exact add_nonneg (hw' _ hn) (hc' _ (orth_of_mem hm hφ' hφσ hn))

private theorem exists_sub_orthMonoid (c : Module.Dual ℤ (ι → ℤ)) :
    ∃ a ∈ orthMonoid ι, ∃ b ∈ orthMonoid ι, c = a - b := by
  have hproj : ∀ l, (LinearMap.proj l : Module.Dual ℤ (ι → ℤ)) ∈ orthMonoid ι := by
    intro l
    rw [mem_orthMonoid_iff]
    intro l'
    by_cases h : l' = l <;> simp [Pi.single_apply, h]
  refine ⟨∑ l, (c (Pi.single l 1)).toNat • (LinearMap.proj l : Module.Dual ℤ (ι → ℤ)),
    AddSubmonoid.sum_mem _ fun l _ => AddSubmonoid.nsmul_mem _ (hproj l) _,
    ∑ l, (-c (Pi.single l 1)).toNat • (LinearMap.proj l : Module.Dual ℤ (ι → ℤ)),
    AddSubmonoid.sum_mem _ fun l _ => AddSubmonoid.nsmul_mem _ (hproj l) _, ?_⟩
  apply (Pi.basisFun ℤ ι).ext
  intro i
  simp only [Pi.basisFun_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, Pi.single_apply, smul_eq_mul]
  simp

private theorem monS_fg [Module.Finite ℤ M] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    {φ : N →ₗ[ℤ] (ι → ℤ)} {m : ι → ℤ} {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)} :
    (monS p (σ : Set (ℝ ⊗[ℤ] N)) φ m φ').FG :=
  ((fg_toricMonoid p hσ).map _).sup (orthMonoid_fg.map _)

private theorem monS_sub [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {φ : N →ₗ[ℤ] (ι → ℤ)} {m : ι → ℤ} (hm : ∀ j, 0 < m j) {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)}
    (hφ' : ∀ n j, m j * φ' n j = φ n j) (g : Module.Dual ℤ (Nb φ m)) :
    ∃ s ∈ monS p (σ : Set (ℝ ⊗[ℤ] N)) φ m φ', ∃ s' ∈ monS p (σ : Set (ℝ ⊗[ℤ] N)) φ m φ',
      g = s - s' := by
  obtain ⟨w, c, rfl⟩ := exists_resM_add p hm hφ' g
  obtain ⟨a₁, ha₁, b₁, hb₁, hw⟩ := exists_mem_toricMonoid_sub_eq p hσ hσs w
  obtain ⟨a₂, ha₂, b₂, hb₂, hc⟩ := exists_sub_orthMonoid c
  refine ⟨resM p φ m a₁ + φ'.dualMap a₂, mem_monS.2 ⟨a₁, ha₁, a₂, ha₂, rfl⟩,
    resM p φ m b₁ + φ'.dualMap b₂, mem_monS.2 ⟨b₁, hb₁, b₂, hb₂, rfl⟩, ?_⟩
  rw [← hw, hc, map_sub, map_sub]
  abel

private theorem sat_monS [Module.Free ℤ N] [Module.Finite ℤ N] (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ)
    [p.IsPerfPair] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) {φ : N →ₗ[ℤ] (ι → ℤ)} {m : ι → ℤ}
    (hm : ∀ j, 0 < m j) {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)} (hφ' : ∀ n j, m j * φ' n j = φ n j)
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (orthSet ι)) :
    AddSubmonoid.nsmulSaturation (monS p (σ : Set (ℝ ⊗[ℤ] N)) φ m φ') =
      toricMonoid ℝ (LinearMap.id : Module.Dual ℤ (Nb φ m) →ₗ[ℤ] Module.Dual ℤ (Nb φ m))
        (((Nb φ m).subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N))) := by
  haveI := (finite_of_perf p).1
  rw [AddSubmonoid.nsmulSaturation_eq_toricMonoid (𝕜 := ℝ)
    (LinearMap.id : Module.Dual ℤ (Nb φ m) →ₗ[ℤ] Module.Dual ℤ (Nb φ m)) (monS_fg hσ),
    dualCone_monS p hσ hm hφ' hφσ]

end Cone

section Tens

/-- `B` as an algebra over itself through the ring endomorphism `g`. -/
private def Tw {B : Type*} [CommRing B] (g : B →+* B) : Type _ := B

private instance {B : Type*} [CommRing B] (g : B →+* B) : CommRing (Tw g) :=
  inferInstanceAs (CommRing B)

private instance {B : Type*} [CommRing B] (g : B →+* B) : Algebra B (Tw g) := g.toAlgebra

variable {k : Type*} [CommRing k] {B A C : Type*} [CommRing B] [CommRing A] [CommRing C]
  [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A] [Algebra k C]

private noncomputable def tensorLift (g : B →+* B) (ιA : A →ₐ[k] C) (ev : Tw g →+* C)
    (hcomm : ∀ r : B, ιA (algebraMap B A r) = ev (algebraMap B (Tw g) r)) :
    A ⊗[B] Tw g →ₐ[k] C :=
  letI : Algebra B C := (ιA.toRingHom.comp (algebraMap B A)).toAlgebra
  haveI : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq fun x => by
    show algebraMap k C x = ιA (algebraMap B A (algebraMap k B x))
    rw [← IsScalarTower.algebraMap_apply]
    exact (ιA.commutes x).symm
  (Algebra.TensorProduct.lift (S := B) (⟨ιA.toRingHom, fun _ => rfl⟩ : A →ₐ[B] C)
    (⟨ev, fun r => (hcomm r).symm⟩ : Tw g →ₐ[B] C) (fun _ _ => Commute.all _ _)).restrictScalars k

/-- Variant of `tensorLift` whose second map is a ring map out of `B`. -/
private noncomputable def tensorLiftB (g : B →+* B) (ιA : A →ₐ[k] C) (ev : B →+* C)
    (hcomm : ∀ r : B, ιA (algebraMap B A r) = ev (g r)) : A ⊗[B] Tw g →ₐ[k] C :=
  tensorLift g ιA ev hcomm

private theorem tensorLiftB_tmul (g : B →+* B) (ιA : A →ₐ[k] C) (ev : B →+* C)
    (hcomm : ∀ r : B, ιA (algebraMap B A r) = ev (g r)) (a : A) (b : B) :
    tensorLiftB g ιA ev hcomm (a ⊗ₜ (show Tw g from b)) = ιA a * ev b := rfl

/-- If `B` is spanned over `g(B)` by the family `y`, then `A ⊗[B] B_g` is spanned over `A` by
`1 ⊗ y`. -/
private theorem tensor_span (g : B →+* B) {T : Type*} [Fintype T] (y : T → B)
    (hspan : ∀ x : B, ∃ β : T → B, x = ∑ t, g (β t) * y t) (z : A ⊗[B] Tw g) :
    ∃ α : T → A, z = ∑ t, α t ⊗ₜ[B] (show Tw g from y t) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    symm
    exact Finset.sum_eq_zero fun t _ => TensorProduct.zero_tmul _ _
  | tmul a x =>
    obtain ⟨β, hβ⟩ := hspan x
    refine ⟨fun t => β t • a, ?_⟩
    have hx : x = ∑ t, β t • (show Tw g from y t) := by
      show (x : B) = _
      rw [hβ]
      rfl
    rw [hx, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add x y hx hy =>
    obtain ⟨α, rfl⟩ := hx
    obtain ⟨α', rfl⟩ := hy
    refine ⟨α + α', ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.add_apply, TensorProduct.add_tmul]

end Tens

section Alg

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem single_mem_supp {k M : Type*} [CommRing k] [AddCommMonoid M]
    (P : AddSubmonoid M) {q : M} (hq : q ∈ P) (a : k) :
    AddMonoidAlgebra.single q a ∈ supportedSubalgebra k P := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.coeff_single]
  refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
  rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hq

/-- The monomial `χ^q ∈ k[P]` for `q ∈ P`. -/
private noncomputable def mono {k M : Type*} [CommRing k] [AddCommMonoid M] (P : AddSubmonoid M)
    (q : M) (hq : q ∈ P) : supportedSubalgebra k P :=
  ⟨AddMonoidAlgebra.single q 1, single_mem_supp P hq 1⟩

private theorem mono_val {k M : Type*} [CommRing k] [AddCommMonoid M] (P : AddSubmonoid M)
    (q : M) (hq : q ∈ P) :
    ((mono P q hq : supportedSubalgebra k P) : AddMonoidAlgebra k M) =
      AddMonoidAlgebra.single q 1 := rfl

private theorem mono_mul {k M : Type*} [CommRing k] [AddCommMonoid M] (P : AddSubmonoid M)
    {a b : M} (ha : a ∈ P) (hb : b ∈ P) :
    (mono P a ha : supportedSubalgebra k P) * mono P b hb = mono P (a + b) (P.add_mem ha hb) := by
  apply Subtype.ext
  show AddMonoidAlgebra.single a (1 : k) * AddMonoidAlgebra.single b 1 =
    AddMonoidAlgebra.single (a + b) 1
  rw [AddMonoidAlgebra.single_mul_single, mul_one]

private theorem supported_induction {k M : Type*} [CommRing k] [AddCommMonoid M]
    (P : AddSubmonoid M) {motive : supportedSubalgebra k P → Prop} (x : supportedSubalgebra k P)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (a : k) x, motive x → motive (a • x))
    (mon : ∀ q (hq : q ∈ P), motive (mono P q hq)) : motive x := by
  have toSupp : ∀ x : AddMonoidAlgebra k M,
      x ∈ Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) →
        x ∈ supportedSubalgebra k P := fun x hx => by
    have : x ∈ AddMonoidAlgebra.supported k k (P : Set M) := by
      rw [AddMonoidAlgebra.supported_eq_span_single]; exact hx
    exact this
  have key : ∀ (x : AddMonoidAlgebra k M)
      (hxs : x ∈ Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M))),
      motive ⟨x, toSupp x hxs⟩ := by
    intro x hxs
    induction hxs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨q, hq, rfl⟩ := hx
      exact mon q hq
    | zero => exact zero
    | add x y hx hy ihx ihy => exact add _ _ ihx ihy
    | smul a x hx ih => exact smul a _ ih
  obtain ⟨x, hx⟩ := x
  have hxs : x ∈ Submodule.span k
      ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) := by
    rw [← AddMonoidAlgebra.supported_eq_span_single]; exact hx
  exact key x hxs

/-- The map `c ↦ c ∘ diag(m)` of `Dual ℤ ℤ^ι`, i.e. the dual of `[m]`. -/
private noncomputable abbrev Dd (m : ι → ℤ) :
    Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ) :=
  (Matrix.diagonal m).mulVecLin.dualMap

private theorem Dd_apply (m : ι → ℤ) (c : Module.Dual ℤ (ι → ℤ)) (x : ι → ℤ) :
    Dd m c x = c (fun j => m j * x j) := by
  show c ((Matrix.diagonal m).mulVecLin x) = _
  rw [diag_apply]

private theorem Dd_single (m : ι → ℤ) (c : Module.Dual ℤ (ι → ℤ)) (i : ι) :
    Dd m c (Pi.single i 1) = m i * c (Pi.single i 1) := by
  rw [Dd_apply]
  have : (fun j => m j * (Pi.single i (1 : ℤ) : ι → ℤ) j) =
      m i • (Pi.single i (1 : ℤ) : ι → ℤ) := by
    funext j; by_cases h : j = i <;> simp [Pi.single_apply, h]
  rw [this, map_zsmul, smul_eq_mul]

/-- The functional `x ↦ ∑ a_l x_l`. -/
private def sumProj (a : ι → ℤ) : Module.Dual ℤ (ι → ℤ) :=
  ∑ l, a l • (LinearMap.proj l : Module.Dual ℤ (ι → ℤ))

private theorem sumProj_single (a : ι → ℤ) (i : ι) : sumProj a (Pi.single i 1) = a i := by
  simp only [sumProj, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

private theorem sumProj_mem {a : ι → ℤ} (ha : ∀ i, 0 ≤ a i) : sumProj a ∈ orthMonoid ι := by
  rw [mem_orthMonoid_iff]; intro i; rw [sumProj_single]; exact ha i

private theorem eq_sumProj (c : Module.Dual ℤ (ι → ℤ)) :
    c = sumProj fun l => c (Pi.single l 1) := by
  apply (Pi.basisFun ℤ ι).ext
  intro i
  rw [Pi.basisFun_apply, sumProj_single]

private theorem Dd_sumProj (m : ι → ℤ) (a : ι → ℤ) :
    Dd m (sumProj a) = sumProj fun l => m l * a l := by
  rw [eq_sumProj (Dd m (sumProj a))]
  congr 1
  funext i
  rw [Dd_single, sumProj_single]

private theorem Dd_mem (m : ι → ℤ) (hm : ∀ j, 0 < m j) {q : Module.Dual ℤ (ι → ℤ)}
    (hq : q ∈ orthMonoid ι) : Dd m q ∈ orthMonoid ι := by
  rw [mem_orthMonoid_iff] at hq ⊢
  intro l
  rw [Dd_single]
  exact mul_nonneg (hm l).le (hq l)

/-- The monomial `∑ r_j e_j^*` with `0 ≤ r_j < m_j`. -/
private def rvec (m : ι → ℤ) (r : ∀ j, Fin (m j).toNat) : Module.Dual ℤ (ι → ℤ) :=
  sumProj fun j => ((r j : ℕ) : ℤ)

private theorem rvec_mem (m : ι → ℤ) (r : ∀ j, Fin (m j).toNat) : rvec m r ∈ orthMonoid ι :=
  sumProj_mem fun j => Int.natCast_nonneg _

private theorem exists_decomp (m : ι → ℤ) (hm : ∀ j, 0 < m j) {c : Module.Dual ℤ (ι → ℤ)}
    (hc : c ∈ orthMonoid ι) :
    ∃ q ∈ orthMonoid ι, ∃ r : ∀ j, Fin (m j).toNat, c = Dd m q + rvec m r := by
  have hc' := (mem_orthMonoid_iff c).1 hc
  have hmpos : ∀ j, 0 < (m j).toNat := fun j => by have := hm j; omega
  refine ⟨sumProj fun l => (((c (Pi.single l 1)).toNat / (m l).toNat : ℕ) : ℤ),
    sumProj_mem fun l => Int.natCast_nonneg _,
    fun j => ⟨(c (Pi.single j 1)).toNat % (m j).toNat, Nat.mod_lt _ (hmpos j)⟩, ?_⟩
  rw [Dd_sumProj, rvec]
  apply (Pi.basisFun ℤ ι).ext
  intro i
  rw [Pi.basisFun_apply, LinearMap.add_apply, sumProj_single, sumProj_single]
  have h3 : ((m i).toNat : ℤ) = m i := Int.toNat_of_nonneg (hm i).le
  have h4 : (((m i).toNat * ((c (Pi.single i 1)).toNat / (m i).toNat) +
      (c (Pi.single i 1)).toNat % (m i).toNat : ℕ) : ℤ) = ((c (Pi.single i 1)).toNat : ℤ) := by
    rw [Nat.div_add_mod]
  have h5 : ((c (Pi.single i 1)).toNat : ℤ) = c (Pi.single i 1) := Int.toNat_of_nonneg (hc' i)
  rw [Nat.cast_add, Nat.cast_mul, h3] at h4
  linarith

/-- `k[ℕ^ι]` is spanned over the image of `[m]^*` by the monomials `χ^{rvec r}`, `r < m`. -/
private theorem orth_span {k : Type*} [CommRing k] (m : ι → ℤ) (hm : ∀ j, 0 < m j)
    (g : supportedSubalgebra k (orthMonoid ι) →+* supportedSubalgebra k (orthMonoid ι))
    (hgadd : ∀ (a : k) x, g (a • x) = a • g x)
    (hg : ∀ q (hq : q ∈ orthMonoid ι),
      g (mono (orthMonoid ι) q hq) = mono (orthMonoid ι) (Dd m q) (Dd_mem m hm hq))
    (x : supportedSubalgebra k (orthMonoid ι)) :
    ∃ β : (∀ j, Fin (m j).toNat) → supportedSubalgebra k (orthMonoid ι),
      x = ∑ r, g (β r) * mono (orthMonoid ι) (rvec m r) (rvec_mem m r) := by
  classical
  refine supported_induction (orthMonoid ι)
    (motive := fun x : supportedSubalgebra k (orthMonoid ι) => ∃ β : (∀ j, Fin (m j).toNat) →
      supportedSubalgebra k (orthMonoid ι),
      x = ∑ r, g (β r) * mono (orthMonoid ι) (rvec m r) (rvec_mem m r)) x ?_ ?_ ?_ ?_
  · exact ⟨0, by simp⟩
  · rintro x y ⟨β, rfl⟩ ⟨β', rfl⟩
    refine ⟨β + β', ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.add_apply, map_add, add_mul]
  · rintro a x ⟨β, rfl⟩
    refine ⟨a • β, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Pi.smul_apply, hgadd, smul_mul_assoc]
  · intro q hq
    obtain ⟨q', hq', r0, hdec⟩ := exists_decomp m hm hq
    subst hdec
    refine ⟨Pi.single r0 (mono (orthMonoid ι) q' hq'), ?_⟩
    rw [Finset.sum_eq_single r0]
    · rw [Pi.single_eq_same, hg, mono_mul]
    · intro r _ hr
      rw [Pi.single_eq_of_ne hr, map_zero, zero_mul]
    · simp

end Alg

section Twist

variable {k : Type*} [CommRing k] {G : Type*} [AddCommGroup G]

/-- The scalar twist `χ^g ↦ ε(g)⁻¹ χ^g` of the group algebra `k[G]` by a character
`ε : G → kˣ`. -/
private noncomputable def twist (ε : Multiplicative G →* kˣ) :
    AddMonoidAlgebra k G →ₐ[k] AddMonoidAlgebra k G :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra k G) G
    { toFun := fun x => (((ε x)⁻¹ : kˣ) : k) • AddMonoidAlgebra.of k G x
      map_one' := by rw [map_one ε, inv_one, Units.val_one, one_smul, map_one]
      map_mul' := fun x y => by
        rw [smul_mul_smul_comm, map_mul ε, mul_inv, Units.val_mul,
          map_mul (AddMonoidAlgebra.of k G)] }

private theorem twist_single (ε : Multiplicative G →* kˣ) (g : G) (c : k) :
    twist ε (AddMonoidAlgebra.single g c) =
      AddMonoidAlgebra.single g (c * (((ε (Multiplicative.ofAdd g))⁻¹ : kˣ) : k)) := by
  rw [twist, AddMonoidAlgebra.lift_single]
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, AddMonoidAlgebra.of_apply, toAdd_ofAdd]
  rw [smul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, mul_comm]

private theorem twist_injective (ε : Multiplicative G →* kˣ) : Function.Injective (twist ε) := by
  have key : (twist ε⁻¹).comp (twist ε) = AlgHom.id k (AddMonoidAlgebra k G) := by
    refine AddMonoidAlgebra.algHom_ext (fun g => ?_) (Subsingleton.elim _ _)
    rw [AlgHom.comp_apply, twist_single, twist_single, AlgHom.id_apply]
    congr 1
    rw [MonoidHom.inv_apply, inv_inv, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      mul_one]
  intro x y hxy
  have := congrArg (twist ε⁻¹) hxy
  rwa [← AlgHom.comp_apply, key, ← AlgHom.comp_apply, key] at this

private theorem single_mul_eq_zero' (t : G) (y : AddMonoidAlgebra k G)
    (h : AddMonoidAlgebra.single t (1 : k) * y = 0) : y = 0 := by
  have := congrArg (AddMonoidAlgebra.single (-t) (1 : k) * ·) h
  simpa [← mul_assoc, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def.symm]
    using this

/-- `χ^w ↦ ε(f w)⁻¹ χ^{f w}`. -/
private noncomputable def twistedMap {M : Type*} [AddCommMonoid M] (f : M →+ G)
    (ε : Multiplicative G →* kˣ) : AddMonoidAlgebra k M →ₐ[k] AddMonoidAlgebra k G :=
  (twist ε).comp (AddMonoidAlgebra.mapDomainAlgHom k k f)

private theorem twistedMap_single {M : Type*} [AddCommMonoid M] (f : M →+ G)
    (ε : Multiplicative G →* kˣ) (w : M) (c : k) :
    twistedMap f ε (AddMonoidAlgebra.single w c) =
      AddMonoidAlgebra.single (f w) (c * (((ε (Multiplicative.ofAdd (f w)))⁻¹ : kˣ) : k)) := by
  rw [twistedMap, AlgHom.comp_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.mapDomain_single, twist_single]

end Twist

section Roots

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (k) in
/-- The monoid of tuples of `m_j`-th roots of unity. -/
private def rootsSub (m : ι → ℤ) : Submonoid (ι → kˣ) where
  carrier := {ζ | ∀ j, ζ j ^ (m j).toNat = 1}
  mul_mem' := fun {a b} ha hb j => by
    rw [Pi.mul_apply, mul_pow, ha j, hb j, mul_one]
  one_mem' := fun j => by simp

private theorem rootsSub_finite (m : ι → ℤ) (hm : ∀ j, 0 < m j) : Finite (rootsSub k m) := by
  have hfin : ∀ j, ({z : kˣ | z ^ (m j).toNat = 1}).Finite := by
    intro j
    have hpos : 0 < (m j).toNat := by have := hm j; omega
    refine ((Polynomial.nthRootsFinset (m j).toNat (1 : k)).finite_toSet.preimage
      Units.val_injective.injOn).subset ?_
    intro z hz
    simp only [Set.mem_preimage, Finset.mem_coe, Polynomial.mem_nthRootsFinset hpos]
    rw [← Units.val_pow_eq_pow_val, show z ^ (m j).toNat = 1 from hz, Units.val_one]
  have h2 : (rootsSub k m : Set (ι → kˣ)).Finite :=
    (Set.Finite.pi (t := fun j => {z : kˣ | z ^ (m j).toNat = 1}) hfin).subset
      fun ζ hζ => Set.mem_univ_pi.2 hζ
  exact h2.to_subtype

/-- The character `ζ ↦ ∏ ζ_j^{r_j}` of the monoid of roots of unity. -/
private noncomputable def rootChar (m : ι → ℤ) (r : ∀ j, Fin (m j).toNat) :
    rootsSub k m →* k where
  toFun ζ := ∏ j, ((ζ.1 j : kˣ) : k) ^ (r j : ℕ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Submonoid.coe_mul, Pi.mul_apply, Units.val_mul, mul_pow, Finset.prod_mul_distrib]

private theorem rootChar_apply (m : ι → ℤ) (r : ∀ j, Fin (m j).toNat) (ζ : rootsSub k m) :
    rootChar m r ζ = ∏ j, ((ζ.1 j : kˣ) : k) ^ (r j : ℕ) := rfl

private theorem rootChar_injective [IsAlgClosed k] [CharZero k] (m : ι → ℤ)
    (hm : ∀ j, 0 < m j) : Function.Injective (rootChar (k := k) m) := by
  intro r r' h
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hpos : (m j).toNat ≠ 0 := by have := hm j; omega
  haveI : NeZero (m j).toNat := ⟨hpos⟩
  obtain ⟨ω, hprim⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k (m j).toNat
  have hu : IsUnit ω := hprim.isUnit hpos
  let ζ : rootsSub k m := ⟨Function.update (fun _ => 1) j hu.unit, fun i => by
    by_cases hi : i = j
    · subst hi
      apply Units.ext
      simpa [IsUnit.unit_spec] using hprim.pow_eq_one
    · simp [hi]⟩
  have := congrArg (fun f => f ζ) h
  simp only [rootChar, MonoidHom.coe_mk, OneHom.coe_mk] at this
  rw [Finset.prod_eq_single j, Finset.prod_eq_single j] at this
  · simp only [ζ, Function.update_self, IsUnit.unit_spec] at this
    exact hj (Fin.ext (hprim.pow_inj (r j).2 (r' j).2 this))
  all_goals first
    | (intro i _ hi; simp [ζ, Function.update_of_ne hi])
    | (intro hj; exact absurd (Finset.mem_univ j) hj)

/-- Orthogonality of the characters `ζ ↦ ζ^r` with values in a group algebra. -/
private theorem rootChar_indep_alg [IsAlgClosed k] [CharZero k] {G : Type*} [AddCommGroup G]
    (m : ι → ℤ) (hm : ∀ j, 0 < m j) (Z : (∀ j, Fin (m j).toNat) → AddMonoidAlgebra k G)
    (h : ∀ ζ : rootsSub k m, ∑ r, rootChar m r ζ • Z r = 0) : ∀ r, Z r = 0 := by
  have hli := (linearIndependent_monoidHom (rootsSub k m) k).comp _ (rootChar_injective m hm)
  rw [Fintype.linearIndependent_iff] at hli
  intro r
  apply AddMonoidAlgebra.ext
  ext g
  have key := hli (fun r => (Z r).coeff g) (funext fun ζ => by
    have := congrArg (fun x : AddMonoidAlgebra k G => x.coeff g) (h ζ)
    simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_zero] at this
    simpa [Finset.sum_apply, Finsupp.finset_sum_apply, mul_comm] using this) r
  simpa using key

/-- The character `c ↦ ∏ ζ_j^{c(e_j)}` of `Hom(ℤ^ι, ℤ)`. -/
private def ell (ζ : ι → kˣ) : Multiplicative (Module.Dual ℤ (ι → ℤ)) →* kˣ where
  toFun c := ∏ j, ζ j ^ ((Multiplicative.toAdd c) (Pi.single j 1) : ℤ)
  map_one' := by simp
  map_mul' a b := by simp [zpow_add, Finset.prod_mul_distrib]

private theorem ell_apply (ζ : ι → kˣ) (c : Module.Dual ℤ (ι → ℤ)) :
    ell ζ (Multiplicative.ofAdd c) = ∏ j, ζ j ^ (c (Pi.single j 1) : ℤ) := rfl

private theorem ell_rvec {m : ι → ℤ} (ζ : rootsSub k m) (r : ∀ j, Fin (m j).toNat) :
    ((ell ζ.1 (Multiplicative.ofAdd (rvec m r)) : kˣ) : k) = rootChar m r ζ := by
  rw [ell_apply, Units.coe_prod, rootChar_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [rvec, sumProj_single, Units.val_zpow_eq_zpow_val]
  simp

private theorem ell_Dd {m : ι → ℤ} (hm : ∀ j, 0 < m j) (ζ : rootsSub k m)
    (c : Module.Dual ℤ (ι → ℤ)) : ell ζ.1 (Multiplicative.ofAdd (Dd m c)) = 1 := by
  rw [ell_apply]
  refine Finset.prod_eq_one fun j _ => ?_
  have hz : ζ.1 j ^ (m j) = 1 := by
    rw [← Int.toNat_of_nonneg (hm j).le, zpow_natCast]
    exact ζ.2 j
  rw [Dd_single, zpow_mul, hz, one_zpow]

end Roots

section Family

variable {k : Type*} [Field k] {M N ι : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype ι]
  [DecidableEq ι]

/-- `χ^w ↦ ε(r w)⁻¹ χ^{r w}` on `k[P_σ]`. -/
private noncomputable def thetaA (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (ℝ ⊗[ℤ] N))
    (φ : N →ₗ[ℤ] (ι → ℤ)) (m : ι → ℤ) (ε : Multiplicative (Module.Dual ℤ (Nb φ m)) →* kˣ) :
    supportedSubalgebra k (toricMonoid ℝ p σ) →ₐ[k]
      AddMonoidAlgebra k (Module.Dual ℤ (Nb φ m)) :=
  (twistedMap (resM p φ m).toAddMonoidHom ε).comp (Subalgebra.val _)

variable (k) in
/-- `χ^c ↦ χ^{(φ^♭)^* c}` on `k[ℕ^ι]`. -/
private noncomputable def thetaB (φ : N →ₗ[ℤ] (ι → ℤ)) (m : ι → ℤ)
    (φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)) :
    supportedSubalgebra k (orthMonoid ι) →ₐ[k] AddMonoidAlgebra k (Module.Dual ℤ (Nb φ m)) :=
  (AddMonoidAlgebra.mapDomainAlgHom k k φ'.dualMap.toAddMonoidHom).comp (Subalgebra.val _)

private theorem thetaA_mono (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (ℝ ⊗[ℤ] N))
    (φ : N →ₗ[ℤ] (ι → ℤ)) (m : ι → ℤ) (ε : Multiplicative (Module.Dual ℤ (Nb φ m)) →* kˣ)
    {w : M} (hw : w ∈ toricMonoid ℝ p σ) :
    (thetaA p σ φ m ε (mono (toricMonoid ℝ p σ) w hw) :
        AddMonoidAlgebra k (Module.Dual ℤ (Nb φ m))) =
      AddMonoidAlgebra.single (resM p φ m w)
        (((ε (Multiplicative.ofAdd (resM p φ m w)))⁻¹ : kˣ) : k) := by
  show twistedMap _ ε (AddMonoidAlgebra.single w 1) = _
  rw [twistedMap_single, one_mul]
  rfl

private theorem thetaB_mono (φ : N →ₗ[ℤ] (ι → ℤ)) (m : ι → ℤ) (φ' : Nb φ m →ₗ[ℤ] (ι → ℤ))
    {c : Module.Dual ℤ (ι → ℤ)} (hc : c ∈ orthMonoid ι) :
    (thetaB k φ m φ' (mono (orthMonoid ι) c hc) :
        AddMonoidAlgebra k (Module.Dual ℤ (Nb φ m))) =
      AddMonoidAlgebra.single (φ'.dualMap c) 1 := by
  show AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single c 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

private theorem thetaA_compat (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) (σ : Set (ℝ ⊗[ℤ] N))
    {φ : N →ₗ[ℤ] (ι → ℤ)} {ψ : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] M}
    (hφψ : ∀ m' u, p (ψ m') u = m' (φ u)) {m : ι → ℤ} {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)}
    (hφ' : ∀ n j, m j * φ' n j = φ n j)
    (gφ : supportedSubalgebra k (orthMonoid ι) →ₐ[k] supportedSubalgebra k (toricMonoid ℝ p σ))
    (hgφ : ∀ x, (gφ x : AddMonoidAlgebra k M) = AddMonoidAlgebra.mapDomain ψ.toAddMonoidHom
      (x : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))))
    (gm : supportedSubalgebra k (orthMonoid ι) →ₐ[k] supportedSubalgebra k (orthMonoid ι))
    (hgm : ∀ x, (gm x : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))) =
      AddMonoidAlgebra.mapDomain (Dd m).toAddMonoidHom
        (x : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))))
    (ε : Multiplicative (Module.Dual ℤ (Nb φ m)) →* kˣ)
    (hε : ∀ c, ε (Multiplicative.ofAdd (φ'.dualMap (Dd m c))) = 1)
    (b : supportedSubalgebra k (orthMonoid ι)) :
    thetaA p σ φ m ε (gφ b) = thetaB k φ m φ' (gm b) := by
  refine supported_induction (orthMonoid ι)
    (motive := fun b : supportedSubalgebra k (orthMonoid ι) =>
      thetaA p σ φ m ε (gφ b) = thetaB k φ m φ' (gm b)) b ?_ ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add, map_add, map_add, map_add, hx, hy]
  · intro a x hx
    rw [map_smul, map_smul, map_smul, map_smul, hx]
  · intro q hq
    show twistedMap _ ε ((gφ (mono (orthMonoid ι) q hq) : AddMonoidAlgebra k M)) =
      AddMonoidAlgebra.mapDomain φ'.dualMap.toAddMonoidHom
        ((gm (mono (orthMonoid ι) q hq) : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))))
    rw [hgφ, hgm, mono_val, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single, twistedMap_single]
    have h1 : (resM p φ m).toAddMonoidHom (ψ.toAddMonoidHom q) = φ'.dualMap (Dd m q) :=
      resM_psi p hφψ hφ' q
    rw [h1, hε, inv_one, Units.val_one, one_mul]
    rfl

/-- Every unit of an algebraically closed field has an `n`-th root, for `n ≠ 0`. -/
private theorem exists_zpow_eq [IsAlgClosed k] (u : kˣ) (n : ℤ) (hn : n ≠ 0) :
    ∃ b : kˣ, b ^ n = u := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) (n := n.natAbs) (Int.natAbs_pos.2 hn)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (Int.natAbs_ne_zero.2 hn)] at hz
    exact u.ne_zero hz.symm
  have hzu : (Units.mk0 z hz0) ^ n.natAbs = u := Units.ext (by simpa using hz)
  rcases le_or_gt 0 n with h | h
  · refine ⟨Units.mk0 z hz0, ?_⟩
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using hzu
  · refine ⟨(Units.mk0 z hz0)⁻¹, ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, n = -(a : ℤ) := ⟨n.natAbs, by omega⟩
    rw [zpow_neg, zpow_natCast, inv_pow, inv_inv]
    simpa using hzu

/-- A character `Hom(N^♭, ℤ) → kˣ` extending `ell ζ` along `(φ^♭)^*`; it exists since `kˣ` is
divisible. -/
private theorem exists_hchar [IsAlgClosed k] {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hφ : Function.Surjective (φ.baseChange ℚ)) {m : ι → ℤ} (hm : ∀ j, 0 < m j)
    {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)} (hφ' : ∀ n j, m j * φ' n j = φ n j) (ζ : ι → kˣ) :
    ∃ ε : Multiplicative (Module.Dual ℤ (Nb φ m)) →* kˣ,
      ∀ c, ε (Multiplicative.ofAdd (φ'.dualMap c)) = ell ζ (Multiplicative.ofAdd c) := by
  letI : DivisibleBy (Additive kˣ) ℤ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨b, hb⟩ := exists_zpow_eq (Additive.toMul a) n hn
    exact ⟨Additive.ofMul b, by simp [← ofMul_zpow, hb]⟩
  let g : Module.Dual ℤ (ι → ℤ) →+ Additive kˣ :=
    { toFun := fun c => Additive.ofMul (ell ζ (Multiplicative.ofAdd c))
      map_zero' := by simp
      map_add' := fun a b => by simp }
  obtain ⟨h, hh⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_divisible (Additive kˣ)) φ'.dualMap.toAddMonoidHom
    (dualMap_injective_flat hφ hm hφ') g
  refine ⟨{ toFun := fun x => Additive.toMul (h (Multiplicative.toAdd x))
            map_one' := by simp
            map_mul' := fun a b => by simp }, fun c => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hh c)

end Family

section AbsFamily

variable {k : Type*} [Field k] {G : Type*} [AddCommGroup G] {A B : Type*} [CommRing A]
  [CommRing B] [Algebra k A] [Algebra k B] [Algebra B A] [IsScalarTower k B A]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (gm : B →ₐ[k] B) (θ0 : A →ₐ[k] AddMonoidAlgebra k G) (θB : B →ₐ[k] AddMonoidAlgebra k G)

/-- The map `k[P_σ] ⊗_{k[t]} k[t] → k[G]` attached to the twist `ε`. -/
private noncomputable def thetaFam (ε : Multiplicative G →* kˣ)
    (hcomm : ∀ b : B, twist ε (θ0 (algebraMap B A b)) = θB (gm b)) :
    A ⊗[B] Tw gm.toRingHom →ₐ[k] AddMonoidAlgebra k G :=
  tensorLiftB gm.toRingHom ((twist ε).comp θ0) θB.toRingHom hcomm

private theorem thetaFam_tmul (ε : Multiplicative G →* kˣ)
    (hcomm : ∀ b : B, twist ε (θ0 (algebraMap B A b)) = θB (gm b)) (a : A) (b : B) :
    thetaFam gm θ0 θB ε hcomm (a ⊗ₜ (show Tw gm.toRingHom from b)) =
      twist ε (θ0 a) * θB b := rfl

/-- The family `thetaFam` is jointly injective: a tensor killed by all `z` vanishes. -/
private theorem thetaFam_inj [IsAlgClosed k] [CharZero k] {m : ι → ℤ}
    (ε : ↥(rootsSub k m) → Multiplicative G →* kˣ)
    (hcomm : ∀ (z : ↥(rootsSub k m)) (b : B), twist (ε z) (θ0 (algebraMap B A b)) = θB (gm b))
    (hm : ∀ j, 0 < m j) (y : (∀ j, Fin (m j).toNat) → B)
    (w : (∀ j, Fin (m j).toNat) → G)
    (hy : ∀ r, θB (y r) = AddMonoidAlgebra.single (w r) 1)
    (hε : ∀ (z : ↥(rootsSub k m)) r,
      ((ε z (Multiplicative.ofAdd (w r)) : kˣ) : k) = rootChar m r z)
    (hspan : ∀ x : B, ∃ β : (∀ j, Fin (m j).toNat) → B, x = ∑ r, gm (β r) * y r)
    (hinj : Function.Injective θ0) (x : A ⊗[B] Tw gm.toRingHom)
    (hx : ∀ z, thetaFam gm θ0 θB (ε z) (hcomm z) x = 0) : x = 0 := by
  classical
  obtain ⟨α, rfl⟩ := tensor_span gm.toRingHom y (fun x => hspan x) x
  set Z : (∀ j, Fin (m j).toNat) → AddMonoidAlgebra k G :=
    fun r => θ0 (α r) * AddMonoidAlgebra.single (w r) 1 with hZ
  have key : ∀ z, thetaFam gm θ0 θB (ε z) (hcomm z)
      (∑ r, α r ⊗ₜ[B] (show Tw gm.toRingHom from y r)) =
      twist (ε z) (∑ r, rootChar m r z • Z r) := by
    intro z
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [thetaFam_tmul, hy, map_smul, hZ]
    simp only [map_mul, twist_single, one_mul]
    have e1 : AddMonoidAlgebra.single (w r) (((ε z (Multiplicative.ofAdd (w r)))⁻¹ : kˣ) : k) =
        (((ε z (Multiplicative.ofAdd (w r)))⁻¹ : kˣ) : k) •
          AddMonoidAlgebra.single (w r) (1 : k) := by
      rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [← hε z r, e1, mul_smul_comm, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_smul]
  have h0 : ∀ z : ↥(rootsSub k m), ∑ r, rootChar m r z • Z r = 0 := by
    intro z
    apply twist_injective (ε z)
    rw [← key z, hx z, map_zero]
  have hZ0 := rootChar_indep_alg m hm Z h0
  have hα : ∀ r, α r = 0 := by
    intro r
    apply hinj
    rw [map_zero]
    exact single_mul_eq_zero' (w r) _ (by rw [mul_comm]; exact hZ0 r)
  exact Finset.sum_eq_zero fun t _ => by rw [hα t]; exact TensorProduct.zero_tmul _ _

/-- The image of `thetaFam` is the monoid algebra `k[S]`, if its two factors land in `k[S]` and
every character of `S` is a scalar multiple of a product of images. -/
private theorem thetaFam_range (S : AddSubmonoid G) (ε : Multiplicative G →* kˣ)
    (hcomm : ∀ b : B, twist ε (θ0 (algebraMap B A b)) = θB (gm b))
    (hA : ∀ a, twist ε (θ0 a) ∈ supportedSubalgebra k S)
    (hB : ∀ b, θB b ∈ supportedSubalgebra k S)
    (hgen : ∀ s ∈ S, ∃ (c : k) (a : A) (b : B),
      AddMonoidAlgebra.single s (1 : k) = c • (twist ε (θ0 a) * θB b))
    (y : AddMonoidAlgebra k G) :
    y ∈ supportedSubalgebra k S ↔ ∃ x, thetaFam gm θ0 θB ε hcomm x = y := by
  constructor
  · intro hy
    have hy' : y ∈ AddMonoidAlgebra.supported k k (S : Set G) := hy
    rw [AddMonoidAlgebra.supported_eq_span_single] at hy'
    clear hy
    induction hy' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      obtain ⟨c, a, b, hcab⟩ := hgen s hs
      exact ⟨c • (a ⊗ₜ (show Tw gm.toRingHom from b)), by
        rw [map_smul, thetaFam_tmul]; exact hcab.symm⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩
    | smul c x _ hx =>
      obtain ⟨x', rfl⟩ := hx
      exact ⟨c • x', map_smul _ _ _⟩
  · rintro ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a b =>
      exact (Subalgebra.mul_mem _ (hA a) (hB b))
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

end AbsFamily

section Normalization

/-- The integral closure of a quotient of a ring surjecting onto `k[S]` is `k[sat S]`. -/
private theorem exists_integralClosure_equiv {k : Type*} [Field k] {G : Type*} [AddCommGroup G]
    [Module.Free ℤ G] [Module.Finite ℤ G] {S : AddSubmonoid G} (hS : S.FG)
    (hSG : ∀ g : G, ∃ s ∈ S, ∃ s' ∈ S, g = s - s')
    {R : Type*} [CommRing R] (Θ : R →+* supportedSubalgebra k S) (hΘ : Function.Surjective Θ)
    {P2 : AddSubmonoid G} (hP : AddSubmonoid.nsmulSaturation S = P2) :
    ∃ Λ : integralClosure (R ⧸ RingHom.ker Θ) (FractionRing (R ⧸ RingHom.ker Θ)) ≃+*
        supportedSubalgebra k P2,
      ∀ r : R, ((Λ (algebraMap (R ⧸ RingHom.ker Θ)
        (integralClosure (R ⧸ RingHom.ker Θ) (FractionRing (R ⧸ RingHom.ker Θ)))
        (Ideal.Quotient.mk (RingHom.ker Θ) r)) : supportedSubalgebra k P2) :
          AddMonoidAlgebra k G) = ((Θ r : supportedSubalgebra k S) : AddMonoidAlgebra k G) := by
  subst hP
  haveI := isFractionRing_supportedSubalgebra (R := k) hSG
  let e0 : R ⧸ RingHom.ker Θ ≃+* supportedSubalgebra k S :=
    RingHom.quotientKerEquivOfSurjective hΘ
  have he0 : ∀ r, e0 (Ideal.Quotient.mk (RingHom.ker Θ) r) = Θ r :=
    RingHom.quotientKerEquivOfSurjective_apply_mk hΘ
  let f : FractionRing (R ⧸ RingHom.ker Θ) ≃+* FractionRing (AddMonoidAlgebra k G) :=
    IsFractionRing.ringEquivOfRingEquiv e0
  have hf : ∀ x, f (algebraMap (R ⧸ RingHom.ker Θ) (FractionRing (R ⧸ RingHom.ker Θ)) x) =
      algebraMap (supportedSubalgebra k S) (FractionRing (AddMonoidAlgebra k G)) (e0 x) :=
    fun x => IsLocalization.ringEquivOfRingEquiv_eq _ _
  have hic := coe_integralClosure_supportedSubalgebra_eq_image_nsmulSaturation (k := k) hS hSG
  have hle : S ≤ AddSubmonoid.nsmulSaturation S :=
    fun m hm => ⟨1, one_ne_zero, by simpa using hm⟩
  have hSle : ∀ y, y ∈ supportedSubalgebra k S →
      y ∈ supportedSubalgebra k (AddSubmonoid.nsmulSaturation S) := by
    intro y hy
    have hy' : y ∈ AddMonoidAlgebra.supported k k (S : Set G) := hy
    exact AddMonoidAlgebra.supported_mono (by exact_mod_cast hle) hy'
  have hint1 : ∀ x : FractionRing (R ⧸ RingHom.ker Θ),
      IsIntegral (R ⧸ RingHom.ker Θ) x → IsIntegral (supportedSubalgebra k S) (f x) := by
    intro x hx
    refine IsIntegral.map_of_comp_eq e0.toRingHom f.toRingHom ?_ hx
    ext x
    exact (hf x).symm
  have hint2 : ∀ x : FractionRing (AddMonoidAlgebra k G),
      IsIntegral (supportedSubalgebra k S) x → IsIntegral (R ⧸ RingHom.ker Θ) (f.symm x) := by
    intro x hx
    refine IsIntegral.map_of_comp_eq e0.symm.toRingHom f.symm.toRingHom ?_ hx
    ext y
    have := hf (e0.symm y)
    rw [RingEquiv.apply_symm_apply] at this
    show algebraMap (R ⧸ RingHom.ker Θ) (FractionRing (R ⧸ RingHom.ker Θ)) (e0.symm y) =
      f.symm (algebraMap (supportedSubalgebra k S) (FractionRing (AddMonoidAlgebra k G)) y)
    exact (f.symm_apply_eq.2 this.symm).symm
  have hmemIC : ∀ y : supportedSubalgebra k (AddSubmonoid.nsmulSaturation S),
      IsIntegral (R ⧸ RingHom.ker Θ)
        (f.symm (algebraMap (AddMonoidAlgebra k G) (FractionRing (AddMonoidAlgebra k G)) y.1)) := by
    intro y
    refine hint2 _ ?_
    have : algebraMap (AddMonoidAlgebra k G) (FractionRing (AddMonoidAlgebra k G)) y.1 ∈
        (integralClosure (supportedSubalgebra k S) (FractionRing (AddMonoidAlgebra k G)) :
          Set (FractionRing (AddMonoidAlgebra k G))) := by
      rw [hic]; exact ⟨y.1, y.2, rfl⟩
    exact this
  let Φ : supportedSubalgebra k (AddSubmonoid.nsmulSaturation S) →+*
      integralClosure (R ⧸ RingHom.ker Θ) (FractionRing (R ⧸ RingHom.ker Θ)) :=
    { toFun := fun y => ⟨f.symm (algebraMap (AddMonoidAlgebra k G)
        (FractionRing (AddMonoidAlgebra k G)) y.1), hmemIC y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hΦinj : Function.Injective Φ := by
    intro y y' hyy
    have h1 := congrArg Subtype.val hyy
    have h2 : algebraMap (AddMonoidAlgebra k G) (FractionRing (AddMonoidAlgebra k G)) y.1 =
        algebraMap (AddMonoidAlgebra k G) (FractionRing (AddMonoidAlgebra k G)) y'.1 :=
      f.symm.injective h1
    exact Subtype.ext (IsFractionRing.injective (AddMonoidAlgebra k G)
      (FractionRing (AddMonoidAlgebra k G)) h2)
  have hΦsurj : Function.Surjective Φ := by
    rintro ⟨x, hx⟩
    have h1 : f x ∈ (integralClosure (supportedSubalgebra k S)
        (FractionRing (AddMonoidAlgebra k G)) : Set (FractionRing (AddMonoidAlgebra k G))) :=
      hint1 x hx
    rw [hic] at h1
    obtain ⟨g, hg, hgx⟩ := h1
    refine ⟨⟨g, hg⟩, Subtype.ext ?_⟩
    show f.symm (algebraMap (AddMonoidAlgebra k G) (FractionRing (AddMonoidAlgebra k G)) g) = x
    rw [hgx, RingEquiv.symm_apply_apply]
  refine ⟨(RingEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩).symm, fun r => ?_⟩
  have hy0 : (Θ r : AddMonoidAlgebra k G) ∈
      supportedSubalgebra k (AddSubmonoid.nsmulSaturation S) :=
    hSle _ (Θ r).2
  have key : (RingEquiv.ofBijective Φ ⟨hΦinj, hΦsurj⟩) ⟨(Θ r : AddMonoidAlgebra k G), hy0⟩ =
      algebraMap (R ⧸ RingHom.ker Θ)
        (integralClosure (R ⧸ RingHom.ker Θ) (FractionRing (R ⧸ RingHom.ker Θ)))
        (Ideal.Quotient.mk (RingHom.ker Θ) r) := by
    apply Subtype.ext
    show f.symm (algebraMap (AddMonoidAlgebra k G) (FractionRing (AddMonoidAlgebra k G))
      (Θ r : AddMonoidAlgebra k G)) =
      algebraMap (R ⧸ RingHom.ker Θ) (FractionRing (R ⧸ RingHom.ker Θ))
        (Ideal.Quotient.mk (RingHom.ker Θ) r)
    rw [RingEquiv.symm_apply_eq, hf, he0]
    rfl
  rw [← key, RingEquiv.symm_apply_apply]

/-- If a Noetherian ring `R` embeds into a finite product of copies of the domain `k[S]` through
surjections `Θ z`, then `R` is reduced, its minimal primes are the kernels of the `Θ z`, and the
normalization of `R / ker Θ z` is `k[sat S]`. -/
private theorem abstract_core {k : Type*} [Field k] {G : Type*} [AddCommGroup G]
    [Module.Free ℤ G] [Module.Finite ℤ G]
    {S : AddSubmonoid G} (hS : S.FG) (hSG : ∀ g : G, ∃ s ∈ S, ∃ s' ∈ S, g = s - s')
    {P2 : AddSubmonoid G} (hP : AddSubmonoid.nsmulSaturation S = P2)
    {R : Type*} [CommRing R] [IsNoetherianRing R] {Z : Type*} [Finite Z] [Nonempty Z]
    (Θ : Z → R →+* supportedSubalgebra k S) (hsurj : ∀ z, Function.Surjective (Θ z))
    (hbot : ⨅ z, RingHom.ker (Θ z) = ⊥) :
    IsReduced R ∧ Nonempty (minimalPrimes R) ∧ Finite (minimalPrimes R) ∧
      ∀ q : minimalPrimes R, ∃ z : Z,
        ∃ Λ : integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)) ≃+* supportedSubalgebra k P2,
          ∀ r : R, ((Λ (algebraMap (R ⧸ q.1)
            (integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)))
            (Ideal.Quotient.mk q.1 r)) : supportedSubalgebra k P2) : AddMonoidAlgebra k G) =
              ((Θ z r : supportedSubalgebra k S) : AddMonoidAlgebra k G) := by
  haveI : IsDomain (supportedSubalgebra k S) := isDomain_supportedSubalgebra S
  haveI hp : ∀ z, (RingHom.ker (Θ z)).IsPrime := fun z => RingHom.ker_isPrime _
  have hN : ∀ z, IsNoetherianRing (R ⧸ RingHom.ker (Θ z)) := fun z => inferInstance
  have hiso : ∀ i j, Nonempty ((R ⧸ RingHom.ker (Θ i)) ≃+* (R ⧸ RingHom.ker (Θ j))) := fun i j =>
    ⟨(RingHom.quotientKerEquivOfSurjective (hsurj i)).trans
      (RingHom.quotientKerEquivOfSurjective (hsurj j)).symm⟩
  have hmin := minimalPrimes_eq_range_of_iInf_eq_bot (fun z => RingHom.ker (Θ z)) hbot hN hiso
  refine ⟨⟨fun x hx => ?_⟩, ?_, ?_, ?_⟩
  · have hmem : x ∈ ⨅ z, RingHom.ker (Θ z) := by
      rw [Submodule.mem_iInf]
      intro z
      exact (RingHom.mem_ker).2 ((hx.map (Θ z)).eq_zero)
    rw [hbot] at hmem
    exact (Submodule.mem_bot R).1 hmem
  · obtain ⟨z⟩ := ‹Nonempty Z›
    exact ⟨⟨RingHom.ker (Θ z), by rw [hmin]; exact ⟨z, rfl⟩⟩⟩
  · have : (minimalPrimes R).Finite := by rw [hmin]; exact Set.finite_range _
    exact this.to_subtype
  · intro q
    have hq : q.1 ∈ Set.range fun z => RingHom.ker (Θ z) := by rw [← hmin]; exact q.2
    obtain ⟨z, hz⟩ := hq
    refine ⟨z, ?_⟩
    have key : ∀ (I : Ideal R), RingHom.ker (Θ z) = I →
        ∃ Λ : integralClosure (R ⧸ I) (FractionRing (R ⧸ I)) ≃+* supportedSubalgebra k P2,
          ∀ r : R, ((Λ (algebraMap (R ⧸ I) (integralClosure (R ⧸ I) (FractionRing (R ⧸ I)))
            (Ideal.Quotient.mk I r)) : supportedSubalgebra k P2) : AddMonoidAlgebra k G) =
              ((Θ z r : supportedSubalgebra k S) : AddMonoidAlgebra k G) := by
      intro I hI
      subst hI
      exact exists_integralClosure_equiv hS hSG (Θ z) (hsurj z) hP
    exact key q.1 hz

/-- The semigroup algebra of a finitely generated monoid is a finitely generated algebra. -/
private theorem finiteType_supportedSubalgebra {k M : Type*} [CommRing k] [AddCommGroup M]
    (P : AddSubmonoid M) (hfg : P.FG) : Algebra.FiniteType k (supportedSubalgebra k P) := by
  classical
  obtain ⟨G, hG, hGfin⟩ := (AddSubmonoid.fg_iff P).mp hfg
  rw [← Subalgebra.fg_iff_finiteType]
  refine ⟨hGfin.toFinset.image (fun m => AddMonoidAlgebra.of' k M m), ?_⟩
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    intro f hf
    simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image] at hf
    obtain ⟨m, hmG, rfl⟩ := hf
    have hmP : m ∈ P := hG ▸ AddSubmonoid.subset_closure hmG
    rw [AddMonoidAlgebra.of'_apply]
    show _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
    rw [AddMonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨m, hmP, rfl⟩
  · intro f hf
    have hf' : f ∈ AddMonoidAlgebra.supported k k (P : Set M) := hf
    rw [AddMonoidAlgebra.supported_eq_span_single] at hf'
    have hle : Submodule.span k ((fun m => AddMonoidAlgebra.single m (1 : k)) '' (P : Set M)) ≤
        (Algebra.adjoin k (↑(hGfin.toFinset.image
          (fun m => AddMonoidAlgebra.of' k M m)) : Set (AddMonoidAlgebra k M))).toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      rw [← hG] at hm
      induction hm using AddSubmonoid.closure_induction with
      | mem x hx =>
        refine Algebra.subset_adjoin ?_
        simp only [Finset.coe_image, Set.Finite.coe_toFinset, Set.mem_image]
        exact ⟨x, hx, rfl⟩
      | zero =>
        have : (AddMonoidAlgebra.single (0 : M) (1 : k)) = 1 := rfl
        simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule, this]
        exact Subalgebra.one_mem _
      | add x y hx hy ihx ihy =>
        have : (AddMonoidAlgebra.single (x + y) (1 : k)) =
            AddMonoidAlgebra.single x 1 * AddMonoidAlgebra.single y 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]
        simp only [SetLike.mem_coe, Subalgebra.mem_toSubmodule] at ihx ihy ⊢
        rw [this]
        exact Subalgebra.mul_mem _ ihx ihy
    exact hle hf'

/-- `A ⊗[B] B_g` is a finite `A`-module when `B` is spanned over `g(B)` by a finite family. -/
private theorem tensor_finite {A B : Type*} [CommRing A] [CommRing B] [Algebra B A]
    (g : B →+* B) {T : Type*} [Fintype T] (y : T → B)
    (hspan : ∀ x : B, ∃ β : T → B, x = ∑ t, g (β t) * y t) :
    Module.Finite A (A ⊗[B] Tw g) := by
  classical
  refine ⟨⟨Finset.univ.image fun t => (1 : A) ⊗ₜ[B] (show Tw g from y t), ?_⟩⟩
  rw [eq_top_iff]
  intro z _
  obtain ⟨α, rfl⟩ := tensor_span g y hspan z
  refine Submodule.sum_mem _ fun t _ => ?_
  have : α t ⊗ₜ[B] (show Tw g from y t) = α t • ((1 : A) ⊗ₜ[B] (show Tw g from y t)) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.2
    (Finset.mem_image.2 ⟨t, Finset.mem_univ t, rfl⟩)))

/-- The algebraic core: the tensor product `A ⊗[B] B_g` has the required pushout property, is
reduced, of finite type, and the normalizations of its components are `k[sat S]`. -/
private theorem generic_core {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type*} [AddCommGroup G] [Module.Free ℤ G] [Module.Finite ℤ G]
    {S : AddSubmonoid G} (hS : S.FG) (hSG : ∀ g : G, ∃ s ∈ S, ∃ s' ∈ S, g = s - s')
    {P2 : AddSubmonoid G} (hP : AddSubmonoid.nsmulSaturation S = P2)
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra B A] [IsScalarTower k B A] [Algebra.FiniteType k A]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℤ} (hm : ∀ j, 0 < m j)
    (gm : B →ₐ[k] B) (θ0 : A →ₐ[k] AddMonoidAlgebra k G) (θB : B →ₐ[k] AddMonoidAlgebra k G)
    (ε : ↥(rootsSub k m) → Multiplicative G →* kˣ)
    (hcomm : ∀ (z : ↥(rootsSub k m)) (b : B),
      twist (ε z) (θ0 (algebraMap B A b)) = θB (gm b))
    (y : (∀ j, Fin (m j).toNat) → B) (w : (∀ j, Fin (m j).toNat) → G)
    (hy : ∀ r, θB (y r) = AddMonoidAlgebra.single (w r) 1)
    (hε : ∀ (z : ↥(rootsSub k m)) r,
      ((ε z (Multiplicative.ofAdd (w r)) : kˣ) : k) = rootChar m r z)
    (hspan : ∀ x : B, ∃ β : (∀ j, Fin (m j).toNat) → B, x = ∑ r, gm (β r) * y r)
    (hinj : Function.Injective θ0)
    (hA : ∀ z a, twist (ε z) (θ0 a) ∈ supportedSubalgebra k S)
    (hB : ∀ b, θB b ∈ supportedSubalgebra k S)
    (hgen : ∀ (z : ↥(rootsSub k m)), ∀ s ∈ S, ∃ (c : k) (a : A) (b : B),
      AddMonoidAlgebra.single s (1 : k) = c • (twist (ε z) (θ0 a) * θB b)) :
    ∃ (R : Type u) (_ : CommRing R) (jA : A →+* R) (jB : B →+* R),
      IsPushout (CommRingCat.ofHom (algebraMap B A)) (CommRingCat.ofHom gm.toRingHom)
        (CommRingCat.ofHom jA) (CommRingCat.ofHom jB) ∧
      (jA.comp (algebraMap k A)).FiniteType ∧ IsReduced R ∧ Nonempty (minimalPrimes R) ∧
      Finite (minimalPrimes R) ∧
      ∀ q : minimalPrimes R,
        ∃ (Λ : integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)) ≃+*
            supportedSubalgebra k P2)
          (Θ : R →+* supportedSubalgebra k P2),
          (∀ r : R, Λ (algebraMap (R ⧸ q.1) (integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)))
            (Ideal.Quotient.mk q.1 r)) = Θ r) ∧
          ∀ b : B, ((Θ (jB b) : supportedSubalgebra k P2) :
            AddMonoidAlgebra k G) = θB b := by
  classical
  subst hP
  haveI hAfg : Module.Finite A (A ⊗[B] Tw gm.toRingHom) :=
    tensor_finite gm.toRingHom y (fun x => hspan x)
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : IsNoetherianRing (A ⊗[B] Tw gm.toRingHom) :=
    isNoetherian_of_tower A (inferInstance : IsNoetherian A (A ⊗[B] Tw gm.toRingHom))
  have hrange := fun z => thetaFam_range gm θ0 θB S (ε z) (hcomm z) (hA z) hB (hgen z)
  let Θ : ↥(rootsSub k m) → (A ⊗[B] Tw gm.toRingHom) →+* supportedSubalgebra k S := fun z =>
    ((thetaFam gm θ0 θB (ε z) (hcomm z)).codRestrict (supportedSubalgebra k S)
      (fun x => (hrange z _).2 ⟨x, rfl⟩)).toRingHom
  have hΘ : ∀ z x, ((Θ z x : supportedSubalgebra k S) : AddMonoidAlgebra k G) =
      thetaFam gm θ0 θB (ε z) (hcomm z) x := fun z x => rfl
  have hsurj : ∀ z, Function.Surjective (Θ z) := by
    intro z y'
    obtain ⟨x, hx⟩ := (hrange z y'.1).1 y'.2
    exact ⟨x, Subtype.ext (by rw [hΘ]; exact hx)⟩
  haveI : Nonempty (↥(rootsSub k m)) := ⟨⟨1, Submonoid.one_mem _⟩⟩
  haveI := rootsSub_finite (k := k) m hm
  have hbot : ⨅ z, RingHom.ker (Θ z) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_iInf] at hx
    rw [Submodule.mem_bot]
    refine thetaFam_inj gm θ0 θB ε hcomm hm y w hy hε hspan hinj x (fun z => ?_)
    have h2 := congrArg Subtype.val ((RingHom.mem_ker).1 (hx z))
    rw [hΘ] at h2
    exact h2
  obtain ⟨hred, hne, hfin, hq⟩ := abstract_core hS hSG rfl Θ hsurj hbot
  have hle : S ≤ AddSubmonoid.nsmulSaturation S :=
    fun m hm => ⟨1, one_ne_zero, by simpa using hm⟩
  have hSle : supportedSubalgebra k S ≤
      supportedSubalgebra k (AddSubmonoid.nsmulSaturation S) := by
    intro y hy
    have hy' : y ∈ AddMonoidAlgebra.supported k k (S : Set G) := hy
    exact AddMonoidAlgebra.supported_mono (by exact_mod_cast hle) hy'
  refine ⟨A ⊗[B] Tw gm.toRingHom, inferInstance, Algebra.TensorProduct.includeLeftRingHom,
    (Algebra.TensorProduct.includeRight : Tw gm.toRingHom →ₐ[B] A ⊗[B] Tw gm.toRingHom).toRingHom,
    CommRingCat.isPushout_tensorProduct B A (Tw gm.toRingHom), ?_, hred, hne, hfin, ?_⟩
  · refine RingHom.FiniteType.comp ?_ (RingHom.finiteType_algebraMap.2 inferInstance)
    exact (RingHom.finite_algebraMap.2 hAfg :
      (algebraMap A (A ⊗[B] Tw gm.toRingHom)).Finite).finiteType
  · intro q
    have hq' := hq q
    obtain ⟨z, Λ, hΛ⟩ := hq'
    refine ⟨Λ, (Subalgebra.inclusion hSle).toRingHom.comp (Θ z), fun r => Subtype.ext (hΛ r), ?_⟩
    intro b
    show ((Θ z (1 ⊗ₜ[B] (show Tw gm.toRingHom from b)) : supportedSubalgebra k S) :
      AddMonoidAlgebra k G) = θB b
    rw [hΘ]
    show twist (ε z) (θ0 1) * θB b = θB b
    rw [map_one, map_one, one_mul]

end Normalization

section Concrete

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M N ι : Type v} [AddCommGroup M]
  [AddCommGroup N] [Fintype ι] [DecidableEq ι]

/-- The algebraic core for the toric data: see `generic_core`. -/
private theorem concrete_core [Module.Free ℤ N] [Module.Finite ℤ N]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) {φ : N →ₗ[ℤ] (ι → ℤ)}
    (hφ : Function.Surjective (φ.baseChange ℚ)) {ψ : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] M}
    (hφψ : ∀ m' u, p (ψ m') u = m' (φ u))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (orthSet ι)) {m : ι → ℤ}
    (hm : ∀ j, 0 < m j) {φ' : Nb φ m →ₗ[ℤ] (ι → ℤ)} (hφ' : ∀ n j, m j * φ' n j = φ n j)
    (gφ : supportedSubalgebra k (orthMonoid ι) →ₐ[k]
      supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))))
    (hgφ : ∀ x, (gφ x : AddMonoidAlgebra k M) = AddMonoidAlgebra.mapDomain ψ.toAddMonoidHom
      (x : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))))
    (gm : supportedSubalgebra k (orthMonoid ι) →ₐ[k] supportedSubalgebra k (orthMonoid ι))
    (hgm : ∀ x, (gm x : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))) =
      AddMonoidAlgebra.mapDomain (Dd m).toAddMonoidHom
        (x : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ)))) :
    ∃ (R : Type (max u v)) (_ : CommRing R)
      (jA : ↥(supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) →+* R)
      (jB : ↥(supportedSubalgebra k (orthMonoid ι)) →+* R),
      IsPushout (CommRingCat.ofHom gφ.toRingHom) (CommRingCat.ofHom gm.toRingHom)
        (CommRingCat.ofHom jA) (CommRingCat.ofHom jB) ∧
      (jA.comp (algebraMap k _)).FiniteType ∧ IsReduced R ∧ Nonempty (minimalPrimes R) ∧
      Finite (minimalPrimes R) ∧
      ∀ q : minimalPrimes R,
        ∃ (Λ : integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)) ≃+*
            supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ (Nb φ m) →ₗ[ℤ] Module.Dual ℤ (Nb φ m))
              (((Nb φ m).subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N)))))
          (Θ : R →+* supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ (Nb φ m) →ₗ[ℤ] Module.Dual ℤ (Nb φ m))
              (((Nb φ m).subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N))))),
          (∀ r : R, Λ (algebraMap (R ⧸ q.1) (integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)))
            (Ideal.Quotient.mk q.1 r)) = Θ r) ∧
          ∀ b, ((Θ (jB b) : supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ (Nb φ m) →ₗ[ℤ] Module.Dual ℤ (Nb φ m))
              (((Nb φ m).subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N))))) :
              AddMonoidAlgebra k (Module.Dual ℤ (Nb φ m))) =
            AddMonoidAlgebra.mapDomain φ'.dualMap.toAddMonoidHom
              (b : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))) := by
  classical
  haveI := (finite_of_perf p).1
  set S := monS p (σ : Set (ℝ ⊗[ℤ] N)) φ m φ' with hSdef
  have hS : S.FG := monS_fg hσ
  have hSG : ∀ g : Module.Dual ℤ (Nb φ m), ∃ s ∈ S, ∃ s' ∈ S, g = s - s' :=
    monS_sub p hσ hσs hm hφ'
  have hP := sat_monS p hσ hm hφ' hφσ
  haveI : Algebra.FiniteType k
      (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) :=
    finiteType_supportedSubalgebra _ (fg_toricMonoid p hσ)
  letI : Algebra (supportedSubalgebra k (orthMonoid ι))
      (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) := gφ.toRingHom.toAlgebra
  haveI : IsScalarTower k (supportedSubalgebra k (orthMonoid ι))
      (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) :=
    IsScalarTower.of_algebraMap_eq fun c => (gφ.commutes c).symm
  choose ε hε using fun z : ↥(rootsSub k m) => exists_hchar hφ hm hφ' z.1
  have hε1 : ∀ z c, ε z (Multiplicative.ofAdd (φ'.dualMap (Dd m c))) = 1 := by
    intro z c
    rw [hε]
    exact ell_Dd hm z c
  let θ0 : supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))) →ₐ[k]
      AddMonoidAlgebra k (Module.Dual ℤ (Nb φ m)) :=
    (AddMonoidAlgebra.mapDomainAlgHom k k (resM p φ m).toAddMonoidHom).comp (Subalgebra.val _)
  have hcomm : ∀ (z : ↥(rootsSub k m)) (b : supportedSubalgebra k (orthMonoid ι)),
      twist (ε z) (θ0 (algebraMap _ _ b)) = thetaB k φ m φ' (gm b) := fun z b =>
    thetaA_compat p (σ : Set (ℝ ⊗[ℤ] N)) hφψ hφ' gφ hgφ gm hgm (ε z) (hε1 z) b
  have hgmono : ∀ q (hq : q ∈ orthMonoid ι), gm.toRingHom (mono (orthMonoid ι) q hq) =
      mono (orthMonoid ι) (Dd m q) (Dd_mem m hm hq) := by
    intro q hq
    apply Subtype.ext
    show (gm (mono (orthMonoid ι) q hq) : AddMonoidAlgebra k (Module.Dual ℤ (ι → ℤ))) = _
    rw [hgm, mono_val, AddMonoidAlgebra.mapDomain_single]
    rfl
  have hspan := orth_span m hm gm.toRingHom (fun a x => map_smul gm a x) hgmono
  have hinj : Function.Injective θ0 := by
    intro a a' haa
    apply Subtype.ext
    exact AddMonoidAlgebra.mapDomain_injective (resM_injective p φ hm) haa
  have hSmem : ∀ {w : M}, w ∈ toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)) → resM p φ m w ∈ S :=
    fun {w} hw => mem_monS.2 ⟨w, hw, 0, (orthMonoid ι).zero_mem, by simp⟩
  have hSmem' : ∀ {c : Module.Dual ℤ (ι → ℤ)}, c ∈ orthMonoid ι → φ'.dualMap c ∈ S :=
    fun {c} hc => mem_monS.2 ⟨0, (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))).zero_mem, c, hc, by simp⟩
  have hA : ∀ (z : ↥(rootsSub k m)) a, twist (ε z) (θ0 a) ∈ supportedSubalgebra k S := by
    intro z a
    refine supported_induction (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))
      (motive := fun a => twist (ε z) (θ0 a) ∈ supportedSubalgebra k S) a ?_ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [map_add, map_add]; exact add_mem hx hy
    · intro c x hx
      rw [map_smul, map_smul]; exact Subalgebra.smul_mem _ hx c
    · intro w hw
      change (thetaA p (σ : Set (ℝ ⊗[ℤ] N)) φ m (ε z) (mono _ w hw)) ∈ _
      rw [thetaA_mono p (σ : Set (ℝ ⊗[ℤ] N)) φ m (ε z) hw]
      exact single_mem_supp S (hSmem hw) _
  have hB : ∀ b, thetaB k φ m φ' b ∈ supportedSubalgebra k S := by
    intro b
    refine supported_induction (orthMonoid ι)
      (motive := fun b => thetaB k φ m φ' b ∈ supportedSubalgebra k S) b ?_ ?_ ?_ ?_
    · simp
    · intro x y hx hy
      rw [map_add]; exact add_mem hx hy
    · intro c x hx
      rw [map_smul]; exact Subalgebra.smul_mem _ hx c
    · intro c hc
      rw [thetaB_mono φ m φ' hc]
      exact single_mem_supp S (hSmem' hc) _
  have hgen : ∀ (z : ↥(rootsSub k m)), ∀ s ∈ S, ∃ (c : k) (a : supportedSubalgebra k
        (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) (b : supportedSubalgebra k (orthMonoid ι)),
      AddMonoidAlgebra.single s (1 : k) = c • (twist (ε z) (θ0 a) * thetaB k φ m φ' b) := by
    intro z s hs
    obtain ⟨w, hw, c, hc, rfl⟩ := mem_monS.1 hs
    refine ⟨((ε z (Multiplicative.ofAdd (resM p φ m w)) : kˣ) : k), mono _ w hw, mono _ c hc, ?_⟩
    change AddMonoidAlgebra.single _ _ =
      _ • (thetaA p (σ : Set (ℝ ⊗[ℤ] N)) φ m (ε z) (mono _ w hw) *
        thetaB k φ m φ' (mono _ c hc))
    rw [thetaA_mono p (σ : Set (ℝ ⊗[ℤ] N)) φ m (ε z) hw, thetaB_mono (k := k) φ m φ' hc,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.smul_single, smul_eq_mul,
      mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  exact generic_core hS hSG hP hm gm θ0 (thetaB k φ m φ') ε hcomm
    (fun r => mono (orthMonoid ι) (rvec m r) (rvec_mem m r))
    (fun r => φ'.dualMap (rvec m r)) (fun r => thetaB_mono φ m φ' (rvec_mem m r))
    (fun z r => by rw [hε]; exact ell_rvec z r) (fun x => hspan x) hinj hA hB hgen

end Concrete

section Scheme

/-- A scheme isomorphic to the spectrum of a Noetherian ring has finitely many irreducible
components in each quasi-compact open. -/
private theorem finite_irreducibleComponents_of_iso_spec {R : Type u} [CommRing R]
    [IsNoetherianRing R] {Y : Scheme.{u}} (e : Spec (.of R) ≅ Y) :
    ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite := by
  haveI : TopologicalSpace.NoetherianSpace Y :=
    (Scheme.Hom.homeomorph e.inv).isInducing.noetherianSpace
  exact fun U _ => (TopologicalSpace.NoetherianSpace.set (U : Set Y)).finite_irreducibleComponents

/-- The scheme-theoretic assembly: from a pushout square of rings and the description of the
normalization of each component of `R`, the fibre product has finitely many irreducible components
in each quasi-compact open, and its normalization is a disjoint union of copies of `Spec C`. -/
private theorem scheme_assembly {k : Type u} [Field k] {A B C R : Type u} [CommRing A]
    [CommRing B] [CommRing C] [CommRing R] (gφ : B →+* A) (gm : B →+* B) (jA : A →+* R)
    (jB : B →+* R)
    (hpush : IsPushout (CommRingCat.ofHom gφ) (CommRingCat.ofHom gm) (CommRingCat.ofHom jA)
      (CommRingCat.ofHom jB))
    (a : k →+* A) (hft : (jA.comp a).FiniteType) (hred : IsReduced R)
    (hne : Nonempty (minimalPrimes R)) (hfin : Finite (minimalPrimes R)) (g' : B →+* C)
    (hq : ∀ q : minimalPrimes R,
      ∃ (Λ : integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)) ≃+* C) (Θ : R →+* C),
        (∀ r : R, Λ (algebraMap (R ⧸ q.1) (integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)))
          (Ideal.Quotient.mk q.1 r)) = Θ r) ∧ ∀ b, Θ (jB b) = g' b)
    (Xφ : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of B))
    (hXφ : Xφ = Spec.map (CommRingCat.ofHom gφ))
    (Xm : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of B))
    (hXm : Xm = Spec.map (CommRingCat.ofHom gm))
    (Xφ' : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of B))
    (hXφ' : Xφ' = Spec.map (CommRingCat.ofHom g')) :
    ∃ hY : ∀ U : (pullback Xφ Xm).Opens, IsCompact (U : Set ((pullback Xφ Xm : Scheme.{u}))) →
        (irreducibleComponents U).Finite,
      ∃ (κ : Type u) (_ : Finite κ) (_ : Nonempty κ)
        (e : (pullback Xφ Xm).normalizationScheme hY ≅ ∐ fun _ : κ => Spec (CommRingCat.of C)),
        e.hom ≫ Sigma.desc (fun _ => Xφ') =
          (pullback Xφ Xm).normalization hY ≫ pullback.snd Xφ Xm := by
  subst hXφ hXm hXφ'
  have hP := isPullback_SpecMap_of_isPushout _ _ _ _ hpush
  haveI : IsNoetherianRing R := by
    letI : Algebra k R := (jA.comp a).toAlgebra
    haveI : Algebra.FiniteType k R := hft
    exact Algebra.FiniteType.isNoetherianRing k R
  have hY := finite_irreducibleComponents_of_iso_spec hP.isoPullback
  refine ⟨hY, ?_⟩
  let φ : Spec (CommRingCat.of R) ≅
      pullback (Spec.map (CommRingCat.ofHom gφ)) (Spec.map (CommRingCat.ofHom gm)) :=
    hP.isoPullback
  have hφsnd : φ.hom ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom jB) := hP.isoPullback_hom_snd
  let f : pullback (Spec.map (CommRingCat.ofHom gφ)) (Spec.map (CommRingCat.ofHom gm)) ⟶
      Spec (CommRingCat.of k) := φ.inv ≫ Spec.map (CommRingCat.ofHom (jA.comp a))
  haveI : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (jA.comp a))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]; exact hft
  haveI : LocallyOfFiniteType f := by
    show LocallyOfFiniteType (φ.inv ≫ Spec.map (CommRingCat.ofHom (jA.comp a)))
    infer_instance
  haveI : QuasiCompact f := by
    show QuasiCompact (φ.inv ≫ Spec.map (CommRingCat.ofHom (jA.comp a)))
    infer_instance
  haveI : IsReduced (CommRingCat.of R) := hred
  obtain ⟨-, -, -, -, -, -, hlast⟩ := normalization_structure_of_locallyOfFiniteType k f hY
  obtain ⟨e₁, he₁⟩ := hlast (CommRingCat.of R) φ
  haveI := hfin
  choose Λ Θ hΛΘ hΘ using hq
  let Λπ : (∀ q : minimalPrimes R, integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1))) ≃+*
      (∀ _ : minimalPrimes R, C) := RingEquiv.piCongrRight Λ
  let e₂ : Spec (CommRingCat.of (∀ q : minimalPrimes R,
      integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1)))) ≅
      Spec (CommRingCat.of (∀ _ : minimalPrimes R, C)) :=
    Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso Λπ).symm.op
  let e₃ : Spec (CommRingCat.of (∀ _ : minimalPrimes R, C)) ≅
      ∐ fun _ : minimalPrimes R => Spec (CommRingCat.of C) :=
    (asIso (sigmaSpec (fun _ : minimalPrimes R => CommRingCat.of C))).symm
  refine ⟨minimalPrimes R, hfin, hne, e₁ ≪≫ e₂ ≪≫ e₃, ?_⟩
  have hdesc : (e₃.hom ≫ Sigma.desc fun _ => Spec.map (CommRingCat.ofHom g')) =
      Spec.map (CommRingCat.ofHom (Pi.ringHom fun _ : minimalPrimes R => g')) := by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    refine Sigma.hom_ext _ _ fun q => ?_
    rw [Sigma.ι_desc, ι_sigmaSpec_assoc, ← Spec.map_comp]
    rfl
  have he₂ : e₂.hom = Spec.map (CommRingCat.ofHom Λπ.symm.toRingHom) := rfl
  rw [← he₁, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, hdesc, he₂,
    Category.assoc, Category.assoc, hφsnd]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  have key : (Λπ.symm.toRingHom).comp (Pi.ringHom fun _ : minimalPrimes R => g') =
      (Pi.ringHom fun p : minimalPrimes R =>
        (algebraMap (R ⧸ p.1) (integralClosure (R ⧸ p.1) (FractionRing (R ⧸ p.1)))).comp
          (Ideal.Quotient.mk p.1)).comp jB := by
    refine RingHom.ext fun b => funext fun q => ?_
    show (Λ q).symm (g' b) = algebraMap (R ⧸ q.1)
      (integralClosure (R ⧸ q.1) (FractionRing (R ⧸ q.1))) (Ideal.Quotient.mk q.1 (jB b))
    rw [RingEquiv.symm_apply_eq, hΛΘ, hΘ]
  exact CommRingCat.hom_ext key

/-- A toric morphism is `Spec` of a `k`-algebra map acting on characters by `χ^{m'} ↦ χ^{ψ m'}`. -/
private theorem exists_toricMorphism_eq_spec {R N N' : Type*} {M M' : Type u} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid M']
    [Module R M'] [AddCommMonoid N'] [Module R N'] (k : Type*) [CommRing k] (A : Type*)
    [CommSemiring A] [PartialOrder A] [IsOrderedRing A] [Algebra R A] {p : M →ₗ[R] N →ₗ[R] R}
    {p' : M' →ₗ[R] N' →ₗ[R] R} (φ : N →ₗ[R] N') (ψ : M' →ₗ[R] M)
    (hφψ : ∀ m' u, p (ψ m') u = p' m' (φ u)) {σ : Set (A ⊗[R] N)} {σ' : Set (A ⊗[R] N')}
    (hσ : Set.MapsTo (φ.baseChange A) σ σ') :
    ∃ g : supportedSubalgebra k (toricMonoid A p' σ') →ₐ[k]
        supportedSubalgebra k (toricMonoid A p σ),
      (∀ x, (g x : AddMonoidAlgebra k M) =
        AddMonoidAlgebra.mapDomain ψ.toAddMonoidHom (x : AddMonoidAlgebra k M')) ∧
      toricMorphism k A φ ψ hφψ hσ = Spec.map (CommRingCat.ofHom g.toRingHom) :=
  ⟨_, fun _ => rfl, rfl⟩

private theorem mapsTo_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℤ)
    (hm : ∀ j, 0 < m j) :
    Set.MapsTo ((Matrix.diagonal m).mulVecLin.baseChange ℝ) (orthSet ι) (orthSet ι) := by
  intro u hu j
  have key : ∀ v : ℝ ⊗[ℤ] (ι → ℤ),
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
        ((Matrix.diagonal m).mulVecLin.baseChange ℝ v) (1 ⊗ₜ LinearMap.proj j) =
      (m j : ℝ) * pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip v
        (1 ⊗ₜ LinearMap.proj j) := by
    intro v
    induction v using TensorProduct.induction_on with
    | zero => simp
    | tmul a c => simp [Matrix.mulVec_diagonal]; ring
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
  rw [key]
  exact mul_nonneg (by exact_mod_cast (hm j).le) (hu j)

end Scheme

/-- **Normalized lattice base change** (Abramovich–Karu, Lemma 5.3). Let `k` be an algebraically
closed field of characteristic zero, `σ ⊆ ℝ ⊗[ℤ] N` a salient rational polyhedral cone,
`φ : N → ℤ^ι` with `φ ⊗ ℚ` surjective and `φ_ℝ(σ) ⊆ ℝ^ι_{≥0}`, with dual map `ψ`, and let
`m : ι → ℤ` be positive. Let `N^♭ = {n ∈ N : m_j ∣ φ(n)_j for all j}` and `φ^♭ : N^♭ → ℤ^ι` with
`m_j * φ^♭(n)_j = φ(n)_j`. Let `Y = X_σ ×_{𝔸^ι} 𝔸^ι` be the fibre product of `X_φ` and the toric
morphism `[m]` of `diag(m)`. Then every quasi-compact open of `Y` has finitely many irreducible
components, and the normalization of `Y` is isomorphic, over the second factor `𝔸^ι`, to a
disjoint union of finitely many, and at least one, copies of the affine toric variety of `σ`
with respect to `N^♭`, each mapping to `𝔸^ι` by `X_{φ^♭}`. -/
@[mmp "lem_tsr_lattice_base_change_normalization"]
public theorem PointedCone.IsRationalPolyhedral.exists_normalizationScheme_pullback_iso_sigma
    {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {M N ι : Type v} [AddCommGroup M] [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    [Fintype ι] [DecidableEq ι] {p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ} [p.IsPerfPair]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {φ : N →ₗ[ℤ] (ι → ℤ)} (hφ : Function.Surjective (φ.baseChange ℚ))
    {ψ : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] M} (hφψ : ∀ m' u, p (ψ m') u = m' (φ u))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : ι, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    {m : ι → ℤ} (hm : ∀ j, 0 < m j)
    {φ' : Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {m j}) →ₗ[ℤ] (ι → ℤ)}
    (hφ' : ∀ n j, m j * φ' n j = φ n j) :
    let Xφ := toricMorphism k ℝ (p := p) (p' := LinearMap.id) φ ψ hφψ hφσ
    let Xm := toricMorphism k ℝ
      (p := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)))
      (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)))
      (Matrix.diagonal m).mulVecLin (Matrix.diagonal m).mulVecLin.dualMap (fun _ _ => rfl)
      (σ := {u | ∀ j : ι, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
      (σ' := {u | ∀ j : ι, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
      (by
        intro u hu j
        have key : ∀ v : ℝ ⊗[ℤ] (ι → ℤ),
            pairingBaseChange ℝ
              (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
              ((Matrix.diagonal m).mulVecLin.baseChange ℝ v) (1 ⊗ₜ LinearMap.proj j) =
            (m j : ℝ) * pairingBaseChange ℝ
              (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip v
              (1 ⊗ₜ LinearMap.proj j) := by
          intro v
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul a c => simp [Matrix.mulVec_diagonal]; ring
          | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
        rw [key]
        exact mul_nonneg (by exact_mod_cast (hm j).le) (hu j))
    let Xφ' := toricMorphism k ℝ
      (p := (LinearMap.id :
        Module.Dual ℤ (Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {m j})) →ₗ[ℤ]
          Module.Dual ℤ (Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {m j}))))
      (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)))
      φ' φ'.dualMap (fun _ _ => rfl)
      (σ := ((Submodule.comap φ
        (Submodule.pi Set.univ fun j => Ideal.span {m j})).subtype.baseChange ℝ) ⁻¹'
          (σ : Set (ℝ ⊗[ℤ] N)))
      (σ' := {u | ∀ j : ι, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
      (by
        intro u hu j
        have key : ∀ v,
            pairingBaseChange ℝ
              (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
              (φ.baseChange ℝ ((Submodule.comap φ
                (Submodule.pi Set.univ fun j => Ideal.span {m j})).subtype.baseChange ℝ v))
              (1 ⊗ₜ LinearMap.proj j) =
            (m j : ℝ) * pairingBaseChange ℝ
              (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)).flip
              (φ'.baseChange ℝ v) (1 ⊗ₜ LinearMap.proj j) := by
          intro v
          induction v using TensorProduct.induction_on with
          | zero => simp
          | tmul a c => simp [← hφ']; ring
          | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, mul_add]
        have h := hφσ hu j
        rw [key] at h
        exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hm j)).1 h)
    let Y : Scheme.{max u v} := pullback Xφ Xm
    ∃ hY : ∀ U : Y.Opens, IsCompact (U : Set Y) → (irreducibleComponents U).Finite,
    ∃ (κ : Type (max u v)) (_ : Finite κ) (_ : Nonempty κ)
      (e : Y.normalizationScheme hY ≅ ∐ fun _ : κ =>
        affineToricVariety k ℝ
          (LinearMap.id : Module.Dual ℤ (Submodule.comap φ
              (Submodule.pi Set.univ fun j => Ideal.span {m j})) →ₗ[ℤ]
            Module.Dual ℤ (Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {m j})))
          (((Submodule.comap φ (Submodule.pi Set.univ fun j => Ideal.span {m j})).subtype.baseChange
            ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N)))),
      e.hom ≫ Sigma.desc (fun _ => Xφ') = Y.normalization hY ≫ pullback.snd Xφ Xm := by
  intro Xφ Xm Xφ' Y
  classical
  obtain ⟨gφ, hgφ, hXφ⟩ := exists_toricMorphism_eq_spec k ℝ (p := p) (p' := LinearMap.id)
    φ ψ hφψ hφσ
  obtain ⟨gm, hgm, hXm⟩ := exists_toricMorphism_eq_spec k ℝ
    (p := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)))
    (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)))
    (Matrix.diagonal m).mulVecLin (Matrix.diagonal m).mulVecLin.dualMap (fun _ _ => rfl)
    (mapsTo_diag m hm)
  obtain ⟨g', hg', hXφ'⟩ := exists_toricMorphism_eq_spec k ℝ
    (p := (LinearMap.id : Module.Dual ℤ (Nb φ m) →ₗ[ℤ] Module.Dual ℤ (Nb φ m)))
    (p' := (LinearMap.id : Module.Dual ℤ (ι → ℤ) →ₗ[ℤ] Module.Dual ℤ (ι → ℤ)))
    φ' φ'.dualMap (fun _ _ => rfl)
    (σ := ((Nb φ m).subtype.baseChange ℝ) ⁻¹' (σ : Set (ℝ ⊗[ℤ] N))) (σ' := orthSet ι)
    (fun n hn => orth_of_mem hm hφ' hφσ hn)
  obtain ⟨R, hR, jA, jB, hpush, hft, hred, hne, hfin, hq⟩ :=
    concrete_core p hσ hσs hφ hφψ hφσ hm hφ' gφ hgφ gm hgm
  let e0 : ULift.{v} k →+* k := (ULift.ringEquiv : ULift.{v} k ≃+* k).toRingHom
  have hft' : (jA.comp ((algebraMap k _).comp e0)).FiniteType := by
    rw [← RingHom.comp_assoc]
    exact hft.comp (RingHom.FiniteType.of_surjective e0
      (ULift.ringEquiv : ULift.{v} k ≃+* k).surjective)
  refine scheme_assembly (k := ULift.{v} k) gφ.toRingHom gm.toRingHom jA jB hpush
    ((algebraMap k _).comp e0) hft' hred hne hfin g'.toRingHom ?_ Xφ hXφ Xm hXm Xφ' hXφ'
  intro q
  obtain ⟨Λ, Θ, hΛΘ, hΘ⟩ := hq q
  exact ⟨Λ, Θ, hΛΘ, fun b => Subtype.ext (by rw [hΘ]; exact (hg' b).symm)⟩

end MMP

end
