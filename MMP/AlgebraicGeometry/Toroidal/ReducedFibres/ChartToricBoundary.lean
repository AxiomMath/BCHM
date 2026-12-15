module
public import Mathlib
public import MMP.Attr
public import MMP.Analysis.Convex.RationalCone.Ray
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toric.TorusOpen
public import MMP.AlgebraicGeometry.Toric.Boundary.TorusComplement

/-!
# The toric boundary pulled back along a chart over a cone without vanishing rays

Let `(B', D')` be an snc pair, `g : Z → B'` a morphism, `D_Z` a divisor on `Z` with
`Supp D_Z = g⁻¹(Supp D')`, and `(q' : V' → B', b''', z', i')` an snc chart of `(B', D')` at
`g(x')` with `k` coordinates. Let `N` be a lattice, `σ ⊆ N_ℝ` a cone and `φ : N → ℤ^k` a
homomorphism with `φ_ℝ(σ) ⊆ ℝ^k_{≥0}` and `φ(v_ρ) ≠ 0` for every ray `ρ ∈ σ(1)`. Let
`P : W'' → Z ×_{B'} V'` and `C : W'' → X_σ ×_{𝔸^k} V'` be morphisms with
`pr_{V'} ∘ C = pr_{V'} ∘ P`, the second fibre product being formed with `X_φ` and `z'`. Then
`(pr_Z ∘ P)⁻¹(Supp D_Z) = C⁻¹(∂X_σ ×_{𝔸^k} V')`.

Indeed, `g ∘ pr_Z = q' ∘ pr_{V'}`, `q'⁻¹(Supp D') = V(z'_1 ⋯ z'_k)` and
`z' ∘ pr_{V'} = X_φ ∘ pr_{X_σ}`, so the left side is `C⁻¹(X_φ⁻¹ V(t_1 ⋯ t_k) ×_{𝔸^k} V')`, and
`X_φ⁻¹ V(t_1 ⋯ t_k) = ∂X_σ` because no ray of `σ` is sent to `0`.

The equality `(pr_Z ∘ P)⁻¹(Supp D_Z) = C⁻¹(∂X_σ ×_{𝔸^k} V')` is the field
`ToroidalChart.preimage_supp`. Consequently, if moreover `P` and `C` are étale, `W''` is a
variety with a point `w''` over `(x', b''')` and `φ ⊗ ℚ` is surjective, then the data
`(q', b''', z', i'; N, σ, φ; W'', P, w'', C)` form a toroidal chart of `g` at `x'` with respect
to `(D_Z, D')`.

## Main results

* `IsSNCChart.preimage_supp_eq_preimage_toricBoundary_support`: the equality
  `(pr_Z ∘ P)⁻¹(Supp D_Z) = C⁻¹(∂X_σ ×_{𝔸^k} V')`.

## Implementation notes

* The hypotheses that do not enter the boundary equality — that `(B', D')` is an snc pair, `Z`
  a normal variety, `D_Z` reduced, `x'` closed, `P` and `C` étale, `W''` a variety with a point
  over `(x', b''')`, and `φ ⊗ ℚ` surjective — are not assumed.
* The ray condition is stated, as in
  `PointedCone.IsRationalPolyhedral.preimage_toricMorphism_zeroLocus_eq_toricBoundary_support`,
  for the primitive generator `v` of each ray `ρ`, recorded by its defining property, with rays
  taken for the evaluation pairing of `Module.Dual ℤ N`, as for the toric boundary in
  `ToroidalChart`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

/-- The preimage of the boundary of `𝔸^n` under the toric morphism of `φ` is the toric
boundary, provided `φ` does not vanish on any ray generator. -/
private theorem preimage_toricMorphism_orth_eq_toricBoundary_support' {k : Type*} [CommRing k]
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {n : ℕ}
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (hray : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ →
      TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) = Set.range (fun m : ℕ => m • v) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} → φ v ≠ 0) :
    (toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) hφσ).base ⁻¹'
        PrimeSpectrum.zeroLocus
          {∏ j : Fin n, (⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j⟩ :
            supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
              {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
                (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
                (1 ⊗ₜ LinearMap.proj j)}))} =
      ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
        Set (affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)) := by
  classical
  set m : Module.Dual ℤ N := φ.dualMap (∑ j : Fin n, LinearMap.proj j) with hm_def
  have h1 : ∀ (m' : Module.Dual ℤ (Fin n → ℤ)) (u : ℝ ⊗[ℤ] N),
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
        ((1 : ℝ) ⊗ₜ[ℤ] φ.dualMap m') =
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        (φ.baseChange ℝ u) ((1 : ℝ) ⊗ₜ[ℤ] m') := by
    intro m' u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a n => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  have hsum : ∀ w : ℝ ⊗[ℤ] (Fin n → ℤ),
      pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip w
        ((1 : ℝ) ⊗ₜ[ℤ] (∑ j : Fin n, (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)))) =
      ∑ j : Fin n, pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip w
        ((1 : ℝ) ⊗ₜ[ℤ] (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ))) := by
    intro w
    rw [TensorProduct.tmul_sum, map_sum]
  have hmP : m ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (ℝ ⊗[ℤ] N)) := by
    intro u hu
    change 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
      ((1 : ℝ) ⊗ₜ[ℤ] φ.dualMap (∑ j : Fin n, LinearMap.proj j))
    rw [h1, hsum]
    exact Finset.sum_nonneg fun j _ => hφσ hu j
  have hmem : AddMonoidAlgebra.of' k (Module.Dual ℤ N) m ∈
      supportedSubalgebra k (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
        (σ : Set (ℝ ⊗[ℤ] N))) := by
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
      (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hmP)
  have hray' : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ →
      TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) = Set.range (fun n : ℕ => n • v) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
      1 ≤ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) m v := by
    intro ρ v hρ h2 h3
    have hv : (1 : ℝ) ⊗ₜ[ℤ] v ∈ (σ : Set (ℝ ⊗[ℤ] N)) := by
      obtain ⟨m0, _, he⟩ := hρ.1
      have : (1 : ℝ) ⊗ₜ[ℤ] v ∈ (ρ : Set (ℝ ⊗[ℤ] N)) := by
        rw [h3]
        exact Submodule.subset_span rfl
      rw [he] at this
      exact this.1
    have hw := hφσ hv
    have hφv : φ.baseChange ℝ ((1 : ℝ) ⊗ₜ[ℤ] v) = (1 : ℝ) ⊗ₜ[ℤ] φ v := by simp
    rw [hφv] at hw
    have hc : ∀ j : Fin n, pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
        ((1 : ℝ) ⊗ₜ[ℤ] φ v) ((1 : ℝ) ⊗ₜ[ℤ] (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ))) =
        ((φ v j : ℤ) : ℝ) := by
      intro j; simp
    have hnn : ∀ j, 0 ≤ φ v j := by
      intro j
      have := hw j
      rw [hc] at this
      exact_mod_cast this
    have hne : ∃ j, φ v j ≠ 0 := by
      by_contra hcon
      exact hray ρ v hρ h2 h3 (funext fun j => by_contra fun h => hcon ⟨j, h⟩)
    obtain ⟨j, hj⟩ := hne
    have hpm : (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) m v =
        ∑ l : Fin n, φ v l := by
      simp [hm_def]
    rw [hpm]
    have hj1 : 1 ≤ φ v j := lt_of_le_of_ne (hnn j) (Ne.symm hj)
    exact hj1.trans (Finset.single_le_sum (f := fun l => φ v l) (fun l _ => hnn l)
      (Finset.mem_univ j))
  have hopen := (PointedCone.IsRationalPolyhedral.isOpenImmersion_and_range_eq_basicOpen
    (k := k) (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσ hσs hmP hray').2
  have hcompl := PointedCone.IsRationalPolyhedral.compl_range_eq_toricBoundary_support
    (k := k) (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hσ hσs
  have hpull : (toricMorphism k ℝ (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
        (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) hφσ).base ⁻¹'
        PrimeSpectrum.zeroLocus
          {∏ j : Fin n, (⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j⟩ :
            supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
              {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
                (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
                (1 ⊗ₜ LinearMap.proj j)}))} =
      PrimeSpectrum.zeroLocus {(⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) m, hmem⟩ :
        supportedSubalgebra k (toricMonoid ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))))} := by
    unfold toricMorphism
    refine (PrimeSpectrum.preimage_comap_zeroLocus _ _).trans ?_
    rw [Set.image_singleton]
    congr 2
    apply Subtype.ext
    simp only [map_prod]
    rw [SubmonoidClass.coe_finset_prod]
    simp only [CommRingCat.hom_ofHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AlgHom.coe_codRestrict, AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val,
      AddMonoidAlgebra.mapDomainAlgHom_apply, Finsupp.mapDomain_single]
    simp only [map_sum, AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe]
    simp only [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.of'_apply,
      AddMonoidAlgebra.prod_single, Finset.prod_const_one]
    rw [hm_def, map_sum]
  rw [hpull, ← hcompl, hopen, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact (compl_compl _).symm

private theorem zeroLocus_spec_inv' {A : Type u} [CommRing A] (a : A) :
    (Spec (.of A)).zeroLocus {(Scheme.ΓSpecIso (.of A)).inv a} =
      (PrimeSpectrum.zeroLocus {a} : Set (PrimeSpectrum A)) := by
  rw [Scheme.zeroLocus_singleton, basicOpen_eq_of_affine]
  exact (congrArg compl (PrimeSpectrum.basicOpen_eq_zeroLocus_compl a)).trans (compl_compl _)

private theorem preimage_homOfVector_zeroLocus' {X S : Scheme.{u}} (f : X ⟶ S) {ι : Type u}
    [Fintype ι] (v : ι → Γ(X, ⊤)) :
    (AffineSpace.homOfVector f v).base ⁻¹'
        ((𝔸(ι; S)).zeroLocus {∏ j, AffineSpace.coord S j} : Set 𝔸(ι; S)) =
      X.zeroLocus {∏ j, v j} := by
  rw [Scheme.preimage_zeroLocus, Set.image_singleton]
  congr 2
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => AffineSpace.homOfVector_appTop_coord f v j

private theorem preimage_comp_homOfVector' {Y S₀ : Scheme.{u}} {R : Type u} [CommRing R]
    (t : Y ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ S₀) {ι : Type u} [Fintype ι] (r : ι → R) :
    (t ≫ AffineSpace.homOfVector s (fun j => (Scheme.ΓSpecIso (.of R)).inv (r j))).base ⁻¹'
        ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀)) =
      t.base ⁻¹' (PrimeSpectrum.zeroLocus {∏ j, r j} : Set (PrimeSpectrum R)) := by
  have : (t ≫ AffineSpace.homOfVector s (fun j => (Scheme.ΓSpecIso (.of R)).inv (r j))).base ⁻¹'
        ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀)) =
      t.base ⁻¹' ((AffineSpace.homOfVector s
        (fun j => (Scheme.ΓSpecIso (.of R)).inv (r j))).base ⁻¹'
        ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) := rfl
  rw [this, preimage_homOfVector_zeroLocus', ← map_prod, zeroLocus_spec_inv']

private theorem preimage_eq_aux' {X B V W Y S₀ : Scheme.{u}} (f : X ⟶ B) (q : V ⟶ B)
    (p : W ⟶ pullback f q) {ι : Type u} [Fintype ι] (s : V ⟶ S₀) (z : ι → Γ(V, ⊤))
    (T : Y ⟶ 𝔸(ι; S₀)) (c : W ⟶ pullback T (AffineSpace.homOfVector s z))
    (hc : c ≫ pullback.snd _ _ = p ≫ pullback.snd f q) (S : Set B)
    (hS : q.base ⁻¹' S = V.zeroLocus {∏ j, z j}) :
    (p ≫ pullback.fst f q).base ⁻¹' (f.base ⁻¹' S) =
      (c ≫ pullback.fst _ _).base ⁻¹'
        (T.base ⁻¹' ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) := by
  have h1 : (p ≫ pullback.fst f q).base ⁻¹' (f.base ⁻¹' S) =
      (p ≫ pullback.snd f q).base ⁻¹' (V.zeroLocus {∏ j, z j}) := by
    rw [← hS]
    have e1 : p ≫ pullback.fst f q ≫ f = p ≫ pullback.snd f q ≫ q := by rw [pullback.condition]
    exact congrArg (fun φ : W ⟶ B => φ.base ⁻¹' S) e1
  have h2 : (c ≫ pullback.fst _ _).base ⁻¹'
        (T.base ⁻¹' ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) =
      (c ≫ pullback.snd _ _).base ⁻¹' (V.zeroLocus {∏ j, z j}) := by
    rw [← preimage_homOfVector_zeroLocus' s z]
    have e1 : c ≫ pullback.fst T (AffineSpace.homOfVector s z) ≫ T =
        c ≫ pullback.snd T (AffineSpace.homOfVector s z) ≫ AffineSpace.homOfVector s z := by
      rw [pullback.condition]
    exact congrArg (fun φ : W ⟶ 𝔸(ι; S₀) => φ.base ⁻¹'
      ((𝔸(ι; S₀)).zeroLocus {∏ j, AffineSpace.coord S₀ j} : Set 𝔸(ι; S₀))) e1
  rw [h1, h2, hc]

/-- The identification of the orthant toric variety with affine space `𝔸^n`. -/
private noncomputable def orthMap' (k : Type u) [Field k] (n : ℕ) :
    affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        (fun j : ULift.{u} (Fin n) =>
          (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            rw [AddMonoidAlgebra.coeff_single]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j.down⟩)

private theorem preimage_orthMap' {k : Type u} [Field k] {n : ℕ} {Y : Scheme.{u}}
    (t : Y ⟶ affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    (t ≫ orthMap' k n).base ⁻¹'
        ((𝔸(ULift.{u} (Fin n); Spec (.of k))).zeroLocus
          {∏ j, AffineSpace.coord (Spec (.of k)) j} : Set 𝔸(ULift.{u} (Fin n); Spec (.of k))) =
      t.base ⁻¹' PrimeSpectrum.zeroLocus
          {∏ j : Fin n, (⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, by
            classical
            rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
            refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
            simp only [Finset.coe_singleton, Set.singleton_subset_iff]
            exact fun _ hu => hu j⟩ :
            supportedSubalgebra k (toricMonoid ℝ
              (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
              {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
                (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
                (1 ⊗ₜ LinearMap.proj j)}))} := by
  refine (preimage_comp_homOfVector' t _ _).trans ?_
  congr 3
  exact (Fintype.prod_equiv Equiv.ulift _ _ (fun j => rfl))

/-- Let `(q, b, z, i)` be an snc chart of `(B, D)` at `g x`, where `g : Z ⟶ B`, and let `D_Z`
be a divisor on `Z` with `Supp D_Z = g⁻¹(Supp D)`. Let `σ ⊆ N_ℝ` be a salient rational polyhedral
cone and `φ : N → ℤ^n` with `φ_ℝ(σ) ⊆ ℝ^n_{≥0}` and `φ(v_ρ) ≠ 0` for every primitive ray
generator `v_ρ`. If `P : W ⟶ Z ×_B V` and `C : W ⟶ X_σ ×_{𝔸^n} V` satisfy
`pr_V ∘ C = pr_V ∘ P`, then the preimage of `Supp D_Z` in `W` is the preimage of
`∂X_σ ×_{𝔸^n} V`. -/
@[mmp "lem_tsr_ak_reduced_fibres_given_cover_chart_boundary"]
public theorem IsSNCChart.preimage_supp_eq_preimage_toricBoundary_support
    {k : Type u} [Field k] {Z B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {D : Divisor B}
    {g : Z ⟶ B} {DZ : Divisor Z} (hDZ : (DZ.supp : Set Z) = g.base ⁻¹' (D.supp : Set B))
    {x : Z} {V : Scheme.{u}} {q : V ⟶ B} {b : V} {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ g.base x ∈ E.support}}
    (hc : IsSNCChart sB D (g.base x) q b z i)
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hφσ : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N))
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)})
    (hray : ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ σ →
      TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) = Set.range (fun m : ℕ => m • v) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} → φ v ≠ 0)
    {W : Scheme.{u}} (P : W ⟶ pullback g q)
    (C : W ⟶ pullback
      (toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
          (fun _ _ => rfl) hφσ ≫
        AffineSpace.homOfVector
          (Spec.map (CommRingCat.ofHom (algebraMap k _)))
          (fun j : ULift.{u} (Fin n) =>
            (Scheme.ΓSpecIso _).inv ⟨AddMonoidAlgebra.single (LinearMap.proj j.down) 1, by
              classical
              rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
              rw [AddMonoidAlgebra.coeff_single]
              refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
              simp only [Finset.coe_singleton, Set.singleton_subset_iff]
              exact fun _ hu => hu j.down⟩))
      (AffineSpace.homOfVector (q ≫ sB) fun j : ULift.{u} (Fin n) ↦ z j.down))
    (hC : C ≫ pullback.snd _ _ = P ≫ pullback.snd g q) :
    (P ≫ pullback.fst g q).base ⁻¹' (DZ.supp : Set Z) =
      (C ≫ pullback.fst _ _).base ⁻¹'
        ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
          Set _) := by
  have hz : q.base ⁻¹' (D.supp : Set B) =
      V.zeroLocus {∏ j : ULift.{u} (Fin n), z j.down} := by
    rw [hc.preimage_supp]
    congr 2
    exact (Fintype.prod_equiv Equiv.ulift _ _ (fun j => rfl)).symm
  rw [hDZ, preimage_eq_aux' g q P _ _ (toricMorphism k ℝ (p := LinearMap.id)
    (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) hφσ ≫ orthMap' k n) C hC
    (D.supp : Set B) hz]
  congr 1
  rw [preimage_orthMap']
  exact preimage_toricMorphism_orth_eq_toricBoundary_support' hσ hσs φ hφσ hray

end MMP
