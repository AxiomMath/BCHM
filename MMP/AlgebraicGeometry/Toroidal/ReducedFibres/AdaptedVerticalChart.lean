module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Divisor.Pullback
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChart
public import MMP.AlgebraicGeometry.Toroidal.Vertical
public import MMP.AlgebraicGeometry.Singularities.LogDiscrepancyComparison
public import MMP.AlgebraicGeometry.Toroidal.ChartShrinkFace
public import MMP.AlgebraicGeometry.Toroidal.VerticalChartRayMultiplicity
public import MMP.AlgebraicGeometry.Singularities.Snc.SncChartLabelling
public import MMP.AlgebraicGeometry.Toroidal.Chart.Rebase
public import MMP.Analysis.Convex.RationalCone.FaceTrans

/-!
# Vertical toroidal charts refining an snc chart of the base

Let `(B, D_B = ∑_{i ∈ I} D_i)` be a smooth variety with a reduced snc divisor and `f : X → B` a
dominant morphism from a normal variety which is vertical toroidal over `(B, D_B)`. Let `m_i` be
integers such that `ord_E(f^* D_i) ∣ m_i` for every `i` and every prime divisor `E ⊆ f⁻¹(D_i)`
of `X`. Given a closed point `x ∈ X` and an snc chart `(q : V → B, b'', z, i)` of `(B, D_B)` at
`f(x)` with `k` coordinates, there are an étale `e : V₂ → V`, a point `b₂ ↦ b''` and a toroidal
chart of `f` at `x` with respect to `(f⁻¹(D_B)_red, D_B)` with snc chart `(q ∘ e, b₂, z ∘ e, i)`,
whose pair `(σ, φ)` is vertical and satisfies `m_ρ ∣ m_{i(j(ρ))}` for every ray `ρ` of `σ`, where
`φ(v_ρ) = m_ρ e_{j(ρ)}`.

## Main results

* `IsVerticalToroidal.exists_toroidalChart_isVertical_dvd`: a vertical toroidal morphism admits, at
  every closed point `x` and for every snc chart of the base at `f(x)`, a vertical toroidal chart
  with divisible multiplicities whose snc chart is an étale refinement of that snc chart.

## Implementation notes

* The base field is any field `k` of characteristic zero in place of `ℂ`.
* A toroidal chart is data (`ToroidalChart`), so its snc chart is identified with
  `(q ∘ e, b₂, z ∘ e, i)` field by field: `V₂` is the source `c.V` of the snc chart of `c`,
  `b₂` is `c.b'`, and `e : c.V ⟶ V` satisfies `c.q = e ≫ q` and `e(c.b') = b''`. The number of
  coordinates `c.n` equals `k` through an equation `hn`, along which the coordinates
  `c.z j = e^* z_j` and the labelling `c.i j = i j` are compared. That `V₂` is an affine variety
  is part of `IsSNCChart`, i.e. of `c.isSNCChart`.
* The multiplicities are a function `m` on the prime divisors of `B`; only its values on the
  components of `D_B` matter. The order `ord_E(f^* D_i)` is the coefficient of `E` in any pull-back
  `Mori.Divisor.IsPullback` of `D_i`, regarded as `Finsupp.single D_i 1`. The `m_i` are not
  required to be positive, since for `m_i = 0` the divisibility `m_ρ ∣ m_i` is automatic.
* The instances `IsLocallyNoetherian` and `IsNormal` on `X` and `B`, which follow from `X` being a
  normal variety and `(B, D_B)` being an snc pair, are needed to speak of pull-backs of divisors.
  That `X` is a normal variety and `f` is dominant are the standing assumptions of a vertical
  toroidal morphism, recorded as hypotheses.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace AdaptedChartAux

section Perm

variable {n : ℕ}

private def liftEquiv (π : Fin n ≃ Fin n) : ULift.{u} (Fin n) ≃ ULift.{u} (Fin n) :=
  (Equiv.ulift.trans π).trans Equiv.ulift.symm

/-- The coordinate permutation `𝔸^n ⟶ 𝔸^n`, `l ↦ x_{π l}`. -/
private noncomputable abbrev Eperm (S : Scheme.{u}) (π : Fin n ≃ Fin n) :
    𝔸(ULift.{u} (Fin n); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
  AffineSpace.reindex (fun l => liftEquiv π l) S

private theorem Eperm_comp (S : Scheme.{u}) (π ρ : Fin n ≃ Fin n) :
    Eperm S π ≫ Eperm S ρ = Eperm S (ρ.trans π) := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc]
    simp [AffineSpace.reindex_over]
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      AffineSpace.reindex_appTop_coord, AffineSpace.reindex_appTop_coord]
    rfl

private theorem Eperm_refl (S : Scheme.{u}) : Eperm S (Equiv.refl (Fin n)) = 𝟙 _ := by
  exact AffineSpace.reindex_id S

private theorem isIso_Eperm (S : Scheme.{u}) (π : Fin n ≃ Fin n) : IsIso (Eperm S π) := by
  refine ⟨Eperm S π.symm, ?_, ?_⟩
  · rw [Eperm_comp]
    have : π.symm.trans π = Equiv.refl _ := by ext; simp
    rw [this, Eperm_refl]
  · rw [Eperm_comp]
    have : π.trans π.symm = Equiv.refl _ := by ext; simp
    rw [this, Eperm_refl]

end Perm

section Toric

variable (k : Type u) [Field k] {N : Type} [AddCommGroup N]

/-- The dual monoid `P_σ`. -/
private noncomputable abbrev PM (σ : Set (ℝ ⊗[ℤ] N)) : AddSubmonoid (Module.Dual ℤ N) :=
  toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ

/-- The affine toric variety. -/
private noncomputable abbrev TV (σ : Set (ℝ ⊗[ℤ] N)) : Scheme.{u} :=
  affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ

variable {k}

private lemma single_mem_supp {σ : Set (ℝ ⊗[ℤ] N)} {m : Module.Dual ℤ N} (hm : m ∈ PM σ) :
    AddMonoidAlgebra.of' k (Module.Dual ℤ N) m ∈ supportedSubalgebra k (PM σ) := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
  exact (Finset.coe_subset.2 Finsupp.support_single_subset).trans
    (by rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.2 hm)

/-- The character `χ^m`. -/
private noncomputable def chi (k : Type u) [Field k] {σ : Set (ℝ ⊗[ℤ] N)} (m : Module.Dual ℤ N)
    (hm : m ∈ PM σ) : supportedSubalgebra k (PM σ) :=
  ⟨AddMonoidAlgebra.of' k (Module.Dual ℤ N) m, single_mem_supp hm⟩

/-- The function `χ^m` pulled back along `g`. -/
private noncomputable def ev {k : Type u} [Field k] {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)}
    (g : S ⟶ TV k σ) (m : Module.Dual ℤ N) (hm : m ∈ PM σ) : Γ(S, ⊤) :=
  g.appTop ((Scheme.ΓSpecIso (.of (supportedSubalgebra k (PM σ)))).inv (chi k m hm))

private lemma ev_comp {k : Type u} [Field k] {S S' : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)}
    (h : S' ⟶ S) (g : S ⟶ TV k σ) (m : Module.Dual ℤ N) (hm : m ∈ PM σ) :
    ev (h ≫ g) m hm = h.appTop (ev g m hm) := by
  unfold ev
  rw [Scheme.Hom.comp_appTop]
  rfl

private lemma ev_congr {S : Scheme.{u}} {σ : Set (ℝ ⊗[ℤ] N)} (g : S ⟶ TV k σ)
    {m m' : Module.Dual ℤ N} (h : m = m') (hm : m ∈ PM σ) (hm' : m' ∈ PM σ) :
    ev g m hm = ev g m' hm' := by
  subst h; rfl

private lemma appTop_specMap_inv' {R S : CommRingCat.{u}} (f : R ⟶ S) (x : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) = (Scheme.ΓSpecIso S).inv (f x) := by
  have := Scheme.ΓSpecIso_inv_naturality f
  exact (congrArg (fun F => F.hom x) this).symm

private lemma pair_dualMap {N' : Type} [AddCommGroup N'] (φ : N →ₗ[ℤ] N') (m' : Module.Dual ℤ N')
    (u : ℝ ⊗[ℤ] N) : pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u (1 ⊗ₜ φ.dualMap m') =
      pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N' →ₗ[ℤ] Module.Dual ℤ N').flip
        (φ.baseChange ℝ u) (1 ⊗ₜ m') := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul a n => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

private lemma dualMap_mem_PM {N' : Type} [AddCommGroup N'] (φ : N →ₗ[ℤ] N')
    {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')} (h : Set.MapsTo (φ.baseChange ℝ) σ σ')
    {m' : Module.Dual ℤ N'} (hm' : m' ∈ PM σ') : φ.dualMap m' ∈ PM σ := by
  intro u hu
  change 0 ≤ pairingBaseChange ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N).flip u
    (1 ⊗ₜ φ.dualMap m')
  rw [pair_dualMap]
  exact hm' (h hu)

private lemma ev_toricMorphism {N' : Type} [AddCommGroup N'] (φ : N →ₗ[ℤ] N')
    {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')} (h : Set.MapsTo (φ.baseChange ℝ) σ σ')
    {S : Scheme.{u}} (g : S ⟶ TV k σ) (m' : Module.Dual ℤ N') (hm' : m' ∈ PM σ') :
    ev (g ≫ toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
      (fun _ _ => rfl) h) m' hm' = ev g (φ.dualMap m') (dualMap_mem_PM φ h hm') := by
  rw [ev_comp]
  unfold ev
  congr 1
  unfold toricMorphism
  rw [appTop_specMap_inv']
  congr 1
  apply Subtype.ext
  simp [chi, AddMonoidAlgebra.of'_apply]

/-- The structure morphism `X_σ ⟶ Spec k`. -/
private noncomputable abbrev strT (k : Type u) [Field k] (σ : Set (ℝ ⊗[ℤ] N)) :
    TV k σ ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k (PM σ))))

private lemma toricMorphism_str {N' : Type} [AddCommGroup N'] (k : Type u) [Field k]
    (φ : N →ₗ[ℤ] N') {σ : Set (ℝ ⊗[ℤ] N)} {σ' : Set (ℝ ⊗[ℤ] N')}
    (h : Set.MapsTo (φ.baseChange ℝ) σ σ') :
    toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h ≫
      strT k σ' = strT k σ := by
  have : ∃ g : supportedSubalgebra k (PM σ') →ₐ[k] supportedSubalgebra k (PM σ),
      toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h =
        Spec.map (CommRingCat.ofHom g.toRingHom) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := this
  rw [hg]
  unfold strT
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  exact g.commutes a

end Toric

/-- The orthant `ℝ^n_{≥0}`. -/
private abbrev orthant (n : ℕ) : Set (ℝ ⊗[ℤ] (Fin n → ℤ)) :=
  {v | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
    (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip v
    (1 ⊗ₜ LinearMap.proj j)}

private lemma proj_mem_PM_orthant {n : ℕ} (j : Fin n) :
    (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)) ∈ PM (orthant n) := fun _ hv => hv j

/-- The toric morphism `X_σ ⟶ 𝔸^n` of a toroidal chart. -/
private noncomputable def Gtor {k : Type u} [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : Set (ℝ ⊗[ℤ] N)} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h : Set.MapsTo (φ.baseChange ℝ) σ (orthant n)) :
    TV k σ ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap (fun _ _ => rfl) h ≫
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

private lemma coord_Gtor {k : Type u} [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : Set (ℝ ⊗[ℤ] N)} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h : Set.MapsTo (φ.baseChange ℝ) σ (orthant n)) {S : Scheme.{u}} (g : S ⟶ TV k σ) (j : Fin n) :
    (g ≫ Gtor (k := k) φ h).appTop (AffineSpace.coord (Spec (.of k)) (ULift.up j)) =
      ev g (φ.dualMap (LinearMap.proj j))
        (dualMap_mem_PM φ h (proj_mem_PM_orthant j)) := by
  rw [← ev_toricMorphism φ h g (LinearMap.proj j) (proj_mem_PM_orthant j)]
  unfold Gtor
  rw [← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.homOfVector_appTop_coord]
  rfl

private lemma Gtor_over {k : Type u} [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : Set (ℝ ⊗[ℤ] N)} (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h : Set.MapsTo (φ.baseChange ℝ) σ (orthant n)) :
    Gtor (k := k) φ h ≫ (𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k)) = strT k σ := by
  unfold Gtor
  rw [Category.assoc, AffineSpace.homOfVector_over]
  exact toricMorphism_str k φ h

/-- The morphism `X_σ ⟶ 𝔸^n` of the reindexed homomorphism is the old one followed by the
coordinate permutation. -/
private theorem Gtor_perm {k : Type u} [Field k] {N : Type} [AddCommGroup N] {n : ℕ}
    {σ : Set (ℝ ⊗[ℤ] N)} (π : Fin n ≃ Fin n) (φ φ' : N →ₗ[ℤ] (Fin n → ℤ))
    (hφ' : ∀ v l, φ' v l = φ v (π.symm l))
    (h : Set.MapsTo (φ.baseChange ℝ) σ (orthant n))
    (h' : Set.MapsTo (φ'.baseChange ℝ) σ (orthant n)) :
    Gtor (k := k) φ' h' = Gtor (k := k) φ h ≫ Eperm (Spec (.of k)) π.symm := by
  refine AffineSpace.hom_ext (f := Gtor (k := k) φ' h')
    (g := Gtor (k := k) φ h ≫ Eperm (Spec (.of k)) π.symm) ?_ ?_
  · rw [Category.assoc, AffineSpace.reindex_over, Gtor_over, Gtor_over]
  · intro j
    have h1 := coord_Gtor (k := k) φ' h' (𝟙 _) j.down
    have h2 := coord_Gtor (k := k) φ h (𝟙 _) (π.symm j.down)
    rw [Category.id_comp] at h1 h2
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord]
    have hj : (AffineSpace.coord (Spec (.of k)) (liftEquiv π.symm j) :
        Γ(𝔸(ULift.{u} (Fin n); Spec (.of k)), ⊤)) =
        AffineSpace.coord (Spec (.of k)) (ULift.up (π.symm j.down)) := rfl
    rw [hj, h2]
    have hj' : j = ULift.up j.down := rfl
    rw [hj']
    refine h1.trans (ev_congr _ ?_ _ _)
    ext v
    simp [hφ']

/-- The coordinate vector of the reindexed snc chart is the old one followed by the permutation. -/
private theorem zmor_perm {k : Type u} [Field k] {n : ℕ} {V : Scheme.{u}}
    (s : V ⟶ Spec (.of k)) (z : Fin n → Γ(V, ⊤)) (π : Fin n ≃ Fin n) :
    AffineSpace.homOfVector s (fun j : ULift.{u} (Fin n) => z (π.symm j.down)) =
      AffineSpace.homOfVector s (fun j : ULift.{u} (Fin n) => z j.down) ≫
        Eperm (Spec (.of k)) π.symm := by
  apply AffineSpace.hom_ext
  · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.reindex_over,
      AffineSpace.homOfVector_over]
  · intro j
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
    rfl

private theorem isSNCChart_reindex {k : Type u} [Field k] {B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {D : Divisor B} {b : B} {V : Scheme.{u}} {q : V ⟶ B} {b' : V}
    {n : ℕ} {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ D.support ∧ b ∈ E.support}}
    (h : IsSNCChart sB D b q b' z i) (π : Fin n ≃ Fin n) :
    IsSNCChart sB D b q b' (fun l => z (π.symm l)) (fun l => i (π.symm l)) where
  isAffine := h.isAffine
  isVariety := h.isVariety
  etale := h.etale
  base_apply := h.base_apply
  smooth := by
    rw [zmor_perm]
    haveI := h.smooth
    haveI := isIso_Eperm (Spec (.of k)) π.symm
    infer_instance
  mem_zeroLocus := by
    have : Set.range (fun l => z (π.symm l)) = Set.range z := π.symm.surjective.range_comp z
    rw [this]
    exact h.mem_zeroLocus
  injective := h.injective.comp π.symm.injective
  comap_idealSheaf l := h.comap_idealSheaf (π.symm l)
  preimage_supp := by
    rw [h.preimage_supp, Equiv.prod_comp π.symm z]

private theorem mapsTo_reindex {N : Type} [AddCommGroup N] {n : ℕ} {σ : Set (ℝ ⊗[ℤ] N)}
    (π : Fin n ≃ Fin n) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (h : Set.MapsTo (φ.baseChange ℝ) σ (orthant n)) :
    Set.MapsTo (((LinearMap.funLeft ℤ ℤ π.symm) ∘ₗ φ).baseChange ℝ) σ (orthant n) := by
  intro u hu l
  have hd : ((LinearMap.funLeft ℤ ℤ π.symm) ∘ₗ φ).dualMap (LinearMap.proj l) =
      φ.dualMap (LinearMap.proj (π.symm l)) := by
    ext v
    simp
  change 0 ≤ pairingBaseChange ℝ
    (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip
    (((LinearMap.funLeft ℤ ℤ π.symm) ∘ₗ φ).baseChange ℝ u) (1 ⊗ₜ LinearMap.proj l)
  rw [← pair_dualMap, hd, pair_dualMap]
  exact h hu (π.symm l)

private theorem surjective_reindex {N : Type} [AddCommGroup N] {n : ℕ} (π : Fin n ≃ Fin n)
    (φ : N →ₗ[ℤ] (Fin n → ℤ)) (h : Function.Surjective (φ.baseChange ℚ)) :
    Function.Surjective (((LinearMap.funLeft ℤ ℤ π.symm) ∘ₗ φ).baseChange ℚ) := by
  rw [LinearMap.baseChange_comp, LinearMap.coe_comp]
  refine Function.Surjective.comp ?_ h
  rw [LinearMap.baseChange_eq_ltensor]
  exact LinearMap.lTensor_surjective ℚ
    (LinearMap.funLeft_surjective_of_injective ℤ ℤ _ π.symm.injective)

/-- The comparison of fibre products along an isomorphism of the base. -/
private noncomputable def permPullback {A A' T Y : Scheme.{u}} {g : Y ⟶ A} {z : T ⟶ A}
    {g' : Y ⟶ A'} {z' : T ⟶ A'} (P : A ⟶ A') (hg : g ≫ P = g') (hz : z ≫ P = z') :
    pullback g z ⟶ pullback g' z' :=
  pullback.map g z g' z' (𝟙 _) (𝟙 _) P (by rw [hg, Category.id_comp])
    (by rw [hz, Category.id_comp])

private theorem permPullback_fst {A A' T Y : Scheme.{u}} {g : Y ⟶ A} {z : T ⟶ A}
    {g' : Y ⟶ A'} {z' : T ⟶ A'} (P : A ⟶ A') (hg : g ≫ P = g') (hz : z ≫ P = z') :
    permPullback P hg hz ≫ pullback.fst g' z' = pullback.fst g z := by
  simp [permPullback]

private theorem permPullback_snd {A A' T Y : Scheme.{u}} {g : Y ⟶ A} {z : T ⟶ A}
    {g' : Y ⟶ A'} {z' : T ⟶ A'} (P : A ⟶ A') (hg : g ≫ P = g') (hz : z ≫ P = z') :
    permPullback P hg hz ≫ pullback.snd g' z' = pullback.snd g z := by
  simp [permPullback]

private theorem isIso_permPullback {A A' T Y : Scheme.{u}} {g : Y ⟶ A} {z : T ⟶ A}
    {g' : Y ⟶ A'} {z' : T ⟶ A'} (P : A ⟶ A') [IsIso P] (hg : g ≫ P = g') (hz : z ≫ P = z') :
    IsIso (permPullback P hg hz) := by
  refine ⟨pullback.map g' z' g z (𝟙 _) (𝟙 _) (inv P) ?_ ?_, ?_, ?_⟩
  · rw [← hg]; simp
  · rw [← hz]; simp
  · apply pullback.hom_ext <;> simp [permPullback]
  · apply pullback.hom_ext <;> simp [permPullback]

private theorem etale_comp_permPullback {A A' T Y W : Scheme.{u}} {g : Y ⟶ A} {z : T ⟶ A}
    {g' : Y ⟶ A'} {z' : T ⟶ A'} (P : A ⟶ A') [IsIso P] (hg : g ≫ P = g') (hz : z ≫ P = z')
    (c : W ⟶ pullback g z) (hc : Etale c) : Etale (c ≫ permPullback P hg hz) := by
  haveI := isIso_permPullback P hg hz
  haveI := hc
  infer_instance

private theorem comp_permPullback_snd {A A' T Y W : Scheme.{u}} {g : Y ⟶ A} {z : T ⟶ A}
    {g' : Y ⟶ A'} {z' : T ⟶ A'} (P : A ⟶ A') (hg : g ≫ P = g') (hz : z ≫ P = z')
    (c : W ⟶ pullback g z) {p : W ⟶ T} (h : c ≫ pullback.snd g z = p) :
    (c ≫ permPullback P hg hz) ≫ pullback.snd g' z' = p := by
  rw [Category.assoc, permPullback_snd, h]

private theorem comp_permPullback_preimage {A A' T Y W : Scheme.{u}} {g : Y ⟶ A} {z : T ⟶ A}
    {g' : Y ⟶ A'} {z' : T ⟶ A'} (P : A ⟶ A') (hg : g ≫ P = g') (hz : z ≫ P = z')
    (c : W ⟶ pullback g z) (U : Set W) (T' : Set Y)
    (h : U = (c ≫ pullback.fst g z).base ⁻¹' T') :
    U = ((c ≫ permPullback P hg hz) ≫ pullback.fst g' z').base ⁻¹' T' := by
  rw [Category.assoc, permPullback_fst]
  exact h

section Reindex

variable {k : Type u} [Field k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B}
  {f : X ⟶ B} {DX : Divisor X} {x : X}

private theorem reindex_hg (c : ToroidalChart sB DB f DX x) (π : Fin c.n ≃ Fin c.n) :
    letI := c.addCommGroup
    Gtor (k := k) c.φ c.mapsTo ≫ Eperm (Spec (.of k)) π.symm =
      Gtor (k := k) ((LinearMap.funLeft ℤ ℤ π.symm) ∘ₗ c.φ) (mapsTo_reindex π c.φ c.mapsTo) :=
  letI := c.addCommGroup
  (Gtor_perm π c.φ _ (fun v l => rfl) c.mapsTo _).symm

private theorem reindex_hz (c : ToroidalChart sB DB f DX x) (π : Fin c.n ≃ Fin c.n) :
    AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) => c.z j.down) ≫
        Eperm (Spec (.of k)) π.symm =
      AffineSpace.homOfVector (c.q ≫ sB) (fun j : ULift.{u} (Fin c.n) => c.z (π.symm j.down)) :=
  (zmor_perm _ _ π).symm

/-- Reindexing the coordinates of a toroidal chart by a permutation `π`: the new chart has
coordinates `z' l = z (π⁻¹ l)`, labelling `i' l = i (π⁻¹ l)` and `φ' = P ∘ φ`. -/
private noncomputable def reindexChart (c : ToroidalChart sB DB f DX x) (π : Fin c.n ≃ Fin c.n) :
    ToroidalChart sB DB f DX x :=
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  { V := c.V, q := c.q, b' := c.b', n := c.n,
    z := fun l => c.z (π.symm l), i := fun l => c.i (π.symm l),
    isSNCChart := isSNCChart_reindex c.isSNCChart π,
    N := c.N, σ := c.σ, isRationalPolyhedral := c.isRationalPolyhedral, salient := c.salient,
    φ := (LinearMap.funLeft ℤ ℤ π.symm) ∘ₗ c.φ,
    mapsTo := mapsTo_reindex π c.φ c.mapsTo,
    surjective := surjective_reindex π c.φ c.surjective,
    W := c.W, p := c.p, etale_p := c.etale_p, w := c.w, fst_apply := c.fst_apply,
    snd_apply := c.snd_apply, isVariety := c.isVariety,
    c := c.c ≫ permPullback (Eperm (Spec (.of k)) π.symm) (reindex_hg c π) (reindex_hz c π),
    etale_c :=
      haveI := isIso_Eperm (Spec (.of k)) π.symm
      etale_comp_permPullback _ _ _ _ c.etale_c
    c_snd := comp_permPullback_snd _ _ _ _ c.c_snd
    preimage_supp := comp_permPullback_preimage _ _ _ _ _ _ c.preimage_supp }

end Reindex

/-! ### Vertical cones -/

private theorem perm_single {n : ℕ} (π : Fin n ≃ Fin n) (w : Fin n → ℤ) (j : Fin n) (m : ℤ)
    (h : w = Pi.single j m) : LinearMap.funLeft ℤ ℤ π.symm w = Pi.single (π j) m := by
  subst h
  funext l
  simp only [LinearMap.funLeft_apply, Pi.single_apply, Function.comp_apply]
  by_cases hl : l = π j
  · subst hl; simp
  · have : π.symm l ≠ j := fun h' => hl (by rw [← h']; simp)
    simp [hl, this]

private theorem perm_single' {n : ℕ} (π : Fin n ≃ Fin n) (w : Fin n → ℤ) (j : Fin n) (m : ℤ)
    (h : LinearMap.funLeft ℤ ℤ π.symm w = Pi.single j m) : w = Pi.single (π.symm j) m := by
  funext l
  have h1 := congrFun h (π l)
  simp only [LinearMap.funLeft_apply, Function.comp_apply, Equiv.symm_apply_apply] at h1
  rw [h1]
  simp only [Pi.single_apply]
  by_cases hl : π l = j
  · have : l = π.symm j := by rw [← hl]; simp
    simp [hl, this]
  · have : l ≠ π.symm j := fun h' => hl (by rw [h']; simp)
    simp [hl, this]

private theorem isVertical_reindex {N : Type} [AddCommGroup N] {n : ℕ} (π : Fin n ≃ Fin n)
    {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (h : PointedCone.IsVertical (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (𝕜 := ℝ) σ φ) :
    PointedCone.IsVertical (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (𝕜 := ℝ) σ ((LinearMap.funLeft ℤ ℤ π.symm) ∘ₗ φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ρ hρ v hl hh => ?_, fun j => ?_⟩
  · obtain ⟨j, m, hm, hv⟩ := h1 ρ hρ v hl hh
    exact ⟨π j, m, hm, perm_single π _ j m hv⟩
  · obtain ⟨ρ, v, hρ, hl, hh, m, hm, hv⟩ := h2 (π.symm j)
    refine ⟨ρ, v, hρ, hl, hh, m, hm, ?_⟩
    have := perm_single π _ _ m hv
    rwa [Equiv.apply_symm_apply] at this

private theorem isVertical_of_isExposedFaceOf {N : Type} [AddCommGroup N] {n : ℕ}
    {τ σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)} {φ : N →ₗ[ℤ] (Fin n → ℤ)}
    (hτσ : PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) τ σ)
    (hσ : PointedCone.IsRationalPolyhedral σ)
    (hv : PointedCone.IsVertical (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (𝕜 := ℝ) σ φ)
    (hray : ∀ j : Fin n, ∃ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (v : N),
      PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ τ ∧
      TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) =
        Set.range (fun k : ℕ => k • v) ∧
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} ∧ 0 < φ v j) :
    PointedCone.IsVertical (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (𝕜 := ℝ) τ φ := by
  have key : ∀ ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N), PointedCone.IsRayOf
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) ρ τ → ∀ v : N,
      TensorProduct.mk ℤ ℝ N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] N)) = Set.range (fun k : ℕ => k • v) →
      ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
      ∃ (j : Fin n) (m : ℤ), 0 < m ∧ φ v = Pi.single j m := fun ρ hρ v hl hh =>
    hv.1 ρ ⟨PointedCone.IsExposedFaceOf.trans hρ.1 hτσ hσ, hρ.2⟩ v hl hh
  refine ⟨key, fun j => ?_⟩
  obtain ⟨ρ, v, hρ, hl, hh, hpos⟩ := hray j
  obtain ⟨j', m, hm, hv'⟩ := key ρ hρ v hl hh
  have hjj : j' = j := by
    by_contra hne
    have : φ v j = 0 := by rw [hv']; simp [Pi.single_apply, Ne.symm hne]
    omega
  subst hjj
  exact ⟨ρ, v, hρ, hl, hh, m, hm, hv'⟩

/-! ### A vertical chart whose point lies on the closed orbit -/

section Face

variable {k : Type u} [Field k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B}
  {f : X ⟶ B}

set_option maxHeartbeats 1000000 in
private theorem exists_vertical_zeroLocus (hvt : IsVerticalToroidal sB DB f) {x : X}
    (hx : x ∈ closedPoints X) :
    ∃ c : ToroidalChart sB DB f (preimageDivisor f DB.supp) x,
      letI := c.addCommGroup
      letI := c.free
      letI := c.finite
      PointedCone.IsVertical (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
        (𝕜 := ℝ) c.σ c.φ ∧
      (c.c ≫ pullback.fst _ _).base c.w ∈
        PrimeSpectrum.zeroLocus
          (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)) (c.σ : Set (ℝ ⊗[ℤ] c.N)) : Set _) := by
  obtain ⟨c0, hv0⟩ := hvt x hx
  letI := c0.addCommGroup
  letI := c0.free
  letI := c0.finite
  obtain ⟨τ, hτσ, ⟨m, hm, hτ⟩, W, p, w, cc, e1, e2, e3, e4, hcc, e5, e6, e7, -, hray⟩ :=
    c0.exists_face_mem_zeroLocus_toricMorphism_base_eq
  have hface : PointedCone.IsExposedFaceOf
      (LinearMap.id : Module.Dual ℤ c0.N →ₗ[ℤ] Module.Dual ℤ c0.N) τ c0.σ :=
    ⟨(1 : ℝ) ⊗ₜ[ℤ] m, hm, hτ⟩
  have hrp := PointedCone.IsExposedFaceOf.isRationalPolyhedral_and_salient hface
    c0.isRationalPolyhedral c0.salient
  have hmaps : Set.MapsTo (c0.φ.baseChange ℝ) (τ : Set (ℝ ⊗[ℤ] c0.N))
      {u | ∀ j : Fin c0.n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin c0.n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin c0.n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)} :=
    c0.mapsTo.mono_left (SetLike.coe_subset_coe.mpr hτσ)
  let c1 : ToroidalChart sB DB f (preimageDivisor f DB.supp) x :=
    ⟨c0.V, c0.q, c0.b', c0.n, c0.z, c0.i, c0.isSNCChart, c0.N, τ, hrp.1, hrp.2, c0.φ, hmaps,
      c0.surjective, W, p, e1, w, e2, e3, e4, cc, hcc, e5, e6⟩
  refine ⟨c1, isVertical_of_isExposedFaceOf hface c0.isRationalPolyhedral hv0 hray, e7⟩

end Face

end AdaptedChartAux

open AdaptedChartAux in
set_option maxHeartbeats 1000000 in
/-- **A vertical chart over a prescribed snc chart, with divisible multiplicities.** Let
`f : X ⟶ B` be a dominant morphism from a normal variety, vertical toroidal over the snc pair
`(B, D_B)`, and let `m` be such that `ord_E(f^* D_i) ∣ m_i` for every component `D_i` of `D_B` and
every prime divisor `E ⊆ f⁻¹(D_i)`. For a closed point `x` and an snc chart `(q, b'', z, i)` of
`(B, D_B)` at `f x`, there are a toroidal chart `c` of `f` at `x` with respect to
`(f⁻¹(D_B)_red, D_B)` and an étale `e : c.V ⟶ V` such that the snc chart of `c` is
`(e ≫ q, c.b', z ∘ e, i)` with `e(c.b') = b''`, the pair `(c.σ, c.φ)` is vertical, and
`c.φ v_ρ = m_ρ e_j` implies `m_ρ ∣ m_{i(j)}` for every ray `ρ` of `c.σ`. -/
@[mmp "lem_tsr_ak_reduced_fibres_given_cover_adapted_chart"]
public theorem IsVerticalToroidal.exists_toroidalChart_isVertical_dvd
    {k : Type u} [Field k] [CharZero k]
    {X B : Scheme.{u}} [IsLocallyNoetherian X] [IsNormal X] [IsLocallyNoetherian B]
    [IsNormal B] {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} [IsDominant f]
    (hB : IsSNCPair sB DB) (hX : IsNormalVariety k (f ≫ sB))
    (hvt : IsVerticalToroidal sB DB f)
    (m : Mori.PrimeDivisor B → ℕ)
    (hdvd : ∀ P ∈ DB.support, ∀ E : Mori.PrimeDivisor X,
      (E.support : Set X) ⊆ f.base ⁻¹' (P.support : Set B) →
      ∀ (hD : ∀ Z : irreducibleComponents X, f (componentGenericPoint X Z) ∉
          DivisorWithCoeffs.supp (Finsupp.single P 1 : Divisor B))
        (G : Divisor X),
        Divisor.IsPullback f (Finsupp.single P 1 : Divisor B) hD G → G.coeff E ∣ (m P : ℤ))
    {x : X} (hx : x ∈ closedPoints X) {V : Scheme.{u}} {q : V ⟶ B} {b'' : V} {n : ℕ}
    {z : Fin n → Γ(V, ⊤)}
    {i : Fin n → {E : Mori.PrimeDivisor B // E ∈ DB.support ∧ f.base x ∈ E.support}}
    (hc : IsSNCChart sB DB (f.base x) q b'' z i) :
    ∃ (c : ToroidalChart sB DB f (preimageDivisor f DB.supp) x) (e : c.V ⟶ V) (hn : c.n = n),
      Etale e ∧ c.q = e ≫ q ∧ e.base c.b' = b'' ∧
      (∀ j : Fin c.n, c.z j = e.appTop (z (Fin.cast hn j))) ∧
      (∀ j : Fin c.n, c.i j = i (Fin.cast hn j)) ∧
      (letI := c.addCommGroup;
        PointedCone.IsVertical (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
          (𝕜 := ℝ) c.σ c.φ ∧
        ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (v : c.N),
          PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
          TensorProduct.mk ℤ ℝ c.N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] c.N)) =
            Set.range (fun l : ℕ => l • v) →
          ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
          ∀ (j : Fin c.n) (mρ : ℤ), c.φ v = Pi.single j mρ → mρ ∣ (m (c.i j).1 : ℤ)) := by
  classical
  obtain ⟨c1, hvert1, hz1⟩ := exists_vertical_zeroLocus hvt hx
  have hb1 : Function.Bijective c1.i := IsSNCChart.bijective hB c1.isSNCChart
  have hb : Function.Bijective i := IsSNCChart.bijective hB hc
  have hn : c1.n = n := by
    have e : Fin c1.n ≃ Fin n :=
      (Equiv.ofBijective c1.i hb1).trans (Equiv.ofBijective i hb).symm
    exact Fin.equiv_iff_eq.mp ⟨e⟩
  subst hn
  let π : Fin c1.n ≃ Fin c1.n :=
    (Equiv.ofBijective c1.i hb1).trans (Equiv.ofBijective i hb).symm
  have hπ : ∀ j, i (π j) = c1.i j := fun j =>
    (Equiv.ofBijective i hb).apply_symm_apply (c1.i j)
  let c2 := reindexChart c1 π
  have hi2 : ∀ l : Fin c1.n, c2.i l = i l := fun l => by
    show c1.i (π.symm l) = i l
    rw [← hπ (π.symm l), π.apply_symm_apply]
  have hc2 : IsSNCChart sB DB (f.base x) q b'' z c2.i := by
    have : c2.i = i := funext hi2
    rw [this]
    exact hc
  obtain ⟨V₂, e, b₂, W, p, w, cc, he, hb₂, hsnc, hp, hpx, hpb, hvar, hcc, hccsnd, hpre⟩ :=
    ToroidalChart.exists_rebase hB hX hx c2 q b'' z hc2
  letI := c2.addCommGroup
  letI := c2.free
  letI := c2.finite
  refine ⟨⟨V₂, e ≫ q, b₂, c2.n, fun j => e.appTop (z j), c2.i, hsnc, c2.N, c2.σ,
    c2.isRationalPolyhedral, c2.salient, c2.φ, c2.mapsTo, c2.surjective, W, p, hp, w, hpx, hpb,
    hvar, cc, hcc, hccsnd, hpre⟩, e, rfl, he, rfl, hb₂, fun j => rfl, fun j => hi2 j, ?_, ?_⟩
  · exact isVertical_reindex π hvert1
  · intro ρ v hρ hl hh j mρ hφ
    have hφ1 : c1.φ v = Pi.single (π.symm j) mρ := perm_single' π _ j mρ hφ
    obtain ⟨E, hE, hcoeff⟩ := ToroidalChart.exists_primeDivisor_coeff_eq_of_isVertical hB hX c1
      hvert1 hz1 ρ v hρ hl hh (π.symm j) mρ hφ1
    haveI := hX.1
    haveI := hB.isVariety
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (f ≫ sB)
    have hPmem : (c1.i (π.symm j)).1 ∈ DB.support := (c1.i (π.symm j)).2.1
    have hC := MMP.Threefold.Mori.isCartier_single_of_isSmoothScheme hB.isSmoothScheme
      (c1.i (π.symm j)).1
    obtain ⟨G, hG⟩ := MMP.Threefold.Bridges.exists_isPullback_of_isDominant f hC
    have h1 := hcoeff (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp f _) G hG
    have h2 := hdvd _ hPmem E hE
      (MMP.Threefold.Bridges.map_componentGenericPoint_notMem_supp f _) G hG
    rw [h1] at h2
    exact h2

end MMP
