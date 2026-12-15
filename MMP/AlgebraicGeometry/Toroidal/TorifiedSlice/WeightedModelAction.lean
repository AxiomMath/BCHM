module
public import MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.GradedEquivariant
import all MMP.AlgebraicGeometry.Toroidal.Quotient.UnitRootCover.ModelCharacterAction

/-!
# The weighted action of a diagonalizable group on a toroidal model

Let `B` be a `k`-scheme, `V ⊆ B` an affine open, `u_e ∈ 𝒪(V)` for `e ∈ E`, `Q` a commutative
monoid, `θ : ℕ^E → Q` a homomorphism, and `M = V ×_{𝔸^E} Spec k[Q] × 𝔸^ι` the model formed with
`u = (u_e)_e : V → 𝔸^E` and `Spec k[θ]`, with projections `pr_V : M → V`, `ϖ : M → Spec k[Q]` and
coordinates `z_j` of `𝔸^ι`. Let `H = Spec k[N]` be a diagonalizable group, `χ : Q → N` a
homomorphism with `χ ∘ θ = 0` and `ε : ι → N` a family of weights.

Then there is exactly one action of `H` on `M` with `pr_V ∘ act = pr_V ∘ pr₂`, for which every
monomial `ϖ^* χ^q` is homogeneous of degree `χ(q)` and every coordinate `z_j` is homogeneous of
degree `ε j`. Moreover, for this action, a morphism `ψ : X ⟶ M` from a `k`-scheme with an
`H`-action is equivariant as soon as `pr_V ∘ ψ` is invariant and the pull-backs `ψ^* ϖ^* χ^q`
and `ψ^* z_j` are homogeneous of degrees `χ(q)` and `ε j`.

The action is that of the grading of `𝒪(M) = (𝒪(V) ⊗_{k[ℕ^E]} k[Q])[z]` in which `𝒪(V)` has
degree `0`, `χ^q` degree `χ(q)` and `z_j` degree `ε j`. Uniqueness and equivariance follow because
the functions `pr_V^* f`, `ϖ^* χ^q` and `z_j` generate `𝒪(M)`.

## Main results

* `existsUnique_modObj_toroidalModel_weighted`: the action of `Spec k[N]` on the model
  `V ×_{𝔸^E} Spec k[Q] × 𝔸^ι` with weights `χ` on `Spec k[Q]` and `ε` on the coordinates exists,
  is unique, and makes every morphism preserving the degrees of the generators equivariant.

## Implementation notes

* The group `H` is `Spec k[N]` viewed as a group object over `Spec k`, an action is a
  `CategoryTheory.ModObj` structure, and equivariance is `CategoryTheory.IsModHom`. The model is a
  `k`-scheme through `pr_V : M → V ⊆ B`, with `𝔸^E = Spec k[ℕ^E]`, and `M` is the affine space
  `𝔸(ι; V ×_{𝔸^E} Spec k[Q])` over the fibre product.
* The invariance conditions `pr_V ∘ act = pr_V ∘ pr₂` are stated for `pr_V` as a morphism to `V`;
  since `V → B` is a monomorphism this is the same as for `pr_V` as a morphism to `B`.
* The equivariance criterion is stated for every action with `pr_V ∘ act = pr_V ∘ pr₂` for which
  `ϖ^* χ^q` and `z_j` are homogeneous of degrees `χ(q)` and `ε j`; by uniqueness there is exactly
  one such action.
* The statement is proved over an arbitrary field `k`, for an arbitrary commutative monoid `N`,
  arbitrary index types `E` and `ι`, and an arbitrary `k`-scheme with an `H`-action as the source
  of `ψ`; Abramovich and Karu state it over `ℂ`, with `N` the character group of a finite subgroup
  `H` of a torus, finitely many coordinates `z_1, …, z_m`, and an affine source `Spec C`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
  AlgebraicGeometry

universe u

namespace MMP

section alg

open TensorProduct

variable {k : Type*} [CommRing k]

private theorem exists_delta_weighted {Q N ι : Type*} [AddCommMonoid Q] [AddCommMonoid N]
    [DecidableEq N]
    (χ : Q →+ N) (ε : ι → N) {R T A : Type*} [CommRing R] [CommRing T] [Algebra R T] [CommRing A]
    [Algebra k A] [Algebra R (AddMonoidAlgebra k Q)]
    (eM : A ≃+* MvPolynomial ι (T ⊗[R] AddMonoidAlgebra k Q))
    (u : T →+* A) (m : Q → A) (z : ι → A)
    (hu : ∀ t, eM (u t) = MvPolynomial.C (t ⊗ₜ 1))
    (hm : ∀ q, eM (m q) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.of' k Q q))
    (hz : ∀ j, eM (z j) = MvPolynomial.X j)
    (hk : ∀ c : k, eM (algebraMap k A c) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.single 0 c))
    (hθ : ∀ (r : R) (q : Q), (algebraMap R (AddMonoidAlgebra k Q) r).coeff q ≠ 0 → χ q = 0) :
    ∃ δ : A →ₐ[k] AddMonoidAlgebra k N ⊗[k] A,
      (∀ t, δ (u t) = AddMonoidAlgebra.single 0 (1 : k) ⊗ₜ[k] u t) ∧
      (∀ q, δ (m q) = AddMonoidAlgebra.single (χ q) (1 : k) ⊗ₜ[k] m q) ∧
      ∀ j, δ (z j) = AddMonoidAlgebra.single (ε j) (1 : k) ⊗ₜ[k] z j := by
  classical
  let Y := AddMonoidAlgebra k N ⊗[k] A
  letI : Algebra R Y := ((Algebra.TensorProduct.includeRight : A →ₐ[k] Y).toRingHom.comp
    (u.comp (algebraMap R T))).toAlgebra
  have hm0 : m 0 = 1 := by
    apply eM.injective
    rw [hm, map_one]
    simp [AddMonoidAlgebra.of']
    rfl
  have hmadd : ∀ q q', m (q + q') = m q * m q' := by
    intro q q'
    apply eM.injective
    rw [map_mul, hm, hm, hm, ← MvPolynomial.C_mul, Algebra.TensorProduct.tmul_mul_tmul]
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
  let mhom : AddMonoidAlgebra k Q →ₐ[k] A :=
    AddMonoidAlgebra.lift k A Q
      { toFun := fun q => m (Multiplicative.toAdd q)
        map_one' := hm0
        map_mul' := fun q q' => hmadd _ _ }
  have hmhom_apply : ∀ s, mhom s = s.coeff.sum fun a b => b • m a := fun s => by
    simp [mhom, AddMonoidAlgebra.lift_apply]
  have hmhom_single : ∀ (q : Q) (c : k), mhom (AddMonoidAlgebra.single q c) = c • m q := by
    intro q c
    simp [mhom]
  have heM_mhom : ∀ s : AddMonoidAlgebra k Q, eM (mhom s) = MvPolynomial.C (1 ⊗ₜ s) := by
    intro s
    induction s using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add s s' hs hs' => rw [map_add, map_add, hs, hs', TensorProduct.tmul_add, map_add]
    | single q c =>
      have : (AddMonoidAlgebra.single q c : AddMonoidAlgebra k Q) =
          AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.of' k Q q := by
        simp [AddMonoidAlgebra.of', AddMonoidAlgebra.single_mul_single]
      rw [this, map_mul, map_mul]
      have h1 : mhom (AddMonoidAlgebra.single 0 c) = algebraMap k A c := by
        rw [hmhom_single, hm0, Algebra.algebraMap_eq_smul_one]
      have h2 : mhom (AddMonoidAlgebra.of' k Q q) = m q := by
        simp [mhom, AddMonoidAlgebra.of']
      rw [h1, h2, hk, hm, ← MvPolynomial.C_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hχ0 : χ 0 = 0 := map_zero χ
  let g : AddMonoidAlgebra k Q →ₐ[k] Y :=
    AddMonoidAlgebra.lift k Y Q
      { toFun := fun q => AddMonoidAlgebra.single (χ (Multiplicative.toAdd q)) (1 : k) ⊗ₜ[k]
          m (Multiplicative.toAdd q)
        map_one' := by
          simp only [toAdd_one, hχ0, hm0]
          rfl
        map_mul' := fun q q' => by
          simp only [toAdd_mul, map_add, hmadd]
          change _ = ((_ ⊗ₜ[k] _ : AddMonoidAlgebra k N ⊗[k] A)) * (_ ⊗ₜ[k] _)
          rw [Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single, mul_one] }
  have hg_of : ∀ q, g (AddMonoidAlgebra.of' k Q q) =
      AddMonoidAlgebra.single (χ q) (1 : k) ⊗ₜ[k] m q := by
    intro q
    simp [g, AddMonoidAlgebra.of']
  have hg_sum : ∀ s : AddMonoidAlgebra k Q, g s =
      s.coeff.sum fun a b => b • (AddMonoidAlgebra.single (χ a) (1 : k) ⊗ₜ[k] m a) := by
    intro s
    simp [g, AddMonoidAlgebra.lift_apply]
  have hmhom_alg : ∀ r : R, mhom (algebraMap R (AddMonoidAlgebra k Q) r) =
      u (algebraMap R T r) := by
    intro r
    apply eM.injective
    rw [heM_mhom, hu]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
      TensorProduct.tmul_smul]
  have hg_alg : ∀ r : R, g (algebraMap R (AddMonoidAlgebra k Q) r) = algebraMap R Y r := by
    intro r
    set s := algebraMap R (AddMonoidAlgebra k Q) r with hs
    have h1 : g s = Algebra.TensorProduct.includeRight (mhom s) := by
      rw [hg_sum, hmhom_apply, Finsupp.sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have : χ a = 0 := hθ r a (Finsupp.mem_support_iff.1 ha)
      rw [this, map_smul, Algebra.TensorProduct.includeRight_apply, ← AddMonoidAlgebra.one_def]
    rw [h1, hmhom_alg]
    rfl
  let f' : T →ₐ[R] Y :=
    { toRingHom := (Algebra.TensorProduct.includeRight : A →ₐ[k] Y).toRingHom.comp u
      commutes' := fun r => rfl }
  let g' : AddMonoidAlgebra k Q →ₐ[R] Y :=
    { toRingHom := g.toRingHom
      commutes' := hg_alg }
  let Φ : T ⊗[R] AddMonoidAlgebra k Q →ₐ[R] Y :=
    Algebra.TensorProduct.lift f' g' (fun _ _ => Commute.all _ _)
  let Ψ : MvPolynomial ι (T ⊗[R] AddMonoidAlgebra k Q) →+* Y :=
    MvPolynomial.eval₂Hom (Φ : T ⊗[R] AddMonoidAlgebra k Q →+* Y)
      (fun j => AddMonoidAlgebra.single (ε j) (1 : k) ⊗ₜ[k] z j)
  let δ : A →ₐ[k] Y :=
    { toRingHom := Ψ.comp eM.toRingHom
      commutes' := fun c => by
        have h1 : (AddMonoidAlgebra.single 0 c : AddMonoidAlgebra k Q) = algebraMap k _ c := by
          rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
            AddMonoidAlgebra.smul_single]
          simp
        show Ψ (eM (algebraMap k A c)) = _
        rw [hk, MvPolynomial.eval₂Hom_C]
        show Φ _ = _
        rw [Algebra.TensorProduct.lift_tmul]
        rw [map_one, one_mul]
        show g _ = _
        rw [h1, AlgHom.commutes] }
  refine ⟨δ, fun t => ?_, fun q => ?_, fun j => ?_⟩
  · show Ψ (eM (u t)) = _
    rw [hu, MvPolynomial.eval₂Hom_C]
    show Φ _ = _
    rw [Algebra.TensorProduct.lift_tmul]
    show _ * g 1 = _
    rw [map_one, mul_one, ← AddMonoidAlgebra.one_def]
    rfl
  · show Ψ (eM (m q)) = _
    rw [hm, MvPolynomial.eval₂Hom_C]
    show Φ _ = _
    rw [Algebra.TensorProduct.lift_tmul]
    rw [map_one, one_mul]
    exact hg_of q
  · show Ψ (eM (z j)) = _
    rw [hz, MvPolynomial.eval₂Hom_X']

/-- The ring of functions of the model carries an `N`-grading in which the functions pulled back
from `V` have degree `0`, `ϖ^* χ^q` has degree `χ(q)` and the coordinate `z_j` has degree `ε j`. -/
private theorem exists_grading_weighted {Q N ι : Type*} [AddCommMonoid Q] [AddCommMonoid N]
    [DecidableEq N]
    (χ : Q →+ N) (ε : ι → N) {R T A : Type*} [CommRing R] [CommRing T] [Algebra R T] [CommRing A]
    [Algebra k A] [Algebra R (AddMonoidAlgebra k Q)]
    (eM : A ≃+* MvPolynomial ι (T ⊗[R] AddMonoidAlgebra k Q))
    (u : T →+* A) (m : Q → A) (z : ι → A)
    (hu : ∀ t, eM (u t) = MvPolynomial.C (t ⊗ₜ 1))
    (hm : ∀ q, eM (m q) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.of' k Q q))
    (hz : ∀ j, eM (z j) = MvPolynomial.X j)
    (hk : ∀ c : k, eM (algebraMap k A c) = MvPolynomial.C (1 ⊗ₜ AddMonoidAlgebra.single 0 c))
    (hθ : ∀ (r : R) (q : Q), (algebraMap R (AddMonoidAlgebra k Q) r).coeff q ≠ 0 → χ q = 0)
    (hgen : Subring.closure (Set.range (algebraMap k A) ∪ Set.range u ∪ Set.range m ∪
      Set.range z) = ⊤) :
    ∃ 𝒜 : N → Submodule k A, DirectSum.IsInternal 𝒜 ∧ SetLike.GradedMonoid 𝒜 ∧
      (∀ t, u t ∈ 𝒜 0) ∧ (∀ q, m q ∈ 𝒜 (χ q)) ∧ ∀ j, z j ∈ 𝒜 (ε j) := by
  obtain ⟨δ, h1, h2, h3⟩ := exists_delta_weighted (k := k) χ ε eM u m z hu hm hz hk hθ
  obtain ⟨hc, hco⟩ := counit_coassoc_of_gens δ _ hgen (by
    rintro g (((⟨c, rfl⟩ | ⟨t, rfl⟩) | ⟨q, rfl⟩) | ⟨j, rfl⟩)
    · refine ⟨0, ?_⟩
      rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply, ← AddMonoidAlgebra.one_def]
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
        TensorProduct.tmul_smul]
    · exact ⟨0, h1 t⟩
    · exact ⟨χ q, h2 q⟩
    · exact ⟨ε j, h3 j⟩)
  refine ⟨piece δ, isInternal_piece δ hc hco,
    { one_mem := one_mem_piece _
      mul_mem := fun _ _ _ _ hi hj => mul_mem_piece _ hi hj }, h1, h2, h3⟩

end alg

/-- A function pulled back along an invariant morphism is invariant. -/
private lemma mem_homogeneousSections_zero_aux {k : Type u} [Field k] {N : Type u}
    [AddCommMonoid N] {X : Over (Spec (.of k))}
    [ModObj ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X] {W : Scheme.{u}}
    (h : X.left ⟶ W)
    (hh : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
        (X := X)).left ≫ h =
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left ≫ h)
    (f : Γ(W, ⊤)) : h.appTop f ∈ homogeneousSections (0 : N) X ⊤ := by
  unfold homogeneousSections
  have hO : ((ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (X := X)).left ⁻¹ᵁ ⊤ ⊓
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left ⁻¹ᵁ ⊤) = ⊤ := by
    simp
  have e : (ModObj.smul (M := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k)))
      (X := X)).left.appTop (h.appTop f) =
      (snd ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left.appTop
        (h.appTop f) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, hh]
  refine (show _ = _ from ?_)
  dsimp only
  have h1 : (AddMonoidAlgebra.of' k N 0) = 1 := by
    simp [AddMonoidAlgebra.of', AddMonoidAlgebra.one_def]
  have h2 : (fst ((Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))) X).left.appTop
      ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N 0)) = 1 := by
    have h3 : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N 0) =
        1 := by rw [h1, map_one]
    rw [h3]
    exact map_one _
  rw [h2]
  simp only [map_one, one_mul, CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft]
  exact congrArg _ e

/-- **The weighted action on a model.** Let `V ⊆ B` be an affine open of a `k`-scheme, `u_e ∈ 𝒪(V)`
for `e ∈ E`, `θ : ℕ^E → Q` a homomorphism of commutative monoids and
`M = V ×_{𝔸^E} Spec k[Q] × 𝔸^ι`. Let `χ : Q → N` be a homomorphism with `χ ∘ θ = 0` and
`ε : ι → N`. Then (i) there is exactly one action of `Spec k[N]` on `M` with
`pr_V ∘ act = pr_V ∘ pr₂`, for which `ϖ^* χ^q` is homogeneous of degree `χ(q)` for every `q ∈ Q`
and the coordinate `z_j` is homogeneous of degree `ε j` for every `j`; and (ii) for this action,
a morphism `ψ : X ⟶ M` from a `k`-scheme with an action of `Spec k[N]` is equivariant whenever
`pr_V ∘ ψ ∘ act = pr_V ∘ ψ ∘ pr₂`, `ψ^* ϖ^* χ^q` is homogeneous of degree `χ(q)` and `ψ^* z_j` is
homogeneous of degree `ε j`. -/
@[mmp "lem_tzn1_qt_slice_torified_toroidal_weighted_model"]
public theorem existsUnique_modObj_toroidalModel_weighted {k : Type u} [Field k] {B : Scheme.{u}}
    (sB : B ⟶ Spec (.of k)) {V : B.Opens} (hV : IsAffineOpen V) {E : Type u}
    (u : E → Γ(B, V)) {Q : Type u} [AddCommMonoid Q] (θ : (E →₀ ℕ) →+ Q) {ι : Type u}
    {N : Type u} [AddCommMonoid N] (χ : Q →+ N) (hχ : χ.comp θ = 0) (ε : ι → N) :
    -- the group `H = Spec k[N]`
    let G := (Spec (.of (AddMonoidAlgebra k N))).asOver (Spec (.of k))
    -- the morphism `u : V ⟶ 𝔸^E`
    let a : V.toScheme ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      V.toScheme.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
        (MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
          fun e : E ↦ V.topIso.inv (u e)) :
          CommRingCat.of (AddMonoidAlgebra k (E →₀ ℕ)) ⟶ Γ(V.toScheme, ⊤))
    -- the morphism `Spec k[Q] ⟶ 𝔸^E` induced by `θ`
    let c : Spec (.of (AddMonoidAlgebra k Q)) ⟶ Spec (.of (AddMonoidAlgebra k (E →₀ ℕ))) :=
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom k θ))
    -- the projection `pr_V : M ⟶ V`
    let prV : 𝔸(ι; pullback a c) ⟶ V.toScheme :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.fst a c
    -- the projection `ϖ : M ⟶ Spec k[Q]`
    let prQ : 𝔸(ι; pullback a c) ⟶ Spec (.of (AddMonoidAlgebra k Q)) :=
      (𝔸(ι; pullback a c) ↘ pullback a c) ≫ pullback.snd a c
    -- the model `M` as a `k`-scheme
    let X := Over.mk (prV ≫ V.ι ≫ sB)
    -- the monomials `ϖ^* χ^q`
    let mono : Q → Γ(𝔸(ι; pullback a c), ⊤) := fun q ↦
      prQ.appTop ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra k Q))).inv (AddMonoidAlgebra.of' k Q q))
    -- the conditions of (i) on an action of `H` on `M`
    let IsWeighted : ModObj G X → Prop := fun act ↦
      letI := act
      (ModObj.smul (M := G) (X := X)).left ≫ prV = (snd G X).left ≫ prV ∧
      (∀ q : Q, mono q ∈ homogeneousSections (χ q) X ⊤) ∧
      ∀ j : ι, AffineSpace.coord (pullback a c) j ∈ homogeneousSections (ε j) X ⊤
    (∃! act : ModObj G X, IsWeighted act) ∧
      ∀ act : ModObj G X, IsWeighted act →
        ∀ (Y : Over (Spec (.of k))) [ModObj G Y] (ψ : Y ⟶ X),
          (ModObj.smul (M := G) (X := Y)).left ≫ ψ.left ≫ prV = (snd G Y).left ≫ ψ.left ≫ prV →
          (∀ q : Q, ψ.left.appTop (mono q) ∈ homogeneousSections (χ q) Y ⊤) →
          (∀ j : ι, ψ.left.appTop (AffineSpace.coord (pullback a c) j) ∈
            homogeneousSections (ε j) Y ⊤) →
          letI := act
          IsModHom G ψ := by
  intro G a c prV prQ X mono IsWeighted
  classical
  haveI : IsAffine V.toScheme := hV
  have hii : ∀ act : ModObj G X, IsWeighted act →
        ∀ (Y : Over (Spec (.of k))) [ModObj G Y] (ψ : Y ⟶ X),
          (ModObj.smul (M := G) (X := Y)).left ≫ ψ.left ≫ prV = (snd G Y).left ≫ ψ.left ≫ prV →
          (∀ q : Q, ψ.left.appTop (mono q) ∈ homogeneousSections (χ q) Y ⊤) →
          (∀ j : ι, ψ.left.appTop (AffineSpace.coord (pullback a c) j) ∈
            homogeneousSections (ε j) Y ⊤) →
          letI := act
          IsModHom G ψ := by
    intro act hact Y _ ψ h1 h2 h3
    obtain ⟨htriv, hq, hz⟩ := hact
    obtain ⟨hMaff, -, hgen⟩ := IsAffineOpen.coordinateRing_affineSpace_pullback sB hV u θ ι
    haveI : IsAffine X.left := hMaff
    have hXG : X.hom = prV ≫ V.ι ≫ sB := rfl
    refine isModHom_of_forall_mem_homogeneousSections ψ
      (Set.range prV.appTop ∪ Set.range mono ∪
        Set.range (AffineSpace.coord (pullback a c))) ?_ ?_
    · rw [hXG]
      simp only [Set.union_assoc] at hgen ⊢
      exact hgen
    · rintro s ((⟨f, rfl⟩ | ⟨q, rfl⟩) | ⟨l, rfl⟩)
      · exact ⟨0, mem_homogeneousSections_zero_aux (X := X) prV htriv f,
          mem_homogeneousSections_zero_aux (X := Y) (ψ.left ≫ prV) h1 f⟩
      · exact ⟨χ q, hq q, h2 q⟩
      · exact ⟨ε l, hz l, h3 l⟩
  refine ⟨?_, hii⟩
  have huniq : ∀ a1 a2 : ModObj G X, IsWeighted a1 → IsWeighted a2 → a1 = a2 := by
    intro a1 a2 h1 h2
    have hhom := @hii a2 h2 X a1 (𝟙 X) (by simpa only [Over.id_left, Category.id_comp] using h1.1)
      h1.2.1 h1.2.2
    have hs := hhom.smul_hom
    clear hhom h1 h2
    cases a1
    cases a2
    simp at hs
    subst hs
    rfl
  obtain ⟨act, hact⟩ : ∃ act : ModObj G X, IsWeighted act := by
    let φ : AddMonoidAlgebra k (E →₀ ℕ) →+* Γ(V.toScheme, ⊤) :=
      MvPolynomial.eval₂Hom ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom
        fun e : E ↦ V.topIso.inv (u e)
    letI inst1 : Algebra (AddMonoidAlgebra k (E →₀ ℕ)) Γ(V.toScheme, ⊤) := φ.toAlgebra
    letI inst2 : Algebra (AddMonoidAlgebra k (E →₀ ℕ)) (AddMonoidAlgebra k Q) :=
      (AddMonoidAlgebra.mapDomainRingHom k θ).toAlgebra
    obtain ⟨hMaff, ⟨eM, hpr, hmono, hcoord⟩, hgen⟩ :=
      IsAffineOpen.coordinateRing_affineSpace_pullback sB hV u θ ι
    haveI hM' : IsAffine 𝔸(ι; pullback a c) := hMaff
    let κ : k →+* Γ(𝔸(ι; pullback a c), ⊤) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (prV ≫ V.ι ≫ sB).appTop).hom
    letI instk : Algebra k Γ(𝔸(ι; pullback a c), ⊤) := κ.toAlgebra
    let eM' : Γ(𝔸(ι; pullback a c), ⊤) ≃+*
        MvPolynomial ι (TensorProduct (AddMonoidAlgebra k (E →₀ ℕ)) Γ(V.toScheme, ⊤)
          (AddMonoidAlgebra k Q)) := eM
    have hpr' : ∀ f : Γ(V.toScheme, ⊤), eM' (prV.appTop f) =
        MvPolynomial.C (f ⊗ₜ[AddMonoidAlgebra k (E →₀ ℕ)] (1 : AddMonoidAlgebra k Q)) := hpr
    have hmono' : ∀ q : Q, eM' (mono q) = MvPolynomial.C
          ((1 : Γ(V.toScheme, ⊤)) ⊗ₜ[AddMonoidAlgebra k (E →₀ ℕ)] AddMonoidAlgebra.of' k Q q) :=
      hmono
    have hcoord' : ∀ l : ι, eM' (AffineSpace.coord (pullback a c) l) = MvPolynomial.X l := hcoord
    have hk : ∀ c' : k, eM' (algebraMap k Γ(𝔸(ι; pullback a c), ⊤) c') =
        MvPolynomial.C ((1 : Γ(V.toScheme, ⊤)) ⊗ₜ[AddMonoidAlgebra k (E →₀ ℕ)]
          AddMonoidAlgebra.single (0 : Q) c') := by
      intro c'
      let fc : Γ(V.toScheme, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (V.ι ≫ sB).appTop).hom c'
      have e : (prV ≫ V.ι ≫ sB).appTop = (V.ι ≫ sB).appTop ≫ prV.appTop :=
        Scheme.Hom.comp_appTop _ _
      have h1 : κ c' = prV.appTop fc := by
        show (((Scheme.ΓSpecIso (.of k)).inv ≫ (prV ≫ V.ι ≫ sB).appTop).hom) c' = _
        rw [e]
        rfl
      have h2 : fc = φ (MvPolynomial.C c') := by
        simp only [φ, MvPolynomial.eval₂Hom_C, fc]
      have h0 : algebraMap k Γ(𝔸(ι; pullback a c), ⊤) c' = κ c' := rfl
      rw [h0, h1, hpr']
      congr 1
      rw [h2]
      change (algebraMap (AddMonoidAlgebra k (E →₀ ℕ)) Γ(V.toScheme, ⊤)
        (MvPolynomial.C c')) ⊗ₜ[_] (1 : AddMonoidAlgebra k Q) = _
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rw [← Algebra.algebraMap_eq_smul_one]
      congr 1
      show AddMonoidAlgebra.mapDomainRingHom k θ (MvPolynomial.C c') = _
      simp [MvPolynomial.C_apply, MvPolynomial.monomial]
    have hθ : ∀ (r : AddMonoidAlgebra k (E →₀ ℕ)) (q : Q),
        (algebraMap (AddMonoidAlgebra k (E →₀ ℕ)) (AddMonoidAlgebra k Q) r).coeff q ≠ 0 →
          χ q = 0 := by
      intro r q hq
      change (AddMonoidAlgebra.mapDomain θ r).coeff q ≠ 0 at hq
      rw [AddMonoidAlgebra.coeff_mapDomain] at hq
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1
        (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hq))
      exact DFunLike.congr_fun hχ e
    have hgen' : Subring.closure (Set.range (algebraMap k Γ(𝔸(ι; pullback a c), ⊤)) ∪
        Set.range (ConcreteCategory.hom prV.appTop) ∪ Set.range mono ∪
        Set.range (AffineSpace.coord (pullback a c))) = ⊤ := hgen
    obtain ⟨𝒜, h𝒜, hg, hu𝒜, hm𝒜, hz𝒜⟩ := exists_grading_weighted (k := k) χ ε eM'
      (ConcreteCategory.hom prV.appTop) mono (AffineSpace.coord (pullback a c))
      hpr' hmono' hcoord' hk hθ hgen'
    haveI := hg
    obtain ⟨act, hact⟩ := exists_modObj_forall_mem_homogeneousSections_iff (k := k) 𝒜 h𝒜
    letI : ModObj G ((Spec (.of Γ(𝔸(ι; pullback a c), ⊤))).asOver (Spec (.of k))) := act
    have hw : (𝔸(ι; pullback a c)).isoSpec.inv ≫ (prV ≫ V.ι ≫ sB) =
        Spec.map (CommRingCat.ofHom κ) := by
      rw [isoSpec_inv_comp]
      rfl
    let eYX : (Spec (.of Γ(𝔸(ι; pullback a c), ⊤))).asOver (Spec (.of k)) ≅ X :=
      Over.isoMk (𝔸(ι; pullback a c)).isoSpec.symm hw
    letI instX : ModObj G X := modObjOfIso eYX
    have key : ∀ (l : N) (x : Γ(𝔸(ι; pullback a c), ⊤)), x ∈ 𝒜 l →
        x ∈ homogeneousSections l X ⊤ := by
      intro l x hx
      have hx2 : ConcreteCategory.hom eYX.hom.left.appTop x =
          ConcreteCategory.hom (Scheme.ΓSpecIso (.of Γ(𝔸(ι; pullback a c), ⊤))).inv x := by
        have := isoSpec_inv_appTop' (𝔸(ι; pullback a c))
        exact congr(ConcreteCategory.hom $this x)
      refine (mem_homogeneousSections_modObjOfIso l act eYX x).2 ?_
      rw [hx2]
      exact (hact l x).2 hx
    refine ⟨instX, ?_, fun q => key _ _ (hm𝒜 q), fun j => key _ _ (hz𝒜 j)⟩
    apply ext_of_isAffine
    refine CommRingCat.hom_ext (RingHom.ext fun f => ?_)
    have hf : prV.appTop f ∈ homogeneousSections (0 : N) X ⊤ :=
      key 0 _ (hu𝒜 f)
    rw [mem_homogeneousSections_top_iff] at hf
    have h1 : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra k N))).inv (AddMonoidAlgebra.of' k N 0) =
        1 := by
      have : AddMonoidAlgebra.of' k N 0 = 1 := by
        simp [AddMonoidAlgebra.of', AddMonoidAlgebra.one_def]
      rw [this, map_one]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact eq_of_eq_mul_one _ _ _ _ _ h1 hf
  exact ⟨act, hact, fun a' ha' => huniq a' act ha' hact⟩

end MMP
