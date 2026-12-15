module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.Embedding.BoundaryDivisor
public import MMP.AlgebraicGeometry.Toroidal.Embedding.Defs
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Basic
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Valuation
public import MMP.AlgebraicGeometry.Singularities.Discrepancy.Uniqueness
public import MMP.AlgebraicGeometry.Toric.AffineToricVariety
public import MMP.AlgebraicGeometry.Toroidal.Chart.Defs
public import MMP.AlgebraicGeometry.Toric.LogForm
public import MMP.AlgebraicGeometry.Toroidal.Embedding.ChartBoundaryCoefficients
public import MMP.AlgebraicGeometry.Morphisms.Etale.DivisorOverLiftOrdForm
public import MMP.AlgebraicGeometry.Toric.Canonical.EtaleLogCanonical
public import MMP.AlgebraicGeometry.Morphisms.ClosedPointsFiniteTypeField
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormOrder
public import MMP.AlgebraicGeometry.Morphisms.Etale.PrimeDivisorImage
public import MMP.AlgebraicGeometry.Morphisms.Etale.PluricanonicalFormPullbackNeZero
public import MMP.AlgebraicGeometry.Morphisms.Etale.DominantSameDimension
public import MMP.AlgebraicGeometry.Toric.Normal
public import MMP.AlgebraicGeometry.Toroidal.Chart.EtaleNormal
public import MMP.AlgebraicGeometry.Toric.IsVariety
public import MMP.AlgebraicGeometry.Toric.Dimension
public import MMP.AlgebraicGeometry.Toric.FunctionField
public import MMP.AlgebraicGeometry.Toric.Canonical.LogFormDivisor
public import MMP.AlgebraicGeometry.Toric.Canonical.CanonicalDivisor
public import MMP.RingTheory.MonoidAlgebra.SupportedSubalgebraDomain

/-!
# Orders of local generators of `K_X + D_U` on a toroidal embedding

Let `U ⊆ X` be a toroidal embedding in a normal complex variety `X` of dimension `n`, with
boundary divisor `D_U`, and let `U' ⊆ X` be open. Let `τ` be a nonzero rational `1`-canonical
form on `X` with `ord_Γ(τ) = -coeff_Γ(D_U)` along every prime divisor `Γ` of `X` meeting `U'`;
that is, `τ` is a local generator of `𝒪_X(K_X + D_U)` on `U'`. Then `ord_E(f^*τ) ≥ -1` for every
divisor `(Y, f, E)` over `X` with `f` proper and `f(η_E) ∈ U'`.

The proof is étale local: at a closed point of `U'` in the closure of `f(η_E)` one takes an étale
chart `X ← W → X_σ` of the toroidal embedding onto an affine toric variety, lifts `(Y, f, E)` to a
divisor over `W` along which the orders of pull-backs of forms are unchanged, and compares the
pull-back of `τ` with the pull-back of the logarithmic form `θ` of `X_σ`; their ratio is a unit on
the chart, and `ord_{E'}` of the pull-back of `θ` is `≥ -1` since étale neighbourhoods of toric
pairs are log canonical.

## Main results

* `IsToroidalEmbedding.neg_one_le_ordPullback_of_ordForm_eq`: for a toroidal embedding `U ⊆ X`
  and a nonzero rational `1`-canonical form `τ` with `ord_Γ(τ) = -coeff_Γ(D_U)` along the prime
  divisors meeting an open `U'`, `-1 ≤ ord_E(f^*τ)` for every divisor `(Y, f, E)` over `X` with
  `f` proper and `f(η_E) ∈ U'`.

## Implementation notes

* The base field is `ℂ`, so `X` lives in `Scheme.{0}`.
* Rational `1`-canonical forms on `X` are `Mori.RationalPluriForms sX n 1`, the degree `n` being
  the dimension of `X`.
* A prime divisor `Γ` of `X` meets the open subset `U'` if and only if its generic point lies in
  `U'`, since `Γ` is the closure of its generic point; the hypothesis is stated in this form.
* The order `ord_E(f^*τ)` is `Mori.DivisorOver.ordPullback`.
* The étale chart is taken from a toroidal chart of `X → Spec ℂ`, together with the compatibility
  `c ≫ s_{X_σ} = g ≫ s_X` of its two étale morphisms with the structure morphisms over `ℂ`, which
  is needed to compare the pull-backs of forms along `g` and `c`.
* The unit `ρ = g^*τ / c^*θ` on the chart is used only through the comparison of the orders of
  `f'^*g^*τ` and `f'^*c^*θ` along `E'`: these agree because the orders of `g^*τ` and `c^*θ`
  agree along every prime divisor through `f'(η_{E'})`, by algebraic Hartogs at that point.

## References

* [G. Kempf, F. Knudsen, D. Mumford, B. Saint-Donat, *Toroidal Embeddings I*][KKMS73]
* [J. Kollár, S. Mori, *Birational geometry of algebraic varieties*][KollarMori], 2.24
-/

open CategoryTheory AlgebraicGeometry

namespace MMP

open MMP.Mori

section Helpers

open CategoryTheory.Limits TensorProduct

universe u

/-- **Comparing two forms along a divisor over `X`.** If `ord_Γ(τ) = ord_Γ(τ')` along every
prime divisor `Γ` through `f(η_E)`, then `ord_E(f^*τ) = ord_E(f^*τ')`: the ratio `τ / τ'` is a
unit at `f(η_E)` by algebraic Hartogs. -/
private theorem ordPullback_eq_of_forall {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
    {sX : X ⟶ Spec (.of k)} (hX : IsNormalVariety k sX)
    {n : ℕ} (hn : topologicalKrullDim X = n) (D : DivisorOver k sX)
    {τ τ' : RationalPluriForms sX n 1} (hτ : τ ≠ 0) (hτ' : τ' ≠ 0)
    (hord : ∀ Γ : MMP.Mori.PrimeDivisor X, D.f D.E.genericPoint ∈ Γ.support →
      Γ.ordForm τ = Γ.ordForm τ') :
    D.ordPullback τ = D.ordPullback τ' := by
  let := functionFieldAlgebra sX
  have := D.isIntegral
  have := D.isLocallyNoetherian
  have := D.isNormal
  have := D.isDominant
  have : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  have hd := toNat_trdeg_functionField_of_topologicalKrullDim_eq (sX := sX) hn
  obtain ⟨b, N, hN⟩ := D.exists_ordPullback_eq hX hn
  set c := (ZTensorPower.basis b 1).repr τ () with hc_def
  set c' := (ZTensorPower.basis b 1).repr τ' () with hc'_def
  have hc : c ≠ 0 := repr_ne_zero_of_ne_zero b hτ
  have hc' : c' ≠ 0 := repr_ne_zero_of_ne_zero b hτ'
  set g : X.functionField := c ^ (1 : ℤ) * c' ^ (-(1 : ℤ)) with hg_def
  have hg : g ≠ 0 := mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ hc')
  have hord' : ∀ Γ : MMP.Mori.PrimeDivisor X, D.f D.E.genericPoint ∈ Γ.support →
      X.ord g Γ.genericPoint = 0 := by
    intro Γ hΓ
    obtain ⟨NΓ, hNΓ⟩ := Γ.exists_ordForm_eq_ord_add_mul hd b
    have f1 : (Γ.ordForm τ : ℚ) = (X.ord c Γ.genericPoint : ℚ) + (1 : ℤ) * NΓ := by
      exact_mod_cast hNΓ 1 τ hτ
    have f2 : (Γ.ordForm τ' : ℚ) = (X.ord c' Γ.genericPoint : ℚ) + (1 : ℤ) * NΓ := by
      exact_mod_cast hNΓ 1 τ' hτ'
    have e : (Γ.ordForm τ : ℚ) = Γ.ordForm τ' := by exact_mod_cast hord Γ hΓ
    rw [hg_def, Scheme.ord_mul (zpow_ne_zero _ hc) (zpow_ne_zero _ hc'), ord_zpow _ hc,
      ord_zpow _ hc']
    have : (((1 : ℤ) : ℚ) * X.ord c Γ.genericPoint +
        -((1 : ℤ) : ℚ) * X.ord c' Γ.genericPoint) = 0 := by
      push_cast
      linear_combination e - f1 + f2
    exact_mod_cast this
  obtain ⟨u, hu, hug⟩ := exists_isUnit_algebraMap_stalk_eq_of_forall_ord_eq_zero _ hg hord'
  have hY0 : D.Y.ord (functionFieldMap D.f g) D.E.genericPoint = 0 := by
    rw [← hug, functionFieldMap_algebraMap_stalk]
    exact D.E.ord_algebraMap_of_isUnit (hu.map _)
  have hfc : functionFieldMap D.f c ≠ 0 := (map_ne_zero _).mpr hc
  have hfc' : functionFieldMap D.f c' ≠ 0 := (map_ne_zero _).mpr hc'
  rw [hg_def, map_mul, map_zpow₀, map_zpow₀,
    Scheme.ord_mul (zpow_ne_zero _ hfc) (zpow_ne_zero _ hfc'), ord_zpow _ hfc, ord_zpow _ hfc']
    at hY0
  have h1 : D.ordPullback τ =
      D.Y.ord (functionFieldMap D.f c) D.E.genericPoint + (1 : ℤ) * N := hN 1 τ hτ
  have h2 : D.ordPullback τ' =
      D.Y.ord (functionFieldMap D.f c') D.E.genericPoint + (1 : ℤ) * N := hN 1 τ' hτ'
  rw [h1, h2]
  push_cast at hY0 ⊢
  linarith

/-- **The bound transported along an equality of structure morphisms.** On a normal variety `W`,
if the orders of two nonzero rational `1`-canonical forms `τ₁`, `τ₂` (over equal structure
morphisms) agree along the prime divisors through `f(η_E)`, and `τ₂` has `ord_E(f^*τ₂) ≥ -1` for
all divisors over `W`, then `ord_E(f^*τ₁) ≥ -1`. -/
private theorem neg_one_le_ordPullback_of_forall {W : Scheme.{0}} [IsIntegral W]
    [IsLocallyNoetherian W] [IsNormal W] {s₁ s₂ : W ⟶ Spec (.of ℂ)} (h : s₂ = s₁)
    (hW : IsNormalVariety ℂ s₁) {n : ℕ} (hn : topologicalKrullDim W = n)
    {τ₁ : RationalPluriForms s₁ n 1} {τ₂ : RationalPluriForms s₂ n 1} (h₁ : τ₁ ≠ 0)
    (h₂ : τ₂ ≠ 0) (D : DivisorOver ℂ s₁)
    (hord : ∀ Γ : MMP.Mori.PrimeDivisor W, D.f D.E.genericPoint ∈ Γ.support →
      Γ.ordForm τ₁ = Γ.ordForm τ₂)
    (hlc : ∀ D₂ : DivisorOver ℂ s₂, -1 ≤ D₂.ordPullback τ₂) : -1 ≤ D.ordPullback τ₁ := by
  subst h
  rw [ordPullback_eq_of_forall hW hn D h₁ h₂ hord]
  exact hlc D

section Toric

variable {k : Type u} [Field k] {N : Type} [AddCommGroup N] [Module.Free ℤ N]
  [Module.Finite ℤ N] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}

private theorem free_of_isPerfPair_aux' {M : Type u} [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] : Module.Free ℤ M ∧ Module.Finite ℤ M :=
  ⟨Module.Free.of_equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm,
    Module.Finite.equiv
      (LinearEquiv.ofBijective p (LinearMap.IsPerfPair.bijective_left p)).symm⟩

private theorem isAddTorsionFree_aux' {M : Type u} [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] : IsAddTorsionFree M := by
  haveI : Module.Free ℤ M := (free_of_isPerfPair_aux' p).1
  refine ⟨fun n hn a b _ h => ?_⟩
  have : (n : ℤ) • a = (n : ℤ) • b := by simpa using h
  exact smul_right_injective M (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

/-- The function field of `X_σ` is a `k[M]`-algebra extending `k[P_σ] → k(X_σ)`. -/
private theorem exists_ringHom_functionField_aux' {M : Type u} [AddCommGroup M]
    (p : M →ₗ[ℤ] N →ₗ[ℤ] ℤ) [p.IsPerfPair] (hσ : PointedCone.IsRationalPolyhedral σ)
    (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    [IsIntegral (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N)))] :
    ∃ ε : AddMonoidAlgebra k M →+*
        (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField,
      ∀ f : supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))),
        ε (f : AddMonoidAlgebra k M) =
          ((affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).presheaf.germ ⊤
              (genericPoint (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))))
              (TopologicalSpace.Opens.mem_top _)).hom
            ((Scheme.ΓSpecIso (.of (supportedSubalgebra k
              (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))))).inv.hom f) := by
  classical
  obtain ⟨hfree, hfinite⟩ := free_of_isPerfPair_aux' p
  haveI := hfree
  haveI := hfinite
  haveI : UniqueSums M := UniqueSums.of_injective_addHom
    ((Module.Free.chooseBasis ℤ M).repr.toLinearMap.toAddMonoidHom.toAddHom)
    (Module.Free.chooseBasis ℤ M).repr.injective inferInstance
  haveI : IsDomain (AddMonoidAlgebra k M) := inferInstance
  haveI : IsDomain (supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N)))) :=
    isDomain_supportedSubalgebra _
  set R := supportedSubalgebra k (toricMonoid ℝ p (σ : Set (ℝ ⊗[ℤ] N))) with hR
  let toFF : R →+* (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField :=
    ((affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).presheaf.germ ⊤
      (genericPoint (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))))
      (TopologicalSpace.Opens.mem_top _)).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
  letI : Algebra R (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField :=
    toFF.toAlgebra
  haveI : IsFractionRing R (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField := by
    haveI : IsDomain (CommRingCat.of R) := ‹IsDomain R›
    exact AlgebraicGeometry.functionField_isFractionRing_of_affine (CommRingCat.of R)
  haveI := PointedCone.IsRationalPolyhedral.isFractionRing_supportedSubalgebra_toricMonoid p hσ
    hσs k (FractionRing (AddMonoidAlgebra k M))
  let e : FractionRing (AddMonoidAlgebra k M) ≃ₐ[R]
      (affineToricVariety k ℝ p (σ : Set (ℝ ⊗[ℤ] N))).functionField :=
    IsLocalization.algEquiv (nonZeroDivisors R) _ _
  refine ⟨(RingHomClass.toRingHom e).comp (algebraMap (AddMonoidAlgebra k M)
    (FractionRing (AddMonoidAlgebra k M))), fun f => ?_⟩
  exact e.commutes f

/-- A nonzero rational top form is nonzero as a `1`-canonical form. -/
private theorem toPluriForms_ne_zero' {X : Scheme.{u}} [IsIntegral X]
    {sX : X ⟶ Spec (.of k)} {n : ℕ} {ω : RationalTopForms sX n} (hω : ω ≠ 0) :
    ω.toPluriForms sX ≠ 0 := by
  letI := functionFieldAlgebra sX
  intro h
  apply hω
  have h' : (PiTensorProduct.tprod X.functionField
      fun _ : Fin 1 => (ω : ⋀[X.functionField]^n Ω[X.functionField⁄k])) = 0 := h
  have h'' := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1)) h'
  rwa [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero] at h''

end Toric

section Chart

private lemma etale_comp_fst {X S V W : Scheme.{u}} (f : X ⟶ S) (z : V ⟶ S) [Etale z]
    (c : W ⟶ CategoryTheory.Limits.pullback f z) [Etale c] :
    Etale (c ≫ CategoryTheory.Limits.pullback.fst f z) := by
  haveI : Etale (CategoryTheory.Limits.pullback.fst f z) :=
    MorphismProperty.of_isPullback (P := @Etale)
      (CategoryTheory.IsPullback.of_hasPullback f z).flip inferInstance
  infer_instance

private lemma isNormal_of_etale_pullback {k : Type u} [Field k] {N : Type} [AddCommGroup N]
    [Module.Free ℤ N] [Module.Finite ℤ N] {σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)}
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {S V W : Scheme.{u}}
    (f : affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (ℝ ⊗[ℤ] N)) ⟶ S) (z : V ⟶ S) [Smooth z]
    (g : W ⟶ CategoryTheory.Limits.pullback f z) [Etale g] : IsNormal W := by
  haveI : IsNormal (affineToricVariety k ℝ
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))) :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety k LinearMap.id hσ hσs
  haveI : Smooth (CategoryTheory.Limits.pullback.fst f z) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (CategoryTheory.IsPullback.of_hasPullback f z).flip ‹_›
  haveI : IsNormal (CategoryTheory.Limits.pullback f z) :=
    isNormal_of_smooth (CategoryTheory.Limits.pullback.fst f z)
  exact isNormal_of_etale g

variable (k : Type u) [Field k] {N : Type} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N]
  {n : ℕ}

/-- The morphism `X_σ → 𝔸^n` of a toroidal chart. -/
private noncomputable def chartXφ (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    affineToricVariety k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ ⟶
      𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) hmaps ≫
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

private theorem chartXφ_over (σ : Set (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
    (hmaps : Set.MapsTo (φ.baseChange ℝ) σ
      {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        (1 ⊗ₜ LinearMap.proj j)}) :
    chartXφ k σ φ hmaps ≫ 𝔸(ULift.{u} (Fin n); Spec (.of k)) ↘ Spec (.of k) =
      Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
        (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ)))) := by
  unfold chartXφ
  rw [Category.assoc, AffineSpace.homOfVector_over]
  unfold toricMorphism
  rw [← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
  simp

private theorem comp_fst_structure {Xs A V W : Scheme.{u}} {ξ : Xs ⟶ A} {z : V ⟶ A}
    (c : W ⟶ pullback ξ z) {B : Scheme.{u}} (pA : A ⟶ B) (sV : V ⟶ B) (hz : z ≫ pA = sV)
    (sσ : Xs ⟶ B) (hξ : ξ ≫ pA = sσ) :
    c ≫ pullback.fst ξ z ≫ sσ = c ≫ pullback.snd ξ z ≫ sV := by
  rw [← hξ, ← hz, ← Category.assoc (pullback.fst ξ z), pullback.condition, Category.assoc]

/-- The morphism `c` of a toroidal chart over `Spec k` is compatible with the structure morphisms:
`c ≫ pr₁ ≫ s_{X_σ} = c ≫ pr₂ ≫ q`. -/
private theorem chart_c_structure {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {DX : Divisor X} {x : X}
    (ch : ToroidalChart (𝟙 (Spec (.of k))) (0 : Divisor (Spec (.of k))) sX DX x) :
    letI := ch.addCommGroup
    ch.c ≫ pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ ch.N →ₗ[ℤ] Module.Dual ℤ ch.N)
            (ch.σ : Set (ℝ ⊗[ℤ] ch.N)))))) =
      ch.c ≫ pullback.snd _ _ ≫ ch.q ≫ 𝟙 (Spec (.of k)) := by
  letI := ch.addCommGroup
  haveI := ch.free
  haveI := ch.finite
  have hxφ := chartXφ_over k ch.σ ch.φ ch.mapsTo
  have hZA : AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
      (fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) ≫
      (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k)) = ch.q ≫ 𝟙 (Spec (.of k)) :=
    AffineSpace.homOfVector_over _ _
  let hc : ch.W ⟶ pullback (chartXφ k ch.σ ch.φ ch.mapsTo)
      (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
        (fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down)) := ch.c
  exact comp_fst_structure hc
      (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k)) (ch.q ≫ 𝟙 (Spec (.of k))) hZA _ hxφ

private theorem chart_compat {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {DX : Divisor X} {x : X}
    (ch : ToroidalChart (𝟙 (Spec (.of k))) (0 : Divisor (Spec (.of k))) sX DX x) :
    letI := ch.addCommGroup
    (ch.c ≫ pullback.fst _ _) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ ch.N →ₗ[ℤ] Module.Dual ℤ ch.N)
            (ch.σ : Set (ℝ ⊗[ℤ] ch.N)))))) =
      (ch.p ≫ pullback.fst sX ch.q) ≫ sX := by
  letI := ch.addCommGroup
  have h1 := chart_c_structure ch
  have hgs : (ch.p ≫ pullback.fst sX ch.q) ≫ sX =
      ch.p ≫ pullback.snd sX ch.q ≫ ch.q ≫ 𝟙 (Spec (.of k)) := by
    rw [Category.assoc, pullback.condition]
    simp
  have h2 : ch.c ≫ pullback.snd _ _ ≫ ch.q ≫ 𝟙 (Spec (.of k)) =
      ch.p ≫ pullback.snd sX ch.q ≫ ch.q ≫ 𝟙 (Spec (.of k)) := by
    rw [← Category.assoc, ch.c_snd, Category.assoc]
  exact (Category.assoc _ _ _).trans (h1.trans (h2.trans hgs.symm))

/-- **Toroidal embeddings are étale locally toric**, with the chart compatible with the structure
morphisms: at a closed point `x` of `X` there are a lattice `N`, a cone `σ ⊆ N_ℝ`, a normal
variety `W` and étale morphisms `g : W ⟶ X`, `c : W ⟶ X_σ` over `k` with `g w = x` and
`g⁻¹(X ∖ U) = c⁻¹(∂X_σ)`. -/
private theorem exists_etale_chart {k : Type u} [Field k] {X : Scheme.{u}}
    {sX : X ⟶ Spec (.of k)} {U : X.Opens} (hU : IsToroidalEmbedding sX U)
    {x : X} (hx : x ∈ closedPoints X) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module.Free ℤ N) (_ : Module.Finite ℤ N)
      (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)),
      PointedCone.IsRationalPolyhedral σ ∧ (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient ∧
      ∃ (W : Scheme.{u}) (w : W) (g : W ⟶ X)
        (c : W ⟶ affineToricVariety k ℝ
          (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))),
        Mori.IsNormalVariety k (g ≫ sX) ∧ Etale g ∧ Etale c ∧
        c ≫ Spec.map (CommRingCat.ofHom (algebraMap k (supportedSubalgebra k
          (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
            (σ : Set (ℝ ⊗[ℤ] N)))))) = g ≫ sX ∧ g.base w = x ∧
        g.base ⁻¹' (U : Set X)ᶜ =
          c.base ⁻¹'
            ((toricBoundary k ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ).support :
              Set _) := by
  obtain ⟨ch⟩ := hU.isToroidal x hx
  letI := ch.addCommGroup
  haveI := ch.free
  haveI := ch.finite
  have hs := ch.isSNCChart
  haveI : Etale ch.q := hs.etale
  haveI : IsEmpty (ULift.{u} (Fin ch.n)) := by
    haveI : IsEmpty {E : Mori.PrimeDivisor (Spec (.of k)) //
        E ∈ (0 : Mori.Divisor (Spec (.of k))).support ∧ sX.base x ∈ E.support} := by
      refine ⟨fun e => ?_⟩
      simpa using e.2.1
    haveI : IsEmpty (Fin ch.n) := Function.isEmpty ch.i
    infer_instance
  haveI hZe : Etale (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
      fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) := by
    haveI : Etale (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
        (fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) ≫
        (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k))) := by
      rw [AffineSpace.homOfVector_over]
      infer_instance
    exact Etale.of_comp _ (𝔸(ULift.{u} (Fin ch.n); Spec (.of k)) ↘ Spec (.of k))
  haveI hZs : Smooth (AffineSpace.homOfVector (ch.q ≫ 𝟙 (Spec (.of k)))
      fun j : ULift.{u} (Fin ch.n) ↦ ch.z j.down) := inferInstance
  haveI := ch.etale_p
  haveI := ch.etale_c
  haveI : Etale (CategoryTheory.Limits.pullback.fst sX ch.q) :=
    MorphismProperty.of_isPullback (P := @Etale)
      (CategoryTheory.IsPullback.of_hasPullback sX ch.q).flip inferInstance
  have hvar := ch.isVariety
  have hgs : (ch.p ≫ CategoryTheory.Limits.pullback.fst sX ch.q) ≫ sX =
      ch.p ≫ CategoryTheory.Limits.pullback.snd sX ch.q ≫ ch.q ≫ 𝟙 (Spec (.of k)) := by
    rw [Category.assoc, CategoryTheory.Limits.pullback.condition]
    simp
  refine ⟨ch.N, ch.addCommGroup, ch.free, ch.finite, ch.σ, ch.isRationalPolyhedral, ch.salient,
    ch.W, ch.w, ch.p ≫ CategoryTheory.Limits.pullback.fst sX ch.q,
    ch.c ≫ CategoryTheory.Limits.pullback.fst _ _, ⟨?_, ?_⟩, inferInstance, ?_, ?_, ch.fst_apply,
    ?_⟩
  · rw [hgs]; exact hvar
  · exact isNormal_of_etale_pullback ch.isRationalPolyhedral ch.salient _ _ ch.c
  · exact etale_comp_fst _ _ ch.c
  · exact chart_compat ch
  · have e : ((Mori.boundaryDivisor U).supp : Set X) = (U : Set X)ᶜ := by
      rw [hU.supp_boundaryDivisor]; rfl
    exact (congrArg (fun S => (ch.p ≫ CategoryTheory.Limits.pullback.fst sX ch.q).base ⁻¹' S)
      e).symm.trans ch.preimage_supp

end Chart

end Helpers

/-- **Orders of local generators of `K_X + D_U`.** Let `U ⊆ X` be a toroidal embedding in a
normal complex variety `X` of dimension `n`, with boundary `D_U`, and `U' ⊆ X` open. If `τ` is a
nonzero rational `1`-canonical form on `X` with `ord_Γ(τ) = -coeff_Γ(D_U)` for every prime divisor
`Γ` of `X` meeting `U'`, then `ord_E(f^*τ) ≥ -1` for every divisor `(Y, f, E)` over `X` with `f`
proper and `f(η_E) ∈ U'`. -/
@[mmp "lem_tsr_sing_toroidal_form_bound"]
public theorem IsToroidalEmbedding.neg_one_le_ordPullback_of_ordForm_eq {X : Scheme.{0}}
    [IsIntegral X] [IsLocallyNoetherian X] {sX : X ⟶ Spec (.of ℂ)}
    (hX : IsNormalVariety ℂ sX) {n : ℕ} (hn : topologicalKrullDim X = n) {U : X.Opens}
    (hU : IsToroidalEmbedding sX U) (U' : X.Opens) {τ : RationalPluriForms sX n 1} (hτ : τ ≠ 0)
    (hτU : ∀ Γ : Mori.PrimeDivisor X, Γ.genericPoint ∈ U' →
      Γ.ordForm τ = -(boundaryDivisor U).coeff Γ)
    (D : DivisorOver ℂ sX) [IsProper D.f] (hD : D.f D.E.genericPoint ∈ U') :
    -1 ≤ D.ordPullback τ := by
  classical
  haveI hXv : Mori.IsVariety ℂ sX := hX.1
  haveI : LocallyOfFiniteType sX := hX.1.toLocallyOfFiniteType
  haveI : IsNormal X := hX.2
  obtain ⟨x, hxcl, hxU, hxclosed⟩ : ∃ x ∈ closure ({D.f D.E.genericPoint} : Set X), x ∈ U' ∧
      IsClosed ({x} : Set X) := by
    haveI : LocallyOfFiniteType (U'.ι ≫ sX) := inferInstance
    obtain ⟨y, hy, hyc⟩ := (closedPoints_of_locallyOfFiniteType_field ℂ).2.1 (U'.ι ≫ sX)
      (U'.ι ⁻¹' closure ({D.f D.E.genericPoint} : Set X))
      (isClosed_closure.preimage U'.ι.continuous) ⟨⟨_, hD⟩, subset_closure rfl⟩
    exact ⟨U'.ι y, hy, y.2,
      (closedPoints_of_locallyOfFiniteType_field ℂ).2.2 (U'.ι ≫ sX) sX U'.ι rfl y hyc⟩
  obtain ⟨N, _, _, _, σ, hrp, hsal, W, w, g, c, hWnv, hg, hc, hcomm, hwx, hbdry⟩ :=
    exists_etale_chart hU hxclosed
  haveI := hg
  haveI := hc
  obtain ⟨hvar, hWnorm⟩ := hWnv
  haveI := hvar.toIsIntegral
  haveI := hvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sX)
  haveI := hWnorm
  haveI : IsAddTorsionFree (Module.Dual ℤ N) :=
    isAddTorsionFree_aux' (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
  let Y := affineToricVariety ℂ ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
    (σ : Set (TensorProduct ℤ ℝ N))
  let sY : Y ⟶ Spec (.of ℂ) := Spec.map (CommRingCat.ofHom (algebraMap ℂ (supportedSubalgebra ℂ
    (toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (σ : Set (TensorProduct ℤ ℝ N))))))
  have hYvar : Mori.IsVariety ℂ sY := isVariety_affineToricVariety LinearMap.id hrp
  haveI : IsIntegral Y := hYvar.toIsIntegral
  haveI : LocallyOfFiniteType sY := hYvar.toLocallyOfFiniteType
  haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian sY
  haveI : IsNormal Y :=
    PointedCone.IsRationalPolyhedral.isNormal_affineToricVariety ℂ LinearMap.id hrp hsal
  have hdY : topologicalKrullDim Y = (Module.finrank ℤ N : WithBot ℕ∞) :=
    PointedCone.IsRationalPolyhedral.topologicalKrullDim_affineToricVariety ℂ LinearMap.id hrp hsal
  have hdW : topologicalKrullDim W = n := by
    rw [(isDominant_and_topologicalKrullDim_eq_of_etale sX g).2, hn]
  have hnY : topologicalKrullDim Y = n := by
    rw [← hdW, (isDominant_and_topologicalKrullDim_eq_of_etale sY c).2]
  have hfin : Module.finrank ℤ N = n := by
    have := hdY.symm.trans hnY
    exact_mod_cast this
  obtain ⟨φ, hφ⟩ := exists_ringHom_functionField_aux' (k := ℂ) (σ := σ)
    (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hrp hsal
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ N) = n :=
    (Module.finrank_eq_card_chooseBasisIndex ℤ N).symm.trans hfin
  let b : Module.Basis (Fin n) ℤ (Module.Dual ℤ N) :=
    (Module.Free.chooseBasis ℤ N).dualBasis.reindex (Fintype.equivFinOfCardEq hcard)
  letI := Mori.functionFieldAlgebra sY
  letI := φ.toAlgebra
  have hθK : (logForm ℂ Y.functionField ⇑b : Mori.RationalTopForms sY n) ≠ 0 := by
    obtain ⟨D₀, hD₀, -⟩ := PointedCone.IsRationalPolyhedral.isCanonicalDivisor_neg_sum_toricDivisor
      (k := ℂ) (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hrp hsal
    exact (PointedCone.IsRationalPolyhedral.hasDivisor_logForm
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hrp hsal (fun f => hφ f) b D₀ hD₀).1
  have hθ := toPluriForms_ne_zero' hθK
  haveI hdg : IsDominant g := (isDominant_and_topologicalKrullDim_eq_of_etale sX g).1
  haveI hdc : IsDominant c := (isDominant_and_topologicalKrullDim_eq_of_etale sY c).1
  have h1 : pullbackRationalPluriForms sX g τ ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_etale sX g hn hτ
  have h2 : pullbackRationalPluriForms sY c
      (Mori.RationalTopForms.toPluriForms sY (logForm ℂ Y.functionField ⇑b)) ≠ 0 :=
    pullbackRationalPluriForms_ne_zero_of_etale sY c hnY hθ
  have hxc : x ∈ (D.center : Set X) := by
    rw [D.center_eq_closure_genericPoint]; exact hxcl
  obtain ⟨D', hD'p, hD'g, hD'ord⟩ := DivisorOver.exists_lift_ordForm_pullback_eq_of_etale
    (sX := sX) g hn D ⟨x, hxc, w, hwx⟩
  have hordeq : D'.ordPullback (pullbackRationalPluriForms sX g τ) = D.ordPullback τ :=
    hD'ord 1 τ
  rw [← hordeq]
  have hWv : IsNormalVariety ℂ (g ≫ sX) := ⟨hvar, hWnorm⟩
  refine neg_one_le_ordPullback_of_forall (s₂ := c ≫ sY) hcomm hWv hdW h1 h2 D' ?_ ?_
  · intro Γ' hΓ'
    obtain ⟨Γ, hΓ⟩ := MMP.Etale.exists_primeDivisor_genericPoint_eq g Γ'
    obtain ⟨Γ'', hΓ''⟩ := MMP.Etale.exists_primeDivisor_genericPoint_eq c Γ'
    have hspec : Γ'.genericPoint ⤳ D'.f D'.E.genericPoint := by
      rw [AlgebraicGeometry.PrimeDivisor.support_eq_closure] at hΓ'
      exact specializes_iff_mem_closure.mpr hΓ'
    have hΓU : Γ.genericPoint ∈ U' := by
      rw [hΓ]
      refine U'.isOpen.stableUnderGeneralization (hspec.map g.continuous) ?_
      rw [hD'g]; exact hD
    have e1 := Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale sX g hn τ hΓ.symm
    have e2 := Mori.PrimeDivisor.ordForm_pullbackRationalPluriForms_of_etale sY c hnY
      (Mori.RationalTopForms.toPluriForms sY (logForm ℂ Y.functionField ⇑b)) hΓ''.symm
    have e3 := hU.boundaryDivisor_apply_eq_neg_ordForm_logForm
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hrp hsal φ hφ b g c hbdry Γ' Γ Γ''
      hΓ.symm hΓ''.symm
    rw [e1, e2, hτU Γ hΓU]
    change -(boundaryDivisor U) Γ = _
    rw [e3, neg_neg]
  · intro D₂
    exact PointedCone.IsRationalPolyhedral.neg_one_le_ordPullback_logForm_of_etale
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) hrp hsal φ hφ b c (hcomm ▸ hWv) D₂

end MMP
