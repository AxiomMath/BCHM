module
public import Mathlib
public import MMP.Attr
public import MMP.AlgebraicGeometry.Toroidal.WeaklySemistable.Defs
public import MMP.RingTheory.LocalRing.FlatLocalFaithfullyFlat
public import MMP.AlgebraicGeometry.Toric.WeaklySemistable.ClosedFibresReduced
public import MMP.Analysis.Convex.RationalCone.Gordan
public import MMP.AlgebraicGeometry.Morphisms.Etale.OverField

/-!
# Closed fibres of weakly semistable morphisms are reduced

Let `f : X → B` be weakly semistable over `(B, D_B)` (`IsWeaklySemistable`) and `b ∈ B` a
closed point. Then the fibre `X_b = X ×_B Spec κ(b)` is a reduced scheme.

Every point of `X_b` specialises to a closed point `x` of `X_b`, which is a closed point of `X`, so
it suffices to show that the local ring of `X_b` at `x` is reduced. A toroidal chart of `f` at `x`
with weakly semistable cone `(σ, φ)` gives an étale `g : W → X` hitting `x`; the fibre `W_b` is a
disjoint union of fibres `W_v` over the points `v` of the étale fibre `q⁻¹(b)` of the snc chart,
each étale over a fibre `X_φ⁻¹(z(v))` of the toric morphism, which is reduced. Hence `W_b` is
reduced, and the flat local homomorphism `𝒪_{X_b, x} → 𝒪_{W_b, w}` is injective.

## Main results

* `IsWeaklySemistable.isReduced_fiber`: the fibre of a weakly semistable morphism over a
  closed point of the base is reduced.

## Implementation notes

* The fibre `X ×_B Spec κ(b)` is Mathlib's `AlgebraicGeometry.Scheme.Hom.fiber`.
* Abramovich and Karu work over `ℂ`, so that `κ(b) = ℂ` and the points of `q⁻¹(b)` have residue
  field `ℂ`. The statement is made over an arbitrary field `k`: a point `v` of `q⁻¹(b)` has a
  residue field `κ(v)`, and the fibre of `X_σ ×_{𝔸^n} V → V` over `v` is the spectrum of
  `κ(v)[P_σ] / (χ^{φ^* e_j^*} - z_j(v))`, which is reduced over any field.
* Their standing assumption that `X` is a normal variety is weakened to `X` being locally of
  finite type over `k`, which makes `X_b` a Jacobson scheme; this is all the reduction to closed
  points uses. The hypothesis that `(B, D_B)` be an snc pair is not needed:
  what the proof uses about `B` is part of the snc chart carried by each toroidal chart.
* The fibre of the toric morphism over a point `a ∈ K^n` is the spectrum of the tensor product
  `k[P_σ] ⊗_{k[t_1, …, t_n]} K`, which is identified with `K[P_σ] / (χ^{φ^* e_j^*} - a_j)`.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace ReducedFibres

/-! ### Semigroup algebras of a submonoid -/

section Supp

variable {K : Type*} [CommRing K] {M : Type*} [AddCommMonoid M] (Pm : AddSubmonoid M)

private lemma mapDomain_mem (x : AddMonoidAlgebra K Pm) :
    AddMonoidAlgebra.mapDomainAlgHom K K Pm.subtype x ∈ supportedSubalgebra K Pm := by
  classical
  show _ ∈ AddMonoidAlgebra.supported K K (Pm : Set M)
  rw [AddMonoidAlgebra.mem_supported, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.coeff_mapDomain]
  intro m hm
  have := Finsupp.mapDomain_support (f := Pm.subtype) (s := x.coeff) (Finset.mem_coe.1 hm)
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 this
  exact a.2

/-- The monoid algebra of `Pm` maps into `K[Pm] ⊆ K[M]`. -/
private noncomputable def toSupp : AddMonoidAlgebra K Pm →ₐ[K] supportedSubalgebra K Pm :=
  (AddMonoidAlgebra.mapDomainAlgHom K K Pm.subtype).codRestrict _ (mapDomain_mem Pm)

private lemma toSupp_bijective : Function.Bijective (toSupp (K := K) Pm) := by
  classical
  constructor
  · intro x y h
    have h' := congrArg Subtype.val h
    exact AddMonoidAlgebra.mapDomain_injective Pm.subtype_injective h'
  · intro y
    have hy : (y : AddMonoidAlgebra K M) ∈ AddMonoidAlgebra.supported K K (Pm : Set M) := y.2
    rw [AddMonoidAlgebra.mem_supported] at hy
    refine ⟨AddMonoidAlgebra.comapDomain Pm.subtype Pm.subtype_injective
      (y : AddMonoidAlgebra K M), ?_⟩
    apply Subtype.ext
    show AddMonoidAlgebra.mapDomain Pm.subtype _ = _
    exact AddMonoidAlgebra.mapDomain_comapDomain (by
      intro m hm
      exact ⟨⟨m, hy hm⟩, rfl⟩) Pm.subtype_injective

private lemma toSupp_single (m : Pm) :
    ((toSupp Pm (AddMonoidAlgebra.single m (1 : K)) : supportedSubalgebra K Pm) :
      AddMonoidAlgebra K M) = AddMonoidAlgebra.single (m : M) 1 := by
  show AddMonoidAlgebra.mapDomain _ _ = _
  exact AddMonoidAlgebra.mapDomain_single

private lemma toSupp_zero_single (a : K) :
    toSupp Pm (AddMonoidAlgebra.single 0 a) = algebraMap K (supportedSubalgebra K Pm) a := by
  have : (AddMonoidAlgebra.single (0 : Pm) a : AddMonoidAlgebra K Pm) =
      algebraMap K (AddMonoidAlgebra K Pm) a := by
    rfl
  rw [this, AlgHom.commutes]

variable {T : Type*} [CommRing T]

private lemma ringHom_ext_supp (f g : supportedSubalgebra K Pm →+* T)
    (h0 : ∀ a : K, f (algebraMap K _ a) = g (algebraMap K _ a))
    (h1 : ∀ m : Pm, f (toSupp Pm (AddMonoidAlgebra.single m 1)) =
      g (toSupp Pm (AddMonoidAlgebra.single m 1))) : f = g := by
  have hs : Function.Surjective (toSupp (K := K) Pm).toRingHom := (toSupp_bijective Pm).2
  refine (RingHom.cancel_right hs).1 ?_
  refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) (fun m => ?_)
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [toSupp_zero_single]
    exact h0 a
  · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact h1 m

/-- The ring homomorphism `K[Pm] ⊆ K[M] → T` determined by `K → T` and `χ^m ↦ e m`. -/
private noncomputable def liftSupp (fK : K →+* T) (e : Multiplicative Pm →* T) :
    supportedSubalgebra K Pm →+* T :=
  (AddMonoidAlgebra.liftNCRingHom fK e (fun _ _ => Commute.all _ _)).comp
    (AlgEquiv.ofBijective (toSupp Pm) (toSupp_bijective Pm)).symm.toRingEquiv.toRingHom

private lemma liftSupp_algebraMap (fK : K →+* T) (e : Multiplicative Pm →* T) (a : K) :
    liftSupp Pm fK e (algebraMap K _ a) = fK a := by
  have : (AlgEquiv.ofBijective (toSupp Pm) (toSupp_bijective Pm)).symm
      (algebraMap K (supportedSubalgebra K Pm) a) = algebraMap K _ a := AlgEquiv.commutes _ a
  simp only [liftSupp, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, this]
  show AddMonoidAlgebra.liftNCRingHom fK e _ (AddMonoidAlgebra.single 0 a) = _
  simp [AddMonoidAlgebra.liftNCRingHom_single]

private lemma liftSupp_toSupp_single (fK : K →+* T) (e : Multiplicative Pm →* T) (m : Pm) :
    liftSupp Pm fK e (toSupp Pm (AddMonoidAlgebra.single m 1)) = e (Multiplicative.ofAdd m) := by
  have : (AlgEquiv.ofBijective (toSupp Pm) (toSupp_bijective Pm)).symm
      (toSupp Pm (AddMonoidAlgebra.single m (1 : K))) = AddMonoidAlgebra.single m (1 : K) :=
    (AlgEquiv.symm_apply_eq _).2 rfl
  simp only [liftSupp, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, this]
  simp [AddMonoidAlgebra.liftNCRingHom_single]

private lemma isNoetherianRing_quotient_supp {K : Type*} [Field K] {M : Type*} [AddCommGroup M]
    (Pm : AddSubmonoid M) (hfg : Pm.FG) (J : Ideal (supportedSubalgebra K Pm)) :
    IsNoetherianRing (supportedSubalgebra K Pm ⧸ J) := by
  haveI : AddMonoid.FG Pm := (AddMonoid.fg_iff_addSubmonoid_fg Pm).2 hfg
  haveI : Algebra.FiniteType K (AddMonoidAlgebra K Pm) := AddMonoidAlgebra.finiteType_of_fg K Pm
  haveI : Algebra.FiniteType K (supportedSubalgebra K Pm) :=
    Algebra.FiniteType.of_surjective (toSupp (K := K) Pm) (toSupp_bijective Pm).2
  haveI : Algebra.FiniteType K (supportedSubalgebra K Pm ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K J) Ideal.Quotient.mk_surjective
  exact Algebra.FiniteType.isNoetherianRing K _

end Supp

/-! ### The coordinate ring of a fibre of a toric morphism -/

section Tensor

variable {k K M ι : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup M]
  (Pm : AddSubmonoid M) (μ : ι → M) (a : ι → K)

/-- The ideal of the fibre `K[P_σ] / (χ^{μ j} - a j)`. -/
private noncomputable abbrev fibIdeal : Ideal (supportedSubalgebra K Pm) :=
  Ideal.span {x : supportedSubalgebra K Pm | ∃ j, (x : AddMonoidAlgebra K M) =
    AddMonoidAlgebra.of' K M (μ j) - algebraMap K (AddMonoidAlgebra K M) (a j)}

/-- `k[P] → K[P]/I`, `χ^m ↦ [χ^m]`. -/
private noncomputable def fRhom :
    supportedSubalgebra k Pm →+* (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a) :=
  liftSupp (K := k) Pm ((algebraMap K _).comp (algebraMap k K))
    ((Ideal.Quotient.mk (fibIdeal Pm μ a)).toMonoidHom.comp
      ((toSupp (K := K) Pm).toMonoidHom.comp (AddMonoidAlgebra.of K Pm)))

private lemma fRhom_alg (c : k) : fRhom (k := k) Pm μ a (algebraMap k _ c) =
    algebraMap K (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a) (algebraMap k K c) :=
  liftSupp_algebraMap Pm _ _ c

private lemma fRhom_single (m : Pm) :
    fRhom (k := k) Pm μ a (toSupp Pm (AddMonoidAlgebra.single m 1)) =
    Ideal.Quotient.mk (fibIdeal Pm μ a) (toSupp Pm (AddMonoidAlgebra.single m 1)) := by
  unfold fRhom
  rw [liftSupp_toSupp_single]; rfl

section A

variable [Algebra (MvPolynomial ι k) (supportedSubalgebra k Pm)] [Algebra (MvPolynomial ι k) K]

/-- `K[P] → k[P] ⊗_A K`, `χ^m ↦ χ^m ⊗ 1`. -/
private noncomputable def psiAux :
    supportedSubalgebra K Pm →+* supportedSubalgebra k Pm ⊗[MvPolynomial ι k] K :=
  liftSupp (K := K) Pm
    (Algebra.TensorProduct.includeRight : K →ₐ[MvPolynomial ι k] _ ⊗[MvPolynomial ι k] K).toRingHom
    ((Algebra.TensorProduct.includeLeftRingHom :
      supportedSubalgebra k Pm →+* supportedSubalgebra k Pm ⊗[MvPolynomial ι k] K).toMonoidHom.comp
      ((toSupp (K := k) Pm).toMonoidHom.comp (AddMonoidAlgebra.of k Pm)))

private lemma psiAux_alg (c : K) : psiAux (k := k) (ι := ι) Pm (algebraMap K _ c) =
    (1 : supportedSubalgebra k Pm) ⊗ₜ[MvPolynomial ι k] c := by
  unfold psiAux
  rw [liftSupp_algebraMap]; rfl

private lemma psiAux_single (m : Pm) : psiAux (k := k) (K := K) (ι := ι) Pm
    (toSupp Pm (AddMonoidAlgebra.single m 1)) =
    toSupp Pm (AddMonoidAlgebra.single m (1 : k)) ⊗ₜ[MvPolynomial ι k] (1 : K) := by
  unfold psiAux
  rw [liftSupp_toSupp_single]; rfl

variable [IsScalarTower k (MvPolynomial ι k) (supportedSubalgebra k Pm)]
  [IsScalarTower k (MvPolynomial ι k) K]

private lemma tmul_algebraMap_X (hμ : ∀ j, μ j ∈ Pm)
    (h₁ : ∀ j, ((algebraMap (MvPolynomial ι k) (supportedSubalgebra k Pm) (MvPolynomial.X j) :
      supportedSubalgebra k Pm) : AddMonoidAlgebra k M) = AddMonoidAlgebra.single (μ j) 1)
    (j : ι) : algebraMap (MvPolynomial ι k) (supportedSubalgebra k Pm) (MvPolynomial.X j) =
      toSupp Pm (AddMonoidAlgebra.single (⟨μ j, hμ j⟩ : Pm) (1 : k)) := by
  apply Subtype.ext
  rw [h₁, toSupp_single]

private lemma psiAux_ker (hμ : ∀ j, μ j ∈ Pm)
    (h₁ : ∀ j, ((algebraMap (MvPolynomial ι k) (supportedSubalgebra k Pm) (MvPolynomial.X j) :
      supportedSubalgebra k Pm) : AddMonoidAlgebra k M) = AddMonoidAlgebra.single (μ j) 1)
    (h₂ : ∀ j, algebraMap (MvPolynomial ι k) K (MvPolynomial.X j) = a j) :
    ∀ x ∈ fibIdeal Pm μ a, psiAux (k := k) (ι := ι) Pm x = 0 := by
  intro x hx
  have : fibIdeal Pm μ a ≤ RingHom.ker (psiAux (k := k) (ι := ι) Pm) := by
    refine Ideal.span_le.2 ?_
    rintro x ⟨j, hj⟩
    have hx : x = toSupp Pm (AddMonoidAlgebra.single (⟨μ j, hμ j⟩ : Pm) (1 : K)) -
        algebraMap K _ (a j) := by
      apply Subtype.ext
      rw [hj, Subalgebra.coe_sub, toSupp_single]
      rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, hx, map_sub, psiAux_single, psiAux_alg,
      ← tmul_algebraMap_X Pm μ hμ h₁, Algebra.TensorProduct.tmul_one_eq_one_tmul, h₂, sub_self]
  exact this hx

/-- A tensor-product-valued ring homomorphism `Φ : k[P] ⊗_A K → K[P]/I`. -/
private lemma exists_phi (hμ : ∀ j, μ j ∈ Pm)
    (h₁ : ∀ j, ((algebraMap (MvPolynomial ι k) (supportedSubalgebra k Pm) (MvPolynomial.X j) :
      supportedSubalgebra k Pm) : AddMonoidAlgebra k M) = AddMonoidAlgebra.single (μ j) 1)
    (h₂ : ∀ j, algebraMap (MvPolynomial ι k) K (MvPolynomial.X j) = a j) :
    ∃ Φ : supportedSubalgebra k Pm ⊗[MvPolynomial ι k] K →+*
        (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a),
      ∀ (r : supportedSubalgebra k Pm) (c : K),
        Φ (r ⊗ₜ[MvPolynomial ι k] c) =
          fRhom (k := k) Pm μ a r * algebraMap K (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a) c := by
  classical
  letI : Algebra (MvPolynomial ι k) (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a) :=
    ((algebraMap K (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a)).comp
      (algebraMap (MvPolynomial ι k) K)).toAlgebra
  have e1 : ∀ c : k, algebraMap (MvPolynomial ι k) (supportedSubalgebra k Pm)
      (MvPolynomial.C c) = algebraMap k _ c := fun c => by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have e2 : ∀ c : k, algebraMap (MvPolynomial ι k) K (MvPolynomial.C c) = algebraMap k K c :=
    fun c => by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hcomm : ∀ p : MvPolynomial ι k, fRhom (k := k) Pm μ a (algebraMap _ _ p) =
      algebraMap (MvPolynomial ι k) (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a) p := by
    intro p
    have : (fRhom (k := k) Pm μ a).comp
        (algebraMap (MvPolynomial ι k) (supportedSubalgebra k Pm)) =
        algebraMap (MvPolynomial ι k) (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a) := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) (fun j => ?_)
      · simp only [RingHom.comp_apply]
        rw [e1, fRhom_alg]
        show _ = algebraMap K _ (algebraMap (MvPolynomial ι k) K _)
        rw [e2]
      · simp only [RingHom.comp_apply]
        rw [tmul_algebraMap_X Pm μ hμ h₁, fRhom_single]
        show _ = algebraMap K _ (algebraMap (MvPolynomial ι k) K _)
        rw [h₂]
        show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ (algebraMap K _ (a j))
        refine Ideal.Quotient.eq.2 (Ideal.subset_span ⟨j, ?_⟩)
        rw [Subalgebra.coe_sub, toSupp_single]
        rfl
    exact DFunLike.congr_fun this p
  let fA : supportedSubalgebra k Pm →ₐ[MvPolynomial ι k]
      (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a) :=
    { fRhom (k := k) Pm μ a with commutes' := hcomm }
  let gA : K →ₐ[MvPolynomial ι k] (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a) :=
    { algebraMap K (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a) with commutes' := fun p => rfl }
  exact ⟨(Algebra.TensorProduct.productMap fA gA).toRingHom, fun r c =>
    Algebra.TensorProduct.productMap_apply_tmul fA gA r c⟩

/-- `k[P_σ] ⊗_{k[t]} K ≃ K[P_σ] / (χ^{μ j} - a j)`. -/
private theorem exists_ringEquiv_tensor (hμ : ∀ j, μ j ∈ Pm)
    (h₁ : ∀ j, ((algebraMap (MvPolynomial ι k) (supportedSubalgebra k Pm) (MvPolynomial.X j) :
      supportedSubalgebra k Pm) : AddMonoidAlgebra k M) = AddMonoidAlgebra.single (μ j) 1)
    (h₂ : ∀ j, algebraMap (MvPolynomial ι k) K (MvPolynomial.X j) = a j) :
    Nonempty (supportedSubalgebra k Pm ⊗[MvPolynomial ι k] K ≃+*
      (supportedSubalgebra K Pm ⧸ fibIdeal Pm μ a)) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_phi Pm μ a hμ h₁ h₂
  let Ψ := Ideal.Quotient.lift (fibIdeal Pm μ a) (psiAux (k := k) (ι := ι) Pm)
    (psiAux_ker Pm μ a hμ h₁ h₂)
  have Ψ_mk : ∀ y, Ψ (Ideal.Quotient.mk (fibIdeal Pm μ a) y) = psiAux (k := k) (ι := ι) Pm y :=
    fun y => Ideal.Quotient.lift_mk _ _ _
  have e1 : ∀ c : k, algebraMap (MvPolynomial ι k) (supportedSubalgebra k Pm)
      (MvPolynomial.C c) = algebraMap k _ c := fun c => by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have e2 : ∀ c : k, algebraMap (MvPolynomial ι k) K (MvPolynomial.C c) = algebraMap k K c :=
    fun c => by
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have P2 : ∀ c : K, Ψ (algebraMap K _ c) =
      (1 : supportedSubalgebra k Pm) ⊗ₜ[MvPolynomial ι k] c :=
    fun c => by
    show Ψ (Ideal.Quotient.mk _ (algebraMap K _ c)) = _
    rw [Ψ_mk, psiAux_alg]
  have P1 : ∀ r : supportedSubalgebra k Pm,
      Ψ (fRhom (k := k) Pm μ a r) = r ⊗ₜ[MvPolynomial ι k] (1 : K) := by
    intro r
    have : Ψ.comp (fRhom (k := k) Pm μ a) = Algebra.TensorProduct.includeLeftRingHom := by
      refine ringHom_ext_supp (K := k) Pm _ _ (fun c => ?_) (fun m => ?_)
      · simp only [RingHom.comp_apply]
        rw [fRhom_alg]
        show Ψ (Ideal.Quotient.mk _ (algebraMap K _ _)) = _
        rw [Ψ_mk, psiAux_alg, ← e2, ← Algebra.TensorProduct.tmul_one_eq_one_tmul, e1]
        rfl
      · simp only [RingHom.comp_apply]
        rw [fRhom_single, Ψ_mk, psiAux_single]
        rfl
    exact DFunLike.congr_fun this r
  have hl : ∀ s, Ψ (Φ s) = s := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul r c =>
      rw [hΦ, map_mul, P1, P2, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [RingHom.map_add, RingHom.map_add, hx, hy]
  have hr : ∀ q, Φ (Ψ q) = q := by
    intro q
    have : (Φ.comp Ψ).comp (Ideal.Quotient.mk (fibIdeal Pm μ a)) =
        (RingHom.id _).comp (Ideal.Quotient.mk (fibIdeal Pm μ a)) := by
      refine ringHom_ext_supp (K := K) Pm _ _ (fun c => ?_) (fun m => ?_)
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [Ψ_mk, psiAux_alg, hΦ, map_one, one_mul]
        rfl
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [Ψ_mk, psiAux_single, hΦ, map_one, mul_one]
        exact fRhom_single Pm μ a m
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact DFunLike.congr_fun this y
  exact ⟨RingEquiv.ofBijective Φ
    ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩⟩

end A

end Tensor

/-! ### Fibre products over affine space -/

private theorem isPullback_comp_iso {C : Type*} [Category C] {P X Y Z W : C} {fst : P ⟶ X}
    {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (e : Z ⟶ W) [IsIso e]
    (h : IsPullback fst snd f g) : IsPullback fst snd (f ≫ e) (g ≫ e) := by
  have h2 : IsPullback g (𝟙 Y) e (g ≫ e) := IsPullback.of_vert_isIso ⟨by simp⟩
  simpa using h.paste_vert h2

/-- The morphism `Spec R' → 𝔸^ι` with coordinates `r`. -/
private noncomputable abbrev coordHom {k : Type u} [Field k] {ι : Type u} {R' : Type u}
    [CommRing R'] [Algebra k R'] (r : ι → R') : Spec (.of R') ⟶ 𝔸(ι; Spec (.of k)) :=
  AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (algebraMap k R')))
    (fun j => (Scheme.ΓSpecIso (.of R')).inv (r j))

private theorem coordHom_eq {k : Type u} [Field k] {ι : Type u} {R' : Type u} [CommRing R']
    [Algebra k R'] (r : ι → R') :
    coordHom (k := k) r =
      Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (R := k) r).toRingHom) ≫
      (AffineSpace.SpecIso ι (.of k)).inv := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, AffineSpace.SpecIso_inv_over, AffineSpace.homOfVector_over,
      ← Spec.map_comp]
    congr 1
    ext c
    simp
  · intro i
    rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.SpecIso_inv_appTop_coord]
    have := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.aeval (R := k) r).toRingHom))
      (MvPolynomial.X i)
    have h2 : (ConcreteCategory.hom (CommRingCat.ofHom (MvPolynomial.aeval (R := k) r).toRingHom ≫
        (Scheme.ΓSpecIso (.of R')).inv)) (MvPolynomial.X i) =
        (Scheme.ΓSpecIso (.of R')).inv (r i) := by
      show (Scheme.ΓSpecIso (.of R')).inv ((MvPolynomial.aeval (R := k) r) (MvPolynomial.X i)) = _
      rw [MvPolynomial.aeval_X]
    exact h2.symm.trans this

private theorem isPullback_coordHom {k : Type u} [Field k] {ι : Type u} {R' K : Type u}
    [CommRing R'] [CommRing K] [Algebra k R'] [Algebra k K] (r : ι → R') (a : ι → K) :
    letI : Algebra (MvPolynomial ι k) R' := (MvPolynomial.aeval (R := k) r).toRingHom.toAlgebra
    letI : Algebra (MvPolynomial ι k) K := (MvPolynomial.aeval (R := k) a).toRingHom.toAlgebra
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom (R := MvPolynomial ι k) (A := R') (B := K))))
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := MvPolynomial ι k) (A := R') (B := K)).toRingHom))
      (coordHom (k := k) r) (coordHom (k := k) a) := by
  letI : Algebra (MvPolynomial ι k) R' := (MvPolynomial.aeval (R := k) r).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial ι k) K := (MvPolynomial.aeval (R := k) a).toRingHom.toAlgebra
  rw [coordHom_eq, coordHom_eq]
  exact isPullback_comp_iso _
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct (MvPolynomial ι k) R' K))

private theorem isReduced_isLocallyNoetherian_of_isPullback {k : Type u} [Field k] {ι : Type u}
    {R' K : Type u} [CommRing R'] [CommRing K] [Algebra k R'] [Algebra k K] (r : ι → R')
    (a : ι → K)
    (hred : letI : Algebra (MvPolynomial ι k) R' :=
      (MvPolynomial.aeval (R := k) r).toRingHom.toAlgebra
      letI : Algebra (MvPolynomial ι k) K := (MvPolynomial.aeval (R := k) a).toRingHom.toAlgebra
      _root_.IsReduced (R' ⊗[MvPolynomial ι k] K))
    (hnoeth : letI : Algebra (MvPolynomial ι k) R' :=
      (MvPolynomial.aeval (R := k) r).toRingHom.toAlgebra
      letI : Algebra (MvPolynomial ι k) K := (MvPolynomial.aeval (R := k) a).toRingHom.toAlgebra
      IsNoetherianRing (R' ⊗[MvPolynomial ι k] K))
    {Z : Scheme.{u}} (p1 : Z ⟶ Spec (.of R')) (p2 : Z ⟶ Spec (.of K))
    (h : IsPullback p1 p2 (coordHom (k := k) r) (coordHom (k := k) a)) :
    IsReduced Z ∧ IsLocallyNoetherian Z := by
  letI : Algebra (MvPolynomial ι k) R' := (MvPolynomial.aeval (R := k) r).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial ι k) K := (MvPolynomial.aeval (R := k) a).toRingHom.toAlgebra
  let e := IsPullback.isoIsPullback (Spec (.of R')) (Spec (.of K)) h
    (isPullback_coordHom (k := k) r a)
  haveI : IsReduced (Spec (.of (R' ⊗[MvPolynomial ι k] K))) := inferInstance
  haveI : IsLocallyNoetherian (Spec (.of (R' ⊗[MvPolynomial ι k] K))) := inferInstance
  exact ⟨isReduced_of_isOpenImmersion e.hom, isLocallyNoetherian_of_isOpenImmersion e.hom⟩

/-! ### The toric morphism of a toroidal chart -/

section Chart

/-- The orthant `ℝ^n_{≥0}`. -/
private abbrev orthSet (n : ℕ) : Set (ℝ ⊗[ℤ] (Fin n → ℤ)) :=
  {u | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
      (1 ⊗ₜ LinearMap.proj j)}

/-- The coordinate ring of the orthant. -/
private abbrev orthRing (k : Type u) [Field k] (n : ℕ) : Type u :=
  supportedSubalgebra k (toricMonoid ℝ
    (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)) (orthSet n))

variable {k : Type u} [Field k] {n : ℕ} {N : Type} [AddCommGroup N] [Module.Free ℤ N]
  [Module.Finite ℤ N] (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) (φ : N →ₗ[ℤ] (Fin n → ℤ))
  (mapsTo : Set.MapsTo (φ.baseChange ℝ) (σ : Set (ℝ ⊗[ℤ] N)) (orthSet n))

/-- The monoid `P_σ`. -/
private noncomputable abbrev coneMonoid (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) :
    AddSubmonoid (Module.Dual ℤ N) :=
  toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) (σ : Set (ℝ ⊗[ℤ] N))

/-- The coordinate ring of `X_σ`. -/
private abbrev coneRing (k : Type u) [Field k] (σ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] N)) : Type u :=
  supportedSubalgebra k (coneMonoid σ)

private noncomputable abbrev chiOrth (j : Fin n) : orthRing k n :=
  ⟨AddMonoidAlgebra.single (LinearMap.proj j) 1, by
    classical
    rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported]
    rw [AddMonoidAlgebra.coeff_single]
    refine (Finset.coe_subset.2 Finsupp.support_single_subset).trans ?_
    simp only [Finset.coe_singleton, Set.singleton_subset_iff]
    exact fun _ hu => hu j⟩

/-- The toric morphism `X_σ → 𝔸^n` of a toroidal chart. -/
private noncomputable abbrev phiX :
    Spec (.of (coneRing k σ)) ⟶ 𝔸(ULift.{u} (Fin n); Spec (.of k)) :=
  toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) mapsTo ≫
      AffineSpace.homOfVector
        (Spec.map (CommRingCat.ofHom (algebraMap k _)))
        (fun j : ULift.{u} (Fin n) => (Scheme.ΓSpecIso _).inv (chiOrth j.down))

private lemma exists_toricMorphism_eq :
    ∃ g : orthRing k n →ₐ[k] coneRing k σ,
      toricMorphism k ℝ (p := LinearMap.id) (p' := LinearMap.id) φ φ.dualMap
        (fun _ _ => rfl) mapsTo = Spec.map (CommRingCat.ofHom g.toRingHom) ∧
      ∀ x, ((g x : coneRing k σ) : AddMonoidAlgebra k (Module.Dual ℤ N)) =
        AddMonoidAlgebra.mapDomainAlgHom k k φ.dualMap.toAddMonoidHom
          (x : AddMonoidAlgebra k (Module.Dual ℤ (Fin n → ℤ))) :=
  ⟨_, rfl, fun _ => rfl⟩

private lemma phiX_eq : ∃ r : ULift.{u} (Fin n) → coneRing k σ,
    phiX (k := k) σ φ mapsTo = coordHom (k := k) r ∧
    ∀ j, ((r j : coneRing k σ) : AddMonoidAlgebra k (Module.Dual ℤ N)) =
      AddMonoidAlgebra.single (LinearMap.proj j.down ∘ₗ φ) 1 := by
  obtain ⟨g, hg, hgc⟩ := exists_toricMorphism_eq (k := k) σ φ mapsTo
  refine ⟨fun j => g (chiOrth j.down), ?_, fun j => ?_⟩
  · have e1 : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k (orthRing k n))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (coneRing k σ))) := by
      rw [← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
      exact g.commutes c
    unfold phiX
    rw [hg, AffineSpace.comp_homOfVector, e1]
    unfold coordHom
    congr 1
    funext j
    have := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.toRingHom)) (chiOrth j.down)
    exact this.symm
  · show ((g (chiOrth j.down) : coneRing k σ) : AddMonoidAlgebra k (Module.Dual ℤ N)) = _
    rw [hgc]
    show AddMonoidAlgebra.mapDomain _ _ = _
    exact AddMonoidAlgebra.mapDomain_single

private lemma mem_of_single_mem {M : Type*} [AddCommGroup M] {Pm : AddSubmonoid M} {m : M}
    (h : (AddMonoidAlgebra.single m (1 : k) : AddMonoidAlgebra k M) ∈ supportedSubalgebra k Pm) :
    m ∈ Pm := by
  classical
  rw [Submodule.mem_toSubalgebra, AddMonoidAlgebra.mem_supported] at h
  refine h ?_
  simp [AddMonoidAlgebra.coeff_single]

private lemma fibIdeal_ulift {K M : Type*} [Field K] [AddCommGroup M] (Pm : AddSubmonoid M)
    (μ' : Fin n → M) (a : ULift.{u} (Fin n) → K) :
    fibIdeal Pm (fun j : ULift.{u} (Fin n) => μ' j.down) a =
      Ideal.span {x : supportedSubalgebra K Pm | ∃ j : Fin n,
        (x : AddMonoidAlgebra K M) =
          AddMonoidAlgebra.of' K M (μ' j) - algebraMap K (AddMonoidAlgebra K M) (a ⟨j⟩)} := by
  have hS : {x : supportedSubalgebra K Pm | ∃ j : ULift.{u} (Fin n), (x : AddMonoidAlgebra K M) =
      AddMonoidAlgebra.of' K M (μ' j.down) - algebraMap K (AddMonoidAlgebra K M) (a j)} =
      {x : supportedSubalgebra K Pm | ∃ j : Fin n,
        (x : AddMonoidAlgebra K M) =
          AddMonoidAlgebra.of' K M (μ' j) - algebraMap K (AddMonoidAlgebra K M) (a ⟨j⟩)} := by
    ext x
    constructor
    · rintro ⟨⟨j⟩, hj⟩
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨⟨j⟩, hj⟩
  unfold fibIdeal
  rw [hS]

/-- The coordinate ring of the fibre is reduced and noetherian. -/
private lemma ring_part
    (hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {K : Type u} [Field K] [Algebra k K] (a : ULift.{u} (Fin n) → K)
    (r : ULift.{u} (Fin n) → coneRing k σ)
    (hr' : ∀ j, ((r j : coneRing k σ) : AddMonoidAlgebra k (Module.Dual ℤ N)) =
      AddMonoidAlgebra.single (LinearMap.proj j.down ∘ₗ φ) 1) :
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) (coneRing k σ) :=
      (MvPolynomial.aeval (R := k) r).toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) K :=
      (MvPolynomial.aeval (R := k) a).toRingHom.toAlgebra
    _root_.IsReduced (coneRing k σ ⊗[MvPolynomial (ULift.{u} (Fin n)) k] K) ∧
      IsNoetherianRing (coneRing k σ ⊗[MvPolynomial (ULift.{u} (Fin n)) k] K) := by
  classical
  letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) (coneRing k σ) :=
    (MvPolynomial.aeval (R := k) r).toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) K :=
    (MvPolynomial.aeval (R := k) a).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) (coneRing k σ) :=
    IsScalarTower.of_algebraMap_eq (fun c => ((MvPolynomial.aeval (R := k) r).commutes c).symm)
  haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) K :=
    IsScalarTower.of_algebraMap_eq (fun c => ((MvPolynomial.aeval (R := k) a).commutes c).symm)
  have hμ : ∀ j : ULift.{u} (Fin n), (LinearMap.proj j.down ∘ₗ φ : Module.Dual ℤ N) ∈
      coneMonoid σ := fun j => by
    have : ((r j : coneRing k σ) : AddMonoidAlgebra k (Module.Dual ℤ N)) ∈
        supportedSubalgebra k (coneMonoid σ) := (r j).2
    rw [hr' j] at this
    exact mem_of_single_mem this
  obtain ⟨e⟩ := exists_ringEquiv_tensor (k := k) (coneMonoid σ)
    (fun j : ULift.{u} (Fin n) => (LinearMap.proj j.down ∘ₗ φ : Module.Dual ℤ N)) a hμ
    (fun j => by
      show ((MvPolynomial.aeval (R := k) r (MvPolynomial.X j) : coneRing k σ) :
        AddMonoidAlgebra k (Module.Dual ℤ N)) = _
      rw [MvPolynomial.aeval_X]; exact hr' j)
    (fun j => by
      show MvPolynomial.aeval (R := k) a (MvPolynomial.X j) = _
      rw [MvPolynomial.aeval_X])
  have hQred : _root_.IsReduced (supportedSubalgebra K (coneMonoid σ) ⧸
      fibIdeal (coneMonoid σ) (fun j : ULift.{u} (Fin n) => (LinearMap.proj j.down ∘ₗ φ :
        Module.Dual ℤ N)) a) := by
    rw [fibIdeal_ulift (coneMonoid σ) (fun j : Fin n => (LinearMap.proj j ∘ₗ φ : Module.Dual ℤ N))
      a]
    have := PointedCone.IsWeaklySemistable.isReduced_quotient_span_characters_sub (k := K)
      (p := (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N))
      hws hσ hσs (fun j : Fin n => LinearMap.proj j ∘ₗ φ) (fun _ _ => rfl) (fun j => a ⟨j⟩)
    exact this
  have hQn := isNoetherianRing_quotient_supp (K := K) (coneMonoid σ) (fg_toricMonoid _ hσ)
    (fibIdeal (coneMonoid σ) (fun j : ULift.{u} (Fin n) => (LinearMap.proj j.down ∘ₗ φ :
        Module.Dual ℤ N)) a)
  exact ⟨isReduced_of_injective e.toRingHom e.injective, isNoetherianRing_of_ringEquiv _ e.symm⟩

/-- The fibres of the toric morphism of a weakly semistable cone over a field-valued point of
`𝔸^n` are reduced and locally noetherian. -/
private theorem fibre_isReduced
    (hws : PointedCone.IsWeaklySemistable
      (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N) σ φ)
    (hσ : PointedCone.IsRationalPolyhedral σ) (hσs : (σ : ConvexCone ℝ (ℝ ⊗[ℤ] N)).Salient)
    {K : Type u} [Field K] [Algebra k K] (a : ULift.{u} (Fin n) → K)
    {Z : Scheme.{u}} (p1 : Z ⟶ Spec (.of (coneRing k σ))) (p2 : Z ⟶ Spec (.of K))
    (h : IsPullback p1 p2 (phiX (k := k) σ φ mapsTo) (coordHom (k := k) a)) :
    IsReduced Z ∧ IsLocallyNoetherian Z := by
  obtain ⟨r, hr, hr'⟩ := phiX_eq (k := k) σ φ mapsTo
  rw [hr] at h
  have key := ring_part (k := k) σ φ hws hσ hσs a r hr'
  exact isReduced_isLocallyNoetherian_of_isPullback r a key.1 key.2 p1 p2 h

end Chart

/-! ### Reduced schemes, étale and flat morphisms -/

/-- Étale morphisms over a field have reduced source. -/
private lemma isReduced_of_etale_field {K : Type u} [Field K] {F : Scheme.{u}}
    (s : F ⟶ Spec (.of K)) [Etale s] : IsReduced F := by
  haveI : ∀ y : F, _root_.IsReduced (F.presheaf.stalk y) := fun y => by
    obtain ⟨K', _, _, _, _, j, hj, hr, -⟩ :=
      MMP.Etale.exists_isOpenImmersion_spec_field_of_etale s y
    obtain ⟨s0, hs0⟩ : y ∈ Set.range j := by rw [hr]; rfl
    subst hs0
    haveI : _root_.IsReduced ((Spec (.of K')).presheaf.stalk s0) := inferInstance
    haveI : IsIso (j.stalkMap s0) := inferInstance
    exact isReduced_of_injective (j.stalkMap s0).hom
      (ConcreteCategory.bijective_of_isIso (j.stalkMap s0)).1
  exact isReduced_of_isReduced_stalk F

/-- Étale over a reduced locally noetherian scheme implies reduced. -/
private lemma isReduced_of_etale {T Z : Scheme.{u}} (m : T ⟶ Z) [Etale m] [IsReduced Z]
    [IsLocallyNoetherian Z] : IsReduced T := by
  haveI : GeometricallyReduced m := ⟨fun K _ y Z' fst snd hP => by
    haveI : Etale snd := MorphismProperty.of_isPullback hP inferInstance
    exact isReduced_of_etale_field snd⟩
  exact GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian m

/-- A flat morphism whose source has reduced stalk at `y` has reduced stalk at `g y`. -/
private lemma isReduced_stalk_of_flat {Y Z : Scheme.{u}} (g : Y ⟶ Z) [Flat g] (y : Y)
    (h : _root_.IsReduced (Y.presheaf.stalk y)) : _root_.IsReduced (Z.presheaf.stalk (g y)) := by
  letI : Algebra (Z.presheaf.stalk (g y)) (Y.presheaf.stalk y) := (g.stalkMap y).hom.toAlgebra
  haveI : Module.Flat (Z.presheaf.stalk (g y)) (Y.presheaf.stalk y) := Flat.stalkMap g y
  haveI : IsLocalHom (algebraMap (Z.presheaf.stalk (g y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (g.stalkMap y).hom)
  exact isReduced_of_injective (algebraMap (Z.presheaf.stalk (g y)) (Y.presheaf.stalk y))
    (MMP.faithfullyFlat_and_injective_of_flat_of_isLocalHom).2.2

private lemma isReduced_iff_atPrime {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (J : Ideal A) [J.IsPrime] [IsLocalization.AtPrime B J] :
    _root_.IsReduced B ↔ _root_.IsReduced (Localization.AtPrime J) := by
  let e := IsLocalization.algEquiv J.primeCompl (Localization.AtPrime J) B
  constructor
  · intro hB
    exact isReduced_of_injective e.toRingEquiv.toRingHom e.injective
  · intro hL
    exact isReduced_of_injective e.symm.toRingEquiv.toRingHom e.symm.injective

/-- A Jacobson scheme all of whose stalks at closed points are reduced is reduced. -/
private lemma isReduced_of_closedPoints {S : Scheme.{u}} [JacobsonSpace S]
    (h : ∀ s ∈ closedPoints S, _root_.IsReduced (S.presheaf.stalk s)) : IsReduced S := by
  haveI : ∀ z : S, _root_.IsReduced (S.presheaf.stalk z) := fun z => by
    obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (x := z) (U := ⊤) trivial
    have hΓ : _root_.IsReduced Γ(S, U) := by
      refine isReduced_ofLocalizationMaximal _ (fun J hJ => ?_)
      let P : PrimeSpectrum Γ(S, U) := ⟨J, hJ.isPrime⟩
      have hy : hU.fromSpec P ∈ U := by
        have : hU.fromSpec P ∈ Set.range hU.fromSpec := ⟨P, rfl⟩
        rwa [hU.range_fromSpec] at this
      have hcl : hU.fromSpec P ∈ closedPoints S := by
        have h1 : hU.fromSpec ⁻¹' closedPoints S = closedPoints (Spec Γ(S, U)) :=
          (hU.isOpenImmersion_fromSpec.base_open).preimage_closedPoints
        have h2 : P ∈ closedPoints (Spec Γ(S, U)) :=
          (PrimeSpectrum.isClosed_singleton_iff_isMaximal P).2 hJ
        rw [← h1] at h2
        exact h2
      exact (@isReduced_iff_atPrime _ _ _ _
        (TopCat.Presheaf.algebra_section_stalk S.presheaf (⟨hU.fromSpec P, hy⟩ : U)) P.asIdeal _
        (hU.isLocalization_stalk' P hy)).1 (h _ hcl)
    exact (@isReduced_iff_atPrime _ _ _ _
      (TopCat.Presheaf.algebra_section_stalk S.presheaf (⟨z, hzU⟩ : U))
      (hU.primeIdealOf ⟨z, hzU⟩).asIdeal _ (hU.isLocalization_stalk ⟨z, hzU⟩)).2 inferInstance
  exact isReduced_of_isReduced_stalk S

/-! ### Pasting of the étale chart over a point of the base -/

/-- The base change of an étale chart to the fibre over a point is a pullback of the fibre. -/
private lemma isPullback_fibre {X B V W : Scheme.{u}} {κ : Type u} [Field κ] (f : X ⟶ B)
    (q : V ⟶ B) (ρ : Spec (.of κ) ⟶ B) (p : W ⟶ pullback f q) :
    ∃ (ε : pullback (p ≫ pullback.snd f q) (pullback.fst q ρ) ⟶ pullback f ρ),
      ε ≫ pullback.snd f ρ = pullback.snd _ _ ≫ pullback.snd q ρ ∧
      ε ≫ pullback.fst f ρ = pullback.fst _ _ ≫ p ≫ pullback.fst f q ∧
      IsPullback (pullback.fst (p ≫ pullback.snd f q) (pullback.fst q ρ)) ε
        (p ≫ pullback.fst f q) (pullback.fst f ρ) := by
  have hcond : (pullback.fst (p ≫ pullback.snd f q) (pullback.fst q ρ) ≫ p ≫
      pullback.fst f q) ≫ f =
      (pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ) ≫ pullback.snd q ρ) ≫ ρ := by
    have h1 := pullback.condition (f := p ≫ pullback.snd f q) (g := pullback.fst q ρ)
    have h2 := pullback.condition (f := q) (g := ρ)
    have h3 := pullback.condition (f := f) (g := q)
    calc _ = (pullback.fst (p ≫ pullback.snd f q) (pullback.fst q ρ) ≫ p ≫
          pullback.snd f q) ≫ q := by simp only [Category.assoc, h3]
      _ = (pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ) ≫ pullback.fst q ρ) ≫ q := by
        rw [h1]
      _ = _ := by rw [Category.assoc, h2, Category.assoc]
  let ε := pullback.lift (pullback.fst (p ≫ pullback.snd f q) (pullback.fst q ρ) ≫
    p ≫ pullback.fst f q) (pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ) ≫
    pullback.snd q ρ) hcond
  have e1 : ε ≫ pullback.fst f ρ = pullback.fst _ _ ≫ p ≫ pullback.fst f q :=
    pullback.lift_fst _ _ _
  have e2 : ε ≫ pullback.snd f ρ = pullback.snd _ _ ≫ pullback.snd q ρ := pullback.lift_snd _ _ _
  refine ⟨ε, e2, e1, ?_⟩
  have rect : IsPullback (pullback.fst (p ≫ pullback.snd f q) (pullback.fst q ρ))
      (pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ) ≫ pullback.snd q ρ)
      ((p ≫ pullback.snd f q) ≫ q) ρ :=
    (IsPullback.of_hasPullback (p ≫ pullback.snd f q) (pullback.fst q ρ)).paste_vert
      (IsPullback.of_hasPullback q ρ)
  have rect' : IsPullback (pullback.fst (p ≫ pullback.snd f q) (pullback.fst q ρ))
      (ε ≫ pullback.snd f ρ) ((p ≫ pullback.fst f q) ≫ f) ρ := by
    rw [e2, Category.assoc, pullback.condition (f := f) (g := q)]
    simpa [Category.assoc] using rect
  exact IsPullback.of_bot rect' (by rw [e1]) (IsPullback.of_hasPullback f ρ)

private lemma isReduced_pullback_of_etale_chart {X B V W S1 A1 R : Scheme.{u}}
    (f : X ⟶ B) (q : V ⟶ B) (ρ : R ⟶ B) (p : W ⟶ pullback f q) (φ' : S1 ⟶ A1) (ζ : V ⟶ A1)
    (c : W ⟶ pullback φ' ζ) [Etale c] (c_snd : c ≫ pullback.snd φ' ζ = p ≫ pullback.snd f q)
    (hfib : ∀ (K : Type u) [Field K] (u : Spec (.of K) ⟶ V) {Z : Scheme.{u}} (p1 : Z ⟶ S1)
      (p2 : Z ⟶ Spec (.of K)), IsPullback p1 p2 φ' (u ≫ ζ) →
        IsReduced Z ∧ IsLocallyNoetherian Z)
    {K : Type u} [Field K]
    (j : Spec (.of K) ⟶ pullback q ρ) :
    IsReduced (pullback (pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ)) j) := by
  let ω := pullback.fst (p ≫ pullback.snd f q) (pullback.fst q ρ)
  let hh := pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ)
  let tω := pullback.fst hh j
  let t2 := pullback.snd hh j
  obtain ⟨u, hu⟩ : ∃ u : Spec (.of K) ⟶ V, u = j ≫ pullback.fst q ρ := ⟨_, rfl⟩
  have hrect : IsPullback (tω ≫ ω) t2 (p ≫ pullback.snd f q) u := by
    rw [hu]
    exact (IsPullback.of_hasPullback hh j).paste_horiz
      (IsPullback.of_hasPullback (p ≫ pullback.snd f q) (pullback.fst q ρ))
  have c_snd' : ∀ {Z : Scheme.{u}} (g : V ⟶ Z),
      c ≫ pullback.snd φ' ζ ≫ g = p ≫ pullback.snd f q ≫ g := fun g => by
    rw [← Category.assoc, c_snd, Category.assoc]
  let lZY : pullback φ' (u ≫ ζ) ⟶ pullback φ' ζ :=
    pullback.lift (pullback.fst φ' (u ≫ ζ)) (pullback.snd φ' (u ≫ ζ) ≫ u)
      (by rw [pullback.condition, Category.assoc])
  have hZY : IsPullback (pullback.snd φ' (u ≫ ζ)) lZY u (pullback.snd φ' ζ) := by
    have rect : IsPullback (lZY ≫ pullback.fst φ' ζ) (pullback.snd φ' (u ≫ ζ)) φ' (u ≫ ζ) := by
      rw [show lZY ≫ pullback.fst φ' ζ = pullback.fst φ' (u ≫ ζ) from pullback.lift_fst _ _ _]
      exact IsPullback.of_hasPullback φ' (u ≫ ζ)
    exact (IsPullback.of_right rect (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback φ' ζ)).flip
  let m : pullback hh j ⟶ pullback φ' (u ≫ ζ) :=
    pullback.lift (tω ≫ ω ≫ c ≫ pullback.fst φ' ζ) t2 (by
      calc (tω ≫ ω ≫ c ≫ pullback.fst φ' ζ) ≫ φ'
          = tω ≫ ω ≫ c ≫ pullback.snd φ' ζ ≫ ζ := by
            simp only [Category.assoc]; rw [pullback.condition]
        _ = (tω ≫ ω ≫ p ≫ pullback.snd f q) ≫ ζ := by
            simp only [Category.assoc, c_snd']
        _ = t2 ≫ u ≫ ζ := by
            rw [← Category.assoc tω ω, hrect.w, Category.assoc])
  have hmZ : IsPullback m (tω ≫ ω) lZY c := by
    refine IsPullback.of_right (h₁₂ := pullback.snd φ' (u ≫ ζ)) (h₂₂ := pullback.snd φ' ζ)
      (v₁₃ := u) ?_ ?_ hZY
    · rw [show m ≫ pullback.snd φ' (u ≫ ζ) = t2 from pullback.lift_snd _ _ _, c_snd]
      exact hrect.flip
    · apply pullback.hom_ext
      · simp only [Category.assoc]
        rw [show lZY ≫ pullback.fst φ' ζ = pullback.fst φ' (u ≫ ζ) from pullback.lift_fst _ _ _]
        rw [show m ≫ pullback.fst φ' (u ≫ ζ) = tω ≫ ω ≫ c ≫ pullback.fst φ' ζ from
          pullback.lift_fst _ _ _]
      · simp only [Category.assoc]
        rw [show lZY ≫ pullback.snd φ' ζ = pullback.snd φ' (u ≫ ζ) ≫ u from
            pullback.lift_snd _ _ _,
          c_snd, ← Category.assoc m,
          show m ≫ pullback.snd φ' (u ≫ ζ) = t2 from pullback.lift_snd _ _ _]
        exact hrect.w.symm
  haveI : Etale m := MorphismProperty.of_isPullback hmZ.flip inferInstance
  obtain ⟨hZred, hZnoeth⟩ := hfib K u (pullback.fst φ' (u ≫ ζ)) (pullback.snd φ' (u ≫ ζ))
    (IsPullback.of_hasPullback φ' (u ≫ ζ))
  exact isReduced_of_etale m

private lemma exists_flat_reduced {X B V W S1 A1 : Scheme.{u}} {κ : Type u} [Field κ]
    (f : X ⟶ B) (q : V ⟶ B) [Etale q] (ρ : Spec (.of κ) ⟶ B)
    (p : W ⟶ pullback f q) [Etale p] (φ' : S1 ⟶ A1) (ζ : V ⟶ A1)
    (c : W ⟶ pullback φ' ζ) [Etale c] (c_snd : c ≫ pullback.snd φ' ζ = p ≫ pullback.snd f q)
    (hfib : ∀ (K : Type u) [Field K] (u : Spec (.of K) ⟶ V) {Z : Scheme.{u}} (p1 : Z ⟶ S1)
      (p2 : Z ⟶ Spec (.of K)), IsPullback p1 p2 φ' (u ≫ ζ) →
        IsReduced Z ∧ IsLocallyNoetherian Z)
    (w : W) (x' : ↥(pullback f ρ)) (hw : (p ≫ pullback.fst f q) w = pullback.fst f ρ x') :
    ∃ (T : Scheme.{u}) (ψ : T ⟶ pullback f ρ), Flat ψ ∧ ∃ t : T, ψ t = x' ∧ IsReduced T := by
  obtain ⟨ε, he2, he1, hsq⟩ := isPullback_fibre f q ρ p
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := p ≫ pullback.fst f q)
    (g := pullback.fst f ρ) w x' hw
  let wb := hsq.isoPullback.inv z
  have hwb1 : pullback.fst (p ≫ pullback.snd f q) (pullback.fst q ρ) wb = w := by
    have := hsq.isoPullback_inv_fst
    rw [← hz1, ← Scheme.Hom.comp_apply, this]
  have hwb2 : ε wb = x' := by
    have := hsq.isoPullback_inv_snd
    rw [← hz2, ← Scheme.Hom.comp_apply, this]
  haveI : Etale ε := MorphismProperty.of_isPullback hsq inferInstance
  obtain ⟨K, _, _, _, _, j, hj, hrange, -⟩ :=
    MMP.Etale.exists_isOpenImmersion_spec_field_of_etale
      (pullback.snd q ρ)
      (pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ) wb)
  obtain ⟨s0, hs0⟩ : pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ) wb ∈
      Set.range j := by
    rw [hrange]; rfl
  obtain ⟨t, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ)) (g := j) wb s0 hs0.symm
  refine ⟨pullback (pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ)) j,
    pullback.fst (pullback.snd (p ≫ pullback.snd f q) (pullback.fst q ρ)) j ≫ ε, inferInstance,
    t, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, ht1, hwb2]
  · exact isReduced_pullback_of_etale_chart f q ρ p φ' ζ c c_snd hfib j

/-! ### The reducedness of the local rings of the fibre at closed points -/

/-- Pulling back the coordinates of a snc chart along a point `u : Spec K → V`. -/
private lemma comp_homOfVector_eq_coordHom {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V B : Scheme.{u}} (q : V ⟶ B) (sB : B ⟶ Spec (.of k)) {n : ℕ} (z : Fin n → Γ(V, ⊤))
    (u : Spec (.of K) ⟶ V)
    (hu : u ≫ q ≫ sB = Spec.map (CommRingCat.ofHom (algebraMap k K))) :
    u ≫ AffineSpace.homOfVector (q ≫ sB) (fun j : ULift.{u} (Fin n) => z j.down) =
      coordHom (k := k)
        (fun j : ULift.{u} (Fin n) => (Scheme.ΓSpecIso (.of K)).hom (u.appTop (z j.down))) := by
  rw [AffineSpace.comp_homOfVector]
  unfold coordHom
  rw [hu]
  congr 1
  funext j
  exact (Scheme.ΓSpecIso (.of K)).hom_inv_id_apply _ |>.symm

private lemma stalk_reduced {k : Type u} [Field k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)}
    {DB : Divisor B} {f : X ⟶ B} (hf : IsWeaklySemistable sB DB f) {b : B}
    (hb : b ∈ closedPoints B) (x' : f.fiber b) (hx' : x' ∈ closedPoints (f.fiber b)) :
    _root_.IsReduced ((f.fiber b).presheaf.stalk x') := by
  have hT : IsClosed (f ⁻¹' {b}) := (mem_closedPoints_iff.1 hb).preimage f.continuous
  have hxcl : f.fiberι b x' ∈ closedPoints X := by
    have h1 : IsClosed ({f.fiberHomeo b x'} : Set (f ⁻¹' {b})) := by
      have := (f.fiberHomeo b).isClosedMap {x'} (mem_closedPoints_iff.1 hx')
      rwa [Set.image_singleton] at this
    have h2 := hT.isClosedMap_subtype_val _ h1
    rw [Set.image_singleton] at h2
    rw [mem_closedPoints_iff]
    have h3 : (f.fiberHomeo b x').1 = f.fiberι b x' := Scheme.Hom.fiberHomeo_apply f b x'
    rwa [h3] at h2
  obtain ⟨c, hws⟩ := hf _ hxcl
  letI := c.addCommGroup
  haveI := c.free
  haveI := c.finite
  haveI := c.etale_p
  haveI : Etale (c.c : c.W ⟶ pullback (phiX (k := k) c.σ c.φ c.mapsTo)
      (AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) ↦ c.z j.down)) :=
    c.etale_c
  haveI := c.isSNCChart.etale
  have key := exists_flat_reduced (κ := B.residueField b) f c.q (B.fromSpecResidueField b) c.p
    (phiX (k := k) c.σ c.φ c.mapsTo)
    (AffineSpace.homOfVector (c.q ≫ sB) fun j : ULift.{u} (Fin c.n) ↦ c.z j.down) c.c c.c_snd
    (fun K _ u Z p1 p2 hP => by
      let ρ0 : CommRingCat.of k ⟶ CommRingCat.of K := Spec.preimage (u ≫ c.q ≫ sB)
      letI : Algebra k K := ρ0.hom.toAlgebra
      have hu : u ≫ c.q ≫ sB = Spec.map (CommRingCat.ofHom (algebraMap k K)) :=
        (Spec.map_preimage (u ≫ c.q ≫ sB)).symm
      rw [comp_homOfVector_eq_coordHom c.q sB c.z u hu] at hP
      exact fibre_isReduced (k := k) c.σ c.φ c.mapsTo hws c.isRationalPolyhedral c.salient _
        p1 p2 hP)
    c.w x' (c.fst_apply)
  obtain ⟨T, ψ, hψ, t, ht, hT⟩ := key
  have h1 := isReduced_stalk_of_flat ψ t inferInstance
  rw [ht] at h1
  exact h1

end ReducedFibres

/-- **Weakly semistable morphisms have reduced fibres.** If `f : X ⟶ B` is weakly semistable
over `(B, D_B)`, with `X` locally of finite type over the field `k`, then for every closed point
`b ∈ B` the fibre `X ×_B Spec κ(b)` is reduced. -/
@[mmp "lem_tsr_ws_reduced_fibres"]
public theorem IsWeaklySemistable.isReduced_fiber {k : Type u} [Field k] {X B : Scheme.{u}}
    {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B} [LocallyOfFiniteType (f ≫ sB)]
    (hf : IsWeaklySemistable sB DB f) {b : B} (hb : b ∈ closedPoints B) :
    IsReduced (f.fiber b) := by
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI : LocallyOfFiniteType (f.fiberToSpecResidueField b) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (B.fromSpecResidueField b)))
  haveI : JacobsonSpace (f.fiber b) :=
    LocallyOfFiniteType.jacobsonSpace (f.fiberToSpecResidueField b)
  exact ReducedFibres.isReduced_of_closedPoints fun x' hx' =>
    ReducedFibres.stalk_reduced hf hb x' hx'

end MMP
