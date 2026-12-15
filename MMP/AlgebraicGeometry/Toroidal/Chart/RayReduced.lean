module
public import MMP.AlgebraicGeometry.Toroidal.Chart.RayFibre
public import MMP.Analysis.Convex.RationalCone.RayGeneratorBasis
public import MMP.AlgebraicGeometry.Morphisms.Etale.OverField

/-!
# Reduced fibres give multiplicity one

Let `f : X → B` be a morphism of varieties over an algebraically closed field `k` whose fibres
`f⁻¹(b)` over closed points `b ∈ B` are reduced, and let a toroidal chart of `f` with respect to
`(D_X, D_B)` be given, with cone `(τ, φ : N → ℤ^k)` and data `(W, p, w, c)`, such that
`pr_{X_τ}(c(w))` lies on the closed orbit `V(𝔪_τ)`. Then for every ray `ρ ∈ τ(1)` with primitive
generator `v_ρ` and `φ(v_ρ) ≠ 0`, some coordinate of `φ(v_ρ) ∈ ℤ^k` equals `1`.

The coordinates `a_l` of `φ(v_ρ)` are nonnegative; if the least positive one `a_0` were at least
`2`, then in the coordinates `x_1 = χ^{e_1^*}, …` of `X_ρ` attached to a basis `e_1 = v_ρ, …` of
`N`, the fibre of the toric morphism `X_φ : X_ρ → 𝔸^k` through a closed point `y` with
`x_1(y) = 0` would be `Spec R'[x_1]/(x_1^{a_0})`, which is not reduced at `y`. This fibre is
étale-locally isomorphic to a fibre of `f` over a closed point, which is reduced.

## Main results

* `ToroidalChart.exists_apply_eq_one_of_isRayOf`: for a ray `ρ` of the cone with primitive
  generator `v` and `φ v ≠ 0`, some coordinate of `φ v` equals `1`.

## Implementation notes

* `pr_{X_τ}` is the first projection `pullback.fst` of the fibre product, and `V(𝔪_τ)` is
  `PrimeSpectrum.zeroLocus` of `orbitIdeal k ℝ _ τ τ`. Rays are taken with respect to the
  evaluation pairing of `Module.Dual ℤ N` (`PointedCone.IsRayOf`).
* The primitive generator `v` of `ρ` is recorded by its defining property: the lattice points of
  `ρ` are the natural multiples of `v`, and `ρ = ℝ_{≥0} (1 ⊗ v)`. Primitivity matters here, since
  the conclusion is not invariant under rescaling `v`.
* The fibres are Mathlib's `AlgebraicGeometry.Scheme.Hom.fiber`, and reducedness is
  `AlgebraicGeometry.IsReduced`.
* Of the standing assumptions of Abramovich–Karu, only that `B` and `X` are of finite type over `k`
  enters, as `LocallyOfFiniteType sB` and `LocallyOfFiniteType (f ≫ sB)`: it makes `f` send closed
  points to closed points. That `(B, D_B)` is an snc pair, `X` is normal, `D_X` is reduced and the
  base point of the chart is closed is not needed and is omitted. The base field is an arbitrary
  algebraically closed field `k` in place of `ℂ`.
* The non-reducedness of the toric fibre at `y` is proved through a tangent vector rather than
  through a decomposition `A = L[x_1]`. The derivation `∂/∂x_1` of `k[P_ρ]` gives a ring
  homomorphism `Ψ : k[P_ρ] → κ(y)[ε]` with `Ψ(x_1) = ε` which is constant on the image of the
  coordinate ring of `𝔸^k` as soon as every positive coordinate of `φ(v_ρ)` is at least `2`; hence
  it factors through the fibre, and the image of `x_1` in the local ring of the fibre at `y` is a
  nonzero nilpotent element. The étale morphism `β` of the chart has an injective flat local stalk
  map, which transports this nilpotent element to the local ring of a scheme that is étale over a
  reduced fibre of `f`, a contradiction.

## References

* [D. Abramovich, K. Karu, *Weak semistable reduction in characteristic 0*]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace MMP

open MMP.Mori

namespace RayReduced

section Tangent

open AddMonoidAlgebra

variable {k M : Type*} [CommRing k] [AddCommGroup M]

/-- The monoid hom `m ↦ χ^m (1 + w(m) χ^{-m₁} ε)` into the dual numbers over `k[M]`. -/
private noncomputable def thetaHom (k : Type*) [CommRing k] (w : M →+ ℤ) (m₁ : M) :
    Multiplicative M →* DualNumber (AddMonoidAlgebra k M) where
  toFun m := TrivSqZeroExt.inl (single (Multiplicative.toAdd m) (1 : k)) *
    (1 + TrivSqZeroExt.inr ((w (Multiplicative.toAdd m)) • single (-m₁) (1 : k)))
  map_one' := by
    simp only [toAdd_one, map_zero, zero_smul, TrivSqZeroExt.inr_zero, add_zero, mul_one]
    rw [← AddMonoidAlgebra.one_def]; exact TrivSqZeroExt.inl_one _
  map_mul' a b := by
    have h : (TrivSqZeroExt.inr ((w (Multiplicative.toAdd a)) • single (-m₁) (1 : k)) :
        DualNumber (AddMonoidAlgebra k M)) *
        TrivSqZeroExt.inr ((w (Multiplicative.toAdd b)) • single (-m₁) (1 : k)) = 0 :=
      TrivSqZeroExt.inr_mul_inr _ _ _
    have hAB : (TrivSqZeroExt.inl (single (Multiplicative.toAdd a + Multiplicative.toAdd b)
        (1 : k)) : DualNumber (AddMonoidAlgebra k M)) =
        TrivSqZeroExt.inl (single (Multiplicative.toAdd a) (1 : k)) *
        TrivSqZeroExt.inl (single (Multiplicative.toAdd b) (1 : k)) := by
      rw [← TrivSqZeroExt.inl_mul, single_mul_single, one_mul]
    simp only [toAdd_mul, map_add, add_smul, TrivSqZeroExt.inr_add]
    rw [hAB]
    linear_combination (-(TrivSqZeroExt.inl (single (Multiplicative.toAdd a) (1 : k)) *
      TrivSqZeroExt.inl (single (Multiplicative.toAdd b) (1 : k)))) * h

private theorem smul_single_zsmul_aux (n : ℤ) (c : k) (m m₁ : M) :
    c • (single m (1:k) * (n • single (-m₁) (1:k))) = single (m - m₁) (c * (n : k)) := by
  rw [← Int.cast_smul_eq_zsmul k, smul_single, smul_eq_mul, mul_one, single_mul_single,
    smul_single]
  simp [sub_eq_add_neg, mul_comm]

variable (w : M →+ ℤ) (m₁ : M)

private theorem thetaHom_apply (m : M) :
    thetaHom k w m₁ (Multiplicative.ofAdd m) = TrivSqZeroExt.inl (single m (1 : k)) *
    (1 + TrivSqZeroExt.inr ((w m) • single (-m₁) (1 : k))) := rfl

/-- The ring hom `χ^m ↦ χ^m + w(m) χ^{m - m₁} ε`. -/
private noncomputable def theta :
    AddMonoidAlgebra k M →ₐ[k] DualNumber (AddMonoidAlgebra k M) :=
  AddMonoidAlgebra.lift k (DualNumber (AddMonoidAlgebra k M)) M (thetaHom k w m₁)

private theorem theta_single (m : M) (c : k) :
    theta w m₁ (single m c) = TrivSqZeroExt.inl (single m c) +
      TrivSqZeroExt.inr (single (m - m₁) (c * (w m : k))) := by
  unfold theta
  rw [lift_single, thetaHom_apply]
  rw [mul_add, mul_one, TrivSqZeroExt.inl_mul_inr, smul_add]
  congr 1
  · ext <;> simp
  · rw [← TrivSqZeroExt.inr_smul]
    congr 1
    rw [smul_eq_mul (a := single m (1 : k))]
    exact smul_single_zsmul_aux (w m) c m m₁

private theorem fst_theta (a : AddMonoidAlgebra k M) : (theta w m₁ a).fst = a := by
  refine AddMonoidAlgebra.induction_on (motive := fun a => (theta w m₁ a).fst = a) a ?_ ?_ ?_
  · intro m
    rw [AddMonoidAlgebra.of_apply]
    simp [theta_single]
  · intro x y hx hy; simp [hx, hy]
  · intro r x hx; simp [hx]

/-- The derivation `χ^m ↦ w(m) χ^{m - m₁}`. -/
private noncomputable def der : AddMonoidAlgebra k M →ₗ[k] AddMonoidAlgebra k M where
  toFun a := (theta w m₁ a).snd
  map_add' a b := by simp
  map_smul' c a := by simp

private theorem der_single (m : M) (c : k) :
    der w m₁ (single m c) = single (m - m₁) (c * (w m : k)) := by
  show (theta w m₁ (single m c)).snd = _
  rw [theta_single]; simp

private theorem der_mul (a b : AddMonoidAlgebra k M) :
    der w m₁ (a * b) = a * der w m₁ b + b * der w m₁ a := by
  show (theta w m₁ (a * b)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, fst_theta, fst_theta]
  simp [der, mul_comm]

private theorem der_one : der w m₁ (1 : AddMonoidAlgebra k M) = 0 := by
  rw [AddMonoidAlgebra.one_def, der_single]; simp

variable {P : AddSubmonoid M}

private theorem single_mem_supportedSubalgebra' {m : M} (hm : m ∈ P) (c : k) :
    single m c ∈ supportedSubalgebra k P := by
  classical
  show _ ∈ AddMonoidAlgebra.supported k k (P : Set M)
  rw [AddMonoidAlgebra.mem_supported]
  intro x hx
  rw [Finset.mem_coe, AddMonoidAlgebra.coeff_single] at hx
  have := Finsupp.support_single_subset hx
  rw [Finset.mem_singleton] at this
  subst this
  exact hm

private theorem der_mem (hm₁ : w m₁ = 1) (hP : ∀ m, m ∈ P ↔ 0 ≤ w m)
    (a : AddMonoidAlgebra k M) (ha : a ∈ supportedSubalgebra k P) :
    der w m₁ a ∈ supportedSubalgebra k P := by
  have ha' : a ∈ AddMonoidAlgebra.supported k k (P : Set M) := ha
  rw [AddMonoidAlgebra.supported_eq_span_single] at ha'
  have key : ∀ z ∈ Submodule.span k ((fun m => (single m (1 : k) : AddMonoidAlgebra k M)) ''
      (P : Set M)), der w m₁ z ∈ supportedSubalgebra k P := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨m, hm, rfl⟩ := hz
      rw [der_single]
      by_cases h0 : w m = 0
      · simp [h0]
      · have h1 : 0 ≤ w m := (hP m).1 hm
        refine single_mem_supportedSubalgebra' ?_ _
        rw [hP, map_sub, hm₁]
        omega
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx c
  exact key a ha'

/-- The derivation `∂/∂x` of `k[P]`. -/
private noncomputable def derA (hm₁ : w m₁ = 1) (hP : ∀ m, m ∈ P ↔ 0 ≤ w m) :
    supportedSubalgebra k P →ₗ[k] supportedSubalgebra k P where
  toFun a := ⟨der w m₁ a.1, der_mem w m₁ hm₁ hP a.1 a.2⟩
  map_add' a b := Subtype.ext (by
    change der w m₁ (a + b : supportedSubalgebra k P).1 = der w m₁ a.1 + der w m₁ b.1
    rw [Subalgebra.coe_add, map_add])
  map_smul' c a := Subtype.ext (by
    change der w m₁ (c • a : supportedSubalgebra k P).1 = c • der w m₁ a.1
    rw [Subalgebra.coe_smul, map_smul])

private theorem derA_mul (hm₁ : w m₁ = 1) (hP : ∀ m, m ∈ P ↔ 0 ≤ w m)
    (a b : supportedSubalgebra k P) :
    derA w m₁ hm₁ hP (a * b) = a * derA w m₁ hm₁ hP b + b * derA w m₁ hm₁ hP a :=
  Subtype.ext (der_mul w m₁ a.1 b.1)

private theorem derA_one (hm₁ : w m₁ = 1) (hP : ∀ m, m ∈ P ↔ 0 ≤ w m) :
    derA w m₁ hm₁ hP (1 : supportedSubalgebra k P) = 0 :=
  Subtype.ext (der_one w m₁)

/-- The characters `χ^m` of the monoid algebra of the half space `{m | 0 ≤ w m}` carry a
tangent vector `∂/∂x` at every prime ideal containing `x = χ^{m₁}`, `w m₁ = 1`, which kills every
element supported on `{m | w m ≠ 1}` and sends `x` to `ε`. -/
private theorem exists_tangent (hm₁ : w m₁ = 1) (hP : ∀ m, m ∈ P ↔ 0 ≤ w m)
    {K : Type*} [CommRing K] (ev : supportedSubalgebra k P →+* K)
    (x : supportedSubalgebra k P) (hx : (x : AddMonoidAlgebra k M) = single m₁ 1)
    (hevx : ev x = 0) :
    ∃ Ψ : supportedSubalgebra k P →+* DualNumber K, (∀ a, (Ψ a).fst = ev a) ∧
      Ψ x = TrivSqZeroExt.inr 1 ∧
      ∀ a : supportedSubalgebra k P, (a : AddMonoidAlgebra k M) ∈
        Submodule.span k ((fun m => (single m (1 : k) : AddMonoidAlgebra k M)) ''
          {m | m ∈ P ∧ w m ≠ 1}) → Ψ a = TrivSqZeroExt.inl (ev a) := by
  let D := derA (k := k) w m₁ hm₁ hP
  have hDx : D x = 1 := by
    apply Subtype.ext
    change der w m₁ x.1 = (1 : supportedSubalgebra k P).1
    rw [hx, der_single, Subalgebra.coe_one]
    simp [hm₁, AddMonoidAlgebra.one_def]
  let Ψ : supportedSubalgebra k P →+* DualNumber K :=
    { toFun := fun a => TrivSqZeroExt.inl (ev a) + TrivSqZeroExt.inr (ev (D a))
      map_one' := by
        simp only [map_one]
        rw [show D 1 = 0 from derA_one w m₁ hm₁ hP]
        simp
      map_mul' := fun a b => by
        ext
        · simp
        · simp [TrivSqZeroExt.snd_mul]
          rw [show D (a * b) = a * D b + b * D a from derA_mul (k := k) w m₁ hm₁ hP a b,
            map_add, map_mul, map_mul]
          ring
      map_zero' := by simp
      map_add' := fun a b => by
        ext
        · simp
        · simp }
  refine ⟨Ψ, fun a => by simp [Ψ], ?_, ?_⟩
  · show TrivSqZeroExt.inl (ev x) + TrivSqZeroExt.inr (ev (D x)) = _
    rw [hevx, hDx]; simp
  · intro a ha
    set S : Set (AddMonoidAlgebra k M) := (fun m => (single m (1 : k) : AddMonoidAlgebra k M)) ''
      {m | m ∈ P ∧ w m ≠ 1} with hS
    have hSA : Submodule.span k S ≤ Subalgebra.toSubmodule (supportedSubalgebra k P) := by
      rw [Submodule.span_le]
      rintro _ ⟨m, ⟨hm, -⟩, rfl⟩
      exact single_mem_supportedSubalgebra' hm 1
    have key : ∀ z ∈ Submodule.span k S, ∀ hz : z ∈ supportedSubalgebra k P,
        ev (D ⟨z, hz⟩) = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨m, ⟨hm, hw1⟩, rfl⟩ := hz
        intro hz
        have h1 : 0 ≤ w m := (hP m).1 hm
        by_cases h0 : w m = 0
        · have : D ⟨single m 1, hz⟩ = 0 := by
            apply Subtype.ext
            change der w m₁ (single m (1 : k)) = _
            rw [der_single]
            simp [h0]
          rw [this, map_zero]
        · have h2 : 2 ≤ w m := by omega
          have hm2 : m - m₁ - m₁ ∈ P := by
            rw [hP, map_sub, map_sub, hm₁]; omega
          have : D ⟨single m 1, hz⟩ = x * ⟨single (m - m₁ - m₁) (w m : k),
              single_mem_supportedSubalgebra' hm2 _⟩ := by
            apply Subtype.ext
            change der w m₁ (single m (1 : k)) = (x * _ : supportedSubalgebra k P).1
            rw [der_single, Subalgebra.coe_mul, hx]
            show _ = single m₁ (1 : k) * single (m - m₁ - m₁) (w m : k)
            rw [single_mul_single]
            simp
          rw [this, map_mul, hevx, zero_mul]
      | zero =>
        intro hz
        have : D ⟨0, hz⟩ = 0 := by
          apply Subtype.ext
          change der w m₁ 0 = _
          simp
        rw [this, map_zero]
      | add y z hy hz hy' hz' =>
        intro hyz
        have hy1 : y ∈ supportedSubalgebra k P := hSA hy
        have hz1 : z ∈ supportedSubalgebra k P := hSA hz
        have : D ⟨y + z, hyz⟩ = D ⟨y, hy1⟩ + D ⟨z, hz1⟩ := by
          rw [← map_add]; rfl
        rw [this, map_add, hy' hy1, hz' hz1, add_zero]
      | smul c y hy hy' =>
        intro hcy
        have hy1 : y ∈ supportedSubalgebra k P := hSA hy
        have : D ⟨c • y, hcy⟩ = c • D ⟨y, hy1⟩ := by
          rw [← map_smul]; rfl
        rw [this, Algebra.smul_def, map_mul, hy' hy1, mul_zero]
    have hDa : ev (D a) = 0 := key a.1 ha a.2
    show TrivSqZeroExt.inl (ev a) + TrivSqZeroExt.inr (ev (D a)) = _
    rw [hDa]; simp

end Tangent

section Scheme

/-- Global sections `A → Γ(Z, ⊤)` attached to a morphism `h : Z ⟶ Spec A`. -/
private noncomputable def sec {A : CommRingCat.{u}} {Z : Scheme.{u}} (h : Z ⟶ Spec A) :
    A ⟶ Γ(Z, ⊤) :=
  (Scheme.ΓSpecIso A).inv ≫ h.appTop

private theorem sec_comp {A : CommRingCat.{u}} {Z Z' : Scheme.{u}} (h : Z ⟶ Z')
    (h' : Z' ⟶ Spec A) : sec (h ≫ h') = sec h' ≫ h.appTop := by
  unfold sec
  rw [Scheme.Hom.comp_appTop, Category.assoc]

private theorem sec_comp_map {R A : CommRingCat.{u}} {Z : Scheme.{u}} (f : R ⟶ A)
    (h : Z ⟶ Spec A) : sec (h ≫ Spec.map f) = f ≫ sec h := by
  unfold sec
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality f]

private theorem sec_spec_map {R A : CommRingCat.{u}} (f : R ⟶ A) :
    sec (Spec.map f) = f ≫ (Scheme.ΓSpecIso A).inv := by
  unfold sec
  rw [Scheme.ΓSpecIso_inv_naturality]

private theorem sec_fromSpecResidueField {R : CommRingCat.{u}} (t : Spec R) (r : R)
    (hr : r ∈ t.asIdeal) : sec ((Spec R).fromSpecResidueField t) r = 0 := by
  haveI : t.asIdeal.IsPrime := t.isPrime
  rw [← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, sec_comp_map]
  show (sec (Spec.map (Scheme.Spec.residueFieldIso R t).inv))
    (algebraMap R t.asIdeal.ResidueField r) = 0
  rw [(RingHom.mem_ker (f := algebraMap R t.asIdeal.ResidueField)).1
    (by rw [Ideal.ker_algebraMap_residueField]; exact hr), map_zero]

variable {R A : CommRingCat.{u}}

private instance isPrime_asIdeal (y : Spec A) : y.asIdeal.IsPrime := y.isPrime

private theorem sec_fiberι_pow_eq_zero (ψ : R ⟶ A) (y : Spec A) (x a : A) (N : ℕ) (r : R)
    (hxN : x ^ N = ψ r * a) (hr : ψ r ∈ y.asIdeal) :
    (sec (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y)) x) ^ N = 0 := by
  have h1 : sec (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y)) (ψ r) = 0 := by
    have : (sec (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y))) (ψ r) =
        (sec (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y) ≫ Spec.map ψ)) r := by
      rw [sec_comp_map]; rfl
    have hc : Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y) ≫ Spec.map ψ =
        Scheme.Hom.fiberToSpecResidueField (Spec.map ψ) ((Spec.map ψ) y) ≫
          (Spec R).fromSpecResidueField ((Spec.map ψ) y) := pullback.condition
    rw [this, hc, sec_comp]
    have hr' : r ∈ ((Spec.map ψ) y).asIdeal := hr
    show (Scheme.Hom.fiberToSpecResidueField (Spec.map ψ) ((Spec.map ψ) y)).appTop
      (sec ((Spec R).fromSpecResidueField ((Spec.map ψ) y)) r) = 0
    rw [sec_fromSpecResidueField _ r hr', map_zero]
  rw [← map_pow, hxN, map_mul, h1, zero_mul]

private theorem tangent_cond (ψ : R ⟶ A) (y : Spec A)
    (Ψ : A →+* DualNumber y.asIdeal.ResidueField)
    (hΨψ : ∀ s : R, Ψ (ψ s) = TrivSqZeroExt.inl (algebraMap A y.asIdeal.ResidueField (ψ s))) :
    Spec.map (CommRingCat.ofHom Ψ) ≫ Spec.map ψ =
      (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom y.asIdeal.ResidueField
      y.asIdeal.ResidueField)) ≫
      Spec.map (Scheme.Spec.residueFieldIso A y).hom ≫
      Spec.map (Scheme.Hom.residueFieldMap (Spec.map ψ) y)) ≫
      (Spec R).fromSpecResidueField ((Spec.map ψ) y) := by
  rw [Category.assoc, Category.assoc,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (Spec.map ψ) y,
    ← Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField]
  have h2 : Spec.map (Scheme.Spec.residueFieldIso A y).hom ≫
      Spec.map (Scheme.Spec.residueFieldIso A y).inv = 𝟙 _ := by
    rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  simp only [Category.assoc]
  rw [reassoc_of% h2]
  simp only [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun s => ?_))
  simp [hΨψ]

private theorem stalkMap_injective_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    Function.Injective (f.stalkMap x).hom := by
  letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  haveI : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
  haveI : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  haveI : Module.FaithfullyFlat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective _ _

private theorem germ_eps_ne_zero {K : Type u} [Field K]
    (p : Spec (CommRingCat.of (DualNumber K)))
    (hp : p.asIdeal = RingHom.ker (TrivSqZeroExt.fstHom K K K : DualNumber K →+* K)) :
    (Spec (CommRingCat.of (DualNumber K))).presheaf.germ ⊤ p trivial
      ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).inv
        (TrivSqZeroExt.inr (1 : K))) ≠ 0 := by
  intro h
  have h1 := congrArg (Spec.stalkIso (CommRingCat.of (DualNumber K)) p).hom.hom h
  have h2 := ConcreteCategory.congr_hom (Spec.germ_stalkMapIso_hom p)
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber K))).inv (TrivSqZeroExt.inr (1 : K)))
  haveI : p.asIdeal.IsPrime := p.isPrime
  have h3 : algebraMap (CommRingCat.of (DualNumber K)) (Localization.AtPrime p.asIdeal)
      (TrivSqZeroExt.inr (1 : K)) = 0 := by
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    have h4 := h2.symm
    simp only [Iso.inv_hom_id_apply] at h4
    exact h4.trans (h1.trans (map_zero _))
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl
    (Localization.AtPrime p.asIdeal) _).1 h3
  have hm' : (m : DualNumber K) ∉ p.asIdeal := m.2
  generalize (m : DualNumber K) = a at hm hm'
  rw [hp] at hm'
  apply hm'
  have := congrArg TrivSqZeroExt.snd hm
  simpa [TrivSqZeroExt.snd_mul] using this

/-- The tangent morphism `Spec K[ε] ⟶ fibre`. -/
private noncomputable def tangentHom (ψ : R ⟶ A) (y : Spec A)
    (Ψ : A →+* DualNumber y.asIdeal.ResidueField)
    (hΨψ : ∀ s : R, Ψ (ψ s) = TrivSqZeroExt.inl (algebraMap A y.asIdeal.ResidueField (ψ s))) :
    Spec (CommRingCat.of (DualNumber y.asIdeal.ResidueField)) ⟶
      Scheme.Hom.fiber (Spec.map ψ) ((Spec.map ψ) y) :=
  pullback.lift (Spec.map (CommRingCat.ofHom Ψ))
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom y.asIdeal.ResidueField
      y.asIdeal.ResidueField)) ≫
      Spec.map (Scheme.Spec.residueFieldIso A y).hom ≫
      Spec.map (Scheme.Hom.residueFieldMap (Spec.map ψ) y)) (tangent_cond ψ y Ψ hΨψ)

/-- A flat morphism into the fibre `Spec ψ ⁻¹ (ψ⁻¹ y)` from a reduced scheme, through a point
over `y`, cannot exist if the fibre carries a nonzero nilpotent section at the tangent vector
`Ψ` at `y`. -/
private theorem false_of_isReduced_flat_fiber (ψ : R ⟶ A) (y : Spec A) (x a : A) (N : ℕ) (r : R)
    (hxN : x ^ N = ψ r * a) (hr : ψ r ∈ y.asIdeal)
    (Ψ : A →+* DualNumber y.asIdeal.ResidueField)
    (hΨ1 : ∀ b, (Ψ b).fst = algebraMap A y.asIdeal.ResidueField b)
    (hΨx : Ψ x = TrivSqZeroExt.inr 1)
    (hΨψ : ∀ s : R, Ψ (ψ s) = TrivSqZeroExt.inl (algebraMap A y.asIdeal.ResidueField (ψ s)))
    {Ω : Scheme.{u}} [IsReduced Ω] (β : Ω ⟶ Scheme.Hom.fiber (Spec.map ψ) ((Spec.map ψ) y))
    [Flat β] (ω : Ω) (hω : (β ≫ Scheme.Hom.fiberι _ _) ω = y) : False := by
  let τ := tangentHom ψ y Ψ hΨψ
  have hτι : τ ≫ Scheme.Hom.fiberι _ _ = Spec.map (CommRingCat.ofHom Ψ) :=
    pullback.lift_fst _ _ _
  let p : Spec (CommRingCat.of (DualNumber y.asIdeal.ResidueField)) :=
    ⟨RingHom.ker (TrivSqZeroExt.fstHom y.asIdeal.ResidueField y.asIdeal.ResidueField
      y.asIdeal.ResidueField : DualNumber y.asIdeal.ResidueField →+* y.asIdeal.ResidueField),
      RingHom.ker_isPrime _⟩
  have hp1 : (τ ≫ Scheme.Hom.fiberι _ _) p = y := by
    rw [hτι]
    refine PrimeSpectrum.ext ?_
    show Ideal.comap Ψ (RingHom.ker _) = y.asIdeal
    rw [RingHom.comap_ker]
    have : (TrivSqZeroExt.fstHom y.asIdeal.ResidueField y.asIdeal.ResidueField
      y.asIdeal.ResidueField : DualNumber y.asIdeal.ResidueField →+* y.asIdeal.ResidueField).comp Ψ
        = algebraMap A y.asIdeal.ResidueField := RingHom.ext hΨ1
    rw [this, Ideal.ker_algebraMap_residueField]
  have he : τ p = β ω :=
    Scheme.Hom.injective (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y)) (hp1.trans hω.symm)
  have hnil := sec_fiberι_pow_eq_zero ψ y x a N r hxN hr
  have key : ∀ e : Scheme.Hom.fiber (Spec.map ψ) ((Spec.map ψ) y), e = τ p →
      (Scheme.Hom.fiber (Spec.map ψ) ((Spec.map ψ) y)).presheaf.germ ⊤ e trivial
        (sec (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y)) x) = 0 → False := by
    rintro e rfl h0
    have hT : τ.appTop (sec (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y)) x) =
        (Scheme.ΓSpecIso (CommRingCat.of (DualNumber y.asIdeal.ResidueField))).inv
          (TrivSqZeroExt.inr 1) := by
      have h3 : sec (τ ≫ Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y)) x =
          τ.appTop (sec (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y)) x) := by
        rw [sec_comp]; rfl
      rw [← h3, hτι, sec_spec_map]
      show (Scheme.ΓSpecIso (CommRingCat.of (DualNumber y.asIdeal.ResidueField))).inv (Ψ x) = _
      rw [hΨx]
    refine germ_eps_ne_zero p rfl ?_
    rw [← hT]
    have h1 := ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap τ ⊤ p trivial)
      (sec (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y)) x)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
    rw [h0, map_zero] at h1
    exact h1.symm
  refine key (β ω) he.symm ?_
  haveI : _root_.IsReduced (Ω.presheaf.stalk ω) := inferInstance
  apply stalkMap_injective_of_flat β ω
  rw [map_zero]
  have h2 : IsNilpotent ((β.stalkMap ω).hom
      ((Scheme.Hom.fiber (Spec.map ψ) ((Spec.map ψ) y)).presheaf.germ ⊤ (β ω) trivial
        (sec (Scheme.Hom.fiberι (Spec.map ψ) ((Spec.map ψ) y)) x))) :=
    ⟨N, by rw [← map_pow, ← map_pow, hnil, map_zero, map_zero]⟩
  exact h2.eq_zero

end Scheme

section Assembly

open AddMonoidAlgebra

/-- The ring-theoretic input of the proof, in terms of a half space `{m | 0 ≤ w m}` with
`w m₁ = 1`, a monoid homomorphism `θ` of the dual cone of the target, all of whose values have
`w`-degree `0` or `≥ 2`, and a point `y` of `Spec k[P]` containing `χ^{m₁}`: no flat morphism from
a reduced scheme maps a point to `y` in the fibre of the induced morphism. -/
private theorem no_reduced_of_ring_data {k : Type u} [CommRing k] {M M' : Type}
    [AddCommGroup M] [AddCommGroup M'] (w : M →+ ℤ) (m₁ : M) (hm₁ : w m₁ = 1)
    (P : AddSubmonoid M) (hP : ∀ m, m ∈ P ↔ 0 ≤ w m) (P' : AddSubmonoid M') (θ : M' →+ M)
    (hθ : ∀ m' ∈ P', w (θ m') = 0 ∨ 2 ≤ w (θ m'))
    (ψ : CommRingCat.of (supportedSubalgebra k P') ⟶ CommRingCat.of (supportedSubalgebra k P))
    (hψ : ∀ s, ((ConcreteCategory.hom ψ s : supportedSubalgebra k P) :
      AddMonoidAlgebra k M) = AddMonoidAlgebra.mapDomainAlgHom k k θ s.1)
    (y : Spec (CommRingCat.of (supportedSubalgebra k P)))
    (x : supportedSubalgebra k P) (hx : (x : AddMonoidAlgebra k M) = single m₁ 1)
    (hxy : x ∈ y.asIdeal) (l : M') (hl : l ∈ P') (hwl : 2 ≤ w (θ l))
    {g : Spec (CommRingCat.of (supportedSubalgebra k P)) ⟶
      Spec (CommRingCat.of (supportedSubalgebra k P'))}
    {Ω : Scheme.{u}} [IsReduced Ω] (β : Ω ⟶ Scheme.Hom.fiber g (g.base y))
    [Flat β] (ω : Ω) (hω : (β ≫ Scheme.Hom.fiberι _ _).base ω = y) (hg : g = Spec.map ψ) :
    False := by
  classical
  subst hg
  haveI : y.asIdeal.IsPrime := y.isPrime
  have hev : algebraMap (supportedSubalgebra k P) y.asIdeal.ResidueField x = 0 := by
    rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]; exact hxy
  obtain ⟨Ψ, hΨ1, hΨx, hΨs⟩ := exists_tangent (k := k) w m₁ hm₁ hP
    (algebraMap (supportedSubalgebra k P) y.asIdeal.ResidueField) x hx hev
  have hΨψ : ∀ s : (CommRingCat.of (supportedSubalgebra k P')),
      Ψ (ψ s) = TrivSqZeroExt.inl (algebraMap (supportedSubalgebra k P) y.asIdeal.ResidueField
        (ψ s)) := by
    intro s
    refine hΨs _ ?_
    rw [hψ s]
    have hs : s.1 ∈ AddMonoidAlgebra.supported k k (P' : Set M') := s.2
    rw [AddMonoidAlgebra.supported_eq_span_single] at hs
    have h1 : AddMonoidAlgebra.mapDomainAlgHom k k θ s.1 ∈
        Submodule.map (AddMonoidAlgebra.mapDomainAlgHom k k θ).toLinearMap
          (Submodule.span k ((fun m => (single m (1 : k) : AddMonoidAlgebra k M')) ''
            (P' : Set M'))) := ⟨_, hs, rfl⟩
    rw [Submodule.map_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨_, ⟨m'', hm'', rfl⟩, rfl⟩
    have h2 := hθ m'' hm''
    refine ⟨θ m'', ⟨(hP _).2 (by omega), by omega⟩, ?_⟩
    simp
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = w (θ l) := ⟨(w (θ l)).toNat, by omega⟩
  have hNm : N • m₁ - θ l ∈ P := by
    rw [hP, map_sub, map_nsmul, hm₁]; simp; omega
  have hNm' : θ l - N • m₁ ∈ P := by
    rw [hP, map_sub, map_nsmul, hm₁]; simp; omega
  let r : CommRingCat.of (supportedSubalgebra k P') :=
    ⟨single l 1, single_mem_supportedSubalgebra' hl 1⟩
  have hψr : ((ψ r : supportedSubalgebra k P) : AddMonoidAlgebra k M) = single (θ l) 1 := by
    rw [hψ r]; simp [r]
  let a' : supportedSubalgebra k P := ⟨single (N • m₁ - θ l) 1,
    single_mem_supportedSubalgebra' hNm 1⟩
  let b' : supportedSubalgebra k P := ⟨single (θ l - N • m₁) 1,
    single_mem_supportedSubalgebra' hNm' 1⟩
  have hxN : x ^ N = ψ r * a' := by
    apply Subtype.ext
    rw [Subalgebra.coe_pow, Subalgebra.coe_mul, hx, hψr, AddMonoidAlgebra.single_pow]
    show _ = single (θ l) (1 : k) * single (N • m₁ - θ l) (1 : k)
    rw [single_mul_single]
    simp
  have hψrx : ψ r = x ^ N * b' := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hx, hψr, AddMonoidAlgebra.single_pow]
    show _ = single (N • m₁) (1 ^ N : k) * single (θ l - N • m₁) (1 : k)
    rw [single_mul_single]
    simp
  have hr : ψ r ∈ y.asIdeal := by
    rw [hψrx]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem y.asIdeal hxy N (by omega))
  exact false_of_isReduced_flat_fiber ψ y x a' N r hxN hr Ψ hΨ1 hΨx hΨψ β ω hω

end Assembly

section Etale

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

end Etale

section Cone

/-- The lattice points of the dual cone of a ray are the characters nonnegative on its
generator. -/
private lemma mem_toricMonoid_hull_iff {N : Type} [AddCommGroup N] (v : N)
    (m' : Module.Dual ℤ N) :
    m' ∈ toricMonoid ℝ (LinearMap.id : Module.Dual ℤ N →ₗ[ℤ] Module.Dual ℤ N)
      (_root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} : Set (ℝ ⊗[ℤ] N)) ↔ 0 ≤ m' v := by
  simp [toricMonoid, dualConeBaseChange]

/-- The lattice points of the dual cone of the orthant are nonnegative on the basis vectors. -/
private lemma orthant_apply_nonneg {n : ℕ} (m'' : Module.Dual ℤ (Fin n → ℤ))
    (hm : m'' ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        ((1 : ℝ) ⊗ₜ[ℤ] (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)))}) (j : Fin n) :
    0 ≤ m'' (Pi.single j 1) := by
  simp only [toricMonoid, dualConeBaseChange] at hm
  have h1 : ((1 : ℝ) ⊗ₜ[ℤ] (Pi.single j (1 : ℤ) : Fin n → ℤ)) ∈
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        ((1 : ℝ) ⊗ₜ[ℤ] (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)))} := by
    intro i
    simp [Pi.single_apply]
    split_ifs <;> norm_num
  have := (PointedCone.mem_dual.1 hm) h1
  simpa using this

/-- The coordinate functionals are lattice points of the dual cone of the orthant. -/
private lemma proj_mem_toricMonoid {n : ℕ} (j : Fin n) :
    (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)) ∈ toricMonoid ℝ
      (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ))
      {u : ℝ ⊗[ℤ] (Fin n → ℤ) | ∀ j : Fin n, 0 ≤ pairingBaseChange ℝ
        (LinearMap.id : Module.Dual ℤ (Fin n → ℤ) →ₗ[ℤ] Module.Dual ℤ (Fin n → ℤ)).flip u
        ((1 : ℝ) ⊗ₜ[ℤ] (LinearMap.proj j : Module.Dual ℤ (Fin n → ℤ)))} := by
  simp only [toricMonoid, dualConeBaseChange]
  exact PointedCone.mem_dual.2 fun u hu => hu j

/-- If every coordinate `a j` of a vector is `0` or `≥ 2`, then so is `m'' a` for every functional
`m''` nonnegative on the basis vectors. -/
private lemma apply_eq_zero_or_two_le {n : ℕ} (a : Fin n → ℤ) (ha : ∀ j, a j = 0 ∨ 2 ≤ a j)
    (m'' : Module.Dual ℤ (Fin n → ℤ)) (hm : ∀ j, 0 ≤ m'' (Pi.single j 1)) :
    m'' a = 0 ∨ 2 ≤ m'' a := by
  have hsum : m'' a = ∑ j, a j * m'' (Pi.single j 1) := by
    conv_lhs => rw [show a = ∑ j, a j • (Pi.single j (1 : ℤ) : Fin n → ℤ) from by
      ext i; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, smul_eq_mul]
  rw [hsum]
  refine Finset.sum_induction _ (fun s : ℤ => s = 0 ∨ 2 ≤ s) (fun x y hx hy => by omega)
    (Or.inl rfl) fun j _ => ?_
  have := hm j
  rcases ha j with h | h
  · left; simp [h]
  · rcases this.eq_or_lt with h0 | h0
    · left; rw [← h0]; simp
    · right; nlinarith

end Cone

end RayReduced

/-- **Reduced fibres give multiplicity one.** Let `f : X ⟶ B` be a morphism of schemes locally of
finite type over an algebraically closed field `k` whose fibres over closed points of `B` are
reduced, and let `c` be a toroidal chart of `f` with respect to `(D_X, D_B)`, with cone
`(c.σ, c.φ)`, such that `pr_{X_σ}(c.c(c.w))` lies in `V(𝔪_σ)`. If `ρ` is a ray of `c.σ` with
primitive generator `v` and `c.φ v ≠ 0`, then some coordinate of `c.φ v` equals `1`. -/
@[mmp "lem_tsr_wsc_ray_reduced"]
public theorem ToroidalChart.exists_apply_eq_one_of_isRayOf {k : Type u} [Field k]
    [IsAlgClosed k] {X B : Scheme.{u}} {sB : B ⟶ Spec (.of k)} {DB : Divisor B} {f : X ⟶ B}
    {DX : Divisor X} [LocallyOfFiniteType sB] [LocallyOfFiniteType (f ≫ sB)]
    (hred : ∀ b : B, IsClosed ({b} : Set B) → IsReduced (f.fiber b))
    {x : X} (c : ToroidalChart sB DB f DX x) :
    letI := c.addCommGroup
    letI := c.free
    letI := c.finite
    (c.c ≫ pullback.fst _ _).base c.w ∈
        PrimeSpectrum.zeroLocus
          (orbitIdeal k ℝ (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N)
            (c.σ : Set (ℝ ⊗[ℤ] c.N)) (c.σ : Set (ℝ ⊗[ℤ] c.N)) : Set _) →
      ∀ (ρ : _root_.PointedCone ℝ (ℝ ⊗[ℤ] c.N)) (v : c.N),
        PointedCone.IsRayOf (LinearMap.id : Module.Dual ℤ c.N →ₗ[ℤ] Module.Dual ℤ c.N) ρ c.σ →
        TensorProduct.mk ℤ ℝ c.N 1 ⁻¹' (ρ : Set (ℝ ⊗[ℤ] c.N)) =
            Set.range (fun n : ℕ => n • v) →
        ρ = _root_.PointedCone.hull ℝ {(1 : ℝ) ⊗ₜ[ℤ] v} →
        c.φ v ≠ 0 →
        ∃ j : Fin c.n, c.φ v j = 1 := by
  letI := c.addCommGroup
  letI := c.free
  letI := c.finite
  intro hw ρ v hρ hv hρv hφ
  obtain ⟨n', b, hb0⟩ := hρ.exists_basis_apply_zero_eq ⟨hv, hρv⟩
  have hmv : (b.coord 0) v = 1 := by rw [← hb0]; simp
  obtain ⟨y, x', Ω, ω, α, β, -, ⟨a, ha, hax⟩, hx'c, -, -, hα, hβ, hαω, hβω⟩ :=
    c.exists_etale_fiber_toricMorphism_fiber_of_isRayOf hw ρ hρ v hρv (b.coord 0) hmv
  -- `Ω` is reduced, being étale over the reduced fibre of `f` over the closed point `f x'`.
  haveI := hα
  have hfx : IsClosed ({f.base x'} : Set B) :=
    (closedPoints_of_locallyOfFiniteType_field k).2.2 (f ≫ sB) sB f rfl x' hx'c
  haveI : IsReduced (f.fiber (f.base x')) := hred _ hfx
  haveI : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f sB
  haveI : LocallyOfFiniteType (f.fiberToSpecResidueField (f.base x')) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (B.fromSpecResidueField (f.base x'))))
  haveI : IsLocallyNoetherian (f.fiber (f.base x')) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (f.base x'))
  haveI : IsReduced Ω := RayReduced.isReduced_of_etale α
  -- the coordinates of `φ v` are nonnegative
  have hρσ : (ρ : Set (ℝ ⊗[ℤ] c.N)) ⊆ (c.σ : Set (ℝ ⊗[ℤ] c.N)) := by
    obtain ⟨m, _, hm⟩ := hρ.1
    rw [hm]
    exact Set.inter_subset_left
  have hv1 : ((1 : ℝ) ⊗ₜ[ℤ] v) ∈ (c.σ : Set (ℝ ⊗[ℤ] c.N)) := by
    refine hρσ ?_
    rw [hρv]
    exact Submodule.subset_span rfl
  have hnn : ∀ j, 0 ≤ c.φ v j := by
    intro j
    have := c.mapsTo hv1 j
    simp at this
    exact_mod_cast this
  -- otherwise every nonzero coordinate is at least `2`, and the fibre is not reduced at `y`
  by_contra hne'
  have hne : ∀ j, c.φ v j ≠ 1 := fun j hj => hne' ⟨j, hj⟩
  obtain ⟨j0, hj0⟩ := Function.ne_iff.1 hφ
  have hj0' : 2 ≤ c.φ v j0 := by
    have := hnn j0
    have := hne j0
    simp only [Pi.zero_apply] at hj0
    omega
  subst hρv
  haveI := hβ
  haveI : Smooth β := inferInstance
  haveI : Flat β := inferInstance
  let w : Module.Dual ℤ c.N →+ ℤ := AddMonoidHom.mk' (fun m' => m' v) (fun _ _ => rfl)
  refine RayReduced.no_reduced_of_ring_data (k := k) w (b.coord 0) hmv _
    (fun m' => RayReduced.mem_toricMonoid_hull_iff v m') _ c.φ.dualMap.toAddMonoidHom ?_ _
    (fun s => rfl) y a hax ha (LinearMap.proj j0) ?_ ?_ β ω hβω rfl
  · intro m'' hm''
    exact RayReduced.apply_eq_zero_or_two_le (c.φ v)
      (fun j => by have := hnn j; have := hne j; omega) m''
      (RayReduced.orthant_apply_nonneg m'' hm'')
  · exact RayReduced.proj_mem_toricMonoid j0
  · exact hj0'

end MMP
